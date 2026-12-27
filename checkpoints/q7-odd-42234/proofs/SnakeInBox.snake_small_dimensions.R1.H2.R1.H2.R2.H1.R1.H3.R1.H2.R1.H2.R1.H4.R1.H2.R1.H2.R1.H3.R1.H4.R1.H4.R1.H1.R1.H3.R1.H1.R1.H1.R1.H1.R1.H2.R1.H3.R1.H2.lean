import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1071986469458690250) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 3490121) (lf 15235113123) (lf 15235113123)) (node (lf 105015911276715) (lf 16107700288) (lf 105015911276715) (lf 105015911276715)) (lf 119311307530389)) (node (node (lf 1302663) (lf 8855513644349823500462) (lf 1302663) (lf 1302663)) (node (lf 128105521160357) (lf 3424627) (lf 128105521160357) (lf 128105521160357)) (lf 12819325103) (lf 121510733373595)) (node (node (lf 10256524826167014998022) (lf 8523735103) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819226791) (lf 139271) (lf 12819226791) (lf 12819226791)) (lf 1026937276495052932) (lf 140202699579551)) (node (node (lf 6241361941) (lf 3408159) (lf 6241361941) (lf 6241361941)) (node (lf 12416606359) (lf 16912621692) (lf 12416606359) (lf 12416606359)) (lf 14027432133) (lf 57731273482311))) (node (node (node (lf 873787397950718084) (lf 132507057873125) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 3424597) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723570860085) (lf 125358553464916) (lf 68723570860085) (lf 68723570860085)) (lf 1540278906820018198)) (node (node (lf 1204243) (lf 8892402629997261095088) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 3441021) (lf 129204227498147) (lf 129204227498147)) (lf 106115691421873) (lf 68725718605853)) (node (node (lf 84626873552489231146975240) (lf 3187075) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132503030833321) (lf 14228185172) (lf 132503030833321) (lf 132503030833321)) (lf 127008023109831) (lf 122060287901856)) (node (node (lf 6375612447) (lf 3375401) (lf 6375612447) (lf 6375612447)) (node (lf 31339638497305) (lf 138548666662936) (lf 31339638497305) (lf 31339638497305)) (lf 100949364644900102929465414) (lf 1071984270166999238))) (node (node (node (lf 1368199) (lf 9298240007368016167116) (lf 1368199) (lf 1368199)) (node (lf 10847144904496058220550) (lf 3277149) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 139100906021037) (lf 126458467762266) (lf 139100906021037) (lf 139100906021037)) (lf 999917878962077846)) (node (node (lf 14161240211) (lf 8121032761) (lf 14161240211) (lf 14161240211)) (node (lf 4094009381) (lf 1187973) (lf 4094009381) (lf 4094009381)) (lf 4765294659) (lf 16980353237)) (node (node (lf 7969822186296669536392) (lf 3383707) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12148170899) (lf 16912539772) (lf 12148170899) (lf 12148170899)) (lf 58829979639883) (lf 15369789603)) (node (node (lf 14966841503) (lf 3375413) (lf 14966841503) (lf 14966841503)) (node (lf 16711622825) (lf 102266661453876) (lf 16711622825) (lf 16711622825)) (lf 16174948559) (lf 132506789404901))) (node (node (node (lf 1679505) (lf 132507192090831) (lf 1679505) (lf 1679505)) (node (lf 57727649128487) (lf 3457383) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356244511) (lf 139653412798566) (lf 35738356244511) (lf 35738356244511)) (lf 51133398278171)) (node (node (lf 99516339626131) (lf 8255266875) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 14630469637) (lf 3288719403) (lf 3288719403)) (lf 46734143692867) (lf 12913288357382577569822)) (node (node (lf 120409073885339) (lf 3178773) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363446580124630417428) (lf 14228267092) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1053962173398221003) (lf 13134568224772871192612)) (node (node (lf 2617548835) (lf 3277119) (lf 2617548835) (lf 2617548835)) (node (lf 33539064422427) (lf 117660227125306) (lf 33539064422427) (lf 33539064422427)) (lf 14295916691) (lf 61030211084331)))) (node (node (node (node (lf 548883) (lf 1071985919098699946) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 3244363) (lf 55528088969251) (lf 55528088969251)) (node (lf 855787295844221098) (lf 14227767368) (lf 855787295844221098) (lf 855787295844221098)) (lf 121510330671253)) (node (node (lf 1695903) (lf 132507192107241) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 3252619) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551866527) (lf 120410684874907)) (node (node (lf 10671562903) (lf 17114710238) (lf 10671562903) (lf 10671562903)) (node (lf 1450033) (lf 10201653272) (lf 1450033) (lf 1450033)) (lf 47833655337027) (lf 14967087265)) (node (node (lf 12684861595) (lf 3244321) (lf 12684861595) (lf 12684861595)) (node (lf 12819259559) (lf 98966247473176) (lf 12819259559) (lf 12819259559)) (lf 15906480325) (lf 56631493189671))) (node (node (node (lf 303109) (lf 139104127639781) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 3359063) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738221977629) (lf 136353669906516) (lf 35738221977629) (lf 35738221977629)) (lf 119311441748167)) (node (node (lf 1812127763) (lf 1007715) (lf 1812127763) (lf 1812127763)) (node (lf 129205167055019) (lf 3408255) (lf 129205167055019) (lf 129205167055019)) (lf 106115691323553) (lf 12839492372788972978204)) (node (node (lf 10330428900450345582600) (lf 3252619) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8855234388183685070992) (lf 14630838362) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1035945575865442438) (lf 7181475939)) (node (node (lf 6375596055) (lf 3522857) (lf 6375596055) (lf 6375596055)) (node (lf 66524816023593) (lf 105564391079976) (lf 66524816023593) (lf 66524816023593)) (lf 16040730831) (lf 1071983720075411622))) (node (node (node (lf 684626317392527492) (lf 9298240007367613317292) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127004935774371) (lf 3342687) (lf 127004935774371) (lf 127004935774371)) (node (lf 139101174472885) (lf 138553095848026) (lf 139101174472885) (lf 139101174472885)) (lf 119311441764505)) (node (node (lf 46730922074131) (lf 16712007864) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686315) (lf 12080021509) (lf 11879686315) (lf 11879686315)) (lf 97322144410151951708749891) (lf 139103053717709)) (node (node (lf 32437673631771) (lf 3195149) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550824099) (lf 10201735192) (lf 12550824099) (lf 12550824099)) (lf 113813212455107) (lf 15772442819)) (node (node (lf 35736342732825) (lf 3506485) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184565) (lf 117659824472116) (lf 136902151184565) (lf 136902151184565)) (lf 5839167571) (lf 132506789404841))) (node (node (node (lf 1417373) (lf 132507192058031) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582308) (lf 3391851) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 69823216705567) (lf 139653681234026) (lf 69823216705567) (lf 69823216705567)) (lf 67626341195803)) (node (node (lf 117108525703317) (lf 8389500989) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 15435874309) (lf 3154468903) (lf 3154468903)) (lf 55530505183301) (lf 14967070879)) (node (node (lf 120409073868947) (lf 3211543) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996995749) (lf 14630920282) (lf 103915996995749) (lf 103915996995749)) (lf 6241755211) (lf 128108474425509)) (node (node (lf 3422871587) (lf 3522881) (lf 3422871587) (lf 3422871587)) (node (lf 67623924883483) (lf 128655343566906) (lf 67623924883483) (lf 67623924883483)) (lf 14698569923) (lf 61030076801067)))) (node (node (node (node (lf 1335429) (lf 59930565189677) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 3359055) (lf 55528894308389) (lf 55528894308389)) (node (lf 855786745484361882) (lf 15435874376) (lf 855786745484361882) (lf 855786745484361882)) (lf 972894631594852500)) (node (node (lf 139273) (lf 132507192074417) (lf 139273) (lf 139273)) (node (lf 58827831877675) (lf 3449251) (lf 58827831877675) (lf 58827831877675)) (lf 1581121) (lf 999920078253801626)) (node (node (lf 14429642899) (lf 140203706269886) (lf 14429642899) (lf 14429642899)) (node (lf 11215841098488869093392) (lf 12080701492) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 56630687899719) (lf 14832836817)) (node (node (lf 14832378013) (lf 3391779) (lf 14832378013) (lf 14832378013)) (node (lf 104465954128022) (lf 116558433779736) (lf 104465954128022) (lf 104465954128022)) (lf 5436465227) (lf 13208364209916567142438))) (node (node (node (lf 1351813) (lf 139104127639725) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 3490135) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 95509714830349899919622172) (lf 125358687682646) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 119311441649815)) (node (node (lf 82814444134824463330082835) (lf 811059) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053944579064430763) (lf 3309953) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115288670369) (lf 16980353243)) (node (node (lf 101715631349911) (lf 3318163) (lf 101715631349911) (lf 101715631349911)) (node (lf 3557187619) (lf 15436144742) (lf 3557187619) (lf 3557187619)) (lf 99135754491495030974873608) (lf 6913024067)) (node (node (lf 10805829783) (lf 3260715) (lf 10805829783) (lf 10805829783)) (node (lf 12953526453) (lf 119858042454056) (lf 12953526453) (lf 12953526453)) (lf 14966972615) (lf 57731273498665))) (node (node (node (lf 630801) (lf 61030076833839) (lf 630801) (lf 630801)) (node (lf 11745419427) (lf 3391845) (lf 11745419427) (lf 11745419427)) (node (lf 139100905971869) (lf 16107995236) (lf 139100905971869) (lf 139100905971869)) (lf 16711885013)) (node (node (lf 46731190542357) (lf 8523849851) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 12885426181) (lf 11879686309) (lf 11879686309)) (lf 15235326147) (lf 52232909938767)) (node (node (lf 50031738707987) (lf 3326221) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339638579221) (lf 12080783412) (lf 31339638579221) (lf 31339638579221)) (lf 129206375243971) (lf 59930162520133)) (node (node (lf 10805829785) (lf 3359035) (lf 10805829785) (lf 10805829785)) (node (lf 106115288604825) (lf 128654940913716) (lf 106115288604825) (lf 106115288604825)) (lf 6107619411) (lf 136904835899561))) (node (node (node (lf 253969) (lf 131407411994831) (lf 253969) (lf 253969)) (node (lf 89464347826477860678565896) (lf 3244397) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 106115691405487) (lf 138555109113976) (lf 106115691405487) (lf 106115691405487)) (lf 104576584825608357357895706)) (node (node (lf 7822122132367603810436) (lf 16980476124) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468967) (lf 1966085) (lf 7449468967) (lf 7449468967)) (lf 97926681079912863791333380) (lf 17114587343)) (node (node (lf 981886983818403986) (lf 3408153) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103915996881045) (lf 15436226662) (lf 103915996881045) (lf 103915996881045)) (lf 7315529805) (lf 128108474179749)) (node (node (lf 11208532131) (lf 3490115) (lf 11208532131) (lf 11208532131)) (node (lf 94905178115550791936065562) (lf 139650460008506) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 51132995624981) (lf 109411845445267746617638954)))) (node (node (node (node (lf 1597575) (lf 68726792429613) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 3244369) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738222026781) (lf 16912449608) (lf 35738222026781) (lf 35738222026781)) (lf 52232641470535)) (node (node (lf 1187977) (lf 132507057660081) (lf 1187977) (lf 1187977)) (node (lf 10994736874783114616866) (lf 3219847) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 4362575905) (lf 51133398294605)) (node (node (lf 13745439023113) (lf 8523817025) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751783081) (lf 12886007872) (lf 106114751783081) (lf 106114751783081)) (lf 98531217821735768159698950) (lf 122060556402896)) (node (node (lf 8117414157133615939732) (lf 3162407) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515577) (lf 126454038577176) (lf 1515577) (lf 1515577)) (lf 5302214727) (lf 131407277777063))) (node (node (node (lf 319495) (lf 139104396091597) (lf 319495) (lf 319495)) (node (lf 25841275035683) (lf 3440987) (lf 25841275035683) (lf 25841275035683)) (node (lf 139101174472891) (lf 136353804124246) (lf 139101174472891) (lf 139101174472891)) (lf 122609976533143)) (node (node (lf 14161191059) (lf 1859763) (lf 14161191059) (lf 14161191059)) (node (lf 3020251173) (lf 1106053) (lf 3020251173) (lf 3020251173)) (lf 869299194305052832) (lf 121510733455517)) (node (node (lf 119309428007061) (lf 3449251) (lf 119309428007061) (lf 119309428007061)) (node (lf 11289668610479358230546) (lf 1966215) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 1663051) (lf 106993846205060452603936802)) (node (node (lf 12819095707) (lf 3211569) (lf 12819095707) (lf 12819095707)) (node (lf 12953526441) (lf 16107503656) (lf 12953526441) (lf 12953526441)) (lf 1712209) (lf 66527500738633))) (node (node (node (lf 630813) (lf 69826438291503) (lf 630813) (lf 630813)) (node (lf 8486285992611741450374) (lf 3539301) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9298023808194401632412) (lf 128658296356966) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1117012018962530456)) (node (node (lf 83418980732527781374738436) (lf 8523833451) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218149) (lf 14227767301) (lf 15906218149) (lf 15906218149)) (lf 14161633475) (lf 69825364451359)) (node (node (lf 102815008792731) (lf 3260687) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339638464533) (lf 12886089792) (lf 31339638464533) (lf 31339638464533)) (lf 129207314800843) (lf 59930162274341)) (node (node (lf 12953329821) (lf 3522875) (lf 12953329821) (lf 12953329821)) (node (lf 9150449853405299277976) (lf 139650057355316) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 6107586579) (lf 1117020816129425576))) (node (node (node (lf 9961593105864873607174) (lf 140203773452495) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160359) (lf 3309935) (lf 128105521160359) (lf 128105521160359)) (lf 12953575583) (lf 122610379350219)) (node (node (lf 17044108140563) (lf 139104060407996) (lf 17044108140563) (lf 17044108140563)) (node (lf 16040468655) (lf 16912449541) (lf 16040468655) (lf 16040468655)) (lf 125908377182403) (lf 122610245099679)) (node (node (lf 4093878299) (lf 3162395) (lf 4093878299) (lf 4093878299)) (node (lf 846776247694688404) (lf 1966225) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027432139) (lf 1044961022799544484)) (node (node (lf 11476983971) (lf 3260743) (lf 11476983971) (lf 11476983971)) (node (lf 105016045559963) (lf 119859653066816) (lf 105016045559963) (lf 105016045559963)) (lf 1531270608053633044) (lf 130307900137643))))) (node (node (node (node (node (lf 286725) (lf 1071986469458690218) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 3539273) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015911276699) (lf 136352327729216) (lf 105015911276699) (lf 105015911276699)) (lf 121510599237829)) (node (node (lf 1433735) (lf 9372026984762365821102) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 3473779) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12819325087) (lf 122610245066955)) (node (node (lf 10256777031044682629126) (lf 8523604031) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16040452263) (lf 1187847) (lf 16040452263) (lf 16040452263)) (lf 8412670172895966150788) (lf 9371950412022486253726)) (node (node (lf 6241624093) (lf 3522847) (lf 6241624093) (lf 6241624093)) (node (lf 12819308711) (lf 17046683665) (lf 12819308711) (lf 12819308711)) (lf 14832771277) (lf 57731273482279))) (node (node (node (lf 1089541) (lf 139104396091627) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 3473749) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723570860077) (lf 126458065109076) (lf 68723570860077) (lf 68723570860077)) (lf 1540282755446259734)) (node (node (lf 1543675923) (lf 1085498367919390896) (lf 1543675923) (lf 1543675923)) (node (lf 129205167038635) (lf 3473789) (lf 129205167038635) (lf 129205167038635)) (lf 106115691421857) (lf 68725718556749)) (node (node (lf 10330428900450345598996) (lf 3195139) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132504104607917) (lf 14362001415) (lf 132504104607917) (lf 132504104607917)) (lf 963883583311200390) (lf 120960776274080)) (node (node (lf 2080595991) (lf 3408169) (lf 2080595991) (lf 2080595991)) (node (lf 66524279119913) (lf 139648178307096) (lf 66524279119913) (lf 66524279119913)) (lf 14027448523) (lf 1071984270166999206))) (node (node (node (lf 1630343) (lf 9298240007368016167084) (lf 1630343) (lf 1630343)) (node (lf 10847144907794593103878) (lf 3342685) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 139100906021021) (lf 128657491050586) (lf 139100906021021) (lf 139100906021021)) (lf 999917328870719638)) (node (node (lf 7748434236364146507923) (lf 206716307046456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315234853) (lf 10201636888) (lf 7315234853) (lf 7315234853)) (lf 5033730115) (lf 14832803997)) (node (node (lf 7969822190145161576584) (lf 3178761) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1532083) (lf 17046683655) (lf 1532083) (lf 1532083)) (lf 58829979607107) (lf 15772475619)) (node (node (lf 8191210140627843104918) (lf 3391797) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711622809) (lf 105565196386356) (lf 16711622809) (lf 16711622809)) (lf 16174948557) (lf 136904835916005))) (node (node (node (lf 1286277) (lf 132507192090799) (lf 1286277) (lf 1286277)) (node (lf 31338833174537) (lf 3506535) (lf 31338833174537) (lf 31338833174537)) (node (lf 69823350956091) (lf 16108044394) (lf 69823350956091) (lf 69823350956091)) (lf 51133398212635)) (node (node (lf 117108525670547) (lf 8255135803) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 14630821978) (lf 3288719399) (lf 3288719399)) (lf 55530236715075) (lf 14967070935)) (node (node (lf 102815008776339) (lf 3195157) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464594523139899412) (lf 14362001425) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1679437) (lf 13134568226422339960868)) (node (node (lf 2885984291) (lf 3309887) (lf 2885984291) (lf 2885984291)) (node (lf 34638576115755) (lf 119859250413626) (lf 34638576115755) (lf 34638576115755)) (lf 14698602707) (lf 59930565173323)))) (node (node (node (node (lf 548899) (lf 1941613) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 3260747) (lf 55528894275619) (lf 55528894275619)) (node (lf 855787295844221082) (lf 14362001480) (lf 855787295844221082) (lf 855787295844221082)) (lf 990910679573217476)) (node (node (lf 1695919) (lf 132507192107217) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 3375481) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 17114325167) (lf 999920078253867210)) (node (node (lf 118208171548823) (lf 17114710206) (lf 118208171548823) (lf 118208171548823)) (node (lf 26941189365801) (lf 11274616839) (lf 26941189365801) (lf 26941189365801)) (lf 56629748359235) (lf 14967054545)) (node (node (lf 14832345243) (lf 3277089) (lf 14832345243) (lf 14832345243)) (node (lf 12819259543) (lf 102264782405656) (lf 12819259543) (lf 12819259543)) (lf 15906611405) (lf 13208364209916567371846))) (node (node (node (lf 565253) (lf 130307900350669) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 3408215) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723839311925) (lf 138552693194836) (lf 68723839311925) (lf 68723839311925)) (lf 119311441748119)) (node (node (lf 3422740499) (lf 1007699) (lf 3422740499) (lf 3422740499)) (node (lf 129205167022243) (lf 3441023) (lf 129205167022243) (lf 129205167022243)) (lf 106115557171377) (lf 12839492372788570325020)) (node (node (lf 88520954929301) (lf 3260675) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827497287824) (lf 15301640199) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 40136939708425) (lf 6778806339)) (node (node (lf 6375858207) (lf 3162411) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023577) (lf 11274879016) (lf 66524816023577) (lf 66524816023577)) (lf 13893198023) (lf 1908841))) (node (node (node (lf 756683911430455428) (lf 1957999) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11745435815) (lf 3514795) (lf 11745435815) (lf 11745435815)) (node (lf 139101174472877) (lf 139652607492186) (lf 139101174472877) (lf 139101174472877)) (lf 16711885015)) (node (node (lf 29139004465171) (lf 16711876792) (lf 29139004465171) (lf 29139004465171)) (node (lf 11611234469) (lf 12080685108) (lf 11611234469) (lf 11611234469)) (lf 13356277955) (lf 139103053717661)) (node (node (lf 32437539397651) (lf 3244301) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550824083) (lf 11274616849) (lf 12550824083) (lf 12550824083)) (lf 120410416455883) (lf 15772442787)) (node (node (lf 10625612834976808796176) (lf 3522869) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 101716973658265) (lf 119858847760436) (lf 101716973658265) (lf 101716973658265)) (lf 6107603027) (lf 136904835915945))) (node (node (node (lf 1679517) (lf 140203907735759) (lf 1679517) (lf 1679517)) (node (lf 89464347790445215167578120) (lf 3441003) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 11732417495893935505438) (lf 16644964472) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 50033349713947)) (node (node (lf 117110136316053) (lf 68726792364093) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 15436128358) (lf 4228243499) (lf 4228243499)) (lf 55531042054213) (lf 14967038159)) (node (node (lf 837756402579759250) (lf 3227927) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996995733) (lf 15301640209) (lf 103915996995733) (lf 103915996995733)) (lf 7315497035) (lf 130307497681093)) (node (node (lf 3422904355) (lf 3547567) (lf 3422904355) (lf 3422904355)) (node (lf 94905178124558541550665770) (lf 16107651130) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14698569875) (lf 58830516477995)))) (node (node (node (node (lf 1597573) (lf 68726792478797) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 3408207) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548349) (lf 15704342600) (lf 1548349) (lf 1548349)) (lf 990909030104334484)) (node (node (lf 270353) (lf 132507191877809) (lf 270353) (lf 270353)) (node (lf 58827831894059) (lf 3473785) (lf 58827831894059) (lf 58827831894059)) (lf 35738356162593) (lf 990912328639266970)) (node (node (lf 14429708439) (lf 140203706269886) (lf 14429708439) (lf 14429708439)) (node (lf 11215908654132681342992) (lf 12482723847) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 56630687883331) (lf 14832836769)) (node (node (lf 12684861589) (lf 3178789) (lf 12684861589) (lf 12684861589)) (node (lf 101167016493206) (lf 117657945423896) (lf 101167016493206) (lf 101167016493206)) (lf 5436465223) (lf 13208364209366475784230))) (node (node (node (lf 1613957) (lf 139104396091621) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 3539287) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557187765) (lf 126458199326806) (lf 106115557187765) (lf 106115557187765)) (lf 122609976631495)) (node (node (lf 10134659219) (lf 679987) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064422562) (lf 57349) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7121298999747529801888) (lf 14832853149)) (node (node (lf 119307817394327) (lf 3326211) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557187603) (lf 15704342535) (lf 3557187603) (lf 3557187603)) (lf 12101532526851584983048) (lf 6913024035)) (node (node (lf 12819112095) (lf 3309867) (lf 12819112095) (lf 12819112095)) (node (lf 12416622761) (lf 125355600674856) (lf 12416622761) (lf 12416622761)) (lf 16040714439) (lf 66527500755017))) (node (node (node (lf 237573) (lf 69826438324303) (lf 237573) (lf 237573)) (node (lf 127005338427555) (lf 3424613) (lf 127005338427555) (lf 127005338427555)) (node (lf 7084401006900703232156) (lf 136354743648356) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 14564368537)) (node (node (lf 46732801155093) (lf 8389615723) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 12885991488) (lf 12685025453) (lf 12685025453)) (lf 13624729795) (lf 69825364451415)) (node (node (lf 10404224882845128286226) (lf 3162383) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834789) (lf 12482723857) (lf 33538661834789) (lf 33538661834789)) (lf 129207314784459) (lf 59930162520101)) (node (node (lf 12953329823) (lf 3391803) (lf 12953329823) (lf 12953329823)) (node (lf 136902151184553) (lf 16107601972) (lf 136902151184553) (lf 136902151184553)) (lf 5839151171) (lf 136905372803241))) (node (node (node (lf 385041) (lf 131407411994799) (lf 385041) (lf 385041)) (node (lf 97318121824421) (lf 3309933) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691405471) (lf 139654620758136) (lf 106115691405471) (lf 106115691405471)) (lf 104576584816600607743361050)) (node (node (lf 7822230220957683957892) (lf 16980476092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 1966213) (lf 11879702699) (lf 11879702699)) (lf 97926681115943859833552900) (lf 17114587295)) (node (node (lf 1286173) (lf 3473689) (lf 1286173) (lf 1286173)) (node (lf 846777897163571364) (lf 15704342545) (lf 846777897163571364) (lf 846777897163571364)) (lf 6241755205) (lf 130307497435301)) (node (node (lf 11476967587) (lf 3195205) (lf 11476967587) (lf 11476967587)) (node (lf 94905178124557991190806554) (lf 12885491776) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 46734814781461) (lf 109412288176133265261412394)))) (node (node (node (node (lf 1335443) (lf 13429720636300764741676) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 3342673) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723839311931) (lf 17046683720) (lf 68723839311931) (lf 68723839311931)) (lf 52232641470487)) (node (node (lf 1319057) (lf 132506789224625) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 3375485) (lf 102816082665643) (lf 102816082665643)) (lf 4362477601) (lf 68725718605909)) (node (node (lf 31337759301653) (lf 8389599297) (lf 31337759301653) (lf 31337759301653)) (node (lf 132503030849705) (lf 589831) (lf 132503030849705) (lf 132503030849705)) (lf 118211393151171) (lf 999920078052524192)) (node (node (lf 1302559) (lf 3211559) (lf 1302559) (lf 1302559)) (node (lf 35737953542185) (lf 128653061865496) (lf 35737953542185) (lf 35737953542185)) (lf 6375989323) (lf 128108608413863))) (node (node (node (lf 581639) (lf 139104396091565) (lf 581639) (lf 581639)) (node (lf 56627600613411) (lf 3490139) (lf 56627600613411) (lf 56627600613411)) (node (lf 103916399665325) (lf 138552827412566) (lf 103916399665325) (lf 103916399665325)) (lf 999917878962176198)) (node (node (lf 10403111059) (lf 1728691) (lf 10403111059) (lf 10403111059)) (node (lf 4094009387) (lf 139269) (lf 4094009387) (lf 4094009387)) (lf 869299194036617376) (lf 139103053766861)) (node (node (lf 6789122479188201341064) (lf 3482023) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482931) (lf 16643981319) (lf 1482931) (lf 1482931)) (lf 58829174317131) (lf 15504023779)) (node (node (lf 14966579355) (lf 3244337) (lf 14966579355) (lf 14966579355)) (node (lf 12953526425) (lf 136350717116456) (lf 12953526425) (lf 12953526425)) (lf 1513254010252525584) (lf 66527500738601))) (node (node (node (lf 9887797121271134814212) (lf 13503584176538181550126) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 3359079) (lf 1384489) (lf 1384489)) (node (lf 9298010295745849426076) (lf 16108011622) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1794139)) (node (node (lf 86321931657363) (lf 8523833435) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906349229) (lf 14228168788) (lf 15906349229) (lf 15906349229)) (lf 15235375299) (lf 69825364418639)) (node (node (lf 120407194837147) (lf 3293455) (lf 120407194837147) (lf 120407194837147)) (node (lf 93089501971846011145191444) (lf 589841) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 129207314768067) (lf 13134568226422340206660)) (node (node (lf 12953329817) (lf 3178813) (lf 12953329817) (lf 12953329817)) (node (lf 1531963) (lf 105565599039546) (lf 1531963) (lf 1531963)) (lf 14430150867) (lf 1117024664621465768))) (node (node (node (lf 1302673) (lf 140203773452463) (lf 1302673) (lf 1302673)) (node (lf 128104447402121) (lf 3482023) (lf 128104447402121) (lf 128104447402121)) (lf 17114341567) (lf 122610379350171)) (node (node (lf 47830433718291) (lf 139104060407996) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 16912523388) (lf 11745452199) (lf 11745452199)) (lf 125908377247941) (lf 140202699612367)) (node (node (lf 6241361947) (lf 3195163) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163456660) (lf 16643981329) (lf 846777897163456660) (lf 846777897163456660)) (lf 13758980293) (lf 1062975421309026468)) (node (node (lf 12013854883) (lf 3375433) (lf 12013854883) (lf 12013854883)) (node (lf 103916399648939) (lf 125357211287616) (lf 103916399648939) (lf 103916399648939)) (lf 12544200348022960848916) (lf 131407411962059))))) (node (node (node (node (node (lf 548869) (lf 1071986469458493610) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 3162443) (lf 1351717) (lf 1351717)) (node (lf 105015911211163) (lf 138551351017536) (lf 105015911211163) (lf 105015911211163)) (lf 121510599237781)) (node (node (lf 1695879) (lf 9372026984762097385646) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123428) (lf 3506547) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 17114325179) (lf 122610245066907)) (node (node (lf 10268893331) (lf 14093884496544365527102) (lf 10268893331) (lf 10268893331)) (node (lf 16040583343) (lf 1187975) (lf 16040583343) (lf 16040583343)) (lf 1026937276964839556) (lf 14967087321)) (node (node (lf 10805813403) (lf 3178785) (lf 10805813403) (lf 10805813403)) (node (lf 12819308695) (lf 17046839422) (lf 12819308695) (lf 12819308695)) (lf 15906513101) (lf 61029942616103))) (node (node (node (lf 73733) (lf 132507057873101) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 3490133) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570860061) (lf 128657088397396) (lf 68723570860061) (lf 68723570860061)) (lf 12617996332616565440534)) (node (node (lf 1812111379) (lf 1085498367650955440) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 3359103) (lf 102816082649251) (lf 102816082649251)) (lf 106115691389105) (lf 68725718556701)) (node (node (lf 10330428896601853558792) (lf 3219847) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132504104607913) (lf 14362402902) (lf 132504104607913) (lf 132504104607913)) (lf 1035941177349128326) (lf 1859683)) (node (node (lf 6375596059) (lf 3457321) (lf 6375596059) (lf 6375596059)) (node (lf 66524279119897) (lf 98967321215016) (lf 66524279119897) (lf 66524279119897)) (lf 14027448519) (lf 1044962122311188646))) (node (node (node (lf 40134926082057) (lf 8855504637150434525356) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 3277151) (lf 96218610196643) (lf 96218610196643)) (node (lf 106115557138605) (lf 16107913306) (lf 106115557138605) (lf 106115557138605)) (lf 14564384981)) (node (node (lf 1220629) (lf 136904835801273) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 11274616837) (lf 7315365933) (lf 7315365933)) (lf 5570601027) (lf 16980353229)) (node (node (lf 7969822190145161560200) (lf 3211529) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1466531) (lf 17046757502) (lf 1466531) (lf 1466531)) (lf 12175256455500821782594) (lf 15504007363)) (node (node (lf 1318945) (lf 3424565) (lf 1318945) (lf 1318945)) (node (lf 106115288703145) (lf 12080185396) (lf 106115288703145) (lf 106115288703145)) (lf 1080978823360118928) (lf 128108608659625))) (node (node (node (lf 1417349) (lf 140203907735783) (lf 1417349) (lf 1417349)) (node (lf 31338833158153) (lf 3539303) (lf 31338833158153) (lf 31338833158153)) (node (lf 69823350956063) (lf 136355146301546) (lf 69823350956063) (lf 69823350956063)) (lf 52232909905995)) (node (node (lf 117110136283283) (lf 2072701) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 15301640197) (lf 4228259887) (lf 4228259887)) (lf 55531042021443) (lf 14967070927)) (node (node (lf 120407194820755) (lf 3227925) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608667668) (lf 14362484822) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436448843) (lf 130307766132963)) (node (node (lf 6644080675) (lf 3350935) (lf 6644080675) (lf 6644080675)) (node (lf 34638576050203) (lf 125356808634426) (lf 34638576050203) (lf 34638576050203)) (lf 14430134467) (lf 59930565173291)))) (node (node (node (node (lf 9518817198302440767492) (lf 68726792478821) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 3293515) (lf 29140078370853) (lf 29140078370853)) (node (lf 855787295844155546) (lf 14630469704) (lf 855787295844155546) (lf 855787295844155546)) (lf 8117540287063797563540)) (node (node (lf 927837191354318982) (lf 132507192107185) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034107016) (lf 3408249) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 17114325151) (lf 8191345281055680184474)) (node (node (lf 14429659287) (lf 17114579134) (lf 14429659287) (lf 14429659287)) (node (lf 35737416622121) (lf 11275395112) (lf 35737416622121) (lf 35737416622121)) (lf 47834058006599) (lf 14967054497)) (node (node (lf 10805813397) (lf 3293473) (lf 10805813397) (lf 10805813397)) (node (lf 12819161239) (lf 105563317338136) (lf 12819161239) (lf 12819161239)) (lf 8707854109071898132676) (lf 13208364209916567371814))) (node (node (node (lf 1122437) (lf 130307900350637) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 3424599) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723570810925) (lf 139652204838996) (lf 68723570810925) (lf 68723570810925)) (lf 122610110881991)) (node (node (lf 5570224147) (lf 1007667) (lf 5570224147) (lf 5570224147)) (node (lf 837765199746654370) (lf 3473791) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557171361) (lf 14832853205)) (node (node (lf 119307280507029) (lf 3285391) (lf 119307280507029) (lf 119307280507029)) (node (lf 1466419) (lf 15301927012) (lf 1466419) (lf 1466419)) (lf 12101532530700077023300) (lf 6778806307)) (node (node (lf 86441664369572614550798358) (lf 3195179) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524279021593) (lf 116559507521576) (lf 66524279021593) (lf 66524279021593)) (lf 14966972619) (lf 66527500755045))) (node (node (node (lf 237585) (lf 69826438324327) (lf 237585) (lf 237585)) (node (lf 127005338443943) (lf 3342691) (lf 127005338443943) (lf 127005338443943)) (node (lf 139101174472861) (lf 126459138850916) (lf 139101174472861) (lf 139101174472861)) (lf 14564384921)) (node (node (lf 46732801122323) (lf 136904768684216) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 12482723845) (lf 12684992683) (lf 12684992683)) (lf 13624713411) (lf 9298154428528259072156)) (node (node (lf 50031738724379) (lf 3260685) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 11275477032) (lf 1482805) (lf 1482805)) (lf 129206509478091) (lf 8634112179769926238370)) (node (node (lf 10805829789) (lf 3178809) (lf 10805829789) (lf 10805829789)) (node (lf 136901614280873) (lf 125356405981236) (lf 136901614280873) (lf 136901614280873)) (lf 5704933443) (lf 136905372803301))) (node (node (node (lf 1679533) (lf 140203907735727) (lf 1679533) (lf 1679533)) (node (lf 89464347826474012186542088) (lf 3457387) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 11732696719620923834398) (lf 16913399932) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 104576584825608357357961290)) (node (node (lf 117110136348821) (lf 14020088513050138345532) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 15704342533) (lf 7449468971) (lf 7449468971)) (lf 55531042086981) (lf 17114587351)) (node (node (lf 981871590655615122) (lf 3277079) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447589) (lf 15302008932) (lf 103916265447589) (lf 103916265447589)) (lf 5436448837) (lf 130307766132933)) (node (node (lf 6644129827) (lf 3359043) (lf 6644129827) (lf 6644129827)) (node (lf 94905178124558541550665754) (lf 136351925076026) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8043744303020015894674) (lf 109412288176133265261609034)))) (node (node (node (node (lf 1204359) (lf 68726792478765) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 3178833) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738222026805) (lf 1966152) (lf 35738222026805) (lf 35738222026805)) (lf 990910679573102740)) (node (node (lf 401425) (lf 132507057856721) (lf 401425) (lf 401425)) (node (lf 58827831861283) (lf 3506553) (lf 58827831861283) (lf 58827831861283)) (lf 4362592289) (lf 999919527894007962)) (node (node (lf 7895918115861830975622) (lf 8523849849) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783085) (lf 12483354682) (lf 106114751783085) (lf 106114751783085)) (lf 56630687948871) (lf 14832771233)) (node (node (lf 14832345237) (lf 3227941) (lf 14832345237) (lf 14832345237)) (node (lf 104465954029718) (lf 119856968712216) (lf 104465954029718) (lf 104465954029718)) (lf 6376005711) (lf 128108608643239))) (node (node (node (lf 73735) (lf 132507057823949) (lf 73735) (lf 73735)) (node (lf 8412526040113757855876) (lf 3359067) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557187757) (lf 128657222615126) (lf 106115557187757) (lf 106115557187757)) (lf 122609976631447)) (node (node (lf 10403094675) (lf 1666398938913718322) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 1105925) (lf 1417261) (lf 1417261)) (lf 869299194305118384) (lf 121510733455565)) (node (node (lf 119307280507017) (lf 3350935) (lf 119307280507017) (lf 119307280507017)) (node (lf 3959840803) (lf 15704580202) (lf 3959840803) (lf 3959840803)) (lf 12101532530700077023240) (lf 7181459523)) (node (node (lf 14966595743) (lf 3506477) (lf 14966595743) (lf 14966595743)) (node (lf 12416622745) (lf 126455112319016) (lf 12416622745) (lf 12416622745)) (lf 16040845519) (lf 66527500754985))) (node (node (node (lf 368645) (lf 69826438324271) (lf 368645) (lf 368645)) (node (lf 15503515811) (lf 3457381) (lf 15503515811) (lf 15503515811)) (node (lf 9298023808194401697964) (lf 138553766936676) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 136903762026649)) (node (node (lf 46732801187861) (lf 8389615707) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 589829) (lf 15906250925) (lf 15906250925)) (lf 14161600707) (lf 52232909938719)) (node (node (lf 10404368998033204142098) (lf 3211535) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661834773) (lf 12483436602) (lf 33538661834773) (lf 33538661834773)) (lf 120410416439491) (lf 59930430971973)) (node (node (lf 106113677893785) (lf 3440955) (lf 106113677893785) (lf 106113677893785)) (node (lf 136902151184537) (lf 136351522422836) (lf 136902151184537) (lf 136902151184537)) (lf 5839151123) (lf 1117024664621465828))) (node (node (node (lf 647185) (lf 140203773485263) (lf 647185) (lf 647185)) (node (lf 128104447402149) (lf 3342701) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200686117051) (lf 139654889193596) (lf 140200686117051) (lf 140200686117051)) (lf 104576584825607806998102042)) (node (node (lf 7822230220957885309060) (lf 16980345020) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702695) (lf 16643981317) (lf 11879702695) (lf 11879702695)) (lf 117111747289283) (lf 122610245099727)) (node (node (lf 2214830107) (lf 3490073) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163571348) (lf 15704662122) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315497029) (lf 1062977070778040516)) (node (node (lf 12013838499) (lf 3342661) (lf 12013838499) (lf 12013838499)) (node (lf 105016045559987) (lf 116561118134336) (lf 105016045559987) (lf 105016045559987)) (lf 1531274456545771588) (lf 109412288176132714901618730)))) (node (node (node (node (lf 1597587) (lf 13429788191944845393964) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 3375445) (lf 125905424130211) (lf 125905424130211)) (node (lf 33539064504365) (lf 117661971955796) (lf 33539064504365) (lf 33539064504365)) (lf 1540282755446358086)) (node (node (lf 1450129) (lf 1085498367919587536) (lf 1450129) (lf 1450129)) (node (lf 129204361732267) (lf 3391869) (lf 129204361732267) (lf 129204361732267)) (lf 96716463925156082222497824) (lf 51133398294557)) (node (node (lf 31338296188951) (lf 211114689265728) (lf 31338296188951) (lf 31338296188951)) (node (lf 132504104607919) (lf 1105992) (lf 132504104607919) (lf 132504104607919)) (lf 127007486173379) (lf 122060556402848)) (node (node (lf 2214846487) (lf 3227943) (lf 2214846487) (lf 2214846487)) (node (lf 35737953542169) (lf 16107372568) (lf 35737953542169) (lf 35737953542169)) (lf 7449731143) (lf 131407143526567))) (node (node (node (lf 1122439) (lf 139104127590605) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 3539291) (lf 56628003282983) (lf 56628003282983)) (node (lf 103916399665309) (lf 139652339056726) (lf 103916399665309) (lf 103916399665309)) (lf 999917878962176150)) (node (node (lf 14161207443) (lf 15168323762) (lf 14161207443) (lf 14161207443)) (node (lf 7315234859) (lf 1187845) (lf 7315234859) (lf 7315234859)) (lf 869298094524989600) (lf 139103053766813)) (node (node (lf 7969714099905612644488) (lf 3514795) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550840499) (lf 16644104312) (lf 12550840499) (lf 12550840499)) (lf 58829979623499) (lf 15772459235)) (node (node (lf 12819095703) (lf 3309873) (lf 12819095703) (lf 12819095703)) (node (lf 16711688377) (lf 138549740404776) (lf 16711688377) (lf 16711688377)) (lf 14027448525) (lf 57731139051561))) (node (node (node (lf 1286289) (lf 132507192090855) (lf 1286289) (lf 1286289)) (node (lf 31338833174565) (lf 3408231) (lf 31338833174565) (lf 31338833174565)) (node (lf 9298023808193998979228) (lf 136354877866086) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 52233044189211)) (node (node (lf 99516071190675) (lf 8523833403) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488486564) (lf 14362001413) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8338874188302428700867) (lf 69825364418591)) (node (node (lf 102814874558611) (lf 3326223) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608782372) (lf 1187912) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 981897982156300482) (lf 13134568226422340206628)) (node (node (lf 7084274890716363292816) (lf 3195197) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 33539064487979) (lf 12482838586) (lf 33539064487979) (lf 33539064487979)) (lf 14698586323) (lf 1925227))) (node (node (node (lf 1433745) (lf 9372026984762366017742) (lf 1433745) (lf 1433745)) (node (lf 101716705222821) (lf 3359091) (lf 101716705222821) (lf 101716705222821)) (lf 140200686117039) (lf 121510733439179)) (node (node (lf 47830836387863) (lf 2089087) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226795) (lf 17046683653) (lf 12819226795) (lf 12819226795)) (lf 954875284410613892) (lf 140202699612319)) (node (node (lf 4093911069) (lf 3244315) (lf 4093911069) (lf 4093911069)) (node (lf 12819308723) (lf 16644186232) (lf 12819308723) (lf 12819308723)) (lf 14832738507) (lf 1062977070777794724)) (node (node (lf 15235080355) (lf 3408201) (lf 15235080355) (lf 15235080355)) (node (lf 103916399648923) (lf 126456722931776) (lf 103916399648923) (lf 103916399648923)) (lf 1531274456545656852) (lf 131407411765419))))) (node (node (node (node (node (lf 286739) (lf 1062978719843958954) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 3195211) (lf 29139809902627) (lf 29139809902627)) (node (lf 102816351084699) (lf 139650862661696) (lf 102816351084699) (lf 102816351084699)) (lf 119311307415701)) (node (node (lf 1433759) (lf 9372022478413690945710) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 3539315) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866543) (lf 122610245001371)) (node (node (lf 118207768879251) (lf 140203773386943) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781505959783715651750) (lf 10200743943) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1630279) (lf 14967087313)) (node (node (lf 10537361557) (lf 3211553) (lf 10537361557) (lf 10537361557)) (node (lf 12416508055) (lf 92369177608216) (lf 12416508055) (lf 12416508055)) (lf 14832738501) (lf 57731273252903))) (node (node (node (lf 172037) (lf 132507057873069) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 3539285) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738221977645) (lf 16107864148) (lf 35738221977645) (lf 35738221977645)) (lf 122610110882003)) (node (node (lf 5570207763) (lf 1085497268139327664) (lf 5570207763) (lf 5570207763)) (node (lf 129204361715875) (lf 3383707) (lf 129204361715875) (lf 129204361715875)) (lf 106115691389089) (lf 12839352759550854397980)) (node (node (lf 10330428900450345598984) (lf 3227907) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 7084346957107568115856) (lf 14630469639) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1035945575395639430) (lf 6913040483)) (node (node (lf 4228112407) (lf 3506473) (lf 4228112407) (lf 4228112407)) (node (lf 35737953443865) (lf 102265856147496) (lf 35737953443865) (lf 35737953443865)) (lf 14966989007) (lf 1071984270166769830))) (node (node (node (lf 79790579942186610048679940) (lf 9298226494919463764140) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11342766243) (lf 3318163) (lf 11342766243) (lf 11342766243)) (node (lf 106115557138589) (lf 136354072559706) (lf 106115557138589) (lf 106115557138589)) (lf 136903762043093)) (node (node (lf 29138736029715) (lf 16712007896) (lf 29138736029715) (lf 29138736029715)) (node (lf 90673421238059478307651620) (lf 11275378728) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6644342851) (lf 16980353181)) (node (node (lf 1269787) (lf 3178765) (lf 1269787) (lf 1269787)) (node (lf 1466515) (lf 10200743953) (lf 1466515) (lf 1466515)) (lf 12175328513094859710530) (lf 15504007331)) (node (node (lf 35736342749209) (lf 3473717) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288703129) (lf 116560312827956) (lf 106115288703129) (lf 106115288703129)) (lf 1728595) (lf 136905372803303))) (node (node (node (lf 1679493) (lf 132507192058063) (lf 1679493) (lf 1679493)) (node (lf 89462576903014139050622984) (lf 3359083) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 69823216705583) (lf 138554169589866) (lf 69823216705583) (lf 69823216705583)) (lf 52232909905947)) (node (node (lf 99516339658901) (lf 8389501021) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 15301910628) (lf 7449485359) (lf 7449485359)) (lf 46734412161093) (lf 17114587355)) (node (node (lf 120409073901723) (lf 3162391) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447603) (lf 14630469649) (lf 103916265447603) (lf 103916265447603)) (lf 5167996997) (lf 128108474425541)) (node (node (lf 2886000675) (lf 3473729) (lf 2886000675) (lf 2886000675)) (node (lf 32439015923739) (lf 126456320278586) (lf 32439015923739) (lf 32439015923739)) (lf 14430134419) (lf 59930564976683)))) (node (node (node (node (lf 1204357) (lf 59930565189709) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 3342667) (lf 55528357437477) (lf 55528357437477)) (node (lf 846779546229620890) (lf 15301640264) (lf 846779546229620890) (lf 846779546229620890)) (lf 990910679573217428)) (node (node (lf 1187857) (lf 132507192074449) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 3424633) (lf 1400875) (lf 1400875)) (lf 9371810785588751483038) (lf 999920078253867162)) (node (node (lf 10671546515) (lf 140203706269886) (lf 10671546515) (lf 10671546515)) (node (lf 35737416605737) (lf 12080021511) (lf 35737416605737) (lf 35737416605737)) (lf 56630151028807) (lf 14966988961)) (node (node (lf 12684894365) (lf 3359011) (lf 12684894365) (lf 12684894365)) (node (lf 104465954128038) (lf 10201137176) (lf 104465954128038) (lf 104465954128038)) (lf 1695823) (lf 13208337187768711561254))) (node (node (node (lf 1220741) (lf 139104127639757) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 3473751) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723570810909) (lf 119861129461846) (lf 68723570810909) (lf 68723570810909)) (lf 122610110881943)) (node (node (lf 5570256915) (lf 811091) (lf 5570256915) (lf 5570256915)) (node (lf 1053937981860438178) (lf 3506559) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115557105825) (lf 14832853197)) (node (node (lf 88520954929289) (lf 3293443) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959857203) (lf 15435874311) (lf 3959857203) (lf 3959857203)) (lf 12101424440460528091144) (lf 7181492323)) (node (node (lf 10805829787) (lf 3244331) (lf 10805829787) (lf 10805829787)) (node (lf 11511308769138242289688) (lf 117659019165736) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 16040714443) (lf 57731273498697))) (node (node (node (lf 368657) (lf 61030076833871) (lf 368657) (lf 368657)) (node (lf 15503532199) (lf 3375461) (lf 15503532199) (lf 15503532199)) (node (lf 139100905971885) (lf 128658162139236) (lf 139100905971885) (lf 139100905971885)) (lf 136903762043033)) (node (node (lf 29139004497941) (lf 136904768684216) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 12483338298) (lf 15906218155) (lf 15906218155)) (lf 14161584323) (lf 1826911)) (node (node (lf 50031738740763) (lf 3293453) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638579237) (lf 12080021521) (lf 31339638579237) (lf 31339638579237)) (lf 120410282221763) (lf 1876069)) (node (node (lf 106113677910169) (lf 3211577) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614280857) (lf 126455917625396) (lf 136901614280857) (lf 136901614280857)) (lf 5704933395) (lf 132506789388457))) (node (node (node (lf 918828892453732484) (lf 140203773485287) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678582280) (lf 3178861) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12953575611) (lf 17047617662) (lf 12953575611) (lf 12953575611)) (lf 104576584825608357357961242)) (node (node (lf 6641530511650192507012) (lf 139104127525053) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243495) (lf 15704563818) (lf 4228243495) (lf 4228243495)) (lf 97926090784102505085681668) (lf 14967038111)) (node (node (lf 981886983952629915) (lf 3375385) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916265447573) (lf 15435874321) (lf 103916265447573) (lf 103916265447573)) (lf 6241787981) (lf 130307766132901)) (node (node (lf 87650737709102135901454371) (lf 3457347) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 94905178124558541550600218) (lf 138550948364346) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1744981) (lf 109412288176133265261609002)))) (node (node (node (node (lf 1335431) (lf 68726792429645) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 3211601) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222026797) (lf 16643981384) (lf 35738222026797) (lf 35738222026797)) (lf 1761367)) (node (node (lf 663569) (lf 132507057856689) (lf 663569) (lf 663569)) (node (lf 10994520702001000833058) (lf 3187075) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738221944865) (lf 1810525)) (node (node (lf 1253401) (lf 8523849793) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 12885426183) (lf 132503030849709) (lf 132503030849709)) (lf 98530627489893313900199942) (lf 14564335777)) (node (node (lf 14832607389) (lf 3309861) (lf 14832607389) (lf 14832607389)) (node (lf 104465551376534) (lf 125354526933016) (lf 104465551376534) (lf 104465551376534)) (lf 7449747535) (lf 131407277777095))) (node (node (node (lf 188423) (lf 132507057823917) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 3391835) (lf 1368103) (lf 1368103)) (node (lf 106115557187741) (lf 16107880534) (lf 106115557187741) (lf 106115557187741)) (lf 118211661586583)) (node (node (lf 12013707411) (lf 1859795) (lf 12013707411) (lf 12013707411)) (node (lf 3288703019) (lf 1089543) (lf 3288703019) (lf 3288703019)) (lf 869299194305118368) (lf 139103053766869)) (node (node (lf 101715631349909) (lf 3416479) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959840787) (lf 1966087) (lf 3959840787) (lf 3959840787)) (lf 12101532530700077006856) (lf 7181459491)) (node (node (lf 10671579287) (lf 3178801) (lf 10671579287) (lf 10671579287)) (node (lf 16711622837) (lf 128654135607336) (lf 16711622837) (lf 16711622837)) (lf 8781650092566125297862) (lf 57731273269289))) (node (node (node (lf 630789) (lf 69826438291535) (lf 630789) (lf 630789)) (node (lf 15503581351) (lf 3506533) (lf 15503581351) (lf 15503581351)) (node (lf 9298023808194401697948) (lf 139653278580836) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16711884953)) (node (node (lf 83417800140907063963435012) (lf 8389615675) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992677) (lf 1089608) (lf 12684992677) (lf 12684992677)) (lf 15235342531) (lf 69825364451407)) (node (node (lf 87421711769747) (lf 3244303) (lf 87421711769747) (lf 87421711769747)) (node (lf 29140480991253) (lf 12885426193) (lf 29140480991253) (lf 29140480991253)) (lf 129206509461699) (lf 57731139018789)) (node (node (lf 10805813401) (lf 3506491) (lf 10805813401) (lf 10805813401)) (node (lf 136901614182553) (lf 138550545711156) (lf 136901614182553) (lf 136901614182553)) (lf 6107586627) (lf 1080992019110461608))) (node (node (node (lf 647215) (lf 140203773485231) (lf 647215) (lf 647215)) (node (lf 128104984289447) (lf 3285391) (lf 128104984289447) (lf 128104984289447)) (lf 12953575599) (lf 122610379350227)) (node (node (lf 1237015) (lf 139104060407996) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 16644087928) (lf 12819243183) (lf 12819243183)) (lf 125907840311491) (lf 140202699612375)) (node (node (lf 1946378261) (lf 3522841) (lf 1946378261) (lf 1946378261)) (node (lf 828761849185206420) (lf 1966097) (lf 828761849185206420) (lf 828761849185206420)) (lf 7315628109) (lf 1062977070778040484)) (node (node (lf 15235063971) (lf 3227975) (lf 15235063971) (lf 15235063971)) (node (lf 105016045559979) (lf 117660629778496) (lf 105016045559979) (lf 105016045559979)) (lf 1531274456545771540) (lf 131407546245323)))) (node (node (node (node (lf 1597603) (lf 13429788191944442740780) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 3391829) (lf 99517413499043) (lf 99517413499043)) (node (lf 33539064504349) (lf 119860995244116) (lf 33539064504349) (lf 33539064504349)) (lf 1540282755446358038)) (node (node (lf 1712273) (lf 1085498367919587504) (lf 1712273) (lf 1712273)) (node (lf 102815948431523) (lf 3416479) (lf 102815948431523) (lf 102815948431523)) (lf 106115691421881) (lf 68725718605901)) (node (node (lf 31337759301641) (lf 3162371) (lf 31337759301641) (lf 31337759301641)) (node (lf 106114751766697) (lf 14227767303) (lf 106114751766697) (lf 106114751766697)) (lf 127008023044291) (lf 122060556337312)) (node (node (lf 4228128799) (lf 3260711) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023605) (lf 136349643374616) (lf 66524816023605) (lf 66524816023605)) (lf 7449862223) (lf 127008828350631))) (node (node (node (lf 1237127) (lf 139104127590573) (lf 1237127) (lf 1237127)) (node (lf 10846892702916925472774) (lf 3195229) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 139100906021045) (lf 125358956118106) (lf 139100906021045) (lf 139100906021045)) (lf 972895731106496662)) (node (node (lf 12013756563) (lf 2039929) (lf 12013756563) (lf 12013756563)) (node (lf 7315267629) (lf 1089553) (lf 7315267629) (lf 7315267629)) (lf 1597507) (lf 14832804045)) (node (node (lf 7969822190145161576596) (lf 3547567) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12148170915) (lf 16912449543) (lf 12148170915) (lf 12148170915)) (lf 50033081278531) (lf 15369789635)) (node (node (lf 14966579351) (lf 3309875) (lf 14966579351) (lf 14966579351)) (node (lf 12416524441) (lf 139649252048936) (lf 12416524441) (lf 12416524441)) (lf 132505178595533) (lf 66527500509225))) (node (node (node (lf 1417361) (lf 140203907735787) (lf 1417361) (lf 1417361)) (node (lf 22542605918217) (lf 3424615) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564735) (lf 138553901154406) (lf 1564735) (lf 1564735)) (lf 51133398278219)) (node (node (lf 117108257235091) (lf 8255266907) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 14362386518) (lf 1433647) (lf 1433647)) (lf 1613893) (lf 12913148743045081579550)) (node (node (lf 120407060603027) (lf 3490067) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608782356) (lf 14227767313) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1053955576194228418) (lf 13134550210374361710628)) (node (node (lf 1335331) (lf 3277117) (lf 1335331) (lf 1335331)) (node (lf 33539064487963) (lf 116560715481146) (lf 33539064487963) (lf 33539064487963)) (lf 14295916739) (lf 61030211084363))) (node (node (node (lf 1695889) (lf 9372026984762366017710) (lf 1695889) (lf 1695889)) (node (lf 128104984289445) (lf 3391859) (lf 128104984289445) (lf 128104984289445)) (lf 140200686117023) (lf 121510733439131)) (node (node (lf 47830836371475) (lf 8523735135) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040452267) (lf 17046741118) (lf 16040452267) (lf 16040452267)) (lf 1026932878448541828) (lf 140202699579599)) (node (node (lf 4093878293) (lf 3277083) (lf 4093878293) (lf 4093878293)) (node (lf 12416606375) (lf 16912449553) (lf 12416606375) (lf 12416606375)) (lf 15906480331) (lf 1892455)) (node (node (lf 12013887651) (lf 3457353) (lf 12013887651) (lf 12013887651)) (node (lf 103916399583387) (lf 128655746220096) (lf 103916399583387) (lf 103916399583387)) (lf 119311307530437) (lf 129207851638955))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x4740d180f7005600a4013826109261eac1f38d1515ea34445648d131a3622ac4568361139224f45128d529a37163c11b8d11159207140a38abd00a62aec0148027004600045598d1b159a054c1a1897b07260e5c49283bd08be12144aa8ad115fa01e41788d4f154a25044e08365082610ac57c8cd791ea103c47986c70b16335a6a7c9050d9e1b4c48b8ae115e22be43588d398b821c7a68dcd11159234e419789c11392250449e89d1144a146456884151a9e0faa689cd11159200ac0138d1b1a262b4456684151a720cbc4e089c9128224f44e88a251a9e0fac4558d538bf22b646a8c651118d353e015802708be118c57e890d118e1b9c3288ae115b217442fc4d4d956a008c6a3c347068a00826a2cabb00062acc03c824312ae25ae544899c87cf124c3d58261046e04740d180f700a62aec0008ab31a2a2bd40818d1112d225ac4b68ac9124a24a4496897b12ae267c0a98155065e352c47189c1128227441f3807905de27e61f5841515a214661de88c887cf000c559807707ce090a249c261046e04740d180f70052009c012851913f22bd46888ac9092609c44d18937138634e4566834307260ef46a1cad1093312641b24d399a22352c5644d31865e0d82249c23700a62aec001800115660b8c69c8d310486124c03c8955124a25ec0a988e302a934e611b8d4505c6344456480531576000c0008ab31a62090c249807912aa24944bd8153065e342469c83eb1a6725044e844939a222b242c78d1b15a2125c6898acd065e124c69c88a9115625045148a5b07c9344e1a18d13072d124e2c78d1b15a2125c2498d1115920cbc69c8aa71a8534c60298001133624944bd815302aa238c6a34d1b957a2ad41de839508f211dc04649f9823a00a401289f91a65344e55e8ab50906120404649f985c6146408e81a315762acc4fc80791a26254a4fcc9f90936349417181a300aa014c55d8001145234ec0aa8d1b12f127e61718d308a33098411b811d034603dc0298029004a0004559810312ce25a44b68921124a24b44bd899f13f2054c0aa88e30a322bd46888ac91a96270c49b89a31a8e09c26a5c32f0052009c1b04d49877a232a6a3c2371a222b241978d091a7225046a18d4588be124c1ca83bd15a1342618481c51a11350e18481c513a20fac684c413092e2b441de84bc8a3300a40128519047a3424699c2711a4f349c4d24519805600a4012800500062acc121807705c62b5428c82710a660f844d349b18f86231a1f4c53307c324f4500435b905223ca130c23705d209841ad83e107cf1edc56a43e1834626c41f083e7023a03dc69943e58a2a18742cf878a86b709840d182e913620fa41f083e707ca08dc08e80f700a62aec0148027000600045598ae90486266c4ce899f124a24a4496897b12ae25b40aa807902061b442e88d330f56350c57a8d1115920d6c4e08941145229f46974d438f561eec5788ae50e761e8c3d2884b10ca141c57e8d418c3a34de4828a2d15222aaa699c029004e009413889a3134a24dc49d89c3152634da696c3c9119134563df8ad493ef2a244fb426183460ba44d883e907c20f9c11b811d01ee01540298abb0006000455982611a2a05546968add0ba234cc69c8941145229f469d807912aa24944d682991a7f1cbc45a4d3d95aa14442994d3b8ba21b4428a861c9a7300a401389c1151634de1ad8ac91a22230c57a4d358762345a699c2e91a63000c55982431a262662697c61d0a0e1e9439288b49a5b0ba40008ab30c2e040c68989669a57172c2fc4d2993fe349e49d8a93118534964a08d239516230a690c8651149347e4618d1d998e270a68dc921136e0c4a683c02b004a341a68cc5cb15b1345e22484bc9a2b0ba44bc8d1392423422688c33b076e0e4a687c64b1a1b1f1c4634d0b889223ca684c9b700aa2aec24d83129a0f14cc2c985369363015402980030002054c14b897f14ee26c2682c32f08420d72681c9c11a032a9c52d4cff8b0e01ba67ec4eb0ebd33ee393875c99f3195c4654cf781ca183a67ac44500dd33ce46f85cb116933462be8cd099e3176c323863c99df1de43bb8589106e01ba676c7790eee162427e4cdd8b663372675c2ab101133a612487cb0f49339e18288670119339642e880899c7287c52885f90ebe0314102837899c31ca440687ec99bf2a9c5334cdd860a023266dc7290fe933662bf8cd7859e01ba66ac4871215334e52d8aa7134133462bf88f0999f1224243808c999b1d0445e4ccb90d62422664ca51198f2a7c5464cc594f62982643cc870019330e102877a9983102c0e0868e997f05a43474cbd89ca1d6a65dc93b14a932e627585f4996f187c2fb8cad995a28a265ac58b100132ce37e86fb011932c63a188bc995f24dc50f85f6995b250450e4cab8f56231a654c00d04263252653c6bb00dd3296221882e9947200c40482db0afe01ba650c82f11e5327e4aa894980b624944a44c9d923e003264dc7490ab6201a64cc0d5192f003464ac05b123e2a5c4a34c93801a285454b891e991f323c4a94c91940a323e54b8a14905f20c4417806e991b156437d868a99170cf4219840a991322e463c4c8780f2248c54c8954990b255403c4c8392722a82640ca7d154e2a2a63fc4d1099a200263ec5e50bce008263dc10d0c7d31e612787a498ef31ac62887ad18b5) (ReplayFast.packedGroup 6 0x14c55d8001039626144c3898d12422494498895312f228fc558815302aa174448e847b15fa1b4c3c08af51b662be40148daf1b5634145644db38052009c6cc8ac9065e36ca3c0c47b15fa1e0448a8af88f03071423d8afd08be00a401387811b332af455a847708f20234011844906760ec425e837307260b440f88273045e0ca412c88330b821f04673889c923b2b440148027123a2bd41de8da1096e2b242098daf06c9247648e8af91b3236d648a8afc923b1744568805700a62aec0148027156623946db8ac9065e36d41b089c11392250449e8a29146a28946d686ab123a1b4c233866d0c3a166403c491d91ca24726dbc449076212da6dac5d11b322bf43698029004e24b43c0cac9065e0d844e089c3128224dc5148a7d154a2a3430e88b5120a230c28387250f02212c3d587a115d136ce6d783609b63099c5624da586860e4224dc241000604740a380f70052009c6d28af509362be46d58ac91b5e10ac1b24daf805200944e189c9126e24f44d18a251b5a2b6432888cb118e0f043d5826d158936b601580271b45126e07b8029004e126c6d58ac906c20d94196832f08262b3466bcabd0046335a6d5c02b0052009c0128d11076e232c46486510f562b6456a85c90bf2287c49b89a313fa09b46d4c533158a14441278ae89b4b369455e8ab512322bf42458da7891a02343788ccb15e136961208147023a000c6cc8afd12322bd407b8da1159200a4013849b06ca0d842098415065a102c566449b8056009c4e4893d144a126c56283c11196194456c8da38b9217e224dc9c3126e268c01480250936099a6d0c33b076e0e426cfc9c704da367649d89a49b3722d44e08aa714f9366655e8ab51b2f243448586f10de602344368af09b2b1bd42ac86949b2710e41a1840a9b231bb44864d8f89ea182a6c6c83f00dd361e3e58d7787a623226bac10312ce24844c281ca9ae721944854d718d9223c2655ca8d14172a7c54e424195ba090457a8003023a068c02980011566040c4b4892512f6054c5058cab1589359e1de8ab500460cec688892d0602096400d81f106e60ddc22380f11a9b191c4654cab8052009c012864b1a862b241978361138624dc4d18cab04d9350e1db88ca9a5f192c37687210c7a19042f285a50a4934ae01580271a55282e1e089f98c96232a4cfc6470f07176c31f424195ba000c08e81a301ee014c0008ab30206259c4b48921124a26144bd815504821e0c574492d86760ec41c847878bb61914376863c8f07014c55d8d870395090656e82410f062b12120c05315761e1c45981cb048235ec461478780a62aec3c381ca92530c9425d47879af62ad4011899f1186091c545824118fa250445785cb14b62b643c786451acd1e0e3da866980520094177cd2704d9098637c8642848300ac0138a8d126e287c2fc8ad90bb619146bb863c80ef0c9425e4003823a068c07b826105de24a43c18077115a22ac3d58ac5046e014c0158029004e000c0008ab31ade2b241b089c11392250449e8a29144a17e456c86690c3a141c3c3824115d2266c3d289250e8625ec57688e102a519a60a386cf0cd22b843c2c5dd1a851e0e562823708be0e541dc849515a101de07b81a3023a098417789290f562b1403b8af50c370f04464407781ee09845628077065a08dc6b7839707262b241dc832f15a22b342428d7480ef03dc0d1811d04c20bbc49487ab158a08dc0d180f700a62aec0148027000600045598d6f15920d844e0894113a228a45338a7d154a01dc1208ae91332266c4908925130a25ec0a981550ba234bc3688d4503960ba420a83ea80ef068c55e8ab500ae014c002800300022acc3c18785116a2bc42e8861b15c20554482897b12fe2bf4492892d1336282c11f807705be0ba42a28cb30fea242442f8aec92532b1411b81c5028e2af455a8029004e27e457a83c11a220e4c1ca8ac9065a22ec1a18d4d08be2b346b88365138624dc4fe8d7315d224a446e88e111c62bf45768ae1091632cc6c5c55b0d2935ce01580250f963224283853315a935c655e80230826108420a8af915a223cc47a84bd0b160c7c4cec6c700dd24a60298abb0052009c001800115660d944e0894113a228a41f582e9047e266c4ce8925125225ec4ab81551a7601e24fccac5046e267c4618a8d126e270c4fc4d438d5a1a3a4fcc32d0052009c6b7839315920ee46a149cb927e272a4cfcd711ade2b22177c261158a08dc08e81a301ee014c0018001156635cc3d5810312d225b46b78925125a2b244bd899f02a6055411f8241065e238c17782e91af62bd46a589c1128227444fc4d898c96231a6c3c91915fa36165788d838dda360643289089aff1c04436808c9afb20cc4534d7b8f662b526bcc44b00dd35de3768d7592322bf26b9c261158a08dc08e81a301ee014c00180011566040c4b4896d124a24b44bd899f02a6055411f88e305de0ba46b78ac9065e35c457a8d4b138225044e883eb082a2b446b685189ae300a401388c3151a2a7c4e183609adf0cec1d983929adb1f4c5784d6b8bf235a649e8a249acf141c31f4d658ebe358e2fc8d6194aa29ec5114d5f944a357652589c89ab72a7c50f4d59879a23326abccbb138d35565538aa49aa734045454d4f9992230a68dc6f70c85344e287878a89271c9c3af43e793fe29ec5494261846e)) (q (ReplayFast.packedGroup 6 0x27ea001c025004e03dc4bc800301fa125c66b8ad1077a36945668d310252280456483bd1b4a2b3419788c90f5600a4013802506c227044e18941126e27444d189fd1562375c11b8ac5072a09c422f8d0907d928064bc80f701fa125c66b8ad1077a23243d580250052344411b8d6d158a09b44d3893d140234f2698c029004e25c44b989371276270c4d289ff1b5234c266bc029004e194456c8dab159236b45118a25127624f452a89c906ca0d84209842b082a0cb44588af9159a2af401580290046335c47988f50316202c2c5806f0ec220fc5724d078ca22b6224bcd07092e36c26a2ca2713960d9224bc1c51a862b240158029004e009446588c707821eac56a8ac5092e09c44d189a7126e24f44e18a1f14020d9429b842b0b722be439186970d8217f456c44978f5600a4013849706ca2bc44e387c70f9a24ec5748ae514aa124a683cdb1004a009c0948973127627fc4d2802b0052232c46383c10f562b545628d070a6609b4138830d0a223512695c8b9100525e607b8add12f2192c6958afd11b62b8451fc5e31b7d25e656e80f712f20e644648d6715920e8451f4d67873223246e68ad1022e2bc43e987c71acd25e656e864b12f1379649d8a550ec1378e23784b692f325e46d8cd4915a125e607b800312f22b72695cabd156a1bb432088c7121a242466e8797036634ba4bccdb115b2231c3d58ad51a5600ac0138025143a287c4a08937146a25c44fe81290a6614dc0e285070b72190431f87230d9e1b8c2e3869712f136c62ed8cf10c7e16c43c38afd118e2ad46d84dd5899614923cfc79f117934ae01580271a55374621f88f89b9305a42084db5906a01ba641c44911e926a649f89a892f319bc57040579ac633f2001c003034603dc02b897915e9124e0158029092525e66418ad112f20e641d683a5158a2b2419d8abd156a008c4968d6f08ee11ec23c8afd011a24545788af9064a11246cc85c106e6076413a822500de20e44534ce7906a229a4bccc8315a2051c0138025025225c44b989371276270c4d28dc9158a339c5648d4b1ba22b3420989791baa36d2673c3b106762af455a8029004a24b41c9847708f208dc046826d04ce1eac3da830915d22bc42e08ce7114937260128027025225d449e8a9512e224dc4e180291b922b246a58dd106c22b34209832d1bbf11bc2054dcb907236e26e4cd6f1186093c6bdcd7b15d1369e23d892c9907051c0148027004a0eac094897112ea24dc49e89c3152a246457e88c31a2a2b146418ac91236352c6e8836115f22b34209832d19ad320e19d8abd156a35bc1d9824b1b4e0e421f4c399005600941ce83a715922b14688824f11922ba43d58ad51bbe14441efc3e914c504766418a2080af03dc001805707be0e6408b8dcd15a237244a08a5b023a372c5644de18e4e1e2a08ec0f7067634446d08d4308ee23246ef811d156a008c3bf8259003607c41b98377088e19440784ddf8f5608dc12787d115d22b545728ddd8a22376e393878e9b930e646e44dd7926223226e4c9fb11921eac69ec11d0056009469e49318f5600ac0128d871a7a2ba21efc029004e00940948973127626944ff8da91592374420983df15fa375c56883bd08f612d41ca8309046e24c446443df804a009c0948973127626944ff8da9159237444b88937138600a46e48ad1077a369456683df06c136962378da49bb3093c3d14da9805600a40128d11076e08dc46487ab04da36a456a4dd7828e104c6ea8acd082a36ac5644dd5868612142054dc9828e245c57c8dc9159a36ac56484151ba136ae68882371b5537261a18cd7082610fc6e88ac892f736ec4d140578006068c07b805300022acc56e810312ce25a44908925142a25ec0a98dc9157a2ad4011805707320eb41d283ab158a2b245688d6f048e092c19d892d18fa11ec23c8afd011a245457c8af108921bac2e0832506e6190c13a849b8b66229202bc027004a04a44b88973126e24ec4e18a1f13fe352c564849b15a224b423d8afd122a015c57c449b92322bf40a3849a9ba721e44844057957a2ad402b8abb00560094011833b125a0ec4224839308ee11e41b9808d03e2163c3758c7d0b76190c283852f15a934c66988ac89b970e846e54dd18052009c012812906ca370c4b84d7f921635fc4864dc995ea014c0d180011566040c4b4892512f6054c56e80031b920e644fc4dcf860202326e6c399074e372e6b68ac49b93009c012812912e224dc4e18d4b1592371e3258d4292f30154029800102a625e449089db086137161e488ca9b872a7c4e14dc18f66230a695c5f91a56171c5708dbf8dc618f26b6cd6d119136f64fe8dbb953e29426dcc83b00dd36de54a8db3949625d26d8c91715f22bc43e386c10a4a132c3054daf909a1e4a547c939151d32ce54b89788f031a5c20988f4893700ac01386ed0f0e2b6469585f90bfa2b842e386970d1d090619e840a823b2ba43e38af08007068c0a380f7023a000c120849b15a21e04659847b08de364e57e88dd159932ce55e8ab51b262be446a88d711a22b845668afd06861044486839705f632ca6c9cabd156a364c56688dd11c2238c57e8aed15c2242c486887719652ac60158029004a23243d5826d15aa2b1429985111b0e2ba251fcd6d158926362a484dc926309dc6d8491d8f8e09623c0cad1038a) (ReplayFast.packedGroup 6 0x251c4c9805b042a39de067835e9ceb1a5c5b085f50b961ac45b44e6d8f5e2d726d1c0d31b4539a6528820516ea1ca43ad8b5d09d62d847348b7d1cda39c45a88e73874a194c5a44e718732027404d833b06ee0dcc0758b4907562d6425d844908f62e04737c915170939b65ba8729040a2d742758b611cd22df404e809911862a2c4a08a5b1cde0a0c11b8e6c9cdf2dd4394820516ba13ac5b08e6916fa230c545894114b6138c7378e711cdb39b43c74e71909a2e14428884b03c2096c4e989c316062af41d983b9047e242c5a88b591336117c242892516aa248c470832f082a0fb400680a506bd39be3c58e6d8a2239ae3228b649cd3027404c87d307820a32733c39f065e10541ae4e65865e2d52731c205101633ea690c09f013a3482730c8a316f1397e43288a29cbb251c02d4e5b90ca2de2724c09f013a1eac7244e598d9e241272bc5c901a617da72ac7b91ca713ac3ad4e519ac61d6a727cb5d0f662de46908b70993b248464e4e4d8a221872722c09d0136230c48d891507323912723ce471529392e4058e49914e2de271bc7ab013a38da723cd690bed39165ac8e43970a390623d84ba9c7f027404d891b16b223b448a841308422e1425c847516a938f6069835e9c77234c04e809b0e522034275875b14a2294c49b8939151a2a84476891b08262d6471cc8c3073212f271bcdf716f138d6275875b1c6735842fa4d958bc63652718c5250c8519f645e84d91c1e19f44784e2f85220a54337866d029a05442a1853d192d38b66ab875c940b2a5c5024457899a15ec281445588ae01a422a4e2b83e20e1c1bb4e298bba1a3a6b8ce271af220e46b84e2791ea23cc3658dca9c4b1c9c3948c5d10ba3192673c5c319cd388e1dc8e21849e0a2a6bcc44d1af1387e2c285810ee938762f185db0d99386e43482530f4538661dc838e9c2b385470bc6c5107a23c270acd8d1c21384e0ec86c70e39384647888f30d8e35e2707ccd10ab93836484890d08fe33726b3c5211acd382e2c5806f0d8e211a704c58709f9381e2f2851f0f42190c434886702260232702c64b1861380e3258c0a9c03161c2814dff90d222926fec09b013e2d9432587209bf721945b84df9807e010c3218b249bef017c030809f108e229a6f2cde518a137be6f5883d107e37ba6fac7ab006200cc56b87b70f7a2bac5738df38e761de26f8cdeb107620e46f7ca6700de37b622688f49bd723c4479844b14cd37a61d08de7808a04a26f2cc150f7a2ee26ebcca718221ef45da4ca78f5e1ec45d54a678d7a329a332c8ed153625045338a7d0fda199445a4dcd88f624326dfc3d103b6050a6dcc44906e91e0e3248782998f331c4614db18dd61c626d5c7c9114d36a60c8858b1b71366619284b49b2f0c6c4524d9388be0e426c2c247072535ee53d89fe9aeb08946b6c33b06ed359e43387a09a9709541c94d3d95da20345724d319ab62a3268ac93d1529342616b806e9a0f0f0c4654cd7879e232a1efc3df0f15334e6ad85fc98fb0e644644ac59282296c3c74ab590be2422516ca91145927863c78cd304d92776656861c92f32a9c51444939a02293a029c49315d1000e07b800315ea014c1d283ab15922b446d3897915f9124e2498ae48a5f246c297446b80f211ac4ac8a7713c125e648a852f95e225e457c44998b721c7a029c52f00062bd407e8abd156a1264568805315fa11ec6cb40558b7a1632029c05500a62aec0148027004a24545788af912f22b245628ad91b5a287c5128937127a25c44e4812906ca352c0e58431130e2a644ee4ac5958a2be224cc52f00062bd40148027004a246c57c8af112f22b245628ad91b5a287c5128937127a25c44e4849902512b164bc8ac9005600a401386c111ea23c4209880b1066208c1b28ae515da271c3948de492f32af401189790d8a1b1c0378ab390762ac622788f292f32af401188f511e211442278ab092bb14443c546698e7a22f2297c0f700062bd456e895d0a5e2b441d280531576009c0128001156619a449b8971025206746ba46698052009c4e18d4b06c22b341968da508de0ee41cb8ac5046e3454334452f874a009c01289190a5d25760018af512ba2b4407b8ac915ba24b423d8afd157a2ad423c8477011a0cec1d88393004625e41d68ac5048e31f448a8af115f2170419284490dd60dcc321827519ba22924bcc00315ea257456880f715922b74496847b15fa009c012891519ae2be409481c51b3125760018af507562b7407b8027004a341c297cafd12f204a40e2852f12b9341e001891915e914be3c38ad90dda00ac0138025151a2a4c49b893b143e27fc2974077878a01da66bc02b004e25c449b8a1f122a2bc457c844919ae2b642fe869711e9335e55e80230bb61914360860f11f603b46e54ab1907201ba4bcc975127a2a544aec8c31b0a35ea297c5f90bfa2b542e386970c861c7c28385b90a5d24d663e88bc92630cf42198372892f29241f4c079126a2572001c0f712f203f400183e91592125c1cc839d074224c4568449787d22b244568029004e0d8424b89c9127a28946d68d0687d336841db8dab07d22b446d2847b1b2524c6562802b005223244988d870f561f444fe8ae915ca24dc3938a510ebd000e4bc80030732232c3288ad911921eac6d68a1f126e27f469e4a0188420fb24e8ca5b154e))) (q (q (ReplayFast.packedGroup 6 0x11244238e891d231f1c5bc4e89813e027403f807d16f2228c23d88869cd7027404c828d1cd31f4c5bc4e49876e3a6a4aac7bb16992486050893714ba2a344908b59040a2dd4394809d013225545b887ad11860e641d583a916922d34141864d046e2d945ae8e438a221e3a4aace4311860e641d489549c871eac5bc8d211c7324645c2495592aa2d326c1cd8316f1255604e8099049e0a0a490c20516ea24844aa8b4d0e520ee404e809b01320a0c14682370f56230c25e844916a239f45c2824f16e22696426878c92ab027404d82110f762d442248e3892470ec425e4921840a2dd4394874f00c2017c5c0884712422d34724809f013a0264461839905060a345bc82370f92228c5b8884b0f19248604e809b0f76230c1cc89151c8502867348b4d04222d44491895516ea39a45a68e8916fa39ac0508923124208445a8836f06ce1eec1cc88c3151625045148a51040a1ca404f809b00fa2c1402f8ac112362e0421f82b112322e14360871f11e22d7436786e710162da43ad85d109be18743098511116e17842ef8b710042095410149758f1a2dc2490ce69169a248c1088b5112420ed45a449219cd22d341088b51040a3a8c7448b7d1cd639a45a687bb12460e644618a95127a25d4549893b13fe08445a88209041e29445ba872916062af404780c51d2203ec1d88b59134a04a40e48b5d1d56003448f8921128e016c4078ead89d21d6a755c4e30a1214ca4d2ce69134a2d3274bc5d319393a461cc8c95824a26960228b5c92ab0ec45ac49239cd22d341088b51040a3a6c0508e6b1d122df47348b4d153a29fc5ba84131d22248c5c088d3124b203447649238f7608141088b510c2e3aac5a483ad11862a5449e8975152624ec4ff89a504121ca45818abd011e01ec5828449087e2d645aa88e11d2e2d74022833b06ee03140728129024a04540ce8c950a12143400689230726249411b895504de0c3403c4c95808a1eec29985350ada3252748ce69169a08445a88e6b01423a245be87bb14fe29445ba87290d2e338c224843f16b22d541d488e111862a5449e89751d2e3a447544eab81d635b2748c69704222d4410284df0ae63a4406280eb192a2d2274bc5d5066e22d2748c3771176184a671c74f013e027404d806100be2e04423891b122a2d645c28b790e3e12ec48388a2992b0eb41088b510412083c5818abd011e11245ac8b5d008a138c094800d03923252050ce6b1cd22d341088b5114fe287c1028b7516c2028474884eb16b902865ba8a1f14fe39a45a6820f041208445a88e891cd629445be87bb16c23a6439485c91d0208145818abd011e01fc030805d15820ed45a48e930d2e3a5c1bc8ce301e2139400e80a1017202d4006855f123e24844a3805b0d3a3a963498b689d273a6474985f709ca3a2a74bcb7514a239a45a6821116a23a245be87bb1cd61ca453f8b610b923a6474b8b81087e2d5447088b5066e11245ac86971d4a3aa63ad8ea7901623c2752c6970412083c5818abd013e026c04784e5001a247c490894700b61a745b489190e3e1b9c5c24e9796c21ca47534e6b9cd22d341088b5116ca3a5c1da8e8916fa29445ba87291cd62d847528b811d4f20347504ea594a239a45a68211041e08247448b651d2e39ac5b08b4916fa1eec5a88a1f16ea1ca4752836f16ba39542758e9310161a5c47c4ea594a23a247348b4d040a0844107820916ca3a5c7358b6116a2287c5a48b4d16fa1eec5ba87290e9e027c04e809b00fa01ec5ae8e5509d6202c7498b790d2e1c7c7518e4b114618bc3768367089210fc3ec848f0f320e5a751c33b06f13a8672a8b5c9d2f3a5c3268b489d3f17342e78c969d2f39a45a68e8916fa294450f8b750c8a3a5a74ec0c51ad93a6e19d83729d2f1eec1088b510412083c1028b611d323a5c5828ac1018a3a2c1bb84bf067e0d040104e998e52203c276875a9d2f027c04d8b5d09d617f42fc86970b961c7c3718b689d271ca43ad85fd0bea203c74b4e899cd22d341088b510412083c53f8a51143e08145ba87291d120edc7498b650c9e191c5ae8b4916c21ef43ad880b101a203c5c088f10d2e17f42fa8e978b9a3a2a749cb751d222d845ae87bd1d253a563e388c89d272dd4394875b101620345c088f10d6e18145b483770ba23a02748c7290b923a042fc80c506ed392e04f809d1c953a3e6908b789d133a245ae4e8d876e0dda745cb03157a023c06480d1192d3a262758e878ca22d82742c1fd04b13a0e3e38d209d030cb419e88b511c22d5273fc48516a939e63238b5d09d62d8273ac09f013a202c4534e699cd22de2738ca991245327e64f80789cd308147348b71013a02643e4824f050d39a67348b789cdb1fd43f7856b0a8939a63bf820516ea1ca404f809d013201fc03e8e6d1cd2202c4068811101e1d6445188a71702212c44387d316fa23cc4788e75050608dc3c68a5b12822a2c4618e791cfa2d442248b5907562d24738864d16c217245b24e7d813a026c1cf8e4116b139e634b8a7f143e08142fa8b610d6e2da473888df16a20d3c45a4e7588262df45ae8a1f1cda096c53f89c30e520e6413c88c31516250452d878d0f160784288850b16ca39d435b864916d22d2446f8e79116a39ec1d98b509cf70cb41978b55090a0e5c317890c9cf32c0c55e808f11661764006891f1242) (ReplayFast.packedGroup 6 0x187c768c97915153b1e5b088bb1d8e0e6404d80991da22d2409e80c51d963adc66b83cb143e2df45a68ed9926e2a345ae8ed78f7e230a768cb6111763b1c4798ed11d6e03140698b5106f2017c56083b3045e3b4e4198b789da32d8445d8ec70d9e3b4450e89411452027404d890b0972102c5ac8b551db22d4420a8ed29da328744a08a290d9e241c45b8b610b92187428383830f523b42763c09f013a026c04c88cb097a050c5be8b5916920eac7308eb7143e24dc54683911186241c3d58e93914a2de2730c0c501a60dd45a847558cee3b54030805d0e0a1b3403d807f0e063b145b488bb116e2d845b286cf0d2e23bc7308ec716923b3c1c8890b109601fc33e8ed71452250450e87551cae2d423aaca2b126e28dc2e48b03157a023c03e805f087e0db45aa82ad11c6201c5ba8e2f11c628ac49b8a7f14d228a44a08a4f143a17d426f877b16da1ca467987ef066a1d544088e929daf242c209807d160a3b4c76b8b509db301f45828ed7872e0ecc72d82589da717240698eb71abe3b4a76ac07b00ba03040b64ed380fa017c1cc835f065e18745aa8411055e21bc768cec316e13b3e03d8b05017a0452763c8b716c22d942e4809b01322c1402f8ac11d8e3b2c09e814501ee02f41cc8021077e0f0c267822d16fa1dec5ae8b6d0c3e1ee468aca311a2a230a763cb65013602647638ecd876a0512763c5c9013602640628ec69cc3027c04e89071cc13b1e75b836f143a050c4a080f71d8d3b2e02e8ac1017203ca764c9411d8f28a430f4ec5803e006c33b86ed0bd9392e04f809d10be208c4514d2196ea1ca405083fd1c961d74527894114b63a1c04f809d1a4222945b8884b0f163b0e2888b5c9d0f0ff475d80a116ea1ca45c288d90cae19445a48b5d16c2034c2e484eb19fa2d445278a55128224ec5148aa5144617d434b8b79013e027404d88a50e3e212c3678e75920a187c22f80f71b413256209835c87fb02845ba872907fa2e145bc8e7516ba1d742498c9494a31b9c38f43fd81422dd439483fd16ba33f474343fd949e25045bc87c716ba2dc452885c70b9217445b083fd16d13b062e485f49d7f07dc45e4ebd90961e2a4f4c3c113d13aee4908b5c87fb19545a48b5d025a02843a78b7500f6018402f805d15823aec42386b70c2623d427f84cd09a2007434988bd07fa05aa75dc729013e027445388a30fa61f1c4258b4d16e20114288878b14b625044fd8a4f0a661d7426f880d0c261adc5c04e75813e027403f807d1016392c3e38887114529462888b750e5228a452d861d0f161b3c425890892432dd405089211d0d27a604e80991c4124e61e0839292431ca449c412d81422dd439480c5025a2d243298b611242193c5b28b5d1273172427585f9144624ec52a87611cea33f2490cb75014204b45a4865316c203143948b7d0c9a2d945ae85c90f7213ac02b412d818a02845ba8729124224e44f48a51025a2df275cc3cd11913ade2e485f69c6f25745b84a5197021d3c5ba8729013a026c48d8e3716b21d7425e8a510732331a75aca8d1185251e02d8545140a251a759ccc90eb927a63a78117124227a4030805f00ba2b0447988f5108a181407a80f10036007405c83411d6622f2640c8b51902230a759c74d10ca3ac63828908992b1eac3e38c9516e127a65ba80a112721ca449089e89d5f09543d44ea584aa1e92751c7bd16b927a64f48b691d131ac447a49e9813e026c03f807b0cb627a430286450e061c7a4f4c0c5025a2df45b085cb13d22d72096c64b025a2d924e1c55f0d2924e6490880b16ea20344798b809243045c0628b750e52027c04e805d158224845be8939101620345c08b7913860dc41b784491d122d647518a8b151a250449b8a5b143e24645c288f111461a5c302884b10ca2d840788b710bee02e4059878b0b92172c2838b651a362da24e1c93912422df420980c501422d441d28365138624dc54688c31ceb2de43d58e74927324845be8413018a02845ba872912722d441d28365138e24ec52a8ce38eba1ee45ae493988262dd4394837106de3a243ae8a5114a624dc49c8a8d15423a8c6718b810d2e234c4764ea388922d641d588c29d13027404c87ab0f760a345a649e99caa13ac6b14921822e03140508b750e5201fc030805d158224845b286471cf22d8407a80f106d6006c00e80b9016a157c4f4876114aa24ec51185f90bfa172c34b8ea493d31d3c04f809d10162de445387c71d11248608b874f013e027402e8ac1124227a44058b79114e23c43e3860501ea03c41b5801b003a02e4744c74d117927a606280a116ea1ca4096493f927e27a2735ce9116e132562888975909a1e2a490c0c501422dd43948b81101a04b63288b5d16c217242758d630ec102865ba80a1126e25c452e892116fa3a24751812c923b0474476412d8e5208147358b4d04222d4404f809d1d5e03143258b65123a2d2432a812d16c22d742e484eb0f7a17e4511893b14aa1d6c4058d1116f208dc45188c910961e644ba491d96b22d3475780c500fa2c1402e8ac1022e0e9c64a80f71a22232432880f116f2006c48e4eaf840a35b2751c92116fa3a8c755c3b716a13a8e1088e9b87822d32744c92116fa3a241e983c9169a08445a84e8992422df4464820512422df47358b4d04222d443a7809d0136018402f84bd0976)) (q (ReplayFast.packedGroup 6 0x2e1476e8e369c9f1ca43ae4e3792122d842e8809b01323c6c5ae8e8f1e3e0e645bc88651c6e2dc452e8a610a222a7c53d8a1f145e3adc72786209e3f2d7474788c3152629ec5308e3716f1255e4ab80789e3722fc30b86589dbb2da44aa86d3170a19dc04f809d0d822d745c08f1b12362de45ac8edd1bf71eac6fd4edd91862a4c53d8a6108f6243c71bc84b10ca3c2c71b4d7d8a2218824aacb690ba235f45c28edd123224545bc8b5917021b045b088bf0c2e1a5c5ae865912aa2a345458a9f154e287c51485f50c3a137c275851116da2dc439d88331e1f1f043ba4edd9afa2e1404f809d01361a5c1cc8ed90d822d845ae891916f22d6425e88ef0892229c5a883a3169a1f3c3e48edc9a6b0eac1d28b591a6a2d42727c0c501ee04ea6bec09f013a35f478787ab1c9d37ee45287b31bf53c767328b789afb2da42e886771e3624245bc8d7d16b93c6e5c0891b1d9a2d62787cb690ba219dc4618a8b154e28a430e8f0f1702246c5bc8b5916ba14445b88f1990ca244623d89109e1f19dc5ae85d11e1d3c5603c895914ee25b40804f0f92122de46bec84b013e02744328f0b16e2144430e8a2f14f629843c587ab0f5e35f2732c09f013a1eac7324f079096228a765c33b11793a4e41988a29d1f1eac3d98e8f16e138fe00e8169138525061de84ba9277121448546779e0e2e0478a8f0f16ca19dc3678697013a026c02f805d12762df448d8b5916f21ab45b485d111aa3a4c71f8941145228d4337814708f612e430f80f71d960ec422d4ecb80fa017c1a1890b0822217c1cb81f9055d38fe1cc809f013a2a2c54d8ecb16a238fc40588a71e2f1eac4614ecb87320f147654f0b90ca217c5b8872f16e924ee33b893b1d7b1944465493b8cee194433b88c70f563c3c5b286cf0d5a2da42e88d4307822d445a68b790f8e1f345b88b5d16da1444393861d145228bc4a0893b149e298475e8f0a9e2b3c3c33b807f00f61ab43814f1381d60512787c6ed170a3c1c5c08edf0cee191c78788ca9e2311bc5aa4f0f8dda2e147838b811e1b0ef448b8b589e17027c04e88c70f561f1c45187cd16e2202c65b8b6c9e130f0c0a14f078d8219da782c72f0f153c0e1a184089e03117c4854eff8a0e3af277ec0c51df91e0e08687829dfb137c3084efb9cd622f265bc21119f519de33b86ed196d3be6108875e9def193c66b4ef5813e02744524ef3813e02743e388a49dcf1f0c4424ee190161d6a734c0d306c132de33b8b610d2e1c143718b690b963b845be88cb118e3b9c6a18b511c7232dc7348b4c996f2dc45b687270f5608445ae84eb19fa295449d8a230bf6034c65b4ef19556297e5488a5e9dcf3a444634ee384220d746ab8cfc9dc32e1433b86e316d2236c5b085cb0e0a3b843678ee716a224647718b589ddf208c5bc4eed90ba2de24aac09f013a026c46187ab16f2229c4778833097a2db41e889549afb35f45b64ee38d2e027c04e809b1dc63bb45a480d31c8e17dc3d58a1d12822a945bc88a7114a23bc42584b908be2412776c09b01323bae08683bb0285391e0698e4711853b8e04d809907320e947714ee98e862002773cee1170a34d4772c91916b13b8e5a4810d028534d604e809b1a693b8633b806100ba1b8c3664edf922a2df273ec3991cf93b765b6893716e13b1e02f8ac103ea08b275dc3bd1d27027404d8e409cd7006c00e874c995b11ec485493d94562a7c53f43fd8f560ff249bc5c90a2213ac30e8cad0be91d563d587b111922de45a68e4b07ae0f3475d8b4901a62d4233bc67716c22d942e486cf0d2e026c04c87050eaa39ac49e8b7d16b23b1c7498a8b151a250449b8a29143e187475b85f5018a04f45a48b5d01a614442758b5116e22db476dc33b0e7622f2749c91912362e147498b809d8f026c04c83990756050c5a44e93813e027446187ab16f2399645288a710ca20cc5b887ad16d924f65b08b651cd62df43aa8697013a026c030805d1d8e2d2476d8edd0dce3b3436688c31d262d440698eb7144a24f423d89c90972104c21c8e6506bd3a4e3d5809f013a026c22484b9120e3a4a76ec07f00f62e1438186b11db13b6e04e809b151a24dc50f8eb701a62d441d88da7097a2e142248ed9922a2e02766c09d01360e647204ec7813602640a1813d07a20e640628b4d1d6e3b6450f4e6b91962d945b086cf0d2e39ac65b4ec58b921f0c5ae8b710a2227764ee8eb69cd7350c5a885c901a63adc50e89411452231c735861c9d8708441b24e6b9d8639aa71cc7cd16f132de1e18b488eab03dc5b08b650b921b3c34b809f013a026c04c8ec516a232dc5be861f0eaa28a406280d312822d2454581450732230c3d58b5d0f7e1ecc5a68b7916e20f444528b5910ca38e265bcb610d2e1b3c7628b5101ee2d942e48ec71692034c65b4ec78136026402e8ac1020a0f0c07981449d8b3b147638d4316f93b1e07b8b650b92187c5148941143a2a2c2fa8ec7068204145a48ecd16ba13ac5b6837704522d3476ac3ad1dad3b361cc83b31d97230c5a687bf16b93b1e04d809900f62c1476681149d8b03dc5b280c50eab172465b467796c22d942e486cf0d2e026c04c807f00f6018402e86770d9a1c0c76287051daa1d5476380f71d9e2d7476583b5028a031465b4ecb96c2172404d80991d9605141cc83bf07862d345be87bf1186) (q (ReplayFast.packedGroup 6 0x208c47a869714aa343446387ab0fa62224484890b0dee1bfc3808f39091602345988b1d16522c3459a8b2d1642084439785cb1e853ce62ed8e271a5f00bc01986109973172c65c46039d0a21b4435885f14aa185c79f86030dee178c35d890d1bf202340dc81bd0d2a190c269855e8c073cfc4778f3914aa3a14435886d1d76217c43284131e8e019416b844b1a5e00645988b350e5e3d2459687cd1e82231c3018e089e93329c4cf4d2f811a1c0448681b3037a34ba4cfc03f00862c6458e899f16193d1e79f88ef032e1a5c79c8e8510da21ac42f8865069a29542298dcd0e02023400b8ab916622c745948b0d166a08b46bc8d710f6e1cbc2c38b210b963d045968f4584223d0e2758a9c9e831f343be4f3f9d0a23c44448d889e731f4c6c44f258bc61a3a75dc32d065e3ce2742c6ed1211267e1cd8ee3133e2c8273dc5db0c8e183a73cc4eb19e61d6c65d8a8294ab185c02e805f013a027c5308a291c9623c447a8b6d082639ec5aa8a5512123bcc45287d31cf23aec2294e7980fa2c146a188c50c5e189c19d83931d0a22f252ac80b16ea1ca444488c9118e0e6473c80a10ec2295453d89c71d163aaa73dc61714c223d420988f1101628a45b68e4b16ea1ca421f8b511276222446488c70732191c3278e7901422d845a48b5d0ec2034c73d8a5913960d7a73dc32f11620cb4425886510d621b479c8a6111e228a473d8b7110162db411b84eb0f5e3c943c64f399e723cf401f8041143d3cf60468ccf1e793ce658a8f389e7b1c044864f2b84223cac65b4f3b837a190a79cc08d1e6f1c0479ac48d12193cce347869109b2157a798c7270e523162797c1890d253cb64bd826c92a72a5c4a94f2b9aae0d72794c4cd0abd3c9e3c58f2589261d6a776c02f0326372a49ec8b5127a187276fc02f0066184a748c67716e23a447228b8105763b7a748ce9117093a6e2838a5a9d2336045bc4e8b865e0d7254ec5f51ac21d7a52dc0f70c41287e24283968eab04ec5a443fd8eaa348215dc3690d620da43568b8114c20ff433b809f01361a5c5b087210cae2d245ae8b7916e217242888a5b16da027c04e87cd114e2294405882110962dd439788c905762a7c52e878b0f6e3a6a15dc8d3143e2a745348a7f0bea17dc47687ef116a139c27081eb05763a2a52dc09f013a1c9c27587af0bea287450f8aa7153e296c4fe878b0a66212c0228b79169a1f4c452440786860e5a1feca610cee0ff41b48e910c2e01f402f8b0500fe3bb4203411d823a17d2510ca911441101e3a187a10a46007c2f4855b10121a54156840711790ff674883fc9e1b35843ad43fd87fa231a77cc34311790ff653083fd1c8a3be45bc4a539522294a77cc8c91702027c04e88a510ca3c345c243fd8f860ff45b64e3b870a232a6fece3b155929865308b7d0cee37f276cc7270f623be2530cb6514c22e147228ed89e470de45a84e458d620da271dccc50f1529861b486b114c1351e28380f70c8529865c0836916f2178c33b807f00c21a5c3568b61121a242442588651e16217c5ae8b7116ea1ecc71d8e4516da2a4c53d8a610f16141c3218f23071622f439f8ac1160a00846a38ccc9e47007405d89c29e430e6409d47ff8ffe104278fc3b90979351e5608b051a8d3c6e1a3816a9deb0f442594ee58176102a76ec5111d9f18743c58ec5998a28ba692c78b1a4a296a749c47b16b13a3e24284529d03027c04e884b11463bcc4118b71109a2dd21b4c3690cee39fe04f809b0e4139d612487a293ff2a4c0228a7b13fe14ca730c7c30f45396e3b488bc9c73027c04e8e929c6328a45bc4cc78aba201a514c833013e02743e688a6926b141c33ec5db0c750da65b48677013e027402e8b0500fe018434b867d16ca37f4322864d16fa2d843668b5d1692172c69a8a2916da24d46638e8f121a2de472588651e1620cc4538b751186391c5468b51153e287c53f85f50bee3a0426f80c506d222dc39f87691c620e141bb4d5d944a35741af4cc78b962e146638b789a2f137c2fa4cc79a6a027c04e8833114e23cc3d58e47154b2d442248ee4926b24d43d58ef516f124d65a485cb16fa1a5c69a88c3151a2a7c50f85f509be391c5a8867715822c1403f8935116e1cec39f87411c62044401049359da60da65608b0511e61dec1b48223126928a63dc84eb0bea25566638a1e8cfb2da433b805d00c21a5c2e8895516fa194432b8b610d9a2d245ae867d16da13ac2fa8a1d154e28a452d8aa51a2e2e1446d86d3126e2dc44908ef316f124864258e7516a2034c77689209a2f24244258e5b16e214443aa8de08cfb25545be806100ba19443668b5d0cae2d245b08b690ba21a5c33e8b8511b61b4c71c8b511a2e2d2430b807d00f61a5c1db833b11923b140628e6106ee10fc3b488bd091e3b3c6d04e3981a63adc7628a1d143e2a9c54f8a29154a25c430e85070a222dc4464873b13d20ef43d08b4d16b2212c6f48495120919f64aa8b7d1d7619f268bc09d01360f2468b467d80c201744aa8b7d0ca21b3433b890d0cae2d245b0867d1cfd38de00d801f0bd919f65ac869707b619f475b8a251496272471b8b51073a1054197835e9c6f0edc71c88c88cfb19dc484807d00be01fc06280d316a20edc19d837506ee232447782230f9a1f0c3b4867d055a201c440495596d219dc34b89550da6) (ReplayFast.packedGroup 6 0x6600c808c802f005c0464015802a0232010cb3900412a16592802095072c840104a819632008253ecb41004129ee59e802094ef2d140104a4d966a0082525cb1d0041291e588802094772c240104a379662008251acb2d004128c6586802094272c540104a11965200824f2cb050041020e041802081030204010404380860082020c041004100f601e8020810b0214010403f807e008202dc9e500b500364f2800c80f3291c03c492f948e24ba506ca471419253653b894c926729dc499492b94ee24aa493ca89124d2656544899492cb2a244b24a079532281a4d6ca991359258e54c896293572a5c4d54999952e26624b3ca9712cd2646548899093e32a7c67941ef953e07ba4f7ca9f146d274e54f89d2931f2a9c4c745a1954e16824adcaa712b52566553895893d72a9c51a41ad93d606b24ecc9eb13b125de4f5897692bf292c4af40b1949602c24f6ca4b147526fe5258a30899329ec26448b5950e22d24daca851169264654088b4931f29f445a4983950622d239cca4d0e71168650885a09303284c2d044c993de13224afc9f10991256e4f684c8867326fc19c42c7936a0b1a0f7c99103dd25664c781ee835b260c0d64951930206b2058c95f016101e64ad8078929b256403c405b92a2016a4a5c94b00b524ce4a6805a801b24cc006492f925e0032495c92b0019249e493800c9e931ecc60a4ceb8e9633aa490c5c91241199646986649c5f23847174e798e5239e2771c7bd1dc53c9e3938f268c5b1ebc3164e078032381a6d4c09b1b513bee05f8efa9c8f0e947234e3f8bd638fa706c0431c19247e014891e9c570d147154df7813a37da6d7c72f1b5d3ce60218f389aef1f446bb4e1b868a3d226dec3bb1b7932de3d88cb699d31d1c70d4313812a0c4a672c74319c90c4604a83108397024c0e540d9804e036210ac0290429085e0148216820700dc0814101806e040211fc039047d090e01c82428a2f00ec28b44f1805613c2277c02b09dd13ce01584f2808f1d1c6744025804a011a2ddc0970b75035e01380d699c3234c6704f6b85963daa6eac0431ba938260198e0893d31f2c4f44e0180663802291c0430a45149e02185268a53010c294452580861492280c0330a01012e01e804a8b8b027c2e240ef805e03ba078c02f01e103ce01780f2865302741944327813a0c9a195c09d0655077604d81dc809300f40244cdd8086337208ac03f022913f601984fc81eb00bc07a4235806208d212cc04104b1140e019850289ff00cc27f450580661412119c031046508be018822e846300c4118422d806208b2794c57b1e51115e0198456923f1c9c3988733001a085c48f8a9713253e9e1a18f529f4b01b422e4f5788de3d5a7d1c5590d153e862ac88069f3f076c3914d3f8e3e1c640ed865894ff2a7c53f8d3e9f3b076425e4f9b904623ca7ccc5b50b4e22927cbc89f0b52229a7cac5590e8621c44004f938ab216da536ca7b14d93e46113828c938b2a444e24a69953e29a27c7c185096d3e360dd840a9f17174460e4f898b861c7a6d4c8f31b5223d27c3c825104e01ba4a9c95300f13e162a688009f070b3c1574f598a223d62782c5111e093e06067842f06bd3dfe0c0835e929f016c523894e9efb1b4c7bdc5d10c393de6457875a9eef22ec2054f758e2e229a7b9c1d909713dc63938c209ce339c40064d2b9a5610227b7c0c506bd27ce54c89f29edb10e44794f6b83e608ca7b4c1fb03f210227b3c2cb0811323e64780789ecb0aac2044f63867a1022772c34b1dc93d862f188bc9eb33d643c54f5787723d5c6148c271ebf1f4c4644f5d8fa223227abc3b906860e3c1258da516422d847ab8c2d121624342da81bf01193d6e2e88c1e9eaf0ee47ab4f59915e18827abc915184e30ac192843909693d5611b80f7072936d620884090312328a421c8371b692106420806d10853bee0608efa9ea7093c1c74f4984aa0e5a7a3c06b00d2211279fc5dd0d6e23d47148f3d8d160b6c0c48cd100dd3a963a38ea49e73120c66e4ebb8d961b24037499d8d8a267271ac06b00da114a6fcc37706e6064c0784dbd88f204241c84ced99da35fe01987788c5b1c9c71a46038c0618b401f80411a222c4252ac7d31d7118b67a78a551afe122c3164cf394fe22d2316ca551e9e18b2667c21d0eed0f7e02283de933f36f429946039e9e295430b86030dee178c48689091bf221b4316c48d0119180e3168cf3133e180c5968a258f9a3622301cf4f14aa35fc3168cf3133e3d3c52a8ccf1e7e180c323864f11ea23cc34b8833189a30fc6278be518422e5c2e5872f065e034c51285f68c5b3d3c52a88651b0234343e3890b0e0218b43d38dcf8082373a679c85f1d09267e7a78a551e6233cc32388c71e723cfc3d587d3082610e466a8ebb133e3cf2679cf311e9e29547a3880b11e223cc34b860319aa3aec79e8b1d16522cd459084eb0b9617d4512ca2519e6292c5424f479e9e29547a38f4919ab21b466a4f499d763d2479e4f479e8e3d463e9861a9e9f1bfc6654f499e622cc458e8b29166a2c843d78e789e8f3cfc323860311e6208c4058a551e8e21946c087c7121618b446483830f4d3d1e7988dd71e9a3d244868ccb1d7612347a34f4d90da3d2e245890a9e931c0437f8dd71e623aec7a3c08d163a2ca459a8e7916413cfe30188f31066))))) (q (q (q (ReplayFast.packedGroup 6 0x38f2892c5d30c39448e6ea8610a24325e44fd511f8f86233288ec64f1199446e2e4861c9e1304343278f08a2330e8473b90231291445e2d5855ea1ff43fc345511590421dd2889c77b22232a64403510f8bd60d1c45e510d8f821cec4198776a21731943948c52a2130d14883c74b117944161a28ccca207011429951018376030a87fc1bb0d2543f612b87a8a1f703dc09250f984a20e3a87bc187016a03ba7bfc32f1efd43d620f835ea1e720a447c4f7f883e3dfa878c5070a6943be14c83f2a1db081c1b04e77865e107c73b50eb88d2119c64250e990322a5a873cb51002a006400b8a46a1cb151c507805b16020032871c7270f621d7a870c9c513a91a9e35389331481437e00b8a30a1bb005c53d40ad8c4618740568100a1b703141b150d98146175430f50d7903243566108c2721a71f3428c50d1909a3172867cb17163e3fc458350cd9852177430750cb939236cc09250c9840e325a863c5d50152187a862c4f90c153dbe6e18f6f0c1d430e06a8362a183173c06685f6a17f33144c150bd8e4e3b8a2cec59d0c393cfe35b88f111ea177479f8f3ca177034409450b991ea23cc41f8a66a16f13ac29950b58e4e33f2859c72d0e5639c2858c5cd0b9e39c2081c0a9020542be26f8778a15b1cf43bb50ab83f20ab2854c5e30c9e40ca853d07f105e37aa852c5c91879428e6ae8eb6a14332ec3ae509f868a0d1c53b509d86b233f284dc2550a4241ba84cc4eb0bf1425e048809504e1425627587bd0bea22bc67e509385ce0bc413448f791ee1a3c209814707d942462fa8725211f137c3bd508d8f8e1462845c4eb0ec542263e68af2a10f1ca461a508581a6420e27585fca103193c561507f8d7a37b283ecadf158641561ea9054a0f72fdc5c6864f200141e62e68735132141de3a582a1100541d62e4861ea0e717244c85071865e107c06a835ea0df006400a8040a0db011413750278ef21dd40f89026a0c71cec4109062a0d7208463650698e7a20b43bd5067808a14da832c73b20c71f043bb505f84221d8a79fc44d1af233442c4869320be184a79ec8f511e23cf43474f2f8d6e23d447882db0bba3b7c79f8f2f105220f4037818903261a4c30990618b5a3ca2797c6b711ea23c416d85dd1dbe3cfc797819300de3344349905f816a3eca797c2db0bba1adc76f86130b1213fc03784cd1e5d417634c8fe0a0b721743d050598746408e1979022a0af0d842f9c8af0be61d7a82ac64f1195414e6ab8360a0a31f0c6f9504f8b9a173c64e504d8f9a3112825c7bd19f941263e68c26a08f043409f504581a62e1a821c64f1a0d410681889f1207f1764493503d903a016c53a41ef852a07ba81dc647118d40e65b78b2f193d40de3df8c0e9dfb36ec6e1875f1dfa0d8281ac0c50c2119262ed86492067043431e50318e6a40be2eb89f0a05b08f411d8c86a05716e445150298ef21dd4813c2d9045940960868390a0471074106835c9c1f20a47078ebb11e140862ec85d7029e321a80fc3bd17e5383e41f873d11e60b5c166877b1006201c27c85af1c1d40761af841311f5406e2888c14a0330f5446750178f9a231a80ac7cd186d404e1de88cea0231f0c28c500f83e23a943d1900d8b66148a805c73b0f861e82804c7c118dd401e39d8774a00b11a42338c9ea0071ca44f8500191960ef41e18b8c9fff19546834ffd865a03dc1c84ffb82a2325a7fcc8f110462f4a7f8c6551fe138467f486cb0d9220bc7084b6996d2006400a801714213fde4e08ae29feb13c400689f49fe70cbc4f84ff187aa232a7f7c9eb19be38bc3f74fed878623227f5c8dd11c6312a7f4c8f111ea11344174fe7868a09627f2ccd109ba16242c388f09fc71f1c6224fe189da17d27efc92714113f7639389f09fb73f6c1d4839f17493f6e5d483a317852b8e20a8ae29fb3237446d8be29faf0a744024fd58dfe1c0400c4fd39f72135c31f4fd1855636d27e7c0ed088e0dd27e6c3ad008a09c27e5cc570f762efa7e4c84300de13ec3bd4fc785fe0c0c1014fc584a61ea27e1c2ab1f0e200a7e0cf8710013efe04585ad1f7b202454f82ac9f77235c4698be89f73010c01f863e9f6f23544698c42934b1cbc4d24fb19f623ed6634880d18ad3ece0dd816a9f6331a47d58c56825b04b45b64faf9e6220343ad4fad949a28d47d5c7290eb53ea6631880d18a135fe0188d7e9ed700c401783769e571d2c703c33f117933ce46b88d117e12d162ef874911792d060df8114967b1d143d04b3986ea0dec19f822e809702640254b358c2206543054b3182220e42596c8d511ae2f8a594c2c910052c9601f804107292c86035816a963b00c4017837a9633010c02087a8962b200454f884896231dec54cc1f315312c361088d0496130f0c5cb4b0586ee0dd416b822e95f717742ad85530cf213fc3054ae3865e0e6c55cc21106b92a9e2ad84dc953f2004167880895330b2c1164a97841e33ea548c7b11e552a263a28e0680432bcc0104a8595be2a12541cadb15052a065698a8094fb2bec53e4a7b95ee29ea53bcaff14ed29365778a4c94972b5c5254a479596291a51dcac3147528de5758a36946b2b9c51a4a31958e28c2509cacf142528465718a10811b2b0404649e59582279201ec02d00792a1e0188f6a809700b40254049805a0122012c091006a0092046cab90119) (ReplayFast.packedGroup 6 0x3b7c0698ac30c9e23341ea83d715a628c42158ab89dbf22e46bf8ae7065a00b40098011001e00c41af8361085608445408ac707a60a3458ec3250041019e19680130022003c56f806714fa2c7476f8adb0b920cec52392271476034c9178ae715e648c44648ad709d647b42fc842b144e2a044e583d324560d82918c0d30026004400787c70fa628dc56b8a31042248b41b0522f8022003c009833b148e3b7c56d922714762b7c0338a7d065a22e401980310ef21f0c3e88ad7146e28c491691270842487a519ca33024948b628880450f56034c2e489c7138227246bd89791ad236cc29a8e4d0bee37a42dc86cf0d2e071438f50cba1960d82913c011001e004c19d8a471dbe2b6c58e806714fa0cb432b8cf907aa2b4c21588c70042486e3e6921315cd3b7e45d86511a5d2c769148399163a33e45614b1d801e0044009839d07422a0456392170a31019e56f832d1176019403180130022003c0338edf11e223d456d880b0826172458e88c911961eac32b8a3b15ae0cec1a18a4708a6034c90d83a1158e3d746c38ae7146e13ac3938e50a437004c008800f23da13ac90cd21b15cd2c760338b1d11e948564118020963b0d9c032806306860ef42294067802600440078a4b0d822b6c56f800f002600443588a1100ce485457385c90d2e13ac2fa8a1d12f22c744638705244e1b4c57f837d12192c7656f86c115b648545738697163a1b3c90c4b1d80ce23143d5869715be1b0456d800f002600443588a11242a2b9c58e8aeb1a1a008258ec5c909d617d450e8d010e4e144449b878b0da6212c4848afe80cf2b7c3608adb0b92003c00980110d62284434b832d1172019c01888c91196195c3828a3b15ae48b457391290f8623bc4148a37163a2bbc52388df0e5e462472b522d91920cb40098011001e13ac90c86d315fe24341a1847b159e2b4c19d8a47073a10548f652279c9a18745758507244d48ae1088a30a4530cec56552198026004400789372431489e45c837f118a1e92912c48b0119488e29187a8a4431234046521f8686284a90ec78f01fa40b290dc7cd0041486657587c70041485e3e98020a42b22e4019803121121de2909c0130022003c3e387d3146e28c485e8ad6a42313b42728c96a41f1cbc767520d8b5a1a4a905cacb067a284a904c8bb0c8e34ba903c1dd0e1a06cc48651598c8a4562902c2131c9d480e416882b00dd48060758374a3ff01ac0348846a3fb18848fdcec50f1d47e628887b7008a1e3c8fbc9d10a6947d62898515190d47ce227845100dd33fe47988f1089e114467f4d0991e623c43bb81971a1147c622084431d7601bc2c488f0a3df3cbc35b88f511e21104221858900dd47b62e480d323d735742fc51e988160b34208429785d2079c14b51e78482103c17e8f82a3cb08a43bb51e38eba4786458835c95f717748bd86ad21ee1a3c57d8692a3071b0447888f505b6460c03785850e321c8c25681b5836a07728c1c18f0326460a8efc4850811477627585cb23b745a43ad4ca9841632a282dc74320b54766396833113e1475e1db838ea3ab108434d8d5f86be357c2fb51d3878e24c28e8c5d30a1218828e7c24f07820a228e6c0c706660d7a8e5c42b073a2714529836506ba033c06388b106621d743af88171032138c64b4cf59f9e33d28e4c76f0ee216327dec8b91f79471e00b8019007d47160ed8144a387064c22d51c189fa1df28dfc85d0f4546f601780330c2936c62e08db0a37718fc8dcc5b11ba946de3288d48a36b0d846ab90e2a36713ec78751b1812e024429b8b5aa35f1b0436286b106d22b6c6bc8bf49c7301fc03e88871c7146b63698c30a357170c39151a983b60eec0a251a7906623c28d2c4cb09f9468e25c8715114d468619184b8a33f172c337519d816603ba8cdc83311f5466619188a2a32f30ec8ab8ba0a32b34741af51939b6e048a8c8c1e5042d463e0698124946725dc519518d83ce09a2823c1db0776411a8c5c5f9231335a44da518783b61c728c2c39d1c79460e36086150e461c742d385810b8946062e48baca2ff0b6c2294e7b9cf6184435f917d899613fa8bdc5dd0d5a183a8bcc5c90dbf034c84c4497892e1b7a8bbc4131d1545d626985ab0a4545ce36388f4a2e31c7439185a70b89450652f8a2d228145be6af85f8a2db261c0e551558c9635227f4cfe90d8e45528b5c6ef0dd641ba8b4ccbb1305384e32285db1c26456c31e811101dd459e01a803916560844136516581a637a2530c09b013e298438f4d8d907a36328b1d09704222daa8b0c1db077612da8afc4e70a5945168a28e7f8e7a20a401880330ef519de33b8e7ea2bb00bc0198adb0d82185233bc09b013e19dc391515b8d8245662ed860ea2af076c3268eeaa2ab3fa4650844b1339454e2e5832f019a054405851518d8223d28a7c03b006e18828a6c27104da0b8c189514b80b6286a8a4c6750cda05440a68699192d451e2dc8722a1870cbc20f90c2a28b0d6c2268e14948b25346428a450dbe172c4a484e70d3217d2877c9b3015243ba8a1c3a30736300a8a0c511227f1e2c457861ca1f30d1487c42e785ce0bc4137513d866e0fb289dc73304761e3289cc4cd226f15ec27f5135a1ee184a899d1210a5944c62e585f4a25f1cd449351258a124492896c0c50c2544ae2bd8692a25313f43bd51278742)) (q (ReplayFast.packedGroup 6 0x7841ae52858f8237ca2c9c5930b754a0e2708c96a503489c487527f91a629fa913c6f1244d487e376921ea4fb172c34d85f6a4f70aa420852799296265410b52778c9a00bc01681d1021604f293ac2fb100549ce1548808a4e30aa42438410a1930834864526f8db6143430e526d91863b44726526b951625e45498d7b0a22393429686cf0b721c62934c7cb1199499e42f80209abb034c6ae8e56a4cb004c008800f082610ac47a8a7ca4c7498401051c58cae47128b7c2110f7a45ba930c7d320f9497e429895295d700cc01887ab0f6a2baa92ec8330041496e0528152a4b300cc01887cf0ef91d5e4da88b513e235a44e58a8d0bf20d843ab88c2a4af00cc01786b724ab17743095253828e102a928c0d3157e008c72385f9030615cc4efc4311266277a927c0130022003c74488f514221a5c3608fad15b54576007801300222a0c329915c9a5f191c2ed8d2ea38b0f548e24adf80260044007864b0cae2b7c51d8ad7249b13ac8f6524b802600440078a830ca245728e2c02f005a4712924c6572389491e1bb849f06f149162618544a477172c91d524387aa33e2575cdf315d54906379890ca477034c8ea5237931e2a2a918c067005e00c4224837895973dac565522988661022033c0130022003c0338020a44b0be419452198026004400786970d622844905c5cb0bed41062b6856f1d813eb62e58e469edb1b9c4864eb1849611dc1ca4d7f8426109c1ae4ac18552200a1fac6b70c25019e758806707ea3db457f43f595824864569406795822b4c0098011001e019c53d83f512322bfa1faceb1073235fc5608ad31d62004c008800f00ce29ec0328063123629f4479922906ce0fd42294d7f90da21ac046819b10be2bbc009800f0022219451b872f00ce29ec42588b9005a00c44058889111a35fc57387ad11862a345498dbb198a3eb467d878d046e0a1c518904104222384905504180260044007806714f622e46bf8ae70f5a1cbc4618a93198a1e345468dbb19f607843c58a69065a2afc55b8023244a1fbc3f684c505d216642b38c8512ae281c8208544a44b004c008800f00ce29ec45c8d7f15ce1eb4904c32d19012b067588ac115fe3db4436886b011a11fc9144f6d86fa242a560c0130022003c0338a7b244a2b040098011001e019c53d8eb1190623c4523880b1066208c5738aef077228c43dd923a95833db40098011001e019c53d8eb1065a1a5c48a8a7d0d821ac456d8a110b962b045779209101620cc5738729131e293c72a8a4aa413004c008800f00ce29ec45c803300621dec9044ac19d62004c008800f00ce29ec5608823228a48264798ae706ce291c1dd83b9147628c43dd8e469edb004c008800f11b2234446e8a4d14fa284c4118f6c8ea3356c4f887510be93ac60098011001e019c53d8eb115fe4824912c91514f948260088013001e48245418033005e22ec36086129d6348a42469225006600bc45d800f002600449048a830c2634bc4358eb0a41348c4904923715fd48f623d8d72a46f11ec9145209a46248240098011001e019c53d833b148e0cb445c80330062245453e923714620e8c91e877b11e62b9c2098211247f347c1ae523d80260044007806714f6202c4118aef247620cc573523b8746084439492399a9e1d7291bc0130022003c0338a7b122a29f491892090676291c45c8065005a00c4192907d0f920a0c3e78ad7146e08dc57384eb0e4e48dc4618a8d152636ec662875b134a1e344058a4d1096200c7b682fb055948de0098011001e019c53d83a515860e2491ac1db097541f6016803120f948260098011001e019c53d88b9005a00c43d58d7f15ce1eec9045233838206ec206523195a64864917caff244248a2915c6f1199548a6485890d10da21ac913c6f3011948869138909199621b491052278de21bcc912521f9e0e242290cc0130022003c033891914f54826563907d864a0a32783c86d10d60232033c067245137d63258dc491d70c242dc8f068f031cac3968c9c80cf003c008801311d629f4033920915b622e483e8d7f118e2324573864f07322b5c51d84eb01a61e046fa83c1158d37d656b832d042237d48b7507d801e0044009907d243142066698a5ca0fb003c008801300ce185c840907d24562b5c033920915b6185c840907d01a613ac3d5800f0022004c4758a7d065a1e048b78211158e0f4c4fc516f89d633f41b088af22dd484e0098011001e1f1c3e98a371db228c2840c06724122b6c007801100260cb4569908115e6486c20a921ea103019c1cc839d2102232a844cd5d0bf91e061968a5714b235a44e5835f0f0217f255cc3d7119523ae0098011001e292c033920915b6422457384eb246248bc55c87ab0c2e0cb40098011001e232c909842b150241f41e980d31462489c10888eb20a61d8a909c06724122b6c8448ae7245e2ae419680130022003c9098020a113422455c52318c96019a913c0130022003c27585fd144e272c1b08211244d48be9178399119548be55c806700260044007864f147648ae1d09227a42e2b1a55ccc7d00ce2ae44e389c9197635a4913922b158e0f0432588cca45722e46bf8ae700ce482456d8ad709d608446fa875f115e17e2913c06724122b6c0698ac30c9e231a76fc72b0e5a325a55cc8b91afe2b9c033920915b60cb40098011001e) (ReplayFast.packedGroup 6 0x18e0098011001e29f40318ad312362bdc032865115b62b1c56b406580662b9c008800f002629f40318ad312362bdc03283b7148e0f04518821108560f0c51d891715fe2bcc55f8ab7005e008c56b87bd23962a845638a83237a45ec34b8a1111aa23b44068a4d10be4a644854ac7802600440078a7d00c62b4c48d8af700ca0f0451883b7148e0f0c51d8399011a00cc57388f78b9210a606992c880cb003c008801314fa018c569891b15ee2bcc7b58a4700ca0e741cd8ac3158e109e32b921e80cb0044007801314fa018c569891b15ee3dac523891715fe4a94567832f08563af456d8af300662b9c90d8adf119d018e0078011002629f4046803315ce018c57f891515ee46dc1de9263238a2b6c7b58a311476172452383a101a64b24525406380260044007802108f6003c008801314fa00cc5739291148e109c53d806307320ee451887bb0422230c5468dc31a0a284c66a92271219018e23d808d0c2e019c0328063001e0e44952845b096e45840d88114884f023430b8067077a471428c9261071e4ae41c8408d802600440078a8500260044007802100662b9c01680130022003c01884271502455c51d8429158e0ee4192926120fa0a0c53d87ab0f922b5c1258a370e4e34bc04686eb1e0e117c237847b159e2bfc46e891514fa48c47098a4715b60e94461832f01a62a344f88dbb1ab6274c2e385cb1caa4864508880b11ed3c1e0088013001e109c5408429158e0ee4697802d00620c94141824b24c229ec78c8a7d122a2bfc78392809e330044009800f084e2a042148ac707720c9425d81c500ce0e4407b802d00620a0c1258d2f011a1bac9308a7b20fa1eac8ab8a3b2462384c5238adb074a230c06991929a5f019c23c8113072110a6009800f002200b42138a8122ae28ec0198ae704b610a453d87bb075a34bc57f89151e3229f4461864524622a3456d8ad7148e36ec069916e9a5f0044009800f084e2a04376847b1a5e4a5c783890e9e33004c0078011005a2a048ab8a3b075a00cc57387bb005e245453e88c32462456c5468a4715b636ec6ad8dc30422034c1b08365116222cc197875d058a4942697c0110026003c2138a810dda3c62214c013001e004401684271502455c51d864b077a37d44678a4707424a12213c03315ce004c008800f084e29f448d891715ee2bfc697864b0dda2b6c6a18ad7156a291c577842b0e52487c518839b1dc610a419780d314262b0c1e192a4a43f0f04909c7d3119d10a60198ae7259222cc771442780662b9c0098011001e10a451d921f15fe246457b864b2496350c56b88cb118e291c27583990782034c9098a310422109a90fd2211b2110a6017802d00260044007810d0c9a49dc0a083c314f6246490f8afe884f00cc5738abf156e008c52b8a591ad2272c1b08365084e22cc19983310852499434b92110bf54b563a1887315814b4e437890aa5a3011483385930a654b3e0db8114a59b222c38f52cb8f923762964c7bd09d6358c8b74427884e084c1b2430f8a4a190a0d6c14f08c206b2134c30f041e09a2963c7b10a2213ac88152c5951a36ec67e52a7808a4a9a961c415065e2a4294bc0670022021c0899296a583044c1cb52bf885e033c1b25275a4ea0962945c06708f6373494581bf07214af617a84baa517019c23d8dcd071e242c181928aa57711ec6c85275860649d2956c5d125594ae60328011001e04541c680870362096425d87c706514ade033800f071e0e4c950c47902294a160198ae70022003c0098f6b148e2b5c8e28a3b236e2b6c27580d32542295c52c8d69139617f42fc86970b8e22cc2e585c906c2284454282110dc6192c563863b0e324a1495ac5a50a494a86009800f00223dac52391b715b600cc57384eb254145be108916f116233f2931c0130022003c93152b389c61cac3af52b1846e0a22957c6b111e14ab6369861ea557170444e52a992860092953c50b0a654a96033848512160e3c4868303244d3aa634b8ea8a543484c0104d9381ee364a94cc48d09160234913929590ea2422945c5b501193dae0338f6aa50b00b401891cf8f96473a92cc5c90c4146be34585b51001414643a86fb122539fe069927c95d70eec0868da4959704343268a3e806700cc0188af3250a004c008800f20a229ec5658a7d15e6246c540928b122a2bfc23d92989597004c008800f20a229ec0338abf156e00cc01180311cfe2bbc5799259106628c43bd906515d62b2c3928a3711e223cc56b841325422a049489295087246bc5238acf11860cbc4708a8d15262a2c6e189d313e233146aa835f014e1e343c582370a16143c1c7902d08be11ec1f68aff034a2412950caf312324a828d7c4130026003c0088a311596124494884390776291c5678a3b11860cbc5468dc3224e46ba828c0130022003c8288020a54707743904499825214d40e28498a0a3414401980130022003c01890d31e821f345698833119229f41e0891725432bfc9109298a53f0c0412c5051806600c4828529d86060962746c067005e00c4746529b8776076c259529980ce0044485890d1e0e21b40df929784b20e5a94ac84b0e7a2bbc4268cad15fd4a4e20984391d162b3a948c067005e00c4947c3b106ed2b2e033839907462b2a946c1d30e354a2e1dc87cf20f949664199258a513034c51d528783d2))) (q (q (ReplayFast.packedGroup 6 0x202c72f8b590cee04b40508cfb14a2298438f8a4f19762da436789791526174430f88c301ee0e641d587549cbf37dc5c08e4511e2202c7258b6d1cca22dc3928ecd1a9e1d6c3ae84df0142182c7508b609b07397c6c18b649cbf027404f88651146202c03087450e7637dc5c08e4b09fe3604367877f1d22399433b861716da22fc45b87250136026409680a10c261d745b08659149e32ec4bc8a9320ea230c07b8f209bef027c04e805f00c223946fb8b851e221d0c39d88471cbe2de2788cb7916e237dc5c28f1116fa246c5ac912114c32d943768a60a2432d7476687250f6614444618a93198a1e2c4258cac9e232dc46fb8b85013e026c03e807b00fe0aec33b8a510e3e1944325865716d21b3c5b08b6516ba2d2434d85d11d57393449b8a2b16da356c3e68e571d5623226fbc8e50e4a027c04e809b00fa01ec03f88d1122a245c5be8b7916b20aec33b871f0ca2192c32b86cf16c22d945ae8b490b9244848738df716e2144449e8f11128137de3a1873b1bed3c461978f10a24317241e48a5511922d343e687c716da2dc47269121258d37de3e38df6a1db0cc487652658bbe4312931c4df0ee94986075860ea4bb1d7c4588360a4af11bc9288187191549461d88374a49f0c9444f4e2d8f7a08447168ae29ec710fc7b1513798fe44da925c393253e0e42918c01d01e148be1558806a43f0ddc1b98193243d489e21d843d00dd488619f874106ee0dcc3bb87790326162490fc2db00dd48766808979227e18743118857115e174c2ea921ca27f34044bc913ea433176c90c521b8e821dea90cc6470c1548562c5819700dd40fe2eb903ea41b219c37585b6a41347cc363899d19de480e22088f2a3e723d4478844319dd47c62e58c80a3df20bc22888f4a397294c4e291e10ebd471e14987f4a38b1f248dec24d0f453ab640b8eaca3270c8c25a518390f611f44854fef91be3fba8b5c325114d45863569158a2bb42e4602891918e942e648a891b180d429e02d8a751035426e3a991e0a12717749068e28a0fb02f45a04a3b9692005c00c8015147541be45d838f072606f408a5003832603ba747c8e313e1017602f805d08f63a3a7f4c5cb1fa713ac7284627901222f426c80b90c021a0c31385ec9fa30ddc05c8d7099ff027404c8287118a0a0a007c00f19fd3f2600791ee9f87003c8f84cf5801e33d27e0c00f23e53ee6007916a9f0f003c8e34d8d801e36327b5c00f240532860078ca09c23003c7084d09801e342279fc00f23053cf60078f3c9e33003c85c4f07801e429a6f5c00f1bd53aee007909a9d1b003c8374e27801e3cfa70ac00f1f91383e0078e0e9c27003c7e14e0b801e3f42041c00f010537e60078fc08103003c040403f801e00fa592c00f1649021600780848083003c0204df1801e3ee2021c00f00852c660078b189bdf003c7e94da9801e36a26e5c00f1d75210e0078842933b003c4ce4db5801e36d26bcc00f1f0d35c60078df89a63003c7134d2f801e382a677c00f1b9533660078d709953003c6f74ca5801e3852651c00f1af12bfe0078df094cf003c5334af7801e3362577c00f19dd01be007806e95bf003c651482f801e20ba56dc00f1949294604f809b14a1279656d88f515be2b3c4f28aef00412bce2c484fe95df22ec41c8eed15cf13fc3094adfa4ba2b3a56dc00f159e27944778e2700412b5e2bd855c95a706240b54acf8d8223c2508ca1100412b0e16582ac94231124508883b11e528462248a1111e928c60c684b89423003c56183c914f60f14518839913ca37c450884491d762a0c2e588f3242a372c4198a4d032a28d411788df0e521eec9048378958f062c0b64ac393ca11245618325064623cc0078dcb10662ce40ca88f49587003c2248da909792ade3a187a8948f0dd41bc83cd045d02360078fe880cf13b42728ca880cb08f4849878c80c7083c1048c9680670ee42378fa68063003c020803f065a0cbc50f8a128047082c1988360802711ec008c3b90729003e0318023001e2b4c018924b15ed003e00780130022018c56b803315ce48c4523806507320ef41dd83b914f628ec51887b9118608445468dc32526493a032c02300c64574008800f0026018c9188a471476019c53d83a500c9019e046861700ce004493188c9256e4ae41c88af30f8e4a7a032c013001e004451d803315ce018c9188a47011a008c54192571422174456b87b911862bcc546928b15fe1b0492788db11e210e44118acf15de0cbc801402395ae00cc57380130022003c0328a7b0f72023427585c900c6008c1cc88c3151a356c2fc8031150248c41dd9289148d00c60188af28047004c008800f00ca29ec579802315a600c648c922e8047004c008800f00ca29ec0198ae70f72023427585c900c648c49458a4715fe008c51d83a501a600be461802d9a6217e2011c011001e004c0319231148e019453d8af300662b9c3dc802f005a076c09d80f7006228c41d18d4f004500c60168031064a0a0c1c684ba804700cc57380130022003c0328a7b0f72023427585c900c6239455b802304220e8c82f92b319fa4b2446188a911621cb406680d5151a2a2c495875112f229042bb92ad0d5101960328ac3157f195c68340658022003c0098e8d148e00cc573808d0b92034c0328a3107424b22032c0130022003c1e092171191) (ReplayFast.packedGroup 6 0x200a5a6c5e31a35266e6ad8dbb13352d26123838e9607006c0794a6190be294623a890a941b006c0f88d7093373de42fa49218e5a07843ae467788f638621b4c01d01dd0d9e4cd82428673370c1b242bb8e4e1e3204fc33b23ad02761a18f60813707c4117408f89a6149203fc82311e101f62e886d31c9901ee442880280bf006c0b5405d8576017c5b0805d1702027c04d807d00f601fc33b86510c8a2df45b28b5d122a246c5c28b5916f23b3404788c3151625e4528871f16d21b3c2e8809c8577017c5b086ad06d10276726923d16e1023e04f809d1bf5017e02e8b81011e017c5c289150cee195c5be41eb834e187a04cc6a309ce17d2030c3911fce0e5202fcb79011e19dc32b8b7d00ba2e0404f809d00be01840f5809916e221943e088a3108e4b4c48d8e92813307ac19c808f0cee2d7432b8b7d14c201745c0809905750ce602e8b81013e026c34b8e650e3d0aee04e809f1146202c3d585c90c5a2db441087cf0ede2dd45a682bb14562a3472688c30d9e0ea4749890e8577234c6ad8a0b24fe17dc476832d018a0d542098f228133023c33b8b5d14c214440f587ab0cae2df42e4809f013602644258f0b1d9e1e2c3678a5d14c6331438f8d5b137e2a4c34b8621118617dc07b8399018a04ea0f5ca61011e19dc32b8b7d16ba172402e8b81013e027404d88a7114a202c425886510be3c2c5b88b750a221ecc4698ecf0f161b3c52e8a63198a1c7c6ad8a0b14d249fc4df8a930d2e0da42fa87ef0fda188446185f711da196c27384e103d60f742cd8545014639f45068338811f17bc1b386170cee196433b83670b922d2402e8b81013e027404d807d00fe0aec38f8b5d0d9e2c0c5c2891716f22d6404788a7114a202c4908b71110e39344108a2b16da36ec39387af1ca5248604e809f114a229c42e90d312412c0e3678e650b922de47418eab16e12af63e188c8811f1eac1b38b491606023c55e87cd0fa61f1c5ae8b6d169a2dc49638511243a27ea552c5e911791e761f48a490dc1189e06983648bdb03f436e861e8b3f0ee47a9459d8b3e16721fec5eb197d0d9e5b2836716aa2df21b3c05d17022984737412d81e20de2050c55b0d150176722809f0136026433b871f0d9e360c405836716fa01741cc8d35169219343298b6516ba2d842e48b791066208c5b680a1025a13ac3dc813b0ec603dc7648a4e80bb31e4722805d11ea0d9c5be8b85154a0d9c5be8b6d1c8a23d42098d83101619dc5ae87b911862a346dd8dc323c63bbc050405d9c8a23d4530807b00fa01fc7228a5116d2174404f809b0e3e1bb41b38b7d1b06202c33b83fd0f3a31e402e83991a6a3b3473e8b4916b22d4432983a906762d3445e824f1ea635bc48381050f5213542f6405d96da3c7436788c3151a2a2c6dd89790c3a141c02e8b750142393a02ec3fd00fa017c969886f156e0174242825507060e2412790ab045e189c1bb4c799da6360a4f4c7c518f11e766c1879d1da62db23cec36716fa2dc478e8a6100f601f403f8e4514a22da42e8809f01361c7c36786770f3a194c5a48b5d1a6a49b23cecb710e4e298403d807d00fe39145288b690ba20d9c5be8d831016027c04d871f0d9e2d845ae8e4d1a4239521b3cd831016027c04d8e450e3e1b3c33b864b0ca2195c5ae8e8714a223d41b389e916e238c45b687af0f3927a67418b7886cf104c5a48b6116ca0ff403e807b00fe22c47258b6d10522dd43978b710f8623241cc836721ce47b426f8df313d20ff48148ec71c6e33321b3c36d06ce1de467684cf1179392e3948e4b16e93a1e33b865116c2192c5b2865716922d746c1809f0136391438f86cf1c623bbc490cb6d09d62e14405809f013a017c0308b75108a028474388d90e521d843d587af149e22945b88d5512f22482779c377016635c2751c4d70a49392e7258b789d4305a42074e91901a1d72740c13901e939ce45c83b90721399603e807b00fe1a6c3738b689cbf1b3c71cc5c91db937de268850299ff05a43494ce38d9e28a64bc8e4c8eab134427f43fd9bee2e043aa8b7d057623c477783fc8f3b19445308b6116ba17242888e3887fb2de46fb8b810eaa2df415d88f1116e28a43ce8b8519c62224463812d07fa2d8467f861287fb3a0c5b8860316ca28a41fe8b6c99c737dc5c0875516fa1e745c28e8316e228a43018b6516da0aec478880b116e1c9404f809d1212229436787ab16ba14446718cff0c162d842e48e3989d618743ad8d219b7628aa67fc4d115e5338e3aa8b7d1bee2e043ce8b850c062d9404e809f114a1eac5148d2116d91e766fb8b810eaa2df45148b6d11fa338c3a38d0d1de61e7467f8b4d1d463a1c5aa8b6499ff017c52a823319fd338e6fb8b810eaa2df474088fd14522db404f809d00fa01fc5b88887114a1eac5ae8b5516ca14446fb8b810eaa2df415d88f1101622dc7438f2709be13ac3058b6096ab192c33b47559bee2e043aa8b7916aa1cec39e8e3896ab1d545c2891916b22de433b8df717021c9403e807b00fe2db472288f511e2320c20984391016208c8738b55014223746718a591cbe272c5b28e8b0c9a0e945a44ce38e4a338a72fc32f149e29644c789cb0b923a2c7398b608eab2de46fb8b810eaa20cc6c1ce4511e11d566c18b711bee2e047328e4b013e026c04c807d00f601fc5b68e4511e2)) (q (ReplayFast.packedGroup 6 0x5c920c47f24814d962ed8bf726ca246c61d5385837e070470d42a7854e005a9b2c5db26ca30dc9bdc823159d4d962ed85dd185e4dec5f088e30b8e30d461b8cd91a622fdc36088f1106620e46188fc10e522f24197839f26ca302a9c1c90912160704378847d002d4e0643d890aa6ff095412387daa6fb363447c537b8bb630dc2ed9369187a17842ef8a8526f64db461d537b99aa246c5fb84751216243443586f3002d4de62408016a6ef10dc21a806ea6eb23e49b9c443088201ba9b8c8f511e2110c6c6536f8a7a327a9b6d1f31a6211046e5536b916e21e448985b10f514da62ed8915123230ec61b8cd917ed4d9e3698edca6cb1ee4640536390c2218c00a5361a6c22ecc3da8c4ca6c31eb43dd8bb4a42b31543dd8bbc80bb017490a521f80ba487a904c05d241147ce02e91f2a4430174910408d80ba0232007c05d001d3f2602e8fc89f8701747e14cf580ba33d27e0c05d1f813ee602e8fb89b1b01746c64f6b80ba3daa650c05d1941384602e8e10a28b01748a24d0980ba342279fc05d1e7d3cf602e8f3c9e33017478c4f2f80ba3cba6f5c05d1bd53aee02e8eba9c4f01747134e1580ba3852707c05d1c1d384e02e8e129c1701747054df980ba37e200bc05d002d005602e80148033017400c4fd580ba3f526e5c05d1b95210e02e88429e73017479c499d80ba26726dac05d1b6935e602e8d789ddb01747764a8980ba2a22698c05d1a6134be02e8d2e99df01746774cd980ba3362654c05d1951329602e8ca49c1b01747064ca380ba328a57fc05d15fd299e02e8a6695ef017457b4aef80ba2bba024c05d0091337602e8cdc80df01740374adf80ba2b7a417c05d105d2b6e02e8ada958f103c20481b9158d4d7e3d6821319f60b141ae535d80ba39bc00a8019002e010c3d3535b8e4e1eb43ad535980ba1ae435a806e9d231ca4748535785ae08ca9aac73f0e8229ea9a9c05d1f8223cc9a8c2d906f1437602e801921b94d3e485916f072d479602e822923ca1de42c4921ea69b1c7439085830b89489e02e9226a6970b6c16c837a9673039c1e38b38a69301744178802a1bf017400c90dea36701741c987a523661e8a9a3c5af0bc61a545a6868b268b062c9425343923630027c6c1c11f193cb679690e2a26744cc310534180ba1afc361806ea67f0d1c00d8d11076e02cc582533d8d6a1a4a99dd33918ea2354625533991a2236c624533798da23446375335900e200417f82aca667017400b80150032284a998c801100a1d2c997c2fd05594cb65f588e3188947be02e91ef11e14cae5ff891918c94ca68ae8c70a64f2f6c48c8beca64b017448a808d17ad3c1e02e8f06a4270f4c90953239d8a188a880c8b9116e06fc88053218b56134c2ae531f803e155c157531d80ba154c03786b302b61a3a98dc111072d4c6610e8fc6a62f021c04593158a464c4e00e8114a62321ec4895285836e4a12906c5210b824832987c7271ca94c360c681dca6171f043d153098f7213ac296530782c2103a982c84d17a14c0e246848b21cd4c060ed8720a5ff26ac72e525b8ce619b40d2925aa5fb0c5c45152fb8e52320297cc32309794bde37586ef21cd4bd602e889f113a0c8c2e1899d194623ea979caa114423b02978c1bd01854bbe40592ed8b722272975c5c50e314ba602e870f03b235e445152e784963862972c64b0c754a5e2759296a5c7095c3d152e193e24b7e5548904a5bb14e467052db85ae102296cc51125af213479352cf89d617243938e4d257228aa961c4eb0b921c9c28887af257228ac52e8e4d11fe1e2a95ccdbb1ab61d6c47385f4a56f203479352a589d64a6628892978f5e3c9a949c5c90c594a462be855ea5172f941088ba6a5131a54345818b02d54a1605d816aa503017448691b3121149de3d78c149f0f017400a8f86a4db14042c64c998b9a082c64c523b84960e3a917c3c1240b10440fc8258a3c7122c8f151f58dfe4a528f1c8771215477e1828880a3ab366c57151c580ba005c00c801514f946ce0de8cdca2df0c0c737515b822618f2737c05d1cdd4526020803f072d43a647190e8a063172c8184faf8fba3eba890c81124092cc61a38b3090ff01740c3806e90fb21f4045887ea1d3172c8a450ab8f7a45ba031c02900c5019e0148066a07300ec8fa5031865e4752816c03920593f9e3d98edc9f9b0cbc91d4fc595d240e27dfc39b25853de641a91b2952f1ec454b4f2391be40c2790c5b51f7d3c763df8fcc92eb1cbc4ba4def916e37ba788c7b121d13c2e43491c49ddf1d1c7e24ed38e9648ba766c86f156d3ac61dc8eb09d9319148ad4ec78686477a081c1a302053aae17d90aa811f16ac0474ac383e62b0a749c05d002e005400c8a369d1b017400b801500322a02743c0bb259d3a0e02e80150032005c58c4e7d9776093c62e4dcf80ba373a737c0171d1939964bb8a269ca710e447a4e4f840a137c3be4e4b8762391623d838e9c630edc4644dfb8036088c6b84d9f899e176c27e4d83869222f269acd5b1d813486794868a9a3701141d38270997f0d0c242838e98f307c49254b85867604341da8392970304341dd806096fb006c0774b79808a367c7344b75867635c4779801b24952dc600e816a96db1f346964b6581d60f2c1bb4b6187660dca5aec3d711992d660f9822e96ab03141bd4b518556) (q (ReplayFast.packedGroup 6 0x31ac63694bb922a31baa5cc1c1037238a2a59d4b30e9652baa59c0870602007c00d944b294f05ac03584fe86031e6c00f94a729661d043b88301002e059c0e086911e52154c27e430186920c04a5bc2a5040552cea53879b08ae52cc0e09378a903520463654b59f5231b2a59c69102ce4de2a55cc7518ae30b47da8e5091a7234ca5554a78f36529aa58ccf311ba2fbaa57c30505fa200aa56c345040552aea458c74a94f007c28084fd0e821dc4035857b294e52a60e081b90d21529e00d80171b9e05ac17e86931176080aa52c48d0916005aa3dc18702d51e6ea3d879b0bba4412a51c5af11451e6e044879b28f6007c00d84ff00d605ac84954a1987a31847218c1a94030cbc500547b803e51ec2a584fca93f05040a1818d01e55276397878ca937309c2e48c36a93330943978c22a92f178c31d547b8f361b94a3d5495a74e524e1d88372a9232f842e48bdea8f7022400f801b28ef51dc348468d803e006c2f1868d28ef05ac03584fc999b1bec348479b86921e6c2ee8ccd0f3651dc00f947b09fe01b42bd85810bba1a2c2da846f0fa6022ca3c548d9e625232a47cc4f18623134607851112e952363af8faf17a208445db548b91a22364633547b8f36424c1fc848511f251eaa39ccc91f6143468688c64a6eb313c4268c4c8f3751dc00f879b0f9a14023cdd477003e51cc3e784fd00da1604a45947728e61e6c9ba947b88de4ca6a2393288f371bec435947b0f3551c637d9470a91716d4045846f28f152266328faf18a551e619388a2a8ef0d24a3b85dd199a0d24a3b85dd290a424c1fc88f9090a137ca3c86f50b5a3b4c3d592d718d9521e1e68372a5af3ea46378c5b18c6314461b901b25ad51e6a3b85dd003e51e434554858e8e22f2a41cc3718de316c631901b241f2134907461d8c3a406e80d8c5a9e633cc4627872f18995206637947d922e3002469c8d111a631a2a3bc6e528fa51daa3fced310fa16daa3ed47b0ee21d042428349003e13f43cd857b1da61a4443e84050f32080aa3dc741013951de00f947728f3152c27f5477a8e61774a3ac6e50d1551ce00f850087970dcc1bc83cb01e14dd6a39854b26e951ce34883f911f11e6e3b887410692007c27e857b0b021a442db84050a4e1e6c10154718d1651be2ee8500a8db160427e546b87320e4a983d227260d51a60de81b70821519e62f869b1881519628885c90a5a0f844da546380d601b422d546184220e6c136545f86961042050c5e9014145ce5348a5c994b45cc652545d874a3702a2dc8b70e76516631f863d0b623a8aa2bc23d10a21e32a2ac6ef0dd64fe600b93f8a8a716042c38722a8a30c64a27c4770975513619287c9051532662758dbb1ab63a6467e90c10bfa32642fa544b8bba424c7948692a8931adc2ee8f1911e220a46c681890326424c3498f290c25511e85c94459806245c63954439d8217d42e58c2ea75b01bc9d393ac82e3178c2f3818b1c3a05c42c5857d1da551066ea863aa87f0cdc4c7543d90de244aa1dc8b906ed278e112837a88db01e44f1846ca8731cec3e287a29ff705347fd54378e021bfc7375435891a1bcc489543383760d0c2088f8d059a0abaa18c041072d50be00a8020a85b0d14040542b821a19343208d911212123466e5429821a509e1dd8394a84b21b4485542380920a0aa10c48b091a0062a0fc611166a03baa0ec24b0729506e37889089fab006428d8fd4a15f42bc2fc5419891a505e0848394a82b034c5ed90311809504e28f8042a823006401052c1891a4b02a07c4e121d14fee85d93faa81b45bc3d249e98e7627a29f9c52108f211dc9f9540b8a3e1ea2a04c7230dd61712a03c3b927554ffe12783b90f924ffaa02c97721f60e5aa01cca311f5500608893cca7ff46cc2cf53fd85ee228a9fdc1c10b6a0c149fcc015003229da85dc5b503820c1400b41c9839242ea9fbc1110bce190a9fac4791b9e0cec1d884771f0e0e4a9f9c01727c54fc60648062a7df21cc4388f86a7db219c4348f86a7d7229444e82d5064d4fa63228c2c932b26544a553e790ca243a9f2c33b07663d4a9f1c51f0a42005402153e1831e07729efc019002a005c54253dd86760ecc9d553db802a005c01053d99236317a9ebc2571d76190a9eac19501e1164e29985930a6d4f4e43a8912a7a30cec1d9923aa79f01bc27d860aa79b1d1c3a2803ea79735c407893c980d208ba9e3cdb702494f161688328a787169429153c18ca64d0430753bf84460dda9dec87910f63e1a9ddc22b243e1dea7eacfd50bca190a98ec6e926394ee61e881db027d4ede1a0833f14ed4ed62e4893ca4bf201440082010559457e42a925ea08341048af53b38f9245aa9d8c84d0e5e3f9a9d7ccd5121621ac7c353ad81ce0dd29d5c24f07254ea634d8672a74f111c222806ea7474e8c34753a58bba38a49d1c68b02c2154c03753a1916e20249cfca9f1d554e762f485eb146d4e6e323867c836b1c8c0da8718a733238446f8be2a72f41bc1238040a72b36343b681930c294e26698938911e623c43648fc0a7270b34158539189164c429c7c1d1091a4e3608481c2884b0fcc1f78335066e10942118c96a71723d4478938990723f029c3cae30e4e366a806c7a3201a1e929b4c2230ef54d962ed936526d230f29b2c5db0bc2177c5429365186e4e0e9c1886d10d6) (ReplayFast.packedGroup 6 0x54e65df8bd9224e2e8aa99d5332a4a3c8405f86b1297a0704372870727fa0062202c40518dd54de48c8c00aa6b1acc03755338dce3c82a98c347004154be61585c918753c8605f9525003a17a4790552d98522fb46328c3918ba2f542e48ec10e5e0cbc8c44df7922a2fc46308ba317b2306c61680d3074a37dca2e552ba92a4ca2a94c195032e0de2a92c0bf0d5a5492a93c3b31ad9549670480beaa47129c390549586765252a90c9551d814d0e9a18c6aaa3f31aca86d34318d9542e1da8d6c9f430a8400b874b1f4153c619d94f0aa0b06f40dc8081068e030aa7dc42108362f0aa6dc0c301015306a52942ea65f161c9978504880702fc3568402a94f4e9c1ba53fd860a4ff2997c5dd227213fc00e8300a1e71c943d48f309e4313341804ee785ba344422a4b219cd60c061808694880b300448c8c6a880702fc200c5870a090c060c581b902d502fe18080bf164210143b394af1e423b9c27c85dd297243cc2019477010a530c3e687c3110a200c2008668a1e7177420189071006100445e44038bba38a420186689e4343cc220844307ee01bc2bd88069dcf3c840e08b21017e10143b394af294e0c04a8a932f0b6a3b9ca614f21817e2c84a8a8f20a257489c1bc4405964253042ee840511f2110422183f9225601ba202d50b29822c84a6d9505017e0c043d594b928ee1b3c2ee845f22724cbc349884b0b6a4fec2028019238a23444038a4b29861c943a18e93120a2aac52f895d29f64f7aa85c6e729b554162408b20a94f1214590532f9002201445b84050d253c863458691116e10144034b2191e22c8479084f9060252e405f8767295e4cbca828f21297202fc5908767060213e4373932f8bba52bc714868b1f4605ac2ac806903124cbc47c880314fa529c53b891514f63b9e3e68ee6a94f3e8c9334f21817e2c843b394af0602529c0e08f21003244daa53c0bf16421d9c18080a1226d3e8e2f58fa3002946560dc80810bd61a3a89bd515294e13f2590c8f1060202fc59094cf226e0c0405f8b2129724654a82c48f236e530a8cac301017e2c8437394cea26f02fc18291371fad37de19791949643115ca548fd7164253343458f210b6a37dc03693309643115c59080190d26140c45b94a780da4cd27ebc3051fae4cc205fc8f1294e02fc3b395050bba512c20188bcaa0b0c04a538771017e5434a82950b0f9a545467f80210bd20064372951caa1702fc237950aaa3b0ff4a7c868aaa1b022c17e82f7297e3ca467f869301060fe40b084f72a19542e2429328a8ef00542d68cff8bd633fa05fc8f12a1602fc8db9477297a51dca859505060211dca61951c99eb0cec1d88cf506e55476180950b294e02fc27d85dd0d16512c79485af0b4653e40af951ba33201ba1efcc65182e31745dd8c39173e1cbc426851107bd27fe6398c1b177e2f646308c3d174614444ff945caa3324546338c2b1876317c60c95178b924ec2a69cbf118d230b460d8bd918c230f4197872f28c9530e37293f9003200549ced4d3238902fea8584772a0a529c180939d0f9a5454a6187c30fa209641de87670d22545c6a4865729be0e4c45d80beaa2f178c05f539da8ee4e74a5e54d591063a0a9ced4a72a1651dca6a83010dc61b3c3b387c12a2e171c2f485eb273a2a1453b8a7b149a4ec45255517aa2a11dca8288bd068e1a4c0b5806b09fa1b9400c54d5a8ee0c04a8b85e90bd65352a8bd4a70ece0c0405f55158af6133427e54eb8c7a53aca4b551397a628045f55511a3123b02a85c8f12a15543e5f68bd5065e0fb2a86c2dd00dd542ea3b94a72a161f34a40550ba8ee4ca2a84c33b1de60e4aa3bd4a70ece0c04a3b85dd0dce02faa83c5e929b151de3739476aa0b022479494a8aa030cbc20a83eca8ef529c3b38301091a02fc2f485eb29f251da05fc8bd0d1e1a2c05f94f8a94f529c23794c10bba529c180944b02d253e434583f911f252e4a805503909a2412a80c481090a1b94a7fd3f9238a53f648b8e8ca9f7191c6f854f99e52133404254a791e2529a945d28b178153de32294eca60b4c145e754e798a631946388c171872317496cc80d25b1529ea7394a7298252e423b91b729b61b949fc8015238a245486e54f598ae31d461e8c1b1f6a3184a79c5111e4d53c61d88b04a28321344829141155553be62b8bf117462efc1d08b0ca9db18f433e8f8729d7044428d8042a9cf529ca6094b90bba4ca432894e6a9d30f0446554e7a9c6183aa72c70b1145538ea3d944aa9c3132c29154df81760452a44c91529115376633884d18bd529ea60944b0372536c37d848b00320054a5354dba982533e2ee91390d15530e37294cea98353041a185010bd2530aa6cc5eb0041535e01f924aa9ab29f453b94d3922a29eaa67c019285d530618094c1299d534619d8db8a99f115ca5494cf16425334a3a54cf88ae1a4c2f48500a99b17a42f580849643006400a8b210a05532e19794c98a224ed2a63cad311f1530647894c0a98b531446e88d917d153165f888e118d15306a608477298951ee05a947aa98b122ca4054c389a222f27ddcfbb17de238463354c185ee0c14a5688a2a97f17a42f58082a97752ec63554b38a02141400e8b20a95b1604282479b80d601b422c4301a95a1e6c18094b926f152b63cd83012972005c17e8dcf29661d043b894aca97b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa941288202825b0cf421991d30259576eaed9328910b2004ad08884abb713f42c095d98dce1c62a7cc33d0af6115c913877108120904895816910fe0a8c14f94f8abaf385408a55558bba55ec307554b84ae0e3a0ffc1ff2aaa19448bd871b2a961774aead1392af5568e700924aaaab140438dd55528921c6aaaac71b03fe46dc0ff87cd2aaa520238dc1ff0f861f343b887672aaa02fc8948e092b461c6a916d22d2b5f1084893471b8b02545470487670e35569e32b8dc48e3701ac78d88bd1e361f343e1887d0bc617ac293954d2baa1c6cad395aeabab2314ae09572ab5f55ccaad83c320f956b63fd88bcaae331345da8bfd15c62f3aa95c33b076e35b445e81f7160953261bc8373079e03c278dc8bb0d2643fc78d41ff83fe451e3568e089edf18ec283897493ff53ecad68bc08d1b04247c341ff91e207fa281c5e30dc61a2a0ffc5032b5e1f043e7957103fe02fc4ff94e30dc61a32692c33b204a2dd2346c4fd00d654542f1868d0d224a1478d8643072e1494045825893ff555428195af03fe532427d85dd0f821f3c3b884df0f5654ac99489ff18e6319462e8c39182e14444ba8a6307c20f7c296865303b6451a4ffc9ff122a317c61d8bbd18322f5c633884d0e5e0e8c2888d2493ff2fc463a8bbf17b20e8c210832f118627fc54686531edd574e32981db0d9e1c72ae8c6e50e31573e5ee846317e557363299260ab971a44ae5816aaa83305c6148c39109a1cbc71c54c98a0656bc27e85812a2a55543e087cf2ae207fc7dd87710ece02fcaa095c9265234fc367951917da319460b8c5d185230e45ea832f0e5e5322ae5c5eb0d1557265f88c7318d231d46308bbf18360a745ec832f074649fc5468ed6aa835504a3d86910dca4ca419d83b12b8e0c74451916f1f8e38041ca55c79cde3e1c1ca4a2998c230b460d8c3d053a17e45148a1caa830ceca8586592a81571631e95c38b621492adbc3e720cd538ea719160aaff17acaad557d817600faab8c1ff01123ca4ab880891e5213f42c095c084c3178c13055718bba43fa70ac1bf1c294e761668202a14b2a4c5d18d7b20cd38560db8690853b429461641ff8a061d9c0ff84fb2aaa56bc3b880bf2afe17748d793291c2a200cac1829d1c524e748cc82cd06461c3c25c539d855a55f418e94e50c1d3856431936327390a76ab88e15053a555aabfc50303fe13ecad791378dd238a483b81af111e1c7a0ffc5032b5e1d9c05f9515226e200440381f910c20a9c0ff957f2b6e0e5aae0c6e90d2206bc38f55bf830a3c6aadec0e9278146be2ac91aeab770a74adcc31505b956de0df8690ab6b2f641cf8c0696c30cec5b055b385a6116aad1d51509fa44dc40088072b4201ac00d95a301122212ad8c3b9002a092c7588319020a508aa3ac55928e956beaaa94bcab3f1a3c34986fb1e51556e45d83971cde567c02042eb9226556c348429987e20fb41758298ab0f235cac355ad88562f6aad5c85f121d2c961dc8b24ab4b44fc5454f8f83123e3aacfc8bb04a20e5a518c193146155c6034815f01060ab2ab3c995042939ce7418eef16313806059803e8a0755c473980bf2ace567c45b85dd0bd63804281845700d601b440088072b424cd4ad295a2ab4f1ba438d55a5811222ecad388850dfa5692ad4c3c506ed569e43794bcab4b55fc34855a382d60a9c2da8690ab43200417f8806ab3f567c73994bcab3f1b9cab1559d848a080aacdcc3b18562f5c6d18ba0ab3308641015597853a200aacac165010150b61a3942cab2702fc48655918dce52f2ac7c24b071e0e5c1df94deab1b08941b9558b8dc619f2ac4c5c923b555e6a67944b2ade183aaadc5af1e5155061bb83790f3612b43914e73aace39ccaad807e9ce751bcaa58e729dd344e487f4e73aaf2559c05f8ee92a8201ac036857b2ac61a4c7d980bb003639cc99a558788420fc29cec017273a4fe2774cee92acd561631f80b31be1560e3a582a7100556063a582a1100d41de0ad816520ee01baabfc1b702ca0e5c0fc8080aaf355e4994557d80de0ab40718082aaf71a2cab786929dd344e43ec885d1dd155e6aa59578a0ef41dc0405579817e559c42f913909fe2004402869300d601b445c8eab250a0e5aabbcc3b18be393460c5567a8de559aabac8bb072e0e3c1da907caae70e441c7803f04a23e1a38dc69102d606bc38d5567aace55c6aad88f0aadf06eca3d556daad61f641d9952704ea0e52ab5c8bd0f2a0e5aab3d5552ac6552c05f84ff00d6559a778cef1120955a64349558aacf1b9479486e92ace1f6434992852aae3ac499455678d264a1478d955704ae0e5aab2cbe508c62feaab1d13909fe161c345556197de118c602555f97d2118c5ff555d84222f5aaadc6b71c01556618e88a2aaaf00540b55555817e3db2aa9cc5b109a318aa92c3c906e902fe05f95252aa31344aa7c5e91df1553637285b6aa97161c3568502aa7b0cf4a9e55498f9a13faaa3c2fd05ee0b72aa2c2a3100d550e9018a66aa831f3c27f553f917a0d2c1a48df0a10f421c618553d869208c2a6dc8b90e96536a895c33d225554eea5782a32a67200c4038559110954c60de8f869e43299c2208f1888070d14a9843018bd200742ad8300817f100c3b880bf0b0e3c840e095252a661b9435986b10e0a006403782fd05ee0b746a1847708a9) (ReplayFast.packedGroup 6 0x46be61485c9187145261029494a25732ec7d54f658dca12e418e8018950b0c941dc84b284f309e4183420191e20802540d53718dd28de995891917e62fd45fb951717f913d643d90fc88af2f1c1088bac850325ac11f41ff83fe304a100c07b099a134407785e90d26058487f801f017e5644373932929860c7410095690b021c3c9bb84b88403115c37386e3003e530cac89329063a1b3c26f87ab040252b4451884b29ea5464a73420188ae007c37394c32b224ca418e80bf09ea1f64037937704020a0425a44578dce007c3b884f700de080699494c326ee080218cc2f505b9080614d95b883ff309462c8c3502671724726412d84222eea077c5e921fe46bcad0801880f707fc099807b0d1644ac89c407b817e3db40ff813308ae23c403d906121fe33fc05f84df146e0d24a4280ef290221f43728017054a44ac3eb83192bcd03be0ff813308ae137c09688f100f6418467f8a3706921a4c0b080bf0f9a5524280806d04021024077845c946f1eac5268a7d14ee00843e687c70dc628d45258a3725b22a1203dc0bf03fe3d9403d947124ce242a03dc0bf03fe3d9422b812d150201ec8a44a818f9a552489c85010b0233fc53e8a77122e2a043288f9f15f54dae63188d918dd03be7f880ef0ca2183a100c2011df101ee05f81ff1eca55b489c80bf03fe3d9422b81330ece1f0c8d7807b0cd145269b5956c88af04cc0ff80bf2292115ca3b95ab2746557421a951eab5723c4ac8547791f6244a22bd149026607fc05f95d108ae4e8caae84352b564ca222bc0bf03fe04cc8a495d11eca51dc22b8cff0d2643fc04183ff100a23c442f94c288af15ec22b8fc326ee1b9c9945477817e07fc09991492ba21d9c47886e728ee4ca42bd9376aba30fec47d95d107fa29ec53e89152b5629daae8c3fb2ba233fc87f808329f157461fd8687081610341a582a90ffa020448594c29ecb3b4c3438dd08fff22e434387fe87f70d247b2407b86960fec041807aa6d71a1c9b5840aa8ef1a4c1ff88069ba30d246e854718dfa0d2c0b4927128ed452647881ff026657a4830869302c243fc36795e5229251c4ae8834903be577409680bf09be1eac99486e50dc6005c152831d081210d403785811146212c3ec825b29ea539c48a8af9167e317c61d8c1917ae319c9d88f050a2217542e98a63198a39c41f08a93128a14cca2e8024abd357740999562abcf0914183559f976a21345db5471aba2577409981ff017e567c0b395e52bce44e4a38801710da0a94122831b060d579eaee91490fb155664369558abcb57748a487d4a3a70d248e955df8b4e16d445155dd83fe04cc3b38d832ba304cc0ff951d20c233fc87f80830dce23c4a61556d99fe0082ab5c1670821557609981ff2746110447c54d9869622f28a4c133229207fca5bc7431df14dae1a58020a29304cc8a481ff26d6558c89c90ff0a0233fc05f8d7328fe020ca618fc311f54dae09981ff26d6512c0b4802128ff1d1c6c1546f8b6216d43d4536ba2921402930c3490e8e52dc1298016a42f0a7c101514983fe04cc895c7671df104ce2ee85010bba04cc2f581ff0f9a5454aef88b7026617743b891290b02178c7b385272a2a1f3445d81ff017e5364895887d2b8255348e9512b8f9a1dc445d88b7121a242c37d8fc711013d9e3e18500826704cca374e15aaba2ef2489cf6d29790bae041808501025352099c5eb02661f0401082eb026717ac45d80bf229207fc096877112261774a3695150bc623c4af184fd00da01ac45d88b7017e3854af28d3f0bc6177432c88bb08ba3da438f8133072d38562ee951503fe178c29380bf0fb63854372890d28fd244e2f58f670f8200847b382eb91e21774a8a87c10ee207fc05f8ed3297a22ec45b82eb12263da49b594b6922722ec45b95dd0822080c342879912253d9e3b885eb117602fc478914903fe1774a8a95e309fa1604036806b0bc622ec45b812d017e3d9c895845d2bca34fa895c8bb08161a1438c4f678bba54540ff95e309fa16043ed95d11c2b22ec45b95e69ba30aac208412d83fe02fc19e812d1ba2161c3049359244e3d9c8954dd1825a17740ff833d1ba255ac70a8607118a44e427f8377117a33fc03681f7242e08ba70ac12d0bba183c07281ff1ba255ac19e80bf2272558c93086f51c2949866e881ff025a1774ab59261017e183c89c80e52bae3682ab5c33d0ece22f26e8c12d0bba37440ff86072ad644e467f833d017e573432295d72ad9576e5fd880d17fd55ae3b884fb2255374609685dd0c1e039493081ff1ba20cf405f95db2bd244e428195d72ad557a62ee860f2bb6039493095e922721f64024956321fe1b94af580830766571aaf5c33d0436005c1528245063610241b78282abd31f54aedc0ed0bba0cf427d922700de102412082a305360a7c0b3951d29f31b9ca61412d9c12576c280877103fe02fca7c8cff067a04b446286571ae104b605f81ff29f233fc28084fd00d61dc40968dd11eda4ca2af2c6e52bc9579e00b8245296d576eaed850085d7059c37e82eaabcb005ca5b8fc705ea228aaf1c1672bc31ba434855db9a86576aaeec3ff054a0bac66695dca267144489955df9da6008270acda1076e3854ab954bfa97e0abaa5bd4b7002d577637e8016abb707fc05f94f91ba233fc3b884fd00d604b4aed51d3802e)) (q (ReplayFast.packedGroup 6 0x184aaa7c5e929871a3c34581610a9e01ba90bc16907fa47a4a9a4687886a3da490b4319817e1f3c18c86870e7a26dc56093f92c061cf44db8ac127f2059c2418dd10ef62a64aa7822c8d0f580418c873d15821f3c05f8687067a1dec1118259298607040df8f8d06da0e52a61c73d1582530a9d6c3c727591a1e39e8ac1136e2c4440386872c0e07041a18410ac0f005ca61560186321cf456089b70f9e02fcb0090dd2c0e580e19e877b0446580ab03c73d136e2b0486e877b02ce2a6464d9607045a120c6e8560785ae0884207834b14f5437600a90dcac030c6439e80bf2c021dec1158223122a54d41fe9605814229f2b01c6690bd217ac040560186321cf456089b70f9e4ca448a932518be2ef460c91c50746059c23981d30f0a070c61580f71dae4f1c545810b12f230eca9bc5c91af92b064318ac0aa6b1abca9a53018c9a4c0296dd2db04593f9e0478642861f00647c3830e936f1564430880086331f3c05f87ab06321b3c4db8c6118d231cc5df872f26521b9437186e927f2120418e83431fce171c14e86ad0c16184c329870d29ca12e417f8433284f43dc2084fe798c2306c61e85111c9a3f9c51789bf109635ec6628a951146528446185b904c614d29aac46f284d26de18c86cf11a602fc3d589b726aa580462e8c1718ca30e44268f05198a2ab4482932924ce117c35686e50dd210cc2ee8c8b0c1605a4386953721b95806367932924ce245435686e50dd210cc2ee860b238a1c34ad2c4712a6d4d564db83190d9e234c3e780bf0f56499c2ee935518ba2eec60b8c7118ca2f5461c884d0e5e14447828a5d1b8629a4356860b0c26194c0628ecf21ee2e7c459869307420d7c29c88e90fd94d563d586cf122a317c6338bbd18322f5c61d884d07461444ad288c2936f1b8c18c4597a3d24d6224cc953136e0c4a18cc3190bba1f3c05f87ab0d5a1e141fe868b0c16184c3298645018a43dc9aa849917062d0c6308c69177e306c61e8ba30e5e14441d6804511862a4c54a8d7b198a36cc29a85330f16515c09285970ada03f464785ba893303143e787ab122a317c6338bbd183230ec5d0884d0a220eb40228f0514c636cc1f08498a6ab4d543bd822b044621fc2a78a7aabf321347674959840e0cc411d8958abef155400c42418482103c17e82ae86331f3cafb93292bf234fc2e185c11e66058418c806ea78f24546158c5f177a30645d083a3008a517406993c6abff19348c355fd922e319aafcd5f70bc6140c04783fd2bf2190aafbc7cf0d5e1acc03793292bee0c6618c9328abf717048cc55238b82548a18cc46f06464ddc25c83432536074c8f4840929be0a7c1658319072d57de2f195f70c7628fc047869502d257e2afbc6af26ee11bcafb55f9a9ea0272aa7c2d7081953d639f8741007d534e62e897518c93b9e1e48b04817f0cac05f807b0b0e1ab4a7a42018eaa3be205fc201017e243477351478bd200640b386949dcf01ec35891471dce0cac3e094bc8657451c1958ee7880201ea442c86d121d1c6e601842b17a90cae03d86b1017e3db4195431986320962195c07b0b0e08048a387712a9e1c6c2f484cd29a652cc3e8801f003a1d9c05f869503164a140b5806f0112021c0d7888504b20acc195934d118a12dc16984ba86570cac77354d380f61ac4a6955f78d661c4cac9d1a100dd534e1009593297a553c38d84cd0bd2080434a801d00f6062c0b581af228e161c03784cb003e1dc405f87ab29a631fc64d8891059a12e499454d38d2a062c0b581af010e02242c3806f0d2e137ca6282b3110e57dc9948323114612ec16e85b907324e9ca69952d0776230c5468d5b122a566aafbc18b2beb4a1432155f3917619fc8f455f181062202af7cdcd2a3d553e3b88767228e01ec2c3954f225157b638a84b8abd731a4af4c91717fd579e2e0954cabcb1c9c4ae55dd90be31faac8c043007e1902a8bc32326ee0b72a7ac7c30a09080605f8f6d040201ec2c3914729661ac43829554a9671f342825323859a201a97ed37708194b66782851126450c6617d8318840301ec35882008cf321b497e4201ab2201ec2c391470a0a080433c86e70dc61b3c96c807b0b0e1acc037867b017e3eca8a3c6ad00f53ece1a191e88cf30804268807b0cf25684adc4201a28e01ee03d85e9099a23c4100868a9ecb194438e4201817e3db47b294f500f6133426880ef040202fca8b95b9099a17a47d994b2aaab3524a4054b3810e52caa8ccf312aa93eceadc808b099a17a400e84f70b8a52043498fb32a3206144628722aa2f13e4a8b55d18b6a220aadcc6e50dd20062ad5c33d117955e60ed8ba2aabb0cf421983c92a9155565298a5f0eb6523aaa8d5511f562f42aa8cfab20be2edaaa4c40905e612d247bcc13176e30d45e88c2511ee2e6aaa0c29b00dd54de18e84b8aa333e3c7d954f580f608047b294f4aa2f17a43289578a283319c60c8c5f187655848a054f5899a17a437487cd29ea52cea598692a9eb1944aaa54c7922e2fec5fa8bf717fa4b3c5f95477922e2fec5fa8bf717fa51c69618bf29ecb554403d420180f613342f4868b00f613342f4801d04023d9434990ff298d4b6699487ab0ee213e427b87c10f9e499ca4a95c8a4cf5464632954118b93d96ac8820100f613342f4801d017e1a4c87f8fb315a61b9c0c28f652651) (ReplayFast.packedGroup 6 0x8ac11193350ab64edc53b85eb117913ce63a8bf10f9e208439e8d0317b20cbc210877b18e62efc5ec83a30f56081491f40ad80f6208439e83191a0602b43bd822b04464cd42ad84f314f617ac1a088bc89e7340c056807b10421cf43bd822b0632088c99a855300de156c19d9329122a0ec49d38a7d01c20dd21efc5dd01da5802130c5e3122a54d43718a7d02be1a3a056c319296201ec410873d0f9e012c68187ab04c231746388bbb182e2f545f68421065e4ca41ef8985187228144e28a2d14be13cc1d08b9f03b602b41cc85111eb21e4407b825d21b604ea502cbd517da0cbc4db89d51556543c1f58147051e200c425888f10c6241486e86cf08f2074c0e187850e42042432c43df97aa2fb46388bbb10421cf44db845f120624045028c3907be0e641d08b9f03b612ec25b831d0646116c86e81890dd24e321efc511227e27041ef4a05904226162f1873d0ef622f454c81f5068e326c53d494d87d2286c50244f3938a0f7e6618d0484c30c64a58807b10421cf44db87dd0f9e1eac99493251232245457c8b3f16fe317c5f78bbd18320cbc1d188c3151a2a4c5458dc313a633144bc902304c230ec28883df1096240447f8857100655dc3119125051e22bc2ea83f30f1e068c81643df8a2225e489f913b12ba3d643c889030dba1b6c398823d00f243bc81642618746230c5468dc32046306462f8b7f167e2be42f186e315962e8473b82611096215c42c880109e6156c047819b0c864fdc1ef4261808a185c1d188c3152a36cc5458d55152633146bd8b7f167e2be432d894d120a098437084970a1e165429a46e183521b82130c2df047a47143c881130a0e09824a6c3a311862a4c662913b151a370c73b804520462a546d98d7b08ce11a4279850f0a6614d43c5856d0e6244644a58927130e031c0e5812889e701141d188c3152a36cc5498d9d07d201e44a98a1b137a26148e383130396142c1378de9018e40b2236c1f924e91096210832f07d50f7eac1803e81ff0e8c1d68b88815b212c588880280f71f3c02583190f563eec03d932907be2e0c57e8b4318c231cc5f88c7518d22efc60d872f07624f1c61e851109e6213c428846d015a25345d181db27d230b414e8a4901ee06a40d180ff0276393449e80c514560cd45148d5b13a613842738eb7193a109435282911cb92926288872f1afa47f45158a2f137e08ec6ad927f1af62a5404c83371186098c299853509c2324c2dd494d875a011407e88c315162a544bc8db30c461b860d08126815b306c61e8c610a222d0c5c1865b07d2253450d8a4912da1b848e38ba3015a4fa45158a2f137e30b46ad8d7b152a410446185bb0a6a331413194a0a38f0eb402288c3152635ec502c5330a6a15b42dd446d983630f4630851107620cec5a18b830922117c23681ab034e188c5178cc5294208dc1c744f3987a14443978b4315fa3c1452e8a63198a356c4df8a9311860eb45d181db27d230b414e927f1afa3b3c19a833701ee06a427943df9f761f3c02587ab07be2fbc5de83b1278e306462f8c67109a30ec7828cc51526298c4df8a5d1ab631c43978b3f15f2230c1d68ba103b64fa461592670b921b746be91c713e113ce502813a87bf1f3c681874f0f5624541d893c707be305c62e8c65109a30e47828cc5155a0ec419d8fbb0db624146c992d887bf245460b8c5d18ca213461c8f05198a2ab41d88bed1f7613cc1ef95c98dba24121efcc1718ba31944268c391e0a298c4df8a5d1ab6144459d8af50096196c1ef811703b64fa461485c924fe18848e3c33501ee04ec19b8a05818a04042fc896909c239c21efcc1718ba31944268c391e0a298c1f08a5d14d214443978bbb16f62cec5cf83df008a14d42b685bb142a28144a99245238d13ce48a8c1718ba31944268c391e0a298c4df8a5d14d21cbc5f68b7b16763eec48190eb24ce27cc2f785dd0d5a184cae6957b0a720f7c89287ed102613ca9f4c5dd0d5a57329e3c33b0bc63b2c39f87410ed2568ca1d4f5588be3d52681c76d065501ee3e783190f565864681876d00f5340e3d583190f9e58646818c73177e2f641d18eb518e62f645df83a318ea2fc4210832f18d231846e1927f06be171c06293c70c2657229e3c6e30a062b2c047953927d2525a681cfbb1a0631c45f78c67177a2f5c19783a31186317c397884d18322a3454989f1198a171c4ba8f050a0e30ec3718acb0c8618ec07b8645278d340e48a961518ba31945dd8c1717aa2fb42ee860b0ca6213419784210c2619145cf80c518720e847828d0306bd586634b86ad2c3231cc5f88c7517b257242108acb1bed58667dd961515f22cfc5bf8c5f18e22fbc6338bbd18322f5c615832f109a1cbc1d18ed7151a2a4c5458d5b13e233146aa90c10b9a17244ba9457227639c461d850f21d63214565890503524f1ab0ac91518ba31945dd8c1717aa2fb4614884d08420cbcb0a897114ba534c78285071872178c3718acb0c862e7c07b80452c2f034c1d08124ac2b370c93f91270b922e7c5658c3886330c64a5e5613a7461a4445d87f9081d0c6618c8835108605849949611a6ee377e1a18ddeac1f4d64714560d9aa63c12b05c4dd0105582637d8ccaac0f30642888c3aac0721ac4514f2190d6243a18cc3191e4223c29bcc48326f13a861a58ea086330c64a5e5601a6b2))) (q (q (ReplayFast.packedGroup 6 0x43dc92a43cb864a0ff4b02966282cb0f2c57f8164946f347c745416582ca1b8c1e586cf193201fc51b43cb82ca1b3c3d586e324ce4ca40b286e5122a1ba48e2831d18561b8c61d85c900f6315462f87270d9e2464b0d961f10c64ba48408bef0fb23064288893d065e4c949d3807686731fb466f8a4e84c320ec22588fa82cb059464c826111e222547928cee84c320ec4784165993201ec48a932918be3154615833929622fbc0b2826118ce598460c83cb1d3e518c2e18d3f0e3e57fc0e984a300924c3c2bf8502a61f0f142e18325017e1634451854b0a9e45bc141821b166229f274fc4eb0e4e2dfc59f8af90f5601bc9d381d917ae1c7c1978e9f0b7251945d095ff18750f2e60c832518ce2fbc615807b18aa317c5bf8b3f15f21eacb1c8ba10796076403785c31a7e41dc5eb8e9f9d3e51746649120a0ef178c19283c5096a590c249c5c3017e163445193fd0a96221a1e5c3251e3d09860b2891506722fbca58807b18aa317c3938c2b265232643d5961b014201bc3ec8c1903b23c94275871d0b7222544478261088e06245eb868f065e178c1e54261a6520c940ec96390972196499885e304c24c744db4165922a0ce45f794b100f6315462f872718562dfc59f8af9265232643d582b500da05946339661183213ac24993a717ae0cbc74f8ba12bfe30ec7d1cd3f0b725192249cc1918ce0c8c15a8bef296230ac62f8b7f167e2be4b1c804917423a7c5eb965d1f4608dc40589a509264c3a74fc727065e034ca2e83a50eae2a346dd8dc31d3241c40118e9e9f470c8c036964d044a5974aa382dd048e0aca0b2c06d17de01ec62a8c5f0e4e30ac3d5882701421f6460c963d09d62f5c1978165059a3e8c0e9871f111e200c83b88b70d1d3e8e60c80a1104e01a462f89b714fa17ac9b194750d1e466429292850b72190c1e5d4651875059641383230e4e58e4b028ba10bd651741d2868f151a059482b8fa3040a56ea19cc9151856317c9948c9907fa59841928c190796598cb3285c31a7e1c7c2f1850303a6530c2bf854b14fa228c8e28349054a0c148b784092bfe104c21984ad00922e845eb828301a651741d2820506722a32b32c06f02c23c9479985a30d21598e1fe961b01424e8c037937714fa22ec0b082ab081d0f2e99489152cc230641928c9907fa01ec62a8c5f0e4e1eac21a96392c0a234c63394dd0796202c44a930f1a7e293c2818cdf19850f2e1fe8325086a58146338ba100da30ac275872707962f5ca2e8a8d1b76356c5348cfd2b36081428195170a720a3c3fa560580d235e4b1f9604acc301ec3ec4c998d623264367869700f6245462f8c5518561b8c61d8937183142069bb847109713266358807b0fb2598434b89150f564ca457c8b3f16fe317c62a8c19185652c43579535064a1c9c27582b52cc6319ca6e9081274e2f5c6698ba1193229744ae8acb1875420660c963900922e846698bd7078a0894b2e837b046e031484089a4acc730645f78c5f0d2e598c5eb832f19a62e845658c3b0b925442b31c6b31af20c94a9a86af2c9a4e9c03b83012c7e58ec53e50579b76370c82b89f0acc32454358807b0fb21a5c9948c5f18aa306461586af064a4ddc27596391742334c5eb846f2c99597e00d80f099a751740698cd3151959761e282250505536673594d8964b0ee45a48b311649596e5f0832f179159661dc8d98903b1d7c2ba881c96930d145a4565781ee08dc00856558d5a140c89c86ad0bba48fab29c09701222d8c2888534aca30d5c2fc564fac365932b25c3212c95593619283c5274e12d2b0dc5c32c35592e1e28445096958062fe85f501aa3a7a89bc6ad2c024954a3d80ed1af244dab24c2a31d4258fc53d56478bba182ab22c43b044a0cf41b956438afe1a2a1e5c3fd00d20cf421d8225079525164a28a17004a164a792d5350e321c7c0eb81851e4a19624dbc74b136e560eac1801696ab08145aa558390c6560a77fc7490ab6137477f8df8ac83177403686ad0f0a028489b947b15cd58fe10c82a105b958f6112832100d201b41e293a72c6658e4add837b1f4603c2b1dc1d30e2a4d8c451563987a258de0ed84bcac6b1d242ad8a9eac67074c03b530f98be30649878c2aac270584a9a96132c63063c38f52f18aa63b4a90bc34b242e4bc400a562f8e92156c4db8ac1228d4c1e19e930700dd58062e19600ac5b29ac6704e0b8e960d24705562b9da60fec2a99376ac530d2c90b562790ae14543c556258906120486e53a5a6b24e92b11c2590729437e00a90deac433f0447c561fa962234460291c526ee5876431831d08e24ba425c561b904a02fcb004aa78e922a9ab0cc23d10b20aeab0ac5770eb5580641285530d5e1632770c03b00721e3a195c7ab09be3b841954b5985962d62ad1c4ed102e1d6aa99c6b127154fa621c88faa77706bc9dbc18503b94e364fa84eea4eb0844748523f8c8a182a90fc6cf1a7d471e62d89a518c544fe9fa8390a26b01b49dd50ef97ce21345f450db81ca495203dc07b1952324c2024f5981121ba47994cc38a721fb2649c833255d2c4648f89f09493041401f4a2996c62c8c24b4a0586761dec1bb873f0e82568a4c2c76f1056487a279c7310f1501ee03d94bc88db49d423682512a650c661978bd2815b583c9ac913480f70c64681807b0e7a208405684f30ef6) (ReplayFast.packedGroup 6 0x56c4a75829c867304bc4db807b18e631843d583cb067231a46a785dd1c521a2c3ec8c1b2caa44e41928c3d22e62f6464c9377125e170c2bf81db11462e8c425960d28b932668b99639193145ce0b38433078a12d492a964508e221fc2a593f89a9f04bc63a807b136e0f2c19c8fb518ae31843938c730f5630b48b98bd91a9e0c9460d8e5519762a4c461945d07322e8c2379234a2e726dc2199661064a0f1423784b4879704bc63a89b700f6315c6398c610d2e1abca9a86ad26ee0c8c1e58c2d1f6a45cc5ec8d4f2c72306c5d192f189d6334a6a7cc5718e631843d58bbf196e0e8c6a75173936e54d4b30846f2c950ce61fe833901424ddc53b882525e10f2e21a8827054658bc7509517079629dc10c953d081d26de9948947136d326e41c88f0936f3a2499443cb8d0205a4ac08a7686730ff40508a7705560d241fd840f037205846bc89b682cb0d24207412f82ca3174097833915fe0f2a53dc46912090f2e36787ab18061ac43718c3907962fb446e846300fe4cac42689051556297c7828c1686730ce409789478d6223c43fcc8952c6233ba1e5c6b123e50ce6744812e84f30bf4205412f80f605946298c5d0f564ca463888d107960ce436786e30dca1ba461c90dd063a1f6460b92cf0a2230a413c8c6529a6213452e8cc51b762ab47488905040a117c1dc95b104963ac425d8283025e2d0213cc6ad0bba1ba437290dd063a218c98789471af2062434987f908ee09e425d49478d5a177405f94e50c15124e197898e86730f2c209816518e22344994807b18a631743938b7b15ea1eac32d8c1709263194406884d1936074c19c8bed128e30a435696551872539c78284df14ba4954534947b14f50ce662e8c65109a314c4068c1711a21c9c21a937722e654d42e18c291a7e13ac28194890a720ce264dc16518ba124c632884d00f6314c638880d26520f2c60b841311a21c9c5bd8af50f56196c4978bed128e30a435696550e3e1c7461c94e70b86194c78284df274e297492a8a6921ee29ee3f685390d21251e426880d11a21c9c27592972912143c2858a4f1976337c55187ed0fde23b414886a50d46251a497c43526ee54d47c44493a65201ec0b28c530796305c6388c5d2c36124c61492c3187224bc0ec81d3095a128c6bc806f136e0b3464d8b3114f524be0b28c5d00f6314c99483cb182e31c42498c29258630e42f1961b26ee24bc281868f011e36560c495f4925f059462e807b18a64ca41e58c1718e2124c61492c31872586c9bb8bed274e2f5419787dd0fb20c9420988d10e4e2cec57a87ab0d2e54d415a82d7159601245cf80d3210628745118a271a66263c65d89cb0b9e173467e835f04160e6449784bb050626cc23c8dcf0532051c6ca53258b921c9c5298a2d14be26447d583e50bda269419b84e52059499e50e8e5687974ca403d816518ba1eac1e586cf0dc61b943748c3921ba1f6460b932518ca213493353258dd21b9486e831d1e3e4c3e18e886325d10f2e1e5816518e22344994807b18a631743d587d9261e3194406884d22e7305c35685dd18a63174393868b2caa14e461c87ed22e63c12987c3252c72012435685dd28ea0284987868f2ac632621e5c16518ba0f2c632884d00f6314c6388c2926521eac3ec8c17064a58e42758049173e5224a738a4f14ae340466f8d69134a338411b85390a061a5ca9a85fd2cba034c5ea50e188de12e21e5c16526520f2c37286e921ba0c7443192e91dff11dc25c43cbac3605946148c7111a24ca403d8c5318ba1c9c3ec8c170a0a0c94b1c84eb258601245cf8c390bc60f2c5f68eff0a0651d4347808f028e4c3c5ea80d321c20764afa50e1865e108425e84b90732117c1af90e114014c3e192961b2c9e01dcb198dcf03b259740374eff864a0f2c5f69639173e1eac34b86b32a6a35e4b1f930717aa1084069832f0bfa28745138d0113963bfc1af8a7b073258ec25e5307aa6a0c943598d792c7e593c03b965d060258ec02043cb879602849d188272c910f2e35995351af258bcb24416582ca0f2c89bc6b71a6201fc4788cef1dda0624a2592548797245403d87ab2652317c3ec8c1907961b3c37186e50dd230ec8e2913718ce5374933d2d9230f03dc75851378dd21b948e28e9f864a218c9748d1f877251421e5c3cb265224540b2807b18aa30643568c5f0f56124c63394dd1a3e3a7c5eb965518763c146628a9328ba2e84792c653230d3a7e60c8c5f0e4e1ab43d593a70b861c7c38c81d30c8a30ec7828a5d1b760cac86d8ad30f09347e60c86ad18be4ddc21996550b862f5c61d871f1e0a076c6628ba115265172249d61b0f0a4ddc9d3818908b635e4b2043cba652245403d87d9064a0f2c37286e9238a0ee423b84b487972454994807b02ca31543ec83252c722e8460c8c5f0e4e1ab42ee87ab079653742498d1f17ae51745468a931b763314195895d247e30ea68fd4dd18ce0c9460c8c5f0e4e1ab43d583c500ee58cc25a81d91a3e30ec7828b6108ee29741028225238a36ec67d806f0b820cac405854b0b19347e35685dd0c8a538c305449398ce234c19296391742306462a8c5f0e4e1ab42ee87ab2caa1a2c61d85391e0a29746628a6915261fb43fa88c328ba202c147839917ae12d4b228493260d0f2e48a83252c721ab42ee80a10f0a558c1e591371933)) (q (ReplayFast.packedGroup 6 0xcbc06294a7179d452644492b70faa1f348db8f311f761eacb168bef18ea319c6158c1918aa537478285c914ba3fcc6dd8bd7229233f2b16d2b70faa46dc2e080890f9a3cc43e987ab2cfa58b4b40c617077a3cc462b8c0f1842313c5f2948f0a22172452e8a6324fe3fcc4df832d179a1884a4a80f718f331e4688562d8c2e0ef48db967f1756304c60d8c0917ba4c94a9a832323320b6c25e81db0e262e3c6e28bc52a7a287434b8e56a64b20345ee8b5b15aa1c6438f865703b22e3cae593250a7258b2b3fd1b712ba538c52e8c251b763a44102949508ad59f63ea91b70b821f3479887d30f564e949ba94e329c957be9828bd8a9cb304c4268c1aa9c7172427592c329c64ae45df869713fa1c64963865717454dd69ba8c56a9c74a4c9618fb4a74b30944268c2ca56f022403586af0a96572a444c90d2c1224244368889017e4adc2ee8e290d6a1ae4a7352b78faa2424436884b2c124e9448687cd0f56538c24694a528423a4c9ef8015149628d45268a830a2213ac95b47d580f65394af78ab50d621f54b3dc82911e159e616882d7097125564aa8eb6aceb177435b8f3ca9cb57bc03d94e52ccd4d1e4849347121959be41e86bb11e1539603d94e52bdf01ecb3795ef29c6246cb3a564dac9a243ab3bc1810d5159d66e6962f121a58242468e8cace7170c3578d3eace3170c9d355efabde01eab37cc6b2bea01ea9a3d34723bd4d1634593450d293f7e8608fde825f0354097566d88fa11fc86e5073a0e630e2b35c83f04421deab34c5af0abd549e1149526accf1ac4484964f2cd217ac744890d15a6599c8ef56698d623cf2b33c5af0d2157c62f585e9299a57c2b32c089003a15540b58694acc70624037566182263e1ab0ac5732c2959765e68727179d595e600841517a559562d985af09ba0212b27c089010e2202b26c6ad1c51592ea9a931d0d1559263978492a68f16cc9a34a9f8ab22a7aa6fc90d060a537ab22c48d2c79590e1e294a6ac831c9c6284cb58aa632d2b1fc47d08fe58f600c93daac7701ac2c595caac6730ac61d8e5717ad58c6436847d121d58be245890c830b1a3c38f81af030a555ab0fc1af28f55816246848b2c0958362be8694ac0b582448493df002a3a4c00b8019109629347828a4aabff439c2109332884b235c2124e299c5249540dc947aa99f20ec9014d4f8ab2353a997d32f299d57d6486848d0916582486e449391c2124aae6c47d28494ebe1a193aeab770e8c58655b196de594c5ad53af890a4ebc9a7558f802e006451a5581890a243254bc811152d551eaa38c0e8b2f19ec2cb5579a4aa2c141bb821f26b1539635894e4aa8f31346108133186154f66048c0b178a1724249551197ce2f845ee94911c9953ae6118c1d2bca3022a73c48d1387555c00c89c2a9cb242444488f0a74b178c37b93a52c1224344368fe7061d538eb048909121a21b4a6fc48d23893f9e37b81bd03723f9c34a54d383b21c7aa61c3d1097552ae2438e0b01055286a6785dd0d1e51ec30940ef8e92156c077548990be32b2a1fc803117210421efc06907bd4e9637b8908954f17a45535363820e00fa998c41308720d7c1978bf0825f0334033407b80f604bc3ea4e279ca6389a995c6b70bba23d4478843f1f8216242bf957b24a94c1e3938cfb00ce1d6a91ad0f72895461e5e083a5171545ce1518ea0a0ef05a40424ff391ba3fca7d1c2d705a60a0a6fbc5e30795353e54f93a4948711dcac746a980b6290c35443cb8bd217ac9cb43398556080a097c3cb15fe0f2c89b812f18360f2c19c8c6118e61eac61686cf2a661b8cada8c3d11863b440994c999dda23c24dbc3b908de0e52306c0a701b10f2e0979661183631d419c86cf00f6315c6398c610f561b8c37286e9187a4fe49678c2d079633cc5f89329136e230c1cc8c9917b21834abc945099331ab42ee86e50dd24fe437195cd08ee3ac4b278b4129be512c86d49b78dca1ba49fc8c1b18c21b8c61e85110d9e2a2c4bc91870c450f2eb30812f06721b9437493f9063631cc37186cf00f6315c63087270f564ca423883cb11860e6425d84b503b610cc5d183a517b10f2e2388c1b18c230f42888a93151633144bc94a12cae188a19cc9b715fe0f2c097833917e231d467989b700f6315c63986ad0fb2306c64c8bd90c1a3c945d1460d865e108435685dd18c21c9c5a18afd17061eac1d288c3151a36ec6e189f106563ab49af91cd1cee34141af8e5d0416031464e860d0ba6191461e4c998d5a17746a793a7088e170c38f81d319320074ab190da9a9f0f1419286ad2c6601dc25a81d9067611dcac6837527f201bca3d854b0d2132660b5878487970f2c0978c2d06722fc463a8cf3136e01ec62b8c610e4e31cc3d58c1b09d632645ec832f1a9e57fc7d18c3c9a9f2fc45ec84211bed326603d89b707961f6464c93a70b861c7c69f81d30946178c19d868b1c324f442a58e6e993326dc1e28325025e58cc03b84b503b211dc9fc85c11a7e178ca3a9077159701bc1129494879704bc616833917e231d4679807b18ae31843938c730d2e0f2c5ec832f183613ac6698ba3159630b461e829d2a2124be827943f19390f2e0978c2d067226dc03d8c5718c21c9c3d586b30d5e54d49d383232cc258cc1e28077044a58e460d871306f6012427580c501e24c1ca55801b0bd6) (q (ReplayFast.packedGroup 6 0x37ee19d808708f209648eb446d88da21046bac0bf19eb177435686510c1511b619d83b70bba3cac67a8b452ac6008486d80e51aea4d62070c46d0faa03843e883dd076e0cec96b8cf912122dd46fd95f11cb54b5e19d8d030e7a26147658a050bd617a411194d688db1f5407087d108da0edc9e351f7a3ee1e2a236c46d0faa03843e883dd0f5631bcaa9833b076e30dc631949b182a406c7828a63137e188407b8abf1bf6492a236c7d501c20f742364fe7867e37ea236c73d0fa2340c1db833b1d9626142f585e90ef611b4111803f1a21038607092d70bc60f74187c90d268e24247f391f5060a0c3a940d2810c754b5e07083dd0faa37d4a404b2189d6306a070c3dd18da0f740708b2125ae3142590c7d51eda24248ef85af0fae0f3467c833b079622f4590868aa5af03841ee87ab184e305427592d6a8e30f743eb40e18faa03847b6890910ee21d47b2c48d22de3e1c68840e187ba52041ee87d51eca0f3419d8abf07963cac45e874900424c94a4a9643044a0384037532580d601b42a986af2c96572a7b2d32f0fa93a7600a958e912b081474e43dd8faa3d9444a8c5f0faa0f7455a9471147e2f9c5e78421065e1f543e68c4d1822308c2758c610fa62ed461994a71732538c99254a7874247b2a38c7d50f9a0f743e98a3f265d22561ee87d5156a1f4c3e687ab28e2306c63a94a70bba225461e8cf517b23ffc62b8bbf04222fc4210832f0a222e8ca7780450742271c5488d9d1af6331440582710a6a23acaf254a78faa1f341ee8ab528e2315c3938c7519e62fc460d87d3177e1eac6168a3f053a4cbcb0f8bd8a8e31f547b287d50f9a51c462a872718322fbc1ee8ab529621f4c3d58c2b147e30ec2e4932f17ae385419794f2a8e31f547b287d507ba2ad4a5887cd147e245ca538bfb17ea51c45fb54a78faa28fcb0d87d30f9a54f46078c2117ca2ecc61894a729c62f345cb922d865e48b2a9ec7d5147e54f45f08bdf25862f72a9ec7272c361f4c3e687ab294e538cb3e8bab181254f45e28b8f13820cbcad7567d8e4e59f4b41c51125862b645af8b1f175a2f1c5c883a1161a271c4e08cc5243a23fcaf25681975e2fdc5e4839b065e3b8ab3fc91717e94cbe6a183b719ea195c2f585e9265e2dd2b3ecbaf183a2e4c5e4832f084259de1d08ee2ac3f0cbc10894f3931e293c67e54e3877a1f4c02581db0cae050c0a2871d020a1acc0794b5589d6015c196898f149e287467e8b550bf1015e275837506e603141028056a94f0f2467a94952b4e17ac2f4932fa0de46060f880409e4f46045d74cf5876e3cac19d952b117a492c3a48e00912b1774678932f273522267ff8cf50d6a1a44aeb816b037236821eec7d507ba177435686510e32182c44a80be87bb0f744448f27292f318462f9325922e2ff2793c7d50f9a0f7444487d30f56196c51f8f269f5f0cbc20a8ee29e4f3cc48c98faf187631d46338af916fe306462a85c90a2253742758f270f16203c4088a5d1ab64c947604faf9f5e523660d92dd922e2fca7d7cfaf1dce315a7d7d1931f5e31a49618c349f5f3ebc95bcbf7122e30f27d7c4eb1f5e295c1f08f310a2214b42dc94e2a32730ac5fa8ffd922e30b2773c91717f538ae275948c9c53159450a85ba87bb22243ea87d30f9a1eac51f83dd1eca38a461e8c33181630ec61a8c1d186258b440684eb1f5e54645278a6b1a0233844d28539077a08dc1ca838f11764d12714cf311f7638a45f38c4d18b2308c6088c5f09d620342e483bd23b63944196832f018a0e441c78bcf1c563b9a7b2c5dd0d5a1e143288f652c3e183a714cf311f760ef47148bef18ea319c6158c1929ba3c142e4851114ba28a47f980f71b422f5a714c3bd1e6238a45d58c13183630245ee8c0f0b923ff4196832f07220e3c5e295a71de6026c8a4c44523253ff640683bd131e49fc5278a5d1d2232dc4d28205178a08dcad395089c530ef479885111c52257452e8a631b7626fc8a485c913e23ff43105149877a30946108e91040a115cad38b749c53144479893a526ea17242758a2901ee36841c8948d065a45a2514d1fd0c4208dc515838f065a27c21eec8890faa28fc7dd87d30f9a1eac32d845f1c524b74044858f2292212c1ee8c3d17c22ebc6198c0b187630d460e8c31101a13ac7d79519149e27545558d01120a58644d28a29046e06945008bc92b4e344499f811487bb1f543d587cd147e38a496e83bd256e3cc47dd94a70f561f543e68889147e38a496e914910964adc2e080891f76196c1ee8c6715f22dfc6158c1918aa3c142e484eb14ba53cc6ad880f102217d4992d6770bf10f763ea87cd1e621f4c3d59681292e2eac6098c1b18122f7440685c9264a1a5cb3e8a4f1976337c4c78aa30fde0f74476567d901a3a4465b8205292a2f12a4bcf312cfd4b7696e847708f24f7a51fc64b0bc628fc31d932f811e4d1296ecf311f7611dc23c93f52666471400b80150032439c5418a4b146a293419785c909d620348ed4e298f9a1ab49978e28a29322243ea87cd0f5617048db9149292e30f46058c3b186a3074618880d09d654645358c33186a2034b1692970a0e4b742db54978c96178c51f94970b564d12b16cc3d109a30d28a4d2b70faa1f348db83bd1e623eec3d59149294f2f9c6268c591846304462f880d0b9213ac8ed8e51065a) (ReplayFast.packedGroup 6 0x4fee1d894d0a77f1bb4a2a531f867e4efa922c08b263d159e2b392449ef31cec7bc507d91fa52c20d7c1af2b7d241e48393fa8c6b18d483e4ad7899a2b5a02ec2db00b9514647088dd18ca2ad46394d03861e57d24e1c0a505310c3e18789c31a063c1c35883cb1d1223c471a882f0312063c348871f0ab217128ebd1d70eed4ede45b85e919d93cce2bf88449a070c3c3b2c6b107963a2447882db0eca38d4681845293870c3c4e1830f15fe54cc3588e8911e238d4677818f03121c7c2e08f3294cf3c6441993b711e21cfc53382d705a63d04a3688a6a7ef0d7c24989c0a7b7105424989c123094edeb3788331a1128fe6278c131dc62eda187ca3f061d4c0e1c088bca44330543db8bb89f770a547364e978baa3a5a79ec223244111b62c38774861f3cf40708e3108da31b42368c0517de2f5c20a832f185630ec2e48c5f061e03847a88fed177a2e84893934713823eec633872f131d477e9ed93469ffb195c5ae446d81c238c42368ffd290111b618780e111923ff41e088c71eda195c246890908da1cf443a910f28425294010446da3be16a42d7846d256f1c7c9db86909ffb0c3c07093031fda3d449a392b71ffa2ff48c4c91718c13ff66798ffd17b62fd45f98bc3180e2ffc5d485c90f6e0cbc397884d05413ff67fe891717e13ff68c48ffca68f1cf441087750eee545488851898b9253ec6799189268e0cbc8c289c1131e1cbcafe8c68a60703847b68ab51212231cb04886d0cae1234a529303284257fc51d933327be3a3400a8a83006229348c285c91382592474953db8e7a20843ba87772a2a089c10e9334a78f1cbc63152d7844633b28ebd515210b56845618806861f28fc1878c2b17de03848428c75296231b461d8c5518be306485f832f1c622f5a85fc5c90e4e42fa842c30f121231b4b0494de861f28fc18750198cae4062187cf3d210a31448428c5b210a49dc842948101c238c41875085a10a0ef40708d89210a4b5c1db83c10786475c5f2949117822e9c5c5934ba1b62f728ebd08507860f041db92d723ae4c966268c33179e2ed45cc85c921b630428ebd085076e53ec46b83c125ae475c5fd8b0918622f345d985c9065e449c4e0898f1e622ad448b8c56a3af03844638727210a0edca7d83c125ae475cb408e02a3af42141e083b707864b5c1cc85c9264a475c5e19347922e2f62992cdd71eda2ad4b04848b091a5294b0288f728424c0c00a8a5d006249fa977c8a7114a209c44352d7877a2f7c5fa841b1842308c1cc83b707822f1cb3f8bad065e2a44616880d156a3092916c5c921b70e842144ca788420cbc46b8ca7256248b486d8c3d2cfa380a86dc7270b92263c4f889c114ba449c86d8baaa563329c6048c1d2d0630b27bac32505160a340f89357046612f416c8f74a45b1c9c5c78b930b9242fe85f90daa3af0cbca7d91d717ee2e349268bf2a3af1c9c19788d72312034c1af89c1131e245c14e5189922e2e8a89ac205256141be16b806e9ae30cec2f585e920de46046b850db8b921c9c4c18cbb09d61ebcaf294650eb6212c977508581c22322078c0b5030e03c283fc7b11d213e865f9908517193e4e39384eb128d3cf607085189dd3162c2c188a69cb71edc5d94dfb979e2f1c5e68bc925262f12444c88918b511b634b8bb917d62f4c600965707360cbc2364389a8425302070c0e107121ac4744966f11e220a46c68d038312063c79986910b461c7a521c11124951f5678c966f1f811d9674486b120fe328c66885852b82572a1c4c7d501c21d941e086b1147e0e22502d01b2769270e358807e928f46242fa476581c21f5c4a38e8888072f6460d8bbf053a3d121e5c6b11d1223c47e0857f0b0a5704b1d4389957e0f2c79e40b785b24d2c05b837281c30f740708c5a830b1f441db87651d9502de05b80f081c3038451f87d481c31f540c28d0319ea0f7463683dd01c206143ea87d1157e2f4c5f58c37184e2ee460a922d17390a8685f895c830b1f540c285dd0d5a33d477494a0830b061407083dd0f560a84187c90918da3144425872717d630dca4d8c1517a6235caf2832f217d0a862f1830e830b1f541ee81850806192caaa4185a8e20f740c28389054254d2201d4b518de554c6288c37184e305480d9296871351c40c293250a0a0e221efca9b11d9061605087d507ba100c1ef948107822afc1e593250d1e51d42e28185010e290a1efc0a10bc61a2c45e808f0e96190c9fb803e87130f7c1c44889986e309c628929318290e261ee87d50fae520451f83c10d661abca9a831f157e352402483cb0e26514425e84bb1f4611e41c48247138622f4b32874c87bf0f741ef9480854322dc45d85eb0bd2008412382a12b310f7e3ea947107821a5c07083dd0f5654d451f86b3063e232c55f87110e2601241e580f528a212ec25e83df08be11e416d8fa30a4e4f6c7d0823707120e347c98021117a030c4258725028e1e3452e8d5b13a622246799512911358cc5d0446d986e309c6ae8b9c88b31d0470343df954e599429440e181c217743ea83b7067611b468187d107be1d9489a935900de486486d860b0caa222422c83730446492c01f854f2bad22262ee833b076e44d49ac860b0caa436c90c83df00de2814111877b0afe2222502c33b076e492c6fd81148ecb1da43b28a0488db1f5407083dd08d9))))) (q (q (q (ReplayFast.packedGroup 6 0x33448f7830f0dd20edc55f8d7115a53bee18786e72b820c3c3738efb2283235c46e8c749df70c3c37394811df60c3c37386cf1c623d443d5932f2326531c8a0519398ea315c9678c1a9df73bec18786e723253fe618786e717b22f247fc949719262f4aa4bcbc3122e2f5a7fcc30f0dce2f645e38bcf179a525c5eb86b111e2202c7fc92a517893fe67fc95eea92f245c5e151158e7a4452a46c48b27a14ac64b080d6a3bf0d1c08a501384523bca77dd533184d28a618e882110c6227a502c3bf283902a6054834d140a28a45f387270e5e2f945f48efb17d5299e358967a94531b9c37286e90d9e28a45338c5b1d260c741de90d308ee3cc498784ba94cf55fc458834d0e4e4ac4533964118da108461b8c15026628ac6e18d771f7f2ee48938b5d957e2e72533c34d2be2434c024834d18aa30c46078b97084204cc5158dc3224e57945d94a2994521ac44788a6718b61cbc5ae964094cf299c03f8f3096bb20a46314a298dce525c373834d0e4e1cbca408fbf14521f348ef8b5c9f7f315c6348efb8f9a477a5aed5e918cd28a67738c54940b02a437386e50dd228146118c3317ce31842e4832f11ba263c4e08a2916ba3bec62f4b5d984630cc2e48be718c22374197898f138226d46b4834d0842316caf88b991822034c6d1912706be13ac5da83991eba3132514c32f18460d345fe8415230a245c5cc8c5b18be195c53395710fa62d72502c0a90dce1b9437486cf140a2f845ef8bf11f7e28a46548f071bd62f94877880b254a2f72514cbdf266652445f0907d17ba14449da832d077a11dc1c8838f01ee092c51487b7174d3efe5f88ea90d6223c45ee8beb10162f7c533882317ca43bc9524ea997b6329e48b8bee940b02a437386e50d9e329c5028ca915fe309c7548c36940b1ac447888f505b6104c197834d1c6a114c0c78fbf184e17143918657186e281446e8c1b2a92563a7dfc6b111e2202c1978a67104653147df9013187a2fdc6058c312c5a118c27587af120a546455550138b9226d44f889bf155204cc5f98c1b29ca118c4824fbf97ea30847df952c994f0cbc05486e70dca1ba4367834d291a4ac46538c3b18ea172446e89b5137e56ba653c34d0dd21b9437386cf291a4ac419788d7194e30dc2e489b5137e04cc60a4ca791ae0d34a4692b1065e57c465387ab0f9a1f4cafe9013186157f646b8421065e0d34afe8c3d2cfa302aafec5c9259e263c5c78bab1382449a653c8d7065e329cafe90138b9226d44df90d32a8d329e024834d0e9e3dd46539012940b0cbc50255fda1a630c2af8d01903b60f5432b87d3009605140a181051f0e03cc18e847714614ac66159277184e57f4613831d2be21d3c61380492bca4ac2afed0d3184157c60ed83d5289d57963e98f7587a63dd4909548da3265234ae0cc3d2b7f2fdc48b8c3aa91b1724adf85c9065e235c4da89bf02665232adfcc751fe628acad7c1331831563e6039185174553f6a7e93f8ab172fec8c28b96ab0f434c5f5557f99523c1c7984efb95fe316a569c6931df62b4aaaece57174549de00a80192ab93aa662892771d51292e00a8019002e292a754cc51182a13ac09989371d5228aaaaec01715053aa66dd8ea8aaab302c20a9680aa9327044bc8132aa7b1054197918515c62e1a815c309205554b67a88bac94cf1f345335513a1824c1a054c30f01c231740548c6b0e4e1cbc6328c53069a477aa28c32524f3012414640a9aa260c3ca288c53194a0c3c6388c6b061e514462980e1069a477c0544d0381a6368c72783628153544c1878c2917da0cbc61c85c911ae27c4515899114d622d44ec898f13822874a288c5318ba2cec5bd8af518ca340c639884d2a5a49e45cf81db0e3e305cb3985c10a2204cc937862112061b745008425028e02a414a82930d22255c2af84bf124d49e621088d7065e034c72b912706c6239c35186a50fde0ae414a9278aa5b544c1878c29187203841a686970d6654d472b884306462e7c7cb889f03b6221ca96830509be12e416b877caa2f29b44c15513aa260c3ca288c53192631aaa28c30f17da30e46148c5d01c231ac1979451217e305aa89c30f265257d4a8f550d88c25402a6bc0d50bed51ae7c3946aa59f1ebc9674d718bc635c2521c01b148550ce0e094329673111c59c54498f5e57929d4c74929ad4c6e2e593a8a4af0d1c98d4e17887a495a707d4491c1d2ace559899d271532966528e1719453a0e43789090dce1d0c378890b0382373c3d48e8305fa2024a57857f2641485e0b49216830b3b6c0c254fb80d2584aa35ce6f28d52de61d08b789e5b1ec47964f3f8ca23cfa521c34714851fe602e87f88933025424c54f788e25522120c33d04811a1e1a48686a9db176ca7654f38bb653daa19c08728654d4e0369352967301a459c52a78f6e4a9a8f3c33d23cd3d961828f64a9df58fca8654e388e25572a6fc7b12c31536e0369516a32b07048ca54d7916e536a9cac5e92afd23be4779394a8af1cbca2b53a991aa4ea2a55c877295525663998958a9a320ec8cc54c1865e561aa58c6452b150c0618080a09403235c500538f8de64e3a757c7471d5d52863d688c2a08f1934823542b8dda50aa98cc74126314cf62ee933ca1db0e8c87652578676495a75dc2571d75384e3a58e12a8e31d04b3554658dce2422a2ac6b72c8d) (ReplayFast.packedGroup 6 0x35c43d58527011614a409883fb2c521174a568aa70262482446983fb1e6258a4293808701163ddc1a18abf241e04549ca83971df20bec128874d09b6102434584130d2e100c96e8e2b1542297c6c1948f18464e94a754e2babd623b44068ee69b07294c52f8e2b291d1176043845d2a6a0a6c18b88a300ba3c0a6b8c5271ae204c2553ce0b154e020a6b8c08724120d0c55f84812c5204541cb82fb05ea1024208889f15ef0584b0245279eee0fec293867f867a2afc99783b71ae22dd477c81f71cd5149e098920907f63ddc9168d830a4e223c3d58abf2312483c7fc85af10c24adc798869728ee100e616840318ad149e098920907f63ddc916920906862afc8c48ff90b8219fc451832705a601a416485268cff17049049189157e0d0c9a391ff15ee5814293c1dd081e1c7c340867f2bce3be426b852688bb117432b871895ef3e0c57b801f002e149caf35347a9f635e2916c6e50dd253fa6c1ce31026248241fd8f77157e483c8c48ff90b824fac425886128ee360c616520f987630ac62a8c1917ae2ef49168ba09ff328ec86f8e9d27be292c93b922d21cd3dde7a881309dcb0b641194e81aa6a553a6c1cfb52a99329e00f902888bb1c7c9dd81dd0d1e063c7bb43fb82621f349048abf1eba38c446388c9268e0fec36786e50dd21c14268848115a6360c22e8ee51d012b4e31a939488bb0d0c77c8d830e7e05a422e8cfe89a349dc56993f887f704c47ae8abf0f9a48248c483fb011617049f585af256e1abc35995351086229c1688f4115de134427e43fb826248248c487cd1eba38c49a38abf194e12049fc94fd07f5329eb148d83022a4e52569c019002a005c9ef8a4b1d26437c52685c90a221edc90743fb987630ac62f8b7f167e306463394dd238a2ef45d085c90a221cbc16f87b7008a25d48fb8ecf14c6165436e83e1129904c645f8131015302a41878ad30dca1ba47fc8ca6862b0c54840413182621b94374946907f506660ec8198a8d3352423783bd0e1a12ecaa182f52b8d0fee09886e507f619eca9a83432c3247a26fbc73d05463dac4034ab98cae2ae43eb88c687f752041fd81310d9e31bcaa98df71e621ba437288f511e22afc21f93730afe33fc5a094312442305461b8c271c724c9251fc8ad11b2309451f8bd0a8630d0c1e094971b9e0e421fdc34302621b94552961907f61ffc3a5956c9bef37dca40445d8abe47a422e4df7a95623d21fdc1310dd21b941a18ef9221e2a943429688826349c41fd8131296a55cc09885a31bee1f5c28c4df78b4604c4a1883d31bee3694743868ea863406432b8ab90fad21f6b4287750afe01ba098c5a308de50c42d1846f0b460fec43e83fd06860ef46c181312a8636942f4808103f251a21fdc5a324e25794b4586970d5e54d49bb917307f654ec45b874b2ca954eea9d880b11110feea9a917307f657ccb2a568babca168c1fe80a1004211bc1de851916921f5aaf2d5e50b455a1ea9a93a2acab00843a4855b01421abc2828b15154e595429455738d2e2222aa6cc61187a306c9528c56a86354d4b1495f31b05168e9389480826317a429388bb07fa04c40b086890b4650c4aa685bd00de13f414f822108120b6c90d5431917655ccaad83c31d0d168e2f494cd2d0d04c645d83fd0d2247a420894bf054a07e400b91932a86168c08a81310e3d360e6c183431df21cfca7a9430ad135a249bc8020ad133744b43c03f2ab55a163bc82d90ee95a0eb4081672c5237440405681810e02248a355e384560de28c4c167010e0d0c2419193082247a4b14840b021254d4aa795d7010246240fc8f59013e1176035845ca4e31ac474492711ca6110c9b9858519a21c7c38c95e30cae0772b3ec21120ad39ae58288bd1cd64f2ab3dc73f1d9559ce5f5842117a521260358069109159be9d28c229d030d2c0b48015018609e40c98e80acd72bb45998b73193d595e5728b2b16d6327ab25c043007e190a7afc3d31ebd57fe08683c32bfe4092b24c48f2b8d591e18d824b051558ee62f8c550e4e58eab15c7d32c55360e3a08d8284f309e42075643914e227417c8326ac8322cc86d563f901a2f42b1dc7af19f958ce7d08bfaa20f0d24883562d846e0814143562b87ae4472b0fcd111b9e36827aec3c11eb94a4634a92910d1d48ee1a18481247548869108c5aac331204241963cac270b5c11a560585b611726c2c10d1b0957fe6e78392abfb00fc0208392a153193c2f190a9021a027437a8ea30c7d57a639387af00ad579639e846f06860ef4552910f1b4a0e3c01f8f692c5610dc7b549dd8b92277265accb500dd5706034822b15dd56be3bd80bf0eed55feb0491c4943f39bc7c38343143d55268f482aeaa870d0c1c744f38a2613caa96c7cd2229546637e8489121952aeb379372a92f0d0c49c52bd807600dc01c91fca4e3550c478522fa45e0d2c0b49270a28f156c8a3522f90ee0aa4a5587490ab620228c9c343072248bc1cb4aa58e922a928c4c55b055602027fcc3c91a920cec9fa838f0e1a4af4ae34ca7994e2f4c8698ad2994f0c3c56986cf17a62f345e38bc9179e2bfc5eb92cf17892b4e5698bc117b60c3c3738ca72a662faa653cca717e12b4e7fc8ad30faa0c3c37394811df71f347184ad39ff22b4c5fe8efb18be54cc62d4efb861e1b9c8c44ad39ff23bec35888f51f82)) (q (ReplayFast.packedGroup 6 0x42a675184d31dcd3e963e5861a9eeb4f2c5824e2b90e6202257bc6950d16062cb32413180aa546402a830f02621f1c66a960907f721949ae413180aa0c3c09884851c364ef4485413180aa121418781310df64e0450f42eb890e4e02098c2eb061e0154098941100aa374c18742eb861e01540988dd3002904c6243931080ab0c3c02a82eb0e8a1d1c3a1813102ce07047b34131861e04c43e382eb0e761d1402a86e30dca3fb47158e310a52148c43482570f4d04c618782eb0e861d1c3a288b9026211bc1de954b2bfa05a43a64131861e0bac57b87950f961cec3a18745117201543728f7502d2005413c8169002a4cfc85484811f4a04c48f483faa1531ac49b98f8399a233fa57bc30f05d61d0c3a3874500aa1b8c372852315ee373c9ca87a695ef2bdc9ae87a701060bec0984af7aba20bfc57b4f67810e02041a5874c99d333a400b4eef85920aba343c29d24090bae02a830f05d61f1c342868719d24e1400b4a9f90164192343c30f00aa0bac3e38685153e217482d86e927461a1c9ae4a9f861e015417594330f8e1a149d18a9f008200541c28130953f1f1c342801910d2168c24f88a48d0b16c42da87a085d70bac02a830f1df222ec2f485e30d0a2a7c7778087038210446e881f91106488a777c017054a104418285231ddd2a7ea838ef88e9b5524208468790e60aa440481310ab6010a2d1c2f905ea1e8a24fc70b118d0e1617d82ff0f450bae02a830f28de3be412a94cc80ab0c3c02a88b70e8a1d1c3a1873b05d61f1c463864b0cae0e147af8d2d093e38fc04180811ff1127e04288670cfe58a21c2c7c7119249c43a187470e8a22dc1c28e3f01060204a7e8a7c870b1f1c045808510ce1704b1493eb07060e14a4b42eb861e01543a187470e8a22dc2d182eb21520212175ce3f0041015618782eb00aa1f1c43385c11d46229444e82d52a6a1c7c38c86910cae1d349dd4055861e0bac54f92711f06007c90b85a3093e1f0c7b3884108de0152280d18917a50156280805526ee4982280d5f32a69127e1a4801f061e3a8446481f103f24edc28088410d0e127c25282dd081e54d40b0805500dd1a1e75081f11d461a1ca9a934680ab152c02a526186921024205829f02c21a2402a806ea42f50fc7c15189984e526c8b9cc51173a2ee486d8c14a15311bcb144ffd89d608445d54f8385d6533477c4dc9985a557461e4a9fa86215644388a9f299a54d434542eb861e0bac3e38dc91f06007c674801702ce4a442f185231d493e0e18782eb0f8e503477c4e818e22231a6e4c7c710ba416c1ff96871d02178c29143ff8546209c40142eb861e0ffc175801f1b92178c2d18d8721521f0c2918f83002e4984a7196131ff93e0e1a4801f0036021c23988831f0542a629190a89ffb0d240f881f30f524e542044dc9a87e0baa58ace91256d0bae1ff830f05d63be21ffc30f07fe4de4b418ffc87ff541c18791890f8649c46e496870b8a0ffc58a83fd22e6005402e92d4962b2c544399410962b2c642ad8b1487ff5a1c03495ab010e5a041ff8081242e06cc07a86570e414626938830f281a3724b43918907fe11cc2d15189a74658a48c48041105a156c00c8873162938fe0b48e3f07f93e960358fa4a8631564a18543f86925214187543190e233aa71fd60d1c7d0bae2f485eb05d550362f485eb00814e8e7738dcf19ba1e8a9cac3051105010602080430f494d1e7508f6926ee16342d485a50f414cbe2d785ab1d5d4b7600c80172c954ade8458c12a477022c04485e92bee1a2a916c2551d4148166168c1b17b22efc5d190db18ad28fe4548a3ea31358a4b4192d50032005c0218fa6a1531e943d0830311053ff67058873002d3e9ea068e729f071ea473981f92ad53dde1e08fa69eeb1d1c3a280209dcf1e948b787a099f31cec2918cf919d93a8e2d785ab0f413a863d185b30f4933e68c087a4879f0f3c67c430f813a1b9c18784851ed9396e9bb84b69c5738ac72d4e6ba9ca304272dcf87286138ae1e0923a9b9301b435793a2813b02a43258d4901521b8c1878dc90dc6178c972808f0d2a192c04e90a91d464eec2e087209b9302a437185a3061d360e0d987209ae31cbc3f74af78262020a553c73f0e8202121ffc6e92d050feea9a855f07fd04c61a58dc8815322fc05483fb02620cf421983c906ea11bc2198c8b096e076c078413187f611bc098467f8b821b944528323095254d438f413182620fec33f808b010e57c455345279bae149c60743ff854a0ffca5f8692954f0ef4a348da52c52045247bc8f7189d1d3619195350e3e12c4464467f82620fec869840306860ef455f8da5071e3a1c90245298dca1ba47fc44038fa63dd47fe804887f70fec7bb867f0805149e72d8c4c8807149c20182ff060a0c0c3a644038a4e12042018527011614a409883fb15ee16e438588c70f562a9c1fd8f310d9e149c043808b1eee04c49048343157e483c56994d916820e5c11b94c718c230f460d8bbf23f22e8a57bc4030a4e022c294813124120fec6c18aa7010e022c9048343157e2b4ca6c8b41072e0bec17a840908222bdc4514aa78552586c6b894b3287e05a45534d83914a227417983171ae247fc42396050afe16242048ea1117222ec1a4960a9ae320946bc850502c2517c553474d86862afc1cb845d9d0e1042201c5270902) (ReplayFast.packedGroup 6 0x571e377864b0c7956b693e95ab9cca04a26acc7d31ab156a637687188cef092c33b4d218d823482ac6c8d911b6310a8ddd58d00dd33c632385db237633c2a0fc5db0c22507c059801d19e2570c31f483191ea20c44ce557fa3c233f2ab9c10d293d55b6115806eaad708141b255638a16143c643444191e623c4220899caabb1e0439a881aaaaf40fc4ab55558f962322aa7c0c5160955363a195498f96485aa9dc4eb1b76356c8458895912a17e2a99c4fd0a46181c8ac55199d46157aa83c28b05120c7c11954ff8e7637644f4847919b953f61928e22a9f7037450854ef894624b2a73c479096d5396056807aa9c7172c2e48c2e93c74e9c4f1806ea9b30e9419980c706c1530e10290850e4a1d7aa35c8f10b0a1c8aa32c5a90b6a1c828aed15d15662a0253bc5df0bc229daa1ec5cb1895508647988f126871b147e052778c7a042c96e527185b201ba7b6c0670bf13d661ce842b0d3635720fdc1fb117622e475087a310e61fdc87f80169d131cf47b5877b0456088c99a857d00dd389e8a888f103263632590c45f03b6530a37ec6b11c4d1b9e6168b2118ad05aea1e8c28815b02b4373816b061e3db46c0939124e259120b5c16b0dce4a540b586e723c61bf4484885f2c792ca64138b29113d333616a82db09712d367c38e6f284105ae373816b2bea31aa526c91b17fd05ae3738dcd149a05acb049342949b536452686e71b9a1bf47464a4d923605aa1fcc019002a005c526416ba9b205ac37e957f18d905aea6c86e728ca1ac44868f5919ba05ac5a685030b5e3e1a0b5cf5929b21b9c0568ccd07f2599c9158c932a663a4c93b8019002e3a74a2a816b0f5a2a2c45d946b11850fe6358946507f247cc4404ccd9eb21b9c9388d812c790fe6373890d0d6251942d78ccd07f23a227acc6e7121a1ac40dc94a919a23d62a6cc6e72c5d3cd63da88c28dfb1bf479a54c98f963ae2948d52929914a26269852282d700549489289002a05ac2af54cd937e1882a63c9d32a0152fe0b39290a96720dc45054ad8e761f043d052dd802a4b72a55cc9d124e39744be8291083a05541f854978b8e27c2a47c0dd2a4d51fe3a38b04a8ef088ca065469818a56a2165c2cb055d517e1279438a4b300ec01b9259164551569ef80150032005c9998e9d21ce17249cd8a4ca87f31ac62887b9182950f660b84eb18a54c2e39d930aa4c7208439e9262a8672bbc113806e882f105c4a4543191c21ca449e542f8f861cec7735421a1ce35bc86f541d806e3c52a08c399283a3f6a9f5c4b509764ddc9d382db031e116a9eccbdb09262f0a9e5d07718224ef63dc8c4ca76f55545e4539b8e52124a71fc8f51c7e23c29cacf4918b54d4618b889ea68f354ca505345897204dc25a45ab8b561a5299ecb4f22c62d2a95bc05d26a148be62a8de118bd486e11382848b5716ac269929082d701ac2a7808102d53236111921a8fe759cc63647f18fe21fca489cc670e523152243c7450e8e020a056c487268e244c0568c6a92271b9c2438ab50dce59d424380ad0bba1ab464694ef1225377660c8c3b1bba31528bfcbdd17ca51245f05069845641a28a3ce9713e1441e2888be09e53202c402478581ee369a243c6e71b9a177437386ad0d161e14b3a80ad2a3e441c24385c30b82157c794964d10da57dc0dc890c910b4f645fe44878f0a059c2ee86ad0d16441c2e185c10abe57dc2438884a20f1e1435695d90e3e194c9dd4f91863e3e42110c74104421dda83bc7ad0f66303a7e1cd8d00de23e416b87769f7b0c8414682d911413bd61f385369c7f3d1c8bf4d219f8623d23f8c8a90fe133fe2468dce963321bc48446f78e8a1d1c04041cf839e3bd21c4cc6518a62034638424d8f721eec5d540e1849a50e2056c0e10bba02b437b8cf12736148428f8389163232c41c5943c96334d142af929100d64a121c4c0e10dee4e6c28f85210c8e1774a3f83891c7e37c21c4c0e10bba32c44378743220e48bc1a58389163234848a34af789a62cf237dc5230f4113d63a288bc815b03842ee932b015a1d0c4378cb1221e3be458c855b23c63ef2056c5dd01c24cac83b83c307820edc056873b0f86443c95b8040815b41dc07085dd015a44e467f8af70df61bf4a7084f500d64cf49c2955689eb13fc3aa84f51a412bde89c956315ee50844864cffa2721774070932b1df21d143aa95630d6a1bec37e8cff0106287a056c3b707861774070932b272a49c49c280ad0dfa348400a83fb004102b6070938524e21774056890d00da01a4a73539581c249c4a8c9385143d41de2ee80e1265641dc46486fd0df61f1c9c28d21285d4e162459380a0ef03849c8907711914cae1a29484a0ef03843e392712c8a2432828c7950725353e1cd8b86815b17740564d218df61bf400c43898bba1bec43a85591a9e1a543a4907681c334848f180e12a3212148288a1e81c3177469091e3270a03844869051265503868f1848d071224240708875119200541be95ad25110e2624686fb07114e1669093478dce2ad2690cd210df6177448485af0d5a1a2a995c6fd2c794c46ab88be69a4317743568cf50dce34827e4cfc928a94ade27c9029118a507a801c5dd0d6e4cac47a8fc92006184a938c6fb1ba50fee3e383faa37b21cc8de52618a463b9a911cced205208b403684fca42f093c1e091b31ea5))) (q (q (ReplayFast.packedGroup 6 0x27c44718ada89a3237c53f42c990521cf4889403d8026437c04e90dd0f6a0b247468e6f1f0e04f401e809d21ba004c86f87b5002a39bc00b80191f0e04f44618a8d015a2da447e8da708f6439c1cb803113ca373448591c5277e4f7cb1e85d110be49fc1fc413d873237ba01ec09d21ba13448e2963d0026437c3da82c91d1a3e1c4618a8d007a369c873403d802e006400a8a83015a2da46ad927d018a27bc34d88d50b96004c86f809d21ba1ed401e8f870062391c93f89f114760fe439281db1042217c09e88010c9a14e42ae85790afa487c33644d18026437c04e90dd0f6a0b246528e8c859302b45b4801321be027486e8019002e005424883a9123629f4b1e9665106648247078697133a1b044798a1321ce2a0c16b88e30062230c2e58a8d1ab642444f84013813a437400b8019002a004c74682c91506134474e891b14fa1b04b32963c89a3004c746809d21ba36fc00b8019002a008400b8019002a0b2454186c10032005c00a82c915064e2487380131d1a027486e839f1a6247cc03f88f1142638d41fc8eed0e52027486e874f00322b9c2e38a4b09261ee469142c985924fe40568b6900263a3404e90dd0032005c00a8b4d0d2e1a6c53e8e0f2c7a439cb328a1f09a24efc00c8017002a28d404e90dd00fe23c41fc945510161ca45278e5514952d360098e8d0032005400b82c927f2287c509825b169a1054018809d21ba0e7c7c38e6f1ade17bc01e891b14fa58f426893bf27be428c6ae80c514760efca4f870d0275383e746809d21ba006400b8015123629f46f8cab32c79134616493f90032005c00a803100263a3404e90dd073e360474980ad16d2172c01e8e6f143e284c48488e3082a13448c2835d147608141df828911220a0a6dfc91b23892b6e50f8a12906320c422044d1813a43741cf89c11b86263c546872f0e4e230c1fc8e9d2c7a1eac70784d08593004c746809d1232437203dc2c9050d004e00993df1496027486e93871d26096c00c8017002a01ecac8864d14762b6c546945d16992b6e00c807b00264f7c00a80172c9622ec2e395910c8a2a0c3268a3b1496027486e93871d261eccb1e83251b76356c56d87cf146a1c9c2758cfd005a17e4102946921cd01eeb1e832500f63a743e78ada80f7004c9ef86e316d24e1c7498a4b04b6027486e8019002e00546df864d0c8a28ec54184eb0b9601ea6dfd3871d26004c9ef8a4b013a437412d8019002e005401e8f871b7e37c4b3a8a3b0b8e2a0c275807b969a00b6a2e80d30059004e03d93f91f0e39bc009407b80f64e1e00b8019002a00f4b1e8b1d8f9253f203dca4b013a4374749807b16d2174436993b107f2023448a91c480f723f404e807b0032005c00a8b1d15b7006400b8015007a39bc4a8c3b9051520c656d883088c3238c0a781c708c21b5407e94c712a102c619785d102a203ec06391cd016227228eac32f270d027600b8015003202740104def88f60e52268c83300321c94397877507f2382403f409d9f0e006400b8e6f002a344487384d1077a434c6d295fd072a28d4509832d08f614647af93f90f561f1c86f88dd14963a4c1088727236e2a0c67e809d149e2da42e5898e89a33e1c7378d1121ce005c00c80151d1a13446f793df0ca23d444638d0d21be1f347498a350e4e3fe49fc942f24124752a17d3f91d1a006400b80151f0e39bc247839713ca475648b91c49ff3006400b8015015a4ebc0188b691426174447191d49bdf191cb3a44d1802e006400a8a832d0659241e08f871cde34448738abf1476034c746839d09a24f7c6f7830f002e006400a8a8316d2172c86f8f871cde34448738a4b2592289474e4def802e006400a80431f0e39bc3e3864b1bdd134600b8019002a2a0cb41964907822afc51d8f871cde344487380430c2e1344a178ff889a3185c9fc8017003200545418e93061e2da436984d101a627742888a4a89a30c3c5b480170032005454186970d3629f403f84d0ad073e1c7378d1121ce3a3455f8a3b073a006400b8015015a0fec9d7803116d23a4c50985cb11c63f3420a8a7d230a180c4e093df1aba263c34b872f00fe0fe2b24c019002e0054afe83432c9159d62ed8df0ace7454436082db11e1599e360860e9bdf37bc3d256659236469c53e56558ba61cd44f84cf7837e045431a8cf6ac9b065c36656458b02161c38f562f8ca643128f2c33b23c9041e085810719d200faa00c639037e3b9a98cc0d10bed495e3e5833b27ba500490b4f6f998a3dba1c1c8b3074a0d7a1bec38306fa274c6e1845f1cce1054197820507d60d7c14780c52a0a1d1c101404193d2147c12787c50e763a84a2f925700820d1470d93192cc158a638c87212c3706440ee5619a6ca183ab09c541109e1fb2991c05d032e1d24991560d80ba065c3a4877b2647161c266932300dd33263dd88c319923a42b05cb67015a2e0ab04c65122f5105e20c84169a6b34d4515535d83e257da37dcaf70dee3a8c37d46f78e8e1bdc243808526b958162ee88bcabef2c140598f74853b0a740568f5b9eb6538c60e4fb59f6a31d2afac9050da656faaf9cc3f1892203462155f1a4fa17e4af5cc1909d63152af2cc3f183e2ec46218c0d0e5213ac3de8e509eb7538c7ad4d418da617446a055d9980a1a6c5fa55d18f8e38c22d1c5a31bfd50bea568867285d) (ReplayFast.packedGroup 6 0x1f4c1e680b70de21bcca46809c816f508432b8dcd121224347b288750b523d1c903871f00ba1b1405b53a99b76356ca89539f9c6e52129cbcf4711e54e1e3808012a6cf3d4463753539ea231129a5c62d1c094cb635c830ea18b194497b860f218a038e071808087fb02841fe8080946728cc83a48c58c563b2a0c2c64f118a191c7f387c306762dd492587710c560612941c5cb24fa17d404c80d101924a0a6c5c5e91b1505961558164a05f1cc4817421989464f8203dc21900f65662439d44518e1094e0098253054e21cc183528d8dde4a32990c7450a3e4c4631d86eb0c7e500431d52f7a6824f3a977c7770eea08ac27d806ea5bb03b4361860ea547267438c91ef11e2161442252a185b208ba7e8c8bb1fa145fe3a1857f264245fa94acc6d188a309c996891da4fa1a6c48e529188e6004a79dc0e727f536e6a0987a91e76373a042c3c5010a36e4224833b049e4f749f293fb16c204ac8d9827f0979487e037831f2c7136e645c87450e8e53ec6dc4085a43e112419d93dd16c2020c088821b010a4f342f288bca43f4f749f293fb23cf02cc95051bf8bd617a40404f3b83823cea05bcf47016e21128ddc33b236a16242c591bf078a46ec00f821b0e8e2d9445e85db272d47163e48325050946fe07285e10c2546ee19d91b50b1215fc04087450bbe137428e8083a7ea4f92040c081010546d61e28fcf274e46ea041c0850106004a8bfc7f70f4144762c48612a227056c3495101a6821c8a879c8250b862272873d37708e612e286fc24f0f923a7286ec3d52239424632b8d0c9ff330a434d8c4690d321a443380129feb196438e4fb99f72190a7d3c6d318913e8687595c919093b36322863a9633328c25b4a618e86219c58c8a610b5a51bc9cf8ce49d3b1d0c8df4e9391ba238c61e80ad185d05ee454857307da0fac0bd81ed1fea00344938e4d12960a4439c4e8d97262ebc6058c1d21b630c2740c4b709763e3cad94135826a0122737c3b52049383ead487870dda1b0c08992a29be31bb44874defac361c626dfc2d720c935be46e88e3180e02b45fc4cc7a8be010412789e919ba06f41c9851f285924a61e88928935b26b47388b6982a20a625a6c5d105412b9e00986f125292b6e10886c12cce182c06284df23692b1e2e59366950711046c686c7088623d253fc6d32bf129f639e882911e21dd4525c5871a11291e1e08bb69477242c63943118622127251ac48d0025287e47a86c7194106c61a6841506ba28eca9e845680872fe45d88ae3187d008603f88230d8a1b1c4ce86b111e60b4c16684db10c621840098a350042287c5598a1117b220c45e0808d178601fc3588bcb0d822f1c41186c50d8e23cc4ce82d3059a136c42e8bcf10c2218c34b92ef118a1f343e98bcd178a010c9db86d3126d010e009808d25ee1c840e893bb036203d49d48043198d28d635886c10b8e3d6c32586ef2b8e287c0d887208043208c03f86c50d8e1ac4479899d05a60b3426d886110c6217450886c11062008419783c307822f7c5c58ba7143e4bbc3e6934b17c90086411807f0d8a1b1c35888f3133a0b4c16684db10c2218c009885d1096284420986c10d2e2acc418808d143e4bbc3d588c50fa600843e688070aba136445e83c307024814ae38fd913e222d44c78a5d13962874988917f146a28eeac58c20946b53aca9e8fa08043208c03f86c50d8e1ac4479899d05a60b3426d886110c6287c00986c11566008455f80f480431d243a58021011a440439081d1277606c49d44a1f911e3a0226dc80515be228c26d85c10ab9284603f899d104623cc16686b110be48ac4788803100a1b143a4855c8d6f1624305461989d62e3a021c5e50c7900c621f88f5008600c405682418d6e0152021c43f11e623d42c58019067a006c0218ca100de479c05a9352808701a40ca8a46806310fc47988f50b16006419e8ac7059e372c0379291032a07cc5234021810a020c040809c80330cf421f88f311ea0d6c6c6883f031654a41118240802b403426a87a48027005c00a8019004200c474983f927f221944848019002e005402194ad146a39bc76690f30026437c30c8e8d1c1e4efc8738ff927bd18660188e9307f248f49fc43f98026437c04e90dd002e006400a88fd122a2464b1e8a7d1d1a284487383a314760fe450f8a350f76084439488c3151a36ec5258cfd0c3128eeb1e80311d26005c00c801500861d0c42e8e72943f00c4749873b002e006400a80431f4e1f04a6a4a138f7649d24efc36106ba05fc16289de8c3333645414031813a437430c8e8d006224649fc49e5808a253230cc019002a005c30c8a131f0e39bc09e4619813a437400990df0f6a005400c8017143e29f450890e70746230c5458d5515263314546803127f23e1c73788dd065e28ec1fc872f12ea3fcc30c845f072e58f44f28aff1506172c5b446198b8e00c49fc884d120a186436792dd27bd28ee7089145150628d4393967c943f00c49fc809d122a4372203c821100504f623784068063004c86f809d21ba1ed47c38019002e00540568b69007a230c54680310ba2172c9ef8787150500f600990df013a43747c38e6f075204f474640318032005c00a803d146a1c9c0568b69143e471446a89f10062439c7c38da71c1d287e00c8017002a00f451a8727015a2da46f890e70062)) (q (ReplayFast.packedGroup 6 0x51147718e2d17bd51165e58e79178d3c3e394965b291a1ef4a228b4f161e2b245e38bc117123c3c2758335066e1d6c5278d5512f224142f6926f224a2154643543d9aa223241cc88c71ea23d04677944f11ea1134209938b23e6208c13e845f2b9e557cab28fed0e52192c5698f5b290e5234a378463287a2f02a46cba7065e2e92a43d487249b2e1c5d68baf249a2e92a43d46f08c62f047718bdea8df2e345e190db17e92b4e463864b1fda35447a88f4119de513c47a8189271647cc41c882304fa1d94374830f0a52127c3728ad30b461a4c3a2855e8187030c0404d9790d2365c0095425a84a51a61fa890ca8ab11fc25c544f9e82208c13e883b1a5d5116197943d97be436c5c5410f97e20cbc5ec403f821e00fa9ccd39917d2238c621542fa87a30b28d6d1ad187d3d0647888f3032e231c362806f05a61c44453427d8f9a20cca1788c911e223cc0cb82d3095601bc2c385831e8209f4b214a4b949623c2a17c8330f9a229c463871111e145f6a29917ca5d74d34035819125d550b62c582d91af2210c4234cf7867611ec1c78cf707ea243c9f3886b22de09640e981f1097652545ba88930d7e1c7a67bc47b1b4e0cec18e963127aa43e425a86ed0e1e1c340c787092ab233dc42192a11de54fb67a68f52a72f2edc4068bb2a5f313e43bd4c9ba5f22672460cba5074a2e1c7ed81db073223049cb8bbf122a2ef45dc93d527da004c2e08c9b08de2e9c19792f9133a50b438f52f988964be2a16ccd9175a32945d985c10dca16d45d894d1133a2eaca0b880b104639e45db541791f61284aef4c9b87323f6c5d283a5170e4e5c5df8bb903b6245464d8bbca7db076c23c8c9b96321b1464d53d5863a513a9e6c98f149e28741acccfd06b217e29cbc1db08f612ec5dc831d1ea737349208f5285f311ec6e6924112161bc417c8012a62f076c1e3844900ee12f459c832319de267480652d78e6627c40f4878e8c3318645c8509f8d8223ea1bec3f306fa19ca806c44911f53ef6228939690eb21d43354f538de2004a79cd1f523c63cde79b80129e1f1b3c369876517953ae600f874125ad3a263d587c3290529de3e88eb893db0b4419340b3a7aa007405995c52b09275e39d8f0e86830cfc1a0808093031e9422784511b1a2674478490794ea207a00ccab3184d003e00c882923de0d6c00781971d111e9647988f5107e26721fac6f107e91dbe07883748cd72afc1db8e3128422dd43b787d68ccf063424dc4b7097a0bdc19442c999a2161c16443f58de6004a1bec9ed13ad0d2e1a580808637148c9e1849a839f16c40df801280f71f2462b90df049e31a439481cf213e0fd45ec810507820ee403d839701ee0c6c9e68111021e30f49f687a70a0e0df45f894c5065e4ca4158829d0ba244dc625437d849e1f240e7909f00f60e5c86f83f5020a0efc18d93cd021e4fb43d3811101761d1c98b874c8637427c1cb87a310d2044c80642b1a99a26d203dc1cf213e0fd408283b9180e0f0463983bf0732315c5ec90df18d21ca412787c908be0c6c3d287a31d423c2c9d1884b1e72241c0dc8bf1298a0cbc20a837d14ee3d4c3338e6706be0814062950504060ac4024807a8ccf141c634872917062d0c57e89c7138229b469983ed07d60a5414882930cce16ac6254667a042175c333866b13023fec2b887ec9ea71054197845f1322263c4ea89c107d6399c1af828f040a0314101950494ef301c20a832f0b8e26444c789d513820fac733958f051e0814616820314ed0df61978399292e0df218dc8b7039e427c1fa81050772301c1e08c730732315c5ec90df18361ee44618a8d0636120c5f894c506f90c6e1fa81cf213e04141df83c118e60ee485c8c7500921d1c12787c910d23d4c143831b2412123a7a9c7c91dca09f444f4105849e1f247a993ab037a46cc9f693cd0e8e1e9c0888105278601247de823305110fd60e7909f049e1f241d993dd27ca3a548d98c73279a04148ae80492899073e12787c90e8a073c1d9833b23664f920e7c7c9049e1d143d1886918ae007c0e78c0717b21f2412787450f4a147c60d87a310d2132c26a8f0b003e437c7a88c730f720fd2a00c3bf282d073e12787c9064a0ee4a838479238a01249ab81ce87eb30f4634872909220e7c85c88c318ea2a345458dc328022fc41978493082a0a742e8835f189603141fa540186863ce41cb81b70e994fe600f87472019329e75087a5201a5384653486390c2218c009531da63a43fa9efc75f19762a4c4618abf18e54f3e34d8c44a77f0cf420753bb8d2e534a9dbc8b72687200c2d78806a4f722dc2f285e323cf200c404857f0ab944ce2f385e50101189e2158626a1330ee46d24f65890249ea69bc0890116123a644cc892755297e8f79343143d09fe32886570fa20f3419d887514be3bcc13a827f1ec9297e3e586170fa2194443a833b061e3d6c3e987ab00620f346d0839308be09d4a4383771f82031436291ef298a31bcaa991e7120a2aac5108a2d14be551ca7590991ec909fe30b827f06761f2c1878f5b0fa61f443d58031079a542404f8d11044a117c07b81bd133a123c08a91ef011602cca62870306ea086438f85b91a6e44cc8f3c6d3188944ce63086e7226534de637861f2aa634da7b2c7d3182909fe19d83cd08924fec1b9827f04ea12d48f38d1090eb) (q (ReplayFast.packedGroup 6 0x10a40218dff1d7e245c787cbd7177a436c62a4ebf8b8e3afc5c54ee383ba1c7439085c30d993a369a692eb03b9160e32583810b061c6438e85c127c223d4a4045838c96231c1c085db0bc63a340ee87210b82160c3eb827d0d993a3636381910e421704a404e3b8a4a16940449628870344cc1c0864b0dda2424a5285b31a3738ec3204c998032311446f8c6296132e545c791dd172d10a6611842918212abe46f8c48907b2fd45c68bc3282a2fe2301d133054e49ea1c0c5e70bca243438086ff0c6a556a13ec27d107e363441e8019133a23d40c78367a8121c7213ec8b70bb6179447888f30d8a267416b912884bf0064600417b8a824dba010c0190ca23cfc4654019955e00646e392090032410c0108603161205ec3e387d304fa010c32385db11960e04a0f40439fee2f7a00cd2090042180c584817b0f8e1f4c3d5827d04be00645ed8be5174e2f8c5f38bdf17c21c9c7ff8b8b00864a2c1b3849f1dc50d9e0228511159a2c4c5a986d314fe3b7490e8be9109626844fd88231a3640ac29a404380424e245ef40198042180c584817b0f8e1f4c13e8043183e238c00c8c988087097c3018b0902f61f1c3e9827d27120d9c61f8bb118822fe45e58c2f008627048ea89791fd64e6472686cf15690d9e471825f27123ffc301817b0f8e1f4c3d5827d1d1a3c3c5748c4d165e2ed45cc8bfd2ae22f3c02282110742271c4e58415065e367445a80b128c2346c39690b3061a0d9a787c49f1e1d3d0619789b49e1f09f40bd87d30f8e180c471825f27123a342888b090f563b8c36986c10ca201fc4658f311dba29fc9ba95ef148e47545ff4ebf972e2e1c80091d5171136a628891fb1c991b7e36f8b86948731345218c1096830e441c78b41003609626abc713193500860108aaf877a05ec55788f31a6323c456dc6c519452abe41c8897194629166d484bc804300847a68a45121a332c51a4a4580423d341fa4429979e31345fe8bb517ce0e6c7d7425f82f61f1c5848c0d0c061f4c13e8bdd11c6097a010c17b161200846068c1b11b61f1c30187d304fa482412fcab31bfd06c631588bc80432acc2f78603161205ec3e387d304fa097c821920500422f345d98bfb187e2e5c1cd88db2412034c214832f036227044e4898f1ad23cc42fb869700fd008612f90430c062c240bd87c70fa6290c0108bb11796436c5ca4a43979e2ed486d8b98804309f40bd86030fa617bc12f9043240a236c275872700422e945c380d30bf228744c78a3fa4125232010c27d02f6180c3e985ef04be410c90288db28de28fc5c4817b0f56180c46d83a71486083c1048ac9161e2d3c39386172412192c5e088cb08c600847878bd1148a3a6456d8a63155e26d4a6f878b120a0cdc36c956295b70e9c02284eb1ad236cc1f085f903924a9c9f84a45874e011446d8a4f14ae35546808d691b662414a6f81c90dae1b645224a43808a2b24587872709d6438c7968a9d149e295c11d86970d320f848f98593254e2f044978a14947f13ac86d821123aa438c5c58a5723e635a434b8cb884bf17bc3018b0902f61f1c3e987ab04fa28fc12f8bd918ae301c5df8c61240a1b9c108839b0e4e4f7a51fcc3f17622f2c86d8abf1729097e90488db02f61f1c3018b090fa61eac13e8e8d0da62afc99285ef1c9a28ac6e1825f179a2f945cb8bfb03630cbc1ce81b084bf39345178cc51af628ac6dd851109d61c9c7a08ddb0a6633f412f948c8c0705ec3e38b0915b609f43e98f5b0b8e410c3018a3f076e0cec5ba8a431d7e3dd2301cb0915b63d6c8218d3102f650f413e938b0fa64db445988af0f560e84108860319fa2b666ab8e688c0705ec3e98b0915b64db47ad90431a620e84a2787c7288a50f413e938b0c0650bc45988af11561eac56c8b5f163e307c5fa85d72412192c5ef88cb0362118c7168021138e270461293a5197633146998a97101e44ec7fd9500a89f2c2456d91551eb507be11d81eea88b31042e58c22a87b30342e58c08a71730fc2e58c20a6db2ec42e58bac9a632e442e58b9495b7336456d86470b8e09f40bd87c71ffe350ca0f936d11960e0667883811a6222f471a875495b74e2432888b30b8e2c240bd87c70fa609f446583992716174461f8bb117962b6c620538b9166171c6188baf18662b6c5e4524d987a1744625513790c6228a80fcf31273227c27fbcc1f11c632627a0c7270a2224dc49e869700fe4e62787c17b0f8e09f4982965d00413b8e5ec8c5717e2301c5df8c611fd64752746cc3117c22f245fb8baf23aa30ca6ffcc0f178a2f745d58bf323aa304264ccc2117be2eb46118bc723aa2fd2584c17b0f8e44dc1874ad39a621b0464c9666947f2f2c2e58bc691ef3a345e4476589263fda214cbc117be2f945d3842917b914a60448087110d05ee6a888c711923d44a27938b02f60f0c13e864b053a481424fd22b284a3d3451a417b918e192c46483c3287a23241cc944f11ea104c9c58f511e82208c13e8d51147e33bc22691f3101623dc24f8f5b0a522b945958b6b179a30fc6108be5186246b45848c0f17f60cbc05881b123da35744e084e11a6625e40bd84928a533d6c1cc87290a522f146048bdd203e54f41978d9a8a533d6c7878ee32499127e6a88f51289e4e2c7a091f3104609f43b2830f15a614a424f82f71bfd3b8e39487bd28de) (ReplayFast.packedGroup 6 0x33fc553c391166253d476544598bce11640888aa71d951e6e5d8869b175918d6aec8bf888b311640448fe70676179c1c88da70c864f5c24285a52496549c986833b04520dcc05689810f36593438f44598676179c737810d170a12342458fd5286e4f5c22c8259291e02022f3c8b71176176c2f391330bca18d41c98391230252944fc8ced1e9e4dfa31ac113021a18d4315890d226611eca528def1211261610e942286cf1b0c8ac818d06cd20b6a5e882ba3c63d4a414cf5d104220a44158f6b15ce20b47e49480905b2b9c4c2809d105a3dac41588291042202ca408abf03b20ef424d841326ee2f4c5ce8c2701a64a527f5c0c524f93f2636186511f8707648b84fb797f2172c5fa4f83a446133c8144f15818a03dc0a04ea182260182573c87723c612345734e2b8446080a43bc90d121621dc1fa498586760edc4c28e3099e74f3c61346fba8ce308a344c4bd1e2a12da2f5cb3116920202153d5352639057e0af808083f745046798bee81430874ace409d90522084056809d2979005e1538016813b20b4a9a8f6b0e7a027400d801d0bd6057c3479475218a1b8c374830f0f86498204ec82d2a6a1cf404e80810bd202842ad95b9218a0c3c3e183851c55027637d882d2a6a3e0c7b5882b0e7a21fc0ad9609061e1f0c0fd88bd0d12027443893a11d411bee41695350e7a44142ee85e3061e1f0c7db86910fee1bea7dbc6e90dca1a0c04ec09d054f0a9c7154f839f6e3e0c0984fb7815a20a441094bc9f5f374485d8cea9f073dac0b0882d1f053e96414906a9f0717749ac86930ab60d2c3344f758ab24de21a5c34906953d867ba8f6117a53dd61978beb1e7f11bc21c8e531e7e23ca7b0cf61065a4fec22483730892320c47981951b1a0b644178d2e9ec352f423d832d071e242c1818f5285eb0e3c17a8f529e7f162c25b84b503220b540374f2f8f764bea0fec8b9072607f49254f1585ee4f12055c8b10a22172c5158a5d026634ec310895d0f1e1b5405582f11e293c6602592489e1f1c7439186f10b893b8e2888ec78ba229fe3978a7e91ab31b446a9337015a311275fc0eb2a1539ce2e58c26993f053c64f4cbf997e1214486890b0de61bc48b74e638cde19b40bb84c3192d38ee73182029bd723d43658ca09b731f0c7f64cf98caa232a66bc3c3021a335c45d8d4b2265335e1e1864f206631ec2908cd7038233e445c95fe99af2cc466b4cf98c9e31ec2909033038257fc66e8345068e36e266bd4130c72386a3cac1c127450f5e10291ce817f02fc3e983d50ca2233c1ea83d7079a1e5205fc3d500aa210405694810ca233d41e980bf119d32a60568c6e95ef21a43d346f78f960f0437b4795ac1233d4356923487ab0f541eb9555061d0f5618783d50f2a178c47cc7cb07824cac02486f7a39e1bdc710479587aa0c3c3e580490782093c8e78e2127f21bde16882328a073e9418743d5a9920c3a1e5c3b706764cac7ba88bd0f2a4cfa02ac6b1003238ec18780ad00aa0f2c32b89b11196335c1ea8e3e89eb0f049344487849e1e9a1e5c3cb1c760c3c243873b221d121e00c8e3b061e02b41e5848700aa38fca6485eb11e223d416d8f332af654aa243c3cb0bd6006471d830f015a01546548deb1e8e23d46518cd10d263c6c94288bd077a414428c43cb803238ec18780ad00aa121c27a83cb195237ac6c38f4719063c6c7b080190a010f2e71d830f09ea121c056805507961f0c2818d8d1e363f0c47c8777117a51dc71a45039c760c3c1e587c309ea121c37b922d1c76121c1e5830f0dee007c18787c30a0633e237bc7c309ea503434981891e310f2e00c8e3b015a01541e58e3e89eb1d143a38080879700641e5806b1e8e58821e5c4871c760c3c05680551e360f2c04085e909e90f2e71d830f090e02b402a8f1b0e8e3d84aeb83cb0dca1ba4b0f448791e2006471d830f015a15fc24387c3108a0b6c47a4487890e2bdc37b95189107147c59e44878b5e220cb348087090e42a271dc2411e5d37fe0c982d706e2114a64ccc99015a234c00c936a848302b412081311f9223d432a93731f06400a64ccc990c65346e1eb9554955f24346e993911273122400946339f6e2abc6334443a6e2372c41f920281770d0c2429581121616d4b278881269e0bfc7638411088602ec0b64381ab1a31a446f8c4a8087010c89988bb07860e046c2804a8703193c2ed85e7078655ca023c3d32266011c314926884fb2f7c5c58bdd174e436c5f240438c9635240214245974230ac7878c188087362421486eb0dde004c31a91331176010c1228938808710a437586ef002618d432583810bb6178c2f385e52266171c2c1827d00321f1c3e6933b240a556c9bc8305008509f632586330fae09f468d463388521bac37786350c66179c2f29133116e39cc85d8e1a9a370e04a4044298c960e0489984291b1238ec6ff93790a42346a71dc7c72266192c70d863702263abc7468defa8ca16a46f74dff8f8e192c69b8d4f9d1a32be0d9934c8c0722ec45b95488393072434e8caf12e1160e2c18b8d1a9e2e222c1c58307420e745d4458397860e9c5d244298c96179446583c11c76190408985831d1a00642e383810bb6192c46583c1118e179471d86410226160c74687cd240a004c1cc85e3226622ec45b933b1dc601a411a8fc723a6010e301883d1e62))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x52d41cc83cf009609948ab8c3b067636f443483891226202c8a4954b125a0e3c00980f704aa292428e88ad185603ac58248ad8b92522c1c489130b7e0e64a5a85c1263a1524af385b72be61b3c9568a2b115a27c28a4cc19067636f44349215073231549fa85c1114612849008c2b2a5e015a722c09b06f5099602581b10b7e455c62f94b5073206c42df8c55079e1f6460c8389242a0cec5de891318ce202c61d851104ca30ac75f920101d60814222809b2292438c26f95792be6174453f8e4518e9452660c8c3b0a22293c52b8d0107c237744ae826310964bb429a426598be306461d851118aa57ac1328ddd04ba098c4cf963a84cb29745318dbb07c2438c13285328b7f06c42df8bbd180a0ea41cd8389079e2f5a2dfc1b1272e45242df8bfaa2934e5c0d8880d17fe16fe1d4839b07120f3c72441b18b7e4e5c99083a72bb616fc9909397074239241d68389073252d44058e9503624c9c9924e49ac7e2f320d8c47708f2004c74a8d49067606c22dfc399296a202c5de8ba107420e9c1d68bd7180a0e2419d8e951a8645249fa847903634c9c0d88e49248e52545ba84a10b7e181430394a30b1906c619d822f013607dc68881b102294c9e74a833b00da525410f924b236e57da8a4cba1177a0e9c60294b507422f5c1cc9149177a2e841d6838907422f5ca5a83a7180a0e6474a9325a36e027c04d8b74a6432e6c4068b96a63b4e9c25b84b503b24bee191806e9ed70fd448748ad9832196c90a8bbd296a22cc19688ad18aa319c408880f12262be45bf8b3f101628ac5178a2d137e27bc5558a9511860e641d183ad17ae2e840ed93d51ed6317c1658dbd17de004c4348335066e163c52885c11f6a228c97d8391071e095452484bf1ff639c433a90eb0fbe241297dc335183222cc19688ad18aa204457c8b7f167e117c250890524021f7c61595eb21d214242644f6b91660cb49d88f6b18ea08dc7224a51a47a52d217dc86514a10b2e219833d1c2e0ec42378da5071e4bac20682fb03f20b2c49852eba5d606dc00d52ebaafa06dc0b652af8e0e538430552958c8a148431d527b83a6515292bc58709fd485e8d9838ea3f7193463d4ff790ae344a7f6c7c9249d331e3298614953f076c49448f9a4ae23e2380c3c1198d189e3e592171fda0d1419d80490ded0f5e5f5827d84fa3434380427d8cae00645f791fb17be3fdc3808b8b009257443258bc117c2524472b8a271396189c13e840307ae2f6a313c7012ba22f047fb8b8b23f62f7c3258be11cae28845508a27139600648948bef24f62f6c4ff862711da081454f527ba11a1c02934c6511a1947ee8fd8700a45b0edc19d8255245948d699588bd0e8a0202916c38f1a22480e0de81149fef1c047fb8bdf23f719446868beaa3e707c411651d381f60324883c5f91cca04927fbc7011fee1f1c5f5502b83b24a127fbcff70a322f6a7fbcff70d362f8c056902b17e10f5e1eb86268e031c045ed902b22e22fc2754d45720051c06ac38700959b4794a938f3d156b1cfc04047018e023d445f547018e0219445d38d4325162fac6a18bc10e023ffc5c58ab51a922f6c465839917ce2f943d880ad17c62b345a98b1300322fbc5ee89ff008a3aa411e823b1e5a400c5f085db0dda507c707863b0b823752796c7b10e4e36ec75692b31e59400e28885d113fa28ac3108d3b01fa2532796cdbb1b863c4495f91cd192d3aa65c58bdd008a2f945e08be70f621c04a308f2d1342137c680941f220e376a55ac701236e2fac00c8ea917e11c0655a8701061e2f8c5f3900317e22f7c2e58be517ba474c5f08df5178209f42018beaa0071c048018bf09faf28742fb4ab5a0861c045f88be7061e2f7c5f18be517c2474c5ee470197d62f941878be317be00645f7869b22522f7427585cb17ce18b42fa880b101a28745f4897913d62ad442f86cf121619b4a8885391fae1c028e9c6d3126e1a6c7fbcff717dd421684295aea39f082c82891d8a303076c1dd84baa2e3127c5f5514194ae35a47604a11a2522844854d0a9273144a65f781fb015a2cb2508d12914222fc2894d129255e3f62894c82317d528465088bea8e031bfc3809332a21f0ee425a50c599ce20cc651906511f6089c4ce50bb8f8a53fc2cf50a9815a5312835c333019a0d82828c8ab115e22cc82b502b8922400e75493271fef00645f541a5834a06aca874fd5938a46127e4c03f02ae030a7dcc6530c1e499406f45c58b8a1694375867c862b1afc9a0870906293e0e32690329ed71c9c6d44f67ab5617da470c8e12955398e0138e62817702b405d41c981a20722059d13301650016002955c9ecb03cc7c14f07a2663ee2313c39d0c4d39be39796129b0b0d146c24e2b82c63d9a713d1332b0933fe8df951c96630cfc71545e58bca4c82553c6c11c4d02a605680a882e305c48994a6786863d922f3c33b1cdd17865338054868f3c1c02a40f38bbe0d1a072c34501e50206072808082bb0574040415782ae02020b1c16301010446088808081b7036c04040df81be020206ec0dd010105a60b480808183030404040b9817202021a3c5e1010102d605a808081e70d1c04040bd817a020200ec01d01e505b600e816c8037006c0b6411580360452023ccd724ae011c1de8cc711f1116619d85e708b21c0437f8dcf154d116619d85e708b2) (ReplayFast.packedGroup 6 0x32647d48bfd08363bec2d3cc4d0b4e13ac97988ec9f53194461180ad1882304400c8c5f193234b45b687ab1e6231342d391dc9a7b2e64611801918be0d341978fcd1a7a0e845fe8bb51d5335dc2014d3d98be308c7ac8b988f3700641eb8cf910ee326447e864b0ca20a7432b80ad0efe1cbc3cd8d3d07320edc1de883d1d520cbc2498415138227ec1af90fb1f521edc7da8c189f531dfcad88fa92062306287dcb9501a6307a818cfa91f6b30247ac8b8e9f531cbc4c18cc528ae26d44df83e5229e27c42888e4d115a0ac436a80a328393aa65878ac9169e2f2c5eb8bc717122f1434d89ff0f6e22b46ad8a0b09a223b419a8815250534f63bf8cf90e5e192c328865710ee32643cd825b00320f5c47e829d015a23243d587cd1a7a3aa404f833b1b424d745ba4ea9848a2f2c5e38bc5179a3926178869b252534f639792bd04b61dfc1a6832f092609144f88a4f13f649d4ad88c3f172e22b4607479b80320f5c67c865711fa192c328829d015a34f47a88019177a2eb45c3879b1c92124c9334e49974a23245ba809f067636846d4c7cd26b934f61cc83b7077a0f0441e8ba5177a52345d88bad1eb22e1a67cc87711fa192c328829d0cae02b46058c2f183a2e4c5578c3319f21a6c0958c370f9a23241cc8d0707ae3f347188bc89a0f3354a344cf98c9630ec00c8c36955f4e04a34412b82564d2a175caaf05d60fd2678c46f2a85324664885ba93c321ac49cc939121922b60228a5d1d510bc61788cf88a0b174436a80fd0c3d0c36377915a85e32394095838904cb099499242758f1e0bc43c54273876a4802095c12b266609cc1868d4304ea010c2829033237231ea282c265061a350c0959333008609d41398fa90b2a1d542828cf12606232a2cac06b0b86161c0da430d8256192c99942759a0e350c72488e504ea57cc095933304ca576c1399321283e0e7497680d320620f5c48b8fb50dda560213ac2652bb62394456412b861a39241db85a70a22185c13295db04e63cc487d8fa911ca0f3c7a88d4326424e5c01e85270ca20114976830f1eb62dd4af98205039209d436886d5025608f44f042758d3609cc79885a7257a34f449b81331b52313c5b58a2b0476205413a430d861a3d447d4430d8b4e326413295db04e63cc47d488e5272e00f4293830d007208f411d8abf264201142ca8b6b122e3ed405695f30ba2400c4f8832f07ae4e1e66a88eb87ea56022cac04504ca576c21585a70a2209cc7988d3d1f52202c406821116e63cb44d189fd14ba09c429a88eb12b90c369c3830d157e4c82186c2730a4e239401e93970b4e1444798878f14ca26a48b3834d267a298c1f08db304ca576c02291f90dc209bc2ca830d13c94e1e139852711ca169c79882652bb636a42e895f3115b02b445651938c8e37120ddc1bb23254de637f93868b4f09cc2d353718b8245229b7d3411e4909964728265071224547da93ed1f514dae2e09602a66f17446404265a36e2afc97688e504e60c3caf985cb1e623ea4990936b0f561f4c67c9397266e39241328df5101a13ac9998c59257227f4963536ba66e38c4724533784e6099497688e5061e57cc2e58fa9069a33e420190db272d4aae0e988930b86439a1fdc6f30c6d09ce47283fb1f6a4cdc13988e507f64aaa87dc8171026313a1fdcfa9101623949b5847b2bb60fec87d536b9ae63ea29a6ceaf02220e343a287a8a67f1bac3778012890f1f242435337922a0e22993c8691b9e1e9a992c91b2bb54aae7da89172bb543ee48d83889c8b41dc9de4e218df21bd40094629913e3e5c44345a7989a203462c43fb8f8e4e144328d811ae6227424685a707f509ce8468fa884cb3ea413987c704c909ce31491b71f5209cc20185268c5346dc13987ab1c6109d66ad928284e74bb4472830f2be61a6c9c58abf264231347988fa9077a33e41398fb526ea2b1c6188e051bea484c724803d272e034c7e680450bee09f45138da512ee43ea139c3bd25da4c847d4880b04e632fc7af89f91c9218a41eb427388f60cec6d383b1263a0e3c7798cf70b8609cc13a88a6946701147b348ad922e3ed2441c32326811e7e43492ab1159099613290191aa24c8467c92ed1f52574472480d326662394201803d272e0114314827d05f604c47da91ad146603dc1de8da48c53239401e933308420cbc4738d5c84cb3ea440588830a4222b4710862904ca147c9f980e50f3e0e5a31bc47f27cd18a60e98fa911ca176c31485e30c6e1c8438e85c30d9a062c23c81c29107220c75291329107202c7d48e210c86044c752886911060442710c6eb0dde22b643480130b7f0c7444f42658a3e14840898ce90221041e28f8521020d06c60248e20825704ac62788192cd504ae40a880d2cad00f60d885bf264a0cec1cc8dbd296a099423d8da7071e3914222809b02564f54456803c8257369c095950a9c8b12dc25a812b06463912132c265264e0e2448a8fb4a66730d44068c30a64f2afc0d8532584ca06c42df93971c920e8c9218388a5db30944068c2099f3304c4068c0e84cb16fc0d88399122631545de826517ae38541d183891932306467c87bd185657ac67e8a57197635a482a8c2b2a5e17e41a88982a48f076c9ea514988ee11e4009513f867644fa528d3f50bcd22b64358f6a84cb16fc13288ad14a231d2456c1b10b7e)) (q (ReplayFast.packedGroup 6 0x1543d58c9910aa2bc45bb8b5d188a2ee402283b716aa3f04224856318020e9c0e48895134627f42c98a151436016c4cc824304d122566dd8d5b112a1d7a647cc63119a309caa987c318a21f2c3ff80550f5632643948af116ee2d746228bb9182a27c48ee804509d627f4408880f128e164c34e914a90832334aa987cb0f86309c55f9172835b03f40d647ff997232a46c687c3197231446318c6d296a1f2c3d58c151772210493a8fab17a613ac3ff8c269083295c1f08cb9191e30dc2f18d8d0f962ee460a8b5d008a1f0c62888410f5635d437192e5184e141c85b4c8f9b1a1f2c6318bb9182a2d740228b77166e214c42a8cb918da1f0c62894b510821eac30b947d1b5a35d45278a57184e526c4bc8d6907c213ac2f68099191e164a65ccc6318da270c6c687c3296a1f2c3d58c51182a2ee46228dad1976288c65c869b236e309a65ccc15236e32e46134dada4ea3eac5e984eb1b8a19446134da98ca237123b3c7670c213636aa988cd816231ba3ffc055076e21043288d7511990ff61a18aa50bba3be488483fd02d2299c3499093002646543ff4d838f86401a6b5d1492a96004a47cc85d10051c0638088f89a9f1d3c7e587ad21be3182660ccc104f21a3c34985ad002533060b38cc09a7b043418686491d621bac0094d078f6a134475a432988f60eec0ed9181096e0b4c19492251e9532fe8c19468995f2ad4a8f4ab9957e0082177c3ad008a0bba55ac8e5138702c4a4044c781b2001c4e141198a12131c8e881190a65231e36886d512ad1e6eb0281308d9714445f943799b96113c1bc46098e822ad21bcc6cb1b963634115860906f222e497c83408c13372c11586cb1b1a18243bd94711569117608b801916b910a609883d68633176c18c92e50dde02c48aa842908b9169e1b48b7d1c4d117655f864b24324564986872328a6171218cc64b0bb62afc058831922aa0c34986842922fa4862214c6c129010c662ed864b1cf502c655f80b11a922b9c18c86ed0f3602c44659017076e10a418692e51d1a1694b14431981621e6c4d8901718b61e6c0589017186e1e6c0589017182a0c6422e83d686332ae465f8c990f3602c446387d11362405c05685a701621e6c80b80ad188a31b44c08319195d169e2d38d4317a5169e1978c450ba249fc5bb85a6997f1e6c058901718c532be05888c70f56160c4258b4c957302c43cd89b1202e4f1c62d487580de4d0438c85810c151e6e2c180b10f36219443d8879155e0fd40098089195d1e6e2c180b1118e1e6c486830510ea21ac4478d83002521d605888cb118e160c55c87d707a6353c0448dee8f3702c446588c70b060fd443683c10fad19ae18295308c3b285c2dd4583a83650d47a5801288c3074c009445d890a32fcac0890b1b220f0c379845c826f4dcc30a813728d5108e45e8b051fa202e49e4923085d70cfc9cf40b181620bac20dc48b091a0fd46e9801282571c9c27580b79ad63d02058c64b016230cc32b8b930ca230740568c2f18161e6c1eb82eb08be23f414e847b15ce2fdc61a80b71c62106c61d869b202a04aa20dc64b0ca223f414e82eb08be1e6c1eb80b1181602b46178c1d0cae2e4c23d8bf715ce30d405b8e310032260443a40b79d262c8c56e8b631792596c0698415230a27044e48d3313d635a4a8083eb0bee17e432e866305220a54a0740b18f360f5c17588fd0c96194414e8657015a11ec573848b19320fd420d80191212212c0588f5d0782232405b87ab1c7e108c34b846117a63cc419782a118b511865c78bf3178a0cbc20a839d1ab902c6175848b07ea106c484884b00321234009858f15ce326423d879b07ae23f43258651053a195c056866b2442108c68380b1171e2fcc6098bc50e5e0cbc9ed40b18b061874458872f0e622ccc5b98aed18862e6c5db8bd117fe011420a84610162529c0e48d5d205a15cc8648b789a0f106c00c8c5a8c3b0c6415044239846302460f9499178e0cbc5a6441b85d6122c246801307ea2b9c23d879b0c96194432b841b19960f5c47e829d015a309c6368c990c3a356c6d68c5b182a31145ce8b3716ee108c631461da44227f4ad885a7a442316c6228b9d166e305463188ad1771106e2c78c9907ae23f414e80ad1eba0f047a885a71456106c30e45a7a96a0f5c80f832f11921eac6138c1518a254ec5e9441b815a27f45158a5d180231b420d8d071822308c37d85a69a0f23f460a829d229e3cc42888621035231443d78c272b6209d4724879c90ef29dc5e1479b890a0bae325865710ee1e6c175890b1a0e2434b27845d87ea1bc417f834308ba4d3a67cc1d3096e12ec22283288f370f5c3cd8cf9155e316a67ccc150ca2309c43b8c6319f21cbc69e8c510f5e242c486884b1cbd34f643b8c630e5e33e460a8b7715e22cdc32b8b9d015a31143288c27193223f4325829d1a7a1344211832f18da26045e94d3d982a1dfc5158a5d1c9a1b3c4878f5d109648844ae44238d36356c50584d1066a4a0c211881511d91e6e1eb8cf910ee195c32880ad003235cc3cd8c6718b2310c6098c2517361a6c69e87cd11920e647e68e3117a134f662782f125251e6e6b983d719f2195c32880ad0f36310469e8bcf14aa3bec1968e31076e027c6d08da916e93bee6b986510cae33e41eb80ad188234f45e780190df6308c6088c5f10ee) (ReplayFast.packedGroup 6 0x2d7c1328b7b1b862ddc31b8d05040a0f4c5a5821120050f4e90987d307a60c9432a927894c302c45c146379fe23d7c5a383a1169509966e18421065e0994062835f073e2d5c48a8b830ea22dda132cdc300a201340398075009e01c431b96572b762d2c0238b5f1416235c210832f04ca202c476891512361a5c5c1960b16ae2ddc8ac8b630ba227c439287270e522dbc5b98a610f920fec9d192d284cb10845058abb16ce370c028804d00e601d402780710c6e595cadd8b4b008e2d7c46b832f160227c42e385d116c619148ac86110d2e161c4768265122a2ddc5c195dd09fd2c06393872916de2dcc48a891b17062d5c5bb886f1fd92aee32d8fa88c6f18dc7d44a718a2221348fb463796ee18dc48d8b568c6f29c42e88b63008e2d7c32285c71b8610841978abb160203148ac861126820c8c48a8b830f0e1bb49b596310cfa3e1c31b8dd4960319142e3835f07060e8c5a38d3d16952aee322883710864d040ec89150e3a1bb45c14a71808e2d7c03a807300e20144026804f1b86282c46b8421065e27c43928a7111da245448d869717062d5c5bb87511a0a0d7c10280c522b22aec41088432cd607643978b6f0f8221943d08df30996148c9e186850e3d2aee3bb90650f56230c1f395b094e3202c46b832f13e21d3c580807500e601c40288abb009a013c4e98dc30842246c48a8b5717062ddc3a88d05040a07948328fc5205e134440d8a6f13562da464e475187460e945a58b47017f0c9423d9180808f282c46b8421065e3ed4476804716f62454b0585cb0ea22dac05f8b6b0b9627c45bb8b0100ea01cc0388051157601340278d5b0f823f1481784d10e66430440d892714e102fe0238b7b11ae0cbc5058fb5122a582c2e589f10e4a1084476880b0eea137c7a54047817e2d9c2e588d700ea01cc0388051009a013c19780b11706245c5ab8b77008e3f144f887272007434c5b540479f6a02c45c18b77122e2d5c6e18d5b08420cbc3e39019168e449c72b8b4b008e2d8a05fc5ef1b86196c187960b122e2d5c5bb80bf0f8e034c80c8b469f6b370c34d8b671f6a2dec05f80d3157e2d1a05fc5ef061e01d4039807100a201340278421065e0d7c1b1839920062d1c32b911f2cae084405f8b4aa00717bc1878421065e0e848c28b4b16ae35dc05fc0bf0c4f1d0c3134fb58d363ea648a960a9eb31d4c8c84f4b9ab617d448a85cb2c1515ce2ba857311d9399e02290670b2615c42b788ec8473096c1008c73075a230c5468dc31cee408c5498d7b151601145c18afd168644644a58e5d1372285c7a58c61047208147ac4239875a230c5468dc320462a4c6ce804529b23c741368e67193a08e41894f598e7631bc3e0877909be164a7a5c32f1a0e40fc4acc29512b13d0619d8b85253e4092749c33b24a11f4605687d11eba08023e8c0ad18de54d474980ad18e61f443588c75106e0c8485c8f97114e0ee48a4871509753cb63df8c1a9d2702b43598e93015a1ab461695350fa21ac463a8f2d17e23d045ec810f08423d64a5e83231f2e45247a54f59815a511a7a5cbbf18e631d4a2394bd064646045d195391b86306c5468ed49e8302b435886af2a6a31d41159495288d3cb605695350fa21ac463a8c6f288e0c8c237843523451f460569009015a53943e8820081eb4204009401d81ea007452480e507211f463e894e49df708045df83a318e53a4e4218c6e99ff46fc67f90610d253a363e094e49cf71f24a724e618676524a72fc72d1c4f0cd44c74def849e0a12261c933129625fc49384c324b536b68df81970326444c2ad80c28d1b552c34683909b1b05f40bf81289b13452494d4d7581ca22f269ad33b026207ea690d1bf117910a621084289a1b120c0094cb9869622f252dca0d2bed267e8138ca68c8f191c6869193283d080652d86511a86306c5df8a5b17b208044cf8abf1745267e637926918c230f42888d510f9a315c3938211003231d43db8b8315fa2d0c02283a1236e301c215827d09be33d46258ca906ba0cc47968a5d133d32a628889c71b8633144cfc275200509f63db899f21c508065df8bd918de296c6a887cd18ae084400c8c7524d2318432885db11960e6455f941f09be438c52c89cb236e2c342ca820104f9296e6378a5b1a1a32a4187942f18de296c80b8abf240932a66a18a5b985a31bc00c8c7518362efc3258657187a0a745d18ca918c20c3c3db8c4b0d36296c5ec8e31076e1f345ba8c570dce08143938a9c94b731bc00c8c750d3614443db804517062d0c52d8e57180e28746ad8f591a02400c45882749953195c3258c6f0f8e5744343873b157a329c12a837f1eca22f2647c80b11d9296e34d83bd07423f3472b83d7143a36944bc8a5a9573249c4634423876e0cec91684229333074c87348cd8812120c2408012908303f407d8c868fff34d488d43a791721d1c3a2808128fd0c660698fd28393233418c8c6d16ba2afcaa981c9109638c428c88c917a630041cc83c11aa236248c48c27186e2a0c39d8e6107ae095420a832f2052137c8f6431983921464a3e42699a5a51f2121c6cf25c9072612181c915721ffa09bc65111961b046909151026e0082121c8cd0ffe015462285cb184e1744aa987c3063230da0e4cc63119a309c64787ff10822f4c01883d7066a22c4aa987c318a2305427587cb0efe))) (q (q (ReplayFast.packedGroup 6 0x9c1cc89d31b76045c54f81db2c6e0ebc22f9149139a273c5008abb12c605dc05287ab01b21e0467e8c16995b511c1cc834d07460e9448a88c117460c948238a9f03b658dc8a48abb1cf61f3c3e4924d18ae3f746304abb8b823e5c4528f9900ba4b3255ac863100521be38585f329751fc639e95ae8e1717cc472870b2a3e1c2c2f980e118d5198e4378cac81c33d4c38580e123c6318a070c70b11ca0d341ed80e107320e8c1d28bb9173a11ec0ed91811d0212dc68f831f271e116c1fa80131ed60fc60cb85a90e3d0386056870b0842282c6228af1008e29a44e98dc311ae0cbc682835f156a23b434f86a11576252c82c821305722ee462883eb07e2117c330866324fe1fc462d884b01c23daa55dc70b015a311434d8c270d2e2bc459b80c5065e3c8c4e988d71c7a27c439b8927018e2e740ed86531f3e3c3c2c08614956b1c2c2108af1166e02b4622832f008e235c409879513e2171c2e885cb186e309c37686451c1a18ea526d12f13e11e5646b8737102a345a385c0ad0be6282c46b84211576202c47686970e161e549f68fb50ba229347c38fe2949b3a14322888b2b5128ee7d48b3a946312d4a3193ea921f58c448747958e16282c21088d71576202c4768697015a23f42f988e5053a3fe4376891b0c6a58c43ca890f90d61184966479591fa1c2c742829c8e17235c1978abb1476246c1ed8a0b0842202c4768fbf015a23943858cad0c691db648794d30b824e8a385c8d7065e2aec51d89f112360f6c2f98a0b0842202c4768fbf0d2e1e545268911156a02b4472834d07ea11f4385831d114a400c25c8ccd28c601bc51886130eda478c80f5003a61e07644218f308e170fd423e858511321c2c3879002949b2ff43978727149a20845fd5003999a01bc518860f156b4e0c079479591ae0cbc55d8a3b13e21c9448d8dc3156a1bc41fa8d731e161e5423e87c1175256ec5fd4ab587b60cbc55d8a0b0842235c40588ed1f7e242251dc3db065e17cc505842111ae202c4768fbf015a3fe47428ab51ba650d451d4dd398ba2dcc63289f110421c9c6294a3b94761bc46e94a3b8be6004c7858bbb1476168c67493a30f4203cc487870b255d28ee47e85f31b861f046298b0d228659b451d4fbf8d2e02b442f886510d621b444583f500261c7c0e68843203d2aee05685f3065e2aec2c188651f7e31745b9927f015a311c43585cb18521e1c3358d909f7f160c435886d0026219455d80ad0be60cbc48d94250cd611fc5fe8fbf24fe1e1c7f1cfb50ba22fda5b9cb73188d3efe5fe8fb724fd321e59d8af5190d3ed6623891b17f13ea648d8b169f0f246c61c4abb8be62aec5268df390be160a526ca4d18c92aee05685f3008e274c6e18a0b11ae108419783db1576522463282f118862ccc5768c4f1be656ec4768d05176e1a7c3508213129638f480f87c91eb30fec3cf4abb8be6370c210834d157608147458f591be731946f983a503b62e6a6f9c34d18ca0e8c1d288c11736316623d892895772aec23f847d00260fd46654abb921a419447e8dc311ae108419786ed0de20fd44369559063a1c1c385870f0976227c1cc87ab06be031462c877b0c2a1c9455d4c59815a17cc4e988d708420cbc26f8ad71be631946218c3518b2304c2e8926b11853d6639e885f10062a647a5c7cf249d327e2f98af51676011c4e9842514020a4c0a68c9e96e730e45b98c5c9e031f3c19283b90519345e4e98f230fca345a71ec661207e078ca604df3900a0a3c78083ea9a2f3fec1f845f3816217ca5b9c5d124fd265616189951eb117ce2f98201a6ce08025b4c6850f292aee14e89f0956b1c944f84767916e1d9a2f9c5f3236e51f42f98917156a2aec3e58bfa957717cc48b8ab50ca2370c7a88ba9161a0e848004ab5a36e17ca3e5c651202d18de8698bf88be718dc2f9830f0f962ad48088c20956b1f2c31b85f3061e370c1a6874f184e1f1c80c84030ea72e443a983a117591f2e31b85f3061e370c1de832f084223243e387cb1f7d18de2f989170c6d2036325865717e62fdc8bc8b8c8c6f2fd41878dc308420cbc6008e9521220e6471e8b8c8be7245c50588d7084223942f986371f6e18d45fc8bf511da2ad455d880d0e762fea55dc91715a22c5c32a4637877a18da3a9c421065e0d7c682834d161a411422b46378be62da4210832f157a2aec74a8a0b11ae1084613863715e22cdc34d87529577308455d8c5096d3370c5b48fe320312da660f8421065e2e5487d912706be2ec41cc95548be7245c6e18421065e17cc5b48c1f187e2fe45b98b95224e3d745d84b73a09a40625b4c5f3122e2da486a8bf496d3245c6ad869b0b963fcc392880d156a2d7472b8b01a2aa30da406c4210b961a6c197880d17f62aee6e18d5b069a100c5d9804b224e2e5c32b8feb23512036505842111ae23b44058d5b0f9a1bee68b87748be7282c46b842111ca17cc5748c23165e310437d94450ea723b432ac80d102e206402389d31b86235c210832f1fe6476439587531ff60a6486192fe8be7245c46b8421065e1c9c4f88f5b1f6e18dc60f8c450be64db432592128be7370c6dd82110f6217cc1b146379eb6370c210832f069a172c613864b2426115c5d68e8b06c60e84062904717210f4e3a188f884cb309c8c28b5c808f09945bd8a61008e245c5ab4047808e) (ReplayFast.packedGroup 6 0x17cc63581db177624a422f84250572078c50082050052011c46b8421065e03140bb80a5057a314c1fc838d18a62cec6ad93b90ca61934614816b18723b042e486a31dbe27c21fcc5f317760f441d7820518d60c9459d8047141636ec46b8421065e0a148e28c170f5604b462e8c47123e053c3308ead0b4223b215ec0a502ee03140ed892907a20c943e782bd12c6373c142420d85c20eec2f983af05c2245463588e504b608446298207041a2cec014804713de274c50588d708420cbc1a683db124a30e44d0812d0f82311c0258c5d16e6174436983f9205e26b42c790eb149a2804476866d0ad63fea4d0c42105c217cc48a8c6b11ca096c1d781db124a00a4023832f069a0f6c02583f90b82258c51883230ca644021fcc1db27aa45241fc9181096e042419191c302752496025915685c31c2c2f988e505c252f2437c0491e011a161dc8dee85c30ebc2f9804711ae1084197868505c224544928b9f141608141088c531b86449c61483a106be031460b8045239a3e0453489a10ac621bc47686970d3e15bc2b49159188e30e4866925509f254cc3f88c650abe269c421876b139e3174752815f2bc249824e7c7b70e5e29c24d3c77720ca1c9462e884d0fd91fc641087f090df202c409886e934330a41088c53041a2cec0148205141643244ca8c470d4e45844768c392caa429a4cad02f1e4631748318c64924b17cc48a82e10d0a2eec1dc89ce90df42b463245a1805224cc4a5899512fe249c4f885d702a90b8648a87ab075e00a42f9804713a6282c6dd88d708420cbc59d8b9f025a311c1708bbb0f9e1f246298c1718ba084c105902f0e4e27c4756903f1ff626bc4a582990d422492170c5f3075e04b462387ab008e370c50588d708420cbc10883a118a63e048e687c11342305c62e85730d3e011447685710ad60b8428786d710ae16844fd853085c317cc1d7812d1b860cbc210821118a6282c46b8c47008e0e847c091cd13421a7c4768813041a00a459d82070f8231748178927135e274c14c814f193a28547388c17008a15cc3d590eb205a321c21282e104de269c1f08e668d0b0ebc2f98a0b11ae10842c78685122a21bc4768a4d188e04b67468e7b025a314a526c5f316760ebc014804713a6235c210832f0d421a7c33083ed29820ae480246618d3e1a842f98b3b075e011c46b832f0cc205444d08bbb0f9e1f246298c5d04262c424d0cb3b005208448648c530f8240bc62e486f8b821a1448a85f3173e2cec3d5858f01120ebc01480471b86235c210832f1016239c4378c47191e053c0a8814d149a204c40b8c6518a6218c3e787c1114646645dd8c1718ba0c241d09127008a40bc1af8c29205a03149a0826f22b2268461c897900f9323e1d78029008e27bc4e988d708420cbc1f694c1120611a423381e32aae19ba526c3af0586202c2f98b3b0052011c8028c9f18ca429c431821111460c945dd486f90163a34a728f9505e11a1648a83af040a17cc6e18421065e2e7c3428c2901a6449c1af8bbb07325142342c5f3075e235c19785c1040a21bc5dd821118a6293437285b50dd6311c44e8c390ba227c46e987250d0929362e08a4d1f2e1df419184fb2682534c037486f864a17c61dc9278875f1c2c2f98dc311ae10841978e8b06c60e64062886f288e32b463983af0be22e7c06983a118522eec19287cf139e3e5c7cc85c1149b20dc421934129a517c61d7870b0be60cbc46b84211b863a2c1b180c510de32b46398b3b288e009c1cc804713de282c6ad81db0be2345c82393d5021230e41fc858f0caa30a42e489f114623a343e08c471ff231745b986d30cda23b439887330ad63f7c2a34a3191ae30e461485c913e2170459d8a0b1ab6258c1918c17013228c469f86972a6a23b4623880b0f2a22744308c649463170437285b51ff2323c44e46558ca6012c8d445f18e1617cca2381db075e0cbc46b84211b863a2c1b180c510de32b46398b3b004e0e6402389d314160c943e7892912c6117c2128a0102ee029415e83f91b9e0c14514921b050a227c632821d10160a4414a88ed080e30a407993c0880f009c35185f1149a252a15ec28f03b624a459d8a0b1ab6066c0de93b9182e194c3268c29187217244f880990e4a07b415e89270e62595462e8c6510ba101a15ec97d1296055415e869b11d90ebe19788d70be61c2c2108dc31d160d8c062886f195a314c6398b3b288e009c1cc8a0b1ab636ec1d78bbb07422e7c0ed904727aa345c08483f90b82333451887ab0d2e3a444768c651016218c8cc95352682195268bc04b027533362f9870b1b860cbc2108363018a511c46b8e8b10de32b462983af17760e845cf904718e62cec01383991416356c2e08963064628c434b9535268223b432acc4718523d6c32a4a3183b61c8c38f86530dca30a40b58f5b1ff217d24b1c1db157658da1d7c70b0be60cbc46b84211b863a2c1b180c510de32b463988e5288e009c1cc804713a6282c6dd834d07b60c941d78b9f01a6033c6148963139e17047cb88a5101628c44308e2511da1d8422f8c6513e215cc2128a010522198435349cf864a452425d81d307f22736024964692c736ec3d58e7b0f92311c62e872713e21d7c2e385d109be30e43228610875f17cc385944710de0c9412d832f11ae10846e18e8b06c603146568b3b0922)) (q (ReplayFast.packedGroup 6 0x2dea023cb7707f2011c8318b6a808f0b345a7885d05c22dfc15e8e9d046e19540238b5708560bca023c2e116fe0af474e82370caa268c0238b5306861d0c17d846f1bbe2e0c48a8b7b0f360ef46d283f79f1e4baa179cd9d13ce0254049839b093a245c22f890b17050b3617982cd057a3a7475583f70ae235cc5c14571857a0b845bf885d122e2d5c879937685e721745a782e116fe0af43a1807500e601c4028804d009e0f4cb2b86610ae219fc17986548cff104c04a80931346367402389e716a636d456f845f086e2d5c1cd849c8cc3013c028807100e601d402682bd07a6595c1708b7f20b63a7467284d3046e0d2c32a8b53000a268a2b8c04f00a201c40398075009a0af41e9965710ba2d3c1708b7f0e8615c411b86551346011c5a9840f19ca200c6bc816122fd19561088095012209ac2bcc7bd16b515c615e8e9c87f31d0c12d8a9907f208d416c88f916ed0f4e41083d287f3096c54c82bd07f244545bb43f98ee60f4c5bb42e185c22dda1d7c3ad07462d1c5a78f3b08923282170c2bd04b60b82179c2371d390b863a1885d1046200c400889f113a2ca41798579064e328c7cd42bd8ae219541fc8399057a1d0c12d83a9075a0e8c5ab8b47169e11249fd8b3906760dcc4178dbd16b20b841d78797269119565bf83f90ade2dec1d48b570be3198c2d0c91517050fe61fc857196f615be3e38b7689fb0b344ce43f98f5602540488f17152636746bd826f046e0fe2263cb83080f24545bf43f996ee1eac3a18091012e21743d490f116b50ebe3a187a927de0e4a170c7430f32095412b80dd0026155c40042bd8f822dda153c091012e34a429a429998923df461d428598ea537491742398c26137ca61420d83a61c5489b4207878e58da0aacd4f18dd052e151840e825b0f144984119863e01ba057c843106e56f2002c421065e370c38580af025a3bec1af80c50296001473b90711746195461640058296370c210832f0e1602bc0968efb06be03142f98c73177e56ec62b83af040e41645a18029008e274c5058d5b11ae00140aa894f129626cc4b2903f13e2083447686970d3630b460d91590f7e30f44618a93151635ec4bc82390532131c08c8ffa847303148ac8c3d168600a41978f23219208e486c95d3174508363ca90a682ab196c77d835f018a15cc34f88ed0ae20554616942f0be905565df8f2d1836012c0aa8ba303c7194c8d44155ab6e3b52002cdc308420cbc38580af025a3bec1af80c50be631cc5df95bb18ae31bc1d782051416235c62580050ae6055447686a30ade30b48bd8c1b0ca61efc85288c282ab204c3f88c68800b1c2c0578dc30be631cc0968bbf2b76315c6378c4b1d1a10841978efb06be03141d7820720b22d0c0148205008e282c46b8e5d02aa23b44058005185a45ec3228777187a1c948a340058052253c5398e5d040e413c06689f1000a43220aac3af0052370c38585f3015e31cc0968bbf20b2011c499897f129e26cc72e95bb18ae31bc6258e8d029610841978efb06be081c5a189d311ae1a9c82780cd13e24324203873118d20a64630809d02aa066c3cf414b8be61c2ca23412d8e1617cca23870b015e31bc192812d0be631cc1d7804713a6235c197820d07320e945d18a9f2292117c4b18425140239ec0f182b9189605440a5420d8e1602bc63783af040a083462b886f0e1602bc637820d18ae1f3c21083af040a370c197835f18360314192812d04b600a402389d31ab6076c1e88a9f12c60a1422f8dcf084a06f40f182b9027e085c329864d132e30b414e8099129d083638580af0842235c1d785f318de370c197835f041a0294192812d008e084c105814b054e2e8c1e883f9153d0a9e19788d7008e17cc38583af015e31bc096820b1b8610841af820d014a084c0a58205064a045c2f8420d9b861084197812d0e1602bc63785f3075e011c4e988d707da530422f81e305722a7c5d191cd0296083213dc4df0c29083622f8a9f064a08142f8414b84b62d0c0148dbb0f5639ec3e787c91896315c60d8c61123e40bc7568c96825b1c2c0578c6f0be6274c6e188d708420cbca238325025a0d7c73b817717462c841f6412d8e1602bc63785f3288e0c9463989d307320e945d18a9f08be45245008963029a39ec62540af8e1617cca2383af005208142f9804713a6282c6ad88d708422394197834d07b60b8448a8c6b03b608345dd832507a224a4b1b845f28c6109450081e305720af40968c53042e1f3c4c9899712c60a146e781c10296253c2b9827b015e054462382a718521a8c2fd42a78d5a3c9213dc1db12520c941e887cf050a258c6e7819b19662cec64e899502a9052e59d8173029605344218c9d188e1df425f84fd0d5a52e2096c9d30be631ac0ed8bbb1252117c50083d1064a58dc1d782a704f60534623812d07f3258c8a442a793a6117c212828f140217cc1d7820518d60c9446b832f015e05444f88c470e4a1ca47128727025a319433f880318ba0a146e782db049246fc153427b857a0ebc4e985f318d6076c5dd892908be109415c81e314022cec0238a0b1ab6235c210832f07f209ec0cd81c10b4223b434b871d1e4a0e347b68c288b43205c2d0438d8ca619348d7427b83b62eec49483d1064a2cec6e789631cfa0e34096827b123e050c8ab89f10ca63d6a15ec3af13a6) (q (ReplayFast.packedGroup 6 0x2e0c203838b22921bac32145a58ba217245b386fd16bd15e615e807500e601c4028804d009e141c28f8fc516b61eb41534571953e2dda04bc3b9020a1d149ff4091809e0144038807300ea0134b2b82bd0122230c049c7b916b50246027805100e201cc03a804d2cae15c45c182cd169e0af40238b4b0122024c5468a9315162a546bd89791b66101c237914916a600145bf809716de501c07b8127168e04340ed8b63255a2d9c35886e524761c7c52485a90b4a3aba04bc2cd169e11bc5a9800516fe011c5a583b90efe1eb43938ff30b8e2ddc1928097107233bc6518f9c812f45242e0804716960c9423c88a32bbe2d6cad88cdd012e18ec3228b5e880f2a546d98407059a2d3c15e8b77008e2d2c0488093153e2d1c09480d319b22d7a2b8c047169619dc7a944c7951a528204bc2bd0122025c27587b91dea230a166cb77098e0b321d5c7b9118502561708094857b0af45a383a507562d3c5ab8b77098f011c5a593ed044a131a041c86701050fe63e78ce6844b0c942b78449044a248c4ce81d919de40321d7c47b0cee3daa15ec399057a2d3c1cf8b5703b6011c5a58b77064a2a7cb1b875122922e0c2e0891516fe328c41c8c9b282e1c7a15ec2bd16ae076c5bb82bd16ae011c5a5807727da112426342e196ca086c079409581d62d9411293c0808f0b845b1849d00e201cc0278075009a01440238fc50122025c04a966b139e2d6a118c4331bc502561188b7b012a0ea45ab849d122a0ebc5bf42e184622dec04a83ad168e0e8c5a782e107321274023825b170a3d040f883f9080d025624e823116f62ddc203809515662d3a2b7c33b0892524a04ac07100e6013c03a804d00a2011c7e2823116f61ed412d809501220d342b78a8d15262a2c54a8d9d1af625e46d9826f212e4cf4102823116f612740388073009e01d40268051008e3f14649920916ce2d4c2bc8b630bce2d1c2b880c501a63b245af45e7906601c4039804f00ea013402880471f8a08c45bd87b50c9a04348d8945b211d15e62e88f7d0f123fca2b7c23116f601c4039804f00ea013402880471e6a3f1224ecb77093e2e0a1eec3b119ee373492383f484d70cec725423185e62ddc1bc8b5700e201cc0278075009a01440238fc5012608c45a78b5b0f6e09ac8d895b109be41543238b4716be0c3c0698b671bd2399493e426b80e201cc0278075009a01441bc8b5704622d3c4fe8a03000a26a45a983bd21a611bcaa19657046e1952118c37916ae23940388073009e01d40268051008e3f1428c90d30f56595c5ad872704d611bc23d8b831bea2d8cb2982310a2227ec11b89791a223df407b8b670c461b3c1ee426b80e201cc0278075009a01440238fc521a6595c393851916b61eac19d83c904b6027c6d082370462179c8c98a5a84632d8cb298511158a27ea023c0470cc22dea023cb770ade2d3c24e8b57008e1c2c1184047893a2d5c023823192362dfa023c56f04b609ac0fa80470f8222e481487731495011e2b78b4f04d6013c03a805100e6013403880472cd6096c118449d8ade2d3c135804f00ea0144039804d00e2011cb35825b093a2dec5bb85790463595c3ca8b7f0d4e07d4118457996ee12745bd85f1106615e45bf45f196ee1f042b7849d16f609ac45c825b20ca07d4116806d0af234245bf4579922a2ddc91e8b828adf0cec13542e187460cec5a7426b96ee013c028807100e601d402685f12cae15bc5bd87bb04d62d3c1d1867f22c509ae1358b7f009e0144038807300ea01342f896570ade2dec3dd82e1040a1a7c15e8b57075a4c5c5a3426b809e0144038807300ea01342f896570ade2dec3dd82e1040a011cb35809501223a4452c89a9212e09ac1cc83a9046e2d5c1c7847b0b4115be023804f00a201c40398075009a17c4b2b82e1040a15bc2bc804f00ea0144039804d00e259ac84b876d134515be2b78c7c8edb36ec74882f28be32ddc3b68b7b003217c45bf476d96ee1db45ad87bf05c2081469390968edb1f04170873b07460ea41d68b4f16ae2d1c1158dbd275a21a470f883511390beeb3c822c85c3013c03a805100e6013403880472cd60b845a7866116f61db45bf879505f62daa3cac3a304221eec509897b212d0bee3308b7b05f61efc5ad42fb8cc22dec1708b4f07461db45bf8b770f821cec04a8091122a246c5c18b5710ca0bec3d18b53046e00144d1826e8edb0b845a7866116f61c2e5bb86a78746013c03a805100e60134038910d2cae08443dd869fa12e19fe6ce8a93085519862f882f385e62dfa2f8c56f06f214645ab449da11a2dda1bcc91714c10bce00c8b7685c30b841798b7a85c3013c03a805100e6013403880472cd60b84062837916fe1274b2b82f10f761ca448a960b0cc217c45a34661875a15c46db88c28be303140758b5f1fd22d6a2b8c09101260eb4094449d86f22dfc170873b057a24545ab8b8316ee21943e08aef07f61e843bc952901da1db4265946d0b460fd21bcc2e1018a024404983f9057a2d5c2248373078e2d1c09489711b66356c54a842b16d61cec3ea8b6706f22d7c46185cb0f5642ba1bcc0ed06f24df2215c7bb11850fe61cc83a906e611245ab42e1857a4a3c5ab42cd96ae0af648d8b7f15662dda023c2e1057a0b3402342f3aba22dda166cb7f059a2d5c657891b2ba22dea166cd2d0be2) (ReplayFast.packedGroup 6 0xc94b1c8ca31072024a2f3c73b0f92093c96594ff280221a2211c423030a2cec3df8b1a884717c45a18b1f030a2cec2f38b230b92108c48a891907320eb41d18b37167e2c5c5838b0f1e7611240ed931719364df22f3c1851676003c59785e7075a0e8c1d48b07161e2c5c0868a51170a022c29082551e0d179e0c28b3b118617c45a18b1f030a2cec01c8035151a2a4c54a8d9d1b6609b410285e7161e459c32a8b070dfa003c5978aeb1626001459f910d166d195601a8037231d179e01a80391526367413682050be22d0c0c28b3b0af22c5c2b785e68af317c45a1818512322cea2b8c47b197d061658d8185001e2cbc9348b36830b1954591803500762c7c0c28b070af22cac2758571145e35ec29987bd1616109c59b4579830a2c1c0078db9165d06160c28399001e15e459741858caa2c8c58f800f165e06142e48035006e034c092896f12f2453a32ac00f165e343c59b45799d2a2cda24ec0d32155061658795d1166d003e00786550cc2003c58d87b71eba2c2a007c00f164619840c287271656289459b41858cc2003c5918039006a3b8452e8a651b7626a40c28b2b0af21c2c585849d22ce51841d08b1721ba2c1a385cee1030a2cac53183e10cc2003c591803500760f0438545799dc206145958a6307c2003c5918661006a00ec5878579079a1c2e58d8d4d216e2c7a2bcc661161e3b840c28b2b14ba36ec0078b230efe0edc37f8d4d040a2c7c67e8b1a830b29944d4800f164619843bf8039006a15e45878a771616061413682050dff3bdc1db8d4d16e906160078b230cc229dc1cc88c9030a232a2bcca631b6615e458f8661001e2c8c01a803720863d745839617161515e6330800f164615e481d4661801e2c8c59d86611686364459d866116862cdc0078b23091a122c9bc8ccb00251a7e37f8f208cff21847054661801e2c8c330869f22661a9c585804b0cfe0ea48ab8b168d3f1a7c0078b230cc21bac7c1469f801e2c8c330864d061a1a7c00946fd92322c5a353c3bf1b091a7e48c8b37162e452418e91808cc32c1c3308b0b075a19fe3da8039006a00ec4618a931b3a35ec662826f1b5e376c3c88309166e2ccc595884b1042228c58d85b90a6919865838661161e00e401d891512322cfc58b8b1b0f6651745498cc51b5e376c59991451655198648a8919166e2cfc1128b168c4b08a45b0828d878a1f3c1148325051a3cf42238aef0e7e50ec06e80488b4b03140928b068a6313e4072400f8a62003c0588b428a632cec2d28530801f14c40078b3b0b4b1ecc58d432b82f24392007c03b00720cac59385d1006e1b4c3128a2f198a36bc599800f0cfe1e4c39385a50cc22caa33fc03b00720cac59385d1006e1b4c3128a2f198a36bc5998531001e212c59b86470cab2cac3d78b1a8c8f1cf4414952d113a170456b88008b4b1c9c5958917166e434c58b453186562c9c2e8800f007200d401b803b0c8e2cec2d28625145e35ec6628ddb0f1e1e4459587250e5e212c59988290eea137c59b889d0b7214c458d464786562c9c2e8800f0c2e191c58f9259257a28ac39787271ab62ccc59586550cc329f459f46558d362cdc9318ec08c8f0cac59385d1007200dc01d85f116861b4c48a8625167e2cdc51786c100fe33146d78b328be3127c59b45e7922a2cfa195c32b167602b45a185e7167e246459b8aff162d179e1958b3b015a168648a8b428657003c3bf8d51061d003e3bf803900761eac0078b3b0b422cac3938ddb14ba298c6dd89bf0ae22c7c2f38b27065633d22f3c00f167600ec01c87ab0b422cac6ed8a63137e00dc2e886250b4b1b4c05882008b43003c59d85798f9a2cda2b8c61724b1127659b8b2b0e4e1eac01c80350fa62c6c585946122ce0e841088cfd219d003e0078b0f0efe22fca728b270ba21eac01c8037007647f4211872707462cac58587cf166d003e3bf88bf29ca2c9c2e887ab007200dc01d91fd0e5e1c9c5998b2b001e2cfc48a8a3b166e2d0c3e783dc8847230c768914e880f0edc45d88b7084657dc925438b965a238c624437985560a8c0b181590aa201ba179c08911990b2616482f3104623cc42e88230e8620046688ca28593208c685801918a623c41ad8a7d19461f3c16442f38032208c60b88f30032384461484eb18ba1c9c4118d0b17aa10e45f68aff065e0b342e588e306f20bcc192898f1776293c76c43798b86328a179c047003210e45f68ca315fe0b344718e111852172c4118d0b17aa0cbc2b1841318ba1ebc27587270fba2bd459d82f3114631cc4258ff3131e22d452e8a4f13b23fdc3c5878d0ebe142c0f082131ff626b487583ec85e7112c65184391046217caac8cd124bd0b366228019188d0af67d38c3a854f1de42658cec809b1a8c7f04047809a2dec179804d16f6011c5a5837916ae3d7c5bb40938b864eca048c5c1002501d635f91aa802b22dc00a40739072328a038c15d00dd013e34d8ec0809b01345ab891909390136026804f16c6011c5a583b916b601240388b6f049e51345bb404d809e2d8c026804716962d6c0388b6f0f8a53fc2b84071857a1ecc28882a680a357349bc8dcc809f013c5bf92bb0b41013e652804d859a2d3c15e807500e601c4028804d009e595c04888bb068603945a9809311862a34545800516fe0234b358729092616945b192bb0af2))))) (q (q (q (ReplayFast.packedGroup 6 0x37446d6806e92af0e4c1c8823712ad27968df81690d25277e40a881307f526ce9b1863c935b54b4633497f8cc625fa4d3cf711845255e22f8956934316941fd4995982a006460c497b98a2006462a491f89d633f43ad82c3123d25be29783fa92c71edc76e49579de20aea4a9d3770969011e0238c868987011c853400f801e011c26148c7801e011c463494f808e003c6544841801e011c42048ad801e011c456417b808e003c0bd40ab801e011c055446b801e011c235494d801e011c7314417808e105a4a5c00f008e4ea24a4c047001e3e82499c047001e4322497c00f008e558a495c00f008e4842494c04713bd249e007804713c92386023800f11c1247e02395668f3b003c023879c91af011ca0e488f801e3a5a442c047207921be007892e825f011c007812e8d53011c3544847808e003c9834499801e126224bc047001e125a422c047001e253241bc047001e58023f8c00f008e3fea3c0c00f0f011f56007804722bd1f1600780471fdd1e6e007903e8f2f011c007921c80c7003c023806280cf003c02380668f2b003c02390e88f13011c81c4773801e42c23b6c00f209d1d4602391188e17003c85946fd801e011c8754685808e003c802400d801e0032331c00f125519860078e708be3003c02390208bcf003c49345a5801e32722d0c00f008e32122bcc00f008e255a297c047001e254a1f4c00f008e0fa203cc00f008e01e2259c0471265126e023894e80b7011c02d448d808e252a211c04712910fee0238e5c87bb011c816436d801e011c717426f90c637e2126c51113b907de3db895c81531ab405441f383a2195c0a188cf111e06fc39041dd849a40dc5d941859d22315461589132bd61d7a04bc1f7043e07c411181f304360cfc00f826f012e0614994951f06da077469783dd011621ac2e0947886db02b442f91f523cd077604b826f030a4ca4a8f821f03e2088c10d833f03ba0db42e083dda5825294009886d1be10db6b2187d910ca37c445193fd064d077613781852a3e4ca404b86ed043e07c4111833f108e47fc2e195a90e3e193496081dc830b025c137821f044626748f78ab3080a1bb447892a3108a3d1c3268585240e1c7a04bc26f030a025c5599328812f025c0568e3703ee381a0c2c09704de07dc20280ad1c6e3b2a04bc26f043e07c419f9341012e0f742029151159e10fc7e0836d1bfe162430a8653072606141c743dd9566025a1c5c39324060e3a0fac1f50c15025e137951f265207dc0f8801f012e21943d4922b0a45025e10d826f067e081411181f12652547c1c584230a4e02b46f993871e62025c1fd8c651872305c1ee8c5c87f709bc994951f1be6086c19f8205044607c41c58423110a246c60c8c6707f630ea211cbbb12362ef21fdc047001e02b46f9863304463cc49c3821b0a4e07c410281df012e0f74297891b1186312462a8bef151a2a4c54585d1266e36ec6ce8cc512f20cdc9598065157255da1eec00f008e14443198c4718a631c41c48bed0ba241fc5278a591b76340466f8979131e26a445680651cde393431083370daa507204bc33f073248ac04b438b815a300c5fc8bfd17f62ea46028bf717e617446f98bff01263324527839912f20e4c07b8d7c84df371c13742d5a6824562137c1f1013d07d62ca84fe813f344404f8abf240506162468114812f52941c7409397fa2fec5d4907f17fd00ee1c591288067112424d8033156100e65dc842b18a100de61d8955185500d600f9334806712f416a849a801f061459d8579162e024c0078b2f16360f740198b0f23762c2c3df80351186061459d800f165e0f742bc8b17012600cc58791bb16162cdc2f88399075a2c1c075833b1d7e09cc7e7942d274e16246634035830a2cec58d800f165e0f742bc8b17012600cc58791bb16161efc59b85f1167e2a346dd803507320eb4583833b1d7e3f3c10288431af22cac7488b32806b2a546d98a931b3a061459d8b1b001e2cbc1ee8579162e024c0198b0f23762c2c3df8039006a09b4102809300662c3c2bc8b17006a00dc1d88ebf0b4a35b2019c5f1167e15e458b800f165e00ec5858033166e15e458b803b16160c940078b2f0f92198459b800f165e061459d8b1b012e09bc3dc8b2b0af22c5c01d85e71615025e59b8579162e00ec5858325001e2cbc3e4834d07ba061459d83a5160e179c342809703ea3b92137c18511862cea01dcb1b030a2cec3df83a3118600ec583818516760e8c58d87bf166e0f742f88b3f0af22c5c049800f165e00e401a8a8d152600146ce8b1304de459c1848f79108611bc1dd937703aa12ca01dc18516762c6c3df8b37001e2cbc01c803b1daa0bbc5498205042235ec59591030e76108a019ca8d000a00cc58943dd966e1bf45958185167617c459f8579162e003c5978037007624542d08b430f9202b49c3866307f62c9c5968b1316662c8c2e8872905620cbc1ee8b0e87f7024c2ed8579162e003c59783fb0dda4a54b1880128b4317c459f8579162e061459d800f0b422cba37ec00f165e1f042f88b3f0af22c5c0c28b3b0b431e7c1fd85a08be315e458b809319b22cda211c4df0f821de2049c185167617c45a186fd0126108c585800f165e2cdc3e483250cc301247114655864a1f24862409388462c2c2f88b43030a2cec0078b2f122a246459b8b3f162e) (ReplayFast.packedGroup 6 0x2ef43de861d1c2a04c41eb8bd7065e0c3c61595eb1a6a31d43a18647180a55841cd841515c6472c4e389d519760fac82f828f18da202c47c4647815204e4281861d22aa2afc907461d82720c3c2cad5d118d9125662a8c67122645a40c2427d816204e469a8c2b0152315462f830f0e4e026c2e5918a827302a462a849518be1c9c0588c6d1ffe2e8463a8af902722ba47a88bd71c2a30646eb8bbd008a165461d960704fa137c27184e919ea026c15e85d10f2e24f476e89fb06620ccc42b85350cc218722cacc6d1ea22ef40548c55092a46dc6028ae91c2a2f5c3288fff18be176ca0f84df0b2a438c3aa8a5913962b8c77c8bee8273326483e933906860ff409c85dd154a4cb49ac8863221235e41518998892b49a4636429980b6286a054caed18da30645128c2b01521cec3e18b07180a02c463a95d121222f5c5d0829908be55847bb8bbd194e409c26f959b144e25dc24a9164853302a455e839921222e84ae88bd718561cec3e18b07180a289461d829902620f5c20a832f23da137c7ae899e853302a484895d1144a02c469a873b0f862c1c63a809b1eba329c12a90272446137c265959b201628744258d552be902a65768963016231d458380a92ac207ec5128c5f2c0e0c3c04d8299145a520455587cd0c8e212cafa4963816231d462f8a251876306463394dd0e5e31b43e58f5d2a5e0c3c5de82bd12c502a65128c3b016202a404d85d118ea317cb038b0718320a6451594811ab63d7455f87cd0f962ef471887b72b362c444d640a9861e33d405485dd09f20ff48828a02944b28946364b278db224124d6c4df13592c8e52e922e906b07c412c44cd8e7e13343ba446d906a11b2180c4eb1ac6422a0d7c3410602362c0d784b693f3062497549e1819a03544d04999900a05a42ac894194ce004a485c8bb116e5124288884b1bb6200c11b8e3a8c6f2fcc48c8c1a84f7031413d445591620cc4199875f001a4e32166c49f189506ee058809a830f0f6c0dd890a81372c9c10088bf059a31244f08c4501362c8c31b8c3f236e307c0c38bcb1bea0f24ae88f5b188230343938b54830f46dc60f8c4526a62ec431b8c3f030e31043e38b292032271c6068b9519760fde1d0849c830f061c1eb88bf059a3124210832f26a62ec431b8c3f236e307c60690bd0742490c5ca409b988a18dc61f809b07ee36a460f8c0d09d637d47ad8c2f1a5a1eac1e78b9507924d4c5d895d118821c9c963889513f90fde04d9353176218dc61f8bcb042231141fb89c7197611545ca83a1236e307c24e8c0c88ab2c9c31b8c3f1fe2406460f87c7181a42d462043f7963e31240c383d7065e4d4c5d88637187e084404d84131a0a0d8c1cc83a1018a3c645ca409b963e061c9a9863708aa0cec1db83f71bfe0b5c582809b1a86192c04f43f7a6a631140f9c3b72ba22ba41e78b74830f080458f8c4913c231141fb843726ee061c5e58b2b26a626644a084ab03e643cc70987c7063a096467841f3a6a6012c6068bb10c6e30fc431889103e635444678b95183e192ca7190da928320942e188a310c6074c4a04999a6ee209423984710942218c21ec8a30b82170c4cc801287ef2c7c624820113c20bce1de8da508de0fdc6ef4187876e3af431b935316560cf40c38b051e5627e471b41878c6e4d4c5958187087a0dc41e792311fa232e43a18b74830f0cf41ba837316b24efc17980f1030e006c0b680dc96572c7c9a986372be62cac5e5833d165e2fe41e484331b5237d41ba8f5b018a5792597cb1f18922cb648b820096572c7c6218c490402278431b8c3f163e31249a98bb1188a2c9c93a8a591396293c6808201165231044d28237077a33c2594d353176218dc61f821124d21f1c6068c1f20322e541d096411cd12c9e9a98bb10c6e30fc3de8c0c9647080464c933b10623f62590d32b0ded07f63a0873b03f92c6e54c92da8c6f22fc58d80b1040218dc4f0c91717f1242e1eb8cd513c224220ddc485121616d47a693af037e06ea31bc4910c6d2c7e45f82cc8c6f18dc6224b1b859a312258bc33d24510a06140857896271cec80787768f333aac402879925392c462888a7e961f20e447d417b85260a440bd4b0ba6260202583d0d318d92bfe00c8c1495db1f2c63649f580b627d2574c6511a850e2e1a2838a95bf0394088924a95732ae42a348ef8d8219446a887a511de23c20fec73f149207f256bc09d21090cfe19f948484e70cec1394acd8102183a562c2950fe10b8645d82e09573281c2d0459981e6176c00ac25500290926079824927f1030e072838701850b4603494b305a22bba2c8c5990b2214d2539c965091929c61d98acc946b55b4a4a448b891628d2532c6451c1d231e2f388c694c322dc9b480f294b7359c4348a51a5c6004a526c8f111e61b246514a3b89f61632518c74b100d284e3228c3a940705a467f49e795fa2ba44268aec8b2f317cb038284825b086c09641398b2e04e42ee96810ab61d2487f93590546551416d92328b2f04e400f816706df021c1a184830e9904e60b381392c1e0d2c24191e8827304e41a585dd038206fc2cb89e721fd04e62ee834b011252fc0e0859721fe157c0358167082238ac0fc8f8d0bba059ca258613037e070409c836f072904e62ee81672896182c30981bf03822df409c839493cf059c20591e90aa6)) (q (ReplayFast.packedGroup 6 0x5e22293a7088e54d42a98f1b117a005cae58087295233e202bc37b06e6015c1a042bd916e516213ec3cf14aa57440f9833b106a344404f95f6832b0654391414383a204240a140b794a628844e2827d016e084415e80d3074217ec011836520d64afc216892a857b084413e85ef171e18643de905f0bf633f49598819102e1cb44f0428989d61ef47d5427f877a11bc1798391071e10dc9758dd114ce096213ec02b004e17ea132c9eb233d097e66a8f4f26f224e2122c9f509e109069a6864283db239465741c99e9a3d3c79b41538916243209bc7bd1e89026e187873b0262026a04ec0a502ee054a04dc09d15ae54546c14057a46201a433340558c062c82019cb91172e1c9c584403186d22bca00bd1bf0e861b943748683002d008601080b1006600c41eb80a900322f4c60a8a5f15d2309c6e3801900aa026c2e58c630392080423188dd186e1b4c4828aa9076e38c43d58e8918a213ac3948894804300c41eb8033015202c4100801900421d3c2f08b1f182a23bc5ae839d15e21054197846311ba309c13280570b96034c4e089c91abe35546998d692a020fac2fc814f02a219740f684e1120a198400682ed0fd2168442b8738816f1b7c5d54021806600c41eb8415065e02a422e801918a22d7460a839d0042309c13284eb138e47b465d8c37093a192ca748bb880af309c13285cb1b3500c6054803100322bfc05b805717a502de00c8137184d015e0548a8300ae11744bd80b10482026c2e58441101620c45418019173a436c18c87291e622edc523955480af00643d5861b1bc900ce054801900663004120843905e500ce054825f22aa02a412f80b1068e026c00c80330ba230da019c0a904be00cc0588347011a006428c897b186e1f0c3d5809b04021b4ca414033816e36a41a38df51eb634b43d58dc508920f243a7808d08ba006419d856f00ae09fc3eb8033245a1c4c950900c80af1d3c605908700ae307205bc45d004200641eb8c2708ba00645ce8019182a02c41a3809b0b961d3c00c808d0402237427582451b0e3cc45e980d3016d091600c845d22aa1d3c280424391ba1fb43f785410a8614f414982950522090c4c78a1d048a108c34e9318848b237437e85a10db24b82121c8dd066e0f8c33089050db216820c6ccdf131e1fb43f783350a8614f414889a08283449c7ae8ba88273179c4d7413582c6102a054c1410152063463640a9826a02a462a804b1c2a31b48218c3b183204e46158135078602c41cd809b015257ac63a86570486233c3e3963a8487172c527824314ad06362138135826a04e461580b10736026c2e580a92bd6306469a8c5518ea2be45d0804902822f5c12290db01a617e450e8a23144e340465d893f031a317c13e963b0e4e1ebc0958331066608141098353069e2fbc14482371bb61e34636850b10b2100c330892f180a26e40e3846506210a261e0828919e21f4c4e1418daa9a0d1437b41418b2a02c41cd809b18ea306409c8c2b18be02a462a87af076e57ac2e58727112a28ac03e8dc7187504d609c8c2b01620e6c04d85cb0152306462a82bd17de0d0c09a82eb18be050412283b7059657a45ba843b012e08ba0a0c139185602a448980b10736026c62a8c19026a2ef43de82eb18be31d4a6e8ac71876012c15e8bef06860f0c327810d204a3c249258393028212040c6883518da07cc58142eb826a04e461580b10736026c2e580a90b2a09141758cd718750bae60c813918560f0c0548c55026a2ef43de804b18ce02c41cd809b0b9657ac63a8e15030a293c52b8657048725e46b492ad1e2a17e209ac2bd17de0d0c05483c104860bac27a86032756521409a86f685d7090c1e082bd17de0d0c054891301620e6c04d8c19027234d46158c5518ea317ca6e87af158e30ec02182eb0c9e043481986cf12ad0bae60c80a918aa317c3d780b118ea53741218bd70782244c09c8c2b0736026c2e595eb1742012406983190bf252d450e8a230fa6340465d82bb226a58ea121c2bd17de0f040548913027230ac058839b0136172caf58c191a6a315463a859518be53743d78ac71876125444a8a5d1552378415d8507046e550ca84845f043624148998242857b02a4489839b027230ac60c8c55016231d42818c3b057a0bac2ca8c5f29ba1ebc71c42eb827230ac28180b118ea0e6c15e82eb177a02a44898c670136172caf58bd71fe6124c5158a1d2aee346cacd450385d62ef41ed8139185602c41cd809b0b9630640548c5518ea140c5eb8043065e165c66b864f18f6317ca6e901f0a0e1ebc5914597815204e461595eb17421c04069827c8a070bac5de864b22aa35644e14495ac5631b2175cc190152315412d87bd05d6081470a833b076e0ddc062849518761bfc0548913027230ac058839b0136172caf58c552ba252d472844958152244c6338139185602c41cd809b0b96306462a8c7516223f4c62f95d129690bae0548c5518321ef412d80b10736319c09c8c2b0136172caf58185149e295c6808d69092a0cb41978bd7076e371c2cb82eb2a9e17e224ac0a918aa30643de8139185602c41cd809b0b9634d424a439b983202c409c8d35185602a462a830f02620f5c30e8bd7065e140c5de8e150f7a0e6c633818514b2272c3238cd717420e847344647aa5e12521cdc0a918aa306405881390a06) (ReplayFast.packedGroup 6 0x1d546bc82a30c2243dc208840f09060b4c43184da813708dc8fe40558d5a33d4b0485dd07fa5752021c0b1165900ce05882012cfe005e47285ef0162080469a8917002e026c178803317e62fec5ff872909d6010c5d482eb05121ef45e18a57197635a455180b7061e015205bc0330162080448b809b00860bac5e18bfb002e2ffc5f982f117520a2452b8d69101a32ec5518a5913961ef4275872928fa23942f78d350f8e233c1cc8b0d07ae04c402ac1bb1f6e18d48ee85fb06aa23b2021c0b10402245c0198bf301362fec275801717fe1ca4a3e82f111ca17bc69a83d50596109c7db8635178658cc5118a2119762a843b088ed06a6251a019c01701360bc42f7915500660f541658403157e33cc0248055111100ce8aa809b0bde352401980430b92526c6058e05179257440f940439a92195c8aa801701360bc405b81bb0d3600cc8aa801701360bc42f7851900860bcc3e38dfa808714641de8d490cae455404d85ef067603f4021827d011611dc87c95f7227d03f69168407079502de2f7830f077a146474a87ab182a31442808c6309d61ca419d922d2a9e3942019cd490cae455404d85ef231200cc34d81bb211a0c3a019c5ef22aa352432b809b069a03f447b80b10402462400b82f111ca34d405b8aa111da10841eb813103761b4c019835306aa57c41de8519143a288c74a87ab12f232ec5218cfb2a8d00ce2f788e5016234d400b809b05e245546a48657069a03f405b8aa111da10841eb8131037646241de85191d2a1eac7988033148503f632b809b0bde22cc7ad84290bde22bc2e48f2718163814b3b8b92816f28842f788f7016e395c5cb40338b9617bc019898f01a62874af8409b8162080404d864b202e232c1de947c8137005c0588201122e23942f78d35013651f45f98ad117fe56fc80b87cd0b92195c4648b8d073206bc39d95d11786034c7ae8ba9194e011411b902704aa137c9118da3220e474c25f84cb143a288c51380fd201635544bc89eb1b3a25dc425926f1bd205041ed8131037618d436995f50cda467c235853d02ea0b9449982668283026c0588201122e51f44728bf3002e2ffcadf90170cae2e340d795d117861f347ae873b194e409c26f8da3144e272c1eb89ff065e05020d7c5c90bde0c3c5fe81bb0c6a144458886d313ba1edc06988771751026e6bb901121a6010a026cbd101a62e6a021c5ef061e538c61b80b10402005c63185ef061e316c910901b14fe06ea00bc0b1040223942f78d350fba005c04d81bb0b961a6c021804d079e29dc0d781df16da2e7460a8af118b62ee49108c37008a406c369807d0f2e27743ff8a2b145e27ec06484e709c227bc662866d25ae16442a382698bce28220efc1af002e02c41008917008617bc04d81bb0d362394a3e8bf32b7e2ff4a9686d30a22137c3ff41af809a005c05882010c9637d480b947c809b010c2f78017013606ec0588201009a1f345e9947d157e2e7460a8c5b01a649f450e897900fa2c02026c017105217bc39e87750eee54547ae9110808717bc00b809b0162080448b88e50f862af44d883990cae192c0219011107a51f486f87c30e7a329c1a1866904aa3d92021c0b10402574413440178fba02c410088e50bde34d40d78043079e0bac6fa8d2d0f560134ae88743173a30546288bb9002e30dca4d84eb037633cc36994430ffe287451185090a1a27ac6bd866d20ce15946488546809b0bac6fa8dc507920f3c05882010bde0c3c0dd869b009a303c6268e05235a0934062833b29e228341c5404d8bde0c3c0dd869b05d637d4a7180b11a5a1f5c3d58dc5079e239469a820103e62b545c78c111756380c0ef8a4f14ae0af46b4804c83bf1c9c34d88e51e22568c15e8a1d2be217d406280c901a224ac0ef94f0857b1b4c3938d0112f227ac3cb94df2c4e17b43368513157107ce2f7830f03761a6c6fa80b1079208042759443143a288c4bc8cbb03e64b0c15e8bae83e706ec058820118664ab407b81f3067631e215ec4eb057a438a175c0b10402245c47285ef28fa2fcc5fd8ba92ba213ac3de830f17fa3edc31a8727153a0af610281f2808706bc0588201122e0bcc1758043022e490c5f98bfb17fa4b0c83d40438bde02c410081af05e60bac18781bb0b96245c5218043178a2f0c5e692c322aa23da021c0b1040206bc47282f305d617bc18781bb0b96290c34d89171a6a0c446078b971766034c02283a12be23f3450e8a2707ae25e44bb807d024a23dc70280f700860af431f863d2b8e023c375886324e6004a188c5ef061e06ec2e5872706222e3c5f98bab074208441a08d9b1cd10d06187834086231c9c2f7830f0376172c2758311171a2e1c10890e3149e263c1a0c32d065e09fc1eb431189d61c9c2f7830f0376172c06990db02562ea44a383d7065a09fa179cbd3157e2e7460a8c51177245cc0698211074222cc82990aa85d70bac74a42ed9d464a22175c3bd035e02c410089170bde51f45e18bf317f62ea43e38e9d04221ef411b83c328de2e344598b78835f189c1e082cb0162080448b88e5035e100c3e98bf317f62ff446792c30c9656fa0d7c0b1035e0802165c0b104020f3452a94c9035f232c60a8c5118b6192c9618c3680af1d1c3a280dd28fd005e1878d8702623714ad383c9002e015c34481d90e1a06bca92965f1a41))) (q (q (ReplayFast.packedGroup 6 0x311c3dc80e110960f545e5844b11f6104c21c8be309b60cbc54f8b9528ba2a345498dc3198a0d7c4ae80c521f63b24617444b87aa2f2c0dd8c470d2e1b042258c1f25e22e5226dc3f907c6312423e8c3f01c20f545e5849f229211bc62588610b6a3f6462184db11f6128c23f447d87aa2f2c0dd8c4707460e945d88b95153e076c2259149282e11fa1c0c0e107aa2f2c0dd8c4710d20e041d183a517622e5423c8a9e8703038442e8c4310ca0e041fc83e3189206ec6238c3f0f720f545e584db11f6500c20984390b862f8c9d9847d1761136e0dd8c470f722b8434b86c1133a307c15a84eb11862a346dd8d5b239e3a6441b447f9f12500a1fcc3e3194a31221e6c32507f1038607083e3189103860708ca5187d03860708c45084e11fc26d83cd0e1e226425c44db88fe311407081bb188e0f545e580fd11f6202c4118cef1886076439484b709720e641928bb1093b10ac3dd82111d6511fe62281bb188e0f545e584130872328c5f185c31072227445187ab064a2ec41d1847d842228da213c42719461b142e188390e3e12bc451442786f20f3467788991ee50f362e192f52806226caf6437981fa23eca698cee80e30aa415183790026153492280708233328c58c84b503b20462070c1bb188e0f545e580e1079a0e8c1d28c4917622e548a484271889112e363899d0d8a112c90f4427864a1704451807380e6024a070c1bb188e038462584f101c2312c213845f0376311c23e8c451146229407e8823106620e467787ab18860e0461f8ca329a61b3c24e88c317622a2c3e48d552a06310223ec4f5229111d6238929081c3109c23a847f08fa0fd45f1801301c231142e0936b114a03f43fc88f481c306ec62383d5179631240708a8d09ea311478b88a4884f0bdc21384db08fe004c27ac5c11889136e2138c4b188a06ec623889b11324bd42784427988a128417b81bb188e0c945d8842707ea312c24e8c3f09b613c648a8c4889b703f48cd449d8376311c1ea8bcb04221eec48a8c4901fa23ec4058823188610ac3948eb2884f12a425281bb188e1c8438f8d571892244448a8c4a87ab31140dd8c47084e24541ea4495864a0f1425a4465902e108a22ec0f11bbd10a643c8012884f31245598c4485b302346858c8305b234ba203d2c50855100e4968e1725d6322a1f3c33b236a1afc05b91ab0e320f9c2518b4907fb03cc6c7831087cf0cec8da8325096a0dcc8a4821b2bbe03cc35b407783b6194c03a8f13274e01dc02543e38376311c48a8fb5188a0f569f68c4a879b0f345e543cf8ca6176c69e43cd8376311c1d28b9507462ec41cf8bf903b606ec62389151a3e3d4c62543cb864a58da1e1cae7127602ec486887b07e90f0632286ed25021e1a1bdc66313150d2625784b106f50ce61a4833887370cec1a2902886cf21a49854347878a47921a0c06b0c8a0d9a188c0f3159907a619284b500ee493c0d9886880f325e42ce8d0100f229e442d87b30a221e3c4c781e905023b541f3892685e7047c42242eb8f663c12172c7271bb609d414042cb866603ec06390ca857b138c3ad427b84f60d9215bc0c50c2909f619d8cb084cf1f045b4424591da511c0568ff880132ec40568bbe800300240008244846334643cd41ff875a41b20fac1db076a08c20f9ca8d0855010e021802083cb001475a41df953e19620d7c32321cd069e4e58d04833f14f434c866c82831a9c89940b78762170c2e091492639015605b8adb00aa23ca05bc14111f602dc6514141aaa6006486888fd106633bc2268cd901264c5cb37959f260a0e8c0a040b7aaa6076c05b91aa8283554c00c90d111fa076c05b8e6b1dae2a346dd81412356500c405883326ea3cc472a414183b6554c090c3bb193503f6a68899c816f554c42580b7133a1c44a6840b78c9a554c66c81db0032434447e89e7109602dc2b188390b8623ec97a900d11461c7c20984390f56539498283250d9e43bc7ad959f065e0e8c4618a8d1516370c7f989791d160d7c82c81e5293207fc39a89e0816f23f47359553003243446519403101620cc9ba8f311c8a4c5c98280932b3e0e8c108923881270c94b1c4055aaa61b1c677403380863004058820100862ff456880330ca223443e58f5117f6232c8008ba917e6149c1088399008a02dc07e805517fe024c4268a4f1aaa3404482944912ea1b3c49a8bf680ab1944465839904221c9c55f87cb01620804468834d15f601540dd83d70be60cbc58689a314ba27041368ff729be34cc4c7823b0be2280207ec0450e4e2b442e385db0bba03cc5fb81bb0da614444a78a7f1efa1e5c5868bff145e293c1eb82ab198a242a05bcf5117e62ea43289001008a232c1cc87cb17f61c9c058820108be02dc2e385db0bba03cc5fb81bb0da614444a78edd14fe2c344258bff1c160f5a05bc0b1040203f448080b681fb3d445f98ba90ca2400402288cb07321f2c5fd82110e4e02c4100834d05e2206402a83d70be6119c23489a314ba09c47fb8498816f3d445f98ba90ca2400402288cb07321f2c5fd82110e4e02c41008ad111a20d3465b8a4f14ae29646808cdf1b6626a44e594491fee44ec3c594df04e22c3495f8bf70a0e142c23583d72962069c0cf8055037604845ff80c719c235c42d2853d056e0fea02ac343168a015455f86511df207d435f86c32682) (ReplayFast.packedGroup 6 0x2f0c48d871a89af1f2412784872872376426b88b902091c6e5eb857b073e3012380d2b50c851bfe08683bf0725091645c874704ae1d1412246f78e7e1d0408846df81ca09160888396802f005c12246c7802e43420efc01703bd011e00b8046871b005c1c64405802e101235bc0172215069600b81a48d3f005c4164689802e3d82341c01710e519ee00b8ff48cd3005ca1f416b802e05aa1c4c0170711199e00b96248cc7005c839465d802e1c6a32cc0172a3d195e00b8d3e8ca3005ca5e464f802e543a325c01726fd191e00b8e7c8c67005c9944627802e450a30ec0171c490f6600b83d88c37005c5dd4611802e2bd22f4c0171805162e00b8c648af7005c6384527802e305a28cc0171871136600b865888c3005c6144457802e2f52207c017173d0f8e00b87da87af005c62e43c9802e314a188c0170fb10c3e00b8c7685db044c6a5426f81e6020418892570c2108c617687a08403198c4b641fb829a0fea0ddc5e7137502b64758087011612141a180ad12764d3c17f81ba830b005c63540ef8666178201dc03b0c6602b4469403b81de4cec01d885f11a904d61a5813480e3200c0388800807703bc01d893b267503be05681fb030a03bc1a5816905561d2c10088091eea36d2100c0ad03f606140b3823081df02b40fd818502ce05842ad85e901de1a2c100823190c62352100c7492c6a32d2077c0ad03f606140b0867b01de35e446a4185815a07ec1a18231015a08040c288d10be617a42ad86930fa2315c0aa8d8b0d9e1d240fd88ab1152104420582a92646017471084dd100231bc61e8507109621747678c60846308042f4855b0d26362c1fc96352a69080605681fb069608042078165054646fca9a8cc08403005c05681fb04024ca49bb855319d61abc4f24201815a07ec1a582010ab21fec3fe87f7082252bc6864201815a07ec10086950d2246fc1558a3100ba0592100c0ad03f60d2c1008faf2a6a2792100c2a323d2103c18282db100e22dc1f18694830b02b40fd87490ab6080400f8184840305840b3826f18d9061605681fb0686080400b80ad03f64ca4a9a818508ea47a2100c017237e02b40fd86930aa6156c1a58cc126ee4ca20c2c017267646fc63a948b0112022c2ac94f90d2902c66bc889c8153236c33a409f8dda0ee4192847b1c8258c434f8460806721942c140218bea17dc068892a803b005c57a8bed18ca05440a685e080331a5c7604017806600646d48021002e006401983c90cae007400c833b0c4e008400b80332b4e34b41e48595209257da00ec019067600ccad38df50792283404f4019803215ec2c54019816200cc808857b003202a400b803301621f1c80c8b910c3608045d68045178e0e8400e83d7000a268c61084570ea61ef413689c7046e32ec74e8185184908067548032816300cc6a480b10ca20c3a058c0b10c3a08042bd8c228403192c019861d0af6309c80b92132486149c30e8b91003a0f5c0108bc7000a268c210832f0066038430d84910a32309c80b9213134e30845d6875308ae01141d089c104da2a444c7823b21ae08c426c40b18c3a00cc05891b7178d02c630e8033016246dc61140b181c202c4100861d0c8e00741eb8021000a28ac03e861a8c8f00cc8db8c1c8c3b005c010461b8af6302400b89948b17186c30e457ba36e00ca28cc01d07ae22fc47188dd01c202b42f943b7815a03820bdc7ef02f61fb202bc8b900ad010e0a783ee8067008447280170086270c5fa92690ca200cc46583b717850946128933e89b326ec8a644038b161ada1dec80118fe154459a806e8673162c2be880484ff15ec309401d8162007401041878e960ce2098c73b1df100761008917003a46dc3288d43178600cc9348c00803b061c100861b0152245c09885190c3602a400b862706862fd413f81310a32193c323861b0152005c5fa83bd1b4a197452483430e9222f426a84d91b7a11bc20186271d2a4fbc025900b1002212400e92488cbb186c054801717ea0ef46d28cf10262146432786470c4e3a1c53382590caf3a54613464f8c3602a432781878c3602a400b81868a33186c05480170a32061e2428c271ae6061a28cc61b01521464327c201002e245c8aa8bf48a33080430d80a9002e309409880e11eb6307448b8bf5184e14643d587c718122c4461146479c6e442231acf8500dd189e30d8f510c3b02a400b8c268c372394010460387ae2fb22f9c20118e517862a1853d134116761cf8d7e8b2f0c8416e459586760e4c506924a8a8b1d2c5a8450386863be465887470e8a38ac08893d7072d099e6c082671ae5140639f92f889eb09a42a244f18666179a26dc3b106760e3a23ed13305564eda0a0c1411f050b36561906481c3311407082cc889714bc954884487ab169c8ac41bb868623344fc841081c303845fc81bb1232311a070c0e118890e061dd83430d1903860708381080e0f5462444079116223441c8cef19461b1c0ec84b90e3e0fe618283e3838216d400943d581c20e0444681bb188e2454625886d10d60fd4009890f00ba49ea1c0cc0d07aa2f2c0dd8c4707f230fc3dc83e318920e04620872708fa112c5d8821109b61b042038c1e89b70f545e583f9187e112c5d8821103760f8c624847d188e1ee447d8413087228dc5f1444b87f20f8c624847d187e0e0462087270376)) (q (ReplayFast.packedGroup 6 0x241e76e852691f311bc25a83b90c360e6425c81d303b207142d488f91146170c037829b081a0c1c0b68237070e1c3c44f85b90f820f5c293872f23f21c0428c48f981160d0c8b782ff072e10340b6957c8b53186c9f4857b08de0d0c21e801310ce16a42da8f9707ae096438c87ab072e149c07b8ee3008a1464093864512e211846ad8e7e91ef11bc1d88433126212d41158223063a0abc58b40b582da02d2477c6af0d664bec7cb88a708ea57b243ed51510f923ae0b386e903a61a3c2f1867a91c31704372871e8feb059c374840b11761a3a3f1c7350fc504e62e388af0b9e173434585390fea0a5c0f3813891af569400948d582c6070a469c40f08c228cc29347d5830a0bc42c586111016212c36387c10f3e227c44e819b0646170c3ea806f02e6277a468c7cf064a074c67390e6919f117c54f48cd9cae115a269c4d3222d1f9e2e588a90d3a05341be89d514720fcc3f386728fc71cdc3fb437d8b9641e44c887370fca1f8c3f8837c87db275455583ec91971ac447843ed87da0fac0a7814d0fc20a4c1fd89050dae14ba464c72f0a220ac2460c1d90d8612e438e845f1cb122b604987cf064a3d2c024862906060a1a3c1c7c11eb119263c195c30c9115f634a868f0afa54621c2c34b002633a41c288ac8df32a2437c8a5a917f1f3c4538629113e0c1417f840d0812058445c8e1f0ff51d061f48047141e3eea39fc6f711791af63a08cce8d771cfc27c8774843b1af435d40bd83e208741ec80bc915b05a420848ab815a180a454c05b120d229676d967b15bd09961328a1c912b11bc2048cf129ee12d47b48eee8d771aec0374889a4a6467a43dc293052a011a43cc6f90dea004a43bc8f311e21aec65148738742103a435c8d9120a4b8455485d713a60fb456283ea90bf1a2cab780e090b71d1ca9f46278f36123226bc4570732189c26b861a8ce3236442988550fbe19c40a7814d12dd010e46c87e100861f522cbc8df13de165c2a1866c8b2f27bc4f8919f066a1fc220dc1c90896106c79c94b48837202ca104203a726080a1dac41b155d02f61c580bd0725015e3a3874506760ed452493ab00ad112e24f8bd285671cbc4278d1284431f3c1908221113e0acc113859685670bfc159436790d6244209fc3d1097a064c09f42819b9e0d9a0ebc32f27ed015e39d805683a31d1c12a921683830edc8ae4007978606e47ed83a517fa2e340e0800717ee0bf40a0810d0f9a2ffc36786ed0dc6504446f872f180e2fcc22f884d0f6637f4482400797e6300424f8bc3074a2e3460081b917fa3f6c0e0885b0f66301c319800711b61b4c7638f7d17fe28ac517937b1ab627bc6bd8cc517ea410496b88730d2e267475b85f521820ad44a640079786189c1d281b917fa30047ed8b8d038218cc603885b0f661ac442f8bf510e628bc7268d7d24de1b3c0d488ff000e0b7c0eb81d10e3e16e414091a717f50a06a2489d12611075e35880130b821c7c0eb8cef11e1001e22588d713f6001c68082810f2121ce3198c07198a25d403f8bfe90bf194c2ee8ad290b7171c2e485d117ea0edc3298ad30c651b2e3c782750502001c46b41c18a0e07043658bf68f9b4cfc0a043bd8e920ef217ac3b105e907a63e481e8890b50ac53241c78b9657c20d6c1c7035901c62a28070833f237c0cf43c3890a0f0a381c6eb0f991b360348df68cb7196c38146938cb61b3200dc65b003505b632d816c8ac3196c2b0455d8cb615720b7c65b02dd038634980e08d1f1a3c0704849ab2a03820b4c16901c1057e0af80e08aab155407046b58d6a038235cc6b901c11af635e80e08d031a04070415b82b603820b0c16101c1059e0b380e08a9f153c07046bb8d76038237cc6f901c11ba637480e08dcb1b9407046e38dc60382359c6b301c11ac635880e08d5f1abc07046ad8d5a03822acc55901c11bd637a80e08a97152c070455b8ab603822a9c55301c121068df80e08bc7178c07045dd8bba0382007c027001d20f619788e08bbf1edc456417b91be05ea1dec5df07790bd619d82f4906f1cec65341e9878a07a2418c01f16250f9e1e283e6835b1b540d64037806e15ea416c74f1c9120a60358fc2901b23744a4410581ca0412404c4cb2a651ff6245934e8ff71f3ca19419f8b96067a0ffc7bf03fd1fe61d68de68fef009c4f047e981ca3f22001c00310810bbe3df82ee8fb700a449947d9805624aa3ebd33f29e50d1623b92e685db0d141764381a2920e021e1d209078501de1e380768493176c12447d38e8a502a3e8c34311991f362ed92948f970ec489f43a78e760e9a050c74101411f1e46f8e6e8f870f144f147878bbe58ba1fcc74323790efe1df83f88c6f18dc293415582aa17ca3b0c74116611a7e34f86588eab461c30146ffab6a17ca353d2150af516ae7e585f28433132ca3641b383660862214c8c10c350706353913323f506e67ed839903721d4c5408583270a10a20dcc3991fb62f0c1d28b8d07f22fdc1278109280250640e081b92756117c2418a812b6a22ec5ed90df0f9235bc37f8c890a0e16ac6a080e08ea721a426b46ff8732212c26b8c0087f30434353913307f11a2e34580e08d231a4407043f9849e4eac1ca88b901ca147ca0583f90c851a5634a80e085fb043435391331f0647ec99f824b140a1bfc17e83051172039426988088e73) (q (ReplayFast.packedGroup 6 0x1124651847f2152180c22b85c303a6076c0d984ad095e103c21388a701a621a4293831100920f5c5a4812b26ae44cc2e58283055e45ba1c3c5ef02da0e1c2e08657101605b41c3808909960d9c2f98519032e157c1eb86c7099a16d456d8388899b3e5c19283230c36133403745b58b921eac3e7861b0a4e07dc5638a5d0d5e4ddc9d386031fe6115a2afc5c11016219c07e889d0f820e22265c58b0d6e1cbc25883d6870f17bc0b6858b1016452414687250d6e1cbc1eb83870737065c3e0906508da41ba1c3c7c10cae1e7c0e9871d0cf6077c8c08dbd112603941cd84cb29590a3628c828d0b920e1a146c51902da162c405846127da17cc2af85b5089202dc9d383890d7e0a347bc84fb0a4e1c7c30d83d714c2074c3db86131dc651ec34745b588c2157c301880b0a324fb42f9914908ae16d43609341071236fc14545b588ae11842af8603101614649f685f3229216d4a01838905161f044eb90651062538416b89e9045916d656794628abf05b49bb84350d7e4dbc060428b8d8e0f5c2c5857b000a149c52e851112ba07dc6d787ab0c3608dc1dc8325153e01241454387a7da17bc28c816d101617cc1c38457089202dc9d383890af61f5432b85f30b161abc2c386d313ae031c673889d063a221a1c3c5f30a32104c0b6858b10160e1c301937708720e242bd83cd0faa186c2af840f0182034c1d086970d5e161c72b86d3144e031c4e5956b0ef9157e2e1838103b60f5c38f84cd8a4e1edc56386ae870f0d3428c8413229205b42c5880b07b60cbc2498a1d13820e1c1c484cd081e076c1dd918127aa0c8c009845b02123e3c0e144cd9a06449c204c7cf0c350e1e2f784131946170c362871f0e32076c0ef840f224e186a0b6c80b02da0e2469888fb133a1c2438380fd064616d414fd149097105b665293ed0af605b43d587c107ae1f3c30d829f070e1b8c2f98477063a460420785270d9e202c266890b016e1c1c22b83a1081113362bd816d0f561f041eb87cf0c360a7c1c386e30be6149c23b831d2302103c02286cf1016136c22b83a108121a5c38484b9032e1334230869301a6172c2fb9463144e0d0ca0244cd8e1211dc2ed93412cf2140488286de8813115c3ea840f0b161cbc40988150c2203043018421000a0cbc7e68a5d10d611844ba82b30c8a176c283868522b218fc0b9919c870f17cc3ea852708ee0c748c0840f008a021c045858b0e5e1b3c40585190cb607dc71c89cf25b2297423085b901ee1ab448580c1072a180c1d8800508ad0a7e2c5852707ea4cfc2f98519053e004c77186e4853f3b8c374416d8b16202c0b683d7070e452414f884b109a227c2f9831d1ed50a7e40583872292162c2bd816d07ae1cbc409881500761b3c308829f00260c748c088a7113e103c05b87070e1e21b429384570182347c9ea84b90be6180c30d8399082600143db8a5d155252740fb89750566241428c850b08d21a1437183dd019e17640eb43878b8216d444e429f8b160f5c37986e90dde14a42f985191e96186c0fcc5270f6e3b8a0b6c73b0f3e2da40e981bf125a386c0b682fb0eed05b61278010818f1eac3e088f907ad017e47d857b0c0642a42c5861100be117c23d91490be61704a69871f146a01bc0e284a908ae46647cb800510ce1eac3e7897114ba2aa41eb949d12ea186c2938905227608f41d080451bd21b84063892e80bf180c2c5805f02da1a440b780130abe074c25c871f113613320b7c5c10b5e534ca8d416d91f615ec0b680130b82534c38c8a3500de115c1919199000a12d44338a5d07320ee41eb8fcd0c36149c39781f708c2191428c416d83a612e454284b70e3e070c30d83b11126044c1c384570a4e4c2c28c80050bbe0f5a02fc60300be05bc0e9816d09721c7c2f988931ed505be009816f0b82534a0b6c8fb0af6074c25c84b70e3e1c7419183990762226c03784570a4e3f3400284611456191435d85192786055c03e8ea507ad017e02f81d302b6564a02fc0130b82534c037805f16e2466442096690d150306405834308de4fa41c480c102da1fd46ef840902c207e4037832305360a7c21e8013108216d4157c5af0d1507e6237834302da10246ef87f500da170c0db82af00263da4372854b072e1c64345862b1d0d05b6056846f06864ddc2e1816d0822059c0fc8e870dc6178c317868b121616a62a5801283f3170c1c88397095612b448581f90e3d030640593e90af602b42f987d50712030405683430b5242ec3e78325068a18a22d4d3770b864fa447b84570af6103c30d83a10b5218bc485933f0e3e1c640e286450a4e118402280d32b59242e18e8303114518be9bb85c308de0d0c6788397095a46ac317871e8b534ddc2e180ad0be6162c28c85d10da616a418e956919ce0f5c3d588f98e5e241a2d4c8f708ae103c30d83a126ee170c05685f30b1623e438f81c503a612b425785a9022a369247cd37708de0d0c0fc84ab1b4a2d040df84b18f821e7a0fcc5c319ce228caef87c1110d05b69bb85c3086a11bc1a181b7055e05b40fc838b072e12b408a81bf0e3d06de18e82ff114505b621a82af267e07e438f84ad19e1030640593e9071223dc05685f308de0d0c207858b1bbe10240608323063a0abc7b48895072e12c40db8e8700264cfc69c40c188ae11bc25c81d903a6006c0b680c111f1) (ReplayFast.packedGroup 6 0x12a42e0909f11460e2442585af1476017a0efc04108c2202c56781de84473b8c28c41df80c2074c020846102da202c1c484b103be191433e871924ca170429241df83be162c405838900c2074c25883d70e5e0104230816d1e4a030430185190446004c9f6831d0be612d414583b108ad088e28c81df0b16202c1c4806103a612c41eb872f008211840b68f250182180c04583670be60a2c22b83b11cc21254749883504462c2c1ca41df8b16202c1c4806103a612c41eb872f008211840b68527095e077c38c88a7114619143d58519051a0d9c2d785f31dc6177434541df8b16202c1c4806103a612c41eb872f008211840b685c10e2e0a3493285250cf90186020846102da3c94060858b10161c7c38e847f016e170432283890af645249f685f30faa0184146872f07ae1f044eb9065106253844f482fa80c31c7c2e091490b863c9420784b9063a017a020c16d101617bc020806111f615ec0ef871f016e170c2e08457229212e425b8323063a0e641dd806f0026103c060867b0c06044c7e6815b0385077e020880b00c223ec1c485ef02da07640e981db081e030430184b103be11ec23b91490952129c31485c111461eac3e787190b5e13641cd845706760dcc8e48a3483bf17bc0ef8457016e1254256865683bf076c20781d9038a23ec2bd85ef000a25c414f871903be186c8b2852683bf05040ef429f83b6103c0ec81c50b86149c03791650646443c30d4061808217bc0b6858b0d2e0184358899d0b960c8c22281c503b61c542078379053e12d41cc83b90762186c22b80d311a50a7e0e9886907ae1cbc0ed840f08de180c14f84ab9566115a14fc5cb01a60a7a222c061133a0c8c35885cb0d2e01042c584b9124612f4237914908ae0eec301855f081e0f5c069872f053f124c7eb4129914e3e5c38a829e80c31a5c02085ef02da202c01d83890af601842af87c10f061e7c8a485f303a62a1425c84b706460e641dd83b1070e103c22b81290a321b4c72b8fcd143a180c4f58343111104a60e987c102262a2470d8e0905f61df2030c57b071200ec020816d1016149c03093ed0252111445386290e2a3bfa222c1290be6149c1eb86970bde0c2419283230c36012c1c387b722ae103c222845707623ae425541298be61a5c3d587cf0096455c207812906120c8c1c3844508ae0ec419d8373044612ae89988a4888b172c30d8527008a162c1eb872f0af600ec06983a10736180c237927d1ece287451181c5131e367425b827106a614a2094c7cf0c36149c0259157081e01142f787ab07ae1a5c2c5819701a60e841cd860308de12e40e2871311a604a42e38f6f12e50e6e30d83a101a6149c022857b0076001421089710b69065e22b83b10676248c1b982231d261c4c05940618b160f5c39786970a32065c03087ab0f9e186c1cd884b112207dc52e8d5b088a11ec23785f30c063b8c00286af0d6628d422b4445a30212d420783b111990e6e48891990be63b8c1c3c6af0d6601ba0cbc5c30b821c548a48a850972186c19188930f6e01bc48886b31dc617ca030c3d70a3214442e4858b0e5e1a5c453889d064a0c74425861b0f6e07dc1508a5d14c60cb46ad89bf1d82188426f80f70efa20d403083670be6133477186b280c345241cb404182da202c1c3804115b60e2403081970282186c9f685f30d8e0f5c56d803b0af6104c293804b0f6e455c2078045073610d4222860308ae001426583a112e22aa423486e112090e6e2f7839b032e05040259157081e0f5c30d85270f6e4fb42f986c715b615ec34b84130b1601bc35784ab0a522dd422b845b01a633c493e8237143a3404a4e45298b9601143db861107320ec422b80d324fa357c7b38a1d144e0ccc1988d0112ee515c4ba8125033a24ba255c1410096455c207857b082608143b484ab0a520e641d8845701a6351493e45298b9601bc2e181410096455c2f7852908de128c22d8721118a1652294c61b0a4e012c8ab840f008a17bc25684bb01a60e840e28f6689570c7425584a1106a136c678845a8737065c0a093ed15b614a4256834d073601bc22d85871dd20d0c3be84ab23e60e3a1cdcadb032e01b419182d71c3a229c7cb877d0e2251020a0c14107721f3c1e682af80923e44037406195b60e24405873b073501061c385ef02da202c15785df00c21cec52d847903a6044c020871f125a386c54485c305f64702030c5df070e05b440593ed0a5201840a083b9064a18ae02496470c5114a623b84a10c5101862ef83871016018444e889f0b820c742558ea10025018640585ef070e0abc256834d0c364fb42f986c70b1623641eb85df082614a4030831d06064604673862f081e500c30180d30742149c2bd832f06be1edc00289c109962aa469981a514f50186157838702da202c0098b81018201822efc2af070e104c2f7816d10161eac3e087cf0c36012c2939157081e030402290a90c0601848a484ad065e034c1d09127139236cc2dad165024a0674265c61b065e449c4e38a6d198a162c1eb872f0a4e132c2e585cf0b9a014415994570be61b1c3a044ad88ae0ec405b8d2509b6242c41a40618c06103c2c583d70e5e186c209808b0b82534c38f8719036612b4257806111464a1437b862b0b5e1a442e584cb1d96115a265c0d30742075a157c38702da202c1c483c90872)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ee367864d1c721462259c4b31481179647888f505b61a2c3478cd12cc510662ac868a871f007c1a5846f04aa0e3c1cb83bb02290dd6021858b0a4e0f24230816b22820a2200ec6030b16010c3f782930fda18440bd8541003a106489e8046832b01bc9d6837509b206522efc6af070e4e9c1918827041a12f22dac553100d16ce0388c8a8b5f05842cd8e1302d1166e2ad87491001157e40c82130eb914be3a38e74892f166c14984968a530a8caa284750d024bf226ac55908e912b632684ac87b3193499f913307b226ca266c5590d9a3b4c20b44cba5aa1d0c2a288010ab2156c2a9847500264ddc09a44958e8621c424a44c990020ffc2a9806e895b4cfc93b44a38d3623821cdc1db0ca2128c1cd40cb8c2214bc02380cb07f509a61348566873726741cd88290b0a01ba0eac84303aa10dc25b44a782b61a3a251c31f05b658e224ac5591001113e2a5868a888b1cec6b34417870e2104200c55907df1b9434543ed886a10dc97b43d98c9a17921cdc99d0e450df61a683a308510d9e0568bee8087010c0c242238c8a088a193c6d3021909962f38a18829b1a740a682650be90c0e2e385cb0d150bfe34b920b0d610b4eaa582d284a318fc1cb864104a244ca169d661072107ee28785268087202c020804311e2127c31941ad80fa14620b6c08902261bbc6cf864310121c720a8c73b0f82054404392cb064e227a0a8c86925964b8c00985c113da228209bc869234a52b206bc01310d243f2059c7650bd1010e020880b0d2e010c2e080d70d821ac44ce84610b96054443380b311460f2435b85270642186c09b84aa82a3035c35886c108c2172c4ce858b093e17cc46c80430b82163c34b80410bd2202c1eb86c70e5e05b436c85272412180c23181ad0826113c1698457114e0cbc7f987ab132229744ea878b2a020fac285815110f506b602180d707ae162c397849f0be61ac402085e90d2e267436084610d8e05b490486030db2172c46c81ad0f4a0f220d6c52708c2163c30884eb0f5e3d0c2fa8947040a287419783371a02115c3c5878d16c2142c1ee861a82db1cbc15a8611021a054e9048602821b172c46c8463120a2aa44f7819f0b2d035e24f81ac8167022c433873b0f82517c45082d1064d028636981328087010440580430e0e028436093410c6619e41fa40a180861c1c38286cf0d2e01042f4858b0c22202c23080d70dc61bb499f86ef11be172c2f993fd035a267436282b5062e228c453884b10d20bfc18183d70e5e0d9c1968397071e043405083c9101e054a050c7cf01420f64059816c835b010431940d7893e162c02085e900861b3c0d688df08c214642e486970c2217cc32d819b03f6267406b82b507921adc40783672412180c2318337066a165c5158aa9120a21544298047224a149a0d6c3b70d6206b42f94153a412180c231859725bd010e02181530be5031e713886e80bf01b403486928087031c02f804301ae07ee2bd8041122e17a20d6c9170af5035e3a784610a32172434b80410bd2162c30888e5093e1ac44ce8a830be6237c15a86030da6118c5598457082a0cbc3f38367033e1f9451e89d907d5010e063846100be14642e48697008217a42c5861107120f2435b849f0d62267440788110be6237c36983672412180c2318597065e0cdc19a8aa9120a1f8442a88530ce228e451e8a2113b2035c1f7804303f5035e2e48419082e12343ec85a112ca17ec0d680d686cf237c4c88a390cde19b40a387df25c2117c2318fb30c05017e06384610d2e01042f4858b0c22202c02f83890792127c358880f102217cc46f9209156623cc30184570826118c197837d07d90a7e23086b10b9626741e486970a4e05ac200828b01ca0d9c7c1829f081e004c43485f5062e288c451889f1af616e43d587c920ce186a1b3c8b7226623cc12a82d727390a7e089852708c21a5c7c1830d0c86103c38885070bea288c6bd828d0c360c846d5428d8f7a440a145c01f0e8a147c89984dc80bf031c405805f05160a343e089d715123822146c0130226267424f8887051a228c388830d0c821354292428d85a61e92145c49f0be60104358858b11be021c03083d70d8e1cbc24f808700c20f5c16f85f30d8a267435886970bd22a0c3018463056a11842e588e50e9e184429381df120a1b5c36c83e914ea207c2b58575128e17d419b8335144624bc264804683bf11845558aa9144226447f985f7065a115c062816d9f82578a050c76101420f6202fc04100bd04a648b85f280c31cec03040c780821b0402f40618f82296a02fc1530c650106405816d0082118402f86c126820e242bd832300c246040ef8129018e4fb43ea85f282531b0c35f8a350d823874322863d01820c348ce84b12245031e0ef804108c2017c9a083230d820e2436186ad0b16202c28c85d127da17cc36980c702520b5c146872515dd077e020846100be4d0419185270d5a05b42c5880b06ce17042af8f970be646641eb87ab0b66088c060c6bf0d861b0470e8ecc80c30104230805f0d820e2429386c30d7e28d422b858b0af6204c9a08323056a1ab446f86111016117c23d846f229217cc301855f1f2e1f540028421065e0f5c3d587cf14ba0fb4397886b0c361e2c89d945713221b642ec892e80bf0104230816d10163c9420780c100c2077c23b91490946) (ReplayFast.packedGroup 6 0xbfc2fa82b509ca1fda033c80b19de1d743ad817300cd1b7e6128c211846307460487ad1dc51b263588679080a2acc3408f31012e17fc854891917ea2fec5fe8bc317b6001c5fb87ad065e230c2e492368d8b034414c4681880a1a04904809704e624645fa8bff17f6001c2e5872927b22a2c1d58bf28d031ac433c9209156642a404b818f1fb624645d48bf517fe2fec5e18bdb17ee0cbc2e48f2e831f093c3e486b111e2063c445889925960c6e3d38745063501fe478807f0d61192e3748ab486b70284293407f9566208c904873d06b623c403f8e350c96267227ec82310ba1d0c401807f80fe13f450f46798bc61b8c2f246719c6a2c3a325c2d72686201cb06855c8c7f1ac403f463790661f0439d8a4b13ad063e35888f511e233bc0c788e10e3e1ba46cb463182ce1ba434745ffa41210122fdc097184d17162f186e30c7516be2ba85771d81155620780d3073a47aa242cdbb1ab627c4b288cfc88ff1fdc35490a2889b172c01644438dd2004a130c8dd142106e62e5905c83131b8c35885e30d1502f627085430a12257a04bc09715ce025c9bd8404812f06248a881b90886025cb398453031e1b048d383c1154e23c42c180bd0aa9092624f81848373062424f81890d82025c1e18e3e8313101436091a7080a4824854863703723cc4124858b0be60f5c3638acf0d82025c22b92090c060cbc23f85c707921ebc6778189169a113428c4249959e09240dc8097080a001c31b8e451e62121467742498c6e06e47228f31012e101490490a912322f6437f8c6917e2043c1308415159e315c360880b19de062499b8c3d1d921914062860b06be137c89589c68373025c2029209215218dc0dc85e908ae0f2402186030d6e38b4197861b159e1f2412485f32412180c2318cef03122b4c32285190da61744970893d090f212c283848683732b3c04b84050c6e33bc2d781b917f62ffc3dc8729090b025c5e1920917b60cbc85486c122a212140da8ec9266e2fda2d7c4051016025c904863712322f6462b8c6917e21ca4716807b177d0626360818922a1155641f8dcb0aa913c619884f08b0b238c0a7950c8b032fac9cd8c628a07051c6e844819df21d1c24042bd9c8a0af2241c63b0c7a147c42d936289033be428187450902120c08893e30c8515862a980e1040716bc0b38862806323c4018882f032637aa05ec0f3003e22ec45b8e351e1e194c2ff80bd0ef23f1c32582028aab184c27c876b1ae9145e5e88bc517922f3c2e886d32761122e5d7948d266d121636088f51dda2b3a0c4c1930312184c89c80e0873f0e7c00343c18bb60f02228c8e3142111362ed864515a500c67a38030836b17740c98189089a184a04bc09704e6454419d8fc10d921144a1085830b12161424281b5240e1c7c37886f309161ff48b795752626045470086128a1b471c637448f8a1a1b447bd436b86d648d2226c0e120c21a3a145c28b0a3e15842d6867c87df16042e243a98aaa0fba17bc33b04360bda1c8c2e106760e449e8811300262d241fe80810c0e18c44c6438b980e0ea45df42739566101204bc6c11d7e09cc329809707fa3f02170c5db01e60b84123838a8883153c04042f7848e2d241c98283037a0bdc247436d8d8e51241eb4327922a230c5eb83a517410c860ed865300e90c0e23781db2302194c8d48075064621fcb0841eb8bba03cc2f9936503d611bc1818bbf062f084466443039176091c70c429f9a4617ca0f5c8df0e5217cc1a681ea84c317cc9b285dd080a18cc90481eb821e4cda0d5c1ab03d5090e12a838a809b127c634402f973601341d2802e844318442bc804707ba27dc89d87930f6e145a0cbc4610b96237c3ee80430c22260c4c892e114da28e423487ef02f61a741b6410d8c5a149a00ec7dd00861a5c35886c108c2172c00e83d7032e0f2408687c90c36149c0b58e33051104363ee81970d6e0434301801d07ae1ac436084610b96267441d86c50d2e010c30882430e0e1704110816b0ac2186c14f83210a32227c369884b0f8a28742fa42438fba065c35b810d0c0600741eb899d10760ad436084610d8a1ac434b88a7113a0c8c42588670bd215841218317267e0a7a121c611064e1462110c99d10761b0436286b10d2e1c1c2e083750ac20a7c28c4197803a0f5c4ce883b0d8a1cec3e08d08821b533c4ce401d8efe04842f4884d0e5e1ac436084610b96267415a869711b21f740218611032e26444ea8a6b0fda35c42a192090c06118c08682950db200720efc7af1cf1065e4ce883b08822674301832f1562115a090c8d907ae21343ee80430e5e1844090840f0a4e098434b86b10d821b144ce8adb08c20c8c41d85cb0c5a0f2490482210c06186c0ef87b704862b1c535851913220cbc0cb426184c20c0c19685fb19de20e422681d90c7e115c49180b707620c74a698fcf267e065231fc32f02a517ee80693e908ae0cbc3014303994a149c1e487af11b221343ee80430e5e11fc66c846102d647749528fab0a32293c3718cdf19860c0a23fc52707921ebc46c884d0fba010c39782a123b6146426f816b0bb648fa090c5270e5e236423f8ca30126186c66c846103b621343db812111f617ec44c85c11b1104860ed81208bf71c7c2fd872288ff336423081db10721b148d5847f201a4fa432686cf08ae149c30194cb0a31)) (q (ReplayFast.packedGroup 6 0xd1475885eb023222e445d86391fc9067e07f8428831f1b4c9568d93120906260ce875122d9006e0038ca5003504e619786d31ab6370c4e989ef1fe659543769059033e1cdc3ca84230fe215043f586fd07e5006e0b6801b18dd03ee77d83a504022e8a013cefb074a0efc5d1401b98a2063c00d800715e2309c63188d90e5203ec187955318b607345e9820f294206245468a931166172c2e68dbb1b8629a48e78cc50d621b8c74c91210eda14343fb802721ea04e2107c3a506fa2e74100c1db1a3e1f320e6c007039a4fec2b783b10b9603141028689130626d465d8d69040103ee6318c2715e2239407d8bd3041e06242e385cb0dc63e0c5ce8669182a034c4618a8d1b76356c6e18e992242420c0ef8382841f0e941be83bf173908063ae82ff101640320efc1830d51073600386b11905063e0c78c6e8313309c5e9818918c5063e0b68c51031e03ec00d800707323cfc613949b17a6318c2c08729149e28743348c1509d60d620c7cc5101f6006c613949b17a606240b68c62831323643948669182a230c275817b890a2a320b6c08d000d05464058759192a23ea097c5cb1f1503ee00380b585b215ba00dc007194a006a018c0450ff204940e580fb06f5006e00386c100363b2401880b50c8a176c305834107de1c6439186eb03b637542d340b58c8a3b242ed86c1000e40342b780ed080649c2018c0070e06452432285db061a004c12b942909b61b0430580311d91006e05a801b186e2f4c2e880070d82394c5f5832f1c2242a46318c510e52263c545866911860df41d28b9d11e2194c1cd40b5800e1b04641401b800e1b047298e110bba21dc652915105b63ccc651885f2239001e003801b0309025ea8b87ee8057356c01590c112fd006e00d8007893e001a00dcc01000e02d400d844b073e025c3a783b711ca2a0c3d2858315ce1144209884b22e20cbc2fd85cb15e2316c631872f0926260c4c881d7143a270453689d501aa034c1ae8585173a05eca1582c3186e16bc45440b5876a001a04bc0070492001c00d844b073e127c1da830f1186001c00d844b15ce0f0c8b8832f076a3cc424f90a9076e025c5468e7313e102ce4d38e8f17bd006e4c080071566297c62883b50b06212c04b8c271f7a006c8b890a92842202c1db8af118c6316c09b8c14803750841db843f067a23d44ce82cf256e3d8c9df8489003602d204ec201020100ae2e58d5b005501fe28987890bce0a4c4288a091cd900a63948811005100ae4f785f7013a467a014c20f0eb9009e74c86f0803b00ac013802924ba2b22003c097080a001c2f485f308c20074411807f15660f2422b84fd07ae1c9c2ff860304c20cbc20a80b3025e172c8ea88b50c36272c17e9185081d04be35881890dc6178c47d808f1b2a1a3a059cab308ae180c1eb87270a3217247f98a2b06b618fa00ec0070be6162c46c8405003a010c04b84610bd218442ff860301660f5c363812f0a4e04dc8d383c8826f172c39787af03be13ac316875b066e1a740c68a4e825f162c1eb872f0d8e236400e80431566115c1978415025e062437185e30a723e0c3f6840f1faa29aa097c32f07ae1cbc23188d90a32198c2e489d514d64b84a8087ed0d9e051c29c86908167001c2ff86030be610142c5801d012e118405985cb031e0d343388151025e0f24419910d13ae04dc47d82d702da0734229412f8a4e17a420a832f025e13ac30d83bf0aa9054600385e9082a0cbc04b84610b9617cc23188d9080a007428c86d304e60f24419910d13ae23ec16b84df02a2212c0cb89050e6e1cd45558aa91442274c4f785f907d6067c14887f684e70cbc2f985e908c62364394812f28624b84243861a831f001c25584048167001c30185f3080a162c00e8679016505562f185e48167001c20285f30b1600748d383c90d6e2acc22b809708c214640c785c90166186a097c7290165001e1398007080a01fc62b815515662f6437f8097185a301c57e88230fba23944618a8d1ab6370c2ff8bf1021e10548388ae32b1e16745df807b05fa318461e812f0b5e2212097c7271b8636ec3ae875b108e252c09783330d2e4072003c40504e60e2c03f8ab30bc24824130891915a22fec5fe8bdb1786001c3d6872729420cbc54690571b76356c6e191cf1fe6084c10890710b921db41fd8ba917ee585417e96328bc3101427e82728717025c48c8bf480ff208c03f4273812e17846168405071620cc46585cb241231a413986ff021e18dc63084d10def2a3446187b3183518de20286370717025c2f08c2d080a31a462b838b18c217fc8548ab317e21eb43948afd0dfe043c5ec94a1151a36ec6e189f1239e1bce74c912120e21db41fd438b8bc2315c603840500f616ac1c58bbf11862a346e185ff17e22b8c5598bd882e7202c677875b02e61f62364c21111be172c39488c31e5e2a3419883331b76356c890875f0dda1f622f0c919080a178490488331196025c5fa85cb0c6e2ff45ff872f15664f64545800711861ecc5f946819186548454686971b8645dc47d45e1880a025c3408f310d9217fc48c8bf517fe2fec5fe85cb0f5a2acc00393d91a450a5e42687ad0b96236c4618a8d152636ec6ad8a6913e2473c66291210dda1bcc19989a50bc226ac14b8cda8de71bb40dc86f1a2420fea376c5cb0d3a535a370c697133a) (ReplayFast.packedGroup 6 0x304c8ab84eb075647c48438681151a202c6dd9550803b1eec003800103b6236c017801d07320df49ea8c9b15922f1c5e085cb00962f148ab84eb17921b4c0a680731d4e39e2039c4eb0b96001c39481db022e0cb419a83371b7a004c2e0871f0b5a01cc5278a571ad202f42fc80c7256101ce394800700523a643af817300c6500c25f926c803b1ca43dd800703b610ac5468dbb1b86007410886c90ebe1d745ef83bb065e326c0a8401d88562a346ad8dbb152a1ca43dd8007005e2f1c5e085cb1d323cbc19b804b178a455c275904b179217d405e869d00c5000646d802f033e00045d98bb7174a2eb45c387290b96034c51f8756800300bc0cf92090002313c6128bd117d22e6c3dd8211065e230c68e8e68800300bc0cf800117222e240878b9680034824017819f000e124400e8ae5179a30845f281dd065e034c2e58e4711861a7434c8a8d152a356c6e18f231b6617e482c83610ea21f6c4c39153000203e40e59164803b1eec017819f08562a345498dbb1ab6370c6bd8029003a01cc5e38bc50b963a6427580450b261b142fc40738f7610ac5468dbb00522a4c6ce8dc30e52001c24882110d9204ac3af8c091cee13a4039412b8f7610ac5468dbb00522a4c6ce8dc30e52001c24888e50d9208443af8c090eba0bbc78e84e909c60b8c189892909e226ea08cc11903090416082858a82434d847988c80821f1eec364410587ae1b1c3978196810b1cbc3da8d07118617642eb8a93151633146aa913b0f16515c1598661125e1bf45934073893601144de914c805f001c65280b5005e048424f816d18c23cc42f98c5718361eb410e8ab300e630f42e880b50242318428885f318d20414854825b021e2f642689337169a02144648a5d074a213c36a86ca810b02d408290a90ba20484630810f127a01562888c1a805f021400380b5064a01cc1dc8155020a05b485481211e624f2c10e812f0dbe00bc6268c3317ce3044369812b0a2e06cc1978055078504ae1128006805f0554042816d016a04840398007043a1b7c09793cb1e62041485483b911fa04ac9ba8055109a39ac112802e82570554042816d016a04840398007043a1b7c09793cb1e62041485483b903922b746188c3517c2302c09b880b02562f24112c44916a904ae24982970256293c84e41c982aa02140b680b5024201cc003821d0dbe4f2c798810521520ee43698ac717ba2acc0d9c6df025e3cc41928517065e0f0c46792e08243001c1dc83250f92001c0908ca310723ba44784121948a001a082c007077210e42378d98810b02d4003832504b60ee409083d70c8e471404281050ea6007c23c93570969048600380b505921dfc0904155816a046666c800681fb0f24230816b2b1101ce05a81c901fa01cc00387cf14fa20cc7a58655060903f6112800681673cc430883c908ae149c230816b0082162c20783d70d8e1ebc7d5831911b2034c94b8a4f14ae173c2e6850f1a02337c6b489a50fde1fb484181e70ad213d2039c007016a01cc66c80b280e7001c0ed807307a2193464d91ab280502ce05a800706f607240b680b31e6203f45ec8c57183630b43738ba318c24f2c1cd802d074a034ca5086b10b9e2a346dd8dc300ce4cc447d40fd85f217ca059c11901661ac40aa40b38232001c1dc837b016a05b409093cb1e62012419280fd178e3d5c6108c2518460b5c5ef94a1065e2a3454980b31b76370c66285c712ea269428382370c760a0c6ab82050ebe054467d40fd800e0c941dc838b02420f0c196834505b2004c21385c101fa0de40d9871e85b3001c1dc832d07e6172c46d812127963cc4024832504b6212c20383ef05b21d541978337066a2f345648bc5179e13ac09b880f1022101452e8dbb1ab6247c34e85f4880b172c4ba89a50a1608dc2d2828307f6081434e8f4287e7001c21c889487df172c00383b902424f2c79888c3151a2a4c5458dbb198a014c1f78c4d189e2f344d28493046e33c45f243ef8242230c5498cc5151a36ec2e58007064a00bc1f7829791862a346ad81b91516172c46d8007239e124c370829727d22f9a017cbd1005e304a1e1c5cb11b64f2c79889f1131e27f452e8a8d149e2874461805305b20f0c6268b97179a517460743c384b60f0c1f7cbc5179e33f44d28205046e508a1e1c1b922421bb41d28423171e18644a242d985b22f42182c007064a101c314916b060a170c65195ed2805048600381210b150e6e5ec8c1b185a1b9c5d1844d18c10e2e0e98479097508760038877107633bc10e8dec86f702d400381b1864a1f240d8435b88ea12e2017c4eb005d06c61dc83bf03610be695d80068177058497e40b5830a00e6003801b194a02d200dc007194a006c003844b11fa0be41be837b07163cc405d90a9257645c4197835b053a27c401c435b8036112c1c5800706f602ec8b8832f05f242a4798837d149a45443608413194616241ad8039951a00e21c5c0071056006a1bdc0070ae2006a17cc007003611ec7a982f92576490433b8eb12302477a1adcdc313e20d7c2e3912c86b31cdc41e4341874a463a17fd14905a50bf639e85290ab21b3216dd1490d190b661d28b9a85af2e441d28bc6859f03143e1427384163bf2124c5e310f20922130c55b0d29092620c868f02ce004a107c08f0d150736385875a8233001c1dc933f08ee))) (q (q (ReplayFast.packedGroup 6 0xee000803a804b00040038027004a0edc2258df30b963cc40aa8c550d360bc40c38991154223b4210817a830f112c197817b815a2f920aac027004a112c1db85cb279637cc0c3869b1c8e0bc4798815504be50ac0bd4155876e112c6f981870d36246c2e593cb1c8e0bc47988197033e18b45f981db02aa0e641be83251c8105561db8df30896061c2e593cb0d36391c0cb891b05e23cc40cf862d17e6076c62c8154833f001c2e58c11186613ac7e991dd06a254820cbcb8f172620b45cc418780024f2c79883b70b963064af58c5f18ce00b40488ba114562974546942b2aee0acca508c3b2c0e1b541d186cb1af905ee0038b9b02f62e2a012c001004a04ae0b68c54823b05846bc8202804b000401c802727960474012807b0e4e18cc48a8c1b0dce04ac54680fb294104ae6dd8d5b0122568c72a8cfd0b9a2064473820b0fee17f2012c001279631d460c95eb0c660094461832707320df40ed93d50f9900960008c5f0e4e2be45468a931b76370c0488d7b2c7639542e585cf0b9a084410582130dc616944a1812b1742009498085b90a6d04ae00085cb15f2034c66983830aee077a08ed3cb023a01ec3938915187a0a7460d86e70a224b3c016809113fa28ac52e8a8d0a6654dc1f28ddb118606a413186ca823b000463a952f183257ac62f8c3b0e4e02445158a5d1c9a23fca244091800e121203dc91518c1019e19283b90716508c431824b0122228a026c38b10c5009e0008007009a15ec22b8461004e0edc6f993870d36172c021860302d6108408e88ec804f009c0338001077e012c8ab863280cf013423084570792009c033816b0002001c293885d0fba14642e485f30af6184486f861b04221ef40a8812b018a17e41808a1d1446289c4058819102e25e44f58cbb139601ec9378cfd25661a6c36988b10e5a19bc3368363218e0caa0a8c0010c6504ae86f804b10ba17240ed83bb27aa04ec07b8109002603f42fa8a1d144625e465d92ad2116202c03d40fd8d2e128a033c007009a118428c85c908ae0f2402186b70256149c0a8861b0f7a019c07e417b8842124c1ef412b809a146422b80270256186c0a8c001021e18ca095c001000e149c35b858b008611842e483c90af60dd43de828902564b2434b869b01fa32ec30183551546005c0ed88e1070104ae24989c116190136019804c824315c45fd404d800204ac01c8151009a009c0bd819703ba230c5468187000a067c0908be4833f00e40a8802702f601340cb81dd11862a340c380051b8636ec0cb804b0242455c5ee928b13fe55fa0c3c001000e370c6ad8dbb18aa3064af591cf030d065e42e87c907f214bc1ec418780022ef470a90ab20be33f484a92b323c215dc16287f682f705ec0b6803902f6054402690df03ba230c5468dbb122a30f43738bbf2a42239c82f417b800200e40a8804d187654bc0008c5515f21f7486f86a7177a38544618a8d1b76356c6e18c19259233f484580d5213616bc162888482e71b8c2f18f8280f712542cd852301ca3abc4208cb0809b009c01c815100f601341df8072809b000463a8c67077e01320a9c6e30bc618f2026c0070002315457c864d0d4e2ef402686c917de1b8c2f1848282a3054c1cf407b82a201ec0b6c91518ad01ee0a8803902aa245403d415585e207744618a8d1b762c547fe955080e724540394151800200e4489952f0002054438d8153821e0df20a8c001000e3154af58c190f7205ec1d540278066009a09cc0072315009e013840f08c2115c09c839d074217a4087861a827300042938457079218cc087861b0422436c1fb88b315b102365ef8f5717e9009e000808d0072009c095cc2d007724546154027804e437c0cf81dd11862a34090800100762f940028c54807736ec01d800525162e9c5c58bdd20a2436a090c85d0e86437ca5b83ff226608d412a8186807700045d08c1907ee2ef2013c001004e048401d4027804e03e2090c915000e000457c8c67174257ac60c83a501a61ee41d5804d151a2fbc6ad85f9038e171c3718480823310dc1ad408d8002023431940f980f601ca046c08d08ae03e4087c32507720e2c3a940f988c214642e4840f01a60f2430d83a12592149a05ec16711d647a41c340b5922a2f62046c00100922c7490789150d0d01ce0008c7518ae2efc18b8c688077245462a403997b2006e000891517ad001e01d8001800e329400d81851566000200dc001156600e2000c0010232001c0008cd90035000605a8007011a0002017c20d0971000600083c90d6e0874230802f08ad019e1a88fd2805f162c2e5802f0c36054c1088493149e412c293400180020872026c72911862a346dd8dc3239e1bcc7f94001805e001c000806706fa01cc0268bbf176e2eb4904857111be172ca46812080e7000424f8c56809b0004017806706fa02f4039804c817b001c9f68c2c80e71eec364806788962f62014c4750026074c25b401d84221ca46dd8dc300521d7c745836109d2107c539860c8003236c01780070002076c00e8bb3176e10a45d28bad0e520eec64d804b03ba2eac8ab83ab23e2122c546833327d236ec033401d800e000446d802f003a2b945e68c4f18420df41dd85cb0096303c8ab8ed718622a3409c8be506860fca00ed2090f76001c00088db005e00746128bd117d20df4108832f0096) (ReplayFast.packedGroup 6 0x2d2013c001003a4d8400b8bd718be385463a86510c66009c0538059098e000432285db17de2ef462f8dbb196e202c18688630a8a1f5c18885be80b3000462f84c7000230ec62f80a712322ef457c85ef1b76370c65b90e30aea24a445994a115262a2c662897900b223fcabb40a780021f745de84c700022be46dd8dc3196e438c82c8e8b0aea107c44240278002001c63a89190c66194470a801d18be2f5c9b0801729ba009c5f780a70c8a02ec52e8aa9050a0aec2838aeb046e19f499f8315063a18bc46083d48177000401380a717de319c5de8c5f15f24d842f78dbb1b8632dc407892915d62e8405d8a931daa306205dc00118ce317c65b880f21c62be46ce8cc5050a130411a8454814f00046338c7529ba2ef462f93611876131c0008af90bde36ec6e18cb7101e24a49a380598e4e07dc2798454804f00046338c7518be2ef457c84c7065e1c9c6dd8dc31fe632dc8718a971d160d84262880f083e029c24681ef0bcd0076000801d18aa245448d812118ad007600080cf1d06194486f8001019e3a0c328885d0e86005c0ee801d122a2f645df8c1b004e2fc41ff934100b230f49b2870300021914108891515fa18cc248865108562a345498dbb1b86367495980bb0e5a4784209842d040603645d140bb88562a346e18dbb042212743af88e904f501660008e830ca221743a1891517e20ffc9a0821115fa18cc248842b151a2a4c6dd8dc31b3a4acc02c88b10e5a47841b0842d11d2031406c905f1746137c66340598002001c2158a8d13de370c6dd891517e20844328885d0c661d0c24e875f1d5a202c47388e910320924400835d06ca174429c8331066619cc0bb800e804f00140f9401d8002033c741801717ae385400086a7177a1d0c328863318ea217460c804b004e176c3818645003a2fbc1ff93410176016476a8ba1064205f202cca8d152636ec6e189ef1b3a4acc02c875d20be22c426f82b706c101660008bef09222be411a805912510076000864509222be42158a8d152636ec6e18d9d2566416400e872d01b22e840ed8eea81b30114a6c81bb2299009e0008c19092221743a185ef187610ac5468a93151636ec6e18d9d12f24acc07c8bef07fe4d040c088b123c20d8420980c501b2009c6bc816103310366000817f115e49bc3968af90da64ab486c878112c2276c06c84311e3a0c2c001418188562a2c4bc8a931b3a2a346dd849d0ebe007440582bf004e09c42958f7c81f3000460c8c3b08562a2c4bc8a931b3a2a346e18491065e41641b080c5003a22bc0c1926f05de3c742f682e3093100762158a8d1b7612743af85750039033e06780f9006615c40f640f98002033c0198c6c819f000432880cf122a03e45ec417da6ee080a067c0010c6619444898c67021e000463a8bd70c66194400b8bbd1c2a1a9c24e8001177a203c4088c190096230c00ec00115f212442f78a8d15262a2c54a8dc31b3a36cc0c0801d02fa033a141c00118ce2a2c249836684bf4cfc33e42499016009c17840bb804e09244128d7908e20aa405d423580022be424884f113762bac5d080451e3a0afc8a642258e323c9438e851f0b86076427f919d0c29033e00086ad0366033c5d08ec3008a363210ec7c910160bc442e924e826b04d4009420383b6569425641e3ac3a4cfa052c0f3296d016600380590aea15dc2b5875f24ba22bc396872b24b619cc4be80a50bcd06060008af90302080a0bec00700022a546d98a8d13de370c067836506c205e40be88b30cde1fe43699196819f000406280cf0307078c5d0401d8002001c6e18dbb0bde221424d848d0e5226f48a68c19256601142788929003a263a0c0c18103060d92101c4b30d55077e37484a68393076408c41b38776076c32993d511c2050c009419f863a004a0cbc8490385024600386b702f6263a00bc017184e005c0488c5082730fc44404091802e02441db85cb01661a6c000800708961a7c05694b50b021fcc1ef40bf80021942059c00118d9024600080170ca1009e42e84ca804b076c8ab93d50f9a012a00bc001004a0f2401383d70e4e118422b852702d61ebc00b80bf0be602441cc81390b8e17242e585190dc63e0c20783a1073a186c2f480b3064a0e2c8848863032e209c412841722924faa0cbc6e31146166c08887008273001c9e640bf800215ec1db8df30b961a6c021862c812300041eb87af0e4e15ec30885f30122173c2e68139032e082c2f3819f042602fc351848c833f10bc3529088832f414c67e4139800218442bd85f30122172c2e485190dc6171c069840f071a40ca048c0070f5e1c9c0488f93011a263c8ed813913fa29743518a4f103203347fb8cfd0416016a00bc7af0e4e11840cb801702f617ca0cbc8b3069e0d446b2401780021ebc39384611166024452e8ff713fa0cbc301857b002e4b247e98d650c36202c0218205122e17a42378a9f00cd005e000800706660cc445987af0e4e11842bd8611018a0354069835706aa103c7a191cb0d462a8402d8819002e4b0c823851882f70cbc4554155800e247205fc5cf0eda1f641fd85fd1ac2568a046c42f0d4a03546af4025804e00945e38c21134e308c3d6803b185a37cc05f800118560bc461088c3093a2a3448d8bad000a023205fcbc7073e0df405f82d680b7016c1fd8a1b0b4a16ec271850b0a59)) (q (ReplayFast.packedGroup 6 0xd14b304007800e02120a6c007031d025e00380968057001c015407f800e01fa09bc007026d031e00380c680bf001c0a640018002017a1c4c0070e810e0e000869286f7000438d437980021ce203cc00700f10636003818c86d300045094367800e397a1b2c0070ae50d8e0009606850b00041424037800200da01ec0010079069600381a486bb000434f435b80021a0a158c00705610d5e00392d6838f00040e34355800e3e4a1a9c0012bd50d46000952e869f001cb2a433380024faa196c00112250cae0008ddc864f001c6b84319800258ea18bc00107110c2e00390be8543001c1504305800e21ba180c0010cb10be60038e6c85cb0004a6e42df800e193a16cc0012aed0b5e00094b48593001c9da4171800205c2162c00723e10afe003919e856f001c8ed42a3800e41e214fc00713050a5e00389908507001c45a427b800e263a139c00713e1097e003893c8493000457c423f800e19ba11ac0070cd9083e00386748407000463341f3800e24120f7c0010af507ae0008bd6837700045d04199800230aa0c3c00118bd060e0008c748303000460c4177800230ea095c00108b503d600383ea81b3000462a409f800e1fba039c0070fd9019e00388ec80a300045de401180022fba007c5db0022047423a86f5001d007640c84648017002c62880010016315400e891b17f5007600580671be600747988187189a014483b8007076e4cdc618405180a2019e000800b025501662ee811d0022135407040238d5a191403986e30e3a1c6479281d90b82375429283690c290046008811d26ee4bf420582a3069601bc2ad86b901c1004635a88250ac1003e2ac86948017002c00e844b001e131c011800b0022112c0028053815a2faa011c0b300230074005844b001e0044011844b015a131c002891b17b5008e0058017003a112c00783c1000237cc39383b71876174414194a08023002c00b801d08960044028800f098e001c0118df305e2003c39387ad076e36ec505800500a633ec9ad805913e2174461a8c0b17c2036402a8b9280b3001c10582131be60bc41db833306a623b42b986a107f6169415e80ad17b9008e6f982f1001e131c6dd8005196e02b45d3401180160074225800f0e4e0044a5080011be60edc14185d1013e30ea008c00100160074225800f1c2a131c0008bbd1be6319c248800f0e4e1eb46dd8dc3196e448440794a10002319c57c83b715160a0c459835d1252107c4ac8626801f003c54693cb1185003e0008c5f000a02b45f3400b8002194400086330016003c00e8017064a008c0bb818117b200442ee86ad183603e461e94a1151a2a4c0028cc517e25124318811d109603d2008c18117b205dc011800f0016005c2638afd0e4e1eb46dd8dc3000a2fc402a8ba3002230f49b286450242306ca2e8ead15262a2c6bd80590abe019a02ccba300b24afa033c0070e4e123403391d913e20ccc278805b09c6142c29f895a80230044a5040679166019a008c007151625e45498cc50e4e1eb412d85d123b20f940084181922a002a0bfc3b922923e8c25a417d914610f42e182a926ee34aa0bbc00b003a01ea07ac68f01c24ba4372855301e904863228d790d86076421b81e30e39019e139879a80b3081403340238016007400b891517b2318463487ad03d6008c02c801700460074005891518c231a45ec82f11e62003c0908a8d183651741e78ba282432bf40028bf100aa2e8c60d80d9800e1eb46dd8cfb041629a43e3912114163ab4a2e80d915260ccc1a98d7b00b61a8447640d99b8649fc7c08626817719141a1834504bd008e00e800b122a31843d6800f053e34042638017187a31843d68bd905e236ec0028cfb17e2081460d85111bb608dc011805581260c849bb4023864a0ee4a1140118a0a0154172400b8002003c00e801717ae317c63a86510c66008c0088c190016331454980ba8017000400b801d002203e462f87270f5a002c06c827481f3176c02cc6ad0dc6083c039400b8002005c0088c19003a317c5eb805900162aac54780ba80b3000454680ba8017000460c801d18be1eb43938ff70fba2f5c07c87ad04b60aec11b8059001503e60008dbb002e004400e8c5f0f5a212c06c8ddb046e009e00b832507720f3c0679423011e08145438f2919f5002e2bc802712d6002c11f40d98a0e033e322867d1d3e4cfa013c001000e370c6dd87270f5a2be41f4857914ea13c44f8935f0f36082c40e8cfa8023000400e8c5f0f5a005c61d802729422a4c5458cc512f248bc6ed8f7d11fe08dc2ee86ad0c4603dc00884012291008e000801d18be4d1c0008c67003a31d4a6e863318be1eb45eb800f002e0a14283802700e6033c0118aab151e5282067c64505be097a011c7ad00462a340008c19017751741e78ba080e719142e2402380020aec11b805900460acc60c4059800e000436c890508be11a45f783431c31008e00080071b7644846e1872715f215e42d08c190a1613c44f8879b00462484943880f02fe108a013c001003a581c62f400f803a005c013805900e6245463084c70002001c48a8bbf0422318431986511b76370c4f78005196e3c448718bf11016239c474881701760d7476188b306620ccc00792bf1746012c18140bb8bba1ab431880b58622029e431889d113e17040cf4073816a009a02cc02700e6) (q (ReplayFast.packedGroup 6 0x12c028905922ae06ec8b28045068203dc0ce86430396141c4c3910309ce108a065c7cf10421cf48eb91148047008c0a840bb830e06040bb82e505d6080a02cc7b50f662eaa011c6ad0016177401180590196180c0f784570be60f5c2938519000a14444fe8a5d0176186c3db89750b16208420080df10421cf430d85270d5a1774207910309be184c3bd90f71532192c34740cb8016016401186ad029209240c181eb030e06040bb801106c61ecc4618a8d15262a2c6e18d7b198a25d410180cb00a2012c82c81b3037601143cb8e77220614d436d856d053216ea0a4c00b00b204d648a8c6102332f64072cc1b17e21ecc0f240598d5a0164070804b01ca1ab42ee863100260c740e481b308de0d0c42181190b8613ec0db94270c2504669bb806f05361f42072c6ad0bba170437294d30d16210c2a5816e81bf194c79287870c1e1ba4ac180de81c30c941e69377117e210c0ec88e10231032e3e783cd0d5a177439e80a503be1fea05dc3250f9e0f3435683b9016a076c0ec82ae816b23848a484ba814b2084053401f82ce0dbc00f857c812304746e88803100213242cd82a90ab210dc09a400f8f9e1cf441091150d7a1aec27d87fb02ba5842005c00f0066002c1e483d7014a002c00788ab001607bc22b800514ba0f240078df30d6e0c5c1eb80b50cba17a42c5817b076e005c29382b3078214642e8851101220adc0eb8283053e09d454d836509c62764109820b0b0a032a05ad3ed001f003c00583c9016a0544087861b0f7a149a05ac00f00160f241eb80a58f5e149a007c00f02a1011e1ff8634805f18c408e84011281003e00585f3017e003c01780b50c0602ec28c85d10da6115c00b810f08de186c06b804710ba382c05240478a4e0f24108851903de010c2c586b724ea0a7c5278a59066225e44d49125008d035e23781db06420eec72d40b5801602ec28c85d1001607bc22b80051456268c1e48017021e186c10880b500961adc30e872d0e56011c32981db064246a41dd80e902864f546bc806f2bf6004a05dc00b002e176c32287030176180c23a830d10d2004c122831d21fa095c183851f027a0a9408840bb802e1c0c32285db0016115c1e481ef021e186c1088b0d138e32ec748858b0e860c348a480d70026147c75d831d01ca0e5c1298110805f002c2f980bf001e124422b83c903de005c1eb802f0086162c36380bb0c36084493a8a4f14b235546808cdf12f2272c4d2897528ae1f1c1938d05046e141c147860301c2146436985d103e606ac23540e188de176c32291fb0cfa4cfc18a862f024102ee00585f3005e1b1c1e483d70e4e02fc00780bb0a321b4c2e889068177002c2f9802f0b160f5c05f801701c2180c042c0bb08de021428d8b248243103487b915881c3002c0f78457000a2974032c9750a0e269411b80170c8a0c941e783b9009219f4a11933f0dd611dc87c817f046500be00583c907ae17cc05f800f08ae005c032802f03de1c9c30d85190ba202d4301804b0606146429385110ba21b4c108872703de184420780451dba1e5c12f894f0596215c52789fb06624afc7888ead00b502d61978b0d13960a0a017c645016a180c0908311014e074c3778473005e1c7205ac6450bb6186c1e483d703de0cbc2108a9110160c3405a406580160f5c2f980bf001e0c9403285190da6089400581ef08ae180c0028a2b0a32003c03e852680cb02fc19280170c8a019409080e108ea05f443192ab005e4a32070c08b10c210f2032c00b017e180c00581ef08ae001452e80170c8a176c19283c907ae1c9c1e780cf07720c3428388630f1e08dca118027040a069c52c400f8016115c1e481ef002e003c2c5801d00ca043c30d821124ea149c0258a591352272c68286030d5a1774318846f068606cc1c7840f008a09b411b83971d0e104407096110e9a170c2bf81b680cb002c00e8519001e010c22b83c907ae052430d8cb7149e34040324149801e002c00e81490c06015600b80550d5a17743188325003a11bc1dc84b5031e26dc1d19422831f0d0c318824b048e004c3a683a902d10526005851908ae0f240f7800514ba01961b68526803b005c0c78022801f005c35685dd0016115c1e481ef001e0e342008603000a268c515801d07ae149c032810f0c36084458689c719761d7482f92b3115e1cb426f80470ca6182a023c5270a32103c022926f0bda09b413882cb05c6011a032c85d0e8610041e481ef1016087440188010c360a3c8ba8b0d138234cca6081470d1e1ba406b401d801607bc22b860308420cbc1e4801d15220f5430d401d80160f2439381ef08ae180c0028a5d0a32589c4d1832f0922184400b85ef102e0f5430d8211161a01944e389c1197634cc13d90e30ba6175400e814913e61984277823b1c8505260f784570c06108437e85a102920b7a00ecb0d138234cc1088817103200144d1801d0d0a0fec4dc8425111e0c4c8c643d580160f2439381ef08ae001452e85190a4e14443c7823707870c941dc91492302508c1ca84b507160e8e08a9356873711bc781429fa1420a7a112c2251af2076421b8f1e871b1ab402c402fa6820c8c21a802e844b002c28c85d107921c9c19285271dba212c237817c831f005c32286ad0dc617141128152801f19142ed86ad0dc6003c38e868f205618f2042c3432132) (ReplayFast.packedGroup 6 0x3840e98479106e1c7412a902905f613e430387e915dd025e0f7800b122e025c2f440c38bc60c32046c02302a2002c39d87c1011a030a098c9170bd2074c33d40bd8016008c3e080bd0d66210c3cf8150817b008c434800b0f821cec971801300161f0439d85c11ace1b943d1945f04621e8412a86910a3a057c168822d15dd00c60058023006202f40a840cb815e1f04434801501961ab43598387108604c49a88012802b1f0400a40cb90d204f43e0873b0b821b94065868f1ef20584168806e827b21a439d87c114a104c605787c10e761704372801501960b441c34015802a2102065c73b0d1e1a2c0b0887c817b032c0a0813108e60d0c05e41318f8221a409881d90279050605787c10e76076c09881410d5e06bc1c3414182ce1ba432b8691255608c2098c7c110d204c409ec843113a227c2e192fa82631acc21b88e111ad041e1e693770125032e2ee8130815f1f0439d86e30bc6359c37c80af02ce18c42be86b310ba208426440af8f821cec140838480630544018802303062f645f88005151a306c76b810f177d00c600d802300620542046c5e30c9a0232018c00b092200ec0658915049205dc0088203015e06641a88181020e06ec08180d3065e3b543df8a8d15162a547238dc3069e25e46d98f7f21da17b40184107922a002c065817700760044057819903020d4410187c10e76043c0288ed7151a356c6e18ff320b2041c34b80c383b623841dd93d50886030a083ceb71d82139c3f140c38776076c47080b50e3e45243468893117608c434540af8016060405781bb01863b54081c10f00a103863568f790e761fec0ec88e1064a17743e081b50d1e1a2c25c815b09a64c9a061c00b015e06ec0c086ad0bba1f0439d8a931b3a043c41b8051046e095417781ff2052081418484f915de0764071815f018602d2057c6ad0bba1f040ed8f25015e1e1c7dc88e10dd2419429181f115ed032e00580978f821cec6b386e300c2452437c81d30226386c0cb408da622041c0a9403b8f820f4c4108a290599008e0118150806f0d0c39e8821023a13345608667002647a46e88387108218c2011c023007611841eb85f308ae00dc005808d0b16010436380cb0e5e186c04b85190b92149c025851103ee1edc7678a5d14c61b3c53489bf064e188414780f70736024421a937709b20e1c2e18718812f0234020858b08c21b8c2f180970a4e103c3db80d3008a03844b88a5d024a269407b823702790386069872f1ab6370c534832700e60a3c29c868b0d2e1acc1c385f71086536c4598148807700dc011800b00762f640a88c2d18c2023463480cb0e5e2efc3da80e1187a0a744618a93151633144bc945707ca306c099879d035235f2070c7b5011a31a457e8183185a025c60d8ba31b82034c0228a8d15262a546e18d7b198a36cc876945705664594092819d108a16842bc850b0ee613c493f403b8036054401d8915030d00ee0058037011a00ec48a81810176354c6e0409188de076c1dd935527aa04ec25b825903262c0a046c73d1042047426684750122374443188410c621abc17e8386807700dc011800b0dc6178c01d808d012e032c48a8203037601440c0945d008a1ed45498a95198a36cc4ba8d470681032e1e687cf01c24ddc359884311dd025e37181db2602193438e85c30b820e1c9bb8475234102362f186e3023a5844357868e806f00dc6308bd917e217cc0c180050ded00de011803703de184422b83d708c2180c19780051456297455481510a4e032c28c85c90a2249bc04681030b160104363872f1b5e025c13d82e90522287440680990845040e23085190b9207bc22b80051456002c29383d70a22188407b81330d9e29744b88421065e23fc081840f09b2357434b871d038a074c8b284090149040e230852703b614440f783bb01ea186c68b87b7018a1e44851823701fa45241ca40f58f9e0c941c580a4819707bc22b8603000a2aa4210832f08c20f5c30b80cb0b160104363872f01ea07cc0b9840f01a60d7c4e389c114da34cc04f8073034a125a07ac5e30dc607bc210832f0c22119c2348f83081e034c1af81d7138e27044e285cd0b9e29b46998aa10712027c03980670a760a54352883c819711842f186e30c2e002c22b86030a4e07bc002897108420cbc308874f0fba032c7c1840f01a60d7c4e089c9138a34cc6b48aa105be051c3478697070e17f403382b509ce130c40d817514de048c4b38102819720842f186e30c2e149c0f7800514ba108419783d708ce24042348f8301be103c34b86b301a605046af861b115e17342e787b71fee088201bc0230196245412481eb030e06640c0817706a200441b187b311862a345498a8b1ab6370c4e98ff31af625e482090710e621ccc099890301ea107435487f7006d03d6838832f04923a2c23f82b901e9032e0a8801b0016032c01189150492061c0cc818100220b94101872f0f660cbc4618a8d15262a2c54a8dc31fe633146aa8db30b9a173c3c68ff7046e0574025805107ba455c23481bb03e606848b2415d8dc61f3c192815d03b619341e8871d24360e1a0aec04903760a1c0a4c2051cd1032e065801a81bf178c37184010d16023c2ad86430226560c08840cb801612442f186e30046245412481870332060400887b311862a345498a951b8635ec6d990710196))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7c30d80010f6e011409280f70386051c0ac8171057e4c6c03786d70a7259140188ed30a0e13740b1402d83de49f450e8cdf0b960f5c308858b00861b1c397815504f601cc216842f066203ba011c00b002a001c00f83d70be6115c30881ef0bb6191403a83ed005a162c02186c70e5e00d434b86c32682026442183230f564384384803714ba008a01bc2b50e5e282c6e18a6900ce0c9c039842f051e14f42a182dd091a13c41028771206a0d8201ac6450bb60fb403a91591b62182c009847509f60c749a281c92a82048200fc01f02a100b632285db1042218c016854505aa4bdc1de80e2805b1cf443183fe803f001c00a800b003e31845ec802d187a174401a819b11a22efc3da8c1b009614444618a93151636746bd8cc512f234ec6be80f700622e8c06b8090806b30f42e8818318c2306c3d988c3151a2a4c5458d5b1b3a35ec66289791a7635f472680f70daa00d4616869b12aa372406281db020e02f201acc61187a306c28880d7001e2e8c5df8031924e011411e82e70f2100b600f8bd903063184003801518361ecc016847300ea02946168ba30d363eb2016c01f18c2002c00a800718361ecc5ec8183005a30b434d85cb1c8e2bac5d1402d98c2306c3d98bd90bb6191401883ed0d864d0401b8843064631a401a872f17464384a2e87090e2a2a4c8cc8cc51096008e057878a803f006c00a801f0119003e1e6800f064a4ddc01686c303b24204011402d879a210c03782271159008e19287cf079a004c01185c11f32534a00fc491000e0054005874f003e066c468847300ea029448a81bb0492061c0c080510332517406987b30b962a3454a8e47005a370c6d9869d09c243b4060916480e3170c95580712c21029637781d30c9a042c980871d0386170c0c5838280eb1bbc0e9864500ea1c7444190e6803f1244003801500161d3c48a8249030e06043d9801f0332172c6e08a8d15262a546ad8dc3198a36cc3768aeb009206ec069802d09c202940289165008a43b41a0819d0183072c06184f1131102963e78325014a080c4d2823712a1007e0c381810f66185c9b2836907da00c400f934104060c8c01a81bb21c251743848a93198a25d4057c5070181023e39e88630076208440080710a9a584201dc863002611d418e81c9108605f201ac1db2c6e569425c8013267e548a018c61726ca19141f68db124ca586400984750696149418e934503924674128401f8c8a1cf441081e3014a00dc4318ac10e32226c21e400782a2007c30181ef08ae001451583d70be6001c00a8527035a074c3778031015e1934980810b124a1c742e18325027e0e0a00fc01f02a100c62ed8030803f007c63081190305007e00f801a80631914186401f800e074c248819b01120054005874f003e0cbc01889150492061c0cc85cb03021ecc01d8dc1058a05dc54687250e661cbc3778d5b04061bb441080c303761934085871d0c82000404780350a49030e6e08a951b662a346e180d3005a39a41af84e70582108c24d8987132e072c8b28216817b0eec68b4031922a061c0c0803b02ee0da49b2830c8047210c3e787fb0e7a18a2003c0070c060544005801508ae149c0f780051456108419783d70be6008c230869b0142146405789250f9e00c2057c46103de3f342074023802a115c29381ef000a28ac1eb85f3035a002c00a84570a4e07bc0028aa914ba108419783d70be6185c011869701321eac3e7861b006e162c02186c70e5e515c15989750cca019c28581f3154211a414b85d9044100de361884326821cf443191990b82565c00940238c8a176c0f78421065e0f5c8ac860b24ca36c406284fb0aba0d7c01189c7138227142c580430d8e29b4550872f092601cc32f8066806302942c580430d8e04143978664800f005400580310d2e04d40c181eb030e00440c0832f0f66054401d8177000e06642e58dc1058a2a3439887330e5e356c6e182030bea17dc410886309ce3d2c3fb905900a1001e0058015006204d40c181eb02a24d04361884300220cbc0c08187049202643e7804b00a202bc209803705ca001c10140378646218c1068037233102be32285db00220cbc8ab81bb28ba2a346e18e8b06be081406285010ece35d204cd34106461b0c42186bb114e3e5c38385250181025e3618aee806f4dc425c4031802a00c401c8037011b2454020c18702ee060401dc7b31a2a01f2018c151007200c401bcc6101ca060a018c491002a002c48a8249030e00440c0832f0f6600c40cc85cb1b820b145468a950e5e356c6e18db304061bb405287cf009601448ab81bb01a600b402287f909ce06241a04031830e06043d9832f0492176c32291590c1649946d880c509f615740098023063a0b941018031009206eca2e8a8d1526001c6e18cc500a20d844d287cf2c5900c632292650c91008e009873d1042568200fc9150021005600580230e761f04018803b015e032c3748037002a007a01dc0310be6115c0f7800b00461f04301832f084202f40cd8527011a1a5c35686b308c2210c04b85192146172406680d502a207bc3018421065e184401d80410b16019c5508a9b14420a8c14b8d3301320d6204bc38703de030c3888917114e0c8c2f4408d817a1ba401885f303de008c04680970262008c01885f3017a025c0058151002a1ba43e0873b0076) (ReplayFast.packedGroup 6 0x2efc0058c1a806f00042ee86ad080245241d8833b1f9e35e498e80010bba1ad42a9885f04720dda015c209254e0994968401f803e00ac0c3801101b206643d68151017e230c5468dbb006e0d4c9ad403780022a4c6628d7b151a356c6dd8a8b076200940dd80d9030e1c9c0c18249006a172c0dc836704e60cdc0c081c706323fdc06882c300b500d6000800510160ec401281bb01b2061c3938183049206041a983190586009c172828504060aec285880f03c20c144c98a1525a20852013c0010762009a015c15102da01ec000801f27960ec405f8915004a30b457e8bf11746230c5468a8b1b76356c01c8bbf1e2200d4015803680730c9401680378dce4d6a01ac5cb0d3649f41b380c9004100b600080b707620e2c405913705e100ae00083b110160bc4013c5df01bd008e06383fa803f054405f801d8002176c32292dd061a00748a484770dd636c4a7688750d7e087ca4a401d800202dc1d885db0c8a4b7426d931d00da100c43a890b267d006e00086450bb60c3419d8345236a4cfc00986bf0b7a1c6200bc001067644245a2808129e100161a68001800a0004180401588f6167a002c001030a00542b88004802b000405f4005800202cc0008c5b002a00045e98b9d017e014c0028a8d28ba305200ac001017e0ca40ed83d1000202fc1ae847b015a390468f84b7063e3dac1fa8139025500060008015002e0dec00d85e909ae2194094401b8002007c00bc0150002043c214801701fe21cc22b40178002005408783990036076c00b93d50ca60c840258145028603a4434801300de170419191990e460174b1b4015893e00041cc802708ae007420783a1073a186c2f48325002a03d41e687cf0c56210c19981d922922aec25e4015804e115c000801d081e0e742f483a10c36005428c83d70be607bc1e485270f5e008c2c5836d1dc6297402a80050ea9008e1e4800107320c941c5851908ae07bc431802b000a180c2378023104a05f2015c5110f5e005c5158a5d00fa376c2ee86ad046e10041e1401d82a20054013851907ae17cc22b81ef00020e6400e81db08524f5401581fd0a4e012c0168461006e282c002860308de02440ea84b7021200d42098013008603f403340378b921edc28889fd1456297488d926f0dba23fc3c8823d04c6211201ac0010732076c9ea801d08de024425b8109086e004c4318046805b076c9ea86530642050c0a2801301d21704a3288432a3500ae0ed801d002a009c28c85f308ae07bc0008399002e0f2432980d70c06001452e852700960c441b68143028a029c0748d78804f00e400083a506fa0e7c00e8ba300020e941be839f003a00aa011c46f12a500761928a9f0126076c8a48abb0b821f3c00b865328ca1c8c02e88a2802b00d42f9815108ae00041cc8025081e0e8430d8325071600743e780f5079a0054011804908c2591c7c880d3267e004c037802d0b820e1ca69401d88ae00041cc8025081e0e8430d83d703de005c1e480850eaa149c00287af14ba0074032858a803b00041cc802508ae103c1d0861b002e149c1eb83c90f5e1c9c0f780850eaa001452e8ff708420cbc00e83250716184443180cf0a0e09d46f08ddb120208dc0138a4f1a6609ec16f842503ce17c201ac03900020e6400f8025074a03ec015c9150375008e3e789cd0fad007e1cf8378802b091c4c24001893e0002007c865155e2da4484400b8a2200c2000c151002a003c00580010036007c23c81d3021e1f0439d883704aa0bec814906519da0a9c2678b3d117a22341bf838a803f1f0439d886925c652b426c80130a3a16c49e187190e4222740c888428037043c0ed83bb27aa006c044847902120e2c25b8d170646064c1c0812a80371f0439d886900261e8ca5685c104aa147444e8a491086036c68b401582a2005400580010f821cec2cc9105117a14c48144015821e0002007c151001600043e08445002a003c00f81d30dde008c00d8461081e07bc22b8fcd006a180a00dc00b002a0004007801f0046006c0c18bd9185a306c34d85cb17463f347238bf10f7e23445df401b8036002c00f86ef03a61f04222802b006b11d454481131c362352015c00b003e1f0401588430dde074c23c81131512386c0ab81c28057002c00f87c1001e24540c081990b9600441978023037600ac5468ed7020500ae0698d5b1b8617e47278e6880471f0422291490149007e00787c1088a1cec0098ee719d2168c78582192051003e03086450bb61f0439d81d30dde1c7431e9341012e06f4b3c400180020542003c5390469000600f83d70be6115c30881ef000e0f6c00a800b0002146436985d1001e118434d85270a2204cc12687ff145628bc06984e113de33142078235020e14e430d87b71dc60d5c2c5802b0e7a20840cd88631001003e00a801f000214642e885f30da60f5c003800b0a4e144406b840f00fa28ac51789ef1b3a35ec662800f03362344239861b0f6e011477191030062162c26f859106861cf4410877b041e140c58d400f8a4e17cc1eb851901ae01f45178d7b081e1444007861b0f6e3b8c881858b09be0d0c237873d104200ec3bd867f1635000600f83d70be6115c0f78007002a002c293802308c21a6c575840f01a649f450e8a23144e34044f58d9d1af625dc016873d10422b04047933f0336074c468847300e2)) (q (ReplayFast.packedGroup 6 0xcec3e4824f27fe0c94041831a809300240a880bf001600040c0833b00a60ec40248b1d00a21efc76b8a8d152636ec6ad8d7b011a1f0422282fe811b014c0248b1d00a200740dd8199030203641a9828d0a0e02340e381b901a20242046c001011a171435783870e264e9c1918922812f00041d9824f27ba0efc3e9804905ee0442048c3530302036412481bb0092032458e805125a2285450b8781039a108c161904a80f301e412180f280f300041d883a70019002600580090e7601e40a8826703d901e603c800b0ae202fa03cc00b0012025c3e0873b012248f448a8bbf183630b476b8a8d1ab6282c03c869b0b96028c0338413003d01e63e08079070e0262051c80b11ce1bea04ec4b103a600041d8803129cd02660468094806300043e0873b0eea4e9c70f84f7113a219c0188868812f00043e0873b068d0246000800b00123de49d387c100f202440374009812e07b400580330011025e00485710015002600480be807f57dc00083b106760e4c496864308f23aea004c151007e002448a8c5718361b9c3dc947307550256000833b076202dc32b86e90dca35aa049c6e71f61023600086e30bc60cec1d880b70e3e074c434808d05a64c742a5920c811b4fcc1204009800200fc0058009011a077448a8c57183631a45df807717463b546648a8d040a36ec7d884df01260ec473094951ada090c35f83fd0c020daa049c0010bb60cfc322860b04de1afc1454009800200fc2ee808d03ba230c5468a951b7636cc48a8c1b00123ec403b86ad09be2e8c3098045011f03143fc8125038a03dc47087ca811b000400580878f920c948dd88a72ce207a201fc00b010e00fc6f98150807f002c01f80879d0602fa01fc03f001637cc047808721be0252043c0010126023c0058df3007e021c046809583ba230c5468d5b122a013e61686e7009e30f2043c00b010e023c00083b106763f3c42e8077016e090cab4919929e20ab403780810aa22012047c001011e20949d38d7900161d0c1d881d9263a248c23c889714b5023e000800b011a023c42e833b076202dc0129199114655a404a83731de61284496409596b208bc40282ed265e004a049c8251af24e9c048c0ed1d25023e00580010bb609f201fc3b7017e00040e0803f00ba35e201fc03f0015023642e8fec810f000442e91bb1fd900fe00083b1067600fc24a82da810b0004420821b1fa100fe00083b1067612548a487cb09b6552c1698e8704aa004c420803f037e098203cc0010e765702020c1d30dd219ea018c03f0f95002e01880b3006207b403c80410062002c9ca88c3151625e40008c5b184e30540428c370f0a54da042c001076211641354079806201e40f6407b8002076c1e3847b05ea390203cc031061e01040058001076e0ec423d882b05ea0b5c25a8413184e1a6c4618cab00cd010601881ed000200c40058c5b1e92010460a8b9d11862a4c54a8cc51b660cec1d8847b04d6369c57382f5046e03dc6318e41293a07144258127075e01145dc40418002194c07583c703b60cec0a28095009500c624f800b82a200c4059803100f2002c0428183008e010203cc03101660004005803100b2061c05b805d006e060451a817706a201e2018c91518de000403d8915010a30b42e5869b18c2002c3128bbf0f6a2bf40238c3d183654844aa8dc10a2213845468a93151636746bd8cc512f20d5c69d8f7b2a6e1b54051803101390216032800a80f724546378001122a002c6308059006e02dc02e8c3d053a306c51a80799b821abc5458ce30cad01d600092ef0ef608a41f1406ba8f61a42034c00100d601a40ec8447032901c600080b70762195c2c685510b5a452432d8087007e588a032c00106760ec405b8fcf108628d427d86bf14c23234309858d0c1202042a4877b22920dc425b84b503a6067a02ec001076201ac0ec86b3263a23848a44059800202dc1d8833b0bba3f3c3568843146a13ec646858d0882184a02ac05918221efc5da405384022492023c0010c4a0cec1d880251fce1654899873e806f000431286e3076205cc05b859516ea3f9c56f822b070e534c51a92850a9e1a4200fc0011fd63a4a006cecb0001002e0a88001001603640c387ad0e4e007c0bb8183002209241d8803703320d444618a8d15262a2c6ad89ef14d209cc6628d5512f20d9c19b9627017e02dc023800d0bce198450786fd00a61b4c0dc81f310b221342bc8547029e02a2029c001030e05dc3939627049219840068a0f06a2014c2ef803905b1014e1728203101a0a4c17c40478a2613cc47f911a806f002c06c81870f5a007c0c180bf11862a345498dbb198a01040c387ad006e02ea005c91518ae31843d68727003e002c14e8c2d11862a3437392b880770fec35280208017000405f891518ae31843d6872717e2007c61e8afd00ee2e8c4618a8d15262a2c6dd8a0b1b3a35ec662897900761744005850504e60bc4634833719f60814730841300ce1a840c6885100f2306a01dc001122a315c63087ad003e30f405f80771746230c54a8db3151625e45498cc5151a36ec39385dd0d5a00dc1788c691f6233ec26f8613018a306c28882bd0566376c13a81e10006048c31181a10f3900e63678656801700041d8833b1f9e30f405b80771af22e8c2828d3b00160e2c89b400b800201dc5d18c3d064a) (ReplayFast.packedGroup 6 0x44041833b000e060c61e80910b560a7461682db00d6219c0278a1d144625e465d8093004209547578e9b07250086000833b00120e6416d8867016e008407b8a4920ea14742ab86cf0b6d0086000833b05b6219c0ed8011010602dc1c98d1701ce037428e80351679001e00180090732004404180070002007c00180090732004404180b70676015c16d81db00d6012c433891501b206640bb81810da60094515911b255a141c07b87a11d5e1ea40468d171446039c06e8cbb004200d66bc855723321e62012c00103320d4c0048399002205dc035812f06760b6c433808b0106012c05b8d5b011a17e476080c50d2e195c0e78eaf29e1008601e832d1ca9007e000800300120e64008808300ee0244003c915000d0046000833b004a00740d880110112219c29086eb00c23abc899803e8033021c000401180020cec17f400780a20eb40dd400382a2000400280090732000c12481870022060c00381bb075a014431280d90f5a1c9c0c0804d03320d4c00c817706a20d8c00f807d0da628ac49b82c900be36ec34c8335123d007e000835102ee0664192838b016e06ec0c081870c4a036439387ad04920174011820305ca02ec00f93b10542297440886cf066e0cd46ad86570d2e0082011c8631af2228a00cc0010c4a061c0c18181009a06641a98325071602dc06c8727067606ec0088249068a4cfc005858f0032172c01a820305ca04dc408880f00aa37844d2850b046e508c10283191e86293c34e802280ab172c3938a5d14c6356c13983e1038e0cdc19a80d100b500d643188a3101635e49dd862c8033000419d83450016061c0c1804d0332189406c8011010a00cc00c8a1d1446080c6808cbb1af600d47d5404d80020c941c580b7067600748da817700263b8c1018863104a228a009c001067646d435f83e705c20074192838b016a1c340268eb1089e004a026c1151d0e4c4c700827f0d21007e393804d0db61b7400f8a5d1bc20aec11b9423040a0a7c67d8337066a293c66f807e803f36ec65e801e809b1c9c76785150a26007c5158a5d1552187c15d8f5503e5007e6dd8a6904e61d6c0398337066a09a2003c0010006061c0048399002206043d98183067601dc0ed80b700a601ac0cc93d502ee0d441b1807d1dc61b4c5158a2f040636ec6ad8d7b198a41041ab800700a2007c7d28069146a01b40389115191a0154156833911220132038c00109be13dc2fc80c51a2e4c7c524405580023234038401f8302061c18c825d0655001e00080050302061c124825b0c4a03641a9872700be247a001c0030012025400080b70676026c001808f00120e6408b807703b604bc9ea8055013e07f40348843146a01b42b1891518c22bf45f88bbf187a306c616869b000e161c2368c8d0ef60ab410280a30612224419c8c690e5e029c00f841306e2345c07b80a52a6e205414889bf058d029e50e8d5b015609ea052c72f0a2203dc524953723fa0ac425f8a2b047a08ec19b88c70b2d028e0008077185a076c05b838b2c6e228c1b8884b10c6345c63480f705d63b14a9b40078a221c7c36781330ffe28ac26f89ef000e163204fc055062224546308c3d18ae306c616804f0616356c055409b800600241cc806b012901be000806b00ba0cec18e832300920e1c037867b008212bc009854b0ede1a42035c001016e076c9ea80490e3e1abc1c393a70646081a024c6e50885000e0008625064a023c004802d00d6027c48a8c6117e230f462b85d1009200045d18c610c4a315c3d685d10e4e2bf405b833b07323f3c8da856318361444001944925323b741508a6309c61b4419b833507c226fc3308d7d142e047c2dd85348007000463085111746189462b87ad0ba20c941cc884b114635e4634884f10a2000c4fe8a2b0a0a0bcc6be40038a221eb43938dbb04e61d7415e8335040a000c04d9422813f00040358625064a00b40478077025e24546308c570093306c0248c2c80d700043128325005a023c0048399014624546308c3d18ae2e8c39387ad00d60a746168c1b0dce3f4c95c811b145654da01dcd5b14d24ae4139809f09ca0cdc19a82910b4a00ea035c0010f5a1c9c004839901460c941c580b706761ab417083e7236a02d43868c1b0a2202945278d010f16212c45185890afe01ac30940a5800200241cc82e10f5a4d6c67d84df040a184ca11947b049616a434840a380020c940ed83cb016a1abc9d3408f811e00240298095922a02465df83ad1745023e0008625064a00241cc801d005a4f2c48a8c6118ae30b43738c1b0e4e1d6c52b8d690066172c024c69b0c5900ce000833b068a002c99f8053003a017401986970d5e0b3c84140338002017419280b50066152c34880f1250a53bc74940339596000200cc0010bbe1002005c0012cc21f2a004c00901660064019800a8033000400580bf001200440a88183009200643e0873b067602dc1d880650063074403488431d96275c01884cf01723a4a00cc00102ee060406c87b911862a2c4bc8d55152636745468d5b06760ec40418051009600640a685d10da6123c9568367224a03dc04681bb008a0b9c001408d800201dc0ed8199027603140e340198002020c02883b10676060406c87b911862a546d98a8d1ab6006403b86ad0376090c022808f160900660bb8199012a0d4c00c40838002))) (q (q (ReplayFast.packedGroup 5 0xc00985f307ae0f240018325004200d4039806d071600f429380230f5e088c2c54013802600260048025006200ec44a40138006180c00983d70be600ec03580170b16010c36380270c36000c002802f07921ec420784610e4e149c0b59297051207ec2858a4f14ae340466f83e12276338483383051c51009e00184610792009c28c92a50a4d009e001803b08c20f24393852702d61ebc7868032802f00ec035807300ba01ec6bc8027008201bc01140138092000c2f98003000a180c07c851900c2103c1e483d70076004c30d85271bae011400b858b00861b1c1b6929914ba298c6628a6907c20c9c67082930b22159c5038aad1019005e01d80610026177400b402f80061842002c1ef000701fc0428151017e01940018025000a1174028400b9042015439e800d08fa002a004c009005e00c408e814b0011017e01280808093021c01285dd0d5a012402f965902d20ea423a4049806209e4024868e811300ec0084085800602b40a88003010a021e012839b16b20132042c003015a054400180250109015623882a900a9021605f808188de596203fc0ad0005001600180ad000900060ca800080fb3234000407b8bbe000203bc5b3000101d61a4800080e702dc000407183ea0002036c3e70001018603b800080bf04b4000405ba0d2000202bca350001015658b800080a33a4c000404f8c4a0002026ce610001012e1d38000807f3ae4000403d9f9e000201dc3b1000100d619d800080630cf4000402f88760002012c433000100861e2800080370ecc0004015878e0002004c387001221040174005800a0542004c001023a0aac0b2874b244e20942da4005800207d4001c0050602127c001400580060014004803127da0092002c001000600241cc833b1b4e00c400d901300064fb405980010036000c1db8005025e00c419d801527da0c3c13582370cee11ec62d8beb06ba3dac6318af118a2309c5ce82d71e62212ca4e869b14ba266c276803a800b00140008003067619dc23d800b26f24f4c20d801527da006c1db83af1096316c5f58c6315e2314461381371829006e000800300624fb4004839908f62d2419d801504d6369c7e791b50036549c53880210c120204302827707220e2c989401b8002006c001833b002a4fb4187826b046e369c07b83b718b60d7461b8f310ba2406c8fe403180f6000a012cb9d075a2ee2010c0012a4e0b8430484fb080601d2001c0bf0006054200fc00106761f2412793e527ba34dc8d981bd264e015c98a400780024f949ee80971a6e19aa001c0010676000c0048399016e004400f80070e761f0401840078002007c00180090732) (ReplayFast.packedGroup 4 0x127c03081508003127c0a880030012004c2f983d7009e186c000858b003a07e428c40018042009400b803100260154005800110c621840e992ab1f1a00a4390801509b1000602a88210e7a0094018880107fe01dc21e8475095212942e0854d0001002e009800b004305440018009002617cc1eb804f0c36007428c802103f2162a010c005000600242f9801d0a321b4c009801708c21a6c2e583d70e7a208429380a10a2228ac3ff89ef09be08d402d807d0a724cd200ec013008e005e0a88065002500260a880030be60f5c00b858b0d8e1cbc00e80030012146423085c90026013c30d83d700ba01cc02b85270d5e1edc01c8edc802f007400b400980060d6c0048013006e007602c801382a2004c02f801d004a00ec23780710736377c25a84b716b203c403a40138006001400983d7079217cc00e84610d3600b40018021002600743018003000a00bc1eb83c90c361ec423085cb0d361c9c029852702d6103c0138f43226218b419b8a23102e35ec01540218006004c00e802107ad00b628c86d3126e149a010c005000611842e5869b0041009e001846106aa149a010c00500060c9423083c9005a043200ec003002617cc00e85190ba21b4c010800307ae0f2430d87b10a321c9c01a803b00e600f429383111dba212c05886c68043)) (q (ReplayFast.packedGroup 3 0x35ec95690c70ec6068c0e6806312d215948338100802b48f42f9401394420014001800708c2002434d816b22610036002800300760004003846100121a6c2e5880b062e0ed442e90df0be605ac00880730a3222748cc86d31d821ffc50e850712f227ac7578ab7255a08d407b85391b4a1e62004c3b702a2000c00380010076017400880730a32020c037861b0716008c1ba86970131001e00080070e761f042cc800c800f127c0a88007001600940048001003200ec237804d048612d4191822e80170224000400782a2001c0048001007601e4000803b0096176c00640078016000400d8007003d002e00c80008013) (q (ReplayFast.packedGroup 2 0xc0c240018002001439d87c1001e05440058001000a1f040038035007601cc01f806910860272002c00500020ed40a840058006000400a8005000600bc003800d08c2002434d852700262a840338a3902d600ec2e583c90002004428c80830da6186c3ff823f046a44c43de850902f2287451189791976) (ReplayFast.packedGroup 0 0x2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h56 h58 h59 h64 h91 h100 h112 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2747 u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z837 65),Z3658,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1465,(R Z4098 u56 56),Z1465,Z1465⟩,Z2147⟩,⟨⟨(R u71 Z308 71),Z2855,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z992,Z3837,Z992,Z992⟩,(R u91 Z1571 91),Z2311⟩,⟨⟨(R Z495 u27 27),(R u64 Z3220 64),(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u71 Z1153 71),Z3939,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1743 u100 100),Z2427⟩,⟨⟨(R u6 Z651 6),Z3462,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u91 Z1351 91),Z4012,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u70 Z1944 70),Z2597⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2780,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3710,Z878,Z878⟩,⟨Z1488,Z4116,Z1488,Z1488⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z368,Z2908,Z368,Z368⟩,⟨Z1037,Z3876,Z1037,Z1037⟩,Z1615,Z2339⟩,⟨⟨Z548,Z3318,Z548,Z548⟩,⟨Z1202,Z3958,Z1202,Z1202⟩,Z1789,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u7 Z695 7),Z3508,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1389,Z4030,Z1389,Z1389⟩,Z1979,(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2800,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z922 u27 27),Z3746,(R Z922 u27 27),(R Z922 u27 27)⟩,⟨Z1516,Z4134,Z1516,Z1516⟩,(R Z2221 u123 123)⟩,⟨⟨(R u65 Z412 65),(R u64 Z3070 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1074 6),Z3902,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1644 1),(R u112 Z2367 112)⟩,⟨⟨Z577,Z3341,Z577,Z577⟩,⟨(R u121 Z1252 121),Z3976,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1866,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z732 71),Z3563,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u91 Z1410 91),Z4049,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u112 Z2045 112),Z2674⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2835,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z958,Z3789,Z958,Z958⟩,⟨Z1537,Z4157,Z1537,Z1537⟩,Z2283⟩,⟨⟨Z453,(R u57 Z3123 57),Z453,Z453⟩,⟨(R u7 Z1113 7),Z3921,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1695,(R Z2406 u48 48)⟩,⟨⟨Z616,Z3412,Z616,Z616⟩,⟨(R Z1293 u58 58),Z3994,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1902 u69 69),(R Z2566 u58 58)⟩,⟨⟨(R u1 Z795 1),Z3610,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1436,Z4080,Z1436,Z1436⟩,(R u121 Z2100 121),Z2704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2752 u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z3665,Z849,Z849⟩,⟨(R Z1476 u125 125),(R Z4102 u100 100),(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2161⟩,⟨⟨(R u71 Z312 71),Z2886,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z3854,Z1001,Z1001⟩,Z1576,Z2320⟩,⟨⟨(R u91 Z506 91),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1163,Z3944,Z1163,Z1163⟩,Z1748,(R u112 Z2465 112)⟩,⟨⟨(R u70 Z667 70),Z3471,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u91 Z1359 91),Z4016,(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u70 Z1950 70),Z2610⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2784,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3716,Z886,Z886⟩,⟨Z1493,Z4120,Z1493,Z1493⟩,Z2198⟩,⟨⟨(R u1 Z379 1),(R u57 Z2923 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1045,Z3882,Z1045,Z1045⟩,Z1621,(R Z2353 u48 48)⟩,⟨⟨(R Z553 u44 44),Z3322,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1212,Z3962,Z1212,Z1212⟩,(R Z1797 u100 100),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z704 7),Z3515,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1393,Z4035,Z1393,Z1393⟩,(R u71 Z1994 71),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z2805,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z928,Z3757,Z928,Z928⟩,⟨Z1520,Z4138,Z1520,Z1520⟩,Z2253⟩,⟨⟨Z425,(R (R (R Z3100 u122 122) u123 123) u128 128),Z425,Z425⟩,⟨(R u70 Z1086 70),Z3907,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1661,Z2372⟩,⟨⟨Z583,Z3373,Z583,Z583⟩,⟨(R u121 Z1260 121),Z3980,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1879,(R u121 Z2531 121)⟩,⟨⟨Z751,Z3569,Z751,Z751⟩,⟨Z1414,Z4053,Z1414,Z1414⟩,(R u57 Z2067 57),Z2680⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2839,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z973,Z3803,Z973,Z973⟩,⟨Z1550,Z4161,Z1550,Z1550⟩,Z2292⟩,⟨⟨Z460,(R u64 Z3173 64),Z460,Z460⟩,⟨(R u7 Z1122 7),Z3927,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1705,(R u112 Z2412 112)⟩,⟨⟨Z625,Z3424,Z625,Z625⟩,⟨Z1300,Z3998,Z1300,Z1300⟩,(R u6 Z1914 6),Z2571⟩,⟨⟨(R u1 Z806 1),Z3619,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1448,Z4085,Z1448,Z1448⟩,(R u121 Z2107 121),Z2713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z3680,Z860,Z860⟩,⟨(R Z1480 u125 125),(R Z4107 u100 100),(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2167 u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2892,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1013,Z3861,Z1013,Z1013⟩,Z1587,(R Z2326 u125 125)⟩,⟨⟨(R u91 Z516 91),(R (R Z3262 u123 123) u128 128),(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R Z1186 u56 56),Z3948,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1754,(R u112 Z2472 112)⟩,⟨⟨(R u70 Z674 70),Z3479,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R u91 Z1371 91) u123 123),Z4021,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u7 Z1962 7),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2788,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z3722,Z895,Z895⟩,⟨Z1505,Z4125,Z1505,Z1505⟩,Z2205⟩,⟨⟨Z391,(R u57 Z2927 57),Z391,Z391⟩,⟨(R Z1054 u69 69),Z3891,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1630,(R u112 Z2358 112)⟩,⟨⟨Z559,Z3326,Z559,Z559⟩,⟨(R u57 Z1225 57),Z3968,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1822,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z717 71),Z3522,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u91 Z1402 91),Z4039,(R u91 Z1402 91),(R u91 Z1402 91)⟩,(R u71 Z2002 71),Z2651⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2819,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z935 91),Z3776,(R u91 Z935 91),(R u91 Z935 91)⟩,⟨Z1526,(R Z4149 u56 56),Z1526,Z1526⟩,(R u112 Z2261 112)⟩,⟨⟨Z434,(R u57 Z3106 57),Z434,Z434⟩,⟨(R u70 Z1095 70),Z3913,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1676 65),Z2393⟩,⟨⟨Z599,Z3380,Z599,Z599⟩,⟨Z1272,Z3984,Z1272,Z1272⟩,Z1884,Z2547⟩,⟨⟨(R u112 Z772 112),Z3589,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1418,Z4058,Z1418,Z1418⟩,(R u57 Z2076 57),Z2688⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2844,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z977,Z3813,Z977,Z977⟩,⟨Z1562,Z4165,Z1562,Z1562⟩,Z2300⟩,⟨⟨Z469,(R (R (R Z3205 u122 122) u125 125) u128 128),Z469,Z469⟩,⟨(R u7 Z1129 7),(R Z3931 u56 56),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1716,(R u112 Z2416 112)⟩,⟨⟨(R Z631 u69 69),Z3433,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1312,Z4004,Z1312,Z1312⟩,(R u6 Z1921 6),Z2583⟩,⟨⟨(R u65 Z821 65),Z3629,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1453,Z4089,Z1453,Z1453⟩,Z2124,Z2723⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2771,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3691,Z872,Z872⟩,⟨Z1484,(R Z4111 u100 100),Z1484,Z1484⟩,Z2181⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2901,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1027 u5 5),Z3868,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u64 Z1603 64),Z2334⟩,⟨⟨Z529,(R u64 Z3271 64),Z529,Z529⟩,⟨Z1194,Z3954,Z1194,Z1194⟩,Z1772,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z682,Z3498,Z682,Z682⟩,⟨Z1375,Z4026,Z1375,Z1375⟩,(R u7 Z1971 7),Z2627⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2793,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,Z3737,Z899,Z899⟩,⟨Z1511,Z4129,Z1511,Z1511⟩,Z2214⟩,⟨⟨(R u65 Z403 65),(R u121 Z2943 121),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1063 6),Z3898,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1637 u128 128),Z2362⟩,⟨⟨Z569,Z3333,Z569,Z569⟩,⟨(R Z1237 u27 27),(R Z3972 u56 56),(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1852,Z2511⟩,⟨⟨(R u71 Z726 71),Z3546,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u91 Z1406 91),(R Z4044 u56 56),(R u91 Z1406 91),(R u91 Z1406 91)⟩,Z2011,Z2661⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2824,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z947,Z3783,Z947,Z947⟩,⟨Z1531,Z4153,Z1531,Z1531⟩,(R Z2273 u100 100)⟩,⟨⟨Z443,(R u57 Z3116 57),Z443,Z443⟩,⟨(R u70 Z1102 70),Z3917,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1684 65),Z2398⟩,⟨⟨Z609,Z3386,Z609,Z609⟩,⟨Z1283,Z3990,Z1283,Z1283⟩,Z1892,Z2560⟩,⟨⟨(R u112 Z781 112),Z3596,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1427,Z4062,Z1427,Z1427⟩,(R u57 Z2083 57),(R Z2697 u100 100)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2849,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z986,Z3824,Z986,Z986⟩,(R u91 Z1566 91),Z2304⟩,⟨⟨Z475,(R (R Z3209 u122 122) u125 125),Z475,Z475⟩,⟨(R u71 Z1146 71),Z3935,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1727,Z2421⟩,⟨⟨(R u6 Z641 6),Z3441,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1320 u122 122),(R Z4008 u56 56),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1935 70),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z830 65),Z3647,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1457,Z4093,Z1457,Z1457⟩,(R (R Z2141 u44 44) u58 58),Z2736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2748 u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z840,Z3660,Z840,Z840⟩,⟨Z1466,Z4099,Z1466,Z1466⟩,Z2154⟩,⟨⟨(R u71 Z309 71),Z2856,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,Z3839,Z998,Z998⟩,(R u91 Z1572 91),Z2313⟩,⟨⟨(R Z500 u27 27),(R u64 Z3221 64),(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u71 Z1155 71),Z3940,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1744,Z2434⟩,⟨⟨(R u6 Z653 6),Z3467,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u91 Z1353 91),Z4013,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u70 Z1946 70),Z2598⟩⟩,⟨⟨⟨Z35,Z2781,Z35,Z35⟩,⟨Z880,Z3712,Z880,Z880⟩,⟨Z1490,Z4117,Z1490,Z1490⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u1 Z370 1),(R Z2909 u128 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1039,Z3877,Z1039,Z1039⟩,Z1616,Z2346⟩,⟨⟨(R Z550 u44 44),Z3319,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1204,Z3959,Z1204,Z1204⟩,(R Z1794 u100 100),(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u7 Z697 7),Z3509,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1390,Z4031,Z1390,Z1390⟩,(R u71 Z1988 71),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2801,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z924 u27 27),Z3749,(R Z924 u27 27),(R Z924 u27 27)⟩,⟨Z1517,Z4135,Z1517,Z1517⟩,(R Z2222 u123 123)⟩,⟨⟨Z417,(R (R (R Z3076 u44 44) u58 58) u59 59),Z417,Z417⟩,⟨(R u6 Z1076 6),Z3904,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1647 1),(R u112 Z2368 112)⟩,⟨⟨Z578,Z3351,Z578,Z578⟩,⟨(R u121 (R u91 Z1255 91) 121),Z3977,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1869,(R u121 Z2525 121)⟩,⟨⟨Z735,Z3564,Z735,Z735⟩,⟨(R u91 Z1411 91),Z4050,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u112 Z2051 112),Z2675⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2836,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z959,Z3791,Z959,Z959⟩,⟨Z1538,(R Z4158 u56 56),Z1538,Z1538⟩,Z2285⟩,⟨⟨Z454,(R u57 Z3124 57),Z454,Z454⟩,⟨(R u7 Z1116 7),Z3922,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1696,(R u112 Z2409 112)⟩,⟨⟨Z618,Z3413,Z618,Z618⟩,⟨(R Z1294 u58 58),Z3995,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1905,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z798 1),Z3611,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1439,Z4081,Z1439,Z1439⟩,(R u121 Z2102 121),Z2706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2753,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3666,Z854,Z854⟩,⟨(R Z1477 u125 125),(R Z4103 u100 100),(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2164 u122 122)⟩,⟨⟨(R u71 Z313 71),Z2888,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z3858,Z1002,Z1002⟩,(R u91 Z1578 91),(R Z2323 u125 125)⟩,⟨⟨Z507,(R (R (R Z3259 u123 123) u125 125) u128 128),Z507,Z507⟩,⟨Z1164,Z3945,Z1164,Z1164⟩,Z1749,(R u112 Z2466 112)⟩,⟨⟨(R u70 Z668 70),Z3472,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u91 Z1360 91),Z4018,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u70 Z1951 70),(R Z2615 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2785,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3718,Z889,Z889⟩,⟨Z1494,Z4121,Z1494,Z1494⟩,Z2200⟩,⟨⟨(R u1 Z382 1),(R u57 Z2924 57),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1048,Z3883,Z1048,Z1048⟩,Z1624,(R Z2355 u48 48)⟩,⟨⟨Z554,Z3323,Z554,Z554⟩,⟨Z1214,Z3965,Z1214,Z1214⟩,Z1803,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z706 7),Z3517,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1394,(R Z4036 u100 100),Z1394,Z1394⟩,(R u71 Z1997 71),Z2647⟩⟩,⟨⟨⟨(R Z190 u100 100),Z2806,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u91 Z929 91),Z3763,(R u91 Z929 91),(R u91 Z929 91)⟩,⟨Z1522,Z4139,Z1522,Z1522⟩,(R u112 Z2255 112)⟩,⟨⟨Z427,(R (R (R Z3101 u122 122) u123 123) u128 128),Z427,Z427⟩,⟨(R u70 Z1089 70),Z3908,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1670 65),Z2374⟩,⟨⟨Z586,Z3375,Z586,Z586⟩,⟨(R u121 Z1261 121),Z3981,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1880,(R u121 Z2532 121)⟩,⟨⟨(R Z763 u48 48),Z3570,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1415,Z4054,Z1415,Z1415⟩,(R u57 Z2070 57),Z2682⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2840,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z974,Z3805,Z974,Z974⟩,⟨(R Z1555 u27 27),(R Z4162 u56 56),(R Z1555 u27 27),(R Z1555 u27 27)⟩,Z2294⟩,⟨⟨Z463,Z3178,Z463,Z463⟩,⟨(R u7 Z1124 7),Z3928,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1707,(R u112 Z2413 112)⟩,⟨⟨(R Z627 u69 69),Z3425,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1301,Z4001,Z1301,Z1301⟩,(R u6 Z1915 6),Z2573⟩,⟨⟨(R u1 Z809 1),Z3620,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1450,(R Z4086 u56 56),Z1450,Z1450⟩,(R u121 Z2109 121),Z2719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2761,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3682,Z863,Z863⟩,⟨Z1481,(R Z4108 u100 100),Z1481,Z1481⟩,(R Z2168 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2895,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1019,Z3862,Z1019,Z1019⟩,Z1595,(R Z2327 u125 125)⟩,⟨⟨(R u91 Z519 91),(R (R Z3263 u123 123) u125 125),(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R Z1187 u56 56),Z3951,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1760,(R u112 Z2474 112)⟩,⟨⟨(R u70 Z676 70),Z3488,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4022,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u7 Z1965 7),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2790,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z3724,Z896,Z896⟩,⟨Z1508,Z4126,Z1508,Z1508⟩,Z2207⟩,⟨⟨(R u65 Z396 65),(R u57 Z2928 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1056 u69 69),Z3895,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1634,(R u112 Z2359 112)⟩,⟨⟨Z560,Z3327,Z560,Z560⟩,⟨(R u57 Z1226 57),Z3969,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1823 u44 44),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z720 71),Z3524,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u91 Z1403 91),Z4041,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u71 Z2003 71),Z2655⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2820,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z937,Z3778,Z937,Z937⟩,⟨Z1528,Z4150,Z1528,Z1528⟩,(R u112 Z2262 112)⟩,⟨⟨Z437,(R u57 Z3110 57),Z437,Z437⟩,⟨(R u70 Z1097 70),Z3914,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1679 65),Z2394⟩,⟨⟨(R Z601 u5 5),Z3382,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1274,Z3987,Z1274,Z1274⟩,Z1886,Z2548⟩,⟨⟨(R u112 Z775 112),Z3591,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1419,(R Z4059 u56 56),Z1419,Z1419⟩,(R u57 Z2078 57),Z2691⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2845,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z978,Z3816,Z978,Z978⟩,⟨Z1563,Z4166,Z1563,Z1563⟩,Z2301⟩,⟨⟨Z472,(R (R (R Z3206 u122 122) u125 125) u128 128),Z472,Z472⟩,⟨(R u71 Z1139 71),(R Z3932 u56 56),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1718,(R u112 Z2418 112)⟩,⟨⟨Z633,Z3436,Z633,Z633⟩,⟨(R Z1317 u122 122),Z4005,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1923 6),Z2586⟩,⟨⟨(R u65 Z824 65),Z3633,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1454,(R Z4090 u100 100),Z1454,Z1454⟩,Z2126,Z2724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2776 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3696,Z873,Z873⟩,⟨Z1485,(R Z4112 u100 100),Z1485,Z1485⟩,Z2183⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2904,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z3873,Z1032,Z1032⟩,(R u64 Z1607 64),Z2335⟩,⟨⟨Z530,(R u64 Z3277 64),Z530,Z530⟩,⟨Z1196,(R Z3955 u100 100),Z1196,Z1196⟩,Z1783,(R u112 Z2483 112)⟩,⟨⟨Z686,Z3500,Z686,Z686⟩,⟨Z1386,Z4027,Z1386,Z1386⟩,(R u7 Z1973 7),Z2630⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2794,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z902,Z3739,Z902,Z902⟩,⟨Z1512,Z4130,Z1512,Z1512⟩,(R Z2217 u123 123)⟩,⟨⟨(R u65 Z405 65),(R u121 Z2944 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1065 6),Z3899,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1638 u128 128),Z2363⟩,⟨⟨Z574,Z3335,Z574,Z574⟩,⟨(R u121 (R u91 Z1246 91) 121),Z3973,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1855,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z727 71),Z3547,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u91 Z1407 91),Z4045,(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R (R Z2035 u48 48) u56 56),Z2662⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z2831 u56 56),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z3784,Z951,Z951⟩,⟨Z1532,(R Z4154 u56 56),Z1532,Z1532⟩,Z2276⟩,⟨⟨Z448,(R u57 Z3117 57),Z448,Z448⟩,⟨(R u70 Z1103 70),Z3918,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1685 65),Z2399⟩,⟨⟨Z610,Z3388,Z610,Z610⟩,⟨Z1290,(R Z3991 u100 100),Z1290,Z1290⟩,Z1895,(R Z2562 u58 58)⟩,⟨⟨(R u112 Z784 112),Z3598,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1428,Z4077,Z1428,Z1428⟩,(R u121 Z2093 121),(R Z2698 u100 100)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2850,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z987,Z3830,Z987,Z987⟩,(R u91 Z1567 91),Z2306⟩,⟨⟨Z478,(R (R Z3210 u122 122) u128 128),Z478,Z478⟩,⟨(R u71 Z1148 71),Z3936,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1736,Z2422⟩,⟨⟨(R u6 Z642 6),Z3443,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1321 u122 122),Z4009,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1938 70),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z832 65),Z3652,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1459,Z4095,Z1459,Z1459⟩,(R Z2142 u58 58),Z2738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2750 u125 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z845,Z3661,Z845,Z845⟩,⟨Z1468,Z4100,Z1468,Z1468⟩,Z2156⟩,⟨⟨(R u71 Z310 71),Z2857,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z999,Z3840,Z999,Z999⟩,(R u91 Z1573 91),Z2315⟩,⟨⟨(R u91 Z503 91),(R Z3237 u59 59),(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u71 Z1156 71),Z3942,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1745 u100 100),(R u112 Z2462 112)⟩,⟨⟨(R u70 Z661 70),Z3469,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u91 Z1354 91),Z4014,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u70 Z1947 70),Z2601⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2782,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3713,Z882,Z882⟩,⟨Z1491,Z4118,Z1491,Z1491⟩,(R Z2196 u59 59)⟩,⟨⟨(R u1 Z373 1),(R Z2910 u128 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,Z3880,Z1041,Z1041⟩,Z1618,Z2348⟩,⟨⟨(R Z551 u44 44),Z3320,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1207,Z3960,Z1207,Z1207⟩,(R Z1795 u100 100),Z2488⟩,⟨⟨(R u7 Z701 7),Z3512,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1391,Z4032,Z1391,Z1391⟩,(R u71 Z1991 71),(R Z2644 u123 123)⟩⟩,⟨⟨⟨Z161,Z2802,Z161,Z161⟩,⟨Z925,Z3754,Z925,Z925⟩,⟨Z1518,(R Z4136 u56 56),Z1518,Z1518⟩,(R u112 Z2250 112)⟩,⟨⟨Z421,Z3098,Z421,Z421⟩,⟨(R u6 Z1077 6),Z3905,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1649 1),(R u112 Z2369 112)⟩,⟨⟨Z579,Z3352,Z579,Z579⟩,⟨(R u121 (R u91 Z1257 91) 121),Z3978,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R Z1874 u5 5),(R u121 Z2528 121)⟩,⟨⟨Z739,Z3566,Z739,Z739⟩,⟨Z1412,(R Z4051 u100 100),Z1412,Z1412⟩,(R Z2060 u100 100),Z2677⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2837,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z965,Z3792,Z965,Z965⟩,⟨Z1544,Z4159,Z1544,Z1544⟩,Z2287⟩,⟨⟨Z457,Z3158,Z457,Z457⟩,⟨(R u7 Z1118 7),Z3925,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1701,(R u112 Z2410 112)⟩,⟨⟨Z619,Z3415,Z619,Z619⟩,⟨(R Z1295 u58 58),Z3996,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1909 6),Z2568⟩,⟨⟨(R u1 Z802 1),Z3613,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1442,Z4083,Z1442,Z1442⟩,(R u121 Z2104 121),Z2707⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2758,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3668,Z856,Z856⟩,⟨(R Z1478 u125 125),(R Z4104 u100 100),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2165⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2889,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1003,Z3859,Z1003,Z1003⟩,(R u91 Z1579 91),Z2324⟩,⟨⟨(R u91 Z510 91),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1168,Z3946,Z1168,Z1168⟩,Z1751,(R u112 Z2468 112)⟩,⟨⟨(R u70 Z670 70),Z3473,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u91 Z1365 91),Z4019,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z1952,(R Z2616 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2786,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3719,Z892,Z892⟩,⟨Z1499,Z4122,Z1499,Z1499⟩,Z2201⟩,⟨⟨(R u1 Z383 1),(R u57 Z2925 57),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1051 u69 69),Z3884,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1625,(R u112 Z2356 112)⟩,⟨⟨Z557,Z3324,Z557,Z557⟩,⟨Z1216,Z3966,Z1216,Z1216⟩,(R Z1820 u44 44),(R u57 Z2497 57)⟩,⟨⟨Z709,Z3519,Z709,Z709⟩,⟨Z1395,Z4037,Z1395,Z1395⟩,(R u71 Z1999 71),Z2649⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2817,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z931,Z3774,Z931,Z931⟩,⟨Z1523,Z4147,Z1523,Z1523⟩,(R u112 Z2256 112)⟩,⟨⟨Z431,(R (R Z3102 u122 122) u123 123),Z431,Z431⟩,⟨(R u70 Z1091 70),Z3911,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1673 65),Z2380⟩,⟨⟨Z590,Z3376,Z590,Z590⟩,⟨Z1269,Z3982,Z1269,Z1269⟩,Z1881,Z2537⟩,⟨⟨(R u112 Z769 112),Z3581,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1416,Z4056,Z1416,Z1416⟩,(R u57 Z2072 57),Z2684⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2841,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z975,Z3806,Z975,Z975⟩,⟨(R Z1559 u27 27),(R Z4163 u56 56),(R Z1559 u27 27),(R Z1559 u27 27)⟩,Z2297⟩,⟨⟨Z466,(R Z3183 u58 58),Z466,Z466⟩,⟨(R u7 Z1126 7),Z3929,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1710,(R u112 Z2414 112)⟩,⟨⟨(R Z628 u69 69),Z3427,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1306,Z4002,Z1306,Z1306⟩,(R u6 Z1918 6),Z2579⟩,⟨⟨(R u1 Z811 1),Z3621,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1451,Z4087,Z1451,Z1451⟩,Z2112,Z2721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3689,Z866,Z866⟩,⟨Z1482,(R (R Z4109 u56 56) u100 100),Z1482,Z1482⟩,(R Z2169 u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2897,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1022,Z3863,Z1022,Z1022⟩,(R u64 Z1597 64),(R Z2328 u125 125)⟩,⟨⟨Z522,(R u64 Z3265 64),Z522,Z522⟩,⟨Z1191,Z3952,Z1191,Z1191⟩,Z1763,(R u112 Z2476 112)⟩,⟨⟨(R u70 Z677 70),Z3491,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4023,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u7 Z1967 7),Z2624⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2791,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z3733,Z897,Z897⟩,⟨Z1509,Z4127,Z1509,Z1509⟩,Z2209⟩,⟨⟨(R u65 Z399 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z3896,Z1057,Z1057⟩,(R Z1635 u128 128),Z2360⟩,⟨⟨Z562,Z3328,Z562,Z562⟩,⟨(R u57 Z1234 57),Z3970,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1824 u44 44),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z721 71),Z3533,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u91 Z1404 91),Z4042,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u71 Z2004 71),Z2656⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2821,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u91 Z939 91),Z3780,(R u91 Z939 91),(R u91 Z939 91)⟩,⟨Z1529,Z4151,Z1529,Z1529⟩,Z2265⟩,⟨⟨Z440,(R u57 Z3111 57),Z440,Z440⟩,⟨(R u70 Z1099 70),(R Z3915 u100 100),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1681 65),Z2395⟩,⟨⟨(R Z602 u5 5),Z3384,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1275,Z3988,Z1275,Z1275⟩,Z1889,Z2553⟩,⟨⟨Z777,Z3593,Z777,Z777⟩,⟨Z1420,Z4060,Z1420,Z1420⟩,(R u57 Z2080 57),(R Z2694 u100 100)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2846,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z981,Z3817,Z981,Z981⟩,⟨Z1564,Z4167,Z1564,Z1564⟩,Z2302⟩,⟨⟨Z473,(R (R (R Z3207 u122 122) u125 125) u128 128),Z473,Z473⟩,⟨(R u71 Z1142 71),Z3933,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1724,Z2419⟩,⟨⟨(R u6 Z635 6),Z3437,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1318 u122 122),Z4006,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1924 6),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z826 65),Z3641,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1455,Z4091,Z1455,Z1455⟩,(R (R Z2138 u44 44) u58 58),Z2726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2777 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3707,Z875,Z875⟩,⟨Z1486,Z4113,Z1486,Z1486⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z2906 u128 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1034,Z3874,Z1034,Z1034⟩,Z1608,Z2336⟩,⟨⟨Z533,(R u64 (R (R Z3288 u48 48) u56 56) 64),Z533,Z533⟩,⟨Z1198,(R Z3956 u100 100),Z1198,Z1198⟩,Z1784,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R u7 Z691 7),Z3501,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1387,(R Z4028 u56 56),Z1387,Z1387⟩,(R u7 Z1977 7),Z2633⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2796,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z905,Z3741,Z905,Z905⟩,⟨Z1513,Z4131,Z1513,Z1513⟩,(R Z2219 u123 123)⟩,⟨⟨(R u65 Z409 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1067 6),Z3900,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1639 u128 128),Z2365⟩,⟨⟨Z575,Z3337,Z575,Z575⟩,⟨(R u121 Z1249 121),Z3974,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1860,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z729 71),Z3550,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u91 Z1408 91),Z4046,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u112 Z2039 112),Z2663⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2833,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z953,Z3786,Z953,Z953⟩,⟨Z1533,Z4155,Z1533,Z1533⟩,Z2280⟩,⟨⟨Z450,(R u57 Z3118 57),Z450,Z450⟩,⟨Z1105,Z3919,Z1105,Z1105⟩,Z1687,Z2401⟩,⟨⟨Z612,Z3390,Z612,Z612⟩,⟨(R Z1291 u58 58),(R Z3992 u100 100),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1900 u69 69),(R Z2563 u58 58)⟩,⟨⟨Z786,Z3599,Z786,Z786⟩,⟨Z1433,(R Z4078 u100 100),Z1433,Z1433⟩,(R u121 Z2096 121),Z2700⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2853,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z988,Z3833,Z988,Z988⟩,Z1569,Z2307⟩,⟨⟨Z481,Z3211,Z481,Z481⟩,⟨(R u71 Z1150 71),Z3937,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1741 u100 100),Z2424⟩,⟨⟨(R u6 Z647 6),Z3445,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u91 Z1349 91),Z4010,(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R u70 Z1940 70),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z834 65),Z3653,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1460,Z4096,Z1460,Z1460⟩,(R (R Z2143 u44 44) u58 58),Z2742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2751 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3663,Z847,Z847⟩,⟨Z1471,Z4101,Z1471,Z1471⟩,Z2158⟩,⟨⟨(R u71 Z311 71),Z2858,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z3841,Z1000,Z1000⟩,Z1575,Z2317⟩,⟨⟨Z504,Z3257,Z504,Z504⟩,⟨Z1158,Z3943,Z1158,Z1158⟩,Z1746,(R u112 Z2463 112)⟩,⟨⟨(R u70 Z664 70),Z3470,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u91 Z1356 91),Z4015,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u70 Z1949 70),Z2604⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2783,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3715,Z884,Z884⟩,⟨Z1492,(R Z4119 u56 56),Z1492,Z1492⟩,Z2197⟩,⟨⟨(R u1 Z377 1),(R Z2911 u128 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1043,Z3881,Z1043,Z1043⟩,Z1619,(R Z2351 u48 48)⟩,⟨⟨(R Z552 u44 44),Z3321,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1210,Z3961,Z1210,Z1210⟩,(R Z1796 u100 100),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z703 7),Z3514,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1392,Z4034,Z1392,Z1392⟩,(R u71 Z1993 71),(R Z2645 u123 123)⟩⟩,⟨⟨⟨Z162,Z2804,Z162,Z162⟩,⟨(R u91 Z926 91),Z3756,(R u91 Z926 91),(R u91 Z926 91)⟩,⟨Z1519,Z4137,Z1519,Z1519⟩,Z2252⟩,⟨⟨Z424,(R (R (R Z3099 u122 122) u123 123) u128 128),Z424,Z424⟩,⟨Z1079,Z3906,Z1079,Z1079⟩,(R u1 Z1650 1),(R u112 Z2371 112)⟩,⟨⟨Z580,Z3372,Z580,Z580⟩,⟨(R u121 (R u91 Z1258 91) 121),Z3979,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R Z1875 u5 5),(R u121 Z2529 121)⟩,⟨⟨Z745,Z3568,Z745,Z745⟩,⟨Z1413,Z4052,Z1413,Z1413⟩,Z2064,Z2678⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2838,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z972,Z3801,Z972,Z972⟩,⟨Z1549,Z4160,Z1549,Z1549⟩,Z2289⟩,⟨⟨Z459,(R u64 Z3172 64),Z459,Z459⟩,⟨(R u7 Z1120 7),Z3926,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1704,(R u112 Z2411 112)⟩,⟨⟨Z622,Z3422,Z622,Z622⟩,⟨Z1296,Z3997,Z1296,Z1296⟩,(R u6 Z1912 6),Z2570⟩,⟨⟨(R u1 Z804 1),Z3617,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1445,Z4084,Z1445,Z1445⟩,(R u121 Z2106 121),Z2710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3670,Z858,Z858⟩,⟨(R Z1479 u125 125),(R Z4106 u100 100),(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2166 u122 122)⟩,⟨⟨Z315,Z2891,Z315,Z315⟩,⟨Z1004,Z3860,Z1004,Z1004⟩,Z1584,(R Z2325 u125 125)⟩,⟨⟨(R u91 Z512 91),(R (R Z3261 u125 125) u128 128),(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1174,Z3947,Z1174,Z1174⟩,Z1752,(R u112 Z2470 112)⟩,⟨⟨(R u70 Z673 70),Z3477,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R u91 Z1370 91) u123 123),(R Z4020 u100 100),(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,Z1958,(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2787,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z3721,Z894,Z894⟩,⟨Z1500,Z4123,Z1500,Z1500⟩,Z2203⟩,⟨⟨(R u1 Z386 1),(R u57 Z2926 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1053 u69 69),Z3885,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1627,(R u112 Z2357 112)⟩,⟨⟨Z558,Z3325,Z558,Z558⟩,⟨(R u57 Z1223 57),Z3967,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1821 u44 44),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z714 71),Z3521,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1400 u27 27),Z4038,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u71 Z2000 71),Z2650⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2818,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u91 Z933 91),Z3775,(R u91 Z933 91),(R u91 Z933 91)⟩,⟨Z1525,Z4148,Z1525,Z1525⟩,Z2259⟩,⟨⟨Z433,(R (R Z3104 u122 122) u128 128),Z433,Z433⟩,⟨(R u70 Z1093 70),Z3912,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1675 65),Z2382⟩,⟨⟨Z596,Z3378,Z596,Z596⟩,⟨Z1271,Z3983,Z1271,Z1271⟩,Z1883,Z2541⟩,⟨⟨Z771,Z3582,Z771,Z771⟩,⟨Z1417,Z4057,Z1417,Z1417⟩,(R u57 Z2074 57),Z2686⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2843,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z976,Z3810,Z976,Z976⟩,⟨(R u91 Z1561 91),(R Z4164 u56 56),(R u91 Z1561 91),(R u91 Z1561 91)⟩,Z2299⟩,⟨⟨Z468,Z3204,Z468,Z468⟩,⟨(R u7 Z1127 7),Z3930,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1715,(R u112 Z2415 112)⟩,⟨⟨(R Z630 u69 69),Z3432,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1307,Z4003,Z1307,Z1307⟩,(R u6 Z1920 6),Z2580⟩,⟨⟨Z814,Z3627,Z814,Z814⟩,⟨Z1452,Z4088,Z1452,Z1452⟩,Z2117,Z2722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2770,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3690,Z868,Z868⟩,⟨Z1483,(R Z4110 u100 100),Z1483,Z1483⟩,Z2170⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2898,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1025 u5 5),Z3866,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1601,Z2329⟩,⟨⟨Z527,(R u64 Z3268 64),Z527,Z527⟩,⟨Z1193,Z3953,Z1193,Z1193⟩,Z1768,(R u112 Z2479 112)⟩,⟨⟨(R u70 Z679 70),Z3495,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4025,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u7 Z1968 7),Z2626⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2792,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3735,Z898,Z898⟩,⟨Z1510,(R Z4128 u56 56),Z1510,Z1510⟩,Z2211⟩,⟨⟨(R u65 Z402 65),(R u121 Z2942 121),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1060 6),Z3897,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1636 u128 128),Z2361⟩,⟨⟨Z565,Z3331,Z565,Z565⟩,⟨(R u57 Z1235 57),(R Z3971 u56 56),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1825 u44 44),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z723 71),Z3545,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u91 Z1405 91),Z4043,(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z2005,Z2657⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2823,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u91 Z942 91),Z3782,(R u91 Z942 91),(R u91 Z942 91)⟩,⟨Z1530,Z4152,Z1530,Z1530⟩,(R u112 Z2268 112)⟩,⟨⟨Z442,(R u57 Z3112 57),Z442,Z442⟩,⟨(R u70 Z1100 70),(R Z3916 u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1682 65),Z2396⟩,⟨⟨Z607,Z3385,Z607,Z607⟩,⟨Z1277,Z3989,Z1277,Z1277⟩,Z1890,Z2557⟩,⟨⟨(R u112 Z778 112),Z3595,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1421,Z4061,Z1421,Z1421⟩,(R u57 Z2081 57),(R Z2696 u100 100)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2847,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z984,Z3823,Z984,Z984⟩,(R u91 Z1565 91),Z2303⟩,⟨⟨Z474,(R (R Z3208 u125 125) u128 128),Z474,Z474⟩,⟨(R u71 Z1144 71),Z3934,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1725,Z2420⟩,⟨⟨(R u6 Z638 6),Z3439,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1319 u122 122),(R Z4007 u56 56),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1925 6),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z828 65),Z3645,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1456,Z4092,Z1456,Z1456⟩,(R (R Z2140 u44 44) u58 58),Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2779 u56 56),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3708,Z876,Z876⟩,⟨Z1487,Z4114,Z1487,Z1487⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z2907 u128 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1035,Z3875,Z1035,Z1035⟩,Z1614,Z2337⟩,⟨⟨Z535,Z3317,Z535,Z535⟩,⟨Z1200,Z3957,Z1200,Z1200⟩,Z1786,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u7 Z694 7),Z3503,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1388,Z4029,Z1388,Z1388⟩,(R u7 Z1978 7),Z2636⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2797,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z919 u27 27),Z3743,(R Z919 u27 27),(R Z919 u27 27)⟩,⟨Z1514,Z4133,Z1514,Z1514⟩,(R Z2220 u123 123)⟩,⟨⟨(R u65 Z411 65),Z3052,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1073 6),Z3901,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1640,(R u112 Z2366 112)⟩,⟨⟨Z576,Z3339,Z576,Z576⟩,⟨(R u121 Z1251 121),Z3975,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1863,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z730 71),Z3560,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u91 Z1409 91),Z4047,(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2040,Z2667⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2834,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z954,Z3787,Z954,Z954⟩,⟨Z1534,Z4156,Z1534,Z1534⟩,Z2281⟩,⟨⟨Z451,(R u57 Z3122 57),Z451,Z451⟩,⟨Z1110,Z3920,Z1110,Z1110⟩,Z1693,(R Z2404 u48 48)⟩,⟨⟨Z613,Z3408,Z613,Z613⟩,⟨(R Z1292 u58 58),Z3993,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1901 u69 69),(R Z2565 u58 58)⟩,⟨⟨Z792,Z3602,Z792,Z792⟩,⟨Z1434,Z4079,Z1434,Z1434⟩,(R u121 Z2098 121),Z2703⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2854,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z990,Z3835,Z990,Z990⟩,Z1570,Z2309⟩,⟨⟨Z487,(R u64 Z3219 64),Z487,Z487⟩,⟨(R u71 Z1152 71),Z3938,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1742 u100 100),Z2425⟩,⟨⟨(R u6 Z650 6),Z3446,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u91 Z1350 91),Z4011,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u70 Z1941 70),Z2594⟩,⟨⟨(R u65 Z835 65),Z3656,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1462,Z4097,Z1462,Z1462⟩,Z2145,Z2745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
