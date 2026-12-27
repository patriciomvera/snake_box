import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2457890 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15906676941) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 3522875) (lf 55528894341157) (lf 55528894341157)) (node (lf 102816351084699) (lf 102266795671606) (lf 102816351084699) (lf 102816351084699)) (lf 6376054855)) (node (node (lf 647199) (lf 1666398938913718322) (lf 647199) (lf 647199)) (node (lf 8560118009301034107016) (lf 3457383) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12819308721) (lf 139654620758136) (lf 12819308721) (lf 12819308721)) (lf 139103322218709)) (node (node (lf 84023517438318590189256710) (lf 14093884496544365527102) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040583343) (lf 12080685108) (lf 16040583343) (lf 16040583343)) (lf 15503777987) (lf 15772459235)) (node (node (lf 12684894365) (lf 3260685) (lf 12684894365) (lf 12684894365)) (node (lf 105015642742935) (lf 12080783412) (lf 105015642742935) (lf 105015642742935)) (lf 7449862223) (lf 16712016103))) (node (node (node (lf 1335443) (lf 13503584176538449985582) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 3211591) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685107381) (lf 126456320278586) (lf 12685107381) (lf 12685107381)) (lf 1549291054145634328)) (node (node (lf 663569) (lf 8658034793) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 3309935) (lf 129204361715875) (lf 129204361715875)) (lf 1153025970829459616) (lf 69825364451415)) (node (node (lf 84626873552489231146975240) (lf 2105473) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3557187619) (lf 15436128358) (lf 3557187619) (lf 3557187619)) (lf 1663051) (lf 13134568226422340206628)) (node (node (lf 10805829783) (lf 3490073) (lf 10805829783) (lf 10805829783)) (node (lf 66524279136281) (lf 15436226662) (lf 66524279136281) (lf 66524279136281)) (lf 14027448525) (lf 1925227))) (node (node (node (lf 581639) (lf 140203773452463) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 3359063) (lf 127005338443943) (lf 127005338443943)) (node (lf 9298010295745849426076) (lf 15301640278) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 121510733373595)) (node (node (lf 10403111059) (lf 8523833451) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 3539321) (lf 7315365933) (lf 7315365933)) (lf 14161584323) (lf 1144037465621381278)) (node (node (lf 1269787) (lf 17249050873) (lf 1269787) (lf 1269787)) (node (lf 6863008549520194945170) (lf 11275395112) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 981897982156300482) (lf 61029942616103)) (node (node (lf 10805829785) (lf 3375401) (lf 10805829785) (lf 10805829785)) (node (lf 136901614297241) (lf 123155503644696) (lf 136901614297241) (lf 136901614297241)) (lf 5839151123) (lf 131407546245291))) (node (node (node (lf 1286289) (lf 15906513073) (lf 1286289) (lf 1286289)) (node (lf 89464347790445215167578120) (lf 3375457) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 12819292319) (lf 136354475212896) (lf 12819292319) (lf 12819292319)) (lf 68725987057749)) (node (node (lf 117108525670547) (lf 14020102025498287898684) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 3539327) (lf 7449485359) (lf 7449485359)) (lf 15369543875) (lf 1153045214564941984)) (node (node (lf 837756402579759250) (lf 3326211) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447573) (lf 15301927012) (lf 103916265447573) (lf 103916265447573)) (lf 14027432133) (lf 8781695141208057757862)) (node (node (lf 11476967587) (lf 3391797) (lf 11476967587) (lf 11476967587)) (node (lf 33539064487979) (lf 128654135607336) (lf 33539064487979) (lf 33539064487979)) (lf 6241820741) (lf 68726792478797)))) (node (node (node (node (lf 286727) (lf 139104127590605) (lf 286727) (lf 286727)) (node (lf 99517145063587) (lf 3162431) (lf 99517145063587) (lf 99517145063587)) (node (lf 846779546229620890) (lf 123157516910646) (lf 846779546229620890) (lf 846779546229620890)) (lf 47834326425623)) (node (node (lf 1695889) (lf 1859795) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 3211625) (lf 58827831894059) (lf 58827831894059)) (lf 17248542897) (lf 139103053717709)) (node (node (lf 100615985488019) (lf 141304358887647) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702701) (lf 12483338298) (lf 11879702701) (lf 11879702701)) (lf 14027382981) (lf 15504007363)) (node (node (lf 14832607389) (lf 3211535) (lf 14832607389) (lf 14832607389)) (node (lf 7010591510958326464662) (lf 12483436602) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14966989007) (lf 136904835915945))) (node (node (node (lf 1089541) (lf 16040943791) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 3293515) (lf 56627600613411) (lf 56627600613411)) (node (lf 103916399665325) (lf 139650460008506) (lf 103916399665325) (lf 103916399665325)) (lf 51133398278219)) (node (node (lf 1712273) (lf 141303956300009) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 3391859) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1597507) (lf 69825364418591)) (node (node (lf 88520954929289) (lf 70926889590881) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691405331) (lf 16644087928) (lf 3691405331) (lf 3691405331)) (lf 58829979607107) (lf 128108474425541)) (node (node (lf 12819095707) (lf 3277083) (lf 12819095707) (lf 12819095707)) (node (lf 66524279021593) (lf 16644186232) (lf 66524279021593) (lf 66524279021593)) (lf 15101206735) (lf 59930565173323))) (node (node (node (lf 1630343) (lf 16040960209) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 3490135) (lf 127005875298467) (lf 127005875298467)) (node (lf 69823216705591) (lf 16912449622) (lf 69823216705591) (lf 69823216705591)) (lf 999920078253801626)) (node (node (lf 1220629) (lf 8255266875) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 3391869) (lf 15906218155) (lf 15906218155)) (lf 15235342531) (lf 6510338129)) (node (node (lf 50031738707987) (lf 17249050849) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339638579221) (lf 12214919222) (lf 31339638579221) (lf 31339638579221)) (lf 5436448843) (lf 61029808136231)) (node (node (lf 123705863938201) (lf 3162411) (lf 123705863938201) (lf 123705863938201)) (node (lf 101716973658265) (lf 136349643374616) (lf 101716973658265) (lf 101716973658265)) (lf 14698586323) (lf 131407411962059))) (node (node (node (lf 1417349) (lf 1153052362330144976) (lf 1417349) (lf 1417349)) (node (lf 97318121824421) (lf 3514795) (lf 97318121824421) (lf 97318121824421)) (node (lf 105015911309487) (lf 128658162139236) (lf 105015911309487) (lf 105015911309487)) (lf 68725718556701)) (node (node (lf 117110136316053) (lf 140754468831420) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 3342721) (lf 4228243495) (lf 4228243495)) (lf 14295867589) (lf 1859683)) (node (node (lf 4093878299) (lf 3482023) (lf 4093878299) (lf 4093878299)) (node (lf 828761849185206420) (lf 15704580202) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906480325) (lf 1908841)) (node (node (lf 12013854883) (lf 3522869) (lf 12013854883) (lf 12013854883)) (node (lf 94905178124558541550665770) (lf 100067638165556) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 12544200348022960848916) (lf 13429720636300764741676)))) (node (node (node (node (lf 548899) (lf 69826438324327) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 3350935) (lf 125906229436579) (lf 125906229436579)) (node (lf 33539064504349) (lf 136351656640566) (lf 33539064504349) (lf 33539064504349)) (lf 5839167513)) (node (node (lf 1433759) (lf 17114800375) (lf 1433759) (lf 1433759)) (node (lf 10994736881380318609451) (lf 3391851) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 17248526521) (lf 9298154428528259072156)) (node (node (lf 819742003734659206) (lf 140204310388927) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1450159) (lf 1089622) (lf 1450159) (lf 1450159)) (lf 15638077637) (lf 8634112179769926238370)) (node (node (lf 6375612447) (lf 3326223) (lf 6375612447) (lf 6375612447)) (node (lf 9076653869361651826838) (lf 1187926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040714443) (lf 15638241449))) (node (node (node (lf 565253) (lf 17114718415) (lf 565253) (lf 565253)) (node (lf 56628540137507) (lf 3178833) (lf 56628540137507) (lf 56628540137507)) (node (lf 139100906021021) (lf 125358553464916) (lf 139100906021021) (lf 139100906021021)) (lf 104576584825608357357961290)) (node (node (lf 5570207763) (lf 140754200477880) (lf 5570207763) (lf 5570207763)) (node (lf 3288703019) (lf 3539315) (lf 3288703019) (lf 3288703019)) (lf 5033746499) (lf 123710025195679)) (node (node (lf 101715631349909) (lf 141304359002337) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550840499) (lf 17046741118) (lf 12550840499) (lf 12550840499)) (lf 129206509478091) (lf 130307497435301)) (node (node (lf 14966841503) (lf 3391779) (lf 14966841503) (lf 14966841503)) (node (lf 101717107974313) (lf 17046839422) (lf 101717107974313) (lf 101717107974313)) (lf 1843409) (lf 58830516477995))) (node (node (node (lf 6198790635083801870468) (lf 16040927409) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322021408760414342) (lf 3391835) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216672799) (lf 126458467762266) (lf 69823216672799) (lf 69823216672799)) (lf 53332555817045)) (node (node (lf 29139004497941) (lf 70926889492541) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 3506557) (lf 12684992677) (lf 12684992677)) (lf 55530505150531) (lf 123710025212113)) (node (node (lf 120407194837147) (lf 2105569) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538930286629) (lf 14228185172) (lf 33538930286629) (lf 33538930286629)) (lf 6241755205) (lf 13208364209916567142438)) (node (node (lf 1335331) (lf 3309867) (lf 1335331) (lf 1335331)) (node (lf 16711622825) (lf 100066832859176) (lf 16711622825) (lf 16711622825)) (lf 14698569875) (lf 1071986469458690218))) (node (node (node (lf 1679533) (lf 1153052362061512880) (lf 1679533) (lf 1679533)) (node (lf 97318121824393) (lf 3391845) (lf 97318121824393) (lf 97318121824393)) (node (lf 140200551866527) (lf 128658296356966) (lf 140200551866527) (lf 140200551866527)) (lf 139103322218715)) (node (node (lf 7822230220957683957892) (lf 1153060608667254972) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 139269) (lf 11879702695) (lf 11879702695)) (lf 8412670172895966150788) (lf 6778806307)) (node (node (lf 4093878293) (lf 3178761) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835947558) (lf 16912539772) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436465227) (lf 66527500738601)) (node (node (lf 8338730055520019054755) (lf 3473719) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105016045559987) (lf 119858847760436) (lf 105016045559987) (lf 105016045559987)) (lf 121510330671253) (lf 15906726093)))) (node (node (node (node (lf 1597573) (lf 69826438324271) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 3195205) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570810925) (lf 12482953274) (lf 68723570810925) (lf 68723570810925)) (lf 8120967253)) (node (node (lf 1187857) (lf 17114783927) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 3309933) (lf 102815948431523) (lf 102815948431523)) (lf 12416589985) (lf 69825498701915)) (node (node (lf 1677910025) (lf 1153061708850118846) (lf 1677910025) (lf 1677910025)) (node (lf 1450153) (lf 15033475168) (lf 1450153) (lf 1450153)) (lf 1044949476048404616) (lf 55531981545509)) (node (node (lf 4228112407) (lf 3227925) (lf 4228112407) (lf 4228112407)) (node (lf 31339772813337) (lf 15033573472) (lf 31339772813337) (lf 31339772813337)) (lf 8781650092566125297862) (lf 2040041))) (node (node (node (lf 1613957) (lf 131407411994799) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 3391829) (lf 96218610196643) (lf 96218610196643)) (node (lf 16980091053) (lf 138552693194836) (lf 16980091053) (lf 16980091053)) (lf 104576584825607806998102042)) (node (node (lf 82814444134824463330082835) (lf 8523849851) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094042157) (lf 3424633) (lf 4094042157) (lf 4094042157)) (lf 6644392003) (lf 140202699612319)) (node (node (lf 828750302635278484) (lf 17249067257) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12282388643) (lf 1187975) (lf 12282388643) (lf 12282388643)) (lf 120410416439491) (lf 1062975421309026468)) (node (node (lf 53328528777241) (lf 3227941) (lf 53328528777241) (lf 53328528777241)) (node (lf 12416639129) (lf 102264782405656) (lf 12416639129) (lf 12416639129)) (lf 5704933443) (lf 109412288176133265261412394))) (node (node (node (lf 368669) (lf 15906709713) (lf 368669) (lf 368669)) (node (lf 31338833174565) (lf 3277149) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819325103) (lf 139652607492186) (lf 12819325103) (lf 12819325103)) (lf 68725718605909)) (node (node (lf 86321931657363) (lf 14020102025499227553852) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 3408255) (lf 1433647) (lf 1433647)) (lf 11953940561512599404548) (lf 141302345490593)) (node (node (lf 102815008776339) (lf 3219847) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363446580124630417428) (lf 14630838362) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432139) (lf 131407143297191)) (node (node (lf 2886000675) (lf 3260721) (lf 2886000675) (lf 2886000675)) (node (lf 1531963) (lf 119858042454056) (lf 1531963) (lf 1531963)) (lf 5704933397) (lf 1941613))) (node (node (node (lf 647185) (lf 1007667) (lf 647185) (lf 647185)) (node (lf 8560118009301034123428) (lf 3539301) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12819341497) (lf 136355146301546) (lf 12819341497) (lf 12819341497)) (lf 121510733455517)) (node (node (lf 47832447000599) (lf 69826438225983) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226795) (lf 10201636888) (lf 12819226795) (lf 12819226795)) (lf 12027664488512300269574) (lf 7181459523)) (node (node (lf 10537361557) (lf 3293449) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579116744491030) (lf 10201735192) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6375989323) (lf 15638257893)) (node (node (lf 55528894275619) (lf 3359035) (lf 55528894275619) (lf 55528894275619)) (node (lf 103916399583387) (lf 128654940913716) (lf 103916399583387) (lf 103916399583387)) (lf 117112082825364) (lf 130307900350637))))) (node (node (node (node (node (lf 286725) (lf 15906676909) (lf 286725) (lf 286725)) (node (lf 88253503491431971867082756) (lf 3178813) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 855787295844221098) (lf 116560447045686) (lf 855787295844221098) (lf 855787295844221098)) (lf 6376054807)) (node (node (lf 9961593105864873607174) (lf 2023651) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 3506535) (lf 1400875) (lf 1400875)) (node (lf 12819308705) (lf 139654889193596) (lf 12819308705) (lf 12819308705)) (lf 123709890928797)) (node (node (lf 87421443301523) (lf 141304358953199) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 12214255621) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15503843527) (lf 15369789635)) (node (node (lf 14832378013) (lf 3293453) (lf 14832378013) (lf 14832378013)) (node (lf 135802505322663) (lf 12214255633) (lf 135802505322663) (lf 135802505322663)) (lf 100949364644900102929465414) (lf 1908967))) (node (node (node (lf 1597587) (lf 16040943847) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855876) (lf 3227975) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12685107373) (lf 128655343566906) (lf 12685107373) (lf 12685107373)) (lf 1794139)) (node (node (lf 1187977) (lf 70926621024313) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 3342703) (lf 129205167055019) (lf 129205167055019)) (lf 1153025970829394080) (lf 69825364451407)) (node (node (lf 88520954929301) (lf 70927023841401) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187603) (lf 15704342533) (lf 3557187603) (lf 3557187603)) (lf 58829040083011) (lf 13134550210374361710628)) (node (node (lf 12819112095) (lf 3162395) (lf 12819112095) (lf 12819112095)) (node (lf 31339638497305) (lf 15704342545) (lf 31339638497305) (lf 31339638497305)) (lf 14027448525) (lf 61030211084387))) (node (node (node (lf 1122439) (lf 9372022478413690945710) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 3408215) (lf 127005875314855) (lf 127005875314855)) (node (lf 1564735) (lf 15435874390) (lf 1564735) (lf 1564735)) (lf 122610245001371)) (node (node (lf 14161207443) (lf 8523833435) (lf 14161207443) (lf 14161207443)) (node (lf 11879686315) (lf 3187075) (lf 11879686315) (lf 11879686315)) (lf 15235326147) (lf 1144036915530023070)) (node (node (lf 32437673631771) (lf 17249050873) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482805) (lf 12080021511) (lf 1482805) (lf 1482805)) (lf 1053955576194228418) (lf 61029808365639)) (node (node (lf 123705863954585) (lf 3408169) (lf 123705863954585) (lf 123705863954585)) (node (lf 12416622761) (lf 125354526933016) (lf 12416622761) (lf 12416622761)) (lf 6107586627) (lf 130307900334283))) (node (node (node (lf 1417361) (lf 17248886993) (lf 1417361) (lf 1417361)) (node (lf 89464347826474012186542088) (lf 3408225) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 17114325175) (lf 138553498501216) (lf 17114325175) (lf 17114325175)) (lf 68725987057741)) (node (node (lf 117110136283283) (lf 141304224653533) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 3178881) (lf 3154468903) (lf 3154468903)) (lf 117111747289283) (lf 9445746397716005126304)) (node (node (lf 981871590655615122) (lf 3350935) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996881045) (lf 15435874311) (lf 103915996881045) (lf 103915996881045)) (lf 14832771277) (lf 9076843046387410583718)) (node (node (lf 12013838499) (lf 3424565) (lf 12013838499) (lf 12013838499)) (node (lf 34638576115755) (lf 136350717116456) (lf 34638576115755) (lf 34638576115755)) (lf 6241820693) (lf 68726792478765)))) (node (node (node (node (lf 548871) (lf 139104127590573) (lf 548871) (lf 548871)) (node (lf 125905424130211) (lf 3244351) (lf 125905424130211) (lf 125905424130211)) (node (lf 855786745484361882) (lf 125356540198966) (lf 855786745484361882) (lf 855786745484361882)) (lf 12617996332616565440534)) (node (node (lf 1302663) (lf 1859763) (lf 1302663) (lf 1302663)) (node (lf 58827831861283) (lf 3228009) (lf 58827831861283) (lf 58827831861283)) (lf 17248542881) (lf 139103053717661)) (node (node (lf 711652314142883974) (lf 141304358887615) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702701) (lf 14227767301) (lf 11879702701) (lf 11879702701)) (lf 15637995717) (lf 15504007331)) (node (node (lf 8117414157133615939732) (lf 3244303) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9076653869361651925158) (lf 14227767313) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040730831) (lf 15638257833))) (node (node (node (lf 73733) (lf 17114718439) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 3342667) (lf 30239724216359) (lf 30239724216359)) (node (lf 103916399665309) (lf 14227783764) (lf 103916399665309) (lf 103916399665309)) (lf 51133398278171)) (node (node (lf 1204243) (lf 136905775456441) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 3424627) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 4765294659) (lf 105784551419033653416149022)) (node (node (lf 101715631349911) (lf 1729453183866994784) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959840803) (lf 16912449541) (lf 3959840803) (lf 3959840803)) (lf 12175256455500821782594) (lf 125909316706469)) (node (node (lf 14966579355) (lf 3178785) (lf 14966579355) (lf 14966579355)) (node (lf 11511308765289750265880) (lf 16912449553) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 15101206733) (lf 59930565173291))) (node (node (node (lf 1122313) (lf 16040960177) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 3539287) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216705583) (lf 17046683734) (lf 69823216705583) (lf 69823216705583)) (lf 990912328639266970)) (node (node (lf 29138736029715) (lf 8255135803) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 3416479) (lf 11879686309) (lf 11879686309)) (lf 14161633475) (lf 6510321745)) (node (node (lf 10404224882845128286226) (lf 17249018081) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834789) (lf 12482723847) (lf 33538661834789) (lf 33538661834789)) (lf 5167996997) (lf 13208364209916567371846)) (node (node (lf 15100813469) (lf 3195179) (lf 15100813469) (lf 15100813469)) (node (lf 136901614280873) (lf 138548666662936) (lf 136901614280873) (lf 136901614280873)) (lf 14295916739) (lf 131407411765419))) (node (node (node (lf 1679493) (lf 1153052362330144944) (lf 1679493) (lf 1679493)) (node (lf 101716168335525) (lf 3195235) (lf 101716168335525) (lf 101716168335525)) (node (lf 105015911309471) (lf 136354743648356) (lf 105015911309471) (lf 105015911309471)) (lf 105180088500219139439820828)) (node (node (lf 117110136348821) (lf 140754468700348) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 57349) (lf 7449468967) (lf 7449468967)) (lf 15369609413) (lf 6913040483)) (node (node (lf 6241361947) (lf 3514795) (lf 6241361947) (lf 6241361947)) (node (lf 846776247694688404) (lf 16643981319) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906611405) (lf 66527500755045)) (node (node (lf 15235080355) (lf 3359031) (lf 15235080355) (lf 15235080355)) (node (lf 94905178124558541550665754) (lf 102266661453876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 121510330785989) (lf 13429788191944845393964)))) (node (node (node (node (lf 9518817198302440767492) (lf 61030076833871) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 3547567) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570860085) (lf 138550679928886) (lf 68723570860085) (lf 68723570860085)) (lf 8120967255)) (node (node (lf 1695903) (lf 16712130791) (lf 1695903) (lf 1695903)) (node (lf 96218878664867) (lf 3441003) (lf 96218878664867) (lf 96218878664867)) (lf 12685025441) (lf 9298167940976408625308)) (node (node (lf 1253401) (lf 140204310257855) (lf 1253401) (lf 1253401)) (node (lf 11879686313) (lf 14630469637) (lf 11879686313) (lf 11879686313)) (lf 15637979273) (lf 1876069)) (node (node (lf 2080595991) (lf 3522835) (lf 2080595991) (lf 2080595991)) (node (lf 9076653868811560468630) (lf 14630469649) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14966972615) (lf 16712016101))) (node (node (node (lf 1122437) (lf 17114718383) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 3211601) (lf 56628540203047) (lf 56628540203047)) (node (lf 12685058221) (lf 126458065109076) (lf 12685058221) (lf 12685058221)) (lf 104576584825608357357961242)) (node (node (lf 1812127763) (lf 136905708339384) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 3252619) (lf 3020251173) (lf 3020251173)) (lf 5570617411) (lf 140202833862863)) (node (node (lf 101715094446217) (lf 17249067261) (lf 101715094446217) (lf 101715094446217)) (node (lf 12148170915) (lf 139271) (lf 12148170915) (lf 12148170915)) (lf 120410282221763) (lf 1062977070778040516)) (node (node (lf 8191210140627843104918) (lf 3457315) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107974297) (lf 92369177608216) (lf 101717107974297) (lf 101717107974297)) (lf 1728595) (lf 109412288176133265261609034))) (node (node (node (lf 237585) (lf 17248936145) (lf 237585) (lf 237585)) (node (lf 8486322024707362447494) (lf 3440987) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 11732412989545260630046) (lf 128657491050586) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 68725987057755)) (node (node (lf 46732801155093) (lf 70926889361469) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 3539325) (lf 15906218149) (lf 15906218149)) (lf 55531042021443) (lf 141302345490653)) (node (node (lf 102814874558611) (lf 3162371) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661720085) (lf 704519) (lf 33538661720085) (lf 33538661720085)) (lf 7315497029) (lf 13208364209366475784230)) (node (node (lf 2617548835) (lf 3178801) (lf 2617548835) (lf 2617548835)) (node (lf 16711622809) (lf 102265856147496) (lf 16711622809) (lf 16711622809)) (lf 981901281160872082) (lf 1071986469458493610))) (node (node (node (lf 918828892453732484) (lf 1153051262549885104) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160359) (lf 3424613) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200551833775) (lf 136354877866086) (lf 140200551833775) (lf 140200551833775)) (lf 123709890977949)) (node (node (lf 1237015) (lf 2089087) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 1089553) (lf 12819243183) (lf 12819243183)) (lf 1630279) (lf 7181492323)) (node (node (lf 6241361941) (lf 3211529) (lf 6241361941) (lf 6241361941)) (node (lf 11437260579666835947542) (lf 17046683655) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6376005711) (lf 1621361843598311524)) (node (node (lf 1351717) (lf 3522871) (lf 1351717) (lf 1351717)) (node (lf 105016045559979) (lf 123157382692916) (lf 105016045559979) (lf 105016045559979)) (lf 120960574963908) (lf 15906726061)))) (node (node (node (node (lf 1204359) (lf 69826438291535) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 3227973) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723570810909) (lf 119859250413626) (lf 68723570810909) (lf 68723570810909)) (lf 6510256153)) (node (node (lf 139273) (lf 16577781943) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 3342701) (lf 129204227498147) (lf 129204227498147)) (lf 17248428193) (lf 69825498701911)) (node (node (lf 2214797333) (lf 1153061708849987774) (lf 2214797333) (lf 2214797333)) (node (lf 1466419) (lf 15301640197) (lf 1466419) (lf 1466419)) (lf 127556637982856) (lf 59930430971941)) (node (node (lf 6375596055) (lf 3277077) (lf 6375596055) (lf 6375596055)) (node (lf 66524279136309) (lf 15301640209) (lf 66524279136309) (lf 66524279136309)) (lf 1712209) (lf 16712016041))) (node (node (node (lf 73735) (lf 140203773485263) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 3424597) (lf 100616656707747) (lf 100616656707747)) (node (lf 16980091037) (lf 139652204838996) (lf 16980091037) (lf 16980091037)) (lf 122610379350227)) (node (node (lf 10134659219) (lf 8389615723) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 3449251) (lf 7315267629) (lf 7315267629)) (lf 97322144410151951708749891) (lf 1144037465621479630)) (node (node (lf 828746454143238280) (lf 17249067233) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12282388627) (lf 10200743943) (lf 12282388627) (lf 12282388627)) (lf 129206509461699) (lf 1062977070777794724)) (node (node (lf 10625473221738958618640) (lf 3211559) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 16711622839) (lf 116558433779736) (lf 16711622839) (lf 16711622839)) (lf 5704933395) (lf 109412288167125515646877738))) (node (node (node (lf 630813) (lf 15906709681) (lf 630813) (lf 630813)) (node (lf 57727112241189) (lf 3277151) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819325087) (lf 125359358771296) (lf 12819325087) (lf 12819325087)) (lf 51133398294557)) (node (node (lf 99516071190675) (lf 14020102025499227422780) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 3441023) (lf 3288719403) (lf 3288719403)) (lf 11953940565910645915652) (lf 123709890896033)) (node (node (lf 120407194820755) (lf 3227907) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464594523139899412) (lf 15033171975) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13758980293) (lf 135805189808295)) (node (node (lf 6644129827) (lf 3309873) (lf 6644129827) (lf 6644129827)) (node (lf 34638710399027) (lf 123156577386536) (lf 34638710399027) (lf 34638710399027)) (lf 51132995625029) (lf 68726792478821))) (node (node (node (lf 253959) (lf 811091) (lf 253959) (lf 253959)) (node (lf 8560081976655523119240) (lf 3359079) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12819341489) (lf 138554169589866) (lf 12819341489) (lf 12819341489)) (lf 139103053766861)) (node (node (lf 47832446984211) (lf 14093889002893577404510) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452267) (lf 11274616837) (lf 16040452267) (lf 16040452267)) (lf 12027736546106338197510) (lf 7181459491)) (node (node (lf 12684861595) (lf 3178765) (lf 12684861595) (lf 12684861595)) (node (lf 105015777091735) (lf 11274616849) (lf 105015777091735) (lf 105015777091735)) (lf 7449731147) (lf 136904835916005)) (node (node (lf 29140078370853) (lf 3391803) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015911276715) (lf 136351522422836) (lf 105015911276715) (lf 105015911276715)) (lf 990909030104334484) (lf 139104127639757))))) (node (node (node (node (node (lf 548869) (lf 16980484301) (lf 548869) (lf 548869)) (node (lf 88255274378863047984037892) (lf 3277117) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 855787295844221082) (lf 12214517814) (lf 855787295844221082) (lf 855787295844221082)) (lf 5839052823)) (node (node (lf 1302673) (lf 2023635) (lf 1302673) (lf 1302673)) (node (lf 32438747504683) (lf 3539303) (lf 32438747504683) (lf 32438747504683)) (lf 17248542905) (lf 139103322218701)) (node (node (lf 100615582834835) (lf 141304358953183) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450033) (lf 12214902838) (lf 1450033) (lf 1450033)) (lf 127007486173379) (lf 15369789603)) (node (node (lf 12684861589) (lf 3326221) (lf 12684861589) (lf 12684861589)) (node (lf 135802505322647) (lf 12215001142) (lf 135802505322647) (lf 135802505322647)) (lf 14027448523) (lf 15638257833))) (node (node (node (lf 1597603) (lf 17114718443) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 3162443) (lf 1368103) (lf 1368103)) (node (lf 12685107357) (lf 136351925076026) (lf 12685107357) (lf 12685107357)) (lf 52233044189259)) (node (node (lf 1319057) (lf 8658034745) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 3482023) (lf 129205167022243) (lf 129205167022243)) (lf 1153025970560958624) (lf 69825364451359)) (node (node (lf 84122774184073) (lf 70927023841377) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959873587) (lf 15704563818) (lf 3959873587) (lf 3959873587)) (lf 58829979623499) (lf 13134568224772871192612)) (node (node (lf 14966595743) (lf 3195163) (lf 14966595743) (lf 14966595743)) (node (lf 66524279119913) (lf 15704662122) (lf 66524279119913) (lf 66524279119913)) (lf 15101206735) (lf 61030211084363))) (node (node (node (lf 1237127) (lf 16040960233) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 3424599) (lf 100617059360931) (lf 100617059360931)) (node (lf 34638576148527) (lf 15704342614) (lf 34638576148527) (lf 34638576148527)) (lf 999920078253867210)) (node (node (lf 14161240211) (lf 8523833403) (lf 14161240211) (lf 14161240211)) (node (lf 11611234469) (lf 3219847) (lf 11611234469) (lf 11611234469)) (lf 13624729795) (lf 1843297)) (node (node (lf 50031738724379) (lf 17249050849) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538930286643) (lf 12080701492) (lf 33538930286643) (lf 33538930286643)) (lf 1053962173398212802) (lf 61029808365607)) (node (node (lf 15100813471) (lf 3457321) (lf 15100813471) (lf 15100813471)) (node (lf 12416622745) (lf 126454038577176) (lf 12416622745) (lf 12416622745)) (lf 6107586579) (lf 130307900334251))) (node (node (node (lf 1679505) (lf 17248886961) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582280) (lf 3440993) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 17114325167) (lf 139653010145376) (lf 17114325167) (lf 17114325167)) (lf 68725987057693)) (node (node (lf 99516339658901) (lf 139104127525053) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 3211649) (lf 4228243499) (lf 4228243499)) (lf 125907840311491) (lf 1153045214564843680)) (node (node (lf 1286173) (lf 3416479) (lf 1286173) (lf 1286173)) (node (lf 846777897163571364) (lf 15436144742) (lf 846777897163571364) (lf 846777897163571364)) (lf 15906513101) (lf 9076870068535266164902)) (node (node (lf 15235063971) (lf 3473717) (lf 15235063971) (lf 15235063971)) (node (lf 34638576115739) (lf 138549740404776) (lf 34638576115739) (lf 34638576115739)) (lf 5704818709) (lf 68726792429645)))) (node (node (node (node (lf 286739) (lf 9298226494919463764140) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 3277119) (lf 99517413499043) (lf 99517413499043)) (node (lf 1548349) (lf 126456051843126) (lf 1548349) (lf 1548349)) (lf 6510272597)) (node (node (lf 1433735) (lf 1728691) (lf 1433735) (lf 1433735)) (node (lf 10994520702001000833058) (lf 3309929) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12685090993) (lf 8265136760400524181660)) (node (node (lf 819738705199775878) (lf 141304358756543) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11879702697) (lf 14228168788) (lf 11879702697) (lf 11879702697)) (lf 13356277897) (lf 15772442819)) (node (node (lf 1302559) (lf 3260687) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925142) (lf 14228267092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13893198023) (lf 16712016101))) (node (node (node (lf 172037) (lf 16040911055) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 3457357) (lf 56628003282983) (lf 56628003282983)) (node (lf 139100906021045) (lf 119860995244116) (lf 139100906021045) (lf 139100906021045)) (lf 52232909905995)) (node (node (lf 1543675923) (lf 140754200477928) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422562) (lf 3473779) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5033730115) (lf 123710025195727)) (node (node (lf 101715094462601) (lf 1729453183732744288) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959840787) (lf 16912523388) (lf 3959840787) (lf 3959840787)) (lf 12175328513094859710530) (lf 130307766132933)) (node (node (lf 12819095703) (lf 3211553) (lf 12819095703) (lf 12819095703)) (node (lf 11511308765289616048152) (lf 16912621692) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1712333) (lf 61030076801099))) (node (node (node (lf 9739988966106397196292) (lf 17248936169) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6715398561535624495238) (lf 3342681) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823216705567) (lf 123159932829786) (lf 69823216705567) (lf 69823216705567)) (lf 999919527894007962)) (node (node (lf 29139004465171) (lf 2072701) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685025453) (lf 3441021) (lf 12685025453) (lf 12685025453)) (lf 8338874188302428700867) (lf 6510321697)) (node (node (lf 10404368998033204142098) (lf 2105593) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661834773) (lf 12483354682) (lf 33538661834773) (lf 33538661834773)) (lf 6241755211) (lf 13208364209916567371814)) (node (node (lf 15100813465) (lf 3244331) (lf 15100813465) (lf 15100813465)) (node (lf 136901614280857) (lf 139648178307096) (lf 136901614280857) (lf 136901614280857)) (lf 14295916691) (lf 129207851638955))) (node (node (node (lf 1417373) (lf 1071986469257216176) (lf 1417373) (lf 1417373)) (node (lf 92919941079177) (lf 3309923) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551866551) (lf 138553766936676) (lf 140200551866551) (lf 140200551866551)) (lf 123709890978005)) (node (node (lf 6641530511650192507012) (lf 1153060608667254972) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 1089543) (lf 7449600047) (lf 7449600047)) (lf 15369674949) (lf 7181475939)) (node (node (lf 2214830101) (lf 3547567) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163456660) (lf 16644104312) (lf 846777897163456660) (lf 846777897163456660)) (lf 8707854109071898132676) (lf 57731273498665)) (node (node (lf 12013887651) (lf 3408183) (lf 12013887651) (lf 12013887651)) (node (lf 94905178115550791936065562) (lf 116560312827956) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 121510330785941) (lf 15906726117)))) (node (node (node (node (lf 1204357) (lf 61030076833839) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 3490115) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723570860077) (lf 139650191573046) (lf 68723570860077) (lf 68723570860077)) (lf 6510272537)) (node (node (lf 1695919) (lf 16712130743) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 3457387) (lf 102816082665643) (lf 102816082665643)) (lf 17248526513) (lf 1826911)) (node (node (lf 13745439023113) (lf 140203773386943) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879686313) (lf 14630821978) (lf 11879686313) (lf 11879686313)) (lf 127557309087940) (lf 57731139264549)) (node (node (lf 4228112411) (lf 3178773) (lf 4228112411) (lf 4228112411)) (node (lf 1515577) (lf 14630920282) (lf 1515577) (lf 1515577)) (lf 16040714439) (lf 136904835899561))) (node (node (node (lf 1220741) (lf 140203773485287) (lf 1220741) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 3342673) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12685058205) (lf 128657088397396) (lf 12685058205) (lf 12685058205)) (lf 104576584825608357357895706)) (node (node (lf 3422773267) (lf 1153058410315186360) (lf 3422773267) (lf 3422773267)) (node (lf 4094009387) (lf 3375481) (lf 4094009387) (lf 4094009387)) (lf 6644359235) (lf 140202833862815)) (node (node (lf 6789122479188201341064) (lf 17249067257) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170899) (lf 1187847) (lf 12148170899) (lf 12148170899)) (lf 129206375243971) (lf 1062977070778040484)) (node (node (lf 1318945) (lf 3522851) (lf 1318945) (lf 1318945)) (node (lf 136901614297269) (lf 98966247473176) (lf 136901614297269) (lf 136901614297269)) (lf 5839167571) (lf 109412288176133265261609002))) (node (node (node (lf 368657) (lf 16040730801) (lf 368657) (lf 368657)) (node (lf 8486322024707295297670) (lf 3473755) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11732696719070832476190) (lf 136354072559706) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 53332555816989)) (node (node (lf 46732801187861) (lf 68726792364093) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906349229) (lf 3359103) (lf 15906349229) (lf 15906349229)) (lf 55531042086981) (lf 123710025212065)) (node (node (lf 120407060603027) (lf 3187075) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608782372) (lf 1106006) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315628109) (lf 135805324288167)) (node (node (lf 2885984291) (lf 3211569) (lf 2885984291) (lf 2885984291)) (node (lf 136901614182553) (lf 116559507521576) (lf 136901614182553) (lf 136901614182553)) (lf 1744981) (lf 1062978719843958954))) (node (node (node (lf 253969) (lf 1007715) (lf 253969) (lf 253969)) (node (lf 128104447402121) (lf 3457381) (lf 128104447402121) (lf 128104447402121)) (node (lf 140200551833759) (lf 138553901154406) (lf 140200551833759) (lf 140200551833759)) (lf 121510733455565)) (node (node (lf 30238247673875) (lf 70927023726655) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040468655) (lf 1187973) (lf 16040468655) (lf 16040468655)) (lf 56630687883331) (lf 6913024067)) (node (node (lf 6241624093) (lf 3227913) (lf 6241624093) (lf 6241624093)) (node (lf 11437233557518980268054) (lf 17046757502) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7449747535) (lf 1621361843598311464)) (node (node (lf 29139809902627) (lf 3211577) (lf 29139809902627) (lf 29139809902627)) (node (lf 105016045559963) (lf 125356405981236) (lf 105016045559963) (lf 105016045559963)) (lf 990909030104334484) (lf 139104127639781)))) (node (node (node (node (lf 1335431) (lf 69826438291503) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 3342661) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11658617006051033448476) (lf 123157785346106) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 8120868889)) (node (node (lf 270353) (lf 1144050661371723958) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 3211631) (lf 129205167038635) (lf 129205167038635)) (lf 855787295642878112) (lf 69825498701903)) (node (node (lf 1677893641) (lf 1153061708313116862) (lf 1677893641) (lf 1677893641)) (node (lf 3691421747) (lf 15301910628) (lf 3691421747) (lf 3691421747)) (lf 127557309087880) (lf 59930162274341)) (node (node (lf 6375858207) (lf 3227927) (lf 6375858207) (lf 6375858207)) (node (lf 31339772715033) (lf 15302008932) (lf 31339772715033) (lf 31339772715033)) (lf 53331750412365) (lf 1908905))) (node (node (node (lf 188423) (lf 140203773485231) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 3473749) (lf 127004935774371) (lf 127004935774371)) (node (lf 139100905971885) (lf 14630469718) (lf 139100905971885) (lf 139100905971885)) (lf 122610379350219)) (node (node (lf 10403094675) (lf 8389615707) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 3473785) (lf 4094009381) (lf 4094009381)) (lf 13356277955) (lf 1008928926708908190)) (node (node (lf 828750302635278472) (lf 2105599) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12550824099) (lf 10201653272) (lf 12550824099) (lf 12550824099)) (lf 129207314800843) (lf 1892455)) (node (node (lf 10805829789) (lf 3227943) (lf 10805829789) (lf 10805829789)) (node (lf 101717107875993) (lf 10201251864) (lf 101717107875993) (lf 101717107875993)) (lf 6107619411) (lf 109412288176132714901618730))) (node (node (node (lf 630829) (lf 17248919761) (lf 630829) (lf 630829)) (node (lf 89462576903014139050622984) (lf 3318163) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 17114325179) (lf 126458870415456) (lf 17114325179) (lf 17114325179)) (lf 68725718605901)) (node (node (lf 117108257235091) (lf 114852675792889672121417788) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 3473791) (lf 3288719399) (lf 3288719399)) (lf 13758931139) (lf 1153045214564942032)) (node (node (lf 120409073901723) (lf 3260675) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608667668) (lf 15033491552) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738507) (lf 9076870068535266394310)) (node (node (lf 87650737709102135901454371) (lf 3326257) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 34638710399019) (lf 125355600674856) (lf 34638710399019) (lf 34638710399019)) (lf 51132995624981) (lf 59930565189709))) (node (node (node (lf 647175) (lf 811059) (lf 647175) (lf 647175)) (node (lf 8560118005452542083208) (lf 3408231) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12819341473) (lf 139653681234026) (lf 12819341473) (lf 12819341473)) (lf 139103053766813)) (node (node (lf 47832447049751) (lf 14093889002893577404478) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226791) (lf 11275378728) (lf 12819226791) (lf 12819226791)) (lf 12027736550504384708614) (lf 106993846205060452603936802)) (node (node (lf 14832345243) (lf 3195149) (lf 14832345243) (lf 14832345243)) (node (lf 101717107859607) (lf 11275477032) (lf 101717107859607) (lf 101717107859607)) (lf 6375989319) (lf 15638257893)) (node (node (lf 55528357437477) (lf 3440955) (lf 55528357437477) (lf 55528357437477)) (node (lf 105015911276699) (lf 138550545711156) (lf 105015911276699) (lf 105015911276699)) (lf 120960574849172) (lf 139104127639725))))) (node (node (node (node (node (lf 155655) (lf 16980484269) (lf 155655) (lf 155655)) (node (lf 95119098552483) (lf 3309885) (lf 95119098552483) (lf 95119098552483)) (node (lf 855787295844155546) (lf 119858981978166) (lf 855787295844155546) (lf 855787295844155546)) (lf 52232641470535)) (node (node (lf 1433745) (lf 2023603) (lf 1433745) (lf 1433745)) (node (lf 58827831877675) (lf 3178857) (lf 58827831877675) (lf 58827831877675)) (lf 12819243169) (lf 139103322218653)) (node (node (lf 100615985504407) (lf 141304358953151) (lf 100615985504407) (lf 100615985504407)) (node (lf 1369121227842879504) (lf 12482723845) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1035941177349128326) (lf 15772475619)) (node (node (lf 14832345237) (lf 3162383) (lf 14832345237) (lf 14832345237)) (node (lf 135801968320663) (lf 12482723857) (lf 135801968320663) (lf 135801968320663)) (lf 14027448519) (lf 16712016103))) (node (node (node (lf 873787397950718084) (lf 16040943823) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 3195211) (lf 30239321546787) (lf 30239321546787)) (node (lf 16980091067) (lf 138550948364346) (lf 16980091067) (lf 16980091067)) (lf 52233044189211)) (node (node (lf 1450129) (lf 1693423836756508728) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 3359091) (lf 837765199746654370) (lf 837765199746654370)) (lf 1153024871049330848) (lf 69825364418639)) (node (node (lf 101715094462613) (lf 70927023808609) (lf 101715094462613) (lf 101715094462613)) (node (lf 3691405347) (lf 16643981317) (lf 3691405347) (lf 3691405347)) (lf 58829979639883) (lf 13134568226422339960868)) (node (node (lf 10671579287) (lf 3244315) (lf 10671579287) (lf 10671579287)) (node (lf 66524279119897) (lf 16643981329) (lf 66524279119897) (lf 66524279119897)) (lf 1712335) (lf 61030211084331))) (node (node (node (lf 1368199) (lf 17248936173) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 3473751) (lf 127005338427555) (lf 127005338427555)) (node (lf 34638576148511) (lf 16643981398) (lf 34638576148511) (lf 34638576148511)) (lf 999920078253867162)) (node (node (lf 7748434236364146507923) (lf 8255266907) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992683) (lf 3375485) (lf 12684992683) (lf 12684992683)) (lf 14161600707) (lf 6510338141)) (node (node (lf 50031738740763) (lf 2105597) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638579237) (lf 12214255623) (lf 31339638579237) (lf 31339638579237)) (lf 1679437) (lf 56631493189671)) (node (node (lf 10805813401) (lf 3522857) (lf 10805813401) (lf 10805813401)) (node (lf 16711622837) (lf 128653061865496) (lf 16711622837) (lf 16711622837)) (lf 102157552558725185994768402) (lf 130307900137643))) (node (node (node (lf 1286277) (lf 15638077617) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678565896) (lf 3490145) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 17114325151) (lf 126459138850916) (lf 17114325151) (lf 17114325151)) (lf 68725718556749)) (node (node (lf 117108525703317) (lf 140754468831452) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 3309953) (lf 7449468971) (lf 7449468971)) (lf 125908377182403) (lf 1153045214430625952)) (node (node (lf 1946378261) (lf 3449251) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163571348) (lf 15704342535) (lf 846777897163571348) (lf 846777897163571348)) (lf 14832738501) (lf 9076870067985174806694)) (node (node (lf 11476983971) (lf 3506485) (lf 11476983971) (lf 11476983971)) (node (lf 34638576050203) (lf 139649252048936) (lf 34638576050203) (lf 34638576050203)) (lf 51132995510293) (lf 68726792429613)))) (node (node (node (node (lf 548883) (lf 1957999) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 3309887) (lf 125905692565667) (lf 125905692565667)) (node (lf 33539064504365) (lf 128655075131446) (lf 33539064504365) (lf 33539064504365)) (lf 8120885333)) (node (node (lf 1695879) (lf 135255098540210) (lf 1695879) (lf 1695879)) (node (lf 10994736874783114616866) (lf 3359083) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12685090977) (lf 9298167940976811278492)) (node (node (lf 819742003801809030) (lf 140204310388959) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11879702697) (lf 704517) (lf 11879702697) (lf 11879702697)) (lf 14027382921) (lf 15772442787)) (node (node (lf 4228128799) (lf 3293455) (lf 4228128799) (lf 4228128799)) (node (lf 9076626847213796245654) (lf 704529) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14966972619) (lf 1908965))) (node (node (node (lf 303109) (lf 16040911023) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 3490127) (lf 56628540153895) (lf 56628540153895)) (node (lf 139100906021037) (lf 123159530176596) (lf 139100906021037) (lf 139100906021037)) (lf 52232909905947)) (node (node (lf 1812111379) (lf 1153058410315186360) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 3506547) (lf 1417261) (lf 1417261)) (lf 5570601027) (lf 140202833862875)) (node (node (lf 88520954912905) (lf 17249067261) (lf 88520954912905) (lf 88520954912905)) (node (lf 12282405043) (lf 17046683653) (lf 12282405043) (lf 12282405043)) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 14966579351) (lf 3359011) (lf 14966579351) (lf 14966579351)) (node (lf 12416639157) (lf 17046683665) (lf 12416639157) (lf 12416639157)) (lf 15101206733) (lf 61030076801067))) (node (node (node (lf 11342651529) (lf 16040927441) (lf 11342651529) (lf 11342651529)) (node (lf 8486285992611741450374) (lf 3359067) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823216672815) (lf 125358956118106) (lf 69823216672815) (lf 69823216672815)) (lf 1810525)) (node (node (lf 46732801122323) (lf 70926889492573) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906250925) (lf 3473789) (lf 15906250925) (lf 15906250925)) (lf 1613893) (lf 106390194929471084095471648)) (node (node (lf 102815008792731) (lf 17249018081) (lf 102815008792731) (lf 102815008792731)) (node (lf 29140480991253) (lf 14227767303) (lf 29140480991253) (lf 29140480991253)) (lf 7315497035) (lf 13208337187768711561254)) (node (node (lf 8264866511433774596240) (lf 3260715) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12416524441) (lf 98967321215016) (lf 12416524441) (lf 12416524441)) (lf 14698569923) (lf 1071986469458690250))) (node (node (node (lf 1679517) (lf 1153052362329948336) (lf 1679517) (lf 1679517)) (node (lf 101716705222823) (lf 3375461) (lf 101716705222823) (lf 101716705222823)) (node (lf 140200551866543) (lf 139653278580836) (lf 140200551866543) (lf 140200551866543)) (lf 123709890977997)) (node (node (lf 7822122132367603810436) (lf 139104060407996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 1106053) (lf 11879702699) (lf 11879702699)) (lf 125908377247941) (lf 6778806339)) (node (node (lf 4093911069) (lf 3383707) (lf 4093911069) (lf 4093911069)) (node (lf 1499191) (lf 16912449543) (lf 1499191) (lf 1499191)) (lf 1695823) (lf 66527500754985)) (node (node (lf 15235113123) (lf 3424567) (lf 15235113123) (lf 15235113123)) (node (lf 94905178124557991190806554) (lf 12080300084) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 117112149942421) (lf 16980484331)))) (node (node (node (node (lf 1335429) (lf 69826438324303) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 3178821) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570860061) (lf 116560715481146) (lf 68723570860061) (lf 68723570860061)) (lf 8120885273)) (node (node (lf 927837191354318982) (lf 17114783975) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 3178861) (lf 129204361732267) (lf 129204361732267)) (lf 17248526497) (lf 53332690034775)) (node (node (lf 1677910037) (lf 1153061708850118878) (lf 1677910037) (lf 1677910037)) (node (lf 1450157) (lf 15033171973) (lf 1450157) (lf 1450157)) (lf 114362498449544) (lf 59930162520101)) (node (node (lf 6375596059) (lf 3195157) (lf 6375596059) (lf 6375596059)) (node (lf 31339772813353) (lf 15033171985) (lf 31339772813353) (lf 31339772813353)) (lf 16040845519) (lf 15638241449))) (node (node (node (lf 1351813) (lf 131407411994831) (lf 1351813) (lf 1351813)) (node (lf 88859811120685952352403462) (lf 3227987) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16980091061) (lf 136353669906516) (lf 16980091061) (lf 16980091061)) (lf 104576584816600607743361050)) (node (node (lf 5570256915) (lf 140754200363192) (lf 5570256915) (lf 5570256915)) (node (lf 7315234859) (lf 3408249) (lf 7315234859) (lf 7315234859)) (lf 5570650179) (lf 140202699612367)) (node (node (lf 720660063086346376) (lf 141304358969569) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550856883) (lf 1105937) (lf 12550856883) (lf 12550856883)) (lf 129207314784459) (lf 1044961022799544484)) (node (node (lf 53328528793625) (lf 3178789) (lf 53328528793625) (lf 53328528793625)) (node (lf 12416639145) (lf 100065759117336) (lf 12416639145) (lf 12416639145)) (lf 6107603027) (lf 109411845445267746617638954))) (node (node (node (lf 630801) (lf 17248919785) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 3490139) (lf 1384489) (lf 1384489)) (node (lf 12819325111) (lf 138553095848026) (lf 12819325111) (lf 12819325111)) (lf 51133398294605)) (node (node (lf 83418980732527781374738436) (lf 14020102025499227553884) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8707709976289488486564) (lf 3383707) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 11953868503918561476612) (lf 123710025113761)) (node (node (lf 120409073885339) (lf 3195139) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608782356) (lf 14630469639) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 100344827939109294114947140) (lf 131407143526599)) (node (node (lf 6644080675) (lf 3244337) (lf 6644080675) (lf 6644080675)) (node (lf 9150418326558640242840) (lf 11274993704) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 5704933445) (lf 1071985919098699946))) (node (node (node (lf 385041) (lf 1007699) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 3506533) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9371806279240076607646) (lf 139653412798566) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 139103053766869)) (node (node (lf 30238650343447) (lf 70927023595583) (lf 30238650343447) (lf 30238650343447)) (node (lf 11745452199) (lf 10200743941) (lf 11745452199) (lf 11745452199)) (lf 56630687948871) (lf 6913024035)) (node (node (lf 10805813403) (lf 3260681) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835849238) (lf 10200743953) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5302214727) (lf 1621361843598295080)) (node (node (lf 55528088969251) (lf 3277113) (lf 55528088969251) (lf 55528088969251)) (node (lf 103916399648939) (lf 126455917625396) (lf 103916399648939) (lf 103916399648939)) (lf 120960574963860) (lf 130307900350669)))) (node (node (node (node (lf 1597575) (lf 13503516619794991923246) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 3162439) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11658900734477227884572) (lf 125356808634426) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 8120967193)) (node (node (lf 401425) (lf 2039929) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 3285391) (lf 102816082649251) (lf 102816082649251)) (lf 1153025970829459632) (lf 69825498701855)) (node (node (lf 3825410069) (lf 1148553160883421374) (lf 3825410069) (lf 3825410069)) (node (lf 3959857203) (lf 15435874309) (lf 3959857203) (lf 3959857203)) (lf 127557309071496) (lf 13134568226422340206660)) (node (node (lf 10805829787) (lf 3277079) (lf 10805829787) (lf 10805829787)) (node (lf 66524279136297) (lf 15435874321) (lf 66524279136297) (lf 66524279136297)) (lf 1513254010252525584) (lf 16712016041))) (node (node (node (lf 319495) (lf 140203773452495) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 3490133) (lf 100617059377319) (lf 100617059377319)) (node (lf 139100905971869) (lf 15033172054) (lf 139100905971869) (lf 139100905971869)) (lf 122610379350171)) (node (node (lf 14161191059) (lf 8389615675) (lf 14161191059) (lf 14161191059)) (node (lf 7315234853) (lf 3506553) (lf 7315234853) (lf 7315234853)) (lf 13624713411) (lf 1144037465621479582)) (node (node (lf 828750302635262088) (lf 17249067233) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12550824083) (lf 11274616839) (lf 12550824083) (lf 12550824083)) (lf 129207314768067) (lf 61029942616163)) (node (node (lf 123705863954589) (lf 3309863) (lf 123705863954589) (lf 123705863954589)) (node (lf 136901614297257) (lf 119856968712216) (lf 136901614297257) (lf 136901614297257)) (lf 5839151171) (lf 131407546245323))) (node (node (node (lf 9887797121271134814212) (lf 17248919729) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678582308) (lf 3342687) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12819292335) (lf 128657893703776) (lf 12819292335) (lf 12819292335)) (lf 68725718605853)) (node (node (lf 99516339626131) (lf 14020088513050138345532) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 3506559) (lf 4228259887) (lf 4228259887)) (lf 14295802051) (lf 1013431976714698912)) (node (node (lf 120409073868947) (lf 3293443) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996995733) (lf 15301640199) (lf 103915996995733) (lf 103915996995733)) (lf 15906480331) (lf 9076870068535266394278)) (node (node (lf 11208532131) (lf 3375413) (lf 11208532131) (lf 11208532131)) (node (lf 34638710399003) (lf 126455112319016) (lf 34638710399003) (lf 34638710399003)) (lf 46734814781461) (lf 59930565189677))) (node (node (node (lf 385055) (lf 679987) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 3424615) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 17248542909) (lf 138555109113976) (lf 17248542909) (lf 17248542909)) (lf 123709890928845)) (node (node (lf 84022336846697872777953286) (lf 14093889002893577273406) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452263) (lf 12080021509) (lf 16040452263) (lf 16040452263)) (lf 13893165251) (lf 15504023779)) (node (node (lf 10805813397) (lf 3244301) (lf 10805813397) (lf 10805813397)) (node (lf 105015642841239) (lf 12080021521) (lf 105015642841239) (lf 105015642841239)) (lf 7449731143) (lf 128108608659625)) (node (node (lf 55528894308389) (lf 3506491) (lf 55528894308389) (lf 55528894308389)) (node (lf 105015911211163) (lf 139650057355316) (lf 105015911211163) (lf 105015911211163)) (lf 5839151127) (lf 16980484325))))))
set_option maxRecDepth 524288 in
private def p2457890 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x231c6268b9916ba2c6433d867d00e610bc483888719fa34046818cff1235340e671863f052a101a680c47108de025a67fc90918be22ec63188c1125e319267ec907067e2d7458c833d004e2234443890918be231c62688bb18c6230463286b70a7219341fe8cfb925e246a483c90918be22ec63188c7189a19ec5cc8b190cfa01cc21788c118ca241c20182c9199d241e4848c5f1176318c4638c4d0cf62e6458c867d00e610bc4608c6516ba11c4237809719c633ec483880711d133ee45d8c631182319467cc92f19ef20c448b4cf594e233be5658ab699d72f040698bf299cb0dc43a68cc593e22a065528a80997b08c41198ca39946004a65bc1f30e7124264848c2f198a32dc632490999d6318c4848cbd053a2e6458c8ce50aba1a2c0394ce599d6318c65e89090f8e331e21388ee998b33ac6318909197a0a8c152829d17322d7458c88c3198e313429f853d0a6e3314013809700e6057c19f867d19d932de2ea8cb71122323265bcb99197a242414e8b1919d6318c672843100e615744978cb699cb33ac6318cbd12121f1c6778ce499e703241ac4cef99d6318c65e89090f961f1c151829d17322d7458c855d00e605f46778cf308e2025c2c7892f122d33ce65e89090f8e33ac631829d17322c642ae807302fa33bc3e58cf1925e2462675c909197a0a8c152829d17322d7458c88b9117a3194626853f0a7a14dc6628027012e01cc675815f067e11c40c4840499df221c4748907080933b620281b10c8d33ae4848cbd05460a945cc8b5d163222e445e8c65189a14fc671802719d3057c3234ce788b6101265bccbd12121f2c3e382a3196e318c47683f3198e24646324cb797322d7445c88bd18ca31346718916921332f41528b5d163224244448cc5189a22f46318cb719cd33464b48a74999303e41b94cc3845e0dc265bcb1916ba32f41528909198a3322484ccbd05460a745cc8b5d163224246618c651172230c6318c4d02ba057c0ab8097196e1fec03987cf0cf6165c3224cc3921232f4151829d17322d7458c8cd118c622f4626815d02be055c6718cc3196e01cc3228cdd8ad61f3a668ccd119ba335a672c92f11d933764848cbd17322c640be83ff0ff63372484c9090c9a313445e8c630fde3344484864d189a230c63288bd199e318a664cc4d11862094632490999a232f415182a5053a332462688c3117a31946318ce51212339e3f787ce92131f0448488e899cb222c3e288e9121a1012670c405110e2462664cb9916ba2c643258ce318ca22e46318cc90cfa01ca668ccbd05460a945cc8b5d16320fe46688c6519c2318c45e8c4d198a1934671c6b90d6e025a670ccd118ca32f41f98b991632336466e4cdf92ca27841ab4cdd925e209448c8cdb91061f3a66ac9570025334665e83f9054a0a745cc8b5d163222e44618c63189a10c40398cc98cf6192c662c5d10b9e009a65ecb99163232f46628889111610246648cd118ca22e44618c63189a10c4217864b19a719ec0394cd1999232f4662888b0812102c4448b9916ba2c64238846f1986025c3e98cd918c622f462686b70c99332665e8cc5111610242058b9916ba2c646638c6508e211bc04b85310a7a3342662ccbd17322d7458c8cc518ca336c66187d719921024203833d067e33540134cc996ba2e646628c6519b6330c3eb87d1197a2c6466c8cd318c622f4626853d012e11bc664840a99b733146328cbd17322d7458c8471080e102c446833d067e009c66987d519b2318c45e8c4d0d72193266cc4310ff5334e5cc8b190a7e14d4668cc4d117a318c218842f00e5331665e8b9916ba2c6445c88c318c63134662853f198e1024664c33d067e009a663c8b918c610c46644cc58faa1fec218867d081222343254cbd97322d7458c8cc502f632f40ae815f196e33346618c651172332463187fb198d33363e887d705aa157c0394cbd998a05ec5cc8b19189a333445e8cbc998b2e6458c8cc502be054c62688c3117a319463187fb199f24bc4744cc597322d7458c8cb7199e05740ab8cc5004e0cf42018cd10fa21f5c3fd853d18c6025c45c8cd2999f333c0b1817d189a22f46318cd78fde23ba667cc4d117a318c4618c6516322d7465b8b99029e1fec6674cc597322d7458c815d02ae32e429f87fb0fae318c45c8cc499ab2e645ae853f0a76313404b88c319a711bc6324cd183522e645ae8b190602025c41d859118ca331c45c88c318c631340ab87fa999b313445e8c63198e2e6458c817b085e01cc2ae8ccc999f20943e84ccd989a22f463188c318ca332e49788e699932e6458c88b91186318c626842f0a6e01ca663cb9916ba2c643ea87d30e1a1c3c013815f02b231344618cc598ca330e41e883b012d33064c48cbf80be25644be4cbd8ff6318a65dc953002532e6386853f0fa932de386870f004d32d6009805f12a62b0c4bd4cb386e22ad4658cad713d532b66568986995f23043fe8c64995b2b0c51847fd925e23aa3fdc7fd0ff601ca655c53d0d6e1912654c33108421012653c88b110e3262652c44911f9328e0418957158a2622650c9890105327e46b8c9d92ce2b3264dc4c3097e1f3a64cc2430ec5325e1048368992b03a42fc4c93991a324627685f2991f31043098c5a991b321c645cc891856184c6174c898c32183c61f4c87986e3216623860d18c1) (q (ReplayFast.packedGroup 6 0x128a723c0a7014a235c46f8923081a104c5d884a308ba2e22722c0d306ad390e041881f131e29745504e41850e0a2c3198631028a05242948525196928965618a249c7f12fc2ad84f086fb077c1be83689c7b17243234d65928e38ec6a288051ac938ee47588e90d1636d271cc6eb0dda31cc4118c7895ab22e446d8ac712de2b546524db98b5e36e26a2c43b1a8938de2b285610e6538d641782470ebd38ce1db838a9c5b38b4718c6851012239a716cd691c5938be0e586870dc138b647388e90d0e3512715c56b00e61a1c4064e298ace13c2711c82f10e1387e70f88091016388a713c6ff0e6d389670f8807100a388e66980731c4310ec4754e1f91ce23a421c8cd29c3b06840d684a299a719f46694a8f8b221614438462d91be2b1c4b78a8f154e1ecc31688809c3720c470cc5a710e1385e231891a9c2b0f3c709c1cd0279384621b83669c1f140c3ae4e0d911217e2681c82f1a0527163c1875e92d327144b48e0b957a229a4f4c0e9027125b64f4896d114d363e0c1856b1b1d382627087369c0f16c436e4e0590e60bd44344e0385a601ca700c4ed0bf937fe415875e9bfb11246d34dfb96461f6c58d4def85a201ca53acb2714ea37bc3cc8df69bf325bc56a89009bef0e5445b4df591ae37ce69e8ac69ae71e644594a75964e37bc6b98aff1b4a2bdc017802d07a637cc44a889316062c7c18e835913ca25a453a88b70ed236fc3c98b1a9be7369457b8df187a622c26f7c94d164d35766ae88fa9aff2b5c5374a45957629126b9cda515ee25346b94a4195ae29026b9c3cd116222dc44a889316062c7c3cf8d7f1ae537b616883689b9f29ec5374d738ed21e4c3c38dcf1ae537ae6f58b1e9b9f2c7c6e78b1a9bd736fc58d4a0d8106114c4c68a9f141937a64418de7842e1e4439a4de5900e10f447445758e02223a2b9c5730ae9378e1e18d769a9b0f0c6a6496d92da2b026f0c33108420d9252fc3c3063212724c8ca5f12c7020c4b189909bbf22544584ddd88260faa6edcdc711f537662de86970c65375e44587d09bab206c47d4dd3863a0d626e8c69511fd36966d28b0e885b10b44774dcf9b3e36fa6e6c42711d5372e40080729b9310dc47549c792da271a6e3cd3d14dd37166d888da9b87277c1ac4dc194de1c8a6dfc031005e34da6dec7ff1b7713b43994db9900221ca6dbc7ff11d136d64028d8e9b6722642318d509b6332744f14daf8dd61d2a6d6c6eb0e9d35d622b8d749b57090c3af4da9866e11b42024da78d3623fa6d2c0f91606185c30a8b27162e368e4a58da1912a362a6cfca71138520fe41f89169b3b0bf404b4d9b8f1a22b26ccc7811159365e3518817120136561da88b08aeb15d447d4d939406107a6b9c02f00561da43cf8d729b230f1c45849e195962782538cacb14e1363e4038072934329a44d04d8d9a4a33fa6c5c7991159362627687369b0f20443a94d858cfe360e27485f29b03259c55c49a39586268a6bfc22f15f5350e3cf8d428b0323fc2c088fc9afb020c0a68989134b2b144d24d7b866e109c2024d799a7e23fa6bbc319094935d619b838c9ae7098c57d4d7189de01ca6b7c969138935b644089df15ae2a9a6b5c4e30be535a640580729acf20ac48c4d658d12239a6b1c8db1ac32adc6afcacb1591357669e89de9ab724d44564d599962277a6abc45d195135564b28a7c9aa7249c34c88fe9aa30cbc1d7838c9a9f16c43724d359a6a27126a6c319094d35262e48d489a9714fc3264d498cda191a6a3c96d13d1351621c8072947f2adc56589e106b125ae4b58a3e947b29d45528a3c94732b2c51c4d43879622ca6a0ccd113c934fe55a8d3d95ae2b5269dca7b156934e632988da9a6f1bac3914d35954a2af24decab3137934ce1dd88ae9a630fa4697c96f13f134b618f8d2b805e00b41ac4d298f1e13b428f4d278fea23a2692cabb15b5348e1e3894d115d288e5598a229a431bcc4404cef99de278268fc437094d34764a588ac9a3710dc47449cf953e273a68cc31f08260d5268bc923114d345618e8397045e0d643a789df14f72b5c53d4d138dd61c82688c891126e22c2687c0e30bed343621980729a0b157468242db85b60a32685ca251586285a684c7370e6a15a44018072921716544854d07854a1f5a681c82d012d340641187d699ff248c47e4cfd8dda1f6c3d94ce3958e32be56b8a8e92170c0404b4909912224d448b49078dda1ef2481c55f059201ca3fec90918be22ec4608c6318ca241c3fe890b1206241c4848c5f1182319445d8c63118e31345cc8b5d163210c42178073195e191c32488850a5e340448f4caf9212317c45d8c631216240c4608c6507ea24bc48e490b9212317c4638c4d1216055c5cc89071176318c58c8caf085e01cc67f880511cd242e4848c5f1176318c4608c6516322e644638c4d120e240c5ae8ce308de24bc670891911ce10c4217888500e6157c32549039212317c4608c6512062d745cc88c7189a20cc6714903920e242462f88c118ca22ec63188c7189a2e645ae8903121634042c8864907ea23aa481c9071212317c4608c651176318c4638c4d17322c6467e8caf086201cc681888512061914682c55f11cd340e4848c5f1182319445d8cfb18c533f64848c5f1176318c2178caf920e242462f88bb195e318a483c90918be230463288bb18c6) (ReplayFast.packedGroup 6 0x3bee3b588a71a761d3a77cc36906ca06140774ef788c2041c1c64ef580721cda779caa9110133963798ce49de3082c39a4eef845e3392776c93511c536760238d9c9dd720cc23789189dd30c3c41988709dcf00d401c85f89dcb1e3439d4ee388ea246a770c31f063a300276bc1ff1dae3a3a76fcb6d012d3b764488c468997191c32484cb0a853b6e37586ed18e13b666cf8262930f2b0c4c34ed79a820d5276ac4bf0a853b4e3a58dcf0e3d3b4601a81851b693b3e01a80390bf5267e0c285f681ff020c07f898d153e267a766c31f06a928f651e87229d9704f409f80bb0221018604380610cee2e345c886711ced3b2656688de9ab722446ad406180ca018459cc79916713b1e45d87db11ad397e45c8e5e9d8b22e446b4ec3865e0d9a030c06300c128ee55d8a3a9d8320d448b4eb9866e223a539cabb14e501964a688e280c302a4052806100ca3ae43494ebf8f1a22ca746c6eb0eda3a3275dc6f310223a12757c0e306cd27ce50989f29d3f110c2514e6f918223f272dc7cd08153666197888e9a4b0f3c24e408780c602a4052806100ca021c3468eaf0d2125be4158897122d021e0438ba91d761a044b74b398152028c59c80890a3a147c26f85069a3f34fc47d43418682223a043cebb00c63afc0438bb11122246c45888ad122e211423c88e8810f3aec75f86811732238c7458b950d32230c47980a71202349404340a7814e02942218e5b1cde1292471c8931b31021e5398ebf1d7602a405380870f3221ca043cd1f1702029c0528087011223943f784a710860f444718b7d11563a7a745c0a9014e203c4378e8b0fde2e844088ba49cb7029c0528e5a9d7f250475d4ebd9cf223ea75dc0630152029403080650d1e25443724d619ac2229a75cc94b0dc93ade221838a9d6b0cc42ba4eb39a7e229a758c78f1b753abe4a286e49a3f029c05283c71a3d174e01080250ba53ab63c788729d571bb4390498b9316020a723c7790e65338e407886e94cf29a45334b89819217e24fcc02302be39924b7c96f173127ae67187b48803223429f8cb9080219324b7c6131721259e3ec873492cb22fc20988da821f243c3e740639d562e4403186d3126a2e643098ba880c7043c7578eab1722193c03148e188da246246ec79b1159018e5d680a9014e02947238b8500c6238425284a7122a1174206887110de2e243ec88bf11ba2b244b28ab712ce1e645d449678ed2229c1cf879d16f923861e383c513f1018e7238b85175a02a405380a500c601845c088e1122a244c22e886f171211043ec88bf0826129c46f8acd1d5a259c5d48a7307a23a7c5be48e19c8e2e145c0831d175a029c05284a509460e5420688e1158e3ab44b78ba913d622441e883d312322df45bc882b01f22e84117837491c302a405388db11c222ec3ec8ba5104a21ba756c695158e25bc7588b950d5e184c5cc4e47814e029423184a507760ee44fcceb51751043e7578bad1d562e4408786950c9e24847568ba912522e643368b950b7a22f44fc8e4712de3ac45c283b91d693ac645e85bd1d623aca723c0a9014e2b1c75b8b811c8e1f64439886f104a2e943ed878f17393ade1e28eb58c2e2de2759ca4f154e18cc4408141063a0c945c08d5717113ac6758882b104a2e843798ba49d6302a405388710f061e3c5d086eb173927e645e86950152029c05284a5094e110c48a845d08c610344378b89170a1f6419288df158e25bc4fc8a4f154e0fa4318888105061ec429086e90fae2e92756ceab11223ab2757c10f0112021433b86810d793ab64908d8a9d57043c04480850d8219b43614cd58dd63352754cd4706a93a9e19884049d4b37cc46d4ea391ae3a866f988fa9d3f02a405388ad0ed21e04437878d17421f647478b9c9d3b271c1334e9b863a0d5274cc33708053a5e22189189d2b03247484e9381c60daa748c4cf0bf13a3e0ff8d129aff35fc4f54e8d83fe1c8a471c0a9014e21c4471886c9d1702a405389410f0221c2744c7d90e3d3a1e06983589d0b08bc3a64e83863a355611788810e9a35545544e8186e239fe56d8e7d957627ba73ccadb1ceb2aec53f4e7391022a9c4b789df14de0d642f28722821f2e345c88e73171a028c08780a51cea04f45bc8611172139d60878b91171a02a405280a301122ce40308af51cf21b4c73a861116f204dc07880231cfa22b444985070a3939f605480a301122ce40328af50f2613c43c385070a2d39ee0ff835c9a6f07fc69b4e75879a39d273ccb8d1cee2e42087cb91171a043c73bc60d1731043e5c68b911ce62e34369810f172239d405280a300c22bd473b8105078203c409f4e77814a028c0428b39022202ec1e9813e821f02940518085167239dc73c8ba91b2a043c1e6813e9cf3183c5c84e779722021459c80bb022239cc6cac8951b2939d63088b789ce7183c5d44e7183ca223a737c3bb170939b667a87209cd709243b34e6984921d8a733c67111d539962a1864c9cc71c444474e6190221d2a72fc69b11f5397646f8c9d993a29ca72dc4430892128c2138b889cb320443a64e57875e129a72ac64f0bf5394e2df89549ca325144784e4f91761f6c46c4cd5845e1d3a4abcac512ad25664ac84d319a9330666080829c9b0c741b94e4b81a20d5a4bdc97b00bd32ee34a8900993f327c55c495592aa32ea724c443081a))) (q (q (ReplayFast.packedGroup 6 0x22024dacaaf110126ce555888093632a9c44049af955a220237eca6b0df9264e53686fc8b8f28dc2e34583945e160a2abca2d0aad12ee50a84ba83bb26cc0ee498f936207724c6c9b503b926164d781dc8173264c05c4083931e020a4c0c98d0105017e4c2805e92ff25fc02f49619302017a009c9610025257e4af801292bb2574009495b92b6004a683c70f1a0d18b645d862c9c8323247204ed38dd63b4a65ec03f1979363e0528d8e93f317444fc4e25928e3892649c89f1925254e01789529df71bac77d437d86720df26fec8c51bf9361e3798d869def0f547a64d67912e359a76ac0491e0d0e463be83909d970ce47874e8f91363c4a71fc3b91ded38d63b68e8e9c5f1c2c71a4d01929238ba080c03d02010c1e04f830683771c1c680409d813a06ea06bc02d01ad32964628ca4840700bc1014205805e081211ac03f046908de01f823689f3010427c44fd808213f227dc04109f5136601884d889af00c426b44db8062136a026c02b0099167e050859e99ff22e467f4cfd917633f2714c2c51e9136361e38de09a070f0c7984507807238a216dc0490a0d03b601a80ec81df00d407740f1806a03c2028c04300a10ac615882da839f02940e7490b8092242a085c04502150436022810c84a7011c129424d808e0932088c0450221088e01b822284a3011c1284255808e0952127c047049d13c601c84f0844300dc110421d806e087210fc037043d086e01b821a959302947954ab98ab63b524f7c0391c7d254e37586f50dee004c1028953158626da46ecb8d161a3d2c22e8c3b11ba248418c89ef1872109c47588e91f3e36d41e88687186e249c61749ef9242248c7b18c3691bb3d2c5c68b0d1eca30dc46e83cf090a11e45dd89ef187223ac4748db50d0e3cb24f7cf4b08ba30ec45c8f65186e23741e18bed08ae300c18e83cf17760e542218f571b1a27ba46ec319171a2c3446e8c39128e3e7a46ec31911ba22147a5845d18762d445c6845908b6025c2218ab91866340c3c28c2b1d9621ac4388a8f1f321f642d48ac9185d3b2e7a58f65186e115c22d848b1d952ae67b28c371e4e2ae47cd8c2e9d9730ac5a886171776013c7654f158a7a191270cc53d0fa92b2645c8da715b22b2c56488d70c9e194c7b448dd9e962d445c6845908b6025c79388dd0632340c3c28e189977073437348dd9e4e3d2c22b8c0308ba30ec5a88b8d08b2116c04b844318660c6478a88dd072a0f441e78483078630dc5dd8bed124e0c7461785a919762aec4f74cbb924630e47c38927185e2e345868adb1a4236d43f78687186a1b8c4608cba9a431e744394aa995962aa46904f87901e204443787ef1869237678a83191e4e3d2c22e8c3b171a2c347c38c2f11ba3e7461b89231872109c6da88e89f0f249c45a8c369e2b30cc7938f4b08ae300c22e8c3b08863e1c61788dd186e3c5455c83cf078611e45dd8bed063a3d5c4f78abb15b63e5447e49ef93de0dcc07c8c2a95733c545a88b8d1e96116422d80970b520c6422e8c3b08863e747d18fa5114e2ae455d8adb11fa22e461c84271f253e965c68b0d0ed21dac7cb8dcb18613c567a5845718063c541d08bed177610840e68d4c9f472e34586880f102221bc7bf8c349f3b10940e584a69f0f3e741e883cf1f0e30da7d0c7ef11d13e7e2138d8f094d3e767928f9b8d8a32327ccc5970b1221c27cbc86b0b1621ca7cac8b918723e4e47e88c31cce30b27c8c53d0e0e20dc3e74f8f809e14727c6c53d0b313e2e1cc8cc8952b2a9454a4f89809e04fa4f1cabb13c52a465658a909eeb05dc2504989912e24624bec8b91ef2205c0418989158a25f47ba87e30fc2017a7c3c61f17753e16275873a9f0706ac2024f818b7a30aa6c7c8e91b1e23aa7bfc7f10fe601ca7bec29d0805261e4c380829ef70b241544f798cca3dde20d88da9eeb236446b841b0832198c02f4f7385da0bac1b84f7188a23dbe34f88fe9edb034420d83569ed705cc1ab4f698c8a30b24c1c05f14ba260a7b3c65318593d964a68f638f360f4445b4f6190d615944384f4b9e960f441e78c371ebf3d545dd4f5d8396128a7adc8b911b13d663758c309eaf203c18c879d1e3e3cb27aac6171855255e4ab80129baf375c2014a1b9566286a7a9c2df05ba0dc27a7c40d08053d2e6158f4f17763d4c7a54a19958a28627a9cf271e993d3e18c8f4e9ea3109c4744f4f9e4e3d3425281cd19193d363cf88b69e97185c61b4f4983c208827a3c04f02693d160f481e708053d0e44587010e0a0aa42014f41809e04f279fc8bd0ca6235a79ec2c508053c9e4a68f269e77203c48f4f398b561b7a79bc81111f532b62cf8cad01053cd615284029e6713843994f31842e3782797c40d093d3cb630f8c2e9e57067c0bb81ce9e53013c70a4f2792a23232792c94d11693c8e3ca88ae916b1e7c45a4f218b7a30b278fc9511e3b16c44384f1b8fe21f3a78cc4eb0e653c5e205840302f633326e5c8031b953c561cd84571805287e5618a1e9e27090c1c54a7f957629fc3a64f11864a11241f54f0f84920e4a786c5c90cee23ac71e8f0b8c8a0b540bd8d0500e50e4637f85030ec50e261c88887071136ae44d8daa9e13114435488fe9cd31c2c44d8e689e0f11ac4854f0585f60aa2781ccef06a93c06345868900e53bfe342868700e53bf6248847f0715) (ReplayFast.packedGroup 6 0x301c4088895077631447ffc781115d3ece80485bd1f662ff4641831f1b42238c6098fff18e93ece2de901b17e618545da88e317ee1bac8158bff20122fa47d983251ff5406e2de9009205a185480d8bcd07a6407e3cc88b6a0370c7c8048da11f662b6c4d986ed204640946f88061110a224c773901e9f6740241ec88ff1f3e23ec80d8fb3102237c44498c0ca05b0c7c6328b191732400462f86ed146e2b6447d881111c63172815c895078222c2812c6ed204a37c48115029829232d2813c7ef11cd4096375888511263b3c5d0901ea0472f1c5bc8af9200140864cc897ea037112480d8c0ea03f400476d501b960a2e14800d0070d161a243fd8d4511d13fe67fc84432036400280ecb95003e006c00e8a4ea037323480cc8911b1540364f98370a00340348008c8ca02f0c7c51b50019fd640248008c3b186230bc6168c2b17da23fc2de831f15b626cc3758c331126185445883d3177540068048feb200231046258c3d17de30fc47f85b7063e2b6c4d986eb0c36310c5de88931be1400680490010c1a316a800c5b50c1a40045f94ff9991a3fe480ac8911235404e61c8c6320231834624500f942632bc72087b49ff33fe4806cc1d182e183460c4ff39fe6052a7fcd0091ff22fb4805cbf30c1a2fba804c8c5119631627fcc31f1fd63fe461d8c31185e30b461585bd0c2a2eec1e988b1112622546198fff1805401e47388eb08761fea7fccff918b6183462050058dee13ea07fc44b01fd400e4ce898a9ff33fe42db831f1fd640046258c3f0c362ef41e988b1112622546218fff1809400618f86110c1a2f0463283d31162224c44a8c5d18123ffe3758ffd9f3e3fee51b8ad89ff331343068c3c9fef1bac51b4ff5935a02727f8c6ef1fe13fce4d28ca09fe31bc46514fef9fde0e7c1d28be89fdf2f3c1cd8bd09fdb23144618c1a9fd73fac7f68c4d0d4230fa7f6c6990d3630f27f5cc6518961a5c62c4fe9864a0dc27f3c2970fa53f96630865318a93f8e2c485930a393f861528f169fbf229c64787711fbb2f6c7edc61317ad3f66075843506cd3ece7d98bcc9faf3f5c5e883a9176d3f5e1d0839f17653f5644285f1097e192a7e9cc0f0fb6302a7e8c1ab02c53f3e632865318b13f36637877117cd3f2e0d281ce9f93372c03984ef0e713f1e17d82ff03e13f1612387669f8731ac7278c789f830a947bf87d09f7f3dfc3e74fbd812a163c7ddc7d7164a0a9a7dcc7830eb93ede45f88bb18453ed62c9858f09993ece5dc8f9f176d3ec62c982da9f5f22f445d8c529cb31bcc72c4fad98be194c629408981123eae63e87db18dd3ea60d58160811331f47d18c6e810b022404286c09f4f3b6c7d2c7db0e3d3e8e376871e9deb00dc77a4f9f889223fa66acc6f17ce31dc66a8c149f3b00dc01a83688d7f1c3c199888e8d771afc04986ba9f37023c04586c09f2b213442b87ce9f2722fc45c8c289f0f172c386888e9ed306bc0854f5789d2145a7a5c4df0a2d2d967148b649e9306bc0884f318e121d72796c333111e07941b24f2b86ce0db4199821c9e4f2ca45d480729e27316c30f8bc29e1f316c3298c4e9e0f302c5a48be89de72efc07c8c069daf194c61f4e2996e230fc30b8bc095df35ec5778e2911ad3b2e34785f29cbf17e40c385f29c5b0cd42e6888e968b018c33a8b449c5323642098bf30ca62fc26bdc8bd117e306a5bac2c30fa12dc6309861f17792db65538613004d2da65278653154d2d06010833516812d966308c470c2a2f225b0cbf317de184c5fd4b5d80de05825acc049008e1d9a5aaca370e9e2d463048374969b304455281e707152bd60f08af4969307fc68c4b458c7a19e459280729683038c59ec36906ce0b4410e4aef95de306c45e88d6966f1e1c4594b258f9e0b243eb4af5858a086a577cc1d0ca6306a56bc1fd1a252b2e3b68ed6958b25247164ac3924a397a013cb11004d2abe5868aae955b2c145564aab965a2aaa553cb19154d2a965948aa4953f2cc454f4a8b964a2a2a536cb0114d929ae57c8a6a94d32c845344a5d963a297252bcafd14ad29465848a50949f2c545274abb91363b2a559c4571af5025e57a809694232bcc50840438066010a558c0371c5101460198050809b026c01d804c812f2bbc04b401f803e025a00ec01d012d006e00d8096804f2d540134aaf96a2009a556cb49004d2aae5b88026954f2d740134aa596da009a54fcb75004d2a2e5b4802694db2d140134a6b967a009a534cb65004d29765b0802694af2d040134a51969a009a527cb59004d284659b8026811b0234013408b8116009a024c049004d011e02380268087010c013408f811e009a022c045004d017e508805e8027284400949dd94222772041ca5d0105257e52e895e94532974514497994ba25e24c0ca9f1301258654f896092bb2a7c4ae49d9953e27624bbca9f12ed171e55985c692b72acc4ad4a4995662a2a4dccab313712676559899c93332acc4cc4975956625d237ecac50df9289e5628a2693972b144e54997958a265a504cac31411272656189c893672aec4d94a3795963bca4c7cacb131d28be5658a5093f72b2c4fd49b195ae26c24c2cad71309284e56b8a4e931b284c4c640b9942602e2500ca131401160e5348582897729a425d4a2d94d2295a50aca691491155e552855683bb2a940ee48819562)) (q (ReplayFast.packedGroup 6 0x42e63ec8adb14e642c485bc5e50e4d42d60ff90b0a167302c5828e1ea16336d4857c7ff163942b62dc86f91365423e34d8bd6a1131c3c14d87d0a073377c5e84bb1863e104406a835696fb2bf45be40858d760f6404288c51762423c64140858d7602148449038a157069425150a9803e006c02350a786ae059c1f550a58f6a153c3de49a5934a272c14783ed015e053284cc6ff0fda4262851c7010ff21ce2850c6ff21331de439a5089a132422284ec6ed0fba1ed2837c1ff0dd638d440e906ea0631bb440c9030a133172433b8ecf2132427c1d2909ca13f426433b88eb081a239c84f896d0ffe172433b8ecf173a38924b6c1ff0ee225b4766509f8b9219dc767909d9752389284dc1ff0e4d425e84b8adaa13319dc2e48ecf16fb2df4712509793c642561ab9091819217da042c6bb010a320c848869b1891424e6d08c12a1232f946d08c1311c6380c63a408587b202145d8908f9e1a30ea042c0852111423634d8c2aa1170b9c6be4f0b91d6239c7858646a1132c345c68e24a10f1fec4744085863e0f640428f0c95c3163c55c40858cee23ac2068b91010a38f405381411b4e2b841f54f0d8cee23ac47382d50b923b3c7869085030a01cc682864b017a3ea2842c5c90cee17da841ca310b3d420637d89571942112c40c88fca0ff208c3ae507d8ffe1cd2570ca0115c141ee1d29053863e414a839c3590bbf21ec2ef872291db1f3c83988eca0f316e42dd8954a0ef22b44588da107a62f0c5db877b1c062f1283ac5c512b541ce2909060a0e307fc3758e351baa41be3918ca10aa632fa836c7eb00be2a6a835c28b131d41a65cf8b631981419e1838266a0cb3684603506383fe3a52830c64f0c69417e4538ab71d2b29c44f087231d2a0d620eecab703ba2af282ec6f920b7170c51b41dd95020c7c3798a370b8a170c82c874d102a262c4ad828b03ea077282cc22d0452328a82bc8111a3f347c45350558e6e1ccc169821aa0a7103c0fd83548ae326cc318863320861bd42a48571028a34b62968b95944a25ea35dc6bb172a404c6968c8ca09f1bfc601889b0ffe21ac3af8735062e092410d4d2d9a5a41266328c4b0c1a30ea6dec9fd14a639041f44d2d9fd640248248c2b187a2fbc2db831f0f1a34b462290431b7a310a824c79320922fb43068bf2a09334b47f59009063e238c82485b50c1a317c8218c5ca09330b46198c350b7a410a696c7010fea239c47487330ace06243464b958d763fac8048d2d172a2ff45f28c830f26238c6998c751826380e7cf8449072e08bc8274b95972a2cc45d88e02972b2e545f98bef0c2a41245da504f9cfe3fa25cacfeb20120c7c5ca8c4d187e16f482750518f1a1cd2827cb991632400462f904318ba41363bd8dbd912622b25cac31f1fd640245ca8bd71b7a2b6c73e8793116e22b4699839511263014621904b8892330a811cda118092e5630a9023162a2e54701c4ed0f2622b444188850e6e1ccc72f88091c05408e18f90090b7a408c8218793116e22b41e988931789408e81190498f26411e1e988b69a672254699504588920dca821c6f3102228dc820cad911f540fe407886897432c845d0900118e134b635d903b16c234b481acc81205f3194816c613189534b67f590091a5a311c5eb83a51b7a2b6c6c088a70ed21dbc276903f188536f65c88b1111f640046228811205a310a696d0351fd6410c3748d2d15b636048178c61074a229c3b48dbca05f184c5d48b290dd240bc3798c7316ca13b43be8e270e6620241698f271e0240f607385fc9a5b40248208a2f13c240f46968613189934b61d28d2d11fe112c22688fb10f6184c5ad8b9716322e648008c5f0df21bec3d688170c72262c0a4895aa087410c81ad03517b5410e18f9009208228dc2de8c4d0c263152820cab715b240f41d288a70c261da43b784ed18ba40fe3ff86ff0e6540f647d902f102231cc816c7ff1ff31de47d9c6ff1b751aee7f586bb20120f647fc8fb318da316c5fa8c6f1882313c18f85bd191e31ac8168adb13662c745ce900118d21bcc63388931be218545e1502d963a2e747cf88fb181622541dd9001115e31a4408878118cd3ece35d83d91ff23ecc816903b98c640e663f90338c263122816cfeb201240b46238b1118962f5c5878b91171e2d4c5f783a50ee23f7c0ff831f156e2ad453889e11a7a40041aa88ff11f63114208840f089a112c376881720631c8465087dd197d40b65b08feb20120c7c8169031206631645898b5717262c545ec8b9518aa07fc1d287711fbe2adc55a900114e2278469e8c530e420d5447f88fb102e1f743ef8411206f11342258cc0a06740cc81ac61317c540ce18f85bd13622ad47ef8ba9165235927efc3a51fbd40c681686ed0c2640be5948ba9200231e2816c31f20122c645cc8bdb189a31842de83a51fbe400455b8c5f0dda28da7d9c5d51fd640247d98b11189631245eb8b0f17222d4c61e8bef03fe0c7c8008c450dda409456d89e31cfa26cc2e285c31b423014224839706e20dcc7668359044e10444aa8995022e035a812cf9f11f63014408901b912a0eec7ff8c429f6717548048fb318b22c4c5ab8b1517b22e545f88c5703fe0c7c8008c530dda406c56d89e31cfa26cc2df85c11b42301c224839706e20dcc7668359044e03e420880d712ba266a80dcf9f11f6) (ReplayFast.packedGroup 6 0x1c27e8ca0932730dc2c1c5c90bed13f668b86130ede13f44c9897d0f5223ec2c18adea1bb104c5d38b8b12da17246488b9a9927324c86dc11316c9435e56d89fd12ca198c7bc844b089a0c7c2098ecd20a640940fa8cbf13060fb465089d10d3a0a3c4be88fa9927324c86c90d70c262c9a86cc61316d5435e56d8ac3101e1a6c4b286630c9e104c46c8f7908961124226897d191a184c2e48c1118f2324463581ff16921f9c4f28cbf1ade25cc4ea8ca1009a0c1c6ea826704ba31cc3b4822511361c1c3af50d59d9a414c867c1f51969324e4b2864f082630ac62385c912da324c62050c989ce17ca812c31f20a60d5c4b080af13520532142c285201740946324285863e021420983d91f26402c8678b17172e0a1403f8c3f0b6a1aa486b88fe91cb1aa461f428591ca2f6c5cc8b97162e188c18f841321aa0b648648395072e0e8c6048bc1112a30fc2da90d911fa2b6c56c89b31abe27ec374896511b20fac1f486670cd21f643d58283050a258462f8cb913521f440a687d50156164455383391c7e007286cc895103a3ffc62e50c9972e2c5c18f841312ce432447e4967863e104c40c881d05ce317c62e83e90e0e1e044fe8a0113c62b4c7668b4911b207cc4b38c5aa1ab23945ed8b97162e188c18f8413187e16d486a90d795b62b644d98d5f13f6259446c83e90cce19a43d581db056e260c4e8828ea1ab2d6c58b8b9721aa0e5c604841311fa16044c08083130e26a44e890d712ca2364333866912f61f9c8628c5aa1af0c7c5668ac713c626cc69783eb07d2076c3d7828f00b207ec0a680cf06b5435618f841321a61604864cadb15b2278c6af89fb1762414c4b283eb0cce43244d1897aa1a70c7c2098981130e26a4869896511b2199c334897b1a63414c15b8d3113bd434e18f8acd158e278c69790c907d5433e18f84130cc225945638d2f1a7a0fac1f488fd11fe369c34f88e517ae2b343118413219e43461cb9022a19f0b9c4f1831f1d9a414c1ab90c903ea17644d489b3139e1ebc14750cb81aa0d6a864c31f17620d5c067814ca0171124472900b1b423022863ca81135d43163c68d32a017112430690228d770a3c1f6408587b21aec0428b8117fa402c7868beca1871bb45fc50c1944e32824acc0a313621c8c195895881471bc43778956810b1aec04280a318c542fe37f870118ba42f64088c5e81472e6458c8e24810b02140519010a17316e42dd8956a16f1c0439a50b583ce0a9a07fc44d01fd42ce4e1825e8147021435d80a3118a4092051c0a3204942c62da8c4aa04b1834625500386b21bb46b64ee5936229bc3904e8b99a21c82701c33906762a7a5d2c09b013e099a5becba916523892170c2e105d6097a051c0a311c92cd61b98f7320060402472c5d51919029e20688ea8147029c051869b172242da051cb7d072e028c6d08b8481470c7c5be80a3072e239485a90b1174a29bc69e860d218e2c443fd9025188923961cb90c28147431c1cb8395166a028c34a869b172243040ff8ba514de34f447e844316221fec62286ed136216cc78588e519a60b3c24f40a3872e0e8c59a839511f62b6c53989e31d1623ac2068ee506b6032470180a3014a04fc5bc4ee5872e07fc8594e8b91f62b6c5398397166a018485f8e03a1822e963ec90c7217a1c843768ba50ff6303c8678eda966b23a4473843900c2380a053cb7d166a3b94053869b1d1642de5888e24814f42e485890b700c2029c47588ff081a2b6c4f18ecca16f2df485c90b711fe110c7cf87d9219627946688e3521a2389285bc7d9063e2b6c53989e3216d42e647488e7081a10e40308ecd19a6277c69e8f9f17493b960f981ff216223a4473843900c2334c01c8ee5163942c68578e8b1c492cd65be8b350d2a1a6c86290b111fa329422180a721820c7c85c87d9219627944ef8cd11c6a4324868cb051642433e3c08d32a19342e486387fb21923c2c2d989b1219b1bb462250c991ca334c167849f0c364322865c31f1d9a0d6420680d311d6432424f82cf1c0543261e983bb176d42e647488e7087242e2858cadb13c63b3420688eb11d2018433e90b115b6278c766840d11d21f64475806114e60c7c85bd0b706b143165be81ff166a1a6c86290af218e2e446da50c78cfa3882862c8e911ce10e403090b99622334a59acb7d063e23ec56d8a7313c62cd485c8ecd06b2103447588e900c21f6485b860d18822c4470f50b7a17a42da85cc44d11f62b6c18f8ad913f639f40ff90b9217e23ac20683eb03260dcc859cda1170a42ca85fc1ff00c242fa85cc44d15b227ec56d8e7d063e23a4473840d00c20fac85a819306e52cd65be88fb15b6278c18f8b350892029c8618ecd06b2103447588e90cfa42e43b490bd1a6642ca861c1ff218342d485fd0bf11d610ec85850bf8cfa42c285ac8e911ce10e4701ccd3174b36845824b358c462df447d8adb15b227ec4f18bb1063e34ac701840d1d9a0d5c1f581ff03ea033c0a689a7087210ec85a8b3500c22e744ad88e7215a1fd45d250b5a17e07d40ff81f315b6278c18f8d2b00722bb458e895b0b7226cc85a86e90e7142fe6da8cd311cd380e5be88fb15b6278c18f88eb11d2018433e90b506b2034c85c87691a6642f485f803700722c745828e271c062c8285fc7691c3e411c5e150bd8eda389485dc8e31641)))) (q (q (q (ReplayFast.packedGroup 6 0x11246048a351b423182335c66b12c2296251acc2f063e104c4b68c5b146a3f5656689e306ae03242ce4a35985e104c4b68c5b0b8f25943278c9080570a14311831f010a104c1ec8f930056171c5ea8a35072a423c47f8adb15b2278c6af89fb12ca0fac1f4864f02820a0c7ed8be31faa2ecc1cc90389fab172445885f70be6220c4438893112a3f5406480dd1c7a192c52b90df06b5422e00e8a56946b2bec5bd831f0826429c51a88ff15b62b644f18d5f13f63b341ab896507d60fa415981d5015e198c4bf898312c226e44e889a9040a0534727807f051d28d68538b3f16f60c7c209869f0d3a43145668ac713c634bc69e835707d60fa447e80af2115171e18f841307b23e4c51a85c7072a0e5c1d283a3139e23fc56d8ad913c627ec1f583e91abe0a0c0a085c9063e104c1ec8f9312ca3de446c864f0cc60adc86e88b11b4217dc2f98883110e224c7ea8bb70192037471e864b06b62ab486fc58f03e61b040f8809104a543762e48b27174e25fc4cc8c9118d607fc1ad80af01ad435e00e8aa4939f1a6c81181208b8f28d42e48623063e104c8539097159a2b1c4f18d2f1a7a34ac766905306ae0fac1f48da711fa23fc0fa80af05ce1a7c0a689a7135226644e780d7051e1ebc4d985c700162e3c8105097863e104c4b2864f218a425c47f50a7863e104c85346c98c460c7c20986c9159a2b1c4f18d2f1a7a34ac766905306ae0fac1f48da711fa23fc0fa80af05ce1a7c0a689a7135226644e780d7051e1ebc4d985c70016408430f8ba68d930c7c209896511b2193c3318d3121ba431447f8adb15b2278c4fd8d2b06ae2d241f58961019202bc4cd80d70c3e1b22862c6c712c928d664690c5072a0e5c51a50c5863e104c6d08c03218a429e7bc8acd158e278c69790a6a18b2e2c5858623063e104c84688ff15b62b644f18e7d1abe27ec1b9896507d6064c3319024a0431a7434f831f0826406c5668ac713c634bc69e835707d60fa447e80cb2115406e34e869f063e104c4b288d90cc634c465f898319422a6480d88fd15b62b644f189fb204a0faa80dc31f0826206417383e90fd227f44f18b489a630c7c6984c93a042035a015c44900562f447ed859b9b422f8a015c28507b202147c9802b072a407c2cd4a359bbe300a35dd0c51861166e04283d91f260a1401583a3074a112c224844d063e104c61b8b2917522dac5d38c1102421aec5668ac715a2278c6978d3d14ce23ec37e864f0cea19e42cd807300b6324c4b18a351fea07fc1ad816d82da167c3674ff5986e31ac36484ed01920d6c0f990a318f220446398da58f1e389a2cdc64f074a11246088c37089611341ec859b1b491bf62e48c910dfa31aa6d2c121174e2dac5d48b29164e19d433c8073055e32fc6498ca08b37151c02e83a5186e112460883a3024223ec4f18ba716d62ea4594844b089a110c311831f07b219e40398c930aae0d6c0ff859a992723ec40b8c790fe626822abc9810aae266c00680d68b370e941ca8c6b0b361b3c0da83170949166e5d48b290b36372c3c789e7862e21ca4d6c81118e51aee61b8449182204842e48ba716d62c9c225844d063e104c1ec89651ef2236432786630fb232446358fc303fe393c3f38cbf12c225ec650899b1392268456d8ad913c627ec1ad80d7001a02bc35d49a191f637544078c7311361e0c383886b0ebe1f44178831704920a9a37ec1ff21220d6a090c69b188d00ae22480cd005636845c1402b819a048401546cd968e2d7c27ec3bb112a3afa090c413063e278c1ab80c9089204842e485f91b4213b478341219b42300a015c62313fa2b3456d84fd12ca27944ef89e70d8e1b346b789a1135a18540158b530df900ae016802b1b4a048237ec8fb0892188c37e8dd5134b406c4d249ad889226b42248c9311f6188c37e8dd51b4226964718c0c8a47112c226831f08261a7447c898b1942256c65f89a50a461f8437c87b2995b1eac14746fd889611344c08ca113521bf2649cb4720562cea4d6caf720562c0a37ec9650cc6104c46c8f790896113418f8cbf12fa07ec15b87e705760fb40a680b7001a003c4d886fd0e7e1d1412f44fd959a2594331841311b23de456d89fd0896113418f8d2b1d9a414c86b902503ea25ec1f689c9051e2d4c3d38ac2819b03345d384db8c262e3a066c413063e13f456689e306ae032476681f503e62d248298d2b15a2299c5638d3d1a5e2b3c54a844b089a188c364861309b6016c33280cd02da059c1f68b53135a1b3c2b98cac935b360468b87690c261a7447c8083131627444ad828f0df226cc25b87b30fb2323462086cb89da1cea364cc3718d617242cec4ed0bf1136e3098b5308262b344f18ecd03ea2d2418f835720a634ac5688a67158e34f46978acf0896113426d86630d8e409465f897b11f60fb465089c9102e0a3a26dc61f0896113426d8cbf135a328404e869d0ae61b3a26dc61f0896113418f841309b623ec2ab859d102e1b3c4d28ff48aaf2604650899b134a035c05880af13661ebc1f644db8c3e112c226831f08261a74364898112c632844cd8a1d134a035c3f0800f016202bc26d89b307da1ec42ab44fd8896113418f841312ca3de446c864f0cc6437464989e31b0234ac766905306ae2d240fa8cbf130625840648a2113361b1c36589930c3e035c00780b11366) (ReplayFast.packedGroup 6 0x1a6435dc6bb019b175446280cd214e175446280cd0d9126ae2ea841312da231418f88ff019a26ac3298965159a278c6c08d1906ae07cc0648fdea0672bd439a502d8ef21bfc83e46558caa40b2802cc790dda31aa69bc5f31922133c69b8c6a810b02148028c62a0630ce4387888ea05b051431950238c66153431c40858056408c0425025911e17cc19d833909be2a92811d00520653fc640b8ff0a04306ac325501b848a0e2a805c179017a03b2802c94700553d9e18f8f669fe307fc3b890309f6731846448c2e9ecf10447b54e4b8c32300a698c619174d22c60fa83588bff0c7c2088e4a813b18645ea4085928e31fa015c02b010a0f647c98bff17e62f3c458809d15b62b6473e85fe9703105446c82b707d12d36226844b194117fe2ff861517dd17fe5da902b1be20f4c5f48bef112622dc192844917ee08bc1bc85ff146e1e4c3758bf4813b00ac04283d91f262ffc4588bf3013a3e7c6d08be895df1f9c56b49cf864a4112458c02b16c11b363c787348c4f2b345638a130c6618c40a483e50af63fc44d940ff9702006c00f801d14d9027634d8bee80570214015809d01fd046e45387690ede15c463b40ff97ce40e45f3900b18763f3c4b28acd13c6319418f841306ae2d240648c6f205a320407f8bcd0c2a312a07fc11b0b39027601583d9010a3e4c04e839501fe2f6c5ec852308922f447ee8ddf17c503fe04e802b010a0e5c1d283a301fe34c41ec8f930a46189c62a40ff813a0e8c1d283971a6202741d18397072a00ac18f83d9010a3e4c07f86270ca625945668da1204622c445b85bd112626cc60687930dd6302a313cc0720562efa07fc09d072e0e941d180850056273c225844d063e0f647c98c551fca2c9c5b58ba712ca2b345638a45142634f447d8c470b7a26cc31886330af612e40a48ca1131603fc4ab8a23200a182a2cdc6611ecd0276015808507b23e4c04e8bdb17b2148c2248bd11fba166a142c5b7019e26cc31881d705090276015831f010a104c1ec8f93013a31343668aef13be351c6978d3d15a60fac47f862712c92bbe366896708260f647c98ecd20a62d240f981f518b63ecc6268b97162e2d6c18f841307b23e4c57789650fb2155432f897f1fd630fc47f85bd15b62b644d989fb0dd20fac39a81490ef6256c37a8c5c92cf313418f841307b23e4c630896d18b632347d98965169a277c69789669f672b1c69e8feb11fd2d36209831f06ae032476681f307b22bbc4b287d90c9e269468b87690bee222439a49a5956e2ad44fd89679a7a0fac31388fe8d9b0f647c9844918123684050c41307b231844b68c5b191a02846a38ad315822bbc68b87d90ed21dbc7d98c5c8143104c630896d18b6323476681f301422b346c08d170ed21dbc62e857189da389a050c4131d9a07d40f9831f06ae414c630896d18b63134225844d172e2c5c5ad83d915de25943ec85550cbe32fc4c18ca113a22a6435185710142435482e87e88ae32adc56c8d1711f61da485f8734814327ec4b3409d80560f640428f930142429c2918b1316ae2e4c35d8c55013a277c6a38d3d15a6406c47f409d8a462e4c5ab8b13214e027418f841307b23b3482981f50ae22efc81088ff15b62b646af89fb15de259484b83eb07d215542d98983204a26cc4e8807f195915c62918571158e34f46d38c3c8ae3425c08dc8851be102862248b4d0142351c56989650ca64192050c09d169a112c224844d063e104c6958ecd20a60d5c5a481f5211e194c34c8965159a2b1c5688a131a7a299c83b80cb0c2a046c36686cf014215cc65089a512ae170c2b8507781922d246d090771e0e22142ce508f889241925a6c4490886027418f84131356194c4b28acd158e278c6c08a131a7a3b341ab8b4903e603247ef8c6b21b6304434c88fb101e2f241dc859d111216cc442888d0b9a172c31889b3169a14843d687d718f13f7e68b86130ed2423c4448d891fbd423e2ce8c409357315435dc6131879027618f8413013a148c5898b57172630b43308965158e34bc69e83e911fa23fc2c082e70d3e434a291c6530d3225946f988fe813b1124646809d185a300c3298965159a278c5a486ba813b112c226831f082619844b28acd158e2b444f18a131a7a299c6958ecd1762414c1ab8b4903ea033c06985230d3216dc47d8631136615ec3d684b9013a15262968a2b00be2ccc009409d80ae1524367860d013a26ac5a989868a47034c067866112ca2b1c6978acf152a11245ab8b93180e148c44a9076850b15ec25c8ca2805700ac5f3828520730e5c1d283a3182a32048158bcc8167064c059814c9afb193c2fb4285850a00ac61d85c917ce0c7c04284131afa2b344f18357169231bc064859d187535f661d8be70b92171c640841312ca35f44f28cd10c9e30ec2f984cf1922238c6378e8d18ed3f56375876d0e4535f63278a588b8f30ec18f841312da31bc7ea841312da31bc2e38c3a94b30c7c84a4967815e02c41f68a3705ca32b2015c2850c460f640428f9300562f6c61785c914b2259c1cb83a5074634c681c8c0892cf2e5c58b8b5b063e104c51a8c611a622b3456389e31a5e34f41ab83eb11fa23fc2c08167015e259c0cb8d7c9a630c7c209896511b21554698866b02d605cc1f5835713c627f252cc449181229641d283a3207331848158bc094b3)) (q (ReplayFast.packedGroup 6 0x26160318d6491db112422188ed103e258e6098bcb12a2349a476c113074a25b440f8bad18da22c602880a687bf0c5c43740a78b6234a2043c3a50892110c18f840d0822103c1ef83dd1162258c0538d81114e1dbc3b880871eaa2a8a043c8b1130a188c47689970d021a0c0438b2d18ea31b46e58ff8932f43b487848ed918a203c47d8ad911da28d44cb8525206d23b64768c75104631ea476c68111d9265e2938a34930b43ac87690f492c70e945958b0b1a5625143408d4711e22b043ff88a70ee22c6a458cb6f169e207e4a2908e8c43128c43086e6814f231456d88fb14a60f7c2078411081a0e942258449089a110c36280a71546207c453876f0ee22614827903712c6408c52685bd0c41207e2218449081a029c55188c515b623ec52983df081e10441d2831f156e278440f8b15169a40dc4cb90230b8a170c06b88b112ad2c561d288170af618e431a85b30b7a193c58a81ff21212c5662488ed928a23c43ff8b9c903f110c224840d014e2a8c56d88ed103d2a8e61c8bbb18062514693481f881e112c2268411156e29c44628adb11f610341d290eb103e3fc484f481f92c62a8c55b8a7111f6207c58a876f20e243d2476c8c511f6203c22484431036205c206831f11da30e44a28f2691db2adc4f083a521d62e840ff90ef06b1029e4628adb11f6203c5498a5307ba0f7c2078411081a0e942258449089a029c45386170ed21dbc3b88cad2042413c81b896320462a8c43d88eca09f203c40b857b20c22e82810cc39186630c44a2904e974343c44a28ba120422e72656cc2b130b43ac84f40a7918a2b6c47d8a9314a60f741ef840f0822112c226831f156e2ad44f090f7014e2d3481b89631546408c43d85c50b86255c0fa898520b223b640f85250f76155431a40a7918a2b6c47d880f14a60f7c206881b102e15ec31c86350b66193c05380c90bee30e46198c35128a1fbc38388ec814f0e9418f835903fe029c61c8c33186a32b461840a7a1e20e944a280a6a1ef103430b8c2b21de30ac8758ab713c210341d2831f06b207fc84fd0f5128a23c484f87ff189d43d662b811b18d943be06490eea1e708dc183825ea1e331d48108c6c962b25140318b14a1df43ac7338c5721db251447550eb8d0219b462b5091a1220d62677ccef06ad43a60ea82b3051d075e0eb8204a1cf033c4ad50e59b46301a871cda31805437e46289fd15b6437a870c1d904bd437e1f487a711f943762f18356a1b72b1c5098630a1ab280456950d38dda26ca853c1cd0dc1399e2e4866d0bed26464c886aa962b2c547338c52962b401c4758671162901864a780a90fea01844735007a00e1a1c85350cb99a226ba862c03b007e2d7c6b4c1ff04c520264048d68a17f2e940ff8b9aa12f2eec693c1cd07721282054cd270e021fd401b80390e71018e0319096814b00d401c8b0d0d0217f2031c0a50152018c37350a7a00e421c21c8efea12f029405486e4a11f1a04475507d930e41de4b8804ca0cb25cc4ea9045809a0b76133826305ba0c1a81cc6390c6205240a28657196940ce18f84112195349e693902588762b12793c3a517763c9c60181cd18620ee44b6840d0941029e3408ba120422e74053896c973b31a458e8b9d200140862768c910dfe1df47139055110a077c3af4f27986a32b4619411b8cda3c9a015c02b129a046a80dc6651feb105c46d4fdf8672406a7edc2bf11b13f3e1178fe89f671bdc114874c995b1c1c3fa877d20661f4208dcb610056016c6568be7023625346404f278b9232422e3ca670d9d046e2098c65074a25b430c8c6f1876171c4b28acd13c6360468c81f30235171e63283a50c3230ec7e785c90b8d32b602d802b190625046564e458df2256a656c05b206904060568100966f0b7c1324a35952228bc31c887b0f7928c60ed8cac9357156c32549679b62259237ec3a31c891b266d883568d7717247f54627912a0f046b94557805a00bc1ad44fb9126225460644b5896a13ea0b6c893166d02867d4864a80b700ac4a6805a810b4084322405b8142321c0508085174e2dac5938c61118a0c7c090805b18aa3f942918965089a112c5638a131a7a311c47d85bd136218c431386e90f5a31ac63c84ed0f1e03363f6873280b702840428be300b62b646af89650c9e104c56d89e3063e1bf202dc62301422f8c04280cd18c20e8c09085d5072a2e9c5b58413118a0c7c47f88fb089a112c35d8965159a2b1c56889e31a5e299c37e86750cf23c9c1578ff503fe0d6c36489870aae28c402d816c8d930c5c47d880f11fe110c5d48b290ae6375440b86cf18e631e40da87071efe127416387d08d7702845f18085019a0e5c6308121118a23fc6088413063e193c33186650d762b344f186fc8d7717246488c6b174e2dac59388c511b23f0c3f38cbf169a3754639889b0e0e4092066cc87174e2dac5938c6117c6104c462831f019a31547f286990a4625945668ac713c6284c69e8d1906ae2d2447d81f5019231ac2ce85b3136218c431984b90af605244ab8b4c8143021435d8bdb074a02843648fb28143231405089668d9317541d285c914691aee35d83a51fb51aee0428413118a18643648adb15b2278c6c08d5f1a32345c46c81f30e361da43ec86bb17aa1b2c5ee46bb991a02143648ad91abe259432986ba8d933f7464680851356) (ReplayFast.packedGroup 6 0xf6404388cd050a254420984490886302c1f3c3e7173a3c9a1f3c0a7010e00ac3108cac814f00ac1ec8087119a0a144a8844908860f9c0538c11173a2f22053c3e7010e0a14053802b07b223344a888c50b621e3c4c28ac71a7a183c5de81cd0dce1b940c48695088223ec401903e814f0e941f38087050a112422180a692b3073409f40a780560f64466895100c6104c18f85b1130a2b344f18d1906ae07cc06480a718062eec1dc81cd094a1b9c2abc2cd03121102053c78f014e13b401985fd0e761a0c6e543e78056021c4a8806308260c7c08980510aae1bf46a38ad307cd155e015855712a2018c0898051014e30da2abc02b12a2018c0898051014e3d521f3c413118a3574015428587ce021c2098449088600ac142862112b225b42ab495992a22562310c4130892231418f83d90c3a1bf45938b6b174e304463589df1a8e254469e8ad30b62259446c8fc30c9e199c33487d90fce1b7481b869513410a161f38449088600ac7f882850aaf25446934285874a021c209844b0892113422188c5063e00ac4c28acd158e278c5098d3d0aae34641ab90dd0bb226cc37481f312a2018c3c785b10e6a3bd43108dcb030619cc25086e50d2a23ec80183b9168e2e0c1428c06a0072cec5bb8285177d2616015895100c616c420988c512ca236432787d90dce073402889849fe30f9c0438413118a0c7c01581130c3a1bf45d48d4700a22b4c6aec96511b2193c6ae4f2797922f0c4b6c3a512d9387e411875e9b6f07cc68c43e78056254404384130892110c1f38cad12b2387c4b68d26995b00ac4a88063010e104c224844302260e8c0288f27195a36dc3278acd12c93c9e61b896d186136de1d189e3169231ac69bc617188132b62d883a312a2018c20988c51b861b7437386950396071465689e513be351c6688d3d15a62b0447d88d9101e1f64434886f0ed21e0c18b8d1718e601cc69b8f570b963ec2656c6951b860e8c0898413118a0c7c5a483571e0e032473385fd0bee137c44485b30b9a1b0c7b48a5d0b2e163c55d8fbf18ce410c63443e780562544224844307ce32b46db4d279822349c5e44e1f872a0e9425081cd1791370e01a80390bf936de84b8c02995b1e3c2d8895100c6029c0198051195a073443986e7062e1a0c33f807287cf00ac4a88063022601441f380a716190f9e015895100c6044c028808707ce351c56989650c9e231420988d91abb1f644c24d298b521b72680c89b111d26164a880630b621e3c28e86e710e621a44c28595038a0c4418b801d04350f9e015895100c6044c02883a3010e104c18f8d190aae0d5c0f981f501960f9a656c95100c6372c341862087cf2544031844d088623142d8878f014e14745c58b4f130a1f643f68dcb0c420f9c46c8c350ce6072c3278acd158e30b437289b3142634f434a86f90c6223ec2bd9080930b428443988690e6a0c442ca870110850f9e5a78b8b12a2018c22188c50fb21fb46e5862111b230d433981cb158e30b43728d3d0b861a544ab88fb102e2d32043c02b010e0f9c4a5844921250f9e1f38449014a438c4a58984975b0d646a08fd487cf252c47180630892231418f8da1160a2d1c5818b83181a389480390e5181e16dc3798811208626c44d986a30d42277c5298a93169a43448298bb1197e195c29290a507ce18da5d0c4ef1c8d177e3508c40810f112422188c5063e00ac04385df16522ea463f8945174210346a286850b5e201436e86e70d2a124c0e6886f1792203c6ae86fc974330444a28d271792034c1d18ba9165238948038c5518f216dc0548c6b03fe400a4ddc9b11b85177e224844307b2177c30e89bb18262f2c4a88b9d839a0ee425282cd0882062458ac5b10dcd26ee1d2840d0c3a25b422489bb128a018c58e8bc308722c540e68eff165b16bc37349bb928a018c30e844913761a1458acd45006600d45828af9158b07341dc813e93771ffc4cbc94511cd258e24986e68bbf0e9422484430bbe25b430e8963128a02a44accc0b1a4e2f0a2efc4490886177c30e89628c4325443108dca8bbf2314224844b081e177c4cb4621839618822efc3a5063e1c4c0ff8771114e2adc55e8ab514e227846b78d2b06b2431406785df12b228dc4dd89d50de21bac8794a4d8c3a2f0a4cbc60f188202a64a28db6813316dc3194087810e2ca45d48c7f1aca30da043c02b074a021c34a809918722e345868d011b6a02a44b68ac5186107762d786dc815330e41d2840d0822103c1ee80a918621dc44538ab7152225145868b8d16162d3c5c588f9118a38948038c2d186a1a8c84e9036815325145868b8d16162d3c5c583a5089a110c46280a91c3e30d461688f10d463bfc18b84a30db621cc3b48779114e07746194099874a02644b68997116243d204cc3a50892110c206809903fe1dc44538ab7103e2932551c7210aa61c8a526c31f13c20d640648e6718ae22c63508c488133103440f8bad18da22c44b14087810e2bcc04c8bab1aca2e2a51ac7ff11e123b655b88a6810f0e9422188c50056021c4b688ed18722e345868c310ffe40944a288f11dfe0c5c25186db10de21cc40787691a3d23b6224844300560f6447689971826254451a8bcb039a0ee425282cd08821a0c07386e70dc2399c09c85a9020e1b0a51ac3a512da31b45d688b1822622c24cbc945014a))) (q (q (ReplayFast.packedGroup 6 0x5c00a8aa5155643ec5864981879e2602586c017002a00648928a6d07362cc42248325006a00cc55780a51632249c02d83cf22122cc458c8927118a39f456d8f9f0d763b9a56ac019002e00545528aab15aa187c8904ad5802a005c00c861d1549018600a80170032045c555806916622c1403088b5963222d430a8026916b2be401a8033002a0f4c09f81938276070408840619612231422483250326005c00a8019224a29b4764860314d6018451b89ed22160dca030c017002a00644a188b51516018458e86eb217522d637686f3163a4134590460387a625620c9c0a50032005c00a9104822f2c240348b05116a045c5808193223e2ca20c9cb0500d2045c5808b311f3a248c52d8039006a006400b8015006e064c55a88a70ed20da430183c31112295c39b87711639180e52d80350032005c00a803706d23b9c1e290ff1619064e4628449064a006400b80151a7a32c47cf83730c06009a08bcb31118a11241928af315da006400b8029002a104c7648ecf154a248c08b835713be278c69e8cb11a5e2b3467f8f9f0b020dcc7b983eb1702259446c819b130e15540b5897a822f104c4628449064a2bcc57690f312ca2b545668ac71cfa34f469783731f3e16041f580ad022e064c3018b34a1e7006400b80150c9e178c6e18aae9d9f253c5988449203e006400b801507a20f4c53587990032005c00a8a57129e3b241a18325007222b4588888301f241541b98b1d13da27845a44959806a00cc4ac4ec9806a00cc1ca839912b22be245ac06916622c244628b050892006400b80151632249445a8a6d0a46293c7648965158e34f46d380269d93006400b80150cc23b3c2e48aae916b296c01a8019002e005401b911f06d22a941e280978c3e29aa034cb0514b601a401a8019002e005401b90f3226644d455591110886243422e846508ce244c1538097116a2c045b4c36908f20daa45ac0150032005c35b8a4f162216f43598b690b1e164c58488bf064a1a5445a841322722a2c7de87d30dd21f644d98ec8a2730c945798aed005236f473e89b306e21ba437982250ece2c8289bc4ad0a55444649e8015002e00648799137154a24644429110a26f224449c8918a26b43cc89980151266006400b9137154a44444429134a26f2c4449988911232119423380970d662c6430a8df115f144d648c846508ce025c3598b6ca26743cc49e8017002a006457e912d11222a94888d111162144b649e891695fb221448b48b5872a0e6c1cb8b2915fa224445a512992c2281420e50f38032005c00a802721e644b489451319c4e2c82894c01700320054894910ca25f1ae4322512da1e6006400b801522522a94233893f0d6a246c4429111807200d400c8017002a183c888512b8d6a246a894c4670032005c00a88911272246c35a81af034a2c6458891290c2a29aa894c03500660f4c09a511f94b600d401b911ea24f109c201512594b600d401b9123886e0daa890c0a516313e7652d839507363e74580511f878e0da288ec42108053dbe462844d1edd446e1fb82a6a23309041868302a22f08fc22f8388a22b113c7b988fca2272bcc00c801700520054407882311fa23ec534844f1a4e1dac6d751118bf22aba887c2a30fa13b3e00c8017002a193c3308ecf155d44365b68aa4a21703e401345e78bce0d62875c5bd0c61296e00c8017002a22348758a5aa2130dcc079813a930300cc01b8980a20f16c428f51058b6a009a736c77103fe39b44535103836206ac20351018d6633e287fc61d14d543ae00c8017002a43ac87ecaa521f7183c0134a5b9dce2aba4c0c31905011aae4c08a5b0c1e1aaa87ccb0d21ef183c58850f58c2e29aa879c8331062025a878c75d0ec620bc12650ef8dde1bc44aa4bad83fe2eb2875c8871b16252c588888d1dce2c643068b0ca1cb1354871c4d3196943764d88ac6a1a3163c3254eab84023aaa3fbc7f90fee01ca865c22f0dea0dd407d895aa13f03a41b3509d80de01b440650978f32147a263c4c70b0e0b6a849c4f509ee328a21fc43d087e01ca6f7c8e911ce1cd40c48deea12327cc4404cd582ae192a455ccd518de22ac62584ed18760f4c847c6111799335645584cf112a224c625839507a2335283fc5b10a3941f625e82da99ab31dc3758713182a0c745d78b7317ce08bc0ff876d1faa29bc53c8a7b1962271c66a874d06ea098c27b8f7301fa03e483e48ab87a622aa66fccdf13d922ae4428bcd20fe312c44a8c1501f20c744498c77072a22ac4ef8cb106ea08bc1e88be69157225460a831d1156220c1ca835903e61cdc63783d103fe2f9a840c405058e102a83fc0c901a617e461d507185c6076414650619d4e102417c8f7aa09f085c39a503f94e6278c812c721204721f41aa43b5876a0ecc5b2502188da100a801c54b09ad1ff63fe88cb18393fc6865871e9f8722fc7ddc7fd18393d565cc801d00362a9a696ca2f146e18cc31b84b90f521a8c2a78d2c9e4f1bc419089b29deb1c1c83f4d7188321f9c46c4d5d8de20c8451b4d27808232fc6564d0d878a3782656c57d033a32825cec37305d20dd2569c0cb06460d5a4d0c5f70bf206246b849859fb23432310c04f0a350f9e4458fba850b1dc445340a7803a007c022408780560f6404388cd050a254420984490886029c310896d07ce3042310c0a70056) (ReplayFast.packedGroup 6 0x10ec3fd504d912e41325a8c87f16a1455e6008c291d76308a58ec38f163a0e328aac2a50fa945361b48365030a45328a9c33106ca4546214842b00e5453e199870506d20d9439a8737030a15a48a6c2d500e5452e19e833f1559452648f914791061f428a2c887080a102c0c482c700e5450e2b5818900e541d62e19074a2830cc484f513f82ee058a89cd1390d0e3bfc6da913d885e23a289dc6390c6206540b58ff2a27323ac47384311b6944d653989e320461c8a899c78504821d7a504c4130832114c504897aa263119c48d500f918e403a5c2cb85003a006c00f8aaca24b251c890c31910e5447e2d889510dcd446e018802f0e4d444e57b8b7713052a6e02f8a9b0fd1444638b9022a1a317248688e3ca217030c7b44b7996f2007400f801b14d54426446888507160e3c0d6810a898f147c263851aa20f44141b88373045e03e45e2510598863f3c60c4985919628da05fc369017e3be200ac015130910fe00a843e814f00540534809802a20223fbc0150fed421e00a9086a00300548004def802a37ba4d0c01513413c2e00a8f0aa15300548544fc9802a3f227e0c0151f813f8600a8fe0811b00540464f9b802a3e6a7dfc0151f7d2d1600a8b44811700540454045802a0112047c015011d011e00a8046809300540244b59802a2d626c7c0151b1d3c0600a8f009b9700546e54eff802a3bfa78bc0151e2d3dfe00a8f7e9df3005477c4e3b802a38ea715c0151c5536d600a8db49acb00546b24d45802a3512712c0151c49334e00a8cd2920700544814d09802a3422039c01500e5333600a8ccc8ff700543fd4cd9802a336287fc18902fa101a87ec8c30d4223ea87cc55b0a8143de163911aa1e705ec0b050cf8d02265a85dc2c5054d401e0bf84a29e9b060c0e74f0382fa058a594c39b063a3c0c4534b118e0e225c3b34035802a00d257cc93111cd0aee38388230ec100ce37580330052256415d40299a262b5c01442bba0b2328412f82bb197d256611682e10e9900d64a49006806707f4014c1f7196900660fc832106b1005e1df8f4c802b006400b8015005243f40198029802a005c00c8aaf162200d40148019002e00544a88da1154a185c57c83b912b1259e4b38d18806b006400b801516da00d459450af8e0e20e4887504d906a246280fc1a702c5406642486e2a01b0c7c5654f9d8d4a23fa773c41b01a20d72767c6a71ba9370e2508865093936964088e6e973b16a4434494391861a8447f4035805236844a18034966319142cb87ce8323063c0c888fe9643247c426891a963b0bf41274b198772073424e4b0d864628da580c93d16012c160ce8a0c9603118c48c4af3865216ec51b4aed8d66245a560c8bb1551296e32c88bd11b5293e4a588e29407184c55249818afa1d2a49bc881045e403245ac2a308de102a301c937203102b632786e0814b07ec867406b8f1222ca033c8ff0b022642014c019002e00540148b2900ce2aac03580a50c0629ac308802680d7005400b8019005222d45944067802e005400c8029165223340568aaf130200d201cc8db081a2b5201ac067007200d403585f91b8617243474981807200d44a785f9110a362a056c029165200ce00c8015002e0184535861b16321e640194069910622b2030c3d300bb253480f40378d922362014c06114b600d401b8029160210841b5402980c22c140348b310032005c00a898114ae00a458e805d015a2aaa40fc40d0c9e236a05cc817130d02b601c8037015a369459040ad873602b468b8abd150200e400c8017002a00dc1178e5915161c043f68738815b00e401b87690ede44c202ec019002e005452b8029084e251c85788e880530f6400c8017002a02e45558427015a00a450181ff0ee20e6c18e88a7156e2af453889e11ade0d641aa8171083e017415c82c104ce39b484d86ef142e25c402680d309ad00a61cd881f005221d45608e6c903f005400b8019155602b64938b19103e43e2014c015002e006455581ff0ee20e6c18e8af315da00a44538ab7156a27845178d3d19620d640cd8ac11cda21ec37886ef12aa02bc06780ad155e02945ce8b0d1632261c527869911f62cd62bd86389583005400b801915561f644a388e8817307fc3b8839b063a0f6457980291172248c68b8ab7156a2b045388d5f13c234f46588d7106b20d5420d8d2d12f625fc4d18a1b03362cd406980cb029602e443d8723095e135a0cdc45106e6066c47f4d2d8fca426c2a888d6966b0e6c0ff831d0ee2345c55b89e106aa106c1ac83d913462cd46968ec9815e052a696c8b912460e6c68b8ab71abe35c4014831d13c20d5420d8af311ae1f944bf8999156a34f455e8a810032005c00a87db1516444c3ec840d06b232c452d8039006a3b2458c8619155e035c05880ad146e34b41b986e9149e110c3e785c9080a19042fa4ec9a1ee2bcc01c80350032005c0148015155e035c0588d2d149e19b45844b35873607fc18e87711a2e2adc4f090f306b102e618e8aed005228dc6ae86ef12aa03d406580b881ef114407b8372806700e40199106930300e40198017006e0c644c08b190f3a16c413d8f1f0a320bfc3ac82549303187c57c879d13012c3601c80350cee2c262e485fa95ab1a6446188ff0c66110c0a08404822f107c4b08a0480c32c140348b09022e018456a8af90032)) (q (ReplayFast.packedGroup 6 0x18c00f4f0180c63c026e5c0631b953b560318ed49dff018c77f4f1780c63c5a7bfc0631efd3b460318ed09c77018c71d4e2b80c638aa6dac0631b6935960318d649a8b018c6a24e2580c63892669c06319a5240e03189029a13018c684405180c60142485c063121501ce0318072999b018c66647fb80c61fea66cc06319b149be16091289e07102420181a91e0532ce3b7822f1966229a936c35506b21c8c0b8855312fd49ae3b582011a260b041aa52698f0620b42818760a4cf018c854801b003e00740248760a4cb1bac3b5871ea4c7018c33c867500e549861d99252a2f31bb48bc525f85a2088286bc063003e435a76fc0630d6e1ae476f525d8d2a1a5c76e891aa4b724648e88392a4b3018c10b904f0e6e15a48a65257981208bc62e52559106221491a515180c64542929c063002a427a928c2d505a60db2795c0e5078a3caa927c6611d8d493603187fb0fa140664239018a3af24945c8508b80c6007c8454f8380c6226c1c7876323ae1d7a76cc1b11f05364e76c8fd485730e5c117876d0dd607fc3918a6f14f229ec65889c71a8e465c3a7837106ea256412f835506b215fc0cc82b902e2261c6c94f31910e222c3b18f3105fe0932925c0630cfe1a0c03952499cf2465a923c6750c95491692185d10b9e2aac45c8a9ea487490464188bd18b1490645c88c318ad48fe3ea87cf05f60a9a528c063003a006c00f8a50a4771f3c91d87d29223220c48887cea47b018c4128fbf0fa6246491dc70f24730be4153523780c61ffc78c8deea46b018c2768c910e661cdc72f856b05a601ca035c89300d548ce399873b0a3e1c14027821aa46316342628540a45f009429d82a8a45b018c29b80730ce6054432351eb834e47aa915c6e110ba1b7a914c6591d89489e3be875ea44b185c5f7522390222fe28e9c79d23a548864a89158840708bc1188202a43f0734372521d939225ea764c6370c62065c764521b862e129a90cc06310d621a418b85af1dfe3514478521795b2329290ac449064a0de2909c1c50dc13a8e45c8ea2a42300ac5f5520f80c61b5c0e58f7f10dd483605a814aa4170a0c3da5209847a09f2903c24b0ebd48162249203946e2b644804ea191763a8476352018b2636728ffc2d1080547f635488ff0332182a8fdcd3d142623fc47d863105da15ec7214fa58dda3e928fcc0630f3216c402e86dd07a60f4402890970a3a12f428351f797d60c945f451f58aba150a8f9c5b523e3437446b51ef983e07fc5e94f079e0e2f428f6c06d0d2547ae0608160814f018c00d80a6a3d3166c617865918991436286850f0ad9479e4f7864d0c8a05f42b38692a3cb133c74651e388e6477a8f0c83b122d477e41e891899bf337c66451dd80c6007400f801b1555476e16d91d98a3614742b084f0a3af06b448551d5809e0a028e9c04f04fd474617f90a8a39f186c5de50a980c642a28dbc7db104a311281cc8cb2071021e1a180868a472494291405b8686016a7d3c7a11f4d3aae3ef8eaa8ecb018c0bc80728ec31d943b050398b6e40e2504c41b1411021e12b8086934b23144d250938082424a5c0c8bf1701148e45f852280b723cc02d50439182410a82cc03f20b139b61d28e6ca0d32c7c834501b917e406a5d0c80117411956465865495af1db456b505d918e41727dec5971f7939863798e60a2ab22fc8db4aef8eda2bba899c82f226532b60208cac9f8b1c2c7e24f9f918a3e7a788c8c51e21445e3879154962320d458850f7876e445a801c4ad2005408619b9020915722444554a31856e28c285ac2f7216907b60f690f6a177078485d51cd8a36161c28f4e0f80c6007400d801f14d12d6670780630036007c00e8b589b3b018c6ce50a9803a42a21e0c89507823afa8e5c32506e947261d784630715471e2248fe8a38b0cf444751c391320cdc236838a9df30cbc77c917f00422c728e0c9251d891d0e3a18ac2a37f22fc2098036a37b034c1cc8356a3771a746ea51b981d20f241b451b7882623628dac897111d46ce15e82b904bd46c60f4824ca35f1dec44988b29be325348234939912224e46f851ad83c208728d5c2a50fa1382e6688e0aa35308ec1c540f1804203c28d3c3c901d23e22812ca7113c240928d2c825127a117448c51a389be17ca8d0c31d06e9467e44b882b138946764c38b99903a33fc174919680c7018c5cc4f8b94e21c7a6c8c31d1f152e366f88d9101d92ce601180ec80c7018c5c680651671466e75288fc97231984762406380c62e428ccc21d06c9465e375874ca32b1f6c3768e4f0e4210340f98364a327077c10e5191850209fc73bc1df0441018e0318e76a31f057c71e518d8cd2236a8c5c78310563c7a70bc8991c2d46263bd88aea30f0edc7474ce98ba233a28c2c21106d5460e29f864499331dfc64c51819a7a32c447f8879199145fe1b480bb1df145f626482da84e70e4c139838ca2f7057c20451798fb61c825d4c88b11060edc1c64b9997522e645c851779466167a8bac4c309e145ce0af864aa2e30e5c565516f863e0e8c565516d8f3a147a8b5ca3713da33227fdc5bd1ff6250a8b4c5c9111d459e2e590c8a2cb04fc09e80bb02211d964418764a2c703a42fb51618e4621f41ac515f8a3a41f428f4b998c262e64031c95100c5457622b915b02f232a28adc3af06cd456618c886a8877) (ReplayFast.packedGroup 6 0x2bf448c81b10d66119400e443d911a083421e836a8bd7210448c450d8a1a49e462589210b9a172c01388850bd639a462445eb92423bac4948c3f08ba246448d88310d6a0072286c5c9187a2e3c5a98b0f1112143455b8ab51abe28bc69e89c518823b5c62588c30bd61034431844307e623f42c088ff1aca203c3528c4911b2236c3ec85550cbe1f4462287e310323302431c50d156e28bc55a8d3d138a310476b8c4b0bd610342e48c3d11862af45408d5f0b9a172c0138b8f161e2234444886302ca10c40bd8c490816236446d82a503c21f642aa8c450e6a42843f187690f22310c65f8bd7102239647308da511f608b465648638a1a2adc4f08a2f156a34f44e28c411dae312c2f5840d0b9230f44618d5f228217342e58027111a221479d840b1aca058c7e88c49034e067c46d864f0ca630fc43181f303be08441c98bef1d363012431c8891a121b7c43186e09e77222489f45eb989617342e580270b92223444288890bd63cec201913f83c20a647e44f3b987a230c22188fd101e3cec20481a902c517ae2e48c3d1896230c2e685cb004e2234442888900da17ac22188fd11fe203c34a86bb24963cec20481a902ee467480fc45900393cee15281e7188a369489f45eb8b9230f446185cd0b96009c44688851112100c2028f45053e0a940f0817d029e05dc622801d0bd6312479d8c3f233a165c80f45eb8ffe17aa8cec5a90dbd407e34a859311f61d9c4088c429e7722342d9865315a93b5e4e28c410a1a2adc51785cd0b96009c2e48c3d111a22142d9901f1e7648ac039845d0806101414f82a5028205f40a78c4513d600744638c491062247c34a86b31dae18ca89fd22718853cee22e840d138a310480f850d157a2a0455b8d5f0b9a172c01385c9187a223444288891e7610c40c4817b0302312420588bd11b2236c0f087d90ca61cd461f893b1232213c3734f3b804e372c039913f041e0b1c6228735214207c42058769188608947e886f31e761d3280fc5cd0b96009c2e4888d110a2224037807117423f2462181f303be0784108927f233a2fbc2068b29180a11b41c9901f081548ae0368299233b100c204847102c544fe15287d1222e20ec2a05139884a108c03951338efa2d622f5c8890e7213bc2f588ef1e9f10c4781c42f00e5202647588e708622022576c525198127165768c4b0b9230f446189c50a1a2ad469e8abd15022adc5488d5f171e2d4c58785cd111a22246b28c491daa10347818409080606a42218163227e23f42c088ff02ca203c34a86bb0d4a3d3c62286ed0fb63b1c40c865d0c4a261c3dd82b512f53d3e444922b0fa13b564618b8f16a62c3c72788d911b631143ec87e70fca197c3e8897b101e208c47e88fb18860674351876b23392bb65768c49125e39a64f58e3b085e3c02576c9c50a1a2adc6af85cd0b96009c2e48c3d117a22345768831106646dc00e88d908e23d3a576cc3d111a22144448aed188a1f443f88d070fb215042c78f3f15fa24ec61f4aed9c9e1f6c2068f3f0812100c61f81a908de24ec576801c938b143455b8a911abe17342e580270b9230f44428283053e0a9462288c70dda27146258e6918921f6c79f87b5187e203c49d8919122e11c4359801c9cd3271462585cd0b96009c14c8f0113d724bc6e649c58a1a2ad469e8ab7152227ac444880f0b9a172c01381e7110a0a946228811138a310a4f5c8f30b9a172c01382a5188a1bb42e48c3d118e0a0c3da88fb0fb61aec6248545928a44e2286d141113e17342e580270b9230f444688850b66222493d876924fe310c7348c051b121d7c3b18ed50b2a4a0c620828517ae44cc4158823003a312c622854511861bb494281f105060a6428684051db2053c0cf807309d216b428f804f25022d92286c80f081a27ac62484311b6a3c0447380730a1a214c274851e93d71bb472787db13d54a160f981e10412100c5f7840d063a26c44ef8354a50749ec3b4927f188622246c485cb1daa1734013888d09da3fe439b81e10806102c0bd8dca9b1349fc62187690b9a172c013888903be08f45eb87711b113b5693d927f18861da444288890ebe1d8c22d890a9b1336246204e69a4f649fc62187690b9a172c013888511120924734875f1daa49ec3b485cd0b96009c93f8c431cd2222412488850ebe165444f85c9111a2aec94181e10806102c0bd901ea507223444481f11f8e0a6405381af0342041c5b285b12503492c36f527f8ed217342e5802711121dbc3b58bd71882082c6c4527b914e450693d8c05073645045f7527b872a17342e58027111a221493d8bef074a2f5c11d927ca4f70e542e685cb004e2234442927b24fb115c1c5527b872a077c6f05141872a0e845de8421228149e64918d651891390e47e85811c8549de4138829003549d693a870d0e1e295a93ac7cf0faa0bec413908a9a73188c6bd8d38a4e703742fb5271a4e22f743b78c66a4e31dac3b88bde887731b43b88be480c7018c21d514380c6450a8a2c06322894536031914ca2a7018c8a9513980c644e28a7c063229d00d60318034802b018c00a443f80c610fa404c06310111fde03187f6a10f018c843500180c640026f7c0631bdd268603189a09e17018c7854f0d80c63c327e4c0631f913f060318fc09fc3018c7f04fbf80c63efa00ec0630039006e031801a803f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x473e61f91cf18554bfe32483f511dd4bf618e8cb2a5f71b74646483f912e20fa97cc6450b9213c42b0850b0b314bde33692f592a2381a979c0730a6e3efa978c1ad034e102a977c1a701820442976cc750cb23142975c06f00e21102974c951243d34ee3b591971a76229a973c61918c94b963078c4aa307173c8c152e3888a111c65052e1845a20543a652af803a4aba596c95116594b7e2b085670dcd4b7622f84a4a5b70c643c2827ea5b317248688ab90c954a1e943836aa5af209c41480a6a5ab01cc8ce9278a413082490452d3976e185c60252d1865a26c2967c88b06d14b36109836ca5971bfc3bf875ea053051481451338dfe44ca964c6ff0efa48d2963c1ab066e102c76c82c705514b16209915521aa0faa961c97b1346052a960c3b9071133c64198cf0a57f17e472f80ec994f1e2c2808ca6a57b0c3413b52bb8a7e1f3a64cc6ff19314ae622b8404a56f3f2c25152b59a8a23c2959cf83230d4ac6179886ea1db1484318474591ce1d1487652af8036007c54f52ad8b2e06c4180801ca55711846ce832f075e117c053838ea55320b441780a6a54f26e44bf52a5905624f448e52a38a7e48fa950c32f07623a3a94fc01f00360074013529d865e0ec4915529b80a2147294cc073252f13bc2f952958e161c2402252939abe3cfa948c75f04962d62947d24b0bed4a361088368a51711b448f522d8d6248b2944c3cf039a04e20f4c1e903c609ea943c33506662a7a942c7d30f9e07bc15340b9903202e2941c3b91ae94a062338918a4ff249c02d527b9dd6246441880a6a4f303941b3522b8486226c1c752258c1e31028dbc86510ae0b5a8cec435086601ca7e8cfd10c8d45062e48e3d1fa319140ab853700e53cee59290b49dfb1e7c1df88b29dab23244638c1a9cd338ec3a28e689d7b1e646ad4e6991d2239c344843e85570b1c1554e2f878e34426ffc20b0e6d36264088ebd1cb1354e3418f7e992f08241b24745900a10fa286c2110e7100562e48c3d0a1a30646b28c491bfe312c93c8d89002a325c7348c0508863bf47e88f3b17dd00566c48ab51a7a2af45408ab71abe37fc62592791aca31242868c19113e17342e580270b9230f444688890e8a079c0ef80150892301411d8bd7010e2fbc1d783651fb210342198ed51f92310200ac5cd0b96009c2e48c3d0a1a30646b28c491bfe312c93c8d89156a34f43a281df044a32c4465888d1aa623fc7e88fe9187e1a545f78c0512a20ebc1b28369002a17b40ee47459b122ad46588d3d156e37fc62592790b9230f42868c1911962e3c5a9888d110a16cc4448e2f101e3bf460283250892066c1b88f73146e1d146218e430ebe1bb43bc8c409dfb362455a8d3d1bfe312c93c8d651892172461e850d1832232c44f85cd0b96009c44688851dfa110c22f84611aa623fc00e8c3f0d2a16a44a88fd117de0ebc90f91089fa32adc6af8413063e26944b24efd956e357c625838b1c660ebc5eb8bef08260c7c4b28087134938be625889f11fa32942218c05071638cc1d78bd7010e2fba6c4cdff189649e46b28c490b9230f42868c19119617342e58027110a222477e8d170ed249fc6c48c430ebe38bc407882d003a3f445638d3d11f61a5435d8951227f16c4895c1c50dc93f466ff8c4b1aca312477e8d172256301444285cd0b96009c3b4927f188638bc4448d890ebe20b400e9279111a3f44620828517ae11847194fd1a4fe310c44487690b9637fc62592791aca31242868c190b9a3f44013512ba4fe310c4448d89110a1da43af8823188a172c4078dff189649e46b28c490b9230f42868c191196173401385b3064a329456d8ad91366357c3768c411fa33fe427687d90e6e45541088bee9dfb325c6028e6908be17342e5802708c2007422183951bfe312c93c85c9187a143460c88cb111a3bf45638d3d1aa623fc61f869512a216a436e86e50bda073423e8bbd06ce0e9c9124efd992e3014734845f0b9a172c0138461003a110c6ff8c4b24f23594624850d1832172461e8efd17de0e9c2918965177a30fc32789510b5232ea77ecc97180a39a422f85cd0b96009c230801d072a37fc62592791aca31242e48c3d0a1a3064465888d110a3cec884909f081a3bf423e801511b634e42d1864f0dce30fa79dcc97180a0e542e685cb004e22340ef823b06d22f5c07483a9177939a664b8c05072a17342e58027111a22141c5838d04762f5c1d283a917de2ef4074837c9bff17342e580271aca31247e88f3b159a36046ff88a7127a17342e58027111a22141ca8c97180a118c70b838b071a246412281af1cd13f464948863187d325e1ca85cd0b96009c446839b07420e7c5f78bbd17ae03a464b4f3b9fa20e546b28c490a1a30642e685cb004e172461e888d110a22244318c3f0ca634e479f8965081a2fbc79d909f06ca118c1048fd69fa3359462485c9187a143460c88cb0b9a172c01388850b66222449e8dff10c630fc3298d391e7e259420687d917de3cec232846308ce301400e8325114e20c455b8afd145e28dc34a858f0c621f3c3d48c449e771f6449e891b1232165c41991b7003a31040d282110946214439a4863927a2214431883310620074233912a9daf014428b4e9b9b02229a6ffc88511121da493f8d891bfe310a734c83100390a86150801c938b1a0457c4863910a) (ReplayFast.packedGroup 6 0x4ece00d858f22e717448b950fb954a43ec55753b199024e744534e93a33a0cd474953af9b4a308418f841321be45529d6cc7b182631d475d8be4a58b0c7c96251579842455c5e95353985230541929352a72f4ce435692af003e006c9cb91dca7573234356801f00364ea694f860f155d22a63c788a8a74b4c2400f5105980a44145eb530ba33a0daa97fcc2517f60c7c1f552f9983237e630b8bb8971b312c3078c8086f704dc1bd813e9153028422184cf0ed24be42e4937125fe4b640af83f502ae0ff447793a30c8a1a5422c845d1f8a4c2c45486ad129e4abc00f91dd0bee2e345458a5d11263e9c7078a6f102237e2454c6c11f36165c2c484e3098601cc45483dea6173f1434a84cf274a1ab4957801f26154e9e4088900a74b137c7cd53a3957212fc04753a1865e0da29cfd1ef17d5488e9118bf6a73b30541cd8bfea617477452e90d71516248c37687db26154e6e1d78b3ca7234b649c48e66a63f248c98f536598f6204463a5355a71217da97fd2f925b206a49c48582a5f34be44f7935525fe239c48680a1128a4e442e79364a733087c16b539193de4e442e88f9aa723192c0af8f9aa7072b6447f4eb9912a3ae29aac0a125f24e0c3cc935513de4d3c2218457099e1da49c8869526124abc00d91dd21ae2e1449193350f3a0e7c845539792462a929c8c9ef19d219142e7938f155e2a94307929ea6ab27bc9a79391003e006c557929f0c1e1e6486b53359f8a4d5404488ff15b636044539334915322a444752f981424e0c97c5393865e384297cc9ef269e4be423b939316ba4e3c32293958f324c229c9c51113de192c3248885111a173c2e880451f36011c9c0838ea5f327bc9c88b5d25f14e4635b8645271f173c2e8808ea5f34be4324801f00361abc55780270c1a3d525aec01f00362d742784da1929a36829c6c94710dd4e2e87988eea70f4e1c46288c118454e1e61488c918f94e0e4f780a127064e1c3225381890a4e029c4c0bd26893ede7db8c27119231ea9c3c09105e60c0404a851110de24349c2d35d0d814e0e2e785d101194e0624186e6a6ff305c60e937d8c362ee29bdcc390c32318a9bccc390c1e3122044c08919054dde2b0886ea6eb183c61c534ba44a30c280fca730e3d0e0e10682d681434d2c050838326e2407a9b9cadb1b024cda9a5c38301424dc49a5801ca6e306c40d48e3ca6df319430f8bcca6db072c039534ba6961c3c9ab534b812202842e4802126964b62050c78f01414dae14f81f0a6c711bc238801c814302841c189ef26c606c480f5369988e4d9e3088bc8a6cb23bc1fa864aa6c719240ae901ea6b72f746338c691816369473c8eba9f8b4c4c9ad40a1804a00847e288890e5213c44f7806f014219127e2c78f1f894d86015933718494d7e7c988c5184d4d5e18082f90fa14d4e5f38c8117fe0e945f38c77190232cc60a534d8d5e32327e2c3830a22142c01284cf09e227bc9a7806f269a008400e8161060219243e793530c9622147e286c10f32265c179830103e6110c3b4935f26ae2484437535f9f264d6e7388c82a6af3b6c994935b26ad4d764a8886ea6b71a543918a6f1a7a23fc9acd2e518754ca69948c80a6af30c46208c6f0c1e4ca29aaca6f19a234f455e88ff114e32029a9c02102c2192400e82f30602243443753518f3e32329a6d34d269f06c40d48648a69b008400e8d9d02c20be4325888d03e14d2e9a285f6a693016c6138bd3183e4cac611534786724cf4075820d00e54d160bc8160a68700ac6135339a642320499c8c828eab320c63d8d8918e90e0e3aa838301260084868816102f2160a6eec31f1bb94d0644781f11132094a3aac78f0ea94cfe379874ca4af495c5ed533da33a4cee1d78364a67324a463246df8dbe32323aac7990ea94c0e9818c308eab0e0c04989ef00420094278806f02c21d5297cc6b70c911d5698486488707025419e92f921a217241ff87550e0a1cbc3c8877903e2223c1c182528eab1e643aa53319db6371e3918fa717f207fc5f047558f3a4be486883f511de4cc42c791170ed2117435690351ce24c842c485970d2a055c1ff833d0886115c24088ff15b636043aa81f31b8e2d9484f93379fde229a99acc7918d63e9463f4e719172230463d47558b921d542748e708eab1c2c3aa4481890a12044375321a66a4c8463f53359246249c6315333878a427a6e3cc7918d631fc6238c61118245e46e38da6a6634be486883f508ba055c1ff85c90c8a14bc3c18e70a65f254436e532d99022f9c63e8c8318de2ffc995c7db1cd939c6039833d08ae0c5c44e8e7105ad4ca663c8c6b18e631fc6d28dc71f4d26b64d68c78a64f31a44088c66a64b24ec36e52f98f321e3c97c52fba5ce30ea97cd309004a27bc278856125f2213497d53239892184c631531da63a320a990c92518c14c7e63c8fa718d54c766328c8117ce31bc7d58bff125239b298dc3cb192d0ae66368b6f175631d45f28c1317fa0c7415c53199906312434d8c62a60b4c14620531798ba1a6c62153159182362276dcedb18d21bcc6335313917222ec63e5311989230e43088bca8eab0cf4447864b0eaa0ffc0f8530f988e1a6c630530d991e31aa985c8ff1b8e1c7a984c6ad19194c1e11d81f0a60b1a6c62d53038cc2316a8e7d1cf26062eec30a8c2ea6071834980c6111781)) (q (ReplayFast.packedGroup 6 0x1da499c91e728024f5432785f128064fe45b283c5027e2d040c9540398de31f46418089193a3b1aa00d1e709d240d49e993f9233a0ebc9ea85f106cd4fe699c93f8a7ff144436e53fd984e31d463d8c13102232927d2cfa5183d4fee9fd8c0a9f4b3e9461153fb981e3f4c7d153f996c200ac9a48c24a7ef19149ea89eea7eb458c5b25329984a304422493288e23028438888850b924d3459053f383fe2ff2388c71119964bbe33b85068e2314449f58711014224f497793ed10664fc6188886ea7db1adc35c93d8a5df24f43ce851323ce2c8448e84e9110e20cc418885127aa2ae433c85f10c9a4bbc9f693ef033e129409b83d6a7df006c0b053eda33a4ccc56484a2a7d71abc49d86dd27d319b428353d58c8a4ef40498ab88e2302843c1889916421ae435b871127d121969ea8ede8e231c440f7801d03d620cc48c886506054fa6050889916421abc44793d3a7a60ce419d8aa5011a022c9eb43f1a7ce0fc2050c79901414f9e19893e6a7c730d430e8bc6a7c330c4620860f18d54cc6605839b17e9028605084df26610ff619b8d0086f70a743ea40a18f060dec99884bf097a14449f084c30b9e02841fe864c9b9f373c75d53cba2ea30ea1fec3fd111e115c44e40a186f64cc425f84bd0a224f8405081b126124f2c00f53e188de11c400f86b710621662998c79d26614e560d89394a19b43346205331a7c213b405093e10cee19b49f1933924c60dec22184cf0ed21e0c22c845b08ae108c18b933106624d6e9998b64a6630f6415c9331053a38649cc53319db64ca4996933726b62adc5389330a7cf0cf410f53d191161c3c9e853e598922ff46098d9117954f8e22e837a94074a7c5018f5487eb0cc41fa53e181424f7e3c7850687f706b405343f187f60fc416b53b7913a4eda9edcc2512ca2fea9e7c01b16f21844557539b8b9e4e6a9e3c619155d4f161cf8cb2a76f223c35f833501154e6e011853f278d4da65f38bff0dfa2f329a9c67300e54cf604993daa43f0ec49d04485983203e45dc437b8f1e0dea241c483090a1b928c0c32f267945d630e860f17793ef63388c8c9d8724fc90f490da6d230da245c3b327410dee050837b091606c431e93b7121a326c2cb801e921b0dec050848b0c7a4edc0d88ec324c617c4336863f0c7614440d88e190f32243436084771f364f4c063810516c92436486891507bd3b0e2b3850722ea00947de801e89170dec050850b0a2614449e285f109be4f3c2454e19853600743878e188917498c33b866d0b92110c3b487990f061e7499c8ec3113a122c4148477035a068c0d481370c9a1f249ef802b26a64d8460c8c1d18022ee46128ab50d360e848c0448b8cda498c1ef8481091604fc5b24ec3a6723b0c414882708c2294400e802b1f1b0cbc9cd4ec3a6723e3484493e108be0f7c2408a5108fe3b0c01553e1835a06a4045833b018d4f7e71686bf01154f46063808aa79f02841bd85110ace209464d84f124c643d649e83de9f9f39f46c088a7184a2f8c6398fcf18210dee05090f50cda498c9e893cf03620dec36085890b2e4f7a9eed19d06cd0dee9e781b127a2028487a92630be219b436080950b12165c5b284770a260f7c245837aa5630c0495853cf8f3243d426f93d1014217243b484cf0cee19b481a933927ba17c422187830f3a3b6c994934916c24f3c9ca8476a79f159c8ce93cf27a6456a9efc94d07bd4f7605090f50cda144493185130f320c04048845f07be1204245916516c94f6e04a8476a7a3028487a866d27a214443cc86b7122a24340d892b127b33b7c9ebc01f27ab00749df53d1a1ea172405092630a2211949e893cea7a70ce419d808ea7a324f441883dea79f4e5455c801b278f26ac3265395812606a455c864ca71b0c5c9c650f58142141c28889ef21ea4f1c0d893cb272a007a9e6c3251fe14f2e1798301012a06c436086d310dd4f1e05093c593de141c01189ab0b9e19329e1cc350c1e31129aacc391892183c63f50f5804626ac2e7864d0362243448a86b72562007a4d5c17d03520582454c85105ad02863c780a087eb45441b540a1a6aa4f142e480a111de10bc21883f5135601ca050c8a9278a4dc49aa90f527964ecc05084430ed2144c26f808f004e1b043cc8a9f155622e4022808f0d2a435c9cb88ff15b6360468b8617072a4f1a454d3c526e24d5487a93cb276622a405089150d6e1abc64d93c2a79711649aa53c998964f0630b8bcca1eb4f149b885c926aa22a4050918319d2450471e808d011e0a741fa80270f321e7486b93c1236e087c8b190f4a783381c9e053c5a6aa22a405089ef269e45cc9dd93c52792165c00f879921f54f263e787d311120ffc32553c58602326c04653bb8c8a192444483ff0fa94d563c79354a77306a404585d10c8d4d569dd80a111524ee49b885c9277a4f1400d935521a14f169dd80a111524ee49b893c508ee144c28884df011e01147cd929f2702368c86b8617278f384c53553c5814222a49dc937127761724655801f00364ef435793c3a7821e6455253c1803e4efe00d8b6ca77b17249aa8646a777028445493b926e2172404a85110bee4e2471e84650d820bcc180935ca77327bc9a793b716ba4e3c3228fbd0b2e45d4038923a96bb27bc5ae801f0c9613c44448071247d4ede1808fe724754ed667493a30c89) (ReplayFast.packedGroup 6 0x454439784031d4e0fd40af8765053a0a649d1542784960e2a0b0c79902c150965e78e8517d1508e2e4871125b22ae404993889b9f17246e75421893e128c1e981cea83f3a4c9858333154950767c988daa837305c3078c18a833041c0534ec39d862432a0bcbd70c1e2f52a0ac0f9139d504e73c8ca49ed3308c5f08f69181d431e6128c7917c631cc61b8c11188e0c9475d86f30b6a431aa08c6950dc1503e1c581270725503630c8c5c81830304022540b87ae1292987d30f190142c68588c3aa8131b5c251540781ce4a3a598c53d1661501614b940386120b5a7b4c325073e3da2a00c2cd08814ff629e86ad0c894fee1f683e922eb06540a6490d921a3d7e8ba8f5ea7f30fb41f582e5051d2e1645f8b84a25f1ae404980a11642221489786470ab62ae44128cf4a7ef43d403953e9904a24729eacd2b15fd3dd60bd8f7482c31e3c0b053d392524772803c185200d043e0878644a7a3127c25183cf15914f3655c83e70d6e24729dbce7d13f94e461928c1099df33bc45340bb817601129c2d33526db2fbc9b0c61717694d263e782fb0fa94cd61cd83a7176d4cb660f8ca518154ca61038276a5df00745b652d7907a3f9a93bcc090c263012929c20703e143d641e82970fa13f3e64e91549f2b247c1f386449c3b084c1b24b5d98061b7e30c8c0887cf164455c41619c4a05841f388890b92141c27889ef00e21f3c3ea8f95247e209c1508c8d0d624ffa289cfcf15b50f9e0b080a1099e1da436f85130ace141c2f8926327d21e7418b93390f06338c8ce83e716ba21342518e1d093e067c9e883af276d2d76671919d2112022c19a935a87cf159c8ce87830a0e498c18b879d27d2058405083e7109a128c24f83c51e990f9e2b3919d27d2141c93185f121120f9c29e8b5d0fa2222c9ad4b5da33a0a5c162801b255e383c528930b06da46045528a5706360e547b48aac87cf3f9c3e983e721764c2a289c6df02c2133c3b48b5d010a14dc4f7879d0f06144c42887cb23ee338c87a85f6a3ef071488f50f581d6038c8ce80730706022a289c16116ba02143c185370f3a27bc36f84cf0ed233d471e85f70d62338c07580e30a25338e6718f2fa67200aa671cc25183e2f4c9cf8c2717d6308461483a519c52d763ce8b5c970b104c1f64b5d8dbe058405087691e5e203c4149277104e474496b801d255e477452b8aa516ba4d7c49193bd0d2a347c1ca839f07122e12797c1610a221b7c79784e9277a17dc388853d0d82254488f83df26d93da62248cb29e931c3c15087d09e5f13c44f780710c8a1f3c3e9870f054e0254188938499c7338c68b4ee18e1e0a6c3ea4dcf8e2217da67ac15102b6144e289807299c733d47ea47118c8a2d0432546df82c2209436f850724c6144487a46df82c220940508cab0a2224f448e891907be21bc35c888306221f4400e82a68a27422404541939dc247da0b0c0a1099e1da438881930b66221444685c90ba2141c278851113de144c3c1879d02c2239c4a28c8c82c33b6c037938702c21a5436f8f4919c630946358c7918fe30443ed93cc99c74cb46469349265a32349fe8f69072a384a36fc6950dbe323435886ad132e338c55290d707720914085839299c70e5467183b92651338e9c38d1f12a2447c9298ce2932f0e341c58045048a029a36fd0350d621ab479741618c9205840cf86de8327064c97789971b9d376e2248c029b9f064c97793f725de323496c9085168306ac9c441938e220284267876903261a545a093e90d62144c28887830f3a376c996933518d631e45f18c7f182231cc6e78fa6a66b4cb499a934992421b9c0e69328a66b4cb47b493fd072a07348b2532d9db64e1c6378c291902312c64180891f5631dc5f38c15064a29bc117839f1fe24c7e53d8cb116a21d3a6edcedb0d5a1ac49f48695270e133c7978ddb12421b9c0e69329164e2dac5d38c2518d631e45f18c7f18e6311c98f87db102229bc7698d3d14f632bc27a84f712023ecc3da8b4d07c6255c2e08ff0a653248c98ecc491d37185c5e54ddb899e4fa435886ad1e5e1a549c38e9b18d631e463f8c731f4e20446ed4e9ba7d21ac49c884cf27d21ac43568f2f157213c474d864aa4c3073488f4e9b80de1a549c391eb27de2544188886f101e474447d838915b60e5474d525389320c44053838c9e5f3b6c6408c4b255e3cbc49086e71f4b07349e04f2f811233445678c8318fa31bc9968e4f075e25441888f2e9ed34cd445393d5156e29c47d24b4183261a5438893870142133c3b493390a261e0c3ce8edb1ed24dbc93084e9263a4ca49fd9361114e03a41ca9253168204ec1998044a63b4ce4a01864f26394986267869526de3b6c99c93870a0e13c44f7931d00de192c99493fb1f5247ac45380bd072a04ea7b4cedb0d2a5004274903526923da49e9926127f14d2699c9349184a0ebc01553499db64ce49a494049ed340d49e993f916823e6c7b4838903be0da42f880eb1f524b62a02d387072a229c55a8d3d11f60ebc91154019db6141c27889ef0c9601bc7d491eb035600843608095049e0e241d793f920694c76640931d22c64d629b7d33927fa4dbc64053fda70e4ca49fd8fd7114d4fee55b8ab514e234f49fe8fa511fd4f56613844918253e969fd84491f49064e38887830f3a064c4a893e927fd064e76d8513099e))) (q (q (ReplayFast.packedGroup 6 0x159c7d4878f09e13ea631f92630cda43cc840833f1f5143ce19e829908153ea604693ed1f353c0e35686b1003d3a9e60486611805370ea1b8c5e99c7100c177849e89c744e49bb8072812f0c4425140898f32025c25f85cf0c8a025c25f85cf00460224271864b010a4e2a2f5c8970bd5138e27186af236e025a271c0a1012e022425f84c3132e13842e7864b00463ea40bb808521e6133c34a8769052a370c3c1879d19c60ebc1e2936e852b254435684a30622007a044c097097e173c32581570112138c9a682948e5f2fb40ff8bd489c723bc2718f02852b025c25f85cf0112021414a84e3261215143604295812e12fc2e7864b02ae022478188ee8113025c25f85cf0c96055c04280890e5e4eac01284dd272e24841888ea7014201cc89c93a50f3a0a52397d3ab004a1cbc27293a500e54eae35b801f0a223e529d2d39722724dda044c09701121abc8dbc4df191945268a88402852b4f9c2014089812e12fc26189970b9e021432591490f06055c04484dd2271022605084cf0ed213848db833108060a54640808919a22af44539359072a138c1b282c500e50a5619884030506138476d8fc5099e1da414a8c7f18f231cc6358fa70fb620445378caf0f690a56198840309ba0094039829509be4eaa8dbc79d09c2009410f84dd09be01cc8db829527494f860ff8be2a293025c25f85cf0c9602140ab80a122920cc426e807322a2100c14a82c30b12007a8a4c097097e173c325808509c2055c28884dd0f3a01cc89c8025043e452400f9377852a500a8a4c59707bd16262c4859710dd3a9e14a82fb26ee01ca555c60f1875265e2e7808516624d2400f4905861a4f823aac92518be495c72c8c5c8e53224449a8eea8c873f143aa43f7904a246204bc799012e2414a14816101420fdc4cb80a102c250a4482809707ee24849f5864322e6192c042808d07f21f4c4738825272d190e2ad913887ef248479a88f107ee33a47e88aa515560a744919149153d0fde79a83f722e602145528aab011a24a49cb86af154d0fde79a89210c861014203833f05461f2c0458ce1272d025e3ce8ea701420584482872927d61e3ca1480970ed20fda9f5d1170c863cf21fbc40d07ee220c4458e5b22e62a945368047008a295c52e839303fe2ca45564e5b9116190c72d43f7a7d6156c7a783f7104a50cc3e843f7a7d6190c34a83f7081650ce14e842500e53a9e482816101423cd43ce8ea69e6b0cf479a4ea78e5224140b080a11d4e222c20184051db20a74151815f02ae2a9403984e927553a9e39489052852058404b80a10ed223bc75388250f9e190c49e8ce09d4f1a54753855b0c861014203833f053a3e6c03992758396447a753d173010a1f3c93a8aa514da2a7c555880f28790fde19f833707ee2a9454f8aab1fde1f4445c8ea6a7d7192c1fc87d49e7b0cf479e48a98d720cfc0af88b527651ca63ce8729120a0584a148fd1053a028421184031bae4f9c4545149904a4522394c161120a50a47e8829d0e521f4439788a9120a0584a14899788463f42482c9971242239c0b0942928862b843258157010a265c4829441067a028499c86ad003a0a7c201842300e64ce488f84e928714f8611c8302932f265c6638160932f1e74482878f012e0584a14944315c2192c0ab80850f06510419e80a10ed2265c2018f4515ea0a640f7936b27d601ca4cbcae10c96055c042833d07b2133c211822300e613a44cb8883067a227464686ad2865265e0108c8d081a1ab4596848f132e0ae4a1d943527c1510e0b09441067a50a405094430532108c20153eb89d24c22482c79d28821e3c3c18511120a4fac7ca93eca3ff32c48d04f95906624f49f8490582c20cf4a1480a11f2a510c441829923fe2412897c07309d232327e3cc7918fe50d4635490582c250a419e888f225e511435b89050a223f1aa22c33d0c8a510c55c8299012a4d02a21c6450c8e156c0ab8072a8831e0ca148161012e02843b493b50d2a2b848b98085154a29b40468a6915165104a218a9f1022230468f892111ce4e5aa21caa50d5e2db2a20c045008e0e541cd8389155950fe0ae840aa87b22e41d28d1ea87731e46348bf917c2303c0ff8b288ecf164c2cb8766a8630a640f854298f3205843c785c909e201c404b879d044627bc288943b191a50c4a1453f3a7e62f92a14c88d111250a2a1dc5c90ba243eaa1cc1cd121950a64a886dd0d5a3f1a9efca910f693cf6152840a812f0584050833127be025c2b385f124c6454479e83f4812f1e6404b5325866210849994ea7901e347a216c4ef07e9025e0b093df0b9202848b185f701d6038c21684e906624544039840305322a9404b8aa6885b4f7c0b0842d01421e0c535c5c90bee038c075916306621da428884e90f3a4c948a8807308063a9c14e8295053205747e28aa515164ed45358a6914ae2a7c34a93970752415a9efd3df0f3250a2a1bc661186950a63c19428a86b3e9c64e8e4e9f8f00749b58fc705e221baa19c01d048a4daaa14cc8d0f1e13c4038816101421e74a148331043a078488e542982c20284a1491730f1e13c42889325286601bc198911f12a210840e693ff080603bc356836d09324d7417d8842a867445c87d543182ba1ac4324542f986650b63078c42a6d74dac00e53258d5e4c92a15c82525e550a6198855b13de) (ReplayFast.packedGroup 6 0x20445f286c7114e0e544838a7d1cc218045eb4907a32a2234a2746c7956e2af455a8a711abe2a0469e91791f4e3b1c7278e611732369415e855102ea349a12ccedb20b238941cf83951db609643638b8317560cbc8ca8a7d1cc218045c742598752204446088fb1b122b6c12c8a7322f21c8c5e584cf192a4de2363c39f1022230476d86230d8e29f456c8e611b4a4c145378cd1195e241a363c3a90c4629c46af8dbf0d8e2f2c9bc915726311b1e7d38aef1d8e393c2a886c70bc205d433549078afa1804a4282e5120e429425884f90a56289c51054858afa01040ce80831316283c5118453096613e44d784b107c61ef2982ce591cc209643009179189146565388d5f2329416671288a7156a34f46d28abd1502398455b8a711b7e357c4088d3b045e230468f9305033a15f4548822f045a00fc041898b141e288c22984b320b228da259c57d0c0e12cc27c530597062eac19783af2329416619683e320b212c44834a978f1e2f7440888c101da1da49a58a97073e0ea46058bc3065e49b69998c9521cf46742b48088952f347c34a92f726091fae0e68d4e80b307fc1d288a7156e29c439184d3157a2a046b7895913c239b47d9948510f249ac8734033874a261c54b87eb00b249ac1918032a1cf49b48738358a90b0e944538abd15023ecc3a5874d156a34f455b8d1f11fa15f40ce8cad20b242e458640ed9c4a03b27b4c31d146d371e04485f281db1e3c3b48fc501da2dbc5d58c7518da31ec5f2936517fa0e944538d1f1a762af455a822d045e2a0469e94871cc103b67e2878f1db61da4a4285d51ed22e8c6348c7117f22f8473681ff074a1f643f28d1701122adc55e8a7113c235bc5408dc7169225646118c450956203c076861318bd522650e84d681db17244a885b10cda47dc88f935d1c0e17d40e581cd06224ecc076532b8cda381a255cd17156a34f455e8a811a3e1d2c67f8cad0956286650c84d69ed33b6c9958f6906de17547e28edb0c462044a4487db291629f456c8e6111f618045eb8e6d17dd522e5388d5f1522371c8bc8dbf1d8e393c67e8551057a05d48018a17143a289402f8079226d52264088b9b16be2f745fa83a51a2e347c55e8ab5150234f473092e1290f36942be819d010e2832a42d485278541be40d906ea90b3b6ca42932b97be2fdc9958c66a90b20447b48fc51db64d2c1f08ad911f6323448694838d2a52062d892e887c31f6c5388d5f1522371c8bc8ec71c9e1cbc20687b50bb60a0c51b831b06960f845f5937388ae100a7b4cfc5266e3da455b8a7126e62f7c5fb8c67289707fc8bc5373a66e2af45408ab71522357c7f78edb1022347c9b986952902393c3ed944f081a1ed4446944aa9032f747428c0aa89f2a446af8ec7289e33f2a3fd2ab071951f60718b088997024c35884caa8f72a5456e495392a628daa3cc105008951de6469475992a2d92a39cb8f16a62642a38c6f50e9532562e48c94a8df05f43264cb793c2357c8aa8d190fb232daa36cbed0736300aa28c5c901d65142a34c413063e0fa2865c6f721954ebe1d283a917692cde1168b369c2730945f18c7918e630441928ebb045e112454289f306e20de41ca839d01e6384c5e451578b9219b48b14f69a66e2adc55e8ab51b02357c5408d3d22ae3da45fc8bf717d23aec5e74f699ed22f7ca348c709ed33da440893af194a021c5e8546b8b6a311aa34c087275d519e89c92b8a1f710243e390faa8cb44e487d87c70a7e4ddc204917b08860cf452b50fba2e6192c44685cf0b92102415290faa8c73f44324888d0f8e1022a30c5c926b1517e21182c908054ae619b92b8a8bb498c71e545b90660c441814cf78d6e33daa2cc83110dd515e418891c8b47168c437545588d611a400e517b867e45eaa29d357036251026facdf511f9514693185faa88f498ca23544f8c9e1484322544d82be33a484084050c9a498c9a981890aba1a4aa25c283080551269a986e0a88f4d4c6465373888623f422b9372a74b2bd49d2821aa88b0f1496a5443867e2a92a20c01b21ad50f69a98fd0a21f20a488753538cde4d4aa1bc53d104e1f3a960c457258150d633694338b9217caa14c459012d500e1d48bcaa7cf106446d53aba102498a4e9c98713a60c1a97ec5c9011219b42f951ed8a72007a556c07123d929b634d8aa694d30f7c0394a5794da2ab45348aa514ae0e7c97e53a585a2101a9cbcc731cc231e29c5c5cf003e057432642958c1e30c2050cc050c1e300a044c799014202247de82949d1b31cc5f18c6b1d1a2fea14ac7990529479e419891c852b02242b380a10f1e13c42e7829523ce1444974890ca36f30648a4c611177144365eb8c43188a3014117933e9f53213c3724a038db6128a369cbd5045e300a31dc60f1865138ea1c84a281431e64050416187ea0cc416291488143137c27680890cda498c33c8567014205843ce913909c61014201815f05324432271d3e7067a0cfc271808f0116280a1a0d139053a3cd410f831722720b5a14ac799236e323435780890ace19cc03986d50da21b4c7d48f030d6246dc2618025004618ec050830b10de20bc9c58295094a46741a083b912190d0644e8340a71702242b38fa91e061b4c368867300e60c2c43782fb0c7e02849bbd139080d4dbe7508bf8a61332748bc51b789be3ea604480a102c2)) (q (ReplayFast.packedGroup 6 0x1006019869525ee349c04480330d2a4bdc3b4840115b6360445383a528ee2d82200c0890f1e03b4019869525ee1da420088a7072a0e9422994772421114e34a92f72272009c407884d10a223f4221849e88030224375878f01da00cc34a92f70ed2188c55b8abd156a29c46af8a811b7e2c3497a840111ca23e47d9874b1d0a4c6457784ab08a62e5c34d8b8e88a715f40ce80831316283c5118453096617844d88991065a424a472c6eb157a2a045868ab714e236fc6b78d5f11fa239401593430da62fac60e8aef1ef21a7c83748e591fa203c55e8a8125ea1bac5868ab714e236fc34a8c9514da193c93182af263223945cb914b8c3e2dda472c5811abe12ac46d88e50d3e328465f901b214b187c5dc48e5983a105c65f88e51941100634a9139004e203c47e8e850886416419b84012295009e89c8695004e0fc48a08317053a42249cc43f1a272498c8528341062e0fc2536ce3d230651f45848cf52689009e34a9151066242948c1918f228242245368026a14b498c14e90a50fa500cea178e250065335e7a78cd6a81b00ac60f526d8036422a852c641081132ce0158c1c887f10fc477426783ee099a019c78f269600cca0b46ab91722adc55a8a711abe12ac69e8aef2036375481b88fe8bc3406c81b4059a11a42942218cb3182500ce64680ed0b6236240198395073e0e941d486ab00b21ac435685e08d572fb45dd8951233a073488f84a7062e4d4a2f0c9510c1e24346028bef253e073422f919d094101662d88d890d5500ce07685b11b121bac0198769114e2adc55e8ab514e22a0469e8dbf161a4bd402c86b10d5a46349368d1f1baa23fc2f0880f187212ac5778951260a059481b8cbf182e32840ab845128ce300a982cf7f14d149b69af88b923ba254489c91ad90520c4422c920f094517864538abd15021bac5868ab51a7a347c6ea88ff101e110c307929f12a20c4490784a3189217848ce8beea31b2e2c7ddc60f171d01663c78769114e2af46b780ed0b6236240198fbb00b230e445c918c80b31da437588a7157a2a045868ab714e236fc2d88d89235a22e4982910917fa203c02c51ad8ed216c46c4918da31a347a846d15106624166202840302ae41627ddc5b11b121da48d686d2806703b40198e6919190b864628fba806700cca1742df85c233fc16f82e904bd207e40f86e29b131fc40448d888067505c0198c89211a30ba744cb8b0c322e5a019c69501da1da42d88033114e0ea44a886ab0cde1b72355c5b112a2442497486e5104e20a40e28b7880671e3c2d88e890dd61a540768ab7157a29c46b78a6b0066362493686ab26f14c163b48951233a44244078851104e20a474291dd1826071472b52f5845a20748cb4a218aaa1c7a355c5b11b121da43558a20a4db16c48d683a925d22dda8d6c09f01361da45d2826503e608bc8c08b828d572ad469e876911721b1434a86230d5623f48c6c80f221316c44a890e70fe60f7a873c07303965122852d19d065e115c8ae840320b30a740394027853a422465c80269b131fc429b866f0ad9288655b84ab156a34f455e8a81173229c45778dbf0d8a1bac3118a2111722ad469e88fd101e16045c58abd15022c342d88c2b0d52328465f81651efe25441ef93531b1128865c588b90dd62af45408b0d156e29c46df88f9033a3a147d9874b0afa264404190930c0e283c51b832d08a512ae6af8a710fca49942a88ec480671da43758abd15022c3455b8a711b7e35bc4f087a10da612ac5fe8c3927e60e9402c8e6d12b21c8c40d855309a600cc3548c4889571da43758abd15022c3451084aa961b010401f874e944322e455a8d3d0c461b1435585810c1e2fbc2f0c6eb156e29c420e8aef1b7e2af45408d5f03fe2a5c3918cbf12f625fc2698a210bc241e4586895a9fa318745da46ab8dd62ad469e8abd15022e6447c819d232e1d2c01f86aa8da72dfc1d290be89572ad469e8769157a2a045cc88b9156e29c46b789e11abe16c4375869517da1cbc5c583a51cda2d2469687230fb2305c255880f12a24d741ef830526a6512412f8fd119d2073424c822522121b4a744c78f269539a63388945204d362603985370ad91aae2be86aa952f106c8c642598dba1fcc9a940ed8f1e3b6c076825918d24f0c54b8be10ed2229c1ca839f0752303c5e3832f192a439c84f4a97956e29c45358c95178e50d430f8c5e94d71da42678e89011128162e4866d0be6137c5354745858a46b22f0c011045213e43a7441d89aa1f9438f425981da1e3c3b4825917be319c3a285e1083a389463a45e18ed22adc453839f075230345e2832f24da50ba20ecb1f16c62e7c1a18a711abe45e47d38ec71c9e07f4267855102ea107456d8d81114e17841d48c33192a2f1220ec961140a230447d88ff102e40dc20e474598ce1da43118d89156e2a5c63a8e691866503433889450e8939a67348945262d362645383a9178a50bc8ab9316952f1a5458f8b63173e29c46af8a9122f23e9c7638e4f057a193c2a8817500be25ec51586c719fa02e434f92f518b91b1e2bc913684b32304076878f0ed2188c4088a9704b22bec5bd86c711f62b6c73a8e61172a38945f24b95918223ec56c8a911abe2b6c5398ea122f23e9c7278cfd0aa20af40ba8577172a44da363ce250d8d349e5eb869b17b51b1e34a8b7b15f6) (ReplayFast.packedGroup 6 0x127a519c5af1b11009e3ce8026944f3aac64e8d709323198c3f28ec484b3216412c48e5a32e0ba447e45f58852084c19883648b3f1f9c20a8f5a8a2735c44bd43e18e1e50dc1f0801c87e3009438692a287c320a47a441b592a23532076c3cf039a129a02cc70d0a7e2c92019c1810dc500a60c38072804f38940198857004e1e3c63587690c4631fc02c83e10d2a00a4995930e80b3009c1f88c2518fe1e3c019884510b6215c3ec8be318d631cc5d38b270ed21fcc7bf87f102ca17d44c88c610056144c0da805911ca30da02cc8b90dd62e4433080ed00b22b1c5688cbf1a7a299c51986cf1baa167a4c8d35324e9241e5fd841322dd144e61284351cae129c2518c11072a110c2898f9e8beb4c3c34a910887e3009c63f878f17c631ac3b486230bea0f8401485c907e117d6013803310ae1fcc7bf87f10bea498c47289908beb1e3c6398c6b17c631fc2fa816511721f643758ba716d62c9c3b48c37120e31845c8866101da01645668ac715a232fc73a8d3d14ce28cc97a8dd51a4d063e0c786ce920f055c9a989910662454487d45f582ae05943ec86eb174e2dac59387690d2a517461b85f518c21a7434f8b9101da01645668cbf1cea4bd465045f582ae4d4ca24818128c513562e486770be500ce7128032895f2784200c5e506b100ce013878f18d61da43118c7f00660f84734802887e3188c1f0869518e631e440886eb07b2513c53e8ebb07e10f866398c79102222e45d38b27172a23ec73c9396805330dc3c78c6b18fe31e43ed8be318e61da41f08c2500522fec7e78e3480531a545938b6b174e31cc63c802918221f6c40888b90dd6188c1d7890714fa2b649cb92e11f66369465690b9033a289c6239093065a3fc44d984d50d8e2a4c67e43e18d2a2c9c5b58ba718e62f8c63c8c370052304440888b90dd60f641f883e1075e241a1f8cc7918e62e9c5b58a7d15b24e5c9708da50afa2c12014c7db11721bac75d8a7d14e2357c5798fa7083a3b1c2698669005100ce0138c7f11721e3c0448be318d600cc5fd81ff0802172473483f1184a3cbc209831f0cda33cc2fa8adb0192278c1ad43f18f1e009c0198be318d62fec2008e6908a6175463f88b918e61bac5d38b270ed24bf489c8c6107e22b6c56c8a731abe3a345778f791a5a017c50e84d7095e26cc18d831d20b2115c6084fe1a8823e6e0ae908128b93c9e6df8aa50e1a4aea734c69525ee4c3a200c401191936fe387833d1fc1349e650859f03221b3a200c0330f1e009c6398401186e2fec63f88b918d61bac5f18769188e16d46798adb14e62bbc20e8d2699e723fc67980871849349e5fd8c6b18e61bac5d38b6b164e2b6c56c8a731e4e26cc6af8e8d06462a5c8714cf38b62362489c88fb11fe203c221935d22124fac82c83111e06510a200c401261d335e88b8f35190b14dc89c4a6d867e5132200c6950b6236244a89109104e20a48959440806702242008032887f206c27b874a880350d4a3a4033804e1e3c6358c730dd62f8c61b80331909016657787e700b10d0622c845b288100ce2d8803312a230941a086b10d5a510441493f0868316c46c4919d12a21da48739109062e203c41388292882071472b8c1128263a12019c5b11b12454484680330d621ab4a20945305461c3c386917b154903b63f2841d00b332745c84033a2a24234198803319d2460c9dd8aa50a7a1c3c152910f0812057486b4033a6a60a7465c917b08122a943209116804f1e3c3b480ed0066114c02c8bdd004e1f643f787f31efe31b493188e517ea0e944538ab71abe45544c88c1e804f01643c780ed0066114c01386771cd210fc66b940c804f1e3c02c8bdd006603b43b48c6d25fa22e42008bf500560e9460f88a7156a34f41f8878f0ed201645ee840117ea0e944538ab51a7a03b401992fd0056307c63684530d2a009c4078cff08860d04507d2632281100602c878f00664bf40448c951e250e0e14d838280b303b401985c900b219dc3f78dc680b303b4019845300b21fcc42b88591efe498c20088e50056283c4c88c20941f239401592630fb21bac4c88beb1cda2f4a4c8c157084a4ae4a3248e5a4c61b4e2e486ab81d617da200c6e702fe399a02cc4010f1e03b4019876925fa01645ef8c7511721aac0158bf718420e944538ab51a7a0fc2355cc5d0112325430f8bc480b303b4019808908a61da437586ab10f24d7c46288b916562eac5f2805917fa4fcc1d28e6d114e2adc53889e11faa49ac1ac83550aa605c408b4059992a500c02c46ab8ed21e3c076803308a6100404492fd0d562f6c369802b17a644e41f88adb1b024cdc22b833720b10fc647d88ff101e110c1f846d3992a187c5d946ab8ed21e3c07680330802022497e89910d56229c1d28b608d5700ac2298ab7157a2ad44f08d6f1a7a1b4c47d88ff101e110c50783f1273e2fac9a183a5157a2a0497a86eb161a2adc5388dbf1ade357c2558aef0d563de4089898311ca25fa1f8c453227241641f883411e6a222c19f91410f9e14fc7cd4a0f97e630740ff83a5227241641f8831b19e62c224c8c08928ed1aae35590a491cb276c4ba804d20cd12ce0b9835c880303b4019845308021a5497b931688a71fc429b85ad09d219d42b6440181da00cc34a85c908021fcc931945d0eca17da200c0330d2a4bdc20088b92631)))) (q (q (q (ReplayFast.packedGroup 6 0x4e5c9864b01956a32c455e8a81156e0e7c117832516a9284644c8b00821f009c49e9397004e24f43b4879d1c52043c55b88a726ce3fbc44c8e17066e33dc35c925a821f009c714879d251624f4768810f1db629c453593231abe29c4013845d07b2172449e87690fb645e47d38ec71c9e446c327855102ea103415e93bb0d6e1ae49d593b3003e00748458a1103fe44a29ddd44f101e2472714c79d004e1da49dd8ab7114e38a41ca90d7127a4cdc44c8e17160233dc35c883327ad4eee013893d1da24c8c013893d021e3b6c5388a6b1abe4a2c7638e4f273e193c20686b70d724f5c9d5c027127a11941889319093e128c7e5813116114e7e6af8ec70c9e1724a27880f247a295a945c027127a4e5c087928aa7370e945a453978d5e4caa92dc46d113249ec92d53678b9238a4a3b916301d202242b4926305a60fd29afc01d003e2972669c9eb19a6201c2178ccea68b1f7c56b52d18c7e4eaa945cc5f0c2631126e1cdc318f5399644c928a99974fbc00f8e6490b7216c4428f0a90b7245c4228cca90b311cc48c410f804e2094087885710b621647bf87f126864b4422e91a52272221c82c53438d5e19cc96bc1cb0dc54b46013923d25a21adc96b93d708ca323498cc5c9200e17da982c3cf09494b5e33c8c8ca5a332344cbc679132d478e45a88871dd53d562378dbf011928ce44c91e2932f172432381512779043e01388250112043c49e899725a211747aa9432932f043c2e480891466265c2f94a518036294407f908b14ba104c4b64a578b92191c9c485fa932f009c49e8997104a48f41f0866d0cf2498c982879d0b4e295c31e8b4525ae1c349df4a57a47a385c48e844308ca4e6c52b52d1941e245c14e91469eab498c31f829d2685265e037807122111a4e98c934487e31c3429f8996821f1e74519802725a23894412893d247a0f8408783f10d262c0467b89190886119452b4693927a209491e83e111061f4491c934d1239043e412893d247a0f841ef93170b4e043c58089190886119400f8a56821f01c403686931106221408790f50a7e3d5400d93c6a5a3009c412845d234a4b4444188870f9e50ac29b842520b14d166698ccaa54716c495186e2a6871f44445840aa63301b44128883249a0b1c6675317904a1abc49d85b1122e21bc4418b74a5a3009c4129089053a32e43e887d30a7a396c221846f08da11c452bc01b14ad396e4418e5b164128ce51985c925a23dfc33c86aaa5ef01b4a2852d194660224a1a8c951c514af64438366a5771194a2d5109a8564424039523d88ce1ae448e4a3394663232884c8830a6e48f2519c027104a1abc5199108a54705dc323526b81ce160a8bdc29d22f632e454f5251a0164b62908cbeb074e2ee28bdc29d22f5483e17b81e704a9410646290172081482e0af808ea02f231480b51a99cea3962166c2d1059a09da8c7c0e71ccd45be5f691418c1e2fba477c7fb11dd44fe5928a0ea1af17248b180e9192a435c931512b84724af287dcab104ed39361cd8e4ca1cf0a940f850e382fe06041b341dd8cde07727d2c0b101ad009e0139035004e320462593590cda3e9488f50d7a4a20222863d07925a22552855c3a717994236475885711dd41be19e94309f9f3dfc1f04a05867a102249bc79d17c5009e7128026806721640198db489c706c4855434185f21012013c78f1f9e31ac0138921267231fc27189370d621ab4a208c47081a22e463986eb0f3a16c45f18a0518f21f6c1a08c2520de447c0e68bc9121a42348b78bfaa11b46742749434a0df1034327866d0cde237c61b919d158e16d45fd8e13863e26c21a0c81106221bac3b48423227210841a0935317f638d45378a7b195e39643d987b5044a14841418303108a02242b64a058b621ac43569441146620a483993050ce6447a49bc027267224849958907a872353a271c02726721e3c7e78c6b1242138c49b86b10d5a51041888c470cda31fc63987690f3a16c45f186e7039a01445e4907318f21f6c5028c25120e384c1d7845f093d2816639881118fe1f6c5e48be311721bac3b4906f140a127c5fd83d71c6a0cdc5378403195e482a839c3111052483a49bc0272672138c490932a89c73f3c63f88b9004e4ce43c78c6b18e624843b4893718f21f6c83986ad0d6251043ce831117c6138c61290c708be127c1ca83af2119138e356834109c541ce7e780272672248483950a590a20c4418b944100e614bc2cc508d97f6104c8065073986e311c6a781cd26cd41be221845718220e7475d822f01f22a144f98376926f3f3c61b8c7f1172009c99c878f18d631cc3758921146641bc35686b1188e51042da83111052483c3ce84a709463cdc5f183950886117c6128c11064a24da837c02726723f3c4908a332212209c414913f28813f3e01389211f9e41bc768c6771c76409c4738db51da205ec96c8b08a0df3f3c013892312424ce433685b10dce31240e68e9a9f9f38947e74ed7839a3b5a833c807087223c27f3c01f1ea93f3e013892326f13d267bf88291fcd3cde89c845909453c9e53889e120e628da746c02101dd39a64608f369caf51ac4d94d8998320c7c5f74d27983a0c7c5f94cf3867246a266acdbf0b923c9c55287f31efe14fc9318cd4995b33547bf4b95a27241625c8c1f927f117862cf85e0960b0c641e18951233a) (ReplayFast.packedGroup 6 0x96480990472622096482381931ab6337c2858c2b183230145f78c4b177a112420980d307320d5c4ef8cb11eca441266fd0470e021fb472d87330b6241f47b2929a8a170964823850b2292305a285c259208e356c84781930a1640545fb8c0d178a104c2248cdea02b09648238d5b211e142c0c990150c222ed280ac259208e40543088bb6a02b104c2da8259208e253c2248cdf178e2b044f688b71eca0e548838bb299bf034c1cc8cde8d4f20445608ad91cdd142e7c9819318662c2c5c58b4f17da300c6478c350a162eec2098d91073227b473e89e113f62b0456d8ad31a3216642df890103aa0a2435386a91945404e8098259202a37c47b2937f00564c049968c3ea603423c9e7892526014f3e6178bed1806323c5dd89251bfa39fc6c85015929a224480a8fbd115e33dc23383d3003e4a7c00e93cea78f0a0413e830f04a9423e8478c3aa77f200c399537da69242ec3ea5047929e411a6accd5923f3252c8fc5011929622da65ec6eb13da27c473e8a3715022b6c2df85c1087e36b47848cbc9ab3356412c8d5a9ab34eec9be839507a20eec1e9901118c6316c60e8c6517e62f6c6049257169211246ac8fe8a6fb25349be53bb929a4eea077c0bd02f203ba9dec76d22f1435e2b590d6a6fb096445b50d78ac621ca808d0d720224df4015932d924a4cb286bcc39182e435c61d53bb84b24ece1e388b6a7570b4c474539f888636429cbc39707462eda9b3cac711bd4d7e17e8254a65b30ec8478c4aa62f4cb4637510980364d7a12cc79904b1435e492802a9bb7077c0234dc7959a3d6a647cddb182d2d569118bfe8d274c9c637450b986a204461d4259804e142c3498258954f0b2c16884a284b3009c087850b104a248457e891711062da412c8903924224747de923d2212007400d801f154e24a4a204259904a2bf448b888316d2247412c85b1262e4d5c9a98dc690b7172433b8f0a8a17216c0878921004e142c5aa879d26ce1e3c481852f132e4e249c78c8f16ca184c6318bdb18be1f6c8b88b61078a435a9c7cc49125230fa9c4cc13125230229b3c10f1242241c646525b8c1e305a5aac9211c2d265e6138929183914be62e892918e9142e7db810f1242009c3b48c2518e631e463f86f3188e1e745f18b550f1e31ac3ed8e1718220c94117917117f6142c40788451d0a02245428c9513e64d9a285c027021e24847de85c9132e48f4a20852f0a16163492d4ec3872e2fea5aac79d17c6009c0878921188e31cc3798c7f184a1da461b85b50f1e31ac5aa880f10623b0c60883251aa92d563ed86f3174e2c9c5aa891d1822110c192822f158226bc4f68a7d19a20de49708dad1a2603f407d81f721254d9e5e4935b81f20e741ba534d88ca119ca2051f38cc247ca90fc217243d28862a88a20a58b2fd43758bf6a26324fc898528ba6a648b4322525b8c9a4e242fc47f78cf2498c3fb90a3058a1f42927c53d1649240e3368d4927fe1b840cf8902a3db068c0d6813ca3c70f0c104836ca27f0f0c9ee4cdd8a6e3372884c46508ce477287ac3130939429645f92c4821f1e3c0874b5591322d5448c4fc7925e3b427dec83308ca2472761c8991d862c8423a94409d8722642398b209d27397c6e54a6d88e2022c2e88a6c9cb71c04a1b4dc78c8e1b8c66ac19f02ee4fba669c55d0c992ab68828bd7073e30122ccc8bf28d1043e013859919a6043c0138aad1dbe24f4357859919aa11bc7758887191a4b444428dc728be2034709c5690be5371e0138599155a043c76f846f127a3bac44386af191a4b444428dc699ab335442b8f7f02ae478a66ac2a3106611bc8878e5b0fa522a676f883308de3354454833f25a12ab60878c7f0b3231ac6398027127a11745564b698a7a422ca378caa94d714f489f4599804e16644978ed1269a216e013892f1da23ef442d4693925e20943f78693122d16660878c7318d61bac013876918fe24f46238599186e16d4535934d155b2c844428e1294d724f46128c7f117e118c23384651822510476f8325106233dc4d989b115fa220c4438acd14de29ac2d49343211631e43ed8ec722f2455432781f317f6191c9c48b6894d7309463f88bf13662b3461b8c610cc2493c8f88c790fb22ab22ccc10f004e24f463f8c6b18e617242cc8e130d5e043c612802718e631ac63f893d188e17242cc8e131dbe20cc5088c11064a246444388bf0dd61da47498c790fb629ac4f68a7d0f3a2f8c11791710e9e2fec761840d26b53b0e639822f18f231fc63586eb1f8e393c2678acd192a26cc5e4839d16a129ae0878c6b0fb6009c76f8c730dd629c46af8a6b1c9e235c206864f27553a4e013893d106624644418311168a4c647bf90f52211384e375891d1c2620947618a7c8b331e742cc49038cda295a2ccc10f18fe31ac013846708ca510449e8edf132e33dc441908b18f21f6c2318c11184a31cc375876917c608bc8b88bfb0a5e13cc285874f273e29f2297d4410b4e009c49e8cf71106422c44388311dbe17242cc90a523da14bc437880d12060b4c9a08e93011d45c6192841322e1422e7bf94369d874eec63c4e2992764e5a556c3e10a7a4e3c91d8aad0c89384e3b4891d1642203c44c874d182208bc49b4b55913211d42398cf7288123264648e12821f009c5aa86af021e16c47614b55991a043e013893d021e)) (q (ReplayFast.packedGroup 6 0x1e5c6ff54d3842a09e2a68c77d0dfe4efa7a0c3cf1e81533e441891aa96b11c40ae9080a26f05749eb47b9a96a30823dbc7b70f71342e8018d0b226d53368a89362a8ef3af4a3b54cb98f61bb463654c98a021332a63c6e9236a3b6a9facebd0b924fd2a62c7090e1602328b2c491092e4592a61c78b04f12da6481891711062da28c1c2ef2175283e6748a0e99eb460c32286470a6e05447bf8cf4a147086485154c18e024efa535c83b0a7a341c53553fb926640028bac28327f53e6e8ba83ec90b7248442d8fbd08ba247448d8831110e3e6c9e951e788de479a7f0cebd19ee221c49e8fbd08ba24744188fe0a97f0c541098280a97b1c141078734a97703a41b654b99dbe4f4e9e98fe6a6c70cf400e829f26c6100aa5bc3c924b152d65fb841318e950062509401094952ce6368bfd1cda2f920adc15b23e91ede43a87b684d70c4c24e826b05ad1cb639680888bd724f42f54d2583823492a58cc7918d61f6c63f54afa5b217ca484c82b1211482e35b86b9003d29ae2e486b7107614f4535864d0e1a482aa56c01b003e010aa55c701246952a606e85f8a94f1f6c56554a58d6e20fa2f5c4650bd5528e12183bf25655216a4284c5290d20e641c87d69a67253469954a180ca0772a4fc09101160cfca014ea591723a9447d549d85860aa2a4dc7d9214152662c985970eb9525e299864aa807500c205549585ea0bc43af549385ee0bec3af5491a08e253c28e8f6300a133a614e87f30fa127e60af89f919d137963ac886c99a716442c68de493f3334c4fc548fa90e3674485875ea8f723043d9947b1cdd011e02380490ec552368de8bc0a9172fd418e8c0a9e63140479854878ec647443ae54858b2216343ae547da27212829c9c94b1ded142e2c6851483bb473c28591cf00ba01843cc85b1078e4e4c35691f9090607729c6c94f1ec6411c9c641dd929e1e4c456888711063d8c0ee913928a6100c0ab8af500e6517c82854718de61ed2a37c5a90d5a21c418b848726a61b8aa35cf5d1b9551a60e586e6a8cb22e447f8df31eb5518e443888305463c5a8cdc8b92335516e1698220a8a722148a2864686130c2479b5451917237d28dec31d2379513e8a18408a89b117448d464398ea2f94609822f0c8551265918b6717463302a21cb1b16be2e6c6604e8787323a1a792c3d11e4950e612a827ea8630c3c11f827ea38b1c148e2434186821022981c7db17f1370e46d8f5b1b861f6c9814f23877e3c8a8fac64d23ea191a261c51b09864762a13c2d104453a0674088fc8d931b2446d5423a0061c92536cf55003a4d8c5364cdd99ba01ca78cc8011e31504e03682191a112a7e8b98a9ea2a70cc48a8915306ce08640728072a81b1ce40448734a807420415453ff89ea51c29f8c78d01994fae35c93dd88e2246a9e7c31d13654ee62388a6c9eab3d5419f815f116929b60ae8f3d01221ae4536853f27153d5641e82a31eaa1c3429f87d6a6d723fc47d8443101e36fa285d3b90a153ff645f88c519053fee46283251ff933de49e8ffb19ee3b7c9a6936a9ff724f448d8cf72699033638080cc96fb1e644a693b284b73fec9e78c3718e630949ee86b10d5a1abca20802704b61bac3798c6b18f213de4a883110fda20a4435425b8d5e32044628027063e311c6398e5715262b345be86af19021ac435694410d2a31fc20985b5202e0c7c46289b113be2b6453e82d916d62e9c5938951062216c478f8873101e20a43ec890118f2237c3da84490cce19a4143828b130640dc4df84f7087e178c3a9835b04b608d29eed3cf191922ae45588aca79f3fec8e793b98d5a4ee29ddc5e506b54ee60308799272716c47b2938d80a2457a455c8ab116d4dfe4a587991c0b16c470251df88ca477a8e7c061239d4dae4198918a6870c4c10a91489ff73fec2858906a58f2a544d7490792a2241a93fc4eb00e53e3e2d88f8ea46f24ec412915d8b6221a27fdc50b191925f640c897c90af230c7fd403390ae00ca255c923095541ce362927e9e5706c48394e6b8f1e48da718c4351e55379644d8e6a885710ac8ae4dc9928a379477f8dc8815325240548e311a8947ee46191fa8bc324942f04dbd918e36f24bec92512f92c063b78b009b271db46c9408791e6021a76bc6d71dad00ce8a1803293a7027c4e94ce388b2338a839c091258d3cae0368f2a97331dac5cc50618662418236cc6d920e5289e45d8a268fef1c043fb4b698d6e2da297ac76d25e905860388160a65b17c4a11531b83624ee2988c33d26d54b8637992e09e630094798521992a248628dfc31f237d4c0649f9342a4d719e49354f4980da3d227aac83d1ea944c635a9130a537226ca13528d900e4e325c2c31f1709377645f8ddca4e70ccc98d52478b9a49ca735c70b1cd5489e37f9226a45f1724923515d865e45727e0c70f1f81419e4a390669f7b24f47de46c78a961b1a8eac3af2725326644d8c98a36f0ccc9464efd912a3bf28a7c095245d44de2a5913697431bfc5d050f9897e43e28a1c2d5228545261e791d4a20f1fd485b51058d3639a2847c0af27f1247e44c891f071a20cc4189418a02b163428e450b9c4a142a809c615176939fe8db8c169cb70d5c46489de9ca730bc4928c3a9ab739fc4e74d598e8e085c9e34cdf8b82394a3a3c211229d0de63a383788a174eec6ac84fd1ab2) (ReplayFast.packedGroup 6 0x514c442866f0c8d132e08786af13f2246c33881a9269e34142654841821e1abc4d58a5110820964419891d05e63c72420c8971082245a528c9ab021e1abc8f349f9910a043c35786711e1526ae49d810e921f07049824905a71e311a35cc8990d723b8a481c833025522a60ae91f490cb1bfc3bc875c90b724f49f4485983ce093241ec22f04c91fde8a481df04a91ade602839b17dd18f60a683ec8a17225c415912c88a71c2c59e43e7858a0aa21b0c60f16a50c2e684821500e50c0e24f84a52272467416a824783021102087c037021e3bb40ee412b91322162087cc8d006f38a47e38ebd0b9200dc412810f124204ac2858b68825700dc412810f1242114c7de831108ca477c4418b4526320c0a087c037104a3af4087812b0cf2498c7bf893d048d04ae2e4803719563af4185812b104a33d49eb9440861704ac7de4247862e21aa095c6b90d6e3af49ec803706164fd401b812b048e0c2e931863d1e9104ae09584df1d7a1ae435b886486073dfc9fb42478256137c35c80371d7a2d94923926b1f9e0232095c6b90d6e3af40878037104a3f1c09594330cf2498c41e87f70c7a3dfc02c8f490fa63b7c85491dd295a42ec161827b14a104ae35b8ebd006e3f1c4548f5514da29ac9058b6c806f172401b89210616091c7de812b0606137c27483e7233a1914326867924c60c5c4fc89aa86073af4a3a830a848f0c2c01b892110b60c0c44389130a160c441b084e9048e467433c9333256d0d8697b8c951f96128c252919d06c219d4584450b8d721adc7e38ebd29710c2e7e38ebd006e24842e4850b09be13a44878fbd02560f9c322864d0cf2498c18b89f91206332c66a830b10564e5404584a3094a241448d49f99e9a386a1f3c4e909da3f1c55c8f4d07cd243e28584ed099e3af47e380371242172435b86b915c2243c7db885b14220c0c1238193110e225c489867924c6531c18b8aa510d61f648a182c90946127c7e58395079e373c938938f27a64e242978fe124ca27e495d4aa58b92142c276803710b60c0c44394c7048e498c44b8ae1121e3f1c75e8a1103263edc267876901121e749f687d90592373c7f792bb271e4e242978fe124ca27e61128ff1263e29ba42dc6b90d6e3f1c75e885a848f00dc5708247121f1ae435b84e909be3f1c75e913913f245cc9b1808d27a62a92285c90f006e24847e38ebd0b9250cc33a867902563ef428588311996119c48d9263062e385c415825911064efc64f92bf0617008c1854fe198b624a46364c9f9242070425283cf193d142e01b812b1f8e3af47de89211206142c7a6d4a504b1243e7e38ebd006e1adc35c8f4d10b7243c419885a9e9b00dca1989f90d723f1c75e9263062e19e449085c914220c0c44b891329b224843c7879d193e3d34a054c9f9b9e24842fc8131081a327a6e7cbfb184a31ac63f94b121e5327e0c9938f0a5e3fbc986932316c2184c62f94a717b504c62518131093d27e631f86b90d6e19d49318fc71d7a248422e842326ee451467082fb10b74f4c67b43038d721adc7e38ebd124233dc48c846527a504ae42d8fe0806f3f1c75e85c9021e04ac01b8fbd127a27e427684df09d20c0c8ce83e70c8a193433c9263062e386c4d5c30b19aa26ac2514a57a4e2229a4fcd477006f04ac75e810f1f8e172401b84ed09be13a47de893d06060f9c322864d0cf2498c18b8e1b27de3354185939501161294952891b09462416441888705560b449a083cf16c917ae4f691a087cf24f41f38ab90b4e386c434831710190c0e49e8fbd0b923f8422e891d279a20c489b864c848f4cb42c1403782563af40878fc70b92091c181893d1c2e142c41588312866193c33c92630cea0c5c66584671236220c9df85c916ca3b6c0c98fb7038217e425284a301920e541e7840d29ae00dc9388c9f28761f6c991403797f631fca5880368a1724f42e4923d14ae19e49318675062e386c665430b82b6332a181c24702563af4087893d08ba0c0c48e891b1062221ca199263084652d49b1801f295a012428d43038b9227e40af864d0b4e142a123cfbd025717ac35b86b9048e006c4198ebd021e1724181867924c618fc2f8830b127a119443589192286221c251849f018e04ac7e54473809e09ea087c783021d0c0e35b86b9048e006c2f5830308e517ae1238ebd0b924ee2181c02322e6150c2d6855f1f29091e35c86b71d7a4f6418184e909be091c35c86b7011a0ccca66932d0bd6498c106930a8bd71adc35c84e909be0234a66847395c2373a181d477048d0a4e6e58eb0848f1ae435b8ebd27b2091c26f84ed1d7a3f1c419808d29b6193c931863f06160a4c18184731f6e17ac49e8465120a043c76d886b0fb2327c5fd8c2518d631fc879cc1117c645c46394c9fa4e24cdc64f94b288e711bc879430388e6091418154db9066091c57084e909da3f1c75e85eb127a0c44232810f123221ac443880d28be373a977c89908e6091419c8392848f1ae435b8ebd048e3b7c90592ee848f20cc75e85c9286619e4931863d0616091c087893d08ca53664359143093e128c7e581310bf153161de804f2861091ea628246a9af31a45fa8c6d11761b2285fcb7f217e2dea123d4c9233e091c04654d5809e457a41ec6b90d6e1c3c00e883d168952a66368daf18e94ee6a548b6494d729ac9dc801a9bff))) (q (q (ReplayFast.packedGroup 6 0x2abe3f184191eb5045e1ac835502e20b0408b4aa9873e08bc8e3457d9baa206c2be875094bb231c5544511956a32c4117839f157a2a043b7874d10fa0dd41b881990dea1d447d98d6f01f203ec849895520ee2cda15dc1f920ea28da13dc2c304f5029e4468510809316c43ce851c80870c643ce8f1e803b1e1415d401b80362de403080a68037006c00e801f014e4a7c02480430c2a3f9c2f7c79920fd144622e8404826f16ac7ab40a7a882007400f801b275251048b291092882007c00e801b16da007400f801b0092010c05380ff8b62145a053c0a716f2185c94f40a79c1e007c00e801b0086029c28880ff0bde04da288c01d003e006c02180a70be204de0e6813681ff133c00f801d0036458c07f878f0a221e7452e926d074a07fc7ea8cd1157a2abc4908cbaa213510400e801f00360124021851d0b622db2557c8a70ed2007400f801b0092010c3b591090a36147427685b1155e18647f35165803a007c00d804900862db42d887830a3944fe823894f2766402a89bc06d053a49327d0c9471f4144be2df86f9146d3c2e7858c62a25b490c7e292630e0e208c6744d0f835e042c8858d0e8ac315842b386e29e7319fc79c512b865e496287bc0510a3d43ce443888307864962858c5950a3942a600a85f6a09f149c40987b2a07f253c7b14d639ac6229a7e9c5cb09ce17ec8a187388beb0f0c2fa4a9f87e22a7a7e7c037180e314c4128a109f8f2e4c01b8bae9f5722f47d54fb78d361a5c7d5cc15006e301a7aac0730aba17ca6e3d03f1b8d1a3e036868e9e9b10347524f4785120fa2790cc3f1892194c61e4ea79d4e304a785cbcb0c2a312277ec61517713bde30a8bbe9ddb42c470ec037024738740918c2a9dc73f4c6094edf9f56320a760cc4f18ae1f6c6294e299de630f2691c7811a4538760918f209c2b397c0394de5a92a388a691c8931a45373e3568d289a87524c42c4cd59c3a01ca665c21900e5045618e8a6f14f232c44e38d472342098c08a8358993f25346c54651a3d2315c63186511871326687786f90fd1242e37d8a3690bb41d44c547f789d217f23cfc7070f12528a3adc1af0d791b0637f8dab1932126e230890a84d7140427085188443013c1e78ec106324b6c8a490a90382088416982c505a247b41354221809e040c18c83cf25b6452411e849b038201cc11086c11bb6140427085190eb6243c25381ad030a04d23adc85d16e91b061e780d9193d126e03780710b5a08842758dcb1bca1462186c31923a5043e1e7804f0fee09fa081c103079e013c09d8e15061a03a424d86c10eb61b0424d81031e82070402783cf027603a43c5810f1d82007c8ec475ba6a2457c28d8561297e01ca360c103009e0f3c09d80e91c2a4d440818f41009e0f3c09d80db061a126c0e086c10092140400f90f722be4f1c10985ad00e5126e24d830d009e1e2c281851d0b4201cc10983132291126e04a81031e8207041e7804f0eb61e7c77e8ef722ca126c93994388eb7040c02783cf027603a470a8c8c8d830824895801c8d7b1af401b86c0898715ac346430d879e03940e38f8884d313fc28b4027806e009a081c79d0205048e2db85b51879040e08183cf009e048c0498107038235648d38269004a476a134c3cf024607047c48103020e013c0d693c706c6297a091c103079e013c0918f8904d2373c0e681c71a860c3405384ff0b0e335428f8021020a4f1c109912e861b373c08183cf009e0c348a4827f041208fc665412382060f3c02780db01ca048c3ad80bb0986146c27f80a728620442261c0bb09ba467403983131c51040e1e7804f0f1648247608103014e140c6e7851d0a3603a406d80bb0b1613842618dab0221040e3c583cf009e482408181ad0382022c7c4850101ca147428d8561233a43d40394ec184820c3413f4e47927a3532714ce2904fe12741c082549c530254048830d04fe367424e4dcf879e013c7c4851d0a36071c2b08cf7a33a4b340394ccb84aa02540488cca99ab01143adc111092f082411d827c84d30f3c02792bd04d209fc2498f8884d30f3c7c483cf110e0da41348209257a44fc02781c1092e04ec0278cd504821d6c85485a10a3933561c3825505fe3d82665c2db1957008c0884c9f820607047a34c9594e245e40fc8eab1abe1bb47638e4f14420d2c20d8a3712fe41d43354b758dfe391a5b4c1f326fa1ba43914b458b16165c3724afd878e3f62552c79324a926ae2db8c589213306c8aa8bf08d5f30948df8bfa84b3110c0e69304821f1bfc3bf83c924b2221ca434037806e043c357825912120772265c93b122d096626589ab021e1abc4b78aa504b2209448b8afd11062c249a992a328552c263f98b7510d52a9608786af104a245c57e888319d250f2545c2cf05aa128a4fcc2190e6925be44b8ec0908305349fc46b98efe413a265c10f0d5e132c4d594a51062247435c825928dd1ae64d5810f0d5e2a2c265caa5108251044d589f9184a1ae46088325099631fc01b8c79186e043c3578c470b6a25bc12c8c7304b61bcc5608bfb14fa33dc9a681c5247a220c6f1880f17c63a143b68c6b0b623c64a09930100e52a964d5810f0d5e00dc3f58f5e92df26ac4b74a8b88ba515a536c7e10fc625fa535c89908da246a4b7c10f0d5e25ba528c01f0036007454549f9821e1abc238815d27d6) (ReplayFast.packedGroup 6 0x2be677f8af881bf037c04549ff8d6627fa747c5970d79380e38087ed20a127fe35a801a8a1f28b44ff433f867e022a1dfc593076306bc00d41059ffe380c082816d077e32041de93c882db090c3c28e8f245606b47c192a90e16090c3c2876124d2006c18794312986143ca2d886c820b3ffc70182430f0a0ec494e92a102da3e0c6409295020a4f227ffc7851136090c3848eef8a021d8a759c94b115535fe434886b0b5243e48c187d293e3209c414801a8f83436c46b47b991263ffa268c95709a232fa23cc7ed0fe21fbc3ec880f10521f044138823108a211c42588490f7e209400d81a9034611e423087b918da31d47598bfd182631d463681a30886129c1ca8d7f17ca27c41e88c7e93e3110c6368c7518262ff41ca8d7f17ca0f3c9f28c7518da1dac4f689f114e22a0493294a9099e13cc28a4d7f863a38d46bf8cc29d671bac6098c831bea309c6a68be50eda3a1454084a7078e27c45548c7e9beb0cc420447b9904a208c3f787ed0f7e20a4413801b0fe211e423081a3036221244258847101e1f6422187b918de31dc60a86eb094e0e546fa8c29064a3acc6a68be70eda3bba759cc29182a31dc637844317fe45c45f383d11d66120c99c4eb39f264c5c8aa4df59052209c93647b9904a208c3f78f7f0fe61fb43df8829104e006c3f8847908c21ee445c81a3036206a44258847101e1f64221845b094e0e546fa819323de3acc5668ac713c639f469e8d2f120233fc9a786eb136616cc32693c707a22fec9dc8c54a78f3c1c6618bcf17b24ee63178ddca69f0e546058c6b19860f445ee4eb391721f647598bf50826455446f89250c9e406462d4eb3872a22e4424880f0fb23acc9a783d117f6104c8aa88df2642193c96b534f901e1f649dc876d269d4ee645c87d9179e104c8aa88df124a193c80c8bdaa69f1bac9a794252767104c565534f94fa2a144f089f319863c1a8f7c395183e30045f58eb3184a0f441e991ef17a62ee43b68e35045e0452759c9230ed63aca6fac84b108e068c253839508b622e40d88849101e1f642218d4d078e4d3c6fa892326422f8c60892d7045e492c9a98c3718aa31ac71c85b7184a4d8e19290911fd14d3e0d181b10352193c0c5934f203203ac32847b9834606c44258847101e110c633845b094e30841ca93630f7235341e38bdf18e61dc44918eb39d6633fa3dccc2111721f645fb87b922aa237c492864f203231729b1c395159a2b1c4f18d3d19fe31cc1e383d117ee2d245ef4479834606c44238845101e1f648a1934f203211849b18479116d4ea6626892518b14d8e921840d08864ce48ce9139262e23646418c5718fe318c6368c7518262ff434c839b26c54c5e5668ac71b0234f447e9317190231dc3b593b0a6c71dac68f53518fa216443ea53418fa21f5c2af85408acf17dc2b385f89e4722547915337924a1a64751531f8cf2077298cc40528be05f403940e181c2022a982c5f30bee13a4805913908093a1e18e8e868ad31bfc71387350ad24532871d0e3039d352e2e78d4a940b0a945024ddb875e0cbc44f8c8d266603a48ce848b09d217e444285cd0b96376c1c553018ca6436c79f52db98123e7c60e52d792a24b5a82dc6f520b5494e2338465003537fe2e685cb011622242768dfe84f7081c13d9252a59b1df49665299a4964a62966c90d0ae24b2295bc7350e6608642778072a54703ac94fc6830bed15c62e685cb011608442b84767803609343b351a785a6087205fc88d017d2c463838835234e2c427afc7070abe48c47af5273910e0d9291cc45b08050be691c82f924db116c00d524d979a0e8460a4f1d8ba2173c0454047808e33542b4856b249a0f0c78e926b847a08243c2831904f1493607185cd0bf548b644d92ab25413c76045804719aa15a42b585cb0be533561e18fd9233a3352023c88b110e0ccc19a8785008e137c3c28887066a0ccc4458047111a3c746b287850632221c19a83331116011c44683c3233a1404a64875d290a211c9165247911a17ca916c4a703460c0a7afc7bf0eb93c762af94c8803b007481a427190461c1c3f8886d0ab21f3a09ac1510c9500764a887851046320478e8315061e09bc039801d003616a4625861704e207245e6401d9e3a0c54411878504de01cc6408707026a00743af8885189648b40df87cf10c209c63078c3b24961b9a137c7f10b5e21a209acf1d062a1e1413782711902208c8ae8f7f10c206fc37286e7035e492c0c381351ebd3c763c288231e3948f689c845b094548b69169230a417226c12187850971482661b865918a947d6417882d003547b65f48bcf1fde08bc77d4f3b8e0e20b449e889712de46942c787671e7606ea70fc5031f7112e63838e1e83b722f44fe8a53159a0fac1f4863111be076c25c854f056e40a28f4cc7f1d4a32028f3c0eb00e501260278048a3c31e3c91a51db83be09328ecc5b723e146fe9319162998b3aec6628aa8992707e4006801906aa05c464951a7a16a1f5a6acc3c9009e1e5c10b94b70e8e35647138887066a13840235173807a00fc8d08b46a2cb23ec17688fe9aef0f3c6bb51098f2e36ea83bc01b0d664782707cc1521fa30125bcc3c7202117b647387330ace37ba21ec4750035023e78085ed087902362f985f70ad21d92045c08f011a022c00d4b6d8e8a0d9259bc7712895)) (q (ReplayFast.packedGroup 6 0x52fe5e387db178552e64a8919d0942127c0e594b7862e01caa5ac9ff123952b63c185a710d1262649e882b08ba2622514c89710561de4850893d244e28a48ed54aba956069c01054ab8182069c0114ed5838a3b52a53d2e9294b3e544ff54a390063ac24c0cdd510362602a4fcf83071552563c58026a9231dfc013548783f21c8aa42c39b063a066a7b5c31d0736106c7b58d62a8ef12e458490b48e3307344a88d768bcf1c642f3547588c64132808c3bb2021516e92585fca8af06b40854efd8d7e022a242c06509093a760ef821a9cff3a7453c479f86761e7a242c06117721214a2b47938f2636ea6cdc78d1a391216242894d1b172a946cd4b078e06022a242cebd1cfe307c6108c2900d2309c6d08c01160e24844928c1d1eca2f4c030848517d632f63cc8b78890b0e5c1178485234227b46c588851ad12c1e7b28bd31dfa30746d08c29183e30844a58799116e0e542d88c01045e1db460c806928a62c1c5c3806129222de424284f317d6064c65e91a09dfb30640308efc9cff018473f5457982e184460c487783f221dc6ae5433839a0ee4252538780d250cc61249aba70e26aaa29cc271ffa00dc6bd54418486226c19d8392a87b118c1db849ea8770c642d8879d008621cc3f787ff100e36d47159439a5ae072c2cb93a789c64e9c25154339aca506a21ec899087933062558b9919811b063609186a70f00dc9c354318646033c1ac487790ee21ec43f8f268147028c390871f03f21342a15c7090e1602eaa13c197033a4bfa86ad15521aa1662a12c93f19753d1e192895b12ae262c9718f469ce34a64a5e80dc993317dc8b380dc91d700b44754005800a326208ac39d0229370e7388dc2a19721f48654a9f806e2a7a8bdc03722f537be4608deea817227c0434b11906a2c42662c76f1989413e379904ea25b44b47fe53b582b2527a945c6b1251546fe78e93b4994f17248df45cd806e4d6219dcca701c5058e2e5833a81c70ce40b1408b81c6022a0a9c153011505660ac808a81b3036404540dd81ba022a06dc0db0115057e0af808a818b0314045433b8b9a022a05ec0bd0115058e19d808a8187030c04540ab8156022a011c02302c50436011810c804300840b1410b8042042a088c02102214fde5dd8bbf14b62f2a9facdff1921380607386831c014fbe19f8574a7bb37fca555077a7ba006a23aca3308ea41da9f6cd7b11ad38b67168f8701154bb69768c32a7d7110c250415582aa022a9f4c74701be0d9a7fecffd1f26309a956cf3d255a341a9f2c7d90a7e1f1c19f840b0812110c2069464867f0cf419f45db90f621dc46b85db0e3d4f4e2b584a1093e060c167807296231c1c5928b10a66f220c445838f03d62c72843c0e90915418e32993369ad30c7437583970eda418a2bec76d045e270c4f68a7d15b2097c0cd92f50afa274a66cc22f072e1db46b44cb5828e3302475c6330c62059c2568cb4885f23ac2178cd91e02239a475c8eb0d16421a772c31d03fe3b92928c45d0941462644991889b8b37141aa50bd8362523a2e8c5c924c617cc2fb92d909d21d921ead0bd18b90f2e3cd894b116e17441ea83cb24a142f685e8c64a02b2ae42c2804f20293abe4458eaf27a54f665e0839918114e8e8fa87609f6f30247db8c04a57f2f34625861518c9056e2e4815b0c9a4e8c95f53d78b4e1472928ce67286a19b492845d180d607720adc5d10046024c0ad53d38e121c2c04553c7a78e00dc0348fc4a79b2fe44608bfea78f01a49a7cfaf269e31ea89ec40d080d202e2048341055120264048f01101644f2129c2fd04a501ae1e8806a8a47112429153b9862e0b1c27153ab8446509c9d553a78602006a9a7c8c718ad4c660a7840a95db149c5765317863e26d296ec6851a8949ee0d7927aa0d708a4835517f98a216dc619468d80e201b4346906680d31e640345101980a16f46034cf1989616f462c4c8f991e30ea4a0cedb135628da246c0930122210a21ed10119e2240c21e4069891a36d44a080691c41031e063808a99e333c44ff8cfaa187430c5fa4ed588ce128a084cc29063e2ffa022c109008926ae76a8c231196314a2f6c9ab187501a624688071e0201a43f785ec9bdf11249d345ed9c56473a246c94111ce23a42f690d71282123445b45ed9282351447445df8bbe313a034c9410f1a1ffc03485ed110622bc24688e88bdb1ffc3c689410bd901a64a0878d00d21ffc4a0878d10e638dc6f74a2985fe0bc443545798af20a344e88a2901061a943634fdf839a25442534f198f1e3c6277cc56b05a63dfc6e5880c9a1f0cbc23188990716343c4ff891d254a20c48e8824f038a077c25291811df2215433f86e29a1f22642318db3065e0c447de91831fbe127c36b81810daa3e546878dcb234e45fa7ffc9031ffd4a56188846509493f7694a8fdc892b21b424a8868a5532f843ed8bdca54315ac8a19318a53b3a3c48c5295979e0e9c7f7839512a22ecc0e6918324c2505c9258317094e12948a18461003616a42c486e4a437486c77f50d3a1a62f8290dc439243547be3428b2ca3070c4496e4fff9132385c8988ffe9c6307344a383c5086e35342538e31062e36d477f9136a2e31a047284d018e0e3402287c3ef0a1e18da89bc4371ca1436e1bd91370b2243e2261c8eb098623a27ffc6b300350cd619983350115) (ReplayFast.packedGroup 6 0x2f426edcc0d1bb630226fdc48503262fa41ca93b29bb73af402e8c15078e24945f48ddb14e2512a6edcad91bb5377e27985ee9bb74414602457b95b2441225ec57b1041125e02784970b623e3c28f84bd01b651e409d4d338b2a210a175c74f05d61d2a178c3b3213d09161789303119a11fca5882450b164f1ca6194cd23261e640308ebd193e34cca5f8edf110a3d946ed8ee3255204c407c822f234227b473e8d6915b61a4c47d42f1919a11fc5be94b0848b233423f94b116fa0bc4466847f2962464c0ee8ec10b6e19649e394c31db64c0c1228edf2992159c394848512ca0c7c86e47299122253439489ff28990916466847f296223cc12285670f32233423f94b105e2253430d88b707a652fa122c8cd08fe52c41228f651bbd0916466847f0489377e466847f2962464c4a687d900a21e642d8937f23f221a47f188428b17233423f94b10b1651fc2b3481f863a07fc2be8a370b6635a22c5c8cd0b163b7c34d8dda8b17233423f8ebd296112de06e813a88ff43043ec847f0b6252943ec919312a216c489094c3119a348409888a7156a34f42c5805108fe1a5444f8edf262623ec407935d10d20f7c18880271d8212dc178924b0dce47dc0e5801b00e6164c7ab447f919a11fc01b934f0b1652fc4a894c323261f642d891211a4204c44538ab71abe207c18b8dfa903f3ef44a894590036071440f8ed49a43254418c8d2088ff254444f94c3299a464c76d87d9119a3b7c98994eb255204c493888a7156e2af455a8d5f150234f458689810b62536c18b83df10e6203c0138d1f11fa1d347428ec11bbe08b423f80530cbe3fd450654db8b1652fc4a88dfba9de53b26efc89f0fb2067435288fd1d82203c013886888ff464c76d94cd161a37eca6d847f1bbe4b8463454efa496381a690c5b11a4153ae2d894ea9eef197c7bb54cda3265332a75c31912a21f64690458b92a21fac3ec858b122b53a44ff458b8fb2464c4a881cd0b161a54a7582f12986233476f9313122a04c468f880f0b621b9c1ef924a922b4c4c4668edf0fb2464c4a881cd0b161a54a6183191aee1624076844308be06c447f8ee300362b6c9588d810b5e345c8ce839b2605162e3b49271224235dc8ac858b0602245442144b78b6e1964a6194db119a34f450988fb11fe459404c8631101e06542bd804308fe04c425b54eb8c1e376aa61c8cd298652c44918edf233653ac18889ff062e24842d887eb297e1b7492594ed8c3a0bc2a75c8cd298652c44918edf233624843ec945929d227fc00d81c50dca2334a6194b10b62466aa74c5b11f29539e00d94598b525162a72c6050e9d530ea3f94c2a9c71db418e81ff06aa27944ef8a811962538674288f51985530e2b388cd124a530a6b6c31d1ada46f28c9c8cd232652c44a688cd2326238ca5854df9276477677589ff122d464e860878323264772a6ec1c512a221542d7923c9b2b1ad46ca50c18ace184c6ed4ca982ba32a225bc0530cbe358c0b486350c6612dc2bd87a50a5a2d9c86054db8fca1f8463454d988d64ed2a2cc93d28b1535e4358f971085533663387db18e151fe527947f1eca01444a687d90f3216c42f7938d0b2a21a2890c769224249c2a3fc89f28fd5326178860d1bb5530e75e8edea8ff233412251938fb22e740e289510b6221cc3738d73862e492a5cec95123ea2e746b94d9588ce4a926b9d1f500360c44435490b864e242a313d1f510d9159e8c98c5a88ff11fc63487e7289111fe3f187db288504c61ca8d9502624aa43138d7329620e7c771832f0ace226c71f91f508fe354494d838b00360924a3c87091c3d11fe2b38d9502624aa46b994b1073e3b8c313832f113638fc8fa87d9255652b409892a91ae652c41cf8ee30c4e3654197839512a211fc84f8c8c8acf04c42b38ddaa3373f8449491938fb6317a2b3c3951b2a04c43138d7329624aa41cf8ee30ace0cbc452860f0c260bc4843909f01d21034219919d232613a41c585fd0886118c327924b1dbe0f548cd4567865e22148ee909f01d2159c8ce51dd9bb6183c1784ddf8fb61f9c5d18cc118e1376e62287db188135ce0308d948c4f04c49549303074a52c44a68395072e377c77142f1986a1f6c6184131872a2f940988bfd072e0e9477194b1112a35ca098cbe51b2a04c4771839f048b0184a5841319b2a189ca58813112a24c8a098c3951b2a189ca5887d91bb604c408391dd23060734991413188be4dd444d83890262024412781df210e4de2098c45f07120cbc8e891dd048a0bc459e813110de16b48ce445f88be118400d5375865e51fa6edd4c31b2a189ca58843b1bb6189ca5894d72991376e2d394c31b2a189ca58843b065e1f64a6b937507be0e14a228ddb26f219fc65d54c99892169c76f83950c4e52c41978c7b0fb252b4434886f18ea009c76086a1299208941c4847b213e4de29bacc490b4e3b7c1ca862729620cbc3ec94d710de5334112838b08f6427c9ba54d78b2e1fac99154cd8b4e52c463d87d9295a21a40138c751d821a84a64c8a52629530e1ca8d950c4e52c419787d91132118c6d98e3f0716530c04a8831296a4c8aa61d1d123ba247494a8f950dae1d6a6cad4c31dc63654a5f92a907523684a585303a6062fd26cad4c31dc62f945e583a307522ff4a58894d1b29530ea618be5073a2f2aa61d2a9073a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c7c4f0831f1bee30c4619878d09fa300c2918c2f208e2eec091839914ba346461a81f31c0537de2db90170dd235f62098d5f14b6248432c8d7d13c237dc6d08c0a9bef46f40308bc29afb357c20988bf11be1f644f0878d0e6a07cc6fb8ecc963f357c45f8413119a35f458f8c3316c63144976917f11be40ce3ed87e50fce01ac4fd89e1117e104c18f90171aba1bbc38b902927f240cc90e4d7d917e0c7c3758123146d20d69d489648fd343e42f9479f8e0e425a035c06b17161e7c5d389e1129a1fa468c8f6516f607fc6c58b9a8fd31fa45d78835172e24e64928f6500b520d66d18b8300c20e645bb47e9912224e47928b7707462dea3cfc9e108260c7c41a80c906ae1fa4490892312522ebc3cf8b968fd32784209831f106a03241ab83a716ee0e6c5c1805700a601dc03c805500ea1fa4a21835b03f207cc1ca939b16f6227c0358b8b16662bc44fd8d5f117e455446d8e4f0fb2091438b864f146e0c646be8b930c5641d44e693f89afb0fc4a4a80dd047609e241ac9e100ae014c03b807900aa01d43f4944327362dec6af88bf063e20d43ec91551242248c4948baf1f8e2e5c5c785bd146e1ba437586ed173e2e8c79d8785112e3654a47904c906b278402b805300ee01e402a80750fd2510c9cd8b7b117e0c7c6be8b93106a0e6c5c18b8f0b7a28dc37586ed173e482c5d148359abe35f45c989e100ae014c03b807900aa01d43f4944327362dec45f831f1a3220d48088a36906b1bac38b86ed173e45545d1892112462ebc41a8e718f0a45626bec06b1716357c45f84130c4617247e389231afa236a3f4c89f00d62e2c4f08d5f117e104c18f83d90fd22e4c7e385c91246455446d87d90c9e39c402d94910bee03241ad81f3281a1cec380932c9ce3357c45f84130fd23f1c49188db0c9e45543ec806b17162e4c2e4889f27260e941d38b7b16ee5244864918f1ce2399a9c9c06b17161fa45c98d5f117e104c7e3892311b6193c2e48a5993c22962889c9291a711fa63f490118b7a2e3a3f4c06b171627846af88bf08260c7c3f491551242248c4948baf172e1e7c68c835703e60324a7847e9917e0c7c51b86e90fb201ac7588b8a8f3f0e941cd83a716f62e0c5bb831908c650ca035cd5f117e104c18f879f11be25940358ba712463f1c2db8a3720222e6c3f4878f173540464f088a522211fa60358ba7117e0c7c6af879f12ca248c7e385b7146e1ba420988df0fb2278439a81f3114a3b32035c06b172e186c3c4c06116ed01ae3c48b930b6e357c3cf8413117e237c03c807700ea015c0298055063e01ac8348a5d146e1bac5cd87e90f1a2a6482391130c222e3a035c9e108260c7c3c0904716ee1bf40358b7a8f13357c3cf89650baa278431181dd1f8e24945cb87890f02034c8238b768f3f17544f086610cb22e5c5c98fbb174e0774449878901a62ddc3cf8d9b17351e7e4f0939316f62d241cb8b830f0e40423c4c5d503ba01e403b807500ae014c02a8413063e0d5c1ad83950f3e2ddc8d7944303fe2dec3c490468f3f17540ee83a321822dec5c1879f0795075e38b81d6a9e313b42fc85fd1112193c9818738a9db154c2a888dea9b731646419243299b197c6b154c9862225440e68fdf094a450c95854c380e201b4348515b865e456a6b0cd6111ad52fe26f8b390bf15296162815f067e1022360c77f06761b02a50cb7917ce0e9464051bf96f23202570cf1d237e2b84325547f8ef2009a673c15d19cd506620893f8a6770cbc99d534988b24d2429b8b94a7cf021435e86449d930cac4d844ad92c225fc4d4895b095a3b2209acf1d0312061409a853f018d4a6e44d929b28320e329dbc66d02ba1ac471e53b381ba17e258cc45f16314e5e012870f08d54afe168818500e5441e41487d1052e4bca798cc530cb230d23fac701220e1fd49be873321f213ac2708095217611aa455c799129a22aa6f6c32f1e620cd21e6c3cd03ba329c0748ded213d2de60308b79257d083e1078072a6ff2a7c1bd9262934303a44d050b3845e0e5c0ff8d69216545a68b48c14a6071f6446f530181ba17da759c1c524792de63cc8b78835306a40104b7996f22ffc3cc8eb2a5530e5c2cc93b7198511ae3e887d50b221502234c40308d611a400d51f991c6457a8c9cb45108545a618e89b0a243224c91392c909da058c0ef8e26a1bb022c1b348b387a622ca860c4132379425e41187d0a11f1c4c44f8fcd0ed6007463b4ced99da0d04323864b0b1e006a676c15d19d93f6e20c8fdb20450b3622f801b21ea08fc16649e9878a27a24d0cfd3043226842fc836709ce0cd27e9c3691fa60db283bc0d7001a423a7fad4a1112645a27e9c88b1fa60cd2583c705160d3d5e32993e69dc727fc83b480b8e6e1cec38287031b96200c212815310153b7e0f4823d04f53b4e16484069d83197c4bf4af988722be2731c0c51cc50fee18083fa9d7b16f48b5412b922e04ac4ff4eb9838a006a717d397176a0e745f44cd38e0e0cdc75c90af02c6445c1528cd328aa006c9788aba9bf724945668adb1ee225f26edc6530b7a4c043d691f09a23165c3ad472980c209146058c0f1bb6293c6068f6500a22f443b68729182a20442d885ef212e13cc2678ed28e533d945e88a4f181a38bc3948dfb1a21376e4a688e3129a30346ed876d1ec62f426edcddb1eca) (ReplayFast.packedGroup 6 0x2f6c4f0801718c20e9468c81f520a60aec62d8b1716b600dc2cd87e9119a01ac51789fb1abe22fc209831f0fb21fb46e588df1f5a059432e905d12fe40a431783eb170a2b0451b84430a5e1ec495286950c7104a600b8da318c20aec62d8b1716b600dc2cd87e9119a248403589fb13c2357c45f8413063e1e4418c81290886119c23184650b3237749c48fe7028e05241cd856f1f2e34643ec87ed03aa237c7d6905d1e8d04a646680170b360aec6d18c5b13c2318412380371242357c45f8413063e0d0c094835701922ea43ec88df0c9e19442768dff0bf52ea618c879122b23e5c65b88331fce30bc4878cea82530c643c88921072a0e6c1d38281094a4e245e08129038e2ea468442479242104c466834307b207cc76683a507360e9c7ee938917820c6410a8463287a091c6bb4da3802e00dc2cd87e912420aec6af88bf08260d0c494865318d6237c3ec8da31bee31e4717c701104a1f4457a879122b137de6af8413117e005c01b859b0fd2194c46f892912420c7c3f087e31c5e005c01b859b0fd2248418f856f196a110c6fb4cb5802e2c9c5b5806b13f616646ee8289028a32d26d1cd5f082622fc00b80370b361fa432988df0fb20aec4948c6b063e368c63c90a11be138be9a68df79ace37c663988ab188d368e6af8413117e005c01b859b0fd2194c46f87d9057624a463589210e02368c412885b0f9e370e2c790f90e7132de3c886ca963f2b0463947e998aa24a4626459b857600dc00b89e11abe22fc20988cd063e455446d87d90c9e19447878fe5127a1fa458f8cb71a320d5c0f990a118a22b04064859a996f00dc1a183a507360e9c7ee8c07177e1e4418c846322b23e5c487883320392c7e6af88bf006e1fa46268f79002e104c46d8fe505763c3c466865118a6370c58f87011626357c45f841311b645542aa87d900d627ec4f0831f1a320d5c65b82bf016213bc273897b08d6268c8ba4dc3857600dc6af88bf0826236c3f48c4d1ef22c4c00b8fe522aa155403589e1063e28dc58f8fdb15352c7e1cd8fce8fd300dc00b8d5f117e104c46d8fe505763c3c466865122aa1f6418f83430fd20e947ee8f210b7a28dc37491088fd3104c1ec8d5f1a722c5c5ad88bf11b6197c8aa855500d627ec4f0831f1a320afc4bf862f146e1ba42768cb68ef727ec82e87ab163d18be315907503aa2e122cdc5b30bed0aee49e80370e26357c00b82bb18aa31344949155048a209445f841311b6166c32787d913f60c7c451877b0886166414187d1110618ba3bdc03712322474442858f0fd10aee3898a2f13f6357c45f8413063e0aec490877b1252194c46f87d9048a209445185211b46246492e90eb1db9368e18f8413117e27ec41288a3006e005c221934d0b3214ec29882830c5e220c23548a38fa61f3c14188831d2e0fa23bdc8cd002e0aec490803713c2357c53888bf082631846d188df0ef60804766839b11464e247558d1308c63eb4826852e8ef7357c20988bf1b46237c32e865f162e2d6c01b806b15220c7c4bf877b1f5a1bb451b862920ea0a2c3dd477b962e357c20988bf1b46237c32e865f00d625fc4cc898313a225ec32c801718c22d6c46682bb13f6278418f87a1104a28449c4839b1a320d5c0fc907720ea2b4c3bd4da3802e0aec4f08c6127362f6c49087130fb209144128d2b8f3a456258fd02907d90aee01b8713002e01ac4f08d5f117e104c18f83d922aa236c6b88d39048a15547f2865f162e20949cd897f17b624f458b8b5b0fb22784508915918121da41cd8b2922220aea455c5bd15811dee8778a3683af0afc95381d68c5f245c48c84430362166435e82830b1e1f4a00bc0171155177ea4c90bc85c70a0c0f38eb707d1005e00b877b149e01ac4fd89e1117e104c18f83431b463d9403089391a320d5c0f980c91cce2c7c5a4862f189e177c5af8f071e22112417185988c5f1e346cd8883110a4a7c68445dfa0b641746338e0318e10b8e4f08da31eca018449c8357015e059c0fa80c903e634ac6af80a512b619744e688df0fb21f8487482e305ce0dc473e8adb120218bc51b86e920a2399c2ef4b1f93c2104c18f893906ae3464695806b13f6357c45f8bd117662cfc5ef8bd91e221124065905b0b320acc0ea902912aa19744db88df0fca081249cc3431c5e2f441cc8bb2802f27842098939129a2c7c62d8d7d1d9a370c5ed879b002e37c49ec4dc387460e5c5e0902b181135f60ff8d5b9eca2f6a58fc94d1b161dea41ac3991ab63e7a3dcc07f02991dee4f08d5f082620d40ee8b1f0ef61ee46be89658cc224944b24d7d929a316c27e918918120f4ca4647b9929a357c58f8713106a07744f08413119a35f438387b9124a370a6bec9e1106a07746af87810e262c7c4498d7d124a1ee644987b91e4a0e545a48bda9afb104c46683d922aa370c3ec88231af91dee58f883503ba224c4798d5f082623341ec8e5322aa1f643bd87131b861c1c411894d0f0235f6a3b87d08ef7357c20991550fb207744f08c310ef61bfc39a81f31d9a0e548d74b1f906a293c0ee4835963e23cc6af88bf082623346fb8651106a237c4b289251ca62d6c58b85b72066316c37f8d7c9bef293c58fc8f313c2357c209831f163e37dc6168c4f106a253c8648bbf21821bf46038f2317b143263c69046906b233432888349bef)) (q (ReplayFast.packedGroup 6 0x5c058806b1abe22fc20988db22aa15544f0835b005a047c3898173056e2a6c58f87d9134e2f240698ff9186d269e089836f0252005c6408d5f117e104c46d91550aaa278418f835b005a05cc03582b7197e27d408f8713153602c476683ab0ca3357c8aa801713f622fc18f8a37010e18f63d58598856f278418f841306b6357c45f88db0bc60ada171c343074a3f741cd8650856f278418f841306b622fc4fd8d5f22aa0adc1f680af02822e040ca84430fc602c408f88db02e61f640648ecd072a23341a183d90c7a0e941cd83a7146e3f7406b86e9132a268c0a686231a720b8c328cc090e324cd2171c2e3177619444afc31912bb2544a1942e38f220f6417187350e66082c27380e3018e51e40228bc1178e27c44a88d7e8c7b005c61b8d5f22aa1f6408f80170fc631e4289c7011d6102c64f0831f08260d6c6af88bf11b605cc327915501923b3400b806b13f617740588513056e2e041f681950c5605344d3899901ae0e9c4c98c548a2702c42ee85b302e6193c2aa80c9005a25844cd80d7074e17dc61b411f93c20c7c209835b1abe22fc46d8173005a3b3428985dd016218f408f80d68f7325844d48c370b66193c0a0862b0cd6053462a86c5031a191c86886bc8c7b357c45f841311b645542aa812900d627ec18f89951336268c4b08d71056e2e0463783ed089a18ac0a6451393c20c7c209835b1abe22fc46d817322aa15540168ecd002e01ac51b863d074e032c5b58c6b21de144a31ec8bf063e28dc6af9155048a1e844f0841306b6236c0b98555005a3b34094801700d627ec1a187b918d62d7c6378a9b074a4cc415b8b811fba482c1f68c67015e1bdc37a895d12be26a44cd89d10c7a294652d80d68f73357c45f841311b605cc8aa8555005a01ac4fd831f1ae235744b089831352266c4e8907727f219643dc42e391122214446816304160b8c9834a318d8a19aa431c70128191ee66af88bf152e104c46d915513f60c7c2ee80cf146e05340ca87b88c7b112c2268a310c791ee62cc8ddd0f7228c2317cd5f117e104c46d865f22aa155403589fb063e18bc4314941a1d21662431c1d7146d0aee0358d5f117e104c8aa88db0cbe0aec536477b9c8a28da2b2cd5f082622fc46d864f14b10aee2aa806b13f622fc209831f025618bc51b41bf82c617ca095c8bf0df61f8c3bd41298aca06fc6af8413117e04ac3ec88df0c9e04a449d88cd063e0d0c1ec82bb13fe11941888915072a218a48ac49f25d60c0a431c5b313c2425215dcd5f082622fc09587d911be193c094893b1f7a0aec265cfbd0995159670e81be899720c475c9018837f22fc18f812b146e0f640948d5f08261f6446f81bf127600dc46684cb0aca4bb444b87b08acb1bcc3758f310fda30c432c8c4e899722fc18f812b146e0f640948d5f08261f6446f81bf0c9e24ec26585651f7a0aee48e84670575159649d89ff0aca218c37348ab8dd63102431c6d90396372c76d456593fe11942b288610dae24ec5458073200e17dc427c86302c5132e09484cb13fe1194094893b1acd132e09483d9063e04ac6af8413117e1f6446f81bf112e132a15dcd290035091e63987e918f228dc3f686eb18d506fe327893b006e20944158831106621244ff801b0dc606fc6e58940825700dc00b831f048e04ac41587e9025620c4419801b08ce213c09588311066006c41582470f4204a449d803713c2104c18f834307b225040e282bb03e63b341ca83a5094a0c647ee42bb927620cc4ff94cf1062006c15d8734909f04ac1238129106220cc00d81c5127627fca67803711e627846af88bf08260c7c4559101073636dc77685b30f420e6c1ab80c9109d22ae09488a392763ffa427c6e50bee213c3278735048a237a3f4cdf118a91b365b58b2719451ade54889fb117e2dac5938c55182231cc82e8147029240a47a387e1209d04ae1238129127623cc00b89e108260c7c1a1812b0f62221444b86cd188e310c35b8ac106ae1fa477646cd825224ec3d88897002e00dc18f86cd18e622ac62a46cd825224ec3d88897110e2214095803711e62784209831f0d9a3bb4880839b06ae1fa606487e913fe3e5436885f68fd324ec48e925328b216a418b848724961b8a366c8bf063e04a449d812b0f4227845608a370dd2531c606839b1a3207cc36647b19232245c23289fe825722640954247825200dc00b806b13f627846af88bf08260c7c1ec82470fd231e41228c5316ce2c8c63487b12736237c68c8be10cba197c100897f0c5e25043c28d9517391fa6094893b13f620943f494e929691fa622184650b3227fc1419147122d091e094893b002e27842098343048e07cc7668e2f0f6324ec63c87b1074e07345e347b1868631e41d2839b074e3f746078bc708c635da123c1291276091c2338465003627fca2c85a90b37121c3724247825224ec1238fbd10b624744188a510576533c39a42bb927607147d44247922a04a601b801713f6278445f8413063e0aec2cd89211b46318462d82470f6204a462f8701104a228c3e8828307d2110c6e1885a82531ec44f08413063e005c6d18c6102522f6c1d28d1903ea414c2cd88cd0576316c1238b1716b600dc3f4806b1abe22fc5d488df0fc21dec51b85bd12092ea658b8b5b00d627ec18f865d0cbe25fc850862f158231723d8cda30252) (ReplayFast.packedGroup 6 0x25441db8a50922b194400b8bc913c2104c18f835701a62b4c7b68b6b0d8a02c4017806b13f6357c45f8c111e2211242cc81d50566245446f893712fe19ac4dc895b0c5608143778a36926f357c20988bf063e005c32889e117920d5c0698c37122a237c32780c90cba160c62a4915a9d62f8a42ed0b718f11ade017896112fe075c4d4895b146e170c0a64651848e1b144f08d5f117e104c46683d91246236c15b86511ece1592328c95106860e5499a8a511fb9159645f831f00d602c40178d5f0826236c8aa855503ae28dc2d982bf0d8a27841ab85dd0cd6112c2b28b4e856f02c46af892322aa0afc45f841311b61554017806b13f6278418f939b28160e946ee83571ece2a6c32885dd14b1096e36280b1005e01ac4f08d5f117e104c18f876904b6248c8aa88db0aaa0afc15b939b28160e947b38d171536360486f42b79246005c15b8b3b1766112ca4a8bbe889702c46af9155057e22fc20988db0aaa00bc035862f1d810ade0588d5f1246455415f88bf0826236c2aa802f00d6278418f83a70c3a3db435b866b12fe01f4317425b802e24dc00b80b103fe2172123c6c50162005c6af88bf082615bc12382b704b6237c2258c550fd351fca4a93e118d5112e00b8b6b016200bc03589fb117e104c18f865f0cba112c1f58b85056640da225c65d0cbe005c5b580b100d622fc18f862b0292112c5f187910f0a31ac639820112a5112e5b5802f03fe0294635877920b631ca12dc9510b52091c36282b7122a005c5b5856f0126233c12d8c55089605143f487e510bb1e3c635444b816200bc0358a2f13f622fc209831f07d62e1447b844d0896075442e86328fd302c415f87d9002e2dac017806b0fd1245600b8b6b0ade024c058802f00d6357c45f841322aa236c3ec8555057e096c62a865f0fd340dc65a8c79153627c40ff886f06322f8a15bc7690ade02c4017801700d6357c45f84131246455446d8555057e096c15b85d50d6e2cec5df82bb0cbe2a6c4bf81ff0c5d1ade0588d5f1246455415f88bf0826236c2aa8769005e005c03589e1063e0e9c7b68d170cd62af44d28a81089a021c81b844b03ae2c3459f878520d10ade0588d5f1246455415f88bf0826236c2aa802f00d62784466831f27ee0e9c30e8f6d1a2e2d3c61690371349096e3ec947f004e3e4412242478b5225446af88bf0826091c491915511b61f6432788690b2e1b72123c5a912a202c40f9801713c2357c45f8413063e0f645e48247186e034c37e90c106ae2f8c6088395063209e443982430fb2237c12d9208848f005c5e485a90126254405881f300d627ec4f08d5f117e104c18f824718223c442248399028216640ea82b3056e1fa46358b4917c60c64547887310e21f6441391f511be31e432786490d6d0ade4a885931f320c64028907e848f16a44a881f3056e2f8c0ff8c6b0fd21ab42cb8c5510d2311c2de8a37048e1ba444d94988fd316a44a88b231f2e1cec18b84ef24964b5c03942b78b52254418c83b71f3209e44388243104e4cac3f48c78816304a400b89e1117e104c466831f06860f64766835b072a02c44909339056e24544fa8bc90732034c1d18c11186e2f8c18c879114a23e5c7cc85a91647200c6e5924b25ad27d648a8129002e0c7c45f841313c23b341ad80c901620adc466933912420e540e689f517c604e41cb8c112306041c00d878f117e357c58fc5a90fd632ec2cb864f260621a24fac8cd0252005c0589339039a245418f88bf08262784766835b01920adc5b58921072a01ac4fd8d5f06321e446bb89a7088616646ee8167015e27d400d8d9d060213dca69827910d631e410587d9050e0a2c46f877b186e058c947477b805a199c2ee877b12fd27d60e68b1f1aed24560948017063e22fc20989e11d9a0d6c06480b1056e233499c8921072a0f6448a8c11072e0e645f18bc906320734252933d13ea2c7e0d6928893eb2f240e68319094a36748e98bc8922b0c7c45f80170252104c4f08ecd06b6032405882b718d632045b588cd2672248401683951abe29c448a8be307462f240e691830272041c00d85a9163e32ec3b4864f22f2237c63c87d913e20f7c9a9924b13e92c7e00b812913c20c7c209835b119a02c499c88bf1d9a0adc635891517c60e8c5e48c8116d6248401683951abe16a44d383171976193c9a9924b11be27d662a8c37024640ca4d3c1cd023e3f7a48ac129002e0c7c45f841313c23b341ad80c901620adc46693390d8a2484016839500d627ec6af8a7106860f6418c89a71792034c0688c3713ea29442d48f9710e21f6448a88271c72237c392844318f228dca7685991bba0a1c52cc62b0cd5294618c845f122a34824faca710ed21e1463986eb146e1c8c2d98e90934f005c09480b10632104c4f08ecd119a4ce449083950c7b257c0e68fdf08be1e7408f42b7919a4ce4490839506860e941d389231fba4e745e6831912be07347ef845f023e52543c8878519e231bc7fb8c76823f16a47cb88711f32450c80c40b193c20c7c209835b005a3b3403589fb1abe22fc8aa88db0aaa05cc08f871301620adc4b08a9b1352266c31e83a7146e1eac1f483ed032a02bc528814c8c7b01ac6af88bf0826236c8aa855513c20c7c1ad802d023e1c4c0b982b7153602c4094801713f632044d38c11146e112431e49a7863e))) (q (q (ReplayFast.packedGroup 6 0x5c03d8c81001a2f9c83d806b12c226a44c189d112f64e6c6378c5928fe0d0c4668f2f0d8a104c18f94a106ae07d45b989fb117e19ac83c80cf146e02943bd86f518fa4fe463b87ed029a06345ce400d824602cc12b8129002e01ec64080b1005e01ac4fd8d5f117e104c466831f07b2319499c911322aa236c15f855512c2075c4d48a37015a01fc00681d51f35048e094807b0632005c640834312a2048c1ca83a7273a18f45e64123825201ec00b8c81016207cc4f08d5f14e222fc209831f06ae032418c8d210f3a010c3ec914911be2f3432780d3187653c463785fd23ee133c8fa926518ed03c66909143223d02ce094807b002e27ec4f088bf0826233418f80b312424ce418c80f106ae17fc0b38bcd04b20faa078c12900f6005c0598319119a4ce44908c8113f60d0c1ca83a7273a2f344af844308be37744d38145292a3162059c12900f6005c64089fb13c2357c45f8413063e0d0c46d901b02d63d9c63283eb074e4e74221895f179902b66af88bf0826236c05889fb0b3237740ea862b00fd01ee05881f30252005c46680b300f6091c490933902462f8c18c80ad18d61e448a440ad93f6005c0e68be31aee110c6ee8141079e0c647ef80b103e6357c45f8413119a0d0c1ec871304b602b40b2816b028a110446f8c5505aa52c43f489a704f221ac22f8d9d07f6208c94481b126be3524078425b93f6110c2cc82831bba005c05881f3063222fc18f80b7029228dc62a86e90dda38e437587e918f251bc3e88c7304f2367416a823d1e3a4a2a056c0b113f6005c0e68be31aee110c2cc82b303aa37740948b6b00d6357c45f8413063e0f6412d8275031a06c415b80ad11bd0ade3f286b684eb07345f18d7705fa0f3c18c8d9d08ee269c1c082750279096e00b8be303f70f3c18641238826357c517806b002e02c40f9802f016601ec1238921119a04a499c81ff03f6278418f825b072a0d5c06489fb0772304478881670892166463581cd16d622fc2d887eb0f1e447ca7886950c9e237c3ec8873062e4d4c62a81230c6239042a78a9a84b7005c09480b1016601ec4668247267207fc63581cd124227846af88bf08260c7c12d8c11072e0d5c06481390b621fac3c78b1f223e53241d8425b802e02c403d81ff18d61e3c20988bf1abe02cc00b824712422334094933906860f640e688cd163e447c22f895d0aae1282123c01700f62dac05980b1005e01ac4fd8d5f117e104c8aa88db057e1554123825b0b32075415b825703fe2a6c3d580b1005e357c8aa88bf0826236c2aa82bf00d625ec0948017119a0c7c1a182bb146e3cbc83c8a30856f357c8aa88bf0826236c2aa80b1057e00bc035897f002e2dac18f81d70c5e01fc51b425b816200bc6af9155117e104c46d8555057e01ac059807b048e25844fb899b002e044c4f0831f0892021c0eb83ab06ae28dc2ee8fa4848f005c4fd89e1117e104c466831f06860f640b2866502d63d9c63083eb072a25440e68443280101ee05980b103e6005c4fd89e11abe22fc209831f0686248c46d807b0cca197c0b58f67056e0fac7ee844306320b8c4ae8c4d292a452203dcd5f1246455445f841311b6155405882bf005e01ac4fd831f12c225fc4c189a913722744123805b04ae075c51b807b089601fc00681d507d20fb4226814c80ff02c46af9155057e22fc20988db0aaa01ac017898313a225fc4dc8961135227ec18f82051c9e4fe405b814d00fe06544a0407b917e0f64003807b00122d6c10291131c9e2102123c0b1005e357c4919155117e104c46d8555057e01ac4b089a912f602cc4fd831f06861b144a881cd056e075c2b28a371fba35dc22185991bba075405b862b0cd6053403d90788167005c6af8413119a0f6412393210166016c12b825b0ca234e45ad844a8ca32efc30f8c4c84b7091c00b88cd264202cc02d8d5f117e104c46d91550fb202c40f986230ca21bf465b8017119a4c8412d46518c4602cc6af88bf0826005c46682472642236c328825b0dfb198430e8bc084b7096c5dd46519abe005c46682472642455412287a10c4602cc45f841311b6155405882bf005e01ac4fd89e1063e1754328933506ae3d9c4b089831336274412d90768ca317546af8017119a091c99091550fb222fc20988db0c9e09141f880b300b6525431183190aaa02c415f802f03e601ac18f83b704f208ec055825b16762f045e18f7903f21c5c4bf895b146e16fc5de425b9abe455445f841311b6155405882bf005e01ac4f0831f074e3db430f866a8167357c00b88cd048e4c848aa88bf0826236c2aa864f01620afc3ec802f03e604a403589fb063e2f247f28c610c461fa44b28f79186e260c4e8825b17c6075c18c8a37016630441db827904761b2c63594b103f2393c1f893f901561ee2059c0b1005e357c8aa88bf0826236c2aa82bf00d625844d4801713f60d0c1ec8f11016e053405994271069096e1a182571e5d091e00b825b0ca22f2437e824690bb1fb443146fd802e104c45f8d5f016207cc0ff8c6b13c20c7c37e83a306ae03245698f6d00d6245449b8c550cba237c3ec87e110b924de61b866d132524560ff8c6b03f62dac362802f03e6357c05289150cd6237c623912f1535245682d905d18e6426463c4247802e19445e48247119a0d0c1ec8be3126e30441cc8914926f) (ReplayFast.packedGroup 6 0x43f45a940b399064d94a54402f96f2320401793c8816317ec2678b68805f00bc387888902120adc1f89301024500be14b8109056e0fc40588c29005e2de464082a717fe001455b81f5057631bc84788a727620e5407181230b922cc422f918719e640d40598c768577082ca0641f5816230a41538bff000a2adc0848b79190207d415d8bcd074e0bac45342bb83ea02c461482a717fe001455b829702120adc1f88b7919020aec175d08f10c631ba15dcb79276240d4a3c8f2883eb0424058937d0a6e0adc78e8b3118520a9c5ff8005156e0a5c1f88b7919020c640fa806d042a0b448838c6f0036423c98d8d252156229a0facf1d02120adc1f88073057617dc0fa42bb96f2320407080d927950a9e14b8109056e0fc40588b7919020a9c9be853705661732153c2b702120bac78e8b31052e0f0c1f88b79292a0c6400e8279057610cca02927305ae0a9c12a42bb82120a5c17582b707e202c415d923e85d70a5c1e18109056e0fc45bc8209292a0c6413c81e70faa0aee29b82b303e90a9e19a83af255635441b6838b03ce02ea14bcbe7021202c46148b7919020a9c38388230fa20a5c5ff8af505fa1da439a8fcc852f0a9c383810910461f3c29b87d11f220adc05888cd16f23204175806d21120a5c78e801b19ea1ac415d935885d70a9c3838823056e4bcc36981f4854f2f9c15b8109016230a45bc8c8118ee009c3b782fd17fe0bac0fa85c905de14dc38882a685df0fc4039919d25ee03ac943838107c213b410e42a787e20cd404283e113e248fc3e98701054e0bbc3a28b3d10d61244943438180e646740a881bd03150bae5bc8c81016230a45f38c770ede0bf45ff8109056e0c5c17581f4861b1c044fc42fd800a0e9447642eb8b9201c41f8919d07060afe04585f6857730a45bc801d0e0e208c79787d1220e422402c919d2176022c94342b783ea19b45bc903485670cd466a42759f6608a46d6857f09f1096e0e286db13e24d72095c3c51fbd04260848b7919023dfc339867925f504263f68c6f0fb202c4614802f16f232047bf908f02562ffc0848413000a45544b68ab7159a2b1c5f388a714e600741d38c77179a1bac93289b1099e175c81e8c3a82572de46409461025607d65bc85cd190104ae3558f7e816300bc5bc8c8101621f643f68c6f0256223419b8331067e4e7429f81f50c9e32b20facb791902423c6b0412b816204ac444870d0e1e1f0c3e2815f289e192a095c12b054611644148f16825702c409587f1172904ae0958f1d16f2320422d92af0a7a07d459287d707e60ffc6768259a4c617320fac479016104ae05882a50256341c4f8845b287d04ae3df853d24da36fa058c0b1067a1c3c66b91172692116c29e92ae816304ac61d8b79190202c4973414d8a7a0534887801a816309d478e825b26a60cfc0af80b1190a33b2017c8cd1f264c4c92181f5005e0acc12d833f04b2445c058827526a50ace4668f93262607d40178f7e84ef0a74204402fa48619cc0ab8425140a49140174275884645ea12dc70d0a7e0fc41bd935283eb07d482442598a6e053489c80732692339c70c917a83eb233492193131f2617240958f7f0cf2055c212802e83ab0f0c6f0412b82561c34387815f029a02c49179263227245ea0a6c70d0e1e057c44587cd0a6e44e4204412b82564d240a685370a7a44e4673801a829b445c9bf412b867e0cf429f937e816704ac63794eb03aa1bac5bc8c810ed6221c0598c3b048e19b4a1a8cd5099e2ffc38f8cd1157a2b3c45393b111b20e9c206814d179a096c03941d58246221c1238cd50baa04ac5bc8c8118de1dac37581f5119a490c3628bff19e207546258275114e096455b8a7129d6344a13acbff048e2de46408395074e2f340e68f29009e3e241c380e704ee0c4c0394259840207e4466924318b21bac5bc8c810ed62cbc5b98baf114e2adc55e8abf1abe325451b8a8106960c8c46d94db11b2197438e8cbf12f62a744aa84f527fe12ec17584bc83eb33c40598c3b048e07d455881f3119a490c637888703aa0964267872314de26c4084913926e509666258247110a17cc2fc924b257e096412dc3bd039a3ca41c290f484b32de49e08c80848f22146c241f5910a4a8c10981d780e6492c6c141d596f22ffc9d89169156905364438885081a104c614815719d904ae3cb9255024730ec059cb79171902c688b8a9e815b10bc786402f8c9633b429f833e802f25442d8878f09da21cc18b9232801b372c4019406800b22fc209831f1abe278400b8129016207cc03d8c81001a2f9ca50939b06ae31bc06480051762048a002c9e108260c7c094807b001a52841ab80c9002e32045f3939b18de02c40fa907b068623347978b73005e07cc0358a2f1abe22fc00280ad12fe41d451b80b311be1964091d4f1187502ce0958a9a815b188c4a894a106ae03241a1865d11be153ca788c3b0bda4da431886950fd501fe2c290f8800b2784209831f025201ec00694a106ae032400b8c8117ce4e6c6378343119a3cbc05881f31abe22fc62c800500fe237c33380ac80ff1f8442e8c7c800b04a403d89e1002e32040068be718b2104c18f94a106ae0324058907b068623347978b7300d6357c45f807f11be0014056ce67187500160178983153225ec0fa9079019e28dc00280a480ff02c401789e10252)) (q (ReplayFast.packedGroup 6 0x2ebc6b28b8b125e01d403b805500f2014c02b806520d206ec5d3876f04ae026c6e4843d01522dfc5c18fef288642fc117831d03fe270c2578d9283c706ec2178b7703762e9c2258b7f074a2ebc03a807700aa01e4029805700ca41a43b78b3315e2087c1dc8b83045e0c740f189c3138204a453d8cb123420dc422a8a0b171e432ca72444b837610bc5bb83c5043d10be5d383ff8c2e2e3a10fc1bb174e2ebc10f892112522e5c1f6c1cd07774a544ff87ea84c30ebc68782611c2d087e0dd8ba7175e01d403b805500f2014c02b806520d21dbc10f88a7072a0e7c1d48b8316ee24f426d8e17172e09864ff81cd2305087e5d7807500ee015403c805300ae019483481bb174e1dbc04f809b157a35bc10f8b7f07760e7c1d48b8316ee0a5c1128b8f04c2183c0f9908717150eee10f8b7f157a35bc5d7807500ee015403c805300ae019483481bb174e1dbc04f809b04ca08941178b83052f226419791c8843f2af46b78baf00ea01dc02a807900a6015c032906903762e9c3b7809f01360e9417e81e304ca2e1c5c1822508da0cdc44c8393127a49eca2641bb96fa06ea0f1c07500ee015403c805300ae0194834809f01360e5c41e41bb96fe253403a807700aa01e4029805700ca41a46d08b83072e08bc0308c9f16ee2e3c442861101f22e2c8d08d8b13da35a4a21406b928a0ada032c29716fe06ec02a807900ae01dc029807500d6512412b8065174e0fb4a21842f17560eec0f1821e87db0a5c5bf8065174e06ec443888b04ae1de41f681e320aa086c39884e105960cfc0718b87145243c45d7850907fe016c4a88872870f20ac3d842978376095c3c18dec83db0e941cf8b7f065e2e0a0ddc44b1756015402b807500ee01e40298387288601945d3877103da07cc12b829716fe0e940dd8921275512f630f861d172e1a045c5429788962eac02a805700ea01dc03c8053070e510c0328ba70ee201aca2486ed03da07cc14b8921086e12f45d289c314e21c843ec84db11e22e5c7188681121912f6712843712420e541d48e1116ee03a40728e3109850a5e02a805700ea01dc03c805328861dc40dd839f17060a5c8ea444b80aa015c03a807700f2014c1c3944300ca2e9c3b881ed03e601aca24809f013645e453c89c7174a09841cf82251706226c934844a897724844938923172e2eac34087ff2569123e553821a8897027c04d8ba504c20e541cf82251706117c1c543ff9242248c7358baa870f2e3c1c38ba7149e2e5c1f0860d17150f863be88e32242211c7fc4387a31a2e3c7fc8dcb0c2e184c5bb8e01172d07b602a807900ae01dc029807500d651240f68b7f070e2e9c1f08bab085e0ffc5cd442f874a07fc3b88b371b3e2e921ffc387174e1de41f6ce2709da46321f0c1ed16fe0e1c5d383bb874a015403c805700ee014c03a806b289240b4a2181ff0ee21bb40dd8ba51242270c4e08a710e421f647a8805500f2015c03b805300ea51243768a710e46133c4f08b8713560c7c4648f2706b216cc5c48b8a870f1e045278b97171e224c459861516ed07b60f68d23174d0e0e1e2836883db07b41ca829706d107b614b81ed070e0e0a1d5cdc9172d0e1e44f8929172e0da41b5930b078a10cc2478b2d249624320f6c89f03da1da43b88b9b259a0f142b441ed80d607b41c1d123175507b602a807900ae01dc0298075289222ec4538ab71abe0dac2068e4f11b2526c5cd406b84ae1e0c0358d23174e0adc5d38ded03da2e3c0fa861716ee0f1484f8381a33a19fc3fb41eda31a2e9a0ddc381114d01ae1c1806b21322e6a035c1ed03762dfc1758bab04ae1c4c0358893112e2e9c5d78771074a0ec469a90be80d71e0c38382570972524c0f3824d05d62eac3c184b9044a0eac4e1806b170e0cdc6b78abd0e0e262422b92b9175e0ec45d38ff5077625346ba8f75295507b60dd838316fe0bac5d587830e0e01e403b807500ae014c02a840d2132510c1c383e1292607b21f0c2c7081a0bac5d587830e0e095c1c384b9292642d40f3824d07c246945d743e18f060bac5d5840d070e12e411283ab1ade2af44e18d5f10461c1c1d88ba71fea2e4c1f08921124a2e5c137913887c33d6c52d87d919a62e2a1d8c3a512460a121c3c1ff07c106ee4118b7f05d62eac3c1870700f201dc03a805700a601541c2944303fe06ec1c3840d07620eac11284b907c3224c44b889b174e2ebc5c1877112462ca21d8c9c300d62e1c2128ccc8377015402b807500ee01e40298783070a510c1758bab110e3bd425c81bb098a089419f83ab170e00144e1438780aa015c03a807700f2014c3c183852886208c5bf82eb17561c1c1c382250756270c517806b170e10240dd81410a421f447bf83b102ae225c5c99243175e2e3c2de86a10c710ec67bf81571ebd0eae0ff809f013609741d283a30f122e9a1c3c05500ae01d403b807900a61e0c1c2944310460e0c1758bab16fe1c1c12b84b90ec207c44428893112e226c3e881bb174e2ebc7f787d90fe23dfc91884c50ee222e44918d6102aa0bf43278ced170d0e0e383825715ea0e0c11182d3212d0e163f6879e8707095c57a8783019a1cc43cf43819a6a2e92177c55d0fa90bae3c1894705771c1c41187ef0f9e21a42ac8d451f410ade26d8b96854f137c2fc4297971e07d630b860f171603a45bb410996ae) (ReplayFast.packedGroup 6 0x173409fc4af017713e400b8b7b044a02ec453814d06322adc55a8cb1097a04fc5c183ff08860dc41bb831d16fe10845c7861301f22e5c0958b7687ff005c5bd80bb114e053418c8ab7156a32c425e83ff1756251c2138d8f09450ffe27c801716f6089405d805500ae01d403b807900a612eca2188a7157a2a040a6944907fe39645cf823d0482230455b8ab5196212f469e8a911abe3b1c2b2880f105a47d447d8cfd276a1a54290862527162e4a2b2c05500ae01d403b807900a612eca218e4f081a005c5bd878509f2090418c82b7097f25442518871038a15921ffc0bb114e2adc55a8cb1029a12f45d7845d07fd12f602a805700ea01dc03c80530976510ca2486ed09f2089409f8b8301762e1c4d58325238e28dc8088fc6829b02ec02a805700ea01dc03c80530976510c4538ab5196213e4112813f170617748348d3b101e05345c391c71fd22ebc7e38443127a12f448c414d80aa015c03a807700f2014c25d9443017613e411285dd20d234ec407813f241e229c55a8cb11706005c5bd814d08864d7c1b88fc1063a10945bf8df502f2478a0a6c05500ae01d403b807900a612eca2180bb09f208942ee90691a76203c09f8dbf04aa518c8d28baf097e2eac45c814c897f109c7d0414d80aa015c03a807700f2014c25d9443017613e411285dd20d234ec407813f1b7e09540488095241e229c55b8d5f097e103489c8425199a358c3f888890c9e1f4c0a690f9172617cc52d8b8a897f015402b807500ee01e402984bb288602ec27c82250bba41a469d880f027e1bac90788a7156e357c53884070806375c445888d06360cfc3ec87f11efe1fcc3eb8a37097e1d9487f85db0bf62e2a2eec0bb114e2ad465884f9044a04fc5c180bb0bba2e1c8e38fe9175e110c49e8d668bbb005c5bd8785063209c4411870709f209046748073056e25440e58871247a159225dc01716f60adc4a884bb0b9b155c5d744bb856e3eec5c5801716f61e444a883191b7217345d584bb117217744018dcb0bff492c93a45ed956e2ad46af8d3d1eb6392467f45dd92a2005c5bd831909f2089409f8b83017645647cb8873101e4744a6e8b87064a112474045cd8ffe35148b845a58b523e6436e458b925235945d545698e164eca2b2c5a90035156633f8b2c8aaf1e742d88ee913fe010c69083191062006c0e28ed522861b8a2aac93b29be3bac4188ee289f3005c5bd81fb0701136e3cb821706ca222c261ce09066912f65c388cb171e16f401b813f17060c9405d801716f612f44538ab714ba28dc5d186eb17361e5c87987f516fe04a45d544bd971e1da43b58b9b0c1e49545c544af9242005c5bd892712462e5c5d584559a4250ec4028d448897203c021442f884e221c6e692a111d10ffe00b8b7b171e184c30b8b970e322dda1d5c40506ff054c039413f971e04fc00b8b7b09b6185c3078b9716ee2e2c7008dff0f2e4d0c94c413f87560adc09f888d01c610bc00b8b7b07fe0dfc794442f96ee18745c584df1cbe52fa1d5c4db172e0eac1ffc01716f6257c1c043ab80aa015c03a807700f2014ca2184db172e04fc5bf80bb002e2dec22b846308be2e1c5d783ab20d21dac37585a9085e2adc68b8bab07fe165c021442f8b52001480b8bab07fe1ab45c785bd17250ffe4a892e90dba12f45bb43ab827e005c5bd83b702d904fe09f838187fe2dda09fc32f002e2dec5c786130c1e2e5c5c581e3027d0c4e46088fe817702ec15b42cd927a10dc6c78e46843f20b491641f59172254418c8ab7156a357c69e88fd11f6110c6f194b9093e071420689f11eb6162c0f6c7911b71078e8dc820902c504fe07491b904264a3a05dcb8f072a005c5bd86170c1e2ddc5c58103009e07347948b7f027e0e6c0738b83020e078c05d926124960b342d282688177078c05d823b03da01cc79c85ab026e147c3c58fb083db0c4c99441e389d2137c03980bb03770c4c11d9328813f038c26f9246802f06ec5d3801703da0e941cf83a916fe2e0c5bb8b8f0c1e184c0fa8b8b172e026e1c082f080d7486c88f4017802e01ac5bb4065866e49f200bcb8f03c606ec5d380171756248c03a807700aa01e4029805700ca41a43b78d17156a34f445c809b11fe1a5434d9481172d026e03a807700aa01e4029805700ca41a404f809b03762e9c3b781e3002e2eac68b8abd1ade099410f8749045e2e0c1128ab51482110c47c8b8f0772183c1c48b8b01e6182c2de861317262e5c2d8866d12a232ea10fc07500ee015403c805300ae019483481bb174e1dbc0f180171756248c45c8d1f0d2a2e3c3098b9700d652045bb406b837610ba00bc01716fe0eac0f1807500ee015403c805300ae019483481bb174e1dbc4938969002e2dfc21b807500ee015403c805300ae0194834809f013606ec5d3876f04ca08bc5c1832f174a07cc1b283b32295005e03a807700aa01e4029805700ca41a40dd8ba70ede095c1a1821f157a35bc85f806b03c606ec5d38257002e2e5c8398b8710123a2200bc3430ffe06ec5d383ff16ee2e3c30780171715087e0dd8ba70686078c03a807700aa01e4029805700ca41a43b78257114e249c5cb8e25006a15145c99449170e0c7c10f80a9217d087e03a807700aa01e4029805700ca41a44e1901114b9078e0f18bab1aca2e2c10f8b97037634c210fc1e31756)))) (q (q (q (ReplayFast.packedGroup 6 0x22f4131825d1142185c5a1839111b20c1459d9173081a2c62097c4bd167e098455e8d6f0082009c5b5803f00762d7c16687711686098c13281f3060a11fc26d83c1025e223459d80e90705136e1608b6f004e2dac0038b631246462c5b9447f85822dbc0138b6b000e2d8c23f878310463c7a1e0c261157a35bc25e8b3f059a2d0c55b8d5f05822dbc020812f1676458c99291570c9e4fb2130c3c1167e09845ad84bd800e2d8c18c895101e316c402191f5038a03c425dc4e30dc90f0625d8769004e2dac020800716c61dc45af86ff1b760d84a518dcb078217fc02044bb804e2dac1608b6f000e2d8c68b88a716e6225c1608b6f004e2dac0038b631242248c4948b73070e2d6a257c2451e7d0e0619a93e886c3009c5b58041002a001c9648b62859b2d7c0138b6b0ee24312160cd65008109865a9820b804e4362097cb53004e185c5b54109913638fc8fa929080fb1bfc6f68f1928265112020cb4f004e0d845b5403d927e0982013c00716c61e1c4498d1d04162d4a003c00716a5002e4138dbe80130f0c26d8791042e46744008f84800f001c5b98009126a00240038b731122009c4564009800e2dcc09782cd16ae16f401e804116d61dac5af807d0016200c004860b0c26183c34a8b5b29de2d3a004c12f16d61dac5af82cd16ae001c5b9876f167e01f400587ed16ce1bcc40085bd1486297418d810916860c745a38899001104265b58217229a0f24257407d92760f02005c12f0ed62d7c3b78b3f004e183c5a786cb09da37fc10a861316b6397c94c4009859a2d5c0048b6f117a001c5b985bd007e01045218a47146e0014540831d16961d4c5a3880f11c10026097876b16be1dbc59f800716e6009c49787ff11ce0e0436582151e01001e09782cd16ae16f401f803d00821a843058a471502361c5b3800716d61dac5af87010fda3ac41c04007808200fc1668b570b7a00f4350860b148e2a046c38a43145e357c461807d001600240038aeb02122d6c0348b6f124a194c318863305823cfc46d87e70fca05a42a442c1859a2d5c2de803d00821a843058a47150204245ad806916de00fc6c38a43145e357c57582c08213010401f82cd16ae16f401e86a10c16291c54084bb02121d4a25dc041007e0b345ab85bd007a1a843058a471502361c5b3812f004e203c4a584bb16be1db47b18b3e8977252c38087ed27e221a42d490f90f9d0426020803f059a2d5c2de803d0d42182c5238a811b0e2d9c5228adb149627cc097802710fa1bac39f8b5f02121fb4490904709fa2cec5a38375072a0e641ce88af168637a459f412f859a2d5c2de8027007e00f45758041025e2dac25d8b6f097a182c5218a471abe28bc5408dad0e9e1d445af86e90de6203c5b387ed09f22dcc1608b5b12964572160c017117a24943298f3f11b618c431982c10a9e05a454d44f9917a180c5ad87cf0ca643b225ec6a10d2e2de43018b5a897704bc0348b6a825f0e0409784bb16b624a425e44bb825e24841668b570b7a00fc01e804109762dcc35089230c162dbc5238681204e2a046c38b66897b35945b744bb825e248417584af8c2e2cea175c1cd0fd616c488f89ff294e492c0a6c465151504be1668b570b7a009c39e803d00820d845a786130c2e2d6c59d82eb14fa2a0c5408a71142a2af430586950d422dcc0a68b5f0dd612bc93284cf025e2dbc45e8d5f114e0e5446c8a37081a0d1418d909f168504be49886810dc217cc2fe812f098d12be3ec84af138a2dba257c7d9246e09120a6c0270e2613b40a683ff82aa48d2175c027007e01046d6874f16be1ba4276814d24690b361668b6b05d60f063098b5a85d70b345b582eb16de2514768838085d70b345b582eb0703183c5a742eb8cda172401b8b7305d620445b393fd059a2dac013873d007e010408d85b116be457c3b58dad15022af430b8b3b22c6013c5a183b1167d0bae1668b6b006e2dcc49188b90082046c2d88b5f0ed636bc5408add11f6185c34a92e916750b36013873d04160ade4a581dd0cda16c46e7938c84172d6c30a80611675009e013879916d5009e39e889f004e2d5c2de8769007e00f402086130c2e2d6c59d878f16be36b45418a152906182a0aac7050e064eca0a6c88511121cf45af84c70e661cdc0a68163169e18343078b5b1b362daa0a6c8850b662d7c108820b168601440a68b6b1d7e1fb41e0839516ce4f1c5a391730de60c74848414d8c1e184c5a78b5b1c02372a05dc7831c460bcc6b340799e3a055406340779af6232c62b4075854a0a740ac814f0a6a01ca02ac7ef00d2251c68d8bfb11d235144a387ef00d216b403a8c6b05d631cc02a8be30f3a449203ac7011cd501560348d450b5a01e46408427184a389402a88cb128e400461b85b7063e01d40ff876d00ee26c46e040798872351421389470fde20947ca8d05250901de03a8069128e4004213840d188e01a461288c503fe0c7c61b85b51362277c9dd4075928e01a437586ed18e631e402bc783057501560348c5480a71854631401780a62e9c00b8f6516f5014e15b805500ae01d403b807900a612eca2180bb0ed62e7c3b484f9002e2dec02187591f1e0e0209fc8970aa902ee05d84bb09f2005c5bd8319027e2ebc01b814d172e24a42c58bab17161a34166861d0f3a2ddc73b9148829b005c5bd80bb1242) (ReplayFast.packedGroup 6 0x22540bf8c0900f2301c329838306c61ca44488b79124a3edc44388831eca00ac0708afd1efe1f52070c89116f2221c441802b0e8a2bf41e38fbf06ca203c7a64079801622541c183630e5222445bc817f181224944428883075601e49f387d524c60a74242894d1ec601741e3802a80f30d8c44a838300f21ca44f888870f9603849b882c7287e1212163c89500f23014407817f181222445bc8ac315b2224c443800517d20f3430a8bb681c322541c1872900f21f2c602880f02fe30244488b7915862b646af89251172221c327864111b610342048485000a01741e38be880f30eac44a838306c61ca44488b7902fe3024492888711061f443e785370a7e01e40399089058a0b1c14e8485071e0dac070438f890a2de46048925011603867b2802a80f322541b183830e52220c1d587cf0a7e1f44005817f00f20e3c2424079910e220c50782a50eb6038403c43ab801622541c183630e5222445bc817f181224947db88851efe19e49f3838f090a055c9f2438f912a22445bc817f181224941b188871eca2bf4015400b912a0d8c1c18729110a220c413800b286e422c927853d0cf20234325400b802e001c44a83830e52209c2b784fb18161bac4488b7902fe30244928fb7117230144418c072202194c0058fbf0f9e05943ec91c123e22b1c69e8a131b4e459431983e5016a06547f9400b800e005c44a817f1812301c329910107061ca4413856f181622445bc89251f6e22e46028b03110e220c290853b0a6218c43e08a2f145a1f9456c8ad11b4e236c22185e1081a1214674800b07550e0e552836282ff0d8c5528383112a252c1b188850e523dfc34185f702fe2c521c1c89512960d8c44988830f321e4c2d8872910d2209c9c64363912a3014601861100c22eda1b0c5970d850d7e33681dc85df108491c41e583ca07841779396859b2f8c6358c73277a31e2160c38f28ae0e2a155c899104a28cc23a94b4854f01a46094261a72230920f8c79d0a2904be6408c2518e631ac60886eb1ff501de03b9452818724f494a409b866a0d92020d3eb11fd00fe93c8072807724f401b83c508420cc46ab845d00763dd40e080230042036c1b3403b88424942013c3c50076010401f8027013a322a013c03702060f14074932502360da412e8e1103e6467427485f90bfa22242d981630cfe450c2ae91b703be4df49a780271fc2265c8cf832524e23b6c4d88a6f0e42466c991402781d20f1408d8e1104ba467427485f902c646dc2fe914311120da4992855d26fa19fc32785b3081a009c0888ab71abe026c19280c28223227c142930c8137357c51b88db2995010604d8041194e10cc12e40418082322a061c40d0842236c613409b8082227c7f58c8d0076040c1e2889f01d24c9408d825d1c2210348ce9339248613a42fc85fd111200543278f190136030c6418fcd1ac5030e30992da81372b6c56c8d811abe229ca0e843a808325441e2809b1b92030c2d58111025e010465d855d0ad6073496f86e500e2098424a8515168a0efc361813903e2208c8be8fb1004a48fa0f8c35f06c60aac24685010eae1d640f880da84c304441e280410136372406185ab197619fc0e686e50d2a15742b58071248600ec3b4878304c24a144f8885103621292088c3c50082372406185ab039a1b9465d856b0cfe01c404d8103113e1084250845b0036165ca568869113a1e3c0884261854e183c61c8c3b1866098461a42a7989631246218c4504c3248c82b411188420f14686821d0ba63cb2061d19d04ba026c0e683c50b62447c09794c30662511204dd481078a1ab4358801b008307342d894c9223d00fe01d83c5007e304c04d80410222030c6b1840d0142097608d93328187030c105c64f24c1030e01f8c131812030c32786531d4e458c2e48c068187302401f8c13022200ec1e2809b0082358c20680c30236392a088c8b91f5501060818bd10ed21dbc3b8804081874ccc5ae409b9826026c9c4403f886e030c9998c030c3200fc60440c38236300c6e486de8083302c03e8c0c807700ec1cf927712a200ec1cf80410fd602840e680e9266627a421981af19564a3c08880c2813b24fc1f6409b839a248449183bb1829010601d839f0236028201dc103114a010401d8bdb0236027201dc335066222340818bd1078a073408d8bd5007610348ce8435086e0d7c5f2813923d6082c5f3809b17b219bca4b409b86622f4c52d8ac71a7a026c7cf420b910e44c4655403b8b620cc41e2803b025f07344a8911f25d2532425089ff267a06c4361411b866a223407482a681371a845eb403b80760cd2035c7d90a421f4a020c103114a2f440139416807f07341e2894900d500ee09585b125d20c44781402782060f14074932526662f5c708836917a61034168919d17ca22fc1928ca709d22f642fc85fd0b7a22240b1864f0ad6157410888db26fa2f748698acc800f00ec1ca802716d6001c5b18b530c26185c5ad8b3b039a00fc5a183a507362cfc5a3878b1e523e2444d833b048650ac7c1940e807f009c5b58b530c2e2cec3098b5b007601040748103167e0e7c5a3832f013500ee5a9803b04162d6a01dc261156a32c455e8d6f156e357c0138b6b05822dbc020800716c600fc01d84bd167e04bc37f8ff909da1df41b092552592046c3ec873702c62d5c0f9821103be)) (q (ReplayFast.packedGroup 6 0x2b6c22183788d9b27b45218ad906ea182c3a48ac2895b0f1c448807900ba1aac005831d0cce16f433580692486225444984ad0dd628dc7b289ed24ae0dd2256c05d095911ae2f586ab0cd60f1c33385bd00160c74448807900d2490c02e88851106193c7d686530bee17cc5e080e7099e1b3462d87ed22ce13bc23580dd0da70a6c03946cd8dd626c47b28d7d14de3f545ed46b79ad227b22f5c3c700160e6407c86ab0cd6199c2de831d112201e4034924300ba22544498615154a316c7b286eb24ae28dc2f546ab80ba224c62e8615112601845e2466b80ba473a333c07900ba31340308ef6878f2df41e345ef8e8a1f421e3c05d17e601848094379948a39f437b86f5075603ec1bbc3790c1505fe7ac8c32816b22ac621405d80c202d412b889300a2253c3cc85b100ba17bc0bf938d0b26126437240b5816a0ddc81f8bd486ef40fc5eb861100c22eca1afc3ab04a507761b18252816b2a9465e8061016a492c7b2831700a205fe4a587990b6217bc78f859523f104566208bef177a002c1cc86eb00d23124448807924862de47b28bd7045e07fc3b68651022a538c4688e34816b002c44988850be6133c05a8c4318822fbc0308f65177a2f5c11781ff0eda04547ea40b580c222142fb900b1126225400580c9016a16f44a580e1110e3d94028817f17ee2ed45e780f9073a08bc0ee89f306ea0ddc0c98443260905fe02885bd00162254449893906be2f1407c817e86bf225449c800b063a0144448807900d2490c0bf80f917662f0c0ff86eb137505fe0bf81dd9496377c305417f80160c744488b79110e351c4f9835706e6273c2068443080a121205ac079001622544498885189e31445f880611eca24e47148bd9045e02d2070c6951c0d02b6442924b1c2601ca044d139093d01e6044817f01c2248444981dd011202b44488b791eca0d7c030807886bf2f944928bda80f3224c0ee80e111223d940058b79112a221403c8925187e317492b8bc101f20e74552805d18b60f1c05a8bf280f30384490889303ba0224056800b18922f2c07c839d0016224c070892103ba02240568c75045e221c4428aa500f231b45fe80b59ad217aa044c89300d202241af80b501c22244449808906be3d940058b79112a249461f8bdb24ae199c54289f30cd623dc346869b80c22f02346c0f9073a0dda335c66715022b74449808906be03844488b79124a317c1ea8c5d03ba498c18b8675263e4f1c490800b120237bc2218485228a057421194208ccf03844488b79124a224c044835f1eca2f6c62e81dd112a1d543b684ad954a316a00bc0170d99001e00380170959019e003801700cd1946003881e8c7b001c00b8dfa8c5f005c0038aec8147005c00380a28afb001c2be462b800e005c5064625802e001c660461f800e005c4754579800e005c2bc44d1802e001c2684619802e324a052c017000e02920edc007002e076a288c007002e1442301c007002e43922ffc017000e325208bc017022d178600b8a6c8bbb001c66f45d3802e41b22e8c007218d173600b80070bc1162e00b91288acb001c4e94549802e001c7214547802e001c971453b800e005c81444fd800e43ba05cc007002e02e227dc01724dd13e6003801723f5136e0038017227512f60038017201d1256003907488ff005c5044479800e432a23ac007002e40e221bc01721250fb600390b887b7001c00b8b4c87a7005c0039036879b005c3354013800e004a1e5c00712ad0f0600b80071b790eee003895a8757001c4aa438f800e005c6504383800e005c4c54363802e001c4c34083800e005c04142f9802e2582163c0171305017e00b805e856f005c4bf42a7802e32fa129c01712f5073e00b800712f9023600380171c81022607089211126077444285f30bee4b640468089116e0f1c1e9900a811b224c0ee88850be617dc99692d9011a0b4c6c681ce81c3224c0ee8895110e221444180e106be399ca1a82a725b24cb415b808d05aa0b4c1648403286a0f2c129906f09be057a15bc89303ba0384a1a835f054e4b6473392fd227d0a9e070817f912605fc3cd82b682ff018444981dd286a0d7c44293fd20fa01442f740e1912607740bf8891110e22145be8f650056121489c80e10bee33b40e7c06120150386070889303ba05fc5be88911eca00ac2429139110e339c82c84590036220c98f908a82ff221433a8d8281c32df40308799112607742e8806d00e222444438317129a3d94028802b090a44e467381cf0612006c2d390b110e102d60308f0a80f30f34785400b912a0a9c44a8c0509f622445bc8885110622e41b1817f18123edc492838318161ca4375800b00f2301c8808653016a148487c863114a628bc51689b315b22b446d38ac311b60f6c407848519d2397c7aa40b5802e22540bf8c0900f2301c3299101001613ec1c18c0b0dd61ca44488b79124a3edc45c8c051606220c0708485058e0a74151801b031a0be47df8073101e151c5618ea515b62b644d98d5f145e3cfc31987e7016a05a496142f9801622541c1872901c2121416382a300360a9414e817f181201e4603865311222de449288b9110e053c1c788db081a0be4202438f912a05fc6048079180e194c880889116f224941b18887110a2b1c69e8a1315aa06244cf42c7910e220c3ea87d71efe11e498c89f081c3) (ReplayFast.packedGroup 6 0x12dc02785f31cbe08fc310851f0ac601cc18a826309a21dac62185011dbe4eca268c31507360c744538ab713c20d640f9914884c7227c13144b7913e2f5c3b881ff06b2278455b88a704c73594482423f802a17e40648c05063a0e6c0e08c4102261da43ce878317ae310c05a822f03fe35a48598d15138627b453e8f5304c6330c8d08e85009a06642bf86f483830054099c4ed02aa4782092c89f191a00545b28113038206245b0823f09da4b243c785f924aa48d4263888b0e0a04cc0928b1c847f2f5c6b2823e84fb2b5461e423f988207fc3b883a5002a2c3c61f8c49271e0bf44538c19156e2af419b8a711abe35bca258c451a02310c05a8aef1faa3a5443c832106463de426890648313458c1da861b023603a484f848b167a17e40c4820d09d201ca0e0c79d038106ee1de813b037651e20e0c27d113e323400a8b65038208fa13ec89f16ca3234073872d030642a211fc04f077a09fc00d823f04fa01cc274851f0ac617ca0e0c89f16ca04f602783bd020e070409e427f809e0ef42d08073239a137c13e823b28f212da13ec27d059609fa2d0c4e90b42147a0d2cfe30eb61af40d2813c8e5b0ef47c447298c1e30f224bc79d092d1b7e921934f23ba1b7c38bd46329690e5e37581ff063a0e5c1aa8acb29c627843f3857c8e234d742d485af1d66006a37ec071062e0a749cb93988017002c64f46f7924a264237ac97507051b8692488fc8cd71c1437f866a8dbf2334921845d1af51b6e3f687910f9e161443446cd86624472365c09501221af2355c897107e4d3448d469b92de413422e934d0b1e164c5884235870626f411a46979a8a39422c3c289050e18ba28dc05f14390ce60d8920085830ce416044c789da146c28f858722fa131c91a468f8e8a1f5a047c08f02c519ae3819479266d199e1b190828ca301c43474643865e0bc230dc0e9134246dc0b141e3911a078a235c4ef08d517ae44d875e8abf332c8c0450d911214340b1454f8f1e1b2a288c0e7031512b638787d488f31c0c38280da88d7200439d43d1841207521e3cbc50c2e310a0adcd37178504d68a88340824f05d41e64085910e222c2808fb880f304d4012815d08b632a40428079024e07040ad42c398f22fe41cd8c0e824f116c654815d00f238f433a937728ba0b0c04280930b92193455c8423026a00940d9849d02b6049c2fc4079810a04d4012815d0b9201e457085f280f304d401280851e56069422d815d0122500c443888b195201e49db864f0cee498c33c8675055e108c9bb82c3247a12741e391b107a234945b243c7834a12740d78695078e1e0c77743c7872a253476d8921006e3f142e494bf1e820f1c122842f190230446358c7317f619445f1442fa4e235821e3cc7f0876190a042c45b026a05742e4853f010a48bc931829d26ed06b612288d6826b057409a945d067e116c8404135835a0cfc2e481b1035e4b4409a8084835b172419f8093115206c4968815d295d031e63f8e4f18d501e60ae80930b9201e406381ad067e11ac840840b1106498ca2e8085035e04d42a193b50abe0784a06413582ba101484085371e7a04d403941ad835a1fb465c83f1053a498a0d6c4e70e06009403c80c702ba0244a018331078e06b4a2e43c7a77e52441e341ad804a02442e49263055202148818533227101e60ae80910b9201e48e281ad24c6517404281b1085e17ec23585330a7e01cc1548185220511ae8e293ef276910be2e484e727de4b620d6c07902ba17240d684e7067e4fbc9ca9080835b172403c91c502ba06b4840888b06624efc3ca83c7a74a1ce416a8ed2835b17240d8878d078d031e2e4842f0bf205740d8945d035a1724396939509ce1fb419f94bd018d10be0ae81b11c7a51742e485f128fe0f1e04993bf29821c0c45443799e3a057c325437784c226c208ac7e30fc2094a034cc61188e4c3c34b803718a901867f78be31d86304202ec2111a19014e499845d085d00e643e8ab519620e7c28884791ee60e0a005c0610072002c5be8bee801700e45de8069189222445bc805d187e249403c8893188630f4921800b06860e640298d5f0c363d5c6158aa50229014e7b280391126310c4488b7900f201a49218c4900ba30fc4928feb15b223ec61e800b0a46121440788ff0886221c4418e69188a3c5c18e83431e422f5c57a8e03188207fc6e284190af900e6034803900a601845e5405380ba01a40294039912201745bc85eb0072249434d4039878e224403c805d1fd61aac005831d16f2199c2de90430bd619ac0349243113e11ac01c8a7501fa03ec1bb91651baa0e0c4ba8f65009a2a94005888500c22ecc5e18cd91ad2270a1bbcadb15b226cc6af8a2f20b61bdc46b88db0c620eec20d84190a9e0ada01cc3c7112201e402e8feb0d56002c18e8b790cce16f4821846b06f20e5c6ad85bd00160c74448807900d2490c5bc88870a4612141bb8a37136a26cc56c8a2d159a00e21bbc5bd112201e402e8feb16f20ddc5218ad90e86182a1bbc5bd112201e4034924300ba3fac0058b79110e357c51788db0c6610340a08ad5080a2b6c2218e7d148a0dda1bcc3c7112201e402e8feb0d56002c18e8b790cce16f4821846b068601a49218887095a148c24286cd1abe27845178a371ef23cfc46d8f5727aa18cc318854f081a094c0a08ad5080a))) (q (q (ReplayFast.packedGroup 6 0x7fc103835913ca334411e81e503821c3c62f423d80fe227c0478b61016a184c7bf8db518be2cdc991420792420c746938c091b9a07a649093390772118c70b88991aea344448c41c180fe227c0478b61016a184c6468b650202039c06e818918b607fc04f88a1124203241d2825706b227944ef8cd11962079462f81a518ba06fc0e08c0911ce4ce423183f683cb01fc44f808f16c2512c4739322837f0dbc0ff825718ba495c3758d150c0a0dd20c4c7050525027e44f8b65191a039c064807f011e2d8405a8613013e302418e818903760a4c62d41bb874a07fc51f828483130e9412b86e911121c143858c5b24e207fc82f409f913e023c5b0807f074a095c05a861316ca323404f818918ba1dbc4538ab714e207040dd88890e0a06fa0e0c885192206fe2f991e518b506ee44f808f16c201fc1d280b50c262d9412b8c8d013e062462e876f114e2adc07380c9037600dc62685bd037e349c60e8a5d19de104c62f840d11de4c8a0dfc0b50c26227c646809f037600dc62687fd011e2d8403f83a516ca095c0c48c5d0ede229c55b89e11abe032423689eb281e4c8c7a2840d06ba236446d81ff0fb23ac478741bb913e023c5b0807f074a02d43098b6504ae062462e876f114e2ad469e8abd15023234073903500560b8460e81bb0886503c1128e5918be3dfc7e0936b1d62203c3008daf18b506ee1708da511fa317c4078fc083131c2c44d8249281e49a48cf94551965040644f808f16c201fc1d28257016a184c5b28c8d0bfa040426784ed09d2316c3b881ff031221d443e86eb0dda317462f8783034a044455b8ab514e2278469e8cb10e4e408c3ec840d0f3e06ec04f81088377227c03f8257016a184c62e8c5f034a1e0c411808f16c20e9460481bb206a00ac7849115183a152419f90af054a110c12687cf20b248c43b041bb8f06225c6a1919e834b1e0c411892105764ce479d8037112e467c9a0947523be21620c4c07f113e023c5b080b50c2632342fe84ed18b607fc3b884e9099e0e9412b8b650e46334455e828503120c6c18e8d27181224841dc8d652272115c99c8da91ace00dc44c91c31eea52ac7a28b1c831301fc44f808f16c20e9405a8613191a17f42768c5b099e07fc3b8872319a22af41428a6f1aca4c8c99c8fc3006e04ee4d885bd1899040644485f680ff01fc05a8613113e32345ed810116ca013c09d85fd01ce01cc0df818918ba1e2c2d6851e8313013c0c4879d2399062639e802505b61e743104183901e36ba09dc07f016a184c44f8c8d17b62d942748073024b039c0e384c88237095490788290fa101fe05a861317b6046c991889f191a04045b2808f16c2322403f812504f601b444f83150276248499c83cf2292386c1689253093d04ee9fa8c5b18ba1dac62f8fc3009e2c5c2ff8a7d156e229c1ca839b23a60694604822504fe027c8cb845f123e0f52092c79d17b501fe3ce812500e2227c5b2804f027648c4310807f0a3904ee44f8c8d030604ec0b14183913e323408091a3113e2d94646813b01ba227c64681010bed04ee0368f7f1dc104960388101113e2d940278c8d0b925254092813b1fc63c5209dc89f191a2d940808071292a04942e493e70a7e0c542c180dd040e4522092c5c9024a4f9c2a18ab9098a1882092c04f239a3f8c80a86448237419c080c89f16ca0f3c44f8b65009e3234080811b00e613a42b1916c8237227c5b2804f0f3a08f405a8613113e2d943ce934318b6013c08d82d3058a07cc0fd81df044a32340478b6118ba1bac3b58d652646194409284cf09be17c439181bb027629bc604935f05c603cc8ff412598ba316c0278621239a13cc16d8dad14fa29c46898cb90acd046e3ce83150501040607381831f11023e05a8613113e2d94047810317b5023e44f8c8d16ca03a408d80b50c26095c08083b505e2122c0c4861b167a10340f985c918b631343b887fd024a17f43279143011e0794991856718be4c2446f4125913e32345b2810102360bc4274919c8203227c0138b64816b227c5b28c8d024a02d40138b60816b098c602801506860c741cd81c1188207a45eb84b70ee207fc06480b51892421411f90a920be3c0434586e9219a1fec86d8c1927f600aa05ac113180a098c61f831d073607040f48bd7188212dc05a8111156a34f455b8a2f14e21dc40ff8b29081a032400a82fd166e306462287071046262411f90a920be33a462584df0c9e498c43d833f04f902d66208c43016a08bc08041e9847e0d4c06481e886a71e742678c050736070462082630226134462180b50ed6229c55b8a710e4607cc0f490a906a6193c080822508e60c547809263189230f445e8d6282030e6c3b588a7156a32c455e8a81063a1d3c69d837123423dcc2bf8199020226741c144d18f1609ee027823d8a0608820f4cc0509a2310c3ce804f09be13a400a856900e60c542d085f701ba07a411e870b04f516862748c050736098c2b4807309a2310c3ce84df0b42201c37a45038a064f5a37ac2210b4e44922d0c64f062a0c746248651006e44b4364840d082607ec8a48c19047a5292268c1c10f3a13a4620876b04c61344039856981ce42a40c184c9879e3e2211fcc05063a0e6c0e08c41002a17e406484b7047e1e740278621239a13242b4917c847f301418e839b0382310400a85f90192) (ReplayFast.packedGroup 6 0x118c034883b00c61174612826108860eb44658881136a26cc5008a2d159a0fa431888df050601aa1d6cc4718c2104c5fd86151792097464641d180c600dc62a845d184a232c231826118224d342b7846708ca110c4908c61164e311c03485bd08de32346b28c7f1fca13245298a930782195404686310c66104c20a88d108e21ed42948525028e28dc5fd853b04a627dc1b189ed03a23dcc40a8615072a0eb463982570d56225c7578766899300dc62a85bd08ba3094465846304c226ca238c8cb082e10544da82f9145a1494318446f8f421ba423840639242018c374846f18f211c680286f318e61aac44b87790bbd11be031847b269a248434d883b18e61bac63587ed08e1018e23d840d006e315422e8c251196118c9a6892108de31e441d8c470b7a018c63f8fe508e21f6446f8377158d11c62d3886e80c7351421c80630a6248ea237c03718aa311c2de846300d211ec22e8261184a4d34490883108de351440285a288df103462a88cb08862c9c63f8fe507e726cc1e042bb88e211bc00d88310fde0fcc67c858f05761f4a1f9c7ef11061f4415dc3f311d1003e61b85b714b9000600780010575131646692431f5e24ec41286de898707341d9842108ae254425044b7842e130c92c44b388f24b3a245c93b0622212ca5a4473910e1ec21ffc31724790fde2d88f9513fe53bc3728317038a539a10ac78f09da16c41ea851f042a01421eac78f09da16c492593f521ed09fe13f94c500350ed629286570c610e461d785af0b52117ca5c43538b62447c19dd28d1dfd03b618c80ec8667127442f84a085e325443c8831928d64562171cbdf1cd22f82170c6630fc24702162c70b0e12036c22942bb8a36136214dce69178d0a4e34c8d3d142623fc8b291bb0c660654315427d82824ae213dc23f0d9d098e462832d07c60f2c48086a5071d09561dd89cc82b30564202423f8ae6199a11ec4fd0e45081e18e86b7198507a627683fe83cb372c09941c1a43e2c720dfc1df049d06a604884712805069619991848313272c1c7413b82f652aa067c0cf01aa0d7a088c91b122e20c4929410188ce243a06ec82510b6244448b40b5878a52ea04fd0091fda30a2047c3b70676090c9594057913e023c5b0807f074a02d43098b1716ca3224646809f0952137c2e581010266316c0ff80dd0bf20324088892100ae29e46a3835d081a38ea02bc07f113e023c5b080b50c2632345b281010266316c0ff8771013e12a458b8c8900ae21f4551813a80af322405a8613162e227c0478b6100fe027c2548c8d16ca04040998c5b0b96137c06e85f90192044449084d5189a1ff42de85f303fe0e941ac89df136207043758c5f00ae317209dc87d06420c8c3918013291104460ff8771074a04440dd8ab710fa0c841918a711cda1c8c1d58553142e135a06ec13b00fe227c0478b61016a184c6468b65020204cc62d81ff0ee2027c1d28b17022632249918fc301ba06240888ab7157a29c46af89e11ade35c46968155083612cc46d4155858e0a9c0aa41898e1a172c26f9339006e20943e785351d9503767e18c5b162e044c44f8c5f048a1bb406e413b913e323404f85cb09be397a080c89f191a027c2e584df1cbe1f6403f889f011e2d8405a8613162e2d940898c891b963dfc6da8c5b18be4c8c3768fc301bb39b409d831d1a4e07a4604409f80fe227c0478b61016a184c58b8b6502263224646809f01ba069499181891f8604046e58f7f18b604ec62f41019f8606942b591430fb2193c1d2806d01ce19e40be8c4d0b7a040460e841311be2b344f189b306aa2d2437481f318b613b43c787368203095c19f81a918b620345028100835313b43c785f911121cdc57a84088313227c646809f01ba069499191430fb2193c0478b6100fe0e9405a861316ca21e418d831d1a4e30240f481891ac213b43c78dcb0ede49540be8e5f18ba058c124839128aa10120d2c68b1b69037604f864f113e023c5b080b50c262d9464680dd10f20c746938c09026635940c4c07f113e023c5b080b50c26316c0ff8771074a2c5c5b28113264607a46b18d610222106c20c87e5157a0b1c1538d6f02ab276c4b99044826713b4758888902a9037603f889f011e2d8405a8613162e2d940898c89191a03740998c5f1aca4c8c7e1813b18b613b47068eb082771bb459b8a6f14f226c46a385c1031104ce44f8c8d1aca027c03f889f011e2d8405a861316ca322464693230276058c080813318b5040605581631f860e9458b81130ee207fc0c489e5020233443748723099e4eca0c4c1ff0ee20e941ac835502e2106406b8995133613f44ec897705f201343f282dd1b3e1c8209dcfc3074a1c3c7588c5b03fe04041aa8b49081a30745028f35222e05f432081a88203095c44f89df13c22adc14281a52672317401b86eb0275037604f889f011e2d8403f83a504ae02d43098b65191a032407380dd0312316c3b881ff03760d6449089e513be334465881010382317c0d281bf1812079499c846311320fda0f2c6891e0219dc14d9396838301fc3b8889f011e2d8405a8613191a512c37693230cee31342de87fd1361040603f889f011e2d8405a861318b607fc3b88c8d0dd21c3c39085671aca4c8a04fc89f011e2d8403f83a5016a184c5b28c8d0202032407380dd013e2484450818918b6)) (q (ReplayFast.packedGroup 6 0x235c43e85e7024d03061128f3510d2375c3c18c51045e301c19b92b900ce1f3c441870d01820e4a239c00b18aa01d462b8923008616c4262857312a200cc0fa8bf1162607340e581c5177e3dfc00d8ee710de0f7ca56856f054e1264039824f071e14c4a428fbf180e220c445838a88df254418894290b064d72233c951123a46b4a5a4211827a01d462b8951006607d45f8800b18aa0ec462c94b5187a0c4430b821109450dfe0058c550ee2010c5ec413d8b6204f48a1895105e7002c62a8c3d0c2e1b9c108c1cd177d04f6206807518ae13142b989510066002c62a886910de1da42498311296a31644918d63013f193c3734075806601d44a8813d0422027c36b88610945084609e895106760844478413d92a2351434285af100a258c437407592a201d46a286850b5e2014371849310dd01d64a88075013e36d44308f5c813f16bc4a892190d2e219c501407592a20cec47892d71b69019e151829d00ea006c298914f06fd00ce0fa813d0b6225440058c55006631641798c571246490c04f844303ea2fc4362935d10e21f643b48d611a2e193c55b8ab51abe34f4658890919fe23fc22b8695180e1b8c18e819b1c9a3dcc0e68ef300cd0bce04f89490b624d7419d8211a8d236d2094c45924d900ce04f844308c61174233846513fe306c00d8129127e16a4a2c8871067600cc8464129980e002c62a81f517e2315c09489ed1c9a16a49748e28813f16c4243847b05e6122422181f517e2002c62a831917b2084434a89ff18b211bc22b8c1b013e11cc627848118ae248c002938289030cec51a4473801631540fa8bf108e6315c19d86e688df084417989ff03621b0c61e8c590d2a0c645ec844303ea2fc40058c55267a11bc62784730a8a315a239c4c5124635e41d8446f98b2002c62a854518ae490c49188ff1a7e1322108c48709121b920fac9510016315424d81f5124631641088833106227fc00d81c50dca16bc42a919d1da908464a8800b18aa126c0fa892318b208442338465043e27fc2cd800b18aa126c0fa892318b211944ff8467043e25442398fff119a4d7424086dd090630b434191431df20d92108c9510016315424d81f512463164a5a8c3d0c360f140e680c283eb254424d84c50ae6002c62a81f518b23ffc603821117b211bc628876f045e229c55b8abd156a357c5408cb1096e17e44ff8c3d10660c44320812b0c37185c5df45f9923a216c407933f18a512de221845d1fd2306a237c95103ea31644158d95043e11bc18889ff0b3652d2237c1f518b2365410f882b12a21e0c438421f92a216a42d7801b233a3ef42328311281108464a881f50aae31620fac951093613142b9800b18aa186c6038391043e345c55b8ab51abe34f4108831903ea4d7443886410f0a19440da8c510886072c6d28f7f18a5084624d861b0422301a10fc391075e25440058c550ed2087c5ec876f0ee2314462786ff11363c646f2846f08c252e210fc00b18aa0c642fc821f18a2002425b4657989e1dac6284655801631543b7877118a20f84627465186320f0c24f41f5878607d2320c40d233a23642d787d926b918863f282a68c37002c62a836f004e186c5df45f98ed23c7a2c1c1cb1efd156e07792b8870f225c49f83868937372462b42cb881a358a108c583042213520d0c3af065e117c24e90e3034202449ba8389113606fa108c3af065e3f645ec85f9213e456c1b2805104224d1c2af80730116469c16584df07224d7407f849b2971084633f83af065e3f642b9800b18aa18140ef81e104220a5c6278c590ee2248c68b8ab7232a314c160867f00e2221405685f30ab612b22fcc5f9177e002c62a861b8c2e30f22fcc4332496467407487f68ae704f426a8573185a0e540058c550b462efc1d083a9180e2f6423ec32f19aa19fc1c885a312a22cb436e81c50bf211f4302823b02160e22302c1631ad60afa2fcc32f19aa0c6424f836508be08242c481631c25168e0e68559233a09720fac80f03e909fe37589810c4904f60058c5517e20e941cd83a717b22efc2c18c07024b049409e879d04fd1686390835111b1161622187188b0730b42b9c00b0e5231522b8c3191fbd12ce3cb8217096644ac6ac44c9801631545ec8617177e15c41ca83a517e2186c26445718016315430788a7185a1dbc1f08c508acf159c61e456993fe015a2b3c00b18aa185c3078bbf026630b22b1c0fb086d150e3cb93dc8a3704ec20144d58016015c62a44c98c1e30b2262c4c51af512de3b58c4e8903002c62a861d004e2efa238c72918590cf619e90e688df47d489943e18efa1bfc91a846f110a37fc27694d10efa389c2b88e9d244e203c57a86ff1b761ffc6e583e1233e17f444687d90c9e492c8a1817d0d763cbc99c840918523a8c613446f910a37fc27694d10efa389c2b88e9d244e1bfc6dd84ed1b96212407390f6882b0f0c25b42bf82c60afa138c319104609c466a80850565068e18c849f1a9a45640d191f487e70cd471641d1819217f2052c6330c6202bc29485250149044644c929d1c2d01ae46383f280c7372c1ef40559242074463c869b18e64d3441d806308ba118c1308c11184a1194221805518fe01ac37486eb18d61b6c3f68be30fa21f3c14190bb0b1e16149548111090249cc5fd406b806e31fc7f28c55269a074463c8c470b7a) (ReplayFast.packedGroup 6 0x9cc12786ff236a1ce426080c484e702f419b846d11320e4c0ef8f4520420bdc7bd828d071a09cc1de873b09da0a7a0efc33708da226405e839303be079c17b83f928050a7e005890c83bf0cdc236840b02f602f46e5813b1132155419b846d0726077c14f82ff0d9639920efc899066e11b42058393006e1c140ef802f03562c8439a429f9132093c41588650ef239942c98f2b24cd04ee00588990aaa0cdc236838d077a2d9205ec46d066e00dc05e813b080502f605e846d066e226401b815904b30bec73294df0d950566a0182a900da52aa05ec46d066e00dc096829f017904b6978802e817b22642aa833708da00dc24d91c3017a3994535800b16ca323409683e1109a131a05ec337006e11b424d91c3035e006c085812d0f1e3f8a017c40308e2102a00fc01f269e00dc7e2401f803e490c412802e80f3133c7c54077867e0562017c00b003e490c03b82ed00f200bc38687d1054627fc15c402f801600bc176801f006622f463f807724860cfc45a8568805f002c00f8033117a31fc03b802f00f2019c38680bd11120bb492182590fa6163c25b937880cf1f4403387ce85db007c92182f105da2472178c01f00ee117492142ed801600cc45e8c7f248624ec99142b9806622f481d4259854615a203cc7ed003e00cc45e802f119601dc9218079124204fc8d28897110e22144418f7f08ba109442d805928c6101476c91a70036054c0bc8fb506d6133c15c413f9132238203cc00b003e00cc45e8c7f00ee490c03c889929be015a03cc00b003e00cc45e8c7f00ee490c03c813f264501e6005801f006622f46098c6d18fe49043d0887918ea096403c8257073e08bc52b8efb1a762ad42bf82ed104232c455083750332020a03cc01f00ee490c221807884b3002c00f8033117a31fc63a8c131efe01dc9218879278a01645f2407980f2002c01988bd00fe31fa03cc93b0e2e155202cc93d08ba109418c846727a23382017c01f00ee490c22e8dbe803f00dc7fe801f005e0cfc0af82a50e1e01643eb8f170a7a04a202cc0371ffa007c0ae89f0805f00dc7fe801f02ba055c29f85cf005e19144f8870d00b23372017c0371ffa007c0ab863f1efe0fc200fc0371ffa00bc29f85cf0a62192c45c91bf04b2352c29f801e805f002c01b8ffd067e00bc2048a05053a3c74a238cec805f01e401b8ffd05e222e40058037227200bc29b93391a0e19bc1bc42f180f200dc7fe8423227214dc683837b06f101e601b8ffd067e0bc429e87c90f961efc2059357003601e4005803726aa22e409142f1806e3ff4178864d0c923c7415284ad22862812178c00b006e3ff419f82f1101e1a5495683790c9e4d4c99c8361080a103402b91e885e30a74840840906020b543ea888905e21932298c0371ffa14fc2e78d4b0c960dec00fc01f00b10dee0058c7f26a6498c9bd401f8b2e1c3414e837b05aa101c8818301003d149600593548a2720cc00d414980162c9c6128c79029205141af44e3806e00ca26ac7b50b0e1eca162c88b05890f9e56d863d15850a360f083e68313062414644cb83f20d7a264c56b1c2513163e78c9b0a6a385225bc54121f215742fd449b83ce04ec7a2433d8e1e0cf2249c3371a01122e06b835a890b1214612435f8a5214941af448982364d7c4458402862b0c5416b4487854e45da240c7ed0a2511ee38791aa885b2c1c395842c83831c1437f888308f251e41d981c0886324646828cda8577209449787ef199e0aec48c8f4f0862220c6828fbe884f0c8c1dd4053928e109c22e805319f6246474784e310963d4210ec42106620dac1b383c3043911ce05c8ca488e305ec010446fa22a15220d4c1ab035100ce01984d488d342ec85042bf82c6468c15f42f3866e11a409dc13b081508462d8878f10e107d61dc8337253500ce019895103ea21241bf8c570422193c179437f9092212c4a888051b6a3514343943886c30c04178c1b10b2e006a108c03303ea212c4a8800b18aa08444918c59106620c44ff801b0996450c76a4211898a15cc01981f51092212c3ec8951001631546b082110dce2d143729143274d08460fa8033001631540e581c51b9647d432b41f5801631546908bd903ea1dc42b38c4e83eb0d84327821118ae34842d88951001631540fa8bf106fe2adc6af8005183611bc17883f72496316418b842312463b14439878f0dfa0912237c21118ae13140058c5503ea2fc46908bd9074a16c4019880f2902529c34a8c591246347a1bfc21118ae002c62a81f517e234845ec83a50b62254468b8c5907ee529c616861d177d0d862d88951197600cc17883f7223e381c0e2836085e32efc00582f118a908460058c550b6225441088cbb177e3594178c61d185908460058c550d0211c20f6c1b108ed04f618c81ec81830c7488a403381822544019809f8b621e3c43440758ede4b84379892313023aec6d28e69033a18aa019c033027a03041788bd90016315403a865508e101d60058c5500ea315c0198951027a03046e581cb0946122c62c892310c21f642628573013e3582060cc4f06fe04f403a8c57098a15cc4a88033001631540fa8bf10d8a2c4c2d8804317b207fc1088ab7157a2ad45388d5f13c200146b78d3d1962512c60d8c531e6a119c62c892305be34b46b8846f08e6128c182825f01821f6481287212136))))) (q (q (q (q (ReplayFast.packedGroup 6 0x85617d82ac83cb085470081e4842b08541ea88030a9d0bc651788c712162974194835f01b90bae17582f08cef4e1438c806085d7079c49f8bef0c2e183c5da82eb17d905360a689fe8ceb0d0c1d3852f000a2f2a339c31f1cb5137626e85ad0a290b1637f82c48ce3226c3858249293d029646380a483b721f40ed44c58e1a13121cbc8b9072d09d63b6827480070c8400140dd90fe03720d1c785034501f63be807c80cf11ec03343b5918e0ed2229c88b08a5070638181c08c47188c361464b8c461a42010c6230041008e31180228a83188c2a040338c9600ca322c6450065191e323803282bf057c01945398a7200ca337c675006519b633c80328ccf19f4019415182a200ca0abc157006505760ae80328a6714cc01946578cf600ca32ac6b10065193635680328c9319cc01946418ce200ca31fc66f006518f633680328a7b14f4019453f8a7e00ca29bc5370065186678e80328b93172401945ff919a007c7bc402d919a007c46d4007805a001a052c02d0149172e45d85fe89ab231c26a44c58b96131213ac01104e917b649185ec8007000c30c40dd90f203721f3c8bb07cd03061cd80c083470f0c0d14637819a202a051d11b0145186e45e87c08b9b1bdc2e642718f3a09c22b1c0fd0ac50446231811088fb0f0c23e43c992a2269a03ec3c900f904263c181088c0747b40f345f9a96608722f3caad03dd0c2e3c8830a876b16dc1da40cf805a033a263c3e1098d125e1d984968b9f252490d42218f160882018c0310c05114e37f845283830cd40e040538a8a014a0fac45f03e9140e3c18502811f1e2c04745ab927a385a177c33105dd166e41694ac8b0f450c9e94455929211522c1c89b240d15fe4168e1e8ae7231c8274569878633da135c77d04d50c26038830889671c1c41c43c9879212ca0adc15b02f5159e1e381a681430284125430d8ff20c3221ec92f0879007601b801c8aaf1bfc35c4535a6460872298cfe102f514be90884848a37265c242450b8a5e069a260d33102f512dea3681ea895f4e748df443b88760872256cfcd237d126e789817a89233f7415d4467a3ea119a238c037005d11b63078bec88cf1e14121889b259636ac0b6c88b02d910e609984ed1bfe3a4a218c8c511fd01ee7cf807b15b1002e00589ac80ab002c02a43f98016321a007c00b001d0b0e00582c280c3002c0304069801601a2063c00b018d0dde005837684c3002c13040178016005a097c00b025d0b3600582cc87e3002c802401d801600721ebc00b0d5d0ef600594b0875b002c72b439f80164d321c6c00b283d0dee005933886f3002c97f436180163cba17bc00b27b50bce0059320810f002c043412180160482178c00b16c10bb60058b648577002c5f142b980163182155c00b164d09660058c7884a3002c1eb424b8016304210ec00b18fd07be0058c4683d7002c61b41e780162fea0efc00b179106a6005889c834f002c639417b801631aa0bcc00b191903763188637032e4832062cbfd0ca62fca05ec00b02062d9202cc5bd23e100de00580c50352007c05e8825006e00cc0bd8c7f18d628440d38c11188e31cc2de86eb01ba1f647bf81df02f201645fd8be303c31db477241df80163f946128377158e237c20683ac81bb002c06281a902f631ac0d38c730dd600dc0198c470b7a02f44128a11127a007c0f0826103be26d41ef8a2d025a14842d38f4901ba1f4c9dc801a83c3002c06281a902f631ac0d38c730dd600dc0198c470b7a02f403488251422304463f8fe5003e46940bc888317f61f3c18e8521136a28b431841df801603140d4817b18d6069c63986eb006e00cc62385bd104a284449e801f017a09844da8a2d025a148406e86cb250906a641282bb125e1fbc8138ccf08723514218855d247505e641291a5110633a422e8dbf018a355c10e806702f23dfa0d3c93d017a209444b850b1e764a0435e417b817a015a09fc79d29a902f649d88250f6202f448992531a5204fc6a983f6827f002c49d80bd104a1ec44898906817b24ec41287b1110602f442d94b50db20c4406184a3027e1f3c7df9143086a002c0ac926107ad056649d8556827f24ec41294b510b61acc1c380bd006e53a43f887c70a824aec012855704a10316062893b104a1fb404f40c580162d9400580c5191904b600580370066311c2de8069003e31fc7f28630818b1fb409940bd92760aaa017c0bd08da0cdc44c8037005e0244062839325de0bdc12584030816398c0bd8022818b22640178037012a11b412c82f2805f00bc062813f14d606bc4ff8e8e818b0cdc01b846d005e031424d91c3025a1244202412d866e00dc236802f018a126c8e18899025a07bc44781e1034e4c444188e650772442a09dcedb14ae2adc54887b517c231a47368bf8818b500c0ac851a805f04ec44c833708da0e4c017888f03d62624127402f8016226419b846d071a0e541c98225017a00dc01980c5049e3b6c0f38f45005e102c20681ab0aaa3994535880f124206a463c8c6b18e62f8c063876d14fe2b320d4cedb14ae49c455b8abd1abe2a043a68c75095e3172062c899066e11b41c680371576500c06281df0552100c0bd80230352124453542738b5614620efc46d15760cdc01b806d004606a44158e64817b11b419b8899017a0e4c0ef8f45204236a417b8f7b051a) (ReplayFast.packedGroup 6 0x6c1f581c504a21282079c4e30622127c128824108f101763ec83f9028a052c06780a9043a099412581e7063a138c8df847304b21f8c460830f03d60aac0a78255081a234420d8e6f1d02045456d8e7d1cea42b41b980f300ba077c74380f503a60eaa02ec95109c646fc1258259039a03b415d805d0d222e740ae8655031509960f38951049601841cc87910632077c7cb81290e31095618e8951015208743f087e309c646fc46087d9029e46f41ab81df039a08ac33e831d2822480a115c6f90a1d053e27191bf11820f6415589e513be2a5469e8cb112020dc41b9869501e6053c4d886f3034e1de45ce815d038a062e22d81b2829f16cc43d85bb0b72191429087bd20e2076412a414b819e05141fc87d9077a190466340cf828a033c10e854507f1051ea14801a819f0c3c0f585b7028a0f6412583f904b20aac3ec82450fc619640a391bf03160aec4a883ff022a268c28480cf039607145ce81a7045e0bc453e8d8709e616c44398515062e49fa067c25904960c3c0a283d903d616dc12287e30cb2051c8df818b05760ffc15581151346142446383f90fb2155c5ce818d019e28bc0f786a10c6618c40a587a915e5033e4e180ce81b7113c1b140cf87f20964125830f028a0f640f585b7048a1f8c32c8147237e062c15d83ff055604544d185090fb2155c5ce818d0e7a1784524897512a21f6c46385b101b61dcc4398305029e077c026807d290209940f3869504560c7431780cf0c61053e4a885b110e60c5c5ce811300a209ac19f840b08b644e4039814f0809155e12c824b07b216dc32c91bf057614244a88561227250a48c9809e8a130aac3bc8691034e0bc453e43ff828e0fe40c582450fb205941ff850900e6155c3c785618b5e254443988690622123400d85970b2a158428a45578b5e25440e281cd00a21e3c275809f10e609cc1888595003514264a8831709cb16c475643ff82ca0fe44a88245028a1f643bc8b9d038a13941ff807289cb0fe412287d9028a102e3bc8b9d08b60714048895121422dd414684e50ac20cfc0d5840a88e70fe44a8824504b20aac3ec880f00161de45ce886b10d2063418b85af017201cc0b281148317062c0f743eb8f22254418c81c51b7248f20c5c245028e46fc18781eb04b2231c0a2824b07f21a840c583eb034e1bcc2398d0303cd11ce35085b7063a1844901858503bd0fae8df86a103d619642db88c704961f642ab81e7063a18440ef80cf0c621ea42c29202819f07ac32c87e10fc616dc46387d914a628ec85689b30df6033c284418b828e46fc18781eb0cb209142db8259118e092c3ec800b0f461e942ab863103ce4f3c5294169901e027a0a3c3f9061e1f640a341518c22077a0a2c30f07f21f640a281478b623e544ff86c2828b09640a3821d0fc21f8c130848513560c3c0f5824b055646fc22481510cb20fac56d814511a2105c6528f9f0b02045440c86a506c505468df8147043a0ef4130848513560c3c12583f904b21f6435d86df0ef22e7436d86f90df61e8c3d586ff0fb21de45ce8655038a063422487e10fc625440f582ab02d211cc65289fd119e28ec28480c9019e079ca0987330ac24674039864902a2062a284c1eb0a1217a20b4c1eb05561f6456d8ad9147627ec1f783e902d223543998115099e0eac05785e88db7063422482ab110226cc5008adb08e61e9c36d447388920fbc1f4816911a211cc08a46df8d76121412591bf0892096413089ab061e0fe40d3800b0de61b6e90186950d8725443f5829e8d770c3c33e81ea8d731a4415d46b78732077a0a3c3f912a2098424289ab061e07ac12582590fb21ae40bd83f10d161f6435b85b7028d1ade22491bf15f2333a0a3c9b315b6220450087df0fba233436282ab0fb21adc1f783e902d2051c2068253054e2b944968ccf08e646fa35bc88113e6233436287d90d6e46fc6e481e703de36440ef85b1294d1ade3d389b324062b6c35286a30d6d1ae605483f88d6f1e9c1448ca506c62b8c496450f8df6033a1f5c5b7215a26cc37d87ab0f5214ec287414593fa2b6c1f583e9028e05143d3828904a6240435183628d6318440f74509899e2dd226ec4430946127c0e68250861f0fe43ec830f219e0ef2187c1e507f1044678c941325a9011644c893d11161c0c38281111206093c022839284831dfc37f882f04820c3c3b0886d0a121cca23cc79110e6535c435830105f6101c2018157111638dc18540db84960aec1ca839d00c2077c210833122a60d9c23c8f1880bb0aec0d3824b045e002c12c88c11b4a3a0456d8395073a018473a81df08420cc475d8d8700ba454c1b3876909e6137406d46af845e4d6a172c7051de1062617281888ccf1c0c2738732885b1e4410b8de7085a1cea32bc6670cad1ab60af840a8d570c74242802f04950fe60bc82ed07f205ec3ec81328d231da43bc86908d370ebc7ec92970abd1a5e22b840300ca338c24f8f452939195e32b80728d233aec0d3468b91d2239c32b8d448cf31bb414581f9046226321fcc3f90cf11a261d181de87f317541fc467d8b6a07ba33dc60d03dd19e638983bd1aca07aa2a7c26124090ff63228b4100650f5619b82b904b207bc88281a707fa1c2c384815f28061b2c32343b38b7a07ba0eec147028a0772162c50510c90ab63858709065e0ecca3c922b0589)) (q (ReplayFast.packedGroup 6 0x17437982ab0ade165428b84cf0a0e3e8c7f884a9004629bc69e8a7b195e4bd475d8fb328e2092c1318ab309090cce4a288c110221bcc1998d4501da0aec93085b11dfe0d4418b88070ed221ca1a8cd6503d6073432085cf0b6e0ee41e2824b1d06079a199c1cd23dd0bfe29e864485a3009419f8457113609241c583930772042a161c0251f82341c037854085131c043879198850f18fc0c5919d062e1fcc12d84a685031eec3da88170a5509e63ce827884cb222c387870d21b908e64468c9702c5043e29b87d4816f19648ec407f82ae11e47e0815e80c30e540308371051202dc03f82ab03ce0c7418c81ef04ca138c2578281057201a417f8179087211cc02782210f3a07ec0879149066613048c88351034e08e44a382d1003e087403d848509120b0c02e8287220911ce490868b05e50bfe03f828100d2099427184af06e2079c18e80b70512018443d86e904420bfc0fd8333034e483c49090430fa20962140c0b71a420182132c06100fe02dc1448265043a251c199426580c20c6403f80b7051211ec242826504421e7417f81fb021e069c436920f04721bcc2d6825922721222132c07f00c20a2405b82650442069a132c07f08f612140308289016e0a0413283e7887205e2140c73d00fe079c1b8831d03de16f445e89b315b62b3423d8061051202dc23984af119a0c6415583950982013c3ce8d21021e0a048c882b906f60b640f982af07ce17fc37b91bb08ed11ee03f81ef00c20a2405b837103ce22f423984af0d42001456c84490a46240422582b888e70c6449e81010f3a11ca23cc53f0e1a1f3a119c44f103a08cc3704477858e0adc15389d1071e0a447b88adb15b226cc24a840b8462263a1e4c005242d0a1e1438ad8874b222c386815f08110d4690790fa81fb0d4429b923f006619140d580fc873f14f4094439ba15e1c1c23d87cf0a7a14fc29b812900360e6689c807686a31c1c41b840a8443088404983a4861f1f3c674853700e501fe187806104ae01fa199c2ff1a5502de0308289072a02dc199405980b207ba199c3190543013c3ce919105a60a02144c371270a1adc0f340fd80360a8425940fb81fa03ec00b4287a3e629c46af8a371ae2236437b85ff0b7e017c1a88a1d09ae1c92102ca23096a182a0cbca711abe168205bc7ed032e01841b880b707360bac5ff9385079208849114197816e4e140308197087212da0cbc7ed032e02dc1b8839b05d62ffc1ca9385088611245f581c79b96071c2128332832f01841b880b707360bac9e69385072a0bac5ff87d906321ffc5fe892319fe514456c86611abe2fcc46c840d1fbd02de3ff821d073e12bc1ca80610e260f240f38371063a0e646e588010fda007c18c81df038e142416180b705e62484076914324c102de0b281df05561f6412b847702521214002841322aa429486a8ad928ca2b340cb828705160a24737858113c60d8c1c787af132a26dc4d9820507da02dc2454477838e0c643ec849d0e3210340349464873f1ffc1e4839f00c20e5418c8801127a0c0a1e4c7d906e201841ca83190f221ffc6e588010fda11e423b849903ce0ae41cc83c903bd1266030831906e20e549c2839b07922fca23bc4af0586007c030831906e21b141798499270a0e6c5fe81c7095e02540498371072a2fbc26e8ad91abe3b1446c91d70c9e103425b8511093a11dc949815689bb369c6fe844317d644e424e44998d8a0bcc00f839503ce087418e839903be071c24c84dd0a13110c224849d2272121226ec6c500d207bc47f946515b210342098d5f0c1a121476281eb02ae193c28844998d32418c6ed81ee88f324f470d4473927a0c648ac8f970a25102e29e87ce87ff062c30c83f98a7a0ef6326864486e30dc41de42ff83f61e7418c82ff021e20b411043bd80ae092a1d2c79d063202542d38627021d0dc6125830fa70a018433b948100920ce40fd42f582ae00ca178c343074a1242135c1cd053d09561d1913703cd000600085e884a33b242e8406d80e201b432541bf837e1ce2120c93b1239062e31f864900e5051628e859522bd017602e830f03d504f60e291f480bb175402e86c307f101761fc895100ba1f6409e83bd028a25444788eff0daa1b4419d83170b2e117c25141459a8a1a14473413d8f1e01743ec83f912a2052c09e81451c0a006a0a5c5a90b2e21a20a2c9510d6a123404f413d92a21bfc5ce889b0bbe07140d78d5115765104247873481e7254409e40cf86220bec437405d87f21f640a280cf02960174210878f031618fc32494b701e5062e3c7895103a616c404f887305ea006c326814f0b22126432287470c3101761fc8145019e052c054821d12a2138c8df8473049609643ec81e7063a099402e863f0c9244e4039831701e61da43bc8791034e0aec11784dd19c903ce4a88f9710e604a4501405d8496079c06784e3237e0fe40a2814b04b2230418781eb0fb2017422180f30316077c8de89e51502074c1208b9d034e1bcc33e8d6c84831e4435c41d392a21954909418b92a207340a7818b0036195407a86e30b5e44e20c5c1cd12a20c445968f36829f16a432686e281e7033c27191bf04960174228844f0886079c1fc8145029602a410e895104b20aac3ec840d083604541b1856f01e60734a14801b01eb057432a8405111a191a079c95101e6) (ReplayFast.packedGroup 6 0x1451786a11eee250c129862509b60eac25891fc80932fb4024850882e7007c20d8d6302e633ba0fdc03505d6522c18f802f183d04fe09f81db806a00dc2d884e3053e5094a53806d1c5506f60ab81559efe01fa09fd22522820a7c02480ab01c604fc3b5942c80930bc4a40804903f60ce438c413fa5ca16c468b8ab714e237ac11e860f17ae25440e68043168a04fa071c0350a49035e4a88d210632010c3ec8f7f101e27c40de85ec815702ec05581eb03ce05ec14f81ef0b6a1e0c2d880e300c2092c12d87071046035c0f581ef0b6a46fc01a82bb03fe208c383824b063a16c43c181eb043a0aac4a89261290207cc78f826f10d2193c34a83110c961f648a1817d02aa076c2428a05049a49a43af81292289076e2098b490892278c0ed4155803e26c453789df02a9096e01a801f063a05ec10e805d07e226c45378ac713be2544930864f11be103407682bb03fe0556200872481c702ac0f581ef0f0616d414f889b02aa1c1c4118ef50b0614045ac80e31c7d055605581e7053e017412c83f1006a007c10e926102aa193c242841311924d9a0aac95124c20ee40fa84570b0e166a055c0ab017724ec41580370f0616c405d887110d227fc1678e2b0db902ae17d8bed04b630ec618829f02261e0c2d883530e0e208c05580d7809e012428f850113de3c6c27840ab806a007c61c892317da2c2c5ea872f0ee20ec417e8ab7157a2ad460b8a711abe27846b78d3d148235c469682df0156300c7b58154815700d400f8c391ae2208c3838c2b16160dbc44d833b0afe3ee426e86a11eee250c16184f30a02182c15b819908fe02ac4cc80d71cf50d4e01a8c39124630c424582451cda13445ea42fb806a183c8a0825b05f6208c2928c4118962c3c11e804317ad08f600f89230ee207fc1d88ab714e2357c4f088771ae22a5c696943104a600c411e433b9136208c38387831f7212e4280824901c6186468042fb853e450401a860f278614946208c4b219a1f6c4918e6d09a22f5a12dc06103c20bc212ac1e10575090e212851083e7254441187070f0616c478f826f16120c44039818b03964b5c0a7847283c3254418c83b70a2e119a054c15d03a642040c540538f06254418c8243011e0edc02185170eae4e8a00fc01f006b1474054851d1b92359428e803500a5070e12d84a280a7014c0bd83f10a26096402e81eb03ce14742db88c703c246fc0f982550385078622a82bb0a3a10f41c3824b03c2069a029c0530a2509ae13586e680a711549a5941706760d4c17d93c3063a1dc422a82f10a3a231c376852b18762c2c02983871dda30ac9c38c33096a220411786791aaa27b453e91a10e9e20542b142fb88aa0d4c178851d088a0dfc17d8c0e888b30ec4518c0286ff231c28e861d06fe1514257437f976e10f45e6435385d62ffa19dc51d12921154479835317aa16c430e8bb3039a49841bf92dd0d0e3bfc19d8db5062e2d1442192b109450d4e222851d06a631a461884470a8a307a299c1290036071425044478a3a3314633837f14990d4e28e85450a3a111422381cd06de230c0c98533186a308c2db844929020d4c1bf8695101e3b6c901453386de064c28e844700c2230c8b7852b182e3314619837f839a252493085b10f060d4c77f837f13cd111e28e93e30a8a0dbc0c98061118623cc37684470a56323c5dd8ebd1855111e7e88bec888b147422a829f039a111c2228bd0888f147414f81cd088e111460544478a3a151428e829f039a111c2228c0e888f147414f88c308aa12bc1788446895f14740e68447095e111460144af895e14aa223c1cd17d211161dc85cf24c1099e22384450a8e159413383ca85af0b5c12c452b8b6e07fc3b886ed1ce50b5e0d3800b0de60b5a291cbff17d6249c015445588aa14766b281788a1f143c5fc41f383e6096228bc1c508c21292289c9470d16201c6da86571c41144609484a28a1f0e9c5e3450997760e9c5f64507867e517a23ac5c107950fa63d687af08ea103c1f444dd8b6e3e0226ad2c70f6913061188291131d12de2d8813e896b05fc4c28c16896739fc39041c98dda1f7c0fe87208387251414f85b10f061b9c0e181c923ea36d443444af8c1e362224bc497053d1276620869321f912665f78b5521f9122e61a86ed186112260ae86550c8d11ee44d85830eba2d6428094d888ef230c35185770c6111ce32a801a88730a9403b44279d1a03bc83043e58642109a1dec31f092a14ec4e69419056d060e2798182872714dc019807f80fe05744f8438b9c161c9a160c539077908ee7c38efd06d5078e442816303c608ec16043718a66022a1a8c60500e50cce0e68558863749846b9943285f710f463e42d990fe0f9431942d783d616dc46387a100ba0aac4d789b324062a54529844d0f6a135432d808c84c7092c2a7848484ab09540d387830b623bfc403894513cd095639e81f3834e0ccc0ef87a100ba07cc12a8db506fe072c1a9425588aa0aec4a2913711e2331c054825503ce1034242900d02f507ce0d3833308aa014415d85b1128a230440888f30f42017437982ab0c821a0477f92dd06761a1c0f58317100e12342db887301521da40bd835110860b6418082fb05ae07cc6898a6f1a7a29ec65789b11cc23ecc3d994710ae60c6c2588263224e12121a8c17b03d616dc46088110f42))) (q (q (ReplayFast.packedGroup 6 0x312c01a801f1906007412285bd02de193c8f841bb837602bc02b81d1046e2b1c69e89510632010c690816f101e47d48a18cff038a3a7a11bc01f11ae088e327816e83a31e143ec8245104648820ddc035015e023c98e40af800602bc637823703761da402b803518da0884327924b1d8a0c5c5638f1f1a7a203c87e8c40837700d400f8c6d1ac2193c329822118b502be01a801f018a000c0578c8317ce12b40ff82231cda35841c5887d0c9e133c0e881ba84471f64127902e82e3184c63240af818a000c11b8171015e1da43b880570442193c9258ec5062e2b1c78f8d3d101e43f45eb40af803e1cf42ea8d610c9e194c008822117b5004600f8d610cbe229c55b8a71223619746af8d71056e286c16389db137e094c1538ab5196234f455e8d6f145e27840ff8e6d00220b7c43d84fd290a374c1c780af0d462cd468f4171806a08dc062843b17ca4fcc2fc88a7071621ec43e94cb0dda1bc43778ab7099e06ec5179025048600d4064843b114e2ad469e8ab713f62f9411181708487007c01a85510a96090a111c035003e10ec4538ab5196234f455e8d6f17ca1cf400182af081e46cc1118c27044a0cf40b1945b18c61a642498c13290a395427c4171806a007c0b88b2b058e094c4e88a070756107c057940b07de23f4173828e846f08dc0014227803e1f9c4538ab71abe3ddc3f282c713b60c1c15b8a1b137e0a9c3ed8ab5196234f455e8d6f14e207fc008825f1652521411388d5071e125435184f8846f1f641278056802307fc16f830704be08dc00886f109ae1c8a127c9510f0608842d889e72495090e45886308393007c65287b5056a162a0bac4431eb90316062808f26d905be88f813d008505562d480f58396090a062c035003e000c06285c917ea2f3c1428ab51a7a2af46b78ab71abe29c43b8815517d22ffc57f8bfd0e7a05bc6b088d90c9e10340ba80f506c22fcc5f586631ee2162c15e81c905be2fe42a4882308860e6c7bf815705ea1f1c20340f5806a007c5fe8bf5050a2adc6af88d9081a1dc46b0864f156a32c469e8a7115fe1cf400185d50d8a254412786e910fa430c376819b222a208c2a4844308922fac1cd8ce91e6a03d47bf83ff0036072ca14416f806a007c6588d3d17d22fd45fe873d0fb209143ed882307362fac0c98449033611ba062c01f006a2fd45e7877117fa05bc0628d6082df00d400f8bf5179e0a1455f8a67156a34f43b8815517d22ffc57f8bfd048a1f9413f8d6305420d845f984fb0d323dc40b7916504f50a8641187d912a205b213fc035018b193c11080c482e7185c026415597ea012c5e78771006a007c4538ab71abe29c45ff8bf515fe2ff45e7817306c22fcc29186f7066e115c13f8d6111b23cfc332840d0b1610140e4815702aa2fe213fc035003e2ff43ec82450e0e208c1cd8067018a0b2c95c4173806a007c5fe81731ac2193c110424f82ea1c8451082bd079908863c1926123ee01448fa85031e3e060e188801a82e700d44a88bfd0fb20914411816d8b621e0c43440d5803e0fc40bf89b08157007c13f408f809605cc110404b876e05b40474003800605e2020c8230735000e06a804b072a000c0f581e702f602ac0c182bb0746010404e81de808300d400f91bf12a20e540d386eb043a07fc3b683a303be52040e6869503de0eb42da8adb136229bc4ef87230e4217941ad840d11a2010206ac00303ce012c03081eb0156060c01a801f063e121422b8951068a0d241a3887f0b620e540bd81a70dd6087415d876d0746077c65d9481039a193ca6485870942035489c84cf0aba093c88b805d1cba0b32127c24f00ca4b044418885077e1334a3c425b82b20aea025c04b000602ac0d3817b0eda0aec0c1c145053d013e00f83571b62237a025c01f009616c400180ab02f6069c37581eb03ce013c26785d70bca28dc4d88a7d13be0d640ff82bb0086060c0f8404f809602ac001817b034e07ac0f3829f009e0aec0a2c1731a41013e00f86eb03fe3f545d68a6f0bb226c2025c0030156069c0bd804b0eda0aec3b485b1053e013c0a2804283b7254422b8d2100860c641db8e330b0e145c2d291d08097079c1918321034e1bac0f582ab0096134c1d5897103b60a7c089804d063a092c18f848512a2115c38c943305760c140ff84b283b700d41908323055607ac26983ab12e20f944eb85e5043a1f643f3871d0062106c1ae89e51ade348415d82dd009a044c14f404b83ce21fc0d386eb03d6012c0ed871f14ee25ac2f4864f049b498414f41db83ce07ac0d386eb009621fc3ec829f01ab4984690864f057617a40ff8a3c8097007c01a831d0496087415580c901aa034c2f1834f069a077c391913514f22b344e388df0fb21f9c3f282a71a422b144ea82bb00960b720bfc035063e1aaa0b9c319079e0a8209fc01f083619a406a86c880ff10641008dc68093007c40e88e4800704fc5f680ab02fe01246188c330006076c61d4003806a007c3b58c391616248c68b8ab71abe27842558d7100fe21fc0b982531856185c00185dc80ff00d400f876b1872345c55a8d3d12462af45408981156e28dc18e8323006a007c601876b1872345c55b8005182e248c3628b0b0b9630d455e8a81156a34f45208c2b053e08f41058d611ac61f64206807f257108f600f8d5d1732248c6af8d710956) (ReplayFast.packedGroup 6 0x45e08b81bd22724ddc202829d067e01cc29f866d0065067608b81bd28cd066618e86eb056e0b1c24a89d103f213020b9c01f0b86194c2968634822f19bc3f883928167007c3298292813b2d4477d400780ae001c001801d05d602cc0ac8037048a045c01a817314fa27b44e1884f006e1dac04e8bd7188a0a140ff8e3525c211c453c8c05221a351c18e8207045e204c1aa91b306ea097c0cc8564813b007c49d86eb0ed6138c2de8617013a155422e888704523b940ce8bb2845300d42aa888708ba11c449d8bb7033b0fdc9509260813b007c30b84e30b7a1bac3b5819d17a62ee4772809d077230020cec01f0dd60c7c20989b315962b345d9820b11bd05ce01a801f0dd6138c53880051c6a2f4c2388bd717a216f47b440b3806a02cc01a80070006007417581170ed623cc3628be527e605cc4e18ab714ae24ac5738ae912f2277462480350c2e01345e582dd24c20abc9254173806a2f9449d811714e238d43ec83f6822f056401a801f006e31c463a82451db6138c9388bdf166e29e46a3939b184211c46218c0d0b7a3b92003c22902e61dac0ce8007045a045a150d35d0e2216bc15191391bad09d600f87e711b20af4390423d803e1dac68b8ab51a7a2af45408ab7124608f420b94cc847b007c6af89230b3e1dac3758981095618941e98f9c845b248c06b88a6844f2544113419d822e06744918229800e312c30b81451799089e0768333227107c601a80030b62010c690814503e217f42ca909d16720b6a0cec01f022e091400e8edb0d8a000c2ea81730ed635844538ab7157a2ad45388d5f150234f45208deb1a26288446c82bd024e06745ff85cb18f9067600f876b1302126411385cb188905ce003801d028a159a08bc035000e02ce62480350c2e05145e54011808647dc4f84007803a000c93880b3022e06740088921124631dc5f386eb000e29f46258617179a16c4a40926124961fcc1ef880f13e23a140d8831b1829001e00f892317ce07fc63b8a7113c228bc0028e3515de3f5461488cf11a21f940dd83551cf621fc1908323000e187c773869529022f32008c19d022e02cc00e80030022295c55b8a7117ce49c40028c291bd62af46b781bb1896007c53881ff1abe34b46b88f77054e25cc4ea817305b900460598117033a00740088002830725444f8886910d616a40c14011803e49c452b8ab714e237ac55a8a411a7a2af45408d6f000a0044375898104522f4c5eb8227037508a600f8a57156e49c455e8d6f156a34f45388deb00221bac5408981045a007c53881ff1faa133c2558d5f1ae228bc2ea82291eee02ac12982b70d4a287c50d88ff04ea400c0ca84950c7108b655b8a7103fe3f5426792711bd62ad45208d3d157a2a0411382298c7a17242f94227803e1bac2de8a37064608f2008c0050baa2f7c61081ff05be06ec1138010833b045c059801d24e2000c9628bf7033a2fbc5ff89231a2e2af45408ab51a7a2e6455a8d3d156e007c5f58aff0376250c2de8a3704522fa43018f0906520c9c21b42298886254418d9360837725442e4863d0912381c88f864d0db2006a0cec0b3003a2fdc9388bff00062fbc68b8ab512462f3c6588aa917d234f49b0895129020c6c34a8443086104ee00f85bd0b7e170431e83cb1c0e0f6c6e841178166007493886c50006175476d8245022e04ec490892318fa2f9c59b8a791a8e4e6c6148c4b003e185c5e681cd24c20ccc31e924b227216f418b84a71dca0ee460a413b848a3b6c9388a571cda2adc57d85cb17c1045e00f8245003a49c45ff8bf717f22f3c91189231a2e34ec68f813b156e2ad4116822914e2357c5488d3d24ca2b5c7ad8cfd1cde0f742bc40b3806a0074938800317fa4fcc641819d016600d44908c750dd62f94624811713da29f41508c13063a538208bc035189231d449081bb17ca2cac53889e11c6a3f542a98117063a0a8460941bb806a1e845f281bb13da2aa46098c49054300d430b8bcb051f5204930831b2496117c3f983170b1106ee01a8b2b14e2278471a8fd520f63b342a984110ba502ce01a819d12424fcc00e8bfd000602cc01a8c2718f6320c5f28c7524e231241478a7d03764eb2147c035184e2cac53889e11c6a1f7408b831d182606ee22b828e816700d45f29271006a007c63d8c8318ea33146099365165631240dd8a7d15b202cc30b860117962404221831a8377007c18f86eb14e2278489790171c6a4d1476685c10fba104415b906b0775067601a801d18ea1bac5f28bfd24e2000c52b85f9156e2af455a8a7113c22a0469e819d006a2ff45f28c7527e63f542a987a10376309c5958117063a304c22b803518920c746098951051f0c6c74d41bb806a2cac0dd907b0ba5067601a801f18ea1bac641898100924d9468f88fd1d0a0674a05862a803b007402b428597ae30646228b491a822cda00ec0bb006a0074490800306f603c6110831901e109fe00182218f0616c4110824f24960b54167887123ea071425d401d80ae02ec00e427b806a4c8a121c82b127a39c211bc035189106ee208896c815f00d429a401d815e007402b816f800618f40b740418fb2010412240af815e015a082c01f03f21c541a585dd146d02be00e80030c7a088200ec0af003a310404780c58c2e2f0a00ec0af0376015c0628105182a0c7400e8c7d0dda)) (q (ReplayFast.packedGroup 6 0x28c56d8ad913c639f46af85ff05f2266c0b3824b063a0d241ac85b30b7a3e949cf811681470ba4208844302c6028c08b85ff083619942de8ac7052211c20cec76d05760dec8df821d0322092c0b3c12505d9007600381ef00d20dec8df82b903ce05ec10e82ab0006007439e8083090a0104033825907e2036c5668ac714e634f48bc944b087a0ce40fc82bb102e012c125831d067a0d3c1c785bf08e9036e0bd81e7043a000c0f7873d0082019c12c8a2707e20aac06386f70bfe094c06d8adb15b229cc8bc81f9069617741a440db843a05ec37b81e7000607bc39e804100ce096451382ab0bfe094c5128f3f018e10341f883130672036c22181cf04960634025833725720b4415d840302be512c14184a914de32bc14040678f4206745638d3d05d210442218163022e194c2de84d4808308743ec805d00821c1c41186530b7a33a403387cf0a420bec5178a2d15b22b44174802d0886103420284c5067d020e1bd91bf03ce087403d83610096092a00ec1e7043a0aac2ea81a70dd600741ec808305260964005910520c62b642e48d5f02cd0a4e1ec819d158e34f417484110886058c08b86530b7a0efc148c31d052506768e08f3f0c9e081a041c3d90dd60874155805d01062b1c69e82e90822110c0b180a3022e19942de8293063a0d3a041c21d0fca1f9c3ed805d07b21bac15585ff04a62724041824b063a08cc148819d15b62b641ab85dd03f2102a0cec47f067a0d8a041c5ff00721f943f383d90baa03743298083005903762e4819c81471f6c1ec841102c6028c08b401d83ce0874242801d0fb6204406e41b781720d8c227832881b70d1c0e7833906521a7406d4191800a27b41e48741238d020604081b7090e1b3a051c0390d32194c3f287e708fe10f424380a3071e29840c844d794ca2b6c23f843d090e0e3c0c8c1910d9d135650984f9032a0c1200fc01f1b2d0fa600f83e8877b007c26a4233803e08ca16cc01f05b102de00f80b684c7007c1de4251803e09420cbc01f04c501b600f8196806b00d403644d1803e3762140c01f0501016600f8058899b007c7bb44c1806a192a25dc0350ce912e601a8f0a825b00d4096402f806a00ba060c01f018108fe00f823e8527007c14944b5803e3af2258c01f121512be00f8d5480eb007c03a40c7806a031a217c01f085d0dde00f8376835b007c0d644ad803e358224ec01f2229126600f94848927007c8b54131806a04c2245c01f130111fe00f91ba88e3007c6e2446f803e15f2233c01f0c3d115600f8ee4888f007c98b4445803e4d8a220c01f240510f600f9164860700d4181443b803e1b2221bc01f28e1107e00f8e808823007c9b5440f806a146a200c0350a150ffe00f8b00875b007c1d643ef806a4d921bdc03506f50de600f837886c300d41b043dd803e347a1ebc01f27f10f3e01a92ea85e700d417943cb803e47f21dfc01f23e10ec600f84da8757007c579419b803e066a0c8c01f03210e7e00f8ece8737007c6b84099803e02621c9c01f1fe10e2e00f90ac86ff007c2c04375803e26ba1adc01f13690d5e00f89b286a7007c440434f803e26c21a4c01f146d0d1e00f8f70867b007c784433b803e369a19cc01f11f50ca600f88fc860b007c31942fd803e1eea17dc01f0c610bd600f890085d3007c47f42e7806a304a10ec03504390b7e01a8bfc85b700d45e542d5806a30e2166c03518e90b2e01a8c82858700d422042bd806a203215ac03518d90a8600f88d6853b007c3da4285803e1eca11ac01f11b107ee00f88de831f00d45f24173806a309a0b3d063144e1bac37b8ec70bfe193c16382a713a2053434a869d0d3e19141c7852128f633f417491a91525053600f8e69262a2b6483893de81bb007c375831f000a104c1e48acb14fa2b646e389811cb201247b781f90469028e00f86991a7a23fc50987e50fce194c02f803914560e3c7b8819502e60a4a041c01f05f226a415b86990dd6020c5318a7d15b2260402488ff090e063c1c74083803e286c3758a710106416c51b84d7290e1252041ca2f13c229c406e834d0696400c8b0401d806a007c37581e7043a0aac242831f000a104c53e8ad9130201247b7838301060e3c4cc89d1003a028c46c83d71b8e2b3456390e9136634bc5c281671f49028e00f8413063e1f9c01c85ff0cca2b1c3648dc51a5e059c5c8401d806a007c10e81e7090a104c155801d007223641eb8dc7159a032c1008a73014500e63f38620803b007c209831f0cca03443644007800e00e401b801d1db607ec001801f006a138c6368037048a31042de89b3159a0a1449e815b07ee07341999481029a2032142c03518da316c2988f3e8453172431e8644807300d40038c6d18de248c5fa8b1b003a08a401c86931db631a424e825f15b100e601a8057000e31bc00e8c6d00060a1468b8039156d0a1693880d79a42354c0084039806a007c0038c6d045231042de8c6f0d42015c491801d18ce2c6c0018d171a3e2ad440d8d3d1286035c5ee82851816522c7848039146d0a1622189510636056a12fc01f048a357c5488f77035a2abc3d9865d056e14a431483e5146d08b64a882a08453015c003801d17ea000c620822924e205140624229806a007c31e895118da31bc4918d17156e001460f82070d26038468f42078b9206f408b839f0065) (ReplayFast.packedGroup 6 0x28b40464143863a1bac02a8441077a0dd410081f908a2062454a857280ff001c0bd81a70dd646fc00b80a3043a248400c81e7000601fc15d81ef0b7a050c24281650496115c19b80f7254206320b2c6eb072e234422a40f78b62447c8fb92611c0e072c02886230b263dfc7a580f682870c7c5a48d4706a501fe00c800300fe492c3f98d208277025441387108147248400c80030146088408bc16f0031028e00380190146096402e80030c7a24840f3817b043a069c0058117057607fc71a8a6f14f229ec6578d471cc23aec21b8d1909e6092c1418485223e381c76b84e92272055208bc0a3000e0064001863d12420354242810b800618f488f8e071a4207c40e5864d09be13a403981290a0d035618c8007034e07bc12c801903ce087400289ed14fa396411292610f3a16940ef8049282a092a051c003003218f400381bb014607cc0d340a3800e08740f3848508260c7c00c817b01462b2c00882ba8147001c0bd86eb043a079c242800514fa07bc21f89c3063e0aac00185d50fca01fc15d81ff169225644f289df19a234bc1a78fd50b7e028c50c821d03ce121420983db071e050c1bc40a39692277c69781ff0fca1f9c00289c300720f4c12989d50b32177418390e080ff004400c404986320edc22f943304f20e2424f85170216497a00bc007237e07bc02480030baa001c0f382ab00321b140bd821d04b2172c56c89ed00ba01fc1f880170d4216f44a190fd087a203c005881701aa121409d82bb03fe512c6e3805514de106c190832314260d7c1d840178032254400185d5000e079c15586c502f6087412c85cb15b227b44e1805d00fe0fc42e4863d0146045c242848923ea04ec15d81ff2896371c5378cd1081a32bc5678ec7024e153414282fd1032205c14181550496115419e85bf0b821594870801682ab115c74c413b8032254400381e70006089c18c8785009639c40ef8f6104960af46c891390592110c88c84be822f254407080d4814709640d380e11cd101260038049237d015674583748093001c0f780190006254402480550d42028c06a848504420416411895106321e14738887102aa3dfa06ac1e7043a104c03d94650496021c12a40a3843a1f640e8824e80ab07cc00c40498032254400381ef03ce05ec10e8003034e1bac05180d5090a06ec35085bd00921974150861b159a152c80f4049800e07bc001801902f6079c4a881a70146035424281bb0b7a087403f86eb0556015415d81ff1c6a11546e38a6f083634f453d8a41069e0adc4a1839f00920f9431584f50795015600381ef000600640bd81e70f4225440d380a301aa12140dd821d00fe0aac113831902ce077c7bf81650396109402a84a7076e092a06ac21d0dd60aac18f80050826455453e8ad91b8e2b3421f81f902760d5a051c00702f6069c37587a103de00640f3821d00061f643f387e501461a842de80d5022e059c15d81ff020a0d6c1a4846f08e228b4125840d04fa0c12082c2bb03fe07bc2de86a1043a0aac18e83210646092c22b818d020a0f9415b841b099a2b3456389e3226a284c2338e7a831b254492583170846070a0b3cd210031045e0f785bd043a1f943f387d9034e1bac155864f11aa197c15b8d21057607fc08283e51d520d4a082c4a901ef254470385b1223e47dc9308fb1039627c4028813714d103562de86a10dd6079c10e82ab090a035418f90410cbe215c40d83d28147001c10e817b0fca1f9c37580190d8a079c00185d50c7a081c242831f000a29f456c843f009203dc15d81ff1692021c4b389df0862028c1a786070e9d03dea758018814708740f3848508260c7c15583cd1ece05ac4ef8d2f069e2e141bc85bf0b820764226801680ab094c119831d0dd6028c0cc89ed14fa015206ac1e7043a0aac24282f7063e259c5668ac703f20d5c69785c304c5028e1a98375069227cc540805595b203dc24583628033001c0f38019014600dc0bf83f104b2017402a892105720874271865303de16f41ba835b01aa2a545168ac709a207ec0a0840d0826103c2038ce10506203c14e40a3800e0ae410e801909c6194c0f3803700ba0fc40bf8058803b0e6c37b85ff054d006600e800703de01a41bd91bf0572079c0bd821d0556000c2ea80a30e7a020c242804100ce09641f8801915b62b6453989e31abe2a44063839b0dee17fc206805f05f2094c50e899b020a1c9408b824b063a0d240c68358822f000c2ea8457066e100c141900305f900660038003043a0ae48df837b00d207bc0f3801d01461cf404184850082019c1f8825902f60aac2ea8313087a0ce44078817022e2b345678ac714e6278c54a8a1302ce092c18e833d06ae06dc1c185bf0b8226541dd81f900320d5420d818d8c2a3e920b3c44307e20964242876903de079c0bd821d000617541b7804b0c560aec0c6819503fe0b4439281670ca613420b3c3371a1611ec17e870905061ab208bd1bf06f601a419c8003043a0ae40f7873d010612140f3804100ce0964189844302f60aac7638f3f039e193c2e4833d07aa092a051c1ef00d20dec8df82b902f6087415585d5034e1bac051805d04b2002c8828ea115b62b64331866514e6357c54880c7073633f4129805f020a2874a1140a3833a12143b682bb0dd607bc034837b237e0ae410e82ab0baa0a4c3f387e50e36)))) (q (q (q (ReplayFast.packedGroup 6 0x32c5ea86a10fda1dbc04f880f07b901d60f2942f0f1e02e449181e512a20f6404386590182051455b8abd156a357c5408d3d24521f640b490fd188a01d45eb40c192a203cc6908319008644e43ec8dcb101e05d4a28408787b223740654063810e46fc031800d003207144a88485043a079c00289ed063e069c049800703ca07ac0f7861103be4984a4084b7006a06bc0d882bb2096092c1dc81390942061c16140878032001c04380a983ca4d62043c019010e03048b7408780c60064003808703ca038c4918413063e07144a885b123ee1b94327829f0d2a06bc21d807b019202841dc8138810f0304a0d406380c612140038019001a079c10e8413063e069c8df878f03ca07ac32c80b904b2017400582d70de618b2031c019000e07940718019000e07948b78019000e07949ac8019000e018c327800d124607943c7895101720a7ca4086950c464f0c0a585970fb2010c7628ac71a7a39a418982e3010e3082031c019000e0794126400d801a001c069801907c207bc0f5861100c6077a006c00701a600640068117028e071432a845b02ba02a40d9833f066e04320a3c9510ef247d40a381cb02cd051e4a8877923ea051c0b3cdcb10d221ac2d794b6828f25443248425029e051a082c95101e644e4076400d81a6006400381051896185c3078bcd001a30ea0b2c61705b5039e1f0829e801b2e842e4863d001a17dc8508c9901ce083a031c5b112a2520493086550c92062c8fa806282af0f8400341538ef20e143f684f708d1053618e86ae828b345c307876f17ad034e06880d30032050e14f811792a252040e692610c9a19540c583090035032e16a8bd5186a1dbc0658d1681a7034409180d10032001c08281e703d6034c242410b92a21e4418c85170171034e10e8413063e069c06a81ef04b201742da86f3075a19cc56680d303f6082c0ef410581a2006408280e281ab25443c785b10fda02e427281c50caa0c5c06a4105800e248c082916f000a506a082c9510b622b6414f948124c21a54324818b0672372c40783de81ab062c37140d1803203060f2800681731fb40c1401982f2001c1f080188147030424c80b906c61a8c19c407f870a2bd484c404f80ea2eca00cc17900ae0dec00381e7003200ac24282b9237e0874240805d0016418c027401984ae069c15c91bf055608741bd871301a20f640f780690032096402e800b220a1bcc56c8d5f0bfe0b84557807f054e272454487770299006600c81a9014501fe2ff82e100fd03460d382b9043a12140028ad903de44142a18258809f03440d4878f009e220c068c78f09da17248e2905511161c0c31b815f15ea086c211840881972af455a8a811a7a01d2051c7910fda028c333833e81471e443f6857505ca058a047c66d0cde01ca03fcaaf04a5013e6dd8f191b96055ca3340198f221c043f680cd05ca199c277830b02a6519a008cac703f5001e00380110032013c1c381a6809f001c008803700ba0fc40f3801902f6096c01b817f09c607fc3b683b300a9005e1d983568023005c00391bf0032079c0bd821d0006004439e808f009e095c025807f0496121418e8105044e09641f8811703de077c2de84b506ea23d4228844f152a33f43ba852706c62a1a047c011000e46fc00c800703ce0874001804f03a2012c125831d00fe121408283f1022e088c02c407f800e012c125808f03dd013e4a882208023005c3b48007237e00640f3817b043a0aac00181a70dd61db415d80111242010c6908145101e1f640ef807f04960c74051848501ae0964085848d01aa193c92582af009e106c0f786a10b7a12d41ab8451089e294c31782fa809f07ec0278acd159e032c06889e3152a0d542658cfc81ab0c642d886dd0b4a188a051c1e7063a0874002844913da33240f7407f803234843ec8043101e0c64003817b0dd6079c10e8003076e023428b848513e20c7c002841304b22b6403f864f0c7a161c316844305e901fe00c8043076e0c6428b85a5009347440244011800e08740f391bf002e069c03f824b0322121418e8019000605ec3b682bb0dd60aac4a88043101e004412c810b04be2b6487e81ee802334843ec821d03760044327805880ff00640018007002e05ec0d3876d05761da48df81e700fe1214046c33712a2348418c83b708ae076c123830280ff16c410e800515b225440218d21076e203c19c83290d2a110c2c386dc802f001c8df801903ce000c00b8921014601fc0f780d5011a092c110831d090a16f40bd821d03a20414113825907e2077c25a805506ea23d4228820103f22a5414e81890a4e33f2046c0171242023403f411d88ae073419983b928f9035600381ef0032000c046824b0442023e003821d03ce00144f69415011e077a046c01900060784110407f800e46fc00b80a3124200640f3817b043a0aac00181a70dd601fc02e82590016023415d81ff289629bc53c8d3d14f632bc5098d471d764b847d98573086e0a1468c824b0a52121422b81ef0d4216f417a80550c560f9418d8195139a077c18282b111a612cc08e835c811b001c8df807f0016096402e817b034e005c05189210032079c001831903de1a842de808d090a050c1258457066e0edc24f91390f3a091c0ed408d800e07bc2de86a10016096402e817b034e1bac0f382ab063e035422383bd0c9e) (ReplayFast.packedGroup 6 0xc3bc8017090a0cdc0fa92830ce220b41629478802f015c000800500c200440f391bf06f6016a001c057237e0dec000800500c2004424881e70746077c15c821d11361cf41ca800302f604840ff8083090a07d4032928303de20b4124947900821c2428280670eba09643b49179193a036a008c6c10095001600880050002228c0304011802200040308005006e00bc17584e300320bc410e817f034e0ae412c805d090a194c3798413002e07ea00cc00100c20e5449e8463006e00bc18c943d094a0f3c0c08303061600647e594ce802f005c5664011800201840028037005e0bac2718395127a118c008821d034e0ae402e848502f6194c20981fb159a29cc71a82bb063250f425283cf03020c0c00c8fcb1c2d006618c893d0b5604042c486bc80230004030800505d60bc400183a7024a2dc45e04005800201841ca8019003e079c00281df07460aec18c801101e61e4469089511b960c0c0e5845f023e129a008c019003e00140d391bf02f61bac00181e70002077c4a883a305760c640f782ab043a01841ca80d7008634843ce808d04b214bc18f841300221694327863d0b0e16f4350844300d50046000839512a2018418c8517009100160008061072a006400e80050cd6007c0f781a703ce08740f2926103d6193c2da8059090a104c014825900ba1bcc464801080531e3c93081e5039a02e406a8107006a04e478c802880b3006400281e5003e01dc08b40058032254400f91bf03ce0874000806100060474242800515b2254418d94810056110c34a800b05e9007e02c801f26d9016600f8bef003201640f2846c80b300644a8801f17de2ffc00180590d2a1a8431e90a680b3007c5fa8003000200645ff82df12460184930802b0c9e2d549b7402b92a20a3a00fc01900020e9c178801d178a2f3400083a705e2007416d8951063201841ca8923003e042c079850f005612ec56c8da508860c0c690402b88ae022200fc001074e0bc400e82db12462ef44a8806100062f0c2ea86eb0ed600ac00f86950d4218f4703402b874e2bdc16d839512a20bc418c85170d8a12ec2e5806d08ae2f1c3ec89f10459007e56c844b067100764a883190002018438c80ed039a117c2d48b450dce450c9ae401985da006402b837b000201841ca83e70056121422b81c7026605e200cc057034e01a40f7817b0dd6000c15c91bf03ce0aac10e837b00020184092849100561db4242801902620964036857a80331bac1b780dd0526194c2de80b30fca1f9c56385ff003a00b426b834506ad001e6af901b1ede02aa000c00105d6001c00f801903de092c02c838709c616f401b825902fe069c52e89ed009a077c0a6825a80b301641f0817880b3138c10e82b90ca607bc2de803700ba09640bf81a70de60d5c02c878f14a62b3430a84d103f6077c0a0840d0826103c0bc80a703d1006602b80010032017e14f804d839a24f42d892612902529c8a186b313fe494c04b401f8002007c02f81ef03d618440ef804d02f1017e000801f00ae0a7c026c5ab0772073406189fe803f000401b802f05d6138c0ab8019043a069c0f7817f04b2017424285bd0de6104c1a78ac703f6194c45182b88033001c006c1e500ad0006068812301a20a7c03d8093001a034426e80630e7a00640038713020a01fc05081e703d6092c02e82bb04b2087418e81ef0d42028c32c82ab0226520400089c313da290c56c804d0df21bec02f82f506e6007c40c80fa80bf1bec37c81ef0d42087422188f508a2113c02f856f0a4e188c17d81ab14aa28b454a8ad10f6e07ec141913c80bf03ec1028382809b087432c82ab06ae0d6c5298acd12d60ed417d81fb0a52106c20c82c700be0adc4ed8a8d143a25d43b984d9009a17a405282dc8003196418e8a391abe28bc258834903f60ed417d841b083208ac000835e8147196430d80b70f5a3a8a050c0e3124607344a884dd01424f0c88f94810c9e1a54064860f161e2fbc18e80c1027e27b456c83390146045430d87ad016d032626e8bed18560c740608ad921fa203c0b687d90c361eb41df40c19abe28bc1a48ec50f520bea03dc0d1053e001c00c806302a6024c00680d10246064c26e948124c21a54327807b043a0aac0f3848503d6092c02e82590826001422481fb07822b640358ac707160bd437d8d2f14260fa203dc0e312460284060860f183201ec5f740c197da01ec60b40938032001c031808701a20a7a043c951039a0ee48c18087012611840838517094204e418b818503ea0b0a043c89b0ef21bfc8fa801b0bd621942d482490a0a21a4a3c8dcb01b204e203ace0f21fa329460c406380ea018c0068019000e034403bc29f0f1e16c40f785bd12a2069c8df81e724c252040e6810500ee116c0d580c104b20174005848d0de621a48a180868183116c3c787ed1e7a123c39d84eb09c20e6203bd48124c21e3c2d881ef0b7a46fc3508951034e02e4311825900ba002c0a585930de6372c8a1851502fa133c03b8ad905ea110c043c587080e0ee4141824b063a0ef203bc21d03d6196451c8d5f001e17a41a681fa80eb006400380a90032001c0f280e30032001c0f28063001a01d4a17801908b6001c1f581c512461e3c4a883d9010e051455b8d5f14b648a420687d90946027c18b848d1e6a01dc10d84e10e75021e0f289511856)) (q (ReplayFast.packedGroup 6 0x296000863d0b9200ac2f985f709d24d1a051c001072225440e6918301421b8c31f818b233a0c5c09540a18c9a11ca04dc0570136028c04b829f00970c644a885b100861e7406b80a121ae169436e804b1085028e02b8097013a0a7a050c001233a2c140da933d06023ae204ec63d0b920004690802b09920094159409b80ae025c014829e812f040c000408f800217240748fd30432023c2fb409380023dfc29b937d07fa4e82048c001065e335433781e31b0502363c78f3281132544078408780021de437f841480cb197c03240838002011c121405380021c1c02987d108f21d1419a930b01d61b4c04540718002186410480be80a7172438380710cde03f2025c0950122188a001c00100ae000c4a880f100a6012a03fc311042101ee0008043027a06d2029c05712a2000c029806d04420a7a03bc29f00db000419782ad021100f60008027020600f2035c00109da03a42ce85fd02c614348a181a480c70a5c6d9800101d20df47c640038006016e02b805b0002017e2d180e2803b0074000400380ae017c00181e5053d017e0008003003b0074013400380c6000c02f805680c7000c031806124e1018e0008003006e018c12284e300d6168c2b3406b98ba100432984ac80c7000400180371db60914271806324e2015c2d188a300a2056c97c92d3064a01ac03384cf24ca0e4c53785bd1962179a033c001109e4a8c0eb8433127a0fdc16985b101fe019c232925313fe13fc241809a80cf000442792a303ae10cc49e83f7059e019c251406b8002168c45192d3064a213c95181d708660abc49e83f7059e014401b84e30886128c03384cf24ca0e4c5378a790b7a17142e18caf1962271c5878bd7188a2ef42b98267045e04648e540678b6217cc28f86d5108a0902032c41703f5018e001806182b2015a02dc2db0c2e08da024c4970001000e000800300ae0124025805700b300041c883af00121e3c00e805100b201bc21a83812972138422f84ff0a3101660008009003a01443c7839112a2372c2af809f09ca13ac1888519019a34ca024c1e50005007e024801e8097009c14f4049800225441d7806f03961924a5c814f08bd007e0008009003a014400f878f072225446e5855f09ca027c31f84eb062209cc2b6858d108500b62b683710bf5007e00083af0f1e1d1c30c8701061a033478c8d9900e613848ce80df2579007600083af0f1e0cbc0e08110800f00041d7832f0b923f642af866f0d35000e0008003046e001c30b802705b5001e00180e30002000c11b800706f6168c0b240078002000c15a82cd0ed61bac11b82cb02e6229c55b8ab5145e34f402b80070b7a1a844a190fd06920fbc23e82d912a2193c07b400780060ad416580570c7a0b343b588a7156e29c44a8804b07de03841ee40038006248c6258aab0002000c1bd892300cd000e00080070006310430b80271785000e00b8007000631dc5978c4b18523054375876b064a229c3078ab7156a0ffc61d8a711abe27ec1a48cb117ce09d42d985c10b7a16fc04e82310bba0eec4db89cd0406344c8bc87d9048a1f9400e8253081a00b40b583d68007001c024806300060124003876b114e2adc5388deb047a016a001c049000e018c02480070dd61dac4538ab7157a2ad45388d5f13f62a0469e8deb04ea122c0bc86c500b601640018625082e01ac016801f1805012600080070092310c30b80608093000402480570ed6229c55b8a711bd608f40328c18809300042e480570c7a458c1e3800100ae172431e86c5000e06a43b588a7156e29c42558deb00da012412286bf0055016602c8c0480db00048b192f880570afc0004007800e310414a8001000e01b402b802b000231bc62080570d420ebc1978fd907ba00a440793271efe25441c883df249603da036c001000e31042e480570c7a458c062402b88fa49c2003c007188618ec000806d00020ebc19788a7156e465463885670056015a036d2710206159a003c00718962aac0038c4b02e20004033cc4b0b464f02025c0010b9218f41fc845f075e0cbc7ec8f7f297200042e4866f0a6e0ff40588368800f1dac4538ab714e237ac033804b00021dac4538ab71abe29c43758275157a2a0455a8d3d000e05e4255823d009209141d7895107220a1c135406b8cd2105c016404b8ed6229c55b8a711bd608f42558ab51a7a1bac6af8275157a2a040038049048a172402b863d00d6000412285c90c7a0fe41d7804b29720c4429b801b0caa08a2035c44308be0ba434a82fe80cf306402b925b000201962d18df880b311241928d3d196201647cf4063800230cc30e8061804e2f1202cc49d06fe016202dc001182e18740138bb880b3066ca39404b80020e444a883af0a2e1f6412289f110dd01263b588a7156e29c43758d5f04ea2ad4256823524ca105c09384d304a6176c12840418002084c104924b06a100a623e8000803f05ac788401d80020f0c132801d110e49cc66a853726f9007600083c304ca0c6444786bf066a046c29f937d04f10066000832f20623e1c0458f8c802f0d0c000401188463df2002c48907f2006a001c6a9089a10c2000c003000a000403081e1092200449d7868903cd00460008061000a000c0f08951010e09fa001c00100c20014001882b1421000e02b8001000a0184008849103ce0e8c0ef889b072a) (ReplayFast.packedGroup 6 0x1dac2b340038006004422e81350232021c00a8027015e00dc49e802101de04c406080ff1e0a0a3448e8095062250a436586d701ea372c7ca4021802224f401b800308ba04d408c84e3002a009c0238177033e2b246e58021004604fc06782a9011603fa023c087015e128ca1483171e860a3406080d11f910046013801105b6011c0534033835200ca023c01503ca09ec008c0150022248c054837a8023011c0088015004e000c06c80ad1fad011e0088395002a009c00180af008e3f5c06f80871b9602e408f8eb08023005401380e70021011e030879102ae11ac6e580d101e1004645380150006036402380110c3a013a056c003010e009c2ad81328023004400a40ab837a00cc95c81a8808f011c00a4085810a17ea023c027000603640288011008e1e3c263404f956a34f455e8a81004e000c1ec8bcd178a013c5e34011804e0a7c00180d90021001600280ab015e06f413b800480f707dc24a834e80b7021c2e4863d00f604e40a3815f058204a200ac01500b501ee05783410142191a02bc0af0272049c0884041815e010200ac027053e026c00a815c805f02bc043811908ba03bc09a87450181005603d8015005e000c057808708ba04d43a280c101a22484001845d026a015c1fb8555059202b2017c015006e091403d8027000600bc7eb8a57156e357c5388deb09c610bc32f865d1db600dc12282350006009c1ec810904ea056a00ac15d004e005449193c880f317c49c08134802b032c09d8edb048a01ec01380570ace056c0aa8079021e4f0400a4155804e01441ca80251fad043e01380791a2e005455a86170d4234f414d40cb821e0572023c02700060f640238c3b019630ca087c5c9000604ec76d824500f6009c0928fd7021e18f44a881151c0e075c01580a10532116409a410f804e0dec087414f8b9202bc0438125035205940a7874502c504ee013813b053d00e601c838e827701ec0084123810e048c22d84388023000c05780570376254407b924b062e1fcc008813b0251049604381550e8a049203dc07b02bb009c14f414b88b20a8c09a410f80f2126a03dc0450006021c0ae810f015e037403d41278cde052a020c045024e03740204079895a229c3278ab700f217ca06bcac901ad0216337866d01e202140394165815e172444741638e1e0e9200bc01703910006144800082c3109c000415d847200020abc42d0001054e1438000829f08ec00040bd817a00020a6c3f30001052e3028000828f19440004145834200020a0c4c3000104fe10f8000827b168c000413987a2000209bd0a3000104d636680008267456c0004131834a000205ac0b5000100fe01f800080130024000412b84ba000203ec07d0001049e0ea8000824b4cec000412385de000201dc03b000104861868000823f2c1c000411d8c86000208dd4b9000104666ab80008117022c0004117866a000208ad2a30001044e95b800082233354000410f8bea0002086c5690001042e22980008213005c2c54105a57a0002081d195000104060da800081ff058400040fd871a000207dd325000103ce8b1800081e30fd400040eba3020002074d19d00010396999800081c7511400040df8856000206ecfd90001036e35f800081b3340c00040d794be0002069c3af000103460758000819b03a400040c981ca0002062c32f0001030e1b2800081830dac00040bf86da000205cc367000102de1b48000815f0cc400040ab88520002043c4210001021610c800080c3085c00040458786000201ec3c5000100ce000803d0c323ad2002c18b00020cc40de803d0c3200cc0028537026900f600081bd054a281438791510fe2043a013c0010006009c2618056803b000414b8463065e3f642af8dcb174213bc02281be800700740308003007a3f5c4518056807b007401e805680c7018c000406180c2007203dc1d700ad011e5ea83a91775010e00081cd297201cc1fd80e50271007600080af000602ac057801d00060e5402b8075249a02e44918001010e074403d8d21008610348ce856b101e47d411a804703a501d6000895106321e1438c8571233a16bc7b090d723ea06c499740479be601d2016c001016e0c640438785008e09c4122802d233a33541598eaf0346221c280808509be214c3b18519042a09b418a91e706d900b600081630b5a13a4436880f20c619bc01640b985ce0e8416d40b7a4d60002057c0af053e01b400e40af803a026e044805680bf27c47bf886e803b0074001805f05b60ea40c783a105ce026c01480a78c3a0b5204dc01d0972017e00e800100be02ba00ec0010006026c0558003013600740288057072a0a7c012c00107220094925867f086652e48c0915b08be08342f882690115009600089511c0e00ac0128fb1026e46749a3915a803b000405380570b46026c00e9358816749840e689511a9e460c28b8fdf0036450c2c4401d8002168c93080350c9e00740e689511a9e1a5400183952306137449180b71d8a186ca0d8acd158e148469e8a1305d2110c16c84a10b0e0d5c0598eda816f00042d180350c9e25441ca81cd23060cbc3ec81310162157405984a108c227c45b687d281671034752880f250902c600085a3006a0cbc8ce94b909820a2422f80e526a21d141b640a78002026c00180a70157009c7eb40a780060e5402b80a3053e))) (q (q (ReplayFast.packedGroup 6 0x140bd81a7006e096437980bd05761db4003800b00760bb2005c0230006138c15c865303de16f402e826106ae015452981fd03ee13440a4812c800f02f4002806305d900160028011002a02bc00388011006004a003c023000646fc003800d00ba002c83182b9000a2544008809f09ca1234188801b0b2e1b0a00ac023000600442428007000a46fc0f786a1001a017400582d720c6098402c82b8801b001400887ed0e021e3c78c800d0242045c009c0e3053d00460118003002e001c00291bf0032017483181e50571001e0018011000e46fc0d38015003e096402e801302860bca009c0030de6021c00981430571007e00380870156001200ac003000e00148df880f00161c0401987ed01be0c3a008c007000a1e3c2768011002900662408004802f000c8df80050902002a003c003090a07bc00291bf034e002415d801904b2002c379800703d616d400b82f3003e092c0cb8449045e111434a839d2902077a00bc003004607bc00381eb0b6a069c00c8259237e002c02e8485002e0ae400f824b04c21124353401f803e0012003c003237e0064005800500120aec24281a7000e092c1308449045e009420f81e505e500960018395073a023c0ef40198032001406a8178803300143f68701000e17240d480db029a139c29f8137247d004e0018023015e07ac33091d728a22b3c2218a950026100a00bc003004e008c37981eb0cc2475ca288acf158e2a5469e829d08fe0a2c1f183db07da0efa009c28305390016001817b237e069c002801312a2005c01282bb0eda00640f581ef0d4200a412c800b02a2000c15d8087007a07340a084a10496110c0188eba80530a7c000c14b0b62021c0578951007a32eca408533006a165c2c780011f7e01bc01f40198006008c0d3817b000a004c00b802505761db41ec86eb237e04f40ef81ef0b7a006412581a9045e00a412c805d00163aec2578a7d150a0c9c5388a9113e62bbc14e85730d1a11440c440298b6202bc4a880f71f0e492c3418123062e017a012c003010e254407681df00821ac40f540178006008c0138013000a069c0bd86eb237e121400b81eb0cb216dc01282bb0eda07bc350802b053e00a41308377032e0eb4537881b103a294c577841d03ba0262018ce7905e900a606985b112a232ec0599481006a00a2015c003004e008c0d3817b0eda07ac2db86590dd646fc12c805d05ae002c25e832d065629bc5638aef1f4e0194018402981a6031401489f1104e212c71f810708c2010c44183890aba42d43ea402981a603144a880291efe161c8a180c908be000405f858f0d1d00a64a880d3039a460c058855d250900960018005002e07ac00981a7237e07bc3508049000616dc0bd86eb0896065a00bc003090a004c00281a702f61bac8df813d03be07bc2de801705760064125826108920e742494019827a01440698024802f001400980290095004e009817901f60bb2009c179000646fc00282b90d320dec05e8013076604ba009c00300460aec24291bf05721a64329837b034e05ec375801303be04740f7840d0b7a34e45668ac706ae34f450982d90675004e0018023004e05ec3b684850d32194c375801720c60ce475287e70fca2b6c56c84171cea28bc15b92f51f661d2c24a84770025005e0018023090a1a64329881b103a004c0018023004e207440d817b0eda1a6432986eb1e7e4a4c5668ac715b229cc5098f6f05d2344c16c807b0705004e0018023004e05ec3f387e500262b6456f8d5f14ce406c04080388027008c01387e50fce3dbc174823f0b9a0f4c56881b90b8d00160018023004e069c0bd86eb237e005c00c81eb0056001412c805d0016011c125804505761db475d8a7d150229c454883ab15ba4ef47d38285053a07dc2698283002604d451584430d8e0bd2022c005010e02bc4a8804506320404076814719c6072c038812901421e746908a8f02c2191431f810c808f001404380af12a2034c95c80a30d2e03bc082402b800600640f5801712a2069c0bd86eb237e1214015824b04c2112402382bb0eda08bc0f785b5095e11140058395073a054c93081de808f006404b829e8057006400b80d301460a7a00cc003002e25440bd91bf034e04f40ef81ef0032001402d825900ba002c15d81250eda092c1178ebb14fa2a1454889f3086e1a34141844302690066001801703de04f40ef863d12a246fc0d38485014a092c130801904b203846f78adb1cfa1abc04e82ba8033005c05281a90c7a172406d802a802f000c15c80170cf607aa00bc00300320dec15c817b237e069c023824b009e0aec3b6814f04b23aec73a8adb0006009c011817b159a1bdc54981a70dd6096402e800b035a031c3328016809f015c00c404781f6021c22b92b901ae049200cc0030032092c242837b057205ec8df81a7017a0aec3b6822f03de01a46fe812f15b639f473a92150c1236b200cc17900060dec8df81a7008e000c0bd82bb0eda172406280d301ba0ae402781ef00c2096400c8f7f1106021407480eb00e61d1418b9351028902162e4866f0125018601181030af5013e2e480e501e619bc074404781a60242013c0030555008e10e8003804e0a7c04d800280432b240234003804e000c14f400d8e060232001c00d000500562e480848023034408f8dcb0225000e001802702b6) (ReplayFast.packedGroup 4 0x520493094c9014100260bc8007800a0f8400380890009001e1768003019a05ec002813d01f600f40038009112e20ac01b808307e20aec085800d00161da43af91b123b602da004c0030046001c12580fb090a04f415c803d019a00148df837b0012042c00786530d323e7c56c8d5f252650740d687d9081a208c2f780b4801f000c0118009000e092c07d8485237e112409e837b001e01a4a32840d0255003e00180050fb2017441180528013000c0118005027a0ae48df803d01f600b2003c06d000b000c0028037127a001c00888a303ca0024130803b010e046422e813501de04c407f8f0500fe0aa2004c003034e001c00482bb00220014451824b03de138c0f2803704b2003c02689ed002500460bc8003000a00340038009057624f401b8259034e0044125801504c200ec08c845d004204d200ac4e30046000c0f785bd158227b403580138d5e077a008c0d3003900363658fbc800f000c0d38005006e096437984e303de16f400388a304960034026815903be0aec07c822f073a00bc001824b090a09848e589f306a500360018005000e228c27181ef0b7a05ec49e81a7006e0964379805d109e04f400682bb00a21db42d883f7022a019c26481d7099e137c07482c905a60e4c08b80fd018601e4130400d800a0564003c1790006)) (q (ReplayFast.packedGroup 2 0x1f414f4001800600244a8800d000e07ac00585b7000a0a7c01e81cd223e1e0ca4080bb006a1a548df800107e238ac5ce816d0362203c2508087032d00060038005053e00f400485b1039a447ca6480bb29021e0c03a8951001a002c411800104de07b408d400d800e01dc002400b800e0a7c004803d0b62) (ReplayFast.packedGroup 0 0x8007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457890 : (runProg 6 (evenMask 217) (s2457890,get4 s2457890 0) p2457890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h56 h58 h59 h96 h100 h107 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457890 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2791 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z863,Z3596,Z863,Z863⟩,⟨Z1471,Z4063,Z1471,Z1471⟩,(R u44 Z2175 44)⟩,⟨⟨(R u7 Z296 7),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1003,Z3789,Z1003,Z1003⟩,⟨(R u96 Z1618 96),Z4166,(R u96 Z1618 96),(R u96 Z1618 96)⟩,Z2367⟩,⟨⟨Z496,(R Z3237 u59 59),Z496,Z496⟩,⟨(R u71 Z1156 71),Z3908,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1775 100),(R u121 Z2519 121)⟩,⟨⟨(R u70 Z673 70),Z3376,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1365,Z3984,Z1365,Z1365⟩,(R u7 Z1978 7),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2830 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z3644,Z896,Z896⟩,⟨(R u96 Z1508 96),Z4084,(R u96 Z1508 96),(R u96 Z1508 96)⟩,(R u44 (R Z2245 u36 36) 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u44 Z3069 44),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z3824,Z1043,Z1043⟩,(R u96 Z1636 96),Z2394⟩,⟨⟨Z548,Z3264,Z548,Z548⟩,⟨(R u57 Z1225 57),Z3928,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1852,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z717 71),Z3437,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1385,Z4004,Z1385,Z1385⟩,(R u100 Z2038 100),Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2850,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3716,Z931,Z931⟩,⟨Z1532,(R Z4125 u107 107),Z1532,Z1532⟩,Z2311⟩,⟨⟨(R u65 Z405 65),(R u57 Z3116 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),Z3864,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1675 65),(R Z2433 u107 107)⟩,⟨⟨Z580,(R u120 Z3301 120),Z580,Z580⟩,⟨Z1263,Z3946,Z1263,Z1263⟩,(R Z1900 u69 69),Z2601⟩,⟨⟨(R u96 Z771 96),Z3508,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1411,Z4024,Z1411,Z1411⟩,(R u57 Z2080 57),Z2730⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2901 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z974,Z3758,Z974,Z974⟩,⟨(R u96 Z1566 96),Z4144,(R u96 Z1566 96),(R u96 Z1566 96)⟩,Z2341⟩,⟨⟨Z454,(R Z3184 u58 58),Z454,Z454⟩,⟨(R u7 Z1120 7),Z3886,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1722 100),(R Z2484 u108 108)⟩,⟨⟨(R Z627 u69 69),Z3327,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1307,Z3966,Z1307,Z1307⟩,(R u70 Z1944 70),Z2643⟩,⟨⟨(R u65 Z824 65),Z3564,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1433,Z4043,Z1433,Z1433⟩,(R u44 Z2128 44),Z2761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2796,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z873,Z3606,Z873,Z873⟩,⟨(R Z1479 u125 125),Z4069,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2185⟩,⟨⟨(R u71 Z303 71),(R u121 Z2942 121),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1019,Z3794,Z1019,Z1019⟩,(R u96 Z1622 96),Z2372⟩,⟨⟨Z512,Z3245,Z512,Z512⟩,⟨(R u96 Z1191 96),Z3912,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u100 Z1826 100),(R u121 Z2528 121)⟩,⟨⟨(R u70 Z679 70),Z3384,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1369,Z3988,Z1369,Z1369⟩,(R u71 Z1993 71),Z2682⟩⟩,⟨⟨⟨Z35,(R u120 Z2836 120),Z35,Z35⟩,⟨Z902,Z3668,Z902,Z902⟩,⟨Z1512,Z4089,Z1512,Z1512⟩,Z2281⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3083,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z3835,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1640,Z2401⟩,⟨⟨Z558,Z3276,Z558,Z558⟩,⟨(R u57 Z1232 57),Z3934,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1869,Z2570⟩,⟨⟨(R u71 Z726 71),Z3446,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1395,Z4010,Z1395,Z1395⟩,(R u120 Z2045 120),Z2706⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2888 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,Z3722,Z939,Z939⟩,⟨Z1547,(R Z4130 u107 107),Z1547,Z1547⟩,(R Z2326 u125 125)⟩,⟨⟨Z421,(R u57 Z3123 57),Z421,Z421⟩,⟨(R u70 Z1093 70),Z3874,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1682 65),(R u44 Z2440 44)⟩,⟨⟨Z599,(R u96 Z3306 96),Z599,Z599⟩,⟨Z1272,Z3950,Z1272,Z1272⟩,(R u6 Z1909 6),Z2613⟩,⟨⟨Z778,Z3517,Z778,Z778⟩,⟨Z1415,Z4029,Z1415,Z1415⟩,(R u121 Z2096 121),Z2738⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z2906 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z978,Z3763,Z978,Z978⟩,⟨Z1571,Z4148,Z1571,Z1571⟩,Z2348⟩,⟨⟨Z463,(R (R Z3206 u122 122) u125 125),Z463,Z463⟩,⟨(R u7 Z1127 7),Z3892,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1730 100),Z2488⟩,⟨⟨(R u6 Z641 6),Z3335,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1319 u122 122),Z3970,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1950 70),Z2647⟩,⟨⟨(R u65 Z832 65),Z3570,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1450,Z4048,Z1450,Z1450⟩,(R Z2142 u58 58),(R Z2776 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2817,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z880,Z3613,Z880,Z880⟩,⟨Z1487,Z4074,Z1487,Z1487⟩,(R u44 Z2227 44)⟩,⟨⟨(R u71 Z311 71),(R u121 Z3026 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1028 u5 5),Z3803,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u96 Z1626 96),Z2380⟩,⟨⟨(R Z526 u107 107),Z3255,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u120 (R u96 Z1198 96) 120),(R Z3920 u107 107),(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,(R u100 Z1837 100),Z2537⟩,⟨⟨(R u7 Z695 7),Z3390,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1373,(R Z3996 u107 107),Z1373,Z1373⟩,(R u71 Z2000 71),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2840 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z913,Z3689,Z913,Z913⟩,⟨Z1517,Z4116,Z1517,Z1517⟩,Z2297⟩,⟨⟨(R u1 Z377 1),(R (R Z3101 u108 108) u122 122),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1060 6),Z3841,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1653 1),Z2412⟩,⟨⟨Z565,Z3293,Z565,Z565⟩,⟨(R u121 Z1249 121),Z3938,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1881,Z2586⟩,⟨⟨(R u71 Z732 71),Z3479,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1403,Z4014,Z1403,Z1403⟩,(R u120 (R u100 Z2054 100) 120),Z2719⟩⟩,⟨⟨⟨Z188,(R u120 Z2892 120),Z188,Z188⟩,⟨Z948,Z3735,Z948,Z948⟩,⟨Z1553,Z4134,Z1553,Z1553⟩,Z2330⟩,⟨⟨Z433,Z3173,Z433,Z433⟩,⟨(R u70 Z1100 70),Z3878,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1699,Z2463⟩,⟨⟨Z610,(R u120 (R u96 Z3310 96) 120),Z610,Z610⟩,⟨Z1280,Z3958,Z1280,Z1280⟩,(R u6 Z1923 6),(R Z2619 u59 59)⟩,⟨⟨Z792,Z3524,Z792,Z792⟩,⟨(R u96 Z1419 96),Z4033,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u121 Z2109 121),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z2910 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z983,Z3776,Z983,Z983⟩,⟨Z1576,Z4153,Z1576,Z1576⟩,Z2358⟩,⟨⟨Z472,(R Z3210 u122 122),Z472,Z472⟩,⟨(R u71 Z1142 71),Z3899,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1744,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z650 6),Z3351,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1344 u59 59),Z3976,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1962 7),Z2662⟩,⟨⟨Z840,Z3577,Z840,Z840⟩,⟨Z1455,Z4054,Z1455,Z1455⟩,Z2161,(R u120 Z2782 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2821,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,Z3633,Z889,Z889⟩,⟨Z1499,(R Z4080 u107 107),Z1499,Z1499⟩,(R u44 Z2235 44)⟩,⟨⟨Z315,(R u121 Z3038 121),Z315,Z315⟩,⟨Z1035,Z3816,Z1035,Z1035⟩,(R u96 Z1630 96),Z2385⟩,⟨⟨(R u44 Z536 44),(R Z3259 u125 125),(R u44 Z536 44),(R u44 Z536 44)⟩,⟨(R u120 (R u96 Z1207 96) 120),Z3924,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,(R u100 Z1848 100),Z2551⟩,⟨⟨(R u7 Z703 7),Z3415,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1378,Z4000,Z1378,Z1378⟩,Z2005,(R u120 (R u100 Z2690 100) 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2845,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z3708,Z925,Z925⟩,⟨(R u96 Z1522 96),Z4121,(R u96 Z1522 96),(R u96 Z1522 96)⟩,Z2302⟩,⟨⟨Z391,(R u57 Z3106 57),Z391,Z391⟩,⟨(R u6 Z1071 6),Z3860,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1659 1),Z2424⟩,⟨⟨(R Z576 u108 108),(R u96 Z3297 96),(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u121 Z1257 121),Z3942,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1889,(R Z2592 u122 122)⟩,⟨⟨Z752,Z3491,Z752,Z752⟩,⟨(R u96 Z1407 96),Z4018,(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R u57 Z2072 57),Z2724⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2897 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z953,Z3746,Z953,Z953⟩,⟨(R u96 Z1562 96),Z4139,(R u96 Z1562 96),(R u96 Z1562 96)⟩,Z2335⟩,⟨⟨Z448,(R Z3180 u58 58),Z448,Z448⟩,⟨Z1110,Z3882,Z1110,Z1110⟩,(R Z1716 u36 36),Z2471⟩,⟨⟨Z618,Z3320,Z618,Z618⟩,⟨(R Z1293 u58 58),Z3962,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1935 70),Z2639⟩,⟨⟨(R u1 Z804 1),Z3548,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1428,Z4039,Z1428,Z1428⟩,(R u44 Z2121 44),Z2753⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z2925 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z999,Z3783,Z999,Z999⟩,⟨(R u96 Z1614 96),Z4159,(R u96 Z1614 96),(R u96 Z1614 96)⟩,Z2362⟩,⟨⟨Z484,Z3231,Z484,Z484⟩,⟨(R u71 Z1150 71),Z3904,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1768 u36 36),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z664 70),Z3357,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1348 u59 59),Z3980,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1973 7),(R u120 Z2674 120)⟩,⟨⟨Z854,Z3589,Z854,Z854⟩,⟨Z1462,Z4058,Z1462,Z1462⟩,(R (R Z2167 u108 108) u122 122),Z2786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2792 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z866,Z3598,Z866,Z866⟩,⟨(R Z1476 u125 125),Z4066,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u44 Z2177 44)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z2936 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3791,Z1004,Z1004⟩,⟨(R u96 Z1619 96),Z4167,(R u96 Z1619 96),(R u96 Z1619 96)⟩,Z2368⟩,⟨⟨Z501,Z3242,Z501,Z501⟩,⟨Z1158,Z3909,Z1158,Z1158⟩,(R u100 Z1778 100),(R u121 Z2522 121)⟩,⟨⟨(R u70 Z674 70),Z3378,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1366,Z3985,Z1366,Z1366⟩,Z1979,(R u120 (R u100 Z2679 100) 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z2833 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z3645,Z897,Z897⟩,⟨(R u96 Z1509 96),Z4085,(R u96 Z1509 96),(R u96 Z1509 96)⟩,Z2276⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3070,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z3825,Z1045,Z1045⟩,(R u96 Z1637 96),Z2396⟩,⟨⟨Z554,Z3265,Z554,Z554⟩,⟨(R u57 Z1226 57),Z3929,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1858,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z720 71),Z3441,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1389,Z4005,Z1389,Z1389⟩,(R u120 Z2040 120),Z2701⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2858,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z933,Z3718,Z933,Z933⟩,⟨Z1534,(R Z4126 u107 107),Z1534,Z1534⟩,Z2317⟩,⟨⟨(R u65 Z409 65),(R u57 Z3117 57),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1086 70),Z3866,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1676 65),(R Z2434 u107 107)⟩,⟨⟨Z583,(R u96 Z3303 96),Z583,Z583⟩,⟨Z1269,Z3947,Z1269,Z1269⟩,(R Z1901 u69 69),Z2606⟩,⟨⟨Z772,Z3509,Z772,Z772⟩,⟨(R u96 Z1412 96),Z4025,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u57 Z2081 57),Z2732⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2902 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z975,Z3759,Z975,Z975⟩,⟨(R u96 Z1567 96),Z4145,(R u96 Z1567 96),(R u96 Z1567 96)⟩,Z2343⟩,⟨⟨Z457,Z3198,Z457,Z457⟩,⟨(R u7 Z1122 7),Z3887,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1724,Z2485⟩,⟨⟨(R Z628 u69 69),Z3328,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1312,Z3967,Z1312,Z1312⟩,(R u70 Z1946 70),Z2644⟩,⟨⟨(R u65 Z826 65),Z3566,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1439,Z4045,Z1439,Z1439⟩,(R u44 Z2130 44),Z2762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2797,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z875,Z3609,Z875,Z875⟩,⟨(R Z1480 u125 125),Z4070,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2196 u59 59)⟩,⟨⟨(R u71 Z308 71),(R u121 Z2943 121),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1022,Z3795,Z1022,Z1022⟩,(R u96 Z1623 96),Z2374⟩,⟨⟨(R Z522 u107 107),Z3246,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u120 Z1193 120),Z3917,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u100 Z1828 100),(R u121 Z2529 121)⟩,⟨⟨Z682,Z3385,Z682,Z682⟩,⟨Z1370,Z3993,Z1370,Z1370⟩,(R u71 Z1994 71),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2837 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z3670,Z903,Z903⟩,⟨Z1513,(R Z4113 u107 107),Z1513,Z1513⟩,Z2283⟩,⟨⟨Z368,Z3087,Z368,Z368⟩,⟨(R Z1054 u69 69),Z3837,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1644 1),Z2404⟩,⟨⟨Z559,(R (R Z3288 u32 32) u56 56),Z559,Z559⟩,⟨(R u57 Z1234 57),Z3935,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1874 u5 5),Z2577⟩,⟨⟨(R u71 Z727 71),Z3469,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1400 u32 32),Z4011,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u100 Z2048 100),Z2707⟩⟩,⟨⟨⟨Z141,(R u120 Z2889 120),Z141,Z141⟩,⟨Z942,Z3724,Z942,Z942⟩,⟨Z1549,(R Z4131 u107 107),Z1549,Z1549⟩,(R Z2327 u125 125)⟩,⟨⟨Z424,(R u57 Z3124 57),Z424,Z424⟩,⟨(R u70 Z1095 70),Z3875,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1684 65),(R u44 Z2446 44)⟩,⟨⟨(R Z601 u5 5),(R u120 Z3307 120),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1274,Z3951,Z1274,Z1274⟩,(R u6 Z1912 6),(R Z2615 u59 59)⟩,⟨⟨(R u96 Z781 96),Z3519,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨Z1416,Z4030,Z1416,Z1416⟩,(R u121 Z2098 121),Z2742⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z2907 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z979,Z3767,Z979,Z979⟩,⟨Z1572,Z4150,Z1572,Z1572⟩,Z2351⟩,⟨⟨Z466,(R (R Z3207 u122 122) u125 125),Z466,Z466⟩,⟨(R u7 Z1129 7),Z3895,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1731 100),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z642 6),Z3337,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1320 u122 122),Z3973,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1951 70),Z2649⟩,⟨⟨(R u65 Z834 65),Z3572,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1451,Z4049,Z1451,Z1451⟩,Z2148,(R Z2777 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2818,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z3620,Z882,Z882⟩,⟨Z1488,Z4075,Z1488,Z1488⟩,(R u44 Z2229 44)⟩,⟨⟨(R u71 Z312 71),(R u121 Z3027 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1031,Z3805,Z1031,Z1031⟩,(R u96 Z1627 96),Z2381⟩,⟨⟨Z527,Z3256,Z527,Z527⟩,⟨(R u96 Z1200 96),Z3921,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u100 Z1841 100),Z2541⟩,⟨⟨(R u7 Z697 7),Z3410,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1374,Z3997,Z1374,Z1374⟩,(R u71 Z2002 71),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2841 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z916,Z3690,Z916,Z916⟩,⟨(R u96 Z1518 96),Z4117,(R u96 Z1518 96),(R u96 Z1518 96)⟩,Z2299⟩,⟨⟨(R u1 Z379 1),(R (R Z3102 u108 108) u122 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z3854,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1655 1),Z2416⟩,⟨⟨Z567,(R u96 Z3294 96),Z567,Z567⟩,⟨(R u121 Z1251 121),Z3939,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1883,(R Z2588 u122 122)⟩,⟨⟨Z735,Z3483,Z735,Z735⟩,⟨Z1404,Z4015,Z1404,Z1404⟩,Z2064,Z2721⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z2893 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z949,Z3737,Z949,Z949⟩,⟨(R Z1555 u32 32),Z4135,(R Z1555 u32 32),(R Z1555 u32 32)⟩,Z2332⟩,⟨⟨Z437,Z3174,Z437,Z437⟩,⟨(R u70 Z1102 70),Z3879,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1701,Z2464⟩,⟨⟨Z612,Z3317,Z612,Z612⟩,⟨Z1286,(R Z3959 u107 107),Z1286,Z1286⟩,(R u6 Z1924 6),(R Z2620 u59 59)⟩,⟨⟨(R u1 Z795 1),Z3545,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u96 Z1420 96),Z4034,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R Z2112 u107 107),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z2911 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z986,Z3778,Z986,Z986⟩,⟨Z1578,Z4155,Z1578,Z1578⟩,Z2359⟩,⟨⟨Z474,Z3211,Z474,Z474⟩,⟨(R u71 Z1144 71),Z3901,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1746,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z651 6),Z3352,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1345 u59 59),Z3977,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1967 7),(R (R Z2668 u36 36) u56 56)⟩,⟨⟨Z845,Z3579,Z845,Z845⟩,⟨Z1456,Z4055,Z1456,Z1456⟩,(R (R Z2164 u108 108) u122 122),(R u120 Z2783 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,Z3635,Z892,Z892⟩,⟨Z1500,Z4081,Z1500,Z1500⟩,(R u44 Z2236 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z3040 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z3817,Z1037,Z1037⟩,(R u96 Z1633 96),Z2388⟩,⟨⟨(R u44 Z540 44),(R Z3260 u125 125),(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1216,Z3925,Z1216,Z1216⟩,(R (R u100 Z1849 100) u108 108),Z2554⟩,⟨⟨(R u7 Z704 7),Z3417,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1379,Z4001,Z1379,Z1379⟩,Z2011,(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2846,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z3710,Z926,Z926⟩,⟨(R u96 Z1523 96),Z4122,(R u96 Z1523 96),(R u96 Z1523 96)⟩,Z2303⟩,⟨⟨(R u65 Z396 65),(R u57 Z3110 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z3861,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1661,(R Z2429 u107 107)⟩,⟨⟨(R Z577 u108 108),(R u120 Z3298 120),(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1258 121),Z3943,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1890,(R Z2593 u122 122)⟩,⟨⟨(R Z760 u32 32),Z3500,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨(R u96 Z1408 96),Z4021,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u57 Z2074 57),Z2725⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2898 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z955,Z3754,Z955,Z955⟩,⟨(R u96 Z1563 96),Z4140,(R u96 Z1563 96),(R u96 Z1563 96)⟩,Z2336⟩,⟨⟨Z450,(R Z3181 u58 58),Z450,Z450⟩,⟨(R u7 Z1113 7),Z3883,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1717 u36 36),Z2476⟩,⟨⟨Z619,Z3321,Z619,Z619⟩,⟨(R Z1294 u58 58),Z3963,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1938 70),Z2640⟩,⟨⟨(R u1 Z811 1),Z3550,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1429,Z4040,Z1429,Z1429⟩,Z2122,Z2758⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u57 Z2926 57),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1000,Z3784,Z1000,Z1000⟩,⟨(R u96 Z1615 96),Z4160,(R u96 Z1615 96),(R u96 Z1615 96)⟩,Z2363⟩,⟨⟨Z490,(R Z3232 u59 59),Z490,Z490⟩,⟨(R u71 Z1152 71),Z3905,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1769 u36 36),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z667 70),Z3372,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1354,Z3981,Z1354,Z1354⟩,(R u7 Z1974 7),Z2675⟩,⟨⟨Z856,Z3591,Z856,Z856⟩,⟨Z1465,Z4060,Z1465,Z1465⟩,(R Z2168 u122 122),Z2787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z2793 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z868,Z3602,Z868,Z868⟩,⟨(R Z1477 u125 125),(R Z4067 u107 107),(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u44 Z2179 44)⟩,⟨⟨(R u71 Z301 71),(R u121 Z2937 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1006,Z3792,Z1006,Z1006⟩,(R u96 Z1620 96),Z2369⟩,⟨⟨Z503,Z3243,Z503,Z503⟩,⟨Z1163,Z3910,Z1163,Z1163⟩,Z1784,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z676 70),Z3380,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1367,Z3986,Z1367,Z1367⟩,(R u71 Z1988 71),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z2834 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z3661,Z898,Z898⟩,⟨(R u96 Z1510 96),Z4087,(R u96 Z1510 96),(R u96 Z1510 96)⟩,Z2278⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u44 Z3071 44),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z3830,Z1048,Z1048⟩,(R u96 Z1638 96),Z2398⟩,⟨⟨Z555,Z3267,Z555,Z555⟩,⟨(R u57 Z1229 57),Z3930,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1860,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z721 71),Z3443,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1390,Z4006,Z1390,Z1390⟩,(R u100 Z2042 100),Z2703⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2886 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z3719,Z935,Z935⟩,⟨Z1545,(R Z4127 u107 107),Z1545,Z1545⟩,(R Z2323 u125 125)⟩,⟨⟨(R u65 Z412 65),(R u57 Z3118 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1089 70),Z3868,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1679 65),Z2435⟩,⟨⟨Z590,(R u120 Z3304 120),Z590,Z590⟩,⟨Z1270,Z3948,Z1270,Z1270⟩,(R Z1904 u69 69),Z2607⟩,⟨⟨(R u96 Z775 96),Z3512,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R u96 Z1413 96),Z4026,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u57 Z2083 57),Z2733⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z2903 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z976,Z3760,Z976,Z976⟩,⟨(R u96 Z1569 96),Z4146,(R u96 Z1569 96),(R u96 Z1569 96)⟩,Z2345⟩,⟨⟨Z459,Z3204,Z459,Z459⟩,⟨(R u7 Z1124 7),Z3888,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1725,(R Z2486 u108 108)⟩,⟨⟨Z633,Z3331,Z633,Z633⟩,⟨(R Z1317 u122 122),Z3968,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1947 70),Z2645⟩,⟨⟨(R u65 Z828 65),Z3568,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1440,Z4046,Z1440,Z1440⟩,(R u44 Z2132 44),Z2770⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2804,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z3610,Z876,Z876⟩,⟨Z1481,Z4071,Z1481,Z1481⟩,(R u44 Z2224 44)⟩,⟨⟨(R u71 Z309 71),(R u121 Z2944 121),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1025 u5 5),Z3799,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u96 Z1624 96),Z2377⟩,⟨⟨(R Z524 u107 107),Z3247,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u96 Z1194 96),Z3918,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u100 Z1829 100),(R u121 Z2531 121)⟩,⟨⟨Z686,Z3386,Z686,Z686⟩,⟨Z1371,Z3994,Z1371,Z1371⟩,(R u71 Z1997 71),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2838 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z3675,Z905,Z905⟩,⟨Z1514,Z4114,Z1514,Z1514⟩,Z2287⟩,⟨⟨(R u1 Z370 1),(R (R Z3099 u108 108) u122 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1056 u69 69),Z3839,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1647 1),Z2410⟩,⟨⟨Z561,(R (R Z3290 u32 32) u56 56),Z561,Z561⟩,⟨(R u57 Z1235 57),Z3936,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1875 u5 5),Z2579⟩,⟨⟨(R u71 Z729 71),Z3470,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1401 u32 32),Z4012,(R Z1401 u32 32),(R Z1401 u32 32)⟩,(R u120 (R u100 Z2049 100) 120),Z2712⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u120 Z2890 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z945,Z3732,Z945,Z945⟩,⟨Z1550,Z4132,Z1550,Z1550⟩,(R Z2328 u125 125)⟩,⟨⟨Z427,Z3158,Z427,Z427⟩,⟨(R u70 Z1097 70),Z3876,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1687,(R u44 Z2448 44)⟩,⟨⟨(R Z602 u5 5),(R u120 (R u96 Z3308 96) 120),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1275,Z3952,Z1275,Z1275⟩,(R u6 Z1914 6),(R Z2616 u59 59)⟩,⟨⟨(R u96 Z784 96),Z3521,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨Z1417,Z4031,Z1417,Z1417⟩,(R u121 Z2100 121),Z2745⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2908 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z980,Z3773,Z980,Z980⟩,⟨Z1573,Z4151,Z1573,Z1573⟩,Z2356⟩,⟨⟨Z468,(R Z3208 u125 125),Z468,Z468⟩,⟨(R u7 Z1130 7),Z3897,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1733 100),(R u57 Z2493 57)⟩,⟨⟨(R u6 Z644 6),Z3339,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1321 u122 122),Z3974,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1952,Z2651⟩,⟨⟨(R u65 Z835 65),Z3574,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1453,Z4052,Z1453,Z1453⟩,Z2150,(R u120 Z2780 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2819,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z3629,Z884,Z884⟩,⟨Z1490,Z4076,Z1490,Z1490⟩,(R u44 Z2230 44)⟩,⟨⟨(R u71 Z313 71),(R u121 Z3029 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z3806,Z1032,Z1032⟩,(R u96 Z1628 96),Z2382⟩,⟨⟨Z529,Z3257,Z529,Z529⟩,⟨(R u120 Z1202 120),Z3922,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R (R u100 Z1846 100) u108 108),Z2545⟩,⟨⟨(R u7 Z700 7),Z3412,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1375,Z3998,Z1375,Z1375⟩,(R u71 Z2003 71),Z2688⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2843,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z919,Z3696,Z919,Z919⟩,⟨(R u96 Z1519 96),Z4118,(R u96 Z1519 96),(R u96 Z1519 96)⟩,Z2300⟩,⟨⟨(R u1 Z385 1),(R Z3103 u108 108),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1065 6),Z3858,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1656 1),Z2418⟩,⟨⟨Z574,(R u120 Z3295 120),Z574,Z574⟩,⟨(R u121 Z1252 121),Z3940,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1884,(R Z2589 u122 122)⟩,⟨⟨Z739,Z3486,Z739,Z739⟩,⟨Z1405,Z4016,Z1405,Z1405⟩,(R u57 Z2067 57),Z2722⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z2895 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z950,Z3738,Z950,Z950⟩,⟨(R Z1558 u32 32),Z4137,(R Z1558 u32 32),(R Z1558 u32 32)⟩,Z2333⟩,⟨⟨Z440,Z3178,Z440,Z440⟩,⟨(R u70 Z1103 70),Z3880,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1710,Z2465⟩,⟨⟨Z613,Z3318,Z613,Z613⟩,⟨(R Z1291 u58 58),(R Z3960 u107 107),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1925 6),Z2629⟩,⟨⟨(R u1 Z798 1),Z3546,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1421,Z4037,Z1421,Z1421⟩,Z2117,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z2923 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z987,Z3780,Z987,Z987⟩,⟨Z1579,Z4156,Z1579,Z1579⟩,Z2360⟩,⟨⟨Z477,Z3220,Z477,Z477⟩,⟨(R u71 Z1146 71),Z3902,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1760,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z653 6),Z3353,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1346 u59 59),Z3978,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1968 7),(R (R Z2672 u36 36) u56 56)⟩,⟨⟨Z847,Z3582,Z847,Z847⟩,⟨Z1457,Z4056,Z1457,Z1457⟩,(R Z2165 u108 108),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2824,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z3641,Z894,Z894⟩,⟨(R Z1502 u32 32),Z4082,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R u44 Z2239 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3050 u107 107),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,Z3820,Z1039,Z1039⟩,(R u96 Z1634 96),Z2390⟩,⟨⟨(R u44 Z542 44),(R Z3261 u125 125),(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u57 Z1220 57),Z3926,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R (R u100 Z1850 100) u108 108),Z2560⟩,⟨⟨(R u7 Z706 7),Z3425,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1383,Z4002,Z1383,Z1383⟩,Z2013,(R u120 (R u100 Z2692 100) 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2847,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z3712,Z928,Z928⟩,⟨Z1525,(R Z4123 u107 107),Z1525,Z1525⟩,Z2304⟩,⟨⟨(R u65 Z399 65),(R u57 Z3111 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z3862,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1670 65),(R Z2430 u107 107)⟩,⟨⟨(R Z578 u108 108),(R u120 (R u96 Z3299 96) 120),(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1260 121),Z3944,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1892,Z2594⟩,⟨⟨(R u96 Z768 96),Z3501,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1409,(R Z4022 u107 107),Z1409,Z1409⟩,(R u57 Z2076 57),Z2726⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2899 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z972,Z3756,Z972,Z972⟩,⟨(R u96 Z1564 96),Z4141,(R u96 Z1564 96),(R u96 Z1564 96)⟩,Z2337⟩,⟨⟨Z451,Z3182,Z451,Z451⟩,⟨(R u7 Z1116 7),Z3884,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1720 100),(R Z2482 u108 108)⟩,⟨⟨Z622,Z3323,Z622,Z622⟩,⟨(R Z1295 u58 58),Z3964,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1940 70),Z2641⟩,⟨⟨Z814,Z3551,Z814,Z814⟩,⟨Z1430,Z4041,Z1430,Z1430⟩,Z2124,Z2759⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u57 Z2927 57),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1001,Z3786,Z1001,Z1001⟩,⟨(R u96 Z1616 96),Z4161,(R u96 Z1616 96),(R u96 Z1616 96)⟩,Z2365⟩,⟨⟨Z493,(R Z3233 u59 59),Z493,Z493⟩,⟨(R u71 Z1153 71),Z3906,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1770 u36 36),Z2511⟩,⟨⟨(R u70 Z668 70),Z3373,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1356,Z3982,Z1356,Z1356⟩,(R u7 Z1976 7),(R u100 Z2676 100)⟩,⟨⟨Z858,Z3593,Z858,Z858⟩,⟨Z1466,Z4061,Z1466,Z1466⟩,(R (R Z2169 u108 108) u122 122),Z2788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z2794 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z872,Z3603,Z872,Z872⟩,⟨(R Z1478 u125 125),Z4068,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2181⟩,⟨⟨(R u71 Z302 71),(R u121 Z2938 121),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1013,Z3793,Z1013,Z1013⟩,(R u96 Z1621 96),Z2371⟩,⟨⟨Z506,Z3244,Z506,Z506⟩,⟨(R (R Z1187 u32 32) u56 56),Z3911,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R Z1798 u107 107),(R u121 Z2525 121)⟩,⟨⟨(R u70 Z677 70),Z3382,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1368,Z3987,Z1368,Z1368⟩,(R u71 Z1991 71),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2835 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,Z3663,Z900,Z900⟩,⟨(R u96 Z1511 96),Z4088,(R u96 Z1511 96),(R u96 Z1511 96)⟩,Z2280⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3074 u58 58) u59 59),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z3833,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u96 Z1639 96),Z2399⟩,⟨⟨Z556,Z3270,Z556,Z556⟩,⟨(R u57 Z1231 57),Z3933,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1866,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z723 71),Z3445,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1391,Z4009,Z1391,Z1391⟩,(R u120 (R u100 Z2043 100) 120),Z2704⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2887 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z3721,Z937,Z937⟩,⟨Z1546,(R Z4129 u107 107),Z1546,Z1546⟩,(R Z2325 u125 125)⟩,⟨⟨Z417,(R u57 Z3122 57),Z417,Z417⟩,⟨(R u70 Z1091 70),Z3873,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1681 65),(R u44 Z2436 44)⟩,⟨⟨Z596,(R u120 (R u96 Z3305 96) 120),Z596,Z596⟩,⟨Z1271,Z3949,Z1271,Z1271⟩,Z1905,Z2610⟩,⟨⟨(R u96 Z777 96),Z3515,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨(R u96 Z1414 96),Z4027,(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2086,Z2736⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z2904 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z977,Z3762,Z977,Z977⟩,⟨(R u96 Z1570 96),Z4147,(R u96 Z1570 96),(R u96 Z1570 96)⟩,Z2346⟩,⟨⟨Z460,(R (R Z3205 u122 122) u125 125),Z460,Z460⟩,⟨(R u7 Z1126 7),Z3891,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1727,(R Z2487 u108 108)⟩,⟨⟨(R u6 Z638 6),Z3333,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1318 u122 122),Z3969,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1949 70),Z2646⟩,⟨⟨(R u65 Z830 65),Z3569,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1442,Z4047,Z1442,Z1442⟩,Z2135,Z2771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,Z3611,Z878,Z878⟩,⟨Z1486,Z4072,Z1486,Z1486⟩,(R u44 Z2226 44)⟩,⟨⟨(R u71 Z310 71),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1027 u5 5),Z3801,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u96 Z1625 96),Z2379⟩,⟨⟨(R Z525 u107 107),Z3254,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u120 Z1196 120),(R Z3919 u107 107),(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u100 Z1832 100),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z694 7),Z3388,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1372,(R Z3995 u107 107),Z1372,Z1372⟩,(R u71 Z1999 71),(R u120 (R u100 Z2685 100) 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2839 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z3686,Z907,Z907⟩,⟨Z1516,Z4115,Z1516,Z1516⟩,Z2289⟩,⟨⟨(R u1 Z373 1),(R Z3100 u122 122),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,Z3840,Z1057,Z1057⟩,(R u1 Z1649 1),Z2411⟩,⟨⟨Z564,(R u120 Z3292 120),Z564,Z564⟩,⟨(R u121 Z1246 121),Z3937,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1880,Z2583⟩,⟨⟨(R u71 Z730 71),Z3477,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u96 Z1402 96),Z4013,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u120 Z2051 120),Z2713⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u120 Z2891 120),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z947,Z3733,Z947,Z947⟩,⟨Z1552,Z4133,Z1552,Z1552⟩,Z2329⟩,⟨⟨Z431,Z3172,Z431,Z431⟩,⟨(R u70 Z1099 70),Z3877,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1693,Z2459⟩,⟨⟨Z609,(R u96 Z3309 96),Z609,Z609⟩,⟨Z1277,Z3957,Z1277,Z1277⟩,(R u6 Z1915 6),(R Z2618 u59 59)⟩,⟨⟨Z787,Z3522,Z787,Z787⟩,⟨(R u96 Z1418 96),Z4032,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u121 Z2107 121),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2909 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z982,Z3775,Z982,Z982⟩,⟨Z1575,Z4152,Z1575,Z1575⟩,Z2357⟩,⟨⟨Z469,(R (R Z3209 u122 122) u125 125),Z469,Z469⟩,⟨(R u71 Z1139 71),Z3898,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1736,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z647 6),Z3341,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1322,Z3975,Z1322,Z1322⟩,Z1958,Z2656⟩,⟨⟨(R u65 Z837 65),Z3575,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1454,(R Z4053 u107 107),Z1454,Z1454⟩,Z2152,(R u120 Z2781 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2820,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,Z3632,Z886,Z886⟩,⟨Z1491,Z4079,Z1491,Z1491⟩,(R u44 Z2233 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z3036 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,Z3810,Z1034,Z1034⟩,(R u96 Z1629 96),Z2383⟩,⟨⟨(R u44 Z531 44),(R Z3258 u125 125),(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u120 (R u96 Z1204 96) 120),Z3923,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,(R (R u100 Z1847 100) u108 108),Z2548⟩,⟨⟨(R u7 Z701 7),Z3413,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1377,Z3999,Z1377,Z1377⟩,(R u71 Z2004 71),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2844,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z924,Z3701,Z924,Z924⟩,⟨(R u96 Z1520 96),Z4120,(R u96 Z1520 96),(R u96 Z1520 96)⟩,Z2301⟩,⟨⟨(R u1 Z386 1),(R (R Z3104 u108 108) u122 122),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1067 6),Z3859,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1658 1),Z2422⟩,⟨⟨(R Z575 u108 108),Z3296,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 Z1255 121),Z3941,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1886,(R Z2591 u122 122)⟩,⟨⟨Z746,Z3488,Z746,Z746⟩,⟨(R u96 Z1406 96),Z4017,(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R u57 Z2070 57),Z2723⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z2896 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z3739,Z951,Z951⟩,⟨(R u96 Z1561 96),Z4138,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2334⟩,⟨⟨Z443,(R Z3179 u58 58),Z443,Z443⟩,⟨Z1105,Z3881,Z1105,Z1105⟩,(R Z1715 u36 36),Z2470⟩,⟨⟨Z616,Z3319,Z616,Z616⟩,⟨(R Z1292 u58 58),Z3961,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1926,Z2632⟩,⟨⟨(R u1 Z802 1),Z3547,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1425,(R Z4038 u107 107),Z1425,Z1425⟩,(R u44 Z2119 44),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z2924 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,Z3782,Z998,Z998⟩,⟨Z1586,Z4157,Z1586,Z1586⟩,Z2361⟩,⟨⟨Z480,Z3221,Z480,Z480⟩,⟨(R u71 Z1148 71),Z3903,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1763,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z661 70),Z3355,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1347 u59 59),Z3979,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1971 7),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨Z849,Z3585,Z849,Z849⟩,⟨Z1459,Z4057,Z1459,Z1459⟩,(R (R Z2166 u108 108) u122 122),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2829 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z895,Z3642,Z895,Z895⟩,⟨(R Z1505 u32 32),Z4083,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R u44 Z2242 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3052,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z3823,Z1041,Z1041⟩,(R u96 Z1635 96),Z2392⟩,⟨⟨(R u44 Z543 44),(R Z3263 u125 125),(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1223 57),Z3927,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R u100 Z1851 100) u108 108),(R Z2562 u58 58)⟩,⟨⟨(R u71 Z714 71),Z3427,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1384,Z4003,Z1384,Z1384⟩,(R (R Z2034 u36 36) u56 56),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2849,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z3713,Z929,Z929⟩,⟨Z1526,(R Z4124 u107 107),Z1526,Z1526⟩,Z2306⟩,⟨⟨(R u65 Z403 65),(R u57 Z3112 57),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1076 6),Z3863,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1673 65),(R Z2431 u107 107)⟩,⟨⟨(R Z579 u108 108),(R u96 Z3300 96),(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1261 121),Z3945,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1895,Z2595⟩,⟨⟨Z769,Z3505,Z769,Z769⟩,⟨Z1410,Z4023,Z1410,Z1410⟩,(R u57 Z2078 57),Z2729⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2900 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z973,Z3757,Z973,Z973⟩,⟨(R u96 Z1565 96),Z4142,(R u96 Z1565 96),(R u96 Z1565 96)⟩,Z2339⟩,⟨⟨Z453,(R Z3183 u58 58),Z453,Z453⟩,⟨(R u7 Z1118 7),Z3885,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1721 100),(R Z2483 u108 108)⟩,⟨⟨Z625,Z3325,Z625,Z625⟩,⟨Z1301,Z3965,Z1301,Z1301⟩,(R u70 Z1941 70),Z2642⟩,⟨⟨(R u65 Z821 65),Z3563,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1431,Z4042,Z1431,Z1431⟩,Z2126,Z2760⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u57 Z2928 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z3787,Z1002,Z1002⟩,⟨(R u96 Z1617 96),Z4165,(R u96 Z1617 96),(R u96 Z1617 96)⟩,Z2366⟩,⟨⟨Z495,(R Z3234 u59 59),Z495,Z495⟩,⟨(R u71 Z1155 71),Z3907,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1773 100),(R u121 Z2516 121)⟩,⟨⟨(R u70 Z670 70),Z3375,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1360,Z3983,Z1360,Z1360⟩,(R u7 Z1977 7),Z2677⟩,⟨⟨Z860,Z3595,Z860,Z860⟩,⟨Z1468,Z4062,Z1468,Z1468⟩,(R u44 Z2174 44),(R u120 Z2790 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457890 ok2457890)
