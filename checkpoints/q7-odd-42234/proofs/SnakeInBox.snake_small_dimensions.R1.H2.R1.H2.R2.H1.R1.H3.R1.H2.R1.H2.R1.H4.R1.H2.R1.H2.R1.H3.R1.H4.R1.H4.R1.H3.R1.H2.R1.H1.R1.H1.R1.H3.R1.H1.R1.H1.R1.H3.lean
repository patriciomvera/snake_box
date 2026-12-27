import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s1859613 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3440961) (lf 286739) (lf 286739)) (node (lf 101716168335525) (lf 14630469704) (lf 101716168335525) (lf 101716168335525)) (lf 13356277955) (lf 57731273269289)) (node (node (lf 1712273) (lf 3252619) (lf 1712273) (lf 1712273)) (lf 62126769446957) (lf 100344827939109294114947140) (lf 139104396091621)) (node (node (lf 120409073901723) (lf 12885426183) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023577) (lf 6510272585) (lf 8523849851)) (node (node (lf 3422855203) (lf 119858042454056) (lf 3422855203) (lf 3422855203)) (lf 106115557138605) (lf 140202699579599) (lf 3260685))) (node (node (node (lf 172037) (lf 3211601) (lf 172037) (lf 172037)) (node (lf 10994736874783114616866) (lf 136353669906516) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377247941) (lf 136905372803301)) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (lf 3959840787) (lf 7449862223) (lf 62129856897103)) (node (node (lf 12684861595) (lf 16107044871) (lf 12684861595) (lf 12684861595)) (lf 136901614280873) (lf 1794139) (lf 14020088513050138345532)) (node (node (lf 55528357437477) (lf 12080382004) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956079) (lf 6778806307) (lf 3162395))) (node (node (node (lf 79791760533807327459983364) (lf 3408225) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7315234853) (lf 131956025983066) (lf 7315234853) (lf 7315234853)) (lf 1035945575395639430) (lf 131407546245291)) (node (node (lf 47832446984211) (lf 12482723845) (lf 47832446984211) (lf 47832446984211)) (lf 34638307680295) (lf 101553901283135817486237712) (lf 131407411994799)) (node (node (lf 6375596059) (lf 14630469649) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 51133398294557) (lf 17114587327)) (node (node (lf 30239321546787) (lf 126456051843126) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117047) (lf 130307766132933) (lf 3408169))) (node (node (node (lf 647215) (lf 3309933) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 139653278580836) (lf 4228243495) (lf 4228243495)) (lf 129206375243971) (lf 62129722662957)) (node (node (lf 3825410069) (lf 15435874309) (lf 3825410069) (lf 3825410069)) (lf 31339772813353) (lf 1531274456545656852) (lf 13577312605488510992464)) (node (node (lf 1318945) (lf 119856968712216) (lf 1318945) (lf 1318945)) (lf 68723839311925) (lf 1826911) (lf 3227907)) (node (node (lf 127005875298467) (lf 138550948364346) (lf 127005875298467) (lf 127005875298467)) (lf 11806208975238779502624) (lf 13208364209916567142438) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 6789194545579406164104) (lf 15704342600) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1630403) (lf 66527500738601)) (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (lf 91882494649641645491191824) (lf 14832738501) (lf 139104396091565)) (node (node (lf 1286173) (lf 14228185172) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 5839069209) (lf 8523833451)) (node (node (lf 6644097059) (lf 128654135607336) (lf 6644097059) (lf 6644097059)) (lf 9298023808194401697964) (lf 1144036915530088606) (lf 3211535))) (node (node (node (lf 1220741) (lf 3408215) (lf 1220741) (lf 1220741)) (node (lf 102816082649251) (lf 14362083414) (lf 102816082649251) (lf 102816082649251)) (lf 56629748359235) (lf 1080992019110461608)) (node (node (lf 117110136283283) (lf 3473791) (lf 117110136283283) (lf 117110136283283)) (lf 11363464596172608782356) (lf 16040714443) (lf 69826438324327)) (node (node (lf 14832378013) (lf 16912539772) (lf 14832378013) (lf 14832378013)) (lf 136901614182553) (lf 12765696389844770185290) (lf 16980353213)) (node (node (lf 88255274378863047984037892) (lf 131953475846196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705591) (lf 7181459523) (lf 3490079))) (node (node (node (lf 368669) (lf 3375461) (lf 368669) (lf 368669)) (node (lf 12684992683) (lf 15301640288) (lf 12684992683) (lf 12684992683)) (lf 4899528713) (lf 1071986469458493610)) (node (node (lf 100615985504407) (lf 589829) (lf 100615985504407) (lf 100615985504407)) (lf 11437233557518980268054) (lf 1745091) (lf 140203773452463)) (node (node (lf 86441664369572614550798358) (lf 15435874321) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103366643761306) (lf 68725987057749) (lf 17114800369)) (node (node (lf 56628540153895) (lf 138550679928886) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866543) (lf 129757943210148) (lf 3195179))) (node (node (node (lf 1695879) (lf 3375473) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 138553901154406) (lf 11879702695) (lf 11879702695)) (lf 129207314768067) (lf 68726792429613)) (node (node (lf 828750302635278472) (lf 16107044869) (lf 828750302635278472) (lf 828750302635278472)) (lf 35737953558553) (lf 120960574849172) (lf 13577312604388730732592)) (node (node (lf 35736342732825) (lf 128653061865496) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810909) (lf 53332690034719) (lf 3350935)) (node (node (lf 8486322024707295297670) (lf 117660629778496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12953575609) (lf 130857454854342) (lf 3522871)))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123400) (lf 17046683720) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55530505150531) (lf 62129453998121)) (node (node (lf 1220755) (lf 3219847) (lf 1220755) (lf 1220755)) (lf 3691421747) (lf 1695823) (lf 9298240007368015970476)) (node (node (lf 6241361947) (lf 14630838362) (lf 6241361947) (lf 6241361947)) (lf 136902151184567) (lf 8120868937) (lf 8255266875)) (node (node (lf 11476967587) (lf 139649252048936) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 53332689952801) (lf 3326223))) (node (node (node (lf 188423) (lf 3391835) (lf 188423) (lf 188423)) (node (lf 1053937981860438178) (lf 131955757547606) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687883331) (lf 59930565173291)) (node (node (lf 117110136348821) (lf 1106053) (lf 117110136348821) (lf 117110136348821)) (lf 103916265447573) (lf 8781650092566125297862) (lf 69826438291535)) (node (node (lf 8117414157133615939732) (lf 12885426193) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064487963) (lf 122610245001371) (lf 1720444884832075870)) (node (node (lf 125906229436579) (lf 102266795671606) (lf 125906229436579) (lf 125906229436579)) (lf 69823216672799) (lf 59930162520101) (lf 3178789))) (node (node (node (lf 1286277) (lf 3359079) (lf 1286277) (lf 1286277)) (node (lf 15906349229) (lf 16643981408) (lf 15906349229) (lf 15906349229)) (lf 1663051) (lf 62129722712165)) (node (node (lf 118209782210711) (lf 14362001413) (lf 118209782210711) (lf 118209782210711)) (lf 105015642742935) (lf 1761427) (lf 9372026984762365821102)) (node (node (lf 14966595743) (lf 92369177608216) (lf 14966595743) (lf 14966595743)) (lf 68723839311931) (lf 68725718556749) (lf 16980582593)) (node (node (lf 88859811084653856798556166) (lf 116560715481146) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7084410014100092207262) (lf 57731273482279) (lf 3457325))) (node (node (node (lf 927837191354318982) (lf 3482023) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819226791) (lf 138554169589866) (lf 12819226791) (lf 12819226791)) (lf 5167996997) (lf 139104396091627)) (node (node (lf 50031738724379) (lf 16912523388) (lf 50031738724379) (lf 50031738724379)) (lf 35737953542185) (lf 1540282755446259734) (lf 1007715)) (node (node (lf 87046200935750735069642768) (lf 139648178307096) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557187757) (lf 52232909938767) (lf 3547567)) (node (node (lf 31339370061861) (lf 126456722931776) (lf 31339370061861) (lf 31339370061861)) (lf 12953559201) (lf 1908841) (lf 3391803)))) (node (node (node (node (lf 1597603) (lf 3342667) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 125358553464916) (lf 58827831877675) (lf 58827831877675)) (lf 55531042086981) (lf 128108608659625)) (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 7449747535) (lf 69826572574827)) (node (node (lf 6241361941) (lf 15435874311) (lf 6241361941) (lf 6241361941)) (lf 106115288703145) (lf 6510157849) (lf 1711436586065690716)) (node (node (lf 29139809902627) (lf 12080185396) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956091) (lf 12986944728738600452128) (lf 3277077))) (node (node (node (lf 1237127) (lf 3342685) (lf 1237127) (lf 1237127)) (node (lf 7315234859) (lf 14630518874) (lf 7315234859) (lf 7315234859)) (lf 127008023044291) (lf 109412288176133265261609034)) (node (node (lf 1237015) (lf 11275378728) (lf 1237015) (lf 1237015)) (lf 101167217803412) (lf 62127843418185) (lf 140203907735787)) (node (node (lf 4228128799) (lf 14227767313) (lf 4228128799) (lf 4228128799)) (lf 94905178115550791936065562) (lf 68725987057755) (lf 1720444884026638398)) (node (node (lf 6641602578041397330052) (lf 117659958689846) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405495) (lf 13134568226422340206628) (lf 3326245))) (node (node (node (lf 1679517) (lf 3539303) (lf 1679517) (lf 1679517)) (node (lf 7449485359) (lf 128658162139236) (lf 7449485359) (lf 7449485359)) (lf 58829979639883) (lf 68726792478797)) (node (node (lf 7896026205551422750854) (lf 786437) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855785096552431766) (lf 1744981) (lf 62129856946225)) (node (node (lf 12819095703) (lf 105563317338136) (lf 12819095703) (lf 12819095703)) (lf 68723570860077) (lf 139103053766869) (lf 3162371)) (node (node (lf 100617059377319) (lf 125356808634426) (lf 100617059377319) (lf 100617059377319)) (lf 35738356260921) (lf 13208364209916567371846) (lf 3391797))) (node (node (node (lf 663569) (lf 3424627) (lf 663569) (lf 663569)) (node (lf 35737416622121) (lf 139654083887216) (lf 35737416622121) (lf 35737416622121)) (lf 6241787981) (lf 130307900350669)) (node (node (lf 10404368998033204142098) (lf 11274616839) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119913) (lf 6510272597) (lf 2039929)) (node (node (lf 864779649745617040) (lf 105564391079976) (lf 864779649745617040) (lf 864779649745617040)) (lf 103916399665309) (lf 69825364451359) (lf 3227913)) (node (node (lf 89464347790445215167578120) (lf 138551351017536) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 5033730115) (lf 57731273498665) (lf 3277119))))) (node (node (node (node (node (lf 548883) (lf 3473729) (lf 548883) (lf 548883)) (node (lf 128104447402149) (lf 786504) (lf 128104447402149) (lf 128104447402149)) (lf 13624713411) (lf 66528037642341)) (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (lf 62126769446953) (lf 13758980293) (lf 132507057823949)) (node (node (lf 981871590655615122) (lf 589831) (lf 981871590655615122) (lf 981871590655615122)) (lf 94300641436780481776779288) (lf 8120967255) (lf 8389615723)) (node (node (lf 6644080675) (lf 11275075624) (lf 6644080675) (lf 6644080675)) (lf 106115557138589) (lf 140202699579551) (lf 3293453))) (node (node (node (lf 303109) (lf 3342673) (lf 303109) (lf 303109)) (node (lf 102815948431523) (lf 138552693194836) (lf 102815948431523) (lf 102815948431523)) (lf 954875284410613892) (lf 132506789388457)) (node (node (lf 46732801187861) (lf 3383707) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 100949364644900102929465414) (lf 62129856897071)) (node (node (lf 14832345243) (lf 16107233392) (lf 14832345243) (lf 14832345243)) (lf 136901614280857) (lf 52233044189259) (lf 1711436585126035516)) (node (node (lf 55528894308389) (lf 125356405981236) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956063) (lf 7181492323) (lf 3195163))) (node (node (node (lf 6198790635083801870468) (lf 3490145) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7315365933) (lf 136354072559706) (lf 7315365933) (lf 7315365933)) (lf 44535120453701) (lf 130307900137643)) (node (node (lf 47832447049751) (lf 12483338298) (lf 47832447049751) (lf 47832447049751)) (lf 93694038668630720082395158) (lf 131955422757008) (lf 140203773485263)) (node (node (lf 4228112407) (lf 786449) (lf 4228112407) (lf 4228112407)) (lf 104466222637226) (lf 68725718605901) (lf 140203706269886)) (node (node (lf 56627600613411) (lf 128655075131446) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309487) (lf 130307766132901) (lf 3424553))) (node (node (node (lf 9961593105864873607174) (lf 3342701) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7449468967) (lf 128658296356966) (lf 7449468967) (lf 7449468967)) (lf 129207314784459) (lf 68727060930637)) (node (node (lf 720660063086346376) (lf 15436128358) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339772813337) (lf 14832804037) (lf 13577312605488510992432)) (node (node (lf 35736342749213) (lf 10201333784) (lf 35736342749213) (lf 35736342749213)) (lf 68723839311917) (lf 53332690034775) (lf 3260675)) (node (node (lf 6715398561535624495238) (lf 139650460008506) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11806208975238511067168) (lf 13208364209366475784230) (lf 3408183)))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034123428) (lf 16107044936) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1613893) (lf 57731139051561)) (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (lf 132504104607913) (lf 15906480325) (lf 139104127590605)) (node (node (lf 2214830107) (lf 14362001415) (lf 2214830107) (lf 2214830107)) (lf 136901614297269) (lf 6510256201) (lf 8523833435)) (node (node (lf 3422904355) (lf 131952670539816) (lf 3422904355) (lf 3422904355)) (lf 9298023808194401697948) (lf 53332690051153) (lf 3244303))) (node (node (node (lf 1351813) (lf 3424599) (lf 1351813) (lf 1351813)) (node (lf 129205167055019) (lf 125358687682646) (lf 129205167055019) (lf 129205167055019)) (lf 47834058006599) (lf 1117024664621465768)) (node (node (lf 99516339658901) (lf 3506559) (lf 99516339658901) (lf 99516339658901)) (lf 11363446580124630417428) (lf 14966972615) (lf 61030076833871)) (node (node (lf 12684861589) (lf 17046683655) (lf 12684861589) (lf 12684861589)) (lf 7084382990303170461848) (lf 12765696389844770185242) (lf 139104060407996)) (node (node (lf 88255274414894044026257412) (lf 136351522422836) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823216705583) (lf 7181459491) (lf 3178785))) (node (node (node (lf 630813) (lf 3391845) (lf 630813) (lf 630813)) (node (lf 15906218155) (lf 15435874400) (lf 15906218155) (lf 15906218155)) (lf 5436416069) (lf 129758144315562)) (node (node (lf 118208171548823) (lf 1089608) (lf 118208171548823) (lf 118208171548823)) (lf 11437260579666835849238) (lf 1745043) (lf 9372026984762366017742)) (node (node (lf 10805829787) (lf 15704342545) (lf 10805829787) (lf 10805829787)) (lf 104466155389082) (lf 53332555767837) (lf 17114800321)) (node (node (lf 56628540137507) (lf 139650191573046) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866527) (lf 127558718357668) (lf 3244331))) (node (node (node (lf 1433759) (lf 3408241) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 139653412798566) (lf 11745452199) (lf 11745452199)) (lf 981897982156300482) (lf 110016382146554406048989228)) (node (node (lf 828750302635262088) (lf 16107217008) (lf 828750302635262088) (lf 828750302635262088)) (lf 66524816023607) (lf 1761367) (lf 16175194349)) (node (node (lf 53330676293661) (lf 131951596797976) (lf 53330676293661) (lf 53330676293661)) (lf 95507501207548606221221916) (lf 69825498701911) (lf 3416479)) (node (node (lf 1384489) (lf 119859653066816) (lf 1384489) (lf 1384489)) (lf 12953575585) (lf 130857454854310) (lf 3178809)))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034107016) (lf 117661971955796) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042021443) (lf 66527500509225)) (node (node (lf 10403111059) (lf 3375485) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 5436465227) (lf 9298240007367613317292)) (node (node (lf 2214830101) (lf 786439) (lf 2214830101) (lf 2214830101)) (lf 101717107875993) (lf 5704851481) (lf 8255135803)) (node (node (lf 11476983971) (lf 100067638165556) (lf 11476983971) (lf 11476983971)) (lf 35738356244535) (lf 6510321745) (lf 3178773))) (node (node (node (lf 319495) (lf 3440987) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 136353804124246) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 61030076801099)) (node (node (lf 6641530511650192507012) (lf 1187973) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103915996881045) (lf 1712209) (lf 69826438291503)) (node (node (lf 1302559) (lf 12886089792) (lf 1302559) (lf 1302559)) (lf 94905178124558541550665770) (lf 1810525) (lf 1720444884832075838)) (node (node (lf 99517413531813) (lf 105565330604086) (lf 99517413531813) (lf 99517413531813)) (lf 96111964126363120197550110) (lf 55531981545509) (lf 3195173))) (node (node (node (lf 1417349) (lf 3408231) (lf 1417349) (lf 1417349)) (node (lf 3288719403) (lf 16912449632) (lf 3288719403) (lf 3288719403)) (lf 50033081294923) (lf 68727060930667)) (node (node (lf 6715326495144419672198) (lf 14362386518) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104465954168998) (lf 1794243) (lf 9372026984762097385646)) (node (node (lf 10671579287) (lf 98966247473176) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 68725718556701) (lf 16980517057)) (node (node (lf 88859811120685952352403462) (lf 117660227125306) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371810785588751483038) (lf 61029808365639) (lf 3178801))) (node (node (node (lf 139273) (lf 3539313) (lf 139273) (lf 139273)) (node (lf 16040452263) (lf 139653681234026) (lf 16040452263) (lf 16040452263)) (lf 6241755211) (lf 132507057873101)) (node (node (lf 50031738740763) (lf 17046741118) (lf 50031738740763) (lf 50031738740763)) (lf 35737953542169) (lf 14967038103) (lf 1007667)) (node (node (lf 106113677910169) (lf 98967321215016) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187741) (lf 69825364451415) (lf 3383707)) (node (node (lf 57727649128485) (lf 128655746220096) (lf 57727649128485) (lf 57727649128485)) (lf 7121298999747529801888) (lf 62129454243941) (lf 3440955)))) (node (node (node (node (lf 873787397950718084) (lf 3457357) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58827831894059) (lf 126458065109076) (lf 58827831894059) (lf 58827831894059)) (lf 97926090784102505085681668) (lf 136905372803303)) (node (node (lf 29138736029715) (lf 3473789) (lf 29138736029715) (lf 29138736029715)) (lf 3691405347) (lf 5302214727) (lf 62129856929871)) (node (node (lf 6241624093) (lf 15436144742) (lf 6241624093) (lf 6241624093)) (lf 106115288703129) (lf 8120967193) (lf 1711436586065690684)) (node (node (lf 55528088969251) (lf 116560312827956) (lf 55528088969251) (lf 55528088969251)) (lf 35738356211759) (lf 6913040483) (lf 3162391))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (node (lf 3288703013) (lf 125358956118106) (lf 3288703013) (lf 3288703013)) (lf 127008023109831) (lf 109412288176133265261609002)) (node (node (lf 30238247673875) (lf 12080021509) (lf 30238247673875) (lf 30238247673875)) (lf 103366241058964) (lf 62128917192781) (lf 132507192058031)) (node (node (lf 6375612447) (lf 14228267092) (lf 6375612447) (lf 6375612447)) (lf 94905178124557991190806554) (lf 53332555816989) (lf 14093884496544365527102)) (node (node (lf 8412490009117514285188) (lf 119858981978166) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405487) (lf 13134550210374361710628) (lf 3162407))) (node (node (node (lf 1679533) (lf 3391851) (lf 1679533) (lf 1679533)) (node (lf 3154468903) (lf 131956697071716) (lf 3154468903) (lf 3154468903)) (lf 58829979607107) (lf 68726792478765)) (node (node (lf 1253401) (lf 1089632) (lf 1253401) (lf 1253401)) (lf 104465886920854) (lf 6241820741) (lf 62129856913489)) (node (node (lf 14966579351) (lf 10201137176) (lf 14966579351) (lf 14966579351)) (lf 68723570860061) (lf 139103053717709) (lf 3187075)) (node (node (lf 127005875314855) (lf 126456320278586) (lf 127005875314855) (lf 127005875314855)) (lf 35738356162593) (lf 13208364209916567371814) (lf 3424565))) (node (node (node (lf 1187977) (lf 3473779) (lf 1187977) (lf 1187977)) (node (lf 62125695688745) (lf 138555109113976) (lf 62125695688745) (lf 62125695688745)) (lf 7315529805) (lf 130307900350637)) (node (node (lf 102815008792731) (lf 11275395112) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119897) (lf 5839167561) (lf 206716307046456)) (node (node (lf 1335331) (lf 11274879016) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 105784551419033653416149022) (lf 3178765)) (node (node (lf 89464347826474012186542088) (lf 139650862661696) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 6644342851) (lf 66528037642343) (lf 3350935))))) (node (node (node (node (node (lf 548899) (lf 3522881) (lf 548899) (lf 548899)) (node (lf 128104447402121) (lf 15301640264) (lf 128104447402121) (lf 128104447402121)) (lf 1614019) (lf 62129454227529)) (node (node (lf 1543675923) (lf 3408249) (lf 1543675923) (lf 1543675923)) (lf 91880723694654925561987088) (lf 14832738507) (lf 132507057823917)) (node (node (lf 981886983818403986) (lf 1105992) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288719541) (lf 6510272537) (lf 8389615707)) (node (node (lf 2886000675) (lf 125355600674856) (lf 2886000675) (lf 2886000675)) (lf 139100905971885) (lf 1144036915530088654) (lf 3326221))) (node (node (node (lf 565253) (lf 3424597) (lf 565253) (lf 565253)) (node (lf 129204227498147) (lf 139652204838996) (lf 129204227498147) (lf 129204227498147)) (lf 1026932878448541828) (lf 136904835899561)) (node (node (lf 83418980732527781374738436) (lf 3408255) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 29140480991253) (lf 13893198023) (lf 69826572574799)) (node (node (lf 10805813397) (lf 16643981319) (lf 10805813397) (lf 10805813397)) (lf 136902151184553) (lf 52233044189211) (lf 16980484317)) (node (node (lf 55528894341157) (lf 126455917625396) (lf 55528894341157) (lf 55528894341157)) (lf 34638576148527) (lf 6913024067) (lf 3244315))) (node (node (node (lf 684626317392527492) (lf 3514795) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90673421238059478307651620) (lf 138553095848026) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 4899528773) (lf 130857723322570)) (node (node (lf 84023517438318590189256710) (lf 12885426181) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11437260579666835947558) (lf 1761493) (lf 140203773485231)) (node (node (lf 6375596055) (lf 1187936) (lf 6375596055) (lf 6375596055)) (lf 104466222637210) (lf 68725718605853) (lf 17114833145)) (node (node (lf 30239724216359) (lf 131953610063926) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309471) (lf 130307497435301) (lf 3457321))) (node (node (node (lf 1302663) (lf 3285391) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 131956831289446) (lf 7449600047) (lf 7449600047)) (lf 129206509461699) (lf 68727060930605)) (node (node (lf 828750302635278484) (lf 15704342533) (lf 828750302635278484) (lf 828750302635278484)) (lf 66524279136309) (lf 14832803989) (lf 13577312605488510795824)) (node (node (lf 35736342749209) (lf 125354526933016) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311901) (lf 53332690034767) (lf 3293443)) (node (node (lf 8486285992611741450374) (lf 12885491776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11806208974138999439392) (lf 131407277777095) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 8560081976655523119240) (lf 16643981384) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 42336097181763) (lf 66528037642313)) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (lf 8855234388183685070992) (lf 15906611405) (lf 139104127590573)) (node (node (lf 1946378261) (lf 14362402902) (lf 1946378261) (lf 1946378261)) (lf 106115288719529) (lf 8120967253) (lf 8523833403)) (node (node (lf 6644129827) (lf 136350717116456) (lf 6644129827) (lf 6644129827)) (lf 9298023808194401632412) (lf 6510338129) (lf 3260687))) (node (node (node (lf 1613957) (lf 3211609) (lf 1613957) (lf 1613957)) (node (lf 129205167022243) (lf 126458199326806) (lf 129205167022243) (lf 129205167022243)) (lf 56630151028807) (lf 1925227)) (node (node (lf 117108525703317) (lf 3539327) (lf 117108525703317) (lf 117108525703317)) (lf 11363464594523139899412) (lf 16040714439) (lf 69826438324303)) (node (node (lf 14832345237) (lf 17046757502) (lf 14832345237) (lf 14832345237)) (lf 1531963) (lf 12765696388745191309338) (lf 2089087)) (node (node (lf 99517145063587) (lf 138550545711156) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705567) (lf 106993846205060452603936802) (lf 3211553))) (node (node (node (lf 630829) (lf 3424613) (lf 630829) (lf 630829)) (node (lf 12684992677) (lf 15704342624) (lf 12684992677) (lf 12684992677)) (lf 44535120437257) (lf 130857655943338)) (node (node (lf 118209782161559) (lf 14227767301) (lf 118209782161559) (lf 118209782161559)) (lf 11437260579116744491030) (lf 1794263) (lf 9372026984762366017710)) (node (node (lf 10805829783) (lf 16107044881) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 68725987057741) (lf 17114734785)) (node (node (lf 56628540203047) (lf 105565599039546) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833775) (lf 129757741613220) (lf 3260715))) (node (node (node (lf 1695903) (lf 3441009) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 131957099724906) (lf 12819226795) (lf 12819226795)) (lf 1053962173263995074) (lf 110016824868412175078228012)) (node (node (lf 1269787) (lf 16643981317) (lf 1269787) (lf 1269787)) (lf 31339772715033) (lf 6376054855) (lf 16175194345)) (node (node (lf 53330676293657) (lf 136349643374616) (lf 53330676293657) (lf 53330676293657)) (lf 95509714830349899919622172) (lf 69825498701903) (lf 3449251)) (node (node (lf 26940786663461) (lf 12885688384) (lf 26940786663461) (lf 26940786663461)) (lf 12953559225) (lf 127558852591782) (lf 3211577)))) (node (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (lf 55530505183301) (lf 132506789404901)) (node (node (lf 1237139) (lf 3391869) (lf 1237139) (lf 1237139)) (lf 3557187619) (lf 5436465223) (lf 1957999)) (node (node (lf 4093911069) (lf 1106016) (lf 4093911069) (lf 4093911069)) (lf 136901614297257) (lf 8120868889) (lf 2072701)) (node (node (lf 93469629776035) (lf 102266661453876) (lf 93469629776035) (lf 93469629776035)) (lf 35738356244527) (lf 6510321697) (lf 3195157))) (node (node (node (lf 581639) (lf 3490139) (lf 581639) (lf 581639)) (node (lf 3288703019) (lf 138552827412566) (lf 3288703019) (lf 3288703019)) (lf 98530627489893313900199942) (lf 61030076801067)) (node (node (lf 7822122132367603810436) (lf 10201636888) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103366442524836) (lf 62127843434569) (lf 110621361574202983892762670)) (node (node (lf 2214846491) (lf 589841) (lf 2214846491) (lf 2214846491)) (lf 94905178124558541550665754) (lf 53332555817045) (lf 1720444884831944766)) (node (node (lf 125906229469349) (lf 12214403126) (lf 125906229469349) (lf 125906229469349)) (lf 96114251527134608856825886) (lf 59930430971941) (lf 3227941))) (node (node (node (lf 1679493) (lf 3424615) (lf 1679493) (lf 1679493)) (node (lf 3288719399) (lf 17046683744) (lf 3288719399) (lf 3288719399)) (lf 58829040083011) (lf 62129722712109)) (node (node (lf 7895918115861830975622) (lf 14630469637) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104465954168982) (lf 1794195) (lf 1974385)) (node (node (lf 12819095707) (lf 100065759117336) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 105180088500219139439820828) (lf 16712081601)) (node (node (lf 100616656707747) (lf 119859250413626) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588483047582) (lf 61029808365607) (lf 3211569))) (node (node (node (lf 270353) (lf 3359091) (lf 270353) (lf 270353)) (node (lf 16040583343) (lf 136355548954736) (lf 16040583343) (lf 16040583343)) (lf 7315497035) (lf 132507057873069)) (node (node (lf 50031738707987) (lf 139271) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023605) (lf 14430036119) (lf 811059)) (node (node (lf 106113677893785) (lf 100066832859176) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472891) (lf 52232909938719) (lf 3178761)) (node (node (lf 57728185999397) (lf 131954281152576) (lf 57728185999397) (lf 57728185999397)) (lf 1597507) (lf 66527500755045) (lf 3522875)))) (node (node (node (node (lf 1089541) (lf 3457359) (lf 1089541) (lf 1089541)) (node (lf 58827831861283) (lf 128657088397396) (lf 58827831861283) (lf 58827831861283)) (lf 97926681079912863791333380) (lf 132506789404841)) (node (node (lf 46732801122323) (lf 3506557) (lf 46732801122323) (lf 46732801122323)) (lf 3691405331) (lf 7449731147) (lf 62129856929839)) (node (node (lf 10805813403) (lf 15704342535) (lf 10805813403) (lf 10805813403)) (lf 136902151184565) (lf 8120770585) (lf 1711436586065559612)) (node (node (lf 55528894275619) (lf 117659824472116) (lf 55528894275619) (lf 55528894275619)) (lf 35738356211743) (lf 7181475939) (lf 3211543))) (node (node (node (lf 1630343) (lf 3342687) (lf 1630343) (lf 1630343)) (node (lf 7315267629) (lf 126458467762266) (lf 7315267629) (lf 7315267629)) (lf 963883583311200390) (lf 109411845445267746617638954)) (node (node (lf 30238650343447) (lf 12080685108) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163456660) (lf 62128917192777) (lf 140203773485287)) (node (node (lf 2080595991) (lf 14362001425) (lf 2080595991) (lf 2080595991)) (lf 105016045559979) (lf 51133398294605) (lf 17114718431)) (node (node (lf 8412526040113757855876) (lf 12214599734) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691405471) (lf 13134568224772871192612) (lf 3227943))) (node (node (node (lf 918828892453732484) (lf 3441003) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4228243499) (lf 136354743648356) (lf 4228243499) (lf 4228243499)) (lf 12175328513094859710530) (lf 68727060930661)) (node (node (lf 18143619768341) (lf 15301640197) (lf 18143619768341) (lf 18143619768341)) (lf 1515577) (lf 6241820693) (lf 62129856716849)) (node (node (lf 14966841503) (lf 116558433779736) (lf 14966841503) (lf 14966841503)) (lf 35738221977645) (lf 139103053717661) (lf 3195139)) (node (node (lf 100617059360931) (lf 128655343566906) (lf 100617059360931) (lf 100617059360931)) (lf 11806208975238779568176) (lf 108202919607636519910162470) (lf 3473717))) (node (node (node (lf 1319057) (lf 3506547) (lf 1319057) (lf 1319057)) (node (lf 62126769446959) (lf 139654620758136) (lf 62126769446959) (lf 62126769446959)) (lf 6241755205) (lf 139104127639757)) (node (node (lf 120409073885339) (lf 12482723847) (lf 120409073885339) (lf 120409073885339)) (lf 35737953443865) (lf 8120885333) (lf 16712016057)) (node (node (lf 2617548835) (lf 116559507521576) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 140202699612367) (lf 3195149)) (node (node (lf 89464347826477860678582280) (lf 14227767368) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5033746499) (lf 62129454243913) (lf 3375425))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104447385737) (lf 15435874376) (lf 128104447385737) (lf 128104447385737)) (lf 13624729795) (lf 62129454227497)) (node (node (lf 1812111379) (lf 3424633) (lf 1812111379) (lf 1812111379)) (lf 91882494582086001678942224) (lf 15906480331) (lf 139104396091597)) (node (node (lf 981886983952621714) (lf 14227767303) (lf 981886983952621714) (lf 981886983952621714)) (lf 101717107974313) (lf 8120885321) (lf 8389615675)) (node (node (lf 3422871587) (lf 126455112319016) (lf 3422871587) (lf 3422871587)) (lf 139100905971869) (lf 1004422578034032798) (lf 3162383))) (node (node (node (lf 1122437) (lf 3359063) (lf 1122437) (lf 1122437)) (node (lf 129205167038635) (lf 119861129461846) (lf 129205167038635) (lf 129205167038635)) (lf 1630279) (lf 136905372803241)) (node (node (lf 99516071190675) (lf 3441023) (lf 99516071190675) (lf 99516071190675)) (lf 11363464596172608782372) (lf 14966972619) (lf 69826572574767)) (node (node (lf 12684894365) (lf 16644104312) (lf 12684894365) (lf 12684894365)) (lf 136902151184537) (lf 51133398212635) (lf 16980484285)) (node (node (lf 88253503491431971867082756) (lf 128654940913716) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 34638576148511) (lf 6913024035) (lf 3277083))) (node (node (node (lf 756683911430455428) (lf 3228003) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11611234469) (lf 139652607492186) (lf 11611234469) (lf 11611234469)) (lf 5436416071) (lf 130857723322538)) (node (node (lf 118207768879251) (lf 12885991488) (lf 118207768879251) (lf 118207768879251)) (lf 11437260579666835947542) (lf 1794261) (lf 140203773452495)) (node (node (lf 6375858207) (lf 15301640209) (lf 6375858207) (lf 6375858207)) (lf 855787295844155546) (lf 53332555767885) (lf 17114833137)) (node (node (lf 56628003282983) (lf 136351656640566) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866551) (lf 129757943210180) (lf 3162411))) (node (node (node (lf 1433735) (lf 3342703) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 136354877866086) (lf 11879702699) (lf 11879702699)) (lf 129207314800843) (lf 68726792429645)) (node (node (lf 828746454143238280) (lf 15704563818) (lf 828746454143238280) (lf 828746454143238280)) (lf 35737953558569) (lf 14295802005) (lf 13577312605488242360368)) (node (node (lf 53330676293663) (lf 126454038577176) (lf 53330676293663) (lf 53330676293663)) (lf 68723570810925) (lf 69825498701915) (lf 3326211)) (node (node (lf 8486322024707362447494) (lf 116561118134336) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12953575613) (lf 131407277777063) (lf 3473719)))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 8560118005452542083208) (lf 16912449608) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530236715075) (lf 66528037642281)) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320592) (lf 8707854109071898132676) (lf 8855504637150434525356)) (node (node (lf 4093878299) (lf 14630469639) (lf 4093878299) (lf 4093878299)) (lf 106115288719513) (lf 6510256153) (lf 8255266907)) (node (node (lf 11208532131) (lf 138549740404776) (lf 11208532131) (lf 11208532131)) (lf 9298023808193998979228) (lf 6510338081) (lf 3293455))) (node (node (node (lf 73735) (lf 3359067) (lf 73735) (lf 73735)) (node (lf 837765199746654370) (lf 128657222615126) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687899719) (lf 61030211084331)) (node (node (lf 117110136316053) (lf 1089543) (lf 117110136316053) (lf 117110136316053)) (lf 11363464596172608667668) (lf 16040845519) (lf 69826438324271)) (node (node (lf 14832607389) (lf 11274616849) (lf 14832607389) (lf 14832607389)) (lf 34638710399003) (lf 12765696389844702937114) (lf 69826438225983)) (node (node (lf 125905424130211) (lf 139650057355316) (lf 125905424130211) (lf 125905424130211)) (lf 69823216672815) (lf 1876069) (lf 3277089))) (node (node (node (lf 9887797121271134814212) (lf 3457381) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906218149) (lf 16107044960) (lf 15906218149) (lf 15906218149)) (lf 5436416009) (lf 1941613)) (node (node (lf 118209782145171) (lf 14228168788) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091751) (lf 1761475) (lf 8855513644349823500462)) (node (node (lf 12819112095) (lf 17046683665) (lf 12819112095) (lf 12819112095)) (lf 35738222026805) (lf 68725987057693) (lf 16980582641)) (node (node (lf 88858040197222780681601030) (lf 12482838586) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551833759) (lf 1892455) (lf 3309867))) (node (node (node (lf 1695919) (lf 3457393) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 136355146301546) (lf 16040452267) (lf 16040452267)) (lf 1679437) (lf 132507057873125)) (node (node (lf 50029725442067) (lf 16644087928) (lf 50029725442067) (lf 50029725442067)) (lf 66524279136297) (lf 5839052823) (lf 16175177961)) (node (node (lf 87045020344130017658339344) (lf 138548666662936) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557187765) (lf 69825498701855) (lf 3482023)) (node (node (lf 31339370061863) (lf 125357211287616) (lf 31339370061863) (lf 31339370061863)) (lf 12953559217) (lf 130857387475110) (lf 3359035)))) (node (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 32438613270563) (lf 14227865684) (lf 32438613270563) (lf 32438613270563)) (lf 55531042054213) (lf 136904835916005)) (node (node (lf 1269907) (lf 3416479) (lf 1269907) (lf 1269907)) (lf 3557187603) (lf 6376005711) (lf 62129856929895)) (node (node (lf 6241394717) (lf 15301640199) (lf 6241394717) (lf 6241394717)) (lf 136901614297241) (lf 8120967241) (lf 68726792364093)) (node (node (lf 1351717) (lf 105565196386356) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 53332555735073) (lf 3227925))) (node (node (node (lf 1122439) (lf 3277149) (lf 1122439) (lf 1122439)) (node (lf 3020251173) (lf 139652339056726) (lf 3020251173) (lf 3020251173)) (lf 98531217785703672605851654) (lf 61030076604459)) (node (node (lf 7822230220957683957892) (lf 11274616837) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103366442524820) (lf 62128917192783) (lf 132507192090855)) (node (node (lf 2214846487) (lf 1187912) (lf 2214846487) (lf 2214846487)) (lf 94905178124558541550600218) (lf 53332555817037) (lf 14093884496544365527102)) (node (node (lf 125906229502117) (lf 116560447045686) (lf 125906229502117) (lf 125906229502117)) (lf 96114251522628260181950494) (lf 13134568226422340206660) (lf 3309861))) (node (node (node (lf 1417373) (lf 3457383) (lf 1417373) (lf 1417373)) (node (lf 4228259887) (lf 126459138850916) (lf 4228259887) (lf 4228259887)) (lf 58829979623499) (lf 68726792478821)) (node (node (lf 7896026202252887867526) (lf 14630821978) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101167352037526) (lf 981902380739608722) (lf 62129856946257)) (node (node (lf 14966579355) (lf 102264782405656) (lf 14966579355) (lf 14966579355)) (lf 68723570860085) (lf 105181121531399715324264476) (lf 139654890127552)) (node (node (lf 127004935774371) (lf 12483035194) (lf 127004935774371) (lf 127004935774371)) (lf 1581121) (lf 56631493189671) (lf 3375413))) (node (node (node (lf 401425) (lf 3391859) (lf 401425) (lf 401425)) (node (lf 1450033) (lf 138554572243056) (lf 1450033) (lf 1450033)) (lf 5436448837) (lf 139104127639781)) (node (node (lf 10404224882845128286226) (lf 10201653272) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638497305) (lf 122060220711062) (lf 203417839222834)) (node (node (lf 864779649745649808) (lf 102265856147496) (lf 864779649745649808) (lf 864779649745649808)) (lf 103916399665325) (lf 69825364451407) (lf 3211529)) (node (node (lf 89464347826477860678582308) (lf 136352327729216) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 4765294659) (lf 57731273498697) (lf 3309885)))) (node (node (node (node (lf 73733) (lf 3178833) (lf 73733) (lf 73733)) (node (lf 10994520702001000833058) (lf 131955623329876) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377182403) (lf 136904835915945)) (node (node (lf 29139004497941) (lf 3539325) (lf 29139004497941) (lf 29139004497941)) (lf 3959840803) (lf 6375989319) (lf 69826572574823)) (node (node (lf 10537361557) (lf 15704580202) (lf 10537361557) (lf 10537361557)) (lf 101716973658265) (lf 12691900401952093700120) (lf 14020088513050138345532)) (node (node (lf 29140078370853) (lf 119858847760436) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956087) (lf 6778806339) (lf 3227927))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094009381) (lf 128657491050586) (lf 4094009381) (lf 4094009381)) (lf 1035941177349128326) (lf 109412288176133265261412394)) (node (node (lf 47832447000599) (lf 12214902838) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 101553310987325458780586000) (lf 131407411994831)) (node (node (lf 4228112411) (lf 14362484822) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 68725718605909) (lf 17114718399)) (node (node (lf 1368103) (lf 125356540198966) (lf 1368103) (lf 1368103)) (lf 140200686117051) (lf 13134568226422339960868) (lf 3375401))) (node (node (node (lf 385055) (lf 3457387) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 138553766936676) (lf 7449468971) (lf 7449468971)) (lf 129206509478091) (lf 62129722662989)) (node (node (lf 2214797335) (lf 15301910628) (lf 2214797335) (lf 2214797335)) (lf 35737953558581) (lf 51132995510293) (lf 62129722695729)) (node (node (lf 8191210140627843104918) (lf 117657945423896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738221977629) (lf 1135028616763637916) (lf 3219847)) (node (node (lf 127005338427555) (lf 131953878499386) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238779568160) (lf 13208337187768711561254) (lf 3522869))) (node (node (node (lf 1450129) (lf 3539315) (lf 1450129) (lf 1450129)) (node (lf 62125695672361) (lf 139654889193596) (lf 62125695672361) (lf 62125695672361)) (lf 7315628109) (lf 139104127639725)) (node (node (lf 102815008776339) (lf 12483354682) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023593) (lf 5839167513) (lf 16712007864)) (node (node (lf 2885984291) (lf 117659019165736) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 140202699612319) (lf 3244301)) (node (node (lf 89464347826477860678565896) (lf 14362001480) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 6644392003) (lf 62129454243881) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p1859613 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c3b4879096330d5c19a4b178d621cc258ac30b0dfd1a0e341805c8f8722243e14b1395aa21220aec15d04e20f4a588cb0f0e392b362b687388d1300940118acc8d0f1a1c3444b0f95221f6a586c69f1617166c2ec4b098b36177a583c59b0d3e17cc2ed4b0587720b52581c1db0bd52c061e3834495ff15ac39a483f8e622b5441f4afd84e201c257dc7d90ffd2be624c87308fb3225c3ec484b912e212a344c68900b91efe55587be910f0c9437f45e38d52178a3f0c7e111461ff23b6c76d110d1e8644787a095ef221c444880095eb1cd4250873295e7018c07c87890f4722443d14af18cba17cc5564aef86160b523e2c3510e391dbe3b787c495db1a3402e4aeb912e22523b5c76b112a1c72574cad50fad2b9e3b5885295cb159c39a4ae3860a0b52570c6950bd52b7e3b887de95bb221444b87d905552b6e19086fe95b317ec3ee4ad791062b5645188a095a714e438e4ad1885a1762566c59b0b751ef644087bc95970ccc3f7c7730fdd2b26011802105552046440881086eb0dd43ec4ac786160b5a562c7a70f9b21943e64ac185260d5c1534abb91462142557c4170b752ab62cd85b881bb0a4445088a70ee61db43eb87fd0fca0aa41ef80dd058d094e129821e954f172c2e4848b0d0a017242bc5cb0b92122c21144d5895a1352427c6c9095a01c2338c22d0c99190e2ce86510c75180e0eb861f0bd9135613a807089a71a5c5254083810629343848a550e06294c3a2870f155a28e2233c84b06eb225c44242eb92c602844d0422790e2215a07ec1970b99020e1758a530106134c52a80fd154e08b448a88db151104061e585830e85020e1758a53010603f4113894511b60404242855d00b904061758a5301fa020c321822d122a236c39581010996006a175c0fd045a245446d8374810703f4115822d128a245446d8083151203fc51c870b0e0a295452984d50c8a193c55086770ce229245278467068a0f2c1e383bf00e226f44f682eb0036132c301475f89f6280a301c70514a61c2c5538a548bf71dbc42742eb821228a41fa84c908120bac50b44fd817e0b1a180c1c905890bae1c886f30de2250c48988d90e821d142588a510966180c17583011106221444387730ed61db43f0884b10da0b1c16285b70b721ba4060817d08320a04558446791b6245407e822d01fe2a2404b801b1596119a26ac8db122a03f411680ff14721c14529870b14aa2a24041894515820f2c3a28345012e006c233c4c909f9020e07e822d122a236c0418a5306eb1c14233408389a6295407e833d069a08b4113894511b60dfc1ba837b08d201744f6846f1342251448a86450d2a2b0435c86bd0266293c52588db122a2a2451486f30de2250c48988d90e8a294418085fb05ea220c44287730ed621443ec85db0bb20a9c15481bf086610c40be84d50036020c04a800705b61d744de875f039a2a4a26ac1971286244c46c84c9080a285c2e680a3013a292400381a5155d134e07e822d122a236c3858467947203fe26a84d3003503f607e8349122a251407f8a5515762b04326864701fa236c2348a530e0a28e4233807115870f241a54abb81fe295407e83cb069511a61bf8aa08203251446d846908c228e43828a5306fe0df402e40ff81fa251446d870114a603fc1a4870114a60dfc56140ff8c962a841bf834881fb251448a88db01fa048407f8101154a2b0452a87011586294c550864a954b191c3268251090e017207fc0fd0242251446d8a3901fe1c1455d40fd812e251448a88db158e040407e8343154a191c3268aa108ce294c038870115892b1e5668a5111b6245437986f114721c2c3828a5514a62b2400d834307222a941e383bf0c8e26f44f6864f0ce219dc1758a4f1492180c3068883110a1dcc3b587e110960b1456385b895932b441a18aa515921932568ca390e162954567c3cb06852b3646d8915128a0d0c0aa8aa50c8e19342438ac900362b2c07e846700ba01c4127827103292b2e51c870b0e0a29543a28a529593251448a846908ca28e4038870b158b0f2452a4aa582aa251448a88db04ea01c436184a914aa192c380870b14a628e407e8aa081ff28e43828a530e1629543258945122a236c1a6812106ea0df41bd89ed00ba26842308ac501fe006c32386950d721af45278a4b154a1bcc37882f50bf61bec44188850ee61dac42887d90bb60a9c563c1bf032e0652562c09702052b0e4a288db0e021c2c5298a3906fa118c02e4ac18d8a1b0c0384abf8f122af6027875f0ef92aee5508a5295731a5c2ed4ab78eb6027455ac759000d2ace234864a9563001c557c04f0eb2223c3bd4aad899a131c27e4aab91461f82554c6030b712a9e3a284fc954b1d145284aa390a21762550c67f0cfa017254fc36f06892a761d487329537197454cc3610e352a5e20b8a02952b001c031875d11221e22549c78900c52a463b68898951f294450b8a8d8a22280a545c4030c892a2626784d100352a1e2fd86fa950b076c2f6460d8c061bea180c4eb0c1a245446d82dd05fe0c0417a898312c6268427e84c9099602bc00d8a83835a0ae2306c6fb0c1a280a540ca811452145c4ff4a818a06141c50145f58bea297453385f314e917d62fa8a570bf6296a2fac5f50c06299227eca8109fa284c2818a1689fb143427e8a289503288451984f914a1) (q (ReplayFast.packedGroup 6 0x9420e441b804a106a220c079097d010600f8040887f01e4260443d8e022a62146c31d0f21094e01e843c82f300f42204047807a10fa01bc037008d020604084c2816700a405940b5805202d205bc029016d01fe03f828c80fb01f40bc4043806e010a022c037008908d611a825289ab00f426a40d38072034a06ac03901a9035e01c80d683cf00ec0f341e38076078a06cc03901b1108e0168422851f01fc14741bd805606f20bbc07d02ed07a601d81e883cb00ec0f24425805a10920ddc02b037506e601581b8981b00a460647598b3616942d3800703521d6444787b0986f1bd414d81a70b7130d60b682f307bd30ce02d838e986314044fe4c2f887617ba616c8a10e65110e22186e097df187c37f40ff93fa03fc5f78a2090bf21c442f4889854e1f6e44487da984b15cc50a485b912e216a3c4c51713f91df63808c270d5a018c3c488910efa309432d8659009d30ae33c86450906171a443c5f10dfd03fe07f85f1110d19d6339867500b91e1e3c380629853092c1184b85885e2e12613c54f06d21c72612c71b0e320da41b3854d009d308e1d88c218ade1cd260fc09f06d20aa260ec11905511e0e027883b0f0503fe07f8bf71441306e3818c198ca61c6a5fbc9fd17df145c50b4b938a722852544c4bd17262d7207fc0ff17f50c365f786e081ff2a2419289fd061a26dc3a587550ea2289450f8a23142e12f407f899b05222fdc37f861f1435305e5b38b2f12752fde5fb8a19182b189437f4bf78e0219742cd88958dc221b443cc88910f21bda07fc74b144a1d445118701142e1d5450f83251212233c5fb8791035a286432e86e110d6225c44a87190a7203fc50a4a898d2a2424467874b0eaa289450f869f1436187c2f581d71511304e380871a9823166c50c475d8eba001a405c8911015303e3288a1c981b023c08f80b69817064c1a14c098e0a301e29c8718980b225c44a871a963f072c2d385da876b1a843518063163e0ed2601c6a90e613006116834297ff065c1534bf7836a1e42186c30d17ee2c125fec755143d2e463708851972221425fbcbf717f7284c4fe8501142d2fe62828a1697ef03345fac95d142e14644fe4bf392ba146c50b4bf18dc62fbe38d8bed95d621aa5f5c34b0686048455246858cee191a341c6850d052fa62dc85bf0b3e106a5f3c1db05a5215644488550bb52f963038b6897c72a743998be1873226ca5efc1e105b51a3e02c80570d1d2f765c98a9c97b7260c5278a5513ae0a0c1cc83dc97b315742ad805c97af0fb41f382d282bb13dc16a82d70e8205725eac4bd0d2e17f432986e097a70ae415a812b0169215e42b802d0b952f461738bcf85320e4c162487790ee1bda57ec03b15f92f36149829113612f260d18bc916fd2f2e2cd859d14c51e1e447878697932b641534b258bb22c942db4bc785260a9a27ec29109f92f1638186570e312d763808b5c97871c0438c4bc185061ba25dfc5f30b6d20964448824977b181438c8a910b712136444884c97672ecc454432b86561bfa5ddc6210dfd2ee6380865d161a2e6438c4bb78b461aa45bd4bb591321f9416347e9900e1fa25d9c2270bb12ec63848732975f166c32e8ab4975b1bcc3994ad795ae1cc25d5c86f10052ea62f98b0d16e61cd25d3cb730e612e961c882d29747185c2f5486f90e221ba5d0c3990e652e7e3288b9e89af005400c84d6973f16742dc493f8dea0b123c5c78b00c5210e422884292771c0c3298718926f24ec49f89450a0224da5cec64f0b912e6e38383570e391f1638387c497332aec4494b97913e2b7c153493b898a24ea5cac4bd0d3e1cc45c9c6e1114322845c8c8a310d12e3e05780ea971b2cbc38e4b8b965e1cc25c4c0cd062e03a25c3c697170b168c2ec4b8385220a9a5c0c0ed0a552dfe0d18aac927724ec4a24b7d83da1b8a5b3c70916cd24ee49d850b126d2dee0e485da95cf072437b85db15ce21da5bcc39f16562dde1628b75914e1f9644487e496e7229c5b8c88910a92dbe06680e896db07245b5c28303f92da614186e296cf1a643984b6587221cd25b1c34d0e55119e23385b896c307842f74ae587322b92402c8ad07be1dc63b8880496bf1aa42ec4b5d8ad61cc2548ca9110992d6e18582b496b312f43704b57897a1ba25aac6a90bb52d4e20a85b696a302fc5a7c393058d2d36327872a96971c0c32b871a8ebb22443ae4abf957e018a551c42f097a1b8443488a315452d2614882c6968f059c1ce83e2968b027c1544b43869e0f7a5a0c2f505260d3c153477b8ef6013a55ac4170b6d1d6e3ad8ab4967f0d8438e481581420aa210cc219043a14ac29480f101ea116c22b8ab08e6f0e6439b438b911e20521c4c38b00ae0e223b9c7010e3a224c3b988a115391aee35d81df0bd52cf659e8b3f12f6181c5024b3f8c2218144c24b3d94b6282c305898a96772cec503860b130d2cee2fb85f912f51c863908b1b912621d63b988750ded1f7e3ef8b1b0df52ce63858b2a966f075416b4b3583c20b5a599c3a915fd2cc638c8b2f95aa224a596c56b16570e7c39a482b911220aa413c8a3104d2c8e59188d90a022322594c3230dfd2c9e14181fe964b2aec4244b2391a2236426288cd0a162322590c6270ead0ece03183b3163f1e3443287f8963b10bc2ec4af9892e2be258dc77111191e461b782b48ed3) (ReplayFast.packedGroup 6 0x283266dc25904c607da3e6c7a50f4e1c843e68cdb044133a620b85be8d0f231c3438aa119c1339e34f89f0958b03e4562822099cb27bc65d86210d3e27d2671ca5b0d322962670c9f30d3227d266fc3270622255266ec6e30dc209ec6264cdb8b5221e266cc34f02ce0f7a66bc29306aa335605182a899a7004c007803a99a300fc0fe4ccf8f461f241108339010e03e2666c6150b91332e32f84bb0dc133260b785988fbf068c30487df178d331e0d185be991f22b43b888a50fa2229c3ed829307320d3c6474af384be2bca662c1c916f1330e3c788ac9983185c310854b94961a7c52745478a96151c55e4cbf85f232ae1498caa997b1bec30989fc87f70fec20e4cbb93de185c4f84cb98a1627924a4c94912322afa65ac5c9196a27b265bc5a90fe932d60cb8b4095af2b5c37d4cb38b96171c12781b899630a0c1ee4caf861e32b606682d499570d4c654c19f054d329e1418890994b279418889b4994729b425e8a089943185c3108c93097a299264fc1e30032063c42b475f993e1d7c50b4c9f89f230c264ecaff186a326e3b888ac99332c341d482e103922dd462a4c978c42172264ac28305e20f72649c617140d32461708300991f0aa419a8c3507be042c043813501f202943cb87a4991b0ea41634c8b8b461aa43fa8c89914a1cc2643c4ad04a5321630b85e899070a0c5ab4c8184f61b9a63fc3ad07562afa63ec0a50ec21e6263dc0f5156131e65248a2b0ac628ea3f0c2830fc131de14987f498cf319c07b4c758e421e92639c70d0e26291a638cb0d18df1fd44524c6d8b361fd2635c99f0ac62672634ca2f0d7a28b2574c39911622ba439a4c678f462a4a632c80708b9318e63182ff05ea25ca631c97905f2265a177cc6305de0be44c94c6392e60b944ba4c61865e14aa62fcc5d177122c61a788b098bb1c3438589d498b71c345dc4c5798ae316451c8573145131662b3856b144d315e52a8a370ac6291a62ac2990589314e5288539148531461c9835107b9313e1168bea989b12ec25b8abe989702c41c182b69893270c32b89be988f260c28b897a988b295429c8a46988710842e64c4184de09cc0ca4c3f83be17ba61ec16d0b3130ee3828703147d2d562d18b5497c3293429c8a3e97732f845dc4c3987320ea44d94be18e6a2c345f04c3794e6195c5304bc98d2e18e25decbcb0cae16da5dcc9cd165626c2488c91114da195c52d4baf92aa14644da4b0d87521cd2496c9d7139e14644ab492992e22954493c519142116260158029057116162c4806d0b09248e383870113c514760ad80d489a7134c49185170a3a258a491ca030a36256a269ca5112da1464506407b89a6293201bc07b006d247e48f897505d2254248fc2fd05ce2552488c6530cba296247dc8fb1222197448dca490a7228ea48ac961017e26ea486ca270a7228a2440c9091102243438c491191f6243638d8357134214e44cf49098e0a1c1c4ea4905908a140c43848ff80e614e442248d7802a235a47dc70717361c6432e89a291ef0d5c383865d11ce2c3c38d488f8322223a478c953062e264a473c1a31581238e2f9898691af02a4459c2b9056e09340dd488191022754382871891630a4c17881a3054d228e1c982e707b9225e322824b0c9922460b682fd07c9223e12381b88fc30a641c982e703920b143f083dc9103275c29c89d490ff0684556487d852230da43dc5f9179121de2f98b0c803723ac00d487191a621da432c8cf10e1211e4788864908b236c423483b91de211241ac8f3107520c64738834905f232c418481d916a20ba40dc8e31039205e45c881a8ff7230c40b407391ae1fea038c8b300e100de01380368087009c0214045804e0112020c073005e0102038c8b100e1004e009807080230044038400f801e01c200dc923003521de486801a90e3242400d48659252006a423c91500352116493801a907724b400d4835923e006a418c905003520be47b801a903b246c00d481b91f6006a40bc8ff00351fee488801a80cf019c00d406580ca006a01ec03d003500ee01d801a80d301a400d40398072006a027c7fb009d001e3fd80068f731fec3dc40639076018a3b1c83b0ec51dfe432877e8ecb21943b2476190ca1d822d6c8810b591c8644087208f6b22043da479f91021e7a3cbc8810f2d1de64408778900f224440b47c991221f223d9c8910f651e5644887948f8f223c3e347bb911e1eea3cdc88f0f351fd644b88768fe3225c41847d1912e1fc23d4c8a3105d1e3e40387f4829321140a4478d908a20d2251c871094512064388480848b21c412246f790fe1bda3c2c87d0ded1e0643d86f68b5b211c2d644a3903a128a240c81b090109163e8824482931ea40a440638f1e018a3bfc78d00c5013e3c2804e8ecf1dfc02747658f02013a003c767000d1d8e3b280068ec31d8c00347218ec2001a388c7030e410866388821896ff17cc5dc40dd85c603721dac69f07692cce32e8bbc964b166c5924a9d8bfa2eba3acc0230eb11cde3868736909f1c3459945e38b46178a261c5f916fd130601e884e818b00c4062428980ee0a22143c077050d05be03a816e82e301d40b840a58042029225fc70d15390a1603b82848357008c0d541a78046069a0d4c0230351074601981d0839f00cc0e741d38066074a21ac035086910de01a8436883b))) (q (q (ReplayFast.packedGroup 6 0x25642b3815d187226cc17082c7058a326465581bf13e200dc4f284bd0c220d540d181ed19762b84373435581720a4c1558bc7013202141aa80e3014a05843cc85990a6e1d920aec56716e21f6c3a883170dfe17c4343803713ca12f437386e11a0e193c04c815d055a0d343be8ce58a661caa3bec4bd0ef905762f88317034607b465d85e1085e109c4f480cd02b924ce2cd88788d0f0c5c37f893319ca068c01b89e5097a341c04c80ad055a1a1c1a6872b0a661df628085990efa27a2683c0e7019a340628089e8996f1f443868293124223a44fa8399069e0bc41ef83dd05522f1c19a8333195605ac13c8087033202943c987c70eb632dc1104cfd8e1a33f41cc85070e6933f61978751098a32d64f48b6f8a022792572c70d14822b944fa4b4587321cd2547c32f0ea22a3c45687711a5a1d4a565c50513d12a3e17b874f0ea22a3c38682930e6a1ccc57a85670ade243c4a089eb14820d3c6968d3b0d4e20043bf87db0f4e2d14154809b01f12a3e3a8878987321d4a3bec16116dd1d4e28c89e486a70a4c1a9877c8d03131451a462f946a140450744378a32283a197c32f086e288467e8a50886f0cbc21b8a508c2719bc2e3432f865e1c34340891311b2250c4c182f90c2614842638a171a0e18bc1d683ab1a01184e3868acb0c251a062868d2f0f110cbe19788a70fb61db45478a531306294417c86fb0be218243078a49149e1a043a98cb499d7223c3254cbd911e1722547c32f151e32f46758a20997b229c3b68d3305f2143465e4a8f951e10da69ec53b1a7934b61cc8d13869e30d2547ca8f197f145c5074a8f988e0cbc453876d05f21bec28b860f0c1217c43ed8a0b140a1a042e48197168234b2441c70d05e2323a197ca8f1a26294c1978827898e141e2628c56865f29444c182f91286236448984d90e1a1cd439883ad07560e644f68753149e183c352869f0df634443c58885110620443ec87f1104e32fc26984c7098a28e45148507065e307469ec0f10a550cbe3ca8293157a000c154832f0a5611cc2974d13951e34f421bc4c51a25000e0528003010a10dc2784d4385261f643f882ad014a000c07a845d0a5d35063f8852e99933134664416f82de34fe3bf87ae9a7b34bc5474d3b85260d3c61a83350fa21ffa698c4c7148530761498c1c951f34c45474caf87220ea41cc89bd195e27b269cc6770e5530761aa8c1c9a6f11fc55e4d358f9208825a2c29306aa2d12699c50d12f934c667e87889a5b27943a98a0a9a470d6438d8239066534461d683ab1525323614c8c8c97270d4456bc16d07bd248e2a48b928fbf28e44a188d912260a4c1ab832d124622045cd864f08fe15143b384c518ae1cd445388a510f21f4419a85c901ea185c39085a51495184e51c829306ae0cb44918a510fbe29243098b9b1a221f5c3f78ad69a230d5c1498bc7032e0cb44408b9b0c9e34b444288830fa22b5e56a83350a4a1cd2565ca511a4629443098357178e06640cb8293055232ac52887df149228e41d583ad12862364489832d11022e6c327847f0a8a2af43c18a930f9e21842bb8d311596344465b866b0c1e1a9456b4d31910a34b669686fa95971f445654d2f898a2a02696c5f10b9134ae29c856717362cbc39a48f588ba206402788f5000d34a609e808b01f1349e0e485e09a4b04fc6874acb810e0ce43fa825d1a2d20de149835717361c6c23f8acb0aaa044408c833505521f6c3f945558aaa1d9441b461391321db43094d2395be22343094d2180be088268fc2ad010e029260fcc27161e307a579c56d0ade0a4c1ab8d1f1132224c3ed87ef15aa0aa419a83330e66026c5794d1f8ada15bc149835717361c6c2a68acb157a1e0c54988611a3e1ccc45388a50fb61f4468783349a3f0a4c1ab86af04be1a9c199866b0fe61f6c4734acb85262b2a3c4c789144134762b58d1b898a25fa68cca910e35344e6898a328efb067c15645ad86ae1f6c5e3819911ce0a4c1548cab15920eac1d68b9b184e1c6c2a68d0f0eca1d9c3bd87990f8e1e1c052800310f2345c19c878f115a1cc458b877d0b5911561d583ad05260d5c2b6872f0f162a4c3908abd199e115432c85a90c71345e31882209a2b133450944d381b6134a689c501141934465e38cab03322ac2687c29319560aa43b280870f4e03e2686c29306ae1a9c359825f149e292c199861b0fe61e3c3ed889f178e239c38d8197173a292231ac2931132224c3ed88790fde0cd4199818d0c6a0884024819f01f2342e04e82ac9a130a4c1ab877f0f0e1e9c6848b9b0e3615442a9877b159732ac11c8acb0fad3426149889911261f6c3f78d05066918be4c1829306ae294417c8d07110a220c57587d115aa1c6c19987330c9e18bc10a86950c8e2932683ca511306184e37d8613140534161498cd70552027407c4d03844e1e02680c2f905260d5c442888315d61f643e88b9b0e3632fc5e38cd7055211fc0cc809d0ef61d9c39088750f421f1c2d480f919ff088419c4cfd8a1a33aa67dc9a90d3e269267cc9a70d3226a267bc5a10b3e1d7241ec6a9149915ee178834f07321c3414987d70fb21fbc56a87ff066a0ccc399873507be050412f84a102161e1c3b487ab107a05c427f857a99eb293c34c8a4c99e7321421c885699e3064c1174cef93f60e4c4e54ced90ea21242dc4ceb8a16) (ReplayFast.packedGroup 6 0xd4e3868d2b13ce0bc46478aff06a501363868d2b06ae013422a856f0ada15ac2a385491736224c56a873303eb0fec0fa829311261fbc199825f00c61dfc3e787a70c69151e02684550ad61c34695835288ab0d5c38682930e6a229c45288ab0fb62bac3e8884319262e6c613871b066a0ccc69189010a9a1524491864f042a1d9c50f87970ca6197450e8a191566192c2318217032e347a10bc4230b9901363868d2b06ae0a4c10b8735009a15240f8843f961e2e6a026c2f7009a1c341498c1f1a5623344838af2842f0bdc0268293183e0d5c45388a50fb62bac3e88c9303e22b046558b9b0e360cd41998a1f0332153432987831a1e1f3c69040038732000c54741f185ee2052001c7550006159c2b5821706a607d40f883fb921e133448541f59282133449e41f18ace15ac0fa829306ae2e6c44c87db11261fbc44d885f10de1cbc1fd81f1087e199413f858d0dc910fe1498b9b11261fbc3868357075a028c2b68d110f46159c04e80f9067222643ed8c931136217c22a818d10f107d63438a4083e30ab40fa81f10b1a142c3738a0a87f70a4c1ab8c930ace1c3456082a91956335c0cc809d08a90d4e68a8a14842f152468a892283df2c3c154404d8a1e24e2001c3a906ae1e2466f81ef113a210c48080030a7224c4386889315aa1cc414988990fb6324c44e88430f521fbc1cc83ab075a085c2858d3d10f214a42a388c507fe18cc0268c651a21085e38687310fb60e641d583ad0526287c5b386a519f9000e49881ef113a210c480870d11262b5439887ef113220ac3ed87c307320eac1d483ad06ae0a4c1fd8049009a067c1a985ad0006027428588c51a221da43c5816f0f46208c3bc87bd0b3203e4020843f06721a7c13f86db042e074c0fc400387320eac1d68a1f142a1a9434f8d110ed205bc3ca88130b32133425e8003142516b61d583ad0a92248c50f86a50d3e34443b4879510261334509850100050fee0f7889d10862404386889315aa1cc4149835711321f6c64985ad186232ec02580a3055a068c28583fb118a34421fdc825101621e41fd84e099771c34398829306ae1f6c649839907560eb42858547918a151c5054c31942a13346188a128b5b153c2d64931920e142c48149019272152468d48c58d4a282a2d6c54d0a9231fc3528a1e83df0eac1d683570e1a2e6c613871b0a9a152429c88cd1272241c50f86650cba313463f8a190d4a1cc445388a916e216b443788870dfe1b9c30b89fd03de286c21685e08f130ea41ab870d05260bdc3c4889911261f6c56a88e705521cc405089b7143e2864188869f196e286a3c4c70d05260bdc60f83ab06ae2e6c38d854d0a9214e44668939120e287c329866518fe1e0c35287cf0e62229c45287db0fa22b046928cf28063057438a832f00621d5c41387889107131c62b478989b21c343c488830e1a0a4c1d683ab073230e446289311202256418b86ff0be2188430d89ef13e227942cd8bb30f0e2c6c65d4bb38d6210b45d98b168f1313643868789110734ac39a8883098e27aa018c8270061332613f86650dc5324e0108023055900c60ae84c7006222945758d0517352436262890c91f71404500403182ba131c47d80350062243c262853912162e6c44c882b09e123ee649870d0e621a9439a83ab075a2d9c197815d098e23ec1eb83570526332444c8893113a1f6c3f787a9108634146838d1b19fb34443e488071a6633f40b74d338b3212ec43c852907fe117268dc07900ea1662683c4c5140214045134d058a721314500890d8a022432664c70d065a2e6c61388810a9a14e433288d5128231fa649c32f0eaa13144a6ccc9146123ee3aa82f7129a23ec64988a515d62e6c26285051219324e17b88f70e1a1cc434f8c92994b14e45cd48fb87ae1c3419686fd194a229c45287db15d62b0444088fb173b065c5ce4ca58e1a2c3428c8ca4989b01e46264cfd80920a4c089810b055a33ce19c81990441333e2808a04999314045054cbb86ae2e6c613871b0a9a19a43bd4cb78c2e1bfa649c5190dfe324c502494d8a32282a0aec15d129a32664be8c958a1625ea572c0e701d204940bb4ae1898e26024a6c15d12f608662808d1a82bb0cbc0ae82190efa288a474c3170dfd1f3625e869f0dc11df62858a0e84331c3414987510e9e1df410c8a8f07320d3c178828307ba20043ff87fd0fb61f4456a82a9178e32ac19a87350e662bd408681990282159c3538699121e25046678a9284331c341498a1f14822484474894d13ea2b942b3853507320d3c4528ae90fa21fc452d8333043214a410a8a6d08a219dc325477d8a421df445388a5115a1f443b887cd0a6e2a3a562c80f0869151e549877f0a8e1ebc66447cd8fb61c341498a1f124223a44fa8399069e0bc466c83dd05522f1c19a8333195609e404381990f9a34123bec5210e1a0a4c3be8ae10ade2a3c1cc834f05e20a0c39983dd0d4e1a6440087ff0fb61f4465582a9178e0cd41998087021a06645624ae18e1a1cd41cc8a8f9972279a3bec70d13ea0e6457f8687899a28c2340c61719e518be280868082bb131c0ae84c50c5d057626c832f0ea21d3c5478cfd114e229445687db0ee232dc0ae853787320d561a78c9482bb13643a8874f114a229c3ed88ad0ee232dc4558843115221bc3f2870d05260cb44f588c51262)) (q (ReplayFast.packedGroup 6 0x34362cf85a10eb5342e28788ce9a131c0434f8bf09a0f142c46d48a38506228a682c42f170d33fe19188b499fb03ac0738cf3829a05da66fc74511e5335e27c88ce997b10642098ab0997705440bb4caf8cf619e402e4cab8392169416480c10e41324e1918c8f815e0ada632c43108662a5237bc385070e0172261c7e90ded0ed614885f30b36130c43d81c910920d8455d8aab0bb60b240a1c2c502860ed2618c3510fc1061612d8185043d307e1a2834904da30a25edc1b50b912ed61b082f103462bca5cfc39f05222ed421e4b7f8c0e167434c85b716fb2f94592c84b10d50fee22083fb10412bfe1b2816907c92be61638ae1073a1e1a579c84d0fb616e4576c6f5054d2516238841a908b020c38989d68faf1f5c2db48138e0e203e04189d690172514008800f1089136e2d0829510f1111e1b386690e35110e2d082950fe90a16380865d0b3617cc34f82850e661cc40a38af3088617645928b7f10a62dc4012847d10962bac4368aad0e361e24370811b047e1dec57c858b12261e1a221c69f0e020a1439885f30b361974221849f088e21b4435884d15d616dc38c83f709b6203c276843489b711f440584db0835128e18582d2888f1c0434f82850e62127c22180350e662bcc0a385f30b3619743c486e10f0e1da440f8813088e16dc2fd889b0e3211e42c58440888f127c1fb8477086a15ac22042858d3e17cc2cd87010cba229c45288a9109a2dc4575886f155a16dc3448b0709461c6438d87890dc608fc0be847d04aa046c55e87830faa1edc142843d034d110e34f85f30b361c0432e84470e62229c454884d10de110c2db4447885e1a7c57f869f0be6197457684470dc12bb601a869f0be6166c380865d10da21ac434884d15d62b5455685b70d121c6438d8733047e105408d8af3157a2bb257fc5f30f1224f4436884d153a131449c4af38d3e17cc32e826104ae2c1c42886e28f230c6c3c840d382a6034a576c49f15d3051c5494ae1858e09841644adf81360a5c1544ab98b462ae255bc6090df52ace0088013007115de2bb8b1692631adc2f5490f805200b427449018ae628aa1bac375055123160bf8237044120de0c181a8902b197437047eb91261ea4294478f8f1e227a2b7c3990add1f7e30381a3173d1f5e2fd87808f1301e403b86e68db71a2c57646878b461fd231ac52f0a5203d4078853d156116b655b877a8af7106432f8cc68adf0d3c658456d8c361bfa2aac6630e31118e2a7835b0e3905060a089a11332118c28584c51335151e1ac85278cca1c6a251cb070cba2df455644638a02267222ac2fd02da0f8a215c1c918a9070e2d381c30bb50fee4058abd03422fa2197c39915ad07d62808a3683e3131451b41418006013652a804d00c328942858a10809b131451b8501142100c604280c480070a4c386832f0006244c46c8943130600c45298357009a1d544f6839905e2018450b81f50e6a2bd43998d0d03e20fec44c8893113e1f6c3f7877119ae0cd41ef81411a7e05c21fdc70d12860bc41ab891317361c6c29f864f0af622c45608a49032e325a0fac2f106ae0a4c45388a5115a1f6c57587d10ee2335c5cd833507be14fc2a881351a1d018641384d905e20e644a188d90e1a1cd457488a7114a29243ed8aeb158232ac41b8197033214843ef404d80060cbc0188a5306ae260c4a188d912261c341498757149e01340308a1707f61cd457a87330d4e07c44b183270856226444987db0fde0cd40a08a9310f207d45248cc10dfd10ae34c8a4d0d2a0d5c386871b0c9e19745248647198232f20f8c35705260bdc0f887d715be1fbc44f83351736050429f8d0887f7285c1ab894311b20a4c45388a50fb62bac3e88b9b0e360cd41998d230a7e15442a9864f0ca6197410a8a390eca1e0c5268a490f4e1f3c559864b08c6085c0cb82ad013a03e443c805f031b063468b4061904e13641ab894311b2244c38682930e6a229c45287db15d61f445cd871b1a460cd4199864f0cc6194c32e81110aaa1d9c3c1804f14921dec07a87970f9e206443c818d04421d6c03085a51496185c2e4819715820bdc6a1404d8006013450b835312c632bc3af8a2886a7144c50141f58346342c67b404d904e01320aec6630dc10136197800300621d5c1d489bd06220eac5278a5306ae260c4a188d912261c34149804d114a22a457587d117361c6c33186650ca619745248a030c221bfc66086171496131c51c84c50a8a28a463f877b085612d45d987c70946169c2938cfe809b0d5c4c1894312261c34149873116ce1a9468888071406184437f8cc11492068c32e871b1132224c42687db0f52331c156840b081e105404c84e908ba14cc2638529147100c64c1894312261c34149832d0ea21d3c4f68a4f07320d3c1788bdb10021ffc3fe87db0fa22b546558bc7066a0ccc39a8af50e6606640a0825f15261a6469a400380063264001815d0e1a00c46958ae080630cbc00188f9125e057437c870d075a0ea41d5839912ea25e418887551316013468e86ff006217c45cd88991136224c3ed886f15aa1cc4352869f0f0e261c3e987eb0c2e0c0c4bd8985158212f432e81a5050a1ba2026c0030a3225ea018c53915c1000e0ae8357065e1c341498031000634ac026875506a615245cd88930fde2b5419a873515fe2bd4399814103e9) (ReplayFast.packedGroup 6 0x1b0468d47fb8e361bc42dc477582a6035235cc35d034a0aba04fc369013e0aba324c1e504e6354a028c6a9176100a613b83dc804f0144014802719f915fe37987308afb1c2c2b9873480ab1d4402a45318b4a169c390413b827204ec39a430f861e0334582451b84e20792130c28306c22fc20c3c3dd0e3601ce57587fe80a71c1c38d402b84c200aa016c18702fa0a9a015c25507b900760428ab080370024005800d003622f445f801d05321fec03988470de6014c48788c7005200ac01688f3073e236c15c82bb11fe0d3438e8899113e1db43b8851b07be23bc0b68cfe805b0024005800d003622f445f801d05321fec039884711fe00b2039c029005601c61bd82ba805b236c004800d0016014c00d88bd121e231c014802b005a226444f876d0ee2146c47782b905760c84191834d00e500b600e86f3003622f4014802b0e3a0d3415d401d803622f448788c7117e00b4014800d00160024015801d07220e4c1cf87fb11e60aec1a6837b108e23fc298872300e2193c2e688de8a63006c45e8009001a002c45f890f118e0074014802b0576236c1a682b9073e23cc0298899113e1db43b8851b11de0c841918073902e207444882831a4101c61a6800d0016002438e872316662d2c382864f11d620c403986b90e8615fc2be8071158608ac29886488b131c0c343401d803a014e00d88bd05ba162200ec01b117a243c4638029001a002c004802b003a1f943f48801111a014c28dc0290056006c45e82b9001a002c00486fb0eea22e418f851a803b22fc006800b00120b1c00e88010eda230c41d801b117a00a4006800b001200ac15c88cb116a0c7c40b86fb0eeb18243ba88de919722fc006800b001202fc28a8d5910e1230e45f82c7003622f4014800d0016002401582b90646207405f8871098a232c28988ce81bf14fc382871c80a723bc15c82bb11b60c8c1a68ad71039007645f82c7003622f448788c7005200ac15d834d01bd006e48788c7117e0074479839f150e006c456877100a5006e45f801b11a6243c463801d11e6236c006800b0012230a543c01b11a6236c00e88f3121e231c45f800d001600243f288a711872cb43858073098e335a457c283103712f43734053917e342c45a8291121e231c16f80510052009c16380b900a6038a2fac35d195113ce1ae82a7084f08ec1ee405382c205dc0a7814b115d0076004800d00160074432801b11a6236c02985031075014e3a28054803b351c00dc90f1a1622d427980cb00d6231c45f82df0546014c028802d0052009c006800b001200ac07181611976053c0a584f7084e007447987430d2a230c5a188af0ff60d2c1a2801b046219041c7888b0d721af42e68cdf044e206c46f85f51615230e2798d0b116a032c013802901c6053c028890f197600744798743098a233c46d8009001a002c26680730a6a052c03588c7117e0b7c15188010ffe1db4575801b11862e6c42387451a89006e0298051001a002c004834b068a08c41c786b90d7a1d1400d8a87103522be48788c7117e0b7c006800b00120f7c5a1834d1aa100764878d0b116a13cc06584c5119e236c004800d0016009c01480e3099a01cc29a8161026622fc14888c705be22bc00e839f0e16159c59588a7114a22b43ed87e510f21fc43b88cd5058e0b140c485290a562d0c1ff808b18ea03da279c4f311e6003400580091ab61c2c6874d5b8012002c006890f118e22fc27988f3073e236c02881771a1622d414882df0052009c07180b9058e1f9445387350ace343e266807289e7342c45a890f00a205dc2798d0e9a8b143441d4d1d84560d2a543ca87107513ce014802709e6038a687cd0f1a8a131468e4d578f6a06a26a2c74511dd343e487805102ee0a8c029800d00160024423838f1a8a243c46d8d0b116a00a4013800d0016002468780e30172355c41d850d1ab313144324d57921e231c1b08d0b116a22fc14882df001a002c0048329102e0b1c3f28749100232c400d4d45921e231c45f8053001a002c004839107261fec1a18d450e8535563ff8aeb167d354e13586469aa30d143fd4d4f84ea0f52561c22b158535361b0839f05220b7c45388ad0fb61f943b882a7058a352e0f68d4986c20f72061c29105be0e7406182c699ab0d7c66a4b4385be0e4c5a14d4584de01c436182309a6b1a645d84d218e9223aa685c8db001200340058d2110e213146854cdf921e231c45f839f19bd348628288da96671974391490f801a002c0048d2111de34d40058009001a1c546a2805510c9157e0d18b3280ab014402a890f098e157a6a3c8d309f2236a6a2c00d0012002c683cd07105d350e0f7871a9a7f078c2f74775805a00ac2f885ca814320243ba80410142106a0a2c3b1058e051439a452786ce149a692c3b1017a0b1a47fc00d0016002446d8d2511fd146e28d881c9a77159c38587350a560e4407683448a37146c46d4d358ea2211a699c5510e313496006800b0012152426388649a43236c006800b0012145c4174d1d9a3a233a68fc36f0685336634b85a315cd0e5e1cb8cd8959b1a9456640df81be0f7a08ac3e3022a0f7268ec50d11b5346e115864681bf058405c8029004e037c07188b49a2f0e7c1624ba18e1a2e8268ac4df055534463808b3e88cf18240d184670df5343e0288029004e03ac07380cb02ed)))) (q (q (ReplayFast.packedGroup 6 0x24dc00948bf926e22fa341c9370d0522f649b88bc8ceb24dc33a44c1926e130245ac9371169010e49b8042808b24dc02244d5926e135202ec93700b921fe49b887e908f24dc4234469926e11a2091c349068605540914df9824e323a66ac59d19a937de09081029beb0bcc56f4df38eba2af414a85f49be324dc0da8bdb0b96122c4334def94f20e7c4fa4aab95762aac6ec86f5059137b64de81c914952ad649b8ab49bd701cc6874de9926e211c3234d9d926e0b5c2f68d9d0bd5379e0da82b89bcb2fb43704de387920d0c13787429bc309cc0f147398d3e1ce45834ddf9bbe29fc3828a469bbf1c043858a44845f192c322826f045d37763ca879c9bb709b41174dd9839218042ef4dd7894a101c2354dd5819e0b6a6e9c1af1881374636487429b9f194c4d346158c2a17aa6e6c6a9134d372e1a880de9b931eec3d84dc78392072c0d34dc586c60a041ee4dc38a1626826e0c3a905320b325c5c70117162f0a6dfc167189936f610a863a9b77142c4cc4db98e062e2c5e2418b831608826dbcb2f168936d635487e89b67265414c89929b631d244d44b4f85be2d3a6d7cb1b0e3136b616f82f112e9236e4cb899506a2236a4ecc9df0cba27626d5c2e907262e4a6d4c5f70be6282a467c937001e233a5dfc59b177d23ae4d488eb1349369e4918a170a7e28e26d2c50b1415368e2858a06970f340c5c341d983b20b4a6d0c3150696064c0f24d9f8c9e19144884d9d82b21352463c273118d366e287895e918f24dc4634d9992461c6231ac7130c690ed632e83b49b2f0a8c6ca4cd98bfe33626c9c1eb1b252dfe3288b7e80070a8c0014d0b898a342a5dec62d177913f617184fc8d9b24dc08f805c8d971b2c03786cc87f701e41fd4d9583d60502633c60518cd364e39681409acf19745f84d2b8c0a359a632c03518c9348e3838d2299171c1c69540038e5a000a5cfc7091915119e16f8b9e82df0be4233407580ea05ba4a4c8e11291316e1968c5a97c71c345f14ae98b3a2ba25a2c70d168917d617885f488c71c1c231457b8c0e15ea2a3c7070a8d34f63898d3c96bf168c5af4d778e0e35da682c5fd1a09243e2ce890e833701e40cd45778e1615da586c70d161925161fc8944831b08e40c64cf184d633c221fc191087d034e04980d28eeb024c3ba4d91931a076c5334afd926e2bf2463c011118d363e00a81b1117136361b08b8385be2e0a6c5c03f05fa07fa5c8c4bd0bfa1a5c5c88d049b1315ac5b34d87878e0b4a6c2c0cd06120b5a059c0150165335e45c8cd7002a146a6a1c70706ae350a6c1c351114536063128d749aff0d8406ec39f01ba2caa6bec0af1af70c7c15c4d7986c22e5a6bbc3570e35180e12986029aeb0ca437f4d73873e23ca6b8c191037535be1bd872a9adb08b432347fb86c2068c5da88990ff617ec44586fa9ad7132c26280d8850f0754169425787be0f9412b82869ad30a441644d67882e15245f547698b4205f42dc46b58ed21ad26b2c01904a5109627484c908491ce65b987389ac72e343994d618b36176a6afc1bd03293576185856c975b195c2ce8b4b0b720d340cb82b4956f0bfc55b48598cc21dea3f4c2e7073e166c2fc81c90bb6216411387e911522eb468b4c2d8d3230b45f24855839221526adc53916722cbc5e14b398ace2ce26acc62715b5354e29186389aa30d8414882a89a8f154c38e4d458816138237bc27d0ded348633282810dc5346e0d882ba964f184401f82fd164d343e38383510e35342e26880b50575341e24b84a10dc133fe117864c950b18645424cdf85060f9266bc2b9011a22e236cc64f0db21cac1a683dc99ab195c2dc4beb8cba2fac2db4cd3844e22a45ae4caf80e60f7a654c5491275243e302890e98eb2f542a4886b15d624ea633c4bd082e1b8459285b6989f2dcc3994beb8bf6226c38c4bd998de15f25e9cc0b03c52d4e07580e9011a0362599c3b91666047c54f4b33860a0ada596c37b06852ba632886388a370b5c28d82d495af08b4325486785720ad4095886695870ad455ac37706f20172559c2b9056a17242e5812b0916219e128805c8ed31da44334aa78c3e2b6a552c7190e3a198c1ad877a95430c841918042950f1e34455490f8ca22ad2246c48d025e0172333c52f0a5204fc0888c6684b3199c5a9413b8e662bd409d82591525218e01280230b7d19ae02788630cd524162d88aec91ff02a4058810291e70a4416f82c491df0b4c16b815901a923ae34b89a691bf28c44e9835513d1236e4b989a5132626a44cb87e1132910ae516842b13a5234e15c809111711bde1408abe8013002437b48cf80122aca36dc0090db5232e0048cae918f002466948c38012313a033c00900cd019600480648073002401c4069801201a201dc009007500f6004803c917f00245ec468380121a0a45ec00917d519d60048674917300245e948b580122a9a02ec00900b921fe0048aa4908f00245504469801211a21dac2e1076920ee245842490631c2c2b98730903b120c235443f848e08ba091c1230205066e24b8ae8804f0adc15d83210375006e1b08722801b2ab443f819b1561002e0ce829505550026006800b0012341c006800b00122194006800b0012131448288d3004e006c4774055887e2b02013c00d00160024482805511dd006e00d88db0a0a22d418b8026902f) (q (ReplayFast.packedGroup 6 0x1a645314ea394ca1aa45364ea1863a0ada74fc9bf05ca268a2b5ca2f0ad6293274ec69704c13a363838e8b1d1a2e6a46dc8db13593a6e039871c9d3314644ae4e978282275c28589ce825f04b409782ba9d2b0c1c15c4e9393a602fc4ab4e9185323362747c34f0fc13a363c783329d170d5c1a889968fc327844e489f914d229dc3f0898e845f016c1174e8996e601420f6c02d03d937261498dc899f333e44d74e878906100c2114e8593b61a7c4ef442b937210ac4bf4e83949e292c52689bd1ce2260a740c9d300062672682c9e913ca27c468289f49cff0a4c1a783349cfb05044f143d180de0f426e6cdcd134939ee4e582e5135d39e65048a4d0a3225a273bc40104a539d65028a2b0a122592041cad50e6a020c3848a090a0228ba69fc61f1a7d39ce2858a289ce3072455c4e6f82822742736ca61144a29cc5088a7f14f229542ce8d2a9cd7244438d4e6980b2016c1c64e6793de0d844d14e65850627ba731ca0f14a614644b74e5b9222396c52f4e618a3225c272fc2710452065272ec3c90796004272dca710ca229da71ec98514ae29644df805116e62eda710ce211c7938ce39a87331c661a7c71a4e5984ea09b43234e3d9c7a29fa72bc3cf079a004272ac141139e274c28089d69ca72674728c9a11c9f14044cc4a8182822782519ca81141a28cc2808a5096330a4c58c4e4d81ce03a409280b69c97168c2ed4e49943a168c50d4e479bda260a1c0c381060a0ad2722ca591456295c5028e43885e2d7a720ca371c7f140452a42ef85de1bea71ec7010e1229c271dc31b191d38e652c86a914ad383e1908e0e9c6f0c8415a4e35949615ac5164e3394f228c42b58a4e9c631784504842f145d38a67148a369c5f29ac4f88a4b145a261c53189671b12326c7014e2d8a02294a5aaca7914ca2d545364e2b941e28d4284896e9c53284428489709c4f296452b8e258e122d52711cbcb14b2168c52b4e218e021c0c5394d9b962616da5fcc1d5032913fe6cd84ff17f2257227fc4f909fe258a6cdca291b36284a70fc9b5138a270c4e08bd51379387654c871913ce15244f64e1b82b2054c1a54e1982a6024c06c4b8794d214fc51e43a781d6305401b43a5874a0e9c549428b8b462e1a108c28b0c3a084270bc6bd0e8538560d788569b7f36fc1f14e138c3217aa63dc0f118f50bfe17f8cb09c2309c40f14b7d8fbe19445be4e0d80e60d526e4c3571aee36f63c7833484af05b41b08a9b04ad14561e683cf00250b6618983cf01920b62288c5150a22256a69bc36107bd33c61dc83448d831b0435f88ce99171ed43b34c619b7a0d0a438c013001e0044438456f86a22e4c2b787fe974f1b0c3a148b9917202d402b81ba95f72bac6044ab183620ae20e8c3c70e8505f60be825b046e074241fc83f0b310e0e134807e87030e0c1c0805c83db0d8401583dd054e13cc0f681d183a237240d4401d8e020e7c2ea85a5003904ee1b08701100222644538d4907be10f459f823d0276045c69b47298c9a225c678435987ba2bec153401d86c20b7c1488733114e229445687db0fca2bac3b882c5058e2cfc54c84f3055200b408c847f00390a7e19d8337053e0a841ad835915610cbe26284c7144e1c4c6978a3309961324438872d065e0e441cc83a913d226e418882d318ae06fc0c9818f03aa07840ee897f145a1ca46308b55145e191c32584a90eaa1b4a5aac6a9174e2d52630c5f10bf217245154729898a132c2648871065e0ea44dc8391073227a46978a3306220b4c0f08a2d098e1cb462b8a271c1a193c514839913d21c4c29c87290e62229457587f118c21c7a394c69f0eaa28c2197c4c5098e322c4f4832f146a0d4439448df8cf2185c64285eb1bae064c32647298e5a289c389832d1452315c39a88a50adf2bac49b432f8ade131464589e90e5a131c5138713065a34bc51986ff0e9e315c39a88a7115a21343b8832f133a0a4c46f897f0c4a187c515893314590cbe2628d2f14661d3c51886ff0be2132c2648871098e289c197895f192602bc00487290e4e0ae42748197032206c420584831456192c2df8651145d0cbe514874f1462036c19789b911de07544bf8e0385061152197c2e91c060cbc4bf834d1c1f06b415a456f898a322c4f48d2f1466131c513856f133a0c8c185832112be26e44bf8a291c072ce4456877108aa1d3c1418a308adf131464589e9098e34bc519834f05ba1cb451387130e9e28c45148c570e6a22b43b8856f065e25fc194895e9917131451484c5098e289c3898d2f1466132c26488710ace1cd44528aeb1c1e28d429c8c8b133a0c7470182b5036228ac3aa8a310cba2f0a707c4c51a5e1d445194e0d8ea228d2701c34d098a131c513832d126d18ae0f081d50c550e167068385070e380a706c2bb1c12139436d872a9c170d240aa81029c1302c415d437186e60dc402e4e078b9a1084271872b06fb0dfc1be805c9c0b115c55f4e0380ba1b6c6214e01890e1a4a6ffc09909d137f620584e8990f17ac64385ec8bdf1b1c3a184ab0bdd109e1dc82d2847f08fc2134dfb85ce0a6c0e08d1695a7040c02e815506fa088c1a149378a422424569448d926e1232550c9371541219e49b8866958724dc5614ab3926e2aca004c93700111b6e49b86da919724dc46548c3926e230a008c9370021003e49b800e8027) (ReplayFast.packedGroup 6 0x337214fc707053d00ce3838aa4803b00cc00e47fb8c121fea5f4c70918590c1e4318be8860b0c141834b318dea2cc2633c2931d192b4e7108e6c820b2b4c0824bdd8e1a2f7243ec86310f927363868c66851317cc4e642278be6089a03bc077051130663818c18955707245554d938546364a6a3c5f91a8d350e1498d42969f0a445a74b938d8a2e4a7b1c5cf1ec536ce1498db296331c1c58c4c39865a30e240ec3d71ef5100e201881c891b09442464f898cee17227c3c6a115253b7e04382209d732c6c76f4cc38cee171c75c85c898cf0e645d08cc31cfd0fbe4f689f313ca19446334307836a0c1c1f782129f0b3e1430085fd13153e1650585ff12f53e0e4e48bd1131d3e064de8bd113053dfe2ff8982956706c45594f7d8d5216244528bb0927f0724173893f16f53dee17182e912a53de60d888569d733a1c21fceb9087e192a7bbc959072625525a8c29905d22d42171c2df05c625627a0ca531492292c7a08a549e773cec50c4f7590f204ea7b9c08f023e02d26daca4914aa260c4f68a4d1b6a26f27b8c60113093dbe515899d13d225fc5be8a2e9edb268c32889a6819f033c28d4f6b89f628a277bca4914aa260c4de8ef713d93da62808a2c9ca3368c50d40538cba166c38380531132394414988789d1f3a3c4f04f679daa29e27b2ca770d3e29fa4ecc06d13b13d8e751869714e53d860f284a29c5b38b45074f5f9bca1c621e9ce5907a53d764ff850b14253d6e5118a0f0a16294a7acc9510a0a260a7abc18f00753abe75789d09eab28dc3548a2e9ea737344d74f5194121aa45084e399c7229827a7ca1d0d5228927a6c35116d22fb438f4f4b85da0b226dec2990e0e0d4468783931b79273613e86a31acd25de4ef897716d227327a4ca6513ea27145e8898a9e8f29340b6896887a301b41e84f45879a1d0a7a1c9a30b362692367c06d00d61b3a5e4c5a317912e665cc8d60849321fc124838c9e67053c0ac80e89b931c1c6e44f258e0e3c92473c2f911cd3a2e34a81d097270f24461806680a73a2c02948059e66283a12aca29146a274c5c989e8844f089c43786a31ac209543714051900a014263bc70d18ed08260ea82089e830a145274f3f845a0652770ca7713f23b844f04125824a049c15b4f3d92ae25643e2896e9e77287c1428a229a0728c41428a3495b316ec56c8b82976f0a44384859b1a062eda136c26d0689202e009880a830b1f1c0c24c038e12300a79cc9d30526267279bc9d70526268279ac4470ef53cce4e787c513c93cc635884330bb13cbe02081fe892b12542ec480f8e1a203a6a3c1c70d66358201ac0350066177a1b4c3691a8d35c61238d70975b212c5758bac97e7068c66a45118a222fca651ca6d149a328c3704f2d93be12fc4e2455390be22a22a8c5530aa21dea433c5c30cf2219a795c5a50bb13ca6683849f10da2dc45af4f27898a274207ec7d915d635dc560864f01f93c961ab8293066532ae2d38caa82d305a455f4f23898e286a678c37119e137be39a87311bde1a7c77f4e359d461cca598c291133237644b9456b878a0f0c008408395aa020c71a80510ad51f4e598873285131e1c3e982889e43260c5268bb713793c7e1a2834904da08c261ccc3919dd3c764bf8a2d145e26e40e48e4a9e37285c25e89fc9e3325f40e489b69e2f1f6c6c64f158b362c72789c65713dd3c4619480e49d2f3a5c7374f0f939e25ec50389b517a22792786cbb511313c2e111834a9a0b34144f94bf78a16293a286c50d17ed2a364cd81a312f914362868a8c9e1327cc59589c29e0f28b4782c501140d3c0e75187309e03270c1cf89f29c5f29ac5328eff1c5d33661488cd89bdf37bc4e24eff93e20e7c4e04ee59dca287a60cc3611831337e53689f319be262277ec22d069538f64df89ef073e38f271dc36f1c753bee4f7865713e53be6516897f13d228bc6da89b89def1a7c3f44ef59dea29fa754cbcd13c229a453b898f135a272475481c90d3e12fc1708b769deb278c5358a79132227ec61889ca9163295c4c389f111622692779ca031de328a4777c50912c53bb65058a4f0a0228c2775c4c71dcd3ba628089b49dcf1334739c75f13fe39cc5094e8f9d1e27e2772ca770a92293a75dcebb14d13b8e15d82b5064602d26dbcdb70f893b8634f8ba097a307245e84edf8e3a3a2c4ca8b3f13993b1e7458ec713293b7664d8ba09db71c345a28ce70e613b664e7839913c93b5e32986e29dab277c00189a88127024c01c4dcf9b9e26a2677ccef13c53ade75b87309da7229c3994ce799ce27d2183c30705693b46199813f01f13b3e5258b1d14053b364c18a4f19be27b211ec6e7047a1b82765c95d12fa329c4f34ec993e2337c4c3422186720cd412e82209b671c1c6d94ec786c22732762cac9117537662178dd88857274c4dc89e9072610aa0eec1dd05b52ae65268ab914953b0e64581a69d7b3af44db4ec18dc63996732898486eb0dd437d4ebf811a00e275ec39313cd3aee2a48a4a9d731914137864a9d6f3adc34f89c5161a277a75bc9db161a27024ecc06b0da51c8e391871d0e0e276275ac65d1aed06ce0d982b49d6735dc4d04eb1939a0e7c4d84db386ae0ce25e6cbcd1b653abe1d489b69d5b2dcc39d4eab94a225b42878a209d5327841d489c89d4f282c5188ea58a1225aa751cea30d3e))) (q (q (ReplayFast.packedGroup 6 0x26c61b0839f1a2204ec44f87db0fca1dc41538d4b1a2d208e3f2813a82bf26c46bb899282731cf439f815e808f1b0c35e8046826f04e409b82c68f731ee44114d9b8b3a19446cd8b669e8b1b147a24d338cc634ca78bcf171131414e51189d1136e287c4be83511b064146039871e825f04bc7714407880e094a161c39305be0b0a7fccff916f5413e4f88a07115e261a7e1cfc3136d3d267a48a4a8aa326f482382c68067151c2a8803299031a8c640504d8326078a825c5910dcd145607c833880730f3c28a800f007136fe08a8dbe8cab0a0432a86e2990307346b044c18d3a320216cca8503b6384c16c84c09c27076c7095033819240ca824c65504fe1b8a4eec9dd0726270a54bca17152e2922823c9d7137a0e4c4f650458c9e19443238a1c9e5f0a0c7974fdd8c2e3f72821c215067541065928b56a07f1f7c4f74bcf979e275a81eca4d149226843ef89829e373c6c50f4fc59f8a285a368c06b00de1b4470b41dd879a077281dc65d135140e64c7865d131540de52d8a4912ca2614732889113dd2b7636781550e8518fe56e86fa8c7b18f431f4cdd9452337452450358a8e01cc6e2503386120b52631cc6314c537663d98a9298c728bc5048cdd14b11bc65318a2f141237644c4463d8de218f21bacc6306e940c653b898f16d227e2817c9e5136a228c4bd4bcf937a2f3c4f64eb39d66275a816c9a113522d5c4cc4a6f94de297432b8a7aa05705ac1ef50299c9e2672813c77505b540964d0902392a614644cc502185e2254280fc4bd20312f565ea89fea03b14144b74fc986c23f2280dc80b0a0220ba80cca651f0a2f044c34e9d8a0a256a381c7031d39405e4b28505145540562828a3090a321447eb5013909a2bc2808c9510a0a25fa807c9690a0a28ba806c5190a02257a805c95b0a0a27fa804c967145a142450350078c0e2faa802c5091405400e21585011e1d40064da85011371301660287e29fff14044ad4ffd936a14244dc4fa58ca63e927fdc0451f8d3e964fa8fa513e53a965518ea49ff321444574ff79162276a7d2c9f113da3e944f44dd184a63f7202dc857196606e402d84229b3b076c18a8d9d17cd22e645c88b2824b04940bb43c987923742765ca171d96287a7fac7e516912e363808b8d0e6112be25584af0bd13fce135826f0bd53fc651b89af139613f44b84fe59fca287a7f7ca0b0d3228227f6cce314c130ce02c8c329fd727b44de88f313413fa625484a516c1088e111834895fb27ec65889908da33f7457e84d50bd5154e13a86d0807b1c2431c8553176100ee01d803d0bd93f9e4d18291137d3f9634c8a1c99eb33d452a4fe3873e2dda7f0c67f0e553f7e18a8be687df27bc4f9859d07dd3f762f688c70bd13f6e25484a50bd112b62f584ad0bd93a3640e8e8c9ea33d4450341d9862a07627ecc5a30c753f5e2ff8b6898df0a446374fd58d2209427b8c69f16ed2cee59d8a051ee2295a7e9c7010e6a3f465978c129f9f1dd41a54bb793e225e44cb89f3176e26ca789cc491e020e7c7894d638e02358a7e6c0bf12b13f2e00c8cb29a07340c5164fc985220b7c0f7469380b2015c3494f4f9e9e286a7c1c8e5123a252c55f4f81864a30527a4c9d71f0227b24f0c9e11f0627e2790c6271ae909b613683488fd31fa45024f099496260c3008f208fd3281c7a8897b0fd226d2467c657134d034606888ce86a73a641a989629dff3c2477f87349d333a644fe850f12b53a662858e989e13300c78449df9e92277a39cceaf14323c6439c4fc78c4a0c840f44fc59492293c501890f14993f0e4f38b4913353f062858a049f7f18a437f4f859f0a29944c38611140d3eee7dd8a629d1327c471289f298c3193c3938c6083b30f0c0ec4b5f9d122d7a7dec50b14113eee53289870ca22f927dcc2df05ce25ca1f7c9f507de27ba7b6cf6d13512d2616f8b489f6f21446164fb58a1626d27d9c24d03793ec638a875684a309441c74b37819a2cda01cc03900760b5a5bbcb770e6507be0f7871c9e8f06d471b42e985d2031266fc9f31e8e337a7d7c3c7050d3eb614e87209f57279c50c8a1f144a28745f4897c9f53295c52d8a61130a17fc71e4fa78c4e1bfa79dcf3b14351a4602c80570d213e965c889e49f4706c479f4fa186463e7e55a8ac3056e06dc055805c903717f440d4f9d86ba31327cdc361194d3e661cd827d07c53e5e25e86f70dcd3cae37a8d16886310c47954f95862a3052309c6210c25007614882df003a3dd27c9c749149d153633184bb0a9a1b847c8cbed00353e3e13e86e29f1b0a4443c4da185aa368416d4f8b8e6a1cc41c8869511853dd63808291073e0b7c7ba4d039a0628aa79dcf3b144931c61738d1684d318945ed42138e0e1c3453f420f8e1a0a6463841e9836a2acc109820f04d207a27bdc32118293d8e2f98be510a22dea7a6ca610cee29ca00ec01d1a2d3c563a28a68905f003c0098011105d3a36179895498fb0b7c5c182a9033a31f2738c697143912860088e5703b9125e25084970dc939b633081a5155900362fc800c8067151c0194e338e0e3d32710c72d1c6515be196856e8ff70bc43fd4be98ca22fa2633c2a318cd041600a810497b31c2c5ec40cf802a033a66ec5f71e2930b62ff8e7096671b547b14aa586f22cca12bc2f304ad0036431800c87f7218c1fd47898f12) (ReplayFast.packedGroup 6 0xbb44b184c51dce41543b98197089207e23b9c79113ae1dcc542c34d056907f60e487e50f8607f418081f7007e0ea40cb89630f22275a47fc8d714aa330430b8a4b0c2207ac5b887e50f8627b414188ff137a391c1738f2b16f523fe4f6861703d600dc47f48d78c2e07ac01b86110f861b543a589ed0506235c4de88ff824a0c2c4b18d8b032e131466b48d793da292c0f58b710fca1f0c15f81c905ce3d2474181f7032e20ee26784d1172601940f38f3e8eeb08b41a447258a721fac60446db8b4a1fd2346c77501aa053409841b78b92171c0db842100b919f64b8869912d114462888eaa8c3b3cb453c45c580de1afc67f43198c3e0c6437f45838ace285a272ca030ace284226ac86311b91226484871a877b0ef41a14461877a003a212c4c900c9076e0ed861d12610dee510853f14850aee389824f9dd6289a125ca35144e22cc4af899d12fe1c1459f80731f35091e4e98299137108c60c781e2840f3bac4f5403b9c2600ec0ed8a8509aa056416b41bb8b06160400741b38e62099439a412d8c3e000a091c4bd0a723d7a05ac3cf001d02a67388a1e80d3041c03e813080cf01bc1ea402780d2019c268802680e30c2c15b40698996009a033c06709fd009e3a7806706f601a46b7802700e2048c15b80a90169048e03880271dce01a46b7874f0e8a1d44033837b06420c2c09182bb1dc602a67b9868f069208b4054412386f6093c6b881bb165a0d2467781b30032055402c868f07aa1934037846a80e301c40348d6f0d1a19dc1bd802700ce3dcc78f80191b1e06c437e885680e3019c0138071036202a603284cf09fd009e0348d6f004e1b6c05880710b8a13a2013c12300d235bc0968027151e35bc327874f0e8a1d440338207098a131c05484c911ae1bf459e8b15190e38a47d48e231c5e3a8c77c87e91d4a36d2103c8470cfa02c4212402786f609ac0c98c29004e02c4423412d80d235bc1bd812d165904be6d485da825b0d240aa84c9098e23fc41d84e8824701a46b780570496131c0d9406980ce0dec3928207024601a445f824709ca0aea034c12f0322091c0328231025a01a415b86fd080a171a118c0b500ba0adc01384890dfa171a103c5591dcd01a602b812d004d019e1bd8323056e02ac6478ee7014e06cc15a8191048e1d443a2820700ce01ac118884700ca0174036874f08c219143698bef196e35c2033c10304da0f541a2406580d2019c032800e83670dec0d9420786460dec6478751056a39cc5948125040e00da547c75106f627b46078323191e2a3a46bc37b056a0adc46b8d71016206ce7058b2c81530dec1908e0f03660adc56180a9016219f460f810300d605541188b2c981f1d4483447538ea625625a2cd7105692c8664384090bd92c5e32e8c08840b2ca40928d85040a00da438c567168921965028651141121566078a18905f2c5c358849f0bc11a1e3878686901731ec110401383921ccc5bb88a70dea2152008c73319363522007c00f098a406c438400f8022004c00788651016142c41745ad968e3e647ce83e48af72c8437f41c185e20a0c0d1839f16560a445bc88a706b2070442687db10f20d741af857b0556167c2d64dd3863a128c571808d83c20232092c323171232b40a781248c3337ac62840d19bc217b201dca850872076c30c84ad1c26375401d8bdf1ba60342355c4590d5618e24a0ceeb128141e62b18eeb13753cf60b5810f07c9334e38587309523334c58e443797862a446634201990a10e430b8681031e080402d425584aa10dc35dc74914a910de12a84370e92249a21bc56d064609543a4897084ab186c3aa84370ada0c2c83b8255098e132c79e86bb00321cb42628827190e064c83c806d04a617a434a8cef20fb0d345c6507983260f54605834b06f2040a836c51914113cf630d9077099200ea622c50512d1095683b84c70ada0c2c3aa907706460b7421b84c504a920162b38db684ab1cb461c87010e2a315c5dc88a5115a2bac3b88f3d100a142412a421b84360cca45ccc4514fd22ce5148a350a72289a046c8b3011a22e221bd0770e9e15b4191906d20f210dc4b75079a0ee41b429c907920da15b419184c720f7289c2828960a0f3131483b506d8c3613148365077a0ee186c5948e98a0ef186c5948eb186a6285a677c349068605546a74c3999de30e47584c499892272283acc551d260b2a61bcc3714fd41ce51d8a450cae28fa838c9bb073e27aa837c3510e3d41b637f83231de510b60e4842d0d4217827facb2b073e3fd4453506b937a159c4dd506992b2279428c89eca0cf26844f689bd073e2d22832c7090e1628fa831ca3d0ace292a689cc9b1a2533ce07580e709d204a467948598cbe2162830c0cd1c99253e5c483eb1959050e53585ff139607241708291129e24ac38c8f5f11321f940a189cb14d607246b4505f829a01f282ec1b700b9416e0c78c86a0b3068c303865d15e52a56214842d1529415e2678f57056941566d38a4514a614d45114203862e324c0578d7d0dfe080c10382d317ae41540754d9d8c3e367282acf3302492f8e5b488a117c505a61ee83df04f205a22c3ceeb0b0d1c8e6d387229a07340c51b4d198cba346457848358992132c41a4c4b863a312a6fccd81006e355605883231bf203aa561c2b7158602c4127805c9a970d841418d5507b9)) (q (ReplayFast.packedGroup 6 0x7e418b8553166e00da051c74f149d00d66388035014600dc2a989bc814707e41948b37137900d64d884c5099a133c0fc80a30f5a20743a28a17147227b452a8035108a1a7c1cf8ed28f5b028c4d884cd057e173c51c89a113da391c422829105be1d1452a869f1fc5028e4d886d518e2036c26281f902f6133426788d91226285c51c8a03134227b482a8a53108a0a4416f8b3f06c2226444f81ef109a1f9443c87710146027454e85a50eba29243d6881d1d9a04dc0b840138b9e265c4b989af19f60e7c00949b198e210dc1f58a4a8d83185c42b8f57032233bc5d14553898a134418b906089eb0a44256c2f1136110de21b803718e2131426684cf11b2250c4898a391342292c4c189ed108a0bc427a8317137a0a44256905514a6154c5278749136229522a9c36105e233fc59f8a491132185c3ed8bff10ad12b66388037130613d418b89bd134227b417884c509a2133c0fc874f149e0a0c36086171886215c3a281971eae064452a8ba3095a2dfc2a98141069a0d0c4eb46c193da1d3c5278283137a0bc42628a971492068c3608c2f16ff0a441cf83588d831d3c52789ed03f20d341a789d70e8a29545bf8a4d0eea300411681551a9e019c2c044f5934227b417884cd1472211463884c509a207e42b686ff1c9a32dc52780cb019a13d454b8a49050626f40d1829119fe294c3a28a5516fe0e7c526812d06b21b044eb834d187e08b42224cff85e22a6c1b09059113110de63884c5099a1d44193874b0eaa415452986ff149e29544d08a4b130617c430b8a971492197421b422984520eec1a58df7068533ae7708a6899b3269c4cb89a917d2268a66bccd712b240844a94cd799ae0bdc179897899af265c17e897299871c3c52241238e0a048a65ec9bd1306293466c8a4e992f1b0c362800e96c3395c21d8b60921f26a448789a2991f3a647584c71898a3a642628eb098d7363c0fc4c4386a6131433b85c71f12330c743802719d50d4e26286251aea2fd426286251aea0d4a617c74514a920763128e1485c720741718996985318946ba8ffa9807143c285895a9397159c601451d88b238120f2c2d505a6147400a81e48073395c01c44c38726130a13dc9b704f6272a2c1c5831429307e5168e25145d303e7578a24980b30e44e98a2912be26744f489b91a262caa5ebc98912f6390c4bf4ab7938627cc5268b39147d26ae5168573147924064808a3a932b0a0c36a89990c2240b2439c7090c0e19445b4886b10b6190c10a886d0eda2adc439877110d22b544268b7d0b5e26ac4ca8be907220e7c4c9862d050607ac1a1903d069a3624448899d12a623c4656490f9332243c4cd48719312195c4c2438387060b4a068c0d10bd111561cc8871193611525a8c1c916ed2cb67758c6a95fb230c0fc48ff8c2223fa55cc0191ef109ee3f2827a955f02ac18482b6951f07e42678f78946f27f4457c611115d272e4be89b71e3231c2494d05d056924563378c9691ff22bc4508ba090ef228439844ab8956056c00748358032321a407c9e3098e131441a8c73146e203c6c081af12e23e242e48a7f0c9e0d5c48a86ff1f2a226419289cb0fca2d444fd480f898e0a8c43b8a7f101e23fa48ac71b14fd203e337880e91ff171c2e4843f111e100c254864690ef19dc7c485c7087e223c20184a90d090fb63168a6110ee131c41a891507da3d3453f43ed898e20d448a8a4705ba1c141f688fe828712f40a14915845a171c3b9840315ad23fe4fd83610c9e19bc4658a791532227c3b88afd0722235e60081211df921de16e8a611b020c54192897113f6272c26384c5106a28dc11681af017e3e242e4819514fe377c32781bf06c230146b4480f8e2a1d5c15289288d7312b42f68c871cee3f2a005c6b90556002c157829706be32f23f5c7eb0e3112562f986a1092a1b82033c06d00cd119e48a89eb08ce26ea3c8c75d08222af2261c299098631523b9c6470952192a13ac6bf185d034e069806f04560d0c13a8581899e1334243c6470c9a121c23540d381a61dcc15a40d38f220c2c069822d03f1034e1a18349088a0554069800f0b021b0c27b84a50c991e46146836f063a1dce6b882b7069213147b9465f98de2caa0fcc4d103f10fb637f83e907da30022a0c3c31a39146e141860703ed10a619180af01cd0a9619386fe806b292452a880f09b2280c75881eb0b3621e442685f30d122dc401a8417155e16dc330865f0852146c1528dc28853060429a854112862954761876710ee0a5c21487208a37213441285bb09c2065c04c8d7a850b282c5078a05050a281a152c84d104a21e455782a509c111262858a00888b0d241a1815507a90fae1948bee87031a7c418427b914e2ce20fec567171507ee185851b00d605647b041738e962952063c61703d600dc3088b7111ae295466088ff063a031c4de894f02e606fc16b8bd7056a0adc0d884cf1d7d05ce30b831d019e2ae44338173036207e6267806482e7335c6218380818f292c52a861116e2070c15185af03d600dc3f287c31286244c0e4842d16f6178437a81f904f609fc0638963007e0bb40fd8d251bb206aa063c75114aa1f9441284c51dce415450b80c70132111427040c7863a0e9c073817502e60fac05c80c70206370454f89d683f3292c52a8b71039217845bd86f5063a1d4452987c303fa) (ReplayFast.packedGroup 6 0x53c4f889f9132e25e44d989e5037630243828291024613dc4498daf0ba602e4555414f8efa302444c889b0fb621bc0948d8d186104a64ba8c831369041e511899b142a26dc4f382911511016e02d8405196501e601f80791ce5035e141807d97da2d5a03cc2130aa500fe262866f0cee035c3a582131dd6232c32784cb0992019401f85c109c6139c37f831718763a9c0a7807900fa02b61e388c280fb0e24346807d079e01a203ec74305b61ca42538402807f035c3a58037119600fc056831719e500fe26484cb01ae1d2c33c866f0102084c77588cb0cee193c03e84c902f2132c0328c3b029e3a9c03c810701aa128409483c70722335c7c286fd0e8223bc25881bf08a207944c18a0312c627b4759803f11321f0c5b541e59d8e2424244889f0ee207942b1898112c2380c4f541e58e4a23ea094c6fd05a9041e03583cf0e861bf40f240799f0a042434a86c50d86395c0078133125a24240838ec71212335c7c28641061a04a45f88079097a12ec25b802312061bdc4f2492d81f63bf2422cb5916d2279203ec0650cde3e141098eeb119619e433b864f0e96172c66b8c3b032e063c0c8814f00fa1a5436286c30e7e003c16d8e1b12123b1c08381290c8314144a941298912226444d87db10de2f1c4bb4107949e26844c1826113d901f6326846b00da129c03e81d10712041c09485330262026432085391342350c4eb4641933e350c4ea414fa03a294a094ce63204a015449640d7898a1d2c1098eeb0cee19bc327894d01ae28d45148a2d133a25fc45989ff13d212f47c8884481af19bc33b88cb1dd6084c3a580d7015a00dc3278129159e38643208389029e04c444c88db0a663a3c5c3c9091d8e1c7a320ce190996132403280d902b23bf2094c66f0cee232c77582130e96035c056864f0252049c08e84e9083e132c032877511b63a3c76384891132053e3f28f0f0a023d2206bc64f19ae30ec71580d7170e01f4093811d029e05443a18641068e2ffc7638c2e81af025406b4c3b946228a412589e8970f00dc5c38b96986326544b94b979d3a280a5c3c5010a12258c567c0ad01c5276e4ed89e68adf0e4c2b749db944624248294867923e25644bc82ed13651f864dc8a35145a274c4bf8c3113d1084e10986791ef62e5c4ed87e1156a219c5c38ab983623e8c4618e5f03cd219e36286c30c822b3c00747e18fc21bf443347e193b62e5c7bd8eeb119619dc337864f0dfe0b7418e8b8703622ae470484c5069a1f845ff8c2f91321222607d02f139d2ffe3f290031e912e1e0fc8b8697ef06c40ca4be3944628544e8895d13ce15bc50b43d187a22e9a4edc32313b5084e1098b978616219c58a4b758ae626e41cf89e8908b17fc5e04213842619e455a884516ea07e47d08b8789fe1096265842496eb08b40d88c011cbe1112422c31d13b5084e4658213189621124f0cc991305277e4c185671301084e33b8eeb0cde193c7bd821313b7219c37f42139bbe0b7418e830b18723bd44f089db13be084c29f8a41130217fc5ba42139e32084a5baca41130227544f5869f17c5277e5c38a1a93b71c643e98899113e339c3f2877113be1a7c4ed89c11b06261a4d5c69f1355278653489e116ea33aa422c6770cde1d5a417c84517dd084e4e88a1f144a303c4db8a1b04260a647b8480f901e26ba18dc31b1f3d1f062b187c0819f033418b8037019e049472647c19dd62902214c03708520c8c5c7814d1ad507f62628eec828b14e40fe40778bf207243e087e310a622940fb81451a8e20bc03b4b919dd6290429c8a4e9047208c4794b1185ce0a445884b35819a0c5c01b8b348cbf1c2c32f4387870e0ada59ac2d501d2039c79980ad02ed2c460d1888895070a440d18cec929b293c541894c953b2c44153488982760d844444a898e0a35e459f4a83941613145fb8a1e90130c5c0668b3503f108d6404880d0f8e1e1c02782350ad234f2523c0af19f920f6525883d14a926c6282896684f7396c711827b1d460a145488a8914c909ee539827b14f1255637f8845864a1d5a171c2e312aa264c17989b2903b265c1cf89ae8f5b26f483c89b88d832a641b08e8d172d1aee1908a82887310e42f4427b94222e4453542299dd608a43a2827a86b31844141865120821f7a13dcc3b198629c2114d06514e61c3c52341c1941222bc4c440618ea21b5401a8553098a133426884cf03f21d1403082290382279c5128a151336286c4db829104f508a64f28a01142226644bd84e5140e26d43858dad052233120e0c50b006901860e08cb705ba018430b88571eae2e8c34a82291972185c42b8f5717461a541148da50a16185c42b8197133225ec4da829105060e7c1ac8141069a1b044e74229943e279c4fe8a1512fa26dc45788a11671070659e80610382287c4f389fd142a266c4be89b714322ce46d6829103460a0c1cf88a906b239bc7d5886f069a08b45ab8cef2089070665c80611b4a3ed47e08c951b76142c48188c9126a2804272870b0381028e2858284806b154c63884c5099a134426781f91362173c01a8751064e1d2c3aa86ff1bbe3d044d0881d006e050465e8e4d13ae032c114822d001e079c0ca85c30ee500d6638803501463c8452740a3806a028c3d68035098a133446c8943122626844f68a4f20aa294c4c184f50d751eb64de855398e2))))) (q (q (q (ReplayFast.packedGroup 6 0x21de3a48c3690771c5453789110eaa1c5453788871c79208e488856d14ae388c38a86ff0e921d542f886270f1e30dc71c87e91c7a2a4459a8a2a903b050430e480f8a2e1fa6524865714991f4e517865714551f3650e865714311e3e504865714091e2601b8b3b140a295c7118e5b0e9230dc71c8a49024a2a44515477d815e355467e4747919e268a397c75514dd054e4b4865712c9024e04981530029024e0498153002d1ca60c081a68d631ac456845798af20e8c39a470386c2037a2d9c5b31a291bbe22086e88d9b08045d146c187d610a2355c39d02ca0f8a064c30b07d602bc649803701ce35545c780c907e205da346c30b03c20b4c563815982b2035233dc611178119e630284bd0dee3e5c37486a70f0e216233bc5ff06021bd45bd457b862a15ea315c7490af518764eb89cf0a02142c79389d28ba71bd42eb82c88b873c3454c45c18c0a19840d08ce8870b0e142b9c1b108490696330835d034a2bb45544511852e027415544e38c0e0a0c5a381151b7e1e1c42c8bc0874b1e3c792421b85321c843ae878b074a086a268c6530d32048a265ca57140e29a450d8d2b149512860f08424892b14644c1416985fa05a2067c809019d122616f882288cf0a8c360442d8e5a3012211c72d0fd1101637a8caa87e70b7c5bf43ed8b3612521e7c5fd15450dd615183748783166c7b143b185e2352a097c59b025d055e0ab8adc870717fc38142c38b461aaa15cc70720dd0a3e14982c2820717cc73640d98be63202053c6bd0c8901960538064812f025c032409181220192047c08f00c9025604a8064802f005c0814015802a040a06ac01501a9033600a80d8816f131426881f9099e033416b82d503aa3d5c1e083c7016e234c82b8ab3006e049415c862b0e8e39a205bc0cd05aa0a3c1e784d1078213142a980b702ee0394288430d91961dca147c0cd09a20b5c0fc84cf1eae131402c828f056a154c15cc857084618ac37785cc851f033416b81f905aa0f1c1e084d1099e3d5c262812b05720e243a385530c56215a106c20d0ee503360fc84c5019a363c2a9851084ff25ac4ac895106aa255a133c8a116b1083633b819514a632fc53d41fd80de01ac2c38f44832b016c01f81758c4a35d464741438a1228a2083c07513fe01fe28c895e80eb14147ff405b807e18941098eeb0cf6232c33b866f0c9e131426584c91b0201940d785cb09ce138c7ca8c1505ba0c9403a8e63204a016c382881300d3280428c896080b7011402d83891d8e01a4244806b1132227c14787e50ee208340df8bcf200235a474990751eee36ac565405b80b608b436188bd032a19c41c881bf08a201fc54c88990fca23cc5d78fea80ff27ac4f68539020d01d601f8625182a0c947ca8d81098a084c77586770cde193c2d78ddf1c5601d44d783ed101d01d603a899d137228c44f4839f061901d603a857308ce267a03acdef114a2bac03a850913322a644f2407592a62a644ac40478e623b6c742403f808e19bc33c88cb007e01d403f82130cf605d42628e5480ff01fc03a86771dd600fc6ef82130cf6232c33c866f0c9e050c53b8a69148a263c7b28a810bfe05d4818886915aa20c43998a350722235c0fc417586220ee46788371023a0e0c1f9414380fe3bac337864f1f0a050c50f8a1b142a27f434f81478246285a0a1c66f006e01d433b803f1196050c06d8c8e8287050c4ad850b12c5050e3ab8175171239ca03fc075007e084c50885531c8101d603a803f0cee3bac6ef82130cde01fc53f89ad14d227244c78f65080901fe01f86770cde3e1403a804707ae3bac6ef82130c9e050403f8143104e1cd445388a511521f94575886f028e268452589bd13060a4464841479812290451e87cd1401050e82a89e10fa61c6467d889911261f9456a873520d60a44170830120c501fe0a18a7e80eb01fc03a8c8e80ff19bc03a8391008e00fc109867b119619e40ba8e97064e0dc41f9807f04ce0d1c36683a680eb00fc33b8eeb1bbe084c46581090cde193c7c280751cfa3aa4440889b112621bc56a8eb720d6051c39789df0752187466488c111fa1e244eb40758cde232c02383d7007e084c77581090cee193c7c28ddf00ea29dc53f8a69148a3d9450781fd14a501d61968f851bbe050c03a89a9133e33ec4cc89a103fb159c43b8b5880eb3e140fe8983131601d44bd41fd9f0a07f42508a39122623644a18a4b137a280c34f83af076217042a1827f157a2a4c2bb8b73085909fe13f83671a1117061d787191ebe2e2c44d84b9033621bc6648abc894301d45038a010d3e051203ac90d097a1c647af8893113a1a7c35386a50e5e2b54421891913821664611851900e9050e6ef8a79135e264450888b902862952202c29105c22d42186c43d06c2224c7e98ad50e6613144d54079903a264a023c66f0cee1d5c01fc04700f219dc775803f042619bc327874b20aa236c4ed8e8f1d8e2e1c44c889f0fca1dc47a4894d03cb142c607404780f2011c2e1883b03c9006e4d289f11942006c5f6901883cb00fc739414f945a17fc4bf410793f227a438285630fd5016e00a80191726003c72e892c808f19bc10980790dfe1d2c4a682dd0cee3bac01f90550cf2193c7c2805b002a006426b8857172600d40cb810703ca053c6eb80470ce107964cf8a45137627ac78b801a829f) (q (ReplayFast.packedGroup 6 0xbcc44e889f10861dc434a836102da34dc1f283910dba1d0c2b0859880d32534396801b00d20fcc271c6ff064e1d5a1f9c699149a1cb433e869920d901a6034872d0cfa16dc67a40699dd616343968ea3003633d42b3875119c21a9435386990d2a08a437f83eb05ba0c5c1918989138633e41f9829119c61f4c5bc401b803601a4526801b0abe23f47f743f385e2068c141894b11ca24741eb8ab713863c0445488ad07e621bc3b8835d09c516de28c8fee8b1b290434c8a3e8abf006c7f2801b0e5a253434c8a090a1633d2265c9f513e61a5c4f8421991ae282a0f8ca0b141225ec5028865136a035c4cc41299306293452489bd1342194406bc59d1505006e06b87450035035e5398a79121a185c7f68a110c3e264401b801b19ea142c5128e610ea227ec0548359135d006e775801b01ae1d2c5048cf50a1614044788a1c81af006c3a581f100d31a644a6401b8036185c72d861f0be201a45368a7114b228244c48a3f13e6293406b8b1680d3006c30b8e5b0c3e17c4114894d00d204a45298983149227b467f89a0825301f44c7897b130a1674695821912f901f603e844b02521d1c29c8a3b06b2267a225c9eb0a7227e203ec07d13de27e44f289970b3a157a03ec28300fa04a652f8a0f06b226b203ec74700fa24ea034c01b0c2e396c30f80370be208a434d869d00d2294c4c18a03149227b42ce812912c602a482a8a97200d04a630f89830506185c524859d1472244c46c89430be2112c6d385450a86132c5a58363157a2a4c2c688010252200a2c6c1650c3e260c17e86ab07c626f41c884a10945132e2ce8899113604a6426886f025216da225c59d200e2f1444d886f0253112c5e04069806e08a4034898f12f626142ce8d2b12fa02a428c895080d3396c01b822900d2283c2858a230152398a034c0370252369c29c80a900d104a601b812913ca142c4f380a90a322562094c2830996163417e8519120628044648a05162e226444d889f109a21bc3b88cd51782380c4488aff032e06841a68c4d16b60e74094458d92ca25844ad8b1709ab12f45f6867a89970a0c01b80a91b32226444d8893113e213443787a90ee213545ab8a01140a33540d0828316ae240c5e08e730b1a2024295812905ce2d1c79e8c4c81530c8c3be401b91a6253446b80a90c4a00dc77584cb00f624645318a3d0ca614e428c801b121224444b34919806e08a434b89f317c214644b481c1134e24442858a1c838326241418b3f06c20bc444d889f10de1dc41f2816b02ce0702488c3231bf2291a486cb3314d5132e4a68ea3099524262858a1a9203044c4a440a981522532265c4cb0e962cca265c74b14d502a671188d711a608a4265869714b201ec69580a911fb1404478c4c5145d132e46b8e23045201ec26588ef8a02131451648d7940e1a5c50448d394d229dc34b8a7083e329e45998a6b0c2e28445698e3f03e1233e30b85c691831adc32342798e121a64574401185e209e41d086af0021081e2b18206917b02940008ede87030e045b98b06914332cc2e585c7031e1bac5d148878c2e1314547488183be10ec0074013934a25cc39689a90bfe004a0e0c9890bfe0a0c50481c116ae1a8435186630cca3e0a186c1f9036208b455c8c41061a1b4a43bc11f012521c64cc899712e626b43088e328027265c4d289931f72004a1c1c653070520ee3518f86902f1974687480f9c1a30623f4c6b90fd201bc03581df1ba23f742008cb28fd3327c35c47d3837e2e8a3e6c61f16050e961d28b9a8f1f205c2128ad7045a3fa42b5800f1c362f7a3c4cb690d53228441846338a721c943198dae8b871aa44df80db0452054c4da8789064e0ca419189b312ea23c430585c28f131aa44da89bf0452054c2b689c10bee1d544d98f21085225d42e189928d5308a40a983170eaa15b437f87491c4617c431380370efa1d1c3c7878913e227cc4f689fb0d522a4459a89e88f1f0c5c37f85f11ea626844d289af15222cd44ce4789862e1bfc2f8822902a62a6444c8b710f1229842a98e448f1308a454c889916e20c5c37f85f10b86261c4c88b3517ad1d1e502897b13ca170c4cc415382a61e3a28bc3a31841144e04a809101cd054e38a8153101e29ba0a9c8810fa613140a94417995e1c720a9c4170a26054a20bc83b1222105c3a38d5908521fa220bc5170f1222043e98871082e13143e648718e5e3bec1b088770a2e1e242fb871510763124711891115b2068c79088708fd31fa428587cc907722043e9883b0aa5144e28987cc907722043e9872f1222356401b87e9024a20ea397c9110e2a221c397487790ee145e38a888714de08a428b8c49122222f461b87551df61fa477590730a722ce44528aeb167e09543a348bd92221c54443874914dd221e407878e8a2f1fa438a888714de145c3c74887910e1f4c4048c70910f1e3c440c5010fd10846022821090ef295c32b8a62907714640a948238e9205023c4c6f9128e237448b89110e2a388c3c48c4910761d5431389ef0e9230dc7ba8b290e8d1e264888715062e208c3e68ee720e614fc440888710ee399c6ac8788910f1d5448848778e2a30dc71c8b8d1ac624041c88cac907721c438a8a6f14ae2444624883b03920c9c191874710ee27bc38a8c49128e237448b8f13091122063a4891090771c5453789111076) (ReplayFast.packedGroup 6 0xb643a68a4b149e1b6c60d86650f061fd43e785a7101504c638a8eeb15d61c1c1ab871d20aa00e46298a39098a140c45940fd9dd600e42d887d10fb22bac38383570e2a0a4c07e81311486235451c88e7184e35dc38e8447169611fc2a48abd0f061d9c3ea87cf0f2e1d3422582f516820aa42da88bd0df62bdc12b41319dd603f401c8aeb0e0e0d5c1968d770e3a24dc62981310e9a27b2098c7d90e0e0d5c14982f50cf503f65758357065a35dc32e8a4f126e290201cc1311dd600e45758d770e9203f2179cd0d0fe903f607e865d1492329451d4225888e199452d41fd8482322c24f41319dd60bcc57583570e2a186201ccaeb1dd61aac310803901fb293c6528a40807319f4575870706ae0bcc026874b0e3a14cc38a8eeb20aa13246bb847f0c9e0cb415183890b621f443ec82931836149c5f084c5084a07f40bd803905ba0c5c56482a9183a03f404c878308421f3c21b8221042a064c11280ed066601741c8813120be0b6a01cc4251dd61acc3b9843700721084169818f0b991ace10a8193174a0cca355c7d915d61aaa33ec7d915d619f4355c6ff05ba35dc5ce8ac08cfb19f42d887d10fb22bac38383570e2a0a4c31086251dd635dc38e864f08fe2e4460d85270d560aa46d6844b13d91aae383871d17c21c5482a853309920cb40108099023213a43c18765084210943e787a7086e05ec1108215010e0ccc823813f126e03e233ec2f30c6f1d2c02642f385e619f431b86a98eaa27b231bcaeb06ae0cb449b867d05e618dc3aa89ea8c6f131c31b467d95d619f475a894c80bf017c07c467d95d635dc32786370cfa292400186250d3317240d784248cfb19f434c87150e5a000c31289548d331c543968637050a13142808d028cfb1c54396812d12aa000a31bcee715d61c1c1ab871520aa1c72179caeb087a193c3e883991e4a085417986370b5e054c46083d70cfa16bc3ec870705260a8c1968c6d1fed19f617986270c6e2bac21e82930fb21c1c1ab86ff05ba19ee48287f48c6f2bac21e82930fa20e646918d1108fe16c458c81110fb218dc564878315823c943db817f1b2606a231bc2f305ba0bc431b8bbb130918de17982dd1f4d0bce5758d110fa20e6458c8111087a11fc79282931a4616c43ec870706ae18dc01080870f061d9c3bd87b70f9e1e5c3d0894d153619ec5e382f3014a372c07c805f031a1fd233dc17f03523444088839905460cb40f58ed518320d5446287fd00be1a9c56a80f90a4a1cda31bc2a9055a0bc4011817f129a1e0c54d86368b6325045758357065a24dc4a1449f8b6220da21ac4350936127c29446378f6e06a2319c65d0ff50db63c187670fee1de4797836c8c33377c45c871d14fd163600c843688a7167c07a8c7b19ee114c54944d58e62135439943a19a8e1acc1d08c4e88e314ac32e8bc311262b5444c88250e621cd40d986a5027e2a4c403858d08e2104c22e458da00e13840438cf68abf3b9c6ef44d596ea41c2265cc2514250c6e58b901311310c363aa8327196e0c6c02c830c89030c743ab440d8992109411684370ee61032235c1550029113e212822d10fe1dd221bc6470c9612a4235440d986607d21f9c6a90dcd08661a18cef088a09c42f541f586860f141e1800e826b033c739407d997a292a03dc14f1e3901a6037806b0b0e0f2200dc135129a01ec03e80690e8a3bac10c80690e8a38b44a68437149a194c501807b026a3bac0fa801b00fa10341f982291ce61bfc1f5842905ba260c4d086110b6e04a444c889b0d721f0c43781bf16d6113c33d443787e6253403d807d03ea3bac1148501141226d450086530ac618cc1488e7307d610a44cc440d96de27b21f9cb970a023bba1acc8fb1471086651789ff145228d445989e9097a194c49d889b10de19ec28c897f07d6257a0fac07d003623a40fa8201a016280a0fac01b11d201f4778801b11d201f480641c18ca6301a034c07d00d228440fa8cf482bf172c0c78cb2826b006c152815e80fb01a403e8699064e04d20afc069026b1d2c09a407d8d32131403e8c8e826b25c44938cf480fb2534194832300c21d5c34a807b06520c8c0e0801b129a08a4775813513f227b44f289790ca618440af807c826b1a5403d83290646070400d894d026a294c50789ad131e0d6452f815f8bd61314100413586460ca403d85cf086e07044a686531dd60c8c194807b10121a6c16e822904321874763815f07e622dc49788f9130225ec4ba89730a7212f460c8c671b92105c30c889b112618dc10e813501ea03c437b87ef0436103424043f38ca60a0c40783dd1756265210cc6950abe01ea0afc61d072625d40af84d51369070603d894d00d208a453989f31dd639e44048329064626244d3874514e22f842c689dd076101ee4a68069121a01ec3a288d280f72534034890d00f61d2c10c407b929a1a5c034890d00f63bac33e801b04521d2c26586ab11d60fcc4b486ff06520702355c94d0d2e006c3558b2912d11aae4a6869720da01ea10cca630d561b7410c83290d311b7600d8b2911d508664a68a630ca6132c03d8eeb0cfa08a459f889b10de407c10c46ab929a1a5c4a6807b12ce146446b40739b0601cc15c469980361bfa33ec07b17c214e434b8a3c8b6f2cfc60c8be08b1b1a542afc101003607e42f488810bd50fce4d389f3167e))) (q (q (ReplayFast.packedGroup 6 0xb9650a8563142d0b66520853f143d0976199833b021e34a2124c0e1042214fc380865d0fd61c644498ad50f522d9c238423986262cda112c87f045a0922108c9130422242c48184c50a16241a10ecc29064202da108c9130a02240a0fec29b1f5901f603e89a083b72cb44d041af80d601b40fa8444835b206422e402f87d600ba0c6c5cb0802215a098cb17140900be0c6861f0d7a1f342f581d703f23ff430f86bd0bd6075c0fc87451dd604c40d68425005d06b60c6861f0d7a17ac0eb81f90a0a14644ff418d8c3e1af42f581d703f2257c7ff8962826304c44b0870512dd04c60988a350a0a294a098c70520f6204a017ca170e9627b455387451342294c82a8fc907d60baa00fc0e1003e00bc55f41119afa06b421240fd806e1d4405440f98a723442070c9351286142c2808939098a24f204dc1f90812094c25288970b89017e42488930b721c6c0cb834d1c6d00ee3128df0806741dc3ab4003854603f40a0800303d600ca001c0fd00062bac2318a5480672bac6bb870706ae1c7423f803300460b62001c03300462bac6bb870706ae1c7423f85b10076000c01c854f14a100ee575870706ae1c7401d854f06d234bc50b403b95d635dc38383570e3a11fc01980230b62000e149800303d607f2019c7d905260d5c1568021178e00cc2d887d115d61c1c6bb871d08fe046402f85af01361d9433587a70f3200ec17d87f50c620ccc19c813f010e06bc07c403b8b6200cc575870706ae1c746bb847f0fb20a4c156802100be16bc08c809b0cd603f401c87d114fa00ec4e387f50752038201dc293007216c40198aeb0e0e0d5c38e8d7708fe1f64156802100be16bc08c809b0cd604c42e78111178e0b7401d89f7031a25b417b898d1b22084201dc0fd007229f449285b100662bac38383570e3a35dc23f87d905260ab4010805f0b5e046404d866b0ef604445e382dd0fa20e641788f2516323df44c6821d010e299c6c886230eb600ec1fa8c86831b036c15f80fd007229f4575870706ae1c746bb847f0fb20a4c1568021023216c404d8abd0fda06345e340e18c623c9204dc7d905260d5c1568aeb0e0e1c7426e87d905260d5c15687070fa22bac6bb82390672021c691813f00be1c7408c8bc705ba1c54196809b05f20b9417d8c47014a1e4c3d080f90a4224dc4de80e120a9026e3ec829306ae0ab438387d115d635dc11c8339010e348c38e8119178e03f401c8a7d14420ea41cc809b014a1e543f6818d9b260c0a04dcaeb00be00e414987d11a4603f453e83a9138e1f641ab8707178e0b7417b80e11319017e3ec829306ae0ab457587070e3a04646bb847f00422f1c01c85b10fea017c17d809b124a29746868f3480bf1c1c14987f515d635dc0a9862d0fb20d5c156871d023211fc0888021178e00cc07e80390b621f44151805f14ba245c530866b05f23a7c11c8d23188e076c19c8a57010e169c2d287610ec61e9c3cc87cf031a06be06f80a480bf2bac38383570e3a04646bb847f004216c43e88293088e110c3b287830f4e1e643e788bd044214fc02f41118fb20a4c1ab82ad00422f1c01980390b621f44575870714ea24846bb871d05f611fc08c811102a6296c112862d0eca1e0c3bd87990f9e22f404e82f2822300cc1ab87d9178e00e453a82e5138a0a4c575870701fa1c5438e832d05463d9c16e87d11dca038621281af0d662fe2019c5b10fa21f64575870706ae0a4c6bb871d1836149c23f803309b204442a2825d178e0ab401087650f061e643e780e1117909760888aeb06ae03f438385270e3a35dc23f85b10a8a008c3c187b705261fd46cb849e822303f41518d9504ba0e245758d770cba1c1c1ab871d0a4e306c3e8811084bb00e4698803395d616c401c825d11da03f451080330f8e1e84383836914fa0dec1ab8d770fa21f641498d9305ea0ab404e805f0fea063419a425d86f62bac07e8d770cba1c1c293835718361c743e88389075628946c9811185ea04446d9825d02fe355c3e542f580462bac6bb870706ae0bd438e43ab8712008c5758d770cba1c1c1ab871d08fe149c60d85b10fa21f64149836900661e0c3d087c70f6e097402f82a905f206a4000817f1da1017e575870706d235dc3e88293013a1fd407c813f00bd0e26575870706ae03f438e8d7708fe149c60d85b10fa21f6414982a3178e0ab416e82f905f6008408c8c470eca1e0c3b387a70f321f3c45e809d0fea017c1c8818d125639ec5f3853114d506361d583ad031a145202fcf251632017c0c6437b95d61c1c1ab803901fa1c746bb847f0a4e306c2d887d10fb20a4c29080df0a8a0dec51288cd0eca1e0c3cc87cf1b260e245e382ad05f622f21c4caeb0e0e0d5c38e85451aee0bd623f82d98b620a4c0fe425d8e0e0d5c14983351b66097446241fd83fa1fd212bc59b145509066b281e28263162453340fd9dd62bac38383570e3a03f448d8d7708fe193c2d887d905260cb409889370a8a236412b8ac1032e090416c8a4f0cd633342c48a4a85b30d5c1968aeb026224dc46c87070e3a35dc23f85450b621f6412b8ac104821d9c3cb87830f9e0a4c15487151dd6415426c80390fa2306c26988bc84af0d5c1968aeb026224dc46c89130e0e1c742a28eeb0072314c07e891b1aee11fc2d887d105260be417282f505f6311c4de89ed12c6) (ReplayFast.packedGroup 6 0x2efc57886891a0e06740958a290ad2112c0d38f8d0fda1f2c2ef41a78e0a0fdc242829710e904ae5b885751f1a21e43e58297095a177a002c05d0fda3bac037870518ae1d241038005032e04ac3d68071034e158c68c8a4e834f28a418d8a3080e30d341a880710c3a0f1c580887715dd04ae0028197054601743f681eb1dd601bc3828c570e92081c16685630aea15c446c8a4f0cba2bc40d388490bf60d8c1b28abb1136036438c84450a860e22002c32100ba1fb40f58eeb00de1c1462b8749040e158400285630aea15c446c8a4f02561eb454281a78be619742cd871b0512226444d8447088a213443c886f0f6a07f440f8bbf15e221f4207841104761bba095c5f30cba0a8c2cd81eb16b63a5402f834d025621d438d82891132226c223884d10de1ed457882330e510016151805d0fda166c2d781eb1dd601bc3828c570e92081c38a8561145228c445985690aca093c32e85f30636226444d8893109a2dc443787ef0f52196c22387b510220b343d68b5b1d2a0d340958233034e00140c0876902fe0ba434a8123086a1772174c1d10e8618741c8833284671c541198d211d160e32166ceeb00de28a42b2856918ae1d24518865d00ba1fb410385f30b5e1c54127889b10de196c22387b50f3e227c3b8889916e21f94426831b0b3607ac2b082370d2a1d0c1c882cd06c608ec374859107c10b360d3887d1b8e000416682e9058908de2ed8d211b8d01765538eeb18ae36743d6802f0fa61d2400d861f0b9e07ac0378705040e25340ed865306c216dc44c889b0fb61f9442f82df1b1a35441488ac900ba2ba431c863d02fa16a42d58237059206a404284630f6101760cb87d31dd6315c3a4806f040e1c5422c852308b61c442ce85ab18f2172c2e486910916017411981a90f62118c04284dc8fdb292c3e68a2c8fab260c3e6897e8fa7293451787cd8ac61c3e775806e8573379415c463f9496293c4c188511d0518264228b5912f5156e5018cdd149515666398c5d13c504162ad88bf0ab20df4082822285f30be4304424f946a28ac5188b17049d182630481a30c7d023e00b808e846b1c3c34b8bc91fb2332c3718235128919a60d1829105c20a9c43d87d90cd201da0c3c65d0506061a0d7c2b7056a35c41a481af1ee6047c00a801700c91a66013878f084a19fc0f08615845a357a18cc51719362d1a182cbc1164a331a0f4c31d0c4a35d40228305063207a21acc625005e016c34c406f94720d6451384c500dd161e6a684890e6606fc34a861480df28042858a1480d701bc03585868f97111c3de81ce8f8f392c71847c1a0b617223dbc9610ac6258a240c481196d1e5e1858ab08f233f3c577478b845a10923c4c9a5134e23ac7db8ed68f0f253400d8ff88f07373c438476586461d923bfc03701511df6500856314051dee3288c6284cf099c4e547798d3e1e223b3c3c7204e2c023b2c0af156210923b1c06f00d637423b0c7c114611d762a7852a8eb719044ce475992c628a44de80bf20cd09fe30e83991a5a09fa2fcc5f90c0e238a2fcc98b0bf2299239bc425098a0784590431f815e0c7c6f341d783ae1092390c9ff0c2228c2384c6f70c22080237bd01512d50f361e68a028dbb280c4c18611149d0f363008a4a83af075c41a40b5879a02d235ac1670b611ace2d187090d3e3ca439888a7114a2dc442d85d909362f221f4c3e917a50bb60a9871885af0b5c16a81bf05d9196e3518f8e8cb3196c32c838887fb2d1432341ad8fe22bac82a893b0e321c7429585290cca198c08783fd0936013c0d646ab86be40aa341cc111435095e12b8a2c85db0e44176413b8eaa3cea00ec2df02761f9400e467d88c60e222e9ca5b0e9e297a277c44507110ebe2cd8bd886db3d644bf42ed9d5a3582165c1c90e62229c3f28b710bb62c7c2f086f5059623444ff895f05da2ddc69285d3075e02ec31142cb839210bc4ad84ef1e95084605f82ed059507f610881fc81c303841b6445384220384229467b8422038441d42358422038411a421b8422038410d451d81c2084428e46798422038433c4077842201da1d9c21101c20eca335c0e104222c42244c21101c21222333c0e10422222227ac21101c213d231ac0e110b118c607082110f21188e10880e11529002e07082110015186607082110d6916b610885ac82d3084407081688b8b08446df45b5842231f200ec21101c200722d8c21101c21bda14fc0e104220a7a2a7c21101c231ea09dc0e1042204ea298c2111a19145607082111be5140e10880e10ccd066e108819a801b0384108800c880b084420244dd81c2084457c44d38422038431a44ad81c231921dac21101c20ed2252c0e1042231fa24fc2111899001e1088006890b08443ae447184221c82231c2110eb5112e10880e11525111e10880e10f15111607082110f0d110e10880e10efd018e10880e100c51006070876487e303843c1404f81c2013a1d6c0e10ecd0eae0708abc871303843bd437b84221d62103c9ed040e27a21b4c50114950d5e6518a630bfa282219dc6210d0606da19cc60116390c4e07082111332283c464897b13ca13d44da430381c208444d189bf1fce23744f78985095a297a17dc36f07790bde56b84850b19056616b815905a50bd632684a7090d0bce4db89d10b062c32075c3f101d50bae0e281cd130d)) (q (ReplayFast.packedGroup 6 0x1a543a18391007e0ec40ed804906a20d8c1b280710c3a0eac3d68ded08de08447d087b680933bac62b8749017e081c00287d500de1c1402e856100c61a543a18391007e0ec40ed818b021606842b885750fda1a8c22287ab0cf6158c46c804903ee012c11087ff02d206aa110c7050ed507de0248283075607dc331905080930a0c024866520a207da01fceeb18ae01740c580050ac2042c01f80630d2a191c10a8743072201bc0d085710aea1d2405f87ed0d4611143d5867b0ac6236410387d505061c146d385250a8615141d5836303ee1ffc3e883370f1618720fbc3dd07c20bf40b84063834215847758c57000a01740c5810b0fda01bc2b188d90ae215d45b882070faa1d2405f82830e0a018c2a185450dba1df421785e1038e11141c483630cca2fc2085c6170d7a385c3688c85174630ac6eb8645112e193446f8ddb03a2078a031ceeb00de06842b18c570e92001436e80630342062c7758207000a1f5408582fd03571edc3b28e728217018c775806f034201740c58c5716e21f9410380050faa1d2405f82830e0a158408581ab00e21eb433b87ed0c2e1af470b8c851746102470888df0f8106ae74d83dc821701bc2b188d90ae215d462b87d50ac20e4470b8ba70e861fb401f86c50356003c3d684a303f6063c26b879709ce1732031ceeb00de06842b188d90ae215d402e862d16e21f9410380050faa315c3a480bf05061c14396856103b60d8417883b1167e0e4444d8893113e385c43787ef0ee21fb47eb83e50bfe10c43328663038606ac03181c709da1782031c447088a110c031847107121fe43e78297021608841db41ab96f60e6c20284468343017410380050faa3bac62b8749017e0a0c03787050e2a28a445981a10d2a1af40a781ab03b60d841788b3f1136227c43787710dce16441f241ab84663bac62b8749017e001402e81a10d7a053c3168c690d2a01bc51485650ad21c54459818b0b5e2dc43e182070faa0a0c38282a304760d8c03883d90f5a072458f839b03ee06ac3d9844a847727fc4578bed0e3908ce02e8eeb18ae068436286c3001e1d2405f80050d7a053c3168c690e7e1a5438a88b314522dc43f287d500de1c1410383b1127e076c3d6903300e2257c74d8ca6834306847758c570e9202fc10380050faa01bc3828715116615843a1839114520a0c74d858f07c106867758c570e9202fc10380050faa01bc3828715116601742b0874307220ec40ed8a2903160a0c1a6835100e218743d68de307960b9c007858f07c61ffc5758c090c9e191c322878b08be3e8427f418b9dd6315c10380050faa1d2405f828300de1c142b08c7919fe197430381db04761c6444d889f10de1dc45f28bc10d2a1d0c1c8818b145216441f083e300e20b9c3d6418b9dd6315c02e8561000a1f543a480bf18f21974103806f0e0a08ec38c889b10de2f9434a874307220a0c24b889f0ee2224c3f7862d0aea08cc0d0804906ca04541f082e702161eb40e8861d066e0cd412f818b048b1f242254233800a1f547758c570e9202fc63c865d040e01bc382823b0e32226c4378607178212e43be41a19dd601bc2ba8563040e315c3a480bf18f2197400287d50c0e1c1411d8719113621bc5e08283092e2f94426886304660b9427d8441103e208422283ab04be0d8c0d0824484673bac0378c570ac200143ea8749017e31e432e82070e0a08ec38c889b10de2f9434a87430722181c67f81db109a218c3f28233030e0bf401b80a90f6d08ee00287d51dd601bc3828c570e9202fc1038c7919fe076c303865d109a218c3f287150ac2369c45985430a8a08ec34a8743072208cc0c382dd05ce0bf43d687b701923efa119ceeb00de15c42ba80050faa315c103834d06c601c41c487ad088a324c131823284773bac0378715116615c42ba85450a86369c00287d50e0a315c3a480bf040e33fc0ed86070506359c1a6836300e20e243d68445192607141cd823384221eda02eceeb18ae1d2405f80050faa01bc382820700361f4c329805d18f22f942ce886b15d6216c6a98718817f1d84527405d8fa63bac62b874900361f9400287d500de1c1410387150ca601746d388b30a72148c2a18545017e076c36e8260817f3bac62b8749000a23643b287b70dba00143ea820705fa3bac03785710aea1f4c329828318ae1d2400d870516d22fc4435836300e2216c1c487ad0c72111405f86f515c101763e98207000a1f541418eeb18ae1d2400d893b113621bc76b805d0f9a1c8202ec0051dd6315c3a486dc800b3bac0028c7904763bac62b874900de08cc2b18a4f000a31e4382820700ba22642db870306b20b9202ec20706c201743f68eeb00de001463c86250e0a1f6c17487ad05222e0c43c81970b4604ac3e942e99dd600147ca8c78859b0484049423380ba3bac0028c790c4a01bc38282070e2a22cc11982cd032a2f6c0ed8b3f11321f6c6c68f950f590b36775806f1452315c3a48a3100ba1fb43e981a78ca6069c604423b9ef6076a119ceeb18ae1d24518800518f2189402e819702561f4c3298eeb18ae01740028c790c4a065c09587d30e9201bc5148715116628c43f687050e32069e44d886f17a904ae0ca85c8800b01743f681eb1dd601bc3828c570e92081c2cd8005129a076c32e85f315360d8444c889b11260a244268b7110de) (ReplayFast.packedGroup 6 0x8b428940b78e0a152406f871904560d3432783fc816b187c30b801b05da2fb42f8861702a61822046c08d016a1b1c124408d8616367457784a3016e0232124cb6103f1090e3a4894c826304c401940eb81d6088211cc4f904ad08ae3828c090e3a2cfc81d8e6681d703ac0d9cc03006503ae04b874b09b2033c11c81f881471d2404bc0a30eaa03ac38a84d90066142c287857b026a256a04ac7350e620e4434a8dcd118619bc30986471516025c11580951b4104fe56a87a90e6a1cc40d985290a5604fc24e83b28263142c27c89fe821f3e040a040a3844203ac019804d0e2a1364087813104223dec051421186161c5401b8b150c521d5c4a78c6a826303ac0878033009a1c5426c855f1b3a202412184cd00de0844098875716ca374a121c033009a159c2668448821f043c075871503b61d5c187881c84231c541088756821f03ac0198715009a300c4048d81014503ae26c803301d63b9c22440eb81d600cc38a84d9021e185c13084e31d31043e0198549009a097c4528aeb17861c5426c855f0ace1fc429484750e3a090c295810f01d616bc124826104be229c5b88825114a00cc02685670a4203ac38a84d90abe1524270850b1d3200846c089b5140e282c4bd8f850d3e06b4693426181d60134019854909b21c54310850b1d3236041528b290625092601283f9009e2034124425f806601342b3871509b2157c12f87310a160984503869f0eaa282a12fc03301d6013426c86170a163a6415282608493142c20e4087810e043407b40eb8066097c075806f04923ed4019804d0ace0f5c38a84d90abe152415e88a7114a2bac3f88bc30e3a14a42958475021e090c7e0850b1192281c1f8859b0fee21e4107829106d50af602680330ace1c5426c855f0e621d546d1869f1b49092601980eb00de097c3aa804d0ace13646d2850b119228141248e9912f60c9c5f74131914a2bac6d2850b026109ae6dd803284bf00cc12f80eb0891097e12f804d0a1609864da8b3913c9097e075806f0e2a13642af8549009a2294575871d0ace3f042858b1713ca282c1b08db71332187483b871509b2157c2a4804d114a2bac290871d069a142c14289e506c2143c4cc895b1e4206be19181ae81a303442f485ed03261a5435f88c720fa0ef20fbc193090d05ce5258a4f130617fc526801b0ca618fa075c4d91dcd00ce0198755006605cc26c8a4f01d63b9c0374033844200d401984d91dce01bc0fb8a4f0c4208ee5948c8e806727b4501881309b21c5452480331dce292c037859b03ee293c7b58f9303b60c8c7908b29019e260c3768db5137a391c17384c30c3a06bc1bc8233844a07e2019c0331dd601bc0fb8f928067136438a80328443136473941f783b627b429f8a031026136419181f714922a5c302865d17d639cc38c859b0dfe226444f8a4b0c3e213441287711012260c01b85bf09c226f4141819701320b9c62882bd19fa0de430e41f783b614fc50184d91ef6260c739832310262ca406388990e3a0d3415a81b103f103ae38a872d0daa1d5c0ed822103ee226450184d901d60a943128983018e39ca075c22103ee2264412884d063a1cb429f86d51406136438a8f4114922a5c302865d09c216fc04c8aa7032e00dc07582bc8443136401a8e7283ef076c29f88130e321974524893b149a193c13486650e3a34cc26c8983063a1cb4501881311b239cc37f8cb71982031c52588a70aee1ccc0fb83910c3a32b41864211862232da0fbc35b0949076e26c8c8e838b269c4878b13176106ae34a85e882e315e40d9844a82d305a40b841a18d4e07145bb418b8a6216ea0b4c4430f5d053e0338486817f021c29540718be6214c4358b0b163e0fb42428ac480d717cc2cd87f50f021e143eb885310d6217c113878d163e0fb432a823480c709ac826405d941e3d6c3178a52809701ac3a14049800a1d2c7758c56807f39cc3968882800b1c542b082071dd6315c03787490e0a00143ea80bf050600fc43688990092369c45985390a8615142ba857111b2017463c8cff0cba2f940ed871b0d2a0d8c03883890f5a10a448f8743088a07143db83910095017602e8eeb00de012429c88d90e2a22cc2b885751b4e15142a1803f1132200410380050faa315c3a480bf05061c140ed836105e216dc2938a9907ba0e24327844507360e543d6840d0c390176775806f009214e446c8715116615c42ba8da70a8a150c01f8899040e00143ea8c570e9202fc14187050eca1edc17e805d0e360d8c03883890f5a11140e2839b009708443f3876f0095017600287d5040e3bac38a80491166369c3b287b705fa01bc29c88d90ae215d42a28543007e200462b8749017e0a0c32986650e2e1f4c1c483dd088a0e441cd83950f5a18743c58790809300fc44c886d1002081c00287d51dd6315c3a480bf050601bc3828561167e076c02487cd0ad2159458b88d118f2070438c871d0fa61994331836500e2042c1c483ab0f5a1fb40a7844505ce19ec8258f9880933bac514877d00de1c1462b8749017e00fc44c8207000a1f5459f81db009215c42ba88d910021c6438e866506ca01c420083890f5a1ebc22282e71f3214240b8404b8efa1b74668404980de1c142aa403f9dd6315c3a480bf000a1f540378705040e15843f2805d031606842b1857511b2042c3f680630cf6)))) (q (q (q (ReplayFast.packedGroup 6 0x17e453281a30a660284070880110061f6c4378b831b1a02f45e040e194ca038452b81eb0bf20284525828305e214cc5a380f90fba21bc3738bc10cba29a436c8745073e29aa07cca6501c2295c0f585f90142292c1488283034614cc2fa8b831b1a0d3408d8a690e56193c3a286e9060a29ac434847d073e03e456a8acd1291038614882bf05e20a8c2998a65050607ac4708a670c1e0bbc442888b111a212c3ec886f0ee217d40708a57034618cc17c8b8314d20d340848b4d1781042608c84790212013c1c488390aae144426f818a81c30a8c5328a670c1e0afc0f582ef111a1dc4445886f110a1f6429985af0272038417f8b83073e0e6c1ce8197029611e4098414b9dd618b414186e717821a5430c864f0922191420185cc82730a441518a650c1e0afc0f582ef110a1f642fa888d0ee2222c4378aeb05e214cc1418a63183229a409c86e71782130434d847f1dd628f436c8a4b0a760e744a441398546299430782bf03d60bbc446877105e20a0c4708109149504c652b8a6705220a8c532860f057e07ac17788850fb217d44468771111621bc3f882f107ae238431680e105fe3b24451837507360e7408983f108020eac4a488610f4e1264249808716d219b40cd8eeb147a1c1429740e1869a0d8469c8a688143238414182f114960424401886f10021f6c29981a301422e0c6c68be5017b0d345a68a6881431b5c24c81a30b5e11e414882f105460a0c0f583d711c221343e187db0fca2bcc5da85b9198e07fc66d88b1055617d408d859f0b66113405083fb093e038405e84dc8213165c1f2811b0b5903e617881a305d60e6c28d87bf11e5038e0718a1b000e3c52071ca4b11de281a06ec0dd01c503ae68888930f521c0439a83a306c205c43d1852b010e03aa071c2a319ae0134380871501960d84263842500de050430e80e30e6a1cc42bc8f8b072220f429c8d1111261ea42948d3b0a56127407681711e161e8c1c78087021203ae0f7829701ed038e1518715098a050430e84c700de013406588a7114a1f945b88aeb1a2210f445985390c9e292c3ac8983081a2f8441e85a30672280a06ec04d0e021c5406583610546001c2bd80dd084a1314263882700de00e430e80e3114e22943f28aeb01f21d62071cf8b1dfd0376773895d136e160c06e4039809a1c0438a82a3065a050401c857b114a2ee2065c9ed196a001c26289e6816f08b46008c330b1901460b283a300a102d61b087011132229c688871b016a151432c401d873e007205ac5790aee1112053cfdb080d028e04282c6812f185c3f44071933a28ac4bf8cff13d1001e05180071299010600d8b9905d900ce614800f832a029a003c22109d6010400780eb012e3bac0378033000e087428580711409001e1108097000e028c020800f01d6136438a80b50c5208ea05ac74b032a029c0fc80190362085c02c8e691a160c8c15a40a783f208b47d1864704e6079a04ec1b11562173404c8d44800f00cc7de80a30066003c0758ca9113621bc70f8da300661524775806f19522264412802516e208842758041001e03ac63a8c2d000e2814614897a804b009401084e080e323246d18007136901a62358348800f166c0034057936a281c4bd8e911411010e0218aa11bcd012e02b837708d6088a020c26b012e1d2c04b874900e2012c0078eeb00de00cc0d980db129a36047c2806900820b7c039c2e112f10106382854900822cfc65c404185221c1444c87c30fb621e476285a50b4e32e438285491f92027424287770a1625ec0208b6c80e3003c6d1803280d303ac7da8032809700cc0078da30066025c775806f01d6003c09884eb0096028c3a580690e0a152452b88dd137e3f9c4f7822b05be3f2428788991126227c04e87e510f21ea43b885a50b4e1214238879d0f4a01c42958073026e0e7469b4073818a2d3c04340718f3a15942b4844b018a2b82034c7050b3601a444c8b171b4901a643c82911f69012e09884eb001e03ac04b8eeb00de00cc4c989a511763d0c4d18db1000f1c142a48b170a1619742f9831b1132226c5758daf17d606045b8886f044e0a742098419000e12141f680711032112c34b856908ba1c92007c1db012e090c01986d502ee03ac04b8eeb00de1c142a487150e96003c30b861f0dfa02d465c80370d7a385c05b856111261ea47da85290a1611444bd80a71b3e01cc349861d19762bf4461806901d212ac69f400f812e05dc0758eeb001e00bc35e8e170bd217ac257804b087206ec7f982f48097012c120400f9aea1b5400d80970e9600cc775806f0e0a1364007822116521bfc3668224801f025c3a584d90d8e1b2439e800f019605340a58e730daa006c01981771dd601bc382854909b22ca437f84f705ba038c0c6822481c71b5400d8715032e223c1a5861d00aa1e0a065c0970d921b1c007803709b2088459480cb01c6303409c417782ee35d40bb80970e7e17ac04b874909b203ac39f817703ca006c4a6874b1dd601bc38280331c2209c411884d70d022ca4112cb3d02a6048c3a341e59dd617a42f58e1109ae064c21d858082ef025c3a4894d0e821cfc3a580eb1dd601bc38280330a921c5430b861f0dfa32e401b8f33016a02dc44f877101be18741a881e481bf3bac1e4800f01be1a4c0bb8b5301d207e404982250ee9037e053864708ca) (ReplayFast.packedGroup 6 0x1884474870b162a02544528aeb20462cfc06540958c422c54026806f0ace0664474809f0e16037404a409f813e0664050c6170e6d027e0cc809f06221284213409f83323ec430d809f094224c204fc06f009a1c2c0ec8139042e224c3d48ad511321f6c4268fb10c3623a46ce8cd7057e0cb40ed800519a603ac4d088d91492260c4f68963145229341b081a315be15f4356859d0d5e02842de809f02e2140c2a183f90a2903ae3d48ad519ae1c2c29c813f0eb614e41b080210142086c4c280eb14b1086e0d19010842f302438d89a106c227b20edc4c50331073600d81cd03b504e638a8d5d02721d5a104c19900b61e2c212811317ed046608c86d283b30664327878f02a504ee3a5813a83771d240264199837606640ec83d703d907660ec805d0332001c4f3830f000e2fd20ccc1d900ba03be0038bfa81d71c14688836105e2224c5c68ad50f521ab4075852b0a5202840b880ef08b606642424119878604620ffc77308d20d220f6c0cf191d06ee0dd81d99ce6009c2a941bb80ba001c07f81bb062a18aa0ddc05d000e3e5450c8a1f0cba03fc773806f0e0a415438c889916e21d5c02e80071f2a28641e38fdf1436166c2f98315078e3f7c50d8d87037e07642ed869503a206ec73941e7949e27b452489a1149a2df44c141d391ba17cc344402396e213ac2808cdc8043008401182ae839f388c3a88eeb0e8a315c3a78229009a3c0c452885b115221bc0e7842503ca0d344568771003608540c9833d05a60b7418a8317206e337c32181d283cb1d3c00d82291dd61cac3278069042a18ec1ab8a6c80d301a41a141cf820a1092097c53303ca193c395834d0e8a01343a787510a42009c05984c518ae074c097869f1e0e152a097c47f0e161cc44538b710ab614ec0978a05119226644ff8a070c6a166c218887909b60a5c231412f8e161cc44538b710ab60afc26c8f690e6222a443784bd0dce08f44568771114e2dc43ed850113d226744688a2b04ae22bc13e8389080204bc5d987bb088a1e640e783a300020a540ce8c35014a0ab20f2c745009a1c2c3a785330a42023c05984c503a6315c0f28a2913fe2e5451641e58e16079439888a711522dc443786e10b26156a0f2c69f1e0a152a0e9c74f129902ce6ce8698811f1d3c4a6804d0e1614843a78751004e023c05984c503b502ce395837f06fa1d3c00d804d0ea2009c45388a5115207345b8885b10de131465186e118ae12cc05983eb1c46391431c8d9b08a2102c24740b3809a36740598e451bfa366a047c74f0036013438587510a42009c26281db114e229445481cd16e2216c4378ca303a6131462b87270e9e1a3c00d804d07d6388c722863b18c2366c10a83c508160d24274846b011d076e290801b009a1c2c418801b009a315c7818d9d1edd074e454886f00361b8c13b88a716e221340268045039a367418a8e231c8a16e40cb820908490736454886f114e2134304903c816702cc21241b38b620b7c1f28f9906ba13ba0d2c45b08ae19f20cdc69d1f1d028e1af82a8811302240514009861200245578928831b193c672415d89760572082c55d0209062e31185d8830312d435086e082ef2ad421085730b9905be0fa8165859a0d2a0a6c36109120a440f6414b8776118209cc3b915c62a940498a9e8263166c40a823708ee1ee4220411984de09cc2a08343059a0b6a08bc89911261f9456a87351fe1044e325864713b212a446341098a72038207cc6bb08490386263806e817b02f44db80e1136902f626280bc81c3142c4de40bd93723ba44de40a18e162cfc587836100aa0abc2958529171a043424e80ea809f0b0c11a402d9132224c3f787a90a5614a407980f508b6116443c85ab043500ae7758980803f07341cd82c48017002c3a78a69149614e40378ebb1e45002e52b81a305e207ac4708a650bf20a0c050801f08f2002c53386fb110a222c446884b0fb21dbc3b881a50a3607fc015811b009e2034016816f198e1bd42cf844d0b66106a016c02d149500ae1eb802a805b193c17886fb111a1dc43198a69050614cc2cb8b6307c9002e53281eb0bf2068c178853307ae292c2c58597005a29ac005864f0cba1b5c534872b069a3b2440087fd0fb62b542bf82a6801712f42cb84790506068c17881eb07ae238405e811b06ba013c406800b100221b41f18be504ca0e8c24f400b83460bc442687db060e331c26f800a817b3b245798800805b292c7758a3d0a723c5200fca650506295c0f585f903460bc429983d7003e00b43ee87d910de1dbc44286e71782183466d864f0cba11fc3308a6714d21cac36c8745069a29ac76486a50746045c4a4402d803e0284532828314ae07ac2fc81a305e214cc01686e9060a21b4205884d0b721bd42d982ab1bfe286a016c1a305e207ac29983d70c9e197423f866114d202f443687c30a361cac1a6802b805600b205ec28303460bc40f5853307ae1b9c5e0864f08fe198405e8a670df6222c3b7851b19b62d8c016c8e11d920abc016811303a61ef41d640bd8c9e0f5c39586d90e8a0d341328a6b1d920abc35283a31201007e532828314ae07ac2fc81a305e214cc40088030ffa1f0c3ed876d10de2b5428d81ff0c1a1b9c5e0826314ce193c32e847f0cc229a4525872b0e8a0d3453582a7055e1a9437981190a2e007a050ca5703d6)) (q (ReplayFast.packedGroup 6 0x1d14005814e802b004477384d7004e01bc3a2804d002a159c01a401580223b9c037822d0e8a01343858ad708a21dcc6b684d7004e1d3c7c588a50fe2253429780ed1dfa39643698c7107d60182008c0050022016434a84c5098e01bc2128c011dfa048407680150ea21d14423804d104e2b5c38584d508a2350445240158022109477e84c7180203b41a6806f098a016402e870500920054028874b009a024c0408ad68127193c7e88f8a8103013402487050d2a1144049852e802b00442128c01045a347c262805d0092131c03787051dfa03b4090834d00b21a5400a864f0cea232c3ab86bd0e3622644498b710f52156c084852a802b017400884251dfa03b4263806f0e0a13140248ad708a214bc3c6889d10662dc46008121002a01b4201808102ee016434a84e9056202bc15986ff1e7e1bb42f3855b1d4e2c5c80b40519dfa3004090805081272a1c39840919a2e0b247e689e880e7333c51540598022230c2124011884a00442648341098e11ac02c843700e61d440a580910dd61afc0ca86928123131403983bf098e1d446ef804d002201bc076867108a2315c29787f1114a3e2a039c0110682131c264846b00b210dc0aa80050016121c17a80670e921d1404a40118722001405e84c700de0044212822d0eea131404080910b1a2b5c6b68e590ee6120c34a814b1cba30cc026874f0e16315c4a686d30e76233c45388a90fca21bc04f80a1012606fc05682911ae601cc16240ad932e266445789728143131400c8602813f131400287591fd60fac0df8092812310943ba83e7084a1dd4234864f069a131411680190022131c1c882510122397436182f50e920256349819506b2042a048c05d00923f4c0264081845a123417b4011899200441b78ea10eea0242008c4c700de009c02e87050722001421284c50eea0d341bc844f0d2a002c1e5804d0e66229c4528b7115d61fc40088ad702ee114402485290a72246c609865d149e09542ad401180ba193c609400b992e353a002c199098e0014005831503323ebc212400b800a0f1c3a58745001600440568c011dfa08b464b81211c362bbc028c251016d004621281988017066421280050e8a1d241e3800b00220b6c0ee8c0b1b4204840ab8014802300143a483c7033200446c3831700a2131406a40518d9e056c0e8401183260594605400b800a1d2400d806f00ba1c143a583c703322f7c0f084c51b0e128c2f7894d05ba0c5c0b78767042a064437e834d1faa17240a981e71cd62bec44d87ff10be337c3219036800b0664212800500ba1d44013874f00de01343858199020a002c0088827098a02840408051045a083408c868480a301743a7801b00a2394a040c3151b020562028c74f009a3c0c4538b711a0a22b43b888a910de3e144a6808f00a2413c0408bd7062e22bc1788283038e0b4c50488c90dce0e4482485c4811f29345258a290b463b3a040d04f0c122f5c32788af05061cac4ad834d112100460cc800500ba1d44013874f00de0044059801b098a36744a6874f167a3dbc3a781e7039a1404432401180160664002805d020a1d3c037804d0e160044262831518ae0b4c0ac80950ad623a44a688a7114a17c45b887f1010208b40978b8103fd020602e874f009a066400d808f0ef63912008c00b0332001402e81050ea2009c3a7804d00de0cb4049801b03ce159c00889f114ae02044c340939e7e3ecc7f081bc810301743a78a65003621cc53140118016001402e8751004e1d3c037804d0e160254452801110963ecc79f808113de25e44fa89970fbe27ca040c00b000a0174013804d00de1c2c3a7809500223ecc79f8093114a212c454886f10b61fc402d817b0332136404089731316261445b89830d3e040c4c486510d66066c13382351b350046454886f114a216c0cc8105004e1cac008867f0c29024e1bf833f01260b6a04acf8b1e050206005800500ba009c04087751f663cfa040c00500ba1d44013874f00de01343858f03114a22a4456885b10de1dc4008834d06fe02041a5839119b20bc4658894c8103066426281ce8023388c0cc81050e9e1cac34781e48017001402e8751004e1d3c037804d0e1606640df81e10326075441384c50022016c0408f8b02262294454864f08d21fc44378c010eea0b4416780ed0a5614bc228864d0d2a002c16b8ec10ba5002e4f889a50016261a040c05b00ba1d3c026870b00363c0c7448e2716aa307c454838110de3eea02dc05d0e9e17e42e98a570bfe2612028cf8516aa1f1c8274011800a066402e84c50b0a064c0c781e100321d3c0088e070d9605e4393868b03ea020423684b0800b00141888b05084e0ee40cc84250326302c1a58e1b06e60052008c19900b610941168112800b1c543ab8011013e066415f80510b8613140a9806f000a229c4528b7115d6302441e855a800b0014026806f0e161cc441e900d1ea1014638a819900a210340288199009a01bc385864f042e224c56a84c5033201340028f8b084901460cc830b00a219cc55a8ac280a30664212878b0ee615ac0b78aee8023027c38a81990022016c2068425041206c448a40118e2a1d5c04f806f0c4223a404a883d149a292c2d1804d12c6280c4f688d90e2a1c2c58a857b19ae26844c1836100220f3402880b50fb62dc46fa81c303150256026806f0a72) (ReplayFast.packedGroup 6 0xd400a800104520204625874b063a01343aa801b1dd601bc043808b149a1b7404885070e61024602e88a5175a1204524408b8ace2bec64440878c9e1cbc30b81b68103009c02e808104aa1d5a040c035000a0054214802700ba3bac037874901021314042c00100361bdc0428653201d021637b8afb10d6404438486088103001401a80150852258c50184c5028501e6262801480ef26744f48d7f12bd01963ad89a080b322643f2800505c6000411480bd009a045c048829100f100d600a861f098a075a00bc005017a0b8c3a2804d00021d3c00d8eeb0452135445387e50eb21d6c1488091115a1dc4452885b0fb601bc80b80170a0a21e42ce8968802f0a445648a2f146227a44af864304f20e7c27986ab1a4a096c28e4015802a001c02e8745002a001c02e8751002a020400a800700ba1d3c00b8005017a0134000801b004e3b9c0378229065a0e7c39988a7115221bc4a680350a6a159c02880ac806b0054003805d0e9e009c4a6884d002e0004002903d006a025a00bc04d02ea0054003805d0ea200043a7801b07de187c00a800700ba001405e80010e9e006c114839f0e66229c4268fc51dce001c02e8027000a02f4037832d0a6a159c28780511aea254a00acee700de000400280bd143a00544f3801700ba1d3c0138a17133601640268583167222a4437806502ea28642ce865e80cb287c00d89e7146e25f202cc01700671d1402e401780022874773806f002e00cc50b87490036287c329804b824627f2019c715002a279c0008a1d1dce01bc1148005017a013450b90550b062ce460b88a5143e2bac83b8b3f1335005e00b897d142e27f428c83eb12b9005e00b899b04aa287c30889fc802f07ac00a89e7000228741148005017a0a8c00b8657151a36343ed88991c39005e00a89e706c2001405e829105ce17c438a8001143a233477382291432005c0268a1720aa2cfc54e889b113e065c0cf81f310de1dc42e48b4707ca0f74327816b07361d2400d8a1f093e1b9200bc39f09ea35342c38d3505b100563aa874b002301344fe8a1701fe25f450f861100022874773806f09a2003e3a8805c80171d440a3805c80030044773806f000a02f4196800b00ba001c382800107ae03fc4be8015002e2864007859b13362a3414882e1076a287c3a6804d0cd20d9c3fa8076802f0054005805d000e00440008033009a005c34f8bfc80671d2c0004017801601740038011000203fc00280151e322334773806f0e0a160c39888a7114a2dc407780170be218842f081ad143d005e00082a518e10056005805d000e004400080ff142e3b9c82a806f000a286c3a5804d0b06005430b80d1002e1a5435f8145171a052c327834d1802233c0fc8e76802f185c5d18c2b00c6375c326401580223b9c005805d000e000450d874b009a160c50b806f0e0a286400a80591ada3e2c3278afb1149005634a86b7028a197450f400f801601740038011000203fc773836f051a3a846b8834906860bec7b9811f002e11ac03240018016017400380111dce003c00a8749000200cc50d86bd15fa07e46b686710096221c7004033810a0d34000801100160174003800f002a1d2450f8a171dce01bc00285cf0066286418d8197056a38dc19180d2810b0004008800b00ba001c00780150e92287c50b8ee700de1c1482a80050e3a226c43780870066286c50c865d0be60c6c0cb808505ba0ad41bc89fd16b21a5411940858016017400380110002003c0028015010e00cc50c8a1b017a3b9c037870520aa1c7444d886f0e92287c44c8b710cba0fb44268bbf142e0c6c2f980d913ce2334042829b053a022c1ce82c1088e2c241fb81fc81171c7444f8771082e08fc0b3816b0c62112a043c0111dce01bc005805d0e0a001c82a871d113e1dc4000800f002a1d24002802f0d7a3b2c0808afd006e0c8c3a0888701bd02160088ee700de002c02e8705000e415438e88990002005400285cf006624cc50c40018022002c02e8007001e00543a48a1f09d6279c50b88cd1dce01bc3829055000a02f419686f913360a4459f836105be3f2444c889b1126227444f8a9d0fca21bc3d488430ee2022c50d801f012602541c8809f0ac215943a1844708961a543da87a3010e000443c852d03060ffc23840018fca0b7c14887050002021443c8d690b3617440e48d210351027e05f80a1013e30f40b684bb096e06ca04fc09f01490286086852a813f1e4c3ca8445105a19ec25b851f0b320f6c40d409593ce266c16f8fc30d56022461a80a51bba0312049c137073a105a045c197005e1af454686811431003e005805d000e00444f38a17119a3b9c037870520aa18b400280bd065a01342c18d5b1656229c452882b15d61fc438e8b3f069a0d8c1b2899b001e135c509852b0a521414076847512ba0d14136838906460f543d0838b056e04cc03280f707ea030422e849b09e1003e005805d000e0044773905500de1c144f38005017a01342c18b2b114a2bac59f899b0e3a0d343ab8255001e35640088ee7035e034a007c0051e8e003a040ccb913d9002e005805983f20052028c70b05220b7c5958ff50cbe2de445388a5164606243ed87f10a5614a4045813d07fe11c43d28087014603da00cc745009900560088e72801700447738005003208b400a8469108e30043ba80fb0ea2))) (q (q (ReplayFast.packedGroup 6 0x14414888f316922c8c16f805b145a28ac5178a2900f6007c0e585a30d5636044af8c351a4a05b405d834d06ba069424f803d031a20fa02dc005017a0f5c009805d00a20b7c0088015000208a41cf874f1c4222a443788a70fca253427e805b0002006c00a8a5712ce292c6c08f85209d016e00280bd000208a4009805d1dd601bc00a8011073e1d3c71088a5129a014414888a910de006c00e868706ad014601380438022394a00ec0270022394c32780011dd601bc00880150452001405e839f0e9e38844568771114e2dc44a6872d18ae006c19680510a661cac1a683dd07be1b7c2ca808e8027001405e839f07ae01f445388ad0fb61f945b887710026010c02d829105be2b2400e814c80b700040a98005017a0e7c0088015134a26744d0875b1b0225cc7dc8b310601010e1eb800500fa229c009805b0002054c3b28b71002a00440228fc70086006c7c2808f1e3a14041004043800a00040098153002a016c3b280451f8e004410083d7000a01f44538b71002a004c02d800102a63c243b28011008626c4516404396e2005400280011e121d94396801100d214047aa804280d32dc430090111e11016e003801117f5004e1eb8005017a0e7c03e88a515d6229c5b88007002a00440008013010e016c7738a15119a287450d8a131c922f0c6098bd9163e00f42a28363053a069202dc00107ae01f400988a716e2004400a8e4507ae01f4452800104522bac54c80870026229c5b887150e5a016c021875680b72dc43f28005017a0e7c0088015134a268449f875b1b0225ca021c015000a0044000876500b6010c7e38f1d011e141474e8069170a259a043c0070e5a00540008f4f107a2bec070407d802a001400880010452012477f406994b21d944b44013914a2bac0038005017a0e7c3968015002200045e18c1302360d8c0098ee71e9e28544668a1d1426392401e854308b62f640fe83ac802722945758c1306c62f0c08d834d000208a454c885b114e2dc400280bd073e01a42f880130dfd01a6396801500220004114832d1ea626944d3899d1176168c7ec803d133211cc2178389030a178a009c0150642324c0098f85084a346c02dc0b10675004e73a8011898a000400880130e9e01740a98007002a1d240268ee71e9e28540a28a16802713140438001003601a400880150452001405e805b000e0174013801280b7287c50d897d1432279c42a83c0802701f43a28ee700de005403480110e2a016c01380870002388c1148005017a01347d480130ace197c5db40878ea2004400a805d000e13143a58f3a8103000400d805d02a60054114804d01163d02034c4c500d203fc4f380111dce01bc50b808100f3000450f88550036285c50c801514363b9c03789fd0bee01e44cd8123004e0172040c0110002001405e874f0e92017402681531ab501e600280bd0522286400a8a1b13fa17dc0008e230452006c50f8f1b10aa2252036c50b10c901a6003805d002201863a28005017a001c02e875100021d3c00d8027002a08a40268e2307de0e7c0e28c6f1c690166003800e806b287c0e08a16802331c46c0801100ba1d3c01380611299005e50d8e4912fa279c7fc89fc802336040038005098a005450d8f1912fa27f400b82a50e9618840084017802a001c50d8601142e00047248a1d1dce001405e89e70f0e1d2402685831c49005601a808100b2193c00b80150c2e0014467841f098a018e3e086b90ec6078a00bc01700b2193c0408035000208a400280bd065a054c02e874f1dd61d44395801b1eda01bc299874503ce01342b38731114e21344a68051010d005e00a84c5006a01a401b800100b2018c0a9805d0dfa001405e8745009a08a43a7801b1dd601bc040875103ce159c39888a70fb621347b6829106fe0d3400b894d19fa021c04c8fb9055101a6000805900c6054c02e8005017a1d1402682290e9e006c775806f006a02043a881e70ace1cc44568771114e21347b6834d129a1bfc04382dd073e0f74732828300cf19444c4406380b2193c0408035002a185c46785c9083e09340dc84c50f81016603c8617002a020401a8005084a131459081df02be108437f805906e20fa202cc0790c2e00540408035098a2c840af8421000a018c26484250f82025c02c800100ce1d143488fd500d1019e10c837d0ead016600a84c5002a01e430b8035010200143aa88a1083e01bc3a7805d0e9200dc35c8763037e018c0f182310f8222d43758c8504a601b403380cd00b22b3c08e8127068d016602480010452016410b407980f2025c037407980f21d54002808100f2024430d8035065502460008229010201e43a7805d01221c644498ad511322134290861b006a001405e82a50e92013455b8303012625e44cb8bf30c160c4a049c39f167223644d0866b1305024629080790e9e017430d8081006a001405e891b0a7223644d089830522068c1708091054a1d244f6804d073e199a048c52100f21d3c02e891b010214e44d080351306068c00280bd0522000411484670d5101e6049874500023bac03c801b010200d41148005017a013462b8731115221bc59e81f101222d64094409381020174000801b006a08a400280bd167a3bac037809303e1025e2638014812702440918128812326a45368a5b01ae262a043c979207e27ca040c02700ba) (ReplayFast.packedGroup 6 0x3bdc1cc869f17422fa41d08205114e22944558a2918ae2dc443c87f107e61de45d482d70862070c79882a108f6198405c854f09a612b447a81630291008e00f896301fa008a006c00d0a6d008e00f80010c3a1d140a0401f92c627b4000861d00ba001c50b80271306008c00f87ff14961dfc4d082f1005602f418b856d196e253447b8a488057260c000861d1b06208c527402792c601740038a171e4225340888a031b02292432e83eb1496000430e89ed102e22644268bbf081e35d42f8859b04b22bc444987ef1dd601bc194870711b22684081819d0a9e39fc1c8904700a60a1c0fc8a28803f258c02e8007142e000430e877f1342280c262804900721d2400f894c8047258c0038a1700021874001877f1341007e514842f0b9e3bac03789a100023cdc4f6861d0e26017400187e30ffe20a427880b9003e3604524859b1636205a00fc9ed000218744c18f4906aa0c5c1c882d4803b3bcc77580750e9228c43a2824a802b000c01940138e9e01740038013098a286a009c74f00ba1314008c007000218744f38a1712fa3b9c49187c511321f945e881ed0179003634f8edc800b1d243a58005057e0044262897f1dd6000400681950c4a04ac2e3843f0806129c1e8400d898a28c451489e913fe17f446880010c3a3bac037871304ae28ac3a2805d1166093c32e8beb113636f4006841510de03cc07886a10b622d5a008c4c513fe1d245148a2f1dd6000430e801b146217f425e874b13d21d1402e88b30ca60ae2006c12300b900160198005098a28a2002c4c503d60afc4ff8005133a10a403f400583d6000430e82bf00060b843f1874b0855000600e87550022003402e8049003a004c00a8005000208a400d874b009a3c0c4538b71129a01ec00f8a4b1efe3a0a00fc00d00ba007c29c870e803f003402e8001002200743a5804d0092140460b8a088027007c02e800d800200340088751002a27c44f98207000a02f400982910e8a2e7c026401f801a004400a80010e2a032c1928f810eaa1d2c37f8f411a0617c413d401380261d5400ec00d13da004465a4013801a004400a8001002627d44f98997004e3e9402e40138ea21d2c021828d002606d4040870e80270174000822900220054024874b009a3c0c4528aeb0026001c00082291dce287401a8a148027004402e80490e96013471d80010036004400a8229000a02f41b690091f0a0b2a006c01d000e017400680130b5e018200ec00d0022284c00f874f0039007e008800d1426007c00ec01d142d007e000801300ba003400a8a1d1dce00443a4804d1e9e132c82a8db8803b003400985af09f201e2006c01307ae004400a8001000a0074006801f1df206ea00fc023001a004400e8f210e9e01740248001002616bc0a9801f002a2f2c1eb8005045202f42fb8749009a0e7c03b808300bd00360008013003a007c00280bd001a3c8401585f7085e1d24026839f16be3114526402b801a008e00e8f2100220802006c01d0002004c2d78015000a00343a4842300990036008801d0e9e017400080130b5e054c00f80151796001411480bd0bee10bc775806f0046003442985011c8e2c22006c5f70b5e054c5e5884b15d62bec2c48bbd04b20bb44c1829d081e15140064023949a1bc457d8852803b007400980010036007c008894d0be6008c51489ff16b221a4002801100560004775801b07ae08a456a84d5003100ae0088023145223440008a2f0026007c2d78eeb129a17cc00e806f0036136400a8bcb0452017412788b315f6226444d8893024601045f5886b109a217c11387a90ed2348402740238026007c2d7800100563bac4a685f3003a01bc00d84d9002a2f2c0028011045202f401e805d0046017c55d855b022201d2011c5f30b5e0f5c10b88991136224c4268b71004621e4437885f044e1ea43448aad177e2c7c1488d2107da04c411a89a6807b004c000801f129a17cc00e801b002a2f2c0028229017a0cb4013803d149a268414888790fea1e04145885d10da1f8c429822708663f6432a80c3163e091410f403d804e004c0008eeb00de253400e801b003e136400a8bcb0452001405e83cf14122664464803c803b004c2d780011cb6009c7b68005017a0b7c00e80188057000400d801f002a004c5e585af000a08a405e85f90056396c0138f6d05222b9c033898a8057005400985f90002006c002863f129a007c26c8001002a004c5e58005002208a405e83c10faa25fc4c488b7079e011402e802b162e2bec392853900d6226c449886b08b22fac14d885f044e1ea46908234808b000400a80131796007c0088005017a0f044bf83cf116e262426c82291dd6009c0378973007b0a44035401f802a292c0088f0680270054009804d01c6004c026874900260134775806f002200043a2805d003e28bc51481a71461007e009804d0e8a017401e8011000200541148005017a007c6c080451f8e25345cb85fd085e019414885010516293200fc013009a3bac03783d70e8a01740088015000200140b9894d0a0225ec04282830bfe001405e8013009a007c3a2805d007a005400087650f120e0c504403d8022000400d80151c4628ac0a98a4914b60f3c502401f802239ca009c011002a00041148013000a02f41cf805d0e9e38844568771114e2dc43f28eeb129a1cb462b806f0036)) (q (ReplayFast.packedGroup 6 0x7600680351aea17c46c080190012007c000861d1dd601bc3a2871300ba012429c80cb00062e6c420886b113201cc426859b00a61a2432e8beb13fe2d5c0c08415097a008c2cc4019801a007c0838017803e0fac783400d802e0034474801900263bac037874501c6007c02e8539009200240008ec70c3a1c4c008894d062e1f1444f8771003a3ce44ce897f00e20a0c17883e503de058404c83a6803b007c29c80010c3a1f1444987a9113621bc44c87130be2140469e852b119203cc07a801d052621e42d285a708e2121433d854d1a420eb200ec009133100360068019819601743a28012801b003400f80090c82007c00687cd002e0064008801f000218740268edb193609fa00cc0090039003600b80110012000430e8a2d133a27a44bf8a31001a007402640178026000430e8eeb00de1c4c0088009003e005c30b894d0e8a0174038850100e627944cc8cff12f5005e77580110012007c4748745129a1d4c03a824a80231d3c02e80110e92013400b8f210af61314004801f00021874024875b0056316a00bc7490027002401340118e9e0174003801f00021874773905513ce01bc40281ba8013007c00c803700121d3c02e8011000e27f42808a131e42004a004c0371652006401e8011001200dc4a682290002187400b813500ad005e00c803d0be20044004801b006e253400f8041019e02f4285801680830044739403d8be2189401b894d003e011425e800900223b9c037803d0036000430e8745009a010405e804317b9011600f8009129a0044773806f007a1d1400c80111dce0024711806f006e000430e804d0082139410780bc807b006c02e8e5b000e012a008c011006f013c01ac107003d009600f8eeb18b10026012800900790096262801f020e00260048011815202bc07c803680130024316874500021874775806f0e26006400f805d20aa001c50d89e7119a27f41a887c51132226c449889d109a21bc3f788430a02284c59480110be2189c7bd894d1e3628643418af10512205432e8beb04b21a543508b57081e008c2cc85610ad21d0c22585b107221f2407888c5053d008e0b586b48013007c000861d009a008c3b28ee700de159c01280230032084c134804d0eca007c000861d0e9e25340048a1b0d3e00d2004c0010c3a007c00c804d00461d9410982691dce1d3c386806f0ace011c45287f1114e1f9441283230a6a142c04e85291e1e114411780088047000430e804d0032007c0118eeb00de159c02080bd008a083c028c6830a16368c2cd8a04808b02bc07c4041840a080c739402580820172011c04d06460064000802500463bac62b804501fa016c26b88470c9207ec1e984a2808b000430e805d0efe010682a80071b6e279a011c02500021874026870d0046017400380491772229457584291dce279c82a87c48047000405e8019004a1874026801f0e9e03f44a68ee718ae083c11c8022804b006459480130c51008e39c8a1a8033007c00080230e9e006401286950036011430f80410c2e0c8c40487451dd630e4026806f0ab2159c62f88a50fa201446f4805b81560e1a028c0010c3a02f414c82151ae22a14199404f898a00f2022c6950e9e006c00081ab087217ac21d84cd03ee026a012c023004a185c5948385007900d60228a1e804b008c3a7894d0032008c00f80010c3a00d40208b2907d620242f88745017a013425f88a7114a22a441287f110de1824266806f008a14d4012404593ce27f447f897c804b159c386850b0a56083c0128d3d140a03d42988634808701b442a4041806a00f674c801e806b131400cc023003200d400f803d0082257c34684250a1e284a020c01f006a00e47ae403d806a008c553897f007a257c01c8e72807b27a400f874f1462000430e82bb017a0b9c1cc824703420a0c18c8e0308aa20043ff87fd0f861f943e88ad5191a34d457a844b0f461f2412e89ff118a2c9a011c035003e0174003802313fe284c01c807e8047010430f8037007a049401184c50119008e0118756807b010430f80370c2e008c02e8007003e0004775806f0a7200f4054894d143219744ed403d9dd6010430f88670079010658a8adb1652219c775803d898a017400380010c3a3af45f140358ebe00d401cc0c90d8100d603a801e805b0a6438983510ca614e4016871e8047095402e401f8046007c06d8c708057000c45240239452401400fc96300460fac015801f12c6008c3a789ed000218743a2804d0e1a0e642a58e21114e2dc46c0855a8057008c00f874f12c627b4000861d07d613141a98a4b1dce1d145248559009a166c2a58ba1114e21e414c8f37040a02f2011c01f0e8a008c013c0011039008e0118a17003e1d3c4a689ed13060a0c4b188d9000218741918027140600dc015804d0e1a0e6401a8125165232dc05e8a49152e0a6417381a117d22934266806f0072213441287e510f2170468b8dfb0aa2167c0df80b904ea039c0748ae5013205840a884e107c613dc267853d0ffe1794243854f0fa2410a01cc801114e04541f18af50af205a201ac0231ce500ae3a2801e804f007c3a2802312c6007c0138a031496260c3a7894d13da000430e804d0d3e2e8473988a7018e2ca2013c023142e3b9c03780010c3a1c4c00f874f129a260c52585ff12c60c8c4f6828311b229243a2859b009a) (ReplayFast.packedGroup 6 0xc00084c50a1900060008a511466283428584c51441000e5198001801e001c0008039000a041c0078007000a28a400080390016258a000c001000600141b48a2c800b13140034001800e000430e8009065e18dc0024009800614240018009009a001c006896300021874280832e801b00340f585cf002a001c0078005054a1d94314400d800e000430e8009009a0cbc2e7800d00120054002800f000e000c3a8850112c61d947a0400d800a1d2c0018495000a003c2e78011002a000c0f485191e81002e2848002800f00143aa80050ea239cc647894d00ba002c0038a190cba285c002802300021d2c026801310123b9c6cc8b2f05e5002e647894d001e000c00280010022017400388cd142e1d2c0268e73165207a42f8861712fa3b9c50d821100de160c34f82f30016229c452866316e2070c00640158eaa0012007c005001e00143a58715002a000430e8141000a1d544174015800a00547c0874b0031005600b80050ea2005409d4019802a005c0008e6e802f001431b8017098a000c00287510eaa140439680050002340c7c08e80802f001431b80050002187439687510eaa043c7a04015800e004402e4003800a000c02c89fc802701740038f3a80231d440024003800613144ff400d8a721fc45758023000218742a389370a560cc436d854e8007280c0028751001a000c6ce800300ea0014000861d0e9600e40a04003800a1d2c02e80050eaa282c0018f8512f6281c464804d0d3e2d7445388a511522dc43f8886f0862070c0ae8cc901c21f3401180010c3a14e43ae4003940e0174002800d0622000430e8755141600443a5803b009a266434f8003114a2d72008c005050a18da006c7cd000a008c000861d017a01d43a58751009a01743aa83a90e6a22940018999007210a418f828480131d2c002c00513ca007c0158d01000b004c015800d017a0064026800900221d1402e800714260fac0028a2c8023002400f802b000218740068019009a00741a780bd0726257c00a8c348013003405e801d05be000430e801b0fca007c008800900320134775894d00de0e4c00981eb179a008c27e82c70182008400b89670e8a017429c903500aa0dec43c40178042000430e800d017a0e4c00e82df00361f9462a80090056004c5e68023004a21e42eb8016804b003400f8b71002600240008bcd004614046c088791aea17c45038a050baa2c2a010c01307d600640268013005e000430e800d017a0e4c00e82df00361f94775806f09fa007c3e6834f0fb60084008894d12d200b4019401b803e000430e8019009a3bac037801d069e226449b80328033003405e801d000218741a78393005600245e68011004600643f988a7066638845d08215025a1a5400d81ab014e193200cc02b007e00ac00c800d017a007416f800900022f343f2861d191a02e41a787db055202640098023161a10b445683290ee22d0c0b080e480330074012800d017a0b7c000861d069e1f6c1c987e500122f3415480890042007c0158019109e229445687710d56009c27f84d90b6a167c63b4027801a02f400e82df0002187400f834f109e22b43b88b4302c21f6c3f28009179a323405c82a901323c440094025804a007c0158072804b003405e80010c3a00945868027114d00960158024804f003405e801d05be00240008bcd0fca345c0df87db006218741a78393002600ac0118b0d085a22b40138771005100c600680bd003e007416f80010c3a0d3c1c9801300122f3401187cd109e229c4568b790fb61dc40df83dd04ee01d4013c62500021874194820b032e2f1a011c0010c3a1c4c387401d801200ac4ce8e4f003d004e009801d005600340088009003e0004775806f129a00c401a80230b5e185c35c874502be017420f8ec700c6193c57d87ff181e14044ce802713d1008e000861d00220024006894d017a008c4cb897913de0b8447b803280470044004800d129a02f47dc8037134625cc0118032806f0044004802b000218740068eeb129a007c05e8fb9072601bc3898bcd069e00dc1cb88a307ba1f544c288b7050209f43a2805d207214e475c8dbd0fd6168422940378002187400ac0150ffd00d607180318022002401580010c3a00344a6801f0b9e1d1402e88db0fc23b1c00185010ffe40ba00ec01d002500ae00480010c3a00ac018814080570d4c0158745000218742628ee700de1c4c00680bd09d60044004801f00ba41540038ec70e463af44cd89e71132227c16f8fc90fca1dc41cb80948057000430e84c50056173c773806f0e2600340048bcd003e01342b38bb9114e014443c402b898a007c728802b002600ac018c4c5003b3bac037874500ba001c00e89e68057131400f83eb1d31009e000861d0e26003405e82df069e0e4c0048bcd0022007c00185390ade105c3f187ff1f922a741d2894d02ce228c6e2817f02fa06a414787b10f3600c2011c00d017a000430e839300121c1c7638186803b003405e80010c3a0e4c38980110012007c0038539143e266c1d8897c801b00340048552801b002400f9029002200344a640198e1a0e6464e400d800218741498019001a3674008801f006a35d46c085f1003a0134775806f18b23b6c45388a9109a2dc443781d30046140476c83af1409008e34f89e913fe095c51589cd0d62332c07980f10cf1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1859613 : (runProg 6 (evenMask 217) (s1859613,get4 s1859613 0) p1859613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  intro h44 h58 h59 h100 h105 h112 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u41 := (R u105 Z2064 105)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1859613 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z979,(R Z4104 u100 100),Z979,Z979⟩,(R u65 Z1670 65),Z2657⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3854,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1178,Z1926,Z2790⟩,⟨⟨Z622,Z3953,Z622,Z622⟩,Z1394,(R u44 Z2228 44),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z800 1),Z4039,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1518,Z2425,Z3376⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3690,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1027 u5 5),Z4120,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1736,Z2684⟩,⟨⟨Z437,Z3880,Z437,Z437⟩,(R u57 Z1235 57),(R u7 Z1978 7),Z2812⟩,⟨⟨(R u70 Z667 70),Z3971,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1416,Z2276,(R Z3183 u58 58)⟩,⟨⟨Z858,(R Z4055 u112 112),Z858,Z858⟩,Z1543,(R u57 Z2497 57),Z3441⟩⟩,⟨⟨⟨Z163,Z3759,Z163,Z163⟩,⟨(R u6 Z1076 6),Z4136,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1796 u100 100),Z2730⟩,⟨⟨Z490,Z3911,Z490,Z490⟩,Z1333,Z2034,Z2845⟩,⟨⟨(R u7 Z701 7),Z3997,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1468,Z2336,(R u128 Z3247 128)⟩,⟨⟨Z900,Z4071,Z900,Z900⟩,Z1567,Z2579,Z3509⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3816,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1127 7),Z4152,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1884,Z2766⟩,⟨⟨(R u44 Z543 44),Z3927,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1377,(R (R Z2142 u41 41) u58 58),(R Z2880 u64 64)⟩,⟨⟨Z739,Z4023,Z739,Z739⟩,Z1494,Z2382,Z3321⟩,⟨⟨Z939,Z4088,Z939,Z939⟩,(R Z1611 u64 64),(R Z2619 u59 59),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z998,(R Z4108 u100 100),Z998,Z998⟩,(R u105 (R u65 Z1681 65) 105),Z2662⟩,⟨⟨(R u1 Z376 1),Z3861,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1187,(R u70 Z1949 70),Z2794⟩,⟨⟨Z633,Z3958,Z633,Z633⟩,Z1404,(R u44 Z2232 44),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z808 1),Z4043,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1529,(R Z2431 u112 112),Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3718,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1041,(R Z4124 u112 112),Z1041,Z1041⟩,Z1749,(R Z2696 u100 100)⟩,⟨⟨Z457,Z3884,Z457,Z457⟩,(R Z1292 u58 58),(R u71 Z2000 71),Z2817⟩,⟨⟨(R u70 Z674 70),Z3976,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1421,(R Z2297 u41 41),(R u128 Z3200 128)⟩,⟨⟨Z868,Z4059,Z868,Z868⟩,Z1547,(R u57 Z2505 57),Z3465⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3775,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1091 70),(R Z4140 u112 112),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u44 Z1808 44),(R Z2750 u125 125)⟩,⟨⟨Z506,(R Z3915 u100 100),Z506,Z506⟩,(R Z1346 u59 59),(R u121 (R u105 Z2098 105) 121),Z2850⟩,⟨⟨Z709,Z4003,Z709,Z709⟩,(R (R Z1479 u89 89) u125 125),Z2341,(R u128 Z3295 128)⟩,⟨⟨Z907,Z4075,Z907,Z907⟩,Z1575,(R (R Z2589 u113 113) u122 122),Z3519⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3826,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1142 71),Z4156,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1895,Z2771⟩,⟨⟨(R Z578 u108 108),Z3931,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1381,(R (R Z2169 u108 108) u122 122),(R Z2885 u64 64)⟩,⟨⟨Z751,Z4027,Z751,Z751⟩,Z1500,Z2386,Z3328⟩,⟨⟨Z950,Z4092,Z950,Z950⟩,(R u128 Z1620 128),(R (R Z2641 u113 113) u123 123),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1002,(R Z4112 u100 100),Z1002,Z1002⟩,Z1699,Z2666⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3868,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u57 Z1220 57),Z1958,Z2803⟩,⟨⟨(R u6 Z642 6),Z3962,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1408,(R u44 Z2237 44),(R u57 Z3123 57)⟩,⟨⟨(R u65 Z824 65),Z4047,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,Z2444,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3735,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1053 u69 69),Z4128,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1760,Z2707⟩,⟨⟨Z466,Z3898,Z466,Z466⟩,Z1307,Z2005,Z2823⟩,⟨⟨Z682,Z3989,Z682,Z682⟩,Z1434,Z2317,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z880,Z4063,Z880,Z880⟩,Z1553,Z2548,Z3488⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3784,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1103 70),(R Z4144 u112 112),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1852,Z2754⟩,⟨⟨Z519,Z3919,Z519,Z519⟩,Z1365,(R u121 (R u105 Z2106 105) 121),Z2856⟩,⟨⟨(R u71 Z721 71),Z4015,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1485,Z2346,(R u128 Z3303 128)⟩,⟨⟨Z921,Z4079,Z921,Z921⟩,Z1581,Z2598,Z3531⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3830,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1153 71),Z4160,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1912 6),Z2781⟩,⟨⟨Z590,Z3936,Z590,Z590⟩,Z1386,(R (R Z2196 u41 41) u59 59),(R u57 Z2923 57)⟩,⟨⟨Z761,Z4031,Z761,Z761⟩,Z1509,Z2393,Z3339⟩,⟨⟨Z962,Z4096,Z962,Z962⟩,(R u128 Z1629 128),Z2647,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3670,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1013,Z4116,Z1013,Z1013⟩,Z1710,Z2677⟩,⟨⟨Z421,Z3876,Z421,Z421⟩,(R u57 Z1229 57),(R u7 Z1968 7),Z2808⟩,⟨⟨(R u6 Z651 6),Z3967,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1412,(R u44 Z2241 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z847,(R Z4051 u100 100),Z847,Z847⟩,Z1538,(R Z2459 u64 64),Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3749,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1067 6),(R Z4132 u112 112),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1786,Z2721⟩,⟨⟨Z474,Z3906,Z474,Z474⟩,(R (R Z1319 u89 89) u122 122),Z2023,Z2834⟩,⟨⟨(R u7 Z694 7),Z3993,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1453,Z2332,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z892,Z4067,Z892,Z892⟩,Z1561,(R Z2563 u58 58),Z3496⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3792,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1120 7),Z4148,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1866,Z2761⟩,⟨⟨Z526,(R Z3923 u112 112),Z526,Z526⟩,(R Z1373 u123 123),Z2117,Z2863⟩,⟨⟨(R u71 Z729 71),Z4019,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1490,Z2361,Z3317⟩,⟨⟨Z929,Z4083,Z929,Z929⟩,Z1588,(R Z2615 u59 59),Z3564⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3837,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1168,Z4164,Z1168,Z1168⟩,(R u6 Z1920 6),Z2785⟩,⟨⟨(R Z602 u5 5),Z3945,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1390,(R u44 Z2224 44),Z3052⟩,⟨⟨(R Z790 u112 112),Z4035,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1513,Z2398,Z3353⟩,⟨⟨Z974,Z4100,Z974,Z974⟩,(R u1 Z1647 1),Z2651,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3617,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z981,(R (R Z4105 u100 100) u112 112),Z981,Z981⟩,(R u65 Z1673 65),Z2658⟩,⟨⟨Z368,Z3858,Z368,Z368⟩,Z1181,(R u70 Z1938 70),Z2791⟩,⟨⟨(R Z628 u69 69),(R Z3955 u100 100),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1400,(R u44 Z2229 44),(R u57 Z3110 57)⟩,⟨⟨(R u1 Z802 1),(R Z4040 u112 112),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1519,Z2427,Z3378⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3696,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1035,Z4121,Z1035,Z1035⟩,(R Z1741 u100 100),Z2686⟩,⟨⟨Z440,Z3881,Z440,Z440⟩,Z1269,Z1979,Z2813⟩,⟨⟨(R u70 Z668 70),Z3972,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1417,Z2278,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z860,Z4056,Z860,Z860⟩,Z1544,(R u57 Z2499 57),Z3443⟩⟩,⟨⟨⟨Z188,Z3762,Z188,Z188⟩,⟨(R u6 Z1077 6),Z4137,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1800,Z2736⟩,⟨⟨Z493,Z3912,Z493,Z493⟩,Z1343,(R (R Z2063 u100 100) u112 112),Z2846⟩,⟨⟨(R u7 Z703 7),(R Z3999 u112 112),(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1476 u89 89) u125 125),Z2337,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z902,Z4072,Z902,Z902⟩,Z1571,Z2580,Z3510⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3817,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1129 7),Z4153,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1886,Z2767⟩,⟨⟨(R Z575 u108 108),Z3928,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1378,(R u105 Z2148 105),(R Z2881 u64 64)⟩,⟨⟨Z742,(R Z4024 u112 112),Z742,Z742⟩,Z1496,Z2383,Z3323⟩,⟨⟨Z945,Z4089,Z945,Z945⟩,(R Z1612 u64 64),(R Z2620 u59 59),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z999,(R Z4109 u100 100),Z999,Z999⟩,Z1693,Z2663⟩,⟨⟨(R u1 Z379 1),Z3862,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1207,(R u70 Z1950 70),Z2796⟩,⟨⟨(R u6 Z635 6),Z3959,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1405,(R u44 Z2234 44),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z809 1),Z4044,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1530,Z2437,Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3719,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1045,Z4125,Z1045,Z1045⟩,Z1751,(R Z2698 u100 100)⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,(R Z1293 u58 58),(R u71 Z2002 71),Z2818⟩,⟨⟨(R u70 Z676 70),Z3977,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1422,(R Z2299 u41 41),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z870,Z4060,Z870,Z870⟩,Z1549,(R u57 Z2506 57),Z3469⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3776,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1093 70),(R Z4141 u112 112),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u44 Z1810 44),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z507,(R Z3916 u100 100),Z507,Z507⟩,(R Z1347 u59 59),(R u121 (R u105 Z2100 105) 121),Z2853⟩,⟨⟨(R u71 Z714 71),Z4005,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1480 u89 89) u125 125),Z2342,(R u128 Z3297 128)⟩,⟨⟨Z913,Z4076,Z913,Z913⟩,Z1576,(R (R Z2591 u113 113) u122 122),Z3521⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3827,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1148 71),Z4157,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1900 u69 69),Z2776⟩,⟨⟨(R Z579 u108 108),Z3932,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1382,Z2170,(R u128 Z2887 128)⟩,⟨⟨Z755,Z4028,Z755,Z755⟩,Z1502,Z2388,Z3331⟩,⟨⟨Z951,Z4093,Z951,Z951⟩,(R u128 Z1623 128),(R (R Z2642 u113 113) u123 123),Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1003,Z4113,Z1003,Z1003⟩,Z1701,Z2667⟩,⟨⟨(R u65 Z405 65),Z3873,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1223 57),(R u7 Z1962 7),Z2805⟩,⟨⟨(R u6 Z644 6),(R Z3963 u112 112),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1409,(R u44 Z2238 44),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z830 65),Z4048,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1535,(R u44 Z2446 44),Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3737,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1057,Z4129,Z1057,Z1057⟩,Z1763,Z2712⟩,⟨⟨Z468,Z3902,Z468,Z468⟩,Z1312,Z2011,Z2824⟩,⟨⟨Z686,Z3990,Z686,Z686⟩,Z1450,Z2329,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z882,Z4064,Z882,Z882⟩,Z1555,Z2551,Z3489⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3786,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u7 Z1113 7),(R Z4145 u112 112),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1854,Z2755⟩,⟨⟨Z521,Z3920,Z521,Z521⟩,(R (R Z1370 u89 89) u123 123),(R u121 (R u105 Z2107 105) 121),Z2857⟩,⟨⟨(R u71 Z723 71),Z4016,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,Z2348,(R u128 Z3305 128)⟩,⟨⟨Z924,Z4080,Z924,Z924⟩,Z1584,Z2606,Z3545⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3832,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1155 71),Z4161,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1914 6),Z2782⟩,⟨⟨Z596,Z3938,Z596,Z596⟩,Z1387,(R u105 Z2209 105),(R u57 Z2925 57)⟩,⟨⟨Z771,Z4032,Z771,Z771⟩,Z1510,Z2394,Z3341⟩,⟨⟨Z964,Z4097,Z964,Z964⟩,Z1634,Z2648,Z3593⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3675,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1019,Z4117,Z1019,Z1019⟩,Z1715,Z2678⟩,⟨⟨Z424,Z3877,Z424,Z424⟩,(R u57 Z1231 57),(R u7 Z1971 7),Z2809⟩,⟨⟨(R u6 Z653 6),Z3968,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1413,(R u44 Z2242 44),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z849,Z4052,Z849,Z849⟩,Z1539,(R u57 Z2490 57),Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1069 6),Z4133,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1789,Z2722⟩,⟨⟨Z477,Z3907,Z477,Z477⟩,(R (R Z1320 u89 89) u122 122),Z2025,Z2839⟩,⟨⟨(R u7 Z695 7),Z3994,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1454,Z2333,(R Z3237 u59 59)⟩,⟨⟨Z894,Z4068,Z894,Z894⟩,Z1562,(R Z2565 u58 58),Z3498⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3803,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1122 7),Z4149,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1869,Z2762⟩,⟨⟨Z527,(R Z3924 u112 112),Z527,Z527⟩,(R (R Z1374 u89 89) u123 123),(R u44 Z2128 44),Z2865⟩,⟨⟨(R u71 Z730 71),(R Z4020 u100 100),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1491,Z2372,Z3318⟩,⟨⟨Z933,Z4084,Z933,Z933⟩,Z1595,(R Z2616 u59 59),Z3566⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3839,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1170,Z4165,Z1170,Z1170⟩,(R u6 Z1921 6),Z2786⟩,⟨⟨Z609,Z3946,Z609,Z609⟩,Z1391,(R u44 Z2225 44),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z792,(R Z4036 u100 100),Z792,Z792⟩,Z1514,Z2404,Z3372⟩,⟨⟨Z975,Z4101,Z975,Z975⟩,(R u1 Z1650 1),Z2652,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3619,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z987,(R Z4106 u100 100),Z987,Z987⟩,(R u105 (R u65 Z1675 65) 105),Z2659⟩,⟨⟨(R u1 Z370 1),Z3859,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1184,(R u70 Z1940 70),Z2792⟩,⟨⟨(R Z631 u69 69),(R Z3956 u100 100),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1402,(R u44 Z2230 44),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z804 1),Z4041,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1525,(R Z2429 u112 112),Z3380⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3710,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1037,Z4122,Z1037,Z1037⟩,(R Z1742 u100 100),Z2688⟩,⟨⟨Z443,Z3882,Z443,Z443⟩,Z1277,(R u71 Z1997 71),Z2814⟩,⟨⟨(R u70 Z670 70),Z3973,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1419,Z2280,(R u128 Z3198 128)⟩,⟨⟨Z863,Z4057,Z863,Z863⟩,Z1545,(R u57 Z2502 57),Z3445⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3763,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1079,Z4138,Z1079,Z1079⟩,(R u44 Z1801 44),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z496,Z3913,Z496,Z496⟩,(R Z1344 u59 59),(R u121 (R u105 Z2093 105) 121),Z2847⟩,⟨⟨(R u7 Z704 7),(R Z4000 u112 112),(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1477 u89 89) u125 125),Z2339,(R u128 Z3291 128)⟩,⟨⟨Z903,Z4073,Z903,Z903⟩,Z1572,Z2586,Z3512⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3823,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1130 7),Z4154,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1890,Z2768⟩,⟨⟨(R Z576 u108 108),Z3929,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1379,(R u105 Z2150 105),(R Z2883 u64 64)⟩,⟨⟨Z745,Z4025,Z745,Z745⟩,Z1497,Z2384,Z3325⟩,⟨⟨Z947,(R Z4090 u100 100),Z947,Z947⟩,(R Z1613 u64 64),Z2626,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1000,(R Z4110 u100 100),Z1000,Z1000⟩,Z1694,Z2664⟩,⟨⟨(R u65 Z396 65),Z3864,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1212,(R u70 Z1951 70),Z2797⟩,⟨⟨(R u6 Z638 6),Z3960,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1406,(R u44 Z2235 44),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z811 1),Z4045,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1531,(R u44 Z2440 44),Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3726,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1048,Z4126,Z1048,Z1048⟩,Z1752,Z2700⟩,⟨⟨Z460,Z3886,Z460,Z460⟩,(R Z1294 u58 58),(R u71 Z2003 71),Z2820⟩,⟨⟨(R u70 Z677 70),Z3978,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1428,(R Z2301 u41 41),Z3211⟩,⟨⟨Z873,Z4061,Z873,Z873⟩,Z1550,Z2511,Z3470⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3778,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1100 70),(R Z4142 u112 112),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1812,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z510,Z3917,Z510,Z510⟩,(R Z1348 u59 59),(R u121 (R u105 Z2102 105) 121),Z2854⟩,⟨⟨(R u71 Z717 71),Z4007,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,Z2343,(R u128 Z3299 128)⟩,⟨⟨Z916,Z4077,Z916,Z916⟩,Z1578,(R (R Z2592 u113 113) u122 122),Z3522⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3828,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1150 71),Z4158,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1903 u69 69),Z2778⟩,⟨⟨Z580,Z3933,Z580,Z580⟩,Z1383,(R u44 Z2175 44),(R u128 Z2890 128)⟩,⟨⟨Z758,Z4029,Z758,Z758⟩,Z1505,Z2390,Z3333⟩,⟨⟨Z952,(R Z4094 u112 112),Z952,Z952⟩,(R u128 Z1626 128),(R (R Z2644 u113 113) u123 123),Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,Z4114,Z1004,Z1004⟩,Z1705,Z2674⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3874,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u57 Z1225 57),(R u7 Z1965 7),Z2806⟩,⟨⟨(R u6 Z647 6),(R Z3964 u112 112),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1410,(R u44 Z2239 44),Z3158⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4049,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1536,(R u44 Z2448 44),Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3739,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1060 6),Z4130,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1768,Z2713⟩,⟨⟨Z469,Z3904,Z469,Z469⟩,(R (R Z1317 u89 89) u122 122),Z2017,Z2832⟩,⟨⟨(R u7 Z688 7),(R Z3991 u100 100),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1451,Z2330,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z886,(R Z4065 u100 100),Z886,Z886⟩,Z1558,Z2554,Z3491⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3787,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1116 7),(R Z4146 u112 112),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1858,Z2757⟩,⟨⟨Z522,Z3921,Z522,Z522⟩,(R (R Z1371 u89 89) u123 123),(R u121 (R u105 Z2109 105) 121),Z2859⟩,⟨⟨(R u71 Z726 71),Z4017,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,Z2351,(R u128 Z3308 128)⟩,⟨⟨Z926,Z4081,Z926,Z926⟩,Z1585,Z2607,Z3546⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3833,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1156 71),Z4162,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1915 6),Z2783⟩,⟨⟨Z599,Z3939,Z599,Z599⟩,Z1388,(R u105 Z2211 105),(R u57 Z2927 57)⟩,⟨⟨Z777,Z4033,Z777,Z777⟩,Z1511,Z2395,Z3351⟩,⟨⟨Z966,Z4098,Z966,Z966⟩,Z1640,Z2649,Z3596⟩⟩⟩,⟨⟨⟨⟨Z35,Z3684,Z35,Z35⟩,⟨Z1022,Z4118,Z1022,Z1022⟩,Z1716,Z2680⟩,⟨⟨Z431,Z3878,Z431,Z431⟩,(R u57 Z1232 57),(R u7 Z1974 7),Z2810⟩,⟨⟨(R u70 Z661 70),Z3969,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1414,(R u44 Z2243 44),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z854,Z4053,Z854,Z854⟩,Z1540,(R u57 Z2493 57),Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3757,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1073 6),Z4134,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1794 u100 100),Z2723⟩,⟨⟨Z480,Z3908,Z480,Z480⟩,(R Z1321 u122 122),Z2028,Z2843⟩,⟨⟨(R u7 Z697 7),Z3995,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1456,Z2334,(R u128 Z3245 128)⟩,⟨⟨Z897,(R Z4069 u112 112),Z897,Z897⟩,Z1563,(R Z2566 u58 58),Z3501⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3805,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1124 7),Z4150,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1875 u5 5),Z2764⟩,⟨⟨Z528,Z3925,Z528,Z528⟩,Z1375,(R u44 Z2130 44),Z2869⟩,⟨⟨(R u71 Z732 71),Z4021,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1492,Z2374,Z3319⟩,⟨⟨Z935,Z4085,Z935,Z935⟩,(R Z1609 u64 64),Z2617,Z3568⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3840,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1172,Z4166,Z1172,Z1172⟩,(R u6 Z1923 6),Z2787⟩,⟨⟨Z616,Z3951,Z616,Z616⟩,Z1392,(R u44 Z2226 44),(R u128 Z3096 128)⟩,⟨⟨(R u1 Z795 1),Z4037,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,Z2422,Z3373⟩,⟨⟨Z976,(R Z4102 u100 100),Z976,Z976⟩,(R u1 Z1653 1),Z2653,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3620,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z993,(R Z4107 u100 100),Z993,Z993⟩,(R u65 Z1679 65),Z2660⟩,⟨⟨(R u1 Z373 1),Z3860,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1186,(R u70 Z1941 70),Z2793⟩,⟨⟨(R Z632 u69 69),Z3957,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1403,(R u44 Z2231 44),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z806 1),Z4042,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1526,(R Z2430 u112 112),Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3716,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1039,Z4123,Z1039,Z1039⟩,Z1746,Z2691⟩,⟨⟨Z450,Z3883,Z450,Z450⟩,(R Z1291 u58 58),(R u71 Z1999 71),Z2815⟩,⟨⟨(R u70 Z673 70),Z3974,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1420,Z2285,(R u128 Z3199 128)⟩,⟨⟨Z866,Z4058,Z866,Z866⟩,Z1546,(R u57 Z2503 57),Z3446⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3769,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u70 Z1089 70),Z4139,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u44 Z1804 44),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z504,Z3914,Z504,Z504⟩,(R Z1345 u59 59),(R u121 (R u105 Z2096 105) 121),Z2849⟩,⟨⟨(R u7 Z706 7),Z4001,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1478 u125 125),Z2340,(R u128 Z3292 128)⟩,⟨⟨Z905,Z4074,Z905,Z905⟩,Z1573,(R (R Z2588 u113 113) u122 122),Z3517⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3825,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1139 71),Z4155,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1892,Z2770⟩,⟨⟨(R Z577 u108 108),Z3930,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1380,(R u105 Z2152 105),(R Z2884 u64 64)⟩,⟨⟨Z749,Z4026,Z749,Z749⟩,Z1499,Z2385,Z3327⟩,⟨⟨Z949,Z4091,Z949,Z949⟩,(R u128 Z1617 128),Z2627,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,(R Z4111 u100 100),Z1001,Z1001⟩,Z1696,Z2665⟩,⟨⟨(R u65 Z399 65),Z3866,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1213,Z1952,Z2802⟩,⟨⟨(R u6 Z641 6),Z3961,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1407,(R u44 Z2236 44),(R u57 Z3122 57)⟩,⟨⟨(R u65 Z821 65),Z4046,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1533,(R u44 Z2442 44),Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3733,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1051 u69 69),Z4127,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1754,Z2704⟩,⟨⟨Z463,Z3897,Z463,Z463⟩,(R Z1295 u58 58),(R u71 Z2004 71),Z2821⟩,⟨⟨(R u70 Z679 70),Z3981,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1431,(R Z2302 u41 41),Z3231⟩,⟨⟨Z875,Z4062,Z875,Z875⟩,Z1552,Z2541,Z3472⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3780,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1102 70),(R Z4143 u112 112),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u44 Z1817 44),Z2753⟩,⟨⟨Z516,Z3918,Z516,Z516⟩,Z1353,(R u121 (R u105 Z2104 105) 121),Z2855⟩,⟨⟨(R u71 Z720 71),Z4013,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1482,Z2345,(R u128 Z3301 128)⟩,⟨⟨Z919,(R Z4078 u100 100),Z919,Z919⟩,Z1579,Z2594,Z3524⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3829,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1152 71),Z4159,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1905,Z2780⟩,⟨⟨Z587,Z3934,Z587,Z587⟩,Z1384,(R u44 Z2179 44),(R u128 Z2896 128)⟩,⟨⟨Z760,Z4030,Z760,Z760⟩,Z1508,Z2392,Z3335⟩,⟨⟨Z956,Z4095,Z956,Z956⟩,(R u128 Z1628 128),(R (R Z2646 u113 113) u123 123),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1009,(R Z4115 u112 112),Z1009,Z1009⟩,Z1707,Z2675⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3875,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u57 Z1226 57),(R u7 Z1967 7),Z2807⟩,⟨⟨(R u6 Z648 6),Z3965,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1411,(R u44 Z2240 44),Z3178⟩,⟨⟨Z845,Z4050,Z845,Z845⟩,Z1537,Z2450,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3746,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1063 6),Z4131,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1769,Z2716⟩,⟨⟨Z472,Z3905,Z472,Z472⟩,(R (R Z1318 u89 89) u122 122),Z2019,Z2833⟩,⟨⟨(R u7 Z691 7),(R Z3992 u100 100),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1452,Z2331,(R Z3235 u64 64)⟩,⟨⟨Z889,Z4066,Z889,Z889⟩,Z1560,(R Z2562 u58 58),Z3495⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3789,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1118 7),Z4147,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1860,Z2758⟩,⟨⟨Z524,Z3922,Z524,Z524⟩,(R (R Z1372 u89 89) u123 123),(R u105 Z2112 105),Z2862⟩,⟨⟨(R u71 Z727 71),Z4018,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1488,Z2355,(R u128 (R Z3314 u112 112) 128)⟩,⟨⟨Z928,(R Z4082 u112 112),Z928,Z928⟩,Z1587,Z2610,Z3563⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3835,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1163,Z4163,Z1163,Z1163⟩,(R u6 Z1918 6),Z2784⟩,⟨⟨(R Z601 u5 5),Z3944,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1389,(R (R Z2221 u108 108) u123 123),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R Z789 u112 112),Z4034,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1512,Z2396,Z3352⟩,⟨⟨Z973,Z4099,Z973,Z973⟩,(R u1 Z1644 1),Z2650,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3689,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1025 u5 5),Z4119,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1727,Z2682⟩,⟨⟨Z433,Z3879,Z433,Z433⟩,(R u57 Z1234 57),(R u7 Z1976 7),Z2811⟩,⟨⟨(R u70 Z664 70),Z3970,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1415,(R u44 Z2247 44),(R Z3182 u64 64)⟩,⟨⟨Z856,Z4054,Z856,Z856⟩,Z1541,(R u57 Z2496 57),Z3425⟩⟩,⟨⟨⟨Z161,Z3758,Z161,Z161⟩,⟨(R u6 Z1074 6),Z4135,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1795 u100 100),Z2724⟩,⟨⟨Z484,Z3910,Z484,Z484⟩,Z1322,Z2033,Z2844⟩,⟨⟨(R u7 Z700 7),Z3996,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,Z2335,(R u128 Z3246 128)⟩,⟨⟨Z898,Z4070,Z898,Z898⟩,Z1564,(R Z2567 u58 58),Z3508⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3806,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1126 7),Z4151,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1881,Z2765⟩,⟨⟨(R u44 Z534 44),Z3926,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1376,Z2135,Z2872⟩,⟨⟨Z735,Z4022,Z735,Z735⟩,Z1493,(R Z2379 u112 112),Z3320⟩,⟨⟨Z937,Z4086,Z937,Z937⟩,(R Z1610 u64 64),(R Z2618 u59 59),Z3570⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3841,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1176,Z4167,Z1176,Z1176⟩,(R u6 Z1925 6),Z2788⟩,⟨⟨Z618,Z3952,Z618,Z618⟩,Z1393,(R u44 Z2227 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z798 1),Z4038,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,Z2424,Z3375⟩,⟨⟨Z977,(R Z4103 u100 100),Z977,Z977⟩,(R u1 Z1659 1),Z2654,Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1859613 ok1859613)
