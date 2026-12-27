import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2466004 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 208915598639164) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 12482723847) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401632412) (lf 5839069209)) (node (node (lf 1302663) (lf 3195163) (lf 1302663) (lf 1302663)) (node (lf 7315365933) (lf 12885426216) (lf 7315365933) (lf 7315365933)) (lf 5570650179) (lf 876643)) (node (node (lf 2080563219) (lf 3227975) (lf 2080563219) (lf 2080563219)) (node (lf 12148170915) (lf 16107044950) (lf 12148170915) (lf 12148170915)) (lf 936859236700815496) (lf 131407411962059)) (node (node (lf 12684861589) (lf 3252619) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 16040845519) (lf 8523735119))) (node (node (node (lf 1089541) (lf 1720444884026638398) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 16107044871) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 12765561280206010400794)) (node (node (lf 1543675923) (lf 3424553) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 119858847760436) (lf 7449485359) (lf 7449485359)) (lf 55530505183301) (lf 1603340847750348836)) (node (node (lf 88520954912905) (lf 3408215) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916265447573) (lf 136355146301546) (lf 103916265447573) (lf 103916265447573)) (lf 120410282221763) (lf 59930565189677)) (node (node (lf 12819112095) (lf 3383707) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 8855378520966094717072) (lf 62129856946257))) (node (node (node (lf 1368199) (lf 3326211) (lf 1368199) (lf 1368199)) (node (lf 10920724715757726105608) (lf 13422362641) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1581121) (lf 68725718556749)) (node (node (lf 14161240211) (lf 3473717) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651750) (lf 138550948364346) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8412634141899923931268) (lf 6644359207)) (node (node (lf 50029859659795) (lf 3391845) (lf 50029859659795) (lf 50029859659795)) (lf 1396146674166186006) (lf 6241787981) (lf 139104127639781)) (node (node (lf 106113677910169) (lf 12080685108) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860085) (lf 981901281160872082) (lf 132506789224625))) (node (node (node (lf 1286277) (lf 3162383) (lf 1286277) (lf 1286277)) (node (lf 129204361715875) (lf 10200875032) (lf 129204361715875) (lf 129204361715875)) (lf 106115557171377) (lf 17114587295)) (node (node (lf 117108525670547) (lf 3211583) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607917) (lf 128656283091016) (lf 132504104607917) (lf 132504104607917)) (lf 113263053914246) (lf 61030211084387)) (node (node (lf 1286173) (lf 3309933) (lf 1286173) (lf 1286173)) (lf 66524816023605) (lf 7449747535) (lf 9298226494919463764140)) (node (node (lf 6644129827) (lf 15704563818) (lf 6644129827) (lf 6644129827)) (lf 139101174472891) (lf 117112082825364) (lf 1728691)))) (node (node (node (node (lf 548899) (lf 16980476092) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 13422362631) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4362592315) (lf 8120868889)) (node (node (lf 1695903) (lf 3522847) (lf 1695903) (lf 1695903)) (node (lf 15906218155) (lf 14630469672) (lf 15906218155) (lf 15906218155)) (lf 13624713411) (lf 7181459491)) (node (node (lf 83573018345606) (lf 3195211) (lf 83573018345606) (lf 83573018345606)) (node (lf 837768498751226002) (lf 125358956118106) (lf 837768498751226002) (lf 837768498751226002)) (lf 1044949476249731208) (lf 1071986469458690250)) (node (node (lf 2214846487) (lf 3449251) (lf 2214846487) (lf 2214846487)) (lf 33539064487979) (lf 62127843434569) (lf 132507192090831))) (node (node (node (lf 565253) (lf 140204243271902) (lf 565253) (lf 565253)) (node (lf 3154452519) (lf 16912449543) (lf 3154452519) (lf 3154452519)) (lf 106115691405487) (lf 122610245001371)) (node (node (lf 1812127763) (lf 3195179) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 136351522422836) (lf 4228243495) (lf 4228243495)) (lf 97926681079912863791333380) (lf 130307497681093)) (node (node (lf 6789122479188201341064) (lf 3539287) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846777897163571348) (lf 138554572243056) (lf 846777897163571348) (lf 846777897163571348)) (lf 129206509461699) (lf 62129722662989)) (node (node (lf 14966579355) (lf 3506559) (lf 14966579355) (lf 14966579355)) (lf 102816351084699) (lf 5704933443) (lf 13577312605488510795824))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 14630469649) (lf 58827831877675) (lf 58827831877675)) (lf 96716463925156082222497824) (lf 52232909938767)) (node (node (lf 29139004465171) (lf 3408183) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446959) (lf 12885606464) (lf 62126769446959) (lf 62126769446959)) (lf 1630279) (lf 196819963920422)) (node (node (lf 10404368998033204142098) (lf 3359079) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362543157) (lf 7315628109) (lf 139104127639725)) (node (node (lf 10805813401) (lf 12885991488) (lf 10805813401) (lf 10805813401)) (lf 35738221977629) (lf 51132995624981) (lf 1085498367919390896))) (node (node (node (lf 1679517) (lf 3293455) (lf 1679517) (lf 1679517)) (node (lf 1053937981860438178) (lf 109961363914776) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7121298999747529801888) (lf 14966988961)) (node (node (lf 117110136316053) (lf 3375425) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080969475564863632) (lf 139651399532616) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 5436416071) (lf 59930565173291)) (node (node (lf 6241361947) (lf 3342703) (lf 6241361947) (lf 6241361947)) (lf 35737953443865) (lf 6375989319) (lf 69826572574827)) (node (node (lf 12013838499) (lf 16644087928) (lf 12013838499) (lf 12013838499)) (lf 139100906021037) (lf 6376054855) (lf 2039929)))) (node (node (node (node (lf 1597573) (lf 16980476092) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 704519) (lf 125905692565667) (lf 125905692565667)) (lf 4362592287) (lf 52233044189211)) (node (node (lf 270353) (lf 3277089) (lf 270353) (lf 270353)) (node (lf 12684992677) (lf 16643981352) (lf 12684992677) (lf 12684992677)) (lf 14161600707) (lf 15772442819)) (node (node (lf 18143619768341) (lf 3457359) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363464596172608782372) (lf 138553095848026) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829174300739) (lf 1071985919098699946)) (node (node (lf 4228112411) (lf 3219847) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051482) (lf 14027448525) (lf 140203773485263))) (node (node (node (lf 1613957) (lf 1148553160883421374) (lf 1613957) (lf 1613957)) (node (lf 385063) (lf 10200743953) (lf 385063) (lf 385063)) (lf 140200686117023) (lf 122060489179290)) (node (node (lf 82814444134824463330082835) (lf 3326251) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702695) (lf 109963645616186) (lf 11879702695) (lf 11879702695)) (lf 117111747289283) (lf 128108474179749)) (node (node (lf 828750302635278472) (lf 3490139) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825623063) (lf 139654889193596) (lf 3825623063) (lf 3825623063)) (lf 1053955576194228418) (lf 68726792429645)) (node (node (lf 8191210140627843104918) (lf 1106053) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 846779546229620890) (lf 5839151123) (lf 132507192107217))) (node (node (node (lf 368657) (lf 3211529) (lf 368657) (lf 368657)) (node (lf 10994736874783114616866) (lf 15704342545) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208975238511067168) (lf 69825364451359)) (node (node (lf 46732801155093) (lf 3522871) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446953) (lf 131954281152576) (lf 62126769446953) (lf 62126769446953)) (lf 5302198343) (lf 136904835899593)) (node (node (lf 120407060603027) (lf 3506535) (lf 120407060603027) (lf 120407060603027)) (lf 4362543145) (lf 14027432133) (lf 139104396091597)) (node (node (lf 1335331) (lf 14228168788) (lf 1335331) (lf 1335331)) (lf 68723570810925) (lf 5704818709) (lf 811059))) (node (node (node (lf 385041) (lf 3522835) (lf 385041) (lf 385041)) (node (lf 3020251173) (lf 125354526933016) (lf 3020251173) (lf 3020251173)) (lf 869299194036617376) (lf 14899871904)) (node (node (lf 7822230218758660702340) (lf 3547567) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557187619) (lf 128657088397396) (lf 3557187619) (lf 3557187619)) (lf 5436416009) (lf 13355938164705535475754)) (node (node (lf 4093878293) (lf 3457393) (lf 4093878293) (lf 4093878293)) (lf 106115288703129) (lf 14027448523) (lf 7584210991)) (node (node (lf 12013887651) (lf 17046741118) (lf 12013887651) (lf 12013887651)) (lf 139101174472885) (lf 52232641470487) (lf 136905708339384)))) (node (node (node (node (lf 1335443) (lf 210015244632126) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 15301640199) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 4228341807) (lf 52232909905947)) (node (node (lf 1319057) (lf 3227941) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 105565196386356) (lf 1433647) (lf 1433647)) (lf 1613893) (lf 59930162520101)) (node (node (lf 18143619751945) (lf 3342673) (lf 18143619751945) (lf 18143619751945)) (node (lf 11363464596172608667668) (lf 136354743648356) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 12175328513094859710530) (lf 62129722712141)) (node (node (lf 6375858207) (lf 3441021) (lf 6375858207) (lf 6375858207)) (lf 105016045559979) (lf 14027432137) (lf 1080995317913600174))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 31338833174565) (lf 12080021521) (lf 31338833174565) (lf 31338833174565)) (lf 1144019871287689390) (lf 68725718605909)) (node (node (lf 14161191059) (lf 3326257) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 125356808634426) (lf 16040452267) (lf 16040452267)) (lf 125907840344261) (lf 1044961022799544484)) (node (node (lf 50029859676187) (lf 3318163) (lf 50029859676187) (lf 50029859676187)) (lf 4228276263) (lf 5167996997) (lf 132507057873125)) (node (node (lf 10625473221738958618640) (lf 10201636888) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 35738222026781) (lf 14295916739) (lf 132507191877809))) (node (node (node (lf 368669) (lf 3244301) (lf 368669) (lf 368669)) (node (lf 102815948431523) (lf 16644186232) (lf 102815948431523) (lf 102815948431523)) (lf 106115691421857) (lf 14967070927)) (node (node (lf 86321931657363) (lf 3522875) (lf 86321931657363) (lf 86321931657363)) (node (lf 91882494649641645356941328) (lf 116561655005256) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 98530627489893313900199942) (lf 131957033566408)) (node (node (lf 120409073901723) (lf 3441003) (lf 120409073901723) (lf 120409073901723)) (lf 8120639529) (lf 1695823) (lf 9298240007368016167116)) (node (node (lf 2886000675) (lf 14630821978) (lf 2886000675) (lf 2886000675)) (lf 95509714816837451367415836) (lf 14295908548) (lf 2023635))) (node (node (node (lf 647199) (lf 3277077) (lf 647199) (lf 647199)) (node (lf 4094042157) (lf 138548666662936) (lf 4094042157) (lf 4094042157)) (lf 5033730115) (lf 827491)) (node (node (lf 47830433718291) (lf 3195205) (lf 47830433718291) (lf 47830433718291)) (node (lf 417811) (lf 139652204838996) (lf 417811) (lf 417811)) (lf 128107132035269) (lf 131407546245323)) (node (node (lf 10537361557) (lf 3424627) (lf 10537361557) (lf 10537361557)) (lf 105565532881048) (lf 14966972619) (lf 7449960527)) (node (node (lf 29139809902627) (lf 327687) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 5839167561) (lf 2072701))))) (node (node (node (node (node (lf 548869) (lf 1711436585126035516) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 12483354682) (lf 55528357437477) (lf 55528357437477)) (lf 9298010295745849426076) (lf 8120885273)) (node (node (lf 1433735) (lf 3244315) (lf 1433735) (lf 1433735)) (node (lf 11879686315) (lf 13422362664) (lf 11879686315) (lf 11879686315)) (lf 6644392003) (lf 811075)) (node (node (lf 5838659603) (lf 3424585) (lf 5838659603) (lf 5838659603)) (node (lf 12148170899) (lf 16643981398) (lf 12148170899) (lf 12148170899)) (lf 8560226109437932765320) (lf 131407411962027)) (node (node (lf 846764701413228692) (lf 3375481) (lf 846764701413228692) (lf 846764701413228692)) (lf 34638710399027) (lf 8781650092566125297862) (lf 8523735087))) (node (node (node (lf 73733) (lf 140204310388927) (lf 73733) (lf 73733)) (node (lf 2751782947) (lf 16107233392) (lf 2751782947) (lf 2751782947)) (lf 8523341871) (lf 12765570287405265141786)) (node (node (lf 1812111379) (lf 3457321) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 125356405981236) (lf 3154468903) (lf 3154468903)) (lf 55531042054213) (lf 130307766132963)) (node (node (lf 101715631349909) (lf 3424599) (lf 101715631349909) (lf 101715631349909)) (node (lf 101716973625493) (lf 138554169589866) (lf 101716973625493) (lf 101716973625493)) (lf 129206375243971) (lf 68726792478797)) (node (node (lf 14966595743) (lf 3408255) (lf 14966595743) (lf 14966595743)) (lf 105015911276715) (lf 1728595) (lf 62129856946225))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (node (lf 10920724719606218145800) (lf 14227767313) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 35738356260913) (lf 68725718556701)) (node (node (lf 7748434236364146507923) (lf 3506485) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 139650460008506) (lf 1450033) (lf 1450033)) (lf 8412670170696942895236) (lf 196819964149830)) (node (node (lf 50031738740763) (lf 3424613) (lf 50031738740763) (lf 50031738740763)) (lf 1396149973103722518) (lf 7315529805) (lf 130307900350669)) (node (node (lf 10805829785) (lf 12482723845) (lf 10805829785) (lf 10805829785)) (lf 68723570860077) (lf 1744981) (lf 1085498367919587536))) (node (node (node (lf 1417349) (lf 3211535) (lf 1417349) (lf 1417349)) (node (lf 129205167055019) (lf 98966247473176) (lf 129205167055019) (lf 129205167055019)) (lf 106115557171361) (lf 140202699612367)) (node (node (lf 117110136283283) (lf 3244351) (lf 117110136283283) (lf 117110136283283)) (node (lf 864788446912544912) (lf 131954818023496) (lf 864788446912544912) (lf 864788446912544912)) (lf 1646665) (lf 61030211084363)) (node (node (lf 2214830107) (lf 3342701) (lf 2214830107) (lf 2214830107)) (lf 31339638497305) (lf 5302214727) (lf 9298240007367613317292)) (node (node (lf 87650737709102135901454371) (lf 16107044869) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665325) (lf 14295793812) (lf 135255098540210)))) (node (node (node (node (lf 9518817198302440767492) (lf 2072764) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 13422878792) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244511) (lf 8120770585)) (node (node (lf 1695919) (lf 3178785) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 15301640232) (lf 11879686309) (lf 11879686309)) (lf 14161584323) (lf 15772459235)) (node (node (lf 86871620378758) (lf 3244363) (lf 86871620378758) (lf 86871620378758)) (node (lf 1482805) (lf 128657491050586) (lf 1482805) (lf 1482805)) (lf 1663051) (lf 1071986469458690218)) (node (node (lf 4228128799) (lf 3473785) (lf 4228128799) (lf 4228128799)) (lf 33539064487963) (lf 62127843418185) (lf 132507192090799))) (node (node (node (lf 1122437) (lf 140204243271870) (lf 1122437) (lf 1122437)) (node (lf 335911) (lf 16912539772) (lf 335911) (lf 335911)) (lf 106115691405471) (lf 120410684874907)) (node (node (lf 5570224147) (lf 3244331) (lf 5570224147) (lf 5570224147)) (node (lf 7449468967) (lf 138550545711156) (lf 7449468967) (lf 7449468967)) (lf 112713432342723) (lf 125909316706469)) (node (node (lf 720660063086346376) (lf 3359067) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 828761849185206420) (lf 139654083887216) (lf 828761849185206420) (lf 828761849185206420)) (lf 129207314800843) (lf 62129722662957)) (node (node (lf 12819095703) (lf 3539327) (lf 12819095703) (lf 12819095703)) (lf 855787295844221098) (lf 5704933395) (lf 1657386792661942320))) (node (node (node (lf 684626317392527492) (lf 3547567) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 58827831894059) (lf 14630920282) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238779568176) (lf 69825364451415)) (node (node (lf 46731190509587) (lf 3424567) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737416605737) (lf 119859653066816) (lf 35737416605737) (lf 35737416605737)) (lf 43435608825923) (lf 1612349146315407398)) (node (node (lf 102815008792731) (lf 3408231) (lf 102815008792731) (lf 102815008792731)) (lf 3825639465) (lf 14027432139) (lf 139104396091621)) (node (node (lf 12953329821) (lf 13422362629) (lf 12953329821) (lf 12953329821)) (lf 68723839311925) (lf 46734814781461) (lf 1085498367650955440))) (node (node (node (lf 1679533) (lf 3326223) (lf 1679533) (lf 1679533)) (node (lf 1053944578930204834) (lf 116558433779736) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 869299194305118384) (lf 1818832)) (node (node (lf 117110136348821) (lf 3408193) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 14227783764) (lf 1466419) (lf 1466419)) (lf 44535120453641) (lf 59930564976683)) (node (node (lf 2214830101) (lf 3375473) (lf 2214830101) (lf 2214830101)) (lf 66524816023593) (lf 7449731143) (lf 62129856929871)) (node (node (lf 15235063971) (lf 16912449541) (lf 15235063971) (lf 15235063971)) (lf 139100906021021) (lf 6376054807) (lf 25233924152)))) (node (node (node (node (lf 1204359) (lf 2089087) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 1106006) (lf 125906229436579) (lf 125906229436579)) (lf 8523358271) (lf 51133398278219)) (node (node (lf 401425) (lf 3359011) (lf 401425) (lf 401425)) (node (lf 15906218149) (lf 16912449576) (lf 15906218149) (lf 15906218149)) (lf 15235342531) (lf 15772442787)) (node (node (lf 13745439023113) (lf 3178833) (lf 13745439023113) (lf 13745439023113)) (node (lf 11363464596172608782356) (lf 139652607492186) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 58829979639883) (lf 1941613)) (node (node (lf 6375596059) (lf 3375485) (lf 6375596059) (lf 6375596059)) (lf 11584834534455803985946) (lf 132505178595533) (lf 140203773485231))) (node (node (node (lf 1105927) (lf 3162371) (lf 1105927) (lf 1105927)) (node (lf 11208507526) (lf 10201735192) (lf 11208507526) (lf 11208507526)) (lf 140200551866543) (lf 120410617757850)) (node (node (lf 10134659219) (lf 3178801) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 116560715481146) (lf 12819243183) (lf 12819243183)) (lf 125907840311491) (lf 130307497435301)) (node (node (lf 828750302635262088) (lf 3277149) (lf 828750302635262088) (lf 828750302635262088)) (lf 4228325415) (lf 1053962173398221003) (lf 68726792429613)) (node (node (lf 1318945) (lf 1089553) (lf 1318945) (lf 1318945)) (lf 855786745484361882) (lf 6107586627) (lf 132507192107185))) (node (node (node (lf 630801) (lf 3227913) (lf 630801) (lf 630801)) (node (lf 96218878664867) (lf 16107044881) (lf 96218878664867) (lf 96218878664867)) (lf 11806208974138999439392) (lf 69825364418639)) (node (node (lf 46732801187861) (lf 3359035) (lf 46732801187861) (lf 46732801187861)) (node (lf 91880723694654925561987088) (lf 136352327729216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5839069255) (lf 136905372803273)) (node (node (lf 120409073885339) (lf 3539303) (lf 120409073885339) (lf 120409073885339)) (lf 4362543129) (lf 15906513101) (lf 139104396091565)) (node (node (lf 2617548835) (lf 704517) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 51132995510293) (lf 679987))) (node (node (node (lf 647185) (lf 3178773) (lf 647185) (lf 647185)) (node (lf 4094009387) (lf 128653061865496) (lf 4094009387) (lf 4094009387)) (lf 869298094524989600) (lf 14899871904)) (node (node (lf 7822230220957683957892) (lf 3391811) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187603) (lf 131955623329876) (lf 3557187603) (lf 3557187603)) (lf 12101424440460528091144) (lf 13355938164705535279146)) (node (node (lf 6241361941) (lf 3482023) (lf 6241361941) (lf 6241361941)) (lf 136902151184565) (lf 14027448519) (lf 69826572574799)) (node (node (lf 15235113123) (lf 1105937) (lf 15235113123) (lf 15235113123)) (lf 139101174472877) (lf 47834326425623) (lf 16712122552)))) (node (node (node (node (lf 1597587) (lf 210015244501054) (lf 1597587) (lf 1597587)) (node (lf 1026919682161262724) (lf 15301927012) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 4228341791) (lf 12765570287955625001034)) (node (node (lf 1450129) (lf 3309861) (lf 1450129) (lf 1450129)) (node (lf 3288719403) (lf 109963242962996) (lf 3288719403) (lf 3288719403)) (lf 55530236715075) (lf 1603340847750594628)) (node (node (lf 2214797333) (lf 3391829) (lf 2214797333) (lf 2214797333)) (node (lf 103916265447603) (lf 138553766936676) (lf 103916265447603) (lf 103916265447603)) (lf 12175328519692063703115) (lf 62129722712109)) (node (node (lf 86441664369572614550798358) (lf 3473789) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105016045559963) (lf 132505178579145) (lf 1144046262788145326))) (node (node (node (lf 581639) (lf 3227907) (lf 581639) (lf 581639)) (node (lf 31339370061863) (lf 12080783412) (lf 31339370061863) (lf 31339370061863)) (lf 1144019871287689374) (lf 51133398294557)) (node (node (lf 10403111059) (lf 3375413) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 128655343566906) (lf 12819226791) (lf 12819226791)) (lf 125908377215173) (lf 1062975421309026468)) (node (node (lf 32437539397651) (lf 3342687) (lf 32437539397651) (lf 32437539397651)) (lf 3422871575) (lf 6241755211) (lf 139104396091627)) (node (node (lf 88521357631641) (lf 327685) (lf 88521357631641) (lf 88521357631641)) (lf 68723839311931) (lf 14295916691) (lf 132507057856721))) (node (node (node (lf 630813) (lf 3260685) (lf 630813) (lf 630813)) (node (lf 129204227498147) (lf 16912449553) (lf 129204227498147) (lf 129204227498147)) (lf 106115691389105) (lf 17114587355)) (node (node (lf 99516071190675) (lf 3178813) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 13422477384) (lf 106114751783085) (lf 106114751783085)) (lf 113812943986883) (lf 136355080077512)) (node (node (lf 120409073868947) (lf 3457387) (lf 120409073868947) (lf 120409073868947)) (lf 8120639513) (lf 5436465227) (lf 9298240007368016167084)) (node (node (lf 3422871587) (lf 15301640197) (lf 3422871587) (lf 3422871587)) (lf 106115557187765) (lf 117112082825364) (lf 2023603))) (node (node (node (lf 647215) (lf 3211543) (lf 647215) (lf 647215)) (node (lf 7315267629) (lf 139648178307096) (lf 7315267629) (lf 7315267629)) (lf 5570601027) (lf 7181475939)) (node (node (lf 2080579607) (lf 3227973) (lf 2080579607) (lf 2080579607)) (node (lf 3959840803) (lf 14630469718) (lf 3959840803) (lf 3959840803)) (lf 128106595131529) (lf 131407546245291)) (node (node (lf 12684861595) (lf 3473779) (lf 12684861595) (lf 12684861595)) (lf 136352328261812) (lf 16040714443) (lf 7449960495)) (node (node (lf 55528088969251) (lf 1105960) (lf 55528088969251) (lf 55528088969251)) (lf 7084401006900703232156) (lf 8120885333) (lf 68726792364093))))) (node (node (node (node (node (lf 286727) (lf 1711436585126035516) (lf 286727) (lf 286727)) (node (lf 55528894308389) (lf 12885426183) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808193998979228) (lf 8120868937)) (node (node (lf 1695879) (lf 3277083) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 14227767336) (lf 11611234469) (lf 11611234469)) (lf 97322144410151951708749891) (lf 811043)) (node (node (lf 5838725143) (lf 3457353) (lf 5838725143) (lf 5838725143)) (node (lf 12550824099) (lf 16912449622) (lf 12550824099) (lf 12550824099)) (lf 1044945627757707400) (lf 131407411765419)) (node (node (lf 1302559) (lf 3408249) (lf 1302559) (lf 1302559)) (lf 34638710399019) (lf 1712209) (lf 110621361578709332567638062))) (node (node (node (lf 172037) (lf 140204310257855) (lf 172037) (lf 172037)) (node (lf 2751782947) (lf 16643981319) (lf 2751782947) (lf 2751782947)) (lf 8523341855) (lf 122610245066955)) (node (node (lf 3422724115) (lf 3522857) (lf 3422724115) (lf 3422724115)) (node (lf 4228243499) (lf 128654940913716) (lf 4228243499) (lf 4228243499)) (lf 55531042086981) (lf 128108474425541)) (node (node (lf 101715094446217) (lf 3473751) (lf 101715094446217) (lf 101715094446217)) (node (lf 103915996881045) (lf 139653681234026) (lf 103915996881045) (lf 103915996881045)) (lf 129207314784459) (lf 68726792478765)) (node (node (lf 10671579287) (lf 3441023) (lf 10671579287) (lf 10671579287)) (lf 105015911276699) (lf 5839167571) (lf 1657386792662171728))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 10920724719606218129416) (lf 704529) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 35738222010417) (lf 12839352759550854397980)) (node (node (lf 1220629) (lf 3522869) (lf 1220629) (lf 1220629)) (node (lf 35737416622121) (lf 109964048269376) (lf 35737416622121) (lf 35737416622121)) (lf 8412670172895966150788) (lf 196819964149798)) (node (node (lf 50031738707987) (lf 3457381) (lf 50031738707987) (lf 50031738707987)) (lf 1396149972701069334) (lf 6241755205) (lf 130307900350637)) (node (node (lf 12953329823) (lf 12483338298) (lf 12953329823) (lf 12953329823)) (lf 68723570860061) (lf 5704933445) (lf 1085498367919587504))) (node (node (node (lf 1679493) (lf 3244303) (lf 1679493) (lf 1679493)) (node (lf 129205167022243) (lf 102264782405656) (lf 129205167022243) (lf 129205167022243)) (lf 106115557105825) (lf 140202699612319)) (node (node (lf 99516339658901) (lf 3277119) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080961229026328720) (lf 136352864600136) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 44535120453701) (lf 61030211084331)) (node (node (lf 1946378261) (lf 3285391) (lf 1946378261) (lf 1946378261)) (lf 66524279119913) (lf 6375989323) (lf 1957999)) (node (node (lf 11208532131) (lf 16107217008) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 5839151175) (lf 17114800375)))) (node (node (node (node (lf 1204357) (lf 16980476092) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 14227767303) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823350956091) (lf 1794139)) (node (node (lf 927837191354318982) (lf 3211553) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685025453) (lf 15704342568) (lf 12685025453) (lf 12685025453)) (lf 15235326147) (lf 15369789635)) (node (node (lf 86871553228934) (lf 3293515) (lf 86871553228934) (lf 86871553228934)) (node (lf 33538661834789) (lf 131956025983066) (lf 33538661834789) (lf 33538661834789)) (lf 58829979623499) (lf 1071986469458493610)) (node (node (lf 6375612447) (lf 3539321) (lf 6375612447) (lf 6375612447)) (lf 94902964506261946789871642) (lf 12396576851988690042896) (lf 140203907735759))) (node (node (node (lf 1220741) (lf 140204243140798) (lf 1220741) (lf 1220741)) (node (lf 3154436131) (lf 17046683655) (lf 3154436131) (lf 3154436131)) (lf 140200686117051) (lf 122060489244874)) (node (node (lf 3422773267) (lf 3260715) (lf 3422773267) (lf 3422773267)) (node (lf 7449600047) (lf 139650057355316) (lf 7449600047) (lf 7449600047)) (lf 117111478853827) (lf 130307766132933)) (node (node (lf 828750302635278484) (lf 3391835) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 846776247694688404) (lf 138555109113976) (lf 846776247694688404) (lf 846776247694688404)) (lf 129207314768067) (lf 68727060930637)) (node (node (lf 14966579351) (lf 1105925) (lf 14966579351) (lf 14966579351)) (lf 855787295844221082) (lf 6107619411) (lf 1657386792527724592))) (node (node (node (lf 900799099506311300) (lf 3383707) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58827831861283) (lf 15301640209) (lf 58827831861283) (lf 58827831861283)) (lf 11806208975238779568160) (lf 52232909938719)) (node (node (lf 46732801122323) (lf 3473719) (lf 46732801122323) (lf 46732801122323)) (node (lf 62125695672361) (lf 125357211287616) (lf 62125695672361) (lf 62125695672361)) (lf 4899528771) (lf 136905372803301)) (node (node (lf 120407194837147) (lf 3424615) (lf 120407194837147) (lf 120407194837147)) (lf 3825639449) (lf 13758980293) (lf 132507057823949)) (node (node (lf 12953329817) (lf 13422862408) (lf 12953329817) (lf 12953329817)) (lf 68723839311917) (lf 6241820741) (lf 1085497268139327664))) (node (node (node (lf 918828892453732484) (lf 3391763) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1417261) (lf 10201251864) (lf 1417261) (lf 1417261)) (lf 869299194305118368) (lf 14899871904)) (node (node (lf 6641530511650192507012) (lf 3440961) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 434227) (lf 119860995244116) (lf 434227) (lf 434227)) (lf 5436416069) (lf 61030076801067)) (node (node (lf 4093911069) (lf 3408241) (lf 4093911069) (lf 4093911069)) (lf 66524816023577) (lf 7449862223) (lf 8523751535)) (node (node (lf 11476983971) (lf 16912523388) (lf 11476983971) (lf 11476983971)) (lf 106115557138605) (lf 5839052823) (lf 136905775456441)))) (node (node (node (node (lf 1335431) (lf 69826438225983) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 14630469639) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956079) (lf 51133398278171)) (node (node (lf 663569) (lf 3178789) (lf 663569) (lf 663569)) (node (lf 15906349229) (lf 17046683688) (lf 15906349229) (lf 15906349229)) (lf 14161633475) (lf 1053967672365564066)) (node (node (lf 1677910037) (lf 3211601) (lf 1677910037) (lf 1677910037)) (node (lf 11363446580124630417428) (lf 128658162139236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 58829979607107) (lf 62129722712165)) (node (node (lf 4228112407) (lf 3391869) (lf 4228112407) (lf 4228112407)) (lf 11584825526706189451290) (lf 14027448521) (lf 1144046262788374734))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (node (lf 11678310534) (lf 327697) (lf 11678310534) (lf 11678310534)) (lf 140200551866527) (lf 999919527894007962)) (node (node (lf 10403094675) (lf 3211569) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 12482953274) (lf 16040468655) (lf 16040468655)) (lf 125908377182403) (lf 1062977070778040516)) (node (node (lf 1269787) (lf 3342685) (lf 1269787) (lf 1269787)) (lf 4228325399) (lf 1679437) (lf 110016382146554406048989228)) (node (node (lf 35736342749209) (lf 1187973) (lf 35736342749209) (lf 35736342749209)) (lf 1548349) (lf 6107586579) (lf 132507192074449))) (node (node (node (lf 368645) (lf 3178765) (lf 368645) (lf 368645)) (node (lf 102816082665643) (lf 16107315312) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421881) (lf 69825364418591)) (node (node (lf 83417800140907063963435012) (lf 3391803) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91882494582086001678942224) (lf 138551351017536) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5839052867) (lf 1117024664621449416)) (node (node (lf 102815008776339) (lf 3359083) (lf 102815008776339) (lf 102815008776339)) (lf 8120705081) (lf 15906480325) (lf 139104127590605)) (node (node (lf 2885984291) (lf 1089622) (lf 2885984291) (lf 2885984291)) (lf 95507501207548606221221916) (lf 12544200348022960848916) (lf 203416228479026))) (node (node (node (lf 647175) (lf 3195157) (lf 647175) (lf 647175)) (node (lf 7315234859) (lf 131951596797976) (lf 7315234859) (lf 7315234859)) (lf 1597507) (lf 1704096)) (node (node (lf 1237015) (lf 3424579) (lf 1237015) (lf 1237015)) (node (lf 483379) (lf 136353669906516) (lf 483379) (lf 483379)) (lf 128106595147973) (lf 13355929156955920744490)) (node (node (lf 6241624093) (lf 3359091) (lf 6241624093) (lf 6241624093)) (lf 136901614280857) (lf 14966989007) (lf 69826572574767)) (node (node (lf 8338730055520019054755) (lf 10200743943) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472861) (lf 52232641372183) (lf 136905708339384)))) (node (node (node (node (lf 1597603) (lf 1720444884026638398) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 15704342535) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8523341883) (lf 12765570287955625000986)) (node (node (lf 1712273) (lf 3375401) (lf 1712273) (lf 1712273)) (node (lf 3288719399) (lf 116560312827956) (lf 3288719399) (lf 3288719399)) (lf 55530505150531) (lf 1603340847750594596)) (node (node (lf 3825410069) (lf 3424597) (lf 3825410069) (lf 3825410069)) (node (lf 101716973740181) (lf 139653278580836) (lf 101716973740181) (lf 101716973740181)) (lf 120410416455883) (lf 68726792478821)) (node (node (lf 10805829787) (lf 3539325) (lf 10805829787) (lf 10805829787)) (lf 103916399648939) (lf 16174948557) (lf 1144045712696787118))) (node (node (node (lf 1122439) (lf 3260675) (lf 1122439) (lf 1122439)) (node (lf 31339370061861) (lf 12482723857) (lf 31339370061861) (lf 31339370061861)) (lf 1144019871287591070) (lf 68725718605901)) (node (node (lf 12013723795) (lf 3391797) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 131953878499386) (lf 16040452263) (lf 16040452263)) (lf 125908377247941) (lf 1062977070777794724)) (node (node (lf 50031738724379) (lf 3514795) (lf 50031738724379) (lf 50031738724379)) (lf 1396149973103820838) (lf 7315497035) (lf 132507057873101)) (node (node (lf 106113677910173) (lf 1089576) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504365) (lf 14698569923) (lf 132507057856689))) (node (node (node (lf 630829) (lf 3293453) (lf 630829) (lf 630829)) (node (lf 129205167038635) (lf 17046683665) (lf 129205167038635) (lf 129205167038635)) (lf 106115691389089) (lf 14967070879)) (node (node (lf 117108257235091) (lf 3195197) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849709) (lf 119860189937736) (lf 132503030849709) (lf 132503030849709)) (lf 109964519030918) (lf 136355549880520)) (node (node (lf 837756402579759250) (lf 3178861) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953542185) (lf 5436465223) (lf 8855504637150434525356)) (node (node (lf 6644097059) (lf 15301910628) (lf 6644097059) (lf 6644097059)) (lf 106115557187757) (lf 14295908500) (lf 1859795))) (node (node (node (lf 9961593105864873607174) (lf 3227927) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009381) (lf 12080021544) (lf 4094009381) (lf 4094009381)) (lf 5033746499) (lf 6778806339)) (node (node (lf 47830836387863) (lf 3162439) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959840787) (lf 15301640278) (lf 3959840787) (lf 3959840787)) (lf 128107132035209) (lf 130307900334283)) (node (node (lf 10805813397) (lf 3506547) (lf 10805813397) (lf 10805813397)) (lf 136351858458776) (lf 14966972615) (lf 69826438324303)) (node (node (lf 55528357404707) (lf 12080021511) (lf 55528357404707) (lf 55528357404707)) (lf 9298023808194401697964) (lf 5839167513) (lf 208915598770268))))) (node (node (node (node (node (lf 286739) (lf 2072812) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 12886007872) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 5704851481)) (node (node (lf 1433759) (lf 3490079) (lf 1433759) (lf 1433759)) (node (lf 12684992683) (lf 704552) (lf 12684992683) (lf 12684992683)) (lf 13356277955) (lf 7181459523)) (node (node (lf 84023517438318590189256710) (lf 3162443) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 17046683734) (lf 12550824083) (lf 12550824083)) (lf 1044949476249747592) (lf 129207851638955)) (node (node (lf 2214846491) (lf 3424633) (lf 2214846491) (lf 2214846491)) (lf 34638710399003) (lf 62127843434573) (lf 140203907735787))) (node (node (node (lf 303109) (lf 140203773386943) (lf 303109) (lf 303109)) (node (lf 3154452519) (lf 16644104312) (lf 3154452519) (lf 3154452519)) (lf 96114251527134608856825886) (lf 122610245066907)) (node (node (lf 5570207763) (lf 3162411) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 131953475846196) (lf 7449468971) (lf 7449468971)) (lf 97926090784102505085681668) (lf 128108474425509)) (node (node (lf 101715631349897) (lf 3490135) (lf 101715631349897) (lf 101715631349897)) (node (lf 846777897163571364) (lf 136355548954736) (lf 846777897163571364) (lf 846777897163571364)) (lf 120410416439491) (lf 68727060930661)) (node (node (lf 12819095707) (lf 3473791) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 6107603027) (lf 1657386792662171696))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 1187926) (lf 1400875) (lf 1400875)) (lf 35738221944865) (lf 1826911)) (node (node (lf 29138736029715) (lf 3359031) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695688745) (lf 116561118134336) (lf 62125695688745) (lf 62125695688745)) (lf 8412670172896167501956) (lf 196819158614054)) (node (node (lf 10404224882845128286226) (lf 3539301) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 7315497029) (lf 139104127639757)) (node (node (lf 106113677893785) (lf 12885426181) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977645) (lf 5704933397) (lf 8892402629997261095088))) (node (node (node (lf 1417373) (lf 3260687) (lf 1417373) (lf 1417373)) (node (lf 837765199746654370) (lf 105563317338136) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115288670369) (lf 1144036915530023070)) (node (node (lf 117108525703317) (lf 3350935) (lf 117108525703317) (lf 117108525703317)) (node (lf 1080969475564880016) (lf 138551887888456) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 40136939708425) (lf 59930565173323)) (node (node (lf 4093878299) (lf 3309935) (lf 4093878299) (lf 4093878299)) (lf 66524279119897) (lf 7449731147) (lf 7584211051)) (node (node (lf 11476967587) (lf 16643981317) (lf 11476967587) (lf 11476967587)) (lf 139100906021045) (lf 5839151127) (lf 17047683319)))) (node (node (node (node (lf 1335429) (lf 16980476092) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 14228185172) (lf 99517413499043) (lf 99517413499043)) (lf 4362592303) (lf 52233044189259)) (node (node (lf 139273) (lf 3244321) (lf 139273) (lf 139273)) (node (lf 15906250925) (lf 16107044904) (lf 15906250925) (lf 15906250925)) (lf 13624729795) (lf 15369789603)) (node (node (lf 1253401) (lf 3342667) (lf 1253401) (lf 1253401)) (node (lf 29140480991253) (lf 136354072559706) (lf 29140480991253) (lf 29140480991253)) (lf 50033081278531) (lf 1062978719843958954)) (node (node (lf 2080595991) (lf 3187075) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051498) (lf 114912858317001) (lf 140203907735727))) (node (node (node (lf 1351813) (lf 140203706269886) (lf 1351813) (lf 1351813)) (node (lf 319523) (lf 17046757502) (lf 319523) (lf 319523)) (lf 140200686117039) (lf 122060489244826)) (node (node (lf 5570256915) (lf 3309867) (lf 5570256915) (lf 5570256915)) (node (lf 11879702699) (lf 105565599039546) (lf 11879702699) (lf 11879702699)) (lf 125907571876035) (lf 130307766132901)) (node (node (lf 828746454143238280) (lf 3440987) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 846777897163456660) (lf 139654620758136) (lf 846777897163456660) (lf 846777897163456660)) (lf 981897982156300482) (lf 68727060930605)) (node (node (lf 14966841503) (lf 1089543) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 5839151171) (lf 132507192107241))) (node (node (node (lf 237585) (lf 3178761) (lf 237585) (lf 237585)) (node (lf 10994520702001000833058) (lf 15302008932) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11806208975238779502624) (lf 69825364451407)) (node (node (lf 29139004497941) (lf 3506487) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 128655746220096) (lf 62126769446957) (lf 62126769446957)) (lf 47834058006599) (lf 132506789388489)) (node (node (lf 102814874558611) (lf 3457383) (lf 102814874558611) (lf 102814874558611)) (lf 8120639541) (lf 15906480331) (lf 132507057823917)) (node (node (lf 7084274890716363292816) (lf 14227767301) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723839311901) (lf 6241820693) (lf 811091))) (node (node (node (lf 253969) (lf 3490067) (lf 253969) (lf 253969)) (node (lf 3288703019) (lf 119856968712216) (lf 3288703019) (lf 3288703019)) (lf 869299194305052832) (lf 1818784)) (node (node (lf 7822122132367603810436) (lf 3522881) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959857203) (lf 125358553464916) (lf 3959857203) (lf 3959857203)) (lf 4899512329) (lf 13355938164705535475786)) (node (node (lf 6241394717) (lf 3441009) (lf 6241394717) (lf 6241394717)) (lf 66524279021593) (lf 100949364644900102929465414) (lf 7584211023)) (node (node (lf 12013854883) (lf 17046683653) (lf 12013854883) (lf 12013854883)) (lf 106115557138589) (lf 52232641470535) (lf 16712122600)))) (node (node (node (node (lf 1597575) (lf 210015244632158) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 14630838362) (lf 810742502000967812) (lf 810742502000967812)) (lf 69823350956063) (lf 52232909905995)) (node (node (lf 1187977) (lf 3195173) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488486564) (lf 102266661453876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8338874188302428700867) (lf 1876069)) (node (node (lf 2214797335) (lf 3244369) (lf 2214797335) (lf 2214797335)) (node (lf 11363464594523139899412) (lf 131956697071716) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 12175256455500821782594) (lf 68727060930667)) (node (node (lf 6375596055) (lf 3416479) (lf 6375596055) (lf 6375596055)) (lf 11584834533905444192282) (lf 16174948559) (lf 1144046262788374702))) (node (node (node (lf 188423) (lf 3195139) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 1187880) (lf 26940786663461) (lf 26940786663461)) (lf 864796144299262110) (lf 51133398294605)) (node (node (lf 12013707411) (lf 3309873) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 119859250413626) (lf 12819226795) (lf 12819226795)) (lf 117111747322053) (lf 1062977070778040484)) (node (node (lf 32437673631771) (lf 3162463) (lf 32437673631771) (lf 32437673631771)) (lf 3825524759) (lf 5436448843) (lf 110016824881924623630434348)) (node (node (lf 35736342732825) (lf 10200743941) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026805) (lf 14698586323) (lf 132507192074417))) (node (node (node (lf 630789) (lf 3195149) (lf 630789) (lf 630789)) (node (lf 129204361732267) (lf 16643981329) (lf 129204361732267) (lf 129204361732267)) (lf 106115691421873) (lf 12913148743045081579550)) (node (node (lf 83418980732527781374738436) (lf 3440955) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91882494649641645491191824) (lf 139650862661696) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 5839118407) (lf 136355549880548)) (node (node (lf 120407194820755) (lf 3391851) (lf 120407194820755) (lf 120407194820755)) (lf 3825541145) (lf 1062963875027697860) (lf 139104127590573)) (node (node (lf 6644080675) (lf 14630469637) (lf 6644080675) (lf 6644080675)) (lf 95509714830349899919622172) (lf 117112149942421) (lf 2023651))) (node (node (node (lf 385055) (lf 3227925) (lf 385055) (lf 385055)) (node (lf 3288703013) (lf 136349643374616) (lf 3288703013) (lf 3288703013)) (lf 4765294659) (lf 1859683)) (node (node (lf 1677910035) (lf 3457347) (lf 1677910035) (lf 1677910035)) (node (lf 417827) (lf 138552693194836) (lf 417827) (lf 417827)) (lf 128107132035271) (lf 13355938164155175485482)) (node (node (lf 10805813403) (lf 3391859) (lf 10805813403) (lf 10805813403)) (lf 136902151184537) (lf 16040730831) (lf 8523735147)) (node (node (lf 1351717) (lf 10201653272) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 12617996332616565440534) (lf 16712007864)))) (node (node (node (node (lf 873787397950718084) (lf 1720444884026638398) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1026919682631049348) (lf 15704580202) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 69823216705583) (lf 12765570287955624935450)) (node (node (lf 1204243) (lf 3408169) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 12080300084) (lf 4228259887) (lf 4228259887)) (lf 55531042021443) (lf 1603336999258325028)) (node (node (lf 2214797321) (lf 3359063) (lf 2214797321) (lf 2214797321)) (node (lf 99517816152213) (lf 131957099724906) (lf 99517816152213) (lf 99517816152213)) (lf 129206509478091) (lf 59930565189709)) (node (node (lf 10805829783) (lf 3359103) (lf 10805829783) (lf 10805829783)) (lf 103916399648923) (lf 16174948553) (lf 1974385))) (node (node (node (lf 1237127) (lf 3293443) (lf 1237127) (lf 1237127)) (node (lf 10920724719606218145828) (lf 12885426193) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1144019321196232862) (lf 68725718605853)) (node (node (lf 12013756563) (lf 3424565) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 136351925076026) (lf 16040583343) (lf 16040583343)) (lf 7822338331541218279556) (lf 7449894951)) (node (node (lf 32437673615379) (lf 3375461) (lf 32437673615379) (lf 32437673615379)) (lf 1396149973103820822) (lf 5436448837) (lf 132507057873069)) (node (node (lf 10805829789) (lf 12080021509) (lf 10805829789) (lf 10805829789)) (lf 33539064504349) (lf 14698569875) (lf 132507057660081))) (node (node (node (lf 9887797121271134814212) (lf 3326221) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082649251) (lf 17046839422) (lf 102816082649251) (lf 102816082649251)) (lf 106115691323553) (lf 17114587343)) (node (node (lf 99516339626131) (lf 3277117) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607919) (lf 125357748158536) (lf 132504104607919) (lf 132504104607919)) (lf 113263121064070) (lf 1925227)) (node (node (lf 981871590655615122) (lf 3195245) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542169) (lf 6376005711) (lf 9298240007368015970476)) (node (node (lf 3422904355) (lf 15704342533) (lf 3422904355) (lf 3422904355)) (lf 106115557187741) (lf 117112082825364) (lf 1859763))) (node (node (node (lf 1302673) (lf 3162395) (lf 1302673) (lf 1302673)) (node (lf 7315234853) (lf 12482723880) (lf 7315234853) (lf 7315234853)) (lf 5570617411) (lf 6778806307)) (node (node (lf 5838675991) (lf 3211591) (lf 5838675991) (lf 5838675991)) (node (lf 12550840499) (lf 15704342614) (lf 12550840499) (lf 12550840499)) (lf 1044949476249747652) (lf 130307900137643)) (node (node (lf 12684894365) (lf 3539315) (lf 12684894365) (lf 12684894365)) (lf 136352328261784) (lf 16040714439) (lf 69826438324271)) (node (node (lf 55528894275619) (lf 12080701492) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401697948) (lf 8120885321) (lf 208915598770236))))))
set_option maxRecDepth 524288 in
private def p2466004 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ddc3614d0f967e33d2686c0ff1a170bd419f4d09846e1e9a59fcb3f1285341e26986c69a0b1ddc3624d038eca1b12680c4a10d3533fe2d7883499fb03fc67dc409067d33e611586c699ef19ec38f84a50d3533d638e87fe99e708ac1a04cf185ea1f52677c67b19db1c5434d4837932220da431c86300f9210e45885171086243a675c0ff068133a6176833e99cf1bdc378853d0a2d339638e8b4a99c71ddc6544ce1819e0c4a66fc3b7089933761b082ef076e0c4266dc85500bd2d063238820930f2d044c34cd989461a6a66bc2f310692d9e20383aa906b20d45b34cd58e3a1ff2669c3cb100133460688312999f1a6c666cb411285332e124824d0c3a186c09e81450a2a14345b0481d881a2072483c98f120d0ffe244854d09890ff61ff806707f933264008cc7932621344cf8b4e98c3167463043f387ea0fca661ccc3198b1d544034cc3980a201a660c1cb0cdd32fe5ce852e997b201c3aa875719791d4e40387530ea232f60368cbb87ea202a65cc1cd026132de3ee85de996b039c2f148a38482228c4248cb393161faa658c7cd195f0ad43e14ca78bf6273a482c973120922f665388bc995b12ec2f14cab93be1c744ed4ca988262062653c845194726143f54c7b86ea1fca60ac3750fe10cd64f38c151946329419a8c7b137e0d2c4dd4c7b8fca27bc4e98c7b136e324c4e785f90bd6272c3698c9913c624fc3b6884d133e2082652c3470fe5328e1a387f6994317b43644c9f8ffa32765f3899299371db45f94c998da2320260acc1513cd309e3c38ba8982b30544df8027004a26ec1768315117a211444f8c26992f268449f4c958826206a613c02700463252491c989124530564e98c7b182a26da48fc9a1123d30561ba87f30fee324c4e785f91396309c60a4c9584560902649c0e917853246168824498f32f1449f4c158da231e460a4c8f8d9a320263ccc7913b52396433896511c923764c888dc991b1a04645c4d30d85322634587e2989b157c6264937931e24da643c2ff07b60c9a49dc93b10d701f4421886a990b0f041c84c838fbe1c2a640cc6513b531fe176831498fb191c40d4c7b81fe274a63ccc5518c931de0ad83b298eb1d340364c7387e2202a452c84b114931c63c08816914326244504c6f97ce24fa636cc5f100131ae45d831498d3231c426889d0481319e38987fe98cb00a40138bdc98c712ec35a4c618e9a1f32620c7511881317e59f88be98bb1db462dc6790d85316633c86c698af19e43b686c498ab250444f4c5385760232628c6cd0fdd313e62388ea989b158440b4c4b91b60f5a60ac02700463052624c3730fe52fc65f887ea988f265c45e4c458c8e310e61688169283265c4a04c418ea601b261fc7eb0eda2faa61ecbd1103130ee3b68818987330b440d4c378da61fba365c7770d9530d625b85d89867231c4d088e89863211c4c3487f931e21fa617c819185b267c4268c2b93061faa614c987131223b2613c22b1375309642389870fd5308e0d7843c9843206c2b68818910326444404c1f8e4e2efa60ecbe91035306e3b98816983321344cf881a982f0f9c1d64c15848226ea609c99f109a25ac3d34c118f1a165c3e44c0f93162e343624c0d87762002605c849114530263ea88bb134225d2603c4b10bb130163ab806c98072614600c99713292ffe5f388ba97fb22f4422889f04812fee5ac88ba97f310b45a84bf7908a252a5fac5b70c5d2fce426899f1031231642588c487e70fcc0364bf1930a265c45e83149237265c48d4bef8cf20c5434f8bed96fa23025f5c81917d3260c5f3c9a1133d2f9639389da97c72f144c14be18f562f7e4c3898912dd2f7633c869e97b70e3c469c84d11a52f661778bd7804e009418a4bd58d9e12ec2844bd38e8220225e8c98913492f3e1b987f0920321944c08900979b1a043ea4b95972a22f25e5c4d70d021de436148ad910a25944564bc985de0f041884bc785da0d2c11583150d8e22ec5e2c9a112912f0e3ec85dc9783128c34f4bbf8cf21a725dec7e50fe52eee2d387d497730a6c1274bb78d721adc2aa874f00d92ed635c86b70aaa12fa5d5c57f17552ece1328710976319ec38a86f0975f19ec38e86ee975b264c4aac9a112a92eae15f808c97531f944144ba78cf61bda5d2c54f051201b25d1c25f07652e862a78632973f268444e4b9d8a9e201a5cdc7e1073e18ba5ccc78d10512e5e4a08b95932e26125c9c10502062d1a5c8c33d0d8a2e3e4668b8d92e6253a5c5c311171307dc35d4b87818a0c525c2c3ad035e18ba5c1c15b0c5d2e0621583ac96ff1a6c5bec84912892dee07f833e96f308ac19e4b77875a1f6c4154b75908a22f41894b73842e1aea5afc00b040e2d7a5b8c3eb16a92dbe3858711052a153c0364b6d857607d25b5c22103ee07d2431c86310af017c41cc83910ad2da63b386c496cf20cc0054b658d2214b43874b6381a62d860058b5f80be20cc4c7885496bb0cf45adc98316b326844634b5790c2263c4894b558e921d1c0364b538a56198c3164b5185fe0f6c1d64b4f883a20625a6c72716970f2c3ff4b4989b6149c24b4b47845e08c45a2c00b00fa20dc4c888629687218c03e4b418ffa2cfe4238998967b1f543f589751342260a59dc48d09121c2259cc0e90bbd2cde1ac835515012cd61a7835515312cce0ae800d00d9) (ReplayFast.packedGroup 6 0x2f8a72ac68b1ca939ce3b38c8c8d971a043654c1785fe305a083c037020d0b5e04982d685ab024c16a42d981260b620dcc0910371035e01280d685a7024c169420d804e0832104c0270411082e013820a89b300ec26c44a9805212a2253c029094d163604a858c8093008c02440d5804a035210ec285043916861b98c8689c3010c27044dd8086137226fc04309bd130e01884c2809b00f402642e5813a1682076c02d01d903c601680f081df00b407740f3805a03ca04dc09b05c90b8e04d82e285cf026c17342e981360ba20e7c099039d012e01e804a977309bc5dc4bab80862eaa085c03f0215042601f8108846b010411a410d807e043225fc031097d087e017821e8467010411944c580621312260c0310981131e01884c6843300bc10c421b805e086a10bc02f042d38a60168e289ba715346e943ff80620ffa419c6790d061a14005820b1066263c44a4e718fa20bdc104869c9cdf1a2c3a186b69cdb01ac2024e6b8a5618b2734c3e11015399e0e68674979b267c40c4977932e25dc5e64e658f8a15dc3e64e6389ca1e92730c34d16f5256e4b9895a9cbf0c4445fc989117d39763258aec92af265c4ab4e5b82ee11b272cc7e51055395e12a82c09cab1d0c384854d0d69394e0d483ac9ca316b45754e4f8b3a19c2726c73d0e7e01b2725c25d07552186430807c9c930a241344e478a9a1aea722c3d31001390e15682ab0679390606783d3062538f671e8ad89c7f05cc189485d80be24e442e4e3d8bfe2baa71dc7e1075938e638b87fe9c6f1f142a987ca9c0f381c3d24e358eda2bca719c1cb08dd38c633c8aee906f20dc005483985a6017c41c88b49907320c1d548fb930223ea717c29f053a0cf2716c3b5075523e64c888f89c571c545784e29816a05e4079421d83ce08720f7c1ef03da0eaa713c7df0d161a3c13483aa9c4b03fc5354e23993a1ffa4cac997132a1ffa710c7651061387e11786850d8923963b7877100fa23942134e1d8eee205a5abcb5700f9386e13283aa9c330bfc1d54e17895e1ad2707c4c91c1d38560e281590361384e575860314d538461238bb09c1f16142804d718e4e38224a4cd71129138362d68aec9c17167c3e54e098f4e381e3ff8c0112d9381625c86b498eb0ecc1d5817b16dd1d6e3a78c748eb31d64035875a91fb263c47e494d931225343624e0385ea10741c84e0180d2019c3ae4dff8b6e202c5fa843b8c5a0a540bd8b9d00d910e621d8087087137f62128dfb8caa206a6fccd73169d253e3e8894f103137de3648c3d987a25326fac2b904d12e565ca83109be701a403583fa9be31c5c3d24be38fd62f8c3634def86560c9c0c080ee9bdb2aec1dd8ace976b2ed46f5c0310d7137a61a88de785ea3796204833c9bc725dc3ea4cf18d022e424bac9a112ea33c26f0c22b1b8a1b0a629c04118a5377e3c784331055377636686bc977711543f94b7f89462dfc5dd4dd5840a375464b4ddb8fca2c0a6ecc62f0c6212542984dd798aa09025fbc4d30faa2fdc3614861931e21825bfcb7f12f537565f683109ba712242984dd18d8631e434d4dcf805a06046204dcd805a00c42f04dcb830217726e4c2ef0621371e115834b0d9237165c7833c9b8707dc5df4dc18fca1fba6dfc2d10f59362633c8d88923b262448e49439312250a4a7c94f134d36f61028bc69b771c1c31a484d8e4e213462e49039312240a6dcc6810eee351a6dbc99911960cfa468c8f111a136d64d288189b671c1c1d94db1817e05726d7c6790e4e33626d6c7650e1536064a587271b0136ae33c876d17a31f5440b8bd112f136a66b18c0c9b4f0bfc6444da5934e1eac4b8c97312e1368e04e80990ce5368618187e29b3f1b3c6314d9d881a20626cdc4d318b5366638a8d189b2f1b3c3e64d958fa20cf26c9c33f17260cf2432c86500f9253e4b9894f0d85364638b87fc9b1f006c0ad8944975b2eb43784d8d818a177a6c5c7e10a5a2d941d486349b131c9c34d4d87878220026c2c3610fd5360e1aa87ea908b21144ca8cd2909b252442689930ff933ce07f8cf29b0321144ca87fc973f1f541208b9f12e9261e3f58727130d35fe6b188009afb34f43644d7b8cf233e26bccbc5132535de4008205133a23141884d758eda205c6b9c7a5133f267c6b8c9a112d535be17f83ac9adb03a40994d6b993a20026b4c7fd1acf327440b4d65930e1faa6b1cc25133135863b386810d852ece3498bb29abf0bb41884d5d8e2620226adc4071055354e0628d529ab3101c3b2882a9aaf038c1964d5586f603a41bf4d538932177a64bc205177d231e64b88c69aa31c0c1d94847929a211c6a7c9a5102d35363cd87089a971c4c34d490189b2240403e4d4981a20c526a3c22b0d89351611587d50d8a2fde5fb89769a87104c64a8d41867a34fe4d288cb9312232a69ec9a51a7726244a64d39840a0c445f68bc09a6f0edc1c84d3599e20cf44bb8997119134ce42689750fa934c61da88009a5f081418c4d2d840a2f72695c22b1a530b441214d2785a21e9a692c3b50621348e5fd833e9a431da440b4d1f8b7e057268bc67b0e2a345a68ec7651051215602f8517120e215268dcb970d39345e3b48d17102d346633d869c928b14c431a48499092251434e46958d2a1f8a477c9ab089a212e42588ee9a2f267c4268d15927e1a72689c4d31a23)) (q (ReplayFast.packedGroup 6 0x1db456848ad829222b41284f7f93ba1d043a589e10ed227927becacf0ed22b427bdc67b15fd3de636887ee9eef16a47bac687110d3dce3498f7184b61c2a7b7c0ff14c13db617783bf1ed7034c1894041802e004c0204f69808e090a7b3c6f10a7a1bda7b2c881115209441ca80a302913d8e34587450d753cde1028679192e1e0c79b4f61840a3d7e45e8dc89ebb08143504f5587ea0fcc5ce85550c663d542f04f5b86263d6606285dc8877202c403843b0c5d3d5e2bc8dd29e933d241c84dff9016201c14a85b71b9a37fc7a9818100da2e743198f55816a3a627a9c5b70bb93d461158d429e9f1a0c7a6c68516893d2e3b48b4e9e9323644d54f4786ca0ef617783bc9e8b0c542e5c7cf0b961a7a7a1c76d169d3d065fd89f69e7f16a42d588349e7b16d441d4f3b881a3ce61b58c389e6f1a7c5a1854710ad3cd639b805f12c53cce59a87ea9e6308146a9c941188e1a7c6a983149e5f1a1c796c5b311ed3cae114822516893ca63bb8c429e4f1ae435a8293042d3c963a587c29e472a447838b269e430b4422543bd877a3c7e10083109e3b16d42d9814316893c6e16887aa9e33146478bc90719b53c5646b892f19960e3a789c84b13553c46746841d069608ac7864f0f8e82201a786cd3f1d893c2e36686b69e1310745bc4f0785a20d742254f0586ee1fda781c87711053c0620e833e97a31a043bb8bd09dff268c40b4efd89762ba277dc5b9096a125a77cc68116293bde3bb8b149deb108420f88629de70d943f54ef193d2296476d8b209ddf035c41e88789ddb05145b04eeb90ee2162774c9f114be2c9476d8ad69dcf102456b4a4b9496005c009801512553b9616889a09dc70bbc47b4ee186ee1fca76fc7e510593b3676681469dbb159c5a14edb900e202c1fa8b5490fb21f44324ed99d1a3b5e47b89a29dab19e46a24ed39076242a768c9851d9f19e447b4ecd91022d0a765c9a518623b263f58ec786b20d3c53e49f7876e27da762c2f506793b0e12b870c9d8315d42be85069d7f10241dd844a9d7b099463a4ebb95762b3c20483909d7303ac1f783289d6f0d6c1ac8a609d6b06a40af4eb386de011c1224eb18eb601b4757c4bd0d753ab615c82bd03e93aae1328e4d0e153aa672687089d4f022c2bc87111362099a752c57d0af2125a751c1ad02153a862be84e09a0b1a046824e939d1a3a4a74bce971d3f2c9438e8b1c9d3b2c945958e9b8ece1bba74cc1a902b93a5e5928e8f16393a5633c871d0d353a4e64a8aae9d2325cc49c8e8f8cf61a6a73dce7b163e1c7458b4deb805e37aa746c41d103535ee58e8d7b15293a2e043879a9d1300bc016832a9d0f1a4c18087e29d0b16e434887e29d0712dc2804e81895a140273fc1ad0219025e194832f06020862026c097009939f61a8835314c139ee38b8727162939e65488abf155228bc58c4e7781fe29ba73ac3030b761f8a738c09b051e378e141870a986712242588a12940700641818a02945f0f043938a071457317c3ff4a2780d20572511c02f005a0cba50fc6790456286e47b86c7142f17cc1a04a138e1226c43b14a0f8e16282e35d89ad83ce26b2503c2051791280e07189ff86560ca4148821893f716dc2968525098217624fbc2ef06ba081418849f388120d4422549ed8a5a125a4ecc6d10fe926c638482890e2126b6142821693430bd4204835104560cf44cbcc33089526461018bbe931f0bb4738401f93ca007a4c4c9d5131126064e8898092ff27244bf497d93da25f24bdc9e912f525e64f8897892e727844b94965939a25924afc9c112bd24f64dc893c9273277449c4931937a24c2496c9c5125924ae4ec892a811b26d404649279366249a01ec02b007900ce4d7803291cf0084473421d805e0872026c02b0099012e015804a8093023c01a8048811b26c40464017802e023200ac0150119004e009808c803f288c00f49899426007a4c0ca0f003d25fe503801e92fb28ac00f497b944e007a4bcca2f003d25ce50f801e92cb282c00f495f93fe007a49ec9f7003d24e650d801e926327ec00f492d9406007a495ca17003d249e4f9801e8107020c00f40818102007a021c043003d0106020801e807b00f400f40338066007a473c9ad003d0216042801e807f00fc00f405f91ce017a005c8e7001522e647388b89163239c458407d927201f241fc939107d243649c890c90b7259442d484192ca210241ec965107920ee4c0883a9133260444c487d930221f243bc98110ed214e4c08852922326444af490993222422454c9911151225e4c8889690eb264443a48a7931e229a443c989110d21b64c4886c91ef265c6f1486f932e21ba058c997016123d64cb892c91ab265c46a41e39342078a478c9a11255066e478819a90cf23c443348d991e22362434c93d10d1217e49e885e91e724f44984893927a249a2b7c9730add12164b984848fab25fc3ea488992fa1f52443c9790fa921c64bd87d48adf24442b7448591ee1212437c8f3090921b647a848483c7224c0f1419b9112066a434c887033502c643680b090cf21c4058485f90de02c203ec86900f9216e433807c80bf217c02f485990b2017a420c85b00bd002e420800a907f20fc005483d907a002a41dc83b001523963b688e49ba319e46e84b93806e2e4a5a3c039168d363e2df8d8e9067009c4194be38cf2) (ReplayFast.packedGroup 6 0x368a83bc4a319dd368e3238da30bfe41da7c7cf8f040a293283bc64b07022b747aa85fb15b141862ff89cca0b717fc56e505182fa19d268bd05520a22c641028d1720aa3bc2828ca5913d232f27fdc5c31db6027601680310bc6274204cc099013a19d2791cb0115c617fc593480d901a410c7918c2996522b547fd840d1852411a791d0431e464142406c2ef0702416c8309077165a2c0c52c89e90c8e192c5878f551f122bd42d2820514b227a4660866f0cd607342cc8a7707e60d8c068880d062a2d5445d8b210cf634ca83bc3650fd6260c5f38f42a0eb1da440c507390c241c64278048a0df3e1c7b05061964e2ca48308b00a0db0914120829d05ad419e66089e514aa330a830c9e514aa0e043258b0d1eaa417e2fd8af2a0b7416c82f901f1ff5417e82a8feb13462c0c82a838105de417c57a85a514b227a447b906720c22f44590506b8b1a017c48c50698c46186c0a2813d0c6e2d82833c679163141962c286749f4f0bbc1df8fa6a0c712943948f5ca0ab0d9482a506197a60fd4661505f94b227a47788f55161e41762d68bd0949f2c544ee8a4f1db5416e5938365083a30e282cc3651945415e3018b00a093279452a85a50b5a2bcc7aa8b0c80ff414482b807f144a295c569840d209101fe3f5898513062f9c61d840d00fe2b2282bd04305de2c9c51089e314a62b4420683b70fd626144c18c4711aa2f9c1de8cdd06260e441c78c21103207e40c980a302ca0a9c03e885b168620dc457888504a23cbc0a45051a08641448298ad320ab1fac80fd01f1305414e20690471e26206a828cb271e762b42827cb2d209b2c142ff8ae6a09716dc316866d0a561494172504386ca0d745694f23a086412c3b68819134a26ac618884b0fd63c8a825c40d15a60d9456487eb130a01fe623840d0c8e0bbc1c0864b0bf601fc56550499e460edc812c8ed11d623a445f88d517ce0ef46e48391204a0e3a823c3b71e4141164fb8b0880ff01fc563504385de2c9c5108a5315a20d9420683b720861fac4c28983131a311c46a8be710960c4c1c8838f18422064226816b03260a9c7f95043964e0d9456883b71ec22c5c17787eb130a311c189901b018a32b457950418b6e3eda791cad3076e3c8a81fc775058e369281ec3c5100140ee1e190398e5e1ffa684cc570e4e34245df503784fe1ffa81ac7250ffd36966d28818a06708ac76250318d0a08943625003a0061c2a817c5d9205b1224815c54d09813dc63eb8f70a0533fc42f0502784a20e3a65bc6d1097632dc35c500f8d0e20ea083c0a1020d3fce7f981b89fa32214457868b16ca1c3c292901d03ee0c5c06685c90292221c03b8fbb83c23eea7d6c8bf062539061028fad1f29143e42e88af07820bbc7e844cb883e10841e082ef06c6403c7208bc906263f6c7e4885903f2031c2c4883b0996143a812cc21103207e40c982a71fcb2d0c3b48fe4a047153431950219802232280fcbe71fd51bb6177899311a60e3c1538391133222fc80a807d10b62d0c45788850dda16ac7c9814903f23e9a80ec6b70d761b4425f4c5f98be361a80dc36319a1404662f83129fa32f247e89010a03308f43d55017859a1cbc3d35015804a009c18b501381261eaa808c39503f20942807c36319c20ef442b500d881a3c1e1db8f06a017103440d50099d3218ca7facff50c59401e39c86b4a00b26b43875003935a1ada800c8a704a13ffe2d68b028a1f215c66d8b43106a1dcc287856e9ffb2c8433d8b189ff73bcc596458b8b161c643d24ff98d261f8a7fbc5190c453fd60d486329fe7216c4484ff182f202d40764fef82f217827f6c8d511d52d6e11587eb16b63b1203fc5b71b9a17642ee8bf50c5a03140bc80b502ba12242a68313011201fc1da853116aa203a7f4c2ef1fd13fae3b688169fd30efc71f4fe78a92215a7f2c8a904a13f8e0fc831499c30bbc1df8ce09fc30e547efc2470e153f761e187ff04ea0e3a7edc421083e2d0a7ecc73313213c0617a8f009faf0e3c1c982fd02912d761158b5d0fd528ee51d8013002e00544af4fcd91aa3f327eac18f015205227e9c29f04853f460c88fae9f9f0bbc7ad4fcd8146029c1ca88f7054a3eea7e5c2ef0782361c3ff854917b63f240b4817307220c4c45f88d69f93191442089329f8f05cc7e2c8bd06253f0e00a89309f8300544bd4d23866a348c5eb4bdb85de2f6a775ceeb01ad3efe34586ba9f7b1ddc5904fbb8dd209427dccf5315e93ede25d85d89f6b37241de8fb383f22d827d8c4b50bb13ebe17783bd06262104051888502911bb61778999132622fc44388d307220e3c0f086ed04a2016410081491f5b033418b4fa585de0f047d58c21134a268c45f8c0111aa3db41de8d87072219047d2887f19b53eae17783c110b621844428fab1b0e1ffc320864319b62f6e1de827517b622ea7d5c2ef1332264c45f88d31f4a0e427d4c6ed04a13e9e06983169f4b0bbc7b683131f4703340a44fa1971a21c27cfc6791a713e7612883949eab201c40585b71eaa10ea7cdc67b15493e663b68aa69f2f24245a14f958cfe19f441b4f938b5216ac41b4f0d84563c3440c4f918b4a2c1a68acd331a293e3e047809304893e361c881350c5d3e2e15082ab047d3e264f48a59197a2c6243ec33f1c8621f40834f87876a202a7c2cf7704a13e0e25186a09f03))) (q (q (ReplayFast.packedGroup 6 0x2f6e7e5864b14223eaa376c64f184232747e5450f9e22107452989e31442143c1a583c105de1bb44cc8993117e234c5f38bc906260ef41c78391103230840fc80cd03260a9c432807d107622bc7c246ed87820bbc6c387ff0c82190c5ed885d10ae25843768735140e22ec4698be7071e0e4440c8c21032620361538b428ddb0bbc37688bf1eee0c4c0668fb48ddb235c4d290928a1f0d2c5798a5313c628841e082ef0a1e26644c988bf11a62f9c5e48313077a0e3c1c88819184207e406280a303260a9c432807d10763d4c4578b0d04a218647ba450f94a6278c8418fca899701fc265880d0a1e37c47a49095101a143c52b8a250c8e0f041778b0f160619543298faf1326234c5f38391103204d43768bf515e93ebe587904306c629dc0e68a57144a279c1e08d870ffe40ec39687270e2e19b458c8b210b0a40543218857207d3d266f8880d0a1e295c51289e707820bbc7a4864f0ca23eac4cc8993117e234c5f38bc9077a0e3c83c881903f23f927d5c6510c9e0f041778d872076184431e863f0722215c46c8b43135641e27a4c80d0a1e295c51289e707820bbc5878f491332264c45f8e7906262bd40628f529e9320342878a57144a279c1e08d870ffe3f2c39686431cf222ec7a48f658caa2c0a7a4c3c105de3e947d78f4920f139e61e082ef11a62f9c1c890791842064c7d54df1901a143c73c8f65133222fc581864b101a143c1b18a771eca266c4b8840d15a6073440a8a57144a279c3238b0f1606194c6f890810f4a1cb43978ef520323e9a840c5850cd937c633685851be22c64825c7270f4937c680a8df116413d9652b8a2513ce0f046c387ff20761c9c38b8b21212e412c58c4e79901a143c52b8a2513ce0f041c08e791eca23144ce8d870ffe40ec38b9081212f2c3c3278a46a1032c84825c40d15a6295c51289e70c8e40547ce9080a02b2bd47dc8bf520823fc40e6904a9ecb143c1e08bc903f240544c98f65212b192c5814f6591a60bbc18980c5077a107c2108a57144a279c5878f5315ea3db40668b030ca616947ed8d331eca1a1c41b5015877a295c51289e70782361c3ff8fe90e5a3bd47cec6531605143e1e082ef06ca1fac4c2898b1306300462388d512e22f9c6c387ff20760c4483c872d0e2e07e461d8fe905de0f0480a88152026336c28788a70c223e72849c38f0dca2062406c80d164d424617783c10b9e0c4a406c365117a2034847caf3210b17ec580480d86ca0bbc1e08313018a3d4c84244cb80fe20341a584caa103190c3208ef4948f18f431f8ef489970f041778a470626132c840881b134a268c6188c010fd6361c2e78af4a10342047f589a5134630c460087eb1b0e18e457a508d932623c430d5081883e0ef41778bd707823fac4d289a31862300446a87eb1b0e1ffc52b8af50c86190438b850e9fc317ec5064fcd91b22672523c3c105de0e0445d88c511a62f9c4ce898d1036205c6908d870ffe40ec3f587650ee62c84389872d13ce289452b8e790d163bd40b48fe089970f041778bd7062603147a984cb103626944d18c31180223543f58d870722289452b8b0f1fd218f40a286151f6a1a0c44344cb85de0f0418980c5179207e41de8bd70b860e047f589a51346269c6188c010fd6361c3ff8a2514ae39e45878fe90c7a178c66d88410976229c43c8ae51f9a132c06b4a37828a04f406b480d964e2c0482f880d06ca22f2406c36507823d8458b82ef062603142ff8cad15c501fe03f8a4715262a3c4068647070228dc840508b8c962a1a51bc647137a28dc1778edb151a1da420e8819134a232c846833f069a422a846ca870c8e03fc845ca61211307343374cd186be3342406c80d15020d24543880d15020edc20682ef1036268c46a8391071e26ac42589a5117e27e41898dc9089a031405182710366421c54285a51066221a843c5e30bba19d433787d90aea15443f784f905c920361778381150e26f451b8edb151a20345e88a558b4a2a12523c2ef1e2229548438a2914b62ca456a840d076e0d7452350878c8e0e048405085961a420e3258b00a10319bc403880b02fe419e14a83fa94ab29548338b28a07f2d0c7ed903e94ab419c52a507d91822df46cc493b9276195a833c34b1e8626944659049883a40ca52ac9e514aa3b6c58f82ef070210748338b170cf62c043bb90491dae2062833c64720cd417633786750aea0b92829c35d20a537ae3038ac69b3308146cc4c2981321b443f787d71bd632f203fc07f15222a3c6148a81166a103461f4f238bfe2a0a614c07f15262a446148f23150d4096489858c9e4726f451b8a930702192c5448f5514b130a66148a869a2f33bc6378d2098530bbc1c0880d14b317ec542480d937a28dc7aa8edb15124174546407f901a410c614904305de01fa523d025208d20364068f23209e0bbc1c08d17148e29645814f89870a20626d1cb7d10e1296652c89e90c8e192c5878f891eaa2bd42d2866b0b0a3b6c59087690cf61c544388a4f92e21e92523c3650fd6260c5f38da3148e293c3b4881920fa2bf283fcadf0c0a2bba83ec3650fd626144ab8f61070a2ec2527ca47149d41be1028240949f0d948378a4e948f291c83e8adaa0270254809507d8c0a2baa523c5c3013a291c65e507b95c218145785079883e41863ba8818980b1d546024da3a0c2) (ReplayFast.packedGroup 6 0x11438986b703ee2cc4176830b0fb60d1c1bb8a95135a2b5c11583cb062222ec5ac833d080e102456183b307560a448704045a1de2c7459882ed160e1fb43ed87d7068e297c52e8a2d13e227bc8018b2b1eb6227c46488eb129625b48788377152a2b5c11583cb05a20d0419e9099134208fc3d3824308a603d40818105080e103c56181f703f21d943b78045036631d435b8e6f1d7a2d0c0958289106e01b423a80d912f143c68778b1d21a62c1c86fca7b21f2437a7add0ef163a2cc486982ed160e1f641a390f114f63d6c56b90fb21bf2ba425d90de9eb73d6c86f50f198022cc41bb8b4b15ad400e8778b1d16620bb41858b070fda1f643eb834721e22ba426990fb15ae2a54115900312963d6c2fc8af8a0071b2436387650d022c9439c90029eb70f2c6238f5aa1f72c1c1bb90f98c0229ea87bc5fd14f543c686990ef163a12ec57c84af0fda43c287ac88721e726643ff50f1960e17f453d859f0cea19ac0938ea10a0d43be8698499160e0d1c86b50ed8b3e141a875c48709c143a62cf8674a1c716b444350d991ee232286bc6790d2e0bb452e8a2d152a08ac1028bdd127e251c5e28b59114a35ec36283410482134c26b8e43020a03fc83950d385da0c2c3f687db0fae0d1c86b8b3121a60ddc54a8ad7045643641e58311118222ec6058b8d16b20cf420384091586438c58e86791baa1c4c393823f0d8a2cac16190e78eca1f12871c6b91e4e08444d683ab076643860bd8404a1af2c1c3f687d7068e2a5486c90e11586435c871880aa1cb252c36250e38e2608ac1768a5f13e20ed41888dd511762c745ac8c05067a0fd477350d7952a436411582ed10121ad41da83111182302c5c6824121ae35ea870c807152a0bb41a38a5f13e21c4c40583b507d637546028b1c9b47368c64b50d983ee081486c50df8bfa2be286ec33f16eb2dd446450d98d722c72869c7d914f6434c58380ff05da0d1c86c88bb16b20d041158a94a1b71f6c1d683b3050e101286cc2ed0fda1f5c1a3831503ee1ae458e82051529435e26484d3008a141457450d5875a0a1c1d950d3818a03442ef8af8a1a30bb433c8c971baa08ac49f83cb178a2d643628341067a065447250cf87763b92866c7a517be1faa865c19d0cd9432615181d9049d431e6b783b1056e39226dbc41305da36dc5a550c58cf61da434d90c39a4e43064a0896ca17f19ec6d18d98a17b0f3c0db8452a1770cfc84e841110c142e63ff87fd079e0f342a0906aa16f250c45f90b58d3a42ce3e8831093f716dc7a98ff113f618ca858c81d133e349a843c80710160a54843806d0aa619ac33a8463215f068c0e7508782fe060484350ab8a72129a78ccda30d351b9e47a88f70c3a188424186e70c9e14f478c50a78cfe0bc44434b5f83fe2d7a731c3d11a131ccc3ff484d8cfe0bc447b44ed8e4e19e43b68d091cc61b0c6e8884d129634ec0148545128230044b78bbf0ffe404c3d2817504fa017c626891909da1632731c76d1a12205c33c87271cc615a4853896f12da250c600869b0ffa11dc85588ff0bd21362855c54511f2173425350a9807642a2853c76d1a12205c2b48e630076206485381990cf21c9c80987a510c2244c855869b16fa266c3fe90ad8a821632855c5690a7e1632684c76d0cf21c9c4d289a3134e250c69d8c0112e22efc34d8c6518ae34243fe87ff20261e9c13e81d30a8a0a740ba885710ba22d444d82d316960822731c76d0cf21c9c8558817134a269c4a189711cc61a6a855c4d3148a1db439390ab09d21e92855c03b0eda19e4393896f12da25ac4a18c0117ce2efc34d8c650ffa1ffc40c827d094205d485390a990ae4282853c76d0e4e0aa414f8c57214b25243d350a386e2321a850c569213f06645a1509d867e0aa41a0509b818e0bcc1895099964a2da63408b68a12f1abc3588556a12b191c3355093802a005c01f5091839a04ca841c64f18e13d861b28f60a10300b401885e2a07f165c33550158c16405280ccae5202b18045814fe58c062b6a7e8c67913b93f2e6ea8faf8e26201a7d5cbdd1f4b12642ec4f858c9e205a7bac64b15f931ae6998c6a9e93167433a4f118e96201a73cc5a70c393906588864b16092f6e3b28c4297ab0b843e441e18b3e2f5203fc07f00ea2a3c20e81e117b62a4461d85c3137628d41e082ef134a268c45f8c0111aa361c3ff903b071e0e4431c86410c861c4c3938717048e2a24420885d15163f445464bdb8a1e07864fc89bb146a2f6c0f04df183aa09c412841e1937628d41e082ef103626944d188bf180223546c387ff20760e3c1c881690e5a1c9c7e4884110ba185443c889b110e07841058bc9062e047451b4a4f949e266a287c5fb150d132e0eb820a80eb01fc2658f110a1e107403a4bf397e6264a03ac34b00e9348e7208b429937326c4c94bdb97b6268c61d4bdb87820bbc60088d51b0e1ffc81d8fab07221cb4376c1691f9101d65ed86ed1a460f0417780751be21bb46918e7911763d2273ccd870c8640ec320885d115e0f043ff87170c720bbc4698be71cf20e3c83c800504a13d2637690911b0d01d603c807500f6193c7d246ed9a462f6c3764d238fd20bbc6914bdb8eda2f3480946ed87820bbc3768bdb1be326644c988bf1196234c5f38bc9077a0e3c1c89079103207e40c9876904a222bc03e8037067d)) (q (ReplayFast.packedGroup 6 0x11ee4ee80310022003c006802f0cee1f3c35d874b0e82007c8a289e087af0e04008800f001a11ec4be83e10dce236c102834f05da11043f589851282311c18a831102e20f5c1408c968dcf08141a782ed135e00843f58985188e0c54373912b0cfe19f441a80cd01391b9e006800f002235744be447b840a0d3c1768381088226cc01087eb130a262c4c1898d128230046238c0b17ce2d64731831506220f4c8a3885719b6216445a887f11f6065c37380d1018e051c89b87cf22561a7c393847b094e3acc71782d6832f109419f81971035451e3988f5d227f15143fe46e7869e081417687eb130a311c18883d3062a0e0443f913f0dce448605181468dcf0d3c3f589851802398c01082ed188e0c441e989b30ffa1cc442c8877062a44844d98031005a00440078021001a260406b80a70dce2ccc495513f869e081417687eb130a311c8b48314a26f0bb44d7802111ee213433e883501ee031c433503987a240e2897c4251fa303ec19f4b338b6e17824e2c3d711bf210446f4115822a0044007800d12f6449404e4115801a003c008811512fa26d44f889c5083a0bd4599800f001a00448aa895f226e30ac49e8fd111ee2324897833e9fa3003c00680110d0225cc7878fd098570ddc89f4115938a26d408a89c11856451c4f44c2b936a27c48a88c2aa2d719043fe4c2b9856107417a8011001e00345ac910f067904564f8841d05ea26cc4d78021078244dc08a8313117622fc5f38b5911a6266440c8e8d18420cfc72183911fba361c3ff819710c215240b48cda822b0f0420e82f5136626bc8b48d87199226644c988cb17ce234c19f8e8d18420e440508115031e17ac43e51698022003c00685cf210226028b1c8c9188e281a89fc02d0056424289bc02d00560d1c1a69136936b458c89f89b488ab0cac22a832ca2cf11e428b49b5801a003c00889b51cb225ec41591338fb244ca8b2c8d1068144fe2178431227d458e4da800f001a00448ae88290fca25ec899d13313a9458622e866ea2bf0ddc5de515d8fb220a28adcb590681456642088df07a926d6008800f001a26d44c451538cca18b24dac9b50022003c006915312f610c4330882d0fb244ce018802d0022003c00685fb2265454e21887e5229f19844165147863600b4017914e9a6334c419649b5936a1e3c15c87931666451a659cb8d196545266998982a28f0044006800f13c245248a3801e981f08ac1ac8c0f0fd52e4611591531721455e21683e10755455618d802d005e0fc4196515186360d1c1a79150a2a70c6c1a3834b22a33a244e0514f86e60caa8a6c7a509d21b0a8a4c011001e003417a914d085a24b24dac08d0f222784008800f001a1e3400f806304d226d45999149229b0c6c008800f001a0bd4176892d1382452e1ed83aa9667168c018802d0022003c00689d50b4a44ca4dac08d0f221e3403280630022003c4f0800d003e15ec2c089b500c210b44e28b3305ea45242d18011001e003431a892b0b5a26228a4d1451379451e49891458ece1a046a251438ee6194c40f4117822e11320b6c45102da112a8a0c98317ce325289fc65f011944f61648e430f4d44ee3ed842d2273196c4165101806200bc8805137a12226e289ac4231c862062899c5df130144c6131870aa25f03fc4c44117836603d4016802b022e04ac4dc512388260cf218dc011001e00343f0831b224544b60e68470a257081468dcd1b0fd544a60d781a9075d449e32f8b9886370044007800d063625ec892c5fb1311448e6e689808caf17ec32b51218bf6275288fcf3f112a082288dc67d0cfe20d288cc20517dd445e168822b214a1b1288ac9710f4d444e168823ea1f708ac11f50f18eda3822515c4ed003d0c6e008800f001a275487d89d106364452511ca2b06250c6e007800d0022288c4af90fb13a2445c18d897d0fb60bac016802b00ca43c41bb89c907961fbc884801f223206cc0958e7f021a19cc04481ab05ca20b47bc911313e14426366910913b94466878800f001a0044511895f063625f41bb89c9079624c487d911705d61f7c032802f05a2114c47688eb117e300418882052231288e18d802d0056446c4dc8a2306ea424288dd0fb2236274288ec2d113e5446e2fe89d4a2332774633901ca22f0d1c878511389da277218dc7db06361fca7e5c20505a242dc476844a86370d1c007800d0022202c18d895f05d60ed43f08dcd13aa444c4ee8fcb126144562fe893ca22727443ef8031005e1ae436885f9139944463a0901ca21f08ac498510d885a20b2885c727003d4426008800f001a1b4c4988f9f1399288e031806105fe0dd42008a22a20f1294882c49f16c1440e1688930a2031c4c39386bb13b943fe6998992a1fb15e431950fb8fc23732878c7db0fe543be39983cd100934661038d18a1c31d143a1806ca1bf08ac3418341020620ea86bc37521a703a4194509980d2019c3b050038da61422248c4910ae613827adc4d509ae2d1252fc3f707f201b2022cb07068e0bb48698499008a2a541158a5f15f2169486b8b1d1e1e2c9434088070e962cac7d0909894bf2a54115849905da297c4f889a1162616b486b8b1d1e1e12ec5928ae90d02134c47b8e6f92961b1a6ffc40921b20cfa4d0cdff1016036640383e907d615540364045a1a62c1c8778b1d21be1f5c8778b1d0fda) (ReplayFast.packedGroup 6 0x44261a782ed172b2e543f5509f8abe427a880cc0f126142061fc880a985f104c6174f1f84320cb276dc00d1db520161e588049d67129424f8b5e9d13073c3384dcd8cf234c46918db51b99348e5df89911a4537367958b43047e09ec42b4db584523e2c3624d318406348e0fd8b609a0707fc178831498bf17e44c449f18bfe26224f4cc5f179127963258d208f631ec433849dd878e081c18c419b8286102c0cd49d5876e0bbc6ea49d1879e18fc40049cd8ca2206a067c3d3019e0c624e4c65318e127063bb8818937b0b0c3e349b3893619f434f49af882e218a495c64b103511ee341868510750ce6316831b8b021c220c6c7910cc620c208bc18b031a206a04ec2d107963822046c44b0ffe018660088ea80630bcc47b402f838a19b2015c2a9005500b60ed81d3062100ae14e844a80430be42d588f6802302845b0400f8cbe20a2006c00d001e004401589c100620bd449689dd12fa0c6c016802f065a0ed4010801f00c202343ff4061813a272403089f1082611ec4ce884b08960b444de40218056270418d802d005e0cb41da809d139201844f88413001a003c008803105ea24b44ee897d05ee0be43e8847b136626bc0108117100226644c9899d1a762f9c4258c211032206c226844b0542191c0c681b322ee2d0c33988370b3e1b1c26689cc822f00ac4e0831b005a00bc19683b5065602744e4806113e2104c006800f002211ec08b89e906ea24c449e822b0672191c64a89d5134a03fc465834286730044006800f127a19ac2cf89cd0c02262208bc00d001e004401589c100620bd449689dd12fa42044e886410c8602744e4806113e2104c23d89b3135e00843f58985130626346008be710961ffc40c8c211036113422582a1031a09ec4314061801a003c008802b138200c417a892d13ba25f43e8847b013a018408b908113a218e4495865b1a460ed4698897b0fd6262c4c68b8d1096279420383391a0620ba698c7e518f620b43378435039d279632d89e49a4700ac4e0831b005a00bc19649e588f602744e4844d036619ba4eec31b005a00bc1f3832c822f00ac4e0831b005a00bc698847b0056270404e89c9063600b40178999133a232c618884b0fd627a44f2832d22ee0ed408b8342811b1c5c393910112e61a2c4ee40318022003c006803113ca25ec04e89c9082627c4899808c93cb02744e4841313e21f940464031806211ee01589c106360d1c74440318056270404e89c9063600b4008800f001a00bc69188c9119a232c468894112362e34476898d0fd627a4195832d06ea0ed4498893d089a112c16282d1059606d40db89e522ee00c44ee86790d8e11ec6da898088f726cc4d780210d8e1b142b58b4310ae12945ee869b03f615247c9811b0ba900c6018802f0d9a11ea6dac011001a003c6e689d50fb2134c3f786d312c930ae31c880097230f1c78f49b9878e0c4413b844a908b226410546e18ad21b0a2e0c84511d501964658db480c70afc21e402b801a0044007898905da00440078065001a00bc840916d12621b844f887e500c602340158b910cee19e434089dd222225ca015c2ed1d6626e48b68011001a1b844f880630fca1fbc84089d1013a27241a4831b006200b4015865b1cfe170409587e30cd23a8461588070a02442435186d8811b02744e4831b00c20044007800d080e1024416882b125a197c330865b01193dfe131843307652e463f288290eca2e42031d16d0dc227c43f2830b013a018c0308011001e00344be84051efe02744e4831b00c20044007800d080e1024496882d075a196c75a4f7f813a27241e5916d0022003c0068eb3137224c484089d10b4a0bb41a4802d00563dfc22681b3025639fc3374f7f87960044032802f11da23ac45f888718020c4433b8b4b040a1c4c80e89dc8dc345c4008800f001a24c484089d10b4a0bb404e89c90692104c7bf897d22ea20646108dfd0dc2348e8bb833c8dc326cc4d78b4312220f2c01088c91196300462388f711da2d2c40083110dc2348c8b787a304fe190439a51778022003c006910ea2eb0f2c20982ed069226944d59173917e232c4258311067a08dc8b74f7f813a27242098011001e003449882ed06922de4403871318560044007800d119223346238971062208144ee8f7f0e96349c00f51718022003c006893105da02744e48349081e0b14113833d119623b4615844aa2df0f2c225516da1022744008800f001a17ec4bd516985da0d242088105067d3ece1008fb29ed70f247b54cdf8692102466f5155825e04cc8a8c19f021944de40d8c211275023675a808d05720eca872ceb510593ace4ea8031005a178c2fe89d09abb0de43f94c2b8022003c00683b507962786405897c822b1c9c402409d8022003c006811513d20274615893d0bfa26224dac6d314551b9e11590e488f71ae43eb87ee87af1b4c3fb4115822a0c6c016802f07ae27041ed832c87af26d44f881150022003c006893107ae277423d86e712f9236e3be88608dcf0d3c3f5898316b22f9c4c58b8d130a300417689b3006200440078021001a00bc115833d1a0a108c4b9868b0d761c4c39c87fd0ffe007c1e983d10eda433440b86c90a8242a223dc2ed069e0044007800d12620f5c23d83e10fd626144c18be71aba255c1f089dd06362f4c40489e11efe1bc440c824716cd)))) (q (q (q (ReplayFast.packedGroup 6 0x4486310861b0326448296cc431085e28ea96bc0990f8616741f988108097026402552d5883a0bd41a252d385ca19aa968c1c50cdd4b3e3fe8c9d19294b362768aa6a5971f14964c28305c54b1e04c8669039639343e452c5815a051a961c2470de14b066ce8c9d23e14afe2518dd0a57b107495dc8f7134620826b3cd6719a94ae60ef8250a56f4ac455652b58caa206c0ca85f6a5670264296852502a6056c0368b6d01054ac63bb8aa4a55f196451d52ada3e24aae64e900aa5531ddc90e52a789464a962698dd0a5470bd454b52a1869233ea94fd0ff0ff94a7655e8ab914fe28f450090d0a5372ae41028a7ea5332af43938ab8a52f02ec0ae52958e4e2a8c6698acca5272a9c54e8daf1535424e04c801321254a4633c869aa06740cc553528f9f423582946c18108094a2e3c88828a5131e4c4155287857e1e625bacb7516f54a1660489f6a507026400a8017002625f2940c5050a0e1544262527f95fa2b245808a8707961c9c1ae8dd480830af404c8040a3d31c743938aff0f0e2c02862c715218934661a991e88e431c8468c4797813205e403647958f2a022c3cb50698b4e41a27e5c35d1f9534c60138d309d67009c7594f5b80763d6a03fc30b00fd3cae01c8f2a9b6f0d246db512b86ca44aa619c48d186546ee33d91ba93ab0d744ea4b9186ba2e42753c5811d4d34463408d10a13f025484f50a1807642828e6c693236d42ae23c90aa808b1f940224fbb84ea3eea77dc68d1df51aa635491cca267079c89945738a0a15cc284527d81320054009801712fd314e04c8c5280830054020527b83ee126435e527985ea0d0293bc41d1d8937be00c82131bdd49d61e58d5f8692357a939c3050fc549c60638314a4df26b41d54495892a14ba936c01901d92ff60238bfd1a9149ae00d815ca4d31b345e752678d9a3702932c3c11445498e068834d062549861dd911ca4bf0f043ff525d8826461292dc27d04f208fa8b2d16512a549666008b4aa4af0eec8f8806122393d761a582051eba2fb46e4525583ce086246fc3e7101d0f6646f83d8a4a70994385525181d20cb2685c4091a15434639390d0a49f10b4415524d8fca3122925c4ad0bb149261768340a48f0f343ff52458cfe074c34e524390c249063c18819055248a2684c3c31a1148fe4a0869aa47b178c2ee85b9098131a663483409cc30bb4730523b9dc231240765239898248de00d80eca46b169469952339ad62062918cc47063148be13d828108a548b620b881aa457214402452298cf21b12913c21f03e9489638e867b19ea1a741da922383ee0c9a910c36b0fd5487e3958cdaa43b104c33c822b187a1b125e6c769179a349a90dc22b1299486639d8806a42f1c4c5c4521582de1132909c3cb05da0c4a908c1731f91483e31f863d10ad30ce25a8c32a41b0f3c905c643100148264258452a40f45d464a52058e5e0b3c3d352038b7a1f8a900c35301a20f2c1768b7523d147fe3ba8423103147f60688318a3f71cbc3ff82790f4d2e0e2df8b82a3f3084c19651f7882a47d63c188189923011c1b48c90a3e71c9c8ec51f187761ffa8f7c0ef065947b62af856d0f4947ae3b48d9ca3d3104c5bd51e78a5a18b28f2c79b0e1530be1aa8c2ea3c709ec22551e18e261e8c40783b50895477e0ad83b0a3bb1c7434e51db8c723642667c727199d476631c87fca3af0ed418c51d5891a13128e9c15b0c65474624684c0a39f0d2c6ea51cd891a46028e5c2f51f41472647b91c791922dea8e2c5ad1dae24aa7f1c2f11fc5470e0998131016604328e0c0e90bb946fe34f87d10629124e28390eb0a11123e2708493091e1c228dec3e71c3146ee38a86ee942f1f4c50b502b967640aa8dccac31b722aea7f6c40905ea27cc7f6838ea36f099438751af86560c9c0c091aea36b0bfc19391b387c60f9403651b186021a3c19583270d6e1ae40c08555235f0a540364b6d8d261be41498b6d18e946b621982630f2620c48d5c7d70e1546a613183ab057e1c2a8d3c3b10c521c3a830c29f20c146963fe88010e5a0f1466d51a386ea012a5efc2d10fd62f7c3d351a18d1e1aea79ec5b31e79467e17f90d2a33b05dc0af4ecd8c46186c0c881691d99466e405880707d631028ccd08116a9465e4a188bf21661a7a8cac59f0cd534063988d00a32710c441651919032308408b82a11685463e56a8de51581463601480270d41462e02f89630e69462634c90b299df1fac5cb8ceea30f038c075815ea1fb16dc87e8bf4946728cc00a8017002624f28c2c2ed06920cf2248c50909221412819c767154926868198ab4801b00344d040d9801a036252fc00d14bd424e0069092980b003460250e1801a4382843c00d210d10ee006843a808300340204f55801a3d52758c00d1d613aae0068eaa9d7b003475e4083801a020a754c00d1d5102060068080807f003401f4085801a0212021c00d00851d6e006875a98eb003463a4e4d801a39326f7c00d1bdd31060068c40997b003465e4cc3801a330a1f9c00d07e51d4e0068752974b00345d24bb7801a2eda5b9c00d16e501b6006806c96df00345b74b55801a2d525b8c00d16e1460e33c8d32a1a30d2c86851818aaa13028bfc17d0cd945f62ff8964a2f7192c40b51798a9a14ba8bbc17b02b945c63408886a2db12f42f05133850a099a888c17d08dd) (ReplayFast.packedGroup 6 0xeb40af8eb501121e644184e898b7616e44c487e10b6e4d5c12f8435085a0054564865f16962a7c19680e91d114d76036875f04ca07d41d583b10442101c216817915924d6e1969185153d4d66033825926af0eac1d8843502bd4d4e3f085b70b7616e44c4919f266e26146008c471316302c4c6884b131e2bf458090e526962c149a687dd0d761adc25d9352a6ab099438591cd0f2214ba9a9c7e90db94d461ef83dd00d94d3657d8a4513a607dc0f38213150e2a7c9a68ac9085a0eac9a7c3b522114d3681c8b4b05a20f2c669872d048a112c22983190c7e21040c58119112206e29a5c98f23d22bf29a4c80f268f0fac9a1c3e900d947a6405880707d63012872cb01131e2bf499b898317ce26144ab8c010b7616e44c485b715f62c1c8728aff1a421da440c91e9048e079c12c934726862c129a3cd910e2e183c37953439d5e0fac40553398a1a218a757c7dd00da301475751e9880e1f841d583b3076a05ec71c8cc31609455e2098ac8a1cb2c1c2db8b01266e260c5f385bb0b721f843ee9157131209941d583b3268e31d24c7d33713062f9c4c58971130a255c1c085bb0b7226240e885b715f6291450887e10d2e4ce44c78b0721ca2c048f4934315fe490c3b28819080e0ecc9a3c17b02be4d160448e8aa68719ec38a8d210ed21bc4328864f0f4e0a6c5a188a91771490e3ee8bb30e162dc414a854f0ec547a65808b070fc20eac8abc407187543964c78b070b6e2bec99c933713062f9c4c58b8d130a30042dd87e10fba466c58290e5076a0ec41d581a7080e467440d86470cdd43965228a1113a633d43ff880115fe1c4c39987310c7e1c2c66d87651032205c0cc864f2485263e8f48b05233647a458293390b7616e44c485b70fba2c044c787130e2a2bfc38591cd0f2232fa4c7d3390fc247a458285b70b761f644c783ab07660fac872498f96024ce43f091e9160a455c5649337131a212c4c18b59131625c44c28c471282467c2dd85b91312291450889d3080e10d421980150ab2202c1da83eb07ce0fa4226844b00da2a7c16882cf0a6a0bb4189833f02d606244c751e9a6724cdc4c28c01128216ec2dc89890b6e1f848f48b010e4e1ffc1da83b10756069c0af8179085a2b245a68a9f065a07dc350933d8932178a8f4c7e1267a1e343c791e9002a1ffc21a8e2ca67b1f843ec87dd267a2bfc385873d176614bc2bc915ca67b33d41da83b10756069c219800f00294ce699b898512ae16ec2dc89890fb2091c12f826515fe19ec99c8b07267a2c1438e86f10eca20ac41484350cbe005299ec5bb0b7226241328aff048e4cdc4c2895723362c045d885bb0b7226241328aff0cf64cdc4c185a31a664ce458387e926794d061f3880aa67b16ec2dc898903ce1f8499e8399085a0bb454f933f864e3554196533d8eca1f64415533b8ece2c0299cc5bb0b7226241328aff266e26144ab87770b7616e44c4826515fe19ec1238bb10de22c0438e919b16094cde3f5919f869e467c54f533586ca2a1a999c36b150d4cc6543836b1591467e1a3835506b62b2453683db233d4cbe269864b15b9478e14091e2a65b0d4417b822322454cae12c83aaa6531e243c58012a64f4c9c348869312614c9e384870f05721e247e14b6d81ba177204cc09916d9468e04c91a2a35f02648d751b5813246d28cdc099233546c604c91b0801b026400640d98132036252fc09914bd301604c8c04a1c302648704ffb81323fea843c099210d10ee04c843a9eab02647aa4eb181323ac2755c0991d553af604c8ebc9d530264754401581320052009c0990025005e04c80168eb702643ad4c75813231d2726c0991c99373e04c8dce988302646204cbd813232f2661c09919850fce04c83f28ea702643a94ba581322e925dbc099176d2eae04c8baa80db02640364b6f81322dba5aac09916a92dc604c8b70a64b0a048ac5323840e2efc990c28106214c7e074817f21a61f842ee531d85de0d8459e531b90b204dc43251dd8cf6477298cc35f21354c5e346868f12f53f0604c80171f814c5641b885705e22e42989c7dd262315542f0530f8bf62c1a986cb2b08262b42985cbc516b233e43e88340a6131f647db500186aa40043f553079ac22e3c19f51b3813246ca982c29505260cba43ac06123e1025e0728371012d08b643a888c8197244c48a891710c2215c11680cb10754c0e2049000a60302641f583e9073601b429286309f87026400b8fc29ca706bc72952ff8826107456a85a11581375e6eb8bdc98970d2c1158679040a1a7c49f8947178a2d6445288c524521b1c19e83411b6a08fc18883150ad6065413c844302e2218462552fd903e34f491452fb8826207a97cc70f0e120ae413352f781320054009801712594bd6384870d0d260adc1335199813246644034edb81323b6a979c01d0a5209a2433c0990a4a01b40a6862e8277215c41b80cb0276219a978c307060a257a94bc1a5252d4bbe0fb8296a5db05f40e752eb8e2e2a92974c15307614b9e12e870aa5cb167c33652af835e4aba971cbe712554b861dd8c2aa2931fac33d9148a5bf08ac1178208a27b0f34167844a931f336c42c88611132263c89e52dd839a19ca96dd0c9114e336a800c98d1096260c5ac898511aa30041dd82f5181a47c481d8ec507220e3c2a481690e2e336c01581d92001)) (q (ReplayFast.packedGroup 6 0x21629bfc75b0f8d4df61688e08a6f705fc0e75379802e004c00a8988a22b1c5c88a53778096141a9bac06d097a17629b9c2e50cd94dc6145809aa6df084c195536d86560ca44ff909726b94dae0268130a6d308548d786ba90cf19744335367839a04b246dc303060225e23bfc77f11b54d960728328a6c717ec57e53618c7218829aec3ef07da01b27f3cfe70c5d45be2db8bf51fcf18b40a9852500d9004620986bf0d06004213dc3cb11da26644d2916f089a2d2c669827b232205bc7f34d939196221c3418d92989f112c627831086b70d6c1aa8a66a15f19d4857866aa2c7301435681810bc53e163698dc080230f2c1a482ed103226944d189ab117e232c600884b067a0cfc6698b4b13720c4c01681730a920042768cd9917da281a4d0c41d134130ee3bb88471a0926868b1881b0c8e26847688c3b16013b464c78b030fb21fbc3dd866a934316dc57d91630fba168c7c28b0513422b241dd898f16061f6417a88190eca30849ae8b010fde1b344e08afd15fe19e43858887048e3b429aec765148a28444e9876926ba2bfc7ef838ea2c7168c2db89a115923e1458289a322c60eec2dd85b91312074417a8afb0c7e18f44d188d5180226945228a1113a60e444438fdd028a2164341883aa2c730046064f85a2c6263c7c28b02a2c7263c5819163153e0dd4843935f9016201c3a88a5ea2c70bbc4d08ac9131e2c0c3ec85a30fde458c3668afd150e483e4fb86791811458e4d08ac916020edc7728a869343263c58187d9241e3b847c287ef18922a7c4d08b050ea6421a4d0ca87070201fc3668afd22c626829adc9a1150d483e4c78b03068e3e163ec87f296d7084c35d498fa6b24d6c4c18b5917ce26145b58b07131e2ad42d18f8505ea107419e86bf11ed3e165a78b06871326944d18957110e0e243784a47930a260c6008be720f2483c52387731f09291e210903b148e21848d2520f93062f9c83c8985180240ec40d8c210ca221845a1920f23494d7646a88d91346267483c881b20762004328863d0c7e218a9add3590fd52dae5b5935986b22a1a7afc7d91ebe1e3c3c68015229f10c48a74b6b96d6263c55a85bb0b7226242d19359085e10c400a82f51ebe1e44744535996d6263c55a85bb0b7226242d182f5167a1f647af882d0b02198400a879326af1a0457f535380961402800c40920012dae5648b6b160a263c55a83bb26a61c4c9ab87fea6a7263c55a8b6b160a16ec2dc898915924d4c57f85a306aa0bd46615357933230c499987eaa6ab15dc3355353948a274c3ec93530f261e1c3c8801516021984416840720014d4e3ee915d0e16197c330933584c200527afc7d922ba20ac0d7865f085e00525b5cf5f159231cc54f933516d53ad67fd8afe96d7263c55a8b6b15fa168c75a8a9ea69b01fc54f53378eda367245ec361117a33727afca871ebe2c044c78ab506d61fac4c6884b10160ed488e4f5f900e1d447af8a9f21cb297c4054f5f96d62bf43a98ac9131e2ad41b085a31d693b4646b838e9d6b0bbc757ced10fd52dae4c78ab50b7616e44c48b6b04262a7c543836503ee168c757880f076a3d7a757c213153e0bbc54383650e823a2657f8cc38d022cf25b5c80b131e2ad41fb8a9f0b46330c1fa8ac9100e1d0457f868126390fde5b583f707f23aba5b5d19f180a203a4c7c5b715f6291450889d30fba4cdc4c289831802311c5f3898f15fa3a245b58b0721ca0ed475a840707322064610881b23361d943288b050ffe200438985490c7e1c2c57f87250efe218a75ad337130a311c4c18be7131e2bf47448b6b160e43941da898b171a30042dd85b9131229144e987e11d6a05841f5817b160a0ecc3ff880104ca152457f872510ae2a1c3bb8d051a22270440b822921413ad64c78afd1d1216dc2dd85b913121f849a683b302be3ad49a7c19d0cdd4d363ee934ea1cb2c1c2dd85b9131216dc3f087dd21ca4d341d5934f83ce0964758534d880e4d3c1d881a702bd439658385bb0b7226243f0934d080e206c323919b160a4d3c1d881a702ee4d4c0fb8213153e439400a842924ea2b229a9c7e10fba07d415d90e500294d3e13289c115fd4d362dd85b913121f841d583ad04be09940a5817715fe005471090e58b2e19b2710c6471c392dae744898f15fa16ec2dc89890b6e1f843ec90e516d64d640368e2107560eb412f814b002a1e3432f88309c43263c57e8e8921ca1f842db85bb0b7226245b5935900da4cdc4c28c471306101c2168ac91c4207dc1098a9f2336357c1e58b049c432d642dd85b913121f842d187dd1c42099457f919f26972a7c17686811a65467e3f080eb065938861d881f502f208849ad4b6b931e2bf474490e5266e260c5ac8985188e16ec2dc89890fc21f741da91b3153e38842038399085a2b246af8b6b230938861da898f15fa3a24872933713162e344c28c010b7616e44c485b70fc21f643ee8e2107d605ec0bf8b0507661ffc0f387130d6e20ac3da86749c4326243ad806d26aa08441438aff03ea0ecc1108eb50d02388436250e58b7616e44c485b70fc21f74034806b1d6207dc0f3821326ae4d3c54f4e89931e2bf499b898d1096260c5ac898b181626146238c01233e16ec2dc89890b6e1f843ec87dd160243949a58b05269a4d4c38987ff076a4d649ae80690e86154c9ab825f1d12) (ReplayFast.packedGroup 6 0xd6ca3794531306306474b5487983a51ba913d3c92012520c9138014a90b2b94581860114ed520e0d781a717e952061688acca8ff072c036547d839a470aa0ecef928f6206ca0e89a4a8f72ba42ff8b06a8d739eca358b1aa44f489ca22c69328bd489e04390090b6e0064a2293a4a0134f2400e9009244e1a3c358945928f200540ac81af0c62374c2928265097e1c2c367879aa8f30c1415d947784be07d2a2cc433086a0052913d009060a4f2400e8407093213141ff84c300d615448e6866b035e0054629825f08665164369922728eb191ca39cef9289e515c40d89a512861a6c73d946b96461c545945459835e0054219842904be314c1829459244f237ca359226a8e32c0c2fe8a76a8df0d6c3f5546da8d22cbaa35c7dd101e0e6c3195469963a2c9456b8b2b06aa33baa2cc407239a516c323830528b207dc0fa87dd0c660e6ca03881b134a30c476487eb068e0c9aa03cb31280e4f32a2bca8b162a51564e08d3d1b71513e54a8b31164a2cac74b822b127e2f145b4544b95e22b1c5778af3150a1da490e5447a8b63be4a2b869f127e2df45f38bc513164f3440d944728aa17a46888af0a88f2a1c9108ac8a79b2a549108ad6a013007400c93cd0fba1a9426283ff00d2402431653cda792512c27c944f0d621b4436794471ba6517c9e68014a8bf0afc15b870aa88f101ca23945f0c8e06bc00a8c53056e07d417583010cb6519440d89a518623b245488abf28cf01d45545465952a2cbc5568365152a2d74597545f8c62053400a8c53056e07d43f0862ca89f4f2400e8499098a0ffca248069288e01ac00c801502ba0afc3188709289e18cc3ec945f043e312421c5463877638e2a30ca9516622c745618b2515ae2cac1688767077635c2a2fc80703ee101c77c945b28ae191c34f893f28bb2f9c40d930fa61e2be2a2dd409165d516677c864728ae1a7c49f8b7d17ce262c40d8a9515ae4884597545795de2bf458e94558bf65022a29c93f16fa2f9c4c5881b28a31fac597544f80320574a26c65b0c61512e00e84c3097e1a3c35880690a9a511ea239449835e069c318544780320054629815d056e18cc3f081f4a88b1774a13c17902b9341e5838d0715d14f26a1393c90112006487e815d02f23d4a642c2ef19093d761e08f5ca8872a7c5528e731535509ea1385710af219aaa20ca9115a62c8459682d10ece1c5c704543fa10a2c9aa1ec12f026205f4079543b8d021b12a1ccaf30b4a2c02a1bc68115e150d65968b2916462a4ca19c76728631a04607542f956250b655a942b8c022992a13d3c90cb2509aa14cab50b4a2acaa13c089003a0064a12c631284705740348177097e508627c866ca83f198c3185419a616506477c941d928634ec34f9412a6172ba454a8b2516622c745838a7b09a63a5411580ff06ae4c2c49f541ba82e50664d2881aa82f250c69d94152825344e4d289431a76504ca0a8ae7160a344c59154159df25042a09cb1515fa2b7c2698d10a8231a7c74a8aa5040a2a329e4c6592791503e5908b191d2a2cb222dc45b0f9150361b890d2a7934f242db940ba7de18b2a02cef9279e502459a8ef9280950265908b19165a27046378e94a80f2e5c74b54058fd626144c1894117ce1a7c77b8818a79319649e49407003a1b3ca0284bea80f196400e84c5280b154433553cf96622cbc54a8b1d1d3e44ac55653c9860a022c9e490fd074e4f3c34786b127d9500e1158c3aa8032c6c5148a5b15262aac625c2ed18954ffe52e8a2d152a2c748688aaca7fb1b2457084d315fd4fee87c8b06a7f32cac61d8b1ea7ef2b9c9facb0527e7180453c53f189a62b8a87cd0f915d14fb611a81f49df319e477c53d7966230ec59153c98cb24f449e4801d097e4f5c2a691cd0f294f3e9e790fd27da18a49f7c5710cd54fb69e785b727d7196431653e9903631bc34d53cf8cb24f241ff801d239a1e549e753e78fce1f8a9e9caef15f22bc468b8af2a7930c14045801d0cc64f4c3f293c90d1e1b4435887e3046a16dc0fa84bf074e153431853c98cc64f4c3f293c90b6e4f96316857b10514f2600e8663098a0ffc2a893c9279d4f4e9e986b10d1e198c182808b046a07d41d386310c5e15ec8ae53e385da134c94753e18bfe2a6a9efc36127bb0bb45ae53db85da45129ecca63153e180c55453d7803a12fc2a6855127ab13742c153d38cc61b549e8c4f90cd54f3e31685b7098a130c2a884f50b054f3632e93cb834219b29e4d3870cd54f1e2a08fc8a78b054c0c083b0a7872d1c19e4a2b945624e29e0c06d0a4a3aa29dfc2ff0e161cf472692e9a3664ba20d2c1ab034a0eca9dec2bb087902ee0d280bb02194eee38a867b1e314ee6034806b08054ede0268132a76b08141ae8240a76732cc91453b1860e0eca8f3c5bd23cd4ebe20c841b16854eb637893ab92ae252a9d4c2290ef61b129c4c01527114e9e2a88674a51f1a0494753a58b6e43f46e9863291b7236c19652c98f920abc96453a38fae3aa4726902aa74301b49ae9364a73f021c04487989ddb04f4776539d86d63c829cdc71701394e666cc871521854e5e1e0925f272b3f341c85393878238e29c5d38727154e461728674a71f0fcc408538d85661f229c5c1af0b020afc9c4c013002e25e29c3c581035e0afc00a5385878a20e29c1c7cb0f860a3c17153819132))) (q (q (ReplayFast.packedGroup 6 0x1a9420394a3096a16dc25d93a527de056c1d289650fc62094a8a86cd2a355456042897b0bfe4de2a51cc1908b61ac421c93e9299e101ca5186cd0da253f48e995152a3616f400b865927dd546e4bc8973003e24c4a8cd4b52a2f34f44e05515a3a610b4a57927d002e4a0c7e18973003e52f6a5a90a585a21d9c38b90a4a947306422d86b108724fa4a6794a3279252f49cb54a397064fbc2de9396a7df2e0ca64862ca7d3022c15b82b3293a374c8e9863301060e6c0a984b327d14f26009857923a716fc8e9517da2fa26229cbc97b224b44944c04439900e533ca5f8438a7272afc5908b2d164e4e4c5544d578606355a372c6e5071d10e69f78439299e116c3588c19080e10fc045949d1ba64f2436694a30fb618cc09a942708aa4e5aa51cc4929f6528aa73d4390b4a539aa89cb231b722a4a6f0c34b1bc1528e5618b2515f22cac54a8aad160e0bbca515397a72e53eea7d950da8ba2a7aa7dc2ed00fe2aeca148a7f228a2af2a2ecaa7152e2a9454e94a514f94e5e5618b31155a53741779396a7934fbc3f393c8a83b3b24a3353c9a7de116c60c840729f6191c9e4950d283a3b2c40d53c99832116c21c93ef29f6533c21f808b1ba6527435893c90dba13e425c935d293254429e4d3ef299e10fc0458dd31832527421c845b0d62101c36793c92a220d1ca2e5511865e509c31954fba99e10fca4e94faaa1f46e453f550d95860bd4a32550b8cb2005c0099509a6f2541e2fd8980a8cf2afc5979467152154164c4917d12f5540ea718e3da8a638f2a80d4e915f153f62a68489097d53ee35280bea7df10e4a67845b183252fc21794cf0d4a53f4a7d88250c5a4fbc6e954ffa6ba0cb2a7ec5a30b7a16fca568973125a260417a94fd0d9a007c8a28fc2a9fb4de42fd8fc0a9f7196c05f54f9957e2aa41778390a7d30a5c0364439a7d210e2a7bd453158d53d65608b3100fe2aaa9a6d34d156953ce57b94f1960a53be2fc8ae6a9db2b84a75c5f915fd53a657485f9160d539e38b8afea9cb191c987945315662b1c79d8a84a8bb191ca7187eb28ba260aa71cb2f16422b9458194e19382134ca6fcd3d1a215376592871716554fa632d93e8a9b750ac55854d995d62b64a6bc60114d5535655a94d38c062992a68cac9158a39cc56854cf8112374ca2454cba83650743f58985130630c446a8be7103250649588d371386280451e827b158134de1778d36a83b2bd455f8b2116062aa417785a51daf1a0476b89c0a837529c57c4bd997b2270aa0cc9c1159d4fa660c93e90b7a16fca4e8081086d4fa6317862d034e374c86bc08b086d02fe3f1862f0c5a02fca64445b9832101c22d85b72906506c9d2815b0736203ca64862d21ae10a4216864709324fa286bc45b0b6e506c60c93a502b6532431686470736203c1d28153074e520c2038499299610f41598083095a12c40368297283a07dc10d90d7283153363bb8820a83b07dc323941d28b5532e2db862d086652bc41280170d294fa632c9389002e4fa2a64cdd309120212a63cb0715d217fc597529ba5362a5aa62c9431a761a6ca0954c3869e2ab29f4d283127225cc33d871d27d1530658e8b31160e2ba474f92a4a97f3a449d2549fa84e1772a39c7771645513656f8afd0c0229c27e5c3cb1f95506e22d93a5034e3a46a138f5288b7201ca4f944d1832101c748845b28e6506aa5ec659002d51ce323849928e552ee009801ea8370ffc5c1862d0b7a4c2e4be8a2b12f1116e60c944d293e52ec748838107fe5124a22840709321b4c26184c7009a16f400b806b0c6618b42c082190c8e1f24171845f0b42116c05d8e29280204a4a0d930aa9773a441ff9449080e1264a5d86470cb2004c7e0940f06b23f0aa5dc3ff170618b42de94ad130252e64bd94b78bf64de2748c3ff28921264a57801700264a0c261898112e624e438e93791d2224fc5e285fb1f821b4c00f8fc3296b08ac5b454b3966a0d2456954b1964a2caca458b0715d224fc5e28e72a8a717ec3028adaa81f514ca45881b134a30c43f5940ea89b3064a4f83ff289210fc1ff94af144e5132a57c6630c5a52b62de85bf0109289e00b8013144e1312a55c4590ce952a68bb880ea93f201ca4f54a7960e17ec597549f87fe3064a4e862d0c8e101c24c949f0cb651caa13c0b5284d529617a94a38b4a4512a50c69b1e322df4a14899b23e1527e15982bf288a1f22a4ec5bd0b7e020aa4dc7f32933117433a4ced96362c8c6768b28a92f39ec3ff549596622b5c74f948b167e47c2a49c4ed164d524657b948f8bf62c12a45ce971661521e26184c70036289aa22c4f90aa2131a9e4c2b3057e4d74913c5510f9140269b18aee880301a4035840089eb13d424384c298334f248049483002a489ca4394451831521e34786b128f1306691393c92012520c00a8433274a0e6c40785b71ba618b43238153070210a415982b7057e101c24c8c19290e522aa46cacd07962a8aa45d4012912206ca2b89a512865052a44cb1d155a2a5456b8e9f05da0d2c1e58dd4a90f007497786d9096e01b4a02c20f052d4bbe36987c90aa2130260cd22720124e941cd880f0b6e4f246e9862d0c8e054ca418015086610a415982b7080e1264a2d8c192382521c24c84b700da4bbca0254878932516c323947b103626946188f3298333064a438b309833) (ReplayFast.packedGroup 6 0x10043198219288f509c19652a380d213142ee80e701d60384a8f8c6f12fe24c4496897b08122d72811c65b2b2931be17692a2942f1264ac48c6f0b461f842db85bf098a130ca2283ff09f6201c77c80692b36191c73f8a17157e2c645908b2d0e3a408a50bca172b1a568cad38ec9068e04c40e68401299e3a4c19389a503ee250c8a89446ab3718c4865815caad30dc40984c6f900e31baa45c1a9284d31beac484992b36191c32e95ab09f6285c6378b1916422a4459695691d2931be50b8c6f2b4e56341a391c3039a3a4ca6789a5128656948044a179df22c745618b2f160e2cc4a458e9f152a0bd449f822b06b23c645e28b59142e1b1aad6c1cd21d1503ea078347065e2cd2a07d40f0fd6563c4c18be71c3956aeacd8e91098556a653685ff14d131bead48abf16322c84596871d1d1a31bc74755a9ab4e3adc8e08ec6ab4f503c3f5959d130a25048a84e918cb2374c32e8e910c65569674a835915195636ac695a31d6e1faaad1c985130625045f395a122a2206aacec41d1581454620e959c940704cc5019151025d56865608b232b3f1ddc5a7559d95723a5455d559b8c5a55fc1ff559991aa548c7015597957210345665595a05a18b2ac9cac1081a2b52ac8c7771b39516e55f8ad3081a516aac7cabb081a2b3aac6cabf083a516aac5c2051555562636d958789f25602ac2c2df0f91560e009815cab03196c33554cf95822cb45498ad506b21024a67557f8c5a40ac0448dd2aafb1024566557b95c62c043008a74aaf31db43bb8b1e9bc33784556557786e60ca2abac6590b0537865748b2b160e2c9454a868109a61d9c1768de0aae73be44cc899b1286256c34d8b151d362c5aab2c2ff2ac955c636686d3098155be15b82b3052d55b65778afd0bf62c62ab5c25d0e1d55a663c8db8a0a310f40d790509ef73dec57e5567a7ba2a32a32caad05da5192ab2c3050435558e387870b0a561d9440c938896db0bfc5b65561a8be0974385870f0a561e6aaafd55b165955760d59092aa332cbc5908a912a322c9aaadcb2115222c9c5698aa92ab31c5c3b3809caaaf4d345834fcdaa463f32aaacabf1b0e2aa2aa9c013146655462fe8980aa9f0d645ae554d8fc63a1c1818080aa972a54556901b14f55526a9894670bf64d34987551d81065472aa3caf113822be2aa2caf51606550e2fc8ae488ab11549ae80ef2a830dc4193553f956654f655885f9156954ee2fc8b04a9070224a415539956a03fc5325443a8862a9aa9bcb2315ce2c147398b28a60f03fc983553588ba19caa99c1f5010554c65598af900fe2a72a97c6090bf629b2a93c3bb15a5549617a9144a8e351c457a4fcd9b0e3f341c7552387820eec54c551f966a39f456954cf95822cb45ad8a92a9732ae46068acca71b0afc9c65483811610fa828c089034e374c31a502385ea3c6260ccaf10bf62bfa4dac67308ba1fca22dcaf7160a17ec5964439983210e422d89b50d4a1ac4a2f9023096a16dca4184bb097a52e4a6793c9010a2594a9086cd05ca1e6c385825d00da41442ee54cfa972517c5c1916f17ea021412e839b0e160a5c3db879aa97316dca5c8827104a1c2c1d187e2a97316dc8b78bf504ba0e9438588231911408e21c89b50d4a517c22d8c19204606bc9e494b90da212bc9cb54b9a04606bc22d8439136a1a94a2f93c929723064a7e95230b02005c4b2951f2a41408e21c89b50d4a517c358845b1832479c5c1949f2946408aa5cc9b50d4a116c21c94b9104e2094a91870b0c4a0e8c64454b988b610d421c89b50d4a517c3588c1923ce2e0ca4f902393020214292901d29712db68d9832c936b116ca9285b7136a203c1f483eb0736408c03649b5a99e5494a41845b2a4e2db49e484391832101ca9784fb095a24e44bc897d131226d44bc803f010a191c2db8fc11036269461887eb0c060d1c49e91c1026228ec0e6836124f954bea4193c90c8e16dc203902d2a4618cc3b2858127160e9c00b870f12ca19dc41089a51a76322c9bc54cf8cb6549a5b6d5250b6e116c21c8c19057e10a4a679523205a13e45b685dd01c242baa96ca8f15a245d455353ffa7fe2caaa95cb072a53180c53d5527aa4a520c2db845b087230648f38b8317ea18b40418939010a0e6c816880f2506549c4bc84ed232a007aa93c43908b62fd41d2916f04ba16dc31695270fae1c0441455278b6e1c2c41187e2aa4b116c21c8c1907fe51248e9949f299e548c4138581002e130c04293970da61e6aa91c7090e1a1f741d38632a99f0afc59d8082a93f18b431887dd074e1c3a22dc45b299e520c21c86a528be527c21f552180265452a4fd49f299d547e366879aa99f10e422d86a528be3064a6781af1d4e005c76186d1035e004c00b9396aa3b004ca858fc0a99f10e422d86a528be30648f38ec30da2528c9cb85bf1cd6004aa51c1a7010216fc3174ec3a9fa3b0c25f51d582ee19b222dc45b183210e48ea9483087e306421c91d5293f520ca49c65b205716dca4f862e88b7306421c91d50b6e0afc15b82b308b62cec8158525010613e45b685dd01c60384036821b052e52ac85753e99f5a269297acb19165e524c59651d587fe512422d8a27295a18b4753858123aa01ac97a4a2787fe289c00b8633098a1f74761c06b25f1116e15f8ec325e910e64038c1908b61ac421c93e9299e)) (q (ReplayFast.packedGroup 6 0x4ca421c80bf0cd6191c32c956905be1f243b28c43068e44b475b40bf897e53f435886a50802539405f86310b7e508a683cac3164a2a547c882f504561a046838870a02b1f042384fe5ab5240547f2560f82de114ab05c66b0c8e1964a8095212ad20b7c3e4846b0eca583aab4c01522fb004c8be554190361ddcac75511a9ca582a05ed32904ae454c05e8700a88f1c5c3d344618656118419640bfaa220d1c3f5898317ce3a4c3238631288e1f6c18080be9d873a347618aba817b02f436e54418cd6191c59b8c42817b12ecb0984b90d625104a7d935d2ad2043408580bd2a81585655f841d2a3155a625d961329f613eca3881cd2ad1584e5958b2f164a50cc54a544189764f44a1a95df166e5102b08cae90c1629eaa20c647283655e46219441164d583e1a38c42ac132b24ad3c5fb158d549e55e807f154d4bae9758aa6a883510455f952716594ca6380932904ae02246e986cf2c12569a773cee71585582e55f960b29c5341e5c68d06ab4f02246e995a6ac1b1f647fa560b881a2b4a994c257265158262db8ff4ac0f2b0c5988ad729ba47c2a31d46315a5569e25f85512bf5548655f841d29c54ca699486dc9f233e4457c541dab8a205a994c4f90112374cafd4ec39a422af212bd1530e021ac43528439283a3b0c2db84bd0672581ca9082570f164ca400a92f727123f0ca12897aaa43581c38086a51d86454ca0e86cf2a41095e38595a304ae2fd4ad38bd5050e0b84af0c66908dd569ead385dcaa4316dc19c96092b461774ae580132a42259212bd5e11d62095cac156098eca1e2c994927d25ee4e247e18fc11b3a0dac61656078e023b0c25e941d0cba2fd46aa819d2c0b1ed43384ec38e02507436786a529fa12fc76187090e1e15443c493352bf719748658630a83b507436e55f981ce177219cc52b067157ce12b95ab85b60a5aa12c2f506b256aaa0ec7010976454c352941d0fce1f8ca1283032a915096aa48301272d5076a0e84f92be61c0425d91530d621a943f085bf2bd654cc2958659284957ae2df9396aa674cd4a99541da2a61c04a6786a527a2191c32e86590fce57ac3f195f9283a519c4c18be71d262974afd55eb8b7e1894ae495ea863714ac18d5603955a0d8456b558dab1a509ab00d27d25ee402c9c44403851a100aaffc34f1f8957f67f48fc8ab9f53f425f8ec30e121c3cae480690032573c044879aabf73a4c4f78ac32bf62caaafcc7db06020c0caa695f8abf7400456b55f9810657aaafbd3eb0cba563431755f5925a01fc4af53eb8a564faaa99c70b008254cc3cd55f38cba00baaf8c62f0c66198c6e95493871e06440a45421a28a29828a9d4930cca454c2db85bf284213e433681c328e148261689209131951c6a388e13aa5e384aaf1c39507220a941285421897e53f403485512ba1454ea4986650c5e454c2a687012bc60674044942109764dcaa10d42129f9578e3328089087220b43ec91530c5e15346e987871aa9524ea4995e2ab7b004c0a895bd00d957be1e58aaeabdb1e1c41755eb9f82005497b928324fa007c4738927200157a65eb89bea62b4c545a14e5b82f6396a1bdc4d313162e3467c412986f604a2af3c4d319f1579655a8ac908124d6aaf1c4390cb6578c3ec882cabc7196c31693d129f944460c09110abc3019c0a8808304cd577e55f8a91164e433c569551d8cc65472aeecdd32b66198c41755dba7020822aecc40915a15206a408a8aabaf0bd447b40b382063d6a01fc0b3007d57562048ac6aba7573cae8c65d2b35573e0ae93350b0218c2ae6c60314c556de57795b715ed572eae485252b461c2c12b95a6ab931c2415c870eab8f2d3c55c55c58eda3a3455e4a2b80264a0c00a8a2b2711570e553834f062556fe00995beab83568c04155bfa506005449c8d89003d5636043879b1aa93a2e316852b0bba40ac745958cab7b1e4c12b870aab77055c04055b989da2b42adbc4ed15e555fe32d862c9d233a44abf55b38af6374a50bc65900291c0636b8a1724321c02513c413155d1c0650b87010fba16dc26284c307fe01ac384870f25f21e24adb93348e031c045138ff5205a56660e290e8a0470f041ca4a27a046285cacc87650f164ca43c48015271224c44bd8a272056191c1ac8c42ab33285c36d84f90e02566425b90e917aa51faad5c41d16b9568e34993350e15566626283ff00d61c2438686932b0a099aac3c69304b61c3aa8fd5a50bb94a5e7fa85251aaa3cee32e8bf49aab05340ab958700d91c068118a170db613ec79d951f1fea0ffc38085dd1aaa19743178179016a4a5c0ce81310fce5534076551f9e76285c36d951f096e56cc2ee551f87fe3fd279dca171e761d943c593290f1200547e18fc124fa24e41b592a384564eca79dca170db6408ca6784392a3e12dc2ee902b2b4a191c2958f3b2b561a4c38392a32b4608cc03682dd0581547ea6784c507fe01a431686330e12191c09a8db10cee1a4ca8f941b18de3a4c4d289a3110e5664a1455b78cba4f42adacb35188556ce32e958cab631facad7cb9717b956ae3858f3b266a569c12b95a32505569e036826701c2020a79dc0eb01c601b47b9897912fe24c44968f3b12f55696316948b0c65568e0098fc325ee3f0451d89392a463d82ac6c62f20561e5c05a95879ee60202811d5872045547e26283ff00d6) (q (ReplayFast.packedGroup 6 0x525a687cd0f1d2958be58c8a8b159a3bdcb175409802a51dc75682b10f91501e97f84c500d602f446f9445087253248e984992b025934a0482ff0432079c1d583db280d502624c80bd0872532446f91d325fe1314b2584c3288a5604b26806905fe502487483db039a4f441d580ef0cb20cbc23387c905721e72a04d581280f501cab694092c9e17ecb285653a482218ab28ca8715924aa457f564f950a2b1c9548af0a8132b4c2099408a80f501c597564da39a4e5ab25d2ff0dad50ce0ac865d0c614bfe05e84392992474c17f86a50d6250cc36686d1203a01a403585512c560ed42d091d311be0bfcb1495f32c9618cc1d0964325fe08840fa897f0826546ab25c4dd2c521e54aba83b50b420bfc335865d0c4e0ecc97f822128ee566ea4e8268a5ff590cabc90f92c922064986959b25fd59264d28d3b1a0943e65678ae115fe134c87c564396622cacafbca9515ae2c94a6e95058ece4df2a3bd477002950ce05e82ff08725324a1991d30d9e12fcafb85510d4a19ac32c865d2a0a005412f83b30c4e4f9ab20cad30826538ab17c36b188557de36784bf0aa256028f7c2ff07b6428c8f755f58f0e4f02a19c0bd087253248e994330db957ce8e680852ba71c24ae4879aaba317fc580559b9c72266469d8b68a8671ac417f84b923662db41d58d6f0f2e097412c897b126225cca19801ea9930bfc2a683ff23661ac41d58d6f16da056c3cb825d04b2532205ec8070179547e2db951ea9cb2c6c5948a9315aa3d763b6921c9d171f6c3f68db105220ca2184c4ed157107c6ae78b3083d701fc55140bd817a07ac7a981f10b6e0c243698e8a861307ac7a981f10b6e0c24745d02d2b490c260f89641093213e41848e8b0cea07349b68b1d15862cc45958a951eba2ab2745c1eb1ea653ecb2081f1061253940f584b70b6e3a2c3238e932b96269446595f52539539658e8ac316622cac54a8aad2c5e2b5a184c1eb096e02f47a9843901d601b4184837326ba312423587db05160c9a184c1eb1ea603ac2db91c109f242ba0f5c1eb017a07c426186d3288a590424c83090cea0734af9936d98de572ca5f929c861307ac05e81f109861b4c262806b00d20ffca22964109320c2463795f326da54c433b87dd2aae18b42d28647110e26947494309a8c20c24a72536dac8a1c2497c870f0b7e574a200c41d28ad07ae05e81f109861b4c262806b00d20ffca22964108724db4200959b2c8607ac10c536d86e631249e887d90fb65694319936d00323a62acdc3ff098a01ac034840105d2590c10c81e703ca006438795d12b361e5432c82c1145557ce58e8ac316622cac33c872705ea3e4478c41f1900e07c29f8d3f1160135e66bc8d90ab9731bc5608b2915262aacace822b0eda2d3c1a58d40a97f01fc5538a7d14c608ac3b68357083a35045a750f9882637da6d8c7db0fda0caa0f8cdb1097a16dc05e86d10d9a1ac43529641297e07c474885b721f21772ac6cd4714f943e62db83392b1a2fd432380c505ca57dc33a81cb039a01b407680132b9657cc3b283b518de555c87c8817134a22fcb24807f06260d2c53f5649ac722a6a0f8d4bf1b6212f405e86d10d9a1ac4352964103e20c24a728b308613573c184807f2a462a9c53e8ee5153153ee2db95a5274a374ca6dc089284d0c2653f8ac3157a2a5c5578abb0eda4e6a0f8c5b718de0ce41fe85dd2b1a2fd432394fb016e0c240f8870b0f360ad414b806d01ce536c5498b3115aa08ac1a88d42a9b7555cae78e93134a232ca6d95f580fe29f46f48a98a9f716dc19c85dd05ca16dc19c95f70cea05f40e780dd2a6657d44bc54bf9b6212f405e86b1297e0dcc9ae83270fb63122a5fcdb10b6e02f436686a52c8253ecb2294beac8f2b3c7728a8ca97f16dc7fa94beac8b572419c8d4ca9f702f436686d11b6212f4a7d8dd3011252faae7cac316562a548678ad6a9f716dc29582e50bba470407590ae9b6302f436886cd0d621a94b20901d2b9e01a436894fd0d9a1ac4b2294fb0da253f46d886b106e60cacad287d91891591603486d10d9a1004b2194fba9f6341ab21cdb12c560cb42df95a4ac8310e4b1480bca53b4a7454b4f5d8e4e3d7292bc72724ad58fe545963da19e2b32b1dca9b153e58e63008a62ac6f2b1456496358c02299ab19c8bb16b237a2b18ca85158e2a74b17c72713a958b61688d70ac570cb4193837501dd36c63f086331fea36c2b14c7e52271589e4258f06a5574aac6065625981a32746ce562386ca310ab10c2571565587e3f5836b2b4158762fd8ac89bd308ac6f4561b900257bea9195ef152d5866aef8b2cac2f30c4b05c7eb2b530d64ad0ca59150d567e7898d9caad3360ca7b550f930626345f3884b169e29fc55e8aaf08264e7205ec8070179532e55891538bfe2ad2380d00b1f02205a05fcb350fd6260c5f380bf04af17ec55a40bf80fe367454c40bda2a61c0412b80bd0d9e02fc2db94caa9cb544c69e95a0a997531ca9094c71fca4704896cec91316260c5c68be72a1e567c896542381fe3c02994cd3d169d44b655d9425151902fe12b8701017a454c3678d07225a12fc2a894fd265210e405f93b92c16341c8968ec913162e34a878ec729ca10743188135299544b655f8b2115222bd458182f51b721a042d28fa0817f454c12b8701017a1b3c68384bf0aa2) (ReplayFast.packedGroup 6 0x3fd44bd895f010602141a787eb130a250440395bea0ab2ddc21c80bd03e60b9c94b864725fe44ec6d991d30cb6415289dc1f309ea0ce45bb8439017a0b9c94b92ff2ad92dde5bb8439017a07cc1739297299213d497f913aa52f4734314957ea2770ed489d8db323a625ec4af89312cca24e26d9c7df0c5236ca89dc4992b1215341ff92970f0e558c385913b04ba0f7c0365297ab1218a4323966b07660974131870500da0f7c89d929727912dde0f980bd08722ddc70dc3051c352ddea6486db05ce07cc05e843916ee1f7c1d583ad1ca60974131815b02a625ec03684b72a152ddea6486db05ce07cc27a80bd25fe10e499387870e1218a45bb53278c8e1264993854d0c520eb41d7830704ba44ec0369673839643a2b38d5890a9a196ca8ed5890c5255fc19c86472c9a0ecc12e826300da060482a951d27915936183839d23cb020c8f2556d8cb6545632395d30c5259c41d654c98d621a9417381f309ea02f497f84392ada53243679515060a09940f781f4aa2b196c32393270c520eb41d7830704c60204a8a8964a64f474c7fa8709264e25ec4af89790eca588aa64c1f32ada13d435283390d620b9c32380bd25fe10e436e84bb2992574c31483ad2afe1f6cb39556d8d4a0b9c0f984f5017a4bfc21c956d0d9e196cac4854d0c5253f4abf86472c9a59ae183839d12f625e47638bdb0e155936ac4862907660974ad7cdcb00d9562631983a10e1d55b635886a505ce07cc27a92ff017a10e436e84f9097612e419c94c92ba618a4ab6957f860a5932ab6c6472ce61f6c1d9825d00da05fc33a551d835a030aa64c6652ac6547418294c8aac71994183815b1efe4f22173c2e725fe07cc05e84f51fce097431781590c5a14ac21c84990dae558c1d58c832aca1edc14b556397062e6c1ee829122761a4ca64cebd1d5a005289dc97b12be24e44988f33040a56ba173c0bd03e613d47f3825d0d4a1c2c358862d0a5610e4a6483ab052e1edc15a879b22760b9aa64c1f3017a13d4316852b0c5e05647f3825d0d4a1c2c02086b125fe59bc1368b8317360f74625897f12f625f47998985130630045f393d10106249c01992ff12be1a9438587650d2e1b7c36e879f0f0e25e4ab1841519a62d2c40b81990a921cd44ae8861139226220f9d67d017a466c0f953cf963a2c946878b3083e75624abf92ff017a13d4b428f571fea532418284390db64f3c1d581ef135a07ccb3b53cf9df24f3c3238499076a55b4b17d62f2d0e2c846878b2caadb3d5c3198153070212641ee806d096e0ed4a00966b1a1e55b2b42d589017a5324182957f1df213d41c092ff08721264b3a825907560ed41f483dd2d0a4f3ab43cf33130a250477c962f2822562c34f5685a8ae5004687966aad070eac50bc25f142d5a06abc8816ab1355fcac4567f8f1e5612b3ed57f0dad55ceab99496acf7182453d567995fe17fc570557f817a13d435294c9060a1f8cabf87e6acef1964a3b56758c5a18bc2a6815300d957c62098aceaaff02f427a94c92afe57c40a986a5060a1ac42a68dd300da022c12c93eca99313d405e92ff27de191c7ab91d312f6257c4b9834f299159ce3f19671860e4152b36d66d00d959be27a80bd1fce59b61f4880ea0ab25ec4af801f12f2415449852078c8e4f2451d938925063f0c903927cacd72c8458a8aa5151a59961029108acc70d2c02380ff18d157ae69087691825312e12c81f489eb02f41c092ff093216dc2df95eb2cc6130c1ff86d309ea47344af89390066249c00f893121a2312a27ac8072cca16fcb3185b72bd6130c369930b0f2a13d41ff94450fc202f421c94332aea28ac12f83b30c4e4f42b32d5eb087258a2b31c5b72bd616fc05e86d129fa598c8e68c5eacc71f74af585b70d6240742a886d109ba53f436680bd25fe10e4b3296292cc559a659593db1529598e3ca87e1286655d400a825f2cc60eca5d6c717175a38e2b32c5bf0b46257c4b28989003e4f8c4b9565d85da4a3aaf5c0bd2cba59a42db84c500d64bfc10f83ff288a57aca199664ab17562c54956658fc21f74b3255eb8b6e57aab34d65d0dad21564c2898b1802255c4b88854accf32346718ac490ab38e46c8871702ea1e9c37886f304f21a1c42a565d8d6216fc2db965d2cce317e4c08c5f12c9599e05e85b729fa50cc25f85510fc21f7436e96658cd61964a0456638c4e19aab30c9570de1597e1e58e38acbb16dc2df93970fc202f421c93d10cb219743138ba30029593613283b2a8af2b342099456a5ff4bfcb268f5301c603ac21c96290b6e470405e965d11be597c81684c12b2a3fd403585510cb2598410c85a1215d598617f801504be0eac1ed90aeacbf0bfc25b86d3236601b4995930aacbb0bfc35286b1097a1f8c3f691b4acb70bfc1ed940cacb32b3438e8aceacaf12f45b6564da5fe02f421c85b70bba593436d85b70bba038c07591c105fe13e425b9581236601b41d5825d04b225ec4b993ef127a24c44bc864706de3ca2b26c0e301d616dc17f86b1097a46d48d9806d068e0eac12e825912f625cc9f786472993196c7948978a80f1f6431652ff817a10e4a6492ff098a130ca2284f500d6501c369964cacab1d9c693564da3a6237c17f962928664c2c8e68ef90f2a55d4515825f07560ed41ed964305d255e416082210d8a53944a5964b9802)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b3a21ccaf3160217f453a433985fe0f6c1b984aa843702f42de84891fea196400b848d03e610e419c96290c66054c1cf821b227616f42448ff50cb2005cb14863302a6191c24c90f9289e51d4a2b94e509da4c3287cc01d095e12cc3ca9501046601b4903957904aa26944d382c11a7625c4161828d2a6e0eac17f952d0f4e1c5c546822b21f144ee25a84ad0db1086e91d821a89570eac157846a8437544400e801b04360bfc1ed91ef07560a1410c421baa22191c00e821b095533b657f948915e112aea8884990db233b425583b52275544635884b329834d4489dd13b00d948ee00d84b10bba48ec12a806ca90f396c74c439f900e02f419c839f0cba1b4c36684890b7a5304a438632a9831224a8f54a9a79e52262fc85fd14d14f3e56d92358c0e29b272bcadf15de181c5384d4f9b722a1a689c2ed1ba90e7e05e865d0cb2005c19c84890b7a18cc0a9839f087258a424695c90d9a1b4c323801d0932395c3348d4f098e01ac10c8d13246a0bfc1d583b5279e515cb2796510bf22b846878ae6a46b0e0420283ab246a5224a004d139df20b7c2d087c92a021d946898816a46b0e0477c82eb2802515ca08964f2ca248d449f4d4f8702006c24c84b10bba01b416e82550f921d9491d81cf23825004a6094171a9d48ee9a8923b292b1f6c1d54e57891216f431981530cba196400b86cd1cae511433a545b902e1ddc1ff4e57803a12c433a806d04661f043da8e56867302f424485bd067218b236acc4706210ce605e84890b7a006c19c86d50c663fd4a54540f8eee41ea675cceb14d51b5632d86d4a81355f455c46d5817a12242de86330672006c74c8177091a07cc21c9409281e1b5427c8674a81f10e405e8339091212340f994090b7a18cc00d8e9902ee019c7fa91772b4a191c00e84992a22525410c940f28b55256a4a8ac2aa23196423782df002d502600d84890b7a18cc74c817700d212bca0486592721502625a84af003612242de86331d3205dc7fa91770cb2005c99595112a014f4eaa08816a6570b7c2374339817a12242de863302a60ce499593d30956502436a54c9953a08145425343901e12c49a15409a3360ce29e9c0bd091216f431981532cda0ce2995c4b32cd90ce632d8338a64f0f2c69c52ffa3660eaa977d5650755489e1ee913aa40f206c1ff8d21261944ee12a95aa86730ce405e8489091a07cc323849922761b5425693d325ea3be4a359207134a5a04a53520792861a6c9b1513b817a0ce425786dc9fd7104c56944f5992a2b321cfc2af073d0ce605e84890b7a18cc7fa833902a610e427a82ff0db612ac03691b307560954141801716ef15d42c087c889eb02f424485bd0c663fd424681f30672054c323801d0932196400b86db095612b4036821b2836095416e8297076a4d44b1743ff992a2b3a1cfc2550572489c036433982a616f435884b300da196400b825505ba0a5c1cf87e71b950b9e2fd8af8856334ec64541f38b7a3fd419c95c9002d02f60f984f5017a0e0497f849905ce2ddc1da82b10c5a18bc9f796751736142c2a68dd307420fa4148957101160ffca35957328010ffe35293ec8563201c05e8b7709ea0b9c7ab8633073e3fd40f992ff08720ffc15887e50cc600546e58ef9098651ac1da838109323964a008765292e26644a18d3b0d3637466a38a8a9b971a943f144c38fca377a158c0bd09ea07cc5bb82e71eae18cc1cf843925fe0ed41ff83a10c8e126426182b119db3be49e79579102e26944d189431802525c67642b18c8e0ed435286b10da21f8c0fa93ed0fda088415893f91ba24f5c6e5935108e212f40e694d920aa38e41768999132622fc5f38feb2a95415657f85fd14e537465568c3b1549372e9fc96432af23facb2490f889870b9c21c80bd25fe13d40f98b7707fe3d5c319839f02a63fd48e986cd0da655c4261806b0aa2101410f865928121f5c770905487ff3d5c8e9849912e602144be83ff1312372c6e84b7785ce07cc27a80bd08722ddc9f79675060a4caa5bbd62916ed415607685dc9ba3020c3cc8e589b971b34369893912ca396438e8db389a61d946e843ff9eae474c323897323a60ffa5bbcf571fea191c5bb83052d052dde8e9897307ff25e4a01893085cf07cc27a80bd08722ddc1738b830c5a18bc7f3966f173605641d082911dbe1534ab8852b07fe1a4ca9943ff8a9a55c429580830f361c2c352930a85cf201c21c80bd252e0b9c5bb81f32c5210e405e92971b96481c6e58439017a4a5c27a92ff0a9a15e43148db307fe4d442ee964d0302436c3f14dcb887202f494b81f309ea4bfc35286d106725624a7e964d0a9a18a464493511b96436a173cb7703e613d405e86cd0da640b431983a10e1a1e1c1734b7783e613d405e84391c362ddc407905517063f9c041808504ba320cb14879aa0ab10e40f9962916ee10e405e8e1b20aa44ec903d1d3261544ee31483ad060e4c2a82acb77087202f470d81f309ea4bfc35286d106725914a7e854d0c520eb41d7830704ba098c040806d0136481c8888f5296ef10e405e8e1b03e60b9c3f2878710550b9e0f986cd017a1b4c81691d3127224c424c92ff12be08145ee8947114a24fc5f384f52b2a191c4bc88170eca08ac1a5823f05864bba0f9c1f309ea02f497f843909320b9ca64929716ee4154b388db323a6) (ReplayFast.packedGroup 6 0x440605e8ed3010a020c3cd870b04ba3f9a769c52d092e1c242bf95d29d3b473413281f50a561c2c15e879a8b1f04a42c78b2f0dba410498746a7964a2cac3b3868129ba27bc52e8985131630044ab8971171a364471c8e9d0de2405c36281750a764b6a2c7c1290c1a55e42c793c10cee44043239681134a268c4d38d3b12ae25c435389e7144a2c9c5968b21262e5a2461d8717013e1bbc37887a50ab614dc23e851703b23b4a353c6470d4e55e46218347190e2cda64fcc9f10314406abc8b8322014f062c781292af20e0430693c10c8e5a044d289a3134e34ec4ab89712a162a445938b2d16425a2481887170d0257ac37786f10f4a2ee42ad853708fa210aa85c0bd0d76084cb3385bd0b6e16fca4e80812a15599e17f93e6a783163c05e86bb0426085417f81292d724f043ec85bf2ccd4f065c193c112f55ae636e8213042a5ae4b5dc5bd0b6e16fc89256b9970618bc316815300da14842a58043007a1402b5bcbad0ddd556e2de93c18c5e18b40a9852100d92eb6285862c8b1f04a4abc8bfd0b1e19dc3ef910102b62e0c1d983ad0c8e091c1da9681134a30c47648b27165a2eb45905101a62e1a3c34686772201163e0948bfd0dba02f42c786bb135a556c0ac93c0aab71aec4d68bfd2ab6085c18283b30756054c314968f26a216642ab56b5848e0eaa2c7c12917fa02f42c781590d7626b49e0d68b060a0eca5fed579108e2ff22c7d3c1017a04a436e955b042e0c144d683ab076605ecb47806d042e07944d686dd0f2a163c00a82c108ca19ba2c7c0bd0b1d556e4d695790f2a01ac145829104225a74596955b17fa51d41d5815b0fc225ec5a482330582005ab4ec84707561f8418382331d920b044c58b8d1692005cb4e8fc296932d2404253c1817a1aea83dcc011c713b2e1ee81ef18952ff620395188b1f163c28e8556908f101c7658818825302f442381290d165aa4898938917fa1a2cb5491312712056483d957f2d5941ee20394648253211c34591312d5202f4094907b2d6205640d7957f2d6a0bfc6b790d527815ad60d796ad8d765a2e4d6968b042d4f061f291b3278214943da8556a7430dc49d056238c8e00540098a3b2c4624c2094c8470d1644c4b5486cf017a41ecb58812917fb0bfc35d82132d5904a634596a922625ac435d81590d1607dc4d68b650e1e5ad4292821700da0c14abf93c522de069421581a102522ff2b5ac29104220ec4b59c30712f55ac60098fc0a0f7211c34586cf017a41ec35d821305fe1a2c89896a922fa5ab6b5685bd0b7e0202b56c7e7191141ee423868b22625aa436780bd20f545f600a801722f941ee34586bb2d4a5a8c4c58b8d135a2d94385870f0eca2fac20396ad20f60564b57c7e1076541ee4d6907b2d5b0054009937912622594b55c4d304561b22898c78b22615aa629587890e1141ee0ac968b10cd211e42386cf298d211e83d86470d9e02f4b538846a65710a499556a7ad4a38f2423cae516422c0c3bb884719195a962db85d8a81f5514b51940f130540d61e89034ad4756843f5945306ca2a72a07cbe7281e205a16bc86111660b5a83dd07b2d4316dc05e85d8ad3f4c5c35d821504261e5c290897aad3b36e44b941e383f20bc411281e2ad37149c04256998a4e005ab4bcdf525915a4e59a8f33130630c45f39692ad2b35bc1d882b704d158be41d88aaa0f72e0c367907b0cd616742cb8dd902a601b4b17821523dd2ff657a8a9115ca2aa453b834b05da08ac5fe564197aa01b283dcb830d9e02f4b20956305fe531c05e907b2ccf4c5c3f186bb0b7a084c4bd507b8d9e02f4b33907b0eee27044d28d3b1a0a59d42fd964caccf5a543f186bb0b7a084cb3356958d1a1a3cb33c41312fd558ea6395451e66260c5f38b3518625a4c4c58b8d2a26558c40a96752b56329cb33803914a22b845678aa50022322ab20cb830fae1f643ed86bb0c5a18bc0a99695042a084c03685212c815a564d6968f0756101ca718b350fd6260c6188be72a025a4ea0c8819256227045288a1d13be09ec59153df95262cb456a93df15555a465488b2115a62aa48ba89c0ad1f0a44202562fac5e101ca7194651d8e1fac4c18be710324ac44e09566ad1b257c4bd893127bb0d649ee5641a98e4494b20568b85220ebab44cd1116415a1e2de801702b218d2696ca91163234b455456858f1e20bab41cad307962aa2b3ec41d1dcd59de55d8ac319c62aba094c04d025159d65438aff045650ea22dc80108b559c65978abf2c4a2b4ab37d1b305fe58aab36caf729122c12b35d5791951599600a9508aae3544c69e9570ac9b08ac542562f85c24d44237846b039a0df2ad5d43b0d92134c57055898b2e55d2abec1cd28e14bfe5b682ff050a4bfaab9c78d105d55c656a8ce3164555b638e8accaac73ca41ff554185c24d4414b55338d9a1b4c263551f952a2c9456b8ac3296a54465c78de8a9a32a3c11593f8a8eb4d441d74e9995fe2c0457e8a87153e1c546ea4e91950a2bc45778ac727322a7210dcab1150637a456240bd817a16f42448807043618b21cfcd271525086e10d839f017a122424681f31d2212242de801b28ea511474c54c59df25312a3ad23b091216f400d84af0966022c1728e999d3218caa27c373064d3a6674c81770ce93a462de8e90a477196432e8016a2770bfc3f150f9a9a2)) (q (ReplayFast.packedGroup 6 0x3d9c39c86cf0f3e519486f8b2d15ca2aa455f82ef07822a4434586df0d2e1074aaf88bf1a762c0c2698b89141e2aa455f82ef0782295c4f388190d92268c11c8c0111aa0c5caaa8fdd0ffe05cc2a4918a971322fc5c48bc8aabf235c4d2838f103236b61238daca1bf071c7b387390d9e5194a6590df0d16283c5f554e387820bbc1c750dfad4a5a8a5f5c41d17d5413e34290de9fa708a47e94a0f8eca283a7b3c6cf1ece531a0dbc1b710c53d9e3678f67209d51062db91c09ecf51040e386cf28ca557c4f38a2514ae2c845728abf0eee1a04a718b03191a252c5c68c0112ae269c40b89c90c8e3d9c55f8a57144a279c40087ff0e2615243928ef50c862bd42db8bf50bc218b4071969e9ecf0f0c1e283851ece3bd2aafc6cf28ca5a9aa90ca8d15061ddc6468a86aa0724247ed54af86b229faa32c6ad017951060e386cf0c1a510452e89ef165e2b0c5988b25152a2ab417783c106ca3f143f589851802311c4bb8d8724be3d1c2e48fe90a923f22a20d12d2a414f6e54d92598bfe2a7a5f9cb8d15622aec3bb8c8d156911566dc8a7c838f04a422a874321c22fcc0e3481f8eda207a5f9c1530d4f0bfc8d983b10dfe49620e3c12908aa43840a987450e86071c3898bf302a605843898ec9130a262c4c18c01188e25c45f393df0d4e4f6c52e89ef145a2cc454a8ad728ca2ab459582d10796357c6df8411081e1e9c10085610a82218a9efd35124b21bfc29694750762163c20383052d194f6e0a988050c8e4e5e8f7931782fe19ba353c6a70ffa4f7c894c41315a92fce5938b2f165a2aa43b68bf326a247bc92c86ff0a5651d489484292d612fce5978ad31fd62fcc5a55259a3a618cc3f085bd0b6e0ec41329396a3df3f9c31887e10dfe0ec25a4c17f0ce1201640d88170eda4c32353cb3115ae201455644558d4e071c09486af0d5a1a8c92c8455262e3faca8c445588aa1d7c034854f23a65a948f7445587b60bfc0358067051245fc2c7840708aa10ac21485b7046a312ca8d8b49002d4c5e98b875f0aa6584cabc9440a62f0bfc035936907c60a241a383ab080e584c3f58be910ab55e440c46a7838e04a435686a30d4e215492c517f87ba2ff614483aa90ab1e54389961317fa55e498b875f0a6a153cb5288550c5a191ca689681134a34ec6188ec9164252d45484855a86a18342d187e110aa2c9c5908a9127b62aa242ad5791d8e3b2462189851316260c8bf8c0112ae2e345ac87ff2cea0ed40ba8ca70ca60eac12394af14722a9c42a8aa4a95f0f44a078a51143a2a3442c8e1f181e0bb486f540f8d021bc298bc06b07ba0a3c144858f075651d43f0830502b22d24119969d05825ac292cc1c70db91a9e0e381290d5a1a8c3535095934a268c69d8c012a6e285e87c8b4b28851a9e1c086dd0d4e55e450b875f0aa6557c59a90951885285e1478289052a285a353cb2f16622a54b0186a70fd5285e3ca9613295e2ff4abc8feb075e0eac0ac83052d39071e09486af0e721b3c3a7874d0eb61ef43dd8153142e19ac0e38b6d16a203ac2039502838f4d440a981c7035e10a492c85b70c6643f400b8530a4b3191c98b517f930a262c6008b8d0ffa544a0e3c46b08de071c1be4a1782a645fc92c82ff23665a547298a1707614966323871324b14c5ea079500a4b352bc7f58b350fd60c6c4c28b3115ae49645564feb9fd62cba8bfc7bb262e45fc5b654afa8ca4f7cb499690a62f054c5fa9562a2731f5c89c51df8a62474a880c497010507963678129017a1aec0f28213220210cc216843523be4f245c151dfa95e0dea880c0bd0d760794109821505fe1b3c094910123660f6c09491df076609a4b4b949d0a9618ca8efc15b02b20e84a5786cf04660dec3c78083058214843e0909686f7005c7e08fc324fa25cc4b286811b060dec4c4510185fe5a541d5815b02a609a4a57806d293a020c290931683cb02f435d8129135a440410b81e523bd55ce1768a9b2bce29f20f2c217003226b40f28433085a0e6c9ee82e3283e1e342b887c883cb079418283b302a60564b479623002a198cab956238f1e0b7c1605101935a04a414882110b1e52bc88093dd880e10cc21a93dca95f5a6ca5753dd9f823f0c9ee8a3aa20326b432d9100aacf00541344b998cc62e62a8ec60114654f0657384d316094c5e26f8496a3bf0c141d883ab02a610cc216945900da0b8c3c685930f9144061d587db10593ca63028af88253201c094431b966a3ca4af8831a9f7f08ac6dc82ed171e448a2c7c30723bd0c6eab38aa4825302f4094858f0d164f0498b8fbf1da625e4183815b17060c6cae985252202517c0d793889da716f47695317a62e0c6cae985250c5214b44bd83072a1644068809515a3660eb2a85d45f035e5ac29e0c68b060a47341328e9d0a4a14ac385821100da1e6c0a9945f2afd4c5e98b85bd0b7e25ea98bced3170625ea7dfc58f0d1604a405e8fbf05fe1aec10a82130dba5aec7698fe70636574c29291b32352394c9e49041272d3efe2c7868b02523efc18d95d30a5a4404a2f81af2792005400f876d2c45440618d95d30a5a18a431285252afe5474a8a4fbf8b1e1a2c09480bd1f7e44042de85bf2be614ac315931704ca55fc385945f0f354c5e2de85bf2be614ac041879b25b726b43855101817a04a42c78fbf0d162e0c88082111fcd) (ReplayFast.packedGroup 6 0xdb45308db51b9b5104b0f4db58eee260c5f38d9d233629fa671c7eb13062f9c67145f58c8e28d44dd8777152636d43f583470bea252c68885e9150d17d666b87e10be936d64c2898b130625046008b8d17ce477474a8cd519ea344492089c104fa15140ba90a8974f0d645d34cd7928230049124ba78eee4a8a4aec0bf15161ddc36d83590637205462140ed817e3be43cf80ed0ff20c6c5288a1d13be2c545528a8d225608141b287130fd602f44c28941188e1a7c5d3854715e2127c6da8acf12ba3d1c55d83e1102125761b2873712ba258442e80d31fc6335c18a4db5840a0d943f5898512821a7c24f912b0a8e262c5c68c0b1b6a2634425898317ce311c79487811b9a105c79b4dcd86ca21844ae873700b24c8c1798dcc9e6f478c39b895d12c2218442e811707921132794c20506ca1fac4c289410d3e127c4c58b8d181636d41b287eb13162e3481886c30d8a260c5f38985188620642b4819921423cac7c98030974f2ccc40780c523ad211e0ce884382ee073a18dc0ed0ea60c6a2edc2ed11ed0c6e3bb80ed017e56d4323831b08ab16dc21d431b9e66262c5c68d0513062f9c4e087772b6a3444605898512ae250459a8ef90c1a402422a831b08262a0218dc721055215a47c7841d2256081442140ed817e03b458d8a9328e62aac1b292a281db0c6c05f8ef90db6138c5d385c3108e294458a8aa5151a44ac10283650e261cc43f580bd130a262c4a08c4718162e34a088a071b6a2aec79487650b6e167cacc90e90f9246542ed81cb039a0b7c9e480ec9e531fac4c18be713162e3462186c31032428423b88f9094d2e9e4238c1897131e0479b4b578b3e4b72423c847225922f610291dc908f3b244c58b8d130a255c6008ec71df21ddc62188470c8e374467a871d0bea0ed437887e12d69210e850869f0e3e22a448484772192145c5d348158c8e46522fac957175a2eba18dc0bf0c1a3ccc4c18be713162e344c2895718022504b498ef928ae0c6c20e95f12a26504492091dd102a1c746828d1119aa33d423b854504fa074c5d786f10ad2210c127438993460e2483d41c79b3a0b4488a89a6825301ac9b440cb8eee2aea05fc1c7197a02fc59781c728ca2b5c065868b0e8204a435d8ac303ee0fac45e8aac84733ca457440cb817e2c9459781c728ca032c11c8b89180908e605f823916561d9c56b8a950bea2b0c36e84e30d022cbc5168a5d038e203c1da8a5f0a6a4104b05898b131a25c45c6884b1e364ea46b0939d0aba16342058b568beb02fc59781c728ca04a460287550d5e55545b68af901ca59ea065c0bf15ae08e45958a9505a22cbc1b586dd09c62c943408767145a27bc52e81c7155a36144c5898d12e22e344258f1b0f4e35845b485430aba1c4c38d8129101e2b0c1da931d05de411c820847f1f8a102c2c680cb15f10faea578bd2817f071ca32823907d617d434587410d7602fc593876d15223b6c55f8b270e822b4c4078d9d081a52bc4d59627155102fea3281c70bea1d0434586bb04720fac36e8edb0e821a2c4079041295e26b4a98870b0eca02faa57c2910e821a2c1098a5f0a4a4be2840cab31b3a2b1a2fac23907d658542fa823907d6071ca579081180952beabc880f076a0fc4a878b39966e1faa2fac2392af20fac0e38cbd0be91a8e5a78abc8beb2cd46168b4f2ced0fae11c81c728ca04a438987410d4630143aa86af2af2054c1f58b3905fe555460b90c70762101ca3c824716ba005432c86310a1617d459089c125861bcaa3aca8d1a4e2b3a5aec0890cba37622fad5790bea268c4ab86f3183117d642a85f52d012ce60e38129180a0fac0a982390e8255e43aa871316722d72961c95b134d2d76590868115222c9ca8c94b5080e3fac4a5947512ae4b0a59ccec71d92260c5f39579188621542fac647080e38ec31742399e22071e0e385f515860bd411c8b2f16622cac51689ef14ba1b7454a83590fd62d744c2841b0832300481d8b390ede21848d2904115f24df6321864119b52ce6115835915860bd43f5898316b20d044c58b8d16ba106420d89ef14ba387c36480b3160d283e1dd937c8beb17d411c8b270eda071c55f8b4f134a34ec70f89a712e2268c60088cb165a295c51289e70dba2a44271822b202e4b5436286c90d062c0c26b810502063d6c41b8835058e24548d287a70f5615242c6493b948a284449d49018bf62aca2faca0f038e08e448084e30bea52bc3f58eb728ca2ce4b0555498d5e1d0c8d754af93062f9c5f595c5102a0bd43b6954f151d50c634186c28beb2af453f94af0eda303c3f587d11316260c5c68be716b217d259cc5b7167150968f6856912de34ec688521794fe50c455d490184721b7213cc279215117d65008a3d14fe1db4607822b23fe065c40b868306821b242fa856912013d9e6238c0124be485c5e44a0f838e08e45074b95869e2a72507c6dd2082552211cc1c728ca3d9c345873904722cbc50786bb042a084c97c852500da2e26aaa930e941f2cc456187390d16519455682ef07821aec5978a95155a0d940fb8b9484733d9c39c868b038e519411c86bb042a084c97c852d1712283c4bd4b89a8ca08e47b387390d161aec10a81c704264be42968b890fce509449885bf1b41558e17a954eaaab16dc86fc0eb0bc12e264968a0f8b7e0c0c9f34239838e))) (q (q (ReplayFast.packedGroup 6 0x19b427c96a4accf0d3c67440bf84ca07d2017c02f017e1b5a99bcb2915aa4cdc560562782fa05fc194561f8b3219aaa0dcb0109da2c126a5cdcf100d00be6a5802f017e1b6c5978b0721d20734a944d4b817e00bc58e8679165e4f344c289411a965a94a0d561d8e7a34b2b0acb2f0c162ba2625c305189521be26a886eac270c141d855c58f762d246204bed8d3e2fb46af55b585da19e4102834b1b7256167a2894aaa330adc1d6551385de34caa87c50b0c61393e72793508b0714742c18556a58f0b7c3c592c69a3f18b468f86308b071ebc2c1550b84aa0eaaa81c8c90679537e4059219100e31046e7817b274a2ccaa4fc1cd26a548c69188984a80b4d44214846e9e8b25046238f4511ed4f7e00c80eea79340bc3165397910e16945815329956a0bbc54f4ce395fe274c5228777102e338ca6f5323a6a23f8a794c59d1e514c56a818516a5d3021429852979cc6336a8cbc6932d52441600a878b2b45429e0e68472a0f71a4429689b09d7b1cfc7268153169247ba696c52523992cfe01885250e1d1a9e348852d2d5244c4b43445b82a618d2018c2ff25d201b2017c45b005e1cec01880bf23363af222dc031017e2c6436d8b2d1a5a00c422d8b2d017e00bc38986db1c9a205455f92ad2ce62b4a22dc031165a02fc58c86db1a5a00c4596802f0e262a4405f8b190e7e393439e845b295e2aa49ef8c97167e2b4a22dc0bf16322a4483d81530d4e4f7c22d507b8c8e054c9cb402f806202fc017907b214e3af655f8a9116323af43a98ad29d7b2c843bb8d9d134a22fc4fb8ebca14f466c017507ba43200ba75ed35f155100be01880bf16321b6c596802f1a5b183440a8b210eee295c4f38ce3102e34f4b444b3f967e2d2a5b1c977129500beb50802e87271a4c1828ebc805f0e4c05f86db006200bc5b18af5165a2c6433c8a911606169483d89a512863f644ae8d2ca0f7206c83d841d157d34b65548b190cf2295c51289e7134a268c4a190a7110e300469682f31e2e441283dc59f1e524d4440b881b0eca101c3e4907b252e3f8c16f923b2d652d8e05f803115222c6422dcaa9040a2cb4569968320864ae457a8b2d0cf2295c51289e71606169422d867916c626946388f6496c722fc8cb90a7110e0c6424f82f316c53f068e68e1b1f3b14949a8402f8c8e2a4458c859f1e523e7483d87890f1600bcb584f9d95ea2aa4596867914ae28944f38ad32d06410c58186530caa16947ce845b8c82257459f845a9f3b4ae410286791eca22fc69d9197110e0c6489f849f05e6034c98a4f65933209ec4d7c415135d21b645f827a872702f4b5283928b371e0426b86c2872700c405f8b190cf22a4436d83930b3e166c55f886d0cba1964b58878b2b0921b62cf8f2920f61d949948d4687272bd436f8b2d0cf22a4452b8a2513ce183456992b90726166c55f92ad20164aac39889a51346190c69d805f10b2243c581886d0a36158c3c086c290db19e42d288f705fa0bec41d849f09aa21b22cdc59f1e5246cc9128fc10cba1964b58950b04c61a4c348858f12f50e4e1c9859b1e510e4e5968af50c8e4ae436f8a57144a279c7e08abf081a0eec99186430c82215c7b289a5134634ec89f8f9d07253d962068a57144a308440c87831eca2d0a95ccfd9167e48521c9c94111aa3f6442e8857115e2d0c0c9839325720e42991cabf07761b7c33c8a57144a279c30688012c4a26644c9856d0f06250c4ae8b030caa16945a18d3312120bf417d851b106e3d6c24f886c9f8346cc91282ff1706479ca4f897b0a561a4c1329131076205647e040ed84b65012018c0ed00624c8c3dd93c91c994f7e0a993dea95f16dca08c0eb0bb94f2633a817d1ea54c8eb508030a48f02440498450806303b490c80309f87004c7e1520b8aba1b0a018c0bf201200c4ad0503d98e23bd440d4f8b8c8640f2018c35901da02fc36d859f1e5219e490584e30fd626144c5898312822e345f38c65174e44fc923865d0cb24c8c7c58c4318e2206c018876515ee2b1c79b8fd92792058442b842516854f267269640a6d31e2c16f8429258e11ba018c7eb13162e3433c8ba713062f9c6218c7110361d9420385fb15924de416f92c708de2c14018935d153d4c8e52192558bf62912923c0bf01da1b6c2cf8f2924163e2c9238ac717b641ea923c59f1e52310c3b2907b2c3948968d982ff1fc70eb41d581531fc53e2e8a087ea853f3e2c40c829f055208fa794c73d017a3ca290ac733248d27b634889eca417191c05f91d7a32a1b6a89fc2290f0648a2896c5490d354456049808f214308ac121507b8b3e411c39f8bd4a08f33040364fe384ba01b2794c73d1e513e4e4c6884b130a30041e7921510013cde60089410e6244fc9484ba7807600e436340318cf226144a0895d1fb231944c58b8d1802081478b869f10ae336c42c849f11fe2e9c79f803110753ca629285569e2f0f4c90540ed817e3be40768b1518323c5c54683590fd53c5e4c289411b9b5a946a5c4991a9602f26dac28524a926be90689ae974f002411284d90d8d257625287310d3517d62b2916681db03b4306877712ba2e9c4dd8a350bea205c62189a51a7630c46888ce315261d4c540836d1b9a2982671c8171346255c60089a51286359c8ee8e9519ea2ebc2a2827d02ea158c78b91668beb17d43a98a8119c6) (ReplayFast.packedGroup 6 0x5c969cf96bcae0b0d2c554513985ea2d6e7d08cf887d72d6c54881e50dba0facb828b21157e2c0c8209138a94b03fc8d6c357068144e659394a515e90faeb82946516b62afc0f28b270d1644e43a08cbd0d762b4c1f58aa9076e3b94548513983ca2d6c0178b2d235a1f6489c87910f265ac48c995deae4734ec36451ad96b65c14a32802f23ce2d4c317862d0a4a44e43c996b102ae0534b925139ae462d6c0f2802f0dba46b489c96bd2d615c964bd806d04223d8ab91cb5b165a0794aef550f91962dea46cc2ef0faa21c446c895b1a6e3a6c09a950ead6b034cb5a50dd8206033486e5721885e10c4b58539585ea0eec8f88409272935c616487711ae15c7e10a86baae3b349c54c571b957a29fc6938aaeae332b446f48a8eae132b3c6f48a8c96b700bc0f28b5b2e1245de896939f08761f642df880b105a45dc943857b0c615c5e57e8b01267646ea86bc08921ad5c4e26b8d60adff05ec03656478df2201a896d15d087522b6225844d0536061c45645458a8a44b2b05c679154550d656883b7154d2d6e0f29709286a079436e97052e1241045ad957daafa19ba90bc57b0c592d6e82092172c8e168cb0589852dfe2d6c6008ded1c720e0c59b8cc296b72614b7f8c011bda1c5c8f88b3716b5591e82092172c162614b7f89570c5a142c6f687171d3537b66f69646ae23311c7da5709805e5c443c997050d16079436e91ad2e125194b8b87d92cca5c34b8786bb050a0844b895717805e5c443c9970503ca1b748d6970928ca5994b8b97192e1b438437c970cae3316f42df80810f261a2c35d913304221c3c292806d037e19bab8bc68b0fc65c3c3a28f63050a07a4b89cb650102055c3175665802e004cb325711ae0a5c443459465010e5bb435790e10e8a0534b8791e70c621f842df86ff27da0202b88c02f2e0a079436e91ad28ca5c443ec971321c25c5631781770cdd5c4e34587092dda149429695bd0c5d5c46414802ea35b14ac8d6570f90ce18b2b86c14d0c615c2e0e4866cae13410436e5217a42e2af43b38abaaddb1a2cb7655bdab4656f404157078426020274dc6811d355bfe5808b1f2dfe2a3ab82c1e50dad460e15f843125ee005c00a93790026260449c82f50b4a460ab81cd8324f95c064ed8a4d162e2ae48008accadef06840d58130a97352e43fe880125321c9c1dd8ad0916f22dc169510b802600548858938adeb50e4aeb56738eb25a828ebcbf520560674b3951d5885e10c494151ad8b2a02245b1d41f23aa347a4bacac115ee2c142d289748d4f01a468f437b95ee17f458241e5805e196c01791d716c63c441bd91ad03ca1a2c3c387390d4d46b68eb802f16c63c443c68b9922ba1f5c5a997028d4f46b4353870b2d620994b694b63805e196c1bd8abf23ae1b3c5728a9116c6486465e8b2115a62c0c340912496c70decb7a8af5157e475c3678ae5152251940178b2d1606134c2d296f705ea08acb808ad327ba5ac4b5e87650f0e56ac5b18b20ae030bd46c78de9081219dc34088c916421e1cb7256f7957e1e3441796f716420bd4737c22b0d0225dc73753dd8f1e44e6217882ea24b134c6c7cde9171e33e21bdd1d7005e3c4432d91d7224a00bc36797012e0a07961bd81e50e9a1d6c3d78d8f02a620bc41493dd28b21f6c8d990c686f700bc36787d70d1a1a3c89c8ddf2da610b4009837aae0b00bc8eb86cf224a5c043c68b9922ba1f5cb81c1e50eb6054c31757018d161e1c39c91ad0d4e1c2cb54826522fa5b4e5c18080ad531a2cb545125805e196c0179125105a20bc3da882f0f1a1e3c3ec862f0ce2560e0ce81772b052cce5fa8b330ce255a60ce9426a24b00bc8eb94652dee5bd4ab48431085e5b4c2de85bf1ebe4492b7fc68114355b4e335862d0b3a165cb695569880e1b3cab4898316b2086c2ff96faadfb147403656fba6b24d6a675d64d19d55be651d83c125ed5bde3c387392ddd5bd68eb96f3a8ca5a92b78cbf51666069ca1356ef8d16517cb76c70b22661aeab75c5550bb159de2959676a39f0bd41e091ceadd33934b5456e78eca1b141158a90adcb0eec60088d523e20e3c3898fdeadc717fc56f4a1b93062d644c58b8d130a0d6411582f514355b86203882eadbf0d9450351d7805e196c8eb56dd820a3d6ab6dc015002e24e2b6ccad915b62a6c2d29512adaf2bac6cd8ad8adab0224045878d086e20bab69d6990a615b462cf95808ba7174c34f56cf951637a456656cd8cb65b2e0e58670ad9310cc1c98082ad8f548c3ff56c58b6e18bca1385e0ad870974b5f41f38d2214b40f94dbb8fba056c6dd858ead83196c41456bf8e161f7c1d95623885e588ab5ec4310cca20ba4f6c5bd13d95aee21a9459002e004c4c04b5b955e2d6c54056b9971a25c43b89229053a1e9ab5ac0cd1d655ace0c481b89eab39a47aa56a7ab4a2cca45bc90d116d23be47789c0ad4719e4b514b7196e2202ab51cbbf1d661a6ab4fcff127495a7612e858e9dff3b8c77f569b82b60212b4bc76d0cf22aa451289e7157e10341778d9d134a268c45f8d3b110e235462b8c5d08fe53e41c780af03b20a8c41f88af1be2357ab49c0e71ea55a4654e968d8bf62a7a654cb4f19522aba707c6790eda2efc49f8941178a25b43618e0f0f495a265aa880eaabf10341db82ef2abd59ee28e852109c159de4d8916eace7)) (q (ReplayFast.packedGroup 6 0x2ca43b68b30ab8f2c5c3b68b1ca5274a4c551437b86f629e2aa6c2db0581552639391ceaa232be4a5dd0f7160d383e58d8b312b16383a8adc1f12a4e572c27691ca9a0f34ecb98967488031004b798d069aaf1f948ad4d0788020fac2e986d91a0e355cb39515b9dbe20a486b92869aaf1f942db8e872d4a126405e84b7095a13ec3898763052a0a4c5018d57131224e4498893d125a19e434d835701fe0bd4115915b127d472eb1f8ab89a0f10042e98d072ce546e6ae38b1ca2a355e43b38b249a0f174c36c85b707d65a9405e84b7095a1d8c14a82931aae4c2c1808e870fda46ba200cd0707d61f942e984012c5220a49438c4921ad100668383eb0fca100436894650d1658a441487930f22137c4f69151086e5c34aa686bb0b7e5c1a8a8c7e522be464c00a801326f228cc30089649bdb45445594da1802a52ea683c3eb08021b44a798da107d6100436885d30c1a52c46838ded15b62b8434091ca9bdb55e4a308ded157629fc8dc87171a7631244b7971aa9631b44a16c7d90c5a3b4e33585710a960b926f6d57928c252c46f68aff2cea34f4a164ded9da637b2a58c7171bdb31246f654838c0229caa30cabd163e1a04ba6542d902e206483c9425084224ea7c4c5f915653b4e3408e7312962e346008957134e38e47c486f09b430fac20086d128ca174c769942d1b422c1457390e10c024d4c53c542d87d6174c20086d128ca3b4c6d090e126a64fec1f586d11da651946d090e126a655ec3b68713285a2ac49608df9158a1614b65542d8da24d4ca16876d0da24d4c960841d05ea37e45a780950b0a16244d2866d03962b245409755138e281453385a506ae364a9cfc3731bdf0c046f7535386ea03940e493b69da70fac34586d1009a51943ec87db0fda479c09495490d76084c97c852b0a4a4d4c03680870106589c06f81512386042c0614da18d161aec769821504264be42959353293a368404153538f365bb24a2c4a315d110061f5840115822c6c57b8b050cf225143f288290eca2a4c6248ad5175754446a349458b4a174c5948ac115262514a928b22928b174c59883eb0db25d3ca7244018ba658f43ac80bd17560c244a2840116392eae1f587e52c5220a49cf9287175615dc36c8c7b26a53a2e57c8ae9094652c24a2c5d3061258f477c83eb0db22514ba89460928b0dcc624961f0fb21f6c823935d00ce3a2c193828b08d611cca4181cd038a03bca13801b128958f61f585d32ea62c5c55c963d2e8258fabb0c5f915bd58f62e98b1715720fac36c8a8b2e9e58f28c1d1932306005c00a8013127e007c4b28daf13015d7e2fc8ae2aebb01a403585252e1e347aba9c3eb2ea61f94b148c492eb720a43c99759886e5d5e0d0866e949f293c3fe5755950a283c563575387d6174c36c974f2ea60c261848ac2aea719e40f8975189da5cfaba7c3731892587c3eb87db208e4d74193820f050a0a4c1458b650e161c3c235847326160afc29581c5002547563f28edf10521e448ea574d951e5bd437357418fca3b7c414842f08621e44b6dc0132db55cfe54796f515a223246f4515195e62a148678ac686130c2455e4b3391962de22e9d15107d62ccc61385d30da654022e9d1510ba62bdc1f586cd163619e43698ae715822ccc7948b050b4a5d04b9f9124ae832aacac582ef2e81174e8a885d2940703a41ba8a02ae9734fc1a157498c0229822e9c3eb0da61b342e98adf15de5d1e2fc8afca46b2a1c5648a9f06ba0bbc69c486d939e290c5068a85153a2b1c4fb835d081a21b22e9c3eb0da654fc1f58b330da6174c33c923515b22b6c10d85a52bae232291ac679246a2a1c5228a1115d62b2425182f51b1e37a4a5084cd11921cc44a08c0100422f049068d30a46b19e42fc972e8ba70fac369953f0cf20fac3698f292e7e48d45418ad92db22a6c49f899311760bbc1e082051b0e174c18b5235a02a48d2b31ca852c9a2a74a64966314d54056369804d06ee07340988673238606ac80a574586c634e2ba0cd33127e2f02b9fc679009a0dcc9ae973d246a29a45418ad915b603fc2d282f50456436496a5235a9ae48d457554d78bf2535ab9ec1cd0262470c0d5846caad317e45584a5594aa2a1aa0ac4a3282944e65598af115de2a1454e871d239d2cce59983eb0d9a1b4c8a8913915b62c1457f8aeb15fa5cec25197411d2945462db8bf50cde55a42ee51399df25cfc683913923965674645894b171a25048a897430b4a128cb9e8870ae8710745595741927e2f14b3a573f9df2341c89c973f23972a0c5708ad9156216948e58db8ae7f30f4645573d85ea2ae289cd7372e72032c3bb85a509a644e4546573b960e1ddc57f55479df2322c4a58b8d1282269c40c954709463a5ab9ccae10eee2ba277bcef716395cde578877715f15cd604480690a3a347ab98c8cb1a765cc2892cac115ce2a4c8928ad4ae5b4de400a8013002e25942fc898096670fac3f288290f5e02f459983eb0fca20a43c7876517323b7c36686d32e5a1ed43c793cb086d5cce43887d5171a2344b98cc8b04355cbe5638ad9224a2a12b96c43123aa4de400a8013002e259449c897313025cae269871d257d5ca63c89720ae4f0a2c148846e82770bd433c85a510e21f5478c8b8d094a127c36186c51c3e135c1188b9302762d0a599d6f10f6a2ccab78d6f1105d) (q (ReplayFast.packedGroup 6 0x21b609d9553232a21b455a89d3148a28445648a9f160e10241a4827b11964d6a436c7ef0fae1f6490096d91c5202ecba7886d2bf757ec563574f809a04ac0e4972f8eb61ad4a7e862cadb31f6431749b7a86e5cba436c9b710d9430620690c0a4031f643eb87392eba1ad435b84bf135a2d924dbd6d906a6298a436cc6f10da2acc5618a9724022992436d52310da10242d289b719fa2324623897719a22a924dbca6314f626dc4fa8a3114e645c413d486d939e290c5068af9153a575453580ff10d95d3634587390d6a1adca7e821504264be2ba2c0db06515d067a18b06ae6325dc4d154ef8d0243faa30c8cb110e1a04b84506384262ed25bdd5c922661c3a4bac37513b10ef6a89899283d707ac57b813b16f65cc4a788b1b0cf22b048ca87f7068e0dcc4ba8aab20c62a4c45d83bc96f707ac57b8b050b4a2c6c33c8ac12aa62cc45bd933726db269417a888696f72c148ca94ee90db0bd41a4946083d721b409d8b7b26da2ae458b97310fee2c741b981eaa6db2dec436813b26da5cc4184536d8cf22dec436813b0fee0d1c1b9837718de5cc469c8fcb0faa4db44628a07151d5cc63fb91612c512dee5bd9730ae7f232c17a8e03110e0e3c7ea8fbb04624b52b98c86d2397472c58b4b7b90da04ec5bd8dc1061143061dd82ef287933f617a835319f934e6a1c84ed1f212dee33c886d02761fbcb9f87e509da07c2436d0c1068e21b45bd919506e60ddc91a8c6f1a72522455a4d398cf2522456d8a9f1a722a1a993c13b0fdd2dee860886d068e2dec55c8aaf0cf25c741ba9195152e31bc53f932715615c7655a971b8bfa29925bdd0c110da0d1c5bd89db143229345668afd081248d41ba919515462a2c56f8de909a6232c6c7827b1df2309c58e523595fa17f45384b7ba18221b433c8b7b15920eecb8d8375232a48d456d571b94da46543038ada96f719e443685a516f60dd463788f7119246542fc821a96f74654a44486d95de21b48ca837306ee31bc56c966315d521b6559886d232a2dea436caef15660dd44369139184e2be25bdc60d16f55c36ba28a86ae0f19e446488cd119623dc5c689a50b5e16c42cd8c591bfa2d1ab6cc349069a299a5bdc9cf14862bbc5638a6b2baa2b64575867907760bd41a98b7b1192250460088d51a023034376cfdd0dda0e42b18cac92bf717f4533558da1fe2d32aa9c13b1b81543617a90d91bd15286443827aa8c309ec46592a0a87b0d7c0688fad9f5a09ea983c4a31a1d4a162d2927fa016499677189a2a3270a4403640ef816a05e4077518395662bbc57586792e5d430609d87f69a730f0469c4f4186e61fda5afca9d16be2a7a68fca8f157a2c5c5538ad11e825c62662caa30e2a2a9265dd71d14f91a9e4058cc514bd04ee09d86a71016201c14a8cbb262e0fea65dc80b19760fcc5ce85532bf6347a704c07f16391a9e09d880b100e297c2a785532bf61a9a6abc5f916012f3638a8bcc989f1c5469390c1177d174e55c8a7f1eba2aba200c2d1189d0fae77a8818827704eca3296a50ba60fac09d86d11c12100463796290fca20a43b284072326355ca30918f22be54341a5918323af59d45c7935aa3070d2c8eb85fd230629a28ebcad914d62bc42699306a3270fac36887e5105251943c884df13da58a43f288290f220afcbac87e52326457c8ead379002a554a8c7ca5515062a1c7d08a8ca30716942fe84d3251e29ca4cbc9972309456e84980132879382609d94652d4a3822823c5fd14f13f2e6378a97297e2ab2704c5d308020fac704813a9f431a045fb4e098da254c4aab8b5f2ad21b4468ec07f2a012d7e2fc8a9a827704ec8eb813b0b6e5a94815902d1fe904ee2008c6f22b6174c1f58b5f02762b045948b1b15ee2a4c5828aab0b4a0d2c1158d1d23aa2b547a0918e9a3b42fc591413b87d631bc09d8b1715de2a2c57e85a5228a2c54ba091ca82770fac94e8c6f0fca34743938fa11dbe20a420387651c121c9c33c8fcb0b4a3c644438d3311ee587c01488d7133224fc4a59047183e2e9c136958d0782321464b8803146a190c09d813f1d653f2e54f91cf150d3e865598a9d239e2a1268ec6790fca2af468e974c96bf53cc2e9840118de456c1f587e516be2c5c5778adf15fa134c2d2928f162a5d04bad962896bf456c1f587e50802174c7e58fa10e4e2d7c55a8ab31562128c68e92a496bf19e4b6c95230e4e31bc4e78a43141a2a745638ad9169a0d249ca8999294242dc93280a302ca126c2508b5e9f431f9468e8fa09f97174c8ad83eb0fca20a476f8431085e460c2bd85772d9a347a704d631250a1c9c7048a7f155e3f2c54b4e09a4fe1694a9187270cf25b1c7048999128634ec4438c1f0d8a0bbc11b8a7ca50b19e455e9439151e2a9c56882ef25095bb600989389f4319e455e8b0128722b8c5538d9b05de3e8293fca9f05de49fab18caf32c622acab6cc7270cf25b1c4cc8993128636bcb6c536da6da0c22831cac113d628a452d8b2916362bdc5498b31160a562cae582ef0cf2169477187d51a66252c4d188c5127e44fc2cd8fa720c63bd466d88210caa2182b39d74715bd456e20085d322b619bc0e6967315822c6c57b8a93160a2aacae586790b4a08ac771894b245159ce184963d26db4db458e8a952c7f5524556563daa4e2caa745ce8b163907ae27681eaab97) (ReplayFast.packedGroup 6 0x5bbe64b8a8ea51310bc944569786ee0f5aaafc013002e557ab19d63313ed49969328700aafb004c00b801512c9557e00a89809ddf0d246af831303fe3bba942c76715e13e9e56a8b05250a2cc246cc0652afa23626d6c4670f9923660328dad11b219e4340955f163123666d6806515a62afc1778b0315ea169446c8b191e223e9caafcf0f16413f364d18d9c9f4f2c9c55f86df0ece45dc4438b2f134a367246ccdad00ca2b4c5818af50b4a3e9c46c8b211f9a2cbcb8e87930f225ac4a38927b838619ba7e6cb27157e0edc185969691b32c9c55f86df0e2a45dc46c840d165d3e9e2fc919515c936b603297510d022c8433c8b190d0a1a0c55f8b2d15a62c0c57a85a5027636b4593955f1f9a05840698643241a43844cc891d117e175493d8fa6aabf0bbc81d8999117e5d927e6cb2d076e0bbc51289e70c1a3f343208cd31332264c45f88cb11a65bbcaaf92a0addf2264bac883aaabf220c4558fd52bc53f361db82ef144a295c4f3860d2eb6210466d88bb110a229c5ac88d32bc63f549504dad80ca5d443408b210cf22c6434286830cee2cb455f8ad3076e0bbc57a8a2514ae279c09d87392dde5da4597955f117e36b432086432eb536b620696251b5a3f32bb4c73900ca2afc09d96ef165e557c45f82ef2ecb2e44548575b99b6216441a88992eb30334189831706ba082ab77c7390f0e20bc3e187092dde167ca7e575180ca2afc5968ad3076e0bbc5818af50b4a34cc4c988bb181a173c189835d15213bfe3b68efeae9f1cac1038bbeae7f1074b9f543d879650f21c4c7170711469681d91a4838f1da40e34fcd86163f325efc36b17bd025e1f7809681330c1404c53618b4e4d828a8c79f22a14f0e19f810502064f0a691d18d1a4542e604a90b8ab7f005cadf52079026481a008c039002146460499190932f0d244cb55738fa255ca7e6c2ef1f99527e334949ea02b405478242d781260b5a7dfc35d1f7d447e013911e895710a4255569585fe5a52765c3051d9528ae00b8a2aa487099492152b38dfe4aca04bc067012d02661328098a18f0bfc8634075861601d2885c01722150ce62148338aa8301acaa052ff80d64bfaa73c5c329cd528e0d794a2a8ef0c14a3b53a98d024ea2950c2ed25415b263c996c883c71a140f1502385de408aba0c5b70c653aae3498eaaacfb0e04b3e571d8cb644b22fac5390be952ce18594b29fcb1fa47f2536f86024dba979c08b25e5459e29c9166a717209c9c552f185fe4bc28cec19d233945e62449178ae3702440498452ad531dbc5a156078ef608c4a1d535b8146578a032c13b26b60192ae7cef911ed554e3ee85bd176953be5758ac719fa29aaa25c54f0eb94fcea258af8a6b710ec3ec87eea3635c7455950478626544c45d4e259c4a2baa436cb8f0d91019609d886d1e82019267fc5b119fd07ae10991b080cb21b40f5813b1e0a01941bd4b75a08e2c12032c13b1e0a31bc5ba806515d62ad45808a9f14da0f04068834d062622ec5f38b592e8258a4203935a80cb2dd409d8f052aa60194b8d813b1e0a31bca5f8f052e9d019657c8a9d15e65d0c535876d00ca398286ed0dd15f12dd609d8f0518de37048ea8b7515d62ad454f8b0714da10741e080d1069a0c4c45d8b5926b54756782868b0e724014b5486b50b3e43ac9bb4b7582763c14bb2813b1e0a3704ba790dd18de5d6c1e085a502763c1420e8b7514e625dc46491d4a40333e453051d58fee0d1c5bc8a6096eb03441a68b74a1bb31bc4e78a43141a2a74ba18af12e6e29ac1e08e61069a23244658c4711aa25dc4d2909b1792538c2d7882103aa092c3298655168933263b6841d1032268c46a8c01134a0f0466486430c825d62683c01723a921b609d886d15822b54683955316624374ae58d9d134a232c881cde91525437658291952ece4fcc5734d0790da2c146838ad515822aac1db82ef15ee1694514955308120d2486e8b31266e01d44d289ab117e221c4258dc9137220ca683c86d160a07ac09d9195200a2c8c340912490db07ac43695531a0e440c5578ac3157a1db42098819134a232c69d8a7f1b2b08ac1a88d951a8d440e0f5886d2aa6341c8818ac915ae3e045a789a5119634ec540822b19424b52881c13b03d621b4aa98d07240207c43459103068e1fd43ec82f529dd440e20e868b05ea53bc2df85bd2b9e10741dd8d9d258226944d587131196212c35b97190896084c88154ef883a53bcae7c7650eda5b944649718a9df0eecba85201a402573ca30d4ef2af236744d282f528c153be592960705ea53ba683d55302764654ba69767285e26deb1b93fb1cfa439c46595e5136e169473e90e711965184b8487d10eee341a873c40d077623b44cc89a5089647c440c82c30e26439abb3c3750fed5d9653285fd15655d8e54e975b8bfa298aba7d0f715f1573ea1c8f9129ce4544960486d90da554c63795cf138628f45009429155e2b0c54b84132e9d573e30695232b9e2b4456389c7147e2b2454c8ad71f02169420e8b4f199226944d186430c82300446a9759a072497c66d887f114e5cfabaac6b72ea707dc6af55cfaa46573c5538ee514f95d466ce89a311aa3e32ae7c07f2b9d5d3e1a4827b1196221c0089184a4032be45798af12e6e1c5c96048438ce2210c318486d90da07aa802c68b0e721ad435b94fd2009))))) (q (q (q (ReplayFast.packedGroup 6 0x28445648afd16022bfc4d290b105ea250c69d8bd12bd62efc70f82cf223d543e2d2967d26da2082a76d51f16553826032865b0c8e38245838ac92016269446594879bd22a1a704c0650cb6409c323860d0b4a38243e88679159a2c6c58e8a4d13b60eec95592ad081a402c3208643134a268c60088d51fba336c43f88a72e7d460eadc8acc9c13409c032865b0c8e169498a8ad705ea23dc4648e08a04f019432d8647158e2be4813935f100e2bcc389876d21622a12813c0650cba1964aaf865b15f22b1c3238af72b6e4ab43898cb1230516a6032865b0cb2197432389bf14722a7454c8a3b155a0a6420694870fa219e434086852c162a9478785a915562a9c7cc83bb25564ab440e872f0c82190c4d18cdb11aa229c813548780ca196c5568a9f0c8e2a7498ac5a51db149fe65d8aa69db30bd476c51d5905a5ca441450079bd22a4277fc68b200d3b8e36687f68be717cc3634cf39a7659d246cd4b515011bb68928b048b57236423f8af5157e197432c865b2d622cbc01785ab0dda19e43408b19164201fc16f87390f161f12376c65b165e00bc1778b030b4a289452b86470c1a3b8c9cb8d331296268c4ac8999127e1bb465e8b190ea62c9c3b68c5d0b36208426a8fdb12123bc48dd8cf70a2d1bb632d8b2f0cba1964b5885a50c8e2cb43768eff164d1bb61e085a51dc617e457289a31296289452b89e705be167c70587cd0eca1e2c38988211642200c37886410c8609242cd8ef48b5711fc46c865b157e2bd458185a50c8e16ac33c86810d061a1458c8b211e1e2cbc569840d076e0bbc5128a5713ce2cb495692ab2016152432189a5134622fc60088d51fba5d6a2d5cb2f24fe2b4a23fc8d90c8e0c2c32e86590cb611fc3e885ab156a2acc56192f70cf21a04341868515722aec37691d5157a1db440b89a5119617e455886d11e0a1fdc53f8a65068e33ca8eac6cd23a91bb655c8abb1e1e2b045618ab3147a270c500830b155e16a455e876d102e26944d188bf18020f2c5a5920d19a640e42a4975a8b5316a498a45ab8cb6196432e86ed2eb20c2c33c86810b56521ca76950f00fd580633c9672aa1f0c2c7d396730d9a401482a54ed9b5a01faa43c679163a54046bac6d120791bb632d865906161bb44058807052a37cc1fd817f290e19e43408d752721521e7889429a4323be26bacd7521d201fa6bacb1d0e822c9268ec85d115e3eea376c60d0c8e196c376830b0cf21a046ba8d1d262b59cc366900529d9439e2fc8ae09aeb191c32d86590cba35d403f81f09aeb1a0433c867706161b4c3fb8d7521ce4c54389873916464ab456753158da6167c65887cd0d6e00541458216a1cf0d1c33c87d116362b3452689db21ce232c83bc011224535d69c48b1d164a16a639c8cb088ff236432d86590cba191c23f8ab528522b0c97b85a915662ad4ab494291b5a2af43b688171a73269440fc2ed110d16a65618ab3061616a4403880b052a0fec0bf95690e262b0c8748675157a16146ba45a9aad20c2c40f8abd0eda205c2d489a4903f2abc560830b19621c4c5a589990b5331bc443447f91b2196c323860d05de16a4403880b0e260a5440f8cbd1db61d4c1f9944b0a6a15542a98d39290e543c5228b0714222b6c5808afd2e762bfc83b84a3257e24fc78c847f09a22f9c4aa8821262a5c5aa87c5a52ebe17e45708adf295742fc54154878cb219d4a5584630fe61f64a4f863309c2006ca434d3995d62be4b9b86752e8607344108a6b134a0d34a87481f9a72207c03f8f90a07b58043f7481f85de1f5447b88d1134640f4b3e881f2e315b1e1bc87f6a07b2b5c704cde9152934e6405830b100e0a541fd817f0e260bbc788873b1a7243a47048b0715922b6c57e973b081a128c41094c5134938262d288f7134617e45628ae92e72207269ccac715de275454245a985de236432d86590cba191c18585a90b5634e45828b310b4a23dc4d185f915ce36b4ae5959d104136b67d386d3238534e6185865d0cb2196c32385a90b5636b469c903d1c12555c2d285f92a023bfc5714e098da23822932d48915f940f678283c105de0c2c03f8f911812552a69cc2ef1a7234cc47b89931346361c78b925f1cc619043938a2113c6294c81e8b2a9b5b0f0418585a90b563e9c6d692650bf25b1c36686d315bd5b1e8e19488a4cb0bbc5838a6d1d1a2ffc93151c38b3e437602584929f4f07341bb96971f4d36b61e082ef1b5a1b4ca4491c314d936b61e082ef1b5a4de453690dd23875c3456d50dd99620f5c3899265150d36b617785a50bf234cc47b89931346361c78b925f1cc619043898dad15d229044e58a09207936b62cf90e91b5a0f5a2d5d55f15ee54c457585ab15de1b348ea8f0521b916ae34b85ab29b244e60e683771f4f01348e145ab85be1b4c705878b227116a6177860d0dda3e9c5228b0713a628445648b05255610341db86410c86402c4d289a3117e221c60088d50b5616a42e48fdd071e0c5c42c81d51075580602287f6a4cb0d1c6ea4fa78b4a0bbc1858fa7078234cc47b89931176268c2fc96c72c021c4cbb48cb124ca53745958ad70e4e2c74368868b2ea932c6369859f19615da6562900b15d11bb61778ac71486273c57c8af7076e4aac20692ad201615244d18c0111aa1bb2bb2d1330e155d6665e8edb1df15d4657f928926f1) (ReplayFast.packedGroup 6 0x5d5408481b1037e5ee43f085bd07664354040806d03ce50cc2a78e46af731f8c17f8d5cad870224043879b02b25b4cbdc81bf03424384b61806caf7719b42a58b5caf730224b699372af6f202c40393472f6b154c3355505a8d6541458b4d8196562c746c08d7aaf672cac3938b1ca59b2ab455592cd15455ec603480670ec54f5e549822b27ad561654a8b1d1af60d2c10282ed2b09218e4ef8a1d14a2218abd7c9db1432293443157ad8456007cbd5c76d1a8135261a68d48af5308ac5405103a2062b02bd3c1532a3149ce3479272aa3354641d857a58f9a1f0c15a82e2af475e8c56f576baed61c32bd1d739243a2a0ab24d64910315e4ebc98ad4af432bdc58d8ae709465002bcfc71d15493fe61828ff8af3b2c6c5738b23178231e663c8d04a87b0bb4a1e579bae322af2bcccaaf14fe487455c5797958e0d4c53557958db21fd2bc9cb2315563efc54957918826545abc7cc3b159d545ea8b8d10af1b500cbc5961d2af23be490389a32f1a00844d5884b0826491c4d38971134a22fc4a194d10e2a32ec693869d1d1e0bb47b589f91d655e3690e8a8caf170d241a88a7caf132a6454095b5159d33166628aa699d30d2467452f1860e0c144b992f1126225e47df897ea8072a04a018aceaf0f35ac4025785852a1012bc1c555098d5e065b88806aeff1a2cb2297790c655df63ec87f09a83350440c5011a0222002bbdcdb507555dd629594ad0c655b4ebba96d2aef3054c87056d38d161d0c29296d3295a574abbbc37713b15dd63a18d2cad0f1f94b435505959a2a2c58d950516295dce17c883a873f2b541cf8b28ac3b515c58e53bf85fe1a4c1329771277e1e2400a8159076258748d94dbb82b61f746dd976b0c695dc63c58263277d5dbe6da82190522163abb6d4e516615dae29291b297432e843b157698e9a3812b76c7672dd95d56347868d2ea95d7e034975eaec31adc35c85552cde5d7e033875eaeb316fc2de9755803e25cc4be8931297a25fa05fc68b05fe084c05f574d85fe2e0c0ad8ea32d2a0c84061573f80ce08545db5729a36601b40a99694ae2f474c4bc494f89a6253c76b570d95ae2cc45958b25152a53748a896eda96a252469356e9a96a2982b72c3752d915b4e34587430a4a5912b64c2ff236646d4194821501ca01b2828c68b05fe084c1328e9d0e8a1d0c0184dd9a0a21af260bc3e711be30143aa875702a600c460b90c704be10f40d780891bb15aee35d80bd0d6d5a1e2618b990cca4de2a43cf7f031a521c93e543189aa50c277fc6cd1dfd59ce0a983b2a0ef0bb41a49077204d1996332962f886a20b2ab4d62f049d551e542835d2c9a0bb489152d58fca130c5cc92d52abe199476f50c3a186325aa87c2ed08260d249e142c985921e9a98ac435290d3dfe98a830702b63dfaa43c1592afe521aa50c43328b210d400b96eca90f021c332945d2da55186219843524f951762969686a62b1e4c13196c90d2214b438852d588665aea901cd3b11960bb48b488870b5e16c47ad883b0d861dbc432511f9036205c20390f78eca0e4a813c2ed08260d24a504fcb8d22480a22dc52b08b65ba2771caeb158e2bbcb9b8ad90826551a704c52d04ca0202671c6d10fed09861b98ee28167019432e865918e6196c3238ce314560a646398261016637b6a0d8afc816734742d280b29b5b572c33c92ba81673b6474686790d0a269452689db1516571c46589231a7608ac96a86c9020a02ca130cc731a3a0dcc5838f9116622c74595867905ea1c9c47b8d331e3231243fb8a95129624fc24c87d70fb645142fe8d7b1a8e307c5928a7b09921d940fb89ed012e36c41938b6f01b609844bc4d1dab6e2be2671c0650cb2196c68e80650cb231cc32d83730cba191c3068dad160e2c1457e937919c60b7c3c592c708e64d747948e369b5b019432c87010cb6191ca8093150cf25d8268ec70115de2b6457c8aeb0c8e134c74689a51a76593462c49b78b52019432d8a9f153a34744db85f915361b447828fca936f16a454e8a9f00ca196432e89b69a3b019432d8aad153e16a432c865d1546347455384ed15563b6ca2e4d1d953a2a7c4dbcfa71b5a52222d4c5a9152e2acc55789b7156a17e455886d10bfa5d9c53249b780ca196c5618ab30cb22ae433c89b726be201c55e87130eda445c53f49b7956a2b0418495690e031b4c85845a98b52382435390f70d0226dc0328647204e196c38089a311aa30043e886590cba59f46f6911f148a274c5648b0526f230348f883bb241a3f7414c86411a3a0e3a88fc6470cb61c044d288cb0d021f3c32c85f9223e543ca309103a2062b52a30d67d0c8e1c044d188d51802269449188cb0fa23f74a309486aa1f1b4410d54878d0a1a0c4e38a05147e2b4496a8103106a20ec8d286410c86216296ac7cf25a9518646a8c010fa21f3c33b864723e20eecb72871307221e6c0f995d30d6e04d43128525042a084c036808301be0c0c06180f525ab17dc36092d4a23f518456749b780ca196c32c86cd2ece42c4ba689b7164543de87b80650c8e409c38089a5119637b498a9487159137b66f68af6a1ef019432d86590d9a5d9c858974d136e1bb2858c59f0fee468c249502780ca196c57c8b0703e21b34bb390f69c1316a4032865b0c8e409c704935f100e46643898ef929da55e4b3e950f1042)) (q (ReplayFast.packedGroup 6 0x18942fe895e8c4b1b6478240998c56026432e86470c4a44e4745493d8cba1964314d3792a3a55f2313c37728f9189631596d326a2189417f85a106e60ce410a9371065201b40be84728c4b18ac04c86252da64d44345865d0cb21f643ed977f264653f431484290762005412e97c28c4b18acb6993510d16026402689650c4e189429687e324e60c1c49e95511311189eb6993510d1619648e9977f2ba603c431390e1142f072c0c1496586ee5cf24a7c68b04ba4384387462b8132191c315894f2a024a4c68e946b12ca37b49038a1713460bfc2fe90e712be0dd466b961ca5270264323894f2a0218ac40583e7234f5e349f94e2d8db21fba4a7c62b0132197432c86472f0228ac68e826329e253a46f6929305fe17f44af837525d21f5c4a791b3006246d414991a6929f0bfc0358525167e1c4438980631c5a253a974c0990c8e18acbc08d1d29e253a49498ded0bfa31ec4af52939a3a20146f689a50b4a250c94982ed2c02221a315c0990c8e47a431589652a0255e440289a5134e34ec4b894d121f259d487387171a4e498e542918f8bf22a0a873d0e715e118ae31587db0fb21f5c8f480990cba191cb69977f29fa18a4be2843d28be546438983b5129e5402828c8bb1abd253e40289a318021ffca79462ba3d2026432e8647129e18ac745d4d927f655e4b408c5f934a34eca449674942f5a044d289a31a76300450b462bada618ac17f9051244a3224a4e843c929f47a404c8647129e54044b2920729a2269469d90f918f6268c60089a51a76510cb2f91751519253e04c865d1e1e5b4cb72862b929e32247fc977f060e14b4315494f8b7a16fc31386250c562ecc031957e81335edc62f8d1d129e3a2c04c9089291237b262fd42d18bd3e86bdf86b50a9e01b2723c37726cd317e04c894f1706391c203842b085242248c785a318be4e7c7d0518f970649cc31696992a35391e5c18099129e1e54bdb918f24e618b4723850b0cee1a344b9897d003e25e449887670e2e36e4921d3ab0ddd463e5c19089021238542d187e118be5f240778fa106e64dba7d0cfa1212b2c94b348aac9f4355e4b1d82ed1f422baca1b8bf715b13e86176918f212a2c0458f8fa115c54256176914520a9317e2de8c5e9c8f2e0c93987e30c5e18b49f7823305fe05640a983a91c8e01b4974954d2d31391e035854f16e5253ebdb894f1a3a53c404c8b8323ce4c2c3498e47085610a4515852b2be62ecc38987650aee378433881cd1d3b257c2fe8dec9c8f2e0c8f3930b060a4c8cbda8fc092ff0bb4931495f94ea13b4538494fada6149c29592d28a4f479c5c1868b2be65de43184099af6e391c29387d9129e3474a78809928d63be47459579169221544d189570c5a142c3778b1f09da2c5204cc7db0fb21f5c5c1862d27d63f9ca328015013246a41488e9c929f2e0cbdb8e470a4e1f5c3ec87db12be18b44bf9095129e2c1c7c88ae916562c949f18aaca12b00743eb821329622ed24a7d4fd0a1625944a79243212a215438987fb134a1aecbe588bf1a7607dc6af9442a48755e498695f10d021c5c377895912b634ec4cd8a1692ff5edc2938e470fae1f643ed895f12fe5e428f2c2152cdd253e4b2894f10aa4c34af897c11b2125fe3ec87d727de556ca5897be92cb2c145988ae715aa4794591495f92be10f4a2f87451fcd257eb698b831fc648948f3862b2afe054c870968f203918ae4af898112fa259400f88e7006626244bf892712f21db426985a50826409c0088df68a4f391cbdb85271a3a53c4315946b1d162d2442a89a51a7643e4bd1961d09465312315cd1d29e254dc3ee87e10b7a16fc98582652aa6018c21e8711248618aca8c55538b7e16f43ee957f0726386c3158765076a57cc3898de10ffe264c5f3881916934c342098b48aa6f3fe45c19465a3ce4c2a6f0cb0715d24a9c58e4b4989da2b324a7c9a5134634ec60090f92a6e334ca2145918b4a2fda293d7b71692391c5c185270fba168c2c88407129e10f4a3c82131bc255e4bc99095103254b44d287171196277c50e8a51159e41dc5525095aaf2425440c494f8b7a168c4b98965003e26244bc9151129d164629385bd09ba1f845c18b490f2a391cbdb97912f92054c31594650756096412f806d002a1644aba54658b7a1f741da9465080a5a3cbc2806b20395196109955328ca468438995712c855f2e5688acf2f8238e2ab8d5712f821ffabe4c63121aa0ecca7e825f03ce00548d0851d0ebd149e5a492730c5a2e0cbc885270a424b4abc8c97312ca26244bf897923cb134cbc84b498d162e0c8f391e51692054c31590e12be52d268f287e12da6479c25f868b1c8e18c429582e52f8a10f4a2f951916924382be3c11708995f16345957f244a43541d997c38dfe2dca8f2d1e717061a2c9f5862f1fce49cc64483a90e8a4792723c1592db2391abdfc6b905261ad2723d7b702b2391c68e94f12f7e3be474595792f82525c1da8b83286618bc5ae85210b461f840348081075a0ec40f384072c5620644d28943110e0bb494957c19332264c69d8be72cd643e2bddc1592f7650cabdfce470112021c3cd96c32f7b51740ac8b83289218bca518e090fc2490c1d857b985da0d2480856c3a8ba05645c1957f01015176043808928b9391e93d81592d86391c0d097bb2891391ebdb81591706) (ReplayFast.packedGroup 6 0x343e18283aa98bf16749a8875b0f7e072c0a99111030509ae3668ddd04d61ada3ddc7c30c571d6c263c1cb0ce903ce04c919b0c56317c07982ff098e1e2c15c82bf07560ed468744c7813218ac0798c5f2336131c15982b71c7639fc7cf859d0f7646cc018956f03ee4404a80945725963b8c2fc9650a2033be457b8b31152608acbce4f9f8132466c62f80f30c56131c15b82b31c7639fc9c687131f3e19ac323950128ae4b2c77184a321cf53144d2945a9f3f2cc4a39939e9cff5dc49df8f290d2246cc2c780829c7738dc3e291b30062163c03394f0898f022c26f89ed076a131c86d8d0fa9e6343c57c8ae9163a4c1c5924d0fa8ae4b2c77184a32ca2343c87344c793da46cc2ce9767098d27b617f8d6f0756054c0ad8db52c55131e04584df0f961f0c1578e3b213242ba079cc5f0132466c315838101e61d943c597a127563e7a079cc5f0132466c31583810f3e27b43238e7f080e0acc15d82b72f423e7c079881b134a268c4a188cb1802323c26391df2202505c96551018532021c04595a30e162d9433b87d701061fcc2c7834706f20ed40879100a3bf2b1caa38a9ca203388c40d89a3180220042a489ab109626944658943296251f45e086430e6653a4923844b089a215c44688b503720b540c482370685131e7cf808b09be1c4c3ff83b5291a163c26392cb282a3b8a263cf29098e4a4a079c38123365e84323804d0f961f1433487132d8e1fbc3ed80f30b1e3d961da8e239c46206a73fc9ed0c8e317c04584df009a02648cd862b07023d94334859d2202022cb6387ef0fb64adc079801b23bd03ce73f812b1c5203cc0c09518a56f1f6c3eb826318e93d964f6864718be022c26f8099233618ac1c08f652203436cbd08f9f25963b8ca2d94171349436e1318f291c7654ccb5f815b21b53d963e587c3055e0b7471d90990ec25e142a785550756163c3ef87e1060a440271dc73d1c9a131c0a993b121b527b662f8099233618ac1c08e3b2a36101cbd08f9f29c251143dd89ed25963b8ca2b9417256e5e2447689a50e661c74398978b248e30844ef8a1d1eca2a924f6c08b09be021cad189ed1706020aa70cf9f080e4e343898ebd29c1546e71d8c5f0116137c04c919b0c560e045c1866b0f821674a2290db2f423e7c9658ee328ae505449f9651178a3be40458989058208cc00e85310c5a168cab98d32a82f250c69d9415282538ee62f808b09be02648cd862b07025e847cf866b0b3a131c71d840705660aec3e28713282e538696592b71dc5505e39f92930b7e3f9a95bcef928fa128ca0b9789134a26645a592b710314a4e043808b13da1cfc041821f0d2651da71dc66b0b3a466c4c48e3b02a601b416e87c505825e140f78232a1b70e4c4f6808298bf02649498c5f21b61ed433550db8132436c9498c5f0cd616742cb87bb285a10f4009927d002e00549bc957d2712489420994e112e553c6149966ea1b702649498c5f21b653c43da93cb087953c686d9293087a068433980992526317c86d843d0b3a1eeca1654e98bf22b22a3ecafd159a276c50c8a4d28fa2a8aa58cadb141229044e58ac5153651f62d29026a85b05645c1943316ba18bc70487dd0e154eae9658ee328ae505449f8bc50bf259d286dc09921b64eaa9f9d5f1082655b29f1d26f14753e7e57c8ae915ae2c745568a9507965e2c1768f9ea7574eac2cb972ca7574a4c335526f9f8649f400b926e974b39245d2801d002a4d9e26e9588a1b702648cd92931706056493d8379021206c40df90db0fe54b2ebd18ac4a527196432e972c98bf18ac04c919b2526317c21e808902b24b2c3ce945d277e528a965c2ff270616748d983b125960a248f7876098bf0264949976705fe18ac8cd8b8326ce4eac97486290b2e317a9d5c2ff1c6e1f148d992250ec24264149962aa73f2c1457b8b1b254e2b9a949c0990c561fbc3ec9293087a056431752938fb64a4c9b3c2e305060a341d5529397064a4c3b292e9207e4e247e1927d243a5b6a974c0892d861e72949d3830f8a165cb6c815902a63f0c93e8017002a4e2451d8e4d24df3efc4b94e8ba6f25224aaf4e719d3e378271dc9892d5e18ba657c045155918ae04c86cd0c56196432e8e3b0c5224f4657806305660adc63087c50e9e00c2657ce7102a603bc3ad92ff00da16746578c609ce30bfc6b783b323660abc6304e3b8c56197432c80990d9a5d9c3f790050fae1f64b968e3b00c60acc63087c50eb6054c31994fd0a6200747934e3b8fb61f5c8cd8e3b02a62edcb47926e9c771f6c3ec87d70766097c31994fd1e4d37be3ed87ee98bf19c442381cf0c5e05fc71d462b8c5602624c4cb8304be0954aad8082927b1b34b63462b8d9a1fbc3eb87d92db2054cb97426b891a12fa04cc7e9013211fc2d489b704d602cc639843f95722b0c55e84ed158109ae3f4847f0b5226dc1b980650cba19643238cbd227237bca6c843f2a0255e449e93f704d618ac161898908d518aea80948916022bfc38b95ea84d75364a8095790f2a08cc1da83ed04d618ac16182c11313101c62f88208c575404a448b0115fe1c5c878443f8d1618ac21f89890566517c23981cb21c12626345846d08d6072c15a82af21c21c2a21fc43f0f3639c4235462b8d164d741f685250e864be2312c2db280902663158e6901323474a7894e91bda))) (q (q (ReplayFast.packedGroup 6 0x5b941ba806900d6166425c81eb05d23e8435a84ff046618b43898ea10c8e48ec40b82c11346091c4ab8b75281e2c7a5bad579102e268c4d3897112ae503ca3a4b5f8da20bfc4ba89d90f6e00642df815b21aa5d323dbd1e905fe5d543f1975904265d822c8cb3116522b545498b232cd634f4a5a4527ada64892270cb3116362ca456a8a93179a2c8a26ecb751d3a52ea22dd45f2ac210f432e8fe6843f2d2471140f3870203cc20384e10a4e087c683845b27fd087e405880709ba0fa49a3839b0a9e087c31987dd28f25272293c0f309c2101c1c097811a3a341c9ff8ded0b4a2e6c29387b70b223e647c08b4b05da266446588870cf22d7a3dbc71328be19dca3e95b90e4e294c51089e3204e2a9a293c647087a02243cd97bc89c303cc20380990da247a46838d0f0a4e21544d289a32a5a31dc4658c01087a477c04582b71a261ffc1da858f2eaa1edc00e947909c2317c108815300da166425c84fe9a274bac38b94e713be28745289077159d343e5958ad7155a2a544c4c3cb05a208ac4cb45278d16101c29382bf056e517c38887130e8a4384296815318be0ed471187ff0c8e26644c98fe7117e2f9ca4e881928f23e64ba98f808a4f5b4c3458407087a08d4044865d02b251743cd89890e261d14b87852723de528c3f086ff076a07d43ff81f71332264c45f8be710323e646af8f809a0f2cc456a8aab1526572cbc58ced85da32ee1158d4098ef19740d097ba98bf54642c783050105262632e942c8f5f4154578445ba8d655e422d85919032268c4d38c0112e21ffca4695b9079649fa22dcb1b16522b5455590c3152503ce2c880f30702262468e976d27fe2d246f685a51736191c22d87ae97375db440289a52a5a232c2768b5f959a276c50c8a4d20ee2a8a22dcb8308b6386ca32445b9706479c5cd808308b61a4c7568392931303ccbdb880b100e5e0432383b50e26469c56b8b1d155a2a54bc58d1289b7165426d96992ae91646079838109ba347411a976d27fe2d246f685a50b221ebe77c946b2af221544d289a72a5a221c4b882ed197516461308a2b0cb22e0c2c883051c360994349845b03e9164632c946489bb5edcbc086590cba28ec9c48015002649ba079c0990da203ccb6342618cba5b0a079d1e901321b440798261011613742c8801b060e056ca8c90d50766101403485310f5d1646baa87b7060a097c1d583b308b6054cbc286b689bb022c345826309ba0af42c887b712cb0c1c63b45918b22386a3dbcf27095e020a26ec2630d1631d418384dc8b230c1422d947689bb098c34583930e223c9c244808284c31b448f480f3046a09847bc86590fb22e0c26e93eb04c11376baa85910f6e1eec25784b90d66137404247bb8d723c9c4d68d0e8f6f1ad435b84af135a4bc41d545918b221ae435a975f2d1d164625784b925e2021422d86b709bb312c3af445b935a59ccb474261802e005451d938900263f0c93e8349003e104c176810984565eaa079c65d2d86070cbdd40998fd20264079847f0b5226dc13080b32a7d03ce04c80f302120bfc2d083db06e60ca422d84dd01de36d41d844dd809a259222dc37308b610ac1ed85a124d244e410982150fb203bcb4a863329fa3bfa22dc3db16a211b40e680ee821303cc04c919b07020424215842908b60134bd08e3b1d161eec6f785970b221e2475e84dd0b05164677c89890b221ddc82a445b8d9a44e468385970cb2160c2bd845b1cca1d6c0e587b08b07165c32c87cb04d7117c33841098132466c0798109010e3e9c135966d1bde160c3b2878b1df226242c8cef916be3774a0a893f178a322cb3a4583813203cc084826b0116021c7d3919b1bde59b426f82df0b06436c77c85910e26262467687770f6e317c1108c79848e0b023dbcb5f1df21edc6ee8c79282926265838ae9155a134cac247b795fe4a9c58a47af84be0e84acd86328b230b7c3e4859d26a250140e5866900da262470a458385be38dc3e59351280a19a43f78989292909ae16f86cd04d6318415c93511bc1042604c919b01e60e0408487650b060134bd08e3b0f764ba474585970af61e242c887af0f6e02f42ab935108de072c0368ced1c2a091c6f78c5f1ce137be54e82ed1cfd317e77c8c5f16be25646f786f09c2b4bbcaa04def9df21c746eecafd154616941768bf68b2302648cd810901e6160c0268e3b0f764ba474587891df215ec2cb83812f421d9422d8e650e2616446768ddd12b21bc41238de19bde0eaa6eecef91a762e94b6b8de118bf505c5af4ba595fa2b7caf38a8a96bf377454d45919c9e118ca0387f08b071b34802879d0b2e19642bd845b18c239949a88e330eb5116e338862d08ce5df2084c099233603cc135804d18be116c77c8e3b0f762e0c0848e151d1613743899099174a160c9a883ab05d60c1404296992b122d7c2648e7f0b22561273fcaeb15b2598c57745919df2377473f8afd1dee164273fcced0eee4afa6eecae115be56d4541458380d6377226ec59717aa02f4aad867109ba072c2c1806c9c77405432e862688b701347949351264625943ef87e10f76116cb618e8a98bf09ac8cd8f050f762e0c62f81091c2a3a2c2cb87cb0f860b843b08dddaab614749b34c5f8f765b0c74585971d7a1f0a3ddc6590cba3a2a135c6cd0f7616749a88c5f0f8a09ac17089ad042e) (ReplayFast.packedGroup 6 0x38de2db8e15ab2a5b12601d7650d6d27c610a8f628cc71e442958bb30cc5101667f88f680c340ec030913c84bf196c12f89f10b6e18b421695dd0bb1097e2db865b0c5a142c5fa84550166097c5728b21165a2c0c70a8b272b0210146014e158d021d9c38b92431ce5300e2cb8dd32de21e3cac1866e84bf097c4f8c5b71ea653ec2ec425f8cb6101412f94411fc910165fa81590b6e18b4ac0859d0b2e14c4b4c84332d09097eb3c8e1504be2b8c5628a9b1b0a300cb2f425f8b6e196c5fa862d02b2385422a815302b6170c306825f04da2cd43f58985131626346008c47171a212c87c94431696334c1e5965f05da1c8cb8d95c313c6484212fd55b080a01b428e825f13e1385632d84552099383e34782110d6d3826602806d101e0a4435b4e0786c235aa6f7caff15c2579c546425f860a005412f94590755100e236840308e1378670090669bbb592c4c24dd981b2202a6ddcb1b155644ac5494d8b96422c6438e8b2c9ad70f2c7e24d2da6a20eaa689d07d13ed31de17f8b6d07c60a141d84c5f86ba29825fec3cb2f71198e2db866297375234a8246638cc61e4429596770c6a1a44b4d4b758ece381a59fc60115c529567e18ee525ed265606e85de843f2654464418d8e4e381a059d629031a2cfc5cd97810fca2dd452a821f10521e44059421f8cc602ca0c6c7e5167e16dc5cd8ff91efe5e043328b7514aa0bfc3f18e85191219dc10f882b031a521c3b2928300263f0c8859117003d087eb6087650f22087a5cdc7e50cb64c9a354d02d0d521c325bacb3f0cb6309a354d02d0d521c4259fc7e50b6e2cfc33193e496bf299c5648ac513da2a0259fc5b72d4a196c6e9862c801b0034b524a558cb658a48b08bbc93db134c115835701fe459467c49b7955e2af453f8abb15824e6c54b4989ac622b1a4b2c8cb19d1210e96186f68f7735ac40b47b795461e5657e8e6114e11c0678293768d972cac6938a948c53097439f870a89c32cc456a841309c118960348e6c8b5319ec3b484aa8b232b5c7908a9489571bbc961881888ff0bb455140f388263502032c0310cb60194b1487e510521d9488697b701e61fbc36886d308b7098410fc43508665164a3080172db6004c9418fc3003e19e4393911681e700c432d80652f6e1f9441487652c5210d421980f3043e4b545cc8c272d0e55f4a2c80172db6004c941972b12e5087e01880f30fca38b2079c031043e499c079421f8062196c0329629086a10cc3f2910d10520874314857b0aee210a10ec375177903ce018865b00ca196cbdb96290fca44344149355016710d4219840714765164a30801700264a0c7e18989003d0266adc948c80631fa404c803108fe01942d489b70cb20dcc639870119c602cc21f4031813200c407996970da6087c8e140f38062026407982ff0b420f6c1b9833926e2338c23983291b6a073407783b081e700c4734809901e610ac214821d14560ba632c82618b2a19aa10ec4290856101c671834722c21964957923b271200540098fc305da5eb2079c031013239a407982610eb2087432c865d14560ba43ed845b0a4e02f43f684ab26a2155c33a967b293d149e78290dc88b7166433493510c4a5e9c036421d8062026473480f304c21d643ca8b832c3e4d4417487d70fb65b641d5815902a608740368ecb244e4c2c26d8a2a85d300c404c8e6901e60984a3582e884c300c473480f31a3a098422d86591456098c4b28527021a1f6c1d98e291c8e54446f685fd0b1f257c53c45278062026473480f304c2116c32c8a2b04c6149c38982e987021fcc1bb82e88a4f25947e08b652615116e04c80311cd203cc1c08b832c3e4d449918e1b0fb64c2c3f98d8b06ee1c4c174cd1d00960ba474e93fe85d32ca4a0084991c1d03ce01880990da23c143f7804b0fb603cc17486590cba124c2cc866926a211bc1d582af0506559a174c6d10fde1f6c3eb961f26a25b643dd83ab02a612bc4d6806d22fe4072079d6d3264500c604c80310da603cc858821f8cb24652079c09900621b4c3fb859f232a196424996c7024e43a2018c0f3043e00c417493410b225c34b0e95792b720cee276921d151d0ba6079821f006202648f4833b2ebe0ba48d9875f23ca0a242c742e9813203cc10f803106761c4c8f4970d0da2101c2cc84b90a9e13fc8e984c90f6e1f64316864705d10cee8f486d105fe2dd43eb87dd0d1e5d544ba89d902b65d341f182152a323762174c855134a268c4d389231a7625c4abc82e904560cec3658b1e8677349ca0142e9950e295454685f70d960cec4bb4031af0200c4174845b23661d8c033969d29e1116e292943323a6018c21e8bb3056e4c2c348871085d300c417f82e90d261a44985815b1b76196432e8a2b00c60adcbb5951880631a2cb6982e90e8a00c413186ff286610f2174d45f2ac2116c59f843d0b7e3824a19421f81e60bfc17489ed076a0f9c8d983e32eda087cb0e949713262f9cb86966b2b71087ebb6852523a6149c389821f16562b5c58e8a950cf2445c3b2839312f2479c7e592b72475087e5a4821f0ffe191c4c9955b17ce4c2c87b88188a4f14948e98d2d03e64c2a174c0f301321b448f485270f2a2d7c3eb8b751736166425c850900960ba4b864b9b85fe46cc5fe875e96eb1adc35a8213042a12e4b9442e9aaf22d7c3ec87d70da2)) (q (ReplayFast.packedGroup 6 0x196c5ae916b15a52d760f289e714ae02cc57a8b210cca1e7c75e8b2d16062d7417b82f90702289481580b30cca1e7c75e81e516422bd459683811606295c51289e71fe53af632d8ebd22ed40ae38b87671336256ca078971133234eca189607240a55a27f9ce39225a48341e68cdb114e20d426a87670e2e35844a58d3b12ae25bca078bb9288d2d763b386810b4a1c5c2ac8977110e4a7c4a5896d12b2266432186411ce6503c71c91f1234242e41e694ad0f52336c0e888a71771283e0c381631fe519960f28b752d62199455f82f501662c8457a8b030b4a1a044bb894b141e2b4cb7396bc941f283c0f28b752d62199455f82f501662bd458185a5164225dc464865b19fa29dc0e192e52a85283e0f28b752d62199455f82f516ba02cc57a8b030b4a2c84340888713322cb4593972528c507968d391390cb6470c09d81e523ca40ac340933b181e2a1a0f2d1c3205644e455a90f715920794580933b0e2e283c543502ba272196c8e1813b205643748f2c78d0b0620ba86ec5fb0d0202cc579876721b940ae89c865b238643dc059902a96c715dc2bd80890cb62d8a815c7f92daa40aa8e1d1a701662dd432d91c323ca2bac9bc8ac92e4a18147098b5715b547965ba91c30166569c2fd865b0166557cb928e130bfe2d5c56c51d38bf6474a8efd379229e2b228e9d55f229e2b1a8e1d0f722722dd4059865b0ff2110481591c315d62ad41dd82f50812474c4bb85a31d95474e1aa88eb089a06cc30292e515b53b2e32d8ecaa38702cc32d87f9088240ac2fd955f1c2617fc0e192e515b1469e0598c189f3f196c7cf513996ea44e20f2c65b03ca165c5cc878d0f861f2c3ec828f0ce218b431781772df94696391872510b1468632d96b6a2d710b4416882f0fb2485a8b0c247281d44e605986652cca196c89c915d281544e632d935492e7005c009801512e544b6396916aa24f04141a15101a17236fa87cc1b908a141563a7905505161f2287bd0f721953e7e3168f9f0c5d199632d81592db2199287bcb5d08762dd432d80b321ee45dc8939664a1ef5c7475e919b0f313af632d843b105a5c742bd941f0736202a5aec65b087620b40d39449173a2d72745c2d1044e3fcc2284bad8cb65c7421d82bf10592dd632d80b31d162dd45d68af516422c0c55f85a50d020bd444388d721ee2c9c3c793dd22ba20bc56984071d7943de17a914515212eb6059865b1d162dd409d8bad21ee43e49ee9084a1f31fe4815878f105e0acc3e5859f28a543de5758af30f1e20bc15985ff0f96167c56c4bad8166306432d8e8b0ff202cc5ba879f205610bc4178765105a1f6487b8bad129617ecb3a4bad8e2e196c4ab8baca1ef02cc340876521bb303c54250db8fd617ec8024b759d16196c219882d105e1f643ed878f05720eac1da8b7516422c9c38b8e391336256c5d6cbad1d352dd632d8433105e1e3c74580b3211e196c219882f057220b43ed83ab016630641da865b0e2e2dd42c2866a9d17437486d865b1d1645da86ec65b086620b421d90db965a432e0599490a187163416988b9123110ee3ec865b087542664e78a4320022aca83ed523152d419e6188d82a05740ac4e98a45156a2c045649001160940ae2fd902aa0ab1f5cb5d502b939e2bdc5788ac715e61c5c1aa87eb0bfe1d9c781c985131643346008b8d2e2642e206acf0301a90e3617783b7071939ae3ec8e6aa03b40ec9be91a49f1b1dc47c65005869e2a7a7d3c14907293e862d188f69f3f054cb7e4285850a09a25a3d431168d3e3e167871b0f4d3e361189228859b1c6c16687a69e53102455d4f218bf62842772c0db06fd3b8e96f833c9d97235475ec3bb1f193a761da8fc49d171e3c8964e7f8ee248a26f0caaf2a262a6263cc2c318f1055e4058de1100d02ce0ab96d1016539c617087c49c774cd43884e15862629f25a9c8c92491115651c8f8f146902ce32d8bf5016602d47a9415dad9e2ae2059ce150b6e196c31685250166055c820845517ea479c5a98e3b2d4a177424c934f02b939b6a37898512824a44736415d82ba5ac4a139225085a56fc5cb97029c77385432d8bf502ae410422a85b716a6479c0ae80b31c76196c9a78bf49c7728ecb6d96b1250600548858679225624c20aec0870f26057404186931c7539b6b808b1a9cc32a4c3938a8e84bf097c5514c5b98b62c6a0aec0871efe0572723d4b3166a2aa271dc06900ce284c3b1852d2b8138560ab85b70cb618b4b5282611ba5355610991a08f2b10cca85466392ae503a12fd4090f29055e12f8e150f0e198c0ab865b016616dc5fa975d16a6479c6aa88292de25ac43eb95950e7256f271bc42f0f2620ba70ac65b04be16dc331975d16a60b945fa90cb04be196c2db86632eba2d4c17280b302ae11545968bf5026a479c55f96b10f26385434595bd0e2643849ca96cd15a538562db865b0cc65654b78466382ae097c0598f7f0cc6300e98a96b082af196c12f80b30b6e2fd45a991e70c5a14940ab878703ca355441487d71c2a38dc39c95bd18053856314916e82af385412f865b23ce2fd42db8e3b0276391cb8781570e8a383c0404e478cb640ac71dc65b04be16dc5a98bf51efe05648be4e158b6e097c5a9865b0c5a14941728bf52196196c2db8e1504be16dc5a98f7f22f935568f3862d0c5e14940a68e4d1aa9) (q (ReplayFast.packedGroup 6 0x7340e4919d068e24e47e1927d00da1fac00b8015002626144c1894116b22f741028a3b18ee37a449651778932005c00a8013238228ec8be86cf12723f0c1b282052b6145ceb58917d002a005c0098043007a43b28b5cf051e823fc28a0c7d70e8a4b9a7a6c5af0d0e23da5c9c10317261b2436387711e9944e62a8867090eb21d475f50f9809614227a8c2f521f244e42fe8f51150944e67a88a60a1f33d4454350f78fb65452879c4931d8219aa858c6d10b3e42c4671808b06e6468c9c1857f0a0d438e4c785dca1bb144c3bc86eea1b707ccb8b50d5949200fc52e50cb8bb2201c405855507e542de0d68130a13342dc8794f919f22419e01f8be89dcf0ec41d581a700c5383620383ab144d2fa67068be915d5289e773967d144d3b16762953906853a7e74f8b30a0ab2c24588871d1615413673b8afaa05718e464f500788262b2a706cbe91c19401656a8639158d13ee4ba80e906ea178c3fa84fb1405134611584d10ede1b227f9d0d5251a0eb27d6c7fd100214f40b3932492cb3254209896513493e8e24c9290932b16ec4ca4f9fa1c62c4a7bfc729243d3df60328b129eab1c4c9484ee589c65402765c8b114f53af611592489d7307dc18c4e6b840a1c9c85b4e37899a13445a2411385da24fc4a38b59114a2314924824102260c5213bc98f0bb108de5df87a7248a09dc11b95da9c0b446c34387349bcb213417887351bc71a2447b4da187963eb268bc4b70bc533ee693899f169d06de225844d058a06da66ac06d180a381265bc7df0fc2125a60bcb09180713b4586402f807e00ba5f4c5a70b4a2bea5d6cded160d2dd600d810c96e30d9c179927096cb25048ee81ff0e42300433d8cd519ea151418683d311ee216479e8fc896c7201c2a9867496bb15dc2c08672928b03ac4a284bb196e176410989798b7216ec4bc497b86e63ae24a2d3fb009a22de0758375263e04ca458c601160d208e17182af05660eaa332c5a71625196e17f8329236a03ac149806c8b833a4c64e961a8b53170c03245838fc23ec229bc3cb05a2170422544db8796104c669827b22e626721dcc8cb04f50b3e55b925f154104de405880703023012030c061026e0b3c65e8b2c859f04dc03082cf197a5242167d0411eaa413211ec18b03120cfa09bc0610c8e00fc09b8b21165e2cb45938b191a4219ec4d28f55160631cc57a85a5103e2aa209bc0610882191c01f860d047a2cc45918b29026e2c6a11ec0611eaa423c0308f550c8e10ec8048f550882183460c81378ed2348468b867b0e2a310c4d289a3134e57ac4a1895712e21a748dd8bb10f4a08f413b855b22ce0a6c45b40b3849e1bd2030c06101662cb401f8647165e481c4d28d3b11962c843408ad31fd6295c4f395171606166c26a950f1552305c8038abe8167018401f8647026e2cc40598ad4826f191c09b9207134a30c43f586a7166904de01f947b208210ea030c647007e183403089e7144a295c5908b2f164e3fac5698b190ece1c54903951725fa57ac2d489a3134e08c4167856308fa23544ab897117621e9429b8517121e22c4435805f219204dc1dc8e0280c3191c01f806116562b44059d5790165018632380610876481cb0b89a480c300fc32396a509320182230c2d102da43e221dc03f261d079657c894516390186a36806103ca348468b89a51632419c56641e596422b3c059cd8317d24bea030d46d1efa1da459091411b0500fe05980650cb60794230843b00c2196c0f280b30b06136c2d58aa90fb25d743ed87d72e4238dc01f96b0887701842c1843b09b62afc17a8b2d0fb22b4c2048ecb1192401a2c1c0610cb607948ea8829105a1e4c3c396b1086a1994b0c44db80c207947bf8c0280c3079432d806108c31e44735882880c30794030865b09b604ec059908f0f0e20a48ae87d708c25c54afa44618e7e378c3e241b1851e0a54237406183ca02cc2c1865b09b618345ae806112f61f5c3ec87db2eba38dc5b18b7110462dd4a5b970f04da00fc86d8c6f030a1d9436f860d130a262c60088d512e22e3480985fb13a6401454f901d1c3e0f047e28f1710fe229c7d195e2807f196cb8781c51c6e02cc9ae846f08da0a2c141828f08c20dc49f68b65007e03bc0d84b99842a1ada5bac1e50166160c32d860d09b6018471b92d12abd2dc632d860d0166136c2c180611c6e5af4b324b638166136cb10497b8c1a02cc26d858312f6018494491d323bd2d762c190ca92f7160c26d84410166183403045838cb6486421d8bad105a199412b85831db649f22c1c65b233210ec5d6882d080e160c33292f7147636141db898d10964e747e14665ae3a591ca24458396e24c044084257802e3682030c6df2922582484c806105ea095a030c3550fd62634425898316b2261446a8583077610240308de519f63e4c1c7839103b202a4456458384ae426226dc0b31efe4c54b3241e58cb607943328b5d164e1e3441784db0276160c86b44db8cb619940f28b5d164e1e34417840701662bd45cc8ddb0b4a1f643eb859701122c845ba842d1f3e2b4c82a823515224e0c36d822b06a2136c5b182ed15523af4107976f12f53af60358c4b16da46d4772897a96c725dca814b5d8166079457a8b030b4a1994590879f1d7a2cb438b87670d02196c5ae8abf05ea221c4ac91a116c645725aec1e50cca) (ReplayFast.packedGroup 6 0x2caa93fc7fd166146368c689daa4fb1f6c193527188560eaa937c42b002516f62df85bd0101499e3b48b26a48b284452289d3160a2c1c55a8b01148e2bea921c1a708d1489e39e859d0f8548969a8842b08dd487e57a8639161d486e53e8ec704562f8a90bc5411b7d4846557922114fd483e5368adb23df181c57551e58506026a8efd2a3151d47563e7803b006e17da8e9c2f51569470e075806c9fa30bd43d287a70b1238bc9d78fd1168546fe5f38b591d1a17c478051a78c924eba8d0c2f705f220ec28a8ecca33b18f44014eeb8b4e4a7a681c1ff000e340c18881711dd545f601b8039249145de40b82ad103545ce1b883f108d9443e4548837028a578a885c5ad17ed43b63f2909ba29e4a24849c0130cbe4a2a5f7c2050bba1764062849917dd41c69848f78a093204c81e50458f46114a7e1cacb208a2a227b1d1c5153d057646588870cf20572715d28515e535ce86b882b0b0220b26b5cd7319512956045843c9497128c53440858d66178a041c5d90bba15543cb4081810a020c0408012947716b45644a3395b629a42fe8ad8938b38ac57749818c821c8c3fe497da25a215a4a7c315062205c414089c492730d6482449278456239e63887810ad21b22461c98316b208ac1ac898b171a1b143e88341067a065434186c92062302c2ff80ff02063d6c41a90711fa50db60ff8f3d11ed095e310853d0ff9010e1b0827a807b08ac40c8d41006726943e8921a802f0bbc2d6814501f2031c84d885f11850056177920e8027010c519894f04ae004c00a801706da4de401e927d00664e243f28f851b8231ecabe86cd1f8628ec11584d31272316410286791296254c4a088a50d3e13bc9da403d808628cc0098015002e0db401e862680670db44c0804314660dd451d82ed1f860d1c93e84130026005400b894f04ae249c473803327c608ac19e88cb04f648644be4981a4fa010c519894f04ae260400b8015002600f4849812f01d2292c4be921927c5010e4a782570026005400b836d26f2010c01e8601125a55f2525c981002e00540098927007a239c0199093025e03a40628a3b1457104c1a482ed1b41253e4a78a2b2afa0db400b8015002600f43f987e527124de4269876d0c0228cc313927d0826443c6fb494f945655f43cf8981129e1f649bc860114aa28ca4a7ca2b2afa0db44c08017002a004c01e909326f218045198cb906ea28ec7e182ed129e25f40068a4b0b5a201c6028b55127242fc4b94a558bba176409193a72721253e1b68a2b2afa4de43008a3306ea28ec4c0836d145655f40098015002e4de43008a331dc249f41e58fc305a20bb4849803d19721fbc3cf84d30456295471689972de6101c525815f0b5a4a3c4b9968b0d16438435d84bd22f2253c0364a2b8f3e35ac515836d002e00540098f7912723f0c7b192832616442c876836d002e005400989270066493451d91cf21a143b68768a331ec64a0c3cf8d6b14560db47bc8017002a004c985893922164de433c8fc3068e138c473927d045603fc88b87650ede20ac203834322b723244668c0112e24402876c79f1ad628ac1b68f791ec64a0c8858fc3002e00540098939124e00cc770837524fa28ec4ea90d09ec735ac3cf836d1302005400b8013008600f48498931101631dc843934714be0fcc65c83fa945726041b687d926121f94515800d0bba421c33381230cdd35ae3cf836d1302005c00a80131e2624e46b5927d1f862ef45158c73001a3fec51d8a4b12e64de417685ad217d35ae00b801500260db44c08f1312723f0c6b58f5d27113c4e98489d89ad72ef41b6498186da005400b8013008600f4849898126f217e42fe957d146624b400f8d6b0262456c0d981cd24fa019410e8fc305a2292c9c483510c96104c64a8f1308a135ae00a8013002e00f4021836d13024de42fc957d125a007c2fe8a33068e0ddc1ba927d14763f0c17682d11ad61b4449c8205045619e411f8f45113d35ae1b68015002e004c4c093790bfa28cc1ba8a3b05da3f0c1bb927d068e00f402185f92afa4a040328a4b045635d44f0c64b1a8524b636990ec86db0db400a8013002e24b400f96b1007a424c9bc85fb0c06260451985b7149632e44f093890c961db440b89a518621fac1a3834f025e03a451d4cb981ce072409549e1ad6200540098017125a0db49bc85fb1302180c519803d008645f449885b70fc2057c03689e118ee4a0c2f180c501d228ec1a782ed1f8a35ac1da96f924fa10b41d64c7790160a5440349e1802a004c00b801f007a424c24c84bb0bae24e409783470fd633bc4c28973128256fc5aa880692631664741436dad620db400a8013002e24b400f8043007a424c9bc917d0bf6180c4c08a33238228ec4f087eb039a26144c58fc3025625046238b8d018a039c49882ed0a020c542cc81f7040a01b4b6d8f63296a25ca4f0d27d2d624de400a8017002617ec4c0836d05da17740628fc51ad60ed44f04931893212ec49c8205237d0db600a8017002600f48498347126249f41b0836d147628cc097937901d2541a498c015002e004c4988347002a005c009803d21260dbc65c8a32925b5ac400a8017002654248b996b1005e005400b8013008600f4496917d0b3e1402496c92d1466180c9bc492d8932005c00a8013007a424c8bb85d722fa04ac09786cf096e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x52b600680649ab300c45688aa7151e2c7cbc582ed12ee08ac7df86811192252c5958b791ab21b12a51ca7d228a2a92a4aca9905da525215dc2bb0469527e13287e10fba07d4357930aa92b2a048a28ace81e71db4079403d953229f45568f99082600f2a43c2ed09b70d7426d548586ba2d341e58e6b133151f68c18ad4a8eb2a9454c8aa7179a2a8a969d75725a54036475900ca0fb2a9c83e8a7d2c5a2a8a2c7c58f14f543c639783cd21e1317ea3a8a6718be298aa3ad47506c60d7c540547595320da453e546380fe2992969c66f25a6073a5bfca6f14d22dfc53854218f221e4c0095339a84229ca843caf3150a451457850158a264ce25cfc031210e1fca29aca890c962a52018c753202a00c478886d3009a14d45cf50158ea6405401886d31e222bbc56c8a85158e19e457584d31b1e466c5594b9fa6be466c01886d3173e507e5419749150d2e7e01886d328c619e4637941f04562e7c56d8a9b14d203fc1a590d906812e7ea31867918de2e7c531946d93da2a7a5cfc0310da6518c33c8c6f283e08141a58b9f14ca00543a98b5e973f08ac0238b9ea8c700c43698f11289950b63008afca02b00c4369901529514daea318a82a02b50b401886d3009a0ddc3139015035a4daaa32c4091a6950b601886d3285a507c788919b26be5112a16d35f2859518e3038a60a8a7181c531542da336507c7889452a83f50b4a0f8be8a8c32b742d38ad8a8bb2c242d38aeea8532a242d38a84a83f00c4369804d1e221d4ca0f8535940614d2a0fc0310da63c448cd8753285a4ed45648afd15b62a1c55a8de909ce4d7c54f53b58fa61f3c2d68add151227b4537523d95ba18045374a37960e16b4589496bae862be2273c8cd171a302c46489410cf208ac67c8205276a139c5ee4535a85a00c43698f11233631bc29a8adf15b62b7410d85ad0cf2436229ad19b1e2214d45458ab915fa2b3426994291b1d14d68cd8535156a2a7c5649633150d14d678880310da650b4a0f945d23365184269867918de170c0878cf9137628d45448a7f150229f42d684092f160edc0ae8d330faa235c45d88d11a6e25ac188813d146e03141038879247a14d442054619296311ca3085ad15423f0c55b5461971a19e46378870a8bb466ca168be900621b4c7889433288a514e2fc944995fa2ad454f8ac9002a2a1aa22cadf15362ac45418015158950ce5778ab3150a2a7400a8ac6a85b537c032541f80620de436987f30fb2505c6a5c80b1a961772a0bd20f282b5224a6c540b95ba29bc3038aec806300c43f754078112021c3ce473b9596103455b43f592562a7a018c8071882202c0bf8dcf07ea4d7c8cd873b0e263c443ec85dd18de3be43f28031280e2fa43ea88f710e223444a58b7d21d2086c5d2869d0bf25322061c0c30101501e5838a9f15d62a1c57e95b515fd3e6e7cd8aa2a73320ac0d78828a49f10c42374f7595860bbc55646658cca2be270ac41d2999313e7ba8b0882bb31bc0ae496b98de2de470a490d8fca493a101c7151a4e25bc618922127322aa41018aa112d612648624203a732243420a841713fa28e438a8d2712da255c5d891bb0a262d0c4548c4f040607ec127496bad4a0192486c7151a4e25ac5f389c08acb159412788af121a01f432885f4a5a701a496954038862004a9f2c6cf2ed14f8e16f842f08e14efe546871d15154dae0e690e926d5076e34288f703b61b1a525ca4b14d54e6e180939aa0d7156c83552e9821e06e21fcc3f925d1418e69e8d4699ab007434790628eaf1b444ba87d70fb61d5c66a83f926c93d4673e8f5085c70b8c3e353b186020c0c04040df81be02023abc75717314de632f9378a757192c410539f880e39629cdc2ff06064be42448080a6cb0dd49b2537d8d161ce4785409b88da11cc159809a99ab1b4466a53798cc2004a183c30701014dde34586b50d6e2dec4d691790af61c2a2c8cad707961c4c39c90e116562d2c4ce884b0b22101c70d936782f655fa9aac7b50cea068c335478b8f121e2c009486790ce3fd2846d08d0ff9482e3b7920b0f4925f64768999227a48344be4a55811229529a7caa115322ab454f8a9d259f192c31c92cea66b0d2c99a449d906e127442b533585da325c4638b78a64f0bfc1d85325a2562a523d8c78b0f121ec4009531f8782375269ac2f51a691ec60d081af0f614c562d68b04a6171f74983c70b0af61c3a2a7c70b0e22153c29751fd9a72325262ecc1f18aa444a5dcc3cb23f9242e3ee83210bb904be1ba80e9025d02b633c849f094a00a469d85a718ae1db462e8887174e205c0ed89a3134e23d44ab89711cf2186c80980ad0ac620ec455890b0a321c54af58bb119962ee2980c1db0cf218dc31d8237220e4c0434f4237ae9e1cac11b530183b60bb4aed52f795c62b9c2768ade861f250c48e888717820c3c2ea52f187620eac0d3843ca5df1db48bd52e99c022022973c4350866004a96ad3750bba3ec4070c0e101014b0e2ec85dd096e3fc49a883ac9a930bb46a44b83a3ce2e0c04040998796026295fce291fe54abe56b8a951bd22b0a953c2652c254a8e3c1841f10313cb63418f2ca52710c42178012a51f59c45965057a0ae29d27f2cfe529094a363008ae4a5171adc35a8215250b12f403652838cd6466440385530eb94a064c5898312e22f9c3d386a38d46) (ReplayFast.packedGroup 6 0x17ec5968b2f13ce295c55f85ab0eda2aa49608ad30396428c6638817134a268c4d38923180225c42fc912d2076215c48a87a50b1a135c2fb947101ea03941b8812c998f295c4f3803f165e19543298861198e4072851c229152109e6078873904f24126a1f8af282a3054404042798e8200fc07889950c1a43840b0871304f2356657a8ab315ee2be44e78a430fd61db44c290cd18021ff481d93c684f31c4c39c874121c20584306803f132a03c413c4d5783d6037c194427984f23564598959d05ea355a6accd59145a2cbc86a89ef0fd60bd44c2898b1aae30045c6841b08324074430876f219a3d962ae86c89ab30bd420e8d5697d72fac3f54279938628f455f8ac115861fac3b689851316260c621928118022e345f390610ffe44b436482791031355e19e88d1131a1facbd58b2e94072acc5798af912d60bd4bd545bfa8c6298a078c74501e200642df92d500c903c687080f1295e0192078c0f10b6e0192078d0e100ca5a4c7a990e102fa4fac3a1873901e23edc9c84995932a280c0324995932a43840a9803f0cba196400982631ab214b418393c51aae2cbc58385fb1d733d4c57c4d57932a197432c90e102a6004c6ac852d060e098c9e287410c8e355c5968b050bf63d4c57b4d599ab252743194d59aafe4e1c5d94d578e2614b437f830707660ec42038f64940743840a985b70c6614b437f8307278a17724cad0e102a62e0c98b92a6860f0c1418344fb876a3ae20cfc4af010101161599370803f007c57984fb1aae2b8a00fc19f154e2654568801f161a003601f8b2b14a628844f18f53018a28ac0068b28803f067c553899515a20d24176801f2092280c595401f9ab22cac02284fb0db21ab402284b5097a007a737c4d30b5a39ba00fc7e5151e1fcc3068045033e2a9c17684fb15c60b9409181c90bba01b458085a30b76134c00f8e6f163e096c98591792b0d0b9633786750cbe0b926acc995033e2b444098aa706920bb4501cb010c96540c547499589f622de026832b86ee280a022c32b116e2ca427d804d132a01148aa80e70fee1fcc36c87d7180a47a435d94b11011011645b8b29033e2a9c27d80451192311c6ac404595a22a3c1a5822b05da5e6c891804523d238b26acc8b71652067c5538a8f06960bb46ac85df018a0c4c18a9435040a2af48f48b169ab322dc594819f154e2a3c1a582ed0b461f646ac85e3018a039c18983b52d1122de45b9073818a178a45bc19f154e2a3c1a5822b09f60bb445b87e522be2b441e58313118222ec5c68b59230a101c415876527e21b22501c1cd0c4e42dc84448b79442067c55389e314a62cac5158ad106573b84181c7d90bb1067e27d812f81d20dd402688b71ada04bc0cf9073021a280c18184bd21a6464c1955073825e0dd46b6819f132a04324b4d02d1866460438444fb89f625a4586806506ee3c4c58b9441154e16dc8398a8f1e630bb433c834b1e6141ce4b48b0d00ca510455382ed09f60ddc4b48b0d00ca3c4c58b803f1656138c0878a5314422a3c4d1894b1192227c115834b1f7e44fc473819720e525a627d8377088228844b482ed177a2cac5478ce306962c5c5808679040a16b43ea88f71b462314990906f8456227c464894b134608fc0cb913f11ce0b5a7dfc22b069641ba6bbc3db190e0ce49b8847292d313ec4b48d1f8da23c124b4c4fb06ee2ef45958b010c962a9c547822b162e19e49fc8edb165235dc18482ff07b6025c30689691b6a5d1468f4d7785ea10748e28b009a3f0f6c993927102bd25a6851832b157a03a476c85a715e513ee7df8ad1151e4b3c01f87e5161a542458b867912d218e457984fb154e2c041e585ad20a125a65479509162e3efc5689507081e104420392cf007e2c3468f87e504560e046bb8aa706ea0bfc27d8af30b4e25a461583b52ef60c9a4b4c679080e00fc586881314a628844f18999132634ec44388f1245231643b2856b106221ac432864712d246843c24d7786a235daa84d509259d541e7df92cf151e08ac5689507154e0f2c8c288c9188e357c1028b172a131b446e05507843a4b3e547822b15a20d4468f8fbf14a628844f18b2b261a541c36883b9154e0dd44ba96e51e261f5c25c8b0115e6019435a8b0d0e264b3a1dcc3b92309541e4f18a2114a62b447df8a8f16564c3458b94e9154e48743c1822b06a22c04a828b0d28820192a82c679125647144d282f705f2232c69d83432dba3162a74c35105da53a268fd505165608746e086d11a3d54167df8ad1157a0eec0878abd15a210345478a5314425e6c17a83510456350446488cb0f021e0c46a88ed0722283c2264fbf9f7e2c02a81cb2b261a2014a1ccd3f16f13efe5948fbf154e1d5e3ab8b170cf24d0455e8c7b2f361f6446491c12de93efe568830b1f7e50e41768a8f0456540c4bb8b1f1e1e5e0468f550386920bb4464894b22460d046ba85ed18b22c5a7dfd07106162b44547800d1a3e2c342d69781163e35647df87e5165553c62d6867b1b4553a61028e5ea0a30bb41028d3320a1368e1768da2a9cf10b42364d7787960bb46bb4c6d98da0c4272fc27b0796397aa70c3ef08d153362db85d90bba4e9425b8796969353347a940999692026471154df9532104c55654cdad3e5a92a5dcbe7195152de5928aad16562c7485f8a94a9630604148832507f5)) (q (ReplayFast.packedGroup 6 0x412601f95d2a057038c96a4bb986be2ee27d8c68121b9329e2de93ee8b770c04653415f8b723ec2071c5b902bd02060718080829f053c040415582aa020206ec0dd0101036e06d808082b7056c04040b7816e0202060c0c1010102e605c808082bf16ec04040b5816a020204fc09f0101006e00d815e803300640af410d803204327a7c36922253c9e54486391509326e8028aca932b2cc4ae590d3103125e60738cac8b7f192c6b44591860e32222b9c601160909e60bf8177254d067e00f8a74810b1d0409f8573010a1ce43898591033e25e42df89951e4e1c4c39c813f010a1d042b98591033e25e42df86d11e0a338c3f78347261216ac64d82ed02123d3c575863904f104260848a889e9f24ac4d289a3119630048ec8cea9e4f2ab45898a9515f218e4176834b0ffa40845bc4c9b95423e648158a9c8b7f2cc45558a932b963d3a0cfc9790b221b4478286d11936101c2c88573010a1ce47bc819f12d61fdc65785bf0bfa4d320cfc7db21c21d0c34593511c360eb4793814f033d326e2c88979132b1b4498484bb1f6e5ddc025849092f3164487087430e72072c82e45918e8204fc2b980850e8a1ce43899049132a326c51394df21a6428c54a8ad706ba16444bc92d4a1471d042b987130e7204fc042904919364c34803876d08262a04562822b159241ce8bd84d31af9326e6838d0f19363e0454c8a811e9f0bb41a58cba9937343c64d89e31442294c00f8aa7151e317c11583b89937343cbc5803d19362d2a4cad093132a42dc8698f4f200e1db42098ac715022b1480291d90456293c4cc84e52e45412639c85730e82021409f90e10e2641cc82484992126428c85bd0b721a744a459850b7a9be3d3c3b6900708262b1c50289c715023a9c80291d908460bb4115834b1ad24a7c52789990d0a1a0c84f891d119620dc2ea80a124913d3e51689ef14ba2ab45898a9515ae199457c863905da2ff4208809d081e4a7c066876f1e9d428e39c8741010a15cc8709073212604fc38989959a0e26549a78b13152a2b5c57c86392f1614da849c9e31442294c5948b2b003e2a9c53a930d216d412638987390e8202142b990e120e64124368868b1e4e1ae40f481e72146341c84989e31442294c595801f154e29d485bcad1287a2bca849c7390e8202142b990e10e2641cc824868b0da23c9c35c81e903ce424c851c40726ce3832849c7130e721d0409f90491a0e26549a78ad72f161642824d0492c7941ce25d8f13196a0de2824c1f107d657bc3ff89930eda52ea753cacb0b4e2b1a73ed62f002539d63f29289105220b43c894029bf315e48bc4d6ba0e60c4a519c1c905c915ce3f290e10e861ce42b981c91ef20b922b9c08521da1f946ae40858e8a1d0439c80850ae61f8417f830121da087496a8dc10da228cca6b8d59998e2c0269fce7d14ce0d5c540487585a221d2663cb05156a2a1c8678ac88d5f1f944bd84350866424a2b9c08521c21d0c39c85730da21abc172817f02fa0cb2653c21303e925ee3f28edf10561e4c9bc45739b82021226bcec1092506fe73a8e850101021626b81bf05fe1d0cb72804b236604fc3a290e10e821ce438980851406101c7068d6f04c61e5c0a5801316da1acc357857327f6401c4bd8bcf8c96455a4bdca03261a1db440289a3134e30044b889891a4e25ea501c439132a2cc457c8ad716262a5453d8b0701fe08ac73e8639068640843fe49958eda20644d189a7180225c44bd8d27073e2b2c8ec8ac692f72a4c54291d915110216075808516d9135e0df82ff0e8646cc870873906e61684b138044837f43843a184d701d606fc4bd837326ba1f8419786b30bb106fe26b81bf027e43843a08739144e251407587130bc650441f586ad0d661fd48cf8347076a1ffc4cc899311962f9c4ca892b2bc9135e0df8741027e438439c8713179e289c65386d103e20fac26b9353132a18e4bcb8a02994f304c3fa4bcf8e864d741b981bf0e8a438439c8bcf0d5e0cbc0be809a98270d1c1b98a2703e20fac26b8a030c722652501d64d140526565868a89156e2b2c3b68cfa89af1ff464f899911961db4bcd42798eda327a0dfc7db0fb243843a187410e721c4c0df91af0d66437c3ed962704f24d74022c473008a11b213cca2703e20fac26b86470cda161413c85ab803e10e226bc7db283a388c4d183b518024d948d891f1131106fe3ec8741027e438439c87130d160dd41b991a30fda07c4a08843904f21614879866b0cea335475381bf0ccd0fae8818d3f266d09e63b68d6a827f4384078813f20825a4c7f2413f81e21ce4824827901e200fc3a0899521c2058438983eb165a289459789e714ae2afc57a8b030eda169454885ab198e205c4d189a7135230044b8903b0f4e08ec5c6912d0ffa216436486c50b9e50c481888571076135c2f687d1168604fc42f45aba0f20b1c60943eb84f203c43a0899521c2183421d87130b560faca4845ab8eda266c4c9897117ce1e9440b94710b0a191cb8543ebac421c4c3fe876d20760fac2a08df887d705849ac8ca707d617ec52143eb8bf63f2213cc0f1007e1d0439c89950c1a43840b0871304f200e48248d590b562c144e98b07148a2c0c55a87eb0eda26144c58983188630044b88be723da44b481d83ea8b571c4c39c874121c2058401f899501e209e401c90490b4a) (ReplayFast.packedGroup 6 0x1ee42ce92248903013c31f8d7f02ce187c30e84810ace1b8c28c8a1d1f2d4cde3988723162939963e28e650f394c8677c8886a62f0dcc85883d70c0248b2965cdd11cf6012c76287132162180491686d30b3e24b4293857f0f8537463f48dd0a53b493c73d969720a341449164dd1a77e08ac3fc8d8b162a374494e837706ea11fca2b89771d3e00fc82a91858b5a2bf26e8c7f91b164a744a588c91df20ddc1ba8acd1ba23e243b28ef7273e461294ec7f91b1639ec3fc87f30fca3a7c86594569bc70bdc6f151b1a3622c543998862a3631c9438e97ae9f0f46c47c38d8b06b24efa94dd0b10bf6493a940c71d0e6629448cf50b195fe1c7457e4f87a1623e1c865946aa0a34144ba3524f95e21c74577522d95c21c7456f51b1952646c41a58aaaa3632a4c8588f8728d60d646c59697025e53ca8b9c6692cfd42c68588a9306a22b528add53b15ed42c69df90b106a22b32858d3bf0e3a0d4456750518e3a53aa7c4d79f15453e1e7c38a9306ae29e27c3d3bf06ae3b16539871d14e12d869bc882e83bf01945f487e50fb630044ab87ff0ffa3b141da81750eee1a04a07897705ea0bb417c86ef048e09cc0ef83090a762d844eb8a4910ba45644578441049e0a649784b618a7618e428a8a43141a273c5b04ec595e247645854e3f838a493a638d67f26f11b8663887810dc1306e54b8309157e31bcaff434f869e0bb40cb4bed85da0d3c1e98e3f1afd010e2098042947b19449164a018cf2250460088f7183e0c3618687fe935f0f2c61549978d6e260610a8213205522de74380808e03194c60d45c196f21f446a34309932e0c2445b86d11e0a22dc18486d10e02019455b8981116e0c2455785c114fe0d4411586d11b822b0c3b68c95006603ca2e0c309116e1c040328ab715662af401889af158218e44cb8f852d2e2b0c85885c0932f1c048d848b795622ad47c48701940229fc3808abd152e265c56189b7155e28f418483771e2622da4dbc76d1f0d265e53f8701157a08ac1848a3d22be265c55d87671e4a26da4cbcabd155e0b4454b8f0f158257bc4cb840712f528f61849071285d1c0618486cd1b821c0454b8a01861241c455a8ab1025e50aa380c03115820c243668a7f04561c0455a8f0514ca18048388ab08e032b0c4e18a3d14022abc51383b88ba71a34040430986121f942e98ab914fe2fb45f78ac11d8a2abc6248a970e024a72762cbed14ca0c2455a8ec51f0a18045584ec594fe08ac2208ab90ba60c245f68bef15822ef41a38dc113862af436c92992596138c85b897b0ede101c8ad8ec497df1f945cf4bed8ba60c245de8347157229fc33c915f043a2abc54b8c6f25362fb45608bef0b4645ca5f6d5ef20a22fb48a9c5a31f49432eb4b88b68e030d2c1158ab514ca54e430092491562232461b85e58fb23cc2184cab914fe174c55a83090cf217944d287011562134c3008cf914ca252c4a9812f1282229454b929b1f7e13bc34f470186122b0c55c8701102a3a4a380c6d30fee0d1c2cf822b156a270c51e96970e023d04a9c84c9152e31bcb8392488bcb08ac33c8d3b18b217a42f684d30bca432c558888707ae0dcc63750cb84562b0c5578a271d260d44ba5430986122b045618abd0eda174cbcc87571dc22e7a3abc7d92195174e8d88ab515722acc0328ab725022b0c2fc8ab10c96454c55785a70cf247f454b8375262e2b0401885d30ead4c5e1eb8308a50354fc9408ac1262e1f946248c3725394c5e5de8aaf00ca2adc5599281158218e4a9f87e5157219e451e8a01068e30dc55e9299297229fc66792cb05a226644ce84a5093e25ec4a188cb1096101c5df816d16f20be469852cb955e2aec3b38ab90e2a42dc53f528195722acc0328ab70b4e45ce33c8f251db6202c55783b514fe41448cc8a96a2a72adc2d3953d15862ae433c9697157a0c243b68ac118e631bc6a28a7e8d831f4436083409f0f0d74176841319751f3e0ff87cf10993c9601f8ab715763c9465e8ab90cf61d4c55e8715156a16b47c38abf14fe49346d18a969f0f3c947c38ab5007e2adc2d68753157a32f455c842f15761c5433d860314ca07348b98a971b4629fa7c3cf2526f23e1c55f8ab50c0642245324f87a2be1f949654f2594fe4a0455f8aaf1576454c55a8f25007e2adc2d6836b1f0e1a9c54b92d585da330a7c3caaf157a2afc55d8ab90e2a1d9c5ef4f25807e2adc2d68aaf26be167c54b919526f21e3c7928ab90cf629fc7c390509e4b1b3c792515395624a048a98abea503204c018928115721a9c54b8d75100e202c6028755259f05fc17252cb973e46c2940c0310d2e201c70081571016297c10e8553215d482e0c08b54a34315b41508860935f1b4c4c0cab51b82192c56143f787ee084c071477fa41a260466d89af0efe20628cfcf372ca542d639583c7040e42d26fdc4171bf5464e3ba84151031455e17980cd06291f3e3e787d31e8912767ca869d0d3607fc24e5155a1c24a2a894c767281d445e2ee815f01b9444e74d860f0ff93a2e07187e297270d447454237820a2e4a0dbc369036d017602e823687730d241dc510390265e1a6acc4411ab138160018e0482270d5c08950df90264b2a86ec8131009413e3e8904ea1b719e490550d5807e436a5cdc7f9173542de33c9116a14700fcb22505d8b6e5a9a29bc35d0a6d))) (q (q (ReplayFast.packedGroup 6 0xb1401f879912f620a4876937906f2007c43a89d515122a1c73086790b5a476a4ead0ed0fca43cc1849055263e275456a505592f61f944149379056e43b48798309007e1c4c393870b16222c1456a8677168f16b473d4875955629f439388748f33370436987e50fe60d1c88690f306120b1400b8a8720aa2a7a00bcdc10da61f943f9834706120b1401f907d22be46c43cc946b1df216b4699888710e23c6449f889d12b22e34014869d08aa0814ac58a61151e2a341e091c90ece2da47d8801708362d1a8d8caa1154e16b4a51507da8d63be48d8907d155546c68d885ad0f331e6454451b1a362476e699893f13261a7464b958b169a2a028d8cad1002a2a3a8c2ca9f22cb180454d510d8fca31bc879c82b105210cc9bc507d953240cc83e5055960a2c047688afe8f332c445868ed116150b163f2905510561d9482a897b058a1e643f287f322be0d1c538847f15162bf477c80ff045645946a35055858a130c21793790862004c3f28dc10fe654d42ca86d8898710bc218801326f2165ca9a8bbc858b1f9482a82c509861ee43c694a0858b5024184879920aa00c458d948d15462b341a4847f007e2c244ed8a19149a1f946ae810f15165b3c46488cb1802311c46a8f2d11da49d45c894e31a6e0754776813d0286051431e88371076200c44688ab0e4606e412882c50891433e4058bef0fca1fcc6ec90b1a68e178c0918b62a0ab415458b879908fe42c43578b15228a2a2a858c309007e2c2456690b111ae1e6455194091a6e05140a1813d076e23b43f287f3162e0d244ed8a19219e1a0c3428837111a52041bc92e90891433e5668799154641541a48e7b151542c682a879908fe42c43579320a163232cb678308a0ab00fc8c28b088f331f946248acd15161e6458d9055162e42c43578b1509025bb2858c79916361f946248acd20aa2c5c54590cf061141563f2821d14e230dca168ade8f3308745f7923515dd1d269a087e5189235cc403803126f220a494187490f31414656c8aed286e2a74177910a9f131a047624f87a3b62bfa7c2c34b06ae298a762d48315c139ee11594648987130c9bc8ede9ba3474c8a24875954e10bc43a8a989957019454e91d91541274603f8a98933f267c8bd44818ff2045c6c58f851d3e27447628dd10e3a294450e83bd2cb232ac20984811f1253a49df44818ff2045c6c589d11d8a12049168e7b0da65d9a7c2c7f9022e362c240922d1f0a39ea4e8c7f9022e362c73d8481245a043c4dec6d30b3e012c8794117822e180c85841179d8a4a6c3fc83bd2cb241444c6884b1f0e045c74f8481245a39ec389859f13a23e241e5866b0cea4de40d9878f137a114a4e8c7f9022e3a7c73d8481245a167c38991c10cd61f649bc878f271a20aa4dec2c30f91045e1de96590fd23be43fc910d130a262c4c18c01171a2f9c08b802f0dc241549df8a3d13a246c208bc481245a39ec2cf910d131a212c4c18be713162e344c283bd2cb23be438987f9277e3e1c92786e12362105c08b881908a21d944de524f8ff23e1c240922d1cf6167c886898d1096262c5c6898518020ef4b2c8ef90e260f3c9068801249e18fc0b790550b6e114c16187c70eca310c3618647099218b4ad984fea21b1fe4828cf870fd53e5e36382ab0d853a0e20b97c689031fe42408d8b0bfe42c2240c4812161179669882408acf01a42ce90ae8903138c1de8ef90ff2134c2409055007e3a7c9f98567134a34ec67c93be8acf1fe401f8e9f00ca16dc40d8647279112063fc84d31df216b49df8cf90c02252c5c68ec5134e120474f88f70fca0bb463d8f8889030ef49f9892a877b42c43fc84811b160ef49df8567245a3a0c7c48ef909a6180467c8ec512963b842f28dd08acf3a0c7c487f90902362c1de85671cf65a5c7c28c371d8a3a7c3ec90b1277e3e1c07f822b249223244658f31134a3bdc40b4e838ff212046c58e7b06e63a0c1eb922c9d071fe42408d8b077a42c4271812f0c023b121dec7f90902362c1de8373249e39ec1eb9050877b493c3fc84811b16019482a85a70c723be473d8f891d063a7c7cb8309077a361a7cbc7e509864de48864e8390263a0c3fc8481253a362a741c7f90902362c9278e7b0e263b140258607245a1b4c2cf8cb1232a1f0c760879c8acf39ec3fc84811b16191c2b3924f2596465438e94eb2459159e3fc85671d3e39ec2408d8b08823be43cf92cb0e3a1ccc8658a1d1d8a4efc7c3931718e30bb4102906f11ee168c79845678ace1fe42408f971b15159e3fc848122be362a240ce7b0e264a049b2859f18e21c4c73d93650b3e1fe47c387eb13062f9c2b3804b2502191c3f48e9f102e1d943e487c317aa0b7c01790550902493c33a95990396004c036857d1d054a0673d9359232a48b2854c7251c3a27048548d10a3633be45d38cab266e46c494093a916294d9691693598ace182c7624e458c7e39122b3d0891cf61fa4389856726f24d4e16f93528acf1c4c73d81cd0c8e4d6492787e90ff23a7c7c38c430eca19d42ce859f0b2e1b6c02687c505c20b7c0368013035a32e2240c5a70c724cdc3fc8be711e2205c40d91771cf2186c0c8856723623e1c24053598bf642c29a9d67f0f1e4d362cf86db0f894c5e98b8f889f2f39ec7628f85245a18048584c0985da30244bf47b99bbe4de4414461f838a) (ReplayFast.packedGroup 6 0x178a22ed0ed0fca003c3f98c5110523b7c943845d16b9140600781cf0fca31248a790ed197a1fcc6e086d118a24de432f93f72af610bc415876518de0c241a387e5007e13e43408875078211542808afb148a274c5088a872cea18fc31e8dd1129616cc2da97108a031a049da8bf7228a2a0a27ccae114e61804ba844558d021c5c40189991a76221c9da9674839f003c6e086d10fca31440e786af12f6021434590d728be4de496941cf801e37043689637001e370436881cf283d0986ba48a82839f003c3f28c51039e2bfc580933b05a20984a238cf312dd0986536800f1b821b4456d8b0517de47ba0e7c1cf001e370436887e518a200fc130845515ba29a457185ad0ece52f457391e90d4e2fbc1848a9b20a20bbc1db87d5118a406a22ac261001e370436887e518a2115418491e927ee0b14abd445589a6073c6c742c5a14a39ca130c00f1b821b4476241cf801e370436881ce843b1dc4b5441cf8d023e2457f418d80da19ac2a885d8802f4de4bab8012801f003c6e0818d1dbe0afc00b878d0f6a4f2c00940179b82005c36c418d9b82005c00793790f1e1b6208fc01b060d005e00787e5007e06349bc87931df2005c3f9834704c21154184811f15422a6453e8b47153d047e22a83090fca1fcc1a38017001e06349bc87930f1e19843b282c5043a1e6408f83f9039e202c5b18a5e88ab005c007818d26f20ae4413866108aa087417f83ab23664dec2cc867488ab003c0c6937904c2005c3c9878f0eca0b1454c8aa714fa331485b42618fca1fcc1a3800f031a4de43c98ef90eca0b1401f8261040a11542d187d317d2354c373445584c2003c0c693790f263be43c782c5086e368a130c45512b20984162830b002e003c0c693790f263be43c782990eca00fc5408a87137628d44fc8a89151a2a3c2d6965f23762ec438a8a930a26145428681570702433c17688711112212417685ad061607fc103824f299222bc42e883f00fa034c09c810310bd1156162800f031a4de43c98ef90f1e00fc22a8205150e2a2422dc5ad103d0986007818d26f21e4c77c878f058a00fc4cc8455040a2a1c54485ad04c111564a1869d086f1c4c403946a84c32664007818d26f21e4c77c881e81f30ed41e083ab0611005e3f28c49001e06349bc87931df21e3c3b282c5007e1fcc8af8347002e1fe47348bef0a020c24637887111ee34cc8438c0b171a232445d84552cea46c47b6917d1f5e21c45be88891e321a74b5a82051d662a24530814501f2217a00bc00f031a4de43f287f3068e31243c982b9056a1e3c4138661058a00fc3ac843718de005c1308a9e886f10dc183956508b601a40e5940488b7006ca6083af0b32118c33a443787560ecc1ef801b0032030434a4261948a284457f8b01160a2a1c76890d0831b003c3f2818d1cea1fcc61b882d2a6a1654943418d801e3b7c15f87e50fe606343a48261086e49ec1bc42619dbe003c3f28c370d5e0984943418d8fca30dc76f800f0eca116c3f287f3068e30dc0078edf057e1d941628309086e06843398585023e1e6463d801f2bde063208fcad5152619e45d5400f823e003c3f287f3068e370410e8c4921e60b1401f84f88a0300fc5f48bef160a16b458844f986120bd433c86d916be00c420486ed197e0eec204867905ea08ac5bc8e7b119223349da894111aa302c57d8adb148a28445368d01072216cc2da8047027a179208fce59001e0b143f290f306120bd420387f3068e30dc01f8679023e2c340cf8ba71601047e33c87e521e60c2417a8c491b821fcc61b821d068e1e645d49379056e0aec86b8407234600fc4ea8d0d04562de446688cb18162e344768c590992466456a8b0514f20b447a78d290bfa07dc57b811f08920ed427c85011d0245e49d88711065a1a4c04044f989f2178c2ec831d0fba07d40714d0d8fca1fcc1a3821d007e32fa4eac30905ea00fc4ea8cbf951229845438ba78b5a47224eac30905ea00fc5bc88cd171a52d45858aff14e62c8c2d685fd17de421a3ccc03f06121e6420395d912f61024463ca8115962b2456785ad2a491e663cc8a8115962b2411585ad0cf234d23ccc7f91ab20ef42618b0d151e16b433c8e7a89871c9c8f843bd877626644ce88cb10965e6c22582d11a1a2982007c00f0fca1fcc1a38dc1221a43cc18482c5007e19e43cc915f0db200c4261897b10ea231c5438b05077a473a463c679276a21c46998b8d1176231c5418a0715cd231e2698601240121d654d8a6328da29f23ccc2c50cf2003c3f290f306121e6454d8a9914fa363c2698a9e8f330b1400787e50fe60d1c6e0910d21e600fc3cc803f0fca43cc18488c70fe60d1c2d68874918f2b745448acb09ce37a243acadb2bca2b242738a868f3319e436c80310dda0c24a24888710e223dc699944511ae2df46058b8d119222ec2698bf7191e340422a8ba71f862f245038f9703fe081c540840922d234dc09e8eed10ae126c76e8484801f1f946e090f30da61e6472c800f2732004c21781570fca1fcc3cc8e592732003c009842f06f20adc20383471b8244348798309058a00fc409880b100e0ed43898b5502c207240c0867509f213f42f1812b1f2250cc07a8b75021a32fc04f87110cee21d46ea8e7b153121d653e8a3513f20cfc46396a28f33370436987e50fe60d1c88690f30612)) (q (ReplayFast.packedGroup 6 0x25d62cf86d30fee26f48018945824e19d2092c9bd0da61fdc2cf8c370fb225142ef81252005251661b87d90da626f43fb859f128a24b409285dc928b43ac045857f27051b2e57589d315f629145088a870c72136a2f2c813153e2a84a6f8a7d287224aa0efc1df0b8617943658d1f003e077c2e180650d291b2e0328b1083bf077c8388af683bf1b4478282c520e2007c5d38af1158e1c5c2098819134630045a58cab03be25d22f2c5a7058a007c2f286cb128a18e46c8899317ce27949a549458d960b142f285a7174e1b445558f0505da434cb9888188d970dd467145e5803e1b445918f050c721792162c2c5133234ec5928b2b296a2a52162cb2516562e9c6868af9058a2c7433d894516621d646898a950d96351c7a0894b2d42250451b91dd2a4a07dc2d083088d9725145988ad716560b145928e39079a2c7438a87fd02ea19ec6868a5d13de28b45d38a950d9625bc4b6894312ae47742a28baf03f6336c7e485150c2620d417c88869a270b144a287591a1a2be4556903d2d420bb451b94b6928b2c9459582c5163a343457c8945155a35e45f78b9f06123b8456b8d13152935e63ab83031bb2055a6a9c3031016201c2aa8a5e928b31cc6c742c59a1a2be416291e920e22ba4a7687571dc23b2a162cd0d15f20b14556903d2de628dc84a42c59a1a2be48388ae916562cc44a28c4915ae2c9454a82c5160d25166868af9128a1f643ed93752e1a0fb410a944e9a1b170c6a98d0d166219945958d79212a4d04a8f4d8fa68253b26bcccbd164a2c7433d8b2b0e2a2a546d18c73155935667a08aac9aa72c9459587170b861ff431c8f7c9a1b00fca568b309a0f52945834cf38b4e25da65fcc0118552fbe3f98dd9101642c45cf4bab840a2a025d4c5ad069a0bb48e4419b81fa066a5d3d579174e005c5954ba7aaf21d9c00b8b24970b45445954b5fad421fd25a3c03f2b9610fc3f5898316b226146008941007e261c81d8727231a1ffc92f83c505ea13b460f876f0cf228b452e854510ae21649d788991dc51a8e3f5898317ce10fc8dc86a30fd6262c4b8901313062f9c5c68985180225045a789ef16624c0c4c3903b0e4e19e47c685450f4e1ffc6a39384967f2944a8c862f0c6615e40094a5182b22e124eac769237525ee1e89037216525263f085d8801b2b440068064921b17fc56248d98c06299a463c0d7000e4d6a42fd2ef1a7a315a424c7730c9e310a413c1f717b9207e2698ac48ba71a3c2e9400f801e4f62406d3791cf91e663038a9c801f2a7cbb18a7d0456012c1bc8a6315325e2c3cc8aa32c76003c3f28aad29be2a7c07f8343119a2e3462c9229099224b47cc400f95461fd43698aa71eba003c556479994c63c4c8c24749971e2de201ec81300791bb6115913f2a091b9e1e586e70dda38e2373c79f079611045788b0b0dce1d248a895f70f76192c57f47498f3e2bc43738a8d06ba0f2c6bf801716411bb64cc8c311b0a266c4ad89930e2e1a04aac8e9b137628d44fc8a8928522a4428985150dda005c54a46ed97ce464c6998a3d05e60bc45a246e79e4e18e4586955916151abe5988ad7163a2caca428a948a0314045954695ae1a55e42f28f2719360b4434a8639286e5934578841318761c5c30784aa8d2b2c2ca2389491b7117962f284132be235e446c45e5aaf2215464f89a50e2e232c69d8acf1b2a2a320f2cb31163a079458986790c72333a280cb3115ae2c7492b8a94807b2a64bc5803c89f3434c68340c1900a26944658341067e104cbd44017801e03043f28c51003e31ec3f983771b821b4427c85010bca005c637803f10261d9c34086af0d2a44943738a9b058a29f2373c6810ece5564541910b15111abe7c89732802f17941848017001e03043f28c51003e1fcc1bb803f118d1a5640391631015179628084f9001e03043f28c7b0fe60ddc6e086d1007e1a545628acb1502179454c4695801e47a428084f90fca3144060801f18f637043688695153629f41628aaa8d2b003c28084f901821f94628801f1b821b4401f869515062a2426985ad2cb91a5628087e5001e31448f484f90182007c6e086d1007e55645738b110bcb0bb4737450189f2003c06080170fca314400f8c7b0fe60ddc1a38dc10da200fc50e8a5113be2c2c5708a8d159e2a9426982ed0456140487991e90eca2c8c04e86c90e5a1cbc4a5895322163004468904f19a6154631f88588a0308ac1768ae109a62b3c4ef8a51143a0c2479483b71bd2363c46488cd0d061a1462388d5171a2e4475d838f2b5613448878143101913e600b84f915fd005e00780c10fca1fcc1bb86af12f602143458d7328be005a27cc00f01821f9463d8a9f150e1fcc1bb8ac918a2007c1a39559296a2c144a991e911a2579222ecaff2676475a22ac9570c263a6a0e7cb3f033d047e57f8a870d024cec38b93ad296903060e787e50fe600fc8a7845d26f21404219890d057203040e584630756047c1d740c1839e11749bc8501121a0ae415a87650866003c3f28c511b821b44abd8cbd21da4fdc32f914f007e11bc1da83dd07be13e438b855108aa0bac40183b31332006400d8d3b018259d4ad596e926ea17f4b264551839e11749bc8501121a0ad4a0293a7086611bc1ef83dd001e32f46e086d127ee00fc2a894d90c72502a2a8c7e5039e3124007902b24da) (q (ReplayFast.packedGroup 6 0x26243d7888f1e4e269c4b895790e2e349a447cb0b0c722bc23d7c4391b221eba2d0ce5d15d50fae34580850da21adc35a82150426168425c806d095e29541f591b3029e35ba1f5c505024e1a2c04286d10d6a168402583eb0e1615fc2bb85068b4301948bc95d287d70c240328015048e34fc1f58a270d960eec2d0979b15e62c3465f88c88d972a047c08f0c8b430eec2d08f270eda58922d0c2d11fd9141609386d103be1a2c282808500ca1adc35a84b9095e5b941908b7b2266022c8bc4505824e077c34586d1010a0194280c6b70d6a26b425c84af0641049e3688c29024d131607085dc871b0c1c3f142c58b7217742ec80e716aa4d0a128c0df2aed088e1e0901083cb3cc44a54015802a2ba40f28223025e3b2a111c01515d22a540b18b2b00622cc40268aad207a1b3458e8205160e134c4588a7b065635ec56b894b188e49d20f8c0dd0bb9058e00a8ae902c62c740f28b0709a61e7c16280851e1e2cc43458a95009a29744f78a2d045622c453d812f155a40f417696f3162628dc5ad86830d0a0cac56b81f105a2343c2038411081e088c26886c916861d9441b87090e160e4c04f825d09122dca111c3cb0696252c4a98c0111a2212c669904f08a618fc44781b883cb0054a8041638f3e0b1436f801515d22a5402689ef145a079459897811db6202c8cc830915ae0ed455682d1040a0d744fb88c11176311c5be8c0b16b2234c47589b3192208fc53d8a27160e4a841118227089203d408181b3025620d441f8181111622bc1fd96b304da058c128838c83cb00545748ee503ca0c2400a879f0e4e1fe434b8b070a02131424c8697058a2ba43eb8db312d1140618181e506121e7c3fc8697098b14040f28309152a3124b1f41e58d2e0e043fc80150f3e07949ff8015025e4fea0f2caf900ca079224bc1c52449005654a84c5163a19e428286d316560b1400a8aad045646645988727092e31241b987db160e0ce418482f50b42019457c866516263e7c31c8d331332200c49f83b52446307a2d0cc9314f6341c464894111ee1a6c51b84992d490ce662487db06e6168419c83db1aee36d4abb932724e20734077918705d2004a24bc5050da62cac2628b1d002a2ab4162919916621c9c54a822b15ae07c41a890b718ba1d940fb86cb0fae1f643f68db1236a49f40c0859916de099424b8c93215d125e59882c516562a5458e867900ca2be458989b10c7229ec6678d8101b612642648523092d1b2e5988a9504562c745958ad706a231740fb8727216e1d940f882c518f61fcc53d86cb00ca26c657c835105a22cc4393867914ba28b458986650c7249fc667929f13322674252849f05f2250c42590bd1a451b2e17f8e850d9606fc1328393057607d2485c1a700311b2e17f86931216020419646af85fe06fc1328b6f254d14160938f41002a2ab2262c6d11aea35640934015802a0e0428284c516620c2c6ba93fe8a0b00c4bc082c4802b14145988031295a0b146ba8edb002914161848a951aea2c74aa48b2b098b1b4c81e448f9e0a0ddc0e6847108da4ee4146806d030219d484884fd00990c86385870f0af614ba00ac017163a2a5456b82c50d5e5e041848a370029049e26288070fde1f6c3ec87d7098a049c2ca85990fee049400b848f00ca41c4b528f53095a0314282947d29ca0c84b63803d003e13b45268a1913b628aa190d41106420c8c040806d0d2a3dcca7d8c4b057607ba34acead0f3514163ed87d90fae0b140f88caf236629448d48012891f1fbc3ed87d7098a049c2ca85990fee049400b8695058a07c465791b3234646a43cd848f0e1245e42824695824a005c3fb83470d2a067c9868a8f161a2c0407f892b04565d2a34ac76d024e161434a8acb1512401c1688da48d2b049c2c2869515aa2a4c58282d109ad1a5600b81250fde1f6c3ec87d7098a049c2ca85990fee0d1c365803d06ea468c4d889bd1bda331c35a91b30d2a45e48d48d4c937b0dd409280170c9626241ba87db0fb21f5c7a88309236626f435b86b50426085419184af00da053c87b95192aba030a4dec95f0bfa34724d8c125002e41c4a088bad12be01b4325917b0b5a03fc4d280c11286248c17a85f706121324282849922f255ac24092912c391b2e00b81250fde1f6c3eb84c50fee0d1c3659071175a51f48bd917512eb13b454546cb86161b2c325917b134a232c69d897528fa326c54086b7220617044d683b51c1925d61e5917512e91b2e56482ed0d95267e1e585f18c7217c24baca871e4e17c632587ba89af267c3d544c5824a135c00f87f72ece1c4c0938599068e005c3f487ef195e25d426284f9259a2eb4a3e8b4b05da02642098db709da26643298037066a17c45268d92898b1f6c00b94ad098a5e049a38ef90eba35e401e828917d2383469c885492eb005c092808503be251601e91e900fe0c2226bc713024e16643fb8347024a005c3f796c70fae1f6c87283bd20e20214032875f1826280c144829516cd0ef638987590ec62eb4033829305120a541968e0d077a0eac77392f1076251e44d88087016a4acc00d43bd861207c41f5947d077a47c2093c66b0fee049c26b44c5861201fc01e4127928a012a092c6d30b3e25d4092806b0aaa5e92092c975024a26f436987f70b3e43a4335812703860724760892d0026121c658875b0989) (ReplayFast.packedGroup 6 0x57b4417878d12e6326435b882d8fae20b264cc1c52c0918664098c4707820bbc32f93790f1e59fc16f859f0cd211c41a38313018a326435d85e30cee186264cc03f054623541e082ef22f226f4b3c8b2098bb1a2c3c392da98b721b45814bcf818a2f3a474c8d51e5e1ba44744c038c2a3cf40ea9022979f168c2ee49bd8e1a1c2412387d71ab60e3a474ceed07290db662383c105de0d8466e918906d921b62d68976903b09fc9c084ca8c333e4447b42a3854610122e5cb79045621b2202c01700290a8e03f85cb080a311c1e082ef0546186456686cd0fee0d1c18980c5054d186620282a3188e2a041a58a068547172c04888d5188e0f0417790cb069a2f2418980c51ea6207450382a716123cb450c8e03083a0a8ca7142a797863142151cc4721960d3418980a302ca07e406281f717ae30047d9883b0c7a22ac40187130e4637c415182a7067a232c4d288210c3223dc33b8f0b1ea6313a40ecc4707820bbc1a6831317922f5c04888d5180229844fc8a891c0610740638f2d29c609c40ea8eed106a18f444a88030e62082a1a6c30b1f0a0d34530461180ee05222e5c065080a024462383c105de172c3088aed16122b2c40e8a6f20362a2240ec9d715da3c143668be919922c32308c5cb080a311c177830b070218445638aef103a1b347828a6b17d20d344bb8bc915e207dc9be481d902654c2308cc01078230aa2e5c40507820bbc33c88f71d4e18445769429188e250410285cb062d18466008d870b4e235462383c10ff20bbc18583810c2a0e4420394c91e4e123c6e4836314d510161778c0119a62d2c46a840d080a1a5c3088c4713ee32140b485491fba024440e860d13763f2240ecc0119a623542068405190a110434b8c4705de316c7e14611888230041e085c3185601946238fc2880b10143cf8c0119a623542068c8502d22d2c2a482ef1fba024462383c106922f5c189885d12c21cd430885c91dad18466008b4b080a1e7c17788d5081a3f746698549012232140b48c4706922f5c42e89610e6a538c374805f126a113e6008cd311aa103464281691696152417788f70c2a1912202cc0119a623542068c8502d22d2c2a494e305de3f740488c470782113c01280a310ba216466d889b115e21dc43f8405103a2d343088dc906be035c97085c9029201dc7dd88f68c230754308820a903b2bcc668819e8c23334c0b4840d06160e04a93965f1e0e37c447480770eea2f9c0a48611103910166008b4b19a6152446a840d190a05a41778fdd01220f0462394e3089e009442c887710ba226c66d80a30b86035c1af8bc903aa01d410584cb0e4e28842028b00889f0c4c18b835d06be009c0ea819f10ba2d344de4091988e0f04177809101262f3c5218c0314ae317451f8c91081a113c4748be719320314189835d14693266522892b1ea6292262ecbcf1486300c52b8c47193231745e48a35040a293436690711e0a290464eca450c0228c264ccc0314ae01fc648c01714b93176865834d1461300e6238053009e01c4039805100de300cbd796df1469316e33c861511ed300e3f48bcf1486311c60083c105de0e046018a490b6e497c389802f0bba30f6062831703ee5aec35e868b29f530a66238fce9807300c2d68a4498070bbc47b867718522f3c5218f670976300a614c3651469304e26b8a44980729042ff8a44979f30046c385c30c72292492a806514ad132e34c84ca83c709340f14b8b8c7e35fa5c0d1210ba92dce00a8a9506ca2cba528c159170128de21495c90a4a4c8a501c6b52f7e1d7a2b4c4d90ac615a430d467f8cfe0bec69949bd9136082a4d8c7df05d62e2a4cfc1591e75262606e85de922b007434983208f5f1c8c85446e785220604036455d882624aa282c8171162206209cc339024e138c00a806528fa347428285ab0eda205c4d289a3134e34ec60088f512e21b9c4f58a2914b62a4c58d8b1118b60b4469385bf0f561ca4395855d0b1a244c48a886110ae18ec09c8e788dcf483489684ed149a2c244ed948128ba18e487887ab20d6186a282c127002a01942828b17161a192ca0d45bfa27e1e0c20a8c3c8a731cc4666895c8a0b049c00a80650a032eb4627864b07d713b45884339824e00547a0806518e62fa419c8d1d175a0c241f58c4f0c96300c58843eb85ea005420e8bad04a20fac6d68b1a87d70bd47468ed9134a268c4a189231a76300447a8c9923aa13b45268b09203a18e430e876d1c3e3cb40a2883484a317f40cf41df8c3a1c9c3fe899317ce266448e8817103645dc3b98191168624240ef8539093e14620efcccf0baa028c7ca41278da20fac7a08065024e09440ef80152af20dec2808a9d15424bac54f86390b7d14062d58be905da421c99c85fd150e451457f425180ca0fac280868b0da20dcc0f580850d6e1ad410a84b9095e4e6c9ae825100d90fae28283eb024e00543d7957900ca0dec3738aa7153a2a7c55092eb154a27944b4cc9d23b11b9e4b486e715e62c344cf8ad08dcf1b9cafd496996021b9c56447af80ca0fac280c6d1010a1a2c28043eb80ca0faa3d4ca7515a233f458043eb824e14141bd8505087200541f5957909c61ebc2d088b11032268c4d38c0112e225a45448afb13ae2c2c329871715960b4485c87a892d3192c7c348b1979e401a3d7c3eb002a141490389a31802))))) (q (q (q (ReplayFast.packedGroup 6 0x4074453887f1e2e2cbc0eb83c11002497c46a8c4705de01d423d83170b9203341af88f706da0e42308c1d7180200143cf925f0e4e40e41e08e391002235420f861115f201d43c8c47b02d2408c4de81d5108a22aa23dc0271802497c39383c11002152481c8e3901222354177884110ba2074442889b115e23dc10589bd015e11ea308c41f004e300492f8727078220042a490391c72024446a8c4705de3c5c80e885d10fe229c44d89bd06be0c4c1b2820b000e11ee0ea949286bf300478b83c11002497c46a82ef0b92033447b814903220d7a20fcc0107820014400925f0a9240e471c809111aa311c1778dc9062e0d9c01281731082217442c888510f222bc46385c9019a23dc1af836d145a11ea1b6c41f08423eec7d3435fa9c632143088fba83af30041e082a3000a1e7c400925f0a9240e471c809111aa311c177860d185618fc90f8af9139e2834420885d10b221e445780750236372418b8367118d046e60083c1100218fc92f8549012223541778c030f21001604888d5188e30041e087f905de00fc00281d724be20042a4835f126a2f5c5e483131fd209fc420885d110a226c457811b19360db471c89bd01462f0c0a48c2b0c2a283447b84cb0d063ed25e1c077081625ee6f894e286db2c346158af28237311c1778c01000a075c1af893517ae0f044008fe90122497c2a48bc904fe017c4b188590b863f2408d8a2115a218641b68734823730041e081d71002311c1af89351fd202441778bd724be15245e4827f0b863f2442e88af1136210443c8313018a235471c8727118e26f430a88f70c16046c265897b24121faa4dec3c105de0e4481182a51be125ee5668cad158924d61858b34921b2434564435f86be30041e080050ff20a8c0eb880124be15244f3803f161e18fc0488b2720722b4c90f872716320c2c1c093930d162174457884110f2597c61588d5188e0bbc1898f67118e12ec80c435f8546075c5698c0107820014400803f161e18fc92f85490122279c593903910ba22bc42088792cbe30ac46a8c4705de410c1af88c7062e33443c8c81d11ed075e15182710f22075a447d3790cdd1e461a58a9083af0bbc1518271007e316c6238bc9007e0a8c1388b0f160616b417788f703ae2c840028b2713ce289404888f511aa30041e08f2d0f22200c13f872d221e3bb41c891a70c391e4613882a3007e0bbc62383c10626031490f879117864a223c8c2a304e22c0c1e0803f161e16b417788f70cf22c646238313018a487c6569379195509c6002803f012223546238c0107820bbc4bd8d1317ae2f244de9379111e24d45108b0d16023cb42d688f703ae341c3c8882f080e3174a718c850e2609c48ce8eec9a0f4b440094935988e0bbc5eb8c01207202441e0880124be15247f4805f126a00fc68386451a3f17ec57d4d07980240e41e0880124be15240488c4705de2f5c7f4885d115e210443c8313018a0a8c46a8c2b118e043c30190e328e1223e4de9379188e0f041778c01000a25ec6898313018a00fc15194971002223c6568caba1123f924decc4707820bbc600800512f6344c18980c5007e26f4a4b8801111e32b4b3c49bd8116311c1e082ef1802344c189879325121f5c3ec88010b9e001401f88d518020f04177925f0e2626f48bc85d91ece2bcc3938aee92f7001460083c11c7225ec1b28a8e92f700fc00283c1180238e45868a2113c6311c5e48619812230041e0925f100218fc68391a4800b00fc0488c4718020f04177879f24be2004389854912f618643928cab1a262f5c5e483131fd2469402f89631a3e00146a68a15185628326a6c2ef1a0e2bb42e480cd201e23da002c7250a9200146f28d070b922bb268fc97b1956344c64c8c289a270c2c7634c29878230a2683c549012223541e082ef11d2300c47b4cab9802497c389897b0c3200fc1518caa94774f8c9bc497b807e0a8c4bd8a3b164232ae1778c5a9477341c51d8c0124be1c4c3c38caa92f7341c51d8c010782200492f85490f3e024462382ef06c223dc5eb8fe912f64624687c9772315341e51d8c010782200492f85490e2600fc04888d505de271c5028acb11ee19dc68388e9159e1c2c1238d0f2dc20e3a687c2ef07822354600925f0e2628ec6838091100215244e38a05007e2b2c47b88e9159e26f43fc8c9b0cbe1984ad191791a1b038c2ec48e98d121c944744d078f0e25dc5674a3b807e341c51d8aca9a0f30041e0880124be152401f82a30122235462382ef1a0e487c1b08cdd17ae0c4c7f4827f0b923f2442c8a0d1805341e2e18cd1807e0a8c6688c010782200492f85490122235462382ef06c233745eb8fe904fe3f2442c85ad1422300a668cfff161d333657786391611332633c8afc99333d7c071482d8f1e4de4416878d0026326435b4b45944a279c5a24cbf8546311c5878a892dbe2c224b9c82f12e64a4a658c82b105210bc9bc4c5b98b62c3a655c8d505de23dc20486771fbe538a30cc03f0546024446a8c4718020f041778619196212045858a1d13be2c546558803179218f431f820710b2300cae74cb1854623543c38c5d26a62d8262ec407085e538c9bc8247235620a230cc2a3188e0f04185861903ee372462e8caa995f1a2c3c3870a99570c2c7638b208c331864218842f00264de44b9cc110b2e09aa30cc61927ba) (ReplayFast.packedGroup 6 0x4fc3fc831d0ec614942aa8b0720ba0b9a18ec09103f2019c149828907da0d7c18e836d24d6236a1b6c08703523fd48f386fd27620db218ed5a5284e0c7429686fd010e0db69f695ba86bf0a3c1f69305284e07149214317802a2cbc182c5b7261d07e600a8b2f027e2c740488ac3155a0f047b08a948123110400a8b2f13de29740488713027e2c740fc87df0fc20bfc18394c3155a14b4182862d0c66054c1d48e4d0e222cac3b287eb247643344c2898b053215044a08c4712e25d3c64b8bed10721e9a182c0151aca2cba0fcc09103f21f7434886930dfa09d60ad863283f3024409f8b1d0e26005459781f904c610a41d583db155a19e499241f984ea16f40fc932317061494319923b02b507e613a85bd08564e2429581f90e220e641d38b3e83f314ac2de8091271618d47f381f902b509d6048813f163a0054597827517661d9433c8c0f152909d637c852b24de0e4a048c091060a1a4c7e091cd146e10ac2959388812316f40f9830702b602447ce8b3e83f314b483d917f271618b20ebc13f174209741d8411b823618fc31e885c823720043fe83cf0e622172064cc3500d9031e57c8015294d02be03680a7896e0c0a048d1cd21a901deafc875a800b0f041778c01188e235404882a3000a029c0138077165e28b454a8b732dbe07e41898b1d018a02bc0638fe919c23db40b280c9100629ec57c83912046073465682a51ea62ba40268b13025603d47968ebd0456106c41d88cd1c6e22ac5c68fbb0d8d031e0578c4707820bbc002807716e60c4c06282a3165e2a54b6f8b1d014e07e47a38075165628b4013809111ea300406381d710b23cf447b8275100618e408d8af884eb23a48c541d78c1a2dcc18980c5061618f4401853d02362be4332954b0c36191c3028b5715d1046e656947a818f311c1e082ef000a01dc5b98313018a0a8c5978a952dbe2c7403a8b2b014e07dc6008b13018e046c40186411d71046e39182751649031e0028077188e0a8c5978a9500ea2c4c1e082ef16e60c4c06280a71e8e28b40488c01018e200c75c802710ba258466d81f91e7e033447b8e051f65031e0538027188e00141518077165e2a547a3809119b60f041778b73062607e45168fc91e7e033447b86831f6502be151800500ee2cbc62383c105de2dcc18980a7152a07e47a396df145a009c03a809118022b5c92f88010a9205cc420918b1266186408d86450d0e5d6a03bc0c718020a8c03b925f078220042a480a704fe009c03a809111aa0bbc5128ad3081a538c64281d502d221744208cdb12c224cc05788f71e7e113a057c27f0d321ba439a4077854601d40638a2503ae029c013809111aa30041e0925f100209fc2a480af083a538c0ea8077040a462c374811b814e009c600925f078220042a4827f0122336c177861911ee3cfc7e440779802497c1e088010a92029c13f8027012221641518a2505de207408d807711ed02be46a8c4707821fe4177830b070205840b48fe907220d1c0e68407080501de0538c0124be09fc1e088010a920244013885d115e216444c8841110a2354177820b19ea578c057814900ee06444bd41d7814e0a8c1e082ef018e075c53b82051632311c80d8af506c60c4c0628cad1fc909d639c861083af0a8c54880c7988e30041e08801018e344c7f482ef0122029c0138c010782200492f8549103a23dc2d1827f188e0c4c2e48fc904ea30a450640c7814e300492f827f078220042a4802700ea024446a8c4705de5b7c20e8365190a0c4c7f4918b03ae17240634275814e300492f827f078220042a480270122046c2a8411d81c61772063c6151f91029e17780a7012201d460083c11002497c2a48c47062e0094063869702e6047468741d79802497c46a82ef11ee107437494e2823b311c1e08dc906163b1c17788d518023f7400282a3083a2cba053cc4705de0f0418b8c01100205cc92f80c51b920a8c04888d50b92029c08e82751fba0e540c886150292220c43b80d706ce3ee4587411d814e17242d181730a920314012884110f2035c1b385dd15e9031e62382ef07820c5c600880102e600946e480c70b92029c0eb811d01ad075e60083c11002497c2a4800501222354177887310f221fc4208e6304ea3f7458e8395084218540a440c7988e0bbc1e08317180220040b9925f0a9200946e482a3012223dc0eb8367018e289458c911b252d075e17788f71802497c24086df188e0f0418b880102e615240128075000a024446a81d714322c748c582751fba0e5405186850d0620f441f888510f222bc1b68c2b01ad075e60083c1100205cc92f8549004a024446a82ef1cc62134420885d110a21e445788c72bc618e41af4075812223546238c0107820bbc92f88011c7240e42a481d70b86107c31f80751b920c5c012884110ba21e4457811d118d01d620f88d518020f0415180050f3e38e481c880124be1524048863f004e217445789bd0c2a226c420887903ae170c3938c4705de23dc265807516e62c7418980c5118e32b4b0a441f83ae170c60083c11002497c2a490390122311c23d841f004e1e441b295fc8f2311ec20f8c0124be1c9c1e08801207238e446a87908c231a2cb5d447b87023004151925f0e261c9c1e081d70b86311c1778b0f163200bc61e8fb883af300404882a30c22279c002879f15ea)) (q (ReplayFast.packedGroup 6 0x2a4c54785850fb6426c1fd8a9482674ec425787df0d761ad418f84fd02650fee3f087131f6e3c9c3b68a4e85d31f7c01786b5027e280a0b1d5a101d2503408bcd1726b900ee9d88d56807331dc40591c10bb257e406c83fa806b00d450840378d16021477f87c30b2e45e4384403585d228542d68163007200d401b803b022e289420285f7124a24145c68c590d8e1b2450c86770d021d9450e80850d6a126400b8a2d0eda28843e185850b3e13cc504447b885e06c208bc2e9142a16b40b1803700763c8450685ff0c0628244fa84a9129625444a088930bee191c3258a2d08f6286408b9291093219bc2ec85e30242124208bc713022e201c51441178e262864393811714421e1c2cf87c288f7058c34b847a8953058c01c803b18b2286423dc4bb08f63eda174c2e9144a17fc5048fe10b6e0ba451280390076410450c8c59171a262c30189f5238227f477989f885d300fc516816300ca16dc1748a210a4627d4a568a2909da28647db84a88a47058c01c91c11e0a27f4502834905da03ca174c0651ea603142db80310fee28a41a382e923823c144fe8a0522fa2fec90942e993ea0ba4254c60114110ba60328f530b3e43a4174817d0a4e42ba0b1c039007612a45128163143219e462c894b1282148c51086d3141217e450686151b9a285230ac4a9144a00ec01c8163143231644a88893006e16b42fb84058c961012291c03b0072058c50c8c5912a2224c2548a25006e18520b1c4a9144a1b4450486cd144200e401b803b002e058c3b686c912a2224c2fc8a0d2de6148a30ac017145a13b451494ad0a4728542d6864b0bed12a601c803700761fa40178a150b5a18542ff8603141227d42548a1918b225445c68893131617dc32385230b3e4b7479945238fd21b5a254c60313ea17ec50685ff141218544fe86cf097612a429146158fd200bc50a85ad007200dc01d85ff0c0628244fa8615143231644a88b8d1126262c2fb86470dae27e42cf92dd2442281230ac5fb141a180c4fa85ff1412172625d84d68a4728843f489f90dba0d9425d860313ea25e429186bb0aa31f74347868d1311148e01d90e1143a32cc6b044d781d2178a254c1f7095227f410980e90997038c2ef44a993f200e401a8365114511ee3ec87dd1432124435a86b908f6038c50685fb0fde289223dc1f70fb2168c50c821313fa27e4025847b144a27640428347143a45f434082ed21b111ee01c8035007617ec1b28a0d048225e444e875b21c22f145108d61143911e617b9772889f11e447c890909521c7428c443b8fb2029c2ee867500da039c976441f8eee545c23e84aa8297099412e81550296148c0364403810e4bc21b3cb0d00622c3a133c1f919362d3466641f9a52a1ff2027c04f146906f63a5938e812b1c5486640938f72377c3c6880c811f174c2f040738eda2f843f54071a68e202a037c14f00d9014e3ec85dd01ce4dd2028cea11261013e0278a5706b2013c52b8093011e1fac4c58c0b2141013e0278a5b295a29240188a53002e29743b68093012a304a027c7f9009e294c0288a3900a6005c52e813909da41c45264053948a013c5298a4109a6024c0478095002e29743b6901309ae25bc524890300ca5a9424c84f280a3013c5298093012a01444b787ab0eda3242028c8a100a1013e0de8a3f03f2013a028c093011e0d2c850404f947201bc038805100e6013c029834b0456099cb4b8c37146229143ec85fd01fe290c924907111923cc4bd742679482291430090cb146107e60de8a3f03f22904026832b193907e61b983d6837b0d440de9247082632420dec8ed114244520a6c4ad0bbd03b640c8817033203b40a68b43149245ec522414d942a45ec50840ed8ca6193c57d4091a0c20b4a020c1f901222b0c3fc8015165e2a540a68b2b06da2ab40178041037a099c1ac80ed163906f60f993b1002a1fe45958b2f0d161a4c58e81bd010210ea0dec9ff068e03b65a386a2808300545978a950eca010433b8c0e8083053404881f9002a2cbc5618a9506da2ab49a284030f360ad415c81f327624124292935d00820a5c75681bc80830054597809115862a540a68b2b06da2ab40fc934508064124292935d0f360ad415c82bf008200bc0f981f701da0d9c58e839503790d9e0a6809103f200545978ac3152a0db4556934508061e6c15a869704320d9c98740eda6ba005459785bb01da2c7403686790e4e072ca7083471a35100e0f993b10a564fac32c86310fba5cd4a138b7b29fd0c76add865d0c5d099e384852526ba1c2c0f986b7072a079c0dec06d01be054450b414d952a07e40488ac3002a2cbc017836d155a100c18e85b7029a14940de414d83e64ec400a8b2f00da4d749d0955501d6236c53d814d232e182c77e8218837b3fd48cb878b0e1a099c15787c4829b01b49ae814d037a060a201c015165e02445618a9506da2ab40fc82e106ce0c721cac68b17310db6002905886cf16dc03581f326ba03b41afc0810bb90c5e818822518b215ac26c430586e2429a0fcc13f163a1c4c0488ac3002a2cbc0fc8e4d060a2ab47ba800524be26144cc89930fd6250c1b38a7b0cf24a4469984990b8a32d457c4305802a2cbc18281f9062e0c7600a843b165d0c5ea088e4c83f300540fc831d062e18cc29686fd27624f9a18ec015165e0c140488015165e) (ReplayFast.packedGroup 6 0x5d6a4dec0351ddd20e60278838932f013c79a4989809e543a4bdc035009e480a4b5c04f006a409a4b0c035009e41da49ac035009e4302499c04f006a5a8a492c04f22b10b5e01a82d68023013c0084909809e00d49d74905806a013c776427b809e00d413d4903806a446a474c035009e364a472c04f2001236e0278035148d231e02780352635228e027930287b3013c1ec487d806a013c7664877806a3cf2439c035232121ae01a804f1a61219e01a909e90cb013c01a8d2290c300d4827485d809e00d485d485b806a013c8344859809e3d6a42bc035009e4342420c0351e7d20fe0278035171120f601a804f1fb520ee02780351de920de0278fc8906b00d4027887c906700d441f400b806a002a406c0351079202601a88368f73013c01a8f148f2300d40278f1c8f1b00d441d4777806a20d23b1c035009e2d0a3a5c035009e219238ec04f006a218237ec035009e21aa37cc035009e216a03ec035009e01f2374c04f10811a56027885c80bf013c02f4645809e2162270c04f10ad0ef60278cda863b013c79541d7806a20ca0bcc035009e2392078c035009e332a006c0650fca1f6c3ec87d71ea65a9407893a529f60564006871301060a541498289075605e4b79815f22d602d49de81f482f35a9424c80150576312c0ad8ca7095a48ec323842921cd003603296a501e24e9424c8f53295a1f9400a87d92d4245ac0bc800d024a40b4316864728b64f5c4d28481298905e60bc87d902be4dd470780b4801b03c45d380652d4a1264a5687e5002a2eb4a3584e12c3a003496684ed254a191457140f181e20c743ec93eb00ca5a947a994ad0fca1f6c3eb81d7282251041de81f321460204292806d041e1a547b943bd8fca1f6c3eb855500da0a54149927d068e0dcc1de41d781e20c743ec93eb00ca5a947a994ad0fca00543ed87d7259a01fc184899f0026098c9e286e90aaa01b414a81d71fc64acc15f8a128dd31f649f58065133e004c131831d1ea652b43f287db0fae07cc851945f235228dc38585251fe61b9c34a80b481e30c743ec93eb00ca5a947a987e5002a1f6c3eb930901e25bcc25e8611132e01344d686e70e161e6c8d4830918de01fca5f832b00790c7603296a50fae1ba407896f302be12f49be8997135a0c72374c0652d4a1ba4b49861902624e8a374c0652d4a1f649f590eb0fae012c49689fb205a5044b06878b1d510036276800c8d672a2c2768a8e8c8b0194a66806b0fb217642ee93a5095a53ec05a91b304b2083c32246a38fb612f435991ae8a471f5c35a84bd096a0c7435b87e50fb61f64a03869926ea17749e2817d0a451a663f287db05220a2c77383ab0852399218ec7d90fae0c84385878b063a383c433413182621e2a343d3a306051996366875b251519163f287db0fae4bc4a3c8e188c335a5c0924615802a31bc5138309197629f454082a31f99172e2c086668a472d74333866e89ef2a4c9e085ca8263013401880170eca501c0e1852302620d1c3f684f70cdd15b6027803513a62a7c5438ac9290e2c122b3c04f006a2a6c57389cb1506521c56244db809e00d4551847f13b62b3454584db163514ce33c8a991b7a2a0227bc7e7009a0cac0e180150fb6191c32e81af035a06a40958ff3144e0c2441089a5119634ecaf2821b09ee02149bb44f79b365b3a098c1c3026213dc3fb452383860dd4bb3813109ef1ed40d6867289e70f6c93844a996320abe33c82ae87f7470c2ee42e98bb2159c26042af957e2b4ca868a9084db0bd455f41638e2215e42a740aba3be2c5a04dc04f006a235417a8b4f1d1a10747809135032e15b443e807d015602a445788f71c060e5c1398fa8805f026c017412d807e0dc41ed82ff17f210b407a8e5b0382006c00c80db0651045e15791e481370dc40e682e9013601849ae409b81360114147846d2ade223a07ac3db29cd025e0748117080900be0b1802f00c316647334041803a4be2017d35d080a00bc0e6809721d20dc43f5898518020104b64806115d62bec5808b0523e62bf2030c5fb1a3901064c18be7248a0b9c2fd896b12562bb2017c1cd005e0feca20809700c2010400985950cd901069ae818500820bfc52840418fd6260c4c29621009e00d45ac8be711aa18341b882f5261e3c0489a841d24ee01045a74061805e025c0e683fb28824c3c027803506e24d7425482990fd6260c5ac8be7130a2354306962105ea3c0493b841d169e065c020c0f5184244dc096885b00fa46fc0728885115e34cc03681dd04da3ea41c7839702ce3f52017d4410fd256b401780611db65242017c3710cb2197400995ad039a191ca2080970fd201043f58985130630045f38e8d102e1d9427983b526ba0f6c3ff92991d8600bc72a44f3ac4212a62148e19055e11a2020c7e92b5a2a54020945116562c944c58b8d29691016099940c82c70fc41b881cd02c50fee2cc866c83bf013c01a86390b4e1c9c84687fd13262f9c4788d2103bd0ba60e68a3b16ad025e1ac809685b713f43394163a6be0b6a04bc163012e399a16dc809051f11cc147809a829b06bc3334133a7621f84074814c812f1664099809700da4d742ca81cd06e211cc23682db002606bc93d41338b3e16542cc93b10fbe1fa465e84af05d204cc2998a0309ee32da099c371039a04cc3f485990b3e32f49d884af05d2))) (q (q (ReplayFast.packedGroup 6 0x44092811b192651341158011024a046c6498d3f0fca003400a845b05b62b1456e89cb046d116e008812502361f64a0887e5002a2b2490e96510eca1a1a16dc679045634fc2698cf912962504632860114ce29bc11bc4130b7e28aa107c4d30cf22d6a09bc6d30b3e24b4705811f8afe124a08dc0110fca003400a87d90bb2177424c80c501f2046c57e8ac9153e432c5368a87045608140898bdc82371f9400a800d00221f642ec84990bba031407c811f21961864566811b1589047e3f28015001a00443ec85d90932177406280f9026e16b47f8811f15322b3462f8a6705da19e407f820f0fa9047e3ec85dd1fe21f9400a800d0022176424c80c501f204dc2d6811f0fb6012c11b960b14c629f407f835704560b6c4688341068631bc20392c322c90b6e49489530faa17dcab984c9125908de2d6834d05da012c11b80ff14c229c4102867918d508de176820f12521f542fb86790992134c4968ade841f0bb43f280150fb623144688313067e3c041da8407075a0c2209bc011001a1f645848acb1542432c1a6904d151208ac299411f8c8e192c8ca866f0cd62b2c0e681cb0b3a48e207cc031023e03e4720864b13ae2844550411f93a62c145088a9e81f3104c220803101f2047c40d8965134a268c55089bf2c162a8c4a188cb124630042d692150bee013c269889b153604dc30c8c5f068504de96f869e823f2c6c5888aab0cf216b417690d919d103e607f87e9066a104c018881b134a34ec0578a111542582c53191c50c3255ca057cb1b16222aac33c845a802300343f280150fd21f6407c8011023e2eb4280947d082602bc96682ed12ca0d2419a85dd018a283c09b40af860603e43f2811f002a00340088501100a2694465947d08262eb43ec87d7282217748e0858f01fe33f41a983430612180411092f7015e12b4040820f189504de58d8b110cf24712094c7d92dd601b208fc0110fb217746a988071016482c6bc40118fb2004409b85dc802303e43f2800d002a00445808ac9150e1db42098351045614146a080c1934a1f444a64011a61203e43f2800d002a030408f803d09f204a400f876d0a0a26944658d3b1c3e08dc118822b150226ec008897a846f497440f86c882534c243f2800d002a507c5288a4e823f03e43f2800d261200543ed87d90fae504409785dd26ea34fc0358129042a12d435191b5064e02041848a27050e16ec17a832104422e9c6a040c1a61203e43f2800d002a1f643eb87ed01825044bb39155283e2e9c5288a4881831fb41a387e5001a005401e96c709f20bb400f876d0a0a269445f88cb1a762f5ca18811f082622c45628a810182134c2688236823f1db4176810916f235048e28011150103e63ab811f068e1fb41b9837705b61f9400a930901f21db40e78b0081f31f9400a800d2612507c11587db27ee29245288adb14da555c54f804705da350420385cb03ee26b412080f90daa227a2e5c7db0fae1ae435b84bd010a45fc3af42db8eae1f9400a82db15162a3c2768a9285b7047c3ab83730fca4b341a38bad06ee163c07f82ed001a1f9400a87d904560d0446488cb1e62269458492ef162d047e3f28015001a1d5c08f850105b63be45d39681134a34ec9eb94d11a8e25d208fd309009a0caca0f87e5001a1d5c3fb9309002a0b6c026832b27ee1f6c3ec87d7149e294c528975f0d5a2c0408f93750bbe091c09482951fe20ec4aab42db948e1fdc3ab800d0fca1f5c52b86d9014e0b6c509800d14b61b6216dc22b002a140436c8bad0eca4d1440b85cb134a232c69d92290d8a1b2458d8a5d12be073416d862694bb03fc1ab86c094b71f642ec8df927a1295e5239309010a01341958a53a61200343f280150fae08ac5278a5113a62bec5808adb14da19443b68357008e295c52986c51c3e1f446a084070846107450c830901ee1b0463488cd03ee302c35d8243097a0b0c9a8846a94a71f9400a87d712a62e3445288d1134e09041219277103207dc1618309080e294a52bc22b0fca00543eb86c91bee254c203841d114a0c24120824303ee0b0c529c6bb08d612f49a84a518c9648f2527d3090fca293600a8a490eda55ea524c22b102e26944658d3b0d8a387c36487d11492274c56d8a6d06ae350489786c1084603dc50c4a498456134c53485ed2359291e3ab87e5002a2a3c5498a8709da2a2c984804d150618041958a608a032eb43258501161914ce7988b5288f303fc1ab83428237134c2994035806a11e2027c04f023529160278b44903b013c40e4a43809e462a021c035009e010a3d7c04f0f5d290601a804f226d1bb602786ec947f00d4638421d806a013c10e4a3b809e00d480a449d809e00d424e4a39809e00d48d04a37806a41ba51ac04f006a467a518c04f006a53a21dcc035009e0ee2516c04f006a397a515c04f2a091dfe01a804f0efd159601a804f0ac90176027805c945300d40279300944b013c7bf4a21809e340a4bec04f12f9287602780351f65286601a804f1c6d285e02780351fa1230e01a804f118508de0278035046d285601a804f220d284601a804f1455283e01a804f1b4106de01a804f036d28360278fac9413013c01a8b64929f013c4a74a05806a013c5074a03809e576a4ffc04f006a2e4a4fec04f203927ee02791a493f3013c9e149f5806a33fa4ecc035009e) (ReplayFast.packedGroup 6 0x4dc293857d08ce19ca0d6c20f015a1f94006803700222fa400a8aeb0b422a740d682ed06960cac712804b19d6232446788f7112619e42fb8aef099224b4093432b86ee5a5c67195b6841f0044542803700221f9400a820f150e2a4c2fe8a6106ee5a5c67189750b55083e8c78a86815b00dc00887e5015a083c026825129121f940088037015a013412893cf041d0a9e5e28b590b810a2e52893ce84ff2c043b68a4884a30cac01b4237925e26644d2861d0c363a34506420f8fca004401b80ad035b004401b81a5809a0caca6c40ad86e60f5c09c4037801a00445f487e5002a00dc05689cf158e104c0d28af7015e06b454e41a58fca0054008800d015a2bb45638413006206945798a9d136e2a12056c00d0fca00543f480ad1596083c1b38237154226dc54442378fca005400687e9041e0d9c3b6801117d21a9c9a09199061232a417a95cf1345083e3f28015001a401c56589d7006e00445f48b11015e06b455040af869209ec4658960815b00dc008800d0fca00540568413144e2b24057841317d200c49a09781292a2b42056c7e5002a00340088be9015a2b24325820f006206947c08a9910420bb44d192bb12ee19e45678f0f1599083e3f28015015a2b2401b8011015f17f45338619024e51f2056c7e5006e004405680af035b049409c40af815a1f9401b8011001a06b41078b0506f602bc30c89a51329083e0d680ad006e00443f280150c72083c3b681250b55083e00a92330796049496641ad806e004409287e5024d05763bb83bc815b1f9401b80110062057409380ac82bb094458040ad834a00c43f28015001a00445f4876d10322694056978102b902b63b68819134e25c44d2894313462fa477c888700420bb423f8a9f137e3314a3a885f2522192c51480ac834b00c43f28015001a00445f486a7268246641848ba71df20bd495d88870c9626945808f4b15fd04c62518bc10d3609fc5014037826200dc0089414826300dc008920e806f004400687e5002a00dc1ba820f0fee1f9400a81ad006253cc0d287e5002a0034098822b0d9a2fa411b87830f020a2c4e98afb15d62b6c57e86390cf24ae429c82a718b213341988a3d134a268c4a18c0100422f04906886a86631d2c3b1803509c2221c4cc920c854f252c5c68c01134e483451e829085171f9400a800d02620d441458add0bf22bb2148c71d07790a2e366892b134a250c4658d3b191e2de437687d1174908de40c89a5119634ec11b8d9524c508de543921d15f9083e00f81a5082600ce3b6820f150e08ac1a880f300662062107d263031b1db411583511bee4cbc97d89a5119634ec2e0403780221f9400a8037003e00f417680150eda083c0c68ac915022b142698dc6841f00540d6c413034b2b2456285f9158d06364db8131a4c62a1a086cacd151626dc5514037801a00445f487e5002a00c401b94f3021a04ac33c811b158a2a6c4e5896a8237046c54f85f9153904ae66684da82370bb45f4867911ee34cc4d1893f103631942d0896b17562f02086c41329be2b245668a81158a0bb4107403780620134008800d0fca00543eb86cd0fee0d1c01b8bb5176e4df435b84750e2604ac513810d18de046a095c1c90062004400687e50fb604c409592bf0cde29540a64131803a1f6c5ba80871c920692086d34f05da005418495ef054623244d18c2114465794a0c8025131100de36687f7068e1f940068031002200543ed89ad006e1c4c042874d021a1b9c0628e291c1a0ec4637811b2bde288c9a740378d9a00443eb86b5006e0a2cbd282170b3a007425f410d809a1d6c3a781c9042e04ac08681ad0cdd046ea3984f6806f1b3463089ad0fee0d1c01880110fca1f6c3eb86b50f8a12fc3b28131003a085c14886991c1a31bc30a84f680231f643eb801102361b3401b807700a61ad470784b503e100de01b818d002224f408d4037831a046c9848011219658ec3f2800d02364c2400890cb00624fdc153941f0d9a1fdc1a3801505da2de446488cd11960a8c5c689a5061200dc11b8adb15ba5ce49d542a78fca0054006811b2612063400890cb083a0c2401b8331054e254c11b8adb15c24ed434087d4846f08dc1f6ca871b722bfa198c2ed2c750a9e00887e5002a107418480372196063408d9309054e2a943408874854f234445280112196046c36687f7068e4c241538adb14d22a0c07f8ebc854f00443f28015083a0c2401b84072196046c36687f7068e4c2400687d7046e29b454380470456090412181f705860a9c8888bb6846f4ed426997490c022d6c3408a72806f0634008811b0d9a003401b808526fa26b4291418d823600443ec87d72822199208dc0110236324c00687db046e3d041b986d308b608ac0c69577064e07dc6da833115b62b7c53493b50cf20d5c1f6823f058611ac2398407034234d48c383b106110fb656d87db113e2274aeb8b5906122d9c23c43318022046c3ed823706e6063419381f708b608ac7a086d319260cc457e8a6d008e0d5c6eb830389320c0a0c6c7d92822004400687e526ba0fb47a4818d025207142328b770ccd0cc611583730fca003400a93b509a618045378a710c9619e462c8b5b129625444a982f51282224c45283090bee321c19881f717ba13bc120445b8022046c11b8f410da6324ca0f42378022046c6498125283e)) (q (ReplayFast.packedGroup 6 0x1f96368875f801a1fba180c30123f11d5e45487628e931c5c4ac899922251cee06680d302b916e638e8330824326144c18f2d16b227e2028c181052a01b45b185530cd6068c2aa85d90b72038c028937b18e649b2028c66b030201b409080508ddb178c06287dd0d76203c0fb83b524621faa373c4bb0aa2367a1f5c36507d51b563ee85dc8d430d042f68c5887fb1fac5cb86a087d708145f8436787960c6485980c5267a1a7a1b1c76d0b810d7651c845086a706b45878d1f15d90b6e95b8b60835b005c084c1ad06120054544803316121fa44eb82db06ce2c441a98acb0e760424550820505de0d745164353801a0d4c6248aa086a706b418487e905b60d9c58883c1151200cc58484410d32005216dc2db002a00cc584880b07d50b6e00682db18920d4c58882db035a0c245448033154232fc17788c90cca29bc1b181ad061200547848a8886a70b6c1da81ad06122a240198b09001a1fa41b383f11db62a8458582051b32251c4628ca51b910b6e1da81ad06120054544803316121fa4565873b05b60d9c88e8bcd11da2c2c45f919913ee2a8216dca8915960d440d680150e760ed40198b09001a2c441fe808d161a31ec16d41ad802a06b4588810915421b541a983b5151200cc5848109154208140d68b110dce2c34393834b21311b9e1a98441076a042455081ad16220054544803316121e7c34cc20505da0d2c1888dd5188e1ccc51b435382122a84544803316121bb43898353080e4cd21a9c015035a2c440848aa10daa0d4c34c86ed1c9a072c37346ed802a06b4588810915421b5434c87490dda10a41318c828e9300540d68b1102122a8436a83530d321e2c21581c50dcf1b9c23746ed82120d4c00a81ad16222a8436a84970dcf0b0c0848aa115120d2c17680331612081433c822b047e227c4a08f4511ee2f748a98aec892f1f242cb859d092e004a1a9c1ad06a5023639382d10119042636c83750d72042416dcafb002a2a240198b09024a0b6c56e41098db20d1c00a86b902122c3236cc00d0fe51ae60068c488d33003434c8aa10d72312456546b996161ae400a4699961600cc58481ad16222a2445e893f178a36e400a41ad870200545448033161200343f4836700624d045f788072f022a845768b0b040a36644a388c50d322b2c1f081ad1a9229ba36acacb00662c2454489d7200e28c235cca8900664aa458446a38ee61d8a34cc79f151200cc5848b0b174e080a1a9cb11002a00cc60b41098eda2a24803822b021203060608818806700340198c51161900ce00b80150d322b2c0198a6f06a6104c343c76d103226944658d3b0b822a22019c00d1ef22a2434c8acb002e005420989d704561a1c58883b91542305409786cd00662c32343cacb15120d443f4836700621a1c4db8309268200f234cc017001a1a8c5868c37001a1a8c58686cd0fe20ddc34c46a3801a1e7c3518ee10d311a8e83881268d3329bc56e860115f51a1e17a841d021119960068ee08c4f20c43eb8c748c330bfc8a5461594ee4a346ed4611a8764ff22e5c35716f115c63a888108a6b092c1248a3a8a672ccc47645279196508a291c41d09f9145e1ba84e88a0b00345cf44fd8e9252d209fc13f0c2113de345915489d303a48e0936f01c5136625a8306888b0034628441f940a1132199c0eb0ba65c7c036432b8fba2dac07142d381ce060a11dc6930e1d000e14e86810eda08ec1698d21000625644ab8d3b12da4532169c9a5134e34ec4b8914c853b1a043b69425102e26944d18d3b12ae1b0c2b18e9a84771db411d82d31a42000c4ad8957133625b43fe90ad0f49000e14e841f03321bf448787630eda3a6ca078003133234ec6188d0506661faa001c7ff0ffa05d4139853b0c1e1384001851685a7268c4d38c0112ae25c43fe8e9b0f4a14ec2c6423b883e0a743b6891312320cac38e88b9102e310c61d95eb082e268c11d8c0112ae0b4c3ff8273281d107e14e86810eda206464f9517187e12ac4d289a3134e14ec2b18d3b1802255c4b88d050ffe503c3d387a504e6111411d84e921850cae34088fd0e3a066432a9517083e136214ec6810eda0a744d3907520c20a941959446853b1db44b88b8d0f4e0a7468244ef8eda262c4c1897117ce137683087a688e32e9c23844db84020f4488444d194e2180c57e44cda3665462249c27d091f05d441b447389021ff2238d2671641116e2db84b50b224e921ebc5710cd90b263b882c884eb16f413a437b84da34ca198c7250e460ef2195d66112d90a3e76397051521075e0098c53056e16ea09bc7d113062d641ac88c310c2390c3a540ad9e62232201bcb7903ad004654f85ad1541003600687e5002a00445f48037015a00c476d8cbd174e3be409b8871171a59d414792bb1a8e14d2147c0ad006e1f9400a8251883a39a41844137815a00c40088037026e1f9419c820f9cd231ba0d6c377039a0a3a09bc037015a32f476d8ef900622e9c006801117d21f9400a880b100e39a463983b50e260c2463795cf083a1f5495d894b118a191c2d09443211225fc5bf40ad815a01341288011035a04dca448a6c826f17f490740ad806e04dc78280ad09fa399a056c037026e5a5c0e68377015a00443ed862721225bdc714848f08e2045c1d94137835a00dc00887e5009604dc09384dc826f1b4c2cf83d7125a) (q (ReplayFast.packedGroup 6 0xd36a098c972a410cfe0da841711dd0a8e151900c861f0034b5285b708b6057c939815a859b005c13f8445002a0af61a483cb05da104c15d802713c610044dd42bb882628445e780ae84ff005c00a8109158e273cb26826788260ee20efca3d21061c7209ccc5115e504ae5648afd150e0eec1a8808c8237028419f4109827200340848c7b2951042600681091dc2046c7c2834d14f9046e2d481ad027209fc2e1812b1332046c2d3888705da077a095c27f027216a40d685a7002e00548ec8c2b050204ac0ef8f1724ca0bb44438d3310e21f544d2893f171a23440cb936b18ca20fc6a3412b8b8609fc09c811b8cf2395a084c2670f3e046c13f81390ff2170c00b801500ca04ac0d686790b4e18e408488010ace2664251830e84cf046c13f87f90b86005c00a909300ca099c4c98be70a02201208dc017002a537c09c8a9b04fe2a8c2e1806502350a2e0068d5c84ff003462885a9035a18e409c8017002a00343fc827f0bf25224770856684ff06b431c81390ff2005c00a800d150e15b4770828b04fd077ea298a9a82731f9400b85c30ff201940c681390576077c00b92cc83bf005c0d686390b8600542d581df13321ff4393923483bf18e42d3891d117e092c91a81df0c9629b454382051a910aee3328017002a1fe42e1818d027201940d6863909c64b34a3e82cd003e317c5538ad119a60f2c4cc88bf057617f45dc8afd040a2a1a15dc19f14c239ac5384235846608d415d82bd07250b36669899317ce266c4b8897505a213b429b95c7082e105469390830e3a1eac396902484a334ec3a4424b805200942ea42039506549457041659c3a29ca086c0a302ca051a084c67907960f4454082ed0696081407bc8f7146d00f605e800d007a043412882030a4614145cf8017002a0c2420680f715364664a568ae128c21a049b689c081ef043407b879914c503de00687f30fd2005c00a8347061200c48cc8ba7169e26944658d0b066a269c4b889a311ea235420682f51a8252b40848441021a0e5c44381dd01ee29cc5358a611e5e33ec166858b049503de00b8015061200c48cc8ba7169e269446584412e12005c00a8347061200c48cc8ba7169e26944658d0b01ee1fa419a94ad0212268c17a8f2f072e221c3448809134e25c447a88d50882285c7c7858b0496421a1cbc017295a042400a8031072d148e10180bd0612005c00a803100fd141605e803d021a00c40cf8ae30a0a181c5794203802e02f48f4978126820e04128803d002a080c29180312f022e9c0068bef23d24d042208e9115e5080e0188ba715c62b8456f82031505148e05e803d23d200345f78251021a395c00b9781002a00c4251860714e629d48628a6084a302f401e8251006247a40068e2c872f169c5789743285213f45794251817a00f41288397021a32f4a26445d953e2bfc5808a87069a148a1cbc00d189204340068b9f0d2e005ca56810900623b6c5d3801506120e5c5798a9d15e22714177867b2e86532434e893f17ce11744104397802e52b40848edb021a00c42d3839714c629cc53a8a4b05de4eea1cbc017295a04242d380311db6181c5718a9b15c20bbca55424b802e00541848905072e1bac125885b0c421944327863b05210e5e00b8309144e0e5a30bc9551a661bbc37882fb06471454286824902b909460868a67158a14146f5410d821a00343f98377002e00c463d89450029043600680311c5900f600b8015017a00c400687ef0fe61b441288c7b06ee007c0868031002e005401e8323001a1fcc1a3820504560bb462b894b188e34944054323802e52b400a8031001a2a04545841305da19e43b6807f10325e644d28bef2852221a128c0bd041f005c00a832304a200c400b800d0fe60d1c1918c491db600541078b1f151e2a9c6dc822b05da3712107c031002e00343f983470646312476d8ba7002a083c5468ced1549083e01894ad002e00343f786d10fe60d1c1918c491db62e9c77c8109002a083c4dd8a7d1516298417687150c2e208495d92fd134a268c2d985b5046208bc4658957101244bc7d887628c2f52b400b81092116005222ec9551a66185c4ea420f801a1fcc1a38c49041e13f21bcc8c5170e1772191c017001a1fcc1a387ef0da252b4084801500620de49a091990612289c22e8ef90b5a192c76c40bd864602f40c6c00d186d02f605e8af7002e0c8c03281090b4e063458d8a9302722aac17695cb1da905560aa83ac8ae728f48bb876289f313e40dc432395ce02f48ad42278eea089c6a040bd817a0c8c53c800d186e15cc573469f92061a7a27cc6f9112102f6594818d1636005c59880bd02122a4c582822b10bd139e2c6805f1231079633c81e51a8d02f60c6800d2d4a139c3ac80bd0fdd139e00b8b31031a139c97b96a5095a12647a985b7001a22dc555807f2801139e9fa8323801a3b843af818d002e2cc4191812f0da65392191cad5152608ac00b8b31031a2c6c55584f924ba1b4c2738ae6815b0bb40568b78831b1fb400b90d30fe21f94a7980850d16005c0068445031a3d4c2db81f3027e2d7c19187e3060e53d20c6c7e5088a2ca43f6801721a62b545828b31031a2a4a3f8cb230fca4f0400b951716611fb600b8b310fda39043f2800d15261fc43668ee114991fc63f28f0527ed1fb6032800d2de61fba373c75b0dcd) (ReplayFast.packedGroup 6 0x7dc3458c890d7645049424149856601cc0d68b0f030e2a845b0909b04d64adc4c28271156d03b61598073030e2a844eb826b130a262c4c18505180225c45f38b59156e0e4c0a487130e4e2c2434587090e160b3c0768801076a052e03783ad060e2cecb56406f84c609740a580130a3e4bcc03740ed93ae1cb41de893709c206b4587883701da01ec32b917681db1d8c3b980ec859f06b41a78b0e829330043ff87fd0eda06b4587835913ae205c40c814909ba10c20a4c3590c820522159c2b3059d10c6270886721990b3e585871700e6061c589845504d6261460089571c720b3c1da83ab048e44a2159cb0b0e2e06b40018b0e84d70d643cc4073835a2c3c0c38aa103fa101c0c38aa1035a2c3c0398b1304d62c4421882b3161a165c2cf807515ba2adc17680051192268c1a791350bfe2902218c1ad161e01cc5898407030e2a843f5898317ce2d6440c881b0c8e19c417681972cce390c0e68e77148110be2638c40856701cc58984070d0d09ae0398b13080e1a1c3a98b0c80eb10a4937407380e6101c0c38aa1085a10c4217937905da2adc00980751db62c2c1358b0d09fa2a22135c59718221f2cae2880a80eb06b4587818715422c4413889850f3101ce0d68b0f030e2a84159845704d601cc2168431156e004c2cb8b0d10162c4403a8ca280e72c4c1358585056606b45878187154201cc2cb87c10f7e2a2400992d708562c441b68ab680e70b0c0d68b0f00e62c32135c26b05664de458986471512101c0c38aa1035a2c3c60e8ef28b0f165c2ce801326ba4f7421782df2bc1124e0d68b0f06b21fac4c289411612340460089d7161612042398cf5092647720c3c1ad161e061c2a0cadd0bfe2bea29bc73109c1061e0d68b0f005e061c537449399b2124a11dc1cb1c9904a603587d9025217642a6823a86b306b45878359151113960718c0706bd10160e68f491ada4d74202804c888741e438e89fc86cb19e43708a34867b2a840d68b0f03fb0d94544411582062162011c1ad161e0d544eb87270a82008c3f58b7d12e22e3433c8009045e0bdc4c2898325222efc70f8c5918022d640fe833d0822087447c8443022a14dc2a285870b8613942534443879e110c270853f0f59161e393854112e236fc5444541835a2c3c4c5922115110a6e2088762804706b45878d83130a25041aa8987004619e42a2402393ae06b458788e5156e360c4c28c010e4e2d2c55082ff0ffe0f341da8355130e05d44a08bbf0882280c0fb933f0045061e3018afa829306b458787eb130a30044eb876d0ffa43342a0848e812b10241db81ad161e0d843dc898d109611341778985188e0c4c0b587a31e0e112c4dc8cdd11aa275c1c78d3703aa061c051829b115a0524441888511321ba437c820b0b0e1dac04a47a3961a0e040d68b0f06c21e8c57d47b9835a361458747b3800a328a3d1c7a30fd50b5645982d48f472adc4c28005162206b4587836105de0edc623831319ba2634425898316b2275c90c8b0b1e9a379c6858cdf19fa074c081816b2d66203444847a18d0a1e323ccc1ad0fd62c3a3afc1ad1a3e2c3a3acca1b11861dbc09b474980fe29f2375c0e30bb2177425b80e100d90d7e071835e8c2f23dc17e86168da34ec40df44d989b226c212bc63d04ad1b160af85dd0bb2037407384bd0d1e3822344c8870f7116ae6798af484af24bc4cc82568b5308c4207833c8b072634425898316b2104411e844c8a6f06b4587802315110aae3d1821d0317112c0c5845283134814362864503a62112011c18906d60b443f5898d1096262c4b884f10556349c3fd8453031614dc6058023202e138444681b9021e384a278c3cf2c1d0aae1b587eb131625c429b82d11816008c4c6884b130a300415580790316114c3fd83cd079636fc8808645113213c41b587eb1316302c4c2894105a234a412282250bfe08346d78aea8a6f1cb490b40238046009c12242ab855a0dac3f5898b12e2261460085831b7e1cbc270821c83130dac3f5898d1096260c5ac898b12e2261460082d1089644f40b684510ff6349c6df85410ac214dc4e7910109c22234155818904560d0a29bc36b0fd6262c4b8898d10960b4422587fb1a4e36fc2b08985180218e44eb860522010aae1b587eb1316302c4c28c0105a206e42c182ab0a6d160e3d085610ffe1c741e683bc8adb06e422945678e5e496c3ff453786de3da2291c63f0c7a4bbc3b689a51346269c69d8c0111aa23d44b89431206240ec1de8905114e241c3bb862305fa2f44af185190ff6156c3d24505930a01d446d8aa0894721dc31140f981f200f222dc2df0f662d8222ac7db1961100617092248773167cb3f937923290d3636784bb0b3e43e2166c50d0c6e186a15ed11f28b50aee5c68d3b134e1d24b404033802e005407c827f15020d2c019879f088a2b3433c869907a228fa019c0f915020d2c11582ed002e005413f830b001a1fe4a3e8f8100fe35041848407061e00cc15d80850d160af40718e8b0b06164215ec2651c36189448a42bb959e3e0456882bb0c962b2215dc7172d022f446b48455134503e613f834d057a0c2c14583b9059a005c00a830b057600a401280f8877300343f796a12d26393215ec017002a0af413f43978a025a021a6c017002a0b342408b4b133234ec4a1830b069a04945cd84ed2ddd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c07083df26a211645b78553270e19c2076c0852f61038604482b704ca1a4c00e801714aa153c03187b12689022600680ed1d0a0e8c34880e101c606ac388870f00c61ec404481a1035e176425684b126e506ae00680ed1d0a12244a4410b801a2fba076c0e10172124a070c00d01da2eec07040ed80ea003474286910a520e8c38880ed0aee26d2070c42d056e3fec215807501c602e400683070b220e341d8867704ba1c1c38180e10186199408540e18046101c07080dd00da06ac2ba800d293506ae0d592cd0b1e2ea45d641ab801a30dc2c993d48173003417f8e8503560f6cabb92a7017222da0d5d341001a101c0d587dd01c64a9c1da91b307ca1abc3b2938700c6068421a80151032268c6008399239a152c336439998ce02f20d5c00d05fe3a147fc913b1b4e22dc06181ab087a018c24e825d07323c7a24ed3270e1a4c4c8d94063a842018a21ec707264e46cc2a685e0856f003401f85b7133e3fe4260843d093a0adc99391b30a4a5d02260d77500e9127600685b71ff218cc2968493851607c607181f088cb46cc32d445b80662a6222bc0f91539115601280270631111e17691c488770c2455f4433802a2cba218c5150a1a057211dc23b21c50f261e4831282371a4c92940a5814a046a217c40d10e6111c44084e104de3f5a04dcc2105ea026c003883486b3174c355965686a70bcc3c64325884647d2167c3db05fe3c7a138c809121106a670d957f035205ec00c426b8b121dbc3d241ad882e24ea011c1ad161e347c0114149a36612f435d8213064a132a088ca190d8d028603480e70bc60b14260409593062d6467482ed131a212c4c28c47128211341898583022202840dc849d111901ce180811c804705245768023161a02548ca4023835a2c3c0398acb06aa1fac4c18b5904d62c4c1388023156e37a454440238eca1d9c5858095059e10d421980130b2a20a404a82cf086a01cc56587d9056610ec588914100462c22167c83107261f6c313825d029509c60d68b0f00e62b2c1aa87eb13ae2a244618afa84d706b45878acb06aa401c61f414b81c6492c375409580e602545898647029507f6071924b06bd052e1ac9007029505260d68541161d02561388aa105da06b4587807315960d540fe937915f6052404a8a89045609ac4c58983171a2d646f39249156e024c95b8b0b0d0217cc6994271835a2c3c0398acb06aa07f49bc8149012a4d7c5888271029a1faa138c1fd0ebe2bb40d68073161e19849bc8afb156e416c17f80930b3e029c21d91b30f2905364c6884b13062d644c288d5081205320fec1ad161e2bec82d81ad161e01cc565835503fa2c4c586809513ae09c4588826b11462adc16787d921e50b3e0398acb161a09c4588802316123edc1a9427183fa2c4c57d8149012a20ac3ec82708567202c40380510bb909c603981ad161e17ec3018aed007229ba11dc2c501b907f60d68b0f06b21fac5868647203d053617a83bb1bce3afc1c7822118f105260a48407035a2c3c0a68433156e0bd4aa78a88830f167c36787ca829b0524045814c829706b461c8b0e8293101c3238073159606b4587937916263ce454440958eca01cc56581ad161e275c0a48b1326f22bec3c78793161a2c2c04a8b1106b21c5c2ff8f030fd5025658681ad161e01cc565809516121c545ef8a88812b01cc56586a723d22a8404a8ab682932a240398acb035a2c3c1b58765188901ce0c38aa1035a2c3c0fe8073035a2c3c3f58afb13ae1d944618a8881db0afc0d785810025033e0cc82a9127501ce0c38aa100e603b45868149162209c4067823b16161ce4345826b130a001455b8e1b1906052c384423b847609aa14fc59f0d9e1f0a11dc23b00e603b45868271151205245888187154226144c58005171a2adc6dc8b13105e2d84b3f8669265508ee0d68b0f00e603b45868271019e1d6c0e5846f08b62c4c3df83590fd6260c5f38e210ce1033e0a48b111612033c56e823b161619ec249423b830e2a840a48b1100e603b45868b0904d626140028ab71316302c13883590476320c131849705862a2410290fa8477061c55081491622033c56e826b130a3004731894113ae1c4c3ff87fd151208148a38f83091d033e13880ed161a0524588835900e6061c550859f1512081415989851316260c4a08c01188e00146058be716b222f455b8b0b059e2c4c14f91471cc608ec067846f058643ea067c1ad161e05245888359030e2a844eb81cd038a29bc00980cf0ab2138419ec34f0ec508ee16f932b04761f22167c82f26d22d82159c187154206b47798b0e84e3052458880ed161a061c55082710b3a4d4455b8005130a09aa138c3b501da2c341388713056618ac58442b3951205245888359030e2a84102909884e303b41598b0c829301cc0768b0d02920b3c19e82710cd21efc237433d859e03b4586842f10210b3e0768b0d07e616743a882b38f92119433a414982920fcc2ce87510ce211943e44149829209c462087bf1c6509c62ce938e82932044b658c4081db03b40c3833c81db052458580ed162206b4587818715422a243f58985197a25046cc8b08829303b476d8b1081db01cc0c38aa113ae0acc0a48b1304d626142828c01188e2adc1c98271207203b2138c35902c20f4c40087ff1e2e05cc389872715da0c6458480e309b2) (ReplayFast.packedGroup 6 0x18c00683472f29018e01e87f9002e0054838806328fa02341a88974811b067c1b48a8e80c741c40188309007a1fe400b8015001a018c3fa947d081a023440d864702761402046c03d0ff2005c00a907128fa00c41848065134a232cb8c4065877610344ba808d05a2112cae3959e80c700c4184803d002e0054513806300ca0eec365406380c60dd483880b9151d03b62a481b6817300c4184803d15a20eec4f18017002a289c58087a91192232c60088d511da26948f894b913e611346fd892b0a9205bc2174065802e00c40318a2706ea41c4184803d002a04ac05c806514c22a2ca119021098502e65338acd28461c9c10f4065811a4984538852711d9018e838803d0ff2005c01992cc806302e4018830b00c601945a48023001a00f401880650fde005c00a806301da168c2d68aff150e5cec0f28db915fa1b3415d8b0081db003401e8031002e0054176806301da3be44438871134a2e340858c371bde36e4a90410b8ff20e5a076c023001a00c403287ef0172005c00a82ed00c61b348388ba7283e29346a2864b26ad019605c803d021200c4176806300ca2fa4a6c818d210d02e6018803d0cca00ca018c031001a005c01e80150ff2042405c8a99158e03b428b812f06ea1fd4369947c81db00c405c8ac9002e00540318a81045603b4011864b2f1d03b601e8109006202e45638a9905fe1fe400b8015001a16dcb52830f0fc61234a3e812505d102e601e8109002e005403186650d722a7c5528a9d14fa08ac61d86470c96008c7a98ff117e902a60f38284806302e401880bd01521a5c2208063001a005c0198125002a437c209965109a6545c5528c7b290503863ab824e8173018c5d380a9002e00f419d801481531fa40548017086502a601e84130172269405480ed00c612040858ba701c1042e03180a9088a1202076c063090204240068af10e2e04e2054c4130172268c60089a51a76042403180a901da019457689cf15e22baca1b87fd0ffe471470f84ab0c7e0f3417c843081db018c2209457082602e405489a501c334ec465841300c641c46ca95208153204c03187e9015211c205cc81300c6215440c80a9888a3bda04cc2ed137902165538b1f16022c5ca788a8e80c7021400b8015007a04240318065001a2a1404c85a101522b1c2098351192a26944658d3b06c604e2054c017007a0424006866524d20ce4a6c409980c600f40848085002e2a7413f8445024e0692042c03d0212018c5428aef139e005c00a8065004659340428ac7082616fc1a88a2b15d5021601e81092f02005c00a80632b6e2bbc2768a852c9a273c22086b9031a2a7433294c915b20bb41a5869914d60f4c1e8804702263efc634889d01f62f1441f922881070bb41a48c9512ca47f46a189a513460cd40ee88bf11ea187430d80a9031e120c3c68883021a0f240a3406380c6020c071957f0b6e386c0bd8019033a06a43374083801a3fe405c808301da0e32041c0b9001a3a1434883a901061c3c2448fef0172003474283a90d22020c387848905fe053c2ef40838bb21c4c0068e8505fe12d40418b551c9a177406292371dc20bfc05e800d1ff202143b28017002a04745c186470131020e04180b9801a021403180e101721bec1d782950bb212c4ad740b9801a018c04280e11d0a042c0b185df096202e40364163801a018c04280e102163a1417f814f818a48dc0068e85010a1d940f9811d801a005c00a8ee1007a0bfc08e88bb17ce206401994de823b0bfc08e978b023a005c00a800d1dc200f417f82eb2426179208ec00d1dc200f417f845a82170034031808501c21a442ee818102fa0ebc1318705002e2d7400995d3001a4d543f740e1860e35441c640b98fbe0c1c244956a8107019c041408582160c1c031839301c60214044cb3b0bb102160858307010a121c03183931a19021605c8263010a004c37f811d02160ea41ce830705fe097465b84b100da0a2c0dd82d2810b02240068bef01721bfc389811d02160c1c17f87df001a018c1c980e101c602f40a78c331d4a20c400a80850a02026604c92cc829f1f7c75480e705150476085830705fe018c1c980e31ff600343f78ee10bb2177491b8c3316761ef4888410b801a018c1c980b904ba038c7428e8b191204741d6835f0bb2052c8e8810b0c4a4e9c00684630fe50476006806307263a2c74280ed816a1b52070c26304ba267c8b780130af243f413a83a91f9502e60318393001a022405c8e85016a0eca05cc0630726038c3ef83070e2212242ec408980c60e4c08e406381c2018c00b8a5480c7038404483a7001a0e9474280b901c6056c05a814f034e018c745839b01da1c34989806d05260cb424940eda2f21782070c00d01120e9405c8e8b0cee3a140ad802301c6322405a83a70736101c7fd8075085a55dc07080ed186e1aa42f040ed802a4b342238bac81c33fec00a8023080e1d943c48501175a4b3441085ad1a7102e60068089074a3a141d38ff90d2616dc4858069064202e47fd80e10f6203b2070c00d1ff202e42db808912160e9403a82790d263a141d38bb302c60f5a05cc089074e00347fc85b7074a3a14349890b00d20c840d380630a9e058c52a8c272f0203b2044c00d056e02e40448ff90d26099495380e1122a046ca2f930b00ea516431280310f35038604492a704ca)) (q (ReplayFast.packedGroup 6 0x1cea19ac547089d0c869388402861f009c50e402980522852184c02714050ba69e6843285770dc420241d78d1e075a15bc02710390abe17f84f28547134408e428f8e8a0e52145c68f0b750a16b04816284ff52440a34275ac0610ca137c5fb02f109b6318802284c318d401142198bf62a7206fc06d01be0864a7f400d801a3ef212ec00d0b5508ce0068e4684630034147421f801a0dea107c00d0c2907ce006826c83d3003452241e7801a3ff20f2c00d251d07760068d8a839f00349cb41c7801a5c820ddc00d1fd506de0069682835f003497a41ab801a53e20d4c00d299d069e00695de834b003499f41a3801a519a0d0c00d298d067e0068ef0831b00341bf417d801a2a420bcc00d13cd058e0068ad282ab0034590414f801a0df20a6c00d164d051e0068b2c827f0034572413b801a2c0a09cc00d15e904c60068aa8825f003453b412b801a1f9a092c00d0db904760068b18821b003436b4109801a1b6a076cfa30bb102264e785fb13a500fe30d862103264b1200fc00d0951004600680890f0e00fc01180ed0022007c0848ad3155e2b3456482f50cf216b447b88c912962cdc540822b0d4104263c380892432004400f803f004604240868ac1160a2c6c2d68355023904360868109801a1e1c04480ed0022007c01f8109004504363c380890022007c36f8b61053200fc01188130f3e0d546c18985131605344a08c01171a270c55c867914fe08ac6a38fd917c615ac3c2804f12cd004600680ed011200fc011810d25ce0044084cb03163216b41574011880e0434973801123a6553c54340118f0e02240768407021a4b9c90c8011024a003469f803f004616b42cf84070cea19ac85781a326f64de40be938d06fe1c4c26887eb130a04244a08dc3065d04962cf86750cd607249bc8e4d2719047633c8e7b1525004636f800d007e008c089810f1026047400889e704da2c0c5728ad3157e2cb458c85ad077619e469a801511ee34cc4438231045e041408188eb127e235c680838f072204f4092888b077a06e41378448824b229c3bb8df113650046089812b024a168c2d68f91160a2ad48e087b3002104ae66486792dc5049609285ff1562049eaeb8ca2824b474c59e411d823a0d54486411d801a52cc723803f0046044c4f3826d16062b945698abf165a2c642d684d307760d4433c88f71a66221c490894b127e235c62c8d0107220cdc117813d0bee04c43238af522ba4702089c00d1fc9043632f903e81db1e1c65880ed104a40fc949410b957229c454582f50b9504264c18b59130a31bc76787b681f30034aa240ed801a02243c38cb10fb21f5caf68b61258e0b7c9f1846f01da1c2475483ef222203e41be95ad0bba5e0a07cc00d0bc20df4ad680f881db1e1c5b095ed0cbe022401f80ed0e7a1bfc2979623003a08ca076c00d05be4d34b3f40898f0e00fc345873901da1c2404481092bda2d842bc86612cfe45e42c38a0a82131e1c0448cb10e7220944b94089801a1e1c39c80ed2592165c3458709007e167424a852f053e022407cce3d2a8903b639c8cae817b3be43f5898512ae1bc45468b1522562a9205cc5990a0502de0069470811b126491f406f860e055201ec70b00de1c22018c19502f1007e16d8092802f003456b8ad115a62cdc61f401585ea37fa006c00d003e3124046801f002a2a7c3329638802b023400b801500620c2401e800511920bbc271801f001a3b843f98347083a2de4a0f408d816e005c3f2808d031a007c00680b91dc2083a05cc0bd02123472046c08d016e02e400a800d003e30dc07c8c4901d903e63f28bac81db00c4994801f061200347fd8ee108b902e6006801f186e00c4184915f249a2ef48388347153e2c045368a8715fa08ac1028a2f022602f46cc8eb4816f2b6c046c01f00620c24006808d002e00f47708c49002a1fcc5348c6f153610741a38005238d023600b801f001a30dc36c803106e631bc1bb8309297e005203fc03f0045018e37885350ddd00ce33c90ff0985007e01e8109003e2b1c22b801f007a0424542801f007a042400b8031061200540068c7b05ea2bac56383bb081a273ca778a6b1192232c60088d511da26948f88c0d1fba30846fd80ec803f00c4184803d002e0054006801f088a1fbc3f98c37068e00cc1ba8a2700c623244658941180223b44d28e8d1842191c09d8023189e192c3288d090cf22a1c56489d315b629b468083bb036d018e018830905ea2de47808f6f2bc900ce01e803300620c2453e8a9900c647c44cc8065919637a2031c031061200f400f803315320034222960b14fa1fcc1a387ef0e265a840088e7a803f00f400b801500620c24006801f00ca023403f80632a4e1d240e38aa50d1602e42db8f53027e057c3f181e9016d02e64df8017002a00c4184803d004600443258f9901f1018e0468065003e018c08580b9039d042e28b826081f3148cb1240b98a2e00c4184803d0776005c00a840d1a7e0bd4299911c811b02340328031002e0054a9380b901f229f205cc031061200f40328017002a0a8c54f408d80620c2401e80650776005c00a840d003e145c5438b0114da0b441b4844b0eda567a032c063158a007c00b8015159200c418489d10a2e58d200fc017002a00f48c1801f011a00c4184803d002e019400a401f811a2a3c00f80b8811b) (ReplayFast.packedGroup 6 0x17404987d7027600ec24081550e26131417681310996024c2168b5107b604b430c80ef041e0c0497f8df5053d132e176813102721c4c26586cf098d132e09c973f2f4a167c263c5f9027d131634084c5027112562fe812e828700ec09c815502f210ec0f98faf028e125403f85a70d0222244798143027201fc262c5a71a8a05f20a1c7790ef61b8c0a19360892b1254258c43b086610740aa81f31dad125601d844902710fde6dc817c857f00b44ec41d38d02543201dc1d3057e00ec24e871307ee0bac0f98981034a46cc1f183e5097a3ac4195808e87ef05540e9871300760afc403814702c612541fb843b077610240be83511bd208ac4648cf111aa1b921fbc16302fa0d4411583f701261f648e0820e87ef055421981bb001a33c20e9c1550e26127401d8807028e058c24a813f026206dc11981d307ee10ca255cde902f90fde03f82ed0955074e17687250d2e05e42098267142228b413d81d3119623bc5bc816b041622644fd42bf80ba3ebc0a341c78bc6176406287dd07ee1aec4078131046613ea01dc49d0076017465e814680771c4c24e803b092a0554340813f038e04bc2a882bb0d7604c40be81f705da04ec2698e6f178e0d8c6c641c7827606f6300813e8077127425e8713037a00ec2198255182238fc0e380130d621e3c3e2425585c20b7c03693791981071e6088e3f038e004c416846f22e620ba01dc4bd02aa204c006803b02fa08ac6dc8953171a23444d382bf0d4a12c4263806d052e13140e281cd025e0d5c93b843b04aa125c00987b516ee19aa263c1cb098b11bc3378407168112c617087c1098e3ac215fc4bd096a1adc3ee868f057e0b84262806c857f1f1473282bf057211bc14b947e80771aac35881f7102612f425a815502fa08ac6dc8953114a00ec3e28e65057e11bc23581cb039a4a2c0a7403b85860b8411f806d068e00ec11841bd82aa127424a84b1097a06f40a3935d02624d4421d80051346055403f83630866177470a86470cd642242cb8ff10983374c13644b1897a4d440f9813f095704ec254ce6f02f9129e325813a893b1c4c24e44958e26125424ec80703b91256389845700ba124e4038146891b0edc21d4143827a050c2dc4329831a0ca2244c17d28aa0552152c22b2949038615280e0890f1a3425a86b489070ed41e5880f028d11ee9ef830088c7142c1cd445d8d1a1f8a06dc01b0032036a22dd3272a3202a2224c5a5027510be0f992bc880717741b1840b08061762205c39b2916008a201cf571ba6536c1cc430390ee1912148c5ad027508660a1813d0521082647a82090a2a186a104c8f511ee39e417d8904824305540a687150239040657f871515f902c64e28af280bb055438b814c8013086409884490fd62614b05800918de23dc201807e80130024bc0805c8013048411989bf02422a6410c8131154601740088aa715561c9cb058d1b00fe261c31c863d0c7e1fac4c28c01131625c44a0869b171a436c3ff83cd24b2191447d9101094e0024184405d826208645518121153201fc552844900ba02c4555842f09021fac6b289850c72250454e809306063a52058c07f080604c410c84490fd62614552807f12ee048454c805d0162466c54b40b1870231ba02ecaa502622a8cb0589bf154e40cc66287eb2766346c4c2898b1306074c4a0895712e25ae45ac805d23762ec47d88d270412145444a88a70e3a1ddc1278143081616d417c80a5020202c2227c5ff131d11260908b35026110be552813115562cd4af78d6319e908660908131043211247888b35089e2a742178457869a25e4373444f82422aac0988a99152e01fc31c8da8889308648cd84490e26113c22b8a9c88b323d46f1897705f210c401f44578262024c3eb8a9f1b3e4f82227d68d0261112610c812102622cd40988aab00fe359431c8a9d01261f6454f84479f6e4f8210cc2190262048411984458fd62a7c09889bf118629f221ec9850c2e260a10cca9f085e40cc3b28131043243842fd8a9d12f2573210cc68b02621c2c10c868b0976282a217ca9b24b204c2090c231024204c4217898513162e3421e8a9f2ae6180cad68a62887b01fc0088aa510da2a7a201c5ad153d048603f8a9f137e2a9c2178403080e10b496c8c6f0ab20482217c7eb0261101623d937888072a7c09889bf14fa100c41787651185100e53e823126f2260c5ac898b171a04c44df94b50456230c55287650ede426c95b8a9724f2286c1ebc105026d0f262d390ff18550d461aa835102f90ebe177904687531e9c2a187aa874b0d8c6a542d986c60e6a048c09105b1017602c805c80030bc4000403f8fa600fa028c051100d066e0da819a807b046c01e40038e2e000a1d1c60d0ccd006630680188037183400d439d8c1a14ba011c63300450e6e3168022873318bc011415b82b6008a0a8c1510045054e0a9802282b3056401143978a42008a1cac65d00450dfe32c802286fb14ac011437b8a3a008a1bbc52d00450dd6292802286e716f401143638b6e008a0c4c0270311017602a805c815f104c057431780120c5a000c0011441089e211822680a3014440540378fa200da055c0ab0299037e9d880de822b041408a419b8c9a066a1b0c36121690d2e90d8130869336ec0a3433badf604ea19cd469086502260448178859b169c1664337804a))) (q (q (ReplayFast.packedGroup 6 0x147e0748d168a3b25b420389571c2246f226bc48b23010fe68cc86a726be201c40583f914be15542a984d7215d120e241813e86a30d4459b81628a2f00346cd42758616147456b82750a2d147658e867b0dbe10cc28e8e9f26491476219898f0c06202c53d850107e5145e58e867b08661fac4c28c010dbe145c54a8faf2255145e74f8b4b16611456219844f163a1fac4c289410a223d544074511988e0c2c2d183b50a2203142f184b7268e3dd476745119a5e2a52227c30b164a3b6c13a84330e82113c57484bb0dd9113e22784328a1b0d8c2ee40a5814a035a14dc40f0535141e03685dd0302203a191c6df005a05e437783230de1018e09c85a70dbe00b40bc8871110e4aec4ad892f08421bc4031863b01e110be217843a83af103441081d7134609243314505839a3d22280c1cd16c513fe403880b052a0e6c1cc8b9d2dfd13f61be839a84f3165c7558bb304f215e433844dd803a3aac5d9806907391346a0687e12381132e1ba870e898b18e4775403d807a2d42260c15309663aac0ad44b386ee1a44384449396ba125a244c37d00e9120e739813a856b057c1b19273056911d68ff881710ce2062236d5c9239a004c1b9839507350e861be91cd0741119e3b6814c88b31dd435143f78c8e0e6a1d9c7090c520dd403643b1820a040c0f443a785da23dc69988711e3225b44d1893f12b61e9c6908b4f0d3a1c8437889d520c207fc2b243a186e60d361be837f07350cc61ee83df26e90c863238ec2860b0d8c7db42dd80ea0eb215fc78d122d0ae609286b4856b056c1cc4299a382044a133c59f0d9e5cfcbd242418c0204ba104c13b22f634f464541efa33610ea0ebc5a7081a20844d188f5059a082208fc11f0a0d050e1a68112824706f409741218bf204e205cc5970af65b2cb20403b85be0ae43e4402d8e2600ec0a180b900fe10cc016849d197a051c02e800d0242099c09781d703da048c2cf829f0f9a0ad4009837f03ba15ec233839b03d60dca091c17d0456055409f943b12a622940f782c30245075e0be83db05fe01fc21981550d9e0fdc09f8953045622940eb806900d6099c097804706ae09040fb832d01de4f7cb4a426787b607341b881dd00ea11b20f7c04706ae090a0ebc6cf02460b8416f806d03da072c0ee801282470f6c1829416824304c405c802d0286127465e814702aa017401d81390242101c09181d7025e1a042248c0883db0e5496841d7839a07740f68013072a393c0eb41ed839a0b7c7a4940483bb165c1d84123817201fc2198121084a108c2038131005a050c24e8cbd028e01740aa8179076a0f4c198871d0ab2048c0e6932b0026075e0ac8395075a1f841cc41238246004c0e2814f08d9048e16f814f08d5048605c807f091210ca016c143005a07748cd8120805b048c09882ed046602e403f81bb02c605542198143007604e40bc87130d2e00b40a3919b0906053423890750e361c646a089a5117e3ddc7b582be805b04c4176816302f21c9439181b704f6099c50888bf1eee00b406989d882471c4c0a180b911be01fc0a381bb02c60554219803b027205e4091800d138226944d18d3b180248341988e1f1081048e38981430172237c0a3805d03ba0bfc0eb8123018a0cb418082150926116a0ebc1550e26050c05c88df028e1c9402e81dd00fe0bfc0dd8433070200ec09c8179076a46cc2ce81ed03de35542ab81d7001a0dcc1cb8ed72466056c17b864307660e641988c230517229c14c824e83df01fc0dd843302aa153425981ef02b60a2c110800d2c9107be17f807f0766008c13687dd06e6308c109947883db46cc2ce807f0866091c1d081d70a9a008c13687dd06e60e541bf821303da51da0ebc1550aae0034285868110862702091c713028602e446f814700ba077403f81bb02aa10cc01d813902f20b7432189fb03ae091c0f78d55001a0dcc3408ed7138200d44d1847512ae048c37b850b004507be0aa807f03ae0bfc0dd8321024654646b78a5518461302091c2ff074e054c0ad81590d1e084c18093df03de0964a3b8327024601b42c983b186fe19b2190c07f086605e422c41d785fe01fc0dd843302f20eac19083b114aa075c0ad845988ea00d476b42dd8e26050c05c88df028e01740ee82ff00fe116416e83ab06420ec452a81d70927054c0ad806d072e1674259855685bb1c4c0a188df048e02e403f81470376058c0aa8433007604e40bc82dc88b31c4c0a180b911be051c02e807f03ba0bfc0dd816302aa10cc01d813902f20a0c10a8297048e0b7600686811dae270491982f705f226944d183cf123a255c19885d50dee241c3bb851122cd02e638980b909250a0e14182dd25e102e60aa803b028604e439284c5017205e4198887f02aa0e042d38639086605f40bc8db908b2252a05cc4c50996017401d81390902050c389816109a201b405c84dd0d9e13ee09f84f38bf204ea26ec59d0f9a1f0c16f9407002616042bf913909fe04fc96e8607025d02e62ce81c5039a012ca0b86cf09720a7c3e680b905be15fc00944d180d60b8426881cd282e13662cf8d9689a350149128e65092e004c3da8b770ce1132e2628433007604e40aa81430702003431c85a708661c940bc8163037648cc40c83cf13460cc443f8458898b0174240803b02721c4c09d84c50eca0a7c26344c58286) (ReplayFast.packedGroup 6 0x2c2080c3750aad03663b6800f211d02c600780c7016204840078ef92af203640b18139087636744d282f5039d036600782852012003c60c800f211e138c38a80d906d6143c0078a8481b31da43f58c4319de43344c289830abe14fc2c6895717ce244c4ea8529120e17d2058c00f030203640588101160102c60c0800f01b200b42fd80b081b30e0477c80d9086604e408e813b026205542d2814d08e20e9a06cd30f2af204a45648aff16022bac57e8a9f053a2cd46c280d9187e310c27785a7035904a682f85fb025103664c2898b130625044ab884d12e22f9c39080d8825304a457841818302058c016815508660534238811d02fa2f3428e96548303003c987800f2af230bc142416b872a004a0abc4e70f55052e132806e827b1a2c3a083a1102211b41ba9346825327145778a9d0cf62cd43f58d1b130a262c4c1820703fe255c4b88be701b10486094813f0276003c0904129801e38f2073c0350e9500e601c88de81b3348483a876923da06642a140a1914e0ef204dc2f106a502667c68b8f0b51019e1ba802300a313040ac878a8073054c602402b987e14d2007c80b100e003c620817f21d2201c405800f1b9e3c4408988070a4e00e2007c00f100e31dc405807f0056052c15980510bc61b5400e87d9097612dc06c8d7300da1d741ce817f0cde1984a108e3a8057003c403880b00562d543a392ce8057003c4038113005630143aa8a32805700e407187e1100e31dc03f83f90eba055c700855316c619ac0e1865f26f200649738ba2801f003c01580670b3e19d404ac1c91882201a033c3f900ce01c60b18433029a04c44db817c80cf00ac00783f90462019c55682ed00e22c7404a87eb0dbe261404c85110a2a5a2424c8cb480e33edc25d8979180a1bb2033c00f07f208c403380712f0231bc513809906c614bc4c740998bba03140738e9d2d1101c6007802b00ce043c1fc823115322a9ca6f8a9f0fd626144c1898d11aa2f9c42583e922860d8c2ee8c35018a039cb4483b5268e113460d8c6f232628141c8406787f208c41b083f90462019c19c836280cf00ac61a80708057003c08783f90462019c90c919b074a31bc513809902f2058c09f84330262055421d802b1342352a015c3b71256192c4d289a3134e26ac4b288cb11aa212c08191231a6e0e3c226802b027a28141268249036610c43be84cf20ca15ba04cc0672336289c007947b1e220fe48cd8c6f074a486404c809b0bba178c26b88068137466c1fc8c6f046203140738c411d3a204204ccf9b1ec5019e033813b07f2019c0988163001e06ec21982310136026421d814d014204a41b1864b20a605f2094c3f917a637cc3a0868b02be0edc17682310bba141c06280dd04b61c2c3b293e919510286098843b076e0bb40a6811d0142168c1b1864b1b5502862ee85d9018a40b4189840b25c622ea04cc13b02c60fe4118809917a61d040c0934706c612f44958bff038d0266162813105da05e408785c3023a0284b448b55076a4d1c13a892b0c9647144d289ab12ca19f445f884b02060264189816b0899026e0a6815520ea269469d848280cf0fe411880670dbe026c5e983b5025231bc0f88aad1f8a031422785dc83e3019c04d8129144e0fe40f88363131e24ac4d28c310bfe2b146c28a9a83e30fe45e98c6f076a08c42ee80c51f8a4f6a094c7410d162f4c9a384bd0571026e033800f021e0fe411885c30fd6260c4c68b591096026c5568ad705da04a45138ac319d20edc66f8fc502d65acc11680a482530284b448b55076a3f1406285dd0bc61b54071902d236d026e1fc82310fd6260c5ac8be7130a019c007810f0252289c74988190c8e07c4495865101362ad20f8c363205e0e6a094c0a1058a5a245aa934704ea04a4325911f03e104a6b449347131e08ec13281291ff10fa6a6f83f484eb0dd428691cd01b9019e007806703420fe4118827503020d862018339985a148213ac231131e17fc5628ae304bf104c61f41818bb21b1425e86ad2691019e1fc82310fd6260c5f38067012b2ab4592833904ea3e92033c52106c61764816839b0c8e481a007c113001e167c857867502fe202a007c11307f208c40078163037610cc0a6813b02620bb40978d191192232c62389a520ea24ac0aa83630bba0314033848d0625003e08983f90462148c04a8fb709761d04376800e812b148c36f811307f208c4a37898316b20254556852d00ce17742f184990a2902561fc946f1306152c4c6884b16b22f9c4c28c471282148c0898231030231bc513852504be32a4af4854112562a7c5648ab506c247841db8ce10129060603385dd21c6038c325911e80cf3fc4033818107d249b40a54067ad124a9c033814a8a972d645f3852302260fe41b185d90bba12b47f8802307320df432383950026152c749852c8a97152c18395188a470fe4291946f13062f9c290952a8a470d8c2ec85dd1fe2148a2a5c363268e2e7406c90290045150e0708bb08a8329b44958a7a8a6b2cac4958b008a67576455e452f985a24aa296cad70a5a29ea201c363080514b65618cfd160d148e0118f57073114862918521159114ae21a801a8a5314a45678ac913ca2b42294c52915fe2c048f58ab48a53192c495900b2b1e279455e452789ae178a292c7a91579148e32592068a432bfc580841320e9)) (q (ReplayFast.packedGroup 6 0x35a000c7eb130a250460091471cc6391437488850c8a23d4623836d040a26cc023809b00020fac18888770ff64482042c1cb0109096e0ba869d0a8a09f441b424d85be004a124c76308b23134825423d8b4e05fa11dc00f291d00a6118823d0052047433c8139026209242e285d11a6622ec11d8314849308f4014811d027204c40be8679040a2f7488c893f0b8e34ca11ec02905da04c211dc20502f9081e320853881a70f4c32180d32021080e1e88207213107c66888d0513820aa442c402980522a747188b9515de003c57b89cf0fd626146008c471e6e398c0f887d303620ef45758603000227d20f8c7eb03df176c4c241c3909a49046008e631e6e001447a864b1c8a24ac1de8a3510fa1ddc23e92b483630f4c7e38d7e833f054c726805080534d8cb468d1303021fac4c28941190200a42874181801e09fa058c5cd0d3500a61028ef3130a25046008c470f9e398c78b914722ae0ef4014869e810b0f7c0d8401d801e2b3458d84811695003e0078cbd0302003c0588e69010a05f4098811d033e10ec17781c3029a007414890be810b070c04240b1801e3b6c0e180b1023a04e409881e7016200b422481dd9b4605f20ebd5ad14c1018e0aa800d0d02018a0e3c681206210c437741c38ea6003a0d8c07508dd02c60078c73010b003c65e8084812b025457f4085836201fc05881c31f5e02120e1c00f036202c408680091a2601fc4038e69101631bc79283b507e63a6428085550aa616b42ff804b0a12080a0a8c4b502a106ceb748a7282b313f41cc81590025030e75180c28363003c65e81b1261e06c458e8b2b001e11047748e69152a06045568f7516e642fc6cc82050b460de44a341b1801e32f40078edb001e06cc71e80b7039a00bc764898317ce06c4190866e8363003c1f081cd10220184733875d0b2a01d40d841b3801e007473481c3036626946188ec90fd60fc42688eb68387003c82b8b01039a17fc33a8ae30b3200bc9c78713010906ce761864b15fe3d2c55a41ad954e0bb4767418198e6003a078cd2113aa191c23140b19db6003a04cc5a71ca100760078e691ff60d8c4038cbd10160a54a2583f308164c42007c0991e1e03c40b181ad0876102400e800f027202c4118800900fe0554340818081e3026478780f0835b47a404c417f9e5a1e8447b4099803a01fc007817f0272169c08e816302f202c4004823105da06b436f80112f02053421d80990cf234cc4438409076e24fc45d88d7062637241c78f6b019a37c449988a7144906b600e80b1001205fc176807f001e04e42d3811d005a079c699893f192e05f20c0c3b705da169c0bc813b002a0ebc2f585cf0d1105fe00e80b10012204c00780f12f020a147c8817f0bf62ad4664931c82ff38c498e8ab281e302c400e8009166a204c0078f9101e20bb42fd8e8881e34b5457840b18d4e466400e807f001e02c409c85a703ce05549a081f310e2256c44488f304ba252c10f893f087600b408e817926be053409d8767252235845d885cd0bd203c2058d199016105ee54294371c56303a058c01d1026003c1428f910d4e0d549a08f2505ea02c42fd8f7b167902c6578914915dd025699d9674810709bc4e940398376206200ec0392432003c00e81390866058c01c800d0162020c21d817b0c8e19ac337859f012a505a058c00f0272058c05881ee82f7169c0aa8681081a00b40bc81d72576208431d82fb05fa268c4ab832281630554006802d26be04c41778681081a04ec0e785a511ae256495d8d370dde191c09a850b04d9007601c9219003a003c987401d80723c4401c879f001e3be400e80830162271c5638acf159a2abc2d3935f15322cd46f0893f113a22ec3028cf70e423db4270860910a222d40248a81040a41b2058c083003a003c058817f1df2169c0bd89a5110e17ec994417fae6e2cd4616908082f74f4c3258aff2b222ad2090cafd1dee45ea00ec08300724d7c799803926be04844c18be727a6191c27f8373100e202c00e8c4102f605fc13681dd0a6105761bf879c827b1d9414f9738824337cc2b8410182b20e541cc40b1a6be00e2041d19b00730d44007818102c610cc0a68139027606ec01c843b03e6020c0aa80b11256269446584ab087502c60588741024220440808a5f034504062cc84b90201020e2d2817920ea26944d189ab11963ddc6f1884b1a1633f408281030eee222c230817c8073003c09c85a5037610cc0b1817901620e0401c8741027a237c495864b026226944d58965010647f4342868305da22fc42581030c7618dc4dc815c80730e040dd800f02720534219816302f202c43fc802d02aa11c483a89a5134626ac46588f512ae212c0d681310072192c16685fd02fa0b440b6844b08a20f6413986f10de61f4428989e1047a27fa0d6d0750b4a269417691708303003c987800f050a003c0c0825f2109060612f8af280730bfc1f3803911be0eb4a8c90c70eaa308c52a801d0a6209b20abc64f0ac6186a06cc1b9245d02c600780c70242138c00780b101b205e40b1814d0272047409d843b0b4a055c6ce89a51346269c69d897102fa0b443d583a90cf250c4818859b11ee163417e82be82af119c06cc0b1001e0364142800f211e055c55a840d266630fa0abc00f02ae2694618922114b1055e2fd908082530ea40ab40b1af02) (q (ReplayFast.packedGroup 6 0x1cc43998679026200a42e180ad08760bbc002894b1346166c920817d040a281c20e89e91176206c0d58d330bde1b1a0d5c147026210ec1e082ef02f220dc7f481691176234c6999023035616bc2d881d9084207a20c9c1930c35003e007843e8607003cbd842fb801e572a16ac00f0b1d0b360078cc68597003c86942c5801e51f20f2c00f03c90afe00790048573003c5d642b3801e39b2154c00f0c490a76007839e852b003c68e427f801e51ca0d7c00f035d06a600781a884fb003cac94275801e27aa139c00f1645051e007814684db003c56a424d801e2aaa122c00f14f108a60078af683f3003c59441ef801e2cc20f1c00f15cd075e0078b048387003c58d41ad801e2a4a0c8c00f1581056670e8c3b13464324b3041378e6614da00ec18b0ad90006007813700fe000458d8aa3003a2c5c3f5898515fa16b44ed8c0120720804722864513062d6423f8b3d10c22a2a09bc00f00022c6c551801d162e1fac4c28c0120722634425898317ce276c01485c3163a04dc56681f923262d2c396826f106e52042784137801e2c5c58e95c716361fac4c18be7102e191c0018b15187e101c4c2800515722bf4977836302430b640ac837706ea098c0c8401d801e00045518b1b003a0044240812104522b32090c001003a003c0088afd0bfe2b7c15183b9039a14145ab84050ec10076007800115462c6c0148b1d026e06b477b8ef9162a120400e899b1326256c5f386ef02423874285836307ed06b6651800f0dbe000457e8137159a2c6c58e879f15461fac02ccc0119a62d2c2a48983131a2f9c42589c91bf647dc3b1871d1222222c39a8059245e180c0dc41378fd6261400081ad15fa16b458e864b13b61fac62189830f022f9c545847f1bfa04dc47b41ad80022a8c014800f16362c743f58985131600145c68ab9015a3bdc18d9412815b0d8c0cf80ad0912008a056c067033e4d441d6830706ee008a033c73d00cd000665181d7000202b4014800900fe170c4a08c8103862c042d681ad0e4e28020ebc001001e0024176807f262a3aba056c001002202b40eb84810022002403f8ca30cf225046008bbf061a23dc2d68ac919ca2bfa0ebc0ad0002003c03f93150cf200240f78f32815b0004014800903c6004424082451296232444f8c99088200443cf81d7150e2bfc1028c972752251cb3a88c505da02b411587790622496c1a0823f032a0b5a0ebc67900fe16b42ff86031b46075c54142458cf201fc4a08c97150e16b42ed41e3801e0004004958b1946003c54980111646110433c8941188e325c390871f0fd6003c59189eb00fe260c0f787d30622253c1df81e3060508a66b18b4a838719e43f589851802398c4a08727130e280460f87ff0a8a07fc0ba8303091d06461838d2c82331ccc3ff827d0d3902f63f5898317ce262c5c68985017a0f145c540bd9802342433c86e11e6e28d441d89cc800308a405e811900521fac4c28941188e000454a820503220d9c56b41918fd626144a08a95040a307c5958c970e2600145618c811316302c22081c303222c1a0e1c363048a04040848050832325041028bdd183e19e460091471cc616b472288f709c2191404d8851116a126c8368603009100060078029023202f411487eb130a00042768a8f1306247c5f3898b171a2eb433c86e1128232040e18363040a3eaa000c7eb130a2504640898d1096260c48f8be713162e3401480010cf21b84920879f032230047318a87150237ec6698a350e3a0b542784191988e25041028bdd06ce12641398ac880a31e2c3e187c50b2e0932000c7eb130a25046408983123e2f9c4c58b8d000a19e4370800114fe2a1c0e182451e4500063f589851316302c4c18be71282320479b8679171a1b84220879f000a300436f85c3040a325c3898275131e2ad40c8810915b626cc02882051cc639141de84e1120e22d428c800120d906464a0820517ba126479b8c011cc623d42e184e304da39141b283bd0c8a194447e88fb10360c5c8558191094509d64c28941040a2f7424c8c811306247c5f3898b171a09ce0e1826c80a30404028878b07321f141bf824c84db0d8c2ec41c38cf216b447b82f3038508a600780bd023200a4966960b045209b454f426f8fd6260c5f381df077a0f3c5c5426d955a1fac4c58b8d13062f9c370924114fa26144a08fd9137e09b454c8dfb146a537c7c9426d93062f9c4c293e1152e26fc12285ad11ee0d2c6fe82f905ee2162122c36302024654874837f258e004a116ce7100d908a655687eb130629f45ac8938844b16bc2d88809232a20f463e40bd823200a42e18225017902ce1de8431114e02ca112c4811df21fac89589851376282454640bd89022ab45528a7d25621fac9d98c43017a26144c18229044a2504600895717ce4a444c887ff175e20641c285648233003c33c8b31152600a43f58349130a262c4c1898d1282311c6058b8d17ce212c13681192b96303a08cc00f0dbe2a4cac58bdd0a8e19e437092411556170c3cf822d15aa04646fd8b0482331bf44b18737078e0b2c91789dd008e0464122422d801e2aac549958b17ba151c36f879f045a27ac22082ed129d08b600789eb045a3d1c4cb426d801e19e459894731a8d08b61df8f6084031cb431e8d6481af01bc009404780b208041658b910632114c17981b9045a) (ReplayFast.packedGroup 6 0xa141e5809918320bb410189771309080e60c868124420f2454240dd8122115c02180770012037404987d9121a0bb47ac8e0681bb0244021800908ae037203bc043001201dc09d807f0b5a00440aa82ed12ee23240ef812f010605f20efc01102aa01fcad684a9027d01de03b80bb816e56b471e40778122115c08980910086002405d8c6f193201dc28282551822073405d801108ae59e403f8681252611bc1da95f900da5c9c143882d16c20b042ee9117044203140e88313118222ec5c68b591a661b1c30885ad0b6a16cc2b589d3156a09c419d41738bf608a206cc27d018f24ac0eb40af8eb608b2023d17b169e2ad2021c043008e031c0bc8163028e04c4219813b0b5a02ba063c047027603640638138827b25a440b40d982e6024422b81130177115c09e804d017501be3408985130630044ab8be70ffa1bbc3078e1c808f010c037804703fe4f6ca3d890d0226043c3f583cb130a260c4c68c01188e2f9c4258e4519a62d2c22a8a3d23ee077c31e888b01b20ef2023c06f0086024422b969108ae4c3c22b818108ae0a140238d63135d011e5758603008d07c66bf8d65130a260c1e683cf123623d45f391f7210628f40eec26f0ec6151c29e88811701011e56389cf150a0f2c9108d7f130a260c4c6863d188e2f9c42591f7147a011c137406f8122080c0b9806f03ba38f40268113017707142828401017507760378e3d00de05cc0488113027b0734282804d26a202ec995874f05c2124c009406f8122115c0c0809102e6010c09e842b0122071436781dd0fd626146008c2b23b20ed4389846f053e0b84a038e1b00de085c25786bc83bb115c57580d70c961ce45ed829e827b1b3c0ee845709c6035c3f589851316260c6008b8d17ce4764389813d22f60fb20b9c1f102e5080ea3d8457261d07c60f896910122115c9ed41f1812207c410187b30301080e22b87b303fd07c6b10809108ae532a0b9c1730875079e279813882e704c40a3800511920bbc2198f0902f9053e3f58d651afe262c4c183c5171a2f9c95187ae81ef17fc0f140dd8f66532a05cc28d0505010e05c8043028e05e40988433027203740b1813b0b4a02ba06ec0b90086034609c813b018f131c09c813b2b5a1252041c2ed054901664ab84630ddd010e05c930f01725a4405c80c70086079c02c82850fd626144c5898318022e345f380831e2e2d2c8fb87af183101664e78ac715d62bc406883cb130a262c4c18c01188e2e345f38b4b19a640d46fd8549106e05cc18982f105e607c2021c091018e02e40c086970dbe010c3cf8ac715d60164068d2211509010e3f58c310106010c142405980b22612063c091018e034406e87eb13162e34a908db92cf1037605c80dc81af2a1407b8af081a31a2c39c819f074201d406b957f0f160dcc08040c78172031c05c8091029e04c409c843b0406034427d4203828e00144d188eb07820bbc0bc816301a624d42068d9d1d061134610878309f103460a383c1028604ec0aa85a50d020ebc06895ad025d053e05c8e3d017202442cf86cf01ba053c0f3c23b0451053eb4895ef0122588400288eb134602dc142840d2016367422586470eca0b0cb85937e82871b3c2cf81dd038a0e5433840ddab5a02da05cc09108ae02e406e8147086604fc0db814f028604ec0aa802d001a1a043ff82b11331053e0a38163026205e41b1843b05de10347ac8a0e81bb024422b947b0172024422b80dd0fd6262c5c6814303ce053c54f8a9b2562323455241e783c6075c13f8c8d04e5053e0a1845706c6044c22b87eb0d2e1e7c88b868f24e6014c1088c4b0442262c5c68985121a341402c8afe82870d8c080868b0e721e2c09584b30719037605c809108ae1a5c3cf87eb27b607fc0f386df130a00145578059156902e6048845706c602e40a7843b028e04c4219813f02760014269894b1a22055439c834d01ba050a0a7c09108ae053c0ffc1e30bfe075a0a7c09108ae02e49ed84570fd626140028ac303fe079a05cc363020202e400982df00ea04ac9399117029e0cc423540b986c6165c1bf96cb07361d6c1bd80b883ff115c1b18739069a044c06ed08902be17741ca910501b9079e4c2898b000a2fca0eec73900a107666dc8a6081af067cabf870b0e120ecc259826306fa0f7c06b41ab833e09841bb837d060e0b7207bc7eb13162e346dc409180020244008849d03ce04c408e817d05da01fc10282911a290246000809102c610cc098811d028e05e433c813b03760bb4057827b0b5e232c69d859b13f102ee0e6850526a201b465c80bb05a503c62cf90e92b3256b48ca81cb00960e8c2be8e4d1d020762048c441000210cc098811d028e05e401485c3027603dc0168155040628244b689a30356053423889e51a421c043d383630caa418438e88b30122366449f895501e106ae01485c3000204c40bc811d028e055450489a31296055428b8e1d102a04fa07bc001086606bc000813b0052047409886df01ee06ac21d80ad0b5a19e40ee41ab828e080c33c817905de00141e0925f1296268c84c89991326166c92081ff1286221c46982250d3616bc2d8813f09421e3445588c72bc503de000811d0cf21e7c09d84410262051c39981ab0b5a05f410282ed01ed07668ca859f21d25664ad68ea103961e2c02589312c8106ae0008147023a))))) (q (q (q (ReplayFast.packedGroup 6 0x262c4c6863f1802311c4b88b8d109640e45a5802509c2048444682ed1e5a0c4404882d1061e114c0c593190371024615b81888107001c004804305da01dc00282330002381c0628cad042d01e63b38717281e581c70f824e80ef001c004800500862b4411987eb05da01fc4e38ac90b5a01ec54040718086001c03f8009211e204c7c883cb000a2cd46c282011afe26144c5898d0c7218fc6008c4711ea2e344258aeb139e40e45a5965f09c20ef43228121111a241ca18809b11ee0c440bf82b7263201e4168856c800f010c00280710086001411980010d2e001c0f78aad165627bc56b8d8507960bb44c2898b130626342c18d7f221206c46008971171a2d644259039169616a439681210c8a138470f88990ec6082c1158f651e35001e0028233010601dc0988007014a2b1c2fd8090814b05040034091800a08cc56380a5012104c6003813102830014119825e800f001411980770106010c4f18c25000d04c6002823300ee020c000804315a23e0462181990c8e0c1476982d882434114155816f09c101de0028043059601da041c0050086537c61f8aa6800f0014021930d04f62b42002c231000e020c03f8043029a04c409d85ad05da00140aa914502f900160418005085a426c0ca80b702421e4c95b4121839a223a082c3dd1c950016041807f000e050409d85ad008605340988147087600141e0894b020a01740aa8681075e544c73980c5132604fc4018639195a04e2082c007087606540828138820f387c0834105800e04c417781470782020c09d807f0c7200144648043029a05e41e48c2b020a1a0c3428999019a20240be822b16f2106420d821d024106560038083028204ec021909b0fb23edc09f8601025e0734029806b05c905060038029023a010c003814d010604c40a0814710ae05f20a0c1470e4e19e403f82ef078204ec2d68f190faa12644628d6a81a7038c88b4083800e020c09c813b098e138c0038131008605342198083027204ec2d2876d02f2051c0be82ed0456089c0698d451a821a14212812112de26644d2901704521c040a04121919634ec9248107822a1b22041c0070866010c0d7813b020e05f40908082830b191c02c4083800e04bc0de8007025e010c0d78433029a04c418292ef134a232c04141218086001c0a6817d02761db40988179028e065497785ad0c9626944d18d3b180223d44ab90391c8a061409f812100ba05544bb82f3038d061697789a51a761db4b5541218d1625e425d90e114161c3c98386bb0a1601d431181352afe5a2a083c04303450416177822281bb10844e640a58c72169c3f58849130a260c48d8c0117ce2d64125822923fe0cf203dc22b130a260c46188f716b21dbc1eb83408063180c0eb40078086001c0fc824d04ea110468981ad0fd6260c5ac807b07020bb401881d680f7010c00381f9049a344c3f581ad04ea0644177954f08361d640eb40078462001c0048aad00863e64222402786ee3bea003c1db0702000434b80dd08821fac4c2898b1306300462388f5171a2d6481c8121040239140cc8025077a1914082890700f616b4a18809b02fe330c47b807910c2001c012864501361ba443c869511361384470820b0bf60814081802718fd01ee3f58985180240e41008e45188e009427088e10c8a11041c0819913062d644c58b8d181625c458382ed1c3e3cb443b8cc303422bfca108185014a08ac2e086c9084e01ec7178fd304060502052c6450f1a0bb437488790d2a226c27088e110f6082c1088c7f22ae041c013c0a5213a109a012c025004e31fa082c12103b603740cc87650ece06842d687eb130a300472282012072260c5ac84e10c8a0874082842d21e62d8495b8a8d05da218447b4105952a041475e41a1960e2bfc21682db213505063b182c7025101e62d680790c9a05047fb41998fd626146008e45040240e44c18be70eda30fc9778849102e06644e984e123fe1d8a090c07f02422c1c0d08000824303743f5898317ce261462381db00021104001876d187e205c203864705da2f5c09095a111860244575412186c604847db9678845b2c1c0d0c2e700fe0d8c7db81a084230bb41084091987e1db462181990fd62614600903913062f9c4c58b8d12e2311c8968f1705da108c5eb893b124e0242114d039225a3c5c27041db8002037402181db137e00245568a970fd63e6461f88db130a260c621842118022f9c54f865308862a741b1844683b7037422087eb130a260c623800516b22f6453f8ab518de00c6115954f118600c492440918eda47fc048410182020d34009419580fe0d8c88b812b24e50376021905700862a9c68987eb13062d644c58b8d01ba0e04547898513c611041148b2b00fe0bb4115954f16023cb492488c30bda040c2f381951c86076c3c688e3084d08a60878043154e344c3f5898316b22f9c4c58b8d18162a3c220822b09b60c941a788e70e960b5c42982432ba20122112c6550842206a10bd5d115c5081634a864511360812108c6950c8a138444d80fb040b082c5b8878c81f708bc70f834101f60872101c4eb0f55037655e836d151d0246270883908ea1eaa03bcc3f03f1010e1188091028e01dc0db8043002200b40aa800905da01fc340813b0b5a43d2048c09101ba075c2ff81e308ae060206ec04300fe0044004807701ba) (ReplayFast.packedGroup 6 0x5c003c02b000e2b0c51382f52a9e2a52003c0770056011c0038055006e00ac03b8047000e015c02acaaf138e2b3c15f814e800f011c03b800700aa00de3f5840d130a260c4c6803718022f9c42591f1181a420c4e080dd2546478c2a4886280ab01dc01589c301962aec9088a7f131601bc5c687250e464ea41374007800e115c04740478f3e01dc01580070d2e1b7c023805500ae1fac20683bb130a263401b8c01109630ac8f88c0d139e01c202bc0770056270c55992110c72169c0f84055955e271c56382bf0b4e35fc6b287eb07860f144c289831862290c5f38257210603749518145071608f43a54047800e1ce434586df0f3e01dc34b8d9f0fd626144c18c0117ce420c0478a3d23ee1bf44b180bd008e47c402a80570e6902f639c868b1b3e532a047c02b121901de015808f00ee026e4f78ac315ae23945954077811e005e0158a27002e001c34b8c3f157a278c03b408f811e026c987409d80021ce434584b30e124ec43f183730426355435b86cf29f9026e047802b000e026c0528e3c81371fac4c18be713162e3401580070d2e027404d93d3015f17a468840a580021a2c39c8266813b00ac00386970fd6262c4c18b8d17ce4f4c04d86811a0a270437080ce8137563c55d8acf13be01da047c001000e0d8c1828298808f103403b403180620912015c02b1586011c0478b2b0fd627bc54a82f5160e16b403d408f80564c3c000802b000e115c15d9610808f00ac11680068057026c023808f0fd6260c5f3841d005501a600084bd00d61a2c3a1806906560322047c0470136001c095808f1c7a024604e8000811f0c14013957917d501a600081252515011e04880471c7a0004048809d008f000400387eb13062f9c09580470eca023c03483ef01d60c0407185e1096a4ec4a7f86ab0fc5023e000808f097a12d405793b10d6253fc2eb8dca811f00043ad832b011e00043ad832b0d76178418f87e28123001c09580a51c7a000401380c50eb602446aa82130d1e12f4758935d05c20a5c12980bd0b2e07b400940bd97aa0574335409180020d8c06280bd0eb602442f085d30199024600084bd096a1ac404840cd80020d8c35d85e1066602042ce8397212d0316000836303960fbc07581830bc20c040a840bd80021d6c94584870d1e0d7a013c00106c61a2c743834d0da2137c01340a58002001c22b809d805e02da020d4fd008212fa04dc007156a1fac4808ab513062f9c04d92ef2996115c55e409b860a532a048d3b1010253fa012c00106e213a2003c007004a020e0c881ef04da09f461f87eb03f2260c5f3900b1b3a0364323876504fe0604000836305b20ddc1ba83fb0bba1cfc45b8f710101009601280070fd6260c5ac92ae804b001c0128acd1572276cacb8077987e1fac6d489851306263401b8c0117ce212c8f889c100e3478c014c5491485009600386790fd626144c58983131a25046008b8d17ce212c640811924820094b1080bd005208941b28f8b006e2b1a012c001000e1fac4c18be70cf2262c5c69241130a25046008119190226344258025017a0d8c014822506ca470446c8037881a3e4a014cac9077610347418a40804b000400387eb13062f9c33c898b171a49044c28941180204646408f37156a2abc13783632382534a003c0070302001c0eb81ef0fd6260c5f3802503fe45ec13f80f105f50096000800703ae0d8c8e086030489001e0008007163a2ae457e841d187e2c5c3018a71001f0aec0178e3c800f001c5838ac30cf21fac50d8a94800f001c00787eb130a250464080bd0051001e00786790fd626144c589831282300446a8b8d17ce320408c86e1000e00a2007c001004a1fac4c28941190202f40078037156900961b186790fd626144c589831282300446a8b8d17ce320408c86e100e2001e0128225146a0f14003880080e300048e094d4808707f400040378576534a012c41d05ea2f9c5ac8e8d226a3084012402980022acca9f8609005e2992012c1971275002639380ec800f05a47014005861600060218005000e01fc00482330002051c0bc8163036e05341768025005204e434b89af0c720f244cc899b133a2ff463686830d0a232c4b8884b019a1ddc404889500e21a14041820b006e01dc04e4083a27a481403bc76f053501c6396872f066d0096003800900020bb4021814d000a058c0bc8147046601fc09d85ad004a04740388999133622fc465888712e249d42d491690cee1a0c34281f700ee04fc041826b0e960ec444c88612492082c35f920481070474389808280ef19dc8b482ed0b5205e40a384bb0d761c4c0be809d10c21dbc3a540718002001c0048147000a058c021814d05da01fc09d85ad004a04740db8179046640e45a58cd31c8a1c4c02e872d0d1619141de8071027e134c03b86830d0a1e3408180831abe22ec5ac891f10ba19242fb408383ee049435b4077910e2fdc476812080e30004003807f028e00140b1800900860534176813b0b5a009408e8b4b00ba1a2c389807109763edc6318a0b1292057c0718235293e1c3c973839d05520eaa038c001028e001402181a6804b19e4ac6400180020604000807100ed000603b80050466001c004807f0086000413a81f91b0a0bb40eb85ad00f606b2000c083000e002403b83cb000a08cc000869700fe36141008d7f130a)) (q (ReplayFast.packedGroup 6 0xe0420a908303b9016e00289851802476461582810b4e18e448d824b13062f9c47a8c31000e0e040858237064a420c02d86510ec623741ea40b1807e00ac987803f0b3e01bc59b86cf00561fac000898d1096260c5f3800700de2cdc01f82ff050a104c64a88190c8e1d94b85875b0f8e0b0c05c844b076a208a01fc03f030201bc01f80cf0fd6260c5f381ef017a0b2c063403f807e039411c80e500de00fc59b87eb131a212c4c18be713162e344c28c01016203b46bf8d65050241fc4a08c8100de53dc51e80dc81db01bc08786390c7e0afc31e89cf15de485451e86e9077a104c64a8891103206e41ae40b180de2cdc3f589851802001c076806f000e008c59b87eb130a250405840e5800201bc01f8b370fd6260c5f389851282001c07491c10bc603940718499205a122c8c091cd1d2d039600080bd01d201bc00391c10bc6438c0718499205a122c8c0864b239a13d41ff84811d1d00fe03780070702138c0728b37020603ec4f78b1d05d22b5c57c89851316169c31c85fb180223d45c690ef1aca483439881371af61ba447f8679110a15a447b847d007d042e0028281000e0e0456389250b4e0c94841823702e2059c32885d50c420cd43b14103800201bc59b80e5000e03a43f58103130a2c744a0800101d2147c2f18b6d0932209a081cb370fd6260c5f380070086438c32582bc81f701bc07d95a9050a02243f58d651afe0f3c4c2898b13060a045c68be7147a0d9480440fb8c720afc31e89cf150a2bbc02692b90b7e09ba076c4730047000417f802281cb02f4987806f017a000459b800705fe1fac4c28941180203944008473076a067c06d951906e60402072c00105fe02c4011c19f01b6008a058d45709023be4058964e81bb0f3c1b2402386e6008c08083750999036e000819f04ca4a9c34991b30e7a132a06cc98b171a2ba45418db915c1034e000837107b601fc5fc842d0c3236d408b832f08d203940e080da80ef01dc4f1406f80de0004003965b1c7901360698ac6805f033c162836b0d65001e0038b37005e013405b40c5950a0dbc535402f800200bc0268e3c812f025c06240cd857217ec14a404d800e013475b4097819a257c1b786b2809b001c1a38097009a00040e68d6c812f025c00040d386d62a12067c26d06d606b2066c24506de06b2065c37f02d5031654a836f14f502f60008363238102ee3678e1681370004074830101a50256a0880008123000419585d8810700041b1829880ef2f948c64071a0ae1c9c151405588f60002007c2df030d001e003800f0061005e26a8859063a39fa007c007035201bc0ff400780ee005c05b84e3001e01c400b800700fe204c0878f910fd626146008089211e0b34041805525c22a0417a807a8107003c03880830fd6262c60589851802005c4e18aaf156629fc906912d1a5608ac2b3808f89c248aa041cabd0a66558c547407180e201de00b8e3c80e3005c048406f805e000200bc00f002e01bc3f5898316b2086cbcd85ff059901be0378017000e01fc03887eb00ee00044c28c0109763edc2f185a3065603ac38990e11aca47c4567863f138e1d9c340843c80ef01bc01594d480e3000403784bb001e005c55e8ad10fd626146008fb723e21c4c195406f801e005c003807f0fd626144c58983128230045c68b59190252e431e863f00de472c03b85250e4e020c81d807105ea138432280fb0cf221dc59e4083801e299455882b30c02126413b4077800203a487185ff043501be003807f001e005c3f58985180252e431f863d128232044c18b5913162e344b884e3008607448e580770a4a01bc81d864510ee19e409340778002472c07485e32f3612646c4407194ce130c538406f800a320455c8aaf253219e486d8c1f02324404184401780de0004003801700ee003c01787eb1316260c5c68b5900e206cc301809480ef4c2484d4071957a29d454782f5054a2c0200bc01700df044c02bc00101d20dc40e693b6802f00043f58057130a110400b802f128201bc000802f130a2504301898f00120a8a037ca710cf2002417a85a31679005e007800700fe08043f58985128232046008ab9253219e44c387ff0c7e005a02bc001005e003c82b40479bba1faa020d2f90d6a1534020402b8b920002007c00f035a00ac1368007002209cc340819100fe54342d681d68057003c018800105760602007c00f0056044a007c00f000e00440159679008e1a04a65800105ea1fac4c28fa12381015654295d52ac500ae007802b000e004422b8047800e01fc04c8c19050a360c4c2897723a60bd4480400f801e044c007802b08ae02da007c00f000100ae6518047000e00440158ef9090201fc600809911ee474c4808d6523e20afa023c7eb000200ac02a818d130a260c5ac800700223be403f95e50b5a23dc17580472e12335cb6740558fd6001c008802b090226146008055121a47c4a6540558002260c5ac8985000e00440158ef900fe04ccaf285ad11ee0bd4023c001180225042408ab915762efc67a81f7076a0692015c02b017500de64c85d880570004220800700223be4240807f0fd635944c289830c7a18fc4a08c0116b232043ff80170056326415d80ed021500ae4ab894107060e1447b8f2d0b6a184c37a8b1510ca2a3200bc0051572046449240078056020c01580070136) (ReplayFast.packedGroup 6 0x2c2015c01d0022120400b80071d6e1fac4c28c010ffe0ed44a08c8100fe359431f863d1df20444015816f03ee1a74151402b802212043ff8007002e0e04220800502320a8a00ec007070200d42408ef9003a00ac04b80471aca1fac0ba89851316260c4a08c0112ae25c45c68be71902046434d854509c200141de8907013655e4b408855011a17d420b8415175e092458f409b952a2cacb2a8b24812f005c04b401d803a0132028d4990361007602880351df2120400b82a30156007404d9529131d02ae00b8eb68137005c00e87eb131e260c301864b17ce0592028c0510099023e00b80c501ae2be2044c1851c3901461b180351df2120400b805106b60074151405186c6001c00b80950226465406480430196096421481b0806b005c01a8017016e001c00b804b00a2063404780890e7a0602047c0170225023651e83648113167c021811b0f164d5408f406782220d8c033819f02a2060c6da816e80a3001c01f811102563a1404680130f160224078810900a209e4913873f01bd023607d81a50856052a044c00702223a1407d801706c6067c06d81ab038e030a037c007002e044c07880ac809b005c05b403f8852098c0d8403585aa180c15c402b962e2c740018b14803b1fac4c2808d0bb1005e00e81d7002e17fc0f1802b02e5005e00e806f007e033c3f589851282260c4c6884b035a01340fc826d131625c46df829d0ac2075c5ac8b8d038609d41158bbf006a287c62c81fb08220be400b403593224a4429f8034809b00740d6806f007e033c3f5898d1096260c5ac898b171a26140e181f904da09d4394872b006a103c20886790456351c62c81d70ede13540738a1e806b01bc00e826d007e07e41688275000e0e049ce816d02b900be074814900e50076037801d005e035401a8ac7139e01345758a850fd626144c58c0112e2230c2ff80538ede440201ac035003a01bc31c85fb2662359201ac03f005e01fc0378b3901aa568401a8b370bf6014c5834035806a2be203dcb0700062bfa017c00701d200bc04d85e3097a0542017c0e9003a01bc01f800702222cdc3f585e3130a262c24c8c0118161ffc1da81db03ee0ff458b948121f62a2a00ec06f021e00bc59b8b39130a262c6008c0b01120354396872f2b420074142860500ef4834047401d80de00fc59b802f00ee00746bf8b391316302c0878aeb0bfe02ca03bc02f00de2ce459b807f01aa5684987806f007e00d42fd805384be2b2201ac08915d638d4461402f805e00fc003802b024a00d438b96790172068c0294035807e085a017c02f10260334037803f021e2cdc3f589851316260c4c6894118162e345ac884b00ee00d4393872f29022b3457e8a8b0b5a17fc695822b00f6012411f82f710a2225c0934035928201dc60084370dbe2c5c5688a8f160202ac3998731009e287c33c822b12ce1b1c2b584d50f0a00d415082ad02da1912017c0cd007e01bc15c97b30c9600bc3f5898317ce4372066c03f00fe02f406640d5807e423a059c281158e273c5798a85079e1cb4047c08f1a5500760378b37007e043c31c863d0c7e0afc3fd89cf15e62a146c1872f05a22634374884b1122007201fc06f000e00fc06a80b301261f5c0eb81c901ed07b626a80348393167c0f6875b039219d2059c03f1026001c02d8f9101261f5c008806f01aa2cdc03f87eb130a262c5c6808912ae300400383811c7a0a1460c81ed2c0e378c34089770e261d6c17c87fd0ffe058431e83cd0165000622d800083db099c000403d807a00020f5c3290001037e06f800083bb1b4400041dba4a200020e8c359000105260a480008397139400041c7916e00020e0c2cf000101ce0398000837f369c00041bd8b0e00020dcc2bb000106de6498000836727c400041b18c3200020d4c301000103d607a8000834b0abc000412d825a00020d1c28f000106862e9800083331abc000419797f200020cac4f700010206040800083234ec4000418ba4fa00020c4d28b0001061e66a800083074c9c000418188ca000205fc0bf00010016002892482ff4bfc0004171a38200020b7c1a5000105ae9ae800082bf4e84000415d800a0f620a8d1b30001053e8da8000828b07ac00041419d0e0002075c0eb000103a6074800082672d440004131864e0002093c00504190486196800082230bfc000410b87c60002081c3e5000103ee1ed800081db085400040e58426000206ec37100010356003803f00b6060401f8813000e016c7c8801100fe01bc59b80b189023be43f58d65130a262c31c863d0c7e250447b8b8d150a2bbc578964d23ba3a5417c8c5908ee21aa02dc0011926024a01fc03f016207fa01fc0b128f603540588007007e1a5c037879f166e1fac4c58983171a2f9c02d812b017259e4a2d864b1a9d02e600082ff0d1608d405f81be80b701bc59b87eb13062d645f3898b171a016c56389cf150a2b6405c8a3d064a08ac9968b790fa20be4088405b8c0a016a06ac0b1017a38f2063cad915d65cdca1b8c8a8173104c56340a380021ce43459131051e0b8a02dc0050fd6260c5f3898511ea300448d8c3100de043c00383810b4e18e412591d918560a0402d8a3d241a02e4610877f1486095c2a3853d0baa448405180d481731fac4c28c01241a260c5f38a3d23b230ac14085a70c72246c12588f5000e))) (q (q (ReplayFast.packedGroup 6 0x3470e89a31802485402788af02b1010e000843302c604740be921d0002047421981630eca010c0b880e30726295426e4043802e01a490a87650f021e0c021806b0ff9010e00b801b0c7e18f403584e1008501a6000813b0c96264c5f3911f00d1010e0008017025e04ec32587630ae6105c0da80fd1352388c4348113076a04d4953804280d71c4c08d80698086044a02cc001002e04ec02383810042058c08e86790866016409c802302aa00b4006817d257216fc103804d005611cc4cc8d3b015d013600b801b0c86019c34a88af009a0562033c0170036190432184e080b3005c000801b008e04ec1c0802102c6047433c84330b8602f4097817d00ce4ae42df836902aa00b400680590c8e387403489a5067e250c12d802a80b30004006802d02aa0d8c33c80590732252c423851725ca04fa034ce1d02b226944578d3b179601f2025d0830f0226944d18d3b11ea055c36140478002005c00d802102c6047433c8433087610340be92b90b7e011c097813b0096192c49592ad255626944d587310c7e34ec0cd84e10b361d8a025c001008e05f4010811d009604e41b1811300ab167c04a90ae808f000421d8021023a10cc08780468097005c00d80010276169433c8433040e058c2df843b00761b7c02581e5255630343c086551332266c4c986fd039e19fc48782fd10b207a428d849f0909012e0008017003619e42198207027616fc95c864309c2012c026c6550ca61d8a025c01b002e000433c8433040e4ae432183bd120e04ec2d2803b0dbe402c4d289a30b9a250c69d81cf17ba166c17e886b0a3621ba023c0170002058c0be85bf081a0eec1a88de9243a2324465878111aa23b420f8e028077000400b8433005a00349604021804200d600080d08043000400b811d004200d40be83810cf210cc0dc812f027616b41158601027e03c40aa802d001a36e46a2894b12a60bdc4a0895711a23f643788fb108f2109407040358002005c00d8021023a19e4219843b006a04e431c85a702fa04ec32581f3043e10bc0e7893f0f021e0c4978fd912ba086473c4035800210ec010811d0cf210cc0dc812f027616b40be81f3083a0d5c8e44031a0c6205a015c001002e10cc0aa800d1acd008600080170036047433c8433005604e4018802302aa00b4006817d1b72252c5c6894112ae00844d391dd1d2a1bbc37881fb093e091c00581b1121e101c2fa8820806300040158139023a19e4219843b03e610740be822b0276169447b8d3512960d5c363812f09a656b409f402b800210cc0dc812f027600ac0118155005a00340be822b1b72252c4a9895711a2503c23c8247080e06c2015c001027606e40978433087607cc0158155006238544d288cb054a05f2018c647232a044a015c001025607cc09d81b9025e0d8c08e86790282010c09f89ed02f9006e0008178802f00040a340098d1a02ea003c3630bc1000e07581a10eb60622000c01700620134004800700021f740e881a10bc1000601a802b000e002400b946f130a300400083b50ffe1c4c0a44001800e00240018017031a01ac03f811103d605bc07580e50036000429580b4803701fc08883ab075a09a405a8087003500d601580030012005c0038111002200d40f580eb00d201b40768046806b054408180688057005c05b8009000e000c21681b10056045c0cb80fb00fe38fc23781770032006c071808102fe45b4036402b800e000c21681b1032e03ec00480170222004401580ef035204840bf8df5015220bc04582df265619a4042875b2cfd00ae0018011000e10b40d8819700fe00240158177033a1d6c00c801b037a00ec134808102fd00ae07d811108de4cac1708e27015204840758eb0800700ac05587eb13062f9c0048017000e044401a806f00f62154b4084070006191c095804b01f6192c0998153056a01541b9845d02b501ee03780350fd6262c5c68971130a255c6008007070227bca6e8b2516562e146b287ff16d2503c74d91fb02ea432429d80a0800757c4001930c80e30dcc11a80be809701ec5804035802e54bc01a87eb13062f9c4c58b8d130a255c0048017000e0444037807115f2273c5638aeb2e6e50dc57880c723ee341468889c91bf645eca1886cf044213242cf86fd00962a14281890f063a12bc673809f048e1a3c07281f480e301bc01a87eb13162e3400b80712a5204ac3f5898317ce0024003945b0c8e192c15a4071ae7659d2035c06b01da053a037c009000e023402640358fd601c401a860900dd01c600480710fd5023609580b880e3005c0258035011e01bc30581e101b101be4c58b8d002e29ec0ec8a72806b005c03780b680130024015c0170061007607781b11b6a0482004c035003a00ac03f8481002e3adc6b2863902f61fac4c28941021a012c00482a2806b00ac00e807f002e00d4038835b0fd626144c58941180225c45c68c81011a359431c82bf15e629ac5778a8521b6182c880408d802e10e4393900880e3001c00b811100a703ec0cb842d01de041470d81c0808f04440b740358056043400e8017009600d41ad87eb130a262c4a08c0112e23204023800914e22a2c5668b170c16014c6934009802e415c0899291001212642484047802e01c201ac007022203ec0cb842d1c3604140e081cb0f2d00ae00e807f002e004475b802b0132) (ReplayFast.packedGroup 6 0x7cc26183bb08124e5401989991336264c6b889431a7625c44698bbf21b60e3c0ea87908013138409488670ab6186a002c0170002000c004815500ba001403f813b0b5a05f400380010ece1a048a28d4703e6252c21681b112ae4582004c00300020014004868b0276003409f81250c02068c09780dd028a426c01281cd0fb603d40af87430081003600880b7213603740e6800d00c205aa006c003008a062a004c00102fa08ac002807f023a19e409d85ad21361f6c006800f025e0d5c07f80530011003e00380030002005c002807f023a19e409d800d027218e484d85ad0e4e034c06e81f3043e34544c981f710060ed40c5400d8002426c0be822b001a015c107400d8002426c3ed87d900fe16b40538095036e01b4097835701fe00242168104800b001c000800d000a04fc219876d02fa08ac839813a801b00040018017000e006c002813f08661db4006805d02aa1a040be80311b72252c5c68d3b1802269c4b7885523fe405c2c587a51b2238e44338067091d00360018001000a06bc219817d024a08ac09d812b004e061c0068373007e0402002c001000e005c219876d001e00140aa868102fa36e41288030800b000c0008017000e003c219876d035e110400881390c7205f409d864b22f604f401887bb13461cbc396868511ea0012008c4bb0122438407585e2801f000c0008007002e10cc3b681af060a04e409d85a50022003c0aa8681002605f46dc894b171a34ec60089a712de44b43fe91ff202e0132009c017000e1a043b683891e85003e0018001035e04ec00784328023000c00b8001035e04ec219805d001f05f4095822b001a01c40df400d8002001c3b6843b03e63d0c20e89a5119634ec6508344800b001c00d876d0b4e39e40b38005070e24141c586832575001e00180010299000e00780b70002003c09c800d000601fc09d85ad000e058c008815502fa074c21d80930fae0724263400f8002003422b813f02760904000800300fe04ec2d6800702c600440aa868100b610eca86817c801b0004001813b000e004408e800d002e000400d807f027218e42d6816302aa1a04016817d06a208ac00789991286232c69d88871d1e581c5e586c705f20bdc24f83b110b210441a1400f8ffa005a006c001000601fc09d85ad000e058c00881550d0200340978d3f01fe005421d81130006024c3ec800700a90036000800300fe04ec2d6800700b6007a003c00100060044003813b002600340f98093025a03ec0cb842d0362083c07781a902fe37d40078268801b0004003817d000604ec03f80130022055412e81df11920032009c001004a115c091400d854a04ba003c001000600440aa868100fe04ec2d6800701f256b4097817d01fe08ac1ab8009022203ec0cb842d00390026000843b03e6436493c40078002000c03f813b0b5a047400881550d0200b464c81b9025e180409f859f0772025401b96eb01921264256816b05120a4c78c8191026201440f940038002005c21980210006001c0048139002604ec325800d0002131c000801700361a2c36f864b02c618e42d386970f3e1b3c2cf93e50346028c036876502c217c48bd813d079a268c52188f50a7a186a006c02d001a04f2009c001001204e409d84c700420024003811100261d343a78022802700a40108009053e1364a0382df002616045ab80b68053001c07d8111004200a43c581c50c3e394c3394029807e1ce4345803d092e01d422f85970ce900260008003004210cc0048155001a1a0422b8209027d0026000800700421a2c39c8d9f027e04ec300802f025d001e0008017000610cc21d8007027218e40048163094e4aaa004c001000e10ec00184330276192c00481f300c50026000813b000e04e42638021000e1ce434586cf27ca00240d181910047057c05b4007800210ec0108433000e008c0b1840d1b3a26944d18d3b1802235401d80290275008e0108457004a044a003c0010876000c219800d02fa001c0b1840d027624ac03289a4800f0004010813b00021a2c39c8d9f027e00941204003800210cc09d802b000604e42d2800700460554016800d0002005c00d868102c604e40888381086606ec01c8c9f1dae268c320864305ee30044ab87ff0de20ed41e68247077a0a2c9784007806a000e000813b004210cc1b18043008e05540168681000604fc645894b171a269c04440038d9e12ec0018006808f008c015c001087600ac0b180470076008409c813b014a131a023c001086610ec0158163081a04ec01080431b3a26944d18d3b1802235401d80298002005c00d83bb0d2e1e7c36f868b0e72367c09f8c8b0fa230348f88fdd072205a40144043800210cc010800d0d161ce46cf80828057000409d80430272169401584b080870004219802b001a05f421d81f3083a08ac6a0800106ae02f4097402b800200ac3b2802102fa10ec09d8433028604fc269822b1afa2d3a015c02b004204ac04e402b80421ce43458363025605040ee84b506ee06cc97c40218002005c00d8433023a19e40108163027601642d6864b008604e431c802b0dbe05f495c85bf040e012c02389a51346248c60088f523b2483473c861b026e017c3b1890f031e146426a85f6808f00042ae813a8087000400b801b027610cc02c864b008e0e040108163023a19e40218155005a)) (q (ReplayFast.packedGroup 4 0x140b1840f001a04e431c892f12de26643d5920d0011002e000800700361c4c005868b000a003c09d800d20ce05f411583510eca1dbc3b887090a16004c00888cb1a7623a41a187d105ee045436340118002005c00d8007001e01fc0028351001a04e40b1892f12fa004410e40138002006c00b80070ee21dbc396872f000a0d440be800d0272058c208829b0e3a1384427920d009226644508d2a801f0004003817d045600141a88163086606ec3b680c101e50036000800d000705f400b80030002001c0aa805d000a5bb40b1400d802e000c000800b000a069c0068125032a03ac0818072801b000c00b8001000a069c00593090171002e001801b0002005c003800502c604740d787270cf201fc0068381001e04e431c84c5199e1ff417c82f7093e12944cc899b132620cc0058d3b12e2256cb5c88f1115e243c86d81e9002214643b38f8f00f1004600b86390b4e064c9b0400f8002001c00b811d0e4e00140b1800f02aa1d9c85b817c801f000c00b800700020034088811d0cf21c9c0d7800502c604ec0be835105a242dc1158765001e00440fb816f0216040c06481710245004600b80070e4e1a7462a823e801f000c07187d90fba01fc1c9811b086a0c0c00c8198801b000c0008017000e006c0d7807f023a1c9c00281630876) (q (ReplayFast.packedGroup 2 0x349c164856100161d2c43084c503da1b1a005c001000a058c20891268013000409d800d027217f40008017000e006c0be800506a2003c396872f02760034833807f0272058c0058009054e264c44e80768013001c000801b045600140b182d1081e00244658d3b1a8e1b2408386c08013000400b801b000e) (ReplayFast.packedGroup 1 0x4001813f001a079a001c0010006000400380170036138c0068139000a058c0be83510456003c03f8639027600243fe89991336232c69d89711b7e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466004 : (runProg 6 (evenMask 217) (s2466004,get4 s2466004 0) p2466004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h44 h51 h52 h58 h59 h61 h64 h84 h91 h107 h110 h112 h115 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466004 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z856,Z3951,Z856,Z856⟩,Z1531,(R u44 Z2232 44)⟩,⟨⟨(R u71 Z308 71),Z3443,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1077 6),(R Z4035 u84 84),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1658 1),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u27 Z486 27),Z3645,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u121 Z1251 121),(R Z4128 u107 107),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1847 u108 108),Z2738⟩,⟨⟨(R u70 Z676 70),Z3854,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,(R u71 Z2004 71),(R u51 Z2823 51)⟩⟩,⟨⟨⟨Z35,(R (R Z3237 u59 59) u61 61),Z35,Z35⟩,⟨Z898,Z3971,Z898,Z898⟩,Z1550,(R Z2301 u61 61)⟩,⟨⟨(R u1 Z370 1),Z3510,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1120 7),Z4054,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1705,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z564,Z3718,Z564,Z564⟩,⟨Z1307,Z4159,Z1307,Z1307⟩,Z1883,Z2760⟩,⟨⟨(R u71 Z720 71),Z3881,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,Z2060,Z2862⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3327,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z975 u52 52),Z3991,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1587,Z2346⟩,⟨⟨(R u65 Z412 65),Z3568,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1158,Z4088,Z1158,Z1158⟩,Z1742,(R u51 Z2610 51)⟩,⟨⟨Z593,Z3776,Z593,Z593⟩,(R (R u27 Z1346 27) u59 59),(R u6 Z1920 6),Z2784⟩,⟨⟨Z771,Z3908,Z771,Z771⟩,Z1488,(R Z2112 u107 107),Z2904⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3382,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1043,(R Z4015 u84 84),Z1043,Z1043⟩,Z1624,(R u112 Z2418 112)⟩,⟨⟨Z454,Z3608,Z454,Z454⟩,⟨Z1204,Z4108,Z1204,Z1204⟩,(R (R Z1798 u107 107) u115 115),Z2701⟩,⟨⟨Z633,Z3816,Z633,Z633⟩,Z1388,(R u7 Z1968 7),Z2804⟩,⟨⟨(R u1 Z811 1),Z3930,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1511,(R (R Z2168 u110 110) u122 122),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z3955,Z866,Z866⟩,(R u27 Z1535 27),(R u44 Z2239 44)⟩,⟨⟨(R u71 Z312 71),Z3467,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1093 70),(R Z4039 u84 84),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1673 65),(R u57 Z2506 57)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3663,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,⟨(R Z1263 u91 91),Z4133,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R Z1851 u108 108),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z691 7),Z3861,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1433,Z2017,Z2835⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3258 u125 125) u128 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u51 Z905 51),Z3975,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1562,Z2317⟩,⟨⟨(R u1 Z379 1),Z3519,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1127 7),Z4060,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1716,Z2573⟩,⟨⟨Z574,Z3724,Z574,Z574⟩,⟨(R Z1318 u122 122),Z4163,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1890,Z2765⟩,⟨⟨(R u71 Z727 71),Z3885,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1471,(R u57 Z2072 57),(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z163,Z3335,Z163,Z163⟩,⟨Z1013,Z3997,Z1013,Z1013⟩,Z1608,Z2393⟩,⟨⟨Z427,Z3574,Z427,Z427⟩,⟨Z1172,(R Z4092 u107 107),Z1172,Z1172⟩,Z1746,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R Z602 u5 5),Z3784,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1376 27),(R u6 Z1925 6),Z2788⟩,⟨⟨(R u112 Z778 112),Z3914,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1493,Z2124,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3388,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1053 u69 69),Z4020,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1634,(R u112 Z2470 112)⟩,⟨⟨Z463,Z3614,Z463,Z463⟩,⟨(R Z1215 u84 84),Z4112,(R Z1215 u84 84),(R Z1215 u84 84)⟩,(R u44 Z1804 44),Z2707⟩,⟨⟨(R u6 Z642 6),Z3825,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1392,(R u7 Z1976 7),Z2808⟩,⟨⟨(R u65 Z826 65),Z3934,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1516,(R u44 Z2175 44),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3210 u110 110) u122 122) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,(R Z3959 u107 107),Z878,Z878⟩,(R u27 Z1540 27),Z2280⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3472,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1100 70),(R Z4045 u84 84),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1681 65),(R u121 Z2531 121)⟩,⟨⟨Z528,Z3684,Z528,Z528⟩,⟨(R Z1291 u58 58),Z4138,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1864,(R Z2752 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3868,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1451 u61 61),(R u112 Z2039 112),Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3263 u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u51 (R u27 Z916 27) 51),Z3979,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1570,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z391,Z3525,Z391,Z391⟩,⟨(R u71 Z1142 71),Z4078,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1724,Z2583⟩,⟨⟨(R Z578 u108 108),Z3739,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u27 Z1325 27),Z4167,(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R Z1901 u69 69),Z2770⟩,⟨⟨Z735,Z3898,Z735,Z735⟩,(R Z1479 u125 125),(R u57 Z2080 57),Z2888⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3352,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1027 u5 5),Z4005,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1612 u64 64),Z2398⟩,⟨⟨Z437,Z3579,Z437,Z437⟩,⟨Z1181,Z4098,Z1181,Z1181⟩,(R u51 Z1752 51),Z2687⟩,⟨⟨Z613,Z3791,Z613,Z613⟩,(R u27 Z1380 27),(R u70 Z1944 70),Z2793⟩,⟨⟨Z792,Z3918,Z792,Z792⟩,Z1499,(R u44 Z2132 44),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3410,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1063 6),Z4025,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1638 u128 128),(R (R u112 (R Z2485 u110 110) 112) u128 128)⟩,⟨⟨Z471,Z3620,Z471,Z471⟩,⟨(R u57 Z1225 57),Z4118,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u44 Z1817 44),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3829,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1413,(R u71 Z1988 71),(R u51 Z2813 51)⟩,⟨⟨(R u65 Z835 65),Z3938,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1520,Z2183,(R (R Z3100 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z894 u84 84),Z3965,(R Z894 u84 84),(R Z894 u84 84)⟩,(R u27 Z1545 27),Z2289⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3491,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1110,Z4050,Z1110,Z1110⟩,Z1693,Z2548⟩,⟨⟨Z538,Z3696,Z538,Z538⟩,⟨(R Z1295 u58 58),Z4150,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1875 u5 5),Z2756⟩,⟨⟨(R u7 Z706 7),Z3876,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1456,(R u112 Z2048 112),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3320,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z953,Z3983,Z953,Z953⟩,(R Z1582 u91 91),Z2335⟩,⟨⟨(R u65 Z403 65),Z3551,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1152 71),Z4083,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1731,(R Z2591 u122 122)⟩,⟨⟨Z584,Z3756,Z584,Z584⟩,(R u27 Z1333 27),(R u6 Z1912 6),Z2780⟩,⟨⟨(R Z761 u48 48),Z3904,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1484,(R u121 Z2098 121),Z2895⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3375,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1035,Z4010,Z1035,Z1035⟩,Z1616,(R u112 Z2410 112)⟩,⟨⟨Z448,Z3596,Z448,Z448⟩,⟨Z1189,Z4102,Z1189,Z1189⟩,Z1768,(R (R Z2696 u84 84) u115 115)⟩,⟨⟨Z622,Z3805,Z622,Z622⟩,(R u27 Z1384 27),Z1958,Z2800⟩,⟨⟨(R u1 Z804 1),Z3922,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1506,(R (R (R Z2164 u108 108) u110 110) u122 122),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3417,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1071 6),Z4030,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1647 1),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z478,Z3633,Z478,Z478⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4122,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1837,Z2729⟩,⟨⟨(R u70 Z664 70),Z3837,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1422 u84 84) u91 91),(R u71 Z1999 71),(R u51 Z2818 51)⟩,⟨⟨Z847,(R Z3945 u84 84),Z847,Z847⟩,Z1526,(R u44 Z2225 44),Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3183 u58 58) u61 61),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z858,Z3952,Z858,Z858⟩,Z1532,(R u44 Z2233 44)⟩,⟨⟨(R u71 Z309 71),Z3445,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1086 70),(R Z4036 u84 84),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1659 1),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u27 Z490 27),Z3654,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u121 Z1252 121),(R Z4129 u107 107),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1848,Z2739⟩,⟨⟨(R Z682 u110 110),Z3858,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1429,Z2005,(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3255,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z900 27),Z3972,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u27 Z1552 27),(R Z2302 u61 61)⟩,⟨⟨(R u1 Z373 1),Z3512,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1122 7),Z4056,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1707,Z2568⟩,⟨⟨Z565,Z3719,Z565,Z565⟩,⟨Z1309,Z4160,Z1309,Z1309⟩,Z1884,Z2761⟩,⟨⟨(R u71 Z721 71),Z3882,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1465,Z2064,Z2863⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3328,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z976 u52 52),Z3993,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1589,Z2348⟩,⟨⟨Z417,Z3569,Z417,Z417⟩,⟨Z1163,Z4089,Z1163,Z1163⟩,Z1743,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z596,Z3778,Z596,Z596⟩,(R (R u27 Z1347 27) u59 59),(R u6 Z1921 6),Z2785⟩,⟨⟨(R u112 Z772 112),Z3911,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1490,Z2117,(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3384,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1045,Z4016,Z1045,Z1045⟩,Z1625,Z2422⟩,⟨⟨Z457,Z3609,Z457,Z457⟩,⟨(R Z1210 u84 84),Z4109,(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1799,Z2703⟩,⟨⟨(R u6 Z635 6),Z3817,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1389,(R u7 Z1971 7),Z2805⟩,⟨⟨Z814,Z3931,Z814,Z814⟩,Z1512,(R (R (R Z2169 u108 108) u110 110) u122 122),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3956,Z868,Z868⟩,Z1537,(R u44 Z2243 44)⟩,⟨⟨(R u71 Z313 71),Z3469,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1095 70),(R Z4041 u84 84),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1675 65),(R u121 Z2519 121)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3665,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,⟨Z1269,Z4135,Z1269,Z1269⟩,Z1852,(R Z2748 u125 125)⟩,⟨⟨(R u7 Z694 7),Z3862,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1434,Z2023,Z2836⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3259 u125 125) u128 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u51 (R u27 Z907 27) 51),Z3976,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1563,Z2320⟩,⟨⟨(R u1 Z383 1),Z3521,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1129 7),Z4061,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1720,Z2577⟩,⟨⟨(R Z575 u108 108),Z3733,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1319 u122 122),Z4164,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1892,Z2766⟩,⟨⟨(R u71 Z729 71),Z3886,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1476 u125 125),(R u57 Z2074 57),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3339,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1019,Z3998,Z1019,Z1019⟩,(R Z1609 u64 64),Z2394⟩,⟨⟨Z428,Z3575,Z428,Z428⟩,⟨Z1174,Z4093,Z1174,Z1174⟩,Z1747,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z609,Z3786,Z609,Z609⟩,(R u27 Z1377 27),(R u70 Z1935 70),Z2790⟩,⟨⟨(R u112 Z781 112),Z3915,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1494,Z2126,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3390,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1055 u69 69),Z4021,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1635 u128 128),(R (R u112 (R (R Z2482 u108 108) u110 110) 112) u128 128)⟩,⟨⟨Z466,Z3615,Z466,Z466⟩,⟨Z1216,(R Z4113 u107 107),Z1216,Z1216⟩,Z1806,Z2710⟩,⟨⟨(R u6 Z644 6),Z3826,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1393,(R u7 Z1977 7),Z2809⟩,⟨⟨(R u65 Z828 65),Z3935,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1517,(R u44 Z2177 44),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3211,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,(R Z3960 u107 107),Z880,Z880⟩,(R u27 Z1541 27),Z2281⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3477,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1102 70),(R Z4046 u84 84),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1682 65),(R u121 Z2532 121)⟩,⟨⟨Z529,Z3689,Z529,Z529⟩,⟨(R Z1292 u58 58),Z4139,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1866,Z2753⟩,⟨⟨(R u7 Z701 7),Z3873,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1452 u61 61),Z2040,Z2847⟩⟩,⟨⟨⟨Z88,Z3317,Z88,Z88⟩,⟨(R (R (R Z948 u84 84) u91 91) u115 115),Z3980,(R (R (R Z948 u84 84) u91 91) u115 115),(R (R (R Z948 u84 84) u91 91) u115 115)⟩,Z1575,(R (R Z2327 u110 110) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3545,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1144 71),Z4079,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1725,Z2586⟩,⟨⟨(R Z579 u108 108),Z3746,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u27 Z1327 27),(R Z1902 u69 69),Z2771⟩,⟨⟨Z739,Z3901,Z739,Z739⟩,(R Z1480 u125 125),(R u57 Z2081 57),Z2889⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3353,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1031,Z4007,Z1031,Z1031⟩,(R Z1613 u64 64),Z2399⟩,⟨⟨Z440,Z3589,Z440,Z440⟩,⟨Z1184,Z4099,Z1184,Z1184⟩,(R u51 Z1754 51),Z2690⟩,⟨⟨Z616,Z3792,Z616,Z616⟩,(R u27 Z1381 27),(R u70 Z1947 70),Z2794⟩,⟨⟨(R u1 Z795 1),(R Z3919 u107 107),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1500,Z2135,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3412,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1065 6),Z4027,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1639 u128 128),(R (R u112 (R Z2486 u108 108) 112) u128 128)⟩,⟨⟨Z472,Z3623,Z472,Z472⟩,⟨(R u57 Z1226 57),Z4119,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1822 u52 52),(R Z2724 u61 61)⟩,⟨⟨(R u6 Z651 6),Z3830,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1414,(R u71 Z1991 71),Z2814⟩,⟨⟨(R u65 Z837 65),Z3941,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1522,Z2185,(R (R (R Z3101 u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z895 u84 84),Z3966,(R Z895 u84 84),(R Z895 u84 84)⟩,(R u27 Z1546 27),(R Z2297 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3495,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1113 7),Z4051,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1696,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u44 Z540 44),Z3708,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1296,Z4151,Z1296,Z1296⟩,(R Z1876 u5 5),Z2757⟩,⟨⟨Z709,Z3877,Z709,Z709⟩,Z1457,Z2049,(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3321,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z956,Z3984,Z956,Z956⟩,(R Z1583 u91 91),Z2336⟩,⟨⟨(R u65 Z405 65),Z3563,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1153 71),Z4085,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1733,(R Z2592 u122 122)⟩,⟨⟨Z586,Z3757,Z586,Z586⟩,(R u27 Z1336 27),(R u6 Z1914 6),Z2781⟩,⟨⟨Z766,(R Z3905 u84 84),Z766,Z766⟩,Z1485,(R u121 Z2100 121),Z2897⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3376,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1037,Z4011,Z1037,Z1037⟩,Z1618,(R u112 Z2411 112)⟩,⟨⟨Z450,Z3598,Z450,Z450⟩,⟨Z1191,(R Z4103 u107 107),Z1191,Z1191⟩,Z1773,(R (R Z2697 u84 84) u115 115)⟩,⟨⟨Z625,Z3806,Z625,Z625⟩,(R u27 Z1385 27),(R u7 Z1962 7),Z2801⟩,⟨⟨(R u1 Z806 1),Z3925,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1508,(R (R Z2165 u108 108) u110 110),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3424,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1073 6),Z4031,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1649 1),(R u57 Z2493 57)⟩,⟨⟨(R u27 Z480 27),Z3635,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u57 Z1234 57),(R Z4123 u107 107),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1841,Z2730⟩,⟨⟨(R u70 Z667 70),Z3839,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1423 u84 84) u91 91),(R u71 Z2000 71),(R u51 Z2819 51)⟩,⟨⟨Z849,(R Z3946 u84 84),Z849,Z849⟩,Z1528,(R u44 Z2226 44),Z3178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3184 u58 58) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z860,Z3953,Z860,Z860⟩,Z1533,(R u44 Z2237 44)⟩,⟨⟨(R u71 Z310 71),Z3446,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1089 70),(R Z4037 u84 84),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1661,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u27 Z493 27),Z3656,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u121 Z1260 121),(R Z4130 u107 107),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1849 u108 108),Z2742⟩,⟨⟨Z686,Z3859,Z686,Z686⟩,Z1430,Z2011,Z2830⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3256,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u51 Z902 51),Z3973,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u27 Z1553 27),Z2313⟩,⟨⟨(R u1 Z376 1),Z3515,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1124 7),Z4058,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1710,Z2570⟩,⟨⟨Z567,Z3721,Z567,Z567⟩,⟨Z1312,Z4161,Z1312,Z1312⟩,Z1886,Z2762⟩,⟨⟨(R u71 Z723 71),Z3883,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1466,(R u57 Z2067 57),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨Z141,Z3331,Z141,Z141⟩,⟨(R Z977 u52 52),(R Z3995 u107 107),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1598,(R Z2351 u48 48)⟩,⟨⟨Z421,Z3570,Z421,Z421⟩,⟨Z1168,Z4090,Z1168,Z1168⟩,Z1744,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z599,Z3780,Z599,Z599⟩,(R (R u27 Z1348 27) u59 59),(R u6 Z1923 6),Z2786⟩,⟨⟨(R u112 Z775 112),Z3912,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1491,(R u44 Z2119 44),(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3385,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1048,Z4018,Z1048,Z1048⟩,Z1627,Z2424⟩,⟨⟨Z459,Z3610,Z459,Z459⟩,⟨(R Z1212 u84 84),Z4110,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1800,Z2704⟩,⟨⟨(R u6 Z638 6),Z3823,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1390,(R u7 Z1973 7),Z2806⟩,⟨⟨(R u65 Z821 65),Z3932,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,(R u44 Z2172 44),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3208 u110 110) u125 125) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z870,Z3957,Z870,Z870⟩,Z1538,Z2276⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3470,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1097 70),(R Z4043 u84 84),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1676 65),(R u121 Z2522 121)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3668,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,⟨Z1274,Z4136,Z1274,Z1274⟩,Z1860,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z695 7),Z3864,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1449,(R Z2033 u48 48),Z2840⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3260 u125 125) u128 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u51 Z911 51),Z3977,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1564,(R (R Z2323 u110 110) u125 125)⟩,⟨⟨(R u1 Z385 1),Z3522,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1130 7),Z4062,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1721,Z2579⟩,⟨⟨(R Z576 u108 108),Z3735,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1320 u122 122),Z4165,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1895,Z2767⟩,⟨⟨(R u71 Z730 71),Z3896,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1477 u125 125),(R u57 Z2076 57),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3341,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1022,Z4001,Z1022,Z1022⟩,(R Z1610 u64 64),Z2395⟩,⟨⟨Z431,Z3577,Z431,Z431⟩,⟨Z1176,Z4095,Z1176,Z1176⟩,(R u51 Z1749 51),Z2684⟩,⟨⟨Z610,Z3787,Z610,Z610⟩,(R u27 Z1378 27),(R u70 Z1938 70),Z2791⟩,⟨⟨(R u112 Z784 112),Z3916,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1496,(R u44 Z2128 44),(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3403,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1057,(R Z4022 u107 107),Z1057,Z1057⟩,(R Z1636 u128 128),(R u112 (R (R Z2483 u108 108) u110 110) 112)⟩,⟨⟨Z468,Z3616,Z468,Z468⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4114,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u44 Z1810 44),Z2713⟩,⟨⟨(R u6 Z647 6),Z3827,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1394,(R u7 Z1978 7),(R u51 Z2811 51)⟩,⟨⟨(R u65 Z830 65),Z3936,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1518,(R u44 Z2179 44),Z3087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3231,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z889,Z3961,Z889,Z889⟩,Z1543,Z2283⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3488,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1103 70),(R Z4047 u84 84),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1684 65),(R Z2537 u115 115)⟩,⟨⟨(R u44 Z531 44),Z3690,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R Z1293 u58 58),Z4148,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1869,Z2754⟩,⟨⟨(R u7 Z703 7),Z3874,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1453 u61 61),(R u112 Z2042 112),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3318,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z949 u84 84) u91 91) u115 115),(R Z3981 u84 84),(R (R (R Z949 u84 84) u91 91) u115 115),(R (R (R Z949 u84 84) u91 91) u115 115)⟩,Z1576,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z399 65),Z3546,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1146 71),(R Z4080 u107 107),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1727,(R Z2588 u122 122)⟩,⟨⟨Z580,Z3749,Z580,Z580⟩,(R u27 Z1328 27),Z1905,Z2776⟩,⟨⟨Z745,Z3902,Z745,Z745⟩,Z1481,(R u57 Z2083 57),Z2891⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3372,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1032,Z4008,Z1032,Z1032⟩,Z1614,Z2401⟩,⟨⟨Z442,Z3591,Z442,Z442⟩,⟨Z1186,Z4100,Z1186,Z1186⟩,(R u51 Z1760 51),(R Z2694 u115 115)⟩,⟨⟨Z618,Z3801,Z618,Z618⟩,(R u27 Z1382 27),(R u70 Z1950 70),Z2796⟩,⟨⟨(R u1 Z798 1),(R Z3920 u107 107),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1502,(R Z2142 u58 58),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3413,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1067 6),Z4028,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1640,(R (R u112 (R (R Z2487 u108 108) u110 110) 112) u128 128)⟩,⟨⟨Z474,Z3625,Z474,Z474⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4120,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1828,(R Z2725 u61 61)⟩,⟨⟨(R u6 Z653 6),Z3833,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1417,(R u71 Z1993 71),Z2815⟩,⟨⟨Z840,Z3943,Z840,Z840⟩,Z1523,Z2188,(R (R Z3102 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3235 u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z896,Z3969,Z896,Z896⟩,(R u27 Z1547 27),(R Z2299 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3508,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1116 7),Z4052,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1699,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u44 Z543 44),Z3710,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1298,Z4152,Z1298,Z1298⟩,Z1880,Z2758⟩,⟨⟨(R u71 Z714 71),Z3879,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1459,(R u112 Z2051 112),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3323,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z962,Z3987,Z962,Z962⟩,(R Z1585 u91 91),Z2337⟩,⟨⟨(R u65 Z408 65),Z3564,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1155 71),Z4086,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1736,(R Z2593 u122 122)⟩,⟨⟨Z590,Z3763,Z590,Z590⟩,(R (R u27 Z1344 27) u59 59),(R u6 Z1915 6),Z2782⟩,⟨⟨Z768,(R Z3906 u84 84),Z768,Z768⟩,Z1486,(R u121 Z2107 121),Z2898⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3378,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1039,Z4013,Z1039,Z1039⟩,Z1619,(R u112 Z2412 112)⟩,⟨⟨Z451,Z3599,Z451,Z451⟩,⟨Z1193,Z4104,Z1193,Z1193⟩,(R (R Z1796 u107 107) u115 115),(R (R Z2698 u84 84) u115 115)⟩,⟨⟨(R Z627 u69 69),Z3810,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1386,(R u7 Z1965 7),Z2802⟩,⟨⟨(R u1 Z808 1),Z3926,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1509,(R (R (R Z2166 u108 108) u110 110) u122 122),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3425,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1074 6),(R Z4032 u84 84),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1653 1),(R u57 Z2496 57)⟩,⟨⟨Z481,Z3642,Z481,Z481⟩,⟨(R u57 Z1235 57),(R Z4125 u107 107),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1844,Z2732⟩,⟨⟨(R u70 Z670 70),Z3840,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1425 u84 84) u91 91),(R u71 Z2002 71),Z2820⟩,⟨⟨Z852,Z3947,Z852,Z852⟩,Z1529,(R u44 Z2227 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z3954,Z863,Z863⟩,Z1534,(R u44 Z2238 44)⟩,⟨⟨(R u71 Z311 71),Z3465,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1091 70),(R (R Z4038 u84 84) u107 107),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1670 65),(R u57 Z2505 57)⟩,⟨⟨Z496,Z3661,Z496,Z496⟩,⟨(R u121 Z1261 121),(R Z4131 u107 107),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1850 u108 108),Z2745⟩,⟨⟨(R u7 Z688 7),Z3860,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1431,Z2014,Z2834⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3257,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z903 27),Z3974,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1558,Z2315⟩,⟨⟨(R u1 Z377 1),Z3517,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1126 7),Z4059,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1715,Z2571⟩,⟨⟨Z570,Z3722,Z570,Z570⟩,⟨(R Z1317 u122 122),Z4162,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1889,Z2764⟩,⟨⟨(R u71 Z726 71),Z3884,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,(R u57 Z2070 57),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z161,Z3333,Z161,Z161⟩,⟨Z1004,(R Z3996 u107 107),Z1004,Z1004⟩,Z1601,Z2382⟩,⟨⟨Z424,Z3572,Z424,Z424⟩,⟨Z1170,Z4091,Z1170,Z1170⟩,Z1745,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R Z601 u5 5),Z3783,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,(R u6 Z1924 6),Z2787⟩,⟨⟨Z777,Z3913,Z777,Z777⟩,Z1492,(R u44 Z2121 44),Z2908⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3386,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1051 u69 69),Z4019,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1630,(R Z2434 u107 107)⟩,⟨⟨Z460,Z3613,Z460,Z460⟩,⟨(R Z1214 u84 84),Z4111,(R Z1214 u84 84),(R Z1214 u84 84)⟩,Z1803,Z2706⟩,⟨⟨(R u6 Z641 6),Z3824,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1391,(R u7 Z1974 7),(R u51 Z2807 51)⟩,⟨⟨(R u65 Z824 65),Z3933,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1514,(R u44 Z2174 44),(R (R (R Z3050 u91 91) u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z3958,Z876,Z876⟩,(R u27 Z1539 27),Z2278⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3471,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1099 70),(R Z4044 u84 84),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1679 65),(R u121 Z2523 121)⟩,⟨⟨Z527,Z3670,Z527,Z527⟩,⟨Z1277,Z4137,Z1277,Z1277⟩,Z1863,(R Z2751 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3866,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1450 u61 61),Z2038,Z2841⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3261 u125 125) u128 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u51 (R u27 Z913 27) 51),Z3978,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1569,(R (R Z2325 u110 110) u125 125)⟩,⟨⟨(R u1 Z386 1),Z3524,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1139 71),Z4077,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1722,Z2580⟩,⟨⟨(R Z577 u108 108),Z3737,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R Z1321 u122 122),Z4166,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1900 u69 69),Z2768⟩,⟨⟨(R u71 Z732 71),Z3897,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1478 u125 125),(R u57 Z2078 57),Z2886⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3351,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1025 u5 5),Z4002,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1611 u64 64),Z2396⟩,⟨⟨Z433,Z3578,Z433,Z433⟩,⟨Z1178,Z4097,Z1178,Z1178⟩,Z1751,Z2685⟩,⟨⟨Z612,Z3789,Z612,Z612⟩,(R u27 Z1379 27),(R u70 Z1941 70),Z2792⟩,⟨⟨Z786,Z3917,Z786,Z786⟩,Z1497,(R u44 Z2130 44),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3408,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1060 6),Z4023,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1637 u128 128),(R (R u112 (R (R Z2484 u108 108) u110 110) 112) u128 128)⟩,⟨⟨Z469,Z3619,Z469,Z469⟩,⟨(R u57 Z1223 57),Z4116,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u44 Z1814 44),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z648 6),Z3828,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1395,Z1979,(R u51 Z2812 51)⟩,⟨⟨(R u65 Z832 65),Z3937,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1519,Z2181,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z892 u84 84),Z3962,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1544,Z2287⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3489,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1105,Z4049,Z1105,Z1105⟩,Z1687,Z2541⟩,⟨⟨(R u44 Z534 44),Z3691,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R Z1294 u58 58),Z4149,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1874 u5 5),Z2755⟩,⟨⟨(R u7 Z704 7),Z3875,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1454 u61 61),(R u112 Z2045 112),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3319,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,(R Z3982 u84 84),Z952,Z952⟩,(R Z1581 u91 91),Z2334⟩,⟨⟨(R u65 Z402 65),Z3550,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1150 71),Z4081,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1730,(R Z2589 u122 122)⟩,⟨⟨Z583,Z3750,Z583,Z583⟩,(R u27 Z1330 27),(R u6 Z1909 6),Z2777⟩,⟨⟨Z751,Z3903,Z751,Z751⟩,Z1482,(R u121 Z2096 121),Z2892⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3373,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1034,Z4009,Z1034,Z1034⟩,Z1615,(R Z2404 u48 48)⟩,⟨⟨Z443,Z3593,Z443,Z443⟩,⟨Z1187,Z4101,Z1187,Z1187⟩,(R u51 Z1763 51),(R (R Z2695 u84 84) u115 115)⟩,⟨⟨Z619,Z3803,Z619,Z619⟩,(R u27 Z1383 27),(R Z1952 u110 110),Z2797⟩,⟨⟨(R u1 Z802 1),Z3921,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1505,Z2152,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3415,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1069 6),Z4029,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1644 1),Z2488⟩,⟨⟨(R u27 Z477 27),Z3627,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4121,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1831,(R Z2726 u61 61)⟩,⟨⟨(R u70 Z661 70),Z3835,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1420,(R u71 Z1994 71),(R u51 Z2817 51)⟩,⟨⟨Z845,Z3944,Z845,Z845⟩,Z1525,(R Z2196 u59 59),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3236 u59 59) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z897 u84 84),Z3970,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1549,(R Z2300 u61 61)⟩,⟨⟨Z368,Z3509,Z368,Z368⟩,⟨(R u7 Z1118 7),(R Z4053 u107 107),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1701,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u44 Z545 44),Z3716,(R u44 Z545 44),(R u44 Z545 44)⟩,⟨Z1303,Z4158,Z1303,Z1303⟩,Z1881,Z2759⟩,⟨⟨(R u71 Z717 71),Z3880,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1460,(R u112 Z2054 112),Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3325,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z973 u52 52),Z3989,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1586 u91 91),Z2339⟩,⟨⟨(R u65 Z411 65),Z3566,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1156 71),Z4087,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1741,(R u51 Z2607 51)⟩,⟨⟨Z592,Z3775,Z592,Z592⟩,(R (R u27 Z1345 27) u59 59),(R u6 Z1918 6),Z2783⟩,⟨⟨(R u112 Z769 112),Z3907,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1487,(R u121 Z2109 121),Z2901⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3380,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1041,Z4014,Z1041,Z1041⟩,Z1621,(R u112 Z2416 112)⟩,⟨⟨Z453,Z3602,Z453,Z453⟩,⟨Z1198,Z4106,Z1198,Z1198⟩,(R (R Z1797 u107 107) u115 115),Z2700⟩,⟨⟨(R Z628 u69 69),Z3811,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1387,(R u7 Z1967 7),Z2803⟩,⟨⟨(R u1 Z809 1),Z3929,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1510,(R (R Z2167 u108 108) u122 122),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3441,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1076 6),(R Z4034 u84 84),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1655 1),(R u57 Z2497 57)⟩,⟨⟨(R u27 Z484 27),Z3644,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u121 Z1249 121),(R Z4127 u107 107),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1846 u108 108),Z2736⟩,⟨⟨(R u70 Z673 70),Z3841,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1426 u84 84) u91 91),(R u71 Z2003 71),Z2821⟩,⟨⟨Z854,Z3948,Z854,Z854⟩,Z1530,(R u44 Z2231 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466004 ok2466004)
