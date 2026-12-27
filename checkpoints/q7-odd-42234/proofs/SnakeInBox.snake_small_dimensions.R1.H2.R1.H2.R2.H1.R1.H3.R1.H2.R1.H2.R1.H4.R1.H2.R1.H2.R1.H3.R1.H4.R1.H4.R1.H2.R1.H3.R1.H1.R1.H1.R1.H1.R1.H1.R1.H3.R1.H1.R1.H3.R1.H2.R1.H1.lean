import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2314781 : Store4 := (node (node (node (node (node (lf 548883) (lf 855785096552530086) (lf 15772442819) (lf 3522881)) (node (lf 32437539397651) (lf 140200551833775) (lf 131407411962059) (lf 117657945423896)) (node (lf 95119098552483) (lf 127557309071496) (lf 140203907735727) (lf 139652339056726)) (node (lf 1417261) (lf 14899929286) (lf 2089087) (lf 1417261))) (node (node (lf 1433759) (lf 136901614182553) (lf 1062975421309026468) (lf 3391845)) (node (lf 12684861595) (lf 13624713411) (lf 68727060930661) (lf 131952670539816)) (node (lf 96218610196643) (lf 6241755205) (lf 1657386792661942320) (lf 136355548954736)) (node (lf 3288719403) (lf 14966939803) (lf 140203706269886) (lf 3288719403))) (node (node (lf 85772108734610) (lf 855787295844221098) (lf 132506789404901) (lf 3539313)) (node (lf 10805829787) (lf 14295867589) (lf 132507057823917) (lf 116560447045686)) (node (lf 26940786663461) (lf 7449862223) (lf 811059) (lf 26940786663461)) (node (lf 62125695672361) (lf 139103053717661) (lf 3482023) (lf 62125695672361))) (node (node (lf 118209782210711) (lf 138551150198956) (lf 136905372803241) (lf 3416479)) (node (lf 2885984291) (lf 127008023044291) (lf 69826572574767) (lf 138550948364346)) (node (lf 8560118005452542083208) (lf 16174948559) (lf 8523833403) (lf 8560118005452542083208)) (node (lf 12282388643) (lf 761889) (lf 3424553) (lf 12282388643)))) (node (node (node (lf 1597587) (lf 855784546461073558) (lf 1603340847750594628) (lf 3227973)) (node (lf 10671595675) (lf 1144019321196298398) (lf 1071986469458690250) (lf 131951596797976)) (node (lf 94569275629730) (lf 13893214411) (lf 140203773485263) (lf 136354743648356)) (node (lf 11879686315) (lf 122060220711062) (lf 1720444884832075838) (lf 11879686315))) (node (node (lf 1812127763) (lf 136351858360472) (lf 1612349146651181094) (lf 3408231)) (node (lf 14832378013) (lf 15235375299) (lf 68726792429645) (lf 1490998)) (node (lf 127005338443943) (lf 14832738507) (lf 132507192074417) (lf 139654620758136)) (node (lf 7449468967) (lf 14765605018) (lf 141304224751857) (lf 7449468967))) (node (node (lf 1237015) (lf 855786745484361882) (lf 136905372803303) (lf 3252619)) (node (lf 12819095707) (lf 1026937276964839618) (lf 139104127590573) (lf 128655075131446)) (node (lf 10920724719606218145800) (lf 16040730831) (lf 2039929) (lf 10920724719606218145800)) (node (lf 132503030849709) (lf 8523604047) (lf 3211529) (lf 132503030849709))) (node (node (lf 963870386419851410) (lf 4228341815) (lf 1925227) (lf 3359103)) (node (lf 12013838499) (lf 15637995717) (lf 69826438324271) (lf 126458065109076)) (node (lf 96218878664867) (lf 5704933443) (lf 1711436586065690716) (lf 96218878664867)) (node (lf 837769598262853778) (lf 7181475939) (lf 3326251) (lf 837769598262853778)))) (node (node (node (lf 11342651529) (lf 8120639543) (lf 1603340847750348836) (lf 3162443)) (node (lf 102815008776339) (lf 1441185969646010416) (lf 1071985919098699946) (lf 1376296)) (node (lf 1368103) (lf 15772262603) (lf 9372026984762366017742) (lf 131956831289446)) (node (lf 11879686309) (lf 991319) (lf 141304358887647) (lf 11879686309))) (node (node (lf 10403111059) (lf 105016045559987) (lf 131407277777095) (lf 3391851)) (node (lf 8117414157133615939732) (lf 55531042086981) (lf 132507057873101) (lf 1867876)) (node (lf 127005875298467) (lf 15906513101) (lf 141303419314385) (lf 127005875298467)) (node (lf 11745452199) (lf 8389369933) (lf 141304157634800) (lf 11745452199))) (node (node (lf 47832447049751) (lf 8389107771) (lf 136904835915945) (lf 3449251)) (node (lf 14966841503) (lf 1468220762757849154) (lf 9298240007368015970476) (lf 139650191573046)) (node (lf 101716168335497) (lf 14966972615) (lf 140754200363192) (lf 101716168335497)) (node (lf 131953275027624) (lf 14967038111) (lf 3293453) (lf 131953275027624))) (node (node (lf 101715094462601) (lf 8523341855) (lf 109412288176133265261412394) (lf 3473791)) (node (lf 15235080355) (lf 15637995657) (lf 132507192090855) (lf 138552693194836)) (node (lf 129204227498147) (lf 121510330671253) (lf 141304224653533) (lf 129204227498147)) (node (lf 11437233557518980268054) (lf 6913024035) (lf 3424567) (lf 11437233557518980268054)))) (node (node (node (lf 1679517) (lf 8120639513) (lf 128108474179749) (lf 3318163)) (node (lf 837756402579759250) (lf 1441184869865881632) (lf 68726792478821) (lf 117659019165736)) (node (lf 56628003282983) (lf 15772246211) (lf 9372026984762097385646) (lf 131957099724906)) (node (lf 15906218149) (lf 991257) (lf 140754603065566) (lf 15906218149))) (node (node (lf 86321931657363) (lf 105015911276715) (lf 1071984270166999206) (lf 3408241)) (node (lf 2080595991) (lf 15369543875) (lf 130307900350637) (lf 2031736)) (node (lf 1035927981128999074) (lf 8707854109071898132676) (lf 9445818464107209818288) (lf 1035927981128999074)) (node (lf 16040452263) (lf 14832803997) (lf 3219847) (lf 16040452263))) (node (node (lf 118208171548823) (lf 8389107741) (lf 16712016101) (lf 3187075)) (node (lf 10805821596) (lf 14430101703) (lf 62129856929895) (lf 126456320278586)) (node (lf 101716705222793) (lf 1712209) (lf 8523849851) (lf 101716705222793)) (node (lf 3691405347) (lf 140202699579551) (lf 3326223) (lf 3691405347))) (node (node (lf 828746454143238280) (lf 105015911309471) (lf 131407546245323) (lf 1245208)) (node (lf 1351717) (lf 127557309087940) (lf 140203907735783) (lf 128657222615126)) (node (lf 129205167055019) (lf 14295793812) (lf 140754468831420) (lf 129205167055019)) (node (lf 101717107957911) (lf 15369789603) (lf 3350935) (lf 101717107957911))))) (node (node (node (node (lf 548899) (lf 855785096552530070) (lf 15772442787) (lf 3547567)) (node (lf 32437673615379) (lf 140200551833759) (lf 131407411962027) (lf 125354526933016)) (node (lf 125905424130211) (lf 1663051) (lf 140203773485287) (lf 126459138850916)) (node (lf 3288703019) (lf 14899929238) (lf 69827243663455) (lf 3288703019))) (node (node (lf 1695903) (lf 101717040758936) (lf 1062977070777794724) (lf 3424613)) (node (lf 14832345243) (lf 15235326147) (lf 62129722662989) (lf 136350717116456)) (node (lf 100616656707747) (lf 7315628109) (lf 1657386792527724592) (lf 138554572243056)) (node (lf 4228259887) (lf 14899970250) (lf 141304359002361) (lf 4228259887))) (node (node (lf 116558434312338) (lf 855787295844221082) (lf 136904835916005) (lf 3391859)) (node (lf 12819112095) (lf 15369609413) (lf 139104396091597) (lf 117659958689846)) (node (lf 31338833174565) (lf 14027448523) (lf 1666398938913718322) (lf 31338833174565)) (node (lf 7583703085) (lf 1135028616360984732) (lf 3547567) (lf 7583703085))) (node (node (lf 819742003801809042) (lf 138551150198940) (lf 16175145129) (lf 3441021)) (node (lf 2886000675) (lf 127008023109831) (lf 69826438324327) (lf 139650460008506)) (node (lf 8560118009301034123400) (lf 16174948557) (lf 8255266875) (lf 8560118009301034123400)) (node (lf 12282388627) (lf 1585318752055590944) (lf 3457321) (lf 12282388627)))) (node (node (node (lf 1597603) (lf 1515577) (lf 1603340847750594596) (lf 3211591)) (node (lf 102814874558611) (lf 1144019321196232862) (lf 1071986469458690218) (lf 136349643374616)) (node (lf 125355601207458) (lf 129206509478091) (lf 140203773485231) (lf 138553766936676)) (node (lf 11611234469) (lf 712789) (lf 1720444884831944766) (lf 11611234469))) (node (node (lf 10134659219) (lf 1531963) (lf 1612345298024710182) (lf 3424615)) (node (lf 12684861589) (lf 1017924579749298371) (lf 68726792429613) (lf 1523770)) (node (lf 127005875314855) (lf 15906480331) (lf 141303419363537) (lf 139654889193596)) (node (lf 7449600047) (lf 14899822746) (lf 141304291885304) (lf 7449600047))) (node (node (lf 47832447000599) (lf 1548349) (lf 16175145191) (lf 3375481)) (node (lf 14966579355) (lf 1630279) (lf 9298240007368016167116) (lf 131953610063926)) (node (lf 101716168335525) (lf 13893198023) (lf 25233924152) (lf 101716168335525)) (node (lf 132503030849705) (lf 8523603999) (lf 3178765) (lf 132503030849705))) (node (node (lf 1253401) (lf 8523341883) (lf 109412288176133265261609034) (lf 3383707)) (node (lf 15235063971) (lf 13356277897) (lf 69826438291535) (lf 128657088397396)) (node (lf 102816082665643) (lf 5704933395) (lf 1711436586065690684) (lf 102816082665643)) (node (lf 1499191) (lf 6778806339) (lf 3195187) (lf 1499191)))) (node (node (node (lf 11275534473) (lf 66524279136297) (lf 130307766132963) (lf 3195211)) (node (lf 10671579283) (lf 1441185969646010400) (lf 1941613) (lf 100066832859176)) (node (lf 30239321546787) (lf 13893198019) (lf 9372026984762366017710) (lf 136354877866086)) (node (lf 12685025453) (lf 712729) (lf 141304358887615) (lf 12685025453))) (node (node (lf 12013723795) (lf 105016045559963) (lf 131407277777063) (lf 3457387)) (node (lf 1302559) (lf 1459212463857246274) (lf 132507057873069) (lf 1884262)) (node (lf 127005875364007) (lf 14832738501) (lf 141303419314353) (lf 127005875364007)) (node (lf 12819226795) (lf 8389369885) (lf 3162371) (lf 12819226795))) (node (node (lf 100615582834835) (lf 68723570860077) (lf 15638257833) (lf 3473785)) (node (lf 270367) (lf 13893165251) (lf 9298226494919463764140) (lf 116560715481146)) (node (lf 128105521160359) (lf 16040714439) (lf 17181909176) (lf 128105521160359)) (node (lf 131953275011240) (lf 17114587343) (lf 3162383) (lf 131953275011240))) (node (node (lf 101715094446217) (lf 69823216705591) (lf 109412288167125515646877738) (lf 3506559)) (node (lf 12013887651) (lf 15638077637) (lf 140203907735787) (lf 139652204838996)) (node (lf 129205167038635) (lf 14765695172) (lf 141304224653501) (lf 129205167038635)) (node (lf 11437260579666835849238) (lf 15504023779) (lf 3473719) (lf 11437260579666835849238)))) (node (node (node (lf 1679533) (lf 101717107875993) (lf 1062977070778040516) (lf 3490145)) (node (lf 6241394717) (lf 4765294659) (lf 59930565189709) (lf 125355600674856)) (node (lf 56628540153895) (lf 1053955576194228418) (lf 1974385) (lf 136355146301546)) (node (lf 15906349229) (lf 14967087307) (lf 140754603065534) (lf 15906349229))) (node (node (lf 117108257235091) (lf 105015911276699) (lf 1044962122311188646) (lf 3441009)) (node (lf 4228112407) (lf 117111747289283) (lf 139104127639757) (lf 2064508)) (node (lf 1035927981531660455) (lf 5436465227) (lf 9445818464106941382832) (lf 1035927981531660455)) (node (lf 16040583343) (lf 16980353229) (lf 3350935) (lf 16040583343))) (node (node (lf 118209782161559) (lf 139100906021037) (lf 136904835899561) (lf 3219847)) (node (lf 10805821592) (lf 15503843527) (lf 69826572574827) (lf 128655343566906)) (node (lf 128104984289417) (lf 7583965263) (lf 8389615723) (lf 128104984289417)) (node (lf 3959840787) (lf 1144036915261587614) (lf 3162395) (lf 3959840787))) (node (node (lf 828750302635278472) (lf 140200551866551) (lf 131407546245291) (lf 100065759117336)) (node (lf 55528088969251) (lf 114362498449544) (lf 132507192058063) (lf 131955757547606)) (node (lf 129205167022243) (lf 120960574849172) (lf 140754468700348) (lf 129205167022243)) (node (lf 105015777091751) (lf 15772475619) (lf 3375425) (lf 105015777091751))))) (node (node (node (node (lf 141841429446674) (lf 828762948696850582) (lf 8634112179769926238370) (lf 3178821)) (node (lf 1270031589472165906) (lf 860289795624386718) (lf 131407411765419) (lf 126454038577176)) (node (lf 125905692565667) (lf 1486230763086635074) (lf 131407411994831) (lf 128658162139236)) (node (lf 7315234859) (lf 14430027926) (lf 69826438225983) (lf 7315234859))) (node (node (lf 1695919) (lf 136351858475176) (lf 1892455) (lf 3457381)) (node (lf 10805813397) (lf 13624729795) (lf 62129722662957) (lf 138549740404776)) (node (lf 127004935774371) (lf 14027432139) (lf 141303419363565) (lf 139654083887216)) (node (lf 3154468903) (lf 14899970202) (lf 141304359002353) (lf 3154468903))) (node (node (lf 116558702747794) (lf 855787295844155546) (lf 15638257893) (lf 3424627)) (node (lf 14966595743) (lf 15369674949) (lf 139104396091565) (lf 125356540198966)) (node (lf 31339370061861) (lf 14027448519) (lf 1859763) (lf 31339370061861)) (node (lf 7583703081) (lf 1826911) (lf 3383707) (lf 7583703081))) (node (node (lf 963857191877664914) (lf 138551150084252) (lf 16712016041) (lf 3473789)) (node (lf 3422904355) (lf 1035945575865442498) (lf 61030076833839) (lf 117661971955796)) (node (lf 1400875) (lf 131955422773452) (lf 2072701) (lf 1400875)) (node (lf 12550824099) (lf 1859683) (lf 3162411) (lf 12550824099)))) (node (node (node (lf 13020446866) (lf 3825655849) (lf 1603336999258325028) (lf 3227975)) (node (lf 10537361555) (lf 1144019320927797406) (lf 1071986469458493610) (lf 138548666662936)) (node (lf 125355869642914) (lf 13758980291) (lf 140203773452495) (lf 139653278580836)) (node (lf 12684992683) (lf 8120885333) (lf 1720444884026638398) (lf 12684992683))) (node (node (lf 10403094675) (lf 94905178124558541550665770) (lf 1612349146650951718) (lf 3457383)) (node (lf 14832345237) (lf 1613893) (lf 132507057873125) (lf 1736788)) (node (lf 100617059360931) (lf 14027432133) (lf 141303419363505) (lf 100617059360931)) (node (lf 11879702695) (lf 1810525) (lf 141304291885296) (lf 11879702695))) (node (node (lf 47830836371475) (lf 4094124077) (lf 132506789404841) (lf 3408249)) (node (lf 12819095703) (lf 56630687883331) (lf 9298240007368016167084) (lf 136351656640566)) (node (lf 128104447402149) (lf 14966972619) (lf 141303956185273) (lf 128104447402149)) (node (lf 97318457409704) (lf 14967038159) (lf 3195149) (lf 97318457409704))) (node (node (lf 84122774184073) (lf 8523341879) (lf 109412288176133265261609002) (lf 3408255)) (node (lf 11476983971) (lf 15638077639) (lf 69826438291503) (lf 131955623329876)) (node (lf 129204361732267) (lf 1744981) (lf 1711436586065559612) (lf 129204361732267)) (node (lf 11437260579666835947558) (lf 6778806307) (lf 3359031) (lf 11437260579666835947558)))) (node (node (node (lf 147339658756124) (lf 3825541145) (lf 128108474425541) (lf 3342667)) (node (lf 12550660251) (lf 1441185969645944864) (lf 62129722712165) (lf 102265856147496)) (node (lf 56627600613411) (lf 129206509461699) (lf 8855513644349823500462) (lf 138553901154406)) (node (lf 15906250925) (lf 991317) (lf 141304358756543) (lf 15906250925))) (node (node (lf 12013756563) (lf 103916399648923) (lf 131407143297191) (lf 3162479)) (node (lf 4228128799) (lf 13758931139) (lf 139104127639781) (lf 1917034)) (node (lf 819750800968704162) (lf 15906480325) (lf 9445818464107210014928) (lf 819750800968704162)) (node (lf 16040452267) (lf 14832804045) (lf 3187075) (lf 16040452267))) (node (node (lf 118207768879251) (lf 68723570860061) (lf 136905372803301) (lf 3506553)) (node (lf 270365) (lf 14430036163) (lf 9298240007367613317292) (lf 117660227125306)) (node (lf 101716168319113) (lf 16040845519) (lf 16712007864) (lf 101716168319113)) (node (lf 1466419) (lf 17114587295) (lf 3211535) (lf 1466419))) (node (node (lf 720660063086346376) (lf 69823216672815) (lf 109412288176132714901618730) (lf 3539327)) (node (lf 15235113123) (lf 14027366537) (lf 132507192090831) (lf 125358687682646)) (node (lf 102816082649251) (lf 120960574849172) (lf 141304224522429) (lf 102816082649251)) (node (lf 11437260579116744491030) (lf 15772459235) (lf 3391803) (lf 11437260579116744491030)))) (node (node (node (lf 13691617436) (lf 136901614297257) (lf 1062977070778040484) (lf 3514795)) (node (lf 6241624093) (lf 5033730115) (lf 59930565189677) (lf 126455112319016)) (node (lf 56628540137507) (lf 5167996997) (lf 1657386792662171728) (lf 138554169589866)) (node (lf 8707709976289488486564) (lf 14967087259) (lf 140754602934462) (lf 8707709976289488486564))) (node (node (lf 117108525670547) (lf 105015911211163) (lf 1071984270166769830) (lf 3457393)) (node (lf 6375858207) (lf 125907840311491) (lf 139104127639725) (lf 2080894)) (node (lf 1035927981531652258) (lf 6375989319) (lf 1007715) (lf 1035927981531652258)) (node (lf 8781505959783715651750) (lf 16980353181) (lf 3416479) (lf 8781505959783715651750))) (node (node (lf 118208171532435) (lf 139100906021021) (lf 15638241449) (lf 3375485)) (node (lf 1335331) (lf 15503909063) (lf 69826572574823) (lf 131953878499386)) (node (lf 6789194545579406164104) (lf 7583965261) (lf 8389615675) (lf 6789194545579406164104)) (node (lf 11289668611578869858322) (lf 778333) (lf 3490079) (lf 11289668611578869858322))) (node (node (lf 828750302635262088) (lf 140200551866543) (lf 130307900334283) (lf 102264782405656)) (node (lf 55528357437477) (lf 127556637982856) (lf 132507192058031) (lf 136353804124246)) (node (lf 837765199746654370) (lf 6376054855) (lf 139104060407996) (lf 837765199746654370)) (node (lf 105015777091735) (lf 15504007363) (lf 3408193) (lf 105015777091735))))) (node (node (node (node (lf 1335443) (lf 855785096552431766) (lf 1876069) (lf 3195205)) (node (lf 102815008792731) (lf 1144019321196298414) (lf 129207851638955) (lf 128653061865496)) (node (lf 125905692598437) (lf 113813212455107) (lf 131407411994799) (lf 131956697071716)) (node (lf 4094009381) (lf 122060220711062) (lf 1720444884832075870) (lf 4094009381))) (node (node (lf 13825851550) (lf 136351858475160) (lf 1612349146651181126) (lf 3359079)) (node (lf 12684894365) (lf 15235342531) (lf 68727060930637) (lf 139649252048936)) (node (lf 100617059377319) (lf 13758980293) (lf 141303419363561) (lf 138555109113976)) (node (lf 4228243495) (lf 122060556288154) (lf 141304358969585) (lf 4228243495))) (node (node (lf 116558702772373) (lf 846779546229620890) (lf 128108608659625) (lf 3473779)) (node (lf 10671579287) (lf 125908377247941) (lf 139104127590605) (lf 126456051843126)) (node (lf 10920724715757726105608) (lf 14966989007) (lf 1851570) (lf 10920724715757726105608)) (node (lf 97318524526761) (lf 8523604055) (lf 3178761) (lf 97318524526761))) (node (node (lf 963870386419859607) (lf 1564735) (lf 9150666052579048063144) (lf 3539325)) (node (lf 11476967587) (lf 14027382981) (lf 69826438324303) (lf 125358553464916)) (node (lf 10994520702001000833058) (lf 5839167571) (lf 68727732019261) (lf 10994520702001000833058)) (node (lf 12550824083) (lf 6913040483) (lf 3195179) (lf 12550824083)))) (node (node (node (lf 17716936713) (lf 3825655833) (lf 13134568224772871192612) (lf 3342663)) (node (lf 12550643867) (lf 4228358193) (lf 1062978719843958954) (lf 139648178307096)) (node (lf 125355869667493) (lf 129206375243971) (lf 140203773452463) (lf 128658296356966)) (node (lf 15906218155) (lf 5839167513) (lf 14093884496544365527102) (lf 15906218155))) (node (node (lf 12013707411) (lf 94905178124558541550665754) (lf 128108608643239) (lf 3359083)) (node (lf 14832607389) (lf 55531042021443) (lf 139104396091627) (lf 1753174)) (node (lf 127005338427555) (lf 14832771277) (lf 141303419347177) (lf 127005338427555)) (node (lf 12819243183) (lf 8389369941) (lf 141304291852528) (lf 12819243183))) (node (node (lf 47832446984211) (lf 4094124061) (lf 16712016103) (lf 3424633)) (node (lf 14966579351) (lf 56630687948871) (lf 8855504637150434525356) (lf 138550679928886)) (node (lf 101716705222823) (lf 16040714443) (lf 17181909224) (lf 101716705222823)) (node (lf 131953275027628) (lf 17114587351) (lf 3244301) (lf 131953275027628))) (node (node (lf 101715094462613) (lf 8523341871) (lf 109411845445267746617638954) (lf 3441023)) (node (lf 12013854883) (lf 14027382921) (lf 110620845065368920025317422) (lf 136353669906516)) (node (lf 102815948431523) (lf 6241820741) (lf 1711436585126035516) (lf 102815948431523)) (node (lf 11437260579666835947542) (lf 7181492323) (lf 3408183) (lf 11437260579666835947542)))) (node (node (node (lf 1417373) (lf 8120639529) (lf 130307766132933) (lf 3178833)) (node (lf 12550627475) (lf 1441185969377509408) (lf 68727060930667) (lf 116559507521576)) (node (lf 30239724216359) (lf 15772278987) (lf 9372026984762365821102) (lf 139653412798566)) (node (lf 12684992677) (lf 696345) (lf 140203773386943) (lf 12684992677))) (node (node (lf 801725406134829203) (lf 103916399583387) (lf 1071984270166999238) (lf 3375473)) (node (lf 6375612447) (lf 14295802051) (lf 130307900350669) (lf 1966192)) (node (lf 1035923583082487970) (lf 15906611405) (lf 8892402629997261095088) (lf 1035923583082487970)) (node (lf 12819226791) (lf 16980353237) (lf 3195139) (lf 12819226791))) (node (node (lf 100615985504407) (lf 8389107757) (lf 16175145189) (lf 3539321)) (node (lf 270361) (lf 15503777987) (lf 1957999) (lf 125356808634426)) (node (lf 128105521160357) (lf 8781650092566125297862) (lf 140754200363192) (lf 128105521160357)) (node (lf 3959873587) (lf 140202699579599) (lf 3244303) (lf 3959873587))) (node (node (lf 828750302635278484) (lf 105015911309487) (lf 131407546245347) (lf 92369177608216)) (node (lf 8338730055520019054755) (lf 15637979273) (lf 132507192090799) (lf 126458199326806)) (node (lf 129204361715875) (lf 14765695124) (lf 140754468831452) (lf 129204361715875)) (node (lf 101717107957927) (lf 15369789635) (lf 3522875) (lf 101717107957927)))) (node (node (node (lf 148439304618014) (lf 136901614297241) (lf 1044961022799544484) (lf 3375461)) (node (lf 10537361557) (lf 13356277955) (lf 68726792478797) (lf 128654135607336)) (node (lf 56628540203047) (lf 6241755211) (lf 1657386792662171696) (lf 139653681234026)) (node (lf 1433647) (lf 14832722075) (lf 1153061708313116862) (lf 1433647))) (node (node (lf 117108525703317) (lf 102816351084699) (lf 1071983720075411622) (lf 3482023)) (node (lf 86441664369572614550798358) (lf 125908377182403) (lf 132507057823949) (lf 102266795671606)) (node (lf 1384489) (lf 7449731143) (lf 1007667) (lf 1384489)) (node (lf 62125695688745) (lf 139103053717709) (lf 3449251) (lf 62125695688745))) (node (node (lf 118209782145171) (lf 103916332482716) (lf 16712081641) (lf 3391869)) (node (lf 2617548835) (lf 127007486173379) (lf 69826572574799) (lf 136351925076026)) (node (lf 8560081976655523119240) (lf 1513271052884099148) (lf 8523833451) (lf 8560081976655523119240)) (node (lf 12550856883) (lf 6376104017) (lf 3309861) (lf 12550856883))) (node (node (lf 1269787) (lf 140200551866527) (lf 130307900137643) (lf 116558433779736)) (node (lf 1315075283132653602) (lf 127557309087880) (lf 140203907735759) (lf 138552827412566)) (node (lf 1053937981860438178) (lf 122609976533143) (lf 1153060608667254972) (lf 1053937981860438178)) (node (lf 105015642841239) (lf 15504007331) (lf 3440961) (lf 105015642841239))))))
set_option maxRecDepth 524288 in
private def p2314781 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1072318c6610c61231e0658242918b12c4259801c8ba712ec2bc401f8ba6007a0d5c18f02fd06a60d581a903d918661e5858a8ba3005430c85d09187125c2b548c188b61552324c3e50a8d16de2ac856a800b16dc00246098c921822303c65b0c0d22fe073810c917b03bc0768240917719a428f48b9802201ea45bc5030b4122d622985549167138c2c348b182f60902457c2d5070922b62c383c5070122ae1e785a08cd712843b046278cd6189a2abc4650aad22a61cc867e8ec3147c2b587ab0c711336124824101421d8225fc4c1097d132e265801b099910462ad878a87d7102c20883eb0565229e0958200914b075c139822e826304c410448a38032005c2674857876e15ec316c3a50746066c050877f00390a2606680d107050a1e1448021050d18ae315862d0ca218fc33785f310ae16221dfc2790f1d055e1e083bf003905560ab81550601228600c801b04bd227e10f805b113e01ec178c2f10709227e05280d9018a0e0a215c54b0f3a10aa44ec2510db51f0e2d387c28c87190c2a1489b8a0209f42cd489988aa153a44bc0cd0705225622a84229127002c436489187ce0fa438745d38cb2174a447c2a106351fae21387eb0811223605584c2911702ac1bb48898b62166231ac6590c69221e2d3854e910b156c24c8568910715642b44881838a148a310c4090c42198431c882a8cbf156432f46238ca2188a43fc487075521f6075840490ab156425087d910aa15a243dc3ef09c620e243cc0090062208243bc55f0b1121d6243824890e700d404c487183be151a32fc6610cbd21be2d284f90b3121b60f4854690d71f64419858a90d320cc2c3465f8cbe15a231ec63f0c79219e13585888a8315040f64835906a07ba30dc61d0c3521962ad84970ad1218e004809710412186079854690bf0edc39747878f0e11b242ec3190eae08fc1d5485b8942102242cc53d0855178e2ae85e290af14fc0f645b58a9612842da48558f261972334c6690cd719ac31b48538a321222428c7f10ad9213e2b4884d8fe2161a425c5ab0a7121262da854a8f7715b43dd8662908f15542a9845f0b59211626c83ef084d210e41685469083120c124483f8b521f0a413c55f104d20f624984088baf175c00f483b85ba113c17f4839823610a22dec11b0a8610a42de8642906f09b43f681ed106b19bc2f8c6510be120ce33788318ca218aa417c05b00f520b60038009080920ae0e2851e905303ac2a3482789b6161a412c131087d208e18d83a290430c6c1d5481f8b4a15da300c6750526170e2e18600903b138c213481b83ae07ba40cc1410a3d1cfe39f8622902f138c21448158096126e13481ee85630fa424d82b10811204e2ad84990ad518360f6860d0be120461f48741892a10222dbc65b0b6d17362e6801e8c9f157c27187f68b97172c00a45b58e82193a2d9c5b50b65203e20487410c45184632c861084c70a8419382c884c3098c00b8260901b15ec2bc83c10985202e27e8809825e10e2403c00b05c2201621b843b09fa04d2401c333059120061f9841e8ecb0ef43b247ff85b610da3fec44b08711fee329854a8ff309cc3e947f784da16223fac20b0aa51fce2b487f18f3e19723f7c3c70fdb09b42c547eb8f26187a3f4c4610b591f9e1fa85468bb3094411745bb803e16ec2ec47e5812e0eaa3f1c097049112fe25f801c8fc313ac2c345e18ca217823efc79f0c3d1f7610e87db88ca15523e2c2c50835130e26187c48fb313743ebc3e7084d1f561f384dd08511f4e1e3858a8fa314342cc47cf85ba10da3e6c1b7004d1f2e16584268f9317142c347c78cc218823e2c4c500391e8e2a584dd0f45183630685888f87117c2a747c185820dca2f6c5ed0cd617ea2dfc5bf0c9d1efe2e2858a8f7b0a340d982468bb719642ed45c58cd21714325854a8f7716fc327854a8683162c1a085888f730c641d447b78ca6047c21447b5858e00722f1c2510ad917062e085e28f670f343d8c31707551ebe264801c8f5b19343d5c6610cbd16f62de86288f530f441c447a789ae10e23d2c31907551e8e2c487a18c961e7e33586688f3b1e4c325479b879e0e223ccc3e708191e5e221854e8c1b194433745d78bae1924306479585ba0e123c9c66b0c4d1e461f3840a8eff0ca43bf41a18342059a3c7c3530f091e360bd84908f170fa424a846c8f130fa424c846a8f0f1974317c66b0c5d1e160dd80268f07169c2cc478186560ea23bfc32b0aed1df611a83a48ef705ac122477987fe151a3bbc3f90a8d047631086610c990146028804f0239047e31f862c823b047408f87458e8a00123bac4650a9d1dce11e83aa8ee30e24397476f8066151a3b6c27f07b216823b5c24301a20e923b4c097074918962e086248ecf0fec2a34765877600723b1c25d09751d86245849103361d7e195801c8ebb06dc07b475b8b4616722eac311003917362ea85b9802a16e42e6475989b210a22d9c5b300091d5e2008319091d1d5632587538cd617b23a8c5a30b3112ee25e84bb00391d3e18b874d87a60e8a3a5c2730b111d2616e838085a70b4c3a3c31305551d1600f85b70cb617523a1c5d5003d1d062b4873f8b7e198a39ec2a30542122239dc12b08751ce63978737858a0dca39ac2110d511cce1c886f48e5f1cbc398c39507221b92397c6ef07161bf2396c09f0039) (q (ReplayFast.packedGroup 6 0x1acc35884dd022a21ac1f389570faa20ac2908143023212941ad879905360134356808101a60a5412785cb12a216cc0ed854281030d6c08c891d1292093c04081db045d01361b6864705661abc302801f0b66034c041804d017d003e13585610b1619d42e18691038a0a5c0698291049a093c4cc86710c7a19bc2f084a30a420d7448e85b90b92003c0a481170232198432886b28947138426f865b0e86247435885b90946148a4ccc21501ae0a5a1b5c6bb0d720dac3dfc3950d590fc608d8926822b0fc408a84288cb7135c26d84dd0d6a1acc1fd84b5088a196a1b5c6b90d7a1584348892f04d61efc2a583c5078e192c3578753076e0e944aa836b04a5265e1db8372932b0f9c38b4993876e1cda4c8c03f06ed263e22c841c931b0fec2a6843903ee151a4c5c1ef0d9d262648383a8930f25ec1d445d98bb20e8a4c2c4ad0835260e0f18546930307844bfc4030a8d25f61d2897b84a60dda49ec1e10eed24362b0890c906b0e4437f4755819600da2edc2530751176606583a887bb04b41004253813e00b4020422d8236152c3aa8926830b11143e740b9896a15f2014c835045623cc35e897d017219bc33686750be21eac2f5897b07ba1aa40eb82730052094c2b58185045900a613983b30762172c2ed855303ae082c0f780290bb10f762e18935127a19e205cc835045623cc35e897d07ba02e433c85e30cce170c49e40fd895603f249ec55304161fd23fcc1d712791fd61358966817324d4354827311f61d2c3fc83c501721abc3d587f5093d25f641a822b11e61af44be866f0b7e25fa1ccc3990cf125fe35c897f0f7e1a424bfc3c70d5e0f142a583991256252c33c497d8d7220d411588f30d7a0e6435c867912fa198c2df890d078a0f1c357894b125925f62f183dd87ba243205cc56d0ad2094c12a80b892f71eac2f149798fa6162c35783c51295259e12880d70525127e4a586a903ae259a05cc3c70d5e0f241e5849309ae02e43a185b90952129c24f86b10d6e1ad422a83f50cb7196c2a340b989ae13b427484e10d661ad435b83fb08921f3a042c9270d5100a605c8029010925de1fa842092eb0b142114837858a0de241ac22b0d7a1aec41a877f0d5920d635d8691072a1ae413587f50ac220d441b497387d21ad241ac3c5078e1abc41a896e92e31adc26e86b292bb1ad426d86b6906b18b43b283bd077608ac49a895d0d520e0c26b81d70e96012441a496f872e19e24b6c57b0af213243b2481b88961f3a1b5c3830092016c40d86a886d30e5c346400586d20dac002496b87ea10724b4c0ed02f9259e2f7866d03de253c2c5496587161bfa4b1c3970d1d051e007814692c309a4368495f85c6009a4aec3830702016402a809907560d2c152831b001a12ec4adc40302e2122a4acc3670a8511061f984410839255e251835d0a3918b62bd862d0aed215e1a6888e8eff0edc2bd85770336215c4aa80ab003a1dfc1d4802d120d25561db8376906f0e5c2a785530cc2113c0eb86b3023620da4a9c4f1086d25461b4836b0b65253e1e2804907051efe13582170f7d253602d87949297016c1c14949823204543a24947925e152a4a2c41f083606640844943838a0a424a0c05b040524fe22c854e927b09cc0f7493b87de138c2fa866d0b0d24e61f98443086d24de2248550926b087c2a94933889e153a498c6e707161bd2301c1c50c0524be10b8690925b152c495c69104261aa2494c56111fd249e0eb81ec924b05b42464923868e0d4417f4921801a0a9c1c2491f82f6133248ec35d06b6173248dc6c909321b1248cc1b5037203da48bc12f087d24564628488922700941a684910c8605f2488c55d0ab61b6a487c35105c9205e1f7881691ff23fc486c26b0b152416482871f09321c32485c71f0e4a1c5c484c4d908d5241e0658098920b1c7c47e870c92072244480c499081123fe3f686be91fb0fa420448e991d21c6424c870691f709cc2c548f986aa146447bc02107b523d6293852f091123ce2ae85590dc523c6200854691df033c03248dd856e0bea345c8dd0d1523b6067806891d70ff421b48e9892e128438248e781320ea2472c40111c7100c00648e186f202b41b94659876a196246fc05f040523761c883990d01236e2ae856909421ac2345c6fd07261a2a44fc6af07221ae2403c4890c861352309c0e70c25198633c821f0d51196e1fa848b083a03cc309465987360ee4321801c8ca3113c2aa46478aaa016c44f838500f20bac1bc464584d2083414846438912063c248461d81ae085414c461383160422301c1d704d2083408d81ed0bda0a4207ec0fd0f2117e61fe88068bd317e42f441dd8cb607722fbc65b0c25179e32d85e68bcb19642f245438ca2150a2fac6610c8517ae33085f48bbb180c2fb40bf8c3a02fa2a1c6450a85173e323854283bb17ac0ee40bf8bba02fa00ac5cf00291e36201878c8fd70f9c3f54843806a210a39cc5490e7110ae1f3842a8ff315843fc45578442155a098c1e1026122e611088b890170ffc405474b8ac21d2a46cc5590b111e262ad8788917f11642aa41a1831622fa0c1c1830341223e193888e914f077c45348d7815e0f0c46ac01b04c9234e18b83a28cd319a42c448d1862e1222467c31707f6141424448cd862e0d5a31fc2d9070118ce31f86329197004403e48c9820e) (ReplayFast.packedGroup 6 0x1aca505c1750481282650383ab0746028c19783c2940f0d0c1928364940b098c1d583a301460ccc1e14a0380b20e0a500c0d901b60294008807893ff02ac13249fd8502142c2cd49fb837614524fcc2fd05fe0cb416449f7819a1e3a49dc1b9004d240e03083828d030e5c34048df827e24ea14dc49505350af620082bc88d311a4481451383c6237a288c511004a144a4fac13f001d24ee2c0800e860f157c49d42bd860e0af2494c22b1251051e1f4814692270d54489481d87de20724d2c4fd1349245e1ff891691f7158447d48a58ac222923aec4030eb9254628189508347077c0d14969836225a21b5c03106d527ce17e834506011ffe3ff8026923b00c448e49f1807600da4f7c9650de127b60f2854693d7168c2a749e9878e209a4f3c1df04f608024f2c0070081177612885dc93c7116c4ef49e1875a0dca4efc2210aa92776222843893b703bc09a49d981de151a4ebc7cb05f527560bd848a93a70adc1b943ed875e203a06fc3ed01be102a3fec4f90ff9274627688d9034e10a24e7c009008127361d7888288530f9c21449cb842e152a315c20d04da0f9c08d862b085119a626d8669105527262578576852700bc2a3409b81360a4a4e3c55d04a215aa4e2c31907451cee223873a93870844136854b0f4221da4e0c2a705c9054e1048153040526fe04b8246937b1264205480f8942203a4ddc2a3059126e604b83a88b8f22f409a45c180fa01ec01580688a470bfc1f08300857b12dc15e848906a60aaa0a3c49508d5013e32587530a7e07c4027804b03da02ec29e8653023e170421481a90a46007c07d85c7028d1ede10287b704051d760bd848e899b100c23c81990eba13324dbc1e5136b079c00649b384fa142c2d049b182f209040dd848a8163023c05849af866e02bc00e49ad85ba1e5440d88eb135701541ad49a984b615e24d3c57b0aee097426149a5889a04a421c49a387ee0fe400649a18e921e540678062933f152c08e88108b9f173c1d2499d815601024cdc4d90d69266634886b30d521adc30186aa87e31bdc1f886d4931b02bc051824492f30cac18d4953814202624a8c3fb087d182e1fd85070c152526281859a923b031c032486789c621da42cc3a310ab0d5424440b78a120f4c2d040b5816a02dc2c541cf835e073a40cc5a10a4e16723dbc1b7026d1ed60dc81368f5f1eac2fe479982f209223c8c33d084d1d660bc84908e8b06ec146467582f209f4124467382fe091a32dc4db10ed191e09a843e8c8b139c00f429d853a0c12310c3d50745183e08d82130f6e152a2dec4d907de16f226fc4df0792161a13ac27503521622305c1790915181e13681ec8c0b158443345e181a2032c12243dd838a046c1ee84288bbf046c42c45dd838a19122e8c90f05f5173e1a683a88b93032414245bb818a03622d9c4b9096e0072269c019002e134a291c2cd059e1d12290c25b04ba055c00e83350aed12963bf83b70af615dc12d825d09470cd400e449f811e0ea2216c38f0d1d0f8614f82e486fb198c311840886df0e2c37942b38486063412441a584a2180a071c1a501c6059a0edc1db08110a6e1f484db0c41068e13d8240810b021420440bd87f6254a040c55909420f9c26e80810b0e02f42138855106218ec1ef851c817b13742ac80810b0e0f9c250833d017a18ec31c86230f5610242b4829b0346182c1be82d083470c84303836f056502f62ac84dd0102161c19e8589034602f41f384a10a3a16ec30783e10812189433283df0ad10f8619e829b078e0b42040c4dd07ce1564250866f0cda19c431188310f5618f43c884090faa02042b4856b030e037c190809d01ff17442ef80fe8347137425081a703461f541eec6270a3d0dae063806286bb0ff41adc3ff00190a5619e80bd0e8509561bb8379015e1ed2127c01105f909361f78758842b13c421c41db855a0dca0c2c02b008105262ee86668283161c41384dd0e1d045e40880d38fbe209a05fc38d0d2d021631285ce809b131c3d7402987e60612007c0290d7a1a44007804d022e05041e283cb07920f1c357826b0ac202142c4838105ba1acc27184ed0d6a1d0c05f86670f56170c069867912f2127c10686a8817f178c05f83ad07620ebc1d183a50b721ab41888181028b1cb41bb414184d609442b086910b1619bc33686750c4620c43d585c30bc615ac1d683af09261ab40698373055a076c0a281490d66155422a81410d61076e33c83ad06ee00fc01d837304d6135c0a281490d66138c35a873d001a100c245848902e217520a4c4490aa9051610583e10525034e10a87f4810b19b43d585e3075e1ab41d883ad0ac209442b580bf0cea170c33788310be2188c135845f0e6e1ac41b9881309560ab435a85b901a60214359814187ce1e64214814102860a42042c45f09e20212069c26b09ae021435984eb09da1e643a180d30526051414a40858ca20fec21c820b131a04440424117801e15942d68028817f0ecc12a856c810707841ee40818faa128440c8790809b003c2b285ab0051003e35e85610d2200a435d836b0b521adc135800f078a0f1c35781c507020b2c16e86b309ba162433786751062170c3ec842d13321ac408d8661117d003e348800f041a1aa4105826b038a15842c586750b86266433c86710c7a19b42f5866f1062188c3398651117e))) (q (ReplayFast.packedGroup 6 0x3444738027019a1dc2591c00f125a1b7a58ec8f30ac21b82573c58b0b122b7c26e8ae691cf06ec0d9848a91bf099c47383a3078a03443c280270f9a12240d980f703c20ea4050857d16422c7435e858b0cde16fc49686a311be1b7a590c3cf0e5d2c7e00582c904c60064473466b963a1a9c395870d0e2e1b8c38f8725038a1364128866a963b23cc57ccaf90e552c6e1e2840d0c3e1e7c2c58ad296332bd43944b179096119a58ac61f0c4a1e7c329858b0a961ca2473c8e71627034406483a691cf001c4734b1196162c3e00786e30dae1b6404086dc961b027c04c4b0b801e1b82568c00f0dbd1a0656886810046001c2e78b098132027c1bb49d993b210fa583c07900f60294022460f8e4e1c8c38e86a50d9e1c5426c83ef0c1d2b46568841907f2263c48a8b02960b1b541b386d296071cbc580c2e907012b4634080250046002c00382c904c6006404c8ad105152bfe1d786e695a30f4c1d346818d02117c5684afd88d21ad2568cad115ed2bee38d870912021c9a57cc5590abe1c72579c3ff13d920a657086bd15ea24bc414870b0e3a2bcc38a482995c2152c326864b0f8e1e7c2068aef10512bde31f889e95eb1c6c38487130e4e219c3ef8468823b04744824af3881a1f7c4334af191b22bbe38284e30e052b563948ad3872a1bca414cadd0b111a060f28ad30d02173c119808f047a1194160801d10522b52575cadf15d62bb639583c70dfd2bae35e8ae701022ba61e386f495cf0f1c37b4adf8e4a0f1c37d468195b21a0256dc7250e2221a438c413b827603da340cad30d02002c1648263065a0ba42278adf15b52b962af886895c71c8c39586ff0e3a1c2c24a84090fbe27a2570c8910e0a0fbc3814adf879a0ea4119857d0cfe0094011828d0b5a24d20a0c14106df0dbc3804add8ab2156c38f4adb8eba14441ab4ad987f227b2569c5cf15a60d2c1d08ad78702227a37ec3c70df92b560128acc95a70e8c568c3cd113d2b3e3998708959b07440ce4a9d8fbe10224cfc5af0aed24561e6872e822f1c8c395871d022e1c2a408c6e70de61bac08b86ec8f3b1bd437d88110df11a060f2877707a624543ce81e50b9e08f4119808f0746151c184834f01d616642328a9c8cff1a041c583930cfd1a0634086e4922b245418485ea922b0e9c119857c8f3b16c41e983a3069e16622ebc6b90d521adc35a86b10422267a19fc08f0156091a168c01d062224520f8c0c7006201a20d4c4290f3a152a05dc4570f89013e08d8653023e10a419f864b0ea614fc02781f103da06a416880bb0bad2b2e2e7888f07512b262e783a9111e0dea563c4f509ee009a558c3f3024a2ac2562c3f3086e10fc223813495830fcc22384389287085c4a14aa385ba2a8a1ecc3d9158126b622589ac9587015401b4ac187ae009a55fc05304512af61f9844514a908be06581df0492231c0c6817e8267078c0138133149d05260a4822e957707840064ab9824e082255bc283004d2ad61bc88e100812a162868a8480af0a0c02b820695670b84006473b87e61cea558c44708752abe0d785388f0b0d540688784955b141c2828026955713ec27e80268a6b14ec29a819503992aa618c8a5c954f16c42ce4aa587fa0032551c45308791eb63d685e2954309ec2d04a9f81de03a40af464589d2191254ec025003a0c5c54d81d10996067254dc5330a5e0672251c37706e602ac2514a99874a0e8c04785d4952f087c10e8012952b08742aa4a938432084433d4a918502292a081c103083d21a62718869102d05de0bb8026914b143c2cd45eb8afa097612e825b0039044e10681d90226181a035c37305820ddc3968a87056e003401f806b00fe1aac5098099120e18b401180210746223c20184bb02e215f4245824b09ae2a4435c85a90b46146435e86510c0a198433685eb11492a462a48383113d2a3e0b78240951b08f452b4a8b91ca122424781b5151313d40134a8780760dda542c2db087920be10d882e95070ee4540c3b5003929fe0548376937b0fa44de410d832e043253ec3d314f70f540134a7982ae134253bc26d0e4929d613681ee94e7113c17c4a71869e29be1d5879b074629b60518a1294d700ac0314a6984fa09040da85a0918f03444634a678a8a10ec4758a65837204d2531c3b507512986136858c94bf1c8c2ac872494bb123c24481b502f929662448a590919296e2798915091a166c52cc40314af06cc0be4a55858a1cdc20d841f11c20cdc0cc801c8eab1514067875494a7106c211830107f20044084431580160c540bf4a5188a210e2527c05f041124660818918949b07940064a4b8a1e1682509c0c71425292607c819c948f125c35a4a4581a22902521c4e30d69290606483a4947f0a0c1408026947b0fbc235429184ae070c1484a3b89fe166251cc1c90a7128de066803682b305640094a35812604c40064a338ab2213a518c00f0d5528be2ac88830fe21fb2516c5070a1613dc35986bd1457020435b4a29826610e2426c55b109a2212513c5cb0bca059a512c7f11219288e271862a92030fa44804a218d56075c3544a1f86520c6a50ec6ab04a2266250dc0cd050928661d583a30146026250bc0170785285636e84a10dad284e018809893ef16744fb859894231aa433c86ab12cf083c1348966941f0f9c2044a0d872e1a124cdc6b71336) (q (ReplayFast.packedGroup 6 0x1a922eecb1f0b7a15a452c86630bfa188c20486d70d8a1c1c2ee869a9713151c5c48033170d2e260348b8780ea088a5bec3cf0b2e165453e81af0a721cca5bcc3e5087e2b825a0c085168200241508b6e968321a45bf808515060edc1b883b905ee0ba45bc8b7d08be11942278b40970b210c04c4b41850a07445c18547080a03d40758b40970707845c0c1e300192df61c08b7c8e672c7c5bb87330812189433285691069296658f8a5896fb2df41424b7f8046032444783aa96fb0a0c5bdc0d916b21a2a5bcc08510d20edc1dc8025004206ec44783ab01321664421844f089616c25bbc7090e4e203c3904869810a0ccc13182e9100626ec004891310d20eaa58dc3db004a0a2a434c86901a20a2c14380d1004a0f6c474c54703fe0e12434c00b00120f4c51f886c85371a7414d870282870f1413388e90e161c743958727022e0fa422584630e2a1a944348afb02862c6a474c1af036e06ec1d68267087e2bc442588e896eb098c401800916df244c1d54af195c22bc258ac6f10dfe0e343934af18ad2198c32e86230f3e1e142048af094b31f1c3d585690e81244e05180c901311a0628c8b14810b021452c841511ce244c3408b6f01a22d7c15c800c962b122c11c87e694b32c54522891316de296434082b716be00325b9c3d3004d29665b78b15148a244c0428681004a09f413b8a5905d22a1c1bb8a6b070a0f6a5b8c76900192dbe340808512262db63b489c500192c5658a891296d70d540134b6988be113c28c4b13891a08f41d44a5983761cf40064913810a296420a88e70d022c4c4898b6781a2009a589c08514b210544738a419482234c0134a5996261a040428a59148a009c5a285ce96cb0adc0064b63968a0e92589c681010a29645228025037624c439e8311001a0ba41bb8b0d00560e941c28b1307b52d2e384872916131c9c584871296272a1c0d781b30b2a15dc5a5810b08ca1a2a52cc263162624c401383a312260d544dd801b14b124c60dd892514b102160428931082a2cec565407980f219fa419cb391066219a5b0c76916a60e8a5afc027069a26e25adc71d0d9e1c5443d86a4966f15b41d786eb11861bb24aec95d0d790fc636183f10d3124c64988681050e021420a8b37057e260c0064b4b807a09840ce801c966f021422c8b5b078a24c42b1808504ce2d2c59b86b90b1619bc2df854b08ba24ba5a5c9310d020a1c04282e905722d2a5adcb5b12620a2c012888f07452d7638f84970e4924c604284150d0224c415f8acb0a8e00d40064931810a1164590893096b7008c4478b12966f2cdc3794b5980ea07f403e4b57801e1b8a5aac025050924c604284150d02151c1d283a3006a2d4a042c0850d0224c45654b5385420032521ca430d652d461e68026969f08742a94b4d85d20adc5a5c38500be00325a4c377161a2b2a032c03100c92d1e38e84e30e2902160428acb01922d165868376968714cc231810b168309840ce4b3f87522cf604b800c8c8f11443234b3b8476151a59cc11b049902160428b1584c61a041d48931812e08ec4984afb93122c543c2858b0cde16fc2a58afa810b02141318b130516098c3a68026966b1c2c38e83e915c52cae4a9857c810b008413183a9010a0e8c595802505d22cd259bc701071a1ca22b1c5630ac2157c36d45638dc6158c38f4b3587b60e1450980a10af92cae2ca8576810b098c34083a316560212586c02d16192cce4968708810b098c1d483a3010a0084012828704c60e8c1ed826307520ba41c2803103fe24c600682a30a8d02162de8281079e1cbc2278465010916f648886e10ac61c72042c0850dc21c7437887150e461b3c35286ff03ae0d9c2de408595c20ab44748843010a0a8c00640858a8e07544988409010a18945828665138d2cae0d781bb05e614e422f85950b551d06385871d0e821c8a592c8e90ad52c260408720953b0e543784785920a1caa3b8c32d0a711a063408a45004e1e1454e8b090ee12a761fc841916551dc63c28681148a009c13e8acb046615f444783a3078a079413b8267055a1dc43bc8ae113122c942308b330e161cac38e87230b16125454e4b3391d21af42c5866f0c462cc620486b0964b262435d86bd0b162be433788298c462bf23b8c7850ee22b2c119857d0d02223c1d183c5011e2914013827704fa06bc0d98267055a2cc44148b2505820074080819c949308442e24829855a0b04231801d149220a2598caf30f0b1a045228785004d2cbe0fe8b2d8b5a154a58fc8e9163e1c2a3c2c7851613100c473478580421dc40038b0915951dc634087710f0a0fe420c8b171656009c04a80d1074e223c0bd848b088a115c28c4b2b83ca06dc594c17501ed2c5e13e88df84fe009a3c2c7710d02002c13382ad0592098c196875d05d20e8c0688785004e09f413b891711be119422f8b17164f0f14592c98915c22b7457c858b0cde188c20488e9163f1c7424a872291bf034401381af04fa237c58bc57d04660ea246fc75d078a099c58c88df08c60e5440848df8f0a2c5a08ec72b023a237a57cc69b0e061c143628867106621ea14dc71105361c3a56ec6a70e561c5c38f87250da2241408d861f0f2609324c4cadd15f1237e4e586a68ee3002c0038771082a0b24131801913120e8a3b8c68105d22c7c20c845d08b2237c44788e7004e) (ReplayFast.packedGroup 6 0x84c134822c881b0e8c5b18023111d0a2e042844b10320f541e9828b080a03d401380f10a02166c29981bc85172e0c2a3423190060b241318621075200645c24143963615b4442889c810b08c415c808481f303e426e84db0e1d03e638884e30e310216145823102862dfc15182a101f2021419982ad08be1194227800b081a10641d6826710e214a456e8989163e2b845788a590c522d6a294c87104b60a345c581ae8833099c3b2801d011e02bc1d58673164d08c607c84190462021419980f908be0a2c1d6826705d20b241db8a8305e6113c0b985290ee6151420187e507360e7c1c08247049621f2498c27904ee009a43ec6bb0d7a15644288ae68fcb12340dd8b6906aa1f94006452984fa09fc5c4423181f208c420cc4150832263a118c085066603e422f828b075a0ab416483b7150611942278b1f0a5208c435d830316ea1cf657086630cca188c31984090e0a1c1c381855b121114a658f826713122bc435d423184fa07441188b9f10fa151a118c2310a8e10140b78b17033a0f4c11983aa81f314a415c80f8835f06cc0d7819c881b1034584467384ee077c33940f9851614a40a182b701f1050e15182a1091e239c39e823d075603445b540f9810a03e4294829f0516050c4c5876504b624c24c5c8330e5d24c62d7857882870a2c2948b7f010a0bcc151829f05420ab40a18b088d031c2438d83e916ed050e0a1840d84fa2dca07cc529056e14a415182a1051602144c5876501f20e1e0b9848e81f3262c14580850eca118c22582f30a520a7c15082ad04b61a0407c83870e5d03e613381b3035e09dc0ce80f9081a1c24394871b0d461c4c51186cc881b2b845698af9081a24c430f498b851614a415082a313162c2659d83aa95130d5c013498b851614a4150829f05e61a0404282a3055a03440a188e715121cf20a1c0d1131224540a180268d0309f413f802707a613fc1ab45298d020b14042868116de14a4231837105160ab417482f708a60edc54183b916a2175c3b9840307ca15145bd898b051a033404a8b949317099c2eb80210376249400680d9073e00dc02480671196082c4c586bd0a962c224c5c64d0c961f1c3cf875310b62b9c29f85591315216e386872510b61caa5bdca83070e06ec492839b07012d461dc827904ee2d445bd4b0996121c223cec92d0c9a0f1c3e3879c8a531a04162852896ff03445bf4529810a0a2c3408b6f075a0edc2948b9b055a119c2eb83fb174326dc2a34b9b83be2e6c5cec4150a8d2e6e0ef8277055a0ba423383870a8e0f941fd89890e6514a634082c50a512abe3e38afc8a53021417982f705d22dbc3408a83076e0dc41dc828b0b562abc1c38b9b051a033404a80d116fe2e742a38529173f07940854b9d8a8a100c5ca452982e6151c245852904612e6e13c8b7a972f009c563831709190e1e5a8828d019a03441c34b5184f22d441c04b6f8d020b145b74b91879e20cc3c7859896df0214340828b077209fc06c8371055a0ba417b82f316dd2e2e4f6810a96df09ec419827f04fa2dbc2eb8b89804e23361e9850911992df659e824696df118c1128b9090670f3c1c04681810a0a2c4018415088a117422b82390d011dce47381730916123c18b85188d03200c41988e711d21a0418b8773091d1a064738680906721c41338b6f0e521c6c35187130e4220cc3664b6f925a192c498c79f072a24c211ccb6f0e5d08c611c823103392dbe1e78b0091d30e6c24483550a3121a6004831916dd0a2e14582c510d20a2c20c8415131e0ba4590828711d21cba498c6eb12621bca5bac6b710ca1ad2498c8670dd121a614582c510d1012e36a804b0cf921a61458419082a263c58145dd81ee0032145c5dd010a21a41cd893101a20a2c0688b72965f1574407486990d2177404282f705e62dd41dc8371076e2a0c15b8b7d17120a1c5c58b7b1736256c14588e7126200345978b96973706ec1454b89876e117c5c48286972301f43454b8997122e2e4c080cd019200340f1803696fb02142ee8b7506e20bcc17b886905d22e2c5c88b7d08ca113c1db8b99943a1aea5cbc545073e00da5bec3b70b6216640dd8b7c972b00dc0064b9185060a045c88b938a12009a5c8c8cd004d2e3e2ae8b8d87ce203a5c5c0850bba0bcc17b886906660ba4279873d05920dc41db8a83119a13cc3c18a3f17162df61428a1b16f92e2e27981b3035e239c29c8403168508b637086cf0e2a1c9c11686a49637178c36b48698bba021458080d107360f34335c931004d17762ee866b01a22c6c5c580850bba21a41db82e9070a2e345978286971b117c5c5c66b078a17740428869076e16f41d68267055a2e2c58f81170ad2198c32e86230f3e162c3c24b8b8cd60344042886905e60edc2ee8b89851616ac557c1bb155d19ae33585dd16fe0a2a5bec0c3168301d4345466b810a21a417982e90bba0e0454183b7075a0ab45a0845f08ca113c57081af036616f4133866b15ce0984587866f033a1c2c31180f908192d062de8b4096f317043454b41835e06dc0dd85ab0a722de43994603870e17f650983aa8bbb021443483b70b7a2a0c1b883b9075a0ab45a080d10b2a165c1e783d305d21f341798b7916fa009c2a98b79036606bc140853901b20adc15682f708ca113c5c4840501d6067412585dd0dc21b3c38a87230c06)))) (q (q (ReplayFast.packedGroup 6 0x2d361c586d492cb259437386f10dd22e3c376496592ca15741c586f50dee2e3437d4b438d5a0ebc35d4a9395c22c7c5498ad1075e1a9438e8741038a13643e38b0b8c72147a584c45901ed08b611686fe95a30ebc3914a93875e1c52523c3a90bb221ca512ca250bc51eb64798a2c817f1eb405f495192a21b4a05fc54b042e02fa516c56d12c3094435540bf817e1a624a8c38d0da92526100806f041124ae50983a4922f291c35b490792c21b8a370c6e1075e1b4a37ec6fd0e51216610b85c490ab0c5c42c417782ee1772294c31710a903de29480f7058a1174356839515a11776245893b0bb922b61d283a907a6223a42dc08900391f7e52e801c8a5303dc1628238845b0ebc372417d804e245c00640f781ee08c411685770b5e03dc118817d0bb2098c4aa83d5074a01ac129417d8a5203dc118822d0fbe0ba40be89550aee2d8c58685af0b9e0f3c2c88b19132a00320bec23104c60e8c590817c8fbf14a407b8231010a233c4568b6305d224ac4a483da8a5303dc118853305d21f7a139c489036a123a07bc273045a254422982e90a5203dc0be885b004600841e880cf01961464483800d145a15144f8868a945b23a44cacb4306ed241e160840312b623a400e8b0b06ed216e44f822d04e62544229852901ee216c5a548fb920e137436588fb0db9241e36c88fb0d8d233639a854a90b7114c1e6802705d205f416083c505ee0ab4466837715060e6c1ce816d15f62494247800d169a135c1f28545006e0154549854b145a19343e3885a919b0f340138907119a005c0e3816d091606e44ca802f070a2ccc020806f020205724cac90715ae0f140b6848b09ae06e4584800d00762a4c2a5864d0f8e28b4386899510b528b658e87c8919b007401e88cc920f100c59948cd804e003458c86bb145a1ac20bec8030592098c00c801b075217645098907000e0e1447c83db091a00940be40f784e60ba4419852907aa0bcc466872f01ee15145b48b5115052da6139852905d20bcc46688330e5e03dc2a282c107aa0ddc585801d16a3297401340f784e614a417482f3119a20cc39783d501ee2d26541839b004e2d06285892481ef09cc4a882e905e62334419852907aa1cbc1608377161600743458a87001a100c0bb8101004e048407b4b0b807e1a2a584c10101ed2ab606c807492370e8c18b837716c6246c010851894bb142c0b6848a92a309cc116808508ce0ba45188949916e0fec467894907aa16444a8848b0362009a495c3fb119e0e041e88027155a122c21f816d12d122b61fd88cf10060b24131801b091e17640bb8a5c8fcb009c09382010412086c03247d38b4210bc1d14273845a16f415682730fa61f941d6878505d2114c57080f90e66296433688ac8fcb103416482630032114c1d183a91086241a3e9c5bd055a1f4c1d682e91066114c57087328fa71f4c11c43e988122bfa139c5bd045a02141568b0904e610341d6800f16161b5c36d86dd07d2203a206c40d0dbf2b2c3f28376885f0d3c447427388ce0ab440182c904c600641d183a90bb20f145098873085e2b5436f892b04e52c2611682e905ee119c2de8085055a20cc11c87d3075a0ee41b8873307ca151c584850f0a1a29f444783ab142621cc0608b40961316c42cd47d3881a2b2c1bb83d5161908b611682e90fa608c440f89c90afa149c58489550156097c4ad8b33001a2d0e01d868a967709b435f4b0984620b24131801900360e8c1d485d916112cce1c28b238056003258cc40302ee122a584c489091a241c018840302fa0e1401283da95f7100c0b8848e8fa7118c3e94af195a60dda573c0890126227400e4abf8412080455f800c8fa71f4c5184ad7870a151c02f88e295a70e8c3f283a88fa708b43e982e905e62334279880315062b4c042881895a70f541cd8925004d126e24d86a892370e94396802d113b256c00647d3810a08b4279859b0fa6151447a848b04c603cc1bb802f00191f4e042822d10320f5423187d305d220cc17b8547080622742dd822516f1227600c82c906ee00f400647d397060214116881907aa13cc2cd84630e9e151c20187d3113a0b041bb801d161a0ea42438b42913b098c013848d075206c450982088fa700641648377007e00f4114889c85171be414587d2913b0804006812d004d08b611682310a6621f4164826307520064483844b10851f7e3ef887d959625543f2c0cb16191f7e11882c904c600641d48a13070a1cba3a5c02d12a910be2a3842f04111c6649785630fc91b7e36f87090e361c9c366849911f61f7c47e427395f6152c139864d0f8e1c62116c529078a08b42b18085055a112c231887d0d7a1d2c591487d878a0ab443e891b113a106248dc89f12030f341e88513004e020c006489d8ac6082c3f2cafb0a96193432587c70f3e161c57787e5051521f6156811d823a1ca23f2c4e308d21c523a5c64d0c961f1c3cf874b0e32162a139c6e104e61b3a38cc62104e61c623c2c70d0e3e1cac3c2873f11091d2e37087150e3a1b3c271874a8e331c6436b46218c421b1238cc9010db51886364891b11f914ce1d1840d04c514a61748ad688331b7c1358b18851709ac36d422d845a207c118c3b7100508b61458463010a112c40c83d5042616f4156823116920eb40a186630c4616fc57e8b3284271b8439386a50d9e) (q (ReplayFast.packedGroup 6 0x85c09d82a10bb20ea404782a3057211340428177064f08d42a341778016042c151829f02ee00741968871064e13f429c81ad087d0c9e0058027026a2e020bbc2a3064e07240bb819c864f009c19381890482077c4ed8b80842f04ec15083a90bb20a8c0a082b91312023c1e28085055a0ad415b8463003a2b5410b800b02160e84013816b039206721d0c3c5064e06245d9824103be2bd2193c34706aa14e211bc7ed0d9105de0b581b50ee200720a0c5d910aa09cc013413b864e03dc04282ad02ee050412583a107460e945b08ba90efa0c0c44782370ef2096c0cb845f004a04ec58f86bb0e7a1f4c4c48b248277105422d813a874305040bb832701ee021442b89b9075217640478235046e0e8412d85770b4615342d48547001a1de40788511040218841e68027037a11940e9462184b6007403482c1008a0bdc03c43a181ee05040bb8857075208dc11a808f0bb226e41938085171e1de41d083d3004e2e742a380f10c421aec2ad86b48c43175c31088d5059118865708b1f04960ab423282c106ee00744ce8193129206f435d84d7164a198c3118831081217765d7862110721a6a2ebc5a711350e8607b814102ee215c1d4823504962e3c3bc83c5055a175c5ce898915c2246c07c85870cde19b431187ab164a1d0209dc871027505060bb832701ee02142be814116c22ea40f28a8e8283215c4dc85d902820f4c00681e51416009a0a0c8570752023c2ec83c5055a262422f8b8f03ca22f4120816f02ea03d400e802706a20d541e6843f08b22c7c57082c115c624142b48aff15a22bf430f879f028105de07b85dd07421da41d183a515321df404a8197062e003420181768743021407b83a1167e021407b83a110ea2e322eec0f7010a22c42ee8b70922b08fc24745dd810a03dc4588b85167d175e22f83278bae03dc04285dd07422ed45d58915064e212a5dac08501ee175c2ee83a1167e175c04280f70bba2e141d0c75d0742238a5d5cb3f10eb15141d08874916307944584b85874226d4121484b922a0e8447189b5049205cc0bc801d015600344258b5e96df08c41d089b704852a2e4dc85d91515222e445801c922b0ea411b848e91c707945b7484b819e00da3f2c3d503ce025c33a8b5e8bbb175c07b808507460e9454c831702e617744db82408bbb05cc04a87690efa065c47185dc8baf175c231891501ee212c42b83a9011e2e143f2857d078a096c00e82c115aa1ae45d5855f0d692eae5218ba497471a74271869e922b175c231891492371c3438f84690e5524563f28bab01ee212c42b83a9011e17645c28ba303ca02145da8241117a184c0b780f51236245400e4bb58d7a26241e282ad042f092c10b8bb30e3611a4393484b8bae1f9407b8ba303ca02141d18ba905e610bc0b7824104b6064c4254bb3928e19343e3821717632bf435d4baf8e2a2bf438145d781ee02145c28bab17461f942eb88570752023c2ec899f078a07941568989022e2414592824b048205bc0ba801d004e24561608914920b198c32e86230f3e2414456c0f90b0d175e0f283a3074a098c04782ad000e151c1bb80f1008225242eb47e58fca03dc5d18085175e207c456808f03ca29f42808175048209940e481bd01e2151a5d7c0850fa51f9607b8ba317562e14042846705d220cc0f288ad012a1f4c1e982ad0fca175a5d6c71b0e4e11a43844bab81ee10544f68ba297530e8c1d28327011e00725d3c26d0d912e9649787c8974703dc5b08b8f90ae2cfa5c2c0f7010a2e14467860b171e07940bd8b9b804e02541244b8f970a03dc1fd8b8d801a2e2e0f38546970b03dc565809715e6003245dc82709b622ea5c0c35106aa10fa5bdc1e507fe246c097802696f3096c2be4b7789b61f223c3c55b092e1e1c461414d829a06f253bca770d951b1e13686c695a32b443764b6f82f6092257cc6c504da2be25b5cae1163e1cfc20486250f8e199431c8b6b0d4a1c54391871d09b220aa5b5c8130ade2c2e1d786ea8e7f2b8458f87030e161c1c34d870515fe156c26c81c514b22c2a234c4690e7e204a10bc7090d362bbc10b45cd93a21732511c6f70d321be451186c296531ba434b86eb14461b0257acaf50d9b09b43664ad38dce0e3437a491b9652009a10bc2170f91240627982d091f31d740064231891209cc28c40f7810a03dc0d28b0916d608c42bb857d0a9a16a412588a1059225542068465089e2b4c055891b069a00744cc890111f20f6c4ad8b83019e1eda5b5c0f7089e03dc22f8b6a91ef009447b4b6b81ee11940d28b0916212da638a870b0e461a943678b4389ba18aa57dcb230f6d0fb6386872b0e2e1c9437983e711e60fb255dc69110721aa2429cad31596223c0118b0c8d1b09cc42a8852834b03dc346844f03491a3607b85a30efe15dc2bc88030eca065c20a898e890b1bfc241c3930d19069635d80f708ca02145a18b0908be09841568abb075a2a0c24286ab04c2157451686630c461acc35b81a509062b3657e86b089072d0457d81d1026e042c0ce8b810a8e0804241854d0b3512161cd84850b42042c217848101d2151a55dc46508be10341bb8ad317322b340178aba959b151c24084030b362c8c2a687b6834b15745c6869b034a1b12242c39b0b4210bc285848515992d0e07b82ad16120ba422f8833168625964b28b518da6) (ReplayFast.packedGroup 6 0x2541d540d3823a034c1db80451605034e02280d3022e03dc15b8a04822f04740228085029a2a0c08b839f0349045e0a68065008a047406982e907022a0c1d682ad0756025c0e3811705460d6a08bc871070e26243c28b1f0d02114c496879d0c9a197c08b41c7889601920a6c41901a71114032c045010a17740a6875b029a1194518804500ca047419980d3029a2c042ee826307560ef43b282f71376096c04a88710af203640f8854d00f619fa0a6c06505d2262c03280d304c6047402285dd077a0ba40a686030e5d053603280d304c6047419980450bba0eac3b282f313760ba4042825b070e025429384670a220d5c01381c70299149e03280d304c6047402285dd075602543b2825b05e60ba404284630af2149c35087408bbb01940698419808a2812069c0d305722c22164c419026d08e61358906817f2c5405f895081a7116406980650471034e22c8457023a034c150c76504b616bc4b640d3808a0474199808501a6007404780af048607940f38b53075505be18c800c81a7019408e8333142d019606982c90c42011408e873305d20e0406980850b42135c2ce854d10320edc541837107720eb415682f705e60adc23282a1012e025406c807d0dc6019458f8a4d0a8e10140b782410496080c57086bb0ade198c311883115fa1772371c09513662e22069c0d3056e03da069c045023a1ccc17483810dc60edc1d68085055a034c57089890f0a29643368aeb1159034e54180d302e61d5a399c4590c411b8e22f8621823a0edc02280850c422a9c3108085008a2062310c11d076e01141d68085055a188416282e9056e03dc0698ae113120e0439940a981520e1a310c04516021882327c7150e3a193c36746a182d62a22310c2b7023a0edc1628a83008a0eb404282ad01ee118c06987851312069404b800d03ca05bc120824b175a2ecc4a38ae90c9a1f1c5d841a5875604ec15981e716a5034e541817301a615142018b3d0565034e541848f01530e7c1504045815204741ce839b0666021415680d3008a0f3c1e683d10ee21164232844f1376009c1188a31034a1c243b241a5875a188203cc6a10e221b2c08d8ada808b02a408e804500f21d941db85a30af2096c0d2800900160a8c43689350cfd01e602283d507a602a4069811d07360ccc1d682ad00f221544dd8465089e009c13986218e7e2c7c57084090c4a1994193cb750d7501e6022811d150602141ce807905930adc0d2407985660adc4db4045815204741ce808505921d941de83b7064e002417b84651462096c15981df0af20114476854d00f10b2606980a9023a0ccc042885511ee1dc416489bb0786002c232844f002e23a40bf898d0dc50c9e08e839d010a0a8407b40d388be02a63e9877d079e0c9c0548771055a0ae41e28811072a034c3944415836a105220cc1b10c4102a620c8085023a0e7405487650efa0fa4384846314611c2612d877a88330474054876507a60f542d282f3004e140451c40a98ee21f4c193811d078a0eb415680a90e5e0f3c4c482b910220e5434040a9823a0ccc3b883c3015e02a405687d3064e0a7c004839d078a0eb404282ad0efa0f3c1e8898910aa1e1417b844b08c610641d68243070a077c03186bb00fa082c458871b0e261c24271884c916324b43e4864d155e2bba42ac2b9064d1f4e19382a3023a0e6c13983e90efb1cbc3b8c2b7064f047404280f706660c9c16489b717390c9e1ce8a83054304ec4da82b2827707940b78248823b04ec00482a105460a6c08e83a2853715f41d485d90a8e08d44a9411d864e04ec15082a302820474156829b0ee20f3c15c82b708ca113c4b28a930d591dc614d83270276047415c8465089e2c42371c2ad05722cd42278b0e87d30f341e88026856b0d5428b429b82760a841d4808f0bb20c9c1518141023a16ec14d83d3079e009c15b84650572002415682f7056a113c00e8b6b02d6092c0d181f1008a01d433f429b82760a841d4808f064e0a8c0a0811d010a0fa415b82b908ca0ab415a844f003a2dac0b5824b0482077c14d43e9878a0a842ec802706aa0adc1f482a3055a1b8a1f4c2a308b621c4151829f00160ab432383e908b22b721f4c989055a22b4337866d0c4620c43d58b5b05722c7c57083e911051b8e4c483c510e21b8c38cc73d0d791b8e58f866f0c461ac41f6c8fd0d690a6e56e829b164e2be45b4808114ed0c9e22f811c82ef161c2718236823b04ec15083a302760a840048177023a0ea42ec8b2a823b04743b8813a823b04ec1508177054605042de83c5055a0ae41938b1f022e0adc408811d08a60fb448289cc823b04741ca80d2864f04ec0bb82a10546050415c83c5055a112c231832708331c6420c43278dc61cac128891a82ef05dc09d82a305420ea4193857c81a71c6c3848721092a034a0bbc13b02ee1dc61e782168e831df454d4621835a06720bbc13b05420a8c0a081770c420adc15687710546114c3a0811c8efb2e7c120474190e21d02069c71b0e121c8406988fc8ee30a8c15f844710e22b543a0c3c50e821c9c38d86ef0e42125c26d83af14651d064c483c5125a192c3cf873d8b1608dc4138a768c4305dc09d82a1054605041e282ad0c420adc40883951695188615c813a82ef16ac0bb4415836210fa1d0c1270379085e15b872e829b05ac0a6819c82ef))) (q (ReplayFast.packedGroup 6 0x12ec2be418d894e02140008467076e1d9425e87850f42096c0c681930eae06a4105854b0c961e7c4b8879c83531f2c008815d022206a433788310faa1aca0d4c9710352181436c41a9822200440d4873502460034397805300f6144c0618a008f970e5437647a18002129c2d783bd0ba51e763028787872a1b4a3c2c001094e16bc3b283bd032e174a3bec5af0af51dee321801e89db025c0f384ec894f129c35e477187221bda253c001010a1dc435843b1894e0ec444147718d6628ac35d475d8dda0204378400180021af23adc0e1144d1d360bc84f48cab0794123461b8366090a30bc3b7101a27242bb84c3111a028456445f7918a13dc49245df90fa0dca2d5c82d1715160e2af88b28a731d941cd839d0a7115fe12e857e8a73096c0b983870a8a091a293c90d0d550006231800089db00ec561449d876212a444140d581aa0eaa20cc4030832127401344b180161004554449d89ee2c620b8c10102e2067223ac4010632190a214c5e30db10d7e188875c834b079c0d28a37004d000600086b88673025c0f381a50f660924176c3d102f2009a158c40303ca247a08cc1e7034903f6509838281ab1d7459e4001810a0004358401f95062a62002c4010632149a000c0010f7e007c1db84af0009007e35981190a361a441588947174a1934325865509d613b43cf861b0b1609c43a1801f0c2e1aec3e381a701fa0352158c5590d75046600087bf028a0464359414589620c441b182c1076a0ce208cc0010f7e0f1408c84b3150605143514119823215642c186a507ce272c329835f023e1f2a08cc1190d4a251c32686530c961eac0d3811f0f3e095c4e882b0823321644e58a310ca6047c08c83e70c9a1f1c3d582ed0b0a109c165835f01fa069c158435f878a0e0457642ed80021efc1e2858909ae0bb44e28769113a2a62176c3c50b560eb45418173091615141af824b032615b429c8aed05da0e021afca8302e60d7c24643e3801e1b5a1afc39f048d0cf6257831106c60eec19c432386220d8c19c404f809e177a0eec2430482023c0ee42578956095c2db42b18ab20f241e587430b720ecc12c856c823304642768428852b0c8c20441dd82e6007204dc6570b8619343d58259013615b20d3c7ab0f8e12a4507832111050456188833880cb0ab441e806481ab16e41af83b301aa0f8a000c6b50d66138c2af874d010a2e941e28001076e18b42978005808a0dca000c9470ca6047c40b864b0f3e219c0d384e30abe2e9440e833d0c9a18c43e38ae10eb61a44356829510f6045413582b10bce17dc00285f503ba0004182846b08ea1274071475b928e194c08f881d0596138c2af8ba5078a0e04569474d8d761ad40428989128e194c08f864d0d66138c40e8ba505960f141c083c515d206fe31887ab110a06fc3c4474180be0b540064085810a1ae239fc7650af91cce30286aa810b02144c987be8e3318cc3384085810a11745184413882e01920a6c69d13ea1b62042c085082621c40a646e387721cba0a6c085029a12e422b845d0d72124c496864b0f3e1c6437186bc8e3324b432687ab075a1af444186ba8dc7193c1e28a988c9f193c52f85590e2a1b3c26e8a608c9f162c2c38a7709ba1b1a301c33707450536042841310e2021422b8493029a0f1435c89890e6a152c325879f0e31053635c8735029a152c39587a10c9d05364c486e316ea0eb41d183030e6a152c326864b0c62180c3cf80f9029a2e9c51e86c68dc7198c32e85bf0f3e1af407c8589119a1b3636687288d472a0c1d246a1863626e2340c08f04c9197e5af876885e70bcc3a6462187a628ea150c2a1048514a611d831307550a861ce881881530fd40cb8773015202e2042c457010a0a844cf451983ca09240de811c89eb079c4df4085810a0fd422b84f50a5214644738b668a3314a4118831907360c444258b6e89eb011422b808512ee0fd430784f511f21884188831702f604142458a99003a1464473898c89eb079c04b81a50ed20eac3b988e706220c5c00e84f5004d1886022800d0c1f0c64155848906a608c2042c0850d79180e38b871f07de2d7439287ab0c6221940df890a8bbb1fcc2c4452785aa0aaa042c45d0109125e591837883830e941d1808f061a00720dfc3ad02730c0c1d1408588ae03e44c48139010a0f942a283f91346025c0d282490566090c1e2816502fe092c45681b10cde16fc0df87210e4e1e1c38d41bf8f9224b41058200834b025c3b482b304860eac54180af06520f0a0c8c3f70019021609c8045010a0254210861301a6079412441399312069435c40858a4e011422b81390212079406e861301f226241158241049617740c887130d461c84393871b1186125c1f786630cba1d843c388310f3e07040df8167010a22b42c485e70529064612581908bbb2a0c1b9419193120644438860e832321c4496864d0f562cda09cc613131214440c88197020a1ae40d2824103ce077c09c81bd004e0b4e169800c8a4f011421041a584ce0692069c61301a6042227ac0cd015a00da20cc31709ea12221abc2b315050bce189800c842f0c4c01341c78036285a0d2c9470c961e7c0a6ca430b1103de0cb826481a7065c12240858e26207438d404580ca113c0428065008a034c45b85a1085e14342188a4b022e03dc5378216823b02540134117804e) (q (ReplayFast.packedGroup 6 0x12d41fa84130842184c2478311018e02e41d2819701420072063c4b1007a029c233800107ea12d42b384130842184c245850b076e1d9408285fc814f15e42588153074a0e8c24084790a8e01142be803512a6031c05345fd8e5e0e0c2fe849b80ba009a0a9c4b1076e000411684b1076e15e40a98a210e6a1e1c397854b0c961d4c1c180490935054e25880010b261d9425e8045077a0edc0a9854703c2078c39785fd800a00320a9c545090217f40a945d18d820c861cb867a852b0c8414a45a58d620f9c3594579800212c42bc864b0ea616942e887350e5e288430b45798b4a152c2bc872f12961cd230bc3831156012413385e383de1aa22e8c001096216942d0872f160200141c1805f03fe25fc00645a5876e0e945b189c50746022418884bb15cd15fe01180210a29159e28488d08a7f0d4c5384531806221e41d5832907490fbe1f789088a5f0c5c40344b1800212c42ce8599113e06ec150878f14e2009a063c3a5018e0e0a272c3831066284c16a8820896316c401ec4570079118e2d28616885309fc08c800c87e30304013438d86520eaa1bac69102361aca1afc765098a26a21abc1e7017d0cf618b877a855f22ac397403d8d72000401e82af113d02fe1ce8356807b000401e83cf113d00f6000803d017e169423186b504561ac419e86bb075a0e8c18189470c9a18c43d587c715c22bf4359855b102612644de81bf06420274239818709ca1d6a19ec9470c9a1ac43d588850d7506be585871c817f00040d780bf0c2e08b2191c00900160aa4436422d8e5e20cc1e789f7070502fe0d78001055e20d405f8001035e0abc01e864d0f5608b2157c3cf10322e44150c3cf112d08b6567822d0d5506be00085a50a5e011401e80bf0c9a1eac0d78373153a16f40a186e115fe08b64e384990d6906be3d585bd075a050c35d40bf88c6251a01ec001007a14bc27982af0e5e00f446280bf011e000427984b30772007c3a783a907aa1f9418c8027022b09f4158800c817f02fc01e800109e610a205fc0bf007a2314000852f095e124c3a7811507aa118c4a3864d0f561aac4e3821313fa009a08ac3a501122d8a05fc00109e600f429782af0dc62312027c2a1074900f6027822d0c2e0454000804f045a02fc19183d507a6011423180270832042c046800d035e00f438d41af84c213cc0d7859a817f000405f822d8002169408a8261009e0114231822d07a60f5420c810b064602340138145001a0cf400e803d807a0dd219ec16d15350c8e1ea83d3169108b60278145022a011400084f3045a27141d28ae705432c341bd422d800220640278a830002169408a826108c613cc4ad810b153605b44a3864b0ea624bc1338869001a08b40138283019a0e0c1c883f0845b011418b83ab028300b41bc4115809e00043be8a8315321f9404683d50832003205fc4f30b31023620083190281013e231804e810b025c43f84f4809f0004335804f0eca207a027c001022a013c33580450646007425884f3010a178c0064085811a14c2027c1150cd60004279822d010a02fc05180ad009e166a116c40310c2122a05fc001022a251c32687ab0cd612c43258753125e13cc0068085014602b402780b7103222ac1ea839b045a009c47a848d0362151401b8abf009228841c6849b0da5013e1d684b1128e19343d5800d125e13cc1338a570916151401b8049019a2e5c1408213009e28b42b3853e810b0eb43358115096200042e88085017d04563358045000204542d2833d0eca15fa08ac66b00020a8408a808f00022c843c242a1800213cc46b82a10c422c5c2cd42a1800213cc3d0801906220d7c480848d0a8a1c4c15047a18002007404787850b2a0e6c0ee854511e91e1600088190f622c5a335c00109e61df43c285a50c4216642cd83d50cd60e6c40f478580021df4279895b021609843c286210b32166c1ea81af004d1e1600081c70efa0984279895b02162a6c0b68a7d148220623bec00109e605cc245848d062e2c5c43a88188a7f192c3a9864d0f5615b429f855d03de1afa214c52f0e5e0abe1e78598809f152c329811f0c9a1eac3e3821308522c6c2b48a0f0aba1b4c34a86bf055e013a38dc71b003908b611686fe8bc710641ea8ae7074908b611685e30da914c659083a4822b0114279801d0622045458985310b351cc602a800c8ba3071c00083c30ba21c6e1888a5a8ba314c42318013038e011400084f312020f0c201840106221234389881911561742389c595151a0eaa042c3cf001a01541c140018d7a000404286b08c03180443346fd89760ef43b1857a8003000435c439986ee0dcc1298aca800300041cc4579872a22a2253c3a5070600c44a9418d877609742bc40a786e61cba000c001094e1c84053871b092a1c4c07c808508ce00440c6858310ce0f1437e894b0d99129e000877d010a029c25387850336228c00e83350e611e1625380450e631efc39883728efb000425385af0af61cc61db87be814f029c35c4359877615da0c6c66f0ce2188c418863d06b1029e253818d0efa1e843e984930976029c05583770d660214000846700221e142a58731105e1cd23c2c0110f091f4e00085af031a15dc25347a180021ada3cec31104b91df60c684a700021df23c2c4dd0c9a194c3e3863d023e0d6628e835907ce137403289d68353) (ReplayFast.packedGroup 6 0x298222ac4550eb51ede1ea87af84fe16720adc5a312da056c12e46c190e21b023d0c82d130506360c685768ceb09fc3c44115822a079c04b86748f130254471878780420f543be84288f0b11944ef477d8632045a08ac50b02f20454200877b863212422d4c1c70a650d7e2d4835f134d1dde0f388c7056627fc01b475d804202541d283ab0652235c0e383c3048e02b40d2875d0636002c0bf475d863205ec00645678ace1bca38dca070e351d6e1fa89848e8312541ee473d8e1a12d438f47398b522262369c4610da50cc619883648dcb004455645f7892a17da272c00709c9177e1db85de845f034411744cd83ca133218ec51b06390c1e0aa83068dc3078c5274669881a0dca309c25d10d918162c0873c834b025c0d245f78abe19a20a1c911028513960f18612899f0ffc4ec422f804208ba266c17b0999131e1b888528963002c53344a3877226421c7c0170bed04562858114863b1094258431590d22712183c19b09450a761ff882484c70fcc4ee425f866e29e211cc3f9123107e61158238814f0fe405341d5804a0c520b8c31d053905662c08b1c82ab066c4d740fd896a25aa04fc04f013e1b8407e81d507060e042aa854f02920b5450381f904c60c0454b807104460dac0ac8155074a1d942ba857102e2067400684870edd07e61fa84b5131e151c01981f901d207a20eac4c7009e19fc4ef857881fb131c02786e509ca013c07e867f074a0d641c180311346151c0fc855481fb139404f86e103aa0e941d1825f002e03f20eac4c7013e2b8427285630dc228c41b780f9071e08741d283a31086097c00b8a130132032410181d5099e1b6436a8b05060d133e302836e84bf133c2be80a104bd0e3e1b78a21071e181630286ac899f0cac267471b86960bfa33dc3830e820e02302c6050cf61aba272c4c7009e1394372c9df1461139604f83bb0cfe0e0c2728380872f0e5c34446e1813e013c369c5a90a9d180635783930cf10e3e1c786d2898f027c02789ea839f035c300409f898e1b84372804f0a9e0e0c1c082d905aa027c2d681490e360fd42a381f90066003407480ef083e107417584b908f216840e7815f17311c6e298888f0636268c38d472f92c61bca38dc32b08351c4e199841a8e03003c36dc67d072e1b4a183c6db078e0c1a2a0c11b041a150441c420f841e19e2370cb510dc2013c00789df0cfd1b8637086e5117e087c33f46e18dc21b9445f86eb0cfd17b615785a083af17b40eb820f10290e3e36a838f0cf91b9635d809f098e013c29f8a0514121c0437286ac8e03027c263894b0dd708845cc46e5875e0c0454b86e38d6e1aac50887af11b5027e04f86e1809e221a347c6e70f121baa33dc9590cdd159e3ae86e6813f1aec04f84c70d5a159c5ab839704421a3a2b3c8f3075e28b433385c30cc617c4105838300921aac3fa87f90cc10d661b58382813f131c35d86ad075e0d640078b4d013d131e0278554813f027c369448f8f5a0e9e33385c314210d66110867e813f1bc437986e5078e2892032c54f009f019402783b706ee0e941b9809f008a12ec429404f809e1194032804f091e0d642d18567098e16743a881bb050a032433d85a30ea215dc23c83a68cf7013c032848f0b460d642b384c7077a174c12589988acf159c247466b9086185a316c82b0d21185e00481ff0755123e0278459091d184e02f87b6891f013c232804f091e117c1f18b570bfb003c34a86bf029a2d0c35b448f809e119403285790706017c0a48381054a0d2c00681e10a8e100c24745798d5a003c5a6448f863600641dd892a80cb1acc02784590d761ac41ac804f08ca28740278359091e119458886b70d56013c25083e708ca271c33186650c4618f403283790d2220ac26b899b0b420a0c51f8b0d0f61123e1ac804f091e11945cc448f891e159e29f804f0706017c030838105b20b544fb8027001a153414080828a7f1ab41c5c38b0d5d139616c82d506360522247c48f09c904f60db813c8a670cdc26a442d8de610b438044e586b22c42263c59d0b320abc4fd44b181f2136438f44a7814621ca247c465009d0d6622f804e8627290c35e422d876e18b20adc4c706b105261d18a6d0755013e02786b8818f075c2ae8251138e09a40a440a789920414210404f807a029c0ad857f062612c40638413009e1cbc1d1834f045a0e92189c03d000212c405380c70826056c2bf804f062507fe1a7831a82b707fc25880a7018e056c39c41ff8962029c063885f02b70004455815b091e0e941d1838303fe0abc116448f8002056c45583bb077a0e0c50983ab03fe0abc27241ff91560a8402f81ff042e1ddc006404f876e013a063c03d014e031c2bf848f074a0e8c1a7822d16c61cba247c0a7018e12c400083b706270eec1de872f0a7e1392116c383142600641c082d50635031e01e80a709620004063853306e61cbc1d2838302b6284c25388a30af9031e2588001076e031c2b8822c855f008c5aa40c789620ef41dd83b7014e0004063802509ca1cba150c2810b41031e25883b70002031c013872f02b70a8445540c789620ef41db80010046054c0638285055d054e0118009062602641d540c7807a029c23384b1000216642ba8023008a0ef43b28b830a8e20b4202809901ea03ac1d5819d140e0d2c0ad82fa814f12c401e80a708ce))))) (q (q (q (ReplayFast.packedGroup 6 0x11e29f804308be15541af81df10e22a5c18e8047053616ac16c82d5001a24c407a82410546235c1bf83a3140a0c6c1928300808f077c1fb83f9008d0c760ef853f046223c4023c67b001a011c1f442f180c2009a176c3af0d590a9e0068063115d09ce2b685b7035e126457f423183ca25fa0fac88302ef1ad424c86b0829b010c23089df032d03f60bb86c70b1503561c0838301aa0b640fa40e988aa1f9c15c89b681cb12fc20d40b985fe0bf419683648087070c0218b570386039402180b90bfa0f8a05cc043013e0f14072818d0cde20c40e1853f08b224fc35b85ad0172003c35a814d0d2a2ce435f40b9879a0fd425a80fd0a8e08c40748109073602e20e1c785032f25bc356418d91f624a459d858c81cb010c29f80db8fba1c0402d821f0aaa0bc402d821f09ca2c1a05cc197017102160bf82448087010c042853f01b6063458f856703861d8407283c50c1e1cfa0fac36b03a70eac50f83a481cb039438641c3808620420c6c0430e71036e0428043131216b4288853f127e159c5a780db078a1af458f80f90d760ebc42740db83be0e041c1867b05b20184498802702ea04b412081d30379010e04280430b560214021853f038606340fa83c507a2018c1c282cb01b5073e418863d0fae073c38740db8e5e036c337883104e61ba437387d90dd909ce07c8ae104e628343ec839684e7109c38141f5870603541b5806307560e940118a1e831b070c02180850a2214fc0ef88710fba07d41f4827705460dfc35e853f07d20f341e2801310e209cc14d854d031a0cc417d833513750a8e49080f104110a6e17e82a313f109ce13b87d302221ad457286b283eb21c40ef8381054e003407880f505b224c428c824103a7064c0e941c3810a010c570853f0f0a1fe438680e503861c5c39286d10d4e1c7c18e874083870f143fc81c2839f1c4434e84951055070e38680f90d52036c0c1855f0ce218f403c84950c59060e387862b0d3d039635e80e50d52083434840e58d5209b41c0838305960124072837503e5039607c85f30be2047c33787d710ee1c3a071c51f0a3a070c19d83050c2a17a4071818301ca07d2021c0430d59029e08384228087010c1fc83f70a8a021429f800d012e029c1e683d1004e073c02380a907ee0fe40068097014e0f341e880270a8a015401b88bf08b224fc03982731372223c5038300808f025c3fc805f04ee00dc12180ab008d073e29f808500860fdc1fc800d012e029c1e683d1004e116c460854f041608741108273137225e40e742738eca15d40b584f4839f15f4125896306421acc35a867904da073a06dc7e50d8e1f942c18ba6814f0e041c1853106960eaa021c04310e2029c054c223117d029e29f8085008621c42a381e503ce036c1e283cd01520ef402683bb06ca003422c82b9014d02a62a381e703ca0034438840704e6124c14d87170e4a1b44353873d0152189a14dc0f905361adc53086710c7a18b214dc6c90d961dcc3494273853615f4186825c81b700341c0829f054a25141d183bb0c2625b42a688be8087010c29f40b1877a1d9402688c88087116c2a381e703ca21c4460854f001a088402180d507a2036c0318385053e106c02685730ae202c206ac38107060a941b583aa810b14fc06a80850dd21b9c37685670de61374289869705da18ac36040858a7e0da42b283af04e61004201800d0672025c3d989310d7a14cc04288d70ed114ce04b87b3078a0f44327802704961d32139c0d506d2159429f853304e6201e4f6800c84e714fc06a83690aca09cc16a880709260e043fc88148a67079c29948178332043a40ac6bd078a183a408c5ad0ee914ce19c80970f6620441e88533004d204604b87b30ed21d7446b85a91362009a327c5650ab2214432748078aca0c6413984930b5227141d483c507d2023c0bc849103761fd412081df0c1e258a3fac19b04c914ce0bc88e709ea066c299460f8aca273432e879f0c9d0da606a853f100e1fd430783690ff3077c4a5821f12820f3449847f58fea0bb637e854511ca025c3fc87b3048e0bb4042480d880200323fac7f50df9201e3c283690a27144c37ec6fd0319144e29f85130fea15142008403001a025c3fc84f5010a090c0bc83d105191fe62ba825d062226e23fac5390a8d144e0ef8871043a23c4201800d0a26025c02f82790f6608163e682048a7307940f3800d063214e425d8571093d14e6046853910b9035606a87398b5a24fa06ac0d507ea12d412e87390af90b0e16183868fe70c5c1d4478187460eac04783c28ec31cac5a387808d4b1c7436786a509b20f7234dc7030d361c2c38281c50ab613643b0473f8e7e1c5a386caf90e191f9607c858c8d1b161c2ac868c8f031c54385872b0d4a18ac367475b84962142346c75b0d9d159e2b386e88c1f2da4395453389aa14cc3c0427386321a34307827311d22812214c3d508511f5600c801709a11dce0e288ba8e7f1cac392871f0da21a9c5ae831d0c4f2ce4313882a81ab0fd425b831104e608c434688e9057a035239cc76502e60e1c3b982c3873e09120adc115016e1e2401340a98e72056c1618725015203e2161c15b0e720c74054c4b507ea056c22c80fd08360ae416180a904ba1cfa0c5c2b302fd029e529841b0846065c0c580a707ee13d400647d383be08023adc72b15da) (q (ReplayFast.packedGroup 6 0x1404f82b905c6008404a80d107a208bc1af844905860f1421b843b09a2135c09a83a90606215c0a586bd0d1a19b43d586310d7607d434742e388920b0c27282e3001a009c19b832c85c71124161800909650b0e1a88355086d0ae60028af3000a141c5c582b9013e144404a80d1001a0b0c22782e285870b0c3dc42e3857200145c582e300191446002809f17160ca42594507800a13de227853289670f6c559846086d3033c06887768317062c124416f8a0e05e4248832d02dd0cde0d881b508710ae604f8005004a2e041a88355086e11442a3887113b5043e0b984b30915027e002810f06be027c1ff83fb06ba025c3b4814d0756071c01283090571053604b814d0ed1027e002810f08920da4405809f00460cda04fc005021e11241b481e506be027c3ae84e48963235c1d243e3803223521b4c005021e11241b484fb083e10dc1d582df16790da6087835f013e001422484e5019a09e404a875d0756079c00682a509621ea41b4867e82971124400841b029614942a843c3838e0ae61e1817f015e13d2087c10f057200141ff83fd001a025c1d5834b069e0094011809f051a113c1c6c43d03f6155215cc9ed05710a761a7834b05390ae604f810f1716151c294800c821f001408783fb07c6147404b814d871a218a087c2b9000a13dc2218451029a14440f2800b000a1d745bd810f0036071c4114511800a13dc2218451029a0ae40f280050eba009c5bd88170c1513de15c8532829b0534194c44f0009053615c809f000a13941948567012a05341d582a5136d0ca604a832889cb11843e6878f08710ca61d283ab11ae0ca418c83c3001a02b40f381a58546069215cc00509ca027c0028af3057113760dd851688d7157c235871910ed0ae65c582b90a8e21c411d83a507560ef426e800d054a14440dd81b7087d137626e800c857300342a384f704760ef41d584dd054a159a04fc2b906be0464002844906ba027c0118025066f13ec3ff409f86be0014224809f03ca202c01380950566090c13281ad815e0e9204fc35f02320014224809f001a13dc26882a5022e0eac27e808f08720f0c0d68337065e14da27bc3a3074a025423082a50019027e08c809f118a003404787a489a30d7c0e38005089210ec21b84fd127605fc04a88d70489115616d8a72882b0b7c3a343e386ba0012171c2d70acd0ae600282b907c613dc17181190b5228141ae84d1119e27b40e3800d15660aac19483c3131a10540bf42e3800a0f8c27b845505c60e0222ac3bb08aa0fec431835c88ab0eec161886308a913de3b4835d08ab151c0f2845487c700141f1854507fa0ffc006809702321da4159876487c7134401280230572001422782db0ffe0d242ba83e3023213dc005880314e513de50282d287c715d400284d1004a008c22783af083e0ef41f180d909ee0eac0f888b90cfd15d62688005089e107c1d145338b5a153a268c00509a204641ae84d10572001429985a9089e15d404fc09f0c16009a299c4d1000a14cc22785758ace0b5c5d04567887610dc0dc85168a670464002809f138a00341588507004d134600284d109cb0ff41ff83fb09ca147600283ff07fa2dc2289ca0714e51346268800510e2151c4db844f05ae12c2288c5170c8d03b621c812f01da2e6a268c00509a20ff41ff83fb16e213961dd886300191346002845109a2151c16189b705ae139421d8129022d0b0e1dd825d0eca0ef425d81730585134600284510a8e0e8c1d284d1136d13de10e88a689cb1d94152839f086e1c2428b44dd89762172268c2a5012a118621d893b086d1156559838085730ae42d687970009107e1a7834b086d0f8e1dd825d10e2171a1d7c43906a610ea15cc00508860fcc1d78765037e0ae45d043af874a023c026841b15b22d821cbc3ab012e08ec4d1854686eb0d2c17c436980220884583436383ca1464120824903261a0219dc2a309ea293219cc00d065b079c3f143258412247412443218446154a18ec18f0fea091a176c1bf0ebe106a16cc5590bb906fe20f8199083506be07c87f6813f010c04a811911c60032021c02100461df2002c53f000a0f3c04f883307060b2c16c82d513ee168c2d38a0902b2009c13e81151156046426b893b001a079456c8a69140a2c7c570824b0086018c3c28163035e1c4434e87150e1e20ac0df8638835f1f5c31487ab040a15bc0df81ae840b1a943914163963e1a6c383404380861f744f380130a9a0c020acc0230eda09fc3c4857e829b008c3ae40f78d661af435d8a2b0d61011e19b84d08087016c10f8205128100e60e5812702c50016002809f078a010c01c883f008e28c406dc46113bd011e39786bb02b223fc33687ab05da1eb201cc53f01b6001602380430a7e117c2aa835f029a088c002898900721d8435e80f7078a03f433687ab03ea2ca437341f5875e07d207bc45f0aaa0d7c5028383070201c416c82d506020d8c18d878080730d7c22f80e9079a0f4401c8ad9001a0fdc15c89448073079c04b8055004e00dc01c84bf0546235c07b89b9111e2252151c61b048d03a61c1838100aa0b544d18806800b14fc021845f0aaa011c0a6822306be03a41188005078a0f341e8831d001a1af435d82ed05450c76200831907d213dc3ac42a38ab20ce4013826702f2162c3ad84f4800b28141c180050e61) (ReplayFast.packedGroup 6 0x14410087dd010626040998555039e0f542ca8591014a01f40f182b7008a00344c1847d15e20eb435b86bb055a06ea0f1c379156a078c015820280fb081415b82f7001a00ec03e420586e60de432c803b1019080645f8459058a2a5c4f982d08107014403285a70b46020c10f8201055a0adc10284c706ee0eb435b86bb0b7a2b8440786b0840b09ec43881df080a03d40788324810701942d385a3099601443ee8555008a0dcc0e783d307aa16541cd802703a2080404186ba840301443d08ab4810715543ee84cb008a0dcc1d681430cc620c40418a8306f22b8401d810b04c21acc00682c90402151415582cb1336109a0e8c1df017d073e0278aa110e2279c07887b483771aac2d28b2f0d61056e11e80650b46014409982610b4e0de455a825313060eac240847d090e16840ce828103a104ce13d815a81d31514155405180ca169c2d181bb00a2038c0e783cf01aa1e140748132839f01942d181bb00a2038c2d382050dfe04cc3c2848282b308c414d824c80a306ec03285a70b4601441e7838102b20b2c14780d50c7e03a416a878509da009c58f800d0d6209f40ba81e51156090426b824b07c60c6c1d183ad0ade198c0e78664851f0454118824d8612009a028c1bb00ca169c028820588b20b1452a82d107a6268c04b83ab140e0dd2028c1bb00ca169c2d1805101c708c41024051963e01443c286b315c21aa435b86b509b20f7434840518b5608ac028868507261bda028cb1f156a0ab419486a900a21a0c1c986f480a30c8450787c70c72187c3a9862f0f26156c26c8469108a09341f7851f12ae1044357828f059a0b3c02880e286531a241c986fa864719dc1c9869886431a1c1c986f886130f4c2848317067a0eac2008b3c840b0a6c08a8205004e10041e985090679029606c80a514fd0a6e0118786840b0454214800d004e025c14d41bb80ca169c2d18205009e06ec37585548377081402780650b4e168c0dd838306d603541d283ad05c61b8c35d42e387ea29520ddc0650b4612140dd8205009e01942d38737058a0b4452a83b506f2008c15783f513462c3430b85a0837701942d381ba85bf08f400d857f0cd628642178ab4847b1a8c541897a840b01942d385a3040a1e145cc422d80760de2102c0650b4e0f3c2d18591040a075c1fa86590e6d075e24281bb845a075c50a84a10d061bd40dd86c4840b0f4c1e780650b4e08f4102845b05a31cdc1628a55076a270415cc36505f108f603285a30b4e0f3c58f86bb045b08b4119c6d5072619f2116c3a7138d081600984590e6e148c1da836483af1a2436586fb0dba06ee0eb896682672c7c57082050e2901963ba8064816f0e9c075406580ca04cc4fe81bb0b3a02dc53d41bb93fa0a0c0dd8b930b3106ee1418b728267019409986fd02b6019409981bb0b32142458b41bb87a62c5a099c7c30efe2e62075c9c70d550196099802507a618842ce8599069e0e8c1d58a8300ca0e5c11d8233047a151c075855704a60ae2075c22d099607440ce80eb0215019609983d300c904ce09987c30a2a29ec2cc4163850a165c06483ab0646074a099c7c30266166c13e82810efe058c2ab8b9882c70a04171413389ae06ec0da859d079e0b4409984a5132d04ce15c803b0aa601cc49a854f0aae04cc2a3893f163e132c35d804506e60eb41da839d06ca0bec165890f001607a4122824b02c615bc33188310fae1aca099c9c11346132c09942b98a9e25541bc82df05710b461688309127e153c2658045156904ce02282fb02660dca184c3b70af612944ce837a85a30b444c182e38eea0c8216fc54f08260de2168c93f10590ae6265804485370f4c3d842738a0a14ba0fac41f054a1182076c451152902f618c8a18810b001404f80bd07aa09fc3db88b70b462bcc04a827f07aa00841d284b1038e021205ec005089e027c05e83d3000a03b4139800903ce025c01382a304fa045445285a303e903b61ff81e5004e2c5c28780ec84e7027c05e83d3000a009c0e6c50f001a0b5c47540bd813e00140b781cd065202f20e6c005013e05bc00380970ed2009c1d5850d062e0c243a883c282df09f452540bd817a009c00283ff013e14343ff40bd813e001455280bc82670cbc1b240bd801a02f42728a4b004d02f628682df086d027e002809f017a0ff41ff83fb02660254068814a826709cc0b7835f000a112405e83fb07fe0ff42a2809f039a0f341ae802704ee04ca0e6c3db11ee00341a8834706aa025c32f843d0316071c09581cd0ce6055429b427382de0d7c00280bd07f60ffc1fe854506ba025c0d88025054607d61f188d70d4101c61f982dd05360e142aa8071002505be002844f02dd06c6146818a82df001404f816f06a20b741ed416f800a02f41fd83ff07fa151404f816f004a0d54006809703160e34146416f82de1f3426e843c82df05bc013843d001a06c4196416f856a06d419c414b804200340f3818a81cf15644288586817b027c1e28005057211241af82c3017a0794405802707a2025406880cf118e092447180ed0262092c07384d706de2624346866d0f5627bc139856b0926110205ec005013e0ae422482c306be052c27880bd021e0b44047816f06d20b5c006416f89ca05bc013414b800a0ae41af809f05c6008404a8369001a052c15285d9038e235c0bf85e08297))) (q (ReplayFast.packedGroup 6 0x7a40288067076e0ed4541802f06f2056402782e3026e0d940368a03017904de0118317143101b602783650a460be4036801100e60b2c17289c100160c6418a81370c86081c26b86b9125a194c3b88acf023e1f5a0acc15900a107a602883b7005e07962858888817b013c1bc82f9060200ec03680bd07060b92081c373020605be01783cf0d15050e39a86b88207014453e850b0cb2100c10240c188ba040a02bc2811571014602b82c5055a07940b783ad00a22b8458f86bb0d620df45ba405183ca015c15b805105be00bc06081431112143401381d300322dfc51a414385be00bc0f280c100ae050c286802716fe2a9a0a1c02f00ae0b140f2805105be0304265804502860a142d0416f83ca015c16f816e83cb015c0288141898e255202bc37300a20b7c02b804f0282281c1cf82f903730d2c15281d282830b7c1d5814100a20b7c1d5802f00ae0dcc1db8a19122615fc2d8859e80af0b7c0dc83ab005e0dcc1db83b503ca015c30b888883cb002c18d81ff0696133a02bc2df03720eac503805106e60ee4006815307fa0b5c2a381e906f2237455a821700e6015a0dcc14106e60b7c02883b7005e244c553416f85820adc01783a306360d3c444405185be05bc162837900a206e404b803b0756281c1a582f905f61174009405185be05bc1628373005e0edc028888913f62a9a0dcc2c5134627b41694051858a1114028416f82de06e20edc62303b506e601786b882df07941db8b1f075a0b7c01781b9056e05bc13d86bb0592094417983098c7e1a2a179c02f064109ee13d8aa685930b7c0f283b70372132c022816f15c20dc415b82ad163e0ee41d686bb04a20c8c011863f0592004437281f10e360eaa164c6b7125a19343e387ab081221943824251804a0084184814d0cc60034128856e82df00bc0b78889085e143408b41b983720b242d58ab485930b7c01787490d1506e60f282df06f20bcc0dc802f05be07941db832311120d4c1a482c8864700bc0f283b705be0c8628a888883730b7c0f2803b076e00bc13e83211112077c0dc8948864307941d683b7004a2a0c0b5827d00422c7c35d83090cc615bc2b4824b0ab607ec1208245072200341cf86f905aa03a2184c5bf11990bce1db802f1112143417985b10f6d0bce0b7802683cb0b7c1d1802f06e610bc44483a306e610bc5b081e50c922a8415687c104ba1cd42be854b092619343e38b3083a309ec0e841cd839a11c209dc39d150604ec04142df879e00bc44f42d186ba2022167c35d059b0b5c15542c985f20bec008846681d71eac075429d914215f214dc9c507460e941888089118a2b9a14cc09307550a3e1fa81be84d3142418b878d0611097e1db84bd16f1062624681890a6d094612581fa849b025c0a6861707560d0c29b8189032613d2109c7ab042605dc075410587f2041420e41fb83ca009c0ba8b17048107de290857a83c7024c0e941d780320e0a0e6c53d08dd019e2818599005e019a0e0c3f3083e223c20d87d505d9050e01181a281af105c02240c18a1e222205bc7ab02861aea052c3fd082a009a041c27d06ae0032033c3b70b61017e1f982bf15b22e32028c3f315b2106c0df854704be07044da4037883e0ffc179403382522b02017c051005e0f3c3a4402f80a2113c2a785a3157a19443e18067006e0fec2818767086e10e416b82db03ee03bc006802f00660de41bb82eb0cb222dc3e680c300ea075a01bc06700a21944227803700be14340418a8503f6168202fc03700a22af4227854f0b461f0c58f80670ca202dc15b84c703a600641bb83ad00be024c01380a50a1e2a4452587cd01ae10f202fc44f0ca22af458f80b7098e0ddc1d682b703a60064447821714320ffc3bc805f01de030421d80d785d601d435d83a716e900de0288abd089e153c2d187c3163e019c32883d307aa164405b82b7006e00341ff877901de10e201bc44f0ca22af458f80b7098e0ddc1ce83ad055a0294105803713061f7410f83e50d6e16f435d8b750cce170c35582510646071414c880f01ae1a0a01bc377075a113c328820b039a151401b80490d762dd433185f10d5228840f782690d550736013854708c210e401982eb02522e1a05bc37306f20ed41b28301152e01cc05b86ba80cf014422787c30ca22bcc0f181cd02de0934011850d05b62a143ff8aa111d604d42a28b71001a1e140a8809700ce0bf41b88036849b053410bcb6506e60ed4006836504070b5c17c41cd83c60144579844f0a9e0f4c1ea8595004e07340f38097017e080656583728033052418d81d30032284a0f1c0510ece08c408a81e70612003453e877c8377153402284a5099506d6094843c8347168406481d30756056e15288ea826700842d080c903a60eac00583fd054a191a041c50d0bd901f62d3893680cb0ff42a3406189f21e0a02fc1e10ef1015e54880570b420a0c50c8027042e0a740064057952214342198057004d014603285a30b4e014403e83cf12960e0c02f80610c7e19ec51f8027127a260445581b5163e0b7c4be8ab503461aec1d682ad04961ac42b788290cc501f602880650b4e168c1008083026601f42a68a9702b60ab40e7874f075a1adc0dd86ba839f0f8405c415b80a201f454b80650a9a087c2d382010fba020c4c0810b156a056c17e8009121d01f603285a30b4e) (q (ReplayFast.packedGroup 6 0x1461c0838305ce125a024c68b007627c44658049041601442a586b880a3288432587530bc5011616f83a5000e04540108b448073008401288b707f6139201bc8c50fbd001e01c82b7058a001c0208463005e00dc2638051085e140427f83a3075605241f883ad004e019c0228b7f001a015c0298b830246082202bc01100e9014601c802f000e014402982a10b422dfc03d40518072015c1dc83ad006e131c15b82c5000e00bc02084630b422dfc06c805100da2d62028c2af0032014202bc039081a00de01c8007008200dc217850109fe045a01bc039058200bc0208007007a2a8401b83b915060dc4031805715420104231808304fa009c31f81f100d2079c18e824c81072a8408c88ab00d100de0038aa100720b14156802f0082118c01e83a30ed2223c01b86bb0d721cd42a5864d0f8e2b32022c1e3004d00e60228039000e010401780530106168427f802712061a2a041c04500a600e40178007050601ee184802680a700bc0038052808b0dcc54183b9005e010401e8045097e04140df806b845a0642022c373075a01ac01c8007005e010401e8463008a252c03d8027050616842ce84f90a5603bc033407b86c20c04036c01100cd01161b983ad00d600e4003802f008200f4231804509fe019c00883010a56058c2ce404586e60eb40358039000e00bc020803d08c60114033824f00da032403bc1b9075501b601788ab113d01160208027008a08b450c406b800e00bc020803d00d6025413f8063075616740dc852b05f101ae003802f00722bdc013406384fe1682022c36106e900e60178041000e0094010850106e60ee401c82a1008a002429881d3161a015e028805381aa1a2a028c0d900d5011601c8373076a0ee40108025000e00bc020803d14320c6c15482ed005e010401e850106e60084003803914320ee404c81b905420eb42318067049e018c3cd868a80730104003850104fa1682003c02f079e1a2c02283b90b7601042318039000e0f4c1ea80270012020c541805106e20eb41628501005e00f402b84050ede014a02bc05700cf01b435c4057839204a402b843d03320b9c29b4057825200440af403d889600f2029c2c1003a072403a807705ee0bd4105853709261ae435d80530a9501161e983d50072009c02880450dbd014e075864c80a300e41e7802f04090116004804108c6025c4dc81e704fa090c1f1831a807329f401c82b7005e01041e78501001a01141dc8a8306e207240b480530b7601443454053850204b40de4045805e0f3c345803915960adc0068857008a2bc2028c8ed009f01dc03a801104490116020850107aa0f4c1e78463005e09f40fd808f02ea1fd413285bb06c601140e4812d024214dc11282f50b8100e653e80410072115c4d18a54807301041b9839b00a200bc01e83cf15060ee423183d30b76019c35c805103920eb4280806d00a60a0401c8127009e23bc0d08169031e015c0af800d0a6e151417782aa80a7014c345406d928e02dc32640398436004401c406b8dca089403b405380a6004417e890f1382224a028c35d00a1019e0208373150607241cd839d0a020f3c017827d03a205ac05f813b11da09140de8545059e0aac0aa8111007a0b2c29b82ef156a01ec10586b10d7210ac3b84053842619344a34051859a1ff4097800c809f072c1d0404180a60104028802f0202013c31f838300ba05ba027c10100a60104028802f0206013c44489830a12120414c8026809f040c017806d00a6019c162810100a2010407186b9009e01ac26b8509004e024c1d283ad039e02f4008868a817b24b432686530f56047c05e86b282070144285806b820200bc029888880cf014403388b707f6140c3a78a4500d504060298041076e1d2c1d240ef8022148a035c7cd09ca0ba421f4053879e00bc345802f00da0b14035805107a601041ea80270a16045416082ad09462a1c00e839d073619645a083e50a8a124c4f886b90092014c51085b10e6a166c2a582670c9a192c3e38753081207bc362406b805e0f3c02083b7132901060288103008209a409b4041805e01b4162810302ba0b0415b805100d605f433a800d009e100c4c081e5002e1ae40b080410d160e04444854706ee0b2c17584d701de0eb4080815912590586028806d056e05f4006898100d619d4081815d005e280c0ca41018202089c0b041e590b61a8a0cac04f058a0b0415684a3039e007400886b9125a19343e386b3032a135c0f440bd83ca02f20f4c6b1125a194c08f81e587ce2aea0cac95b092606520bec06b02060144017816f83ca009a035c103076e0e940b7809512f60edc03583a482df040c1db83a500da0b04028816f002e128c11e416f803a097c04c415d856e014403388b707f6140c3a78a4509ca0ba40be410382de00bc028806d055a0b1415b810307aa0f4c1e782c1094600740ae81cf001a0044201802713021ae452e892d092619343e386b3032b283c358415d80da0b04251801d005e014415682c5056e040c1ea83d3079e011417b8467092606640ca86b9159e00343b880270242283c0ae862504161fea081c3d507a6140c0be8a7d001a0ba4168406d82060dcc0f4806d040e18fc24d8382840f00bc0368205845a1a2a036c06d1569056632686530f56047c359842707ce02f638386d711b61c2a036c10306e6) (ReplayFast.packedGroup 6 0x1c04f805307520e8c01a80310a8e02840768a3081430f941e2883f00d20014003809f028a1e54510842d0d5e1814337854306ce1ab2029c00700d2027c0328009000a02840ff831b069a0d2c1d28031071228c4228843d025620fc0348005000e027c0a286af14621af4228843d02220f1c09d805281430cac14e406580d2001406c806506ba01a40028443026217641d182c3008d019641f80d900ca228c2be80a10751019606c8069000a001c04f8a4702820194006414181b201a40028007013e291c3bc40d9907e001c0348005028203640a4857d013e22820a0c069028200120a4c83f00d20014003832b01b20506228812780d2001c04f8a3081b303640ad835b009103661a7851703fe00841ae81f480d301a40a0899680d31ad4034883f0d6d01a611580b9076e0dcc5658097012a2554129808f01b2052426d86b1024e01a43484145800e0512034c02b11721f740344149858e01342f541458d6a157c35e40198b3a1f4400c88de8277083c354413787ae28ea099c00b00121f6c16a821d07020e1406782a682630fcc16e8099127104be3aa835c825b25cc358404b80961aa204cc44f05ba1d241aa8098824f157c24a882b0c7218c43c581650c7616fc4e586410b8618dc3cf86b90d5617dc133826d0d52077c0e28241049627a430e86af0cf219844a04083810610da091c6af078e02e600386bc8053116441d82dd00520d2405c410987f20422079c33b054603cc4da412180be2512061c0230185046632e879f0b1e1af208bc5990b36226c5b3411584ee1e62085c2c511c10326123824101920a32081c221116904061dc800481df05ec32a40c1858a0302075c2d7056e0be204cc38501320e02071c2c308c1022604483a881ab06840af40c7825611341fd8214818b135c21d81110c19016e008894b00b620bc0628a008187009414640bd86e60ddc19a872c816f001c38b40a78aa61fa42aa406780ce0de204cc37f019e1182041ca65087501fe3ca881b00b22aaa03dc73b05c204ac22383f3075e0104370800d03c204c411c82f080eb0f1c00386d080db0f441c0406786660dda031c3fd053e201202ec90703f22cea025c927009607ca027c2b313fe090a015c4650aaa277c10e802b009d015e2fd879f0bfe17c447f894f14e9014e51086050cde17c430386a8809f013c16284650eea0dcc0ab8571014d013e4cb846513be155410e87750da6014c1c2838305960f1416085a312aa013c1e8825310ae015c35e818d0cde20c402e856103f21acc358886b0d6d017636e86d70fb21b6202bc53904ba1ef40ee405388ca155410e89df12aa0edc4be80cf14d5013e4aa83b70bb500ae4d0879500562552024c41f0635011e00383da8003001c000403d91fe1fc43d64039800e0f3416e8566806f00dc01c87cb0e4100e600383c50d6a1ae439a854b0c961e7c41386bc806f0f1400380370ac6177c391872b0e4e1c74367821116ed00de00385af007200dc3914039878a001c01c872b0e4e1c743678a49104d00e600385af006f0edc0fb89968033143c2cc4007800e00f401c8037000a006428180471272014c027804880a7001c16d8004809300dc0238007000a110c00c850307f610e401c804913b61d9a024c007006e001400c8503008e021401e88b700720a141fd84430872044413380530f0a29140e389690916124c35d8a210ba2083c0f680eb0bdd011e0038037010a00e401e8005003222dc281805300c2011c2e483fb089e10e41d281c70b5225a4245404787f6013c18b88cf0c0609ca00cc03d006e001c002806100a6021400c844307e607042a383a30756129c0038037000a014c00c844303820fcc01e83a30756071c02380890e26007200cc037000e0014499805d0b26014c01b85a700ae001c0428005007a281450480490046018c00c8a3503a5012601b85a7007a001c0298a09140a015c0118085000a018c0e9807f163e1aec02486aa80c7113c101405d806e015c01e85a10506008c00380050266068a02bc057006e001c0028039007a1f44013405780a600dc0038005007200f42d38027140a282422a4053807a00dc2d1859d00ae03240298007000a1d44281886f16fe144c1d54057800e00dc002803d0b461f4401c802680a7001c01b8005007a1d442d184310a9d014604a81d2809f2adc45b404182562b0201cc03d000e00dc00280851496143c0d987830ea2013c02083fb0072239c24884430b520cac26a8383074a005c5094041806e00f40278007000a00842878085149606dc020802503ad013e01e8007006e0014027844f0071013e0128007006e0014287803d149606dc01080850082098c3a88783163e0a040e9807f16a21aec024c0c70d5101161d581b9070100de35c8395006d010600483fd087e0a9450c403d806e0f3c1c54037800e1ab2017c4530369001e0228a830082001c27983b9118a256c23a803705be00bc024803d001a013c02e8382809f1684061828314361a2c01d804e807b001c0178041007a00dc02284f315060ee4462802706c20c5c0c44049808213cc1348b170b410116003874f006e0b7c02084f30536009a01bc2df005e010401e8007028a13cc2318021022a0a8402283b91506231406c803708ea0e3c0b681c9083215141fa839f0a6e00342d0826700a209840ce80490215)))) (q (q (ReplayFast.packedGroup 6 0xbe034801a80470ff416640218a4e1af2000c0430046002c04a80010aca0edc01485d9074a02bc186822f006e032412e84c50af9000602180230016000404a8021000e01b4022802f078a0344117818b0a8a00f433687ab00e626241d680510d7500f600386bd131203f430280eb007a04d422487a6805f008404a804300da0114000802300160e941d58077075a0aa443886bb000e2624028865d0f3e1af401780070d7a03f430280090892020a022c3e9008901b602180950042227c1f4807700d9010e0118043063210042ec8a8302e60e1c0cd85e080e702bc1b9405182ee15a2011c09500a20e941db86a3000e26dc159802302e601cc125827904ce0eb435e82890d7615642b6865d0f3e162c017c02f0fde1aba028c023136e034406780bf01121762011c9b70046014406880bf012a0802000c0ab0002025c0624089812a090c159831111c6022400e40978196025c066c757011a05cc54140cb857e0fdc00580ab0002025406580c90d45032e0df8109019903260058021150605fc2ec837b0bc20c3412e89fe815702540108ad901922a0c35185d901a2034c1bd80c5061a0c6400e817f01561782062cad9018a032a069c2bf018a2b2a064c09501920afc4db80c516fe0aca064cad9012a03241598545037e116c066c0d30842066c09240c981a21164064400180020de404a80d10d46033406b8b7f057e025c4db81051729000604a80d1074a1a8c1b880010193008c0df828f07ee014203fc07f05ba17e44d5838480ab114c16e8054812325d4083815680d70fe4035408782f605cc0488087061e0072039c021004601cc064414b801a00720a4c9d31705012e232804a825704ac18c89b681770fd405d4147950602fc1ac82b282830adc4e78378815f2d8442b83a8800311140004089815e02ac0448319172904de59e83a90f3a04aa05bc03b06ed01ce498824080d31164162855500e60de201ac0b70aca01a401a40b7816e001c014872a8263001c35340b7805216042998069889e03e4034844f01f202dc003871e816f113c07c84d9016d04be0ef88f110e226045b68b3d01160ea42e78027148a21d2095c12b05460e941d4834d004d04ae04a876a8253157c26d8146809f094c027401b858a116418082fd068a006a076c0ed024f04543364125831e091208cc3fb10e104563e387ab081215a415689e081c709c430c40a184b20ecc3dd40598b4e175c09b80a08033169c00c8347022d01561c2838100b2015407141118fc213ac3c84109888e000204cc3fb0131006e162833106ca1f14211801b0211029e10e80a68207069c2e640ef89c209bc2c4405b8436016a02bc1eb00ad03b62ac81ae81d7160434640d987ce0f7206acb8315ad018e0058062819702440a5408b83be0452006c08b00190246048800c807700ec006402d805a0032062c9b70fcd02c622d82e2814700c435440a187b21ebc013409f88b2251204cc9831302003204bc097013e021204bc007012e0f142d984b70926028404f80a30e521bbc4e685590cba1e7c05881df078a023c2c582670132077405787f28163001c39486cd0b15028e3df809f8b66023c25c809e814312d42d9808f09721c9c1ca86f1013f2a0c1d4831908fe26dc123833f04a9026604781df022a009c4638279015e092423f8088812f16cc0478097035a03ba04bc5b3011e1e944db84b9096a2db404b800d02aa02b40d2409796da0c5c1d580a3012e007415e800c8127001c56f407595622b12038c007108d01a6003872480cb019412d876302ae15da032c57b0782174a02ac05506b9014e22782dd018a1f3a025c02b0a650126541837306ee2b2c160872c807b0024521403988ca00a401ac0070a6500c613686bc805f01d436140098386114401480070a9e00bc00485ad09fa13ec01a4009805e11442a78029000e22d42d6852b0012054421a82fe801311440e1802f0a9e00a400385ad0a5603ac2968aab020610ec01885470012003455a82eb153d00c622881c3005e153c0148007116a16b429580eb1556087435d84d7028a0f1406880cb04020eb40188af3029500c602e81190f5900be0e188b5043a082c01484510a9e040c003802f007200d40188439086e0444092814f05ae0034003854f00521aec2d6803d05ce14dc24984d30fea06ac27a8049138e08ca024c05d0cc617c4025403d801a0a4c1bc403985b610f40a882ff06c216b201ac035004d00be0e184510a9e22d410e81030052001c0128129005e2a8c528854506ba1aec2d688f7039605341438039037a0bac06a403986e60de41d68253009e123a01ac35d07fe15140148007116a087435d8145012600241e280d1025e062c2638373075a00f435e403181321f3a004c0090046078a014c053007200c41dd83bd0eca20fc0348005000e027c22183f30992106c08280650026151c01a802900e100d60038035053e054c2b340358092003401a83aa80e323dc16182b50ace10e414f8b830269014e0348007013e049c05c80530fba2882029c039000e01a404f86db024e00c401c8007107e01a404f86b70776051413580710d5a1abc1b380530cda04b42fa4071800a1144099874905ba200c1e682b880cb0fcc0584031806200e60348007013e1e142bc883f00d20014227874900e200e2029c65b051500c60328069000a) (q (ReplayFast.packedGroup 6 0xfdc5918383078a00f41628373075a001405c80f90b0e19b43d5832680032e0c0008afa804f157c43b84e9004b038c1a087428033065c225894d003100260558008802f00cc00b401f8aca00142da401980aa01fa00bc04100e9004e02682190cf224bc02d80128003000404b40138002050a006c0010b5d002e00086b88013122c0438488800b001c35d85590d79000600080090f0a1802000c00700021aac00780050016012a002c005001a002c00086ab0d521af400787850276158402e8a2100a60fec00f400d8fba0022005c0010d5620fc35d855d000e1af400480db014e1aa4510813b0c02015c5084009800e28c4000c08500160024000800d008a005c0098a230171004e00980db0012180200bc009002620fc35d8123001a002c20381770002224402281450d52001c35e87ef145e19bc1d681da8027003401c800d0016101c0098029163d004e000800d006a011400481450026024c00380788027004c00580450d52036400c86bb010204c2009c0010d65002e05c86b10016004c33788310be20114354826d0012000435985410c02278c348401380020034521400b80020114004800d028a048c07e40098002003402280090016004c02c86bd15f20004359800b001a004c02c86bd0002005c5d18085001220fc35d8177008a2b840a286a909c6046c5d38115041a17bc33681f3129e08da00bc017002620fc35d8085001a00240bb8001008a016435e800b15c20514354826d0c56060c16c858908d60eb4337866d063e0dcc31187ab0c620ab42db825708da103c04e80e101fd005e009883f0d760214006800902ee000402280590d7a2b840a286c7024e1622009c00d002e001c006800902ee0214005800115c2051402286a90d7a03b4386400b801a00e40008009010a003401586bb02ee2b8402286a901b6016435a83130d7a00c416c846b075a0c0c4c34009810a002400583f7057e004c4f1809e8027002415f837911c2273a004cad900122c8c41b4009801226dc0068045172a00ec009800700921ce405484c10105002656c802d106d00060048001001a05dc00bc0290d750026004806d0109000601784490aaa01140428009005e1aa400b86bd107e1aec22480010bf2018c0918373075a28ba000c0450012088c0428001001a112400b8af3004a009c5558b3d03a626b447b4025804a00dc2a283fd167a06c2017c00d000e007e01484f6801311442a78019010a00340038001001216b402f83f3134a151c05289b6803300340144017889213e403085a70bae045c00c853500fa14ec1a8814f087900360428231001a2cf400b400d819a011c00b88f1047e274c4c684bb0926003403484d70d760eb40918a330171005e034804700e2005c23d8245033605541b982bb1115005e118804700d201c400f8756801b01a40238231002e00bc0068070805f0adc4704017802e08c40348047005e0074033804f00de01c64db8841174101be1188017005e0074033804f061e298a027c02d11e210041878914805f011c00b8173009e00bc159404f808e005c0378173046208d4027406f82e60904017c757136d005e034804708ee11ec23c83070a8e2e84122801709762314037807105aa00ba038c29f073a0e02037c37306ee0a7c1298385070201bc0448b2c802f005c4c680bc80d3011c1588069003f05e40b98001003e2a0c013834d0b9e2cfc11f88f080d3011c158804f0a8a1dec4db404f91e22cf41244047808e08ec11888f11679011e1188001000e099c02280c3051a1d1403883a507520c645d080b707f608c40348001000e0114027804680e3001c35e823100d21aec2ac8045075a2a0c23a8ba101e60fec12581550ada249432e839b0f3e162c09183830e62013e03b8223108d01160ef8085000e0114478812f01321f9c1db807301ed01160388a97043e00a40ef80850a8e012400b814101760fe41f9883708b22cf4027801b04ee011205dc0850092005c038821f017627941bc80bf0182117c0dd40bf80521aec0038071010a087c0248017017627940a281df0a8e0ddc1d680510cca18cc1bc82ad01ea03c457980dd02ee06041f286bd000208ac12480bf0412090448e83810496064c31f82cb0a32009c26b819f01ce0f2c1e487430bce059c236870f0fd61c12060c0290d76001c0388085043e012400b80bb13ca05141bb83ad00a219743cf8a970d7a099c49881fd12460e0c091858a817701c410f80850092005c0a08a9703be151c0008405167a113c159827703fa009c5ca85cf06e227ca038c02900e102c62f2861102ce05c40e640af895a02ea055c40313a9020e22e8082812f00ec114408782f205cc0438027061607540a5409587ce0444081409181be07640f6408d88ba0b8a045c3f9018101a603283b700d226dc09b4069876e01a42b9808c8113142c1ec4083820e25d203bc133136e11942a785ad014e02c41188077027a030c1448027158e072c0bc8b7d08ca0434183815f0a6e0bbc17a8b3306f101de027814706ed01ce0ef812f000223c40808a83158e26044628173167a12340458317004d01b657983f308860482034c3b70352023c095849e809b152444f404387e621c2017c0e9136d006e16282fd06020d144e08a54802700ac41f801b005e004a01ec45d0e6e042c0268090806f00942a389db075d) (ReplayFast.packedGroup 5 0x2c35e804d0052006c2a5864b0f3e02bc1628457106e295401588e113ca06141fb838300020f14011402b80d62384072402980361cdc08584bf01062a0200dc00900150016002801a804f00143d14025800a03ba011c00501f9007e002809a803b00143e44015800a137a007c0050169003600686ba80131ac400380090d661af400680050a96192c3cf8653023e19343d587c707ce1aec00780e3014200e2007c005095615ac0c3840a8013001c001c00d000a1aec35886bd00061aa4007851b0942007c2a583ad0c9a192c3d5879f0ad609b43f6802d12c216241e283fb09ae0e8c1d2802f06220c640478b3d0012133400e400f804604fc00186bd0146003400286b70d521ac435d854b0c9a192c04d87c70f561e7c3a982570fda16241a083c509ae003c4248091138e0eb435583a5011e005414a80ff0815008e006800500061aa435e86b10d761a442a586530c9618f43cf80230942007c44083df0fd9008e00680050d621a442a5864b0ea61e7c32687ab0f8e000c35486bd0d761adc05182570fda044c2c4834101360f1426b800f109215ac4e383ad12c20e940478015052a16e40128123004e067c018401587ca04b44628008801f001426b80370ea61e7c212849302ee126425483fb0b9618d4277819f04ea288401483b9005d000e00680050d7a1ac435d80030942007c2a583ad0c9a192c3d586310f3e15ac4b0802302321ad2001c00d000a1adc35e86b10d76152c32687c70f5618c412b800f027e031c35a812d02ee01444de8813052a02742e580ff0c22000c070802a801f1adc35e86b1006e0db40078a310076001400686bb0a9619343d5849d04ae21241d980150c1215ac12583ad03be1a443e3844b07d603ec01383fb09e228a43ff88c7005d009e00680050d76152c32687ab04ae127442483b30b9616e4325879f01c618c43e386b507da00d4013864504de02c201dc00d0d7604640bb4039800a025201bc7bf0015006600c853e800b003400240358792139c3e4403187d200be469811d0749008e4138129078a04e200dc1230fda1aa2006c00b0f7e001c35e800b001a006c2b086aa8037008c0268013001a17141f483c5076e0dcc15b83770cd2162c47f826701aa052400d898106fe2ae40004023809a0edc1bb800d074a2c34501825280371d9c5c183190045003600683b707321f041bb825d007e006a006c3b700ca0034257857d04ba0c44545402d8d6a25744e186a88037006c261857c80470adc011402b88e611b427383048023023400840298912043c2ea4011957a00a40088600803700342bd401188ba2af4008801a8053022c41b845d14aa))) (q (ReplayFast.packedGroup 3 0x1af400c86b7001a008439989610b0a250a002c0190d6e001c006891712ba20aa001c0070d7a152c325879f0002000c0048005000e1af4000804109ae010c39940098002006400380030d6e1af42a5864b0f3e009432b85c30c9a1eac00680090146236400f829109ae00cc00b895f01660052004c0070d7a0004020800909ae1cca004c0410e760efc03d4001800e002c35e80130002006435980a3004e1ada000c01b032e004c004801b00221cdc41b80ad139e279400040118032004c00880088037013435e801312960f1400c89710039005600a8743076216e200cc00b0026001c011801900362af4011c00b0f7e) (q (ReplayFast.packedGroup 1 0x152c325879f004a195c2e1864d0f56003400080a3003e0a4414b800f002900062a5864b0f3e195c2e180030d22002400086530c7a04640024009800e) (ReplayFast.packedGroup 0 0x16004c00c86b700061a440e280070d7a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314781 : (runProg 6 (evenMask 217) (s2314781,get4 s2314781 0) p2314781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h26 h32 h44 h45 h52 h58 h59 h64 h90 h96 h100 h105 h112 h122 h123 h125
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u109 := (R (R (R Z4054 u26 26) u45 45) u90 90)
  have u48 := (R (R (R Z4055 u26 26) u90 90) u112 112)
  have good : Claims4 f s2314781 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z1370 u123 123),(R u121 Z2531 121),Z3619⟩,⟨Z586,Z1578,Z2738,Z4022⟩,⟨Z872,(R (R u100 Z1851 100) u108 108),Z2841,Z4131⟩,⟨Z1057,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3211,Z1057⟩⟩,⟨⟨(R u71 Z311 71),Z1421,(R Z2592 u122 122),Z3776⟩,⟨(R u70 Z667 70),(R u65 Z1673 65),Z2764,Z4044⟩,⟨Z925,(R u6 Z1923 6),(R (R Z2884 u52 52) u64 64),Z4162⟩,⟨(R u7 Z1113 7),(R u109 Z2317 109),(R (R Z3263 u123 123) u125 125),(R u7 Z1113 7)⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),(R Z1476 u125 125),Z2674,Z3832⟩,⟨(R u71 Z714 71),(R u100 Z1730 100),Z2792,Z4066⟩,⟨Z952,(R u7 Z1978 7),(R u57 Z2927 57),Z952⟩,⟨Z1176,Z2374,Z3335,Z1176⟩⟩,⟨⟨Z519,(R (R Z1529 u90 90) u96 96),Z2691,Z3875⟩,⟨(R u1 Z798 1),Z1786,Z2815,Z4088⟩,⟨Z1001,(R u100 Z2043 100),(R u57 Z3118 57),Z1001⟩,⟨(R u121 Z1257 121),(R u48 (R u44 Z2448 44) 48),Z3510,(R u121 Z1257 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1374 u123 123),(R (R Z2562 u52 52) u58 58),Z3635⟩,⟨(R u109 Z610 109),(R Z1583 u96 96),(R Z2747 u125 125),Z4028⟩,⟨(R (R Z892 u66 66) u90 90),(R u109 Z1880 109),Z2846,Z4150⟩,⟨(R u70 Z1086 70),(R (R Z2222 u105 105) u123 123),(R (R Z3233 u59 59) u64 64),(R u70 Z1086 70)⟩⟩,⟨⟨(R u1 Z379 1),(R (R Z1427 u90 90) u96 96),(R (R Z2616 u52 52) u59 59),Z3786⟩,⟨(R u70 Z674 70),(R u65 Z1685 65),Z2770,(R (R Z4048 u26 26) u90 90)⟩,⟨Z931,(R u70 Z1940 70),Z2892,Z4166⟩,⟨(R u7 Z1129 7),(R (R u109 (R Z2327 u105 105) 109) u125 125),Z3301,(R u7 Z1129 7)⟩⟩,⟨⟨Z474,(R Z1480 u125 125),Z2678,Z3854⟩,⟨(R u71 Z726 71),(R Z1744 u66 66),Z2797,Z4072⟩,⟨(R Z976 u52 52),(R u71 Z1994 71),Z3052,(R Z976 u52 52)⟩,⟨Z1193,(R u48 Z2390 48),Z3352,Z1193⟩⟩,⟨⟨(R Z526 u67 67),(R u32 Z1535 32),Z2700,Z3880⟩,⟨(R u65 Z826 65),(R u100 Z1828 100),Z2821,Z4117⟩,⟨Z1031,(R u57 Z2072 57),(R (R Z3179 u58 58) u64 64),Z1031⟩,⟨(R Z1263 u90 90),(R u57 Z2493 57),Z3525,(R Z1263 u90 90)⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u32 Z1382 32),(R (R Z2567 u52 52) u58 58),Z3661⟩,⟨Z618,(R (R u32 Z1609 32) u64 64),(R Z2752 u125 125),(R (R Z4032 u26 26) u90 90)⟩,⟨Z898,(R u109 Z1886 109),Z2853,Z4154⟩,⟨(R u70 Z1095 70),(R u48 (R u44 Z2229 44) 48),Z3245,(R u70 Z1095 70)⟩⟩,⟨⟨(R u65 Z405 65),Z1455,Z2626,Z3803⟩,⟨Z682,Z1710,Z2782,(R (R Z4056 u26 26) u90 90)⟩,⟨Z939,(R u70 Z1947 70),Z2902,Z939⟩,⟨(R u71 Z1148 71),(R u48 Z2343 48),(R (R Z3316 u96 96) u112 112),(R u71 Z1148 71)⟩⟩,⟨⟨Z493,(R u32 Z1485 32),Z2682,Z3861⟩,⟨(R u71 Z732 71),(R (R Z1768 u3 3) u36 36),Z2803,Z4076⟩,⟨Z985,(R u71 Z2002 71),(R (R Z3100 u122 122) u123 123),Z985⟩,⟨(R (R Z1214 u72 72) u96 96),(R u109 Z2421 109),Z3378,(R (R Z1214 u72 72) u96 96)⟩⟩,⟨⟨Z561,(R u32 Z1544 32),Z2724,Z3884⟩,⟨(R u65 Z834 65),(R u100 Z1835 100),Z2833,Z4121⟩,⟨Z1037,Z2161,Z3198,Z1037⟩,⟨(R Z1346 u59 59),(R u57 Z2503 57),Z3575,(R Z1346 u59 59)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u32 Z1394 32),Z2583,Z3756⟩,⟨(R Z627 u69 69),(R (R u32 Z1613 32) u64 64),Z2758,Z4038⟩,⟨Z905,(R u109 Z1895 109),Z2857,Z4158⟩,⟨(R u70 Z1102 70),(R u48 (R u44 Z2242 44) 48),(R (R Z3258 u123 123) u125 125),(R u70 Z1102 70)⟩⟩,⟨⟨Z448,Z1465,(R Z2642 u123 123),Z3827⟩,⟨(R u7 Z697 7),(R u100 Z1722 100),Z2786,(R (R Z4060 u26 26) u90 90)⟩,⟨(R Z948 u67 67),Z1952,Z2909,(R Z948 u67 67)⟩,⟨(R u71 Z1155 71),(R u109 Z2362 109),Z3320,(R u71 Z1155 71)⟩⟩,⟨⟨Z507,(R u32 Z1497 32),(R u100 Z2687 100),Z3866⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u100 Z1777 100),Z2807,Z4084⟩,⟨Z994,Z2011,(R u57 Z3106 57),Z994⟩,⟨(R u57 Z1231 57),Z2427,Z3390,(R u57 Z1231 57)⟩⟩,⟨⟨(R Z577 u108 108),Z1572,Z2729,(R (R Z4016 u26 26) u90 90)⟩,⟨Z845,(R (R u100 Z1846 100) u108 108),Z2837,Z4127⟩,⟨Z1045,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3206 u122 122) u125 125),Z1045⟩,⟨Z1351,(R u121 Z2523 121),Z3613,Z1351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z1371 u123 123),(R u121 Z2532 121),Z3620⟩,⟨Z592,Z1579,Z2739,Z4025⟩,⟨Z875,Z1852,Z2843,Z4147⟩,⟨(R u6 Z1060 6),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3225,(R u6 Z1060 6)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1422 u90 90) u96 96),(R Z2593 u122 122),Z3778⟩,⟨(R u70 Z668 70),(R u65 Z1676 65),Z2765,Z4045⟩,⟨Z926,(R u6 Z1925 6),(R (R Z2885 u52 52) u64 64),Z4163⟩,⟨(R u7 Z1118 7),(R (R u109 (R Z2323 u105 105) 109) u125 125),Z3291,(R u7 Z1118 7)⟩⟩,⟨⟨(R (R Z471 u66 66) u90 90),(R Z1477 u125 125),Z2675,Z3835⟩,⟨(R u71 Z720 71),(R u100 Z1731 100),Z2793,Z4067⟩,⟨Z953,(R u71 Z1988 71),(R (R (R u57 Z2929 57) u58 58) u59 59),Z953⟩,⟨(R u32 Z1178 32),(R Z2381 u112 112),Z3339,(R u32 Z1178 32)⟩⟩,⟨⟨(R Z521 u67 67),(R (R Z1530 u90 90) u96 96),(R u100 Z2692 100),Z3876⟩,⟨(R u1 Z804 1),Z1789,Z2817,Z4089⟩,⟨Z1002,(R u100 Z2049 100),(R u57 Z3123 57),Z1002⟩,⟨(R u121 Z1258 121),(R (R u48 Z2459 48) u64 64),Z3512,(R u121 Z1258 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1375,(R (R Z2563 u52 52) u58 58),Z3644⟩,⟨Z612,(R Z1584 u96 96),(R Z2748 u125 125),Z4029⟩,⟨(R (R Z895 u66 66) u90 90),Z1881,Z2847,Z4151⟩,⟨(R u70 Z1089 70),(R u48 (R u44 Z2224 44) 48),(R (R Z3234 u59 59) u64 64),(R u70 Z1089 70)⟩⟩,⟨⟨(R u65 Z396 65),Z1428,(R (R Z2618 u52 52) u59 59),Z3787⟩,⟨(R u70 Z676 70),(R Z1687 u105 105),Z2771,(R (R Z4049 u26 26) u90 90)⟩,⟨Z933,(R u70 Z1941 70),Z2893,Z4167⟩,⟨(R u7 Z1130 7),(R (R u109 (R Z2328 u105 105) 109) u125 125),(R (R Z3313 u96 96) u112 112),(R u7 Z1130 7)⟩⟩,⟨⟨Z484,Z1481,(R u100 Z2679 100),Z3858⟩,⟨(R u71 Z727 71),Z1746,Z2800,Z4073⟩,⟨Z979,(R u71 Z1997 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z979⟩,⟨Z1196,(R u48 Z2392 48),Z3372,Z1196⟩⟩,⟨⟨Z527,(R u32 Z1538 32),Z2721,Z3881⟩,⟨(R u65 Z828 65),(R u100 Z1829 100),Z2823,Z4118⟩,⟨Z1032,(R u57 Z2074 57),(R (R Z3180 u58 58) u64 64),Z1032⟩,⟨Z1322,(R u57 Z2496 57),Z3555,Z1322⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1384,Z2568,Z3663⟩,⟨(R u109 Z619 109),(R (R u32 Z1610 32) u64 64),Z2753,Z4033⟩,⟨Z900,(R u109 Z1889 109),Z2854,Z4155⟩,⟨(R u70 Z1097 70),(R u48 (R u44 Z2230 44) 48),Z3246,(R u70 Z1097 70)⟩⟩,⟨⟨(R u65 Z408 65),Z1457,Z2627,Z3806⟩,⟨Z686,(R (R Z1715 u2 2) u36 36),Z2783,(R (R Z4057 u26 26) u90 90)⟩,⟨Z942,(R u70 Z1949 70),Z2903,Z942⟩,⟨(R u71 Z1150 71),(R u48 Z2345 48),Z3317,(R u71 Z1150 71)⟩⟩,⟨⟨Z503,Z1490,(R u100 Z2683 100),Z3862⟩,⟨(R u48 (R u32 Z749 32) 48),(R u100 Z1773 100),Z2804,Z4079⟩,⟨Z986,(R u71 Z2003 71),(R (R (R Z3101 u108 108) u122 122) u123 123),Z986⟩,⟨(R (R Z1215 u72 72) u96 96),(R u109 Z2422 109),Z3382,(R (R Z1215 u72 72) u96 96)⟩⟩,⟨⟨Z567,Z1547,Z2725,Z3885⟩,⟨(R u65 Z835 65),(R u100 Z1837 100),Z2834,Z4122⟩,⟨Z1039,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3199,Z1039⟩,⟨(R Z1347 u59 59),(R u121 Z2516 121),Z3577,(R Z1347 u59 59)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1409,(R Z2588 u122 122),Z3762⟩,⟨(R u6 Z648 6),(R u1 Z1644 1),Z2759,Z4041⟩,⟨Z907,(R Z1901 u69 69),Z2859,Z4159⟩,⟨(R u70 Z1103 70),(R u109 Z2304 109),(R (R Z3259 u123 123) u125 125),(R u70 Z1103 70)⟩⟩,⟨⟨Z451,Z1466,(R Z2644 u123 123),Z3828⟩,⟨(R u7 Z703 7),Z1724,Z2787,(R (R Z4061 u26 26) u90 90)⟩,⟨(R Z949 u67 67),(R u7 Z1962 7),Z2910,(R Z949 u67 67)⟩,⟨(R u71 Z1156 71),(R u109 Z2363 109),Z3328,(R u71 Z1156 71)⟩⟩,⟨⟨Z510,Z1516,Z2688,Z3868⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R u100 Z1778 100),Z2808,Z4085⟩,⟨Z996,(R u48 Z2019 48),(R u57 Z3110 57),Z996⟩,⟨(R u57 Z1235 57),(R Z2433 u112 112),Z3441,(R u57 Z1235 57)⟩⟩,⟨⟨(R Z578 u108 108),Z1573,Z2730,Z4017⟩,⟨Z849,(R (R u100 Z1847 100) u108 108),Z2838,Z4128⟩,⟨Z1048,(R (R Z2168 u105 105) u122 122),(R (R Z3207 u122 122) u125 125),Z1048⟩,⟨Z1353,(R u121 Z2525 121),Z3614,Z1353⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1372 u123 123),Z2537,Z3632⟩,⟨(R (R Z602 u5 5) u45 45),(R Z1581 u96 96),Z2742,Z4026⟩,⟨Z878,(R (R Z1874 u5 5) u45 45),Z2844,Z4148⟩,⟨(R u6 Z1067 6),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3231,(R u6 Z1067 6)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1423 u90 90) u96 96),Z2594,Z3780⟩,⟨(R u70 Z670 70),(R u65 Z1679 65),Z2766,Z4046⟩,⟨Z928,(R u70 Z1935 70),Z2887,Z4164⟩,⟨(R u7 Z1122 7),(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3292,(R u7 Z1122 7)⟩⟩,⟨⟨(R (R Z472 u66 66) u90 90),(R Z1478 u125 125),(R u100 Z2676 100),Z3837⟩,⟨(R u71 Z721 71),(R u100 Z1733 100),Z2794,Z4070⟩,⟨Z962,(R u71 Z1991 71),(R u121 Z2943 121),Z962⟩,⟨(R u32 Z1181 32),Z2382,Z3341,(R u32 Z1181 32)⟩⟩,⟨⟨(R Z522 u67 67),(R (R Z1533 u90 90) u96 96),(R u100 Z2693 100),Z3877⟩,⟨(R u1 Z809 1),(R Z1798 u67 67),Z2819,Z4113⟩,⟨Z1004,(R (R Z2061 u72 72) u112 112),Z3158,Z1004⟩,⟨(R u121 Z1260 121),Z2488,Z3517,(R u121 Z1260 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u32 Z1380 32),(R (R Z2565 u52 52) u58 58),Z3645⟩,⟨(R u109 Z613 109),(R Z1585 u96 96),(R Z2750 u125 125),Z4030⟩,⟨(R (R Z896 u66 66) u90 90),(R u109 Z1883 109),Z2849,Z4152⟩,⟨(R u70 Z1091 70),(R u44 Z2226 44),(R (R Z3236 u59 59) u64 64),(R u70 Z1091 70)⟩⟩,⟨⟨(R u65 Z399 65),Z1450,(R (R Z2619 u52 52) u59 59),Z3789⟩,⟨(R u70 Z677 70),Z1693,Z2780,(R (R Z4052 u26 26) u90 90)⟩,⟨Z935,(R u70 Z1944 70),Z2894,Z935⟩,⟨(R u71 Z1142 71),Z2329,(R (R Z3314 u96 96) u112 112),(R u71 Z1142 71)⟩⟩,⟨⟨Z487,(R u32 Z1483 32),Z2680,Z3859⟩,⟨(R u71 Z729 71),Z1760,Z2801,Z4074⟩,⟨Z981,(R u71 Z1999 71),Z3096,Z981⟩,⟨(R (R Z1210 u72 72) u96 96),(R u109 Z2419 109),Z3373,(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨Z555,(R u32 Z1541 32),Z2722,Z3882⟩,⟨(R u65 Z830 65),(R u100 Z1831 100),Z2824,Z4119⟩,⟨Z1034,Z2117,(R (R Z3181 u58 58) u64 64),Z1034⟩,⟨(R Z1344 u59 59),(R u57 Z2497 57),Z3572,(R Z1344 u59 59)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u32 Z1392 32),Z2570,Z3670⟩,⟨(R u109 Z622 109),(R (R u32 Z1611 32) u64 64),Z2754,Z4034⟩,⟨Z902,Z1890,Z2855,Z4156⟩,⟨(R u70 Z1099 70),(R u48 (R u44 Z2235 44) 48),Z3247,(R u70 Z1099 70)⟩⟩,⟨⟨(R u65 Z411 65),Z1460,Z2639,Z3818⟩,⟨(R u7 Z694 7),(R u100 Z1720 100),Z2784,(R (R Z4058 u26 26) u90 90)⟩,⟨(R Z945 u67 67),(R u70 Z1950 70),Z2906,(R Z945 u67 67)⟩,⟨(R u71 Z1152 71),(R u109 Z2360 109),Z3318,(R u71 Z1152 71)⟩⟩,⟨⟨Z504,Z1491,Z2684,Z3863⟩,⟨(R u48 (R u32 Z755 32) 48),(R u100 Z1774 100),Z2805,Z4080⟩,⟨Z991,(R u71 Z2004 71),(R (R (R Z3102 u108 108) u122 122) u123 123),Z991⟩,⟨Z1216,(R u109 Z2424 109),Z3384,Z1216⟩⟩,⟨⟨(R Z575 u108 108),Z1552,Z2726,Z3886⟩,⟨(R u65 Z837 65),(R u100 Z1838 100),Z2835,Z4125⟩,⟨Z1041,(R (R Z2165 u105 105) u108 108),Z3200,Z1041⟩,⟨(R Z1348 u59 59),(R u121 Z2519 121),Z3591,(R Z1348 u59 59)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1410,(R Z2589 u122 122),Z3763⟩,⟨(R u6 Z653 6),(R u1 Z1647 1),Z2760,Z4042⟩,⟨Z913,(R u6 Z1912 6),(R (R Z2880 u52 52) u64 64),Z4160⟩,⟨Z1105,(R u109 Z2306 109),(R (R Z3260 u123 123) u125 125),Z1105⟩⟩,⟨⟨Z454,Z1468,(R Z2645 u123 123),Z3829⟩,⟨(R u7 Z706 7),Z1725,Z2788,(R (R Z4062 u26 26) u90 90)⟩,⟨(R Z950 u67 67),(R u7 Z1976 7),(R u57 Z2923 57),(R Z950 u67 67)⟩,⟨Z1158,(R u109 Z2365 109),Z3331,Z1158⟩⟩,⟨⟨Z513,Z1517,(R u100 Z2689 100),Z3873⟩,⟨Z792,(R u100 Z1780 100),Z2811,Z4086⟩,⟨Z998,(R u48 Z2025 48),(R u57 Z3112 57),Z998⟩,⟨(R Z1237 u26 26),(R u48 (R u44 Z2436 44) 48),Z3465,(R Z1237 u26 26)⟩⟩,⟨⟨(R Z579 u108 108),Z1575,Z2732,Z4018⟩,⟨Z858,(R (R u100 Z1849 100) u108 108),Z2839,Z4129⟩,⟨(R Z1051 u69 69),(R u44 Z2175 44),(R (R Z3209 u122 122) u125 125),(R Z1051 u69 69)⟩,⟨Z1354,(R u121 Z2528 121),Z3615,Z1354⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1373 u123 123),Z2541,Z3633⟩,⟨Z609,(R Z1582 u96 96),Z2745,Z4027⟩,⟨Z884,Z1879,Z2845,Z4149⟩,⟨(R u6 Z1074 6),(R (R Z2221 u108 108) u123 123),(R (R Z3232 u59 59) u64 64),(R u6 Z1074 6)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1424 u90 90) u96 96),(R (R Z2615 u52 52) u59 59),Z3784⟩,⟨(R u70 Z673 70),(R u65 Z1682 65),Z2767,Z4047⟩,⟨Z929,(R u70 Z1938 70),Z2890,Z4165⟩,⟨(R u7 Z1127 7),(R (R u109 Z2326 109) u125 125),Z3295,(R u7 Z1127 7)⟩⟩,⟨⟨(R (R Z473 u66 66) u90 90),(R Z1479 u125 125),Z2677,Z3839⟩,⟨(R u71 Z723 71),Z1736,Z2796,Z4071⟩,⟨(R Z975 u52 52),(R u71 Z1993 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R Z975 u52 52)⟩,⟨Z1190,(R u48 Z2388 48),Z3351,Z1190⟩⟩,⟨⟨(R Z525 u67 67),Z1534,Z2695,Z3879⟩,⟨(R u65 Z824 65),(R u100 Z1826 100),Z2820,Z4116⟩,⟨(R Z1025 u5 5),(R u57 Z2067 57),Z3167,(R Z1025 u5 5)⟩,⟨(R u121 Z1261 121),(R u57 Z2490 57),Z3519,(R u121 Z1261 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R u32 Z1381 32),(R Z2566 u58 58),Z3651⟩,⟨(R u109 Z616 109),(R u32 Z1589 32),(R Z2751 u125 125),Z4031⟩,⟨(R (R Z897 u66 66) u90 90),Z1884,Z2850,Z4153⟩,⟨(R u70 Z1093 70),(R u44 Z2227 44),(R Z3237 u59 59),(R u70 Z1093 70)⟩⟩,⟨⟨(R u65 Z402 65),Z1451,Z2624,Z3801⟩,⟨(R u70 Z679 70),Z1701,Z2781,(R (R Z4053 u26 26) u90 90)⟩,⟨Z937,(R u70 Z1946 70),Z2896,Z937⟩,⟨(R u71 Z1144 71),(R u48 Z2341 48),(R (R Z3315 u96 96) u112 112),(R u71 Z1144 71)⟩⟩,⟨⟨Z490,(R u32 Z1484 32),(R u100 Z2681 100),Z3860⟩,⟨(R u71 Z730 71),Z1763,Z2802,Z4075⟩,⟨Z982,(R u71 Z2000 71),(R (R (R Z3099 u108 108) u122 122) u123 123),Z982⟩,⟨(R (R Z1213 u72 72) u96 96),(R u109 Z2420 109),Z3375,(R (R Z1213 u72 72) u96 96)⟩⟩,⟨⟨Z556,(R u32 Z1543 32),Z2723,Z3883⟩,⟨(R u65 Z832 65),(R u100 Z1832 100),Z2829,Z4120⟩,⟨Z1035,(R u44 Z2128 44),(R (R Z3184 u58 58) u64 64),Z1035⟩,⟨(R Z1345 u59 59),(R u57 Z2499 57),Z3574,(R Z1345 u59 59)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u32 Z1393 32),Z2579,Z3689⟩,⟨(R u109 Z625 109),(R (R u32 Z1612 32) u64 64),Z2755,Z4037⟩,⟨Z903,(R u109 Z1892 109),Z2856,Z4157⟩,⟨(R u70 Z1100 70),(R u48 (R u44 Z2236 44) 48),Z3257,(R u70 Z1100 70)⟩⟩,⟨⟨(R Z417 u105 105),Z1462,(R Z2641 u123 123),Z3826⟩,⟨(R u7 Z695 7),(R u100 Z1721 100),Z2785,(R (R Z4059 u26 26) u90 90)⟩,⟨(R Z947 u67 67),(R u70 Z1951 70),Z2908,(R Z947 u67 67)⟩,⟨(R u71 Z1153 71),(R u109 Z2361 109),Z3319,(R u71 Z1153 71)⟩⟩,⟨⟨Z506,(R u32 Z1496 32),(R u100 Z2685 100),Z3864⟩,⟨(R u48 (R u32 Z758 32) 48),(R u100 Z1775 100),Z2806,Z4083⟩,⟨Z992,Z2005,(R (R Z3103 u108 108) u123 123),Z992⟩,⟨(R u57 Z1229 57),Z2425,Z3385,(R u57 Z1229 57)⟩⟩,⟨⟨(R Z576 u108 108),Z1571,Z2727,Z4015⟩,⟨Z840,(R u100 Z1841 100),Z2836,Z4126⟩,⟨Z1043,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z3205 u122 122) u125 125),Z1043⟩,⟨Z1350,(R u121 Z2522 121),Z3596,Z1350⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1411,(R Z2591 u122 122),Z3775⟩,⟨(R u70 Z664 70),(R u65 Z1670 65),Z2761,Z4043⟩,⟨Z916,(R u6 Z1914 6),(R (R Z2881 u52 52) u64 64),Z4161⟩,⟨Z1110,(R u109 Z2311 109),(R Z3261 u125 125),Z1110⟩⟩,⟨⟨Z460,Z1471,(R Z2646 u123 123),Z3830⟩,⟨Z709,Z1727,Z2791,Z4063⟩,⟨Z951,(R u7 Z1977 7),(R u57 Z2925 57),Z951⟩,⟨Z1170,Z2372,Z3333,Z1170⟩⟩,⟨⟨Z516,(R (R Z1528 u90 90) u96 96),(R u100 Z2690 100),Z3874⟩,⟨(R u1 Z795 1),Z1784,Z2814,Z4087⟩,⟨Z1000,(R (R Z2034 u8 8) u36 36),(R u57 Z3116 57),Z1000⟩,⟨(R u121 Z1255 121),(R u48 Z2437 48),Z3495,(R u121 Z1255 121)⟩⟩,⟨⟨Z580,Z1576,Z2736,Z4021⟩,⟨(R (R Z866 u2 2) u26 26),(R (R u100 Z1850 100) u108 108),Z2840,Z4130⟩,⟨(R Z1053 u69 69),Z2214,(R Z3210 u122 122),(R Z1053 u69 69)⟩,⟨Z1360,(R u121 Z2529 121),Z3616,Z1360⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314781 ok2314781)
