import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2227396 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 131953878499386) (lf 286725) (lf 286725)) (lf 62125695688745) (lf 122610379350219) (lf 3227941)) (node (lf 927837191354318982) (lf 16980091053) (lf 1603340847750594596) (lf 3375457)) (node (lf 120409073901723) (lf 56630687948871) (lf 132507192090855) (lf 1089576)) (node (lf 25841275035683) (lf 14966989007) (lf 210015244632126) (lf 12482723857))) (node (node (node (lf 73733) (lf 14227898452) (lf 73733) (lf 73733)) (lf 1466515) (lf 1135028616763637916) (lf 3506485)) (node (lf 5570224147) (lf 17114325179) (lf 1071984270166769830) (lf 3178861)) (node (lf 14832607389) (lf 128107668906183) (lf 8855513644349823500462) (lf 1916933)) (node (lf 32438613270563) (lf 132505178595529) (lf 3162371) (lf 16107315312))) (node (node (node (lf 1630343) (lf 126458467762266) (lf 1630343) (lf 1630343)) (lf 34638710399003) (lf 69825364418639) (lf 3342661)) (node (lf 46732801155093) (lf 6644359235) (lf 1071985919098699946) (lf 3424627)) (node (lf 14966579351) (lf 129206509461699) (lf 9445818464107210014896) (lf 1105960)) (node (lf 7315234859) (lf 14295916739) (lf 3211529) (lf 17046683672))) (node (node (node (lf 1679533) (lf 139653412798566) (lf 1679533) (lf 1679533)) (lf 855786745484361882) (lf 6778806339) (lf 3375445)) (node (lf 1261025489527685140) (lf 55531042054213) (lf 139104396091597) (lf 3506557)) (node (lf 15235080355) (lf 14027432133) (lf 3080313) (lf 1916935)) (node (lf 4228259887) (lf 990910679573102740) (lf 3227925) (lf 704564)))) (node (node (node (node (lf 9518817198302440767492) (lf 116561655005256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702701) (lf 999920078253867210) (lf 3424553)) (node (lf 401425) (lf 69823216705567) (lf 1892455) (lf 3514795)) (node (lf 1286173) (lf 127007486189767) (lf 140203907735783) (lf 12483338298)) (node (lf 10846892702916925472774) (lf 14966972615) (lf 141304358756543) (lf 14227767313))) (node (node (node (lf 1122437) (lf 14228062292) (lf 1122437) (lf 1122437)) (lf 33538661834773) (lf 6376087631) (lf 3440955)) (node (lf 10403094675) (lf 17114325151) (lf 16108036326) (lf 3162479)) (node (lf 6375612447) (lf 8560226109437932765320) (lf 62129856946225) (lf 983045)) (node (lf 129204361732267) (lf 1080978823225868432) (lf 3227907) (lf 16912621692))) (node (node (node (lf 368645) (lf 138553095848026) (lf 368645) (lf 368645)) (lf 11584825526706189451290) (lf 139652943790286) (lf 3342663)) (node (lf 85771907383428) (lf 14161584323) (lf 62129722662957) (lf 3424633)) (node (lf 2214830105) (lf 1053955576194228418) (lf 811091) (lf 12483354682)) (node (lf 4094009381) (lf 981901281160872082) (lf 3244301) (lf 704552))) (node (node (node (lf 647199) (lf 17047568510) (lf 647199) (lf 647199)) (lf 68723570860085) (lf 13060754226330580041762) (lf 3490133)) (node (lf 50029859676187) (lf 97926681115943859833552900) (lf 1080994218401956012) (lf 3441023)) (node (lf 1351717) (lf 8707854109071898132676) (lf 25502392380) (lf 983047)) (node (lf 4228243495) (lf 1540278906820018198) (lf 3326231) (lf 1916980)))) (node (node (node (node (lf 1204359) (lf 126457259802696) (lf 1204359) (lf 1204359)) (lf 1466419) (lf 999919527894007962) (lf 3309867)) (node (lf 1450129) (lf 12819325103) (lf 1612345298024710182) (lf 3424613)) (node (lf 2214830101) (lf 1035941177349128326) (lf 140203907735727) (lf 704517)) (node (lf 15503515811) (lf 1712209) (lf 140754602934462) (lf 14630469649))) (node (node (node (lf 1105927) (lf 819286) (lf 1105927) (lf 1105927)) (lf 1387141674136125460) (lf 8523604055) (lf 3162431)) (node (lf 14161240211) (lf 2105521) (lf 131407546245291) (lf 3342703)) (node (lf 4228112407) (lf 1663051) (lf 13577312605488510795824) (lf 17046683653)) (node (lf 102816082649251) (lf 5704933443) (lf 3350935) (lf 14227767320))) (node (node (node (lf 9887797121271134814212) (lf 16107044964) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 103916399583387) (lf 139652943691934) (lf 3490121)) (node (lf 47830836371475) (lf 15235375299) (lf 68726792429613) (lf 3539321)) (node (lf 2617548835) (lf 7315497035) (lf 1859795) (lf 704519)) (node (lf 12684992683) (lf 186922681647124) (lf 3162383) (lf 1916968))) (node (node (node (lf 1433745) (lf 16912449656) (lf 1433745) (lf 1433745)) (lf 68723570810909) (lf 15772442819) (lf 3424599)) (node (lf 10404368998033204142098) (lf 954873085387358340) (lf 62129856897103) (lf 1089543)) (node (lf 29140078370853) (lf 6376005711) (lf 140754468831452) (lf 17046683655)) (node (lf 16040468655) (lf 1794139) (lf 3195163) (lf 17046683700)))) (node (node (node (node (lf 1597587) (lf 138551887888456) (lf 1597587) (lf 1597587)) (lf 3959840803) (lf 139103053766861) (lf 3375413)) (node (lf 1812111379) (lf 17114325167) (lf 128108608413863) (lf 3408231)) (node (lf 10537361557) (lf 1477224663142154248) (lf 140203773485263) (lf 819205)) (node (lf 1333091880732508196) (lf 5436448841) (lf 17249067261) (lf 15435874321))) (node (node (node (lf 581639) (lf 983126) (lf 581639) (lf 581639)) (lf 1564851) (lf 52232909938767) (lf 3547567)) (node (lf 46730922074131) (lf 5033730115) (lf 1071986469458690250) (lf 3457393)) (node (lf 10671579287) (lf 120410282221763) (lf 132507192074417) (lf 1187975)) (node (lf 837765199746654370) (lf 5839151123) (lf 3514795) (lf 15435874328))) (node (node (node (lf 1286277) (lf 15705358438) (lf 1286277) (lf 1286277)) (lf 855787295844221098) (lf 193520355377184) (lf 3342667)) (node (lf 18143619768341) (lf 46734412128323) (lf 132507057873101) (lf 3391869)) (node (lf 87650737709102135901454371) (lf 14027432139) (lf 3080313) (lf 819207)) (node (lf 15906349229) (lf 990910679573217476) (lf 3293455) (lf 17046683688))) (node (node (lf 1695879) (lf 12685107357) (lf 59930162520101) (lf 3440987)) (node (lf 120407060603027) (lf 47833655337027) (lf 69826438291535) (lf 1187973)) (node (lf 88253503491431971867082756) (lf 6375989319) (lf 1153060608667254972) (lf 327697)) (node (lf 12819226791) (lf 1558297154224209946) (lf 3211553) (lf 119859250413626))))) (node (node (node (node (node (lf 286739) (lf 12483231802) (lf 286739) (lf 286739)) (lf 62125695672361) (lf 122610379350171) (lf 3162407)) (node (lf 1187857) (lf 16980091037) (lf 1603336999258325028) (lf 3408225)) (node (lf 120409073868947) (lf 98530627489893313900199942) (lf 140203907735787) (lf 425989)) (node (lf 56627600613411) (lf 13893198023) (lf 210015244501054) (lf 12483436602))) (node (node (node (lf 172037) (lf 126458065109076) (lf 172037) (lf 172037)) (lf 12550824099) (lf 1135028616360984732) (lf 3522869)) (node (lf 3422773267) (lf 140200551866543) (lf 1071983720075411622) (lf 3195245)) (node (lf 1302559) (lf 128107132035269) (lf 9372026984762097385646) (lf 1917061)) (node (lf 1342097980676988962) (lf 132505178579145) (lf 3187075) (lf 983057))) (node (node (node (lf 40134926082057) (lf 15705260122) (lf 40134926082057) (lf 40134926082057)) (lf 33539064487963) (lf 69825364418591) (lf 3162439)) (node (lf 46732801187861) (lf 6644392003) (lf 1941613) (lf 3252619)) (node (lf 14966841503) (lf 129207314800843) (lf 8892402629997261095088) (lf 425991)) (node (lf 3288703013) (lf 14295916691) (lf 3227913) (lf 426024))) (node (node (node (lf 918828892453732484) (lf 16108044400) (lf 918828892453732484) (lf 918828892453732484)) (lf 1548349) (lf 6778806307) (lf 3391829)) (node (lf 1261021641035644936) (lf 55531042086981) (lf 139104396091565) (lf 3359103)) (node (lf 12013887651) (lf 15906513101) (lf 2072701) (lf 1917063)) (node (lf 7449485359) (lf 1540282755446358086) (lf 3162391) (lf 14630469684)))) (node (node (node (node (lf 1204357) (lf 13422477384) (lf 1204357) (lf 1204357)) (lf 16174686383) (lf 999920078253867162) (lf 3457321)) (node (lf 663569) (lf 1432179320012783646) (lf 61029808365639) (lf 3228003)) (node (lf 2214830107) (lf 127007486173379) (lf 132507192058063) (lf 13422862408)) (node (lf 10847144907794593103878) (lf 16040714439) (lf 140203773386943) (lf 14228267092))) (node (node (node (lf 1220741) (lf 138552693194836) (lf 1220741) (lf 1220741)) (lf 29140480991253) (lf 8523604059) (lf 3522875)) (node (lf 12013707411) (lf 1564849) (lf 15638249672) (lf 3211631)) (node (lf 2080595991) (lf 8560262138234951729288) (lf 62129856716849) (lf 1089656)) (node (lf 102815948431523) (lf 1728595) (lf 3260675) (lf 17046683665))) (node (node (node (lf 368669) (lf 139652607492186) (lf 368669) (lf 368669)) (lf 11584834533905444192282) (lf 122610177917086) (lf 3408201)) (node (lf 1237015) (lf 15235326147) (lf 68727060930637) (lf 3449251)) (node (lf 10625473221738958618640) (lf 1679437) (lf 811059) (lf 13422878792)) (node (lf 7315234853) (lf 1744981) (lf 3260685) (lf 14630469672))) (node (node (node (lf 647215) (lf 16107110512) (lf 647215) (lf 647215)) (lf 68723570860077) (lf 15772475619) (lf 3539285)) (node (lf 50031738724379) (lf 117111478853827) (lf 1135039063399170220) (lf 3473791)) (node (lf 29139809902627) (lf 1695823) (lf 208915598770236) (lf 1106040)) (node (lf 7449468967) (lf 1540282755446259734) (lf 3424537) (lf 16107044916)))) (node (node (node (node (lf 1335431) (lf 15705112648) (lf 1335431) (lf 1335431)) (lf 3959857203) (lf 121510733455565) (lf 3178801)) (node (lf 1712273) (lf 17114325179) (lf 1612349146650951718) (lf 3457381)) (node (lf 4093911069) (lf 1646665) (lf 140203773485287) (lf 1089622)) (node (lf 15503581351) (lf 5436465229) (lf 1153061708313116862) (lf 14630920282))) (node (node (node (lf 73735) (lf 15435874390) (lf 73735) (lf 73735)) (lf 1387137825643986964) (lf 6376054815) (lf 3277119)) (node (lf 7748434236364146507923) (lf 1153025970829394080) (lf 130307900334283) (lf 3375473)) (node (lf 6375858207) (lf 1486230763086635074) (lf 1657386792661942320) (lf 17046741118)) (node (lf 129204361715875) (lf 5704933395) (lf 3416479) (lf 704536))) (node (node (node (lf 1286289) (lf 983140) (lf 1286289) (lf 1286289)) (lf 105015911276715) (lf 23623090256) (lf 3162443)) (node (lf 10256524826167014998022) (lf 8338874188302428700867) (lf 13429734148748914294828) (lf 3187075)) (node (lf 2885984291) (lf 5436448837) (lf 1859763) (lf 1106006)) (node (lf 15906218155) (lf 1531270608053633044) (lf 3211535) (lf 16107044904))) (node (node (node (lf 1695889) (lf 17046683768) (lf 1695889) (lf 1695889)) (lf 11658617006051033448476) (lf 15772442787) (lf 3490135)) (node (lf 102815008792731) (lf 954875284410613892) (lf 62129856897071) (lf 1106053)) (node (lf 55528357437477) (lf 7449747535) (lf 140754468831420) (lf 17046757502)) (node (lf 11745452199) (lf 1558297154224275530) (lf 3244315) (lf 109963645616186)))) (node (node (node (node (lf 1597603) (lf 139651399532616) (lf 1597603) (lf 1597603)) (lf 3959840787) (lf 139103053766813) (lf 3391797)) (node (lf 5570207763) (lf 17114325151) (lf 1071984270166999238) (lf 3424615)) (node (lf 12684861595) (lf 1477224663142137864) (lf 140203773485231) (lf 1089636)) (node (lf 1333088032240467976) (lf 7583965261) (lf 17249067249) (lf 15436226662))) (node (node (node (lf 1122439) (lf 16912449622) (lf 1122439) (lf 1122439)) (lf 1564823) (lf 69825364451415) (lf 3178821)) (node (lf 46732801122323) (lf 5570601027) (lf 1071986469458690218) (lf 3482023)) (node (lf 12819095707) (lf 129206375243971) (lf 141303419347177) (lf 196615)) (node (lf 1053937981860438178) (lf 6107586627) (lf 3547567) (lf 1916952))) (node (node (node (lf 1417349) (lf 131956831289446) (lf 1417349) (lf 1417349)) (lf 855787295844221082) (lf 23622975520) (lf 3178833)) (node (lf 13745439023113) (lf 55530505150531) (lf 132507057873069) (lf 3416479)) (node (lf 11476967587) (lf 13758980293) (lf 3080313) (lf 1106020)) (node (lf 8707709976289488486564) (lf 990910679573217428) (lf 3326223) (lf 12482723892))) (node (node (lf 1433759) (lf 16980091067) (lf 55531981545509) (lf 3490139)) (node (lf 120409073885339) (lf 56630151028807) (lf 69826438291503) (lf 196613)) (node (lf 11074289796) (lf 7449731143) (lf 2089087) (lf 1187880)) (node (lf 16040452263) (lf 1558295504352788506) (lf 3277089) (lf 12483067962))))) (node (node (node (node (node (lf 548883) (lf 138550948364346) (lf 548883) (lf 548883)) (lf 11215841098488869093392) (lf 121510733373595) (lf 3227943)) (node (lf 139273) (lf 1564735) (lf 13134568224772871192612) (lf 3440993)) (node (lf 837756402579759250) (lf 98531217785703672605851654) (lf 132507192090831) (lf 1089588)) (node (lf 56628003282983) (lf 14966972619) (lf 1720444884026638398) (lf 13422362641))) (node (node (node (lf 303109) (lf 15705210964) (lf 303109) (lf 303109)) (lf 12550824083) (lf 1826911) (lf 3359035)) (node (lf 82814444134824463330082835) (lf 140200551866527) (lf 132506789404873) (lf 3309933)) (node (lf 2214846487) (lf 128107668906181) (lf 1974385) (lf 16107044869)) (node (lf 1342104577880981547) (lf 941365585509941392) (lf 3195139) (lf 1187960))) (node (node (node (lf 79791760533807327459983364) (lf 131956025983066) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11584834534455804051498) (lf 140202699612367) (lf 3211591)) (node (lf 83417800140907063963435012) (lf 13356277955) (lf 68727060930661) (lf 3375481)) (node (lf 1318945) (lf 129207314768067) (lf 9445818464107209818288) (lf 1105972)) (node (lf 4094042157) (lf 14698569923) (lf 3178765) (lf 12482723880))) (node (node (node (lf 385031) (lf 1917048) (lf 385031) (lf 385031)) (lf 33539064504365) (lf 6913024067) (lf 3424597)) (node (lf 1261025489527668744) (lf 97926090784102505085681668) (lf 1135039063399416012) (lf 3383707)) (node (lf 15235113123) (lf 14832738501) (lf 25502392428) (lf 16107044871)) (node (lf 4228243499) (lf 12617996332616565440534) (lf 3227927) (lf 819252)))) (node (node (node (node (lf 1335429) (lf 119860189937736) (lf 1335429) (lf 1335429)) (lf 16174686381) (lf 999920078253801626) (lf 3162411)) (node (lf 1187977) (lf 11732696719070832476190) (lf 1612349146651181126) (lf 3375461)) (node (lf 1946378261) (lf 927851487757353094) (lf 132507192058031) (lf 14227767301)) (node (lf 11745419427) (lf 16040845519) (lf 140754603065566) (lf 704529))) (node (node (node (lf 1351813) (lf 139652204838996) (lf 1351813) (lf 1351813)) (lf 33538661720085) (lf 6376087583) (lf 3277117)) (node (lf 10403111059) (lf 2105535) (lf 16108036296) (lf 3285391)) (node (lf 4228112411) (lf 8560262142083443769480) (lf 1657386792662171728) (lf 16912449541)) (node (lf 129204227498147) (lf 5839167571) (lf 3293443) (lf 17046839422))) (node (node (node (lf 630813) (lf 15435874404) (lf 630813) (lf 630813)) (lf 105016045559987) (lf 139652943790238) (lf 3424585)) (node (lf 47830433718291) (lf 13624729795) (lf 68727060930605) (lf 3473785)) (node (lf 88521290514576) (lf 5436448843) (lf 679987) (lf 14227767303)) (node (lf 7315365933) (lf 46734814781461) (lf 3293453) (lf 819240))) (node (node (node (lf 9961593105864873607174) (lf 138554572243056) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 68723570860061) (lf 15504007363) (lf 3359063)) (node (lf 50031738707987) (lf 117111747322053) (lf 1957999) (lf 3506559)) (node (lf 55528088969251) (lf 5436465227) (lf 141304224653533) (lf 16912449543)) (node (lf 7449600047) (lf 1777876) (lf 3490073) (lf 983092)))) (node (node (node (node (lf 1597575) (lf 131954818023496) (lf 1597575) (lf 1597575)) (lf 3557187619) (lf 139103053766869) (lf 3211569)) (node (lf 1204243) (lf 1564831) (lf 131407277777095) (lf 3506533)) (node (lf 4093878293) (lf 44535120453701) (lf 131407411994831) (lf 14630469637)) (node (lf 1035923583015338118) (lf 5436465225) (lf 140203706269886) (lf 819217))) (node (node (node (lf 188423) (lf 1917014) (lf 188423) (lf 188423)) (lf 11363464594523139899412) (lf 8523604047) (lf 3309887)) (node (lf 1220629) (lf 1597507) (lf 131407411962059) (lf 3408241)) (node (lf 10805829787) (lf 120410416455883) (lf 1657386792527724592) (lf 1187847)) (node (lf 129205167055019) (lf 6107619411) (lf 3449251) (lf 14630469656))) (node (node (node (lf 1417361) (lf 16912449636) (lf 1417361) (lf 1417361)) (lf 105015911276699) (lf 23623090208) (lf 3195211)) (node (lf 10256777031044682629126) (lf 1613893) (lf 13429788193594314162220) (lf 3219847)) (node (lf 2886000675) (lf 7315529805) (lf 1728691) (lf 14630469639)) (node (lf 15906250925) (lf 186922681532436) (lf 3244303) (lf 983080))) (node (node (node (lf 1302663) (lf 139654889193596) (lf 1302663) (lf 1302663)) (lf 11658900734477227884572) (lf 1053968771877191842) (lf 3359067)) (node (lf 120407194837147) (lf 954875284611965060) (lf 69826572574799) (lf 1187845)) (node (lf 55528894308389) (lf 5302214727) (lf 140754468700348) (lf 196625)) (node (lf 12819226795) (lf 12765570287405265141786) (lf 3277083) (lf 116560715481146)))) (node (node (node (node (lf 873787397950718084) (lf 14227783764) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532083) (lf 139103053717709) (lf 3424565)) (node (lf 1812127763) (lf 12819325103) (lf 1071984270166999206) (lf 3457383)) (node (lf 14832345243) (lf 119310502125765) (lf 140203773452495) (lf 15435874309)) (node (lf 1333091880732491784) (lf 7583965257) (lf 17249050865) (lf 1916945))) (node (node (node (lf 1237127) (lf 17046683734) (lf 1237127) (lf 1237127)) (lf 104465551376534) (lf 52232909938719) (lf 3195205)) (node (lf 29139004497941) (lf 6644342851) (lf 1071986469458493610) (lf 3359091)) (node (lf 14966579355) (lf 129207314784459) (lf 141303419314353) (lf 1105944)) (node (lf 1417261) (lf 6107586579) (lf 3383707) (lf 16107044888))) (node (node (node (lf 1417373) (lf 15436021862) (lf 1417373) (lf 1417373)) (lf 855787295844155546) (lf 1859683) (lf 3211601)) (node (lf 18143619768329) (lf 55531042021443) (lf 139104127639757) (lf 3441021)) (node (lf 11476983971) (lf 14832738507) (lf 3080313) (lf 15435874311)) (node (lf 1433647) (lf 972894631594852500) (lf 3358995) (lf 13422362676))) (node (node (lf 1695903) (lf 139100906021037) (lf 59930162274341) (lf 3539291)) (node (lf 102815008776339) (lf 56630687899719) (lf 13503521126143398363182) (lf 1089560)) (node (lf 11544076420) (lf 7449862223) (lf 69826438225983) (lf 426001)) (node (lf 16040583343) (lf 12765570287405265141786) (lf 3359011) (lf 126456320278586))))) (node (node (node (node (node (lf 548899) (lf 139650460008506) (lf 548899) (lf 548899)) (lf 11216124826914795126800) (lf 122610245001371) (lf 3309863)) (node (lf 270353) (lf 69823216705583) (lf 1603340847750348836) (lf 3490145)) (node (lf 981871590655615122) (lf 127007083520195) (lf 132507192090799) (lf 12482723845)) (node (lf 56628003266595) (lf 16040714443) (lf 141304358887647) (lf 13422960712))) (node (node (node (lf 565253) (lf 131955623329876) (lf 565253) (lf 565253)) (lf 33538661834789) (lf 6376087639) (lf 3391803)) (node (lf 10134659219) (lf 17114325167) (lf 131957033582792) (lf 3342701)) (node (lf 4228128799) (lf 7969930299079227113608) (lf 62129856946257) (lf 16107217008)) (node (lf 102816082665643) (lf 1080978823360118928) (lf 3219847) (lf 16912449553))) (node (node (node (lf 79174032212100) (lf 14630715482) (lf 79174032212100) (lf 79174032212100)) (lf 11584834534455804051482) (lf 140202699612319) (lf 3227975)) (node (lf 83418980732527781374738436) (lf 13624713411) (lf 62129722662989) (lf 3408249)) (node (lf 2214846489) (lf 981897982156300482) (lf 9445818464106941382832) (lf 12482723847)) (node (lf 7315267629) (lf 14698569875) (lf 3195149) (lf 14227767336))) (node (node (node (lf 385055) (lf 16913350780) (lf 385055) (lf 385055)) (lf 33539064504349) (lf 6913024035) (lf 3473749)) (node (lf 1269787) (lf 97926681079912863791333380) (lf 1135039063399415980) (lf 3408255)) (node (lf 8338730055520019054755) (lf 15906480325) (lf 208915598770236) (lf 16107233392)) (node (lf 7449468971) (lf 1540282755446358038) (lf 3277079) (lf 15435874356)))) (node (node (node (node (lf 1597573) (lf 13422592072) (lf 1597573) (lf 1597573)) (lf 1080961229026328720) (lf 990912328639266970) (lf 3195179)) (node (lf 1319057) (lf 1564859) (lf 1612349146651181094) (lf 3391845)) (node (lf 4093878299) (lf 1035937878814244998) (lf 140203907735759) (lf 14228168788)) (node (lf 127005338427555) (lf 8781650092566125297862) (lf 140754603065534) (lf 1187926))) (node (node (node (lf 1613957) (lf 14630469718) (lf 1613957) (lf 1613957)) (lf 1387141674136125476) (lf 6376054863) (lf 3309885)) (node (lf 12013756563) (lf 2105533) (lf 131407546245323) (lf 3309935)) (node (lf 6375596059) (lf 8560262142083443753096) (lf 1657386792662171696) (lf 16912523388)) (node (lf 129205167038635) (lf 6107603027) (lf 3326211) (lf 12482723864))) (node (node (node (lf 630829) (lf 1917028) (lf 630829) (lf 630829)) (lf 103916399648939) (lf 1144036915530023070) (lf 3457353)) (node (lf 47830836387863) (lf 15235342531) (lf 68726792429645) (lf 3506553)) (node (lf 1335331) (lf 5167996997) (lf 203416228479026) (lf 14228185172)) (node (lf 11879686315) (lf 186922681647172) (lf 3326221) (lf 15435874344))) (node (node (node (lf 1302673) (lf 139654083887216) (lf 1302673) (lf 1302673)) (lf 68723570810925) (lf 15504007331) (lf 3408215)) (node (lf 10404224882845128286226) (lf 918844288368394372) (lf 69826572574823) (lf 1105925)) (node (lf 55528894275619) (lf 5436465223) (lf 139104127525053) (lf 16912539772)) (node (lf 11879702699) (lf 1777864) (lf 3162395) (lf 16912449588)))) (node (node (node (node (lf 1335443) (lf 13422755912) (lf 1335443) (lf 1335443)) (lf 3557187603) (lf 121510733455517) (lf 3309873)) (node (lf 1543675923) (lf 2089151) (lf 131407277777063) (lf 3359079)) (node (lf 10805813403) (lf 1477224663142154308) (lf 131407411994799) (lf 14630821978)) (node (lf 10920688686960707141640) (lf 7583965263) (lf 141304359002353) (lf 1187940))) (node (node (node (lf 319495) (lf 16107044950) (lf 319495) (lf 319495)) (lf 1387141674136010772) (lf 8523603999) (lf 3350935)) (node (lf 29138736029715) (lf 4765294659) (lf 129207851638955) (lf 3441009)) (node (lf 14966595743) (lf 129206509478091) (lf 141303419363561) (lf 1105937)) (node (lf 129205167022243) (lf 5839151171) (lf 3482023) (lf 819224))) (node (node (node (lf 1679505) (lf 17046683748) (lf 1679505) (lf 1679505)) (lf 105015911211163) (lf 193520355377184) (lf 3244363)) (node (lf 86871553228934) (lf 55530236715075) (lf 139104396091627) (lf 3375485)) (node (lf 6644097059) (lf 7315497029) (lf 15168323762) (lf 14630838362)) (node (lf 12684992677) (lf 121510330671253) (lf 3260687) (lf 16912449576))) (node (node (lf 1433735) (lf 12685107373) (lf 59930162520133) (lf 3391835)) (node (lf 102814874558611) (lf 1630279) (lf 69826572574767) (lf 1089553)) (node (lf 55528894341157) (lf 7449731147) (lf 139104060407996) (lf 1187864)) (node (lf 16040452267) (lf 1558297154224275482) (lf 3178785) (lf 12482953274)))) (node (node (node (node (lf 1089541) (lf 119860995244116) (lf 1089541) (lf 1089541)) (lf 1466531) (lf 139103053717661) (lf 3473717)) (node (lf 3422740499) (lf 12819325087) (lf 1044962122311188646) (lf 3506535)) (node (lf 12684861589) (lf 128106595147973) (lf 140203773452463) (lf 15436128358)) (node (lf 1400875) (lf 101553901283135817486237712) (lf 141304291885296) (lf 1917073))) (node (node (node (lf 1368199) (lf 14630551642) (lf 1368199) (lf 1368199)) (lf 1531963) (lf 69825364451407) (lf 3227973)) (node (lf 46731190542357) (lf 5033746499) (lf 1062978719843958954) (lf 3391859)) (node (lf 12819095703) (lf 120410416439491) (lf 9445818464107210014928) (lf 327687)) (node (lf 3020251173) (lf 14698586323) (lf 3178761) (lf 983064))) (node (node (node (lf 1679517) (lf 138553901154406) (lf 1679517) (lf 1679517)) (lf 846779546229620890) (lf 6913040483) (lf 3342673)) (node (lf 18143619751945) (lf 55530505183301) (lf 139104127639725) (lf 3473789)) (node (lf 12013854883) (lf 15906480331) (lf 3080313) (lf 15436144742)) (node (lf 3288719399) (lf 990909030104334484) (lf 3195157) (lf 14227767348))) (node (node (lf 1695919) (lf 139100906021021) (lf 1603340847750594628) (lf 3318163)) (node (lf 120407194820755) (lf 56630687883331) (lf 13503584177088541343790) (lf 327685)) (node (lf 1368103) (lf 14027448523) (lf 210015244632158) (lf 1187892)) (node (lf 1450033) (lf 122610379350227) (lf 3522851) (lf 15704997946))))))
set_option maxRecDepth 524288 in
private def p2227396 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x267c3d085d50c8f27443d645d5885617544dc879a8bab12243c783b5085626b439a80831232156427b84f50d8e1b2436286db0d961b9433b86850dd219b422a8583024e01b42ea86c30c8e0f8c1f982bf0609235e46b8696933f267c2ce8420933f1e9421087931346267c3d649a3885624640498091134527660498091098627642a149018ab6098c48046bb885626b235cc6bb0d71279616a89e38ab225241e749e1885624624efc2fd12590f2600b801b079127762ea806c93b70d3c19945e780da175c35685e701a5268e27689a30a892766280879e93af01b42eb86ad0bf6052a4eac5130f3d274e342845a93a316644a849cf8ab21e92343c6890d0d273628185948ad723fc2b54669898a11fa331c3ab0aad16ce3d289c30cc6156436385b30db201cc037844b08061ea43bf89cb0f0619a445549cb84d215a2210c05700a610824e4c2a10b1d271626189c50a89271e2d986d90ac92716281879e8cc7198c039806f082a112a4e1c07300de11424e0c55b137f13144ba48bd917a1b5a4dec6e50d6526ee4ba855a922b245436e49b989de24624dbc8fd0d0522e623988b8936b05d445b49b389de15fa4d8c07100aa006c23884c10aae08740dc49af898611fa463c8c700d926b64d389ab8b6a15624d4c0c10465269e1ce84528d371b2c34d496992d2157a4d2c46b0971268e26b879e88eb005c00c8474934319bc36d86be91370eb417e82e107c6226c1e7499f93321e7a331c78b0f1e1e943bb855d0d8e16cc331899501821dfa2dac5b50d9119a613185688b7308cc31085b90cd226524cec17511b516f62de866c9337251436248fb91f6265248fc3e70ce7247c33949998126024428184d70a89265e1d683ce932b0eb41e84993828e11624c8c8e10901263e0c884a2931b064424f498b869210424c4c4750aad261e218857e90f721ec3484985873a14b24c1c27b0f05260616f847e92ff0edc2d0497d85aa0f7a4bdc4c30aed169636a85a4911f223c036488785fa0e7429686b30dca221a4bcc0bd0461182e060860a92ef1714028497590fa1b224b9c3ad12e303041e8496f85c211fa2d1c2170b43168c2d0496d85fa0f8a4b5c559018225a636788f107a1259e060823092cb01b427e85d90cfe1aba329c6d30ca5258e163835b05e524161df840a89c316744b088f709c224124b0c5750ae6107c48b48f7850623da4afc50d12bb063c24e495b86ca0bca4acc95509c6138444a806312af0a0c2ba49558ae215cc140889492a7010c0724895883622524a8c2970b21253e276857e929b23d42c1464f8d76193a4a5c42708a9252647586c6928f159437186d6919323241f146718d9619c24a2c6e50cd918ce036828b0c47175c35686328c371ca406580250046157436385b30c36188c381494385fa123249bc4150aed188e46882330e0e0844147823d0dfe05fc311437386e20dca2edc027004224da2d8c06d0b62176a4a0c39d08b116f62de868108a924fe1da842707ed24f62a984ba92771c7449987189273009c01183d4926f0e7418d493589f215fa304c6cb0c1124ce013802511b5245e2708916926321ec30e492f89de24b622f848c9257117c248492988be13bc24748ab843a22aa493c4310b05249647a8580924714742c649218afe1b8c34041f983f202022dac5b50d09247e2dc86cf0ab9247621a845906e70dcc2bf491b8db6186a48cc8f50afd1a3e36d868e922f138c03145ed8d1217b2474c55b09de23a248ac55b122716d436445ef8da617ba2e9c06d01e2174c2f8c6d50be1244626288b6921f18742da86dd0ad12436157825a92170f8c1bd857e9213009c011860b875a0f4a2dbc5b70c15228e13d88a2920f14242c74905883a15c2481c55f120315a447fc6c711fb1b6c36c48c3804e008c46148cd8856160a311c025004223340cd45bb8b76188a47dc6630b6623e6363855c91ef0a0403148f591ce1572479c55f0d8e1b6c30d823291e316e4334469387a6199e34986bb0ccd23be11988ed8cd21a24310464b8c9623ae36d866291d31604473c6c50dc71b9437148e588be009c01288e389062386459855e91bf1b2436586b691bb0bec24648db88be120a46cc221043e0072302c6c30c0918962de862491af16f4362855e91ab130c469c5990ae1234610988cf804a008c11948cd919a182a328c5b90ca123362db86cd0abd232e18083e306fa1232464c6710d961ba2463c5d5118b1b0c3234439876a10e418083e291870ebc1e948c18abe22c6458861a917f084c134822e917b1b9434b48bb85c2120a45bc45f090122d61ae88b487170e2c45b48b9836e130245bc1fd010122d61af857091671a3c458c6db0d8d1a7635d869c915f096c0a1840a915b040c20548ab8542096a454c5b70d25229e17083ce9137226c33648a585421652451c21d04b512c625885870ae522862358556913f140c2c7489d81760f4244dc5bd0cc122662de866d07c5225e247817f0479222600481771111225620c8062912712ec26081d906be018a448c2a104b1223e2e985c780a2169e2d385c68b431684004488d88e20d1425f488b8012222602885a10da61712443c6970919221626f84dd00c5220e1a1844508112206004806d0b4a1b542e9487f8ba601b243ec56510f716d436e48798a9e156c35e86e50d8921de16582c70971) (ReplayFast.packedGroup 6 0x1b3c47586270c561a1c1e883f707e61184231845301320db44404a4788c62202062c7df0e861df43f187e1075e0f8c1e8845507ee0f9c1bd81110132036443f85df018929161da83e69487290c2158431105d290e41e8427109506a60d484bc87030e041c4832c943306dc27349998e521da43d1886b0f7e11542298149028e257e1cd8397111d228e021819c8ee7063c251476f836e28c425d476b946212e23b3c3db07be0bac1f7476380fe0e1426081d303711d7e252849a8eb701d403c844a8eaf0e2418846f3827a0412226c6f310c51126226807d08911d4e03c807508a11d3e29b853b09711d2e236849a8de7131442745b38b66104c37947499396159426287e48e8b1274251832109591d0602f81048e7b010401f84a28e7312e40e984ea8e6f05d445f470b8e021dec1df83dd0df20b5422e847e8df30efc1ee83db06ca1bce200841703a6018a377c34505a5074e25c81d309811b960b988b6803b1c9c00e46db8e261b6a36ac70f0da91b4e39786d28d971cac36546c38e661b0a360c7230d811afe38586be8d7b1c1435e46ad8dfa1ab2351c71f0d451a2e38d868a8d131c04344467f8e1219fa33dc7170cf519de14788a281031be404046758df219da01dc6f70ce900a6014803a80631bc40184637803e18da023c029008d01160428033008902063798080802b0054040401380260202008c011010100763b3801c8db71d4c00e46d58e9e0072369c76f00391b2e3b5801c8d871dcc00e46c18ec6007235fc74b00391af63a2801c8d5b1cf400e46a38ebe0072345c75b00391a263a0801c8cff1d2400e467b8eae007233bc739003919d639b801c80ef01dc00e407580ea0072020c041003900fe01f801c807700ec00e40318062007231bc6ef003901e603c801c807b00f400e40518c6e0142004c637001117a631b85e880db19fc03645ad8cfe16b22e5c6ad0b9516be35685ae8b571ab42d544698d8611a22d4c6c30b51180636186008bcb1b0c2f245e18d8617822e1c6c30b85195636a86a28c731b5432a460f8daa183a2efc6d50bbd18c636986308c1b1b4c30646038da6180a2f1c6d30bc5153e365854e8c571b6c35f46278db619da2ffc6db0c4d175e37285d68b9f1b942e740a58dca02922fec6e50ce9056631c81588bbb18e431545d98d1219ea2a7c6c10a9d175e35e854e88d31a2c23441598bfe05622e7c5fd02b102962ee80a480db176403645cb8bae01b2028c5cf00a117262e480508b5f172c02840098b5e00222d6c5ad001116ae2d580088b5316a4004428d89de0a324acc59d12b1256e10f8a188b2f11bc4af42078112081a0a5c0870295031e01180c6840b02241024179804a05e206ac03501a9034e01a80d2831300dc0c4418b806e062a181c03906050c1601c830485cf009c17342e5804e0b92174c02705d101160108044873f022c1cf40c5804603121b1c09306c50ea62cb8998874f00bc4ad431180820c42186c04106190c3e020830e85e300bc17843a581260ea21c5c09307490bd604983a6819300ac064420f8122083a023c03b008d05f6020838a81af00f406b402d805a05f20cac03f03290bce01782f285df00bc177417b805e0bd208bc02d02f5023e047811693db0d6c4f64963805e258a520c343097d28fe26b8572947b0d0c2358515097128ee1a1838e8ad715ac2ae4a3991ea261a30ec6cb0c3928de35784fc946b04f412d4a33876a2072518c4d909b6018a517c8850ae528b60d782588ba317440364a2b84e215a2514c4370b051736028867f0b99289e21d83b507c51ad635a852c8b4b169400445a7840a01442d38614927b24f412c4a2580a20b942e4863f8d8618fa511c26304b1288613180b5046118f636a863c943f09ec2b949bd82be057412c46238a261652146c4f109e601b4311828c829b06dc12c4117826a045c0a64697937a1a5a50ec4c51041224e1da881e8d6b159c47e86b489cf098412c811b11251396272806109cd190e369864294371204243846105c928660c8823c942f017c02e84e8942b10240ec811b116a018a509c2fd142315744cd83ea941f1b7434289ef0ad12636237898c941b107c20e8062941710bc22c8a0986de0f8a1b1c3630749281e36d83af0d7f1afc2a741f9807e07e2502c2a113ed280e28882a30b1d2806153858e914f1fd43f987f9075e229a4ffc76b010127f622f88588ba31b4c2e849ed858e0d224ecc02b023e245a4d0c54f13420f8a36cc02b005e0f7a2e2c4210f521e5c2e287a1098a1ea44dd87a48b8b1e6c2e287ad0b661b2628489ec8d5312944ec45c588421ea43d287970f1e020c37a84310ab21b1c36486db0d961b6434286e90ad215942298455130e249c08981cd098a133c1b981ed00a213f42e2866d8da61aa2210c7970b661e94210878f082a1e2c1d68093011a15644f186c505aa0b841f686e50f0e0c9c33682f707c610c432349fb842608ba333c6670905192e17083170c960f3a4fcc4c9090121f623f869190fa1a42334c45f0cd127de10e823c8ccb1b2c33249f58a5a27ce4e386b493e31b2c34845eb8d9617aa497c54d07a122f6262892f117a1592326c6cb0c9927be089845493db166c2c649eb8a2627a614b859493cf12dc13049a389de267e3cd846b0f3d236637c873911b1175610e8556884316cc3c984210f4a)) (q (ReplayFast.packedGroup 6 0x14ac0ce4ab581860304559c14b08a92ac6218883881ab03044ee85e5154e23bc0a483b301aa0382557c213046603043df4aad95460f34493883895570b841e7854911752aa60f181eb03310f3642987a30ed21e94395872904261ba437389f10c3a2a1c1e6823295470fc4012817502d605c4429855d0d8e1b14367891b0dc61a1c47387950eb22a94242857d05120a1c54e85ab8aba1b1c4758aa2890b157436286e30b0610d421b85810d8e246c47385ff11d605ac0128213154212141d883cf057a18aa242c5ab0b5217d44ee80f115510f362a483cd090a130c4aa4aa983ce092a2e9c16f0aba1b1c48d88e70bfe084c5508aa9045a174a554c55d0d8e23ac4b483d515060b8c4bb4aa78ba225dc17183d4954b1574363891b11ce1b1437188eb0afe160421b8435050e2a8e2e889dd12ee0b6455085a88eeb246c347821302ea2a143ba4aa1876602ec4b442d987620b641e745d3848e174c1224a9f8bee174454ec37308a52a6e20d8956953314bc296820112bd2a5e23981ad09752a561d683e694fb0eb42a74a558e021dec09587d091cf084c13380c304610c8606288e7064221d21eec015002200fa190ca8d10561f5c19088548637010c18d432190e20efc2ae86c50dc615fc27686c7123629ac36786870d1e1cb4109823f02ea2a4c1198267016a219c53e885f08d6155c10f82210da60d1425c81d30982130c0dc848703260b5424e84a307ba0c841f748e791ce295253fc4c7073614b2537c17508be26d427d8a7e94bf052c22b48e794be10542ba826314de2a4c1df84150db2239a549c175118227ea548c4c305aa121a547c68f151305d42434283850623dc45a8367081e2a241ef4a5f882a0efc36c8a5e951b10c441d45d383ce174a50ac5750ae228542054a558e1e1e2c412812b94aa106420d812a95170e144f64a8981521bca543c1750ee929ae1098a6a950b08cc2a483cd090519ae17088528b770ebc10980c112e2198433585fd0b760fdc120823091df0304477897095070ec41d985a0877b0ef42d44a8182ea117c4da893514ff120c43f83570b8d29f6347817508be26d4277848306ae293c53dc4d500a21a9a53cc7990eba223a53bc3bb0c5529d60a5845a94e706140c1888094e30e642294a6d828a0aca535c26502e208ba534c6430c7529962298a6190c60e74409489991321b12490c4ef1242269a52dc6e70afd1c5e0048649134e0c12234c583050e0a242bf85490aba1b1436789450d0e0f8c52780390582122c1bd8a5b13ba05ac23440c5889208fc062871714c22152531c2010a65298638d88e78f2e230c4274717889208fc0628a430e2e21243f7887110761f5c43a83b50aba05d453547178e2e1e4e3898a688e2f298c3c988e70e2d295e1448287111d239e10983b50bae1b142ae8a6e8f27290c52b88e70e2f1c5c3c98a6491cf239c5304a6b8d8e1b1448d86270dc629b2473ca6f0aba239c5354a6f8e561e94461886494d705d42a48a6b1236189c536ca5b0b0529ae2c182890afe118422f85490cde1a0c1f18a4f06f628da534c78f118620d2533c0d908a929964618842869b0d341994a638efe1c1446187e894c31c0452fc77b11861f4252ec5e10b91296e1fb824113f5295e39987ad118621a251bc039050e15fc463806d134e28da463c039050e15fc1bd88c70609293e045808708b1230e52a841f083a04ae44288f70ae503160628285052e04aa2dcc793002a0044009867a8257290c0958a4f0b061ba437386650ce2244c3a388a714ae0ed41f183e70b72157441445b98c4e230c1e883f3079e025c15f834f05c216e252bc55d1071229e2ae88528b7300e42dc4781842618aa3a3c55d108d04ae52187f5100e1c1c3a387fb0fb61fe43fb85830f020ebc37488eb0c4e19c44538997132a0fdc1f9831305ba030c05d83e307ce291c095862b01de08542d485f28f031fd43fc83af0f021d1c33786830dce0f8c1f3845308aa160c2bf836f024a07b42d885cb0c92197c2fa8a5907ee19e433288a7079e295c18982e309de0e7a52cc125013a042c0774a578fea1fe41d788a7079e0c4c16e83048b730dd4523862b043216e2523c45f08c6291a52ac5710aea0a0c4424a53850e179a528c46308c2117c01c83cf132a0b8405d87b0949316bc2fd4a4780720dd43d8c305001219223bac21311d6246c315823313f6118423180c3017609942d089770e770b8c1e745b9866616a432b40c58b2203121b6c7e3084e1f82062c0c510521f5442988390fda200c10981750f7e03042dc40c5949e290c06287f50e8e1e043ed87f90fee0ebc2ac89e10d8e1b1436788eb0c4e25143718687132a0fdc1f983e70b06114c06180bb06d903165278a430aba1b1c36286cf11d6246c31389450dc61a1c2c1857f05120a1c062821311a21cec3e687c70ef21cfc3e487cb076a292239dc57f123623ac39d88210f121d3440f881d0f6205d41da83e3046618ac1bd80b708c2291a39dc73b018208cc0ba899510611cee39d877514961ed2527ca4310e6215c39887710f561f64403883d105a212c3f88175076a156410986c713c623ac48d86270c560b8c16e83d1045e0fdc2318099021a09944454a4d8bee052a525c3af08a611541b985cb0bf6052c085811107ee0f44332867886db04ac077836d03da17c443f4a498d8e) (q (ReplayFast.packedGroup 6 0x28443a84065886a10dc071828700c9037e2ae86c7123623440cb404987e2084c026804901be160c144828702161f5c3bc86ff0e7e1f543e3855d0182167436386cf0fa6246c34388e70462114c132895e8217160c1438289009603c6415870d0f121d34414855d156a167436386cf104e246c34385f91545012e2c18287051215fc10980c10bd6042c43887290ed2167443584f515b217c4242826502e229ac47786190766295431281a10492012c07844858ed21ca406089990d0a199430e8a9b02ab05ac119410b818217ac2ae80e30d9e1a1c05f40df87e2084c21b843501be1f5c3bc86ff0e7e1f543e3855d01821b1c36688eb12361ae41ea88e7046208cc132859d0fa6042c2c085d30f99042e21a8437050e15f456c85d112be171c3098357040a14c206fc435086e0fc4109810b10561c343c4874d1052157455a86c70d9a1b3c48d85ff0d7216dc343859d104e17e4242858109ee21fc4af85f10c1e116c3888213016e037c0788247049608b40d18155033512163a68789086a10dc143857d0ba212122fcc21304ce25e2242c7890e1a25dc53f8820821703042f5810b07e203042f58ab100cb030421a84370426157407186c700ca246c24282328bd7022c043808508b603942f58684821710dc21a82871562038e06082130aba2ad436386cf11d6246c2f688d1046605ac05c80350066038a024c04d00921f5c3bc877b0e021cfc3e383990b0615fc144828709da16743e984f509de1f442e887cf0bee11ac08587c90cca19c41d6889d14a20f9a024c04d0092160c2bf8289050e13b42fc882b0f161c3c3c4874d10521674413882509ea13bc2ad85d11046244c2fb846b021517e62fc87a3135726ac52745f98afe13b42c18287051214ac438872b0f4a1da42ce886b09ea13bc43285d110ba17dc235810b0cca19c444e8a51152a20e2085c2130c521a1422a814b0212099c08588850492067c25d452b8b060a1c1448ab51162157436386cf12361a1c468852b08aa114c3b6814b0b3a17e43b2839b0b8d0126218804910391c4611981751041012602680490e222b7604580870f46274e4d5845a809301244aacadf0116021c4e9471188620fc441c87110ea2065e4aa819680932b7c56e804895bf244c2ae8ab095bb10c441c88b18aba22c44734a5f8b3a1c9a024c68508622b74024804f10721d4452f4add850e10c421a843710761c443a88adb8b3a174456d883694eb257c53a4adb92be17dc53a4a6389ee298a56cc289050e21fa56bc37306f60c62372c4d10dc901360df804d0dd2244c2ac87ec809b06fc3f6804d0fe21df43a187030aba1b1c367891311fa1a1c5688a0f15ab160c14382890ad2159422980bf04d60d544474acd959a1fb2569c77f0022005400986bc95a310c43f04acd8aba1b1c36286cf11fa1b8c34385690aca02fc135826d159a2b3e49387e0959b1df43a1870305120a1c43f85c7099e1f92526ca4f017e11542e8811114992b2e06288469593208c277882683cb07940d148c1918208c2560c0130d112a7600986ca94bb297406341bf809a2b0454e415382a606fc0d14ac786f62b161f583e30142034a561c8fd13952b06453804c957f025c1dc83e6957b171c05f887e957705ac0d140218046008430d80e281bb03740ce48a793961b7430e89130e6e229a52fc2870512297a508c039006a28443b44ab993f629ac0b5888a813b0ee404e83e694bf1574363891b14d6171c43f843514bd055e0ab818a956f084c53582310b5e02642fa80f094bf1ba434285f914be21fa55ac8c114d5297e1b98a5e955f049c22a4aad93961b7430e873710ad2a9e0618234913b0ecc44e490b8882242a552c37b07c5232622088c912692a763ea80c5922a272a05fc43515390136062804d017d0a0e20a85710aea0efc1418a149547257c2294a5388d6128a16cc7eb09de1f9a05fca530fdd02e62e8887f017229544b440b9817e02e44bb82d90b492a7e23184610b49294e3bf870502561fa2190c43115290136190804d14a61f5a54dc97114ab0ec41d985a494a721c439687a70eda1574363877510a929461448a5292ab1574363891b14d6239c36786870d8a1b8c0b58485154a0a24143857d0a5516fe1d6883a809b0c8402680c4879b030c05d89770b9216842e18183008a066a026c04d079916ae1d6883c879b1eb43998a9b12aa2214434439988621f22026c21307e22954551804d0aba1b1c36686c50d9e246c2db86e30d0e233c4738a6b046603041e687950eb2065c14482870a5610d42e885bf0bee184c4bb814b08b60e641cd8045040e0672295ca9f1565065e109855d0d8e246c11980c1017629ac47388cf0d9e1a1c36286e30d9a16dc2ff85810b0610dc21a8aa90b56174443f85bf0bee184c4bb85f1029603c422d824b07320e6c0aa8045040e065a1e6c2131236233c06a8775006600dc0cd40d5810a02240ce404d955a0a2414387a50e562a8c1e68ab10afe013427a895910d5013655183cd156215fc429872904260fc4557861f0c32188445485b7128a23c42f68687009a0eb41f18a510bad013631287a30ed221fc2f8806d0d5e181c2e885f713ba1ca41098ab5009a012c13280d507620ecc07885a90342092206ac5d708c6117c0c584fd04060662026c5d10cb616fc55380d51556114c0268045073e) (ReplayFast.packedGroup 6 0x1ae3ea8847091221ac374861d14d61da439486ed0d0e19c430486e7042620e41da83e70c560f8c06682c1021601ac100871702d606040cc410b8dda1a1c4cc40ed81b2282c38b40eb91ea00ca032c0330dd2244c03280df8aba21c2032c03311ea1efc026803311ea1bb434386eb0d721ba430e86e70b3a21ac3ea83bf082a1b641f885ff00ca217427780de80cb1f541df84150db20fc42ff823f00ca037e4358a6b0bf21e8c3b487a50e52084c07680ea80cb1e941df84150db2019406f40eb81d62a64261857704c623dc123834b156d037e06f886481db019c4cc40658f4a0efc20a86d909da019443240eb850e266206fc415077e10240d0833d095e037a06ec21f009f11cc2ab404b95262a24131897a809303ac1fb403380920f2c026823f009615fc27680330faa21c4394872b0f4a1da43d1859d10d613bc432885d08d60374078884710720ed40cb858305120a1c2bf84f50b9617ec0a583b515b218e42ef8213029e042c027826502e208d4063800501da2afc199866f0c4e0ff20cbc2130212099c075888507ee12ec33e819f0bba09220a7c3b505120a1c2e585fb032e1a1434186710c4e0fdc1f380ed14a103c623583bf082a06842ab8221043e03c439e40dd847e15fc026859d10d613bc42e88650f4a1cac3ea84ed029e0684423886b0f46084c41c83b50496079c0b8820314d6187c30c810b0b6e251406e83e68497084c0a4810b0bf1079e41c83b50b061da43d1857f10d613d456c84ef0e520a1c144895f0b8e266434286830c9a19c42a7862707c60fcc16088c7069e0c6a0d0c46b077e10542ab84090442087c1a2873c829f1674224806588d60efc20a85570442087c39e83450982074c20781b90346064c3a286f88067012c019806510761e9c3b68583050e0a242bf855d0d8e1b14367891b128a1a1c0a78455029617dc2f18ac70ba1019601987d7009a167c39687a70eda012c024855d156a1b1c36686cf1236193c34385f900ca079c42481a1049620ea0d0c57f0b06010c53881a083cf1f5c2ae86c7123617e455a868f0e5a1e9c3b68583050e0a242bf81e70f521cbc2768867077e11ac2ab8221043e1cf41a28409082e1daa032c44900661f5c2ae86c7123617e43478ab500961cb43d3876d0b060a1c144857f009201940f3c85f15022152032c4ed10ce0efc397846b0b66155c110821f0da60d143b381a3081d00ce025804900660192078c763068a1144071c13d081d0196026859d0fa61f442bf84ef0f9e11ac3bc84ed042608fc2ae86c70d8a1a3c4a2806501c61f2c0f383ab0c561f2423480f083cf1f442bf84ef0f9e11ac3bc85570442087c34482b50f9203c636786870d8a25142c1857f09ea13bc14483b5146e0f8a071c3bf082a10244828557068a02bc10f868880cb1674224846b077e10542ab8221043e1a241a284b9081e13040e987cd0986068c0dc870b03261d12019c04b009a00cc071804d009600cc2c180f1050e0a242ae86c70d8a1b3c48d89450d0e053c52780650b9617ec55940658afe0dec48e814b0bee178c5628064806700cc07881e6845b064c25141e78aba1b3c34386c5128a1b1c48d85830afe084c03281e706f624741f580d9046605d42ce885083cf15743678687149e1574363891b0bf223443478ab5050e0a240f340338aba1b1c48d85f911a21b3c34386cd0b6e2ad42c1822d006600dc0cd81750eb111a616083e281c7038c2ad86c70d9e246c34388d114d6293c295424b8aba1b3c3438a4f0d8a251436386271236160c144857f04260ed431583e308d2118424588c6845b293c14382891545079e03686af0b3a214453784fc8347046405480c883432b5c52b414f8b060a1c14482130909012e218804b1071037e47b857680972a3421887c90096157436386cf0bda1b342db8049156a037c2c08a430bfe10941098415120a039c125824704c615dc0a78087010a039411680d4829f079c2128415077e102448286d9086210d421b87510f1e21fc307883503460d14442814f01f21b6a078c59d0ec9037e55a855d0d8e246c2fc88d10d9a1ae421a842b009a15f406f80f10eaa2b642ce85c7108a29fc41f40f18bf2234420a83bf0db215f421884350ea21e3c56c859d0b8e20dc1a5839b11ee25ec296404b8092013452184311076037c2128415120a039c02540df8116021c4e9404b88621f2421887510aba1b1c48d88d10d9e1a1c2ff8ab5086210d421b821300961604123824b04ce079c56d40658b3a20da025c431086a10dc1438ad90b9617ec30782130b3a20dc53a826713f62aec12440498426013402480650b0615fc144828700961f5c3bc873f0f961f543e383af0b3a1f4c27a8ad90c7225ac0d0404b8b060a1c14480df01e2160c2dd804a81bf037c41588290b3a209c2ad86c70d9e246c3438a6b0e9a1e24386852b8b060a1c144857f09ea172c2fd8213032e121652682670461037e2c18287051215fc10980df10e2211c3b487a30b3a21ac27a8ad90c7206861d78a4b0d0a1a0c332854f0c4e0f3c1f982bd13b5037e2ae852b0d9e1a1c5274065885610dc21a87150eaa1e443e58849103e211c0328ab50aba22c406f86cf050e1a1c2e585fb0b3a052c422895f08b5065e0a5895f08b1042e2bf84ef0b060a2430c8621128a175c34383e308b20b041ce88c681c7)))) (q (q (ReplayFast.packedGroup 6 0x1af434487a702ea1bdc3788a4d145219542478581030a18ca32ac4ef0ca928a638d800f001a002c0e6863d046e1b4c0608a288cab1bdc37884fb10fe195438d817511b60d5c00f8a6f09aa294613880bd046d29362bd80b88883110449a4a2980561b5245dc3b5145117ae0ba85eb0a9622ea525c2d708c2120a524c6f1003e085c10a85a0946f002c006800f0da6098c13a85730b3202e2514c43b07cd287e21d858293370ed421383e6917b003445e899a94231024505c38d097127ce28c84450b29276e09381290b05274e2ca85370b2126de06b823c933707ec0ca4999842e18aa48ec59b123925f61bc848c917b147445e4979836a0a8c130497191421b024a3c4610b5124c622f86a2914f08c42b34899899e1592444c09901dd11a61378468805f266c1f4402b805e00ac384c4150c5b0efc1ef42738856160c1fb828501ce096a0f8c433155d06fe2d7862d04e50516149805b84f60962024c8890d9e1a1c007800d00161b2c35e821d0e12229c0df805b009216644e882971262109422a81450d1207c4159826315261c6a0f8c1f1041d0126005800f001a012444486c50dc61ccc44c857e809313b410e8709114e158c0248931914e24a62cc891d852e163a144c289145123b627a84350afd231e2cc8572914f003c006800b114e1b4a45ec51f010122c6134856a837f003c006800b037e22c42ce86d29163003c006800b114f1b2c2ac86c711fa15a410e870904d21c123b5c343010108e60da84ba837f06fc399876b0472163a23bc8eb0c5611dc1e741bf911206fc36247238292116a0dfc00f001a002c45386d30e46003c006800b0af6287c38481bf0d79229e371800f001a002c365855d0d8e1b3c48988fd0d0e15942b481cd0e36133c45888bd114e15fa45ec6e30dee1bc400f857d03da115405f8a0f024e223a458c583114f003c006800b113310c436d4889801e003400587b18ab21b2a3d3c17513211e460a1813d04b91dd623084630b4117ae0ba85ea8edb274439945eb85c222ec11985490bd51c8e26b87228ed7140c391415782ae269a3b3c4c500391d9644e817702de030c3a1c2e305ba222a397c5d70dad1cae1c2840e8e2f25142eb83e907ce085c10a82b706f21ec2388c2ff06022202385c3af12e11c0607d840e8df3096c0e882608dd714b446f855a8db327c430e84810d63152c1174697869e0b9233ec463042a153a326c16f111118f613784d10acd188623182150c55187e45e84c513e613bc31e857f06f2188401c85810c3e04cc22f84c5011216c4324887d06f20adc21883028c7b13144a3462189de13144c284c513e5187e27784c503d2078449486970a5d183e23786c08c13004c00a803c8bff10fc49a45fb8a0212722fcc3af07ed17de1068544833f17340cf45f18ab60eb444c45eb91da0f4a044c08b01110a1e14385e589ee160206ac0d502ea1e522f1c039006a0fa20cec19d0bbf066c0ef82068bbb014432f42678426099c55345d3891609b44bb85bb89961592136c26d0ad114c631f85c88a571a145078a7112ed122e1358469899a159a0abc9b70ac902e6024804b159a1fc2026c6b109f9012602587ef0fe2013402484690fd9012602587ed0fde01243ef87f1009a157436386c511d6251437180b9159e16743f58ad1050e0a243be87430afe13bc27a89dd0bca1f841d68ac5079e0adc46340b980961fb43f780490fbe1fc402687ef0b3a1fac56887c30aba1b3c34386c50dc61b342db86c711d61a3c3be87430e06160c2bf8289050e13bc27a89dd0c0a1f940ab80b902da118c22985270901055e10184c902e606640ab84808093012c3f680490fe20134234c59d08d21faa242c2c701e30d6c177404980961fb42ac804b009a16743f587f10d8e1b1436786270dc61a1c2428ad10fe21df43a18705047e160c2bf8289050e13b427784f50fd21f9c07884550fc6275c3f083b500911216025804d0f861f942ce87eb07961df43a187030fe22b4436786870d8a1b8c05f86c70d1e160c2bf845308aa2b641cd8527029218f42e38173143511a656889ac87fb102c0d183de809700cc3ec8aad00661f643d587710e6221cc025882d0aba1b1c3ba885685f30e6c1ab852c809700cc43a804d0b3a012a076c2f90495012e01988750fb221cc07682b510ae012c20a8a4281db00cc3e080330fb221cc437855b0d8e246c36786870d1e1b1443a87710e62084c42b8175046602d41fe884b01da20f2025c55b0d8e246c1098175046602d4347804a81db02dc4a28213076a0f8c2eb83e708c2118c22f80ec87fb0efc20a804b92fa012a052c13101490c6e265852c846324c411842b5877e290a125c3b707c502260448532840310c441b41e7939626dc22941a18116257a0cfc6a509a5065e262883083030eb41f14171873a13bc296414f873a14ca075c6f3081d038e162831f05dd019607184088067019401988a70fa9019606280338066019447a87d5105220e43d187690e521b9c1d68a8710a501ae1e382210aad0196032843101d620e2032c03300ca03ac03588708297117c429406b80d61efa085c45508a604940a5839b149101ae42387d5009a1674035885d04261ba430e85f914d621ac277886b0f461da439486eb0d721ba433886e710720ed41f3862b019a119c232810b0b4208044bb839b0a65) (ReplayFast.packedGroup 6 0x156436388fd0c7a1b144a286cd0d3a246c2388675012a02442a8845d07be02d405480a7009224142dc878f076a18ac1098783113223f42a9845d076a221424883e302fe10ec11e82a10f59221639a80830dea0bfc2d08a2b12ed21f622e873501061bd4246848f0f1e0ed421c82ff01b629cc3bd47b18f2e1e942ac86c70d1e117416a876f89061d960ba877a82b31bd404185c90e6a05640c185a88c1b23f451541598e6a020c37a85c912ee16a43068215034a0562048c9c301221e9426189ba81231d943d0809301221e7c281859b0a891db608885dd8bba0e7a3b5c65d073d1d963cb875b93821e923a9c4c510f91cf634d848c846f098c11b473385960bca395c9a30afd1c9e081840e8e3f024c04889c48bf30b2c1774155842a05522f2c39f08b11106218873501061bd42ac86c70d8a1b3c48988fd0dc61a1c5078565130e110449384d1099e13ec0f8888e8b97120c2a5823281e321dc07844d3836e12fa1bdc4310afe0f8c1bd830488f307842f241cb839608ac028862b0d4e11e426943bd87760ef204cc62707e617e42c18377025a026408681ed0b96277443f85f50b522a7c07782190c5518c6134826f051618c44bb471b94e2114c22a83950226223a38bc5990e27147c5004705804e009424346ad877e1cac48246098eee004c00a80110d59092e15b824a8017002c30446fd8016230a37bc00b142904ae005812a87bb002c1ee428380160a0a378c00b0edd1a4e0058a1880ef002c03b467b80161d4a2d9c00b0b6501d60058074807b002c01e4079801601e201fc00b007d010600580408cab002c39e464d80162832273c00b09cd18de0058a308c5f002c4b045eb8016245a270c00b09c116b600588f68adf002c4ac44dd80162252031c00b00c50c26005888484831d944ca419b8d961a2c2aa819b04820c2436084dd05de14a61f783d8883f10ec2bf43098aaa066c12084c30d7a0c241ec82d50aba1b1c3478a890d110c2612086bd0aaa066c26182110ab21b1c347891b06120f7c05a823302ea1a22184c00b0aa600fc02082d5064a11fc24f8930850f03241ef419b8016090433a856d0ade107c0cd42418db6002c3658241003a09d42ac86cf0d0e1b144a286e3082a19ec33a8a0d037a00c401d8637084e1d6c4cd845508a60494356814912be08744e8867f050e1b0a13ac571055e15da120c00b0cea1382101c11b020907fe17089e2833728bc36041738862114a0b6c2e305ba1932094c415077e15dc51083de81c30614554848e81b7033c1f3812901c101660b9816d111501260b78215046500ae4a483d2803f03042f5400f88d6145c11c400b8dfa002c382400d8a26163a005c00f001a002c34986d5003e036c36e871b02ee003c006800b0d961a242b086c70d9a246c2db8a6b0cfe00ac31e86d280570a3c0248059001600ac13d8677020e04e409a823d02fe06640ff820314be0aca06dc00f001a002c48987b0810304e406b401f8016003c006871b0a521c7c37b86f1003e1b2c34481750ac21b1c36686c50d1e246c31385b70dc6020411b822f13f602f42a5854d0cfe120424184c306ae25dc5248a4b0d7e090426286c10e4e11ac28084a5093a1c4c0bf871701b6066a120c00d001e002c369827b0ca90206007800d00161b2c38d86890ac21b1c48d81750d261b54294871f0092020411980bd016e09041d589708483003c006800b0d961a242b086c50dc61b1c313868f06120904261862b0e361bc400f846308c216b43178a368483002c007800d0da600ac33d871b02ea1bdc378801f1512120423184610b5a16a431785c904ea0d3c1fd83f3048210943898a1f0ed90c26007800d00161b2c38d86890ac21b1c313891b11fa1a3c0ba85290e3e1bdc378801f0e6e19fc14783090902118c230889911150c26005800f001a1c6c39b867f04c6012426184c50e4e1b0412d82590a0211ac07381b509720cc41fd867b02021daa040c263001e003400586cb0e361a242b086c50dc61b1c313891b0d1e05d4294871f00921bdc00f854b0a9a084c24084830cfe130c1ab828f0caa131413887270d82096c12c89770a0211ac07381b51492292c15c86bf07f61d7c33d83090202020232ac00d001e002c02486d30caa15cc33d859904e61cca349c71b001e003400580c10d961a240ba85610d8e23ac48d892f046517ae17086930bd5227e17e870f876a109c1f14529801e003400585290db51956007800d00161b4c015870f018208cc2a6896a8a63166c44f45298e36003c006800b0d96117c35e86890f4e05d42ac86c70d8a2514366869d0b6e1ab429887330a52195433d4529852e1c6c007800d001614a422389d10b221b4c2cd87668a530a5c007800d00161a2438d845f0092035c11e817f117a123c0cc858f0a52166c3934655852e1c6c22f83b50c4218ac10b842707ce033c24480490dee1bc4006801f07ce0f8c0658711047a07740ca45318e36003c006800b0d96156436289450dc61b1c35e86ad0dee1bc400f84310b0615fc0f685310cf60ed445d862107c6033c06687108a631c6c007800d00161b2c2ac86c50dc61af4356868902ea117c3d386c7088210c434788db06ae1b3c2f689450d9a1a7448d88fd0dee007c32a8a29019e276c50983eb152a038417f82e5017a14c232ac71b001e003400586cb08be)) (q (ReplayFast.packedGroup 6 0x26541f185650ad205cc1718115060213442ee476581721f6a3b1c61f0fd51d6e05180ee86ef1b8c2fe85830afe0fcc0f6837712c91cd61ae83488e3f109c22947118e5e159237ac7fb02ea1f12368c4110812047408246a9900213143fd4697815a0412005c04b0022002a33ac45f08fd0dfe1bf835905e9198e4b18411081204741b284228c63012c009801500221b4a301c32b065a0d8417945df898612e422641fb83f604a602581288b8b131441a8503106d158601f803d047913ae025811900c5042e527810a89a709c43184059804a01620b6c02502d9126601c8710806715ec0194497806e29ca24ac08713ad108638e8a7885870b0c52343ef871a1d8a1f0c46f0ee50f7623984d2865f144c529432785721a5a164c21d112107e60258013002200543514081815a02020e5c04b002200540098654828f012c0fc412980260f72049c82b10ea0c8441d40918446155a046c42b08a5020e05b82328097012c3cb407384d2229a038c435126901be134856680af08942ab405582be155a029c1b70975012e02588a90d9a273a025c0530f36117c02587ad00aa1e8402b859b00961eb438f848080af01c403780730395015602a875b0f5101563d2807300e201bc569805709da015202bc0570796014c3cd85590d9a1a7435c845f1116123453f8083136a11fc296852f02a20adc1ce81df05ca18ec30181888107012c09487ac80af0154276804b0f5a108446a80530f361564366869d08be123417b878b012602344b7847f0f0e0b541644055809624a43d6405380aa1e1c0298091028e020c02b8326810701543c380910932020a193c093011a0b261f6832680af015c1798963059226c43cf4147892e12540a3409180a601543c3804b0f5a27540488093011a015c24d830707da0bcc19740538f3e01543c384890b8a014c1f0801907820bac14343e180961eb428980550f0e0244039805711b222841df83c3068e19d4260815d010501563d2805500961eb42cc83e080ab0c4c2ef84ad0bbe1e843d484c500aa015c275839d0626024403985610d9a1ae429684ed09360fbc3cf45df8bbe012c2cd87ac8bbf012c3d683e187c21e7a1f7c4b9059a0c320a8c46302a212021f0c2970019020e02587ad0f4a156c3628945028e0c1c04188d901960a5c11e41478122012c3b287ac8107024418388d90cc60bdc1f4878e8097273c36685b70d8e246c039807100de2b4c3d280830dea1ddc3bd8175009615242a687a711c608bc11989a9039a0d5c15d8263017a01442e688950c82185c3d482e5098a010c2ef88a28097051c3cd807300e201bc569877b02ea1e944e786c711fa1a3c39a80830dea012c3d48a2b0c7a226431085c907c2152c10b87a70b52131452587a10d521e1a1f0c6f5010601cc038806f15a61ddc4e786c711fa012c3d4863d14561dec44c85c90c4205d448d8735046618ac05b89468097051c2e287a500e601c40378ad30af6012c3c1877b02ea1ddc4e786c5128a1b8c363891b0d1e1cd437a827b0da208cc4d480b5016e1e2c44a85770f4e2a441f08461153e19143c783ef06260dea368c7a500e601c40378ad30af6012c3c1827b0ef6152c44a87a6828f01cc038806f15a615ec02587830ef6273c363868f136a130c0a387a90842056613d8576828f05644e786c70d1e01cc038806f15a61dec4da817511b60d5c22f87770d9e1a1c366869d11fa1cd404186f5145618f430f86210c5625dc02882170b42197c15b8a4b091a13e4537839f028e10dc22c4159939e1b1c347807300e201bc569877b136a05d446d83570d9a16dc34e877708be03842bd804b12361b442a682bb045e08cc0e680bd016e0562456c4fb0b0207a44454895884225ea445c45f091d2216264897690fb135c2b847b1876a10ec4b6477f8a4612ea3b7c58302620f9a3b2c9d509451cae1d689e28c8f0fcc2b28331098612e2259c3c50aad11061be8aa4879b2514371890a87530f1c456437186e20df42964311868a1022048c091133d0b3e17088e28483051c22a41298842235206dc2cf062102463c781290efe02443d48421098615dc13187a50ab21b1c48d80db13f6260a06dc7970f4a036c3c585590d8e23ac23e899682531e5c3d285590d8e23ac347845d08fe22dc3c7877f01b61e2c3cb873501061bd412040db8f4a1e5c22e807100de01cc06d82d515a6156c363868f0edd036e037807100e604a42dc80910f5210842a883df0f2e1e7c23984710cea2b4c3bb87a5016a11ac3cd85590d8e246c02486cf0bda1b144a286cd0d3a025439a80830dea0f343c783b501b6109c1f1871108820ea443e84fb0f5911063d285590d8a1b8c04887a90f421cac32343cd825201bc039844a825302443d484210aa20f7c3cf847308e219d43d2807300e201bc56985590d8e246c054840f096604a42bb82131305024604883cd091217121e6c79b0f2e1e943c784410ab21eb436388fd0aca13143d0859b0e3d072e3b28ad281231e94038806f00e61e5c3cf846b08e611c43cd86750ab2025436388fd15a602443c588990f1e1e942ac86c711d6265406087a50ab21b1c47588fd0c7a265406183ad0d9a16dc39a80830dea072c17082dd02da0f343bd41cb81861a3c22e80830dea11fc24184c503950246039807100de2b4c3cf84730f621e943cb846b0f36) (q (ReplayFast.packedGroup 6 0x95c25f40f194f205a412a8a49145e0efc540878b00320044356838d015227fc078478b82d209545248a2f150e0efc3c582eb0cf52a364a688888f171214207810500be01742fc878a950f05a412a8a49145e29e41df8883002a0044345814700820cbc0fc845f05aa1b2c3c1c0150022238c344817515a503c6078878305dd2a061df84090816121405489fe94f305a412a8a49145e0efc03f81fd035203c419283db0152241415384509443214c439887114422172524c963140206a43a08a4908120fbc1c687330f0701843c1474192c61d0400a840f05e61544030878a835307f40d4878294eb1b2c4a686c294e70ea4514840894bf00441c2872694631c9c36044b3843a12ca393c3c70e4d286642c84ef10c523de47b880493b3200c43980330fd923de01987ee8df723dc3fb402180421bea4b8ca190fd1234605c88068e0f2344383425593b20efc4b8816912d2040c514840904aa0a841df8557059619ea514c9ed058e01e237ac6f50fb525c651889d9050a25c45144a47858a0c32518c9d902d225a409d8a31088a0a9c5234a3586460d841c54a3193b228a64b4813b01520efc204835b058e28a250ac11703b527660b489d9142a28c44b1828512e20ea420483c50d8128c64b18a0114be291a50ac9d912c605a4518840f0206095451a807693b305a450a896314020a144ec8a730e8229244b8840894e7258c207840d078a0f1c33d49d992c6297c3a089d894bf11142048a49878a0f1c03c49d993b2291a3a0c01500221d041794a47802a28de00886c0942b05a451b40a98152285251bca31054e01ec03f896308a2102251ac2cb0aad28c61e283c700ed288630f886a92f70c8c1b0817a82d328844bd8169145e2362510c97b02d228bc5108012945f050c09d8904945b159c3fd82690fc928865168473144128b603d8169077e006c00b8969020a285402f8a2993fe0bba4eac1b102cd245e15182a5002505a648b897b00360b544b182f1063e27540b44a23889a219a4eac14311b105a61ee8223081a102408082570aa2004c0a381fd02ce0f840b489d48403160c2c0820109de267a510c1fd03ea12ea48bc97b00360bcc4b18a0100be005c082840d122e1142500c1430276103248bc2a9122d25ee147897b14020c9403e83bf002e1ab450a83da943300cc3ff4a1582320412506c0b91009280603e828f12f6006c00b82ef00be041435649ff864a0f6a02ac055094500ae015855893fb02e43ff49fb8fee0eb43fa497b851e01f44b1801700360bcc02f810513b2018414282d5081a0e343c1897a93b311142064971884a25c24ebc983055b120c3f481750fa10aae15682ab0a8927564c1884f11c621924e7c87313c620b24e2c7f110e61f6442b89c382ea238a4d8ca8d10e9268e2188830933f10c44194201840221ba4c3c2fd1069260e4fe884e92f720d443285590d8e1b1447586e3124e265c416497190d2160c37489130ab22192048c46f012109fe13f806292df04fc09c826091af235c4454311878a0c424afc01312bd25a61df86ad13da103a460c3df016a23022f7c21b0bad044608884948337088410f819a81df17bc0774961802a1b024acc95912c12596147825a92c3050c1c681fd12bf004400a86c292b30e340a181fd0025252628b85150015180630085c88db7005400880130db5251e25e84b902ca06e2017c3ad005e156229ec53d0a76076a498c3af12d11e4e3c9840a92530efc4828793881203ec19e80628b8b09f4516458d854e1dea0cbc4c50ac905160cb814501721fda0cbc9150b1a065c41b458d8f2620ec1e183c10db615442cd85650986171414c829b0026143c2c68385097220d22e2c59b0b1e171441841978f2620ec0cb8564922f0a9c009490b8366004a3c9c1450fee23dc41e85990f2523de01987e091b30a740094145828a20c246ac27904ee018a2aac27f04fa018a0a2c1450aba1b14371883d077e20bc1e183c10db615542a88a43119a15fc14284ed0d2620d20a2c8d50aaa23640a2883a91b323542ae86c711fa0f0c1e086db11b220dc262856704c60b2246cc55511b2143c28885c50026159c1528a2291b3154441a84bb0986159246ac3c307821b6c0db88349187154428e85950712128a45ec1ab04b11e86282850700211bf637e847108e61a2237ec4b9097e07dc28287a08097012c37e46f780961bda095c04b02550a0e02582828de3012c378469380961a4a009c04b002500460258010802b012c00a464d80961932273c04b09cd18de02586369153012c4ec462f809618ba2f5c04b0bd5138602584e08b5b012c2d6456f809615ba26ec04b09b9011e025804682fb012c0be40638096018a184c04b061106fe0e681be914f0eb443c489b82ee22dc0e6822e912b012c0948011002a004c02084a09123012c20b841300c52226025801515391eb60258445088e27fa3d4c8f5143d1e962ac86cf0d0e1b1437186c711fa10c41d68987145611544b580bf0b06276c0f684948f43012c00a8ac08f3f047434b479b854609640fb85948f2f050c51a478f8826103a3c5c4bf097207dc0dc47878096004c00880150cfd1e0e25c84bd08e607d40dc434180360d040dd477b8a3e165234bc1390d2d1dde1fd83f3025e22223b9c50f0b191bb6218889b075a1ba437386ed0cca19c447e8687132e) (ReplayFast.packedGroup 6 0x14c61ee84070ea5093e1278553096e1c9c2b044b78aa6101c4f3424f927a0d6c49e8407043a09840d78a78823f1e2c0dc80f1023e0536111814c823f14e43c581b901e20b5408f845d0aa6096412d8797096e040c37e86cb0d7a270c345411f8a721e2c0dc80f10a6210944c7840704b6089433d40b3927a101c3a988cf084a093c13081af036a018c08f86a30166297a351c6cb0d4600744dc86c2849f089412780770efd263e39384b90d961b0c2768918927b103c12884be8ea7088c3a940b3828202ca3c9c447044a040c4bc8a5e8a731e2c0dc80310f2606bc04880f1095209dc12c893d07fe14e40ed478b837200c43c58a8b081e03ec048898f044603c416a84ab14a62a2c20780fb05aa09dc518478b8372263c111803101e21e2c4eb4a5384b206ac518c06305da162a50cca190afd1516288859b0a89275e204840b06b603ec031498f806206e45398a8b14612496080826091e31294529478384fa15da048c031012206e4369c46b0ba91a56237898e812300c40dc85f712d2040c04886c085e3088c23789d5031e004a018c1b902b200c201dc5590d9a1a74247885880630bc41df82f30696258c1e381b905aa00ec1ee803080770bc41df82d50076275c34a88f10c011a263c187d685e306e40ac83bf05e212944b183c703720b5449283dd0d961af434586d3003a1a242ac84c5151e1b1a53cc27900c522f6031878b84ee22f23a9c1b704c100ee3c5883080631b2c36a86890d4601dc345803100761b4c03c807508be15643a986c711c60ec41d988eb11fa01641ea81150ad128b6365807700f201d45164a75915a223a4eac9d50025284625c8a3d0a45282e1df8a3b12d227b403e80a88337066c2ab42478ab21b343278246815b200401987ea807b02b401e49cf8b56273a4c3cab110e516ae2d5882c919f0d0c50842098412076a299c3431415092621887f6848f21644098a61130e0c5a0e3c533038e14b20f2c24903ca091a404c8cf0e051d4e444801313c61b52300c835132e209213ac823103a25b440441798c0205e20dcc1b90ea609d2524c1cb07c2195251ec4b903ee12fa516c8e10cd3004431881f900261a2c334801c928701ec29146a99002272c3f542ef81fe01d20dcc2ef037203c416a84ad09520c7c354862308d628f400684470b0e0cbc25d81f303951aa650680b913b21fec37a86a911c2121a177c2d505de24961df83ab10ca156436388eb079e209243dc87b00dd236e43387ff00de1fa23d0ca230ab21b1c34788fd10ce11fc51645f785aa162a2a8c38713d90bbe0dc82d5124a11742fb41b992860b540dc8551077e0bc44b184a50972140c3d041b985aa29240dc836505de12943d041b98372019424284a514920b543d0c0b910061fec37a88db0ff91d061348248837329244a181b909da141c3d085050026257c36587411502109448c41b99286294c1928a4903722a041ed8a3b06861142485c473121612ea0dcc2f312c6018420484b9097a11cc0dc807f08a106b623981ad097d236e2ad88b311b528ee2048a3b081d294e24284ab0a022692524c9431483140c48e4a3b827a02a24fdc1930479250e4a189fc92b3121417783650811250e07889d30df614442cd858e8f0705d43f74753882a0e9a2a2c20b0a891bee222844714011ab600881048bef155c4ac821f044201dc2dfc075140109361ff824c8b17209441a872b10c916260d784be89670b2c259438f871e00520a1c14312850ffe111811687df111428c8a3a81e30a3c078425383561b02126c253049a076a191c80313961fb20b4c3c500320d140b442ab8b7e20aa0bdc9d910d205ec37d80330e561f7a14ac66512261e0a11dc5590d8e23f443381fd8fd2272c3ff41a993b202e40bdc7f513f6278a09fc7f5105a00cc3ef40f181e2292409f8143080206a40bd8877071a00520bdca4901e204fc20081a9028605ec4488a4107ae100c1ff836505aa0bbc19181fd052a114433d8959047602ca14ac4150286162c22285b3002218c422e868b0ea600720fec143148207f422883ef08ba02e43fd88030dea238a0fec5890b1617da0bdc365074e1ccc00d83ef002904fe52480f106ca038c0bd83230d5a0efc1eb841511220bac14b8295027e0aac0fe8a4114a6004451e84a894a71b2c34585850da529060d6801308e62902155ca3b028e294c25442958556141c282829501721e1a09fc0dd027e04ec03a8221016516164e0801c82f70d942c2817a94930a5c4fe4585877e12142c282ee940300544ffc013146d256610f822100f12496492825791f2288c12b494380fa04ec4f68410924b214c438875310d51e2e410872b10a51e0e2ac8829132e20e2356c3a7078a258c2c2c01902d305a4208425791fa09562b2886682d3047409d810481e31e2c3568a2f01e21e0c4928a5f04aa05a4142825705d61b0c03c84251519095e5178a5f084a0efc142848513fe103c276838d12b2095c00a84bf0d7e117423581f90b0a1ba434d89430db5249614e80f08f071ab451780f104aa05a416a8311075224a403b868b00f206bc3c58925097611743c18888924b1b0c03b8079050a13b449288888f170a8407846ad81e209540b4828512c6280439386ad0f1627fc2c5838d002a109453a49ff897212f42a88257081d1e2e0fe887700ed1ab6204840d0aa2))))) (q (q (q (ReplayFast.packedGroup 6 0x1de43eb85590d8e1b3436286cf1226283c47e852b0d3a1b8c3438565115a24d42688522830710d44d5843509560c4c29281830e9a20ac38685590d8e1b3436286cf12261a3c295869d0dc61a1c50786e5030a24d4291423784da295a0dfc65b073d060e2558313086a117c2ad86c5128a1b1c34789330d9a1a7401b891909f613e43718583046e20ec36286e308be1b3434e80370d8e1a3c49986cf0d0e23f4489852b030606fa298c25b04b203ec29844358ade10d44cf41e1955216040f081e9033110d64d184ab0626149429b86ff0e7e1de43eb85590d8e1b3436286cf11fa14ac34e86e30d0e159445684d1086914de2ac89a30a7212aa21ac435086e174429b8abc88b70e7c22d45398a4a26c43678687010e1b1c34786e50a561b3434e818508be00dc49986cf0d0e23f41898435086e21fc2e885c70a6f196c1cf85690226116a299c4710ddd021e045808708b506160c284fb111514c60d780628a5723f444c4037807200dc248418388be1b1c34781a50dca24cc366869d11fa05d451584830b8e25dc2e482dd0c8a060c54189990b51035606a877c8a4701442e384bf8cbe21fc1cf84b393b61162075c2d5135e03aa11bca95114e0eb4098809f07c601b424c863504320a2a0dfc565141e2b540df85688307001c0c183030921069617184cf08fd05564c18525034a158c3ce87610e42213c3f487d10f4e05d4261855b00621b1c347891b090608dc1ab882505ba16740aa81bd14d613743ff827b0af1055626a86a10d4a173406181550b4608ca11bc4150c5a15dc05a8236894f068c31641a590ce260c2558313034a0f2c3ce8721109e1fa43e887a709a2133c2ad86c70d8a1a3c47e8945055a20d42188a2b00a2092c211c64105c9108632f85e4834b260c3ce87610e42213c42c87e90fa220943d381750ab6134426786c70d9a1b1434788fd123616dc34e82ad0e6e04d607082dd14562a842e685c90c2216a40d28134880313e453743a78d9a1ae44318a610a590d96232848c86bb010c3e042f381f60b2e46a82c7843a259214ac89112090a1e2238445050d0a462cd8a03146d0a1e03b896084fb11143b94253853e2362090c10307521be412d8411112204841ae842284a30efc44882868473004444442098a0e08e20e8c3430a0a12e2048c291012106e6137856883531be44484135842a060c2e740f1867e0052059c3cd084100c607880eb041204d431185950aa214744e9877b006206a405981b8835305ec1d383bf08220404500417b878a00540808410826b00c409a841502f60b540d4417b806204d420a84dd06ca0b544b187330b12162a09ac0eb041200c41b280f102f606e400c83c5058e104408e810500c604d44fe888d11e207440e7852282f700c410480f108020efc4488251080a1be4129855302f5094620083bf01d6082401888910822040c128827d059611ac307427d8b1212da128c401077e03ac0188365094a17e42ea417b835e0a52075c0eb00620d9417984a709ba0b540bd858b111a0744463417b81d6258c018836505e60f1410484a70822106c00c873305aa0944082807d02f628442c5417b81d6258c018836505e6129c12884dd0e6605ec44681d10a5505ee16a817a84a312a4075896300620d9417983c50412129c208810109ba09f44bd80e301e209442b9438f90ba1f54429899d0fd9094629b838f04a1129e075840180620d9417983c50412198a075c031082a22441df820906ca03c416a80eb094e0bac0dc840104a6040c51682230356235412c4401882a2244200855308e61be40818a2c880322440d78589080a09721c7c1a7071d094e20884b30df2089451440eb81d60bac25540eb8062224420b836501e206e446a811701d6096c12c810304a503ae1ff8223044a03ac03c85be822f23540d7814d022e076a14ac891097e101414a41db841a23540ed425d91aa0972104c401041217da200c2090062105425b8209080227f422286fb146a151225bca2310ce26ec432440181e200c42018891052b087437c420984120b2c018840105aa21dc2998a3d09da005425b82948a571d3c2b94295888e10944e7857f052a1ba225bc209006210041658a3d0a6600542238137111a03c4448841503a2073c25b85238b3e0aca25bc209006210041658a3d0a6600544468891039e074409b80f10e9e0aca104c03101e206e4104836505e6100c44884b30df2089436044b3844606ac1304209806203c40dc821d080609840d78891074d03ae46a820900c5024610582b280cb017c075403180620b1c1e2840900620b2c163809100ca02ce2fb82eb095901960598445146a00c41e282c700ca151400a40b3806202cc16382cb012227f21adc7df02ea1f1a128c53d07fe0962104c1a70411093e27e866d0a55047e1d6896c816712cc0184091878a01944678a3d002900c63c58091006206e407882d50a7214c408f824f016612dc393840f00ca1b2c03b807904a2156c25e86c70a461a3c2c385710cd102ce16a893d06b6155429880b30f2628b2127c091023e03c40dc878b0a7214c416a824f096e15dc3938a2c849f024408f80f103721e2c29c853100620b54467824f0e4e284425c85870af228b2127c78b0122047c07881b90a7214c416a84070aee096c1128a2c823f047c07881b90f1614e42988031049d) (ReplayFast.packedGroup 6 0xebc04c42018af6080204cc02301310a2e527828a8d23293c38d408981122a62345c70514351a1618088c8894f1054253405588de015229ec0150a790f5e1eb8a0a8cfb088c4ea4073842601ca291c51b0a4519ee109874082d305a41884669877e1e3a331c4730de112fe2cd84be87130e24186434180fe0d0232fc2130e5e272a325c3b912fd11f623e82348c6b03043dd462f80661f9a30fc0110d15183e43684ef10e917de42884ef10ad17be03e89428bcb01d403c80770a5d173e41d83ad10da206417e839d0c9514c600885308b7f1b742b345a3877e105437b459388121e7c20842ef86220bbc205416d818605b22c5ca7d107115f602f83488af310542794561818e12a219fc2a70b29041603e8019067e0414208412b8b3204aa2aac7e508be1f9a290c07d00f614820e9c34303a514f600880130ece1a2a29bc85b032e2132299c7fb1382200225fc5110532164a255c2a500ea04861e3812081532414316813b0151059e39e86dc81c30d0c0b340c781c2031c15dc59b052e0aec3d6838f8a22247215dc5930a062192070c4bf01c2213a156c59b12a103862b780c701c212fc2ac86cf0d0e1b144a286cd0d3a1b1c475868f0b36260c29288590f3a1c84412883510ce18040d283ad07a20b8446587d10dca254421284550eda114a070c4bf018e166c1c78867106a213c1e589830a4a15ec255831310b21564363868f0fa21b9436289450d9a1a742db87210f3a1fa415681750f4e183407084cf0b8e0144355864105ca0aec15b88cb09fe1232042c799010a1e12298c013002a1a2a0d4c403035114be35680151315148e151840100ed13ce1df840b01520f7a26dc2a1139912fe52080c6897b0f1429944358d3a1ae4279888b03be14ba0b6c0bb02d90ffe22f88b702da11fa063c0c709510f763c08a5a8457040c03c41db88be26420e8c3090aed06b643789bf10e9059e0e9824c826b08ac24140eb836e059a06ac8370c3e20ea063c56f01a9026e04d80c681ab035446884ab062603543ec887501d6109442b886108be21cc39887ab026a0f2c3f881750f4e156c26784d10d8e1b143478945090620f4125860d144904d611f80d510c204d441640eb8ade0354439887501d6201c2ac86c711fa272c3f84117950617bc2d040eb81aa03ac43483a903a20c4446a86c309b2045a075c0d507ba20b4448841310d209dc26d81af01d6076c0d683ff04bd0f7606a823f10ea218409ac85710e6156436388fd08be1a3c0d286cd0d3a16dc36287f10ee21cc43d5863d0fb227140ba8134835b101408181ad0d8507461d483110d8606dc111814d04be04ec07d863703a10e660fa825a871f1054317887d0ae217ac454811b12d218b218cc68f12362a14315405788ea015a14ac22b0055022e3fb82130fc1021604580850f1a0bf418c41e582de079211bc9db08a908264dd885483a311cc0e880130a0e242a08bc33d07b903ae238834503a208240bd40d581aa276406a8865022e03ac31b4155824e115a08bc56f01aa219406a89d9095603543ea88530fda05544c38237079621c442e845f0f461ca418988d5022e1ba437389f111fa0e3c3728a2b1132014432082e50576153c108828f0a61060e08086f90529055606a87ed10e2214c42e845f0faa1e8c3b4872909560c4c2928829130e05540c183990cca19c434d818510720eb4376832107c6227433e858302621262200c47304461a4a1ccc6850dba1ba451589350afe01442e384fb097d04861128120851701442e3865f05150da627c830109190a2e43f839f1325060e37284d10d2105562678691034903560aa80d50306130c26b863710aa1f942ad86c711fa01bc07587fa830703540c18155095602e43fd855b0d8a1b8c08b80d50ab61b143718155030602e43fd84ab046e10d2126c891125103560c184e102aa035431b80b9049a03ac3fe424d8172130c22f80eb0fb61e9c3e240eb81f609e416340d581d612ac0aa818301aa02e43fe855b0d8a1b8c08b40d5895605540c1823701aa02e43e288d5051e12f208bc57f0b0613b4142811681ab12ac0aa818301d6156429283130d9a1b142db86e301aa15fc2c184ed050a045c50686cd0d3a061422f80370d8e1a3c499828a822f08dc46a8531049a045c0a68553044a24a425c83450cf50a2e363868f0dca14ac36286e3126a1b3c3438913141e148a075c4ab02aa060c11b80eb133d08de26c833d07460bb4209836881d705540c18425046e136c448829509d6238422f80eb0c5908de1cc88f50ab2117c0aa81830d8e1b3434788fd0d3a24cc01b8185086a10042be848d13621b94295895506f204cc0368635046e0a2a200c45f0d9a1a7401b86c70d1e24cc2db88fd0b0202e450680d50fb61b945158437080110d646a843509da160414284bd843a14c221ac8d5084a0934494820d035e2a5c50a424d91aa224421a8117041a093221ac891035e14dc25e4183895610d40c1884d0ade217c38e875d0f320c4c29285590d8e1b14367891311fa1b8c3438a0f0aca15fc2c180bf099e13440f68522830715bc0c1453986de123229bc40504bd09fe29885c504fd060e21a84ab062614940c187190f2a1d6442a85590d8e1b143678913141e23f437186870aca15a42bf893508a6073427d83550a45060e21a84ab062614940c186ff0e7e)) (q (ReplayFast.packedGroup 6 0x69c1df813b081504161268105010a069c07881f50471079e42d87e705061ff2042c0f1010a140c0d38595055202140fe808503ce00c406380f1034e140c13b8417082618dc1c5859b0a7d09de1df831112b213ca09dc13b0b2907f62cd827c83cf03c40d384da83bf13b44f440e18a320d0c45c80e0838f0efc1fe4169873a071c0a7845f11ae29fc24681df12ee0bec2e84085849a079c018827709da05a42ac86c70d9a23f40fe80850fba272c3f940858ab21b3434e84ed07960a6c2ac86cd0c9e021434e8291106e277c42842918ab21b1c47e826d0d9a1a7432786b9073a176c29684c5099620c43f282fd06ca0a4418b429b89da1fdc4ef87fa83fb1a7440c883b13be21520b4c031049a079c13b84ed1022216c3fe885f02d20e740fe86b4820b069c0788031077e220c1a1810508260c3c1d283ee84ef069c4f441e7834e03c41df841503ce0374177424d8536069c078824d058a0a4c13b86f9029a038437642c5882a137c3c1429b834e03c40fac51b13d1079e1df84150af20c444ac41a7888a00c40d387ad03ce21ac06381f483cf069c40b80f10f5a148c40181cb10e210943f6839d03cd0a46245806f0b92131431f82e8850f119435241a781e229040d341cb8b32012a0d3c0f10396055c21285590d8e23f40d38287102a1f743f9806f098a203a143c42501e2072c0ab81a70ab21b1c47e86a90ab21b3c34389a710010a0e03781fd898a21320e5c447088a051e29186ec81e3219407884150476051c07881cb082a27a4276828683970a4c2cd859081e303c40a382ac81e300c40e58031028e0efc204840b03fa03c42798521058903c614983a901f6040407886c10446004c19a88bc848f15444f441fd828e0efc204807f13da0ff20a3c1470062031c223844503ea02a20fdc559116619d20fac5110b36082c1b141b18446004c0d8891704b1074e48a81fc83970b5412341698fce09a442f41578b320a0a0a3c42510ca156437786ce815308ac4ff404f90aa1fbc3d387d68063055c01883bf009e188c0b489590c4602a408ec5130c4611ac44881d30b1a019614d81ca809f055c289846b088a111c01f804f00ca127427240658a2611ac0328345061a0cbc0a381f3001a14ec25d406588d604743a781f50019013e222844707c2055c23585130b6600c41df81fb061a013c00c834500ca18d20fdc4ad03f50a1e511829082af055c36482868523156436386cd11fa1ae42b2886d130a2062143c287082a12da143c3bf02ae10242428031050e0a4427682c581521652148ca23074e156440b886b10e2200c3f6839d04d21ad2143c1570b32168a0abc157088a111c1f086930353166c3894157884a055c2568445088e0f840d4846d061a0a1c2238445146d0a1e28f86e4835312b4223844500620efc27281fb0a2e0b1451d870910ca288c2ac86c711fa236a0abc415144606a440b886b02ae21c20d4c5590d8e23f42b281a790da05ee4d68818809f0efc1c482c5059a28ec3844031809e00c201fc445088e072a018c183088e11141f0803105220efc23685d4806312b41df803f090a05ec22284470062101c523850903f622543a585f900ee040c334417b8dfa256424281a702f500c601f8445088e2a2c24f8a4703f611b40188727050d00fe01f8182834f11b418541838dfa2294150821d0a3a060c376403f807e0efc294403f85261114223849f1122104c20181a904ba154c11281a7045600fa349c22b146d164e2c983490de2017c34b404f877e2284289846b009e148c11280e10caa08ac34944e5888a111c37d4031882610542fc84e5006207ea397c2a713f51c6e040823c8afb084c3ff422b888a111c00a40e1877e111428c834301c21044238822a85a30efc1ef8a3b01920b442be46fb861a07ea28bc6fb059a07ea08ec517098104162088409023a041224ec19308da12721f0c01b00260c3428f83e08dff04a4020832f0d81127e23782230026245c28f849e8dfb0a8c3bd430b8a3a0c2c24d46e5832612822cbc07b00ea089434a44078b2e004a19cc4070672097234ac6e504c118d632a83450e710e1e31a87e882fb07ec0a3817d09390e0e1c383830d29127e24e818f02ba249444a41fb893e07ec24d46fb870e0e0c24d403f861a00fc24f40d581aa20ca37cc6f9020204843a980748df301ec03e86928def0a842c846a98e921aa21ccc7e70fe21fbc3b187e486c31c843b0879d111d0cb638c87590f2a223a12fc39904bd013e111804e86570cb4195836105e914de29b885e8de3104439a840a8ddf1a1c53241d783ae00b2118c2310ad112ae36184ab0dd91b0e2918013122e1b0a376c12900162812372c6f903750d9617f83648d97052422a46a38d1e23ac351447588ea01aa30fc61f0d8614c4291c523044a040c4bc46c382021d4c255461f8546245c15280150c3d12ae03d844709561a4e1a2817a8a47146c0da852308e20d14260465f8b0615fc14284ed08010f760a587ec81ab0354418414b90ba052c401882910720eb442e86930cbe15bc1ee886a8d271a4c41c83ad0cbf197c43843638a8e0d8c2a046bf8a362092356c011002a1ab235ec011002a004c35f46ad80261b521ffc89d07fd1a961db82ff13410f76439898709de0f72351c73b0992171c350c0c307a11a4e0958864899313240bb88b68133) (q (ReplayFast.packedGroup 6 0x74c06340ab8dda087415780aa818f018443340ab82020a9412d40a9860210bc0c0402f807200d40178750810b0b8401540418cd6205a01fc01d03ea20d4016803f00820f7429188648083007425f801d03ea00b400e8061015201040ee833f09da219c43185590d8e1b3447588fd0d7218043ff826d00be0be424580848153007415180a90a221652054c0610a46095a042c433085e0d82030c01d13a1010635f833e807f163400ec447088a00fc3d6801d0c621bb4014c787018a2b4a00ec03f088a111c009822b002200a42b7801c805300fc22284470f5a01840fc80130456004402080290db600b435684250a4a15643628945023e1af425483ed0655018601f822b088e111400880130dfd015e01a85e6807f00fc28d8523005a04ac02b83dd123a025401f80610a4600b402b83dd03ba1094042805f0ab10216212803f005a04ac02b852307ba018428d891d10da1cb440285590d8e246c3f787d714d6156436388eb075a1a843628945152a1b3c34389730215017e1d686c70d8a1b3c48988eb128a1a1c507899503022a542f1845308aa0dbc02f4061807e148c016805707ba04ac03085590d8e23f43ef802d104e148c3fa882b143a01ba030c02d007e148c095882b00ae0f7414c851b084a166c10580c70a82151c261839100c2156202bc02d007e04ac28d852303ba10940d4846b010a1da43d18839105221ac438822d05ee0c8c36e86e10cca19c4343899500ae114c22a8097024a03641cb85e6810b06a401f812b010a025641b883b138220c2042c085007e11ac28d8425045a0bdc2f84085807e11ac0d4802d0256146c29184250e1a1e243a6881d104e20ac3fa85590d8e1b1447e891b128a174c11682f707c6192c3ef87c702d622fa035c3ed008e180a01fc865007e20d2030c6c70d9e23f4343856708b2098c536403f80c20774212803f0ec221642ac86c70d8a1b3c47589450d0e265454a818108aa0364180812502210186432855903521b1c47e87171446095202fc12501b2125202bc3ad07c900fe412802d805a290401f82ad005900fe223844514020e3c0164031854e063410f823c805b00c401f802d077e015c05489e880af0324018c02d088a00fc22380110a46109404a806105aa021401880d70ab21b1c36686cf11fa246c34e868700be293c02b806b08ba00dc05588510e321f9442a88310f9a09b4109806f04d2132c1438ab8815707ec47180ab0d1205d426287ea81571f5c26287d280af200440280570ff500c622284470022146c01883bf08d622842d980ab07b60c74192849a81af21ac4298871098a038201fc0850062018401f80d705d60b5401683bf01ba28b206bc03105da0bac01683bf023a188c2358513110628bc0be80e3149100fe016806105aa00c4175803f010a036c1df80d701ba01da070c7ed1006214c438885d10f619d206dc447088a148c361861f0f5a07e4318801d00af13140fd403f888e11142358513149200fc32a831f00ad01f642a892d10bd0186078802d00c20efc03e80c90153146400880ff082212d4035407d81520efc016806101b601f408e80c9082a038407884ed020a0bdc25e80dd00e90416082855910a621c442e832308be059a082c6c70d9a23f434e805f091a117c42887fb0e922152078c06113d1038611c80130c6200542c2853081b700b403080a90192105407084aa80fb01f41a186d0819307d401640a9838e018604284450192104c17a80a9005a00c406b851b0b6611ac06d806081af111c22287ad0c621e1c569853d1161032606480a9077e18b451d80f106fe018401840c9805a11ac289803f015200b4289846b077e0f6431688a1147602ac1a2807702be1d12054c447088a051c0164085839600b604280a9005a0efc06489e908ea14842a886d08193032420b8031010a0bb417580a9005a0efc2c689e90a3a14bc3788593028603fc4ad85e481930efc0168409048e021643280a9010a00b40e340a98152104c448802d019227a410e82a108ea148446a80d70f360b2411e81ab032903260168182815300b41df84090752102c07d80c90aa22292042c415047500b6432802d0062161c12b84150ae215d404281d909d100b6016841504ad015e02b895c805b111c222802d015103c61668756815f0d4c229405f83ce217a02ac30705a500b601683bf00aa017c16a8969015e055c3d080a788ba155a02fc019002e0efc31680ab014e1cbc4c44055805a111c01883bf00be0b5417583d712d201dc1ed86f304060c7450b80550aee260c3d0405f888a00c402f82f5005a0efc3168a3b05a20d24166822d00c312a4023832880bf017c17680c8805b111c222802d0151015e236846f00ed00b601683bf00c2015c0188445088e23540d8807705d60bcc0644061805a00c4176806100be0efc02b825081930324316402d8546111c22280310b1e0414016834911aa03c2016c061005a0bc403b822502060abc12f4105877e0bac183846d09460b4c0f9833881e31c9c0d88076810b0efc176835f094e103a018c0850576021440b886b073a069c4298031082a21c426281df13e900c6018808510ba214c22f8105102e21ac1ce824d1006069c07883bf062210244ac883905fa1fb4109813b09da12bc44389df098a1a6434f8871123619443848577062e02d4131847c8277) (ReplayFast.packedGroup 6 0x18a0e1c46b0a02135c25c853f06b216b406a40e98386078c10286130ca6174419980e9085a0fe2126c34500d1091e3b487291101071600e875481cb121c24082df0d621dd407281c512ed090e15e83f303020d3c161837505ce29a418242418ab21b1c475889d13c61a843a1423b801e002a11cc229125d08b61cb842908a506b643985590d8e1a3c24087f102ea1f62035c857035a01aa115c55911be14d2112c30514d20b92089c4630432175a072c113022a0392110c42b1089083e12c80cf853e0a7400540cd819e0334440420b85ee289a0fec60f10bd07ae0f5825f0816103c1c2800a83d7040445741e38a5a14d40e181e30b4d052627a843f123104962138a67133503fe214839308a503be0588988813f0ed421e80cf07cd00de24881eb0919008643287bb0042260c0fe80ef10261564366869d006e1b3c34386c50dc61b1c4898721109e03fc04f8869024a283c0ea820a824b07f407788130ab21b3434e86c50dc6213c04f88690d9e1a1c07f8021130600dc2f686c711fa1c8421b820b029215a408a89530fa103fe0fe802113060bec1ca848d06fa114a077c55903fa00844c186c70d9a1b1436789130d3a1b8c3438037109e027c43481fd00e223f4189872101fe113429284d10f3a03bc4ed81dd022615a2077c8ad00e203bc21b85d10cb6116a077ca0f0bba116204fc02113061c8407f801d108620d42ac8087884e1b1c36286cf11fa25143438569039a189c1da83e713de1154043862b07ee049404f8977048603ba0fec02110b102861da88788043008441a80a110d2083c43240ff899e213a050c0a1123a1132050c835089a142443484ed14722192010c44d0986204c25280210a1607f41d082b10a8500864098021089a0c1c252874b0a1221a4432883509da28e2010c44d1026129401080a101fe1b9400540a18fd2028443281ab8fa21574363891b109e1cdc3ff40a1889a12944c6829f0355008617b88350fa221942ae86c50d9e244c4a285ed0d0e1c3c0108843003a21a421885f1141e0fac1f1884f149e00d40508549076e1344267805900a2108c471420f8862157436286cf12261b8c3438a4f141e29c405f855d0d8a1b8c2bf80db0b06244c2268525041e04c4509884f09a21c84127420f909e13441b0420b89a21e740ee88588407110c3b741fd894a0e8429f41f98b3614244e4403d807a04e400b403d807a04e400c40a58dc6160c06d85d1025a02920fac93509f225f20f8c55911fe28aa0f6c16f0905079e27c88dc83bf109c2de889e839f05bc0e7862083bb14ac53a41d9886e08da0eac4370481074e10b80bb0465073e2a4854d0631047e54f848108fe05bc08f41c7862a0f3a0d8c39d10d9048622f8120835703f42cb41a98a262692083c3c1035103de10f810680eb03dc03a40fd81fa01d2081c10300e902c6058807483530f0c03a4107844201d200cc019020d005e00b8106834f01fc03d806f03e9061e0c3884a831b1f8c01987f8830f211442081711019060e21587ca82fb10ac3da40f981f201d2095c3ad079901a6111812a80bf1b1402f86e301b5019e033806909f905e621889970cc223ac33286e30d061b742c180db14e215a40f884d282d7243c11741678e16209a0afc7c504261f0a0abc80704261fc206bc0d70b2105462ac85b51281051e09d858e82871f841b68431003a1fc209dc38d00dd04ae112807482531414283800a824313c429c852c823f169416d85c6823b12ec260835f068d045e34788eb07fd044625887908217119453b410590ae10ac41f40798e0a1c6203bc3c7078a01d603a807900ee002a07fc50d0a16002a078c46b0bf5007e3d987c91016207400f883081c7073c1074049875e1c42001c16f00060124117811514b903862d28a55056e0f4a06dc57f03da160a06bc2a9001500a61ec83db06ce13aa00ac3810655004e37185fd04e5004605783ce8017005400880130052257c005812901ae293433f40d7851e27da014c2390026005400880290daa156436388eb003a16e4569870b0c1100a606b86310dda00a411c40d78396280206ac59d147d026604c857e818f00744228a41108502ae36c85be812b16ac00e8065812a019440e409580ca224a044c4c71109020e0ba84c50db101ce0a0806e800b16c432483ad152a0f8c2f38005060901be225801d08a101ae2ac887280cb0ebc1d6882e80c3035441e4041842e020a01fc80300e61fb201dc041105100be0ea81d9056500b641588271382208200ec01d005a00ec055802f13d60f72017c03b005e0a5c4f9402f80c202ac01d802d007e00740328297139a165427680950ab21b1c34788fd0d9a1ae434e853700de00bc36786870d8a2514475856106ca24241d680c9015201ac4cb826d010e272c2b4856504d614f41ab85c712ee048c43f87e508be222c0c3811680d71564366869d10aa01f42e782f7018e01aa037c70d0f121d3441587f50d5a2084413826d0246222c53f848b098a24440a8806f011205e2064c53310090196311851308d60192063c9e5097902ae01d803f003a02ac15089f30df21bb2055c03b007e0074150821d13e6171413f86ed09ba0cf4080840c80772194030823b015600744a8859b052e165429080610242031c0bf84ed130600ea063c21d052e26da055c03f003a25444f4851d0156)))) (q (q (ReplayFast.packedGroup 6 0xa5c41f80dd1092006c0b185950a06211426281bc82c720fc0cd884101ba212442587e3108e156c36286e300e21b3434e86c711fa1c5431e8ac314561fe40ee84370cbd03760e58163056a03720b1c7470396066c36286e302c613844224163909626cc420401b803605343a9813d023b046c00b401b8036066c3fc811d02c608840e5884882c70e342f7844e823b140c224401b88e6100400d8385097211240e584c30ff2211c42488b10fc5006e239801b023a05740b181b30016050411e419b83aa211c425819b050a157436286e303d7290c2c1419b88e6006c10f895b0196066c42482210ff210040db81ea8337211c0cd83ab028a0ad448f40e5827a03920eac84704461fe40fc8845041e07544244223841e2124110c8470aba1b1c56187e2841f0a5c2cc82d283f705040a341eb92de25220f1c13102662a52026c2510099034610e820f01a209820e0c1b5035e070400583370682078a0f3c4cf03dd076622f81f503b907564e0883e837f2b2c3fc41bd9376211a0d6c0d104b10626233826a830f1b144a286cd0d7211041b88a090dd5060e41f801d10ad03ae11180ea817f1b3c3438171017e0aa20bec45f125600dc0c44147828e25420b8c6cf0d0e1b1437181d882d30ccc3bb410988561b8c2fe858301b601c41fb812d05510266337867111d61ba44cb83d105ba026207ec0fd04b504161b98255037d03a6172848281cb01ec152869481a3046c01e40b58176030c15640a58ab21b3c34386cd03f610d405782e501a218ea03cc4e1035a05c413d81eb03ce13840e5804b035a05c413d81eb0ab21b1437186cf0d0e01e432681bd014a15b436686b90d3a060c40688410f6a1c5408284ef03aa05a441f40a58e4a20543de885b044221141778a7103aa17fc36584fb01d101e627081ad02e209ec2ac86cd0d7205f436786870d8a251437186c70d1e07ac0e5815903a2130c084818700f2039440a885b0442214453889350f6207ec45b814505aa0b5c0b7817707be073411a80b504ce0a4410b80a483d70efc20a81d101f61c0412681ea82fb1fac16c89e10fc624dc261817c82e306b4270817103ce08ac16c89e10fc508ae27081ad02e2079c2ac86c70d8a1b3c347891b0dc61a1c1158725102a1ef442d82211002211446680710d9629c4109827711362142115c1ad09c205c40f3818d03071aec0c141e790d6205c42e8847085624820b8c1ad09c2105411581d10aee042426181710e5221ac40b87ed10ba214c40184ef08be261435b86b313e21a6c37184c90cea079c2c082df04ed05c62ac86cd0d7229343f9880102e21ff2115c2af0095041613d8937101a1ed41ce872281cb13840d685590d9a1ae40be81cb01ca04120c1c81109de27820bec7dd05b22612082c3f102fa26e43dc40e58ab21b1c34780790d9e17b448d8105102221343e7839d02ea010c115804101c904161f889b9020a26d40c141ad85e2072c02581ad09860abc49b42f1839621cc40d884b10c215643628945113e20f2177c86b108a278443740098a96085410b84830012108a176c83b1062065c41b42e982ea23ca173c0090c810b6e27a825e85a70034421406f80fe01ec037418984ae18140c442d1918a095a166c0510c810b0e161833285930a8438d88aa858b11ac28a84c080ab11b402a42c38c72097a15ec8d30ae610742d640d184aa034413342bb922a00e2158c839130e109c00e884683d70efc0f542ad84ce0732074c255039900d601a8add01d1091e56e8246833f2b740cf40e595ba00d40724241806a2b7412040a595ba00d405240cd806a2b74066411f95ba00d408f42a9806a2b7431941dd95ba00d40ee417995ba05e2070c03501c1022656e8088822f00d456e811680072b740014099806a2b7404c4005806a2b7400242a7806a2b743a1416995ba00d40b442a395ba1a8a02bcadd00ad0a7e01a864a82db2b7401a816c851700d4145429d806a1dd214dc03515ba0dda14cc0350f490a4601a83bc851b00d43484059806a2b7402c428795ba1262141c03514a90a0601a8a8284ff00d454f427d806a2b7456c427795ba00d452b4273806a2b7455e41a1806a0682004c035001109b601a85a484d700d42d44267806a168212fc03515ba21fa12bc03515ba277212acadd006a1742128c03515ba16c2036c03515ba01b2127cadd0b5d091656e85cc80a32b74028423595ba17220f7cadd0b8d073656e8976838b2b7424b41c3806a2b74146411d89820e1408e41ad90c2215c22f81ac81c707bc07140398042159201ac7690ea215643628945006a00e41f5899b086207143b8410f95ba15942b483f307ee07341a8810f033d07060db81af01fa03cc19d80628297135c2ce87ed10a6070c0e0814b0ae5070e26b859d0ae6140426b846b0972167445a85ac8383135c2ce88170ae61674025882905c2217422f87ed04f6200c2b78213108e0ebc2eb87d50d1a26720a5c853038621743ea85ad074607040a5887283830a042d6827b0b3a135c2818545116a251a0a5c24f0b3a012c2d6827b0696098c41c8add100605d4244821310521ca42928563075a162c0a585d70f0218a4423868d0c3219bc34c843b0902099c4b38235030a0da453d80bb03822a54122813100ad070e2ce81c2849f167422f885d10ca070e25281c2840b09ec06a41e380ea) (q (ReplayFast.packedGroup 6 0xf3c1f980db0bfe0ae416140d988be157436286e30d8e01c40e788790506097a042c6e301b6251447583ad04060c840c0862b0e76097c154821b0432021402b80e1020a036422c402782360682012cac913c1008e0138023004a172c38140ed875e1a8204bc62f0ff9022612f825503de02241718674810b25141d680ed152a0214089809681fb0ebc39d4067842a019a07cc16f11c503d6263898081df228407b805581ca015206ec2bf07e50346068801b019f033c080812881af0334083814510d2287c21d88bb050a037406b403d87060b1201bc86510c6130c019897102b2156c08e81490d8a1b3c21586e30d0e246401480db0a4e00f422b4029919a033408e80290b5a160c4938425006e034441a405585d60152014c583119a04740668425086200dc0a08029106a047406681d1023203f2014c11d0aee03340a08037106a074426f80ef01ca12bc07a811901f200a400583df063a0c94100818f094103f624283de819f03ec06786630205033e07284710971014e0d78589019e047c12e400f801e11ac02984b901de039406880cf0016235407e41b389ee0b6a0cac46b0a2a06520d6ca4110c906860688036832b03bc25c4193876a107c06d820306f611041684127824e046c031418d8ae615c408d85ac82cb20ec43885f11055034e2128164813b0dbc1da83050c8a192431c85e901a602741a683f482cb0ebc47e86270c8d012e02587eb02c329043f4404b8fda1f942ac86c7009623f40cb87ee8097012c2a582110b321b3434e829713a2163c276838d0fd2003403988970fcd012e36382970fd21664079804b001a1f7c2aa8a06806b00d429a40038876000a000c215000100c62a6803080bf10c402f415b80a606320a3c5990579006e207801a8283102c00d41038206006a07cc0f9003504e6209801a825f105c00d41278836006a08fc405003503d607a801a81f703ec00d41018202006a08ec4150035046e20c801a81df0d0c00d40e5868a006a068c33d003501de03b801a819b0efc00d4099858e0abc149821d047a09840ae81f3032a19dc0068016806b009401a4003876a0262000c0010005032e382811e81930a5c0a3402d805a20a205ac0c91005013e02788708163008c05a40a7856e089203fc61b019901ee01382a680df06dc0e0405d91ca1ca201ec127055100de204801a80630fcc1fd812f0eb5007617f8365006e13fa00cc01d003620e41da82b107e5005e150821d003a005c03d803d047a00c40f9819304b20984077811b003100f600b801d00fe0a8406881f700dd005e02e801713921bdc0a0813a802f0874150890d043a0074150805d007a005c0d081650aae056c065801b027219f446180a7114a10941e488650ab6051436289451489029e2878a2310ca260c3e8884f0f4e1fa201ec695007a06b202ec21d054208f402e80a70aae05840ca81f9144621942af8975009d017610e82a1047a05fc00e805d032a057408e8261027a229427688651306156c36386cd11fa1a74247803910bd017610e82a1003a256c34a80b100ba06ec12c811b0032039415786f680bb0a844ad821d003a017400c80e5114a142425b406f80de229201ec6950376017401e41a192de047612c811d04c103f603480fc831b12ec0e084b8822321c441d89b10ce60f8a079c01d003503ae23980ea81af197c50c401782ba26f4130896f04f2005a063c1ef0ed5014e23980528057152423d802a80cf085c135401b8036210a032c43700ce15fa00dc01b1082031c3f180651092211c2ae86c715861fe406a80d7108a140447e846b0aca15a42618263097212ec0db81c1058d035e52188470aba212c36786870d8a1b8c11b80651092211c2ae86c50dc6212c06d87e30d8e23f42348a2b0d9e1a1c38a81a108a50356149862280cb0194063c01b108207542244065905e006c42080651096031c42387e30aba1b14371894501aa1534109892701b6080c1e682a881ab211c00d88410aba1b1437180651096031c421846b031a09ec147821d0cee09640a681c101aa253c25c40d5908e006c42080c700ca212c41787e30aba1b140c687cb0dc6210c147821d04f609640da8677128a1c542618309107e03cc17487a700162afc2a4836b04fe036c101825e818f006c4208425148601962cc87171246035a00dc01b109206cc032827b01aa210a032c843108e21142ac86c50dc606cc00d884900ca02a40f5884a815309ec2cc82930dee163c088813a80cb211c063881f105e1564362894501521b3434e86c700ca06cc11f87e30e2a078c0e1883f11160a8c0f4825e837b123c2498465060506ce3f187f9042620fc22f80c700ca21e442340c79086006c42481cb09c221144258847148626e200dc7e3037e211c3f187150036031c42587470d8e1b3436286cf11fa1a743718687145601c441f88990c7a07740f7843713b619742c1813108b20e7c509882e834f036c05f40c78036031a0cdc26f099a15aa00dc8470fc6156c36388eb11fa006c40f819b0e2a16ec234806511d618ac1e8846708ca02d20cdc2390ad1058e1cd831a8037210c0d3817f0912006c0cd821d051e211c4178a391096058c11e81fb12a1069e42388430036066c46b883e83370a3c24484ed09de212c2c78163843a069c0ca82af0591025e04b826c81bb032c4ad401b82c6) (ReplayFast.packedGroup 6 0xe00281ad000a20a4001803b001621cc40b88710fda1ca40bc88388007001441481ad0fda000c02b8852800706b4439885310ca004c41c8003002900160028821104a2904416800b10561f7c2ac86c711fa18f4515870d11321b3c34386c50dc61b342db87c706b607840b88272801b00340c140058016149400288550fca157406286c70ff623f401c85690aca290413184c310ae004402d4005800a011c00f80238aba1b1c475891b11fa18f4015868f0046009a015c54b0055007e002855d003e1b1a023c00b0fde1f742ae89bb05c207fc36384cf120615241d983b111d60b3c1ea811500b21f0a006c00b10620a6442a4005800a20841898525104a2904416800b10561f7c2ae86c711fa28ac44c870d0c7a07bc30a82350c0a170c0e686cf0d0e1b1437186cd0d3a16dc48d87c706b607840ce8207008a0664020829d008e001c0c5807103ba10dc14540058016149403980050e322154062855d0ff61b1c36788fd0c1a1a1c2b480390aca098c1378a410986067c1aa8857011a016a002c073000a149403780f31482260c00680210092290403c406f8aba1b1c47588fd123601d431e806f101200ac013406f8aba1b1c2a5854d00dd01d6005855d0d8a1b8c366869d0e5a21d442f88ad00ea05c406c400580e6001452081f903560032002c0730aba1b1c47588fd123602040028ac30c7a0214015c54908c600aa042c8fd114e18ac3fb83af0aca00e4261807f8a02003a002c081091201cc189800b10ea157436289450dc61b1c4d882ab1076024c0b280db0c4218ac0958203058201fc002402b88c21cec015408180e6149403a4079801615342a5855d0d8e01bc43340758016157436388eb127215342a586cf0d0e1b140378875136220ec4a6812b010901ce2ae800b0fde05843f8805f0fc1015e0058839075a21cc42e845f10e21ca4342806f0cde1a643738203115a095402b858b0bae1b74346863d145606940e64057875a117c3948215042e0a1c12383e902fa0b7402b81750cce182a037c68f11d623f40e7862b0c7a28ac10b807b026a0f4a02ec443129a04c4509405b819e0b1a029c3b70772011e02881cd0c82099c17280f8806f1564366869d0d8a1b8c45681f50d8e23f431e8945123621e43108203042e0a1c0ee83e902fa015c0ba8a50802f002c0258213002e1fea017ca4110cd00a607d8637019d009e2af86c7039e156436388fd0c7a1a3c0f881a5039a0a0443c821700f60a54471401f801623ac34788551032002c3448aaa802b1404235801304161d7a009c50108d612943af80f1060e064407b807711410036433800b80161674013800d04f60a3c33b821d00520204047823d01220acc0ae820d0375003600a80270026002c2ce89fd052e138448e804b0192241c07084ed0246260c2af801f001a1b1c36686c500ba18ac34e89450116057c10b83651116232c0e240278026002c2708a41002a0814070802710ae20f439887f1105a1f640ab842702ea156c39588fb0d8e1b1417080c30176189c18c8477128a045c1214027817200bc3fb4015802a002a012c4630901004e012800b80161f5442980130fda05d4432857b0396025441480a90f7e200c10988ee8027002c41c800b10ca002c429800b13b2009c1da88730cee039c10e827b0fda21ac01b88290026000c49f86810c4e08b43738104805f10ec2ae87a911ea069a012c14b10c900562ce818d09c617ac093895680170054012859900160a5c2c785210276274200ac00b004a27442cc82970b1e0e34276804b0af6072c03980950abe1b34362869d128a005400fc82112d61eda00ac00d07da011c254842508be24b444582f702fe005411e8275003e0844453400d904625ac3dc400b804a157c36786870d8a2514363862711d627442cc82970b1e0e3438b800b0246003424480f3106a0ed404e8825004a27442cc82970b1e0e3438b800b001a012c039813d0132256c09b8147020e00bc32684e90aea0d9c131857d118100960128869004a1564363862711a2009c33b80e7127e20f2012c0250f7a1fac2ae86c711d602b433b81a310c6009c03a816680530a3c02d4025805200943db87e5104203044988a4d0ff6213c013c27b051e19dc10e814d0b8a016c0da806f004d00960148559004a20943f486c711d60e1c3e8892f05d1009601485590d8e246c47586c5017201e413d828f0cee08740a685c500b6014c0da806f004e004c0124027820203ec081807700160c24031847109720e3401340798dea04fc3d787db1352030449740538cee014c215807880a703ec02940798d8a1b8c0d38582805300a4427802901721fec01bc677034601d2014c03712e200dc2ad86cd0d8a1a743718945005223b405c87c50f5e027c04b818500f226e204fc8ed005209243fb80db0552276c04f8151019a03bc3f94079886e0aa201bc677034601d42ad86c5128a1b8c06b87d10baa11743f480370f4d01d610e8677051e09ec0a685c5020e193436981d107be01e4175807480a70c242358159032a046c029806280270ebc009411382ea2a24057868a80ab033402a41058876080c50f80db00660aa2070c3af146502c608581890c5500ae058802b046502761e783d1084e1c3c4cd871f024a092c0e3809c802310ac1d786c70d8a1b3c0b888eb0c4e1b8c14d86870022))) (q (ReplayFast.packedGroup 6 0xeac1da802d80520094165401d8c56232c00e80668057133c4dd40238ab61b1c561845f0d1e23f4008800112761b1437186cd0d3a22b451581d9086e008a013c3bb06660fe2012c13909b20342011c6c50dc602fc2c14021800a007c2ad86c70d1e000449d86cf0d0e1b1437186cd0d3a244c29287f108be07d4295868f11fa00440a187e1141e076402889db00ba108200fc0050002218400183cb000214943f3871d133e20cc2ae86c70d8a244c47e86e3141e226431e80db003e15342ae86c71236244c50788fd0c7a22640e6829f02de08bc2a482450d5e1b1437180db0d9e1a1c02980650519007e4a286e3040602ca002c00b00021fbc42f800b10ea156c366869d0d8a1b8c45689450d8e149441d8927003e0edc1dc80050d8a1b8c05f40058016156c366869d0d8a1b8c456845f03ea1b1c48d868f0e5a0a2413e826d02de076c24183570009007e22f862b0c42085c00588750e5a20ec0888203050d0046268856703921202002c00b0e5a094412b86a700ce226c26a40018016001400080111482144c23580f310aa012c2ad89bb018a1b1c2ef87fb0c4e0354198842507e60ed44184011909e0016002855b0d8e23f40cb800b000a156c363868f0002012c079800307961f5c433846b0a2600440278a890a92002c36786870d8a251429284891076109c3878187015e0bdc053849b062612b2008c00b10ce03cc26181a90662002c313883b076a109c1f94005800a0004025855b0d8e23f45618011100215944318903098611ac289826302b622aa008ca41007100160058001005e21b2000c001000a002c292806a800b00840088001000a000c019855b0d8e1b3436288fd0d721b8c2348023004a1f343fd8a2b11da009c407839d14c6159426184cb003d009e2ad86c50dc6015403489a30b06197c14281031202096a00fc32d0246007a012c00113820082011c2bb0043002c000855b0d9e1a1c2928021103206c40b9883a8043002c41d800b0022215418980b9000a10c4011401180020014008855b0d8e23f45158469032e156c36786870d8a1b8c36380070e3207bc21589e1138e06cc29384b2802300042ad86c70d8a1b8c4a2800b0c4e10ac0bd800b09120c4c41d842b076a00443874007899626ea000c00b000a001c43a80011036156436386cd11fa16dc515800b10ea215c31e87310fb205d444c82450c2e0d740ce40018626002c003873110ae21bc43a8001000a000c1e587d911a205d42ad86c70d1e23f431e8a2b113208d431f800f0d15007e0ca823a800f000400380b90ff6002c42a88511376003e261807f0041001e00580050912001c43687250fa6156c0ba86c70d9a1b1436788fd0b6e1b8c343863d113228ac0f081cd0cda0194139400781720004002855d0d8e23f400f85650aba1b1c47e863d0d8a1b8c36685b712361a3c489848900060f2c2618021099e140400782490f8a1c1c5078245046a181c30b863f000d007e005855d0d8a251437180b90002122441d89b10afe036c00f804f0a92080c1e6804c803f002c276801e8047002c2ae86c50dc615fc27687d70d9e1a1c4a286c70d1e122400183cb0046013c089854908c218ec321837a8047002c00fc8050986003c43340158042271a008c0dd03250006002800110ae004400582088023002c42a802108d6130c428850109720cc42ad86c711fa28ac36786870d8a1b8c3138719091210ac4f081b9119a0fe406d819f025a03fc026400180160014001801110ea156c36388fd0aca002c43a87d90ab61b1c434846b10de140426184b9066223f444c863d0e6228ac0f785c1048a185c0e686cd0b6e246c0ba83cb033a00040228041107a0a7404340018ab61b1c34788fd113218f4515824f0bea08d4313891b018a05d4525804300ce000417482910eed001e0ba81e1040e06640c580070002118c45180e88023156c36286e3017210ac0d388cc800b002c3f787e51382002c2ad86c711fa1fac3f787650aca002c3f784c3004211ac280815b12020b1a001c00b000a21c442987ed000621ac26288290aca1b7400680150faa18744f88175004a004200ac00b10e21fb413880830fa900460ba8a8903a601ea006c26f02ee1b62002c00b000600b40058003000a004438c88550fca21444268559033607c436388eb11fa22742b485bb047208d400683af0161004e0a781bc8023000c00280150022004c07983af11f21a3c47e8621127618f41204013801601ac2ac805f00c100460058003002a001406f86c70d9e1a1c005886d0e5a007c0798010800b002c002882b1042000c4e08826800b000c00287e500162154428855d018a1b1c05a88fd0c1a11a42dd803908d6004c42b818301aa144c06940138016215436388fd0ad2098c01c86c50dc623b40b8832d01b610ac0094005800a000c0118014800b002c00180df0d9e1a1c363886d0e5a005400f80f30009007e0e78627123623ac34783af126203b407e822d1542278c120816d05ba27e4358826b04ca17cc32b8168800b000c002801580161fbc4e087ea80271b4c03b814d036e00f412940118016156c363868f12761b1437186cd0d3a246c0fe886d10ea217c2c0807d0afe1324456813306f2022447382a8800b15743628023001625143718875055620ec095886711ee0a3c369810500ee06440a681d701d5) (q (ReplayFast.packedGroup 5 0x21cc3f68853002a000c00284890172200c00388650a4a159436b86e30b06197c142810700120ed400e40078912149442980150e52130c432800f08d614041da84b906620fcc33c86270bb219c437386e101b615fc51580070d56110427e40058fda00541e5885d000a0044432823f00261592008c23f10ca0044009c6d70dc6160c32f8285020e00241da81088023005443287291456001c26784d1047e14941e5828f00261ba4338801f113e00442b4401f819a00b2009c4cf09a2073411f852500e2036c32f8255020e276c00481df000e10ac26784d100e2036c063801304be1a04259401d8bfa0a6c09683f68017002c510401b80161ce200bc00b0b3d00560058870802710ac37185830bfa133c2688051000e196412f812d004e0422008c24f0bea08d4215845f00221a0c34c86e703ea22b42c180c702aa097a008c63f08be1a3c008810b0c560b940f682908023189c48d868f006208a411383270b950016005845f0fda21c4394880304262b0c13486990dce07d4456828904ae01b412f85e10c2200140088567007e02ac36e86d702a6153c312867b021a026a008c269042613440038a2b0dae08c40b58625021a0792002c00b10e21fb440182690e5200140038567007e02ac36e80b702ee27c4065400789a2079a002c269042602f411840018016001442a801110a2000407980070e321f942ad86c711fa11a4515824f0bea2b0c36786870d8a251431382ed1336252c52c893e800300143f28001109a004442888570bee002c47488550ab61b14371857f02661b1c47e84690d9a1a7435c871900e228e45158163065a08d423c81e9118a004a008c005002229040008983002e03cc05088308023002c002885510ae14943f287190006268c418855d0d8e1b1442788fd0c4e2b0c37187fb0b06197c142810700120ed40874009804a00a446a825d04b606bc034806301ca04bc00d400580160004002800910be270442d8a41057500260058011002a21b4000855b0d8e1a3c49d86c5128a23f422f8005009603cc00183cb05da266c387889f076a10e421382ff0c56188405284c70d12002200ac0010022156c363868f12760014079855b0d8e23f422f802b0aca065c04388368023002c0028a410ab61b1c00a8866800b002c00080050022217c4e0885a8023002c000800500d6000c1e583990022183c4d889188023002c035855b0d8a1b8c366869d08be1b1c347893b11fa14ac31e8a2b03b20bb401b805d00a500160008003000a007c22f855b0d8e1a3c47e893b002200845618023100e28ac015883d10d2091435782350ab61b144a286cd0d3a1b1c22f8525003a) (ReplayFast.packedGroup 3 0x88650002000c42987ed000a001c435800910ba005426281970dba003437086870dae17f44f88729079611ac28982b10032269c198801b06961f540ba80830d1609c41664009802a03cc0cb86dd13e224440b7869b0dbe1ae42628121136a19d421a845f0dae17f439483cb001220e400c83b5127e0c9c15c854f01460b9a004c39d01ea0b5c01a4007800206b4002c0010fda214c002800b13b2219400b82b110e6001c36e86d70dc6160c2bf828509da11ac4358015043a1f54273808301c6098c159808f058d001e00a819710d5001600088390562))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2227396 : (runProg 6 (evenMask 217) (s2227396,get4 s2227396 0) p2227396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  intro h44 h46 h48 h52 h53 h58 h59 h61 h64 h91 h92 h96 h107 h112 h114 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u28 := (R u92 Z1375 92)
  have u90 := (R u96 (R u92 (R u91 Z1402 91) 92) 96)
  have u84 := (R u96 (R u92 (R u91 Z1406 91) 92) 96)
  have u76 := (R u96 (R u92 (R u91 Z1407 91) 92) 96)
  have u124 := (R u96 (R u92 (R u91 Z1408 91) 92) 96)
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2227396 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4086,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1170,Z2304,Z3491⟩,⟨(R u71 (R Z314 u69 69) 71),(R u96 Z1522 96),(R (R Z2563 u52 52) u58 58),Z3758⟩,⟨Z622,Z1763,Z2833,(R Z3906 u84 84)⟩,⟨Z899,(R u71 Z1993 71),(R (R (R Z3233 u59 59) u61 61) u64 64),Z3987⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4116 u114 114),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u121 (R u91 Z1258 91) 121),(R Z2379 u112 112),Z3569⟩,⟨(R u1 Z383 1),(R u91 Z1573 91),(R Z2645 u123 123),Z3810⟩,⟨(R u70 Z679 70),Z1833,Z2855,(R Z3929 u53 53)⟩,⟨Z1009,Z2043,Z3317,Z4008⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4134,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1431,Z2399,Z3641⟩,⟨Z437,(R u1 Z1656 1),(R Z2752 u125 125),Z3837⟩,⟨(R u71 Z730 71),Z1890,Z2907,(R Z3946 u84 84)⟩,⟨(R u6 Z1067 6),(R u121 Z2098 121),Z3352,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4157,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1480 u125 125),(R u57 Z2496 57),Z3707⟩,⟨(R (R Z550 u28 28) u44 44),Z1707,Z2793,Z3878⟩,⟨(R u65 Z834 65),(R u70 Z1944 70),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3969 u53 53)⟩,⟨(R u7 Z1118 7),(R Z2169 u122 122),Z3415,(R (R Z4053 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4102,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u96 Z1191 96),(R Z2323 u125 125),Z3510⟩,⟨(R u7 (R u6 Z318 6) 7),Z1550,Z2594,Z3763⟩,⟨Z633,Z1778,Z2837,Z3912⟩,⟨(R Z919 u27 27),(R u71 Z2002 71),Z3247,Z3993⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4120 u124 124),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1275,(R u48 Z2384 48),Z3593⟩,⟨(R u65 Z399 65),(R u91 Z1579 91),(R (R (R Z2695 u84 84) u114 114) u124 124),Z3818⟩,⟨(R u7 Z695 7),Z1848,Z2863,(R Z3933 u124 124)⟩,⟨Z1034,(R Z2063 u112 112),Z3321,Z4012⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4138,(R u6 Z259 6),(R u6 Z259 6)⟩,(R Z1453 u61 61),(R (R Z2429 u107 107) u112 112),Z3651⟩,⟨(R (R Z468 u76 76) u90 90),(R u65 Z1675 65),Z2766,Z3860⟩,⟨(R u48 Z752 48),(R Z1901 u69 69),(R u57 Z2926 57),Z3952⟩,⟨(R u6 Z1074 6),(R Z2112 u107 107),Z3375,(R (R Z4038 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4161 u53 53),(R u7 Z296 7),(R u7 Z296 7)⟩,Z1488,(R Z2511 u53 53),Z3713⟩,⟨Z584,Z1718,(R Z2802 u114 114),Z3883⟩,⟨Z845,Z1952,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R Z3973 u124 124)⟩,⟨(R u7 Z1127 7),(R (R Z2194 u44 44) u59 59),Z3430,(R (R Z4058 u53 53) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4107,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1216,(R Z2328 u125 125),Z3524⟩,⟨(R u71 (R u70 Z344 70) 71),(R u96 Z1562 96),(R (R Z2618 u52 52) u59 59),Z3778⟩,⟨(R u6 Z644 6),(R Z1798 u107 107),Z2841,(R Z3919 u107 107)⟩,⟨(R u91 Z939 91),Z2011,(R (R Z3260 u123 123) u125 125),Z3997⟩⟩,⟨⟨⟨Z88,(R (R Z4125 u107 107) u114 114),Z88,Z88⟩,(R (R Z1292 u28 28) u58 58),(R u48 Z2388 48),Z3606⟩,⟨(R u65 Z412 65),(R u96 (R u92 Z1631 92) 96),Z2730,Z3825⟩,⟨(R u7 Z703 7),Z1852,(R Z2883 u64 64),Z3937⟩,⟨Z1041,(R u57 Z2072 57),Z3328,(R Z4021 u76 76)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4149 u114 114),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1462,(R (R Z2433 u107 107) u112 112),Z3658⟩,⟨Z487,(R u65 Z1685 65),Z2771,Z3864⟩,⟨(R u1 Z795 1),(R u6 Z1915 6),(R u121 Z2942 121),(R Z3959 u107 107)⟩,⟨(R u70 Z1091 70),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3382,(R (R Z4043 u53 53) u84 84)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4165 u124 124),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1500,(R u121 Z2531 121),Z3719⟩,⟨(R Z602 u5 5),(R Z1743 u114 114),Z2812,Z3897⟩,⟨Z856,(R u7 Z1967 7),(R (R Z3205 u122 122) u125 125),Z3977⟩,⟨(R u71 Z1146 71),Z2276,Z3443,(R Z4062 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4111,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1234 57),Z2363,Z3563⟩,⟨(R u1 Z373 1),(R u96 Z1569 96),Z2630,Z3786⟩,⟨(R u70 Z664 70),(R (R Z1824 u44 44) u52 52),Z2846,(R Z3925 u114 114)⟩,⟨(R (R Z973 u28 28) u52 52),(R u48 Z2022 48),(R u96 Z3294 96),Z4003⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4129 u107 107) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u92 (R u91 Z1349 91) 92),Z2393,Z3620⟩,⟨Z425,(R u1 Z1647 1),(R Z2747 u125 125),Z3829⟩,⟨(R u71 Z723 71),Z1883,Z2892,Z3942⟩,⟨(R Z1051 u69 69),(R u57 Z2080 57),Z3337,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4153 u53 53),(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1476 u125 125),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3670⟩,⟨Z528,Z1698,Z2782,Z3874⟩,⟨Z814,(R u70 Z1935 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3965 u114 114)⟩,⟨(R u70 Z1103 70),(R Z2164 u122 122),Z3388,(R Z4047 u84 84)⟩⟩,⟨⟨(R u71 Z310 71),(R u96 Z1510 96),Z2548,Z3737⟩,⟨Z613,Z1748,Z2823,Z3902⟩,⟨Z866,(R u7 Z1976 7),(R Z3210 u122 122),(R Z3981 u84 84)⟩,⟨(R u71 Z1153 71),(R (R Z2300 u46 46) u61 61),Z3470,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4087 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1176,Z2306,Z3498⟩,⟨Z315,(R u96 Z1523 96),(R (R Z2565 u52 52) u58 58),Z3759⟩,⟨Z625,Z1768,Z2834,(R Z3907 u90 90)⟩,⟨Z902,(R u71 Z1997 71),(R (R (R Z3234 u59 59) u61 61) u64 64),Z3988⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4117,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u121 Z1260 121),(R Z2381 u112 112),Z3570⟩,⟨(R u1 Z385 1),Z1575,(R Z2646 u123 123),Z3811⟩,⟨Z686,Z1837,Z2857,(R Z3930 u53 53)⟩,⟨(R (R Z1027 u5 5) u53 53),Z2049,Z3318,(R Z4009 u124 124)⟩⟩,⟨⟨⟨Z161,(R Z4135 u53 53),Z161,Z161⟩,Z1434,Z2401,Z3642⟩,⟨Z440,(R u1 Z1659 1),Z2753,Z3854⟩,⟨(R u71 Z732 71),Z1892,Z2908,(R Z3947 u90 90)⟩,⟨(R u6 Z1069 6),(R u121 Z2100 121),Z3353,(R (R Z4032 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4158 u53 53),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1481,(R u57 Z2497 57),Z3708⟩,⟨(R (R Z551 u28 28) u44 44),Z1710,Z2794,Z3880⟩,⟨(R u65 Z835 65),(R u70 Z1947 70),Z3158,(R Z3970 u53 53)⟩,⟨(R u7 Z1120 7),(R (R Z2191 u44 44) u59 59),Z3422,(R Z4054 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4103 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 Z1198 96),(R Z2325 u125 125),Z3512⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R Z1555 u27 27) u32 32),Z2606,Z3769⟩,⟨(R u6 Z635 6),Z1784,Z2838,Z3916⟩,⟨(R Z924 u27 27),(R u71 Z2003 71),Z3257,Z3994⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4121,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1277,(R u48 Z2385 48),Z3596⟩,⟨(R u65 Z402 65),(R u96 (R u92 Z1618 92) 96),(R (R (R Z2697 u84 84) u114 114) u124 124),Z3820⟩,⟨(R u7 Z697 7),Z1849,Z2869,(R Z3934 u124 124)⟩,⟨Z1035,Z2064,Z3323,Z4013⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4139,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1454 u61 61),(R (R Z2430 u107 107) u112 112),Z3653⟩,⟨Z474,(R u65 Z1676 65),Z2767,Z3861⟩,⟨(R Z760 u32 32),Z1905,(R u57 Z2927 57),Z3956⟩,⟨(R u6 Z1076 6),Z2117,Z3376,(R Z4039 u84 84)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z4162 u124 124),(R u7 Z297 7),(R u7 Z297 7)⟩,Z1490,(R u121 Z2525 121),Z3715⟩,⟨Z590,Z1721,(R Z2805 u114 114),Z3884⟩,⟨Z847,Z1958,(R (R (R Z3184 u46 46) u58 58) u64 64),(R Z3974 u124 124)⟩,⟨(R u7 Z1129 7),(R (R Z2195 u44 44) u59 59),Z3434,(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4108 u53 53),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1223 57),Z2360,Z3545⟩,⟨(R u71 (R u70 Z345 70) 71),(R u96 Z1564 96),(R (R Z2619 u52 52) u59 59),Z3780⟩,⟨(R u6 Z647 6),Z1799,Z2843,(R Z3920 u107 107)⟩,⟨(R u91 Z942 91),(R u48 Z2013 48),(R Z3261 u125 125),Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4126 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1293 u28 28) u58 58),(R u48 Z2389 48),Z3610⟩,⟨Z417,(R u96 Z1637 96),Z2732,Z3826⟩,⟨(R u7 Z706 7),(R (R Z1875 u5 5) u53 53),(R (R Z2884 u52 52) u64 64),Z3938⟩,⟨Z1043,(R u57 Z2074 57),Z3331,(R (R Z4022 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z4150 u114 114) u124 124),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1465,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3661⟩,⟨(R Z495 u27 27),Z1687,(R Z2776 u53 53),Z3866⟩,⟨(R u1 Z798 1),(R u6 Z1918 6),(R u121 Z2943 121),(R Z3960 u107 107)⟩,⟨(R u70 Z1093 70),(R (R Z2141 u44 44) u58 58),Z3384,(R Z4044 u84 84)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4166 u124 124),(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1502 u32 32),(R u121 Z2532 121),Z3722⟩,⟨Z609,(R Z1744 u114 114),Z2813,Z3898⟩,⟨Z858,(R u7 Z1968 7),(R (R Z3206 u122 122) u125 125),Z3978⟩,⟨(R u71 Z1148 71),(R (R Z2297 u46 46) u61 61),Z3445,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4112,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1235 57),Z2365,Z3564⟩,⟨(R u1 Z377 1),(R u96 Z1570 96),(R Z2641 u123 123),Z3787⟩,⟨(R u70 Z667 70),(R (R Z1825 u44 44) u52 52),Z2847,(R Z3926 u114 114)⟩,⟨(R (R Z975 u28 28) u52 52),(R u48 Z2025 48),(R u96 Z3299 96),Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4130 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u92 (R u91 Z1354 91) 92),Z2394,Z3632⟩,⟨Z431,(R u1 Z1649 1),(R Z2748 u125 125),Z3830⟩,⟨(R u71 Z726 71),Z1884,Z2896,(R Z3943 u76 76)⟩,⟨(R Z1053 u69 69),(R u57 Z2081 57),Z3339,(R (R Z4027 u53 53) u76 76)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4154,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1477 u125 125),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3689⟩,⟨Z529,Z1699,Z2783,Z3875⟩,⟨(R u65 Z824 65),(R u70 Z1938 70),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3966 u114 114)⟩,⟨Z1105,(R Z2166 u122 122),Z3390,(R Z4049 u90 90)⟩⟩,⟨⟨(R u71 Z311 71),(R u96 Z1511 96),Z2551,Z3739⟩,⟨Z616,Z1752,Z2824,(R Z3903 u76 76)⟩,⟨(R (R (R Z895 u84 84) u90 90) u114 114),(R u7 Z1977 7),Z3211,(R Z3982 u84 84)⟩,⟨(R u71 Z1155 71),(R (R Z2301 u46 46) u61 61),Z3472,(R Z4083 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4088,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1184 u32 32),Z2311,Z3501⟩,⟨(R u7 (R u6 Z316 6) 7),Z1534,(R Z2566 u58 58),Z3760⟩,⟨(R Z627 u69 69),Z1769,Z2835,(R Z3908 u90 90)⟩,⟨Z905,(R u71 Z1999 71),(R (R Z3237 u59 59) u61 61),Z3991⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4118 u53 53),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u121 Z1261 121),Z2382,Z3589⟩,⟨Z391,Z1576,Z2679,Z3816⟩,⟨(R u7 Z691 7),Z1839,Z2859,Z3931⟩,⟨(R (R Z1028 u5 5) u53 53),(R Z2059 u112 112),Z3319,(R Z4010 u124 124)⟩⟩,⟨⟨⟨Z163,Z4136,Z163,Z163⟩,(R Z1450 u61 61),Z2422,Z3644⟩,⟨Z442,(R u65 Z1670 65),Z2764,Z3858⟩,⟨Z739,Z1895,Z2909,(R Z3948 u90 90)⟩,⟨(R u6 Z1071 6),(R u121 Z2107 121),Z3372,(R Z4034 u84 84)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R Z4159 u53 53) u124 124),(R u7 Z293 7),(R u7 Z293 7)⟩,Z1486,(R u57 Z2502 57),Z3710⟩,⟨(R (R Z553 u28 28) u44 44),Z1715,(R Z2800 u114 114),Z3881⟩,⟨(R u65 Z837 65),(R u70 Z1949 70),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z3971⟩,⟨(R u7 Z1124 7),(R Z2192 u44 44),Z3425,(R (R Z4056 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4104,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u96 Z1204 96),(R Z2326 u125 125),Z3517⟩,⟨(R u71 (R u70 Z342 70) 71),(R Z1558 u32 32),(R (R Z2615 u52 52) u59 59),Z3775⟩,⟨(R u6 Z638 6),(R Z1794 u107 107),Z2839,Z3917⟩,⟨(R u91 Z935 91),(R u71 Z2004 71),(R (R Z3258 u123 123) u125 125),(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4122,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1286,(R u48 Z2386 48),Z3602⟩,⟨(R u65 Z405 65),(R u96 (R u92 Z1620 92) 96),(R (R (R Z2699 u84 84) u114 114) u124 124),Z3823⟩,⟨(R u7 Z700 7),Z1850,(R (R Z2880 u52 52) u64 64),Z3935⟩,⟨Z1037,(R u57 Z2067 57),Z3325,Z4014⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4147 u114 114),(R u6 Z262 6),(R u6 Z262 6)⟩,Z1455,(R (R Z2431 u107 107) u112 112),Z3654⟩,⟨Z478,(R u65 Z1679 65),Z2768,Z3862⟩,⟨(R (R Z787 u76 76) u112 112),(R u6 Z1909 6),(R u57 Z2928 57),Z3957⟩,⟨(R u6 Z1077 6),Z2126,Z3378,(R (R Z4041 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4163,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1491,(R u121 Z2528 121),Z3716⟩,⟨Z599,Z1730,Z2806,Z3885⟩,⟨Z849,(R u7 Z1962 7),Z3198,Z3975⟩,⟨(R u7 Z1130 7),(R (R (R (R Z2272 u76 76) u107 107) u112 112) u124 124),Z3437,(R (R Z4060 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4109,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 Z1225 57),Z2361,Z3546⟩,⟨Z368,(R u96 (R u91 Z1566 91) 96),Z2626,Z3782⟩,⟨(R u6 Z650 6),Z1800,Z2844,Z3921⟩,⟨(R Z947 u84 84),(R u48 Z2016 48),(R (R Z3263 u123 123) u125 125),(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4127 u53 53) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1294 u58 58),(R u48 Z2390 48),Z3611⟩,⟨Z421,Z1640,Z2738,Z3827⟩,⟨(R u71 Z714 71),Z1880,(R (R Z2885 u52 52) u64 64),Z3940⟩,⟨Z1045,(R u57 Z2076 57),Z3333,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4151 u114 114),(R u70 Z272 70),(R u70 Z272 70)⟩,Z1466,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3663⟩,⟨(R Z500 u27 27),Z1693,(R Z2777 u53 53),Z3868⟩,⟨(R u1 Z804 1),(R u6 Z1921 6),(R u121 Z2944 121),Z3961⟩,⟨(R u70 Z1099 70),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3385,(R (R Z4045 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4167,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1505 u32 32),(R Z2537 u114 114),Z3733⟩,⟨Z610,(R Z1745 u114 114),Z2814,Z3900⟩,⟨Z860,(R u7 Z1971 7),(R (R Z3207 u122 122) u125 125),(R Z3979 u76 76)⟩,⟨(R u71 Z1150 71),(R Z2298 u46 46),Z3446,Z4079⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4113 u107 107),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 (R u91 Z1255 91) 121),Z2372,Z3566⟩,⟨(R u1 Z379 1),(R u91 Z1571 91),(R Z2642 u123 123),Z3789⟩,⟨(R u70 Z668 70),Z1827,Z2849,Z3927⟩,⟨(R (R Z977 u28 28) u52 52),(R u48 Z2028 48),(R u96 Z3305 96),(R Z4005 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4131 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R u91 Z1374 91) u123 123),Z2395,Z3633⟩,⟨Z433,(R u1 Z1650 1),(R Z2750 u125 125),Z3833⟩,⟨(R u71 Z727 71),Z1886,Z2903,(R Z3944 u76 76)⟩,⟨Z1057,(R u57 Z2083 57),Z3341,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4155 u124 124),(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1478 u125 125),Z2488,Z3690⟩,⟨Z532,Z1701,Z2787,Z3876⟩,⟨(R u65 Z830 65),(R u70 Z1940 70),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3967⟩,⟨Z1110,(R Z2167 u122 122),Z3401,(R Z4051 u90 90)⟩⟩,⟨⟨(R u71 Z312 71),Z1516,Z2560,Z3741⟩,⟨Z618,Z1754,(R Z2829 u53 53),(R Z3904 u76 76)⟩,⟨(R (R (R Z897 u84 84) u90 90) u114 114),(R u7 Z1978 7),Z3231,(R Z3983 u90 90)⟩,⟨(R u71 Z1156 71),(R Z2302 u61 61),Z3477,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4089,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1187 u32 32),Z2317,Z3505⟩,⟨(R u7 (R u6 Z317 6) 7),Z1549,(R (R Z2567 u52 52) u58 58),Z3762⟩,⟨(R Z628 u69 69),Z1775,Z2836,Z3911⟩,⟨Z911,(R u71 Z2000 71),Z3245,Z3992⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4119,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1274,(R u48 Z2383 48),Z3591⟩,⟨(R u65 Z396 65),(R u91 Z1578 91),(R (R Z2694 u114 114) u124 124),Z3817⟩,⟨(R u7 Z694 7),Z1847,Z2862,Z3932⟩,⟨Z1032,(R Z2061 u112 112),Z3320,Z4011⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4137 u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R Z1451 u61 61),Z2424,Z3645⟩,⟨Z443,(R u65 Z1673 65),Z2765,Z3859⟩,⟨(R u48 Z746 48),(R Z1900 u69 69),Z2910,Z3951⟩,⟨(R u6 Z1073 6),(R u121 Z2109 121),Z3373,(R Z4037 u84 84)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4160 u53 53),(R u7 Z295 7),(R u7 Z295 7)⟩,Z1487,(R u57 Z2503 57),Z3712⟩,⟨Z580,Z1716,(R Z2801 u114 114),Z3882⟩,⟨Z840,(R u70 Z1950 70),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3972⟩,⟨(R u7 Z1126 7),(R (R Z2193 u44 44) u59 59),Z3427,(R Z4057 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4106 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1212 u84 84),(R Z2327 u125 125),Z3519⟩,⟨(R u71 (R u70 Z343 70) 71),(R u96 (R u91 Z1561 91) 96),(R (R Z2616 u52 52) u59 59),Z3776⟩,⟨(R u6 Z641 6),(R Z1796 u107 107),Z2840,Z3918⟩,⟨Z937,Z2005,(R (R Z3259 u123 123) u125 125),(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4123 u107 107),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1291 u28 28) u58 58),(R u48 Z2387 48),Z3603⟩,⟨(R u65 Z411 65),(R u96 (R u92 Z1626 92) 96),Z2729,Z3824⟩,⟨(R u7 Z701 7),Z1851,(R (R Z2881 u52 52) u64 64),Z3936⟩,⟨Z1039,(R u57 Z2070 57),Z3327,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z4148 u53 53) u114 114),(R u6 Z263 6),(R u6 Z263 6)⟩,Z1459,(R Z2432 u112 112),Z3656⟩,⟨Z481,(R u65 Z1682 65),Z2770,Z3863⟩,⟨Z792,(R u6 Z1912 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3958⟩,⟨(R u70 Z1086 70),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3380,(R Z4042 u84 84)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4164,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1499,(R u121 Z2529 121),Z3718⟩,⟨(R Z601 u5 5),(R Z1742 u114 114),Z2811,Z3896⟩,⟨Z854,(R u7 Z1965 7),Z3204,Z3976⟩,⟨(R u71 Z1139 71),(R (R (R (R Z2274 u76 76) u107 107) u112 112) u124 124),Z3441,(R Z4061 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4110 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1226 57),Z2362,Z3550⟩,⟨(R u1 Z370 1),(R u96 (R u91 Z1567 91) 96),Z2627,Z3784⟩,⟨(R u70 Z661 70),(R (R Z1820 u44 44) u52 52),Z2845,Z3922⟩,⟨(R Z972 u28 28),(R u48 Z2019 48),Z3292,(R Z4002 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4128 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1295 u28 28) u58 58),(R u48 Z2392 48),Z3613⟩,⟨Z424,(R u1 Z1644 1),Z2745,Z3828⟩,⟨(R u71 Z721 71),Z1881,Z2890,Z3941⟩,⟨Z1048,(R u57 Z2078 57),Z3335,(R (R Z4025 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4152 u114 114),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1468,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3665⟩,⟨(R (R Z522 u76 76) u107 107),Z1696,Z2781,Z3873⟩,⟨(R u1 Z808 1),(R u6 Z1924 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3962⟩,⟨(R u70 Z1100 70),Z2161,Z3386,(R Z4046 u84 84)⟩⟩,⟨⟨(R u71 Z309 71),(R u96 Z1509 96),Z2547,Z3735⟩,⟨Z612,Z1746,Z2815,Z3901⟩,⟨Z863,(R u7 Z1974 7),(R (R Z3209 u122 122) u125 125),(R Z3980 u76 76)⟩,⟨(R u71 Z1152 71),(R (R Z2299 u46 46) u61 61),Z3469,(R Z4080 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4114,Z35,Z35⟩,(R u121 (R u91 Z1257 91) 121),Z2374,Z3568⟩,⟨(R u1 Z382 1),(R u91 Z1572 91),(R Z2644 u123 123),Z3791⟩,⟨(R u70 Z676 70),Z1828,Z2850,Z3928⟩,⟨Z1004,Z2034,(R (R Z3311 u112 112) u124 124),(R Z4006 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4133 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1428,Z2396,Z3635⟩,⟨Z434,(R u1 Z1653 1),(R Z2751 u125 125),Z3835⟩,⟨(R u71 Z729 71),Z1889,Z2906,(R Z3945 u84 84)⟩,⟨(R u6 Z1063 6),(R u121 Z2096 121),Z3351,(R (R Z4029 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4156,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1479 u125 125),(R u57 Z2490 57),Z3696⟩,⟨Z538,Z1705,Z2788,Z3877⟩,⟨(R u65 Z832 65),(R u70 Z1941 70),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3968⟩,⟨(R u7 Z1116 7),(R Z2168 u122 122),Z3413,(R Z4052 u90 90)⟩⟩,⟨⟨(R u71 Z313 71),Z1517,(R (R Z2562 u52 52) u58 58),Z3756⟩,⟨Z619,Z1760,(R Z2830 u53 53),(R Z3905 u84 84)⟩,⟨Z898,(R u71 Z1988 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z3984 u90 90)⟩,⟨Z1163,Z2303,Z3486,(R Z4085 u53 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2227396 ok2227396)
