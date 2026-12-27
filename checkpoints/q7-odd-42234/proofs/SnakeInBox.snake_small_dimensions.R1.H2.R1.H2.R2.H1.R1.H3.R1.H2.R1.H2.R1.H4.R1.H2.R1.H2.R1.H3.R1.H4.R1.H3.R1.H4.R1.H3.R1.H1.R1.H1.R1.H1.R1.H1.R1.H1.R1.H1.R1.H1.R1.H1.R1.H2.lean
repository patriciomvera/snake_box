import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2307645 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 62129856929839) (lf 286739) (lf 286739)) (node (lf 96218610196643) (lf 3342687) (lf 96218610196643) (lf 96218610196643)) (lf 96114251522628260181950494) (lf 52232641470487)) (node (node (lf 117108525670547) (lf 69826438225983) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315267629) (lf 109961363914776) (lf 7315267629) (lf 7315267629)) (lf 55530236715075) (lf 68725718605853)) (node (node (lf 50031738740763) (lf 3260687) (lf 50031738740763) (lf 50031738740763)) (node (lf 450611) (lf 138551351017536) (lf 450611) (lf 450611)) (lf 128107668906181) (lf 15101272225)) (node (node (lf 53328528777241) (lf 3506491) (lf 53328528777241) (lf 53328528777241)) (node (lf 11584825526706189451290) (lf 139654083887216) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 100949364644900102929465414) (lf 13355938164705535475786))) (node (node (node (lf 13423149193) (lf 1080995317913600174) (lf 13423149193) (lf 13423149193)) (node (lf 1333091880732491784) (lf 3391851) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 140200551833759) (lf 119311441764553)) (node (node (lf 10256632915856673923090) (lf 17114800321) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 3288719403) (lf 116559507521576) (lf 3288719403) (lf 3288719403)) (lf 125908377182403) (lf 53332690034719)) (node (node (lf 981886983818403986) (lf 3473689) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4094058517) (lf 125358553464916) (lf 4094058517) (lf 4094058517)) (lf 58829979639883) (lf 1876069)) (node (node (lf 1008894837821505688) (lf 3547567) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 855786745484361882) (lf 53331750395977) (lf 1071986469458690218))) (node (node (node (lf 13825851550) (lf 16175177937) (lf 13825851550) (lf 13825851550)) (node (lf 8560118005452542083208) (lf 3424627) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12953575613) (lf 123709622395033)) (node (node (lf 963870386419851410) (lf 1144052860462039232) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16040452267) (lf 119858981978166) (lf 16040452267) (lf 16040452267)) (lf 1468220762757857351) (lf 140202833862875)) (node (node (lf 12684861595) (lf 3309861) (lf 12684861595) (lf 12684861595)) (node (lf 105015642841239) (lf 123159932829786) (lf 105015642841239) (lf 105015642841239)) (lf 1053962173398221003) (lf 130307766132901)) (node (node (lf 15235063971) (lf 3195211) (lf 15235063971) (lf 15235063971)) (lf 8389107757) (lf 1080978823360118984) (lf 62129722662957))) (node (node (node (lf 12013723795) (lf 3080313) (lf 12013723795) (lf 12013723795)) (node (lf 102816082649251) (lf 3416479) (lf 102816082649251) (lf 102816082649251)) (lf 6644342851) (lf 12765561280206010400794)) (node (node (lf 119307280507017) (lf 3514795) (lf 119307280507017) (lf 119307280507017)) (node (lf 97318524526761) (lf 1523770) (lf 97318524526761) (lf 97318524526761)) (lf 1477220814650114056) (lf 9371954918370892693662)) (node (node (lf 10805829787) (lf 3211569) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184537) (lf 128658162139236) (lf 136902151184537) (lf 136902151184537)) (lf 15906480331) (lf 132506789159081)) (node (node (lf 10773348923201055662114) (lf 3359063) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738356244527) (lf 51132995624981) (lf 139104396091621)))) (node (node (node (node (lf 1335443) (lf 69826438324271) (lf 1335443) (lf 1335443)) (node (lf 95668787273890) (lf 3473761) (lf 95668787273890) (lf 95668787273890)) (lf 140200686117051) (lf 1540278906820018198)) (node (node (lf 116558702747794) (lf 1720444884026638398) (lf 116558702747794) (lf 116558702747794)) (node (lf 11879686315) (lf 123155503644696) (lf 11879686315) (lf 11879686315)) (lf 46734412161093) (lf 68725987057741)) (node (node (lf 102815008792731) (lf 3178773) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959873587) (lf 119860189937736) (lf 3959873587) (lf 3959873587)) (lf 119311039013001) (lf 7181475939)) (node (node (lf 10625756950164884652056) (lf 3277117) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 105016045559963) (lf 13893198023) (lf 13355938164155175485482))) (node (node (node (lf 147339658756124) (lf 62129856946257) (lf 147339658756124) (lf 147339658756124)) (node (lf 97318121824393) (lf 3162479) (lf 97318121824393) (lf 97318121824393)) (lf 9371810785588751483038) (lf 136904298930391)) (node (node (lf 100615582834835) (lf 16980582641) (lf 100615582834835) (lf 100615582834835)) (node (lf 3154468903) (lf 125355600674856) (lf 3154468903) (lf 3154468903)) (lf 125908377247941) (lf 69825498701903)) (node (node (lf 1946378261) (lf 3195163) (lf 1946378261) (lf 1946378261)) (node (lf 169328817618964) (lf 136353669906516) (lf 169328817618964) (lf 169328817618964)) (lf 12175328519692063703115) (lf 59930162274341)) (node (node (lf 1335331) (lf 3227973) (lf 1335331) (lf 1335331)) (lf 35738222026781) (lf 12396644407632502292552) (lf 1941613))) (node (node (node (lf 3422724115) (lf 8892402629997261095088) (lf 3422724115) (lf 3422724115)) (node (lf 32438613270563) (lf 3252619) (lf 32438613270563) (lf 32438613270563)) (lf 12953575601) (lf 8265118743802991411352)) (node (node (lf 18143619768329) (lf 3162371) (lf 18143619768329) (lf 18143619768329)) (node (lf 8781505959783715651750) (lf 128655075131446) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393167559) (lf 123710025162911)) (node (node (lf 846764701413228692) (lf 3309863) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 855785096552530070) (lf 131956025983066) (lf 855785096552530070) (lf 855785096552530070)) (lf 5167996997) (lf 1062977070778040484)) (node (node (lf 12013887651) (lf 3457359) (lf 12013887651) (lf 12013887651)) (lf 106115557187741) (lf 5839167571) (lf 68726792429613))) (node (node (node (lf 1677893651) (lf 136904768684216) (lf 1677893651) (lf 1677893651)) (node (lf 837765199746654370) (lf 3539325) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644392003) (lf 14899962010)) (node (node (lf 119307817394325) (lf 3211529) (lf 119307817394325) (lf 119307817394325)) (node (lf 132503030849705) (lf 138550948364346) (lf 132503030849705) (lf 132503030849705)) (lf 119310502125765) (lf 53332689952801)) (node (node (lf 10671579287) (lf 3391797) (lf 10671579287) (lf 10671579287)) (node (lf 1116998273120780440) (lf 139653278580836) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 1062963875027697860) (lf 1080992018976014504)) (node (node (lf 125905692598437) (lf 3539287) (lf 125905692598437) (lf 125905692598437)) (lf 35738356211743) (lf 1531274456545771540) (lf 139104396091565)))) (node (node (node (node (lf 1122313) (lf 132507192090831) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 3309923) (lf 1384489) (lf 1384489)) (lf 140200686117039) (lf 119311441649815)) (node (node (lf 47830433718291) (lf 17114587327) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686309) (lf 131951596797976) (lf 11879686309) (lf 11879686309)) (lf 11953868503918762827842) (lf 105180088500219139439820828)) (node (node (lf 120409073885339) (lf 3162391) (lf 120409073885339) (lf 120409073885339)) (node (lf 3959840787) (lf 128656283091016) (lf 3959840787) (lf 3959840787)) (lf 8560262138234951729288) (lf 7181459491)) (node (node (lf 106113677910169) (lf 3277119) (lf 106113677910169) (lf 106113677910169)) (lf 105015911276715) (lf 16040714439) (lf 130307900334283))) (node (node (node (lf 13691617436) (lf 1657386792662171728) (lf 13691617436) (lf 13691617436)) (node (lf 128104984289445) (lf 3342703) (lf 128104984289445) (lf 128104984289445)) (lf 35738356260913) (lf 136903762043033)) (node (node (lf 118209782161559) (lf 16980517057) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449468967) (lf 136350717116456) (lf 7449468967) (lf 7449468967)) (lf 1026937276964839618) (lf 52232909938719)) (node (node (lf 4093911069) (lf 3178785) (lf 4093911069) (lf 4093911069)) (node (lf 1499191) (lf 123159664394326) (lf 1499191) (lf 1499191)) (lf 129206375243971) (lf 13134568224772871192612)) (node (node (lf 2886000675) (lf 3227975) (lf 2886000675) (lf 2886000675)) (lf 8389107771) (lf 123709085573321) (lf 62129722712109))) (node (node (node (lf 5570224147) (lf 203416228479026) (lf 5570224147) (lf 5570224147)) (node (lf 58827831861283) (lf 3449251) (lf 58827831861283) (lf 58827831861283)) (lf 12953559201) (lf 52233044189267)) (node (node (lf 1261025489527685128) (lf 3227907) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 62126769446959) (lf 139650191573046) (lf 62126769446959) (lf 62126769446959)) (lf 117661570236615) (lf 140202699612367)) (node (node (lf 4228128799) (lf 3457321) (lf 4228128799) (lf 4228128799)) (node (lf 106115288719529) (lf 125359358771296) (lf 106115288719529) (lf 106115288719529)) (lf 6241787981) (lf 136905372803301)) (node (node (lf 2751766563) (lf 3195219) (lf 2751766563) (lf 2751766563)) (lf 139101174472877) (lf 6107619411) (lf 139104396091627))) (node (node (node (lf 5704425491) (lf 208915598770236) (lf 5704425491) (lf 5704425491)) (node (lf 1053944579064422562) (lf 3441023) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15235326147) (lf 53332555817045)) (node (node (lf 6789122479188201341064) (lf 3195149) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607917) (lf 117660629778496) (lf 132504104607917) (lf 132504104607917)) (lf 128107132035271) (lf 12986944728738600452128)) (node (node (lf 14966579351) (lf 3522869) (lf 14966579351) (lf 14966579351)) (node (lf 34638710399019) (lf 2064508) (lf 34638710399019) (lf 34638710399019)) (lf 6376005711) (lf 1925227)) (node (node (lf 125355869667493) (lf 3490139) (lf 125355869667493) (lf 125355869667493)) (lf 34638576148527) (lf 119311307415701) (lf 9298240007368016167084)))) (node (node (node (node (lf 145140367032329) (lf 140203773485263) (lf 145140367032329) (lf 145140367032329)) (node (lf 10920688686960707141640) (lf 3457381) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 140200551866551) (lf 122060287959190)) (node (node (lf 30238650327059) (lf 17114833121) (lf 30238650327059) (lf 30238650327059)) (node (lf 15906218149) (lf 100066832859176) (lf 15906218149) (lf 15906218149)) (lf 117111478853827) (lf 1826911)) (node (node (lf 120409073868947) (lf 3326231) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550824099) (lf 139651399532616) (lf 12550824099) (lf 12550824099)) (lf 50032947060803) (lf 15369789603)) (node (node (lf 123705863938201) (lf 3440961) (lf 123705863938201) (lf 123705863938201)) (lf 855787295844221098) (lf 53331750412365) (lf 131407411962027))) (node (node (node (lf 148439304618014) (lf 1657386792527724592) (lf 148439304618014) (lf 148439304618014)) (node (lf 128104984289417) (lf 3457393) (lf 128104984289417) (lf 128104984289417)) (lf 1441187619047702576) (lf 136903762026697)) (node (node (lf 819742003801809042) (lf 16711950529) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819243183) (lf 105565330604086) (lf 12819243183) (lf 12819243183)) (lf 47833655337027) (lf 69825364418591)) (node (node (lf 6241624093) (lf 3391779) (lf 6241624093) (lf 6241624093)) (node (lf 101717107957927) (lf 131955757547606) (lf 101717107957927) (lf 101717107957927)) (lf 129207314800843) (lf 130307497681093)) (node (node (lf 87650737709102135901454371) (lf 3424585) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4362575901) (lf 132505178579145) (lf 68726792478797))) (node (node (node (lf 10134659219) (lf 3080313) (lf 10134659219) (lf 10134659219)) (node (lf 129204361732267) (lf 3187075) (lf 129204361732267) (lf 129204361732267)) (lf 1597507) (lf 52232909905947)) (node (node (lf 101715094462613) (lf 3350935) (lf 101715094462613) (lf 101715094462613)) (node (lf 11215908654132681343016) (lf 117660227125306) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 44535120453641) (lf 9371954918371161194702)) (node (node (lf 6375596059) (lf 3244331) (lf 6375596059) (lf 6375596059)) (node (lf 136901614297257) (lf 136354475212896) (lf 136901614297257) (lf 136901614297257)) (lf 7315628109) (lf 136904835899561)) (node (node (lf 3020234789) (lf 3424597) (lf 3020234789) (lf 3020234789)) (lf 1135012671898730652) (lf 6107586579) (lf 130307900350669))) (node (node (node (lf 5704491029) (lf 1711436585126035516) (lf 5704491029) (lf 5704491029)) (node (lf 4094009387) (lf 92369177608216) (lf 4094009387) (lf 4094009387)) (lf 1017924579749298371) (lf 51133398294605)) (node (node (lf 7969822190145161576584) (lf 3326221) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1080969475564880044) (lf 1572928) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 128106595147913) (lf 123710025179297)) (node (node (lf 35736342749209) (lf 3506487) (lf 35736342749209) (lf 35736342749209)) (node (lf 34638576115739) (lf 138554169589866) (lf 34638576115739) (lf 34638576115739)) (lf 7449731147) (lf 59930565173323)) (node (node (lf 30239724216359) (lf 3277149) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705567) (lf 118761551593620) (lf 9298240007367613317292))))) (node (node (node (node (node (lf 548883) (lf 69826572574799) (lf 548883) (lf 548883)) (node (lf 100616656707747) (lf 3375457) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405495) (lf 52232641372183)) (node (node (lf 117108525703317) (lf 210015244632158) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094009381) (lf 116558433779736) (lf 4094009381) (lf 4094009381)) (lf 46734412128323) (lf 53332555767885)) (node (node (lf 50031738707987) (lf 3293455) (lf 50031738707987) (lf 50031738707987)) (node (lf 483379) (lf 139650862661696) (lf 483379) (lf 483379)) (lf 119310502109321) (lf 15101206689)) (node (node (lf 53330676293661) (lf 3522875) (lf 53330676293661) (lf 53330676293661)) (node (lf 11584834533905444192282) (lf 138555109113976) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14027448523) (lf 13355938164705535475754))) (node (node (node (lf 368669) (lf 1144046262788145326) (lf 368669) (lf 368669)) (node (lf 101716168335525) (lf 3457387) (lf 101716168335525) (lf 101716168335525)) (lf 7084410014100092207262) (lf 136903762043093)) (node (node (lf 10256777031044749778962) (lf 17114734817) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 3288719399) (lf 117659019165736) (lf 3288719399) (lf 3288719399)) (lf 117111747322053) (lf 53332690001999)) (node (node (lf 981886983952621714) (lf 3490073) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3422855189) (lf 1736788) (lf 3422855189) (lf 3422855189)) (lf 58829979607107) (lf 59930162520133)) (node (node (lf 1008911880453079196) (lf 3391811) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1548349) (lf 62127843418185) (lf 1071986469458493610))) (node (node (node (lf 1204243) (lf 16175177905) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123400) (lf 3473779) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691389105) (lf 136904298930329)) (node (node (lf 1253401) (lf 1144052859925168320) (lf 1253401) (lf 1253401)) (node (lf 12819226791) (lf 123157516910646) (lf 12819226791) (lf 12819226791)) (lf 1468220762757849154) (lf 123710025195679)) (node (node (lf 10805813397) (lf 3162407) (lf 10805813397) (lf 10805813397)) (node (lf 100617327796375) (lf 125358956118106) (lf 100617327796375) (lf 100617327796375)) (lf 1053962173398212802) (lf 128108474179749)) (node (node (lf 11476983971) (lf 3244363) (lf 11476983971) (lf 11476983971)) (lf 8389107741) (lf 1080987069898670284) (lf 68727060930637))) (node (node (node (lf 12013756563) (lf 16712016089) (lf 12013756563) (lf 12013756563)) (node (lf 129204361715875) (lf 3441021) (lf 129204361715875) (lf 129204361715875)) (lf 5033746499) (lf 12765570287405265141786)) (node (node (lf 119309428007063) (lf 3547567) (lf 119309428007063) (lf 119309428007063)) (node (lf 106114751783085) (lf 128655343566906) (lf 106114751783085) (lf 106114751783085)) (lf 1477224663142154248) (lf 1843297)) (node (node (lf 10805829783) (lf 3244337) (lf 10805829783) (lf 10805829783)) (node (lf 136901614182553) (lf 131956697071716) (lf 136901614182553) (lf 136901614182553)) (lf 14027432133) (lf 136904835670185)) (node (node (lf 95119098552483) (lf 3408215) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244511) (lf 46734814781461) (lf 132507057823949)))) (node (node (node (node (lf 1597587) (lf 13503521126143666798638) (lf 1597587) (lf 1597587)) (node (lf 100066833784994) (lf 3490145) (lf 100066833784994) (lf 100066833784994)) (lf 106115691372719) (lf 1540282755446259734)) (node (node (lf 116558702772373) (lf 1720444884026638398) (lf 116558702772373) (lf 116558702772373)) (node (lf 11611234469) (lf 125354526933016) (lf 11611234469) (lf 11611234469)) (lf 55530505183301) (lf 68725987057693)) (node (node (lf 120407194837147) (lf 3195157) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691405347) (lf 123158724870216) (lf 3691405347) (lf 3691405347)) (lf 8560262142083443769540) (lf 6778806339)) (node (node (lf 10625756967207516225564) (lf 3309885) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 103916399648939) (lf 14966972619) (lf 131407546245347))) (node (node (node (lf 1417373) (lf 62129856946225) (lf 1417373) (lf 1417373)) (node (lf 128104984289447) (lf 3211631) (lf 128104984289447) (lf 128104984289447)) (lf 9371810785588483047582) (lf 123709622509721)) (node (node (lf 118207768879251) (lf 16980582625) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228243499) (lf 1376296) (lf 4228243499) (lf 4228243499)) (lf 954875284611965122) (lf 69825498701855)) (node (node (lf 4093878299) (lf 3244315) (lf 4093878299) (lf 4093878299)) (node (lf 169328146415636) (lf 138552693194836) (lf 169328146415636) (lf 169328146415636)) (lf 120410416455883) (lf 1603340847750594628)) (node (node (lf 2617548835) (lf 3342661) (lf 2617548835) (lf 2617548835)) (lf 68723839311931) (lf 12396716465226540220488) (lf 62129722712165))) (node (node (node (lf 5570207763) (lf 811091) (lf 5570207763) (lf 5570207763)) (node (lf 58827831877675) (lf 3375481) (lf 58827831877675) (lf 58827831877675)) (lf 12953575585) (lf 9150593986187843141784)) (node (node (lf 18143619751945) (lf 3187075) (lf 18143619751945) (lf 18143619751945)) (node (lf 1450033) (lf 131953610063926) (lf 1450033) (lf 1450033)) (lf 118211393151171) (lf 122610245099727)) (node (node (lf 1302559) (lf 3375401) (lf 1302559) (lf 1302559)) (node (lf 828762948696850582) (lf 136354072559706) (lf 828762948696850582) (lf 828762948696850582)) (lf 6241755211) (lf 1044961022799544484)) (node (node (lf 15235113123) (lf 3178833) (lf 15235113123) (lf 15235113123)) (lf 139101174472891) (lf 6107603027) (lf 110016382146554406048989228))) (node (node (node (lf 46730922074131) (lf 2072701) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053937981860438178) (lf 3359103) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97322144410151951708749891) (lf 122060489179290)) (node (node (lf 101715094446217) (lf 3227913) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607919) (lf 139650460008506) (lf 132504104607919) (lf 132504104607919)) (lf 128106595147973) (lf 53332555735073)) (node (node (lf 12819095707) (lf 3424565) (lf 12819095707) (lf 12819095707)) (node (lf 1116994424628641944) (lf 1917034) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 1695823) (lf 1117020815994978472)) (node (node (lf 94569275629730) (lf 3359067) (lf 94569275629730) (lf 94569275629730)) (lf 69823350956087) (lf 1531270608053633044) (lf 139104127590605)))) (node (node (node (node (lf 40134926082057) (lf 132507192090799) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 3375461) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117023) (lf 122609976533143)) (node (node (lf 30238650343447) (lf 140203706269886) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685025453) (lf 136349643374616) (lf 12685025453) (lf 12685025453)) (lf 11953940561512800755778) (lf 105181121531399715726917660)) (node (node (lf 102815008776339) (lf 3211543) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550856883) (lf 131954818023496) (lf 12550856883) (lf 12550856883)) (lf 8560262142083443769480) (lf 13060772240729089523746)) (node (node (lf 123705863954585) (lf 3350935) (lf 123705863954585) (lf 123705863954585)) (lf 105015911276699) (lf 16040845519) (lf 130307900334251))) (node (node (node (lf 385055) (lf 1657386792662171696) (lf 385055) (lf 385055)) (node (lf 128105521160357) (lf 3375473) (lf 128105521160357) (lf 128105521160357)) (lf 35738356260897) (lf 123709622493385)) (node (node (lf 100615985488019) (lf 16980385985) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449600047) (lf 138549740404776) (lf 7449600047) (lf 7449600047)) (lf 1026937276964864197) (lf 69825364451407)) (node (node (lf 6241394717) (lf 3211553) (lf 6241394717) (lf 6241394717)) (node (lf 1396149973036711974) (lf 125358687682646) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 129207314784459) (lf 1603340847750348836)) (node (node (lf 3422871587) (lf 3342663) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 132505178595529) (lf 68726792478821))) (node (node (node (lf 3422773267) (lf 1859763) (lf 3422773267) (lf 3422773267)) (node (lf 10994520702001000833058) (lf 3473785) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12953526433) (lf 52233044189259)) (node (node (lf 1261025489527668744) (lf 3260675) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 62125695672361) (lf 105565599039546) (lf 62125695672361) (lf 62125695672361)) (lf 117661570228418) (lf 140202699612319)) (node (node (lf 6375612447) (lf 3522857) (lf 6375612447) (lf 6375612447)) (node (lf 106115288719513) (lf 1835104) (lf 106115288719513) (lf 106115288719513)) (lf 7315529805) (lf 132506789388489)) (node (node (lf 55528088969251) (lf 3277139) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472861) (lf 5839151171) (lf 132507057873101))) (node (node (node (lf 1946361877) (lf 208915598639164) (lf 1946361877) (lf 1946361877)) (node (lf 1417261) (lf 3473791) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 53332555817037)) (node (node (lf 7969714099905612644488) (lf 3244301) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132504104607913) (lf 119859653066816) (lf 132504104607913) (lf 132504104607913)) (lf 114912455614601) (lf 1585320401457250336)) (node (node (lf 14966841503) (lf 3359031) (lf 14966841503) (lf 14966841503)) (node (lf 34638710399003) (lf 2080894) (lf 34638710399003) (lf 34638710399003)) (lf 7449747535) (lf 61030211084387)) (node (node (lf 1368103) (lf 3178845) (lf 1368103) (lf 1368103)) (lf 34638576148511) (lf 14497259716) (lf 8855504637150434525356)))) (node (node (node (node (lf 110512261243017) (lf 140203773485231) (lf 110512261243017) (lf 110512261243017)) (node (lf 1333091880732508196) (lf 3506533) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 140200551866543) (lf 118761685827734)) (node (node (lf 47830836371475) (lf 17114833089) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906349229) (lf 102265856147496) (lf 15906349229) (lf 15906349229)) (lf 125907571876035) (lf 53332690034775)) (node (node (lf 837756402579759250) (lf 3375385) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12550824083) (lf 117661971955796) (lf 12550824083) (lf 12550824083)) (lf 58829040083011) (lf 15772442819)) (node (node (lf 123708011454621) (lf 3473729) (lf 123708011454621) (lf 123708011454621)) (lf 855787295844221082) (lf 53331750412361) (lf 131407411765419))) (node (node (node (lf 1433759) (lf 16175194349) (lf 1433759) (lf 1433759)) (node (lf 6789194545579406164104) (lf 3482023) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1441187619047702560) (lf 119311307448473)) (node (node (lf 963857191877664914) (lf 16175079617) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16040468655) (lf 109963377180726) (lf 16040468655) (lf 16040468655)) (lf 47834058006599) (lf 105784551419033653416149022)) (node (node (lf 85837127663781805736280084) (lf 3178789) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101717107957911) (lf 136353804124246) (lf 101717107957911) (lf 101717107957911)) (lf 129207314768067) (lf 130307497681061)) (node (node (lf 11208532131) (lf 3457353) (lf 11208532131) (lf 11208532131)) (lf 8389140541) (lf 132506252353741) (lf 68726792478765))) (node (node (node (lf 10403094675) (lf 3080313) (lf 10403094675) (lf 10403094675)) (node (lf 102815948431523) (lf 3219847) (lf 102815948431523) (lf 102815948431523)) (lf 4765294659) (lf 12765570287955625001034)) (node (node (lf 119307280507029) (lf 3416479) (lf 119307280507029) (lf 119307280507029)) (node (lf 11216124826914795126824) (lf 119859250413626) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 44535120437257) (lf 8265145767599913156766)) (node (node (lf 4228112407) (lf 3260715) (lf 4228112407) (lf 4228112407)) (node (lf 136901614297241) (lf 138553498501216) (lf 136901614297241) (lf 136901614297241)) (lf 100344827939109294114947140) (lf 128108474212521)) (node (node (lf 55528357437477) (lf 3473749) (lf 55528357437477) (lf 55528357437477)) (lf 1135012671898615964) (lf 102157552558725185994768402) (lf 130307900350637))) (node (node (node (lf 10182981046451145187346) (lf 16980484285) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7315234859) (lf 100065759117336) (lf 7315234859) (lf 7315234859)) (lf 1613893) (lf 68725718605909)) (node (node (lf 7969822190145161560200) (lf 3162383) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1080969475564880040) (lf 128655746220096) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 119311039013061) (lf 15101321425)) (node (node (lf 53328528793625) (lf 3359035) (lf 53328528793625) (lf 53328528793625)) (node (lf 94902964506261946789871642) (lf 139653681234026) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 6375989319) (lf 59930565173291)) (node (node (lf 30239724199971) (lf 3342685) (lf 30239724199971) (lf 30239724199971)) (lf 69823216672815) (lf 14295793812) (lf 1957999))))) (node (node (node (node (node (lf 548899) (lf 69826572574767) (lf 548899) (lf 548899)) (node (lf 100617059377319) (lf 3408225) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405487) (lf 1540282755446358086)) (node (node (lf 85772108734610) (lf 210015244632126) (lf 85772108734610) (lf 85772108734610)) (node (lf 7315234853) (lf 117657945423896) (lf 7315234853) (lf 7315234853)) (lf 55530505150531) (lf 68725987057749)) (node (node (lf 10404224882845128286226) (lf 3326223) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 417827) (lf 116561655005256) (lf 417827) (lf 417827)) (lf 128106595131529) (lf 1013431976446263456)) (node (node (lf 53330676293657) (lf 3178813) (lf 53330676293657) (lf 53330676293657)) (node (lf 105016045559987) (lf 139654620758136) (lf 105016045559987) (lf 105016045559987)) (lf 14027448519) (lf 13355938164705535279146))) (node (node (node (lf 630813) (lf 1144045712696787118) (lf 630813) (lf 630813)) (node (lf 128104447402149) (lf 3309933) (lf 128104447402149) (lf 128104447402149)) (lf 9371810785588751548590) (lf 119311441764505)) (node (node (lf 10256777044239291965458) (lf 17114734785) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4228259887) (lf 119858042454056) (lf 4228259887) (lf 4228259887)) (lf 125907840344261) (lf 69825498701911)) (node (node (lf 1286173) (lf 3522841) (lf 1286173) (lf 1286173)) (node (lf 4093943829) (lf 128657088397396) (lf 4093943829) (lf 4093943829)) (lf 12175256455500821782594) (lf 59930162520101)) (node (node (lf 1008911880453079192) (lf 3178821) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 4362575931) (lf 62128917192781) (lf 1062978719843958954))) (node (node (node (lf 1543675923) (lf 16175145169) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034107016) (lf 3506547) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12953575609) (lf 136903761928345)) (node (node (lf 18143619768341) (lf 1144050660901912768) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452263) (lf 125356540198966) (lf 16040452263) (lf 16040452263)) (lf 113812943986883) (lf 123710025162959)) (node (node (lf 12684894365) (lf 3211559) (lf 12684894365) (lf 12684894365)) (node (lf 105015642742935) (lf 1785946) (lf 105015642742935) (lf 105015642742935)) (lf 1679437) (lf 130307497435301)) (node (node (lf 12013854883) (lf 3342667) (lf 12013854883) (lf 12013854883)) (lf 95509714830349899919622172) (lf 1080987069898670280) (lf 68727060930605))) (node (node (node (lf 801725406134829203) (lf 16712016057) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 129205167055019) (lf 3473789) (lf 129205167055019) (lf 129205167055019)) (lf 5570617411) (lf 122610245001371)) (node (node (lf 88520954912905) (lf 3383707) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030849709) (lf 131953878499386) (lf 132503030849709) (lf 132503030849709)) (lf 1477224663142137864) (lf 53332690051153)) (node (node (lf 12819112095) (lf 3309873) (lf 12819112095) (lf 12819112095)) (node (lf 864792845495894168) (lf 136354743648356) (lf 864792845495894168) (lf 864792845495894168)) (lf 15906513101) (lf 1117024664621449416)) (node (node (lf 125905424130211) (lf 3424599) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956091) (lf 51132995510293) (lf 132507057823917)))) (node (node (node (node (lf 1597603) (lf 13503584176538449985582) (lf 1597603) (lf 1597603)) (node (lf 100067236446375) (lf 3514795) (lf 100067236446375) (lf 100067236446375)) (lf 106115691372703) (lf 12617996332616565440534)) (node (node (lf 1237015) (lf 17114718431) (lf 1237015) (lf 1237015)) (node (lf 12684992683) (lf 1245208) (lf 12684992683) (lf 12684992683)) (lf 55531042054213) (lf 68725718556749)) (node (node (lf 102814874558611) (lf 3227925) (lf 102814874558611) (lf 102814874558611)) (node (lf 3691405331) (lf 125357748158536) (lf 3691405331) (lf 3691405331)) (lf 7969930299079227113608) (lf 6778806307)) (node (node (lf 88521357631641) (lf 3162431) (lf 88521357631641) (lf 88521357631641)) (lf 103916399648923) (lf 16040714443) (lf 131407546245323))) (node (node (node (lf 1679517) (lf 62129856716849) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 3285391) (lf 128105521160359) (lf 128105521160359)) (lf 9371806279240076607646) (lf 136903762043081)) (node (node (lf 100615985504407) (lf 16980582593) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449468971) (lf 128654135607336) (lf 7449468971) (lf 7449468971)) (lf 1026932878649893058) (lf 52232909938767)) (node (node (lf 6241361947) (lf 3277083) (lf 6241361947) (lf 6241361947)) (node (lf 1387141673934684180) (lf 139652204838996) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 129206509478091) (lf 1603340847750594596)) (node (node (lf 2885984291) (lf 3162439) (lf 2885984291) (lf 2885984291)) (lf 4094124077) (lf 114912858317001) (lf 68727060930667))) (node (node (node (lf 1812127763) (lf 811059) (lf 1812127763) (lf 1812127763)) (node (lf 32438747488291) (lf 3408249) (lf 32438747488291) (lf 32438747488291)) (lf 12953559225) (lf 9150593986187708924056)) (node (node (lf 1261025489527685140) (lf 3195139) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 35737416622121) (lf 136351656640566) (lf 35737416622121) (lf 35737416622121)) (lf 113263121064130) (lf 140202699612375)) (node (node (lf 2214846491) (lf 3408169) (lf 2214846491) (lf 2214846491)) (node (lf 855785096552431766) (lf 138553095848026) (lf 855785096552431766) (lf 855785096552431766)) (lf 7315497035) (lf 1062975421309026468)) (node (node (lf 8338730055520019054755) (lf 3211601) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021037) (lf 5704933443) (lf 110016824881924623630434348))) (node (node (node (lf 1946329107) (lf 68726792364093) (lf 1946329107) (lf 1946329107)) (node (lf 1053944579064430763) (lf 3383707) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13356277955) (lf 14698496154)) (node (node (lf 119307280490633) (lf 3260681) (lf 119307280490633) (lf 119307280490633)) (node (lf 106114751766697) (lf 109964048269376) (lf 106114751766697) (lf 106114751766697)) (lf 110514274869385) (lf 1585320401457348688)) (node (node (lf 14966579355) (lf 3473717) (lf 14966579355) (lf 14966579355)) (node (lf 1116998273120665752) (lf 1966192) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 5436465227) (lf 1117024664621220008)) (node (node (lf 125355601207458) (lf 3391835) (lf 125355601207458) (lf 125355601207458)) (lf 69823350956079) (lf 12544200348022960848916) (lf 139104127590573)))) (node (node (node (node (lf 145138219417609) (lf 140203907735759) (lf 145138219417609) (lf 145138219417609)) (node (lf 22542605918217) (lf 3391845) (lf 22542605918217) (lf 22542605918217)) (lf 105015911309487) (lf 122060287959238)) (node (node (lf 47830836387863) (lf 17114833145) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906250925) (lf 138548666662936) (lf 15906250925) (lf 15906250925)) (lf 11953940565911115702338) (lf 105181121517887267174711324)) (node (node (lf 120407194820755) (lf 3227927) (lf 120407194820755) (lf 120407194820755)) (node (lf 12282388643) (lf 136352864600136) (lf 12282388643) (lf 12282388643)) (lf 8560262142083443753096) (lf 15772459235)) (node (node (lf 123708011454623) (lf 3375425) (lf 123708011454623) (lf 123708011454623)) (lf 105015911211163) (lf 8781650092566125297862) (lf 130307900137643))) (node (node (node (lf 647199) (lf 13577312605488510795824) (lf 647199) (lf 647199)) (node (lf 128104447385737) (lf 3408241) (lf 128104447385737) (lf 128104447385737)) (lf 35738356162593) (lf 136904298930389)) (node (node (lf 118209782145171) (lf 16712081633) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702699) (lf 139649252048936) (lf 11879702699) (lf 11879702699)) (lf 1630279) (lf 69825364451359)) (node (node (lf 4093878293) (lf 3277089) (lf 4093878293) (lf 4093878293)) (node (lf 1396149973036711958) (lf 1753174) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 120410416439491) (lf 130307766132963)) (node (node (lf 6644097059) (lf 3375433) (lf 6644097059) (lf 6644097059)) (lf 68723570860061) (lf 132506252353743) (lf 59930565189709))) (node (node (node (lf 5570256915) (lf 1851570) (lf 5570256915) (lf 5570256915)) (node (lf 10994736874783114616866) (lf 3506553) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12953460897) (lf 52233044189211)) (node (node (lf 88520954929301) (lf 3293443) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446957) (lf 109963645616186) (lf 62126769446957) (lf 62126769446957)) (lf 1646665) (lf 140202699579599)) (node (node (lf 2080595991) (lf 3162411) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184567) (lf 128657893703776) (lf 136902151184567) (lf 136902151184567)) (lf 6241755205) (lf 132506789388457)) (node (node (lf 3020202019) (lf 3375445) (lf 3020202019) (lf 3020202019)) (lf 864795044787617948) (lf 5839151123) (lf 132507057873069))) (node (node (node (lf 46731190542357) (lf 1711436585126035516) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703019) (lf 3506559) (lf 3288703019) (lf 3288703019)) (lf 15235342531) (lf 68725987057755)) (node (node (lf 7969822190145161576596) (lf 3260685) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 864788446912544936) (lf 123158187999296) (lf 864788446912544936) (lf 864788446912544936)) (lf 128107668906183) (lf 1585320401323032608)) (node (node (lf 8191210140627843104918) (lf 3408183) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064487979) (lf 131957099724906) (lf 33539064487979) (lf 33539064487979)) (lf 5302214727) (lf 61030211084363)) (node (node (lf 25841275035683) (lf 3195229) (lf 25841275035683) (lf 25841275035683)) (lf 69823216705591) (lf 118761551593620) (lf 9298240007368015970476)))) (node (node (node (node (lf 11275534473) (lf 1144046262788374734) (lf 11275534473) (lf 11275534473)) (node (lf 1333088032240467976) (lf 3539301) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 140200551866527) (lf 122060220711062)) (node (node (lf 47832446984211) (lf 17114800369) (lf 47832446984211) (lf 47832446984211)) (node (lf 8707709976289488486564) (lf 105564391079976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111747289283) (lf 53332690034767)) (node (node (lf 981871590655615122) (lf 3408153) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 837769598262853778) (lf 119860995244116) (lf 837769598262853778) (lf 837769598262853778)) (lf 58829979623499) (lf 15772442787)) (node (node (lf 123708011454617) (lf 3506497) (lf 123708011454617) (lf 123708011454617)) (lf 855787295844155546) (lf 62127843434569) (lf 129207851638955))) (node (node (node (lf 1695903) (lf 16175194345) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123428) (lf 3359091) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1441187619047604256) (lf 136903762026649)) (node (node (lf 963870386017198226) (lf 1144052860462170336) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11745452199) (lf 116560447045686) (lf 11745452199) (lf 11745452199)) (lf 47834057990211) (lf 123710025195735)) (node (node (lf 10805813403) (lf 3195173) (lf 10805813403) (lf 10805813403)) (node (lf 105015777091751) (lf 138552827412566) (lf 105015777091751) (lf 105015777091751)) (lf 981897982156300482) (lf 125909316706469)) (node (node (lf 11476967587) (lf 3490121) (lf 11476967587) (lf 11476967587)) (lf 68723839311917) (lf 132506252353737) (lf 68727060930661))) (node (node (node (lf 12013707411) (lf 3080313) (lf 12013707411) (lf 12013707411)) (node (lf 129204227498147) (lf 3375485) (lf 129204227498147) (lf 129204227498147)) (lf 5033730115) (lf 12765570287955625000986)) (node (node (lf 119307817394327) (lf 3449251) (lf 119307817394327) (lf 119307817394327)) (node (lf 11216124835161333678124) (lf 123157785346106) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1477224663142154308) (lf 9371954918371161194654)) (node (node (lf 6375596055) (lf 3309867) (lf 6375596055) (lf 6375596055)) (node (lf 106115288604825) (lf 139653010145376) (lf 106115288604825) (lf 106115288604825)) (lf 14027432139) (lf 136905372803273)) (node (node (lf 6778331173) (lf 3490133) (lf 6778331173) (lf 6778331173)) (lf 1564735) (lf 1744981) (lf 139104127639757))) (node (node (node (lf 86321931657363) (lf 16980476092) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288703013) (lf 102264782405656) (lf 3288703013) (lf 3288703013)) (lf 42336097181763) (lf 51133398294557)) (node (node (lf 1269787) (lf 3211535) (lf 1269787) (lf 1269787)) (node (lf 1080969475564863656) (lf 131954281152576) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 128107132035269) (lf 15101321377)) (node (node (lf 53330676293663) (lf 3391803) (lf 53330676293663) (lf 53330676293663)) (node (lf 11584834534455804051498) (lf 136355548954736) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 7449731143) (lf 61030076801099)) (node (node (lf 1324083581899038754) (lf 3211615) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 69823216672799) (lf 118761551593620) (lf 69826572574827))))) (node (node (node (node (node (lf 141841429446674) (lf 69826438324303) (lf 141841429446674) (lf 141841429446674)) (node (lf 100617059360931) (lf 3440993) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405471) (lf 1540282755446358038)) (node (node (lf 116558434312338) (lf 210015244501054) (lf 116558434312338) (lf 116558434312338)) (node (lf 7315365933) (lf 119856968712216) (lf 7315365933) (lf 7315365933)) (lf 55531042021443) (lf 53332555767837)) (node (node (lf 10404368998033204142098) (lf 3391763) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 417811) (lf 117661166649416) (lf 417811) (lf 417811)) (lf 128107668971721) (lf 1859683)) (node (node (lf 10625612834976808796184) (lf 3244349) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 105016045559979) (lf 139654889193596) (lf 105016045559979) (lf 105016045559979)) (lf 14966989007) (lf 13355929156955920744490))) (node (node (node (lf 630829) (lf 1974385) (lf 630829) (lf 630829)) (node (lf 101716705222823) (lf 3342701) (lf 101716705222823) (lf 101716705222823)) (lf 9371810785588751548574) (lf 123709622509769)) (node (node (lf 87421443301523) (lf 17114603713) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449485359) (lf 123156577386536) (lf 7449485359) (lf 7449485359)) (lf 125908377215173) (lf 53332690001951)) (node (node (lf 2214830107) (lf 3162395) (lf 2214830107) (lf 2214830107)) (node (lf 169328817618980) (lf 131955623329876) (lf 169328817618980) (lf 169328817618980)) (lf 12175328513094859710530) (lf 55531981545509)) (node (node (lf 1008911880453062808) (lf 3195205) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 35738222026797) (lf 62128917192777) (lf 1071985919098699946))) (node (node (node (lf 1812111379) (lf 16175145137) (lf 1812111379) (lf 1812111379)) (node (lf 1400875) (lf 3539315) (lf 1400875) (lf 1400875)) (lf 106115691323553) (lf 9150593986187843240136)) (node (node (lf 13745439023113) (lf 1135043461647171776) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040583343) (lf 1490998) (lf 16040583343) (lf 16040583343)) (lf 118210990497987) (lf 140202833862871)) (node (node (lf 12684861589) (lf 3227943) (lf 12684861589) (lf 12684861589)) (node (lf 855785096552530086) (lf 128657491050586) (lf 855785096552530086) (lf 855785096552530086)) (lf 5436448843) (lf 1062977070778040516)) (node (node (lf 15235080355) (lf 3391821) (lf 15235080355) (lf 15235080355)) (lf 106115557187757) (lf 1080987069898653896) (lf 68726792429645))) (node (node (node (lf 1220629) (lf 16711884985) (lf 1220629) (lf 1220629)) (node (lf 129205167022243) (lf 3506557) (lf 129205167022243) (lf 129205167022243)) (lf 6644359235) (lf 14899962058)) (node (node (lf 101715631349909) (lf 3178761) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751783081) (lf 136351925076026) (lf 106114751783081) (lf 106114751783081)) (lf 114912455614661) (lf 53332690051105)) (node (node (lf 14966595743) (lf 3375413) (lf 14966595743) (lf 14966595743)) (node (lf 1116998273120780456) (lf 138553766936676) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 15906480325) (lf 1117024664621449384)) (node (node (lf 125905692565667) (lf 3490135) (lf 125905692565667) (lf 125905692565667)) (lf 35738356211759) (lf 1531274456545771588) (lf 139104396091597)))) (node (node (node (node (lf 13020446866) (lf 140203907735787) (lf 13020446866) (lf 13020446866)) (node (lf 100067236438178) (lf 3195235) (lf 100067236438178) (lf 100067236438178)) (lf 140200686117047) (lf 122610110881943)) (node (node (lf 30238247673875) (lf 17114718399) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906218155) (lf 128653061865496) (lf 15906218155) (lf 15906218155)) (lf 55531042086981) (lf 68725718556701)) (node (node (lf 120407060603027) (lf 3277077) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959840803) (lf 1638472) (lf 3959840803) (lf 3959840803)) (lf 8560226109437932765320) (lf 7181459523)) (node (node (lf 106113677910173) (lf 3211583) (lf 106113677910173) (lf 106113677910173)) (lf 103916399583387) (lf 14966972615) (lf 131407546245291))) (node (node (node (lf 1679533) (lf 62129722499121) (lf 1679533) (lf 1679533)) (node (lf 128104447402121) (lf 3309935) (lf 128104447402121) (lf 128104447402121)) (lf 1581121) (lf 119311441666201)) (node (node (lf 118208171548823) (lf 16980517089) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243495) (lf 131952670539816) (lf 4228243495) (lf 4228243495)) (lf 1026937276696404162) (lf 69825364451415)) (node (node (lf 2214830101) (lf 3440925) (lf 2214830101) (lf 2214830101)) (node (lf 169328817504276) (lf 119861129461846) (lf 169328817504276) (lf 169328817504276)) (lf 120410282221763) (lf 1603336999258325028)) (node (node (lf 6644080675) (lf 3211591) (lf 6644080675) (lf 6644080675)) (lf 4094124061) (lf 132505178595533) (lf 62129722712141))) (node (node (node (lf 3422740499) (lf 679987) (lf 3422740499) (lf 3422740499)) (node (lf 58827831894059) (lf 3424633) (lf 58827831894059) (lf 58827831894059)) (lf 12953559217) (lf 1794139)) (node (node (lf 1261021641035644936) (lf 3219847) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 62125695688745) (lf 138550679928886) (lf 62125695688745) (lf 62125695688745)) (lf 117661167575234) (lf 122610245099679)) (node (node (lf 2214846487) (lf 3424553) (lf 2214846487) (lf 2214846487)) (node (lf 855784546461073558) (lf 139652607492186) (lf 855784546461073558) (lf 855784546461073558)) (lf 5436448837) (lf 1062977070777794724)) (node (node (lf 1351717) (lf 3342673) (lf 1351717) (lf 1351717)) (lf 139100906021021) (lf 5704933395) (lf 132507057873125))) (node (node (node (lf 46731190509587) (lf 208915598770268) (lf 46731190509587) (lf 46731190509587)) (node (lf 1053944578930204834) (lf 3408255) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624713411) (lf 122060489179290)) (node (node (lf 119309428007061) (lf 3178765) (lf 119309428007061) (lf 119309428007061)) (node (lf 132503030833321) (lf 116561118134336) (lf 132503030833321) (lf 132503030833321)) (lf 119311039013063) (lf 1585320401457348640)) (node (node (lf 12819095703) (lf 3506485) (lf 12819095703) (lf 12819095703)) (node (lf 1531963) (lf 2031736) (lf 1531963) (lf 1531963)) (lf 5436465223) (lf 9150666052578913616040)) (node (node (lf 125355869642914) (lf 3440987) (lf 125355869642914) (lf 125355869642914)) (lf 69823350956063) (lf 1531274456545656852) (lf 9298240007368016167116)))) (node (node (node (node (lf 145140366901257) (lf 140203907735727) (lf 145140366901257) (lf 145140366901257)) (node (lf 26940786647049) (lf 3424613) (lf 26940786647049) (lf 26940786647049)) (lf 105015911309471) (lf 999917878962077846)) (node (node (lf 47832447000599) (lf 17114833137) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992677) (lf 139648178307096) (lf 12684992677) (lf 12684992677)) (lf 112713432342723) (lf 105181121531399715324264476)) (node (node (lf 120409073901723) (lf 3277079) (lf 120409073901723) (lf 120409073901723)) (node (lf 12282388627) (lf 138551887888456) (lf 12282388627) (lf 12282388627)) (lf 1663051) (lf 15369789635)) (node (node (lf 106113677893785) (lf 3408193) (lf 106113677893785) (lf 106113677893785)) (lf 102816351084699) (lf 1712209) (lf 131407411962059))) (node (node (node (lf 647215) (lf 1657386792661942320) (lf 647215) (lf 647215)) (node (lf 128105521225897) (lf 3441009) (lf 128105521225897) (lf 128105521225897)) (lf 35738221944865) (lf 123709622493337)) (node (node (lf 118209782210711) (lf 16712081601) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702695) (lf 102266795671606) (lf 11879702695) (lf 11879702695)) (lf 43435608825923) (lf 69825364418639)) (node (node (lf 6241361941) (lf 3326241) (lf 6241361941) (lf 6241361941)) (node (lf 1396146124410372118) (lf 128657222615126) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 129206509461699) (lf 128108474425541)) (node (node (lf 6644129827) (lf 3408201) (lf 6644129827) (lf 6644129827)) (lf 4362575917) (lf 123709085556937) (lf 59930565189677))) (node (node (node (lf 82814444134824463330082835) (lf 2039929) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102816082665643) (lf 3539321) (lf 102816082665643) (lf 102816082665643)) (lf 7121298999747529801888) (lf 51133398278171)) (node (node (lf 84122774184073) (lf 3326211) (lf 84122774184073) (lf 84122774184073)) (node (lf 62126769446953) (lf 116560715481146) (lf 62126769446953) (lf 62126769446953)) (lf 44535120453701) (lf 140202699579551)) (node (node (lf 4228112411) (lf 3195179) (lf 4228112411) (lf 4228112411)) (node (lf 101717107875993) (lf 131956428636256) (lf 101717107875993) (lf 101717107875993)) (lf 7315497029) (lf 136904835899593)) (node (node (lf 6778298403) (lf 3391829) (lf 6778298403) (lf 6778298403)) (lf 1135012671898730668) (lf 6107586627) (lf 139104127639781))) (node (node (node (lf 5704458261) (lf 1711436585126035516) (lf 5704458261) (lf 5704458261)) (node (lf 3020251173) (lf 3539327) (lf 3020251173) (lf 3020251173)) (lf 15235375299) (lf 53332555816989)) (node (node (lf 7969822186296669536392) (lf 3293453) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1080961229026328744) (lf 125357211287616) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 119310502125705) (lf 15101321433)) (node (node (lf 1318945) (lf 3424567) (lf 1318945) (lf 1318945)) (node (lf 33539064487963) (lf 136355146301546) (lf 33539064487963) (lf 33539064487963)) (lf 6375989323) (lf 61030211084331)) (node (node (lf 30239321546787) (lf 3244381) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705583) (lf 14497259668) (lf 9298226494919463764140)))) (node (node (node (node (lf 13423018121) (lf 1144046262788374702) (lf 13423018121) (lf 13423018121)) (node (lf 1333091880732508168) (lf 3359083) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 140200551833775) (lf 123709622509781)) (node (node (lf 47832447049751) (lf 17114800353) (lf 47832447049751) (lf 47832447049751)) (node (lf 1433647) (lf 109962437656616) (lf 1433647) (lf 1433647)) (lf 125907840311491) (lf 69825498701915)) (node (node (lf 981886983952629915) (lf 3424537) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094058533) (lf 123159530176596) (lf 4094058533) (lf 4094058533)) (lf 50033081278531) (lf 1053967672365564066)) (node (node (lf 864779649745649816) (lf 3522881) (lf 864779649745649816) (lf 864779649745649816)) (lf 846779546229620890) (lf 62128917192783) (lf 1071986469458690250))) (node (node (node (lf 1695919) (lf 16175177961) (lf 1695919) (lf 1695919)) (node (lf 8560081976655523119240) (lf 3391859) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1441187618913386528) (lf 136904298930377)) (node (node (lf 963870386419859607) (lf 1144052860462170304) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819226795) (lf 117659958689846) (lf 12819226795) (lf 12819226795)) (lf 1468216364308684866) (lf 123710025195727)) (node (node (lf 10537361557) (lf 3227941) (lf 10537361557) (lf 10537361557)) (node (lf 105015642841255) (lf 139652339056726) (lf 105015642841255) (lf 105015642841255)) (lf 1053955576194228418) (lf 130307766132933)) (node (node (lf 12013838499) (lf 3162443) (lf 12013838499) (lf 12013838499)) (lf 68723839311901) (lf 1008921229322191048) (lf 62129722662989))) (node (node (node (lf 10403111059) (lf 3080313) (lf 10403111059) (lf 10403111059)) (node (lf 129205167038635) (lf 3391869) (lf 129205167038635) (lf 129205167038635)) (lf 5570601027) (lf 12765570287955624935450)) (node (node (lf 101715094462601) (lf 3482023) (lf 101715094462601) (lf 101715094462601)) (node (lf 11216124835161333661736) (lf 125356808634426) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 12101424440460528091144) (lf 9371954918371161129118)) (node (node (lf 6375858207) (lf 3178801) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184553) (lf 1867876) (lf 136902151184553) (lf 136902151184553)) (lf 13758980293) (lf 136905372803241)) (node (node (lf 6778363941) (lf 3539285) (lf 6778363941) (lf 6778363941)) (lf 35738356244535) (lf 51132995625029) (lf 139104127639725))) (node (node (node (lf 117108257235091) (lf 2089087) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094042157) (lf 105563317338136) (lf 4094042157) (lf 4094042157)) (lf 46734143692867) (lf 68725718605901)) (node (node (lf 50031738724379) (lf 3244303) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466419) (lf 136352327729216) (lf 1466419) (lf 1466419)) (lf 114912455598217) (lf 15101272273)) (node (node (lf 35736342732825) (lf 3440955) (lf 35736342732825) (lf 35736342732825)) (node (lf 11584834534455804051482) (lf 138554572243056) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 7449862223) (lf 61030076801067)) (node (node (lf 1324087980348203042) (lf 3318163) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 96111964126363120197550110) (lf 1761367) (lf 62129856929871))))))
set_option maxRecDepth 524288 in
private def p2307645 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ca6c6c48d0bcd362e3fd88489b1317242f34d878b4e361634d86ec9b07070442a4d8199c6259a6bfc7fd110535f61ac834a9af7342c60a4d79874621f26bbc5c90bd135d64308bf30e5935ce2e48b8e9ae3061466d4d6f8e121cb26b6c3e518a935ae60d832e933f1c7c42a48e391c6267a6b4c7fd1acf1a9444148778b921a142f48cbb10ed35965c88d489ac70c2419a4b919722285a6b0c5a71061357e2d388389abb122c3954d5b8ba623226acc6990ccd355e04b8d5587be0cd26a9c68510dd354623d85fa9a9f1ea443e4d4d8d0e352e2e685cf176525ce38487b5091e1caa48dc97314da246a6a4c7b310e1351e3848d458f561caa6a1c17f00e603326a0c007128a233652d88cc97af061421f48cf919e121c5eb4d3f83062f165e280389a7b0a0c13e843e9a770c0419a4d398f662e7269bc17d07d210f269ac073065131be03b8c6e9a670e9421d4d3186060e9419348ef91de00a2697c3bb18c12e4e5c98a4e9a5b1724695c0770bd134a6246872a9197172403b8a190e55232646588c89a4f1ecc4374d2590b201dc691ca55187e17a2690c3bb10e5347e03b83289a3b1cac5c98a169a371eb468cc86f1893312452f4d178072202c48189ff145d092e12582510cba196c07f81030a4614745d9488987ca22224dfca59137d0f66237855f09610f5e1ec802b07ad34564398a5d11ca29ac5d04d1380c202e2622c3d3188934461a883469a1f343c5858629160d343e316863f166125a600980d289df1864277861c929b25344b44d0d8c4a186a685cbf310b1342646d8a050ddd341e10082409a0b080c1a54c4b989617aa4ddca3b1375340e3d487469a031bf407c4cff8d361bba67ec4a70bf933ee1fa8cb699f330dc5264cf787d6221267ac8e513c21812679c86f19e330ac52e4cef8c6221a2676c7a9106933ae4728a6b196d2536530894c99d31a94673c3eb110d3396610860493cb29444f24ce394da2782670c03907fe26464808a2d1321337e38a8854994b15c46524a0185ce115a482ca0111b300e446c890499bb0ec41bf4cdb8b4e1bca66cc8530f41335e08c866e99ab275c5308a0499a7213c2f548dd92d60dfc46e897e99a31bac2724ccf86020caa666c5a709c9332e34c8886999311b42664cc782320e82662c7e30061254e4718952929f29444a74cc39856284a660ccbd10e532fe354888a9937129c3a347e78fce326a65ecb9112d532ee5c889d898e7100c6394cb9862610641cd4cb78d4a221a65acc2b140532ce651891c99630b0c0204caf91ba281a656c6750ddd32ae65189969953238452a885c994f1aa43798ca58ae6220a651ca6112d1328634c8c9f9886220a64ec6bd0c3128565308a1499371fa4018494b975a252a64cca55124728344914c97894617ca64ac973192729b44ca4c9191ba293a493ca59124d323e5278a51133132364cc8c8b91ba293c42d4c89910e15fc4424c878daa0102642c039020e23f4494ca5b1251320e18983cb0735320663a896698ff0c4c1a4844d073531f642e8c7b985a221a63cc6050afa220a63bc803110531d64728a6b110d31ce189834898e329ac4728a33106531be2e485ea98db0eac439495191be2542635c6cb18d314e43374c67893a17ca632c7ed0061318e4728a6b1105318642f887318bf293462eca6114bd316e33a88db14be21ca62cc62310d1315e5d6896698ab1a7c4434c538d321862628c6cf0c39313e60d8326989b2394535888492e3238c4b84c4b93ae312646d8c47949a2172622c3d10061310e616885c9883217c5268a6112d20caa61fc8e113b928662f58a191476276a61ec32b1877277461cca0d12dd30de53089d6986b30ac4da4c3397c225b2618c861185f2214616ca4b185729b45354c29949e294451b4c278d9a1872612c67510e5251e524894698470df44bdc8e512f526f647089bc984327945288a70983f23fc4d8ca4913613076310861a9837217c5f8cbf112d13066496895b945a256a60bc30307620c9a60ac48d0e5d304e311861898230c045358a7111ca23744b3899512ee0ca421d80c50669303e4df8a59134930363a587490ace1f940184c0b8e961d242b384aa981316446004c0784ce1e9a602c7090f561e0a601c7090f661e0250fca5d14da287a600c2c700812ffe295804097fb1584147803097f70e343344bf984ae0e725fbc41d083601025fac71910a92fce50a8bf194c229325f7c07715112fb61938beb839e1d325f4c41d0dae224a5f3c39b17cb05cc3344be3823219a25f0c8df14312f7e04b833497ab2f544f04bdd8da62f6e368804097b3236c4b4832897af23340034bd591ca27525e9c74d0e8e1d640f54bb1800e077c5d84bd1879e2e9a5e7c319179b0c6c0074bcb8f421e9c14d8bc98ac200c25e3c81b103201025e2c8fd178700a45e0c8cf11e12efe4658071119323240034bbd8e3614ec3d24bbb8e362ee638e800e976f01c45dac0791767001c5d8c029119229644774baf94962eb65368972975300e42d48ba911f52eae5258858975329644e54ba78fbe1f740184ba58a722e8e368866697430fd44424b9f8f7a2e761dd88709737131429a84789733001c01c88cd14b623f25cbc8fd00712e560338064972721bc5c8c8dd14c52e3e428885b147a29b45254b8d88e211bc3cf4b8b8162186a5c4c13f0061) (ReplayFast.packedGroup 6 0x234e51688d291db28b447648d19492234249fca49127d24565248914921b292448648eb949223aa389ca5b0e2523e652d88f89393296c4fa49c194b627024abca5b12ad24f652d893c9217296c485498d94b226324aaca5912a9250e52c894292232964488490794a2241a4e3ca61147d156e530855a88d7298423541b994c206e202bca6100ad268e53089ec92fb29844be49a194da27aa4c1c9a1130524964d08924927328344f8458194761602428ca4710a124be5228850920f2904428490394862142389ca0f0e25240650887128bb7274c2ed48f993a2176a2c0c9c90b01156e4e3855a88d7268c23541b9927206e209dc92f0275015e48380568073240c01c48f5920200e2014c8f9005123ce479802891af23d4014400791ae001a46ac8d5000d234e469800691a323440034c078e3a301a6d8c0631b613b9638a8ee498ff106463f4e8b86c63a2a056c35301593be63ab8da69d2b0a2c74a4e298abe38a277bc75910d13bd614482f89de7061421d4ef1805e0f6a777c01b01f13bb629c866694d729ac4424eeb8a72165265accb50de5288e51d8a229dc73b8c42e4ee9803603ea773c7950cd925ae528896a9d8f0c6c1cd4a21949a23f65308a2091e33b2c403803911fa296c4788ec70f761ee40144ee58fb21e7c2af87469dc7297c5264ee182da0e6a76fc5d116353b7603480cc9db7204c40880409db31f4c3ea80309daf1ea44194ed584fe09f41934ed384be0e6247dc8fb00713b46147826a9d9f165c3794ecd89c6139422d84949d971a2c764c3c310e53b1e438886f07860f0434480289d8b0acc15883329d870ff4760c6ab110d3afe03983c306513a461658e909d7b04dc19448f7805227fc47b4ebb8d5e3ae62e886049d6f212c3954eb58f5a21c2759c67516393ac62d38dcb1acd3abe16582449d5b31744f14e6b9cd620c2755cd7f19e2377a754c68910dd26464c880389d4f23a4466c8cd000d3a9633a8dde97830b640148bc112c1336666c83989d4700a424888f3135329244d44ea1854a0a8c1994e9f84ca0e6274ec06706513a6e4278d92934f296c4d34e998f562c9274bc05b027e022274ac1bd03dd3a4e00d80f09d2305dc22b4e8f838a070c1cc4e8d90a61c5438c826b07313a2e00d864501f13a2633a886e9d0f33c44384a5f94c2297c4384e858c8a21a2741c2bd07413a062b087f49cff099c1cc4e7d898e186a73dc49b0e8d39e63d68b249cef1b344494e7582c204f40d04e738ec6369a738c76310d139be2e88b1c9cdb20cc735c8711cd3317451a4e67894a1d1a662c3a1073205045e547f18fca33123f7c7ef005e1fc2732c2d91cc700e447d895e935b29644d64e618e5a1ccc38584909cbf0c241fa837e9cbb2e844428e5b87ca2ae2649c02d00561fca213c16f02e6304a212c427007610924f0c1851b2610ec64989e09c17298c503868b1c1621ca72cc3fd1caf1ae44434e55858209aa729c6a30de615bc3024e51889a11041a34e4f805a00bc1ea4e4b86b602c472580f91c9b13e430d4e4b8286068c0b38618815b103405683489c932b8c1d58afa9c8f0f7c1994a3f947e2142722c4d70dd9390e0f287489c83010471fc16b0cd138f636b8c869b1b172c6c64e3b8ea21d3a71cc141006138de14983d49c6b107c0204e3386060c0455b4e318c4617da717c411008138b63848b6a91f7296447d4e2b8cda2d12714c46f0a7d389e4498409118d28a652c8a289c4b00e40508901145a245a711c303064d38863e0872c9c3f03146bb4e1d85ae20e2470c07711c2299a70dc7bd091a38664378e179976179a4ecca5113b1385630184e2942f294450b491f94a2247a709c3eb1c1d38463ce866e9c1f0c047048d209c1b298c4dcca511371382e09886ee9c13298c4bb83349c0f0fac6184e0594e22212701c7150e8d38063ce83a09bff018c08d4dfd8f7a21ba6fdc31310a937e61ae84569bef0f744424df58b4e061437a4df3985a220a6f8c7fb11090d061a088549bdf29cc41b8a39947628e26f6c5a709b933e642c8cf90bcd37ae3a98c9a98731a7c64f49dd93ba30e41944de988f6179a6f3c3e5110937963d58d6e99cb33944414979812e364c1f58979066923fe47f80389bc7348c19a4de18dea282e5068a0a9bbf1eb44374ddd943e1e0a6edc4990ec9376629d8bbd072e19ba6ebc3b110e537563cf88530735374e52688db91b6297c6904dd191b6297c4374b9390b61ef45c94dcf877637226e6ca6912e20c9a6e5c83114d729ac5368a329b9333c44394dc78ff637164378dc399e2220a6e0c6ef10e636fe62e8a049b7b0d6c07c4da99b52368a46fca3911be28243764dbb86020c9a6dcc0fd0cb936de0338db29b6b02c4686443388661bba6d9c47b0bf136c668488549b5f1e641d04dad90461e7a6d5c7a90e55307e60f80389b53293c42c4da78c5a21a26d2c0770655368e2d386ec9b430fac6738d9f8666348e538897794a225da619c1dd064e30cc60a4a3d9a46217a4f3c3a506fd25e64f38a0d12f123964728a3d10a13426004800b0e3d275e68489d6995f061442e86ef149f32bc5274d9d87ba221a470c8e113ba35da6cdc1dd065d366604b81850c0e27844728a030ddd365e0c286ee9b2b338c5254d93812e181a654c6071952279a6c8c9d5012e23944f086069b0336041944d8f85ae)) (q (ReplayFast.packedGroup 6 0x416419480711f0242344ba4f81866a3b147c080a2a11f2a4c42e8a4d211b25f41bf8c8506f9178e0ee89d91372324442e8b65167602c430e8619096a18bc58a85e3120e179c383847b0e99178e81385e30b421372845c931126623ec8169089994a1bb2843d06704a942161bf908381fa19a2840c48d0e6541fe3f38ba720ed30660838c1904a941f6443907b87ca2be283ccb630ffa2d8283bcafb0ffa2bf283ac709166d41ce1b0835514f541c62d286f0a0df3dec377506d8c5a1452835c83310620b3c7a85069925624b44ad825511a2419e2e6870f120d419603b8ef320c732ac1945061974e417e38e825d0f4141762e48606a0b70e940be843aa0b30c0c1d7905780f20ca282ac32902520dfa47cc8f9138d414e009821ea0a31e0c2a68788a09f24a44ab82550702011c083504d92ae2e5a825c7150fb61d32824c01309c940ee5268a57194625f4471903aa08f1efc2d288309f571c244048faaa0770c0c1f283a5207541163eb8e28a087077460d8e22a08307743994fc994ee238c537897d14e225ac18183e5074a3f2281fc6ef0de6154481ec02913f61a52642c2ad190940ee194837f08723bcc21d8047024e0b3481cc07b121a23fa7e3c0471f8d40de2c58e28a06b40bc1bf50338e16149a818c7fd174140be4c18a76a05b1a1c3418bc29fdb0c0c7f6502b8656212c2f1872ea0531684272502783a207646a5492193762482812c32b187617ba1b9c6710b960c0c03b8d2b13aa277c4d089710cba0dcc1944c3d80ee30f469550238b9a173c46450218d063fda80fcda3152140762e58b22a03702c407a50198d3202346095017a006271c80ac5d911a1404e1f28c7ca023019c2fb500f8f9a00a4513500d88b6130a805c85b185a3c5a804c6230be5401e312900581621862801c70f0bae271a800c1870de93ffe1d283289ffb18942f94ffb839e34c27fcc6731fef16843764ff58e961d1c14c81ea9fe73eec4434ff195623f345be4fef81620d227f6c3ad1fd707641934fe98442087c0d581fe9fcf0b5c5eb4fe5968a3f8e34f8b52820317642eb810117313f8616b88369fbf2dd42d38b109fbb26fc4774fdb8ea23f2c2d38b6c9f3317245388a7513b227947cc890699eb33d45254fd994161bb27ebcb251afe2c9a7eacc2111053f4e03b86710bd13f4665b8ef31f9f238c53b4fcd85ae10e27e5c757161d3f26194837f1de610ec0938047029a3f1e083807b121a24aa7e2c3f506693f0e484807a9f8322c457c4fbf8ffa30e27decb1905ae357a7ddca711f7332447d24fb7894211e27dac7b117853ece2e88b8e9f6317445a24faf949a3e927d6c2cf106d3eae3968b970f6a2f0a7d4c3f907ee2f127d3c85306913e9642d8b6e99d733ac5254fa3818a1bba7d0c10317653e7e48688f29f3b01ec46489089f372d4c34d8b449f33282c3028f950dd93e5e2498007800e26aa7cac4670ade179c26b854f1f093e4e18189c69ed33da40824f91860a3e3e468892a9f1b053c026812702093e2e24384be9f131c347bb4f8787a62e9a7c2c493134a26b425f4f8387ee38927c0c91511fd3dfe18a82089efb271c5374f758e1a1c2c2f38d77091a01c47ba4f7b830e3de646b89349eef15d47bac4bf000e26ca7b9c6831ee3123c2f34f6f963e2c7434d8b1a9edb24c40c349ef8b9619c437686ef194a23d449a8187024e04bc32e85e913b227ba7b5c3e5190228ea7b4c929172d3d9e2e886069ecb1bbc6538683178928ee1d28a3a9ec73d8c7b28b410d5e2cc27b2c69f0d4a2cba7b1cb5d167e1a6c5a74f6186120cca7afc2590f453d762c3858f0a253d6e00784750c353d661ef83ab08713d5e1338cc49eab2d645be8a930dde1bb40c08f5382f63d462d2859f17893d3e5718afb07be0dfa7a6c4fb0a0221227a5c0970c153d2656487b315893d1e0b6811c9e8b004c1104f4396ba19d45a74f418fe200c4254874c9e7f0b0416281cc9e7b2b345738f1717093cee1338ed90f413ce676c879e9e6f17dc2fd84990c953cd601f858b1e671e9c4f882689e63163c2c584789e5f161c2e24f2d8b1e134a795cb550cea2d1a78dce5b1e353ca61f283f51571396e4438f171cb53c867908f2796f61ecc5b44f259e2e2b2c6bf8ac89e4705b408d4f2196f63c645b44f1f9c5a3c763d9872a9e372b4c6738ab69e331c243954f079e0e2dd43d98b629e2f0fd44434f158b261b7c789c03b10453c462c988230dbb00ec37046d98dba00f436c4f0f907a20fc3cf4f0d8e362152785c17101753c260b880c09e0f1eb43de8b609e0b1c54250853b0bf61e7c4f8866d0fb22e22781cab115ce29645b24f0196a219d45a14eff857a010277eca4315893bee597867516613bd600681c90a7a1e9a4e9ca6113a5320e250800e94db02d41a44a61876221c252dc46f093a291a52cc3b10f7a290c528ccbd10e12926016811a948f1e7c4f887f8948b1d344f6c1bd13d9290e0ee8c1694832b141ad8a8a947f14ec29984ad0be5274e4e9886e94770c0c0ee8326945b0f7c21c4a11862a283e18b800e941b1c5425089ff8a7611e24fac75710d127c63cf828f0f4d27b614581ea93d7325421c49d395ba19d456d49d18806320a4c9c2b51de900a64c98028800f264c0034937932624da48cc993123100e64ff803891ab27fc46a48f5945a23d246bca2d11ad) (ReplayFast.packedGroup 6 0x1aac083892b121a44d403d513d8c9e44ee18183b11bae21c43448c232266221c5388a6f14ea247c4b5897d1416388c194837f06fa2f0c47788d703a2011c87e89cd12aa243c019803502aa053403d82550f5a1bcc06880130b5541567658a6314ba25ac4bd9054a273193c18183b12272221c5388a6f12d625dc62e897d066a375c1bf81550d1243f289cc64f06061a94899913516363174541863118a544de7658cbd1d7d44d635486ab06060ec48998a6314ba25ac4bd8c2b06520dfc1be888500d23212899c6a90d560c0c1d88dd710e21a246118bc311ee2e5c5129133110a29c4537896b12fa43f41bf513386060ec440482ad100a0df43e5897f12d6290a611c30318453e7e7cf807aa2632ca4897c85b06060ec45268a4b18ba328c4be8c2b1bae3b2c1bf88870d121aac87e4ff78d123fda78fc7711e3d44964898933172e061c8924d0d8c4a3432896c60b0c0a0144050512b87ca0fdc1fc8303076244ac42e8a4d1496295462e8ca312fa30ac4918dd71d9621c471183290d120a140348edd1786235c47788f711062e5c4968955144a23c440181070f960e040eb8254a2570ec442e8a4d1496295462e8ca31856282c6eb8ecb10e2388c3448285223144a65c88870a24f01142ea8606a2332f0c88c8b96a24b1bcc729856f0baa028430551238e2a1d32890c1d90659447e2cd86f29a1b02c41a48d0d062a0c5c2f9846d001d146e1fb83f906060ec4354888111fe2e5c4688bc3209e146c3dc870f0f01447655e8aef16422c6c58283551df1446e311863d150944663549089194a1a2488bcf7b0de544563bd8254a2270fdc1fc88f5172e24b48894edd87ee0fd41fc83030d521a9437388f5172e24b448b8bc304f60e0408390a51db9444e6eb8689076221c476583f707f20c0c5e188f104f61f241c0810700aa0004001871311c9444655e8a8321c22c6a26fc4df221f3ee4531510b894e1d3a26fcdd71d961a24885896b1372279464884dea21b17dc59444df86063fb446b890f07620ca40338bc314860fdc1fc885d16522d945cb86a90bee17ec23d84a7162a166c88680690026440c25b84dea21b2ca403d8a930096011431286071675442e327910712e2295c7d2510994222152883ca7112fe375c3448ecb07ee0fe418183b11c463fb487e81d1178623dc1c08b9712ba1aa412a88f1110543d61f283f707f243d2882c4a70be5440e7118fed03a22eca880c5d5009a181a87ac85d149a328c7f68bc3172e1aa487a50ff894217ca87ec3031fda0ca446b804721f724b408350f9800200142ed50f594e2281c49990f5172d43de60d8feca1eb32940c386f2a1e7054437750f191ee257412a50ef8606298c52e896b120e25ec1bf837d036e1dfc12a802303b2041c038832ca1db0c0c1d890e9191229c4537896b18ba25f482c8fed1bae0dfc34690df21d7249c47750e986060ec447a88fb125a43a46eb88710d1a1a3c4778c239fda09ec6118966a1d30c0c5318a5d12d625ec86f837ea1cf438457850e58efe0952871c079065943863189004a193074486450df860641641948071020d437619685e921b7074485c50d98b9e01c42f44c798d6e31e286bc57d0c0943562e48f830c0d434e34290d19892375a867c303076229345258c5d194625f46eb88711fda388c82c83290ab2074403885e111de23cc46888e5124e25543878107219b09541c050cb8d0a375c5338a0b14ba30ac531896b13b20fdc1fc83030762388c82c8fed0652074403890c9890642263549088890723ec2418b96a18f3d4437650c5896a1372037c8fb172e40b485c8a3d0bce123c24388ef00de2332861d0b919f101d647d8b97205a01d485c8a3c80eb01d4035848391de120c46650c18e1a1c2c46650bf8d4a417285ecb570ffa2d5285dd02d1a5642e62e685cf1199429602680a499a325bc4918c3f12da26ec5f08077002612348528cd112d142de23d874aa16b1c543a450b391f62e5c47f88d111de40b424150b1838609a27c1c3f91f05314e4ba8a6f066a221c0468c52a15f0c94698509990ba29346518fed20b229545058a4b18560744192909907f20fdc4408f64a0cb0e9483250ad8b922cfa855cb0307be2b42845c9dd1aed3d9684581871ec90866181885d149a328c195807700e23fb482c8a551416292c6158a5312a225f444288870d561aa4851909711f62e5c473893112be23bc494902d030e041c37a83830b4216940d8801705ba0862854c2490701429e19a8acca14b12342f3884b1829428e15382b10435427e1568bc49203271c2f584611201425e42e8a4d186e425a192c85d149630ac44386a90d5622145268ca320b225f461b81d10606427c4be8c3703b207440ee83030d0640b481388f7172e271c40482ad120211841be83250bd5427e849909f0b9a179c850c461138d427e46988d1125a23fc08382ad0705427607e837ea13723ec5cb88ef205a123c2f7509990ba29346519059149630ac61b8883110a1aac35483f7212f23ec47f8b9711de40b4241909311a1425642e8a4d19463fb482c8a55141630dc18188851cba0fdc47d88ff172e24c4477902d0906424c46881d1065601dc53f818701621bd430c85a10c5e2bb2849c5cf00e228f2241c5cd0906179a848cc9112fd4236181908d12ce2eb44bd83351f0201341bf508d8606))) (q (q (ReplayFast.packedGroup 6 0xeb446e8fec923b1a941928b3b0d061a1c37286a9110245ec84a902d11620eb47f68b7d12da259c4b782d3147225ec4918edd1069178e35286a90d561a6418185e316562ca45418b1b21ee216c5268a4b2076199c334897d175a2bbc07e88b1164e247455e83f517423d8476283830ffa07dc832cb971f73255c12a491d8162460a2f1c64f123a1a9435486ab0bc62e0c56683f5174242341d283ad15fe40b44588b97100a2df22f1c6a90bc524763528699123a2a4c59d80b12306199a79ec4730b12133248ec6a90c9e178e87b902d22f6086209dc64f06de04ec2f18f171e7a2a6455e90651f71178e18186ab0d521a942f18ab115422a6442e83f51742424c5268a4b186e328c5d68f811ec23b1403b8d2b172e0cac0d590b88bc71aa4355864f0606178c48e8b2b16522af442e90f707ea2e845268a4b2076328c4be8bad15de34d419a8f611d8a22c404781f7172e2c9c49489570ffa041c12a8382923b193c1928acd07ea2472192c6a90d56463c1fb83248bc71a9435486ab0606178c5958b29157a0fd45d0885b149a292c81d8ca3175a2bbc7c083351d8a22c40008003008a01445cb8b2720030cac4e387fd03ba1c4a2f1c64f16de46342f1821990b6293465190af0431178e42d8a551416324435486ab07ea0fdc1f28f29159e22c447d90f5159624c42d290008277193c18185e30276221c1fc83f707ca41945598ab115422a7442e80771162293452a8aaf1946282c82c83290dda0eb47a85065910e0f941fb83f91eaa2cac5948aef10ba43dc4588a4d14aa2c9c6518a0b1a6a431a7aac88707ca0fdc1fc8883060641945c18aff11622df4401917b12523d541d681d91fda30f44b385cf217225ec12483810046041a7aac07701863d5450389d912d642ec852c1d10655419642e918f14aa282c844413b82762aaa812c7d70e9904ee09d8b229a6b0c0c1d78d34827704ec48e4e038606419248ec64f16de0c9603b830310ba29346518325065504ee1f283f700ee1aa43558303231e2e0c57f917b11622df409d89d912d634ac86d832a82771aa435583f711fe245403b86a5066224741d7818120b204ec4b790a51246033248ec6990d561aa41fb918f22f61a9459d897f204a28dc503888100ee0c0c864891d1c05409618183ad03b230f433490b901fa42a2701c07701862f0c7a88e03011a033c41b906b042e155c8124e038c32187432684e909ea41ac82387a90f5e2d947018b76a1930c0c61b8ca321b23fb4864832aa31f01dc181885d21ee293461b8ca30656074403a45e39556178c8c4cb231f722dba8c3c3812133091c3d04fb9910e0f941fb83f921ee46347b2c85b14aa282c7b245e38d321aac35486a50bc62cac5948a83163602c442d861914aa40ec3178a0b15de0084582835311622c9c2d386f502ee03c474b86688bc73ee42f18884a11f401454945e3a11e25ac82c908f1922216c5498b8312d61a9434c8303213210bc1d28a3b118a388c1948b65039e1f842f15099a11e324442d86a516762a4c34c80b10c3218bc58a861d096a2e0c4ec90d913721aa4355864f0606426457f8a05116225f45be88050b4e2e5c26e89290912041c5e183ad06fd423e3528699060625fc84783af231a0dfc5498b3b01fa02c433791838c32187423985890c5e1332847c6a90d56193c18191831526424c10c83a5211d460e503899912fe1aa4355864f060642641d2843906fe0b345cb8929020e437c61d90d8a1331a94327909904322cea84cc6a90d561a6432780b10c3218bc10c8b8315fe2c544588b7d100a169c47d91868433426410c4fb99f72460c352918d1526462459d518d90ba2fc482c518980f20ebc1ee869901621864317802123120d4c84a5189816218740928349062a0c5c04480f102ee04ec07e866f08e6003a8c1ca072306009c87a8b6ea3070f941fb86a50d521aac8c18b3d15e222c447d91891671462e7a89000a3133d448c3c9312001425644083e50d521aac34c909515fd460e1f283f70d521aac34c917b11f62f0c49881870dea3d442d09183230b2a5453f88b11521460e05886190c5e2c5c8c0caed11622c4a8bfc3b310e209ec1be517d900a3eb28bdc3f907ee2e5a8bccca50afa138a7e2c3091f8945de0408148a2eb221c1fb83f910e621bc37690890766154c5e251738c7644128b8c3ab1de53e0e2be8f82a2df146432d516d9632368c5c0516b98ba375a759c6851d6545464be9150a2d3221c5378c5d22753db684486ef11f604bc7b651678d3e42243768b97178623342a385d70cb545965a58c491836322c88351638d0a375c52e897b18560df4442888719120ab435590e8a2c319d434f8dd722bf33c4443515d9fba149a8add0cb163a2ca48acc67521a1455e0aa804d020d45560af86a3172d454e0ab90fca2a3011c0258381138e0aac88a514f86060ec46eb88710ab2308c8a5812d026e0dfc8a6c32912d625fa4a6c3030762375c4388559129a452c09981371d7e32cc069514b8d22235c4fc494d83b23fb4140894d0441452609b914798360ca28a2c5590d2227ec87b8028a28700cc12a509f860629345258ca312fa30ac711837d110a0a1484f5141865a011c03d513f8816010289dd055227544ce899905586060ec482a513d8c9e0c0c1d8913d14c629744b5897b18560ca41bf8887008e) (ReplayFast.packedGroup 6 0x431e18a8bf493df0e8c6a7454b8cba152c331406d96de01b45b844e18026138210bcf650cd901b60368aaa827705b4336406d827601b410b89ef00da431a87ac6ef2112436e0c390c991ea24d281dc6f30aa21bba10bc88707ca085c81d50c7910e0f9481d50af8aaa1bb281dcfc116d9400618b83151e6f14ec007421790ba293452a8a0b1246292c6718a53137628e487b8883110e209c6bf8803118a328c69a8a1507ee0fe48bd8f5117861bb42a285550ab2412441c9041042e3cdc8008b0c9e6f18848828b5e842f28546518d3522f62f0c1fb83f91ea21bb42aa8559208215141818c45215e085c0338f36842f328c19581d1042e40ec06750af966e42a4599503b812223342e989c7201b119c3024f37a2f62f0c2a280c30bf63cdc8065027840e0d1a806c47b07ee0fe47a8917b0dda2f0c2ac9049201a129c8208b5ea01b12b4800cb111faf31148544f65827e016c04249ef90b6293452a8ca314163fb44418803110e0f941fb83f913dd3b7644383e507ee0fe418183af1d7a3db419449ef93de23d475e8935212901b60368b6e968704fc2fd490186060e94779837f11f325f44cb406d96e201b442e8a4d194634d45298a3912fa1a9435486ab0d3e1a6409d830306de23e45528aa30efe19a431080fd153e2404442838306fe09e415683a3074a2e5c01c887d153a2f0c4b287a91162168416c8839155d240635486ab07ee0f944408039153a25944588aaf0b4e20c441b828105b123e6036885d149a294c4dd869f027643dc5a18885168a328c69a897d0d320c0c1b7877f0cd203f41c1837f07460e9443e82ad0d32199c3348a150d4a1aa435588f9172e24044ab8b390ffa2cdc12a853b174e06a4642c10f001d23e615686a50d521aac34f85dd0c4232143fe8b9712ae09540008005036e23e2642d18100261a9435486ab172e23fc5e189b10b42138c80684e4968743dc42e8a4d194634d452a8a0b14a626ec51c86a90d561a7c34c83dd07ea0f944408c851ec62b04579917b11622f0c5a485450b4a311476e906b208e20dc37a85570f5e2d0c1658177168e115c38a88550676186430e8621096a13745844c859a6a1a64181836f0efe22041f286a50d523214578917b11622f0c59c85450b4a31146a78830990b18846428827118a220435486ab22f641ac5e187a90a8a3d56622887c990b1a6433483e507ea1aa48c08f55190a3ea27aacab911622b2a642c0c30026168427184e5096a11ec30e85fb016a04fc042477f8be617dc334866700ce04fc02d811b08de157c194803d074614fc1b9cba710f901b635286a90d561a6409d830300da22f454a8b3d10b6209c8038a4d14962b3c4be8bad07ea2e847628f81066a00e4028804d145e271c1c1877f101501b603686a50d521aac34f86990bba0c0c1b98f63190a2a921b9c3730d3219a407e86670d4a0dbc5518a7910ba401c3128a4d153217cc2fb897d1cbe11bc2af808300fe0e8c08d887d007a2e9c29f437390b629346518ebd14a628e44be8a1521ee1a6433480fd0dca1a9435486ab0bba0c0c81d8373110a0dfc1c183a3055a21f45cb890b12ae24045b687fd04aa00040e8807b06550dce34c8edd07ea46141b988b115e2401c7944ebd86063af2036c6a50d521aac34f86990bba0c0c0368f63154a2d34642ca87200e216c5608a4d149640ec1fa8ba119462eb45798f81066a3b144588001000601140288b9720022d22036cb710d3219a433380fd0d4a1aa43558699060601b45518a7910ba401c3128a4d1496295454c85f70be625f45d68a0b17423b1472f80830abe23d41d183a5075e0eb4018893510fa1fa48c58aae80db216c5268ca314aa282c47e897d142a43dc35486ab0bba0c0c81d806d110a0dfc1c183a3075e0ab443e88f5126a462c5b6890191621f843e88af715f607747d5406d8d4a1aa4355869907ea0fdc440917b11ea24d40368ab914fe401c578406d92ae145c18188b106e6462c1d78e2306520e040e8806700da09542fd88cd0abe1c3c3c08c451a9d0dce8c283259596401c59c413b82762d4a10cc30306520dfc1be807102b2321209dc30302760864443888307f20fdc1f2837315662a945588aa1153a172c33888b1155e35fc401917b138234941924373910e0f941fb83f9110646241b98b2b16522c74577885d116243dc5268a55164e328c50588031a6a45ec5e18f510ce61bb21b9c88706e63d545a586870d0624024f7c88707ee0fe4441880311ea24d41f28303212a3db41d78328864b172c4f78a07140a276448389a30bce196c23085490a4d086634f86ab0d522a945a68b1d16960c9487b885b231a086452a83f707ca45ec50588f515e640b449a88b1030e2d242f1cf510de904ee09d85e31556221c1f283f707f2220c7b2902716562ca4577885d21ee22c45268b271fae285465188031a6a2e5c5e185450ab2155462290a920822c82854c7d710f9409e343868316de240603b888707ee0fe4441830310ba43dc5268c3719460cac0ee81d1231e23dc403902712013d967b28b229d7b0ebc75e5095830e42367a886f29ecb1a1c5b7888707ca0fdc1fc90f71ec9178e2f18aaa91bb40b45cb45e38bc623745914edd910245ec418891d8ab22f0a46ec6a90d561a643278303064a2e0c33480fd123a22147018aff11622df44028b97205a)) (q (ReplayFast.packedGroup 6 0x245c4c08a6f18ba375c77dc6751689260677d88831006221c1fb83f91afe01b4125891713023dac21783b113a6298c52e8a6712d625ec505900d22f6255c37791b321b540364e98a6714160fdc1fc8675205223d458489352355274e1b78dd71d96274c34487c51f513dae839836107ea45845434efb80da22dc5b64981916e0ec418191371ed626045388a6f12d6279462e83291bae019c03486891c623bec88185d3201a241a4c0c887110635fc4018980a227368c6df8dd693030fdc1fc8303226e444c4b58fed1ea22604892c675220f375c834cdbf0dd93dae181913707622d2433a91611bae0fe41fb8a6314ba299c4b589a11856282c1948c171fda01a40e89166922f01b445b842f04963dac48b8a7114de29d44b589e518ba282c5b6864f0bba41a489d50f1900a43c2834c3b110e21f146eb86891d960c0c834911b1d3b3a742fb506987ee0fd41fc8bc32249245e44383f707f2220c45b842f16da35fc4018917223641a45318a5d14ce25ac4bd8a0b07ee0fe41d8917b12ae441c34586ef2367008c181812f024e0cb48d8c38103a20952883d0db0dde1a242fb806722422f0a834c3b11bae3b2c8834917885e3c5c83988b716da221c6bf8883100641a44f28917235f18f454649178c9e40a41fb83f911ea245c89684b5158e21a43b48b6b141b28348d4c715221141a64418803110e0fdc1fc83b1140e298c76588711052436c379502987ee0fe42ee83b10606135431c917b11f627d44d38b5f03ba1ef48148a6314ba285c4b5897b1cc21cb41968027004a1c3482750298762375c76588710d121f244774f6b8c9e01b445b85dd04960ec418191371ed629c4537896b18ba25f460b83291fda375c89d887103a2019c034868907f20fdc71890fd11de0e044aa911504aa271c3d68b390ba6440a7b5c06d049622dc32788831ed6200c6bf91a9110d3dae4418f17110e0c0c1d88acb06aa3dac589801320d225ac4dc8c17065245e40e8806922f6233483f847d205146a6889896b1303305c0e88fed07620c0c19483f707f244dc8bd8f5120fe413c3448fd91301444e1fb83f9060644dc1d88a631bae441e43888fb0d121f14477506992fe298c883896d12ce26ec8bc91129ed718e44fa8b6d0eff29645af424b955601b43bf824b16e135b61ad8cee92031724302424b860622b4454890104962be41f283a505ae10e44cc8997132a25ac4be8c2b0652388c7f6837f110e2214644812903a2056434f88050ffa413c5cb424b86062c9c5a48afd1ada1a7c2e5867107ca0e945378f6b138e25f44d18b630e0e0df4125865b048e2dd428b87d70f4924063278901235229c45378a7712fa238c83491ada3422be26dec0b10c6236f286fc467097d41a64b58303164e2bf41f283a520b610e41948e2306fe0df47f682cd008e074483490dea353193c18191a920fa1aac57c83e5074a0b5c4428439100a1ff44cc899712d625f47f683291c460dfc1be80470252074460c51ab8b4e1bcc8c48186a353193c1818b2715fa2a441f283a5110e32dc4428c890d322ce487086311596314c651897d20b208628d2c5a7106d44f618a800e920341ec57c8e0316451dfe3bf890116e141fe69a8fed178524062ee806d115a22a4480907f14e229bc53b896b11c644f48b291a187ca456e1d28fcca27b25f41818b4915fa0f941d2843b08720ca4711837f06fa3fb40c182cd008e074403d890912aa23248018254a0ff240403688a9115a0c0c6b6907f07ca0e9416b888708721a6434f8f6313322a1c6098977200e023419a8ac0a0ff45940364d6d969235b457e506187ca221a480c06d115a240453b88e3231e2be281ec17b1789240645488ad23420c0c443888519121a7c3558af316920e948c78901100a266447a896b125a34d41948069020d1dfe5b8913d0c9e01b42ee8303115a22a4830888514e229cc53a8fc912d625dc51c8a0b15fa1dfc53f863d0bee17cc033903d15720ccc195832904260e8c822cd4f106540f631e835b22b621a23bfc64f0bba0c0c1b78d351fda1dfc311863915e22bb435285a71b4640f4418477f818617dc2f9877f00ce3d9419583290cda07741d1858b15ee411443e506180da22b432785dd06060dbc3fd91a520c229c47e4896b14fe18f42fb806701060ca483f8d78a0c3221c65b86992236199c33485f70be6157c2378f65010601fc5c4811b007a003c8308e28a34f3c8c33651a580da22b457c864f0bba3f24480888701fa468e34c8668a2430c0c1d69120a27b44f403651a187ca45964568af8a2b70ca419583a303ba21f439f8af6a2b318e4882513d87ca44aa898ce311eca19a2897c5890a7d44ae57c90cb915a2dc209dc13b0ccd427e3e7874689bf243403d406d96de2d4c621806d09be427c8ac8aa4a13f193c895888719121aac42d90550762293462e8dd710e21a2484f44df80da434c89784df22c244c226fd15b2196137a897c06d23421a7c89e9165225d44f62ee84df20aa177426f913ca343177444384df22b245928cfc74d233b27b43d2519b8d0e01e46bb519989361db28cbc31710a946564aa8254a3272f0c4778b971192200c28f8580a3231bbc376814f030e16947bc518f87ca46361d28ef2a313169c6d181330de540f62ac903c80db3eec0368b52a30b168c3d78830a3070c548c0c71d10a9) (ReplayFast.packedGroup 6 0x12b2490c07720b241fc0c585a3091225a44909048920b241435d51c3a3c2470c5b651e1a35a22e483d4de583ba37928efcc3b0bd547763d58b6aa3b735fc5b551d980e243028d6d1ad1555475e36486c5008147566a38cc31afd0c96192915a92072f8448151d3947220c28e8c3f7239f20144424c658fd631928e6c48d1a8d471e4de896ea38b122426e51b98ffa221210ec221043a0a8c16e4bbf977e23ba8dac48f0f7e41028d6c30320f646d48e291c7235a2bfc1f291b8a35b216c52b88e32359472e33c85e6a393056412551c786062df457e83e5074a216c5268a4b194625f46158fed1a620ca41bf837d191222140e88159008e04a4156803911ea2e5c466895d125a09548018106a38b46fc8e1caf923830f948ad8fcf110d46fe5be901315f946f631b86670e0a14e429985c09c2b34d40098fed0d721adc8de8885100a23d45cb893520fe062c2d18e1501a146f64408fa90b4620c42ab9048a377456c57c51b99fe20e94192c999132e26544b5897d18563fb4711837f064a0df267ec63319f946de31991049fe32bfc1d28ff0a36b22cc5b85153900a0b3c8a951b3a2d246ac47791b18d121f0c43751ab8d160ed44395027862a409a81ec5a71b463fdc379868b2079462e5038e0b1fee23ba8b4c3b322c71f144384e1f93ca276470f905ca2c31eec43851539bde22128a6c0a10c0d450e0c2843ca28318bc802513b8be644e623791378abe12b289ac9a71786076c73051219eca17ea88dc8eb11e544560c2807aa22316942ab8830a1df12e428d50e7830604dc37750e3894e435286ec0670bf5435631085f2a193011405150958c4a17da83dc06d16e541ce8648188a0ab06dc88a500d86061954718837f00ce45327e4c5a910693ee618183b11a3e0fd4346868f1f52448403890d49ed719144fa491791ee25741d88303122d12de1fb83f922f63ea48c2904e80db01b45a9446187ee0fe41d8830320fe3afc60b832922f6452c47981d100d2167446884b723250c96644888503a20564156824b972e1ff47dc424985b220e2036caab04960ec40368303064a09248b08461116e458c7b5916115de2c747e49055110e32dc89c869922213dae1d883031ed6458457790731f92221a230d1610762118480686ab0d5241ec3428dd714ba30ac442830314ba25ec1be82ad06fe298c4b5803911ea2e5c4ae892d21de173c85c810703a2438a83dc461201a1a9434c9161163a444482a9138a01b0ec4181888714e229bc4b58c5d12fa375c765887106fe0df48bf86890d0a3acc3d4824711e62c9c48687ad0f7a2c945908715177a1e942998f6d039e45027b6c7490e9a1d5c2554461a2c2118483988869ed71a1468f8edd997a375a230c303226e0ec45388a6f12d631744be8d1f182e3fb46eb887106fe0df459381d10d121eb447b90fd12ba450a124c3b106060fe41fb83e504922bbc79486851bae298c52e8a6713b225ac6158a0b1a3e29fc844917b21ba3db434c86a521cd09261fa88b71dba1a643528f6b201a44441fa86990d3e1a9483d83030762375c531896b14ba25ec4ec86a907ee0fe48bd88ff125243740388079020e0e0484a82492172234448384610bcd42566eb83f900f21aa41fb88f5126a299c50583e5231541ee5658a9121c22ce2806c68522213f1e65e83289ed70c0c89b869f07623f1c6eb8a6314ca29744b58a2312f6305c1948fed1ed53f1e181913711021aa434486850dca40345934edd9f8e3b72835d0db0ddd3b768358a67141629746158a6312d63fb41d8830312d60ca476e888307ca0fdc1fc8f6d0d121a147d48803164d41ae1f283f707f20ec46eb8ecb10e21a243428b270f8a3ea446b8803126a220c53a8a0b21293f1e1d883031f8e298c4b5832900ee2c8a7e3c303226e0fdc1d88dd710e21a243428675164e1eb43e28fa911ee200c4ae888314e229bc4b5897d122f305c8a991b0864b092c1d8806d0606177419289170d321a7c35586a520d641cc82a913b14c629744b5897b06523f1c1bf5073860644dc34f9134a0d70f947948af315e2274e8039130922f177483d916122d1146e2e98604864b01b412583b1060622dc48b86990d3e0c947b18b490c46146c54390070bee2b0403383f50652256e6518c528a371a7c35486ab060644dc89a888113a645ec5318a6512d628e483f8fed0f8641aa192c8b70a36256c19286a90d561a7c21783b1060641cc6eb8a6314ba25ac4bd8c2b06fe0df444288050ffa00e447a895d125a446c0838023025209540e8832ca2370004023912104a941ce352911b0d521aac1d883030d121a2c2fb806720e622148b3ca71226725ac1945073876220145cb907310e2298c52e8a6712d630ac5059121223141ce3e28bc2864b1a9488d869f0d320c0c59c8325226640a662e8c5292b70fd44ad4981957e2cdc599871510aa0c5c18a800f190629145de495b8d4a1a645468b35200e2b1a192c3251521146e355869f116e0ec418191371302146c8998a6314ba25ac4bd8329182e3fb41bf837d00d20744083892d12b630ac44288050ffa095228dc303226e0ec48148dd714c6299452e896b144625ec1948c171fda01a40e8869f0a3540a64408303226e1aa434486e5201b45ec7d4907f05a61f144b68a3910693dae03481d10a35260606186a50d3244c459c49178496)))) (q (q (q (ReplayFast.packedGroup 6 0x2f0c82788cd0cfe04048b740c7876221c43d687c31bae45a48e083f514b20fdc18186e312423ea446b88f311ee200c487894712ba220c5388a6f14e6253c4b589e512fa305c194891703a2019c8a8867b11a201ec2eb851f08c2241c233858103fe20bc10f80c70c12447471888b915e124861fb83f906063af4096896d12ce25444bd8c2b0702220c401882b20ca07440d8821a8a330ec418186e3096e221c5388a6f18ba25f46eb887122fe0df41bf812d0ab223dc51288f312d60ec41818a43182e0ca43e581d1008e1dec468901720ce452a25bc3e511722bf2125c32520f6146461a824b12423e0c25b83b106061abc4c18b3b14c618ac30f896b1526347c59449219f0612dc1d883031242298c52e896b12f630ac83f8c1706520dfc8e88c89165207440ac8e0d172d24867c184b707620c0c3718dd7229e1a3c346907f12ce347c8478a930d7218ac59d44b7896e0f941fb83f90dc61acc357917b11f62cec49886270c56187c58a8a93165224847f8ccbd23c912de44083b106063fc45318a6514ba25ac51c897b182e0ca47f681d120362ca468f9059152619043158b1516761adc25b501b8c3e47c435b8b3a9fe30f941fc83b106061b8c6eb887122d21f0c7f891e50d1e1adc46b8b3b126a189c315818b162a2a4c03b8d1f196625a27f8c6e3165218cc31b8b151526004c4a6471389920102125c713186a0ec41818ff10d661ad44c18a6314ba25ac4bd8c2b182e3fb41be91d1110a074412549838d6a1acc1d883031bae45a432a867f0d020dfc5e18983172e29dc8e84ff1986a3e0c1d883031fe2298c52e896b20fe0ca48088b289fe330d47c183b106061b8c6eb8871229e1f0c347907f132a259c7f883291a3e019c549819d211e056435c815d06fe2cec4bf901b12ee429a847c3b1060643b487e903523a141fe1d8830312f630ac1bf91d1191205648744f038f7a20c2389cc351f060ec4181836f1e0641fc4b3897112f629a46eb887122d21f0c3d6908f16961acc389508f96ee0f9457f83f5159a0fdc34c908f0d1e3ee447786b712aa2cec64e86150cce19a405a847301fa003c1c081a904a9423e594910d0cd244147b2819d237941fe7c183e515fe0fd456688810d320ec418186e3182e0ca40e88067211e299452e8a39219a1acc357917b167641fc5948d1f23d541fe8038a930bf241fc25387c3162a168c41850cd92f60c0c19480671fda0f9457f83f5159a0fdc1fc85f71652347c82c80711526067480d8b3b0d6e17248bd88e5209e1c3c466508f9fda0fd4566869907620c0c6eb88711d7a1f0c46b8fa913f21acc35b86911676347c8474f8387620c0c42d8a4d14963174651897d1856375c4389169064e474475e87c30f5a07447c1837d21e222127c1cebd06060ec4477891712aa19548664c3587620c0c3718b7d2086216c87b8a4d14963174651897d1856375c4388ebd0ab223dc51287cb186a1dde1be8777110930d65268c5d1bae0ec4438855919463af41fc83f71f521acc86791448a330c941d8830320f61b8c8df8f8323d2454c8f783b10606461c60b832903a21464319861f0c6e2c5459d8a93002647c4401859d0976220c61a84e2a3e30fdc1fc917b1c1b383447f451987620c0c59485191a3e2cec3158a929c1b0ec43198637162a2a4c034907f11a21f0c2d1847d10e2383482451ef8762216c87b9187149a292c62e8c2b1bae21c4443888323a23af43e183f910062f128f4c3b116fa410c42d90f7149a292c62e8ca31856375c438888711063af42ac8fa911ee201c51287caa37f46fc8e0918715fe216c5258c2b110e47a444151eb9526067480d4f83864a0ec4181907b0dc63e0c8f59153910e29c4537894f12d631744be8dd710e245a41be837f0f861eb409683030762305c19481d1178623bc46b89cd12aa243c12a8033006e0b3c8a982a921fa16a410f867b0026470a8f6c4c7001d47ae1fb83b10606461c1948fed00ce47ac5388a6f192231744be885b1bae21c475e87c30f5a245c33d910ca3d7461c4418b6f23d3200c7f683b110b6293462e8dd710e23af43e18fa8a29b1724038914ca3cb375c8b48fb98d1e1a347d447138cfe1a047d445199f72174428c8a7114de324462e885b1bae19ec59445199106200c60b81d11fda0c0c1d8832914b245ec389885b16524164038867b1f5223346eb8519232729744d0865a8e27220c401917b12ae35fc1fb83f906060ec41948a4d14a631744e38dd710e21c4c2338ebd0cfe20a48a891929f730fdc7f683b11f7229c45378c9118ba25f442d8dd710e22ca4347868d0f5a245a67ac85b0b9233d27dcc883100635fc1fb83f9182e07447f6830307620ca48bd91e513c6293442d8b2920b23ee48278dd723cf260c53451e586060ec41948c5d12fa375c75e904ea30f0ec4181836f12ce25c44bd8c2b14d2295c44388831afe375c438916910b61fec4018b770f521f0c78187151f5204b48c351c3820603fc03d4f8396fa3e0c59c91c3164e306c1d883030652347c0338a91033a406c8058acaa0370d4c80d51e398363a727c1c3b10606470c59385c910b629345258ca319c630ac1948d1f20ba449c30288871e2e3e0c44151c398360ec41818e9c864b0c9455551ad987e24ba192d1ad060641ec8e188b911562dfc58083e5074a0c928f0c4eb08da) (ReplayFast.packedGroup 6 0x29c453b928b92d625dc47183270666084c944515f8cf61abc8af8d20a5130eec21c528784d60e7a942c30107d2027c19a50578772415a647c85d191e10ea941c6b709761812699c3df1a654a064438c89120949fe3d48786a4fb0eec4a6527b8d36364a93bc3bb00ee1a1493b52798d46447a93bc32912d6298c6904d918b9634b43578d9099a301dc6685275975a280a939d0b9172d49c640388faa4df2694473801700ee1242936c3fd066a0574443526b8f8e41042aa886ea4d3011c0825267857a09aa8b1c3c122c509262a88248a4cb0ff40498334a4c721746ca8608a4c31a7c443865d07ba497e07e839a93130f1446b8988a4bb1a34437525b8432452a92cc7b31dc5495e22e8524a4ab1d6c28752498b964922929c6a721e5494604f8606a49f187431084cca49b1b4c333524b8032033a924c077209d491e204924587960e62921c2bb05ed416e1f1905a9d830fe47604cbf900632fa920c43d026210e291fc54f0aa2362291ed23b087604cc0978d76a47704e409a8d76a47318bc30c52378b96349291ac8030d52220a919c2d11d8a20ca192c6b7064948c61d88ee2a45f0814205834ca45b077c1db8326a4570fec7628884a45309943d0522787d60cca910cc5d244221ba912c7270bd5488e2f2832aa44330dc4e387230bcd487e0ee87091ae948760ee8d74a43705cc0b6839ca43302340bb80f0a42f26e427252158e161c344644cd183ba334419551df83ba123460a832b1096477a4eec9dd0bdd484e16b821aa423344c01e84cca41f1c2c3868bb2a41b218c3824a5194a20ca2516c2d7145936062e480771b02364a905c18513ae34b2904c18507761bd46df8878a40f123c2438bb2a40b239452e4bd58b92364c5ea8d2aa407068c0b091fb0cd148060bb86eea3ff162c33651fd899a18728fdc167034547e630f85f6a3ef077c6b751f58fb61f6401847f7805a00ac3fb51f38ace00c28f8c9c713c547be2e58fd2a3d7044433651e994c621c28f2c5c900ee27742f544d388da134a8e9ca63142e1caa8e4c28f073d471e19a8bd997b225d28e0c39b051a0e828dfc831237b30a442d518782c21c128b7c3bb03ba43da8a9c70719ca1caa704c3eb060238245ce51518e121ff4395914f9b1e451650a8a34a26b16a489a89cca23b0efc0bf843ea1fb0cd480683e911f543de50b896b21e31cb4876c84d064d43a620c8398a19f1524248490392061caa866c1470061429e3868305120d2ec60eb8bb0a11f0f04843c7c910e141fe3868305138d419630f85f2a09f0ec433d8c3b865230ec2f4501b82d202e280bc15f172d403619a82af066d40062e984b90c113fc6034830706513ee63a087430ad13cce4298f329f07128c86a4e1587ca2be44c088bb20f5383630d858f1991343e2c88cc899cb11ec2f94ca98d66220a626c51d178930d62e5865c984701640424bf1810617da4f4c067228d260e0ff82dd043526060638aaa929b01dc8a3493197e20ca225bc1ad04ee0952192c80309763392156d1d314c90aa60d781e08497172465440c7864a41ec12580c705520ab425b4917989a2972417c12d229512de25b83b10606245c41784b7126226548d089209263375c33d907e924322e457c4917806a00dc35990ec8eef265c8d044b787620c0c37184b70eee20be5318a5d12d625ec6158c171fda0df41bf91d1110a07448e447779306453a25bc6b3191233c48a742ad8552031c37182ad0c8618d4314863f06060ec41f284b70eee3fc41fb83f907620c0c82c8c1706523fb40e880711f72479465d84828eef1adc2bd85711a1e2a140098d1f238e138a25bca8316362c143578013129a298c5328a5d123e25ac4dc8a3918563852156c0c7055212dc156458180e2234225bc88107ee0ec41818a59096e298c5328a5d12d628e44bd8c2b20b2305c1948fed03a201c42c0877710621f0c3d68fa90d66245a3bbc9d907ee0fe465284828b030c0c1d8896b065201c47f690590cf61a3448b9067220512de34c83b11bae21c433d87ad11720f9457b8f2915f62bcc230c71510aa400433342ad818e0f9415483b1060629642c0846107ca16041fb869907620c0c3718dd710e245a43d487c30f5a0ab409286811d7a04dc099812d12ce25bc4bd8923070212dc35b917b12ae09540d481b711ca18042fb85f3019a1ddc03f88b919062bda3bbc8b914fd160645c8aee896f0fd425b8e3118260164042900711723ca225bc981165d0ab68a586b31f510aa606384b7055218d41568b2685530aa4156c3b1060616045318a5d12d625ec6158c1706523fb41be837f110a32240e8807102b20ab447f803911a22574843458187620c0c6eb88710d1a1a3c61188f7178628942c087cb1486259c4bd8c2b06fa0dfc4428c8902b20ab45cb4581860614644b59067065201c4881451992fe29c43bb42a9964e0ec418186e305521186531896b1d390aa659383b11bae453c357900d1671040649289e8818f0ec41818519018e221c5388a6f14e631744be8a391bae21c48b4837d06fe1f0c3d6896b06060ec41948c1703a204b44a786e311ae23dc5e1890f12ba273412a8033006e201416782a921fa19ec8e18837043e004c2d440c78a320fdc1fc83b10606031c5318a5d12d625ec4d08c2b182e0ca47f688831afe07444018b9712ae09541c08129008e)) (q (ReplayFast.packedGroup 6 0x3cd62c98f34a45f1c7499a50e986a248ba867c45d219d415618990e884f709ec82a4fb78e2e3eda858c2bd21614d2639c9348a5f306f497c501b80be406a974c05f25d1508e3428c60a84307ac3a6541f924a277aa0ec35b1ed5506e25385faa833292c6158d68a82f0fd47b05415816a4adaa09c3bb1b7550469a68a74a81f0c6442a4d3f82fa34faa06c8730dde0a1c95f859aa8171a7c33a86eca81301a41955407862610641a3540581620d4c7bf540380120212a00c62f0a294ffe5e19016a7fb4e7c23f9102a7f71a1468c53f9876229429fbc3ab14594fd61f58c1119cd37361dd8dcca7e738c402c8c12a7e30fac98c53ef8626337a9f6cc5d17394fae1dd8a50a7d3172470d53e788e63cca9f2c63b0bed4f8e13387a0a7c30e8c77153df877645bc8f453dd84060d1a6b1c3df1ac54f6e50a8ca321e13a9e00a80711d4d0b6e21d843f054a0b6a9eccc5d1aa53ade34287bd1d6e179a9ebc301066d4f5644d8422a7a712343428d1ca7a30ef44384a318e1a06ac396480d946220329e7c40f1a214f3638487ab1ae9421e2cf8803237d0ece1d99086a7970c045ef53c9801602129e3cdc911092826009818505ae169c3798a071412253c4dc8a39044241243948d5ea78b123c67c53c385020a1c21f53c18ab2154c37a511f8d52447a9dfc6ab277b0fbc44353bb86b602ea9dcc6710ddd4ede33a8d26a76b1f044774a6b8ffa29ac6c753b3848a090c0dd81eea7631a7c6734beb8f522faa9d7c13308754eb61dd93ab86020ca29d4c1372295296e2508a5aa74f221c9d2c15b0c0d37466e889e2a7470efc9d0c68f10e54e7e34684890bcd4e769468ce6a7370d6c434531185a24c429ccc7c505aa20ca7bfc3491efe0d329cbc5c919f14e5604680f2a7274884249539187ba37c29c7c80507f622129c6c3bd0f8a3b8a9c5c077065d4e2613f8838a70f025435c8606a1af15fc86b4c7999c630ac63c538594e229bc4ec8c5d0bce340e437847b1a054e0e690938199764aba9bfc3ab10e14df62b8857f10614dee3fe8de6a44b48946d2537987d62f7a9bbc53b0ccd4dd616b843e99a7253403b8cd2a6e711d4266537180be19a29b7c7a9105621f41d18438a6db0d3c1168348a6d721645f9872ea6d304641cf53678f661cb29b2c3b106514d8e3e3886ea6c3214c1a883489a3b1ef468e535f8d0a38663d68e18a6bb19ec437535b87460cba9accbe114ca2e7a9abd02508754d563428ddea6a711c42585351823219b29a7c5a7091a20c48a2872aa69b282c6d1534b88e212b29a4c47126154d1e4e3897517bd3df62e88f7d25954d16030885483eb0b3c0fa821ea14b0c14852534387f620144455341985631da99fc35d01f14cf607d80f900b2030299dc5ab0de54ce628984d30a294cde3d58780a26f2e3489b52b7a56e0d2a99ac2670f4928c646c8a30a6671a9444186050afa12fa8e7c2a5239d0ed643788730f860ed4477533182220522287c01d0a1d4cbe367932d822a19a280ac5d720294cae4d1865b186a221c2bc8157008e04a415988f511fe2e5c49688d12182041418789c69ed3198c32d8157025a3da2994ca1712d643b439753278f8e35724c6c3b107820ffc4c688ee8b373fdc37686ef0b3604c45e253258e2e1c6400753238dce323a990c88519124afc1538b96a63f00a451387caa63b1c9487651ffa3fe19a298dc079262a33546bb531986020cca98bc5a50d064bca98ac1830d0e1bba989c14701094c4616a8bc48a37116c28d530f80ee061497792e701a642ec4748018a61b2b0c6278b589d4731744e3886f1d96117c34486851d454c2e2b384aca613342c6a353078d5e220a982c5610a7d4c0e31d8084a60318ec07952ff8abe14f297ec29305f14bee0a0811aa5f30a2c1344df38d5e37ca627c301189d405e2b89016a5ef06c40fe52f58d720fbc44552f38d4a1bb25d8c3bb10f118262478487176115ee304857b0c0d054e04a860702a60332978c5c90bd60774977848706560cbc426830724761cb4468828711e54bbe0eb830506554bb61a8834ca5d7025c06652b7a56e0d2250cc07714313b7676e8c16a5d305a405d51df8d5e35fa50cc48d1432477a973c3b703be0cba767c5d10d3618124c8cecf0a1910064c88400a5cb0f0c039832ea52f08241629296a5c7115c42388bca5b7174496d51df83ba477c4268c14a5c3165c1658848a5bf1204385872ea5bb0b2c21c52db8d5e181a96cc18501994b5e3fd87a0a5a71a1496952d585a23d42969d277109e34aa968c6ef259f36fc69052cd87de2f12965c6af110d4b262e8869b0c0d4b1e3428d88a58b199c961c5930f3d4b0640c86d111254afe0a88153110d4af615c82f8a57720f444952b986a602c463952b785860822736c2d7077639b2812cc5d132d06560ca870485470abc15141b3836606ac19342a3854610e22e7c71520490c3618685cf138d4ad62468d29109617aa959c09720b94ac633d8872a55f172c33d85e8a55b30ac67452ab85ae46927f5c3b71fd5350625e8d4103f94aa61db8327254f09f421c52a58d0a375a951c6250bf14a863428d20a53f09941d0529d8c26143288dd11b00294a6e49f81e09ba71a146e9529991b6265a94bc2bd0f414a564a381fca52709943d34e0592ee3812948c2c708554a3e132841b07414a361dd83eb0602) (ReplayFast.packedGroup 6 0x1c145c481c102ee0a741658b6f10a2560e5bf8b7926122d9a428cf070e0e560c5f0915315ee2b14428843cab07294c42d55818a560c640048669072a0e24088887d117e1d5c3b1885503825412abfc3cf006155f62a8914aaaf71b3c020557982de05a41d0557782d2017c060557596e219ec5a2557381f63bdc01043f187e20fcc5cb557186320ec4575556f8c361864ab6c58f26e52ed660a90d90bde2ed42f3556ba3fe38a4336556993d217eaab3cd890bce172c597556598922e7aab1c03b007a2082ab0c2d72abd446e0c181852235557e8de8d5e9f4303fc7d0555d81560192aadc0a906d955663d68e6caaaf465c007514f9bca1eac8a74ee182da0c4c1d08ee1051a09aaaaac3b114c2479e8f3837eaaa7045c0205551a2b62b82aa7c8ef2a9b249c0825549aa920e82aa5c0b106a60d32aa4c2bd069d551e23885f2aa8b0ec475a54758c4251d2aa1c01f047555064b282daaa7f06141dd8b9f05b554f6102834eaa77075c464553988420102a9bc0b1200e0d5ca9ace3d2a6708141a640db8bf6036c2f955318dee17caa8bc5f72a2e0212643d13f0dae321aa97c04109965442a96c53b0f3d413e03b8ad3209e2c02643cc87227d54ae1dd843aaa53100c1cd4c018b2605cc600513f816a1872206c40d227d549e49f88f2aa4b14eca4a546ba8d60e62a91c145033d54861d48f50aa3f1164293401991ce0062646cc8d29d9316e1d5917118b6265aa75c81729d55476121824105220be2a8dc8191125546601884a90be5545e01681430b821c12a8acc5d1d11326600988611932033aa89c6370bed544671e861caa1f106444954898d865222a86c2e91091542e0e281bf047d54263d1879f039609a2938c80924e1471691f91c4aa0f0d4c63952638b92498a219c6a50d0a3124439885d149629546158a0b086632daa82c03f007a00c408e85392a060bec3f7829caa07211c41f829ca513172c3388a3ca3e738c4804814723e5250e3348667022214cc018485186020eec4cc896b0652019c193899d1416265c62e8c9112ee238c5ce8d21050a156409b88f311de243442885e1009601ec4a1885d16c9250e5908e310bee2ccc31a8639012e2d4458690fd030a49e2109c3bb054610e419392a9042607f44a181e0923b0eec4cc8a6314e24a2421d8b9d1a420a0499081331239540621c8cab064d53fe1ad8359003953f631186149da70f3476954fb8ec618e4a7cc35910d153de101800ea9eb0e8c1d28cb915c153ce146826ca9e307943a554efa1320df2a76c2d7228553ae40a8040a9730f7ca5c54e984c60102a73c3e529cb216c848837ca9c7080c3b654e198ca21f2a6fc821112553761e483c70061536e43e94d9879e535e1e680309e2700f47894099813243f2a6ac403068d534e4428c891a2d4a9e14192a6a9a3096c1cc54cf8b260102a66c395291d532e4098040a99301fc9f254c78fa21e8a9b3c70926cd531614b81eea9870d5c7f754c180d20ca2a5fc8cd17860c147f554bd97020fac57e54bb87d60cd2a5cd19510b552de812937ea96b242c49954b390b229545058a4b1856293462e86a50b921a146b38ecb0dde34948448887257e0acc86d54b18d0a349aa57c717001d52b61ee8892a9572e9c3d054a98c2a187431780b8a94f00c4a52c52f0ccd528e34c8da2a9431eb41568ddea93f1634333549d80b202e2770c1731dc1526e0058009096200bc0f754998bee17ec31984aca92f0fac44554958f4a1e7c1608268a9231e7ca4887a2a927242c48954918e3a523e15f8268a91b1624239853ca917003429b826aa91314cc0189487821619a2a42c0b5069d520e0f28f3ea9030c64007547f801602eaa26c169289951f60a1819ea8f705cc71f5479891a1372035c06b218151de3848d490f66349c404872d264e04e414188d7178627e45cb86ab0d6a1a42a3ac4c90c29250e4a1893a9c6b108471a5473877a51c616a8438a46723bc47d83012465465652b88e314962eb4526897d18ba0eac1848c6d26fe45a47b0837f06fa156409687ad11de0a8c0d89194a4d3198432d815924d138be2098e2ea8df0d8c77440a7814e003aa36c86f19e2339a688c2051a2151ae1238782a8d318b479e54679bce33c49bf54658c521852a31cdc31a4d518614b8398a8bf1afc020545da6fe516e6789060a8b330ac4d088871106196c15985791a2d515e2e49455a40a21baa29cadf03ba2a6a77ecefd1531514657287bd15bd513e03b93f8a89b017c08d544b87be45c2a24c7bd288f348457b5445961e37b62468deca8872c8ca20cb5315f24b4c5464eb39d662c7c33d8b40976b17340eb8bb4a87f199ca1ec5830aba170aa1dc3d90ccd275e0c289d71a5550e61028346a5b301dc96c5437828e0f6aa1ac3590742070c1045433858e20825eccbd917bd50c628885130ac612c2a17c7a90f3e3c1aa16c2b9048550ae00d8244a8530b140205427816e1862a12ceb310dd4cde07e83a0a3ef45bc5554f9590963e527bac5c91ee926361dd898c818f084406351518f564542827c5cb209d260643f89809b030c046c04a6d8f6e47da40fc31714d9207640e803f103d26361e1898ca29b01dc8a64e1584223852063c87f018d413e181904e80db21fc03652498606492252dc47114b53bd64298ef4a66b1c2499b4f7788c63dda7c4c4691f11))) (q (q (ReplayFast.packedGroup 6 0x50443e95cb2bd314042fb55db96ce576c5bf55e586063372aedcd4716f1572e00684ad0e3217dc43183dd10aa0bfca0ccb711f4a29344be8cdd15c10cf60e2885484db08ac01f803d001a0f7423d95cb0e321d0c136852b0b1214e42c1858b1eda12ac28085050eb61d4c19e84290c2a3d54a0c94f388961c1219ec615067a229c211831510a946ee55591bb15c10cf600483dd2bb621f444d8423062a53cc0e68345067a579caf28b292bc7578c42d55e781ee03e40a18088abcb578c42d8ae715fe2d647018a92abc7295caf0c8e32bbf2d4c5708af9231a2a32aeecae515fa2d5c7018a90abb70024aeb842301822dc43348e97088a03dcac395d31646434e2e48b3121a62ceaac4cb270b922ce2ac3d35f2b1221645268c372bb2561c59155d9964e31bc54855d7881e231a136d5cb0e861c64115803d001a00245d1826d1eda00b408d866b0d7e57563ac95c9a0f62b82136c22b2b9600f401f8ba3085a10a43a1871907ba11ecae486670d961afc2c9879f04da1d6c2528f552833506483d95d395b2172456b426d862a003425594e304d9574628084eb0c2909b60e6802f04d9572601e822b2b96003400487532b9212aaae7c85916ed5736395886f2b27564c59055cb845600f41ec8009001a12c4ae4c02d2b8f046c33655c387b219b2178c6992b7908ae18c8bf50456003423d82f10eba12b42af8ba32b8556deae389db142e56daae1c6670d3248bc8ff838910fa570aae3ca71110d571650b885116bd570e3af83dd2b832dcc4438a712b7f285cad9cb5f16e221464ed872f1e3e077455642f190a247fc1c4887d04560f7423d95b305e21a642c5922f2b7b3fcc5f942f1845621448ff83892b6604441ca86670a5614e41784d838f664872178c03108f621f418c83dd2b7a0bc46c1829cab7b2fcc5b7885b149a324450a8b7116be3c7c48e8afaab7730acadcd581110d2fce5c28b8710b22fcc79055b78e5e2d7aadac9db16be4dac5b755b3a3fe044401e800d0da22e8c2958589095a140428287610c2a228c20c8409034617dc1b3933d1ec92146115800d10a21d743a884ae90a3567442855b18d0a179a428c22b001a11ec1ec84af0ec22142ad7c43316e12146917866d0cce0e2434c86d110a156b69b58b68ab572e1455a8b6903ba4daa428c3dd10fa276c5b888512967221c5388a17192221645bb8f1f16c910ce5a98b6f16462cd421994b290a32e1455a8b691e4e4872115c31917ea47fc1c4887d10a211ec11586990b1648bc465cb710887276c7838b6d16e6569c8ed422b863208ac46591ff071204441ca800d0012199c2958589095a00c4a7e85010a0a1d8c2fb8d83088556a65c38b3d0d4a2d6aac8d58116e5562eac88b32ab032d4c3528b34888f2e0459c86a516ad110e01f803d053a0bec221844708064cf404248cb84562144006800907ba232c3ab875909565604010802d0abe1b2c35f922f2b1622b48fd808910c6219407d8b6d2b3f2dcc57c8b53166a2aac5b58a8d1ad23f3ca76558b8d322dc41ee8b6d16e6221c53a8a0b16a62c8c7e586851b45454610681cc919708ac428800d08f612c41ec84af005a158c280850509d6232cac54f0996da2d7c57c8aab22a22daa4edce2d16bd232e35f86cb245e19b41c486990012503c383887d1e12276c5bf8b3d16f22d9c5958a950f56232a784c03f007a567c2158f0906c2022407b559f8806230a4edcf0707ba276cacf88872b4f29c4ad2ca172b431cac5af559fab3e2cfa9afd35f16f908ae115959d8e32503aa0cd59d16fe2e1c5c18b3d16f22d6ca0c8858ab3b5624ace935f10b229345258c371856567c65b8b52ab3f2d749638b2ca6bf2ddc594935f16b156765938b7d16ae1a1467c558ba45e20742ca55818e861c6418c803f001a37ec33386690a560e5425581cd0eb60832115c851001a47fcad0852b0cca160c256850104561c14225958084572144ac591ff072a0e24ad085890cca003429584ad022200c428086150a7221f418c83dd08f61d9c0f1829d04562dbc0e695831e0e567442c8f07149a567c50a8f2122a65644a82559d97022ce45ab86a52b39568e59d86a516b156868ff838910fa214423d922f0cce1a64ac683dd0d323c1cace8b6f10b2567e5268a4b142a30ac8ed8f20ab3b2e045ba8b630e12221cacdccc30e55562e428847b07b2562aaccc87d07962312ac3d5872b2f1a145a955918d4a2d42ac5d22f0cce19b436586bf072a0e2443e86992b1a0c646c186992b160c64ac89595838e2152ac8cf0706320f740e6870713b65644a82872b1b12564e3428b50ab232f845298fa4ab1f1c249b5558d96fe2e1c5bc91d516cd562e5908b2d164a475459349db93aa276c6158be1110e3c82ac3ccf91c322ddaa82cb331672351c59b485186322fd4368958710a2102418c800923fe0e541c481110cce215429581c126961d8ca82558996622c6c59c935f166d561eac3852b29b5561e335838910f9214618c88510e321d0cac391ff094e12a41ca838902221db40e6803104560a72ac3c8510e861c643688419063200fcac3875b041a07341ca8668ab0f0034255855f0ccd346e3428d1a90a321441c491feab0b25d45268859159a2a4c9e58b3a90a31b443338409118e1b4420c8319001a0f7423d852b0a72160c1ec84ad23fe18cc2fb839510aa) (ReplayFast.packedGroup 6 0x31745b98b6b16e22b8418183b10a322982178cd4505e2112cb2bc7512cab1d64b29d62b16e559464398685164a3ad4593555586065552b27c61d0c2a18c480d4ff390b6592a225cd4505e208ac1ee844b0d323fca225c737089559362e38594ac972b9c5c280c7156159262af846f0955591e5758b7b2a8a2e02b22cae706060dfab21c08107ae0a74018564195d226045c3563f93022b627f9cff316e558f65bd87ad170135166a282f10e6e1b44714822b10aa19b40318e35063958deae98ad91b2629f2b17c03d1c52571a4f3c30313cd58b61dd9422ac57260457051a7a0f62baa783c03f0845351617887370456112e42a86690cce018c19f42f185e210b61158d452ad50cfe237800e85e3112ca3d82f110fa55acaf58141088217dc08d85010016393c25642f1889651ec11583dd234e58bc19f8f07085a58acb16963708f60bc2b16d47b1e0e10b401f86e12c5a1a641ee847b2b793c1e78386992c7311ec46554f3ac7e003a783cf071172589ca3d95c11c52160ca7955a78c3e58e2783c40b28f60f7423d89db2c7a2dc47838b732b4e56e2b1fc059256d58f6b1c85010c461d92b19c6a523a95706b18866a867f58bc45d962f234e112ca3d847b067e10b401f82c3057258ac3708445116e58cc2808625003e57043b55633a8f658caadbc059001d0cfeb1791a7089608ac1ee847b067e1a64ade875f2b6d58ee3658040867f0cfc3ae95b5a272199a19fd47b07ba11ec19f8bf32bee2dba19fc40b08f6401cb1c85010be21dac00f82f306a20f745b78859149a25f4ada81cf047601041a2833f0c3a132c007806515c22dc407e95e4ac73186430a8041016a132c00756378c6a58cab1ac0b5001d58be225947b234e10a4b15803f2c5e1bdcb19d56b2c6357ac2fb562f8dc22304b16ce312bd655aab15c03f2c5338a433356278a021d92b12c05f0175588e5298a6510b24dfc57f562190c623028d3c891234d587e5718adf15ce4c2457251a7889655ac0b595eb0cce157c23791a6ac3b211c3b088a503da0f5c14e561b8cda584e08c800e8897112cae1c3d9045619b46a2c1190726584a524c9771922216c69d8acc88970f64ae3847b08962924ae184290cce1a6445888ad07ba3512ae1c3d92b8e586a524c3d92b8e0f7423d961d2b86292402086670d7e0bc43b195c8ac3b0f64b0dcba3008158665b48b2d16f62c645c38b8116ba1c249e9444b87b219b4225803b1b62585e97d887c9a8b276cb0a888714e2285c648885916ca2ddc6a28b7cac0f2da45bd8d471701240e0a0887c88970f64115866d0cce1a641ee847b0896240cb035615ab962e12af5c05b2bd5584e007847110a9240e20886cd16e2276c23d8f071b62240c238800e9207215417f8af916be1cac4818be12ba629949bf54b393b64d7c42c8a4d142a584a9afcb2917062cec2e4935e889700ec52485050a0200fc136847b11221d843ae94b3081622ec222844b0dc2186c02f901b2bd603eab09cc5d2c1a3c1cae6560d96ce2de46a28b7eac133c1c438559b8c361b82793cb8716063c9cacd8b9126fd57de62195b8ab8357dc11d559b9e422e1aa59cb6f10b6293450a8ca316be21449accae9160228ec5594a49895e12cc0058a4884db13ac23684ae845708aca3d804104da52ccb069358a9671c643a19608a6b309b4115947b0082106cab5838910fa38a43338699080a0f7423d94b313b657043af935916ce2e1c5bc8b7f110e1eacacd53599e0e4d644438a7114de285c62e872b10e2582e1dd8af6a6b32da45c08b0326b23c82a59c26d2ad60e2443e822b1c52199ca3d8041083610141ee8b6f0d3252ccaf7cc7d170d52ce23d8b6f0d3252cc5818f2719bb0eec771426d84563374a3d8041057e0b1cb0587190e861e84af78e292ad609b407e814110fa218c6588041057e1c640e682ff07ba5062b08c2d715ed57be00495ef2ad55816783960516cd583e43883b115bd582eb05960d8e3a57f2b05c03b19ba0034004956b023657ac01691a7abd212b266ec22b001a33748d387190e862fdcb048041022e05cc3358e290a66099c25587a10ea6208ab04c319058657ee13081cca34f3374115800d07ba11ec1ec84af245e199c0b980410836469c3ae95fb0d32581e4ed8b7316be221c5388a170e563c1cb02cb790f562dfa8d3c1730082106c8d395fb90fa0e2433655cb96d22dec9848b80a34f0f7491782f09c833c245b94cdd801a002466e873709620f6401691a70ccd337611595cb0a0a140423d95fb0e861d6c3ab875319ba38a4afe804102e657f47205603a0f6580642d8ae6abff2b9c56b894d14f957f616382bf0f4133761ee826d0cce1a640b98c01008232c43cf82bf039a0bfc18a866d01fa050409e887d19ba2dcc4438a711922216c55880c715cd33760b983dd08221b043668367267a2dc4ac395852ba625f466e55fb801a12c41ec802d04d957e61d58eb4abef073cada55f594262f846158a53110e57ce42d8b84ab970034255802d0abe09b613695c782e605ac335426d8012571a115c22b04da572c280803d001247fcaf7c5f72bd704fc08d55cb8456572caf795eaabe31d54ae455ef807a00fc863842cabdb41ec57455eb807a08ac0068009095a00b408d91feab6f41ec57594532b6d572e136822b007a0024368866723fe14ac07e811b027e)) (q (ReplayFast.packedGroup 6 0x327ab7dd6e90d865722b73d6db0ed61404508822b2dd617dcb7785390946532cb7c83d70e3a1e74b7381ed2a0600c2b7cc7a129d25bdc12c8040adef5bc40185603ac0600c2b7ac61b10aa02d45dc56ef8cce5b7c33656eb89620f64016802f0cce19b40b68dff289a3b6c3d190b1069d3c3e4528f0eadd319a45c4805b2c07417c0074f0fadd61404b6d880f2c06214c78787a107b20724b5fc5f72c3b0174007560384565b6c95d86d3101e5bac3b096ef0a02228c5b884eb2d36141442a87070e3a5bcc8fd8367267a587423d83d90f4619b412380fd2c0627765ac8b290d0a2772b01c85d149a25f471996bf2dd2580ab79c02d096217dcb78c081001d5bbe508822b2db64aec369880f114a5bac2808761174a215438e96e72dda587625185f7006257ac336879d2c395bb61ec80410f4619b415e944d069d5b9e01684b10bee020c040836d2dcd5bae11596db101e44e4256879f0f4619b4016802f10a6091c85880fd289a0d3c4528b6f10b229344be8e3315c25ba61c0838307622c041ef8aceadcf0d1c007820700815b961fa8abcadbb077454c56dbad865b7428096e109620f64b6d56e380c62152b70d56b0bee5b7e0b695eaadbb5b0c89c84ad2db719b401696d99b623c8a661cae716ca2ddc5c18acd0f663c5c6618f18adab56f4b6a885a9f773eec44156cf96de21645268a4b142a30ac44396c72d9e3c7c5b856d795d20fd456756d5949a28545af8b711e3e3d241fa8ae2975f2ebc5ef4f49958a2b247a48f18ad9321645268a1516e25b245b556d395be2b8ca2987090e5d3bf64be8ca31dfa0ec472f56d18cd61c140b095c0ad9f2b7c1f28af6ad9b2aac70a8ae0ad972ba41f28b00ad933c7c5af56c795c60f9457d56c59e522b82b61d43b2d83199cae3803d1c51573e50b8c911e3e573ab5fcadf16ca0c0c1d8885921220e02b5ec66d005a533ab11cb6516422cccac99396ac032c94a118b54a21b1ecc78f8be114a6588cb004f1d96e23c74886897f14c638cc57083b12d7a3d3c5644f1d9e3a4436648885922193c764bf95e52b0a2b7c5718a151e395af61d88a611a923d24b5dc3df15ed5ae6b3688731a4e3922b5bcae916b62c048c68a94ad6b2db43fe8b6aad671afc2ca56b1882e5abe20a804099af335c007563bac7653f2b56c7510eba12b2b55c2bf05720a72b54d5d916714a1e20a8313250d30062168c0116422c9c6a38b24980310b4a828c01272e2ddc6a38b7c97b7106c5ed56a784be1e92b52c7550ec212b283ad07516655a8e80d8616ad43214c38e9670ad3f2cf456793cb15293bae36888191dd55a76b09839ead371b3430a56998f421e9429c8822ad2f17bc03b8a8cad2b48bc007569395921eb456556919a422be2b1fd63f167d5a3e5828b1f1b462c9ab46cb5d165a2c0c4eb8a96ad172dacb44c86f0f5a2db2b43cd891669277657383b116522b9c549807706062772b42c30312995a0e595939716795a065b68dd71bbe2b8ab3fcad9012e29f2b3ed64b20f62b5cae98cf8acf70734007567995ae260459656779bae2b82b3ac5950081561e1bf90d392fa561273cc009018203ccac395d32b12434c73c5603a8a64daa675d07b16e6580c56c8ceb15b959c6032800eacdb2b7c6368af69a17342c78c54cf9b62046a178d4cf188e581417854cf96ca2e0c68e8b7c98032c849cb8b64885b286c5f08c3f14a621645948d8916750bc650a8c5d10de5832115c22b05e210b460087372bfa533c250947b2cd3596cb375643a1520f341e783870062157c3d254cf85e2300439b95fd085a08acb3681732cb2533cae1c49b001d533eb368173085a0bc460087372bfa5924a674c01ab8651ec216966d2c865964178822b2cca44e46009668ac8759b434c95c3085a0bc411583dd08f60b1c202841b057e1054afe96432cd21c1c42981190a6644e41cf8501074617dc0408031079a59c43ae876316e22dcc4438a6f18ba21c4b3987bd158e2bdc9468aa8ace72b2c557928d15f959c645f876116e259c45c28ab115fe4e74566567190b6292c61588872b5559be5f1800eacdb08ac178842d2cd72f8c89b55c3ab8610b2a67d4cf2cd31e8c1ca866cac870b1c5c6800e885b0bc421687372bfa08acb2181731e6a0102b33c1730081590e178842d0e6e57f4af4ce3f26a73bb40204f5fac923d7c2555137a6ee003a216c42d04560bc49a9947b2b8e590c005804123fe164caf595e9226d590e11582f126a651ecb2196658932003ab21d1390cda046c016802b26965252a48cba5008144de89b94910959571e3338669227257acaf4442d84560bc49a9947b08f600fc16382bf057257f42168b8d226e1c1c4298533001e140428284eb299217dcaf580590cd2307434c88910dc2571c3b181ed117222acb2155c78bee019c1ee95c710fa3d541d196612cc72b9c5c28aff20c20c0c8b3566198fa57d6575893190b60c0c49855c785720b0c1ee95c7084a22ec22287670476073c5b78c8b14e2221c5b495f50e5d571e02c82b9057e0b0c205834b2c8608cc1b6535387b2571c21680410cce3cd42c99353292300bca484f5f805e5252216c2c71ebe5242178c42d05e1597e250965dac2655aab2dc00f2cb301042c59350aa8b2f8c19f8666842706cc1094d4595ce2ddc5c1954516f9146603f85f688972dbc42c8a4d1922) (q (ReplayFast.packedGroup 6 0x29345258c3718ba25f467197370292065cac283b12e695cde09283a3028a03ccac2973587020df4771887302ae041c2ac96ed125a57648b488d6ae672e941159725add2224ab76cb310d0a2c6ab74c81b00815af6b249663ae520102b1bc7370ea6203cb798f5e9cf3566c115847b2c6e4d7c42c8a4b19c6598cb8086990da238a433696ef1bfe018c016813d09561404282800f062a55dc5b880f31cf248c4ac256638962598639b8854ac6f12c439b87532c9212ac336802d2c2337fc42a559b8d9a199cae89648a30f2bf41ef8acaa2cf5cd455e4efd989604dc67c4eebac222aa2258ceeb1dfa12c401e813b1c5214cc89c887d188a140427e9167118a1b0c8c38668a2cf3bac258813b07b244e428085f700ce00f4714853310fa0e8c36996e90f2e215417f89e1a28e2dba258ceeb1dfa08acb5e89e12e4a12c443e95c711660e8c37b86990d7e17dc03396ef028e14cc018828d0ece566cb7994ab2b6e214c9b68e332c6e2b9c5c291671cb558deb3096c52be9566e3fd9663193e57d25d5c71d2b6d12c64f097251dd63bf411584b1095e0f6401685010a0a199c33696ef0ece37fca2686990d7e1af4459960f0dfa03cc5d58ae7170a2cec5948acd15fe2a4c2e4830912f12eae5d58c2b19c6561472d8b3f165a2b449598a96ab0b58dc55b49e1ad7a3bac77e822b0eca1d9c280850509d6278443e84a30bee571c1d18f5500ce57ac0a388c507aa47fc366888d051a5bcca5588532b6e4db4719914715ce2b340078aff29920f7c1948ca32b09278625883d9005a199c33696ef1bfe513434c959b01fa1b44366804110361e8cb76887d1136091c1d181a301e65ccc5738b5916762ca45668aff152617241ef89e0ae6721645258ce3149a25f456397332c6d5cd61ef8aeeae670e04b98c309158d5af6b618efd0eca1404b7084b107b25af2b97d6151f775ad47dd572d9b022a4ab93cb2126122c92b8bd5971645589e08d94e90b2619aa775ceeb2c4e1b0cada86690a0213f48c356279dfa589c775972504565c9c34c86bf0d7a1d943b38b6f00821404b8b88530e3a003cb9784a30bee5bbc04087970f3a00c417082c9040a5cb2b97c69907b219b4b12972dae422162b8bc0412e520f640208b6f0bee5c5cb95d7290a665bcc3d082592ded5ca63cf82c10f495c9e33395c707b15c9636095b50cce19a428084fd07b21c140b095c69dd73bf477588bcae475bbc2fb5721949630acb8fcb732e3b2b84b8dcf17158d5c5e3fd9715993e2dcaacdc4b107b200b4017866d0276513479180090c363c44370949b8f4600fc134533fae160102775cefd2c4e566c3b28501267e13ac27e8eeb04561414b4d949b16de128c36985f700ce5c540189717188d5c6610081ccae2f08ac651804110360b8412c82c9044a081414e8e3307460ca2b8ac0812e27010440d970dade6003aa4dc6d308f612c41ec802d005e19b407e8f231bfe0104004881b292a1e8c383824721620ad4b0788c716de21645268c37293638cc11d835d2e1a5c4659e8b2b18de2a52b86c859149a25f450a970d2b261caca28886d07014c0698080f706ba068ab87c03b1046580ab86c859149a3174b868dd717262b7ab86cdd715c95c2e40d82590f415c2608a800eae0f0bb40e481e3038a0a74226823aae0b1ef4530533f8cd2566c77e87650a0250ec28285f7267e571ab81c7bd16d94cfe0b481611eca4cfc463560fac4a0102aedd60510b2293450a8c5d2bb61cacb075625840a0d1c1a783572c495c0644996d9adb6199a178d60508f60f641788666ac4f3bf4b6c96272d815b9e35e8614adb312c41ec802d0cce5b6433642f193b61b049af82f110b2293450a960d0e56564ab60d6e12d815b6e2c68e28ab571b0ca2f559b9dfa1d9a787d6c12ad617dc36995ea9dfb3bf478796a510fa22c47274f0fadb61dac275850104563bf444b847b116221f441e88af1e1e128c2fb96ef2dd2051c1ea853920be0a34a55870710a65be4370803b02e208241a795ab19d741ec675950995a60fac55b4f0f89620f64016802f0cce19b409d95091e46017c01f959a9dfb3bf478796db2dce04ec29996a52dff22ecae456e79dfa3c3cb6d822b2dce5a943b0802d005e157cada866d0d3203f4791805f00123b6ca4a87a326c2091c71996ff15ce2e0c5668b8507ea3c5c1d8902f06f95bfe7198859149a292c4be8c2b2df6221cb6b96eb15c15bee5758b872dd70ec41c056e7adb63b6cb6d876b09d6140477e8f0f2dd6571c2fb96ef0a725bccb7396f9ab6e186ab79c71d29d21e82b75c4b107b200b401786670cda1e7c3d18f2300be1c74134861b007e5b9e45d86e0ac431c7412e87a49dfb3c3c77e96a50ec2157c25795b52dde17dc37b9620ac07042c08a9602aab70d3c1a3955b001d3bf6787876b0a0a1404b738efd2dd61fec09d83d90bee0d9cb7986990d865bfab79c669027e016ca26816101f20212b75cefd2db61dac2808f0f2dd6128cb7d85f6add70f6433386c311813bf6b6d8edb2db61dac78796e709d614041158efd094617dcb7785392df21c743ce96f30082082c01882e505913bf65b884b107b200b4333866d0f3e1a6407e944d0e0e186c5b98e331e3629c453789071dfa574ab73cf0f2db61dac280822b2dd6128c2fb96e7107a5beab7fd07b15ce327c57556fd8d4a) (ReplayFast.packedGroup 6 0x27a4aff91b30952550c45e5627a3fe0102aa1c76d230e5394aa1800f062a538ca7481cca58714e4961513da27a2152afbcadd0d4a2b62ac3d5f729832be4a11c3e515c146ce3cd88bea1f75ca4332814900620964170829c93d301cc3cd84b108f6140427584a70eb622fcb3c96412c9628444f4907b15ba1a14b7a967c93d31d6c50884a72cf213f4280873708f6065487d86990d7a1afcb1f88590b9227a287dc4fd0a02065425287430e0a066c22a8031053a09649a949e99496338c82e8c4b011a019c5b98699193e1fec3cf96f30cca59c2039d5870f3612c439b94232bfe12a4b13962916de1a641d1864f10b229345258c5d194625f461589e90bee01cc3d08247051a00c4092971d1c662bac5c08b8715a25bec87d8047228d01ce34c8e330ee2193c3fd8f110b261894411829f193e451c5758b81170e2d745688a97236601cc60b94c112aa12dc87d49e99c660e8c4f456298cce19a429c970f21a5589e2ee86e329ca2154aec86690d322dbc1d1864f10b229345258c5d18565c543fd87a1051a00c4092961115d22e1c78b8aceac2321c4439855922961f141428c4f159557feb2484ab1ebe1e7c3d29729005a0024b13803d1045508e1eb879b2b0e12c428084fd0eb6508c0ca8ff3149630acb3095d90cd21a64b8f55d9828237faac3c4b10e6e4422a11c3a3094e1d6cb3c907b2c965904a118adcaa870d44020820521d20b9c0549542a9cb461c361970f0cd1461e29c86bf0ccd3bfe3d094292cf50656361819491db2bbc5808af5258e2bc23cdc4b10e6e1e6c43e88ed1dfe3334869c1412c213336334866d0da238a2476c4b10f3621f41d18899112e226c3a1873708f6193c5d295870da61b3444688552de61e7c3d082ff0abe091c4c9828d006242c40078125028e0514021831700c2434c255876d0bba0844aec80c311da2b945be918729c923b65b7886111da01ec8a348ed94a626ec526897d1212243c49388ed002a33341c0959b86fa055c08350d38a021414253875b01e657fcacd90d306f9561e5d2877109621e6c43e83a3112e226c39b87210cd2199c07e81410abe513401882732e1601040b08115001e21540d482ff1422561c3b6821116de21845708a4d194625f419381e1127625545d755d9803e0da411d558781fa140428284a70eb6574474b80f32bfe561cacdd167230e2dbc42d894d14ae29ec53c8a7f11c628b2a0ccb351b262a329bac94d15190a0641b8281106149365418aa11fce2bba7a7cb1f166231bc5444e7995f24dd45554baf87020dfc155825493bb2a8c59c937515e126de56c96ed1bad1e6e4db86d30cd2045400781a9021649342af803104e612c473c8eff2c061e6c0b4816101fa1dc401e87430e6e1c8423d864f10aa0bfc50889dd0bba129c3b684cd0b82309c7a786e3114e1c141eb8637053a0b2ca0c8ae917062cf45808acf152a216c1ef8baea83350645738b3b15fe2b3454983b107be27ac5ef541990b2293462e8ca312fa2b841d8837f1dc621cc8c387c3261b3af48a54f4f84220bfc0d48273118e5c1c1768011053a0e8c5b88b6f16da21645268a5318ba25f44dd8ccd07020dfc155825512b2255449f81e123664c324eec55f006209cc33480fd08f65924acd80890a02141427e80f30e0a5cec4ee885b149a30dc62e897d1e9e0ec456e8ad7258e2b627a7d5ff07020dfc771887305560954b76855912ba2554aec88f723661a3c58f4eff8da600f4b144e798da600f492686690abe38a44079602936f12c439b822b1cf212a44db86c10cd23bfc5d297130082043cb8580309dff1b04b804a0f87620eec56949b7a83239e47a78ba50962129c25487430e6e08ac23d864f10aa0bfc46397250d9a2234b79879f0f421994123876d141e003c021805d00823bfc2fb970b056a192c018835d024a065c11d814900220e8c5b68b712e662b9c58a8b59159a169c27289b718ba25f487d573390b229345298c5d12fa26ec56390fb199b2b546668adca1f745a4438887307020df42ac83f311ae43eab92cba52e4950667a784b10e6e203c3d082471cf22e94b7984a70eaa00843a1822b10aa4aec73b82ff0d322294884800f0086017403080410bee0d9c14f970b0c962dc40788f4102ee04945b7885b149a292c52a8c5d194625f45d68ce314162cd4b99941915aa2a6c56e8ad321de3fdc93c9285297e2e5aa0cc3b11dc621cc1be855907be2a74a0c8aecae672aec54c8ab7158643bc7fb83b12205506687791029e9f12c473c84a7045655acaf585f72e6657ac07e873710aa5c046ff80630d9a050409e864b1e9e44f4abb876d06ba03c411c84569e9f0bfc508941916de21645268c5d12fa2dc45638ae1230e0ec475a8f4eae6b1eb49185733896239e4253956b2bd617dc39b822b2e021b343258755004257ac42a8dff00c604f489e957701e222941b356bd823600b409e84ab0a0213f43824e799cf21b0425887370cce19a4b24850109fa1c1409e9610a32b2b5c5938abd15de459c8ca563796a64b1c591533fade6321499f80309cf312c439b8e79174a5af425285050a0258dcacd847b0c9e215417f88c714225ccc34c888d2de61e7c3d0800f0cca091c021805d00820184b8580312e6e5cd4b9dcb8316562cf454a85c92e7301dc6255735ae6e5cd44ee5737832e03cab9ac12510b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c2454557a38632333408b97010da20104130839907465e8623d9583ab065e7e5bb8b831aca2d92ac1d6051dc6560abcec0730e6e503cbca4c7b98f6216ab9fc6cb0d7e5cfabcdc6670cd2157c0888030af33216c5258c2b16e65ad4bbf579795920fac57d5795acba01cabc9cbcd10a95e46018978f879a21f2638cd7f0ffa31c2bc6c25b03995e2e6f28a98af135ad46e1559f96e62db4bbb959e9bbb1eb46ee8eb4af0f0eec57c4c7baeee31eabc2c22505915e0e0ee8ab2a97b52f4565578190b2292c615977faeee2212ba3d747164d5df65b58af916da5dee1dd8eb4aef32dbc591959719f15dde57c83eb158d5dd657c818515195dce01883c729a15dc613383a0aedf2d7cbb58b6a97c3276cb028b5f0e562f84532960916e15db63428b24aed72dc46b2cd651e3d5806b008b76aed3359c59b442dac461cbc9b5842d16522e0c3428b58ac47588c5b34e1996da2c8c5b595971c315d9e5378c5d16e23ad45b655fbabf60102bb1d3512d29595e3cf9729104509b685f8b3480e75d8c039826d2cae1d7cae446dd807e1b72bb0ca632ebb2d7c6a48b6aacaf5d8c03997612cae09b4bae9139095a00b4017976688872dcc5b8958108855d9eb9186232937199c336813b1e223c8c3708009293636c2baed75d00e55d8e03997610c6a17dcb2b97630eba5d92bb1c0732ec218d42fb96572ec65d9689c96eeaec709b403987632ca55d860399657095e5d763b1875d2eb95d7e1648040aebb09b4b29575badde55ac7149757807a57aab2bc07304da595aae0c5c1007a161cae0574b9b1e2be26d6d729258a36b2136c26d112a01ca136c07304da5d2cbab91392dde218c2fb575796e201ccba59756aeb32d7c5558a3b15f15d5e3b1889d15c22db4baacb5f14b22aaaba5c07311425d2aba9d74f23755d2e039826d0e6e1d443ac885510c65d2aba8cae12e9f2be4ba6c3df158d5d2e2fb8ae116e22db41d8805d00ce0bfc5558af9001e0c541948ac71946265c516426d80e611ecba684af04da1404b4d88a12e965a1e5918b710f36298c4ec9686ae9b01cc39b87430eae3db4b24802d2e8a2152b76d6ed16795d2e44f9749ab2e2c8aba3cb7f0d0a2d5aacbd59716e15d16336813b1bfd5b3659a93971645516ea2d8c6cabff494c2cd50d395de4e5c578479b941e21ca258cb71089721cc4378e490f5a2b946368afc83372844aad407396de1e6c258807310fa112c0cd84a9188a57c4462419b83361cdcb24866d0276434a87dcb732d6a43ea225c79b089601cc45788b329cf5c3c5b94df18d7a199a225c4b10f3601cc43e819b0e6e112c3aa95ff09522dbc5b98ae110fa31141d18af929820c0ca738c8b048e29c46f887a0889721f40cd876d115e57220cdc75b094a1d4c622964b10b6295c4718b731fe653048dd40738f3612c40cd80730eaa2dccb66844aae870d1c06c834eae832b541f28aecae7f3e94b1bca4d186e2dc4b1b8b34ae7b2de459b8b55258e2c92b00d60116f15cee5b7973790b2292c61596d7a982221a0cdc0730f36066cb6b57338c325cae2c784ccae4b3ad456557218f5a20cab8fc85b149630aca84ce5d2a12221237ccf250df22b8ab8ad44d0cd1568e5a988831742568ab89cae1227b2e84563419b80e61e6c25887370456066cb89876d2e2a02d489e571594224db2b89c75b2ba21a6435e964b234e5af6b5a8c9e83371e6c039819b2d7a22f43278b6f10b2293462e8b7115c229841d897130f8a1eec5ba57138bba1b8c42c8a4d18ba328c5b8887310e215649868ae0ae1f5ad442c8a4b18565bfea608884ad7b59245b99647ad6a2dbc87dcca10ccd3fce4c08ae488ab2604571445380be003a0cdc79b21f601cc258874308f6129c3ad84a5103a22fcb3c96412c963fccb1f8a4d14964e5c62e8c2b0d0a591cb5a88830d32066c138d07b15b9066e27e84eb0a0208ac0cd866b0e0a1654b5e813d08a6114422a804100be00c41a682bd0539066e27e85011c5200fc2c5870503360674229845108aa00c414e82710012070c05d834cad8b5b14855d0ab15d55bee42c8a4b18565c72b71cae915ba1a1456b50fb80e643eab6bcb7316de5846b5a8ac710b2292c6158ba115c1568e3528abeaae30fac56954cbab462e12856d0ad165943ee01e8e2902751be66bf8ae480e71e6c25880730eaa5bfca6584b10e6e1be43cd80730e8643ec46054cb89621be4254879b00e61d5452495c8a1f74b14a6592c52de61e84020800f2e5609642fb86f71e823d7e087866894931b0c33489e9907a580a37cc4b100e61d4c39b96491ebe1e7c3d28811027653a20cac149006101ce3cd89e900e612c43a18737032a1db4aff84a9117a4b1445f96e3149219a442a86f910aa1a64962831d2de601043fd96290062066c87d806716de0bfc64f91472ae22e1a524c6e3258a177432795eb23f217dc31b885500c637fc18e81252de61fecb088ae7170a2b3459d8a9307ea2e8404b8a4914e1584642c8a4d1496317461596fb110a5b5cb08970787622b82b7dcb872ae25842b71d4e5117959f63128bf08df3017402085f70df243eab3dc0832a254b1629c92c4832b1e6c0ca88bcac5309648d9c2e3053906568d984b10eb613f4280879b13d20654b1486992e423fcab14c4b1094e1cdc33496e32d79550ea748efe93d31e6c25887430e6e) (ReplayFast.packedGroup 6 0x4ec97d847b093612841758699103a1db4b9f8041095e14161738457045a0b22175c4a1001a002c237866d1e4600ac137813d02764bec23d973f00820bac34c84afae762dca175c75505d6115c41e82c904160ce4b30449780e611bc3368111095e141409d822b0b021b4402088970eca1d9c24b8031079a0b844468be08b0301cc237866d022212bc2828bb9092e16043b254d790fa1274a6b4581904e01cc237866d022212bc2828471046e04ec22c822b08f62ee42a28497093a1dac108976f07460e341e59727008222bc3708b6f0b0254f4a61808d10b2295449197668b03276c34c885b149a295450a8a0b18f62dec5968b6916062d74ad68ad1262a29b40eb830111e616048a357278d3215ac35f9726aedf21f4257576796a62c8c57c9761a5b22a32b97cb2515f62d5496c8a8ead9330acb31d777110d2ee6039846f0cda0444bc884ae8a0b127cbc844af80e611bc23882370cda044409d84af0da21b3436080410a0a2ee46edcddb05e1562604b93d68a0b11ec3a1849b0942127c01882570a0a4d7c42c8a4d186e5cf462e97790eda2dc4ac482e11d6a0e8c14e450584ae1d0c282560d910e26d46bf94bcab7f2c9cba39397167146ce12b91b2895f2ee4039846f08e208dc34c847b2e5e01cc2378471046e2ee440e866d022204ec115847b0936128424f876d2e7e00c402082e1095e2f825dcc07308de11c411b813b177219b2acfcacd07d62bfaa68caf719ce2b125dcc11108f62ee41d1838d2cc25dba962c20505912ee65b78bb908f65b226f7d78716e12f8612b978505392ee623d87430942127cb9f80310082095ca8149b595f6339c564450585ca0a74257c38d2cc108de09d92c52cc501ce11b807308f62ee4a6883a3095e199c33495452f362fec2af8e29071e0f3414b96ad007e2f8439b875922a112bea6883a3177208dc039822b0d3240dc9a8866d027604441c6838f2b7e22b41e6889510c6219445488ab10aa59848fd800f038e20741a384af0d96010416482cb05fa1d8c5b985052d6a220c5398a771472238c4da8c71106e1eac58685a716a126d6a5e843915f914165bd8b551fbe2dd4b5a8def110512be1e68031018226d425780890a0a1d8c07b959e936b11ec2fb84a326264cf40088b6d16e62d4c58797770b4e31d44da84e4ab7f01cca688bb9206e19b41c68111046e5834b30889d074611ecbb0876316e25824adf8a62aec312b401788a107b55836a688bb92ec25d9aa59c9db29665ad44418a7114de285c62e96092c195d9e34c83a316da2dcc8ed976716d55d865dc823729a20e8c23d87510ebe2dc4ae29760a2a337ec8a854d1977201cc11597712a8a5e6c18c94d0aee340dcb0d83190732550e0e58854977301cc5dc977117c6199c334894317f6045c14b8539001e1c74aa15771845601ccbca961b045601ccbca8e012f252ee6039822b1cfe2ee4b3755cf872e1e925dcc22b00e639fcbb8961a846f08dc039822b17725e54bce97832b9d5e761158073046e2ee4bca961b046e08ac0398bb92ee25e569178665248d5e0eb0d8e0190a619947004e7f863239fabb8c665179a0e6aae7d5cf0abe3c86ae78665248e2f341d0825f04ca00c40a3800f1e425962baed6570cca5a965e7839aab9f19b41c787a4a48f0c64bb84f2182e2019277fc6d3063604649479658977308dc039822b0cce19a44a1853904be13ac12f811717c62fec14b8bb91dfd13ae5e78398846f08dc41384eb2f2a5e74039822b08f6491c34c90370cda04ec79095cf04225a942a2887d11620e8c1c788af107a211caff80410ad65c9e5b98b6f13b621645268a4b14ae28546158c7511c62d7c9b5872b050a220c159963796a62be41f788fb178a257c0c182daabff080416455cfaf3a11ec5b7885b149a28544ed8b5f0e5e56f60ee8aaa9e4301cc923903702761a6411b84eb2f2a0c64bce822b08f63c843b096370732098402086cb0d7e2fccade8b7116de2164ae789db10b229345258a55142a30ac5058b5f11061cac78f82b30f9221b459b8b112bfe2d52b1bd79d08f60e8cbcf8b7110b2573e5268c5d2eb956ce5af958d8f662daaa59cb6916f635945c34f21af3a01cc92390370cda044409d97950632276c115847b0ed63c841cc8e8f13da096c0e595fb00621b2c35f84a3085a588cb1b97832b9e21645318b7716b252c45944f2188f60e8c5af8f2116ee35945c15247846e01ccbca83192f3a08ac23d95b52f361d8412d8399079a2dbc790c85b149a2854ad94237af3a1d9427580732f2a08ac92390370cda04ec0888f2110fa01cc115979d2f2a13ac92390370cda04443b2813b1e420f3401884a307960e3c1d185050a0220743b3831908f6566400480890d321afc35e80412c1e0804abb82c9046e579c0cf97269e431a6418c847b2b1a3c84b0483a30732096c13080310082128c36586bf29653c865318a5d142e30ac790972dad6a220a923c3192f36096c1cc83a3079a5e82275c4eb00e65e541159247112e3334088831917ba205c1308399114a0f6c17295950591491e115970089d701cc6668111022e5e5418c80092f3a08ac23d87670eca140428284eb2d365c0434c86d10d820104130839907465e8c1e692470062068c25180892c1e5c9eabb80f32e4e2ca4566972d16755c9e42d8a4d186e5aa4b938cd3151e)) (q (ReplayFast.packedGroup 6 0x1040b99247179a0e82a30c0dd0e2a48a464c940d80824b8e08b8668a453204c9144e9fabfa3a7a8b0d46103d5335e79e861c993314e4408879e81bb2dcc64c80dd0ea62dbc039869919ae2dc442c8a4d14962dac62e8c2b1106221c15983dd2a622d4c478814b07de17cc2fd86e115f2192c07785870b1603a42b494dd25c5335e5b78859149a292c61b8c5d1856338c441888716d62dc45878b23166a0acc40385c920ba4e7c0ad8cd70d1e2f14879c3c122c1335e6bb887300f20f045e24c9981ba1a643a9875500e61af436586cf16de335c5b88aab161e2dac5a98041053e217c64f8a4d1496317461588f1110e056c2f985fb0c4a019c64c8a8c9ba70f044394cd796de21645268a4b14aa31746158a0b1106221c1598cd716e22c8c5a988f12b2e43ca66bc88711060acc5bc8b11164a2d54342940d1aa503765b98dd301ba1d4c0398cd716de2dc442c8a4d149631746158ce316d6560459a8b5318ea220c1ee880911e2056c1f7860715f2213c2f985fb2ad2192c07783a301d24b8a66bcb6f0ea6037466b807310b629346518ac7060219a45f195a52546019c19581cf2b7d5696039912099af37ec38b871919ae44fe89f93249ba7037403986690be617ec31b8f6481bb569406e95af16e503766e995a50ea62f8c33386691e7a56b41c98bfb0c2a187432680dd01c64b8ab0ac535001d580600795cd8a6a01026e9d5a51ba62dc4ad78b2d170a2d74b168b029ba756943a986671e7a374aadfd3250e99374e30e86150c9a02c4ae68b2d16ba2e1c5818dd32be5569645d95a52b7d5736ae68b6eab7f2dcc5b7885b1496293462e8c912b7e2dc45b58b2315f22cd45ce87bb0f724e8c2e483ef07da57e663c8bc4ab9b216c64895c5aeee56fe57c891d16e156b69928854ab4b19a408b87531be23cf45f1861d0c2a4c943158dfb0171561e14b83da99af3cf466b557b852e0e72a59cc4f158d518e02081170cdd4d7e1dd8afea367379c5705199ab0e2dca794cf292155443658f85a716093c9e62e8ddf16d53c766908afa9e1f133cb3a4e49901e2e32720c5a7162d37bea6e839c9bb72a845928b21229e2bba5fcc86508ad2fce5b596b528c62d7a476d7750ddd125e1e68bf8845745bc531407380e6002c237847105d608ac333444b8c6a0ce2175c87d0cda04ec42a838d25f508ae24b807308de11c411b82eb001611ec1158bf3113e1b3422588ed09321d8c45089db2c0a2d7c3958a1d12e25a1c661d7592dc523b66668f23005a12cc4318f0e889733340058f23027a227c23796ef0d9a003423d849b0942598417f831d11421d64225835b10c655ca225cb7115c20ec45b5844b14c629a44ec88e31e9e23b4b54924d24ee2a32225c44b1d6a5d1a5f9c22b092e01cc2378471046e0bac34c96552c71232e4ed95a488871b2cabd422b919601cc237866d022204ec24b8471046e2fcc11586d10d9a0104661847b0885330e238847b0942126424e96051bf62154018838d072e1da4170829d13b6073c5b88b5f0e5628744b88ac728262be25f9c2eb114208aa221cb2316e22cd42e48e188457232c039846f092e11c411b82eb0456110a5f0cac30d0a2af23b7d76d16a9110e34c8b7308f65cb45388a6f14ea285c62e8a0b16e2110cb0289db2b99110e5a98b6d1f962c8cacb8da28457232c039846f0cda044409d84970d3211c411b822b08f612843b780410d96110a465c07308de11c411b822b05d6227c24b869908f622e45f0875911952f86237813b0d7e010444f866d02221a6423d8e4108e2003424f8dfb103a2dcc10580312c1a5ad412b8a73059228e41658b712ce620cc5dcc7ad16d51dbe23d84a109321274018876905c220745f083a329651606a6e91b30061125e039846f08e208dc2c0849705d61d743af87510d32002c23d88b70ede12cc0168f23199a2dccb6b907b14e2285cb69476f85d6218c175807308de11c411b85810ea25b022c0c2eb115201cc237847105d637ec44e823708f622dc5b9875f0ea21a645af8b712b8a29c44da8def2ed5125e45a82eb80e611bc1758666885b0bcc1a8845686732114382431186da0d22175c07308de002c24b82eb0cda04ecb0b42f18d323eec5b942eb892e01cc238846f045608dc17586cd0d820c441788ddb08f612849af88592b7e293461b8c5d11da5cf457095f916e10bc6237813b0da20104366800d001619b4791802b04de04f497d833923320bc424c876e86732234282431185d61b04368807308de04ec02086cd001a11c411b8497001619b4791802b04de04f4092802d2dde1164115847b114a0ce42c084990ec2276c216962317722ba45c18b2b15662d6c59e968303b6074c34188ef11920c446b94bb9a21a3924b004581902e03f423d84b30bba1dac17489db059208b411782052aee03c43258f1c895f5aec56f4339902e003423d849b09421d5432380212cc2211c164820b06860ce407c8b6f10b2293461b94432e210bae039846f0cda125c2388237027608ac1758581117e002c791813d25f611ec3b388bd0d321afc02082e708ae0d4425796148b0311ec1158073092e11bc09d8471046e19b400592fb1e4604f417585810d3211ecb678f2715d5160634c88bb0b021d84ae445818ed60bcc22b835117e612beb6a8cc285d70034005846f0cda3c8c015826f027a) (ReplayFast.packedGroup 6 0x1bc44383ef1f5601e41dc832e80df201c404885b14ae238c5268ca3186e285432788812ebe3eac91e806eaebf1aacb9d573d95f2216c5258c2b149a328c61b8c9f110a057c1f6973d2ebb22bcac0574782c25cfe09e819eae7b193c2ff806f0d525cee4578b5280df24145e2806f060a415ab93c5fb0c763d926c1cb7101ba2dac4ed8aab1b062d7ab92c1dd26cd5c5662e8d38ab7f23f4adf8c02ad9f17941974d3995f234e45af51ed816a47b2a53c5a7161d4a5e5308b708463292c61591b281bb2dcc5b78ee70462529c3eb87150e9a073c06e929703ca07a4a4a85331eaa5a6657c960190b629346518d3115c14a5e94b80dd2c55529ea538b6e8e831d0443e54a7ac024a5c06e82312d9e5a6462188b30eb65ad439a972d07ba1a64a5387a910b25b565298a39161e2db46b08b52ada72dd45aa8fdf1061529e3ad8ee710fa0f4c1e894a72da60894a71874d001e4dc49b056d3ae2a4bb2b4ccc8b14e2037494b9698ad9f4a5c06e82312e1e22ccae45699a9821cd2b00d60116dd58465728ba11595580694b80dd2c2157c6361866881bb08c406e8c6502224a5c3eb8b6f1886468cb9652d79e7a199a94bc231115e1f8406e95f0846308c45b94fed8d1e1a34477423184622dba617c0a9001d2fae0188f5f001d13d694b96cf040e5a62178c61d09ea1862118c85916e23b9c178823115c2293438a8ca318ba29845f58c1684630bc47f6881d2c564b5c57088592d6a29345258c2f18ba25f461583dd07ca2dc4b968af906060ec453086990f523b9c333866901fa0e0412382310e9a4c9402f936084630794112823125da0b240b4805f2c0144868908668a5af2b8442c96b5149a292c62e8c2b16e20ec45d0972515913fb65b98fed16dd496e4bf8a7106fa221412392d69fdb0bc43aa864f15c241ec3718859149a292c62e8ca312fa30ac5b88aab0762375c5308e151fda1564617888719123af492d56cf83864a5ab43c3b106060df2af9c17f17893b9e39f807285e3037417891f52be60c4c7738b6ea7c35374a944ee796e204443d493e11dce0e7aaf9c0dd05e247d43ed87d92be5591e7909480abe72dbc08895f329ba250c33687950a7237bc90d9266abe71ea442d8a4d18ba57cc5c38b9d160557ce42d8a4b1856598cae2c699128543eeb968b72979b216c6168735ad6a2212178cb6f01ba1cfc17895c50e6a5a1c3ad8bcd0626100cad787f50ac243eaad7c3c7051e0e625e6c81d16e62f34b23802f078e0a541478f21073237bc18c81172b5d0bc6b4380dd05e257cc5b996478fea1584b2342f1ad0e0bc4b4380dd2d9e1fd42b08666ad9f2dbcae283c701ba0a3c790802b2d0e1cfcb6785fb0be6021431b88bcad9f2dc406e95c52d0e1ea45b9876d164609cc108842f158e2164b5a8a4d14a630bc62e8a3907f621c44378b6d02721a345e08832ab8b5a1c06e87a92b8a2dccaf987f50ac2199c34c96c1ae5a5aee5378c5d2d522dc2af9c28f053657caae2c0dd2d0e1ea4ae255f386260e645e68b72ab8b57cc5b888712b8a4d7ab54cb9d15f1571642d8c912b8a2dcaaf9ca6314ba324461595f32d6a221442d959ead0f20fc06e5529862654a2b41c86f16e1567eacf8b84accf04443344b05960a2c5ab30c7190e2e59845fb86d12cdd598695d86d1114a1c5c4299325023247041cd83db005a596e29f9350acb304441ed51239d5a3482582cb050d0a2c2a7dcd65917c50a46039874d0eaa0a44a0781ea85231d544f680dd05220a5c0f38f2120aa082c6fb8bf7148a4aec0b6888d2ebd37deb0a8ba281bb01cc06e8df70e2a1d347dc96611f7642a41e780310a665d8a7ddc29721513ee638a8755107a27b43d04df796e62dbc6fb91232d6a3eec9924df796de0374039874d22465ad46fb81e503d2566443e83cf00623ee40078fbb99422f8a7dcd5a50a5e1bec7dc4df781ba01cc3a691232d6a20743b689ed1f76079c0dd959910fa22cc1e782fd0062216c2db8a4b0ad230ac2958df725854da62039267880a0102891cb7316de448c38c871710a60374458875500e658e434c936910fa21141e783cd006215a43328c7b2d620e84933955aa6d300f401f965aa247567489152c386320e841649552a2471d5406e80731f771d340f5829710f93c8618d936881bb3eec38a80dd22464b0c79095fd2ccd3c8696196570a7614cc790975ca24701cc06e8fbb22461c545f1968303ce250ab41c073001e598629d84790f3e1644b2b4fbb9f762dcab2accf31109518626384789f770374a308fbb2c732f8c992546181ba51847ddc6991f75585e34c96bcab4b19a433381110a5e00c2a30d4612c2e56940f2962397c652963348111006252940075617a8c201cc0f4874cab7f145c333546181ba5ad45e694610e0e214c992811917c60e841cd8699048e0e8c64f8b7d170637745bb546181ba2f340399461022e1d344f68a4506320e825e6d6b5179a2dbaa30d5a500e603743b695bf03d60c644f6839907420504ac3803103d606ec4f6876d103a5184020844f05914c0e2fd93030be551860399460ab7f27b4b5a881d05220a5c0f38b6f179a0e6418d83132b5f082c164804117372e6c00755a580e61d32abdc3c71d1e5e32a30c5ad0a5615a25e6c3dd186129164f6957b03d50376a3080dd0eaa01cc38a9229193229145de87a50cca))) (q (q (ReplayFast.packedGroup 6 0x521e1dd9486945328a45b75525840a0102514c771044a03740378761104e2c3c5af8b2316e221645268a531496285461b8c5d137630ac84793a11106221c159952511de28a4405857d0ae651e2a92d32710964e7aa43cd2107de452c01c81332a813d7e19185ea844b08945b74d4b80fe55725dac48d142a30dc5da49e98bde179c03c8d4a844b03745af8b7113d208940378f5f10b1064e0c995ea9ebf29343b08f5ea8ef2b84869d37f15f13d7e5b58c5d142a177434c95bf100e51dc58749e981ba2d7c11280dd13b601bc3b0885913d22dc2524cb7110b2276c4f4cb23149a2854ac68d29161d089641f82248bbf04fc2ddd1390bf5089611280730d32177c2dd8b708bbf19a43338533171217ea2ddc8592d9e08945268c5d0b765c5cb3b45bb886601cc34c85bb00623d7c34c800f290e08ce38e8c99046510ce006871b2a49109663690d32ed6123457742338082204cb794225ad9e1dc434c80dd104e09cc1128b6715be08cc5a88859149a31748d58dd714c21a2498f423395be09cc3b8882704662c8442c8a4d18ba375c53093a10d1a4c7a112c6992d9e08940398669084a016c2fd44258cd24ddc015802f13d2046a119c02f0cd24ddc52495eb29310896b678699044a2dc40378761005619a4333944d1e7a1874219422596e23124b67806f10b20bbc01586990ec2193c5268a4b142a328c4be97792eea19a4333918701fa513408a806300823cf476d82590f421c1c30e822521d238cc47295d304660e8c72f8ac684671b8c1399629039e1cbc39685570bbe4c32112c3d7053a089411982c906961092bbac69926ee0bbc45d83d72eea003abbcd37705de00ac3cd887307465dd400786690cce461ca2681151e7a010476d90e904b21e84719870711ca18746eb95d2aeeb078c12e829cadff1fecb7f576f802a1392bb6cd2d151905660ac8904aed72b546368aecad9f1a64b6787d512855b3e34c975f17c619a4333800f022e14e4b67575f8e3614ec64c922928c55b3e38e9229008116ee2dd976c80df01bc5b747b5939a1ed2a96cf57001e1c6ca96557f82320c6c5f18c6b0742518636792cd84ca01027abc71d06323d5a8a1d22f1cfe14cca6e50dd923a0fb49664ceb92d624723dacb970b5605f4378406f81ba01bc5af41d38e3614eca30406f81ba1dac03781d324821ed445887d100e621f42f990d50bf622bc31d8f65028e0db4989866923fe00c400480590dc21b741e6947b04120d3467547b5907e1ed279bc1430bed1ed63da80dd0ed601bc0e9807322862aac5b8907b15c2077442d8a4d1496328c6158f3715f20eec86e832eaaa7100c189821e9e6f220c44387fb07ba3cda9e8c01704413cde92094dd043e39fc429831b1e6e1e7a8a1c07301ba5cf43b547b581ba1dac03781d324821a648a195810c421ed43ea8669171217da3dac0dd0ed601bc3da81d2a78b01cc2f947b580e61a648a187b4a4831f4c29985b9094615a28a1c6330cd20ce48c39377107e20f445d813d02c201cc0cf96f31f1717d474fc07f001d074e03780dd0ed6074c5558b5f1f161f440398e9f115e21645258c2b110e0f7483d8ae113fa0c4c45897769f173e2c3e985330b7201cc2b44f8b96e22c8c26a88271f162be445d885916a6565c5268a4b14aa324462e8c2b1416382c6a98883110e42243e387c905665d7a7c5c42f10b6404c5268a4b15c2285462e8ca31856221c1ee97770626087c1d1887110e64c740ee96cf0e5d3a7e3e885330b7215a24fec21f1da655fa35dc0770311087e1cd839902225dba0e9c0dd00de1dac26a88270d325dac35d88af15562c8c5a9885914a6292c52b89511856238c3738ae11f821aac34c8771085e087c6f381d329a6076c85146e78fa2250c12f83cd177a3c84007871d0632326474f9553073d087e1ee94c113fa5dda0e9c6ab29a6221416690a30562490421e914303a6087c373801711ce23a481193c5178527f61898ed312851aeebb580dd00de1dac26a882715562c8c5b88859149a294c5258a550d7630dc62e89511856282c5a995971aa61aa435588730f8e1f244fe8f8b24c7428c44282a5055e086a7c5c1d30e5217bc67c81351a9527f647d977917891aee45d8af914962eb46158a4d18ba28543718b230d321dc426a88270c9e10bc9d193d11f1617fcbba8ac72eee2214644978300663b1435d884d24c627f2bc1ca4b175a30ac5268a15120a202c9368a2b109a498e6c18bc29f17293462e93d116464e8c52b88e3149630ac5298951186e2cd435b86b90b925b345e1935b126626bc16683ed087a22140c482b1043e032c0648c4b1f16498ab66cb23091e1a34b6653d18f924f42bbac627193a02dc76d883f2ee95de64e581310b561bd24ffc71b13fd5dd630a86190992131c05a970caee31564395576f84be00c2bb6c7d32ecd4ebe52b88e3149a31741df93af10e55dae06e8b5eaecf14cc2b457638aae21ba9d0c3c327414d8e3449362aebf00a45e189cf172e16ac95f86f2ae7b18cc2f94dab88f636ac03952cda7464b329adc6b9172e2f0c347923b10e5360e24787c70e551ed686a95808aef15dc92b406f96d603746c189db15562d7c90e81dd0f521edc3da885b00e62934651935b164622c45558b5f03ba01ba9adc5fb10fa019c9ad406f95f2216c5258c2b149a328c50a973d100e) (ReplayFast.packedGroup 6 0x2dac3d5885b237e327c52b86992b021ba4471862f200a5ddc21d57758c7617ca2b8c06f01ba1d9426a864113b62db4b5a864f0dc62dac3d58570accb01bc32096b501ba1d94b32885b193e292c34c9581185618bc802977eaebb213c2f4566580de03743b284d50c82276c5b696b50c9e1b8cb3287a916d615c6984885b237e327c526854f0ae223f42d48781139626fc92b56cd840608ea320c64116dd599643e815c8c8301bc32088c4a7ff1a94a4b4641a7fe0e8c0ae80dd00de1d9432786412d9a2e9c5e88bf12cc95b3606e806f0eca4ffc1d1815d0c9e01cc9ad94d92e7a599657c8b2329822b84181885b228e29345258079194625f46158de7110e322410c56378a6653629ffc06f27fe2312aa9c3eb1a754ffe0ae80dd00de1d943b3837303324ffc84ecaf929822b841d2830310b6451c526806712fa42740a453ff833200ac01686410036250c34c86bd0d7e1b0c9ff835718f54ffe99e80410626105410f48238b1a208a92dc3e5074a0c0c92d5389900a307a9adc5b72ecd05760ae8b72a25b27c44a14d4b82320c6c6a54ea398ba21c418f8ea282bb01bc0ae88bc9be30c8c39742498d961b3c874804082bb03745af963700de03745b787650ece2db45b887bd02ba092442c8b7116da1ef4371864f149a292c62e8c2b19c621bc438908f14c2220c8ed8887074604e457087fb100a200c1ee8f57225a2a346f885dd0c66452c2a2821f0be60c6cb32512d86ba0674320801b01f603e422b95b705ce56ac9bb4df1966a2c8cb66905d02b602445e28b97218244b2124c6bd10b62dc45b68a4d149631746158a611106476c4438ae10ff64ddc1ee975c82bb2dc45b686e3085e1354108864f02ba216459a86b90d6e1ef45268a531496317451c8c2b10de21c409c93ff100a23ec4af89f31be217743488027049137c659a86b70d721ef45298a39149630ac5268c5d10de21c49ff880511f6272c61b8b232d9a4d6c2d4938882bb21642ff8b7116da1ef4371864f149a294c5258c5d147230ac5d6886f10e24df41d193ff2d6a201444089051be205745308d3b0a662b84aa98ac6a7ff04e44198831110a09fc8e7855127fd5dbe014869393f61a4abaecf572afe003ab67c267039959de5b68b5f16e22c8cacb8b92ac6f01bc06e8b6f16da2d7c5b8956515f1563653e8a7f18da2a52aaec04b00f501be0378b72aa7f0c64bc6430f80020c3c0d6837d07020f8c083552d9db208caa43c319073d40ae15f839a9f830c0c4724d4d84ae0e625dac5c915790ece50a8ca32056271a037c06f16dd0896684831b10a901be06e83b3044a01bc5da8b5f0d323f0434c8211104e22c4457883f10fa0e8ca6c854510b229345258a57142a30ac4718b6b15f229b4443888307da201cb1b4bb581ba2d7c06e806f0ec208941d99487176a22c433496c30cce17ec42c8f3d115e04fc525944d18565b5c30e9580976b2b845b58b0f13b62c8c6bd8859149a28544b98d290f6e22bc5a9830303ae2ed46a689c6a90f01bc1128be30cd2199c08b883f107a211c43e83cd29b20e3c1c495a50a56003caff804093fb23a4bb743b396de0ecc11289fd1f832b846218fc093fb21645258c2b0fa201cc44188870ff60f74a43962913f9521e42987a1071621f29eec3cd04be5a9c429839e9f8341847e053278646312a1d9cb6f01ba089403783b316bd476607e89e6a3570d448bcca292187207c0075065874a10e21d9c7610fa201cc1d9975c94930c0c56c46e786062b721d9c699076619a42f985fb0c4a3d921d9c85914a626ec2ff8b0f164612344578b530d520ecc425870b189633e43729479098647644d743b38d561aa424686990dce2b8442c8a4b1856293450a87d1104e35ec6948285076622148bd902d03ae430a1d9c6990ee21fec44094d3053e4ddc33486670a6614e4b018040844b2dbc06e8b5f16e203740378761044a0ecc8328a4916d62b843d99230a0cb2dc45af89db161e2dac59a87b310b235d45268a4b142a31746719327225a349c6a490ef027223bc0eb831f119217544724a4987660894037876101ba29245af80dd20ca2dc41b789db0c9e2c3c5b58b530f6635d442c8a4d1496324450a8c5d11fa30ac9938f1f225a220c240918b1012201c0eb8955137e094c2928786a25b1f246ba828310e129265248b5e87670ecc5b74a29862a4f72498cf572a5a003c76c853b23d50ece06e8b5f188644b451482251106221c15983dd2aba01bc42c8a4d14a6295462e89bb14165b5c21782f316e22b84b8e8b531d8246ac1d983511fee2f1488c8ca722f205dc0658457074624c2896ca29044a221c45d94c0a0cb37c489c90649453310c5b894872aba28a411280dd00de1d8410888271106221c1ee82b310b229345258a5514ae324462e8ce31416238cac696cf2cee2cd45a9977715f2423c7fb8e0b23160cc41dd83ef17862444b1b89610afa54fc89656778ec20bccb3b85f30c960d74a6e845701d217eab67c8830ff6221c1ee8f572afe003c38d853b26ee4a4c22156778fa658a629988450ad1521e514822501ba01bc6218b710ec2563437185dd0422209c3278883110e0acc2f9861f0c6e21645268a4b14ae317465188e311762cd45468af9211e34845ce85592296521c75f884f18f15636039913923d63b62aaec06f0ec22c3aaa0d4dd043d)) (q (ReplayFast.packedGroup 6 0x3b9c452889110b2293462e879b108a21b42fd85f30c96036c07783492ecf0bfcab452259b56225c6d5922525755c5e0b095eaa9cb2be45708ac707565392912cb712ece36ac45188a52e2e4892bbcc97d2ed7420caf25767884a5d7e773973f8cd217ec0b595eaa70f1c54afe87a125f21d32914c83f04ca205c20d9229270e1e8a498cbdd102e106c77f8930a25b14e48964425884a2dba84cc3ab18ba25f49bf837d0f524262212cdab114a1092b8ac6650ad110966d58897084959a6b8a8b6aaccb0c04ab44425884a34e2b14c4c9044a52a269ccb6b10b6293462e8d3916e157d657b8b5116662b149ad8a8aab272c045ad8acf167a4d6c54a549ba9362cdaa9dd75915c1540e2e48fc0a9cb0c241bf54cd8d9a05bc0b58cd70cdd1dbeb5c96e32b261dbc3d9937f15de52c457a549b95f62d545478ac926b70614975529d96022ba48c5c3a520bf0c0cab44cd785e2335a212c83f0849330e20d8f57001d31b63d4884790b22dc4422ca4d18ba29845268c5d173a2b4a212cdab114a10923b0cc6d0cd1109621280731b56203c44b884520be0f5c3b0876b19861b443698891046608dcbb38041001e211c0189153810217ea423c84722a60964bc24cc3a0be211421280731b56203c9bb86692ece330a857cc4f156d1d866d5889720be0f5c451842500e61d8485786d10da608cc0f682370082490400791530062043c04085f5029218ec0d2515384b2540a857c4252482417c0398dab101e4ddc3348cc3ac0631b6af585fa884b36ac452905f19861d846d58897114621645268a4b192231746518ce326b6109495d86990da61b341198c6d21de08dc007804316e21e6cb719593076221c43e49597163e305ca9d918a846f1c6c29d8236884b36ac4228073101e2244bb39377084a08ccb018668884b36ac4488cc30ec2417c44b88a3108e4ddc42280732ece0f7442c8a4d18ba4d6c5258bad194628541eb915329ca003c01f95fd057e107c26686690e0e38cc74b810f289a00c40d18c27053a31b432381cf046a03cc21296e3182e2d9c60a8b2a884b56345ef8ac5159e109455b505f9b56203ca4d905f215e0444afa826517ba250a82fc41b083a2244119975f2cd1384608c8e111e41330e6d588a51b56225c82f8dab1146216c5268ca319864a7282fd05f215e04446d594cd0da61b444078891259a57d63d08853074157a69668cd8a99b36ac95d8c6917ed417e6d588971b5653341eb880f20be07b4a81825917ba5396af492baa99b36aca4dc80f04be1e843d1853917ee4e1e70092baa6b72c5c582976a98db31b459e53439646565c94ecb71244b216c5268c5d0f3531b6b768af118da2b628a9c6d31c7d42be039962900614276055800ea10f2244a66866e9b5701bc5b9464181064f92283c0710c11141657583a52be913c60a7818881bb5bbc2fd406f81ba01bc5af415d875a09f4711406f80de2dba03ac84f20ad01be03780dd0c9e13c43d48b6d10b629345298a4b142a23f451c8c2b00ea276cb5a8b6b0e5646fc41993351afe22142a78ca5239e495c4e0901680eb141c546885b14962eb46158a4d194630dc0378b6d01ba1d940ae84f10f5219045a9908700ea2c8c28288830d32560433486211d2514160ae806f09e203743b3876509aa141c546885b149a30dc6518a4b18562eb45b686410f522d4c843807516462e9c0928ce30ff620146d5884b0e16427459a86210bee3d940a381430cd247fc33686990d9e1e54462888700820f74282509da6664e1c60f4dab96a6421c42d8a551416293450a8d751b561cac0ef90d50bf656047b2866923fe1b840a58f51215e2f1203acb530fbe2e9c5b6807725de4a745708bd10222250c46286992a522b1c180934324ca25346d2828300e919065d38125151a216c5268a150f5221ac32786e30c822c8c31985f72e7a22cc8a981470286020424c909d1eab503c007464190b629346518c3700ee1904425884d2449190642d8a4d186e28546ba872b03be1902749cf650bed1a4e7b2956a8c83123c30480290d264362278c06f0c8201cc283815d01ba01bc3b28a8d10b629342788b3526b63d54016802f0a663a4a7aacf5511894d6e6518c3726b65cf45918c6f0b92536c57083031f261c9c6d244f181ba01bc3b2815d0a0e2a3442d8a4d1946292c6158b6d00e64354591807725de13c45a9929d27135664570529d86063b048e88d35246a25346d28283212d13c645984f09d275664a4d4d598cd20bc402f92fa89e301cc0e9935b0d7a189ca7286692e7e1c1427886148a0f141c5b74571857a070c107450781ba01bc3b3876502ba15c4283864093235604b5e464196d65ad45b68859149a292c47e8c2b266a35fc28b8d588a0f22cc5a98b6d06ba135432085070c76140431788591646560459a8a4b0b9230ac6718607011a26445d381971d26019c6258487246a56e4441933302b64e224c8d7671ea919064598b5306ba006c3209581166a21645268a4b14aa28546718a0b132201cc6d58ba71096065c303808d01f126462f98b2320ba1724046860501f212d40bb89908c8322cc1ae801b253a1f745d3819701f603e4041813f18d6190294ec35d003621f41e58c4507a614cc33696ef289a03da320c5c30cda19a41ec929c8ae32dbc03786412d6a03743b28b6d2cca0e8c2b88af916a6) (q (ReplayFast.packedGroup 6 0xe944b58c330e0e38b43e8925a9d6f42fc379806700224862535c76325ad13f63d58a6a86733adc19c8ee724490ce67e582f11d6e2dc419c8b6d15c22d7c27e87bd16a629845328a392eaa1d8c58785a710621fecbc288929f970bc475b8ae116e63f2c773875923ca01b29fed00916693f2e19c8b731d6e2b8417889810ec65e7227ec63523ca13f489c80730ace5704b684eb795c20bc475b979f0eae1d647e5975315562cd444f8b230b922dc41d883032e92375c8458a6300e201e44ec896b27fa3622bcfceb705e2227c5af8b7115c20ce45b682f12eaa1d8c5879753166a483e5918b712e924fa275bcb231d6e0ce45b98ae105e2483c5af97918eb22602907cb7115c20ce45b682f10f7a29845318a1713b226043b18b0f23ce12348408b350e56077c2e493e9273e17ac3478071241d3ade5708b7106722c8c5b682f12e92375c5318a1713b23adc5af875920f53ade5a9907b0ec62c3c2468eb6a44b5e4417849eb93d64c6227ed73d09fa4834334816124495e76912813b22725e4643185f2aea733ac178574d9fe62e02ba5c2c3041d5cc65748b2b170e5c5e5ad8a9516025b2c7014425884a2a52b72c6390be55b5622b88c2ac9f11dc33351e58c6a17ca675c863238d112e2468b18855b0ab4437433985e21d7c44e8ae10672112c83d433996e20bc444e8ae10ebe1d7419c91e720f50ce657083b106060bc43a88b5f0eba2c3c591848d16e61d7c59a907b23ca2a3419c8ae115f253046759758a8ef188c8e34339833a190c19c52d7a5ae593c3344b91891a52c45c88f18a8af002c05c444b8cd218d422597170bed4cb6b728ad6a3cf18a48e3d2d70c29300e2c48666943f2b845af8b6b16e22be43d98c03143e4dfa178c2f116dd38d69bb932c8a0f01e42834e2f813a01c48e34dff8d0a515a3a0c30907564dfc1ef91e685e30a4471a8dff2ac636ac333858d285238bc44c82f1111e19a43a08ee70ff6226c42d8a5314725b54a3b87a915565d2c5b656d595c2216c52b88e32ea62db266bcaef1b4a29fa4bfcadd15ae2b4c96c8a7c8e8336ac71782911c6a22641788ee71bfe558c3b087fb11361d6c3348667111e03f42c6882128520aec3a08cd712fd5766ba68ae099af583c42c95d910fa1ea4b6a47418eb636ac3338f3d0cd2335cb4d944d0c9a038c07081410e8208eab97cc6510fa1d34b61c29707a9556e016853e9bff36ac7178dff0cd150ce59b8bdf151d412e5aa8185151d25fe57c8ae1158e0f7c4bf4dff81fa226c645c89307ba25fe6458ae112fe412a6acc00d06390bc67178dab11360a4471a8d592ac61d9417886690cce1634b9892252ab50bc61488e351ab2558c3fd87670eca38bc33486670b1a50cc41082f12c4a5764bb88dfe85e3199c28b96c321aa0bc4058808d10b2293452a88fd12465cbcbc8933516462d4454592d915ed5e465ab8b2715fa4b64548573185e2513402f802d2952131c29f555b95c2276c59a8b232e6235caa66cadd15a62adc56c935b14f935661488e3513b61d947178dab2d8619a444d80fd18325e447198d59299a2b841d28aef1ae62bc2a66cae110b629344be8e332ab5356633482f1299a51346ac9770af235c9c6d892fb02365dc6649887c9e0f00f4783576b883e224aa66d4cd1ced5c9e2108892ac4342a433482971c7138d67178dab113638d2ae3d621001d38d671a8e2f0cd24ddc33380fd0f2e1e3442a887d05fe0e8c508885b149a25f4570955baea20dfa60cd7270be50a8621c843b0542053460c5489957a34ac53d4e359c5e36ac44d8e34a1a71554bb84e3590b229344be8e3515c25d4433480fd2097279c57c4e359b56224c5d28e349c5f2dc46d582911c5e412c45390d2a8ef51dc42a874d062a37fc01581eaa8ef214c38b87192ab5434e5708859149a2db462e8b6b0f5a434a9c3cc8b12fe5daa825cdab2096206c71795c70e2a3bb477380412f22461c3a6828b03ce2ef4996504ba0962dc299fd33f0cd1412e6d58e2f2b8e0a448258ee71126229c1ee93870f52216c5268a5718ba238c5308ae515362b4c1dd8fcca097412c5b85187a912199a825cdab1c5e571c773904b230e199ca4488a72dd2224c42c8a4d18ba4e1c3d494769c5f5e741488e2f2d175a2c5b84e2f9c5e0a44bce979f293e38babcfc8210076571c7738760af3b571c7178dab1036206438a8ee700825e443a692f9177a21540df932caf2b0a2c5de532da65a003abc8d1f50f1a042c335504b83d2412a717ce2f16e15a2e42c8a4d18ba5a2a717cc491c5d5d7e264969a9c5f0a44717975f2d175d24b454e2f9b562e947178291118d38be7178892aebf36ac449975f2b8d27c629c89f0abaf575c449578d874a451abc2ce3f244959b60b2816f01f158e6b1c966cacc319a4382944d0332406ab1cc86f10e651443de83ab15f937f65b68b5f2e9237f2ae3cb7105222db45af8ae10f7a48c2914c2ed08ad4896ae38760974716345d14845a03619a2212cb2b1a5a2cf2148cb6f084a36ac42292250da21b4c1489229008120fe2f985fb0106192a148cdab112e20fcb308290a44b1094422883f2c720a4264cc715193121166d588971b56489436088a516e2211442c8a4d18ba5e0eba4879a908b10946d58ee7114a2164bc18a4d18ba1e6c4228e3310da55a2bc1cdab244a1b0421287530d9a) (ReplayFast.packedGroup 6 0x1864709833b016a56b2709c3251a2a18a430c808d02b20bc445a88691172227ca328e130e2a479c42a8061063a06fc3a584e72cc1384e7198e1306c62dccb20974d08aa47f43d68ad31c122ada709cb711c66384c8fe8ad315ca2adc57187ad1c1147f6b5a8af91cba519c53897a12d25384e5968aeb152e58f4a274d159a2a384c1af88a12b91384e68a83251c26219c8e351bba186570457497171655384e192815905e218b430c86150992131c70988c30cce47f438a885500c2003c0df81c50e961d2427687db0f1a224c1ee92bd047e2dc4ba48b6d0f3640948dd51fda6e238a429f93252f6d384e192862d1a2a22747098ae916562d6c5808b872bda5b2cbd34e139a2a0c9430c808d1c264384ae04e13ab820d8c8d3907b2dc62b4c7098ab6a1875b445964e818e8e3a0423c4d1596e20c940ac82f12f0a22dc4508ef9218621a43188b2316a6345457050c3864a05641788ef90e2a4ddc42a8c0b037e003c031806118d647f268ac685003e2dccb5a968107620c0c5318a5d1a2a27644b58c2b158e2a3403b832d0bde073c23d8981110a09043a583dd04061c5c8615785864a0bc4434863116465e14b6895c12e2e2ba2b68cb03170e2bac5ae96d1152d5e16591832502b20bc443486311df2007c44e978515d22d6c5808b7f152a2c5c1d283031c0601dc0c285a71a3e0f741ef896d12de224c5678a3912461feca4f97bd106e25a4bd182cb156650a41215785864a0bc4bc28868af7b11840ac57b78ac21d1a6adc5d51ab50c965b88b35064a0564bdb88b9114222dcbde941d16e62b84ba48b5316da56048898b0eaf7b2b8419288b916462386ba48a8d11c2375abdbc32511725edab88d7112f731554bb74bd980ee2f62bdbc1590e425ee4bdb57bba70a5c72a37c64528dd5ede71997b6af73228419257b795c22c8cba48b53166a2dcc56386a51f3233ea192cb7115c22be4bdc8159064a5edc23097ba9c2f190c9cd4325af6e5ee470b81592f7a2b8457c82f107621c547198b2316e62b1cbce94c113022a34192891d0c860d8c046896b1b760ca40e780670e9203d40cc91f4af7b2b8457c97b72f725eee5b98b6b16da5ad43d69466af73227c70b57b7916a385a8ced64923395ed653d979d87ca5e7270bce1716e1422e1d283030b92061403b8e031a3e422c1f183e112ce25bc6518ce31416265c729843f172e0b548164e1782b20bc4591974915c20c0c3cd8a63166a172448387071c2d5ece70e82d522355ec6b2497afae524be43d257aba31e3f3c65b4e179dba385c85bc1cf216d385e70b879aaf47558c71f8892a9cb21548b8c1bf0e9142ee1b18f6a84ef32546ab415996e242ec45c8ae116be09dc85d85ff22e21b8c3278b6d16462be43de937f14ba30ac4bd889f16e653040ac90e12f3a2a320accb7329822db4b3194e523a232240ac432586125e8a13bd0bb11722d7c5708b2322e242ecbd58b6d15f22cd458787bd0756172424693e926fe1a3c3468a6314ba285c615897b21021cac426889f16e60c94a6091d128ba0df435c827717895eae8b890bb05e218fcbd58b6d15f24e6c3de937f14d2238c56393f715565eb6333866907b255dc31f801b1d161c0c28a57aba1762c8c57c8a8d113e2dcca60979d87560c0cbcf4d578612355a285c4b50b2e142a8b8c8b5217520be8bf882f06fd42ee85d88a122e22dc2907ca8d158e29a4471944aa2e345c49078ae116da2d7cae08a5906c62aaa907c2f1241e369c8e397858c6257065708b2316a62be4b688a8ca41f2d4c8b882f115c22db45918b5f15f22cd41819277241e2a347428b0ea2e3227485dd0bb14d645c4ae050bb96a65e145b88b2316be5d245b687bd1bfa298c4ec89e514ba30ac5338a0b15c20c0cbd483b112d62dcc76091d12f3a2a3403b9089065a2e5c0ef81d721755ea65b98b352b0217246ff860521123dd270dd3d31096386abcec2f119dd45c65b88b732e9253043cd917118ba43843188e332f395e9e701836315295e96483891caf472474bd0c9771aa95e7e03b9133a2662472bc2cb53116e5e145708b7116462dccba48af929821e6c181927718ba2a3487086312f3b314c56355ddabba2c0abc2c8b72b835d24ae05755a0c23e4c537575386c621a2b68c30324ed577693b8a96abab32ec969517195c22dc45b98b5315f25304546879b204a45c2ae0cae116e22dccac0945b15f129ae1af95c8867341ec56b42f185e20ce453588630bee19a42f9813f00e62e9cbad4a6b86720bc444a8a6aa4b746ec7e5ccab2eb133ae5998af11546453c59b4c33abba2c9a535c2f1067222ac17895d505e20ce44558c3305e233ac53595c899a32c6455a8cd1152d33ae6198e3306720bc4ae487630ebe2db45708b2316e62d7c5638b53166a2c3c1fa85c919f622b41928a7114e629dc57c89d912d625dc4838a3911c60e947b9923d25524a1498e923298670bc419c88ab05e23f2c3b18ceb1865489657b8adf16d22c845a88a8b07ca380a90ccae11d6f2c8c5a98a8d15f253047014c3396be0bc47e5876306b230cc19c8ae116462dcc5a98b352b022c3c2e4848d0b4e22b457c94c120fa380c5388a75151a27644dc89e5141617ac75b84e49f970bc419c88ab2b9130ce1788c330ebe2db2619c2f106722b845b68b2316e62d7c55583030eba22c45878af92eb2))))) (q (q (q (ReplayFast.packedGroup 6 0x26645038a71262e31bc402880325e25f5c3968a13143628746718c3f1246254c4b8822111d2005c03b815325ce426a474c8e711d223ec5e1817d076e39e2bebc7c110522f14a5fc17d0de54bc65b987071bf6598a637ca71146e0b5c35292f5111620dc6c783ed0f823d4260ac2d703ba172450b89d9129e25ac4f291b525e20884302807100ee005c47388e9242a52fc22d872e82032d4c5b986a52636084408085a7182a281c51b8a71262e1bcc0be8c6f100a200c5e297d185aa1f046af4c6f911610d441b4c15891a172450b89d91372279463785eb09ca43bc038801511ce485446481d7182904065a98b730d4a215c4708b0f2fa229c46b48b6b2ea62a340808097011a5f5c56357d1961e1d8c10886a50b922794be890bf0c0a2a3404684b500360d8c32294310016579abebc31306b235f478683490586080c0078fb9882e3ee2080d2d9020241726bec3131af91ed63da8b6cafab2254bd257d39a12465abe8c9d9123e25ac98757cf85a220ca678cd2119e2359abd2d7a516e15f3602097c7883a5d52bd2d7a516bd5efe5d2928f97ee5d540208cc399860c6c08c928eaeab045c9239754af4b1ed45918b3516a62be4ba48b6d07761ef443c8a6313b225ac96394411aee12342838b0f1b761914563835b10d21d8c8fb575580761b4ca99966eaea71914acbc7632ea554ce29d94629987206c1328cc30e36517629d87a68f6b22a43da543586260d24a1a834ea2eb0d241a7835904111ed65b88b35164622745b98b5f0b92209c5a98af92e9234845318a5d13b2429c6158c79258e436465b848d07da1ed2883c88711060f743fd8f56a13f0c041f597a49d0b1d7474248cf86461cb23dac6a50d0a17246908a6314ce27645058f73258e233c3da4d038d0a30dc62e8d03258d42661228241056e083a48dc1851aae246c9754f298e2a427a6ebd09912e923860db8b6e905f0d5ca9941b79e5206dc4708ae1117222ac42686c10d7e1b0c37186990c9e20bc0208b7315f22dc414f94c128b65174443868d0d1e29bc62e897d22fe5a1c47b895d04f5238679481b70d821a645918b3515c22dcc2e48f9314de22e483e482f86062bbc5968b2b074a516c1f2945d20c215645378c5d12fa20ba0dbcf290d32193c8ba884b109a2d4c5918b3515c223844568af9074a22545b994c120c24c6c5388a6f13ca25f485f860506fe0df4233910122ae06dc7c748e1966a2c8c5a98ae110961a64acb8b712eaa2284ae488e1220e375cbdf8a63161e27644f292c709ae1812baacb712b2e2d4c570884b15f2348453191072eaa27644f286050ade3dd297cd2f90f415d5642586850f36441c53189d913ca3e5430251759e521a645a98b23166a2b842e483032eaa5f1c5b98f93120e24bc5028a6f14c630fcbcf88ad2b2e45d45b857cb96d635a45b657c791425d5659a8b230b922b8434c8af92f8e5d545b957c994de4182be3cb3515c22c8c2e48b531eda5f1644a8b70af8734b454b57c1952e364c56857a783665e9abdfc64500361d8c7ae86e102e2059c7454f9d9b760ca40eb8f9c9ab3002c6ac57bd8aca170abdbc6f31b7e4dfa794c15916dd0bb617681e91e515ec62528030af4f23bc464807106515e7e03c86870bd15bae03c85e8a657172c99556e787765e7a478c80911e1454618c9150adc321fcae443b5a2d20ed2980c01b2601590e3eb964297b30c045ec541580125052b50c6e300d93b860b98ee0a7bb1f7c9ee56258e365a82a42c317290908662bf82189f57201c7d54e818e2e3a02b06c87f2c194c0631d93009c97191472548518e4221429a0c6b72681385643f8e14a82b0c5ca0a557b863255eaafdc03b2c4955ceb7085f29dc300ec770548b9ed655ca98dc6872635520e18c95fa9b0b19c46c253f986064fe2661c81b19853bfe77f8be2a89f0c0cb75542b8c3e5b9a5edc17317b547ce14d91f2a5ff1c64a414f3b8e3a3cea2bbc5490aed495e01f948aa40b152492b508388de4bfa7b6c3030d0a48146eb4f2986ba50aa75bd11109253a9e13e82851a7a1ba441c4c8f87c605f46474e138fae42d264cc6a712f305f437743d98f9e3262192c047175d056657097b705e20564709908311560c941ec91c70c6222b475b43d9915618b430c861510d2199c263943d0a6625e41ec906d29fe037c42249798e2a1f5c7b6885500c20cec0df831c864b0c940ac9083115a384c17897b71e5247f44bc80c316da2cd45708b2316a65304ac08b0f16be172406395b90b4e123453889d91372279485385eb09ca43bc75351fd8e2a1f5c3a397b10e9125e63248979289e21a2794c32505e23ca4bd395c89e535edc0ac88ad1c2630cc5708b2316a62be459a908b151925e671989791e5247f2619cc3315c95ede1928b72af4f0d8c74257a3894a5882bd0c9db16be2c8cbc2cb53257b2db45b592bd161d420e709832502b222b45b996b515c22be4841902f87ca379c81789e6ae2f276c4e354698c3251a430e51fda3fa56e2b68d419158d5986af0887d02820f52af0c5610fe547b6316861923da1852a33caf515f64af45764c3395fa0f94619544f86b257229a7ca971c062c0a668ccd116d14af63d5934ea3fb578453b4e13915205624bccadd15b2574c5698aeb14fa2adc35289789a2b463464a93ca864b22540acc32502b20bc468a862910d2) (ReplayFast.packedGroup 6 0x3c8e38699088658345378a7311fa28e417587a9192631c4b6980892406145c3c180fb0cda091c11c822f07260b22638d6b52c1a29bc53988fd14721e04b69408b811632cc591408b98e21c6438b885317760404318800f02322f8c9a886cb0c1e14fc032802d011532ce63887190e2e214c5dd8101001e4cc434c86cb0d9e0104659930529760d944fa956f011a2dccb068a71123e25dca4b955315f152ee38b8719001e046499886cb10a602acab780651df21d5c07593511c5250f483653058232384405a841500ca0e6c66bc147011532ce0808bbb18e21c5c38c800f26621b2c34c88530eb23bdc1ac836326a24c1408c935110fa38a41d183cf0e9e022c0e78065011a335c5818b5d15a22a5c6dd8cb325b1335eb068a71123e335c180949795722b0c96c8a7a99af2b1c4b589772976335a998d3710c3131c60808855063637ec6388631010e525c36781a5179e4cc417554978c5a4b5a638d7e30202215418d831917765f9434c8c709bc7368c5874c7190aa0c6c18c800f1bf60bfc17587a918ca044433684730c3602345b996b518e22be4a4b83eb1bc531c65648ab9159631c454c42eb85d621f4bf3c52f29b15f96007861508e6199abf1c10110aa0c6c6fd87592fc618c43168087179e4b5c36781a526621d1c43e849f29b15f8e3ac885506360c646fd8ef7001e0d8c04397e30d9e069405c861b08da1d1c998cc6510f64cc2bf1c6150c3211ccbd4d01b0cdd5e4e14b81f097772eec43588c2a81f503cbc954a38576090aa30c4170081438614d83da9a0b02c468244b38ace12ca635cc6b21c12eee0808bbb16e1384618990e106b631ae7f786cb2d612eeebd4885317760464a518c6b073e518470854a3a9465362bd4d3d910a958f61898dfb06b23c3438e800f103e046405a841718d65506658834aa7b30c6418d800f235b14ec11b91eb174d450e31890e1016237ec36593730c3542fe66f831b0632003c7b5c53b0e2a36b4bf0866c9bff1f5ca6d410182022cd26cfcd9f110933c67e38872919f46b46954101919e22dc08048cf8202228467890bf13b6450cb028b5316462dc46ff8f6b0d0a21bc5318a5d142e30acbe588cf16d1450e4568100a17f215c47097bf19e204044568b5316462dc442b88e1217e1a142e48b5f16da2b1c18087bd2442354c4f18a0514de298c4ec97a8a17f2d4c198840306260d546399541011a15145b986850d4a42fc4f189e518ba281c53888730dde359c65b92bf056626327b5c6851aee27544ec8c2b14c621bcbe5963c9e4f101c20280410a7219b2678c101116e04044508cf1020222b47934dd993b234b2678c85711c227c4591810110ae238467894dd115a450c38a872116a62db45b98ac716e25d24ac0830117aa3e648838a8d2b720d841ee821f06363dac0078b0f1bb2368c3d493d914095f8608891f4afbf0d847b54dd98a763764788879ea2871c54201831306aa3c348cb8347001e3a3c8a183c923e95f7620c8a28afaf2dccb5a888aaf4b275467196d0a94714cc9a85441874637229ffc53b1b594c6e369966ea29b1f8c7335067805a00ac3fa4e198abe3862638c2d718e13c9e5b88b6d16e65ad45a98b231ace1a147938a6e9c33127cb0d4cf18e2a1f642998dac90ef1d34039874882032cd4080885711c22c8c2e48b5315f233c444a8b712e920eec4f88b6b10e6298c53389d912d6282ca2090d9193222745b688770ff620043ff8b971c322b1c1808dbb120e419c0d788cc9c335074a8794a3161d21de42b88e102022c8c678889516e22d4cba48af9077627c45b5887314c62764963847b14ca28e44b585c910ee1eb456383011b76241c0e787070e963f6c4184877904e2be444a8b7107762d4cba485c908324ca45b58e192ef61eb45318a6514ce21dc4ec8a39141601e4a20941d161e32646d185a709121a8c988883499e32d4c57c85c910ae23845b98cf1229a2dc4ba48d2114ba30ac63c8cb70566421a8a6c7fb11525ad438a87d70f3e14cca6d4cf196e62d4c8a68b712e9233c28a6cb7311522db48a686a5263617249ff83eb060229c45398a7514ee27644b5897713ca28e450588e3250a4c6419a8605262e4aa404e88f32f4a07ec16888d12fb2116c6c457a591e618145e28f51097a394c37688d12fb210dc0d9514d8d4a4c6c2e48721158e0c4c66f8b6b1ad229c45398a7514ee27644f28a391416238c85f8605262e5e94beb9311229a0fb4bec8d8921b2368c7cc851b2fb70c147cb57d9887210f41d186eb19da21f2bebc17d012a1bcc54685a72fab507458757a58976394c5878185283a2a328a6c5c90c0a4c6c5e2931111fe1ec448a89b1106a45342d385eb0a3612fa905c3b71ea1421e35286851a42482c5318a5d14ce27644f28c2b1416436485f8ce7193238924f8c71526522fdc40c89f10a72301c84387a6a653330c960975500814bc68e0826a98df0eec7f34c1587ce0b4421e4a1b8b4e286a50ec313068d286e9888836802f239c477801703b208824f7c7511e51254e08883a091d31a2c34493108f6b39a45d8410196be040457c41818d0e054e0c086ee82032cd459197d52f4a215c47087b516a62dcc352931b02022aac16b815311d2281c51b8c6f262e357c40288032fad23a624681dd142e4ca44f7908082a72aac16b81dd16e61a9498d85c9182a)) (q (ReplayFast.packedGroup 6 0x56404488a91c7657b47018e4d1ada09c419c907b186629f271dc6cf0d961d7c1ac949710d1384608080df01121d4445486112bda380ca0e95c09c07037caf681010042570431892188c23446c8dd41d394c62764a2140df9eb6384404481010c5a1d7443488a90c220d940e98e3b16e22d4c5b980df0d32598c5378c5d16461a1470140df8c5a1d74434943b0c32185406f84c9098e41b42dc92d98a7e199a71dc8a90eba18b45f086cb0d9e38ecace800f0e2e40ae24d8ff49c770c6c08c80ab0082019403e87f11eaa561c9a88e291c753d56815839e97c3186430a80ab098e27be9928f5483a70404708862d01121d744348f5b0c220d9445489ef18d6074c34c86cb0d9e4e740078b732afe0f745b892d9260a1a145f0888715de4a34550539d8e3614ec221881325254c16abf804107ba099444394411e41074ea1d861903a642727adc1011c2218b4044875d10d20c4c6fd94ff273a4c14a1882250992131cb588f5b0c26199ca1d853f0aba41b2982c3130e2e1c64982539d862604046358f0d260b47b40079305088538465b98e11011222a45918af916e24e745a94e1195f22c8c5a98089115204047088b710d0a507c34c8dcf2cc5507e0808e1125ad4e765468c338d0a30ca96ccaf515864e745535181816e010273ec00f017239f2684c685186629ea308cb730c2234240444e039e3a52c4a234d098ebe22a4080911b1c0531ae18c9180986757546904611820237ec044875f06b221a4b1e8c331a121844a1c861d011a22a46358b2316a62be45468b7125a6507c96c543986b208e42214c6b86b20c4c6354c3381121d7c08088a91866446ca7b8b2d16ba2e1ca1c8ad093df27bca92ccdf09362f3aa7bc10101121d7c88d88a91866380e5918af92eee2b1c5468e0316e14d3e30a86191e7a5ea27dccb1f15ea2d6c5618a8907d6380e18096e698670d646fd82390e2e1c640078fb9103d25be28985110ac6170a044c0892b9202244b78101186648949a781590d32380aa76c3351f8a55c29a7caeb21562cb49a78b5c9c0738ccb8e8a7112d6380c56e8b1f15ea2a241d28d1e9c07380cb8e54bba65a2bbc541918d15ad48963b1911b86c633ba702ca6f18ba37f66fe8b709c0729dc4718e0315de2a0c55e8ad7030a34ca65ace0515f530ce5a98089186605644b7869916e62be4b8e8b6d161e2a340c285a71969380e7018af8986702240ac896f0d32040431883631dee30ca659cb5116ae2c2c8e68b54986708445b98b5315f22c8c5af971d16da2c3c5388a7314ea12342d389b91472282c37984e520425f4488d496f918602240ac8699020225bc659922508860a7c72691a704e235b46198b232d6a5cb45398a7514ee28e450588e320f62a6c53e82d71b1e53b40c28181106e4f0ca2ec3ef1ea1393631680b106b633bc7269218a44b32cc4b781010112056434c945d0c624892a2eccb3004225bc04481590d32040490c922596e635b41388c332d6a5cb45398a3920f62b549558a9aa43302c41ad8fbba82a579a659c101196618b46684cb386b225bc080808902b21b3c3658fbb0c62183c00f92190eb232ca90cc041040a50b41a64fbb86b225bc77b8cb29adb41ec569496f820225bc3168cd10112056436784431ada48645b94d6d8c5a02c41ad861b28ba50542638207001d33461ac8e7092df02240ac869902023eec4b787691ada48945758b2d16ba0c0c6685225a44a30cc83d8add15a62b5454d8a0914f925be080808902b21b3c365835912de525e307952528bb0d2c1a68853062a0c5c21482bf058e5174007496f820202240ac86cb0d32110ca4b921915d62cb45818b5d17022a5c58c8303074a06142d38d1f0de6282c4b74e03a9822a347018ae0a92f02c4417861b057e0b1c79e93730f4d3eee38a87d723fa215477383150e9a3eec5e9546b94ea282c5a98b2316da2dc43428de2a8730c04aee40898112230a5ddcb7916022dfc8a78ab281172c8c4ed961916be5ad4bc24089977604040458225011218b46594e0596aa412c7ef86f28c23184423a94f71af902265dd808b0202022470288450d3250e45af8b732d6a5834539914394722be48a18b6aa8732dcc108960d14e2276448f896b16465ad44ed8b5f2f0a1354987cb5315f24c3c5464845908a1862702c08b17763814a1c8b729bb7376c5934f5b9eb6519e0e3834ea86314442389430a8732d7c57c96b526632dac5b692bda29e2aaa901c7a910f651aa702c08b17760d644348763196732cc591423986261054a1c408996462eec0458101011238445af823916e61a647088e0515f1450e5b68aab0f56363a702cb5f2d6a38144ed960d14de2dac1868a7112d6285c5b687ab0e5a3c6418090570c1108e65b996b51c0a08e457c4e0595922ae4565914f153132ce5a98b5f13b62dccb5a92bc84730fac30c808d1a765ad470240899776022c4ed810106c633bc3b18b732d6a32cc8a1881d011208e400684751eb6185404686992c1a29c44bb9553158d31c643e856929b108e64298b73103a1c7c0e591c70d321b2c367960d00824dcc538861b12ee0234638866d1d2e04440d180fb047257fc1ee8d3b158d31c634c960d14e225dc4ed85170cca31c41d082eb07ba34ea659cafd28ce2bda175cac515921eac5654089ad6a04041b18cef0ec6450c4ed88550632) (ReplayFast.packedGroup 6 0xe841ed802d0a7e50e2a0fd32528760c64130839907421bf408890e10e910cfe01f871504ca0cfc162941f2876331e18d8cc6a83f507c73f543bab863fd219fc2650e2a331418d833ea83f0c6437e9482867f099438a8f570f4e0cfc7fa4e4d8eae50744558249041a010435f8be309d6254e29c8e4c89d74c94a1d84eb283e126c252874512a6003aa0fc74b1fea27b4a0f44eb8e8e1d2424d89ed09d550eea1d874b0e8e419cac3543b893612945e7800f0dfa1d244a9d53f0fe91bf64f689532b0d0306a0e8757011618fc00d8363287600ec99e86fd17c60304af3543baa3a083c0f28e8f25fa0912a1cc38f0cd950c640f8040a83f0c641cc541194e25dfa9ffce87110d4eee1a792e907414e7608890e0a6e309242155305a5c610aa96bc2f505120a4c1cc5267853207ba90ccb3d16562f6454a50bf86022b1a6c0cb2d167e2b446c08a969c772f8c13082572949386670c88b5011504061898dfb1c0a1c5c08c810126a1386642b81b7011622e471d86991c3242fc04588ab16e22dccb318a6f18ba2be45af8b9f16d942fe70c8e3b0d3242fc5b9920d2c0a5b02906c8ab011542fe189808b1c761afc78696b11bf6380438e961a9c3338ec34c920d1c3242fc5918b732e5a29c44f28b350b925b4270cc08b1c7622ac9f7869924322dccb968b7115f229bc62e920d0d861afc5ce87a924ce21940458e3b24320c4c35f959d10aa1c5c70c853f26a2381270cc02f03d638643a752678626567442a92b70e2e4ba4020866d082a3d54080c53f2382040290cc3590dee3bda906c08b115638ec34c8643217e0ce4010920d16e62dc4b068b6d15f229bc62e8b9d2ef65a4c9468aaca41b190c1ad86fd01f202a47024bc99bfa2f243a34bb5976a2afa71dc08b117238ea68fc3011a3d39369bb8be32d2a5f843354e3b811622ac71d8b231c9a4834b028b732eee1cd45388b0f16be1234465520d98d659aa8ddc313074209840e1943527762872726d069011622ac71d8b732c0a39341ee90269c9b37ec8348e3b044a0c4cb27800f0396071c1d0834f1c9a28728b6ca6f20db3174b54506986263c347dc5027ad6a5aec4424e4d86b64ba271dcbe31c0a5674aa286690222199c5f192e30116030400787170a6a14bcad285c11bfa1d649068e970042067c321886501ed3816ace94af1bf5380e95f843a9bfb1d2c14c874699ef5ad467b4a6b860233c240fc81f022e2f8c923800e903f00ec01e953286730d8c77b4249822e57c2080c02d07b5022e080808b0d9a056445082490c5a5a6c30c84c9098e225444e943f04e2010420d8cc31cee2f8c3fd9429001e0c64ace943b2c0a0ce405c922516be2be45b68aab16e22dac6c795bf14690ce6316833919a2501c00e886520d90926080808b0d9a092496b450d9cee1fecbd04271807a2fa420e97552ac50926080808b0d9a0564a878dfb25c6527c366950f28524dcca0388672d35022e04581590d32022412488b704e238ec8dd427181120404286808b04e1143604488b7011609240ac8699011222b470142498202022c0ac86cf0d961a6404488ad049222dc1388a6b0a1a2dcc702971c84e329ac77c4249811222dc1388089115a092404581590d322d4c5918b710d0a37f452e8a671856282cb8e916c84e3022445b871510aa092404488ad0116056434c881f234e59e4b20974d20f609c4b8e868528222b5240fc089115a0bfc38a808b02b21a64080835f1dee1d64318801f08860b9c1218245057a0b140e787a10f522dc4b83887114c629744b58c2b2e3a2cb454b80770659092604488ad0202022c0ac86cf0d960d5412488b70a1b0104205881f204e003c786871b0a764ffcba28475805a00ac3fc424981120d54080808b02b21b3c365871510aa465c18a82491dce0104007840b0a7627fc309847484930924080871510aa0c540448355011605644348ff50c1e5924221840b08eb0d3415e82c50f4d0926080808906aa022c0ac8ef70c1e0922045c1011c9a1b3c365869908ea143471d808b011222dc83491bb96462d4cb028b710d0a2dcc861d78910dd41a63168ef92b3a5f7c73e831b023201042268f549c9b040423a862d0a1a022c04488450c2a186445b80af0992131c9b88041103a003c202826106320e6442a844f038e4b0a23ac0891c76143423a8699116e380e5b9946b2e59143608080891c76380c8348e4d0d3231ac00784430e3614ec132850d2e5141a63168615098e3ee6635966e9eb731ac0074e4d8d9e1b2c933957e9c7722b40444e039c0611d2708cacf0602369454a4e038202022436786cb0d3222b46358041080a0994abf800f0e3614ec5de850d8f4e1ea43fd8b7316e25d246e2447582024b5c045c0890806380c456831306aa04047f7801d143a207c6fd9325038e003c1048f0d08e211d415e8399074622dc0458b53164618b48f6850d0d32165c5b896510d0a41a2701c10101120d5463980b70806207ca1c8239145201046b6c00f0a6a199a19cc0b106b655047f741d385d2081412140dfaf062dc2044c10101be056434c808903a622a419c86112bda469c83d8d6d15362adc9468f1a8c231d7c88d4339a1865cc47dc8f1b14de29dc62e88e30f361a14a5d41d381be02240808e11067238ec30895ed1c061dbc72681d28c231d7c3084e3b9152022219cc10101be))) (q (q (ReplayFast.packedGroup 6 0x2b745448d5707be375a0cacae1113e227436694391142225434c86d10da622348a8920f0e2a456442a8f05034a4e743d496f30f3e14cc33286d30da20104007970b07ae01740ca539d951a50fca25899912ee355c59a520f95f2483c5748acf07be4e72907c27715c2297e907897484ef50e4a2887bd16a22a2c5998277158925d65988ac315ba2a246ab83ab14be25d2a1fc1851576169cbdb541fa83e50e28a8c89511422dc457c889f113a1b34a1c88951c662b848a896930f5a0f7c5478b37209650ee04b8c94a41f483c9bf543995222b2c5ab8b3915ca09de13b944aa83f2a345558b3515c22b1c13b93f6a7d738cc6e651bb92d646ea9cecae916022d6c5678a951a2a2cf29b8d3eb27f22b4a99cd13926721e8a978d2f115f14ce689c93490f4d325619a8c952a554c165a88a8b158a2b7c48d8b32a5e32a345a98b3515c2246c56352b38bf65bbc04284772ab549364b5953aa4334d24039520d8bee5d6c2f951e79dce17ca8ddc3bb064d45b6989839ca2a32b845b888a115f22b1c3a093f901fa019c8a1cccd0bf544deaac8b6a98d31b446344c0b98163fd40f5802f095542f658f924d164d427e66b965aa0f325dc69d5069857a331a833c03b001e0c6c7dc4dc99b92220a813cb0107d62b3a7dcd2f107413dae32183389eb72ccc56293cb15153cfe59f8ad127962a5a50ccb6315222abc50c8b1297372e6c5934f21942e1cc419189069de32cb4be18b3e8fab097c3ea87a09c9b2c4c3fe8b109c332204b064d81a0f22da267bc4e70e09335e0168ef097c3096c1cf4bd996063f3455a4bbd960e2c2c5898d6916212eee1808ac497371ff45924953a17a2d72262c669022231943a3887d01831294a6c408b8182227c04543bd8cde04641c995ac836f01040acc3590471030604588b9011622d404580c10d7a05644559465098a06dc26484c71f722074112800f063221540e581c7103e0f741de481f86324b0c1cc83a105265962381cd1f151906de04581b7018113d68fb8a62898b1af4314959d036e2f848f68844836f1af48f340c190ae06dc04588b90181109615a83988183022c45a80c0867f14bc2b440c1811603041ee84f5067e22ac1de433f8116386406084c5084a0cfc27a88ab158e2c8c5b88b73166a1724381881f12a62be45ce83bb14c625ac6dd95bd16bd254e3d495fd0e0e427c57c481f8d324c12212c4c501820f7404586e30c9e22ac2128b9b2f0e207a27ac4c501820f7404588ab16e22dcc4a9871507ba4dc416382bf2bfa1e9c3d487db23ea14ec08884f5074657149ff4b9b965a2cfc5818ad1152e0eec5ec44f5ac8e3d52212cb3d170e2c045678a9509ea4f2c1dc83b712ea30dcb888424867f18fc00d83632cda10ac01f833e898b03041ee808b082e105445584c5011638645cd863f19a2030420a84170eae007402086bf0b62144c38285892e8e19aa5cdce190116030420a841707ba507445584c580821afc83483bd96e65814813420da2da2212060c3bd0182022c4558ac716462dcc59a85c9041a276c262977712a71cd453786fb98ba5df2262cb010fea33da106c3bd098a022c4558b23158e2dcc40f83a3166a172410682650df61a6473f8f212cc6003c5388a6f177a279462e87a91b26393454a46fb898a2f8c1de881f07461bea40fcb35158e2c8c546977717b11316106803b007e0ef40608e19011648345918ac7067e2dccbbb8b350b921c0c34c84c5103d1c0e5b897772cc659cc5af87bd0dfb5e1c9ff44c597c6131437dce7f226d13165f1937717f6003c37e871d1e7e3d5a19fc63f0ec6006c1b193390e064cf2106c08b1c32083431f833f103a092402086bf0b622f8c262800f06321bec1cd97470e091beea91870489eb2c041f59218898b16c426295cd2d650cfe04588ab067e010435f853917c613d40078e7f248e4e7491744f581161afc9bb420d877a030470c808b11562c8c56384f5041a2dccbbb8b350b921bec40fc9db0e6a1fd65388301120d1bee19f80410d7e2f8c37d83191cfe099c38e86fd03991bee35f913689eb022c3b195ab2f590ef6060808b1c320ef445586fb16e65ad437d9605011618fc66884f516bd1bee18982651e1a0e8408c8f5a89eb2eec275caf916da39b455543bd8c7e334418983bd0492010435f8be301760d3c10481bb0386071c8a843bd8c7e3344189835b11560d1c1a4824904123a3c05491bb038e0e8c08890e109ea58145af8b732d6a2eec438914314c903060458e190c7e1d5c45580c1077a0074275803f26721bec5f1941e89d70ef404588ab1c321d5c3fa881f041a092402086bf17c613aa40fc2491c0a517c5f147f5903e022a1dec0c1011622ac70c87570c7e33444a9803b017e2e6c1de831b0232019466b8f54877b4c9401d803f077a003c10081e529050ef6371864f09361d1c6fe87a92b4a1fd434c8545077a2c0c5c383bb1b010ef6b318b7114e229bc4f28c5d10e221bc09c8e4d15de0ef48a54e4d973a2bc455c92b314fd2e6e1328b9b1ed6331c0074b9b86324bfc7ab49539c32022c4558757103e092402086bf17c64c944a98e4d03ca419c5cd874b1d1e1294a9f80309c9b390c4a94b9ba0ce43824a9d5c31735207e19f80410d7e254a19fc6c3103d030604588ab1c321d5c06082491c9a00fc19f941f00160c6c08c8f552382) (ReplayFast.packedGroup 6 0x19942978def04ae20fc0184f218d9a1b4426886c1003221542fd85f3044a192ca40808317ba11e4332852f092e00c2782cb5b15d246345804e9396ce48745594e0595fe1d045664df98822231a6dbcca318ba5ae49ac8b669acb29845698adf27be2a6a6a5ca6115b932563d591be962b31744be8ab1173a55545694ab195d2279c58042e3878e0b8c22b4aaf98ca21f4bf38c7094d706446fc49ff96ee2d943d98b8293f32d9cb05832893e30eec8a3496fa9ba0e620edc9d303b62bfc57b8afb153a07749e641db93e227e4384896f03b527e65bb8b551622558455649f196ca2c345a89561155125be2ee89ff12de2ac4556956926120ee42aa869513f20edc46b496f85ae25bc51b8d5f243a2c524e9cb7d16c62dd490f8aae83b7288c535870913a627fc4f882d50e1225bc0ed8a37279a357c58a4a6b96ee2d546d48b1094472d945868da916a1274e4e989ff96b2487455349d393a627c65588da9153d274e4b78a07146e1bb43778d8f0ae6169469f496f942e0774396410182022b0a474c1830875118662e827684e30614545410186020eec47440198032040436689d28203006444e889f020218e48ac846113e22194a7f8271174a134e269896e93e30064080915908c2460c27a863910d217cc24c8073001e465c3c8972288c30064080863908c20d6c1388499192a10646fd83130e3e072c0e393ba8df74ba41a74461913a22543f781010c7227c2138d6e5020322545b882710032040438a9197230611844468f05001d1186230801884e3006408084f504e2219c907427182021bec00c9183112a227451186d1111a09c426889ff2272296c336800f25d20c5c95b49ff93fe003c18b92b700b217ea511c1012b6a448437dc01924ea13d620c93288203006437d90c7020229ac27a920d10c6219c1388a23232e320c7fa4a2380321bec53584f5020248344338271218e214c99292b725d201648a144f58df629ac89088a1113e227400c86fb14d6040457c84a12e02199c50883dd0a2e215438384f516ae2b945489779132e463227acaf917722e745328a6918ba288c47184f50f021feca5695de992b5d6c2fb4c69961e169c0d441018032225445084191c0a04645f18cb90da20402535c01914bf18f41ad91e710d11bee44e8019112a1fbc37d863d06b627c69e28868923f214c23c46fb9142227c44a889d15f258145ce8c5d16da2d4c59a8b0f151a061413b44f596aa2cdc588904b04ed09c636886d311220104102834d068e0c5c785419596be13d45ce4019912a2dc40ca889d112a228400c86cd0c4653f413886fb123e2114a3a84c71a960104007841b04c20c641cc8cd725b1247e00c86cd28ed1bee6618c6b0df508ae1dd8a6a803300648ac8195003227c40ca80192b3a227444f88a115f20eec5b68b5316d62c3c563977d0f5a169c1808a6314ca29444b58a3900ce0c9c0e781a90eb2034400f9099042b219c2fb41a996da387455540d18c7a0ce200cc8a115f208ac0ca889d112a227c45097bf0c72581400c95970429006611287ef2c0a276c31c84d50be611ec24c807310d20d941088a8d16a62cd45638b5f2efa003c0c2809707760c0453181a914a2247c79080d11ab60062115c8a104562be219ec6d1103214e4896866f0e36584a115c895032a08ac44e97bf06791bee37d80410e361b4440c912c93d73cdc0d1433d8c7a58141dd8b6b158e0cf45af48e99f8e2ec219ec3011aca36dc528422b832a227c19e8a8d16a62cd4563822b26511bee661931b001e010408c8c68867b227444a889f114258145468b6d16a62cd458781850df609de2d38a05146a49e437986f51abe1a9c474422b830a025c18083dd192908565af8aab04565df20cac8a115f22b8413b819505e218f44348363113e228444e889516e20eec5a9833d22b238cc5b685f308f62aac5878ac705ae4fdc2d383df2a0227ac4cc8215242d25d656393f715550cf692d8af884ef065413b8623108909de44a8b7111422be419e9159113a227c13b8975113e227413b95d914be38cc8a84a599d2619a219ec8a115f2227c5a9801f032a0bc444e88a1067a4e7452c889327d6558c38a885522e219a29f5c19511420bc400f939d14b2224c00f949f05e2507c9f54a599c7e2964a0fc8672c6219a29cec89f113a507a8b8c715021604548fa917106390cf644f889d003e065417888a104ee507c9ce942d007656d45708e3307562984531896b14a2305c03381cf0bf2219ca8e9099038e0cf2a1cc00b001a0c74786542d832a224ca4f88930082206cb808760a7d70104a1494a2a73b09dc1788e3f1c663c1c1ee842319620ae411f81cf27d64dfc8a8cad9156e29f404b8185192929667838423196250b20cac89d112a228436886d3111a065431e8b7122a22bf4569939d2b2e2a7452c915915ed4e762f985f72e4611bc03f80832eb644e49ce800e85c3096417082c8a2a318f48a8959722b2496e5b68ae1158e0f7c92d51518c7a454493a871510aa17dc03f8083063a4e768fa96f2a4eb18f4907ca3f2e45146628c800ea2a338cc31e83bb16da2dac3d68dd7a02229420cac8a115f2228444f8895113a1a64366920f22b206545748b7f16b62b3c54a8b3d162e06146ab85a724ea1bca0cac8a1113e225444e86cd111a4544907871510aa0bfc0ca8b311586)) (q (ReplayFast.packedGroup 6 0x1b3436886d30d82076c06185dd15f22b84258847b231537deb91864b0bba5bbc2fd847b018612c657c8b0f166a2d4c5b68ae10082169c1d2885d06060a7c6d48c8f228e294c52581371376338c26e9127097640e20edccc317b9017e0ed805f0cce3cf4a15805f114e00645b7805f1146017c44c8df70dc617743278fc715c22dc45ba8afb10ba4e349188a4d09621f0c651930c9f8f42445b84df796d600640ed805f0cd2199c08b92171bee226408886e30bba193c7e382732419485e189950f08321634b6d9429068e583c1a7836d01b218dc2fa520d958e216c5268c5d19462be45ce8d2107760c043dc93a90651424657c8b6d0f5a33727e3c3db006214ac41f96229bef017c6c5c89916e1017e00c805f16dd23e6b2288f91de5287e2cb8d8a93ef2ffc00745c596d6349c5af40e990ba293462e977d16e1017e0ed86670cd23cf407485c513ee471c30e862500be05a4020901b29d637dca878761218e44e24fbc5c5114a00644fb8a1f03b6199c714858308de5b6c2e28897052219a407e970107ba3c1c508885526922124165885d149a295c62e897d11c62ac43cd8b1592fa2c54af2886d08722b4a757caf913ce2b8271dcb01159e2ba41ef8c8a943f27dc0ed973f143d322e558909110b9287e00c85c5112e0a444fb921703b6199c28b88930ff6287a4fbc0190b8a0a440ed86690cce044464588a513ed322e89c95452f361fc45ffc71903ce1d224fbc1db0cce19a40888be300321714148920d1a72171607481db0cce3cf433485c5238e1874312805f02d2010480d8df72b9a1634508950f17ea44e43b045c581d2076c33486670b8a226c7e3840917c6044408b95cd001e0c64020852b2ee5171600c88c70032076c33480fd0cce171417889f7242e5b6c6454bfb98ca00c443e82970e9127de89c89f68b8b076c00c80e90cd2199c5f18111022e5734a4085c517f60e2442a887d269231942fd85f315f21d947b2885901de03b45298a391d5d2fee1cc8bff29b117161c78bfd10f903a60ed8667007e38a401d876103b6199c01f8e290032171420888a50cd22f8c0888e3b243e4c942fd85f317923d943b680ef01d20b9c17184572b4a2fec00792ff2bfd487e0ed85c5114a199c01f8e29113621645b88a4d18ba19a45f18411007617ec2f98f6501de03a417195a5001e20fc1d196088b8b17140ed8667007e38a401d8761102e2abe20d88928b8b0064463803f0b8a076c3338e29007619a400c85fb0be61d8409f805b010a03bc076921f155e3194992800f0e9a1d1c0f2876ca43f1d9442c8a5314722be4757cb0f16d62d4c5b68b5f0f564f342d3955f0352073c757515190b2294c52a8a0b1472293450a89db161e2dac5a98b6d16be169c3d58da92312325441c86f321a61ffc4f7c17d2621076e00c8b6f03b622940ed8019052227bc44b86cd0d82454490b956b094212a436986d100821b0436885bf18da205c42482e50062043c99294e5001d485e2fd85f32dde192c041807f241b4c945e449ef80322dbc0ed88a5241a40dc9a89151094227ba907c83f001d48360ed801905221b0436691512b3a17ec2f9864b010601fc3f894af0e8d45c608881471eaa2f728a8c1db1a73225c69c514390ba59a4526483f863201041308bf7073112c65268c5d0961076e00c883f03b62dbc7e3cae116da3f0e5b5973516e13c861d88b7094472db45dc8ee283b700645b780190d9a1b040ed883f113655cc3258a230942223444886d30da23c84007804117ea431c0e281c915f20b241658ae1158e21741ef8a5711c64192790c0190d9a1b040ed883f113655cc3258a232ad603f406186990bba010c031810f10aa3194383887d07462b845b58af9060621745268a55194625f44e38a0b06520e041288b53166a439c6ad8fc2944717ec041807f264a5cba41fc1db0da61b44511883f1dce40dc25084a92ad64d440888031001e0c640f3804104c22fdc38c957b0e9243841cc483f83b6288c5ee959d0d9a006436086d109a2106c46385fb0be6192c03f800f264a20fa511c1db0d823cbc36680192b3a288c81b84a12c35288e2fd85f30c96020c03f8aaf001d076e0ed86d30032288c23d956b1e42276c7e34f219b624becbb88f229447076c00c8a232c0a2dbc5edc85915c2293462e92969447076c00c889b13ef2dbc2c0cae123162be20edc01917b63c844298bdd03b611ec238871f04c20e641d1958300322f6c790885317ba076c238871f04c20e641d181c726961514017956b08f61b3436086d30da21a642ee864f10d6226c4468b6f2586216416582fd149a292c52b960f142a338c4718ac72a0a2be41808c4f087e451c0339127025e17dc32580c300f6243c48688d713ee077c34a8a2316c5076e7908bdd053e214c00c8bdb0d823cbc36686990c9e17ec2f980670c96036c077808301da0d240ed87ef16de2b1c42c8a4d19462dc4180832b13e255a40e78af907461604b8a839a83b717cc32580db10a60d2444d8b6f10d6214c3b28859158e2934651830106520cac1d181cf10fa0e643d481cb2132076a790cbdb0032276c790847b22863f1eb028fc716dd450e790956b022240dc9a8847b00322154a4094d70f522dbc896c9db1f8f216479bca4d142a5682790cbdd00323c8436088c70d9a1b44268883f10aa0894a40483f88f2) (q (ReplayFast.packedGroup 6 0xfce1f992311a962b647a892eb02a22f7a1f9cb5b15d22cf47a883f317bd3c8654a923114f935163cb85fb00ce00641ec8c0716fa2b9c5b28b830f7a4fe2528c41f2a79246e57393f91705211e71994cd26ca564a3cbc1db00c50f6636986d10d9a018c02f80190be617ec31d81db2dde14ec44d83d90e2a5cbc0a390a887b3211ca1e806711360f640cf85818b020b865ac8ae715fe2b3459d891b1525067e44d91832c3a21543cb879110fa051c1ea889100820814170406380be018c36086330cd246dc44c86670fde29447148073007a16c42c487050a26229c09e819f01ca17da528c0632e7a017a287cb8326be2942187d30515ed018e187805f00323c8423d84a70a1e2ddc5be8b650e121eac03191d31a89143e187806300be3c84253847b0a1d018e02f8f21094e0c3c03186691136199c7149661007a00aca674f2383d208f2790c0631ddf2de402f4e81aac605ac4494c1986ba3bba5bcd77522410dae20d8d4c861f018c02f830f094e0daa187c019061e2dba1b5c66917c60444981430f80c619a40888be300be4c0c23d830f2c0a44b2187c05f17c619a4088930313b611ec19e94d910fa216c3d48f3680c73064031805f094e17ec033830f06d63a045bc8ae306060ec4ab44e819d022b94724905e9d032dc457087ad27f139265bf83b115c938b61b88bde98ff3c84570436b80c6017c25385fb220a18ec7b2866d17ba1b3418788470032019c20d8e2d06d60c6c02c8f55074631fc7249665159139267249665159539266238c5d19463ad49d58ace86d7129c4fb82b504c2095c2fd91050c763d94981833d2626003c0a193e108ae3a043ad836a9c5b0064463430f80c6017c253889b0b021b4c368804100be018c44884a713ee0af436685fb220a18ec44d806716a638b418d8059069e0c3a716c0630d9a017c882863b094e17ec7b28b531136019c9898cb9061d389e713885a861f218452a8923061e2a32713ca4d19461d6c11e81cf065527de66389f698db13b411f406380c6306600c8b6e981f433c607920480c722340314c0790b204565268c5d02292ffe2ba920493ef17cc2fd863b1eca45b2031c6d30da2018c020484788e63cb218ec5550a9e1bb208ac49516e1018e08a805f063a5324423847b09465d6cab585f700c6043c28085030062143c36692e90032226c4fb841f069257ec1b649f790b60da45268a4b2c3e28545d69505095e27dc716872a93ef1ea4175887d07460a4c14b828d1122410c164824503e6562453c44af958a12bc7ad4847801600242fd805d133d17d6727887c863b0454369831d08f655ac79192fb192621f4287c9db2bb50c76368805f067a170c08a86cd003217cc2fd93030c765bbc0a38c9325663c2c29f847310fa00341ec8855063a43a446343d98ece143a19ec02d09464c0a08ac6d30da201041ec833d044a017c36886d329ba20fc007849913b60454b02841b2606044442c866d1bde293428b824711fa1e1c5b5433d867a017a26ec07f0c7617d219ec4a3005a0cf21ecc019118e045608a805f10fa53641e784a3067b089498141158fde324c08a430f966a2b1c9ad8af8822b1b4c368805f022a0c3c29f94d926a2483a187c4a30ac23064336411580161264981405f80322dbc19e88a307b2017c187833d26ee19a426e82f1108e461c08a87db13ed211e02f8ba52dd20cf418784dd05e2226402f8ba517fe5dac02043d9861e0cf402f8ba50cce14cc2e0866907b2058438286372b6a448224acb6d15c25c145af43d9861e1374423433d861e017c00c8495101e0a44506833d0e2a1f3c1ec8f291dca392499f4a0da6ee199c334853302163b64b01433d892a0cf41878847ab6a1d8219ec05f061e203c19e8bf711251376bdf805e867b206429c8c070679125624a830f00be211c17884dd141a389c3fd881918da0102735d3770cd213340b48c2698db2c3c5a98b6d15c22dc47908bff0b4e39ac05b87a90f7a31445af937319921d1a506c05f061e211c26e8c6d1c4e1fec26882f1161e2d4c5b68ae116e23c845ff85a71cd61ef45068b5e9c4f211c00c84dd061e0bc402f95d717fd37de6ad89c698db2e9402f4bff96da2b845b88f21158e313c77181cf0f521ef485a8b5e89bb0c3c178805f0cd2199c26e8533021638d40188ba70e3a21f45ff83a322725d9c42a4847892a017c42388192f99211e02f830f12861d0400c8e268e831f7cbc744958e820c3c02f881b09291d0600c805f061e00ec66182f1118e13763b095b50952588470944958822224a187c01916de0c3c452830f0d9a1b0436986d10d32017c2ee8b0f166a2d4c5b680411b52169c14f8cc31036216444d8ae1149a294c5258a5519222dc462e897d1376338c5058e0b0d1245a487786f311e626a45b88f21060629843d487bd16be125438a84dd0f4212ec1238bc502a20df2187c019061e2dba258caf916e22b843a08ac6861f017c36084b1112e1b34369869903b631b43278af9161e2cd45a98b7115c23c84423885d0f5229345258a551922382c1198ca312fa338c505800f1a6243bc7fb8043050a23bc493830f119131b66368236896300642588b6e947f45a481294728963006425886c1118d12c602f81db0d821b4c36886cd0d3200646fb85330962192c2f985f7147e1c548548ee7028e2fea258c05f0d32) (ReplayFast.packedGroup 6 0xcf2040cbdd1122017444b80f507ae1b4c366805f00c64904407801904de0b840408ed9006208cc12c970b053a1c540f685fb0236019c2c0426386d20f5c42c8a4d14aa31746518923108e019c0a486650f4e5ca415e87a904c635945b8433d821e45da040c06305c203d436680190bf6019cb7780810a76003c8c1858085c35dd402f426f90860b941198237006207168a9800e81eb0174498806380ba229417080632db20b8407a805d112e017c253801900c60a4433386691c5203f401e85b3038a5c041ee826f067a21645268a570822238c1ba87f710920b2c58a4375894e533a19ec37516b109be6458b82838b017c17080f52eb64f9207ac2e100c6017407a96db102e2054a3140f580c6543c02f82e1094e11ec00c805d112e0a4433386691c52162408b81110b6651d4abb80f51eca07141ee826f16b22e0c59d8aff15260cf4566426f93b6216c5268a4b14aa28545d689231eb65a7c7a48f1f26d6526c1919432838b5e6caa2825b0632017402f839905360a4c13740f58c7603d4289806700362dc40e289ff159a0c0428741c590b6293450a8ca310a20712208ca4d14ae3174471958d2d723c121bacaff26be23e4549436784d6415219ec185060250ea07ac1a30c7603d2170ceef00c7018c02f82e12ad6129c6d842e180c60b8436886d30082017402f8753102e002c004833d0bf60204b7787f10a7e1d3c01785b92a1a07aa170c05d114a1b4403186d300820cf41704311883e0c42170c0190d9a017c03184dd00ba225c2fd80672dde145cbe982e0867b002c02e889702324d4418d841b073614fc4528cd685c30c3c170885b149a292c52a8c5d11fa2eb4491949b2b2653343d987091a924dfc3c38ab915e229fc1ba8e2c84030af41cc40638da61b44020805d114a018cab580fd00be1264007805d094e006444b86cd04023c2c19e83f306ce2b9c5c189ff1c090fce20f8207062a0d3a1b3d1431c750cf6ab58f6500ba205c02f86d30da2225c41f811121c20f6c172826f9e9a17da100c0632ad6017c24c800f206e18ecb91805f0c76017440b86d30da21b3444b8019083620fc088826121c20f6c8fd881f00e60b94103820110920d9c27f933c80c72f74368805d00be018c3a99325220a326c3a5914d1bfa18ec3d487f10bf63d94989866d0a7e00340f588a50da217ec7b2866d0a7e0034033801900ba225c366833d04de1044719850f07e64a72208c817083e046a1f9c85b1dc629541d8892329990cf602e82e91eca019c00c889700be106c65c9171073a0da417f82bd1c4e143a07ad30106ce03d2188ca510621098e11e8e95059107165dd89f880c7017436886cd112e017c00c85f326060cf42fd863b0056019c989813f0cda14fc006847700c609bc45281c515ce2e0c4ff93f8838b205c94e8581083e215417f811b10b6293462e8db71aca067e436914682370ba496240638cda145c2fd806700be17cc31d805d0032225c20d8f5513ee32e417f8247114a276c03189ff0a1d018e42d8a4d14aa328c47e892313f2564ca4d87b30f0d017602e86c100be19a4319806300b617da08ac7a90961018e031805d0d8219a402f91b711322e949bb811b0082017444c8063174a5f1c02f8019236e045208dc03b10361044007871d07e5017602f805d094e018c08d80192f7e045208dc1c50236002402f8063003219a444d8e351dfe532402d93530bee206c310976b033d071603186d10da60104661805f00ba129c00c811500c61b4408d86d30082330c366805f0032226ca64819f00322dbc36886d30082018c02e805f094e226c6618859149a328c0e2953a83b72d8c5a88a8b1dd62f5c57b41c580be018c08d86d10da6010440d86cd2992216452b88e3232e107c18b889b2c1e0814336879d0f220b2443e82cb07462d4c5468bd715f1067e0ed8b5915ce2cec5498acd15fe0f7c68a411b80c6067c776801900be0174031811b038a5f1c5b784a7180d071608d819f00c60064020881b0f2d046e00c805f00ba129c0cf84a30932018c334889b0236045c085800f05e200c45d3871d230621f471983a305260a5c42a81c504c63d941b485f7047a18845708b6f10b229345258ca3175a388c2578b3503ba2a6453c8d571539098e9f2806713c1046e0cf889b0cd2017402f84a30932018c00c811b0222190452c86210a022dbc0edc85914962eb459a8a8d158e2be46ab8ae0823700c43a0811a833f017c02e801900c6129c0cf81db0229067e00c86cd00be018c02e84990da61b4444d81db1236067c28096e91a0e17dc24c8263174e5c32683c06725e1098e24c84a70be2140c1314501a306003a131c36916de010442c8a4d194638cc0d2800f04c61c743d3866502920e8c19381cf1a0e54ea0cfc0190d9a017448d806303b6226c02f84a709321b4c36885010ece17dcb918067033e4bc248dc05f00c6126436986d10c822e9c446970c822b04547d247979bf2224a208c03b1986046a02ec05d1ddd0fce016802b148e1fe429d970c80bb01745ee43d98eb653c202ec06310361e5c2fd96ef0a76019c02f85f30c7600641ec86d30da21b346a2871510aa0bfc02e9303001e53a4b7990c7038a1ea448d8125053e21645268a531496295462e8ca314722eb4491884708220b2416595690656392414188391e420fcc5679231156d))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aac7f58f511fc104560ea8cc300320a7c3278859149a285461b84110229125e42c8a4d142a30dc208cb6b16be25cc208448380b2224a208cb6b16a62d7c35386a314da466c5e241158bfe04521bdc75b09890dd691e833e867b1a8c35385c910ba29345258a57186e25f45d688e3247a23d45cb88fb125a041c19e83091ec209d41ba88ee84eb0e9c21c827506f50dd642e8a4d194630dc0138683090606ac698433fa6222f0c1d38438867b217452b88e314a628e45268c3715ca2b7c7b990c117863a9c3e08d7486230e9c5e1426f85ae4f4202cc6d30da2010402c8cc30d9a0064137889b11c20c4459e8859149a31744db431183aa016466186cd00322384137889b0d322d4c217829f16e22164172c685149a292c52a8c91186e338c5058e0b1aee240482e86ed0dde15bc172426f95f200643668059198623841378b712e9234ba137c89703aa0cf457c80590622006434c8cc30d9a23841378b35083e2d4c42c8a4b19c64174046833114ae238c5298a39053e2db41d283032116416c8a38a8d224e20bc7128aab0b3e15f47f0433d80b2330c570431195f20c445b686cd166a00643668059198623845708b5310b229545058699262a292c671905d149a295c4718bad19460a7c56383df06123d8404e809f06670e94954915b0366350484b431180321a64366805919862384137c8591496338c4808b3480b300640458b6f00b222940ea826f061f2db45b58859149a31745a9935516e109be44d80598032022c366801904de238402c934285cb053c06290da80b3225c02c429196d62d4c5b894b116bd09be5b7801900b2225c366826f0622311a137c85b0da20164172826f0032225c5918291149a0c3c5a9426f84de4c92188caf12dda236c59e430f9a062dc2172cb6f1a720162170cb29164a2c8492c8b2a84df002c08c831b112e427c7aa426396522c945778b2116561ecc66e40598032022c02c42599ea23872119d315161e408425d820b0f622f12105c5a70976357c4f786f280b32dbc02c8b6c83730c4c0dc885480b31b3459a805900322c8c5a9869910b229345258c3712fa338c480919b16d61a64671905d0c9e172457c8ae1074a323c1818fc12116451c233871100e223344688913125602848ab83df1d5d016602c8b6a83734c94834834e80b31b3459a80190d9a193c34c8059037207545a98af910b2293461b919b1496338c34c905d011a240425a85c914aa282c52b88e314a628e4651841b09aa1b341058225046609642cf87ff1ca612f43768837050210dc34197a68417567415e8cc7264a003c42a849b062611e4b68820b287a006c92a425990b229345258ce320ba02342e48a5711c629545058bad14a628e46518c37044a08cc2cf87ff1ca63f8441b8185086a2aac5468333105e2b1a119c08d1202172414f959d044a08cc25f84590a36003c2f5811906362e52119c9af1366236464c815b255240b2112c2ff06020d3c56341d580322c8a0dcc11516da2dac42c8a4b13b62c8c0dc8b332a062b7a0dcc859149a328c50a8a4b279a351c0dc8ad915e2141c1818ffe8373172408dcfc115c1045614f8b6d01372dac5918b5f166a01769e681d710b2293450a87ab12e629b46a3836f1496338c47e8c37120241742838b5323361824477809b12aa26fc84d82530ffe017207ac7ff1fc102065aa8b511bca2a9a02cc0190d9a1a64323805911c22b8442c8a53149629544dd8ce316da282c57c8b53074a0c0c5918b0f228e25346d485a700ce179437984e502ee004459a8a8d272a4172032cb131a522d8a031d10d164d01763c28bff1e31016620d80190d9a1b4434c805900c6002c08c831b198e4d4429f8ccd1eaa15841d182250e9e01744f6406380b2018c34c932516de454457c4063918e018c3368ccd10aa106c24b86cd00320a7c34c82ff06320c4c007852f29b200c4a6d87f3024a1d2c5b78af9039e2b1c42e8a4d149629546518bad19c6282c5a9832706560edc0338b3502922c8c94281770b9240ec7298bc480c71b3436884d1118e0064332811110aa0c641c6800f10fa11e463284b280b3231c02c831917ea1d9202ccf2f00321b3434c805900e6536c2b4833f0cca003c18d8f5507461db402ecb6f10b2292c6718b2300ba023482e8b3480bb0194528806700ba2b1a02fccb3163d0176180914680b3106c43d805902323b1a02cc87b001e016422c87a908360064366829f0d320444336839b19720e7428b82ff048e2dbc57c8859158e29345258a55186e328c47e8bad19c6282c5b58785166a4a1459185c920ba435c5cb8b5300ba027481688cd076e1c440ea81b3037101766bb80672402052202ccc650ec9006602e88a300b2006402e8063101e2e94506804080b3017c040805d112e0064334806326ee203cbb588a5198600ecaf580fd248217dc02c810f001e0454119408180c6330c01d876100330064452805c80b33b6401882e51e9900665ee801916de1b4c02f805d00c6020424c826f034a225c07a83d70236224425386cd00320a444078059067a003c38e918304c5016600c86cd00be017403186d301021264137889701ea0f5c253847b2482203c76c803104663d3412c970b001e17dc14e870710a6019c02c81cf06224dac187426fa9921904a96800e8237490442182e5046600c40078641034a) (ReplayFast.packedGroup 6 0xed219ec71516a614045b8427580320c3c01b934303f72294b3b403780b201747768b3500ba0164187803700321c541788e130fae07568fe97a30e8d00de01b80992a72017401b8859149a0754651830f00b202645a9804126ee07ec38e8e3483f7225c5b6889b2aae2b8457c953b1452422c1ab8a8c806f017402c830f05e200dc7098e33039e21745268ca3037342a41d18326806f226c02e8897067a0c3c0ea87fb0ee2193c5638af910b2293461b8b5315c20c242e48a4b19c60dd452b88e3175a294c51c8ca307be391c91e8b6d16be3dcc0dc803703f6108c13a41b983722db2211c11b0a521f047ee433d89060c3c44d809928f6108a13acb5315f22b845b68ac72e9e2d7c61b923d12fa17247b9833d04ea1c2c2438d8908d65f6425e931084eb0c2419a809d11a6141c496810704e915ee20c92c128610c3e187805c8a1f097c3d1449797ee50c2187c05901324b8ca48405d96de125c452805d061d141e47988ef11a2143c04e900c892f2dbc02e81d515f22dc4b168b5280bb226c5b7805d01e90cce44b882080bb2cd424b805d00b2209c04c8b5315f2141c2b580191646172457082f110b229345298a4b14ae28e4471897d19462dac181857b2e2e0f84199450790425c9c020449780ba209c04c80592a1e2e8c410428b851609aa02ecb6f00ba03d644b8b6c80bb2dac00c805d166a2c8c5a98859149a295c4718a4b12fa17245708af9158e03d4ba780370af5017602e8b3484b30b543d888328137026402c940c80bb2be402c885d14a6292c02e81d516a6338c5268c370e4228e404c940d0ad6026c12c885d149a30dc52b88e314a628e42b58a4b19c62eb46518ac7247a17241ba8301263208cc08d92a90f5e2f0c9888029172e20dc21e97d9135607ec37489e90a363ada12cc5c9158e5e7c2e4837507ce2e5c08d87af1f69046e4198831247e4c4204dc059013221745268c3714a628e45258bad03aa2d4ca06856b14ae238c52a8a0b19461fec4008ac706024a148cd8b9711fe251c04d811b11260f7498c92a903fa40b47a881b30dea10dc41c411b9fd6096204dc7731ae5017600c8b2315f200643278b5300ba046c5af885d14a628e43d5883305a2125c04d411b8566046a02ecb5f0a0e00cc353805c8afb20047d6457b86060e9482d89e720ca3f048a3804705a21c3c3888b9885a71ec416988328a1f23ec464809d0af50cf618483df0b923b1486b833c8a0f217452b88e3279a4a9c5268a1512e6292c6718a53147230dc2e4923d0a0e2f0c40090d7172d141e3d58c9525aa20ca259c41115f5107e0c28a80822b123462540998032022c5b78099022a00642598059083e206c08a8796883f026408a841f114a137227bc3ab2109137600c9342883f2db400c8099022a3f0c161cad715ba2ba45718d1b15c9045644b8b6d09ee016401f8099112e107c44d881b2ed6045473b83dd05860ae49bb805905e221645258bad16a62be45638309066a02346138619099a13743178aab191a2a3227bc09915c1137631784f706d2090a20fcb6d10b22dac01f803b00b2026408a84dd083e5daca1494850cce38a428b87fb11360bc452688fd19462b8457c933516be4c947fd874a89bb216404c805911361374526897d0cd203f475744dd91365d42262cadd15860f7c57a441195da473457b4115822a2cd204cc41b01320064661811516462cd473b8817082112c61d191468133075402c88971136106c6618115007600fc59a8b5315f239dc42e87fb28520b0415d8a4d14a6292c52a8a15194628e45d6892301320c4c1a7808d01625d8204ccbe316d62db414f803b158e0c0482b80992b3a003c2588b0f0b4e20c43d495a525560f3414e81e9155512c626394a881330c045b68b5f279a351c5368c95208e1824477859f01323d4208acb6f0032045425884b30032016408a84b11646131417884dc8a03340c62344dd96a62dc420887151a063eba208d10f082113162588019022a12cc00c81152ced12ce45293428963016420d84b1102e224a148cc49052112c608a8cc3061f0c3c0ea441196a62db45b8935516d50dee60681e900610dd63539250822b225c08a889b15f1046e42c8a4d186e28545b58b5f0822017208ac059022a0bc408d837b06ea2db21bdc03b007e206c38a87d71dca5c2c219933e86eb00642ff81d5022a238408d8b5300b20bc45708b6b0b920a7c42c8a4d14a6292c52b8ca31472238c19940f594962eb45298a39149a0f7c1848e47066a271c04e809f0e1e1c444668945172e07f42cf80f486670c0c1d2905b1f8234c48a387070e1e1c440e78071119a1d245cb87a90b3e1ffc418411b96da193c14f80190bfe075408a805911c2046c40d976b06650cf61ba8b96866721645268a5711c6292c6718bad194606e671985c916a62b8456383df1c8e4a141d290591c5e0cf41998604823700642ff81d5022a23844ed85c910b2046c525411596de045420d8059155e0b0466393250ff607546618859149a294c61b8a3903720a7c5b58b5316da1a9c351919b04662c3c1bd8aab1b1e3f843d88f508467461450d41b983aa172442c8a4b19c6045420d8059155e0b046639325007e00eca1487fb1986181c302808d037221645258bad16a62db45638225250a216452a8a0b262a2dac5268a531472328c14f823306f6)) (q (ReplayFast.packedGroup 6 0x1a641a18b732d6a58345388a7312ee28e45068a3f14b227e64fc8af72aa62b1252ccaf52aa62b0a51fd4bd1a762b2a4fcc9f91ac128365769553157527e63d582eb13ef5e5c69d434380562e9c9e2802b174e3d1c36f858b27ba0d0a4f0c02f23c240224dbc31917c10d0ea1c95c6816b40243b189310eb2246c05a834329fa4784016897f810a38c21a1c6230eb21d8c89c82171262246c05b8865115622b444a88a90dbe00fc2fb80b5003e0214016802b095a4d2c17c800d03de08ec1a1885492e33f3c8c64217842e17da498c623126125262f9891b12633834609491b8c46238447cc03d02e23324a7e48e1a93a17da46dc7bf276922363f08dea90a32c0c1d2918d17b25d4c54b4847839e0cba41fc1dd0f7a43da0a9c67702a520864489534903f13e40104817a42a1c3c3e547f7a0fe0c143e587978e22271a3c8c3bb22651e1646c89b30b9241743028e25000612fa3b7c2ed2f611d860188c651ccd1b6e5958b3d169a19c467f46d78db6006437046d3832e3ba2368c0191b55199659186cd0cca17a2366c5cb0b922cba360ca6313b2559a332ceb30ce22d32173c03f00760b9c1218cb108ad191e7598b708c830c1ca0445e3942a4d9c0eb8a6d18ba1c246938d4921a60c7c1e189c711e640548a5458986022c0c54b8b2d0dc6061493b867123de2e1cb468c3d13be30dc45486a112e2238c5028b8120ae305469e85e2897b07f44a28949119a00e42e986a3097a18122c0cf3d0f3d15ee2ee808a8a1b0eec16b9299087113d61dd83eb1a4224749458a6889bb25dc48e449794c22b6a225c5d124f510ce446888f02e9104e30a861b0daa1b5c030800f0082206c77a43bd903213321d5cadb0d3e2b721a0d795086501be00c806f1dce4024045433d93b61caa187d6b52da50a860a8814f066903a65b79617013300645b94037965a112c5b440198032022c5b780e9174a00dc4518b6d01d20a841878037114e026457c430f806e1b041999181061d026601b80e9054213d44538ae1013200dc36083330dc600645918041166a172442e830302960eac5268a5718ba271c471937f22d2098c9d187bd178623cc499893f2d3249f40d781e10312084473c433390365daa150c037114603a45b68037114e2264947864f05410c3e01b86c1193a309c313937709990a863b88b71158e2be4150830915c10a8642d8a5711c6292c5d68a4d12fa2b841d583df147e391c6aa93af06fa0dfc0d8804d054103a60748b6e8587347c53e42918f721eec47942638f864972128c3e703cf0fa45e241d585ae07e4839843c81d300dc44c88a7114603a204ccd8b006d017e128837c806f0064045803680bb2cac56b8abd164e2a841d593f7204a21d202ccb2700c60ab201bcb6f006e016402e949f1cee075402f8291184e44fc1a0405f8132016401b805d293e39dc0ea840f00be3bb41ee80190cd203f442c8a4d18ba25f43b78ab083ab01745d2801900be016401b805d0132527c0f388a5058639dc1ee938716e1026600c805f00ba026402c81d50af6543c40a968a83ab017401b805903aa1024a4f8e7683ab00dc131805f00ba075473b8815118d075602c83bd2b3a14d40ea426380ba2e9402f805d007a00dc02c80190666098c2048e7717c62c8c3fd881529520c3a131c05f0032098a148c0591805098e148826283ab0164b37405f80b200dc02e805f03aa431c04c83330cce321cb0a433380b2300c02e41d59136017401b805903aa079ea4f8f071ced075602f805d006e016401e81e703aa2f8ca5441d5806e016402e805f03ce309cace81d5015635b20fdcaf9161e4aac55541e78b2216241de8e7680bf01745d2805d006e016402f889b03ce527c73b83dd0cce162461380b12bc5079e02c805f00ba527ca87405f80ba00dc02c803d0132017ca4f93d51ced017e02e803d006e016402f962903ab0064326934e80bf017401b805f0c5e5d7a02fc03700322b1c42c8a4d14a6292c50a89bb175a2c8c0ea83dd00be309c0468d3a80bf006444b805f096a108a0eac037112e0064286409b9a762af202ec059006e0264020805d18a205a4334405d806e016404c804100ba5f1c04d81d5082639dc0fd833305e2131c99786690276003c0b4810b0a661e3430c803109d2079c3a741fb8a0239aa04dc019013607ec0ea4333803219348e341d580ba0264020809b2f8e137204dc099008251ec02c8099006e017424b82f1003239dc19e809b0e2a0754709409b806e016444d80990082006419980b7184e21645268a55186e328c4918b2301361354263850114220d241b68211261e2d7a04dc099006e225c0208333016e309c25a801901362162211cb6d288a2d7a199c05d00b2006401b889b0132125c020833318a20234057885b14aa295c49188e3084625fa199c05d00b200dc44d8099092e0104199850110b6295c294c8e309051406057923889072b84211d74f2bbd0cce1998858867b1e3433343338032225c25a809b94a62c8c4dd8b6d161e2d4c6f68b5e80bb006402c80370132010471f805d1cee2084452809b26850c3eb02830f16fe2d5c5ba8b6317222c4a187d60510b229345298a1518ba28e402f96d310624d5472042759586131419a405d806e02641998e76806f006418788e1166a006402c805d061e00dc13a8b2305e20cf21dad1691fda) (ReplayFast.packedGroup 6 0x115c212828907311096189842505ed37ae6f58a82a0332c4c588974123710e9e1f083e3074e54827a9c6ef1ea61bb2603cc0720c13ffe04b8cc2883f107c57640a9815256b27fdca712b713fb638c81ea9fbb164c36b4fd995062bbc58f8185217a230c4ce801914162c743238cfe9fab1c546ff97ae9f9f420c2c687a097b32c0c1dd87a90f9e47d45c08b9d14d2238c5ec83dd1cfe05049234fc78e2a31ac66f8ff50636320a7e1c8690eba230a7e0d2e706564bbc19783070772481a6f6c4c71715245e8c9886e902300f46f64485919a12145e1420d8fa22dc44078b731026204402087fb0f520f741068407122e2b843d48a60841b0f741064fb5910a4fb45374faf8f4216343d247f58fea339a7d6c3bb27153e961a88c729f3f105494f4f618d5e2d127aec3230bd93d26943839a960b275461b8c2b140a368c582862d19a2598a2c4cb03169e2e0454b85cb23de162461b8ad1140a0d646fa8e7316093d1e5b68b0f1b162d7a7a1cb131b1a2d8a79bca0b1bc53cbe4eb8a8c88570e7c1cc816b08553cb64eb8a8497ab2bc455c8bd514fd3c865798b4113ae2a1a6e2c69f1b893c2e31a95190bee43fcb784cc78626100c123924516e21dc45b687ab06de10bc1988cc707320e8c1e3887114c6297450b8c2b1bca2aac1a88f21166a5cb439a86b70d723c2a790ca290472003c22195a49e170aac6704f0786023692782ce9712fd19964ec866516a5018e5968b1f163a018ca054effa7024d72777c267290d3bb65618f1715b93bae25383d882c7058c3824ee9952e1ff45474ee7952e2a1c6618a849dcb1a7c58f4ec7880e0e6275bc67b165d15762ae879e9d5f042c3364ea7967a2e945428aa318df34848128c6e9d372d2459c8a9116ae2dfc34d81850cea4b4274cc86929fe3d7273bc69f1d8638fc2cd4e6fa596308496d4e6b83ae00049778327026a3e7a729cb0300322bca724c8cd2172116c2f54e47934229723bcc7790cb5390600c8e410f421e7ca47802f2919390600c87d90fb65234a4787a69c7f220c15988869c770e8c49c8a67256138d63ad8c9a9c5f169c33a82ac9c5b1b2405c4e2795a24c1c55f4e0d955a0d645644e05a5962cd26fcc123034a05226f6c03f085537ae2468a8098eb31d45014db78ace17ca6d8ca8d16da2d4c6b88b0e9b5717cc2fb85671711366661589a124c1362e6d18cd51b1935b63de8e889acb2c343d58b109aab3a645904d458f7221ba6a0c32b064e04d414389889a7b0c742f34d3988062f3c1a74d1b8fae1c548cf4d1583ae40544e34d07852a0be2674c5d10d5e3da430284630a4d3336478888511060fec35488fa99874b6c3578fd4962b1a9458a4cb38d36366264ec30123e11e461f583010f213266015825f29551c3e2e9870f138d323e69b8c15241610fa645c8690ebe230a5cacb951679321e31b90fe98af3a544c9823a960b2bb42ee86e31502315c00c889516122c5c58291ef197634825dfc2d703ba0fac67383011b4229c4a8081f7142e25ac48383b7077246d4195870b177d315e58c8aed0bba2a040458b090b9619c434f89d698a34cac4414c3da96e3d6240bc3591ded1fde62e8c370b964ac443785e7050e04d42ab88ef005226ac5138c3d18a20c843fb8817138d31460018049272530f661b85cb0bce11fc3fbcc370bce155c86c87f71191309e352869b15a200645604c0d8c4640242fb893113f252743678614980f3f6453a4c039dce47925ffd0f723d10ea631a85f6849f093c1be431187520c425f0d04b15f52e5654a8b01172a2b3a5eecf43170d2e965988b3d0cea2cba5d1cb31167a19d4b118b2e962b2c546744b95970e56a458a8ce6972330ac9d84b1594e225dc4f28e9b26f12ba685680190d992ac61ee83992d891b3655886cd16352b9e95785eb162e12345b34acd95820fac5794ab18d9a39ba557ca851662365c5784a0d960219ec57749f99262332401e949c93c30d6c8038d0d016236d418a858f084e55024bfd1c1286e0e6a428cce707d641e453844ed9c66214434c8c13011a38c4898806709da085c2facac30d3e2b02276c5f518ae13b2428c6232022214248dd2150e55214671988511332085c4b58ab91ffe2ada428cf1b14e225ac27696cb2d6d13b67198a0f0651085e4ca8c2b133225dc78d901929d902d630d891b0c2902ae31180ab10d20d6488d82172012129c05a4217a01202ac88d862310d20d641a18895115622b44548499094613b460e8c1309921a6410b86df084e05b44288949a9b25a92428c52916e5085e34c8343094622ac45688950c4617dc10b86cf00ce3d9481b89491c6614a45c08b0316ba2bac85583a520c62142294d71d0a5229da2face330be925269ec94d9043e3d5421544ed8156446c311886906b20d0c24c88ad11522524a7e84ed12fe00ac71893f3262656dca4e803b05f2542c43e88550e3a324a4bfc94927e625fa4a4c623123705c447045f594b253b453d8ab9231e2ada1a1c623129102d648d8930815722a431187590ec602d403f80b1126217ca03fc8ab115a225405590091c6211ec498808300fe02340188567093a003c2fa834316e517d663585f4868727841a18a3e93c35ad44bb941086875ad45068a5913f2169c51b8a33137230acb068699218a53f2055c895115622b431189e10c36185404680ab015e))) (q (q (ReplayFast.packedGroup 6 0x3ec631e8bf09f371ea47cd8ea6817b4d1405e4ea796722cc47538af09f372dc47cd8fb12da241b44f14c5b96162c245408abb15da19d4659427790de31745a98277161d017602e8aee987b0524abb80f095672acc5b882d7187a2b82559ca9b15662a9c55283df18b629e206fc9d914c6037a8cfc1fb16a54676357919b957e0fac578519790ce1c128c6cb71158e2be459195751ec251b2898ca890d3e2a1a4bad57512e942deaba8b2292eb21bc5348af911c62db44ba8ae099e7191c7b186cd19e65c749c2907299e756e43238cf2a09f1f5c5b84c0d8d0a34aa5edd641181a2f6c83d8ab6981b2bac5968a9700ee4fe25edd07b2cf2413cb718d5300ee298c087c9d912d617bc85b8f0681bb1f5c8c587a917b647d406e810f17e218f45b740dd81ba043e0458b6e81bb1f5c3e7918d23161ea438a80dd021e2dbc60684432261303600c8ae116e22dcc63f958113024ffc1ee94c107ea0d7c5638a292aad043e8c580dd00321f5c8c6803f16de45642668c0d0dba2dc48c580dd23ea19a4087800f218e03f400c87a915c22dcc56383f52aa930363118e31181a460cb7c518da31a2dbc3eb918b0f522f6a8c9c1e52e31037629d84a101b946363ed918d1e16022a8c6d18d0fb61f645c483a9011546368fa86690d321af4863808b2cf60ea4033918b00321f5c3d488b916e65c7471996c514e24dc44bb969ea31747d4088866d0a76461e5e78cdea2ef172463c484790fa1d3c1d18846a2e31a64b9651538d3e5cb2223c5ff0dc61a6c8a9844691170fec762888aa2db214c1a581c7256d0b9652582e5185638fa8b4c13102721bba7ddc0b106b600847dd515380322d22894d1392251371633a8dc4a253296c985879ea07b006444f8b490cea2d5a26ec4dd26313c261808f08a05f023496d4035806600d44054fc38c7a01fc2fb808306e53c260ee8f089f7b1a944ea8c3713b230ac63c8a051c16396471f906a998333041934f09a37624726e6cdcd1a413ac60558be29d1721a48f3808a99d7068c3b44cc78be617dcab584a31711309e31c8fc2972b22d40d148cb83061bca0d1c08b00fe1fbc0d1876300e6006403f91e516a612549fe46e19ac22db224ad60516e65ad45878eb116d9068e045849506c61b840d183a88dc301fc00c849506b22b1c1b18a8d06be022cb028be3172a2cd404b8ceb15f1125603f808b2c0a00646138b5317c62cd437088690c72230c5b988cb2f9629bc62e88fd16be5ad44ed8b6b092a331c3c148cb803201fc59a8b532c0a2dc45b986a52f962c3c5388a6f14ea25dc4f28c5d141658241e08e8b0c7a17cc23d88ca9d172b1c1808a8d012e40347a58b6d097640f2675ce090131309e045863510d11bf6bbb86fc97c7188c434835f11851b8603f8b708d2744a4399431b9586309c55f41a38d26479208ccdcd173901fe03f808a81af2c0c5ae8fbd156901fe45480191156459403f85f30c7a18e4890869901ae2dca042c1472d8501fe8b2807f11520064ab580fd16e62b84b5a902e80ff22b457c8b6b00fe22a45b6407f915622a400c807f0c4618f40d185fb22423d9436e91ff0dc251ec08c808526260c6c015839d2b3a09aa08cc00902310c6e04293132ee1068e03f86390c7a026445588a92ad6044418d91390cce1a6406bd72d14ea282c6d8407f813222ac45688a90be617dc23d956b0222045c7b281a3063601fc7848e8b2272199c34c91d516bd01fe04c85f32ad6044418d87fd00fe453c5af407f8bee17ccab58f6501ae036404688ab0132045c456811103460c6c23d87fd00fe36f46fd886924321d8c5548aa72c6633aa03fc8a9267a02ac677807f1532574434c8850863712a463294da8233006408c831b17c647fc36e86e128f63ee28a8c39f1eaa09aa8a6cb730d3e3d1a8a1cb9f077620fc531513391722d4a896c8050501443e3388f46a19f3acc9c14e479c8e19726f5cd2b0bce37ac54550c58cf61432827c98114f93f565468b45164649245704b7f940e298c3cd8b7e9fa72bbc6958a7e96ff2dfc5808a9516b637d458b449f893e2d5278acaef14fe413c5794e7d8776348453189d912d636eca444d0f8f5a38ba411cb5116aa1eac5ab449f9fa62c9205cc58911521c543eb849f0172022c44a88631156208c3eb87151e7a346c687879e9047185430d81711e2a1b7c2c5879e81731f5c4548cdf112a402438a84a1126201840078315039202e43d287a10076208a24fc5891c26127c73e862319be06fcb5f4e7d8e2a1f5c3a3919d1c25127e38a87d70e8e384c24f846f1fa93356006800b1ce618b426383590c2a186c0b88e7c960b2be45468b4516da2c8c5a9901d161e31343388cd48b1302ac04588ad0eb2446c4558b05151a2d14591901d0b12313285ec69f030a4ee266accd51be942d64ec8c4c960b22ac5a945899152172c33885890d3e275c5828afc8b1302ac45488950b1142b644a8b72a15729c484fc9d9212331345914fd3951e47bc5a34c4d951a2d147e98b528a431484626508b9b1a2d7a772cee51639407680e8b44a10b2a0c2e58a86a0f32cfc2e88b4ea0e74cb4596506983f22aaa4b8d6c515b22cc45428af1157e25c467342c3956e0b0c56b40b38166003a831d3b116893d867b08b3481130064044504b8ea64532527c859149e336a81cc4c7204b18bc5c550218626) (ReplayFast.packedGroup 6 0x47d406e805d00c203e42128dfb027a0ab43ed87a909ea3c2c332819889eb58fc27a86af13022b6a0ccc0090c6a47e40cc89e129fa545c0a18585232d199603087151bf604f415687a90d3213d65078e872dad109602e80610e2a37ecae4413d8f9e1f648fa805d00c21f6c45c813d2b91066631185f30e7e21a207cc7d701f22dc209ec35508064f84a6e813d084a115a07cc06101ba1ea407c941d01f72c8c5a28a8d00ee3bfa07ccb230f9e008415680610fae037402e91f50f5203ec27a8b4526ba298c4f28a8d06b6190c0cc8dbd01f2180e8178b3489eb1ea406e80771dfe2d1207dc64710de298c4ec80fb075701dc9578b4481f7191c4378a6714160bdc07d8b4485ef2a045449131203d03ee53189d90c8e04941ad82f71186065c07d8067255d0bde5338a0b14ba30ac31895b91ec62d4c44182b3166a1b6c844908724a6436a156c05d16e5018603088b90fae2dc402e87d7055a03743d4907b16e60bdc1d5888714de31745a98e8916890eae06e8f630c4617cc39f8fc707550bde323886f14ba30ac15acfe5110d0ab6030805d0fae03743ed91f50fb21f3c3d4871507ba0ab427a860305ee199432395c929ba39fc15a8ff518165924005846d010e2dcc3da84570292219c80d861b19be3d8c5b883971b8e1e9a3dac5c70c8e1ea40bb813d031e37bc132878f0082165434c96830db7299c50586ef16a5199645c806085ef180c15683dd00c2017406e87db23ea1f643eb87cf0e2a1cfc36088b929ba1ea432382b517f204f40c7839b1bde2f3c13287950082247c26586cd16e221bc84f8a62856b191c17b9243056a00fc01d83990f4e1b7c689851728d21b347b18b71122e2d12301c7cf07ba018402e87db23ea1f640cb86030cca1b0645c95c88ccb0d84a6e845705ee0ad4431839d1712522a301c06106c247d40cb84f500420ab41ee87d701ba01743ed87d90f9e1c5445c8cef0c8e3d8c366860329ba30f422b8e9705ee0ad46f74603a0e6469cbdd964089eb0184bef806107ba1d5c33282ad00ba03743eb87a90e2a180c31f862d09e919963ec871529ba1992301c2ad07ba018402e860289eb13d48d346038eae1f5c3e787a90e2a27d422688b920f6180c332ce7f19be40ac5e7460397b62b7227accf316e10ab68ac87cf00c222e402e80dd0fae1ea45b88b7316da2d4c06bcb0f1df6169c43782ad14ce22049a640618fae037402e87db0f9e1ea403081bf09ea52f4b6282770c062c0c5ce8bd914ca28e478580d68c071f5c02e87a90f9e03740df84fbaeee13d65b88af916e62b1c210ce09077602349ff869918263d820dfcb6d037e2dc42108b4f156a2c0c8628b2c88432dc457c842115822a648628abc88432be41808aab216e13d213bd027170d06febbb8b7280c31f3c3eb805d22b21ea406e80612a4a1c543ab8ff50e9606fc42a406196e225d4b3c405d8842017445087cf16da227c3eb8b71141e1ea406e80610c8e21d453488e3158e2aac57c8a2d15c101763eb80dd113e01843e787a900ba228413b44e395e6172c57742778c8e2dc45a981a995f23f6c5d88e69035104065448af500ee040206fce8919763f4a02ec71510aa108402e88a10fae037444f80610c8e1ea438a8319179e3fd4236847b0936037c13b8b7116462be4269c6c1176109de71e861480bb037444f80610f9e134c02e863111422c1206fc0dd0fb21c5401f881b1dea302c7fa8d5908de4a4a02ec4d30842018444f80dd0fae1f3c3d4871500ba2284ace866480bb2db432388a101be017459a8af916e221d45318a6514ce26e48368a3914162c3c5a98da30c06169c8e28d5f09c65ecc13b44d3914221fc030862d15d219143ab84210fae037444f864723ea1f3c3d487151d4e0724269959d1fea11ec27d84e90936003c5e7810d0f6a0e6c1d083a30f1e3f644498d890d3230dc4ec8f2116a628145318e89236a1b6a3dac7a907ba223c4488bf70b2a1e541cf83a31fb236244ea89d9175a298c43c969e89a7191c06f8f1515665222210c71508421d5c8638ff50936555a210c4d30fae037444f806123ea1c543da86311142219c6fd941507ae10823dac4d300c2227c06e87d70f9e1ea438a90c7114219965b68af916a6191c5b887b51d12298c4ec8b232ace11ec7cd44d38fae037444f80610f9e1ea44508c8309a60d6ca0e8b7116da19945988b2f15462c1c5788e8905ae3902332cb6d0c8e2be43328b41154e2c7c43783bb219e0b5c534806711c6522c0bb843e8ccb008432386650f6b2a943da8b089c8339a46af46659d12298c4f286652592019c04680f689a7227c03087cf1142037400e8b051906431c74c8757113e1f6c3e787151fea134c01f88191e6a09a444987a71c8250f42894e998eae320c44f87cf0e2a1064ace8ff509a63a64a8d51b596b62c040c28a94990722843eb80dd113e01848fa87151bf621548c183d7062e003c6418ff50eae21947dd8421810e37e401d8421016e3dfa641c73f08da21a419d861a80c3320c030871510aa460c18b800f09423e6e4318ff49907018438a8855230617cc18b8c829d3735846c78aec83933a6c57e4061a2b203743ec87151f36215431185f312621284030800f08260724a4683bd0f4d1ed62d387b51c3921d65078874a0db27945a992c916893e6e3e787d723ea037444f88a11f36)) (q (ReplayFast.packedGroup 6 0x227c04581be9a03340430c4dc797722dc26dfc68111e536b62e893469ab331746ac44b398ba28549bf84b315dd35665b88b6d10d62dac85b8dde9a9721ac85b4a9986c64f7c54c4d23958e065631e835b116e21a43af8af92b660652358c5d10d6202543034d058d92509a679c3ef1c0533ae9ab8872997b19ec9c14cb380e647921bbc69b0cea29345258a5518ba338c5058873050e268c2e8860722d21bbc4e3865d029e013c47783772a99320e1a8823898ef1a047644b919722297262fc13312d1316e6f98860987b174433a91230c09302e31194f909d92f6e6918cfa8f2f19ec27a430b86161e5a5ecc6b9274d05a65ec8169030d2f66229816902392ec637686ef0aa634fa597c8ef11b6077c3994b17809644524fec0270ab215441f8904113f92c26246884b26d634a40ee81df03ae408c47388ef0ab2154c2f784e500ee00520c5d2bf03152bce42c8c5f27412b6e3158b8a959f0c049364ac187d6247255ac6b527792ace1dd92b0954b1c9c9114a878c7a4f22506c6ab297d27e62d39311143620e440288fb11b527d635b8c7693c318c47dd497982ee36f24bad6351261170e25397bd0b86326c3a7802f1fd925c66df8df48c230d6464544ed9152184445b88b509d9256e964808d1efd24de31e8868852718f45f8836300fe3f0c2f985f72e462e9c04283d500e60a4c7098245003644e2448c69f2dad223e0eb83b320fd21e6298949490eb276c5c747f790ba293462e868d2ec64e5a3edc7c1076e077c87847b587de395a36dc80507da2212353c185194d1a8e35592bf0ddd199609a85ee89eb30dc3fb92ae89c74294195832f240e2134143921c89af4104397958f201e0a1c98e44d3860e01c419543b39096213c1d943f1a1821cb439581d70909093e18488d1119a23fc1f8824e895718dc2fb90ff1d3d125e2e085850d8a1852230c62b2009109626b85e688272d7c5878b7116464f4c5a94219a0b2086210bc331042d0f5e43f89708757006420943338bfe5b4218bca112de90c5600c8dac85ef05b474042ad99d61b420e4c3151a090666089906682430c4c7cf410d80322d12007c10d001d044e089800e80fb01f4007405b80b6003a021c043001d002e0058120823b002c08e41238016048a004c0090241061e004811c8177002405d413d941a2bca080cb6f16462a3457c94f52d0a2b8207dc67112f103e62e58679091233e206fd1bd1ac1021e01f803b0dae0cca031c0dd23ea04943eb87cf0f521c543b8805d01ae018c04380df16e21d6407d88b91c2e03e40e7874b08f646345a78b2d160619ec26940f9a31a2d3c5688b2d160619ec1808dcc81bf1c543d487cf0fae47d409280dd00ba035c3b88063113e021e591808716da191c36680df01f221bc5318a6513b228e408090bb15f2061c5a986a70d361a8c09e8b08830f2cbc5988b070d421a7409ed39f2622357a080c6cd0bd22fbc6958a851a561a6c54340f9969a2d6c34d8b3c81bf191cb418b71010e2db432380df16a61b341988a6714161bb46d1859f2faa298c4ec85e714ce282c18e86ef0bd229744d089e51e422abc48b865d2592449c28d8e1f0a4e055405089191389037e5a98b6d14ce282c3238da3161e42ec06f40878c8e1c8421788a116e221bc59a8b231ec62d4c5338a0b14c627944ec86470d9a36243028607010e1b6c28d831d1c8a053c2498187126e26aa043c6470d9a2dc44378b2314c62764695406381ae01743ac80dd23ea1f6c3eb87cf0f521c5488d80f90c8e2dc408088170c5a21bc5318a6713b2282c04388a100c5046617b8a96810f191c88d8b711bf6007c1ac83d7141e215417f8317010e37e401d82f9048a073c66041018fae037406b80f90c8e01743ac911b0f9e1ea438a8119114204f406fc1010eb2066457984e301bd06665d88a6313b24b4c8428e7d039e37a43a5413d81ae2c8a08cc6470eb2446c4378a6314ce276450588c306be3be4031c06302322d3c54b91ef16b904661d582f681f31f5c5b8805d0c52205c3ac911b01f233548c38e3301ae227c45c8b730f525b145078af927fe21c434c8a6318ba18644b5897718a6023416197b5013503e602e87590c52035c44f87d711722dcc40b911b0fb21ea438a80f90e96073c09e811919bd04f65678b2b04ee3844180895a82330bfc08c8af881f318a4255800b08da5194716861a81af01743ac80dd0fb21f3c38a915901ae446c31185f3102e128449880f91d6247e44fc949d0d9253f207cc8552422104a06bd1f51f6201743ed91f50fae1ea406b88b90c6a3c2c2fb8dab102e019c0a38eef16e238cc9b840d7a2b203743eb87cf0f52035c4508b7116da3d8c5a98b450cea3a2479b8a6681af017406b87151bf645643ac80dd0fae1f3c3d481c9218e215418b800f09421d2c0e780f916b62b746a58cbd182d03e60cc813d055a03e458b8ad50cea3b72156ca0518ba2dc433a8874827b2d345848af3150e125c0c2846081af456406e87d70f9e1ea406b81c916a6066409e8b4483332cf45d28b07150a2bc42d39208827b174434d96d113ca281c07c8c5b162d03e634d85a71b0e1bcc33a91b481af2d4c3eb80dd11422dc47b187a9168a3a245318a5d13ca30ac06b8b3f20f25f0206bd15901ba1f3c3d495b901ae2db2030c6750ba232ca02ec0f922b21f5c5b887150f9e) (ReplayFast.packedGroup 6 0x2cac5b996b5106a3be41aa849f164e2c9458e8d59163d127eb5a849f1106221489885f502be0fec1808de916a601dc67883c307821a7c5a38f51294137a65a4869f16ad20d67b1972d093f29c453789d918ba5a2424f466180ba148472b8b732d6a022c5b88b6d16d62d145918af90cf6377c53488e314ba26846158a651472298c4b587ad0b960eec5558a8d05ae14348d08fad1fe237a488e883507da076465286609ca71d5c03187151ca539a65488afd1596355c59c4acda33a2b3272bc5211656017638a875700ba022c729c7490e8e27b4252849b173114863ab8b73011622ac4568e531cae2aac5b684d5164614845b54e57964622ac5a98e5713b240746264e57940e2a345a290bd15f1394e38a8e130fae27b43a38fcf0f49142e6c4847b0dda142c4804e4194ea282c53889e513b2362498b851b21b25f6c7cc4515862617e428a8f650b6625fc09094609c5b12848c34e1f8bee17cc0418ba729ad384623d85ce8843188ca7e861b02e21082701c16b030d2e663d087a50b1a14f25a6d6b107312cae59585dd17322d34bef8b6d16561774a0e808b06992d360458b4c96572dc45958e0311722dcc8ac8b6d0de2507455e8b2515de38263d683eb1f69380e8ac8b1e96572dcc5b686f122b2022c5958b1d164a35663d68dc497332dcc5cc86711ab22dc25cccb73173219ec6acd41d16da5f7c1174b9996e61774378864f283a2d6c45c8277110a3564537452180fe2d145a982110bba1c845b985cb0d3e19c4290941d13c22ef45838a7114de3e644f289a3060e0c144808f770cb514864568b5316e61bc4338869f0b9658345388a6f14ee25ac4d188e30cb62b1cbbb8af90602367c16b81f91a6e4aa482b852081d71d5c2538c5901d64a8a04ac09501222e626fcc3a31fcd37ce5988ac3168225c454444138f5a104a4dec013030a169c49189bd01a641246a8c0671aa131be1ad893698d30d8449b46f1ad6a2dccbe296b516e6228457c8b6d2d6a2dcc44f8b53003237e45a28c69151a1bc40c28b350d361bbc5028c5d1be531a657c96b516e6227c00c8df91a4231a45338363141631bcba98b0e98df5ad45b68b73035200645a2889f16a637e46c38cef166931a65558b6d16d61eb43ff880115f25ad45b9889f16a600646fc87fb077634848a1850d14c6299452e8a6916be0f744b58a391342238c73c818302fa23fc637941d18d131be5558019168a2b1c1808dbb1fd607444498521202a1a6432d46f195f25ad45b68b730032227c5a98df9151a1bc46378aaa8de306a488d8a8d2d6a2dcc00c8b45113e1bc45a94e0197c21bba6fccefb16a537ce690977b1e551bc65b686751be6377c5338a691416238c3788af89be72bec6908a6714d2282c47186f18ff60eec0c2952b087e0f7441688930d321bc2330c8f50a4224b408286609bd30fbc0bc952a9ba71a9497986ef1052387c5318d5283535ad485681a89b9b19c47a149718ba20c049a344139c82377a0d4d6b516e22db4209875916e6006444f897116a62dac5a287ad0cea06a24b8d6b512e1371e0978bc48827371c5b696b50ed20ab4209897191422dca209d6b516e22c3cb02897113b62dcc5af8b4515f22a3444f836316a6104c744867514ce3474505847b1b0e2cd4951806704562b1c0588821200d25c65b98b4515f2227c5a98e890cea25c26e3cb6d16d61d5c5b896b50ec62dcc5af8aab0032227c5a28b531ada298c50b972499570c4c7868caa9a032be456397771e1132ae6fd91832cd6584c090866d23fe0104a3d8e008d9318a4a32861b0d92515a654cac316ba254c5d04be797ce3d54b134be7822e2f9a62bc7fd2669302655a88fb24e232a25dcced107392d9e7b2897e84fb20c441c827d054e2f022e1c69b0d4a394a192c07b00020c92288c4a70eae18e428a85110b0a170a56dc8030d66327a54cc4a10e991fae34d8fa325911f9633a8dd28b331a7433985990dd912ce01787eb28410cee3a5874f0e321c5c3f887e50792003c8a842bb8e2e58d20f7c1bf201247e40f7846d095a00b4a0195b7126107be0df91f9201244e445588b90c52227ca32861b09661b14364802d00560104a4e87f9095a4d2c00681ef057621a419d88549483450c55542bb80ce007c43287690472081411d8ae118ae0b2c15d87a32c0a29049fc8b8694830c0c57c83a507ca0ca4655843889674f24a0196f888435274a2b84ad0bf10d365b990b7045f5ddcb5a8bb92ca906fe455889f16e622e454c822f069a2b1c180862915f20fac62988b9037e2be462e8b6d16e22e7c5af434d8c52341423086c5036d08be5b88ae1037e227c52088b915320d8c3148b6d08422b1c68280b115b611846808f3d0d321b141178cc926e601041a6953107ba302415f942f0f4e12cc53797d688432db45b98af908422d9a54cca41037e1da2520c8ab16e2227c31480c3037e22e445588691c2e2db46e38a4116e6373454c8ab89b9b371c57c8b6786023732520cb6914822bdc5b38bbb1b9b0fac8148b9c9b8f2dc4210c7bd16bd06fe5b686290672108470b81be89f7051c1ce41bf8c5222ac45c889f2ca606fc35e91c6837f06fc7e38b731b8e13ea210c629067200845b688ab1172219468080b10841300e147839c8843227c6e68b73113e300c3148af9158e2dc4b2983eb0842371c87f91869b9b)))) (q (q (q (ReplayFast.packedGroup 6 0x25a21c0c4990be50c968e782d885530154623413d8e2a03743688c9a825b04b4340867f11ed04b6439886f077e1f1c47b4101992e00c2065c74903ca07a4785406d8a762f3a02ac0cb16e600ce0198c5d076221cc65196a1025a01b2019cc5d076221cc65182111d7a317453083b110e6156436e828512fa0c0c46b832d125a271c0808033000206b41be838107f2041a019c6dd18ba298414283b110e6156447b895d11e624fc46b892d12fa0c0c0f08d49175e0154083803302ae12da096c12d1d7a0c0c36e8c5d076221cc5308559065a271c14286e319460ca42f08101229504b636e8c5d14c20a141d888730ab204b44be8ca30606290c70a95e506523af498f813d0bc20aa2080c6dd18ba298414283b110e615640808dbe8553195c8a5413d98ba29844be8303138e38543bd9686825b328c1d88e23025a25f462e83b10196209c75a916310e629842ac868111ee2574192865712820c0c4e382a9018e2dca096c13d0bba31741d880cb10e629842ac9163194604b4108907b1d7a1b8c8a5412d8dba317453087bd076221cc8b18eb512fa04b213dc71510ed04f609e8c5d0196209c53087bd22c60ec475a887312fa1b7413d8b2d018e04b61da812d289e0c940d6929b12b10ed662e8a610f7a0ec4439855922c63ad44be830311ae23dc196892d128225744e381e1064a01541f1427b8dba31741d88eb512fa328c18183b5124e2554192827b06510f8e0d6959a84f731749d083b110e629844be83030bc201c44e3810702ae5a1caf2869104f504f662e83b10196209c4398a610ab2458c65192b10d022cb447980c71c46040662e83b110e61a04530855912fa0c0c5f18e80819720d44be8ca318ba0ec4435830306de00646ac8e7d14c221cc2ac8df7182e0ca475e828511ae23dc496890f12ba032c09e84671d6a0c9407e804707c6041c95891c30186216c080919487c700cc1f184b7896e5a1a233cb4925622c9a065cca318ba1ccc6ac8e7d076221cc75e8a610ab2305c1428029144e23cc37185dd2296032c57e8b4711121f2a065cc5d076221cc6518ebd14c2156460b828511ee25744be8eb501960c961d8830306fe513c15584b6819731745308ca30e66305c14283b110e63af418185590bba1b8c8a58657138e06bc7d083b1194631743998e7d1bee298460b828510e63af44be83030ab2235c48788f712ba0ca42ee8eb5064a3fc423389410552217452b88e314a626ec4a887bd17862514033845f09c23a1ca5c82d722b610fc1f080cb1fd13a1e57b8cfd15d9119e62e8a611946305c14283b110e63af42ac88f712820aa423391029d030cb44e34e7d914e1cca5a3cc5d076229844398681052215644be83b106062d1c5f189c69bef20d45b74b478e221eec5a34de9839e388a6acc8a30e653456841874c98171d54179835104892d1e4be90030ef62d1a5f1c657202a06b4a27473387623174399810c969f169c7664b479f420e02444cca307620c0c698931d1a290cb61429527055102661968098906b0cb404c8b4507620cb441a8889113e45ac5a0c67516a5222662e8c3710d62d3c5a386350c52190c596867b1de120d665183b106060cb45b9832900ce227c00c8c5d10d621cc2fb86468e6730945a944f786be3bda196cca307620c0c32a832d0c6a3a72196c32d09ee1c9645b8af88dbb328c60b432d98ba0cb4b828b6c8d2300cc083432d96a631741d8886b10fe29843d4865519460c0c1b78c2516be01b43ac8be3168a0cb42fd84a909421a4438a88350e923c4436e92f88d23195462e83b106de3094348806d0eb22d141818ca314c21ea419685fb12fa5a4c72f80fd2ad51a465b683b118ba309453087a91d6a2d145b58237235119560458b45164631741d892b089ef19543928b2307ca25f4348830309ee1a642178ca307620dbc8308a7711c63a7431a863d2bbd1a46348842f0e661c8465197588e6719541b78889116a1cca444c75f18151cce62e8d2110d62e943488c5d1a4225f41f295e5025a2e742ac9687060645fc65183b1182e4c7447781ad1bed1c9662e83b10bba4a94958808b116a2d02348cc5d1a4221ac34885dd011642da348cc5d173a1954413830312fa0f948bf8d210ab257940968ca311ee28943e58c172d0e1dec4a081ad03c2084401489fb18ba34844be83e52bca04b45ce8559060601b44e386e30cae1a4232acc5d1a4225f41f295e5025a2e742ac9687060645fc65183b10652011c47b88ef128225744938b6d173e388c0d681e11a4204b41f2836f04223fccbbd915b096e265401988051856041c32a8888865b019c19681cf10ee1d3c38a975a85531c94154445f88be4282069c7330e5a122c876921501a609fc4774c2989324f242fc4bedaa8a40dc3364beb86425d722cfc59f0d3a1bb241ac715106a21da5eec859185220e207dc6a101f52e662cf87ff19292e1e42982ff17d9262e0ee826f1c4209fc90a801684df23dc479898b11d609bc1e24b4797ba21cc5c34131828e3abc29d967081a704c409a80d29657003438e8b98959b0a5c866483583ca07a45f545f5ac2619b4b1b8be68a93220c56688848a431ef4aba886e893f19743de886f14ba30ac53189d91106221c71f880302ae2e5c4e0849f0a92121c293449f9a3a17b402390c080bb022c2908b710a42198445c864700ba) (ReplayFast.packedGroup 6 0x22cc44d88ad11623dfc0ae8b6f168a2b8483d801f0eca034c3d48f9910f905ee34f8da882bb3dc47bf801f115a22cc458842f02f621f43d48b6f15c221645268a4b1856294c51c8ca316da031c5a991d11d8248d447d895f02ba529c41c415d82ba0c920bdcf87188a11341e983a3113622b445988b10da214cc3368f351f320c54a26907b2c96514c8b690ae81a722c44598f71115a1d947bf801f151a034c7cc817b024a0dca0bdcb0f01a610bc0bd836f1d213e661e8844f089a4eca748c859149630ac5a985a70d3e3154b8e8bdd149e0f741a88e9082f7034c1088adb10b229545058a4b1856294c51c8b53161e169c6b0869f18aa2f744028a4f1ff22f040bd827d04fe313c67040d390b2293450a8a551246328c5a98b0f16be2aac2d381dd00262f7432080d29eff226c4588b6d16e622c47a180c3115a22cc2178b5316de2c3cac08b3510b236a45278a4b026630ac9a08c9f100a4afc86d4f75a1520e8c62284a90b9e073c2fd80671ad53dc644d8b729e8718947b8862517ca226c45988ad2b3218947a18ae09ee32f9444d88b3115a5664ae4835d1ee222b443e85f30bee113c622849d0952157c74f87a52f5e070c3b2823c9ee31c6c38e85189e873d0c79b83731f0631127a1c89b116641ea79bc0830da53cd638a87d70e8e12a47eb4813a6122d5a369c35d0da5083e107857110261e82620c1dd188136ce1dd832f21da019c6d9872e9e57047402d4f21a6122cda785d1ff0dad3b3631c83131e1a0c5c8c184c923da58d436f803b082e3b32784c803172d2eae70e9145208124c68048e31126244a452d8baa926f0d8c49b4dd3940a374a764c4731d913bee38a875901ae1d1c250940e9deb5074318881700420efc4f04ef193da4582330c1851b8103ae2c488a901d61982766c16d28693b2626596569bfb247c5e74def807e00ec36b48df96da2d4c5a28b6b0cea1a6c3d688de8cd71a643358f629ae30e8415e8fb89abf2844b1a92b691f323e44984d4d8f562bda66ed21b0dbd03ae05588a911561444075801c97db2fb4250900897db402486389748467060c0be82328dab1b54a3a427b81ba09ea37dc4190df632e25f2cbf1174d111e2238b3891bf169c46f8d60970b2a145788d71160d2e0eb558d4c969712845e74a0195122cc4561809714b103ae0758510833312a40cc4061951a2d140308ac681e7427407949ff8e2a5ebc3a647e9946e281c66d89ef1abd1f8e0418148881b1c743d24249807e0d442068a0083331f8c3a7413b83b20f0462741318272452a074c1990262003408b824900fe04ec3348bed0a5e03a476494d90fd221f2124c1990262003408b824917da17ca124d2e3049218f409d8199026200f471485fb1d9200ac9e44277acc62dca124c199022e00ec12484430cd10926098800d022e00ec1248313082e3ee2124c019049229145f28117234627fc13b95b3169509de13b95ee969727fc621966319ba2c0a4ffcb8516962e0c4ff959f26be4ffa5f2c11717ca19a2071c0e301b217e25f2c199080e04c4006811702ce04ec5f6852f0bf617cc76494dd1bde00ac14493c901de115a0ccc1310a7604ea098c1170cd206645e7817302e204c409d449596a6125459a4199979e4b8c0b981170742550c0cc4a4597ca291475e4131822e0e6c8e08533248e04c40184a45948a462c11b4a4589421c5c52281171bfa3b243344dfd8da237f2764c00d007609ac09d85fb243614bca6c814729ba0f6a522c117007656745228669027605cc60185fb1d7a14bc29d803104d6051c90d4ebdab3a461c0cc4c038942461cab54a45822e29142508bcf230e58bc8e04a45ab3a045c5f291c110a637f43ac8a450e9a0a6c6014be5822e2f9275ac7170e325a72757c7bb0f7223ba5a5cb591676532c34d801916953a9e331865f202a19dc4794e778bba18e431e8a81151219d475389e313ca31745038a7110e61f9473b4ea7860219d474e85d121de4a0c96483751d4e29bc53a8c5d14163b2c3f28ff920dd3a9e04e83011c7e290c47f896b121a23440d790ed06560f0c03d4a43940e290a74ec5d11efa271c48383fd13c62814537844b14853a664d18c5d0c8e377c43788730cba196c3e287c30256118c2ba915c9d0f456402e4e8196e63d8cb318a7113ca1b3459a890714ea282c5b68b2316a618145a286710b3e29c44ec8f751f312f8e5f18b0691d30ee44744e7da7d22d7a24fcb6d093e2d7a596cb2d16bd397ebbb8e6e9c2b1e4459e4df79b6e00c26dfd77715f22aac5a2928d259536f659a8b451ffe2a326acd0110f21170e57a85c315e12f8e5768b1515012d267b28be6968f368c5b647418e8200c2596caab1a022dc2530d5b31a3115fe0008f8084f325f41848ba11e2e0fd47e2922b24da15fc7c0803900a201344ae89c71cbe0e0c13c90e4948738fc70590f4922f0df41c1812b22ad127e33d85cb0f7a245c4378a5d185626846bf849e944f2f643c24969ab663a224a0c6c508c107261ab81c8927f19d474488730cb61974143854d02564c7a444cb1b0ce22cc243bc9a318691f2e133825f0226042429880308ef700ec01e8b4d08551ccea24886e8dbb3a5493387a08d1b1a347b84691801e00c22f0c28f1b5513862c7840c896f4f9c5084467870228421f1c31329a90efe31e90071b7a059c4f543b580ee)) (q (ReplayFast.packedGroup 6 0xd241a380b70c1e0814020951b2b66148608c8019168a172c5a986850bba37ac4ec8a63284903de08c863101620d6c2ee80f713c213d6410900481ef04641ad8cef0c62228405897531c9603dc40f861a86f304641bc88a11de90de60ab811900322d145a9837909ea3be4450835915fa29fc72991ef15f62764531935489eb0de408c85dd10d613d49f788a100323c5227ac1570de2046400c8b4516a62db45878d0f16d50de621781190bba21ac1bc831308323c1427a811908320c4c00c8b4516a61a14ace8dfb23da1c5c34c8e3d2c6a59c41a780fd057a30d471d905489eb10bc0ab81190032177458242bb857637ea1bcc119003217747ea4157913a046608c88b716a61a145b983790af62d1434f945b02ad0de62ee8fb50232209c5a98b730d0a172c34f84f506de148461589a1110e220c760865b0cba0de4472877d28b114865a9868514ba1e6a27acb5316e61a7c2e5808906621a140958b530d0a2dcc52e886f0bba21cc1438a0313aa1a7c2e58119104e02248f78fd31d960d6c7428aed273e13d43778a6f257e3dea095cc2b1342221c095888282af1a7c2e586850bba34841dd8a5d1b9230ac4d08e3f156a196c32e8579172e24a424f90ce825738fc32d865d02ae15e4670411981122d4c2ee868502320c540458b450d9a1dcc095852114de153462e89a3062621cc32e83a324bd14865a9808902320c543b9812b0bba022c3668b730d0a5cb429092a527de2b82290c5dd0116298c53389d914162db46d18b0f283a3132095c5dd01161b345a28b7306621a1459a812b0c8a135429088831c7e24fc5318a5d13b2279463c91ef144d24fe3fd868510de21cc9528d210f520e8c5708af919b20c4c73f835518e60f8c132839b04125d4c97445218bba022c5b9886b0d0a29bc62e8b6d0a4239023b9cb7302321774045831516a621ac34283dd2b7229bc53a8c5d14162db42908da31c822cd22e2ca751416368c7208b068a9b29bc62e85dd0232022c3668b530d0a2b84b40907b0e2a1d649c2412b8d0a3d1a08cc12b14c6276408c80890bba022c5a285cb189a21ac2a6412b82320224435812b0a9b230c95c95c882572d4c5b986850bba21cc1d1808901162d142e5869f151a5b8469091ef15f22754a9489a11b7104660448b530d0a0d64739811902562c3c5a98b730bba022c5a2869f0b961a145b68da3216a281a095c86b0bba2db4318808b0a420ce45af411996e617745338a0b16da022c5878fe51b45043e5a291ef023102262ee8fb516a61a145b9810f14de3174437869f0b96268c32d854d10e60a1c32e812b14ea282c04487210b8a1dcc22e802913562d1c2494773821e29c44ec8b530b9656c22e2c10f14de209c3cb410f96a62dcc34f85cb01121a1408785e708f6171445b96628b8b2dcc44187fb2e5a1c5403187470e9a1e843ac89ec893f011c0948104821f2dcc34f85cb0d0a27544ec89a114c621bc43982870cba04ac32d854d110e220c71f81570af22f12044c0890af62d145638b5316e61a7c2e586850ee629c45378a7513b231744d18a0b10de1714439865b0cba15343b8812b050e043c24f477396a62dcc34f85cb0d0a221c4418f1707ba1fec570877313aa27644d08a630cb6197443785c510e6145c07e87a9074637523b9cb530d0a422c58746458de2370c2e2450b95764ec4576449f961a368c98f410f9b1a2c3a044cb530112043c45b8b530112043c4138b730bba022c5a2869f2cc61e5c537410f96e617740458b450d3e017424f4089821e2d4c5b985dd01162d1434f85cb01121d8c3428773085e2b1c59a83011b223ef45468b5f0c8a31449108a050a151dce087975317a9043e5a985dd01162d140878a7113b247bcba98a8c821f2d4c5b985dd01162d1434f87632cc60d7c6d34089a176043c41388b70e422d4c5b985dd0d0a02245a285cb0d3e2e4453f8fd3157201dc4ea89d906023bfc61589a114c6233c4418773127d2e463428d21172234225eacb7316a61a145ea410f90d6043c4614bd5862a2f546908c331a1229749568a84821f42ec3b184d516a610bc743862d062a1c845b9868516da043c38a90c32e5a1eb47208b36821f1c84342810f14f62afc7208d031ba6359a087c7210d0a043c03b8079150a39046818d671d8638fc502880320d5043e342810f150a17247de8d76821f0c04342810f19e2281c5388e0b078238fc7a94e538032394a7dac08b16893eb62ee90cf16893e8e9e4930a9f3f050c0d34f9baf222dca6c4c8ab16e131464f189e5186e29c46c485e9090e31427ccc113073539c624786791b11367e893921497b72ad471f8b9683f320140fc8d9e91f34854397447597b63f12100c6391ce106860e38201041101ce31181a31d6218448c1900912ea01cc47c849d23c247cc23a81a1049258ea658c17319613a1e45b84f71d0d3e1e32291049eff19149cd4f75837608227b8d6051ee2206440d804111f240227b8c9312c093cd637887fb12613a6e6f788929d231c5c23787468dd320dc374843e888f111c5ab4be7828205a254fc6a50d3611360868b72862b56445a98019168a05ee34d8b3482bb3a6c6b08a9e80db22b40368b6e81a705ec587406d916222cc0ae83cb00da226c456959921521ea45a280d316d901b61b9811123d601b45f3415d91622db44568b6f1eea) (ReplayFast.packedGroup 6 0x19ec00988b511722db4117801300ba033c02988b5037e055c3ac857b168a19ec38a806302321d2457081cf1db9055e029805d019e227c5b9886b0bba15ec00988b5037e58ac08c8b6d11720d3208cc8b5113e1c54031940f1d921b22067c0130af62d1408c80cf16690466029889f16e622e47b58156819f004c2bd8053113e2dcc56388b91b7d004e029889f08ba06a43ac87510af62d1433d8b731f362b840098a8d0c860d6c45c8af907762acc5318a5d14d2276461588e3156a172c2f490d900ce01e4a45849302ee2772009c331168a19ec2e5805d00a6227c5b980c300ee2aac08c835518e602342f489d513be338c49292db019e004c58341a988ba1d442bd8b4500ba014c2ee886b117206fc0d48f1514fe0c4c03b8cdf0a4106a63a8867b0b962acc53189d9035234ac54841a9956629a44718a651472298c4ec83bb0eb21d4433d805d00a6227c5b985750626337c0d493990a9a143416b8e6d07da0fbcb908837087e1f0c5888a8f0b3a57ca2a6c54d14f115d633d85cb00a6227c5b98ae11a56468453c445d8af62d1422e8053116a22e444f8629102e385c5b9898115c20c4c66f96b50a9a29e453f8b6d2ab22a3a2a6c077197a148657e8afb0f5a3bfa22ec0531172385c198857b168a017444f8b7308ba2be2249c6af1856268463c8bdb0cba24a40824119968a19ec2e5805d00a6227c5b9811908ba29fc57886af1a5a04ac4ea445d8cf6172c5598a6314ba27644f28c2b156a34ac33d85cb150a2a048af928325b643641f68e2482332d14029889f16e61774435836f0caa3c5453783e52f3a4b2c542405d8bba3ed4029863f113e046474388b50bba01746688b6d16e65d4c33d815719aa11743cd8ddf230e3c7222ec053113e18fc08c88b50bba0174ba98e8719a2298c4b58af9158e2a341dd8d1e82af055c5428a7f14f60fac8af41578cf601dc0ab8ab30456298c6ec8abe82af2bc46c88ab88233014c45c85dd00a618fc0ab88b501162d1433d811916da1ccc53189d92b2e2d1459a867b2ed9046602988b5023109365998aa322862bc20abc053116a1774029808b168a19ec31f815711722be469083bb14c625ac66892250e062b1a0abc0531172046657c8b6d14822d7a05bc52724d1014e0ab80b700a6046400c8b450b9621fc5a98685158e09341808af91a420eec115927714c629945338a69198201e454689071472282c47181cf0c621c1c44e833916da2aac73c850d05ae07640be83e71ea211743ab8e530e921bc4676445d95f22aac16b8685161e07ec209859f10190936450811882af2d4c08c8019168a014c05b85ff02ae22845af8685158e2db457c83011ada386c3de9787228608ac93b845d14c6299c5878cc11556019c03c8071151a1c343858a1712ee282c0ef946f07e22edc0bb824d20e1117608c8019168a172c5a986852e065152126c9130d3a1a845cb80a3201903de4d08c34816f046400c8b4516a60c5405b80f7166a172c342824d14c6297453389d913ca268450585e9258e4364964865b0cba368c377851b08ba053c4838f6d1f22127a22ec90121b23e241bc424d9ada2d7a07bc0f70e4a2db20a6c8a515f103de59a8b53062a046400c8b450b961a1469083bb1f5a30f45318a5d14ce37044ec89e51342282c0be92c70cb619746c28e45063a15d429085ab1eda272c493849e816f2cd4390814d062a046400c8b450b962d4c34285dd10d603dc05b8af92fbe2c3c6d18a07140a279474c890081ef03dc08c40b78b961a142ee886b187a34841dd8e9914c602dc4f18a0513b20de20a6ca8d00a60c5408c8019168a172c5a997a523dd03de44e8b6c816f172c34292b11b82298c52e8a6713b2268450585e90bce196c32e859f063a368c023845d029a124c7cb89a5124e26fc47d849f0a4e20041268ddc80a7014c08c80b71142055c18a8019168a2d4c34283a301ee283cb058cb901fa30d44d08b6d14ba35b207bc3a30232228418a8019168a172c5a986850ee6281407b89d5134215323b9c3a300322d144d1854d8cba03f465c8a0e81ef0c5408c8019168a2d4c3428b6d1b4647bc1dd8a7f283a2bb2029c157023202dc18a8019168a172c5a986852562298c52e8a6713b227944d08a0b0cba2db46d180f70ee623940298721062a046400c8b4516a647bc182854d258e146c18e8f968ee703dc3908157023202dc00c8b452562299c5058b53062a1a145b68da314c627944ec91ef06f21536542941d160d0de64808f951b0903de08c8019168a02dc18a85cb16a61a140ab88a1256229744d0865d0cb6299c5058a6313ca27645b68da30a423db44728ae105fe106407b83788a432cd44808d8522023e247ca4379869202349588a6313ca0d1e9648b3481ef0d6c1ac8520816f046444e8119016e228407b8379068e3344290caf916a61a146908a6314d227644718b6d07764b4c0ed883f14f10d1e08c88a101ee0de400c8b450b962d4c34285dd0a9a37ac65d8ab2816f03dc1bc811900322d142e58b530d0a21ac316889d11420d1c05b85208a9b1a1457e8af71c362bb2290c11900322d142e58b530d0a17746f585211432277c3de88e32c16076a1a3c5dd06260d1c5bf40b78232227445080f70c5a0de400c8b450b962d4c34285dd016e1064b1c8a63068f27646f540b790ce046431680f706f2))) (q (q (ReplayFast.packedGroup 6 0xfa40e785730aa215b22b9cb7300321c543b882d7106e38743fd880d0f5215ac68a879e83cf0c045b6885b149a328c7f58a5711c6294c51c8c5d05ae2dacbbd8b710ae620dc70e857d2d6a1ffc2ac8b73003222645a2936f16a619dc0f3457396da216c5268c5d16d65dec5b88a5711c6294c51c82d70c862d4c2b98d8f2d6a22645b94573905222647038b728adb2d7c5b7830116da084442d8a4d19463fac52b88e3149630ac4d1842f0caa3f3473c8a2d1b76451c1f383e9025e074447988d717862f14496856d093e405c2b98019168a4054331465587460eec8548b708ae70cc4217827681270b5c21780cb16a6190c4cd8a39133225ac0ee80931b76504c6c7826f8746353c5b840cb81963622049c8290ae60774390855106020b5c108842f142e253c4b5897721ee45bc39690410442428cbac832b1fd604e43858aa509b649bc89a8f5104de024c87e46438dd610fc09c8c8e8c83077483483e72426252c98c463f903638f2209c4130af72c8c2bac0132f89104e57c8413151a225444f8b5300322d145b886750ae9104e57c8b6d113e2d4c00c8b4510fe034455582d7112a2dc47c386751a4214345878a6514ce104c2d38a3914161bb4955859f0d420acc406457596e2227c5a9818516da004c59192cf0dde37d418a8b0f0c4644120b3c16723f63ec40d242a785522b820facfb3166904f6180900c8193009c2cc90470f7e16943398bdd0dda1bd415386a1030a3992019c63300662d7c0ee84d50bba216c5268a531496285462e8ca312a230ac847926b1b664b943208bc3005223bc57c9215128a25844d5872f0922001422f83011306229c9318b72806715ec25390d5166a15d45b884d510ae21745268a531496295462e89a312a2338c5058ecb00661b443ad8753168a2aac5b685d10d3619d43f28ecf25921bbc7a9865b012203240fa8f76806715d45b8885d0dc6129c86a8b35027a030c64d87070e2a17ec5b58033168a15843dc83768aeb04f425385750c1b306c0e245758ea61d6c09e885f14ae238c2ba857ba36e2d4a2bacb6d1556215c371857520f64e222bac89b10fa37e457c41c58bf6019c423413d894e04f43f885750e321c5c0e2413d8f52215c2539173236e21745258c2b0af615845a28019027a2dcc8b891208af745cc54691b716a62db442e8a4b19c630ac5268ca3094e1f5c6328b6b21aa2cd46b48b7300322d142258ac70bf6019c7b2814719722b8444d830315f253d419445758f521fc44468b71236e15847718b4518fe0444b3380e921c63c2a2b0cb7116a631247444033a36e00645b984a700ce1c5438c871700b6441431c862116de448433691ff10ba14fc36b8a4d0ac229146518ae1108e00cc5b8454d94aa282c5258c2b0d451486421845689db221c21794c12cc60c4cb9683dd19ce21ac0658b5309da19d45a2808b0a4213fe6fd8b671c6217ec238956b2cba4ba4a3344ed885e032c5a9906109fe13b45a244ff885e032cb31972d19ce13fc290c08b14be348a27fcb530776198454644ed96e6220c1dd801309e613b40c18dc089db2f6c4858d2114ce282c531896b077613b400083050652365c03d44f3900e2daa276cd2114ba268444383ef1c7e0eec5ed88ff1252405432e849f19e20c1c082434d96e6055c4358af90776004c30884ed069a13cc1a1831489e7004c0ab8af907762dcc276827714e225ac2fb8067275a2b1a276c08b15062af477293f4869b21ac0ab861116e62be42768315069a2b841dd886b0bee17cc0338499179e2d9c1ee888714e225ac4bb93ad140229ec7e88abe89db21ac0ab88c30c222dcc57c83bb09da08fc5b9886b0c221d8c46184ed19aa2f3c22e83dd1022109c1748cc7108a1a649ff87a92b66124e0f4910a85d31b7c4708618847f33545e788c30c224564635845d2e96204421380411db60ba413284930ec653148f9823f109213cc27f96f90bf1124eb4e8f5519ba114c30c445d96ce17da1d4c6891a890d365b9886b06de41ec41a861114de3c6a0abc0cb15f1035e1338e7f19ae2caa065c1190c6a227c5b980cb1ab22b1a065c0cb16be046431a80d719a20d3206bc0cb01ae227c5b9811902ae2d141d48ae1298220d453792cb166a22d40f743a98232032c06b8157168a2d7c1dd889f16e60dbc1898f0d075222d41ac8b6d03de1ef45cf8f61166a298c52e93ff0ba227948538c2b13420f741f6910711060d240218803011a3da45ed860d08c623321d4c0cb16be0d3652088b516d908be6108eba82af47941d48cab2ec9035e06595b3173a298c5af91f70196046445a8b95168a2dac44f8b732b662e7452e8c2b2d6a2db49838e09166a2b1ca7d81ee81970eec44f8b73023218d445a81570422034440b8ef701965ad41178b6d1c122b1a065c75901ae1c54065422f9c1a5e5c5478c110e6906a671890071846304a0abc157116a227c5b98b6d155608bc57093ef035108be41a877683535ad489b4157823222d444f8b7313022b840ab8ac70f2236fc03391f91669055e31a91e5180643fcace96128233004c59140cf80ee2a3a031c045066901767378b3480a75ddc965401380ba018c00980530bba21ac0458b45151a172c33d807715ce27645318d211241018e009805d0bba014c45a8b6d037e022c5a28b0f166a19ec73e401380a6227c5b9857b168a) (ReplayFast.packedGroup 6 0x2f12492c85d149630ac4488b728e671ccc2fb47cda01e1f344748183144a0fbc1f6911f0071248640097ce922f0ee4194490d8dda232c86988ee920b1c749f149018b561bb4465869491f343bc4668a6d25de075c8738faa8aff0ee46a18ff10149018e9e08ea880930124031427999120c242bf827889871c2c26148f187ca310c991906091cb212c3938c4a874f0b5c6468fe707460e9c6a78838863b0c7424848e190fa0e8cab4488d8e2e2a6242bc30711a1211e41f86a9172d210e3558035110520fe5268a4b18ba30ac4788882906b3d4488b4829a5ee245a410ce3f09c5141e31d838086eb0dd468c8ee30d160a0c283481f8be6191a21bc5a710b2557c52a84371bc11f2e0a081868047216c52b88e3149a328c01183b920ae01e46b5884f060a0c1c6258a3d091a11fc09988c9087e24ec16b81e08f93216c52989bb149a328c61b8a150fb612345849739189633e403889fd2edd1e6e95f843c8efb3de427847299dfa01e43948fc08ef337c462545559aee4b9c2f58555090e23bc468830720ad1dde2e688d08ee700b431b80830bfa387c256455194962eb469d830114ae238c5268ca3142a10ec194826f018a01140c483f112650e061c0855089271d6c24947579d3e0db23a8c2650e2a3312399ce1f1d3d1c961898b4d09bb2f9c1d042138776137418082128e070c04915469184ca097c3e580410a5a495c3484565a14a408a2aec5650ab91bae9be8904881b00bc6fb85f30abe1032368ce7508591b261f48b968d474a5447f466187320e841e781688cab2f9c1cc4643a1ce4232320c83710660a142a98bc28beb0d7403e80f086330c64b6745e594c629744bb8c2b110e3cfa2c6cf65159a0e7a2bec69916f23d8a2b9c7a50f423c4c2c694288adb1c6477545518be617dc25196f689c72954505854d2112338211bc0e9046e2f3cb0983a123fe4b3226fd1ad179e17d210fcc910a9a290a0f2c1e50bf612a425094dd179e087c1cc839b2cba27b408884de83cb17ec25484a129ba2f3c10f839b2cba04440f284df8e3255ec01844d790022e5a1bbca4d1346317433a8e890ef20dda22dcb4b170d0cb6240872a859b43fc2fb85f31d3e020c254871917f50ac63af893684df295c4718a4b175a0fa4150843a83cf0cb443841079d6e2c6a065c301149a328c1948a5711c6292c5d692a91a763bcc479804509bd024e1f58c432646339a019c03301962dba019cc1b03ce15643d48093104e2d7c0ee885b006629345b88a15020e2c8c269973b03ba1a1c26b85e509c5041e43e83a321da0cbc6a8872e8067156442d8a5711c6292c6718a4d194628540ee83bb0f920c9c876832f109e0c14183872f00ce04dc903847b090a23cc59185fd121a234403d848108b62c3c019862116a62cd47798bd70c0a0b348aa40cb81262d7c21780cb11522d4c5b886750d121a2c5a2801916e634041378967194625ac4bd899714c62e7484787a92b66235c11b8cab230624b457094c10086279c82d810684df2d7c04988a916e210bc0658b530cea2d1400c8b731a020844a9d8cab2b66079e0498b5f03ba079c87b8a630562328c526887110b609ba158c1dd21da48749ef826f96de22a45b841e796be0e8c1dd8b7111522dbc90e89db0fa221f2049cb5f03ba08445b682d70126079c2a882b116de216c5268a5314ae2854651895111c61f6c90982210ada04e401489ab04de4874820884d0e16136c552849084df08440ee855110b629346518a5711c628543ed8a5312a2484c2b6914304dd15b6217856c85632db4108842f01962d4c37286eb05622dcc2b987a90f7a20a45b8887d074639e463189948ae7169c375855105ae0774108842f0ae604e41db8029135615f44cc8a37087a363c159945c8afb077450b896b1cc241042f28fc08ae739e487b8998856310bc0658b5300322d1433a97c483cf2db416b8b5f0422077421781e7056225b46518a3912a2293441b8e1d10b6428c3d487bd0ab21f045b78b7110fa4dbc44a83a316e639e440183ef02662f12158c1e701262db416b8b5f03ba0ac441c8bab146e11ec2aa8a17192243dc396885b02720edc426870d0e162a945b788f306562344591806700d246bc2fe42b183ba084421787a90f7a15643e08b71056228dc4a7921310fa0e8c2b6c2a30ad90ac616b81dd042210bc41b8e1d0f5215643e082b116de216c52989512426428c6bc856d9cf20cbc0d9812f03fe251c47942b18f5210bc43e936f112a0e8c1598b731cf20cbc40183ef1b8d079e5b682d716be07742178999133626544a7896b192228e4615921310b620dc70e82b116de1ea43de85590f82032c5b88b5310fa22541d18b73065e200c09b93bf1789024e5af8b6d03ba079c049856d1332266c4b58a391b76504c1378e1c8adb2db40f38b5f085e032c0498b5305ae34dc2b6896d147220dc70e87bd16e24dbc44a83eb16e515b65b681e716be084421780cb01262d4c18082d703ba3fac6dd9413074604e45b8887d0f52225441c8bab16e628cc2aa83eb0c8230ac65f8bc483cf0c045b682d716de216c5268a5314ae28546518a3911c63fac0f38b5f03ba450c6208dbb16e20e8c2b68d4f1c3915b609b85510c8600a447789fb0d2e134c2f288f883cf2db45b7885b14ae238c5298a39149a328c39081e70caa3f346dd83eb07ce)) (q (ReplayFast.packedGroup 6 0xc4c42a88a90e3e17f41e7977083b707c402e831302ba215414e805d03b604ac5b88d8902ba0c4c5b98f0d0bee3a7c02e83131e1a056405588ad0bee5bc4adb837322ea0e8c1ee8b5315f22cd47e88a8c83b704ac5b88d8902ba07c40f6805d115a22a45b983130ed231bc17d8f0d13aa17dc0338f652de256dc090837322ea0e8c1ee95b914e229dc4b588e316a6076c6cd8a9d15463f4453c42fb80ba0c4c42a829daa8e1c7a0f6c05d0626215445688a929f618e40f6838100560a742fe871e853b0f343ef825f053a2e0c17d41f180ba45640958b7111520c4c02e8cdf115a36245b98bed1ec607c4b9680d114ea282c6d88af883e304ac5b883131152337c37888ad1b122dcc7b181f082bb0c4c5fa815c83e3140cb96415d80ba04ac5b888a91b122d140f880ab29f61b645b6918316e201740ae82efa3ba2d7a0f8c2ef02562dc445681f115f22d7c2878aaa83e30c64bc981f10a2b00ac1b9450f96e222a45b686f1229e2daa18cc71d063113b6883972c85df0c4caca412b85de04ac9f7835518e60f8c201831309da215438b84531ae113b60e18e8f074255e41e4818682570bbc45b82ef06aa31cc0708b4516e63f945a9867502562fcc17ac3131e1a31acb1a412b86aa31cc201842f16e60c4c198836f166a19142e88f0d0256297443983a31cfe114ca9442ef81c221ac46184ed01c22dcc5a2805d06620bbc6918b530d3e2d14ad99515140a19d45af8e01168a19d46938a67141623b2177c4ed01c221ac02e83131e1a37ec38e82ef19ae143c25191390ac625d436c84cf05ea0e641cd826508a645d217ac417082a0bd2287c05d0be621ac070850f05de335c02e8dfb06263c34311863d0db2133c2fd8f6516ce04841cf841700821e743cc85ac85eb3b6cb3a42ef80ba21ac6fd871d01c20bd428785f30a2a18f400f85fb00ba0c4c78696f12b6e00c495b825f05de1d7c2c682448a2b017443385f28a1f017461386390eba0d6ca7f851485eb017443585af06263c3427680e1095a5ab461394fb0c7231bca7f845d082e105476d80410b66144c424948d0a1e0bd22d7c4ed00ba0c4c78680e1168a1ea476c834514ba30ac2d78ecd261640222d7c3131e1a2dcc18a9107110e215400783dd0f260e822d6c5af0b2913b69f780e109da2d4a284ca7114ea279450592c9155d13b65b98b450d3e19d457c8dcf09d90d16744887107762bd2136cb451dce330c5988af116662a8c5838a091671038645c815680bb260c591805d115a022c5a288950b8a2dca02ec08b01c21b344358d89115a2d149f7826d230601747bf88951ec62d4c59186711e5e2be202ec86b1b1222b4454805d01162d1418985ad07ba10645b98f63068a39bc0468509256d16b6454886b1b1222b404585ad0a1228722d6c05d01160c4c104803f04ca1c941a4850986b62c12281ca731472467c5b6434596722cc45998b1b1112362c583422f845e4b2a136c08b01c21b344358d89115a01745a28dfb0e3a1c6c44a886516e63d8c8b6826d011a30bc1ee8e6f16622bc458d88891e5909b602e808b0626198450e8265041103ae5a9826d1645038644a88ad10d636240708ef51152022c0758b0481c322b4454805d01162d1407086f1112a2dcc2e28dda81c30384316808b1bf631ac38d91ed2c6a0c5c26483450076105c0899434868b21ac6c488950dbd043e38d8793001e0e7a070c0e100ba21ac6c488ad13c222a40458b450de222545b9896d0d3e5cb45388a7513b2282c08786711bb5043e5b98b450d3e043cb4740e19bf601744ea886718d61c6c6af405d81160d640ac8983115222b444a897b13ba218c02e85891ce6446c00f80a906e621f40158d07276502a61e692fd276501764c1808b112a25ec1898cdf130602a4ba9834525d20234045889512f6277443188ad115205641ac8b45062601741ee8a291da60e6c17c93b329b22f44281850901c231c402085310165017602e8b72868b260c054975310d6362444a808b168a2c8c2e58b7306b20c4c1a483dd215656e2070c87d079a536497e93b30b5a14b42818c708153260c4358d89112a022c7b1897b13ba218c59188ad115205641ac83130c9202a41a489d7209e1c54b21874681530c4c070951d068a3b4c17c80a9276527764c1886b1b122254591808b12f622a41ac8ef719a227547b189d7968a443c5a949d59bf631ac38d96352e660c5a4c1c11916e125ee5918b73168a22b42e2496d96ae2bd45a88b55229e2a9a2e2c01316e222a43788d890b962d4c57c8b6d16d61a7c33889d7151a252c390941d1dea1714441494b802636245a985cb0ce2275c5468b7111522db45af8f47229e5d4c555478182fa0fbc21d45fd90aa11c40d4c5f3150e17ea0aec8a916da193c454886b1b1217f443e83cf02ba06a44bd415d90fa536445486f116e621ac6c488ad14de29cc0ae88fd147202acb6988311ec6165c4ed8b5f0f02475428b847b0ad117f645486f106262dcc4358d890c9e324c4b68f6312f629bc53988fd14725b4c2fe8b5f23aa11ec4a545fd90d636244b68f6310f622a464986f106262dcc31e89db16be1e0c90191d5048e105c23d839f0bfa380c795497b8c9e3d8c87d496da01237ec9a5849d261505765398a3914e2285c0ae8080929f0c047be494b8bf6500c9e4899e927f19c45914937876e) (q (ReplayFast.packedGroup 6 0x5ce31a80971ced05c631a8623062a2d1402e8173158d02fe31a8623062a02a47ab812702b22d1442a805d1e1a04ac383825f158e023405f8171112606840b9c173174a0c040ca41a196e601745638e5f15e22e8c598850919cd05ce5b98b71062a01745a28ac7085e05ca0cac5d123e2181a0b9cb53166a0c0474e416b81523d5c42a805d1e1a016c093825f001e00c47188cdf071e3a541328113008215c43ce87930e0e05645a28ac7025617dc43e85fb0c6a18e45b88563062a007c26785950db2228444e886705f22db411d824d0ba23274199415984ca097c07489430082162c8ff961b072e3c32093c0a91eae049c0ac81659e1a016c1d04159824e02a44298bcf0f4e11bc2f9863d27923d9427d41278bee17ec31c8e2d267102a602e80a907260e540b58f0d18d6016c66f812701ae17dc2fd86392671049e054839318d621543838f0d2c262d1402d83dd00ba2b1c2048e3116e6253c59a40a998d602a2059cdc516a502a602e8159032a3c3438d83910152109c06b87a708de4022054c1951e1a0e441c2815901522d141ee8173115622547b18165115622545b9805d110e29d45058a6f134629c44bb896b1e1a0bfc38d8459158e0dbc1b990a902921f8c0338a0103420ca4195828301661e9c3fd8127155d02ce28b80b30cb505960b289eb0c7a06920d0c12502921f8c0338a011eb60cd4339832925de0cac14188f311a202740478a8482e7065478683910e3605640548b4507ba01745b881b70f4e1e943fd80d70f52083401e816502e610745b981a10a9229bc62e85f3093212742e080db068906de0ca8f0d07221c6c0ac80a9168a0f74237853717ee17cc0d0c05d16e62dc41b786350c7a0c5444385e514e229d41a2897714161ea450087a10cea1fec55787e5024d06560ac80a9168a0f7402e8bcf230e503c38381950f3a0e7c0db821516e2068444f841d113a07c433a812b1be508561d1805d158e22ac44a94d916e6157cadc85fb14e2019c4b593aa836f2f3ca0781950f3a0e7c0db94d90abe40220dbc623179e503c0ca879d073e056405481a119ae106c71e948d0c2906560ca940f0e0e461c5e7815901522d141ee805d036e227c20e841b008222545b8889d03e219d40958df30daa24c20f8cb71158e07c403381ec83e32dc43838ac72ce202347188b6d017e18f47c5847b1a3a383c57b41ed84562be20dbc195281e2f3c0ac805d102206840db804102de5894b788ba706e60e1c3d141b7857e3d545e887a28343056402e8811281e1c1c05483dd16e2068409581b70c46109c17441b7968a0c546f985e50cea5a420d0c15716e10656a078707179e056405483dd00ba1fec3cc80d7073e109c20e816f2c4a3c4c1d18b731d3e22a45b888b5168a37cc33a93c682b306542208158832b10245b988ad16e24da40548b451e1a1c6c29b83910f4e1e943fd87a91b8a44ca0acc05d158e1024054840726d22f3ca07839f0e0e097c3c9879d02b259c4718812b017d05665a283dd2de256dc74f803102b2161c2c785690be25be40aec8b90db105666098a8d12e22cd206dc6350e09035e5e3929081533c9c63584df16e2006402e88110cd219b429d812b02ae31ac26f80e90032017436b83430c4608fc1b28c2680bb02a465580a900ba0c4c03f80d706aa0d6c27f80d701520d6c02e80e9082a01048ff8f650429035e06b80a900fe0c4c02e88550032036c8ac863910d2331c3ae802f0fde32cc613840307c653740d040db862602a402e885501b6316490c900881b70174054831310aa056406b80db0e321c5c8b695b72cba17ec02e41598c6a479490c886881b7035c054807f16e20c4c02e885501d245b406d83dd143a071c38f947f18de065415640db815201fc5b8801916be0c54ad9831300ba21543838b732b764ffc50983a30e5611ec2fd80db1691035e02e94fb06b202a406b8c59062603a40db8c6f02b221546be81c723fe04442fe961282b34ba48ff40d78eb21d7c15640a9862602a420c80d706b20564bee834902ba3ee40b481db805605041b3415d968a05745b880a9113a228420c831301ae0d641a4808d00ba5f74a7d889f1e1a3bec17a8453185e56dc18a83a11972007c4c983a30bf617dc23d8863048a073c0ed903d1e021ef434941db90e6298c53389e514163d9c557415d912a02a206bc0a90832228444a815d03b639fc923814121c2035a0edc05d01520c4c0ae8f0d112a1064450889f10aa04ac66f8b6708ba38c42fd8639010e4d2c1048cd70df505760548419113e0174189815d10aa076c0f6963508e240220f6c1ed08a64ba423880da83db0e848e08fb91caa3a6a0edc0a900ba0c4c44a841911420d241ad886708b90576054889d08320c4c0ae834f07e63a3ca1a814105ee061a0aec0a9112a227420c88a100ba0c4c0ae940706b62d9c0ed8e310175076eab181712a1d05760e184dd1d1d04ae31e8518824f1a7c2e8930714ea24e432d865d1416330c37786ed024e3e342a390ea8167174455740a980ba04ac5b8831302ba07c414e8f0d03da2154054837310fa5bc49a485fa815301740ed862302562dc46c4815d03e207b4189829d1e1a133c43188670c7a007c36c8f63115a22a45b994d901524adc04692e9016656dc1368121008217ec3fd852d0ac61652054c8ad11520564054429d80ba) (ReplayFast.packedGroup 6 0x13320aec3011f3905667b28f0a82ab18f49e28c6882572bc42258a7e821f02a45b883150de2220c5378c5d168a043c59b8b39174a377a087c05d02ba2b1a05ec6ed0dde169c20f40a9817a02a46c440bd817a2dc4054c01301522c8a04dcaef013623a40248ef300f6524c05140bf85420fa467540bd8152225405e88ad017e022c5b9805d158e0dbc57c80d9968a407406c40bfa15a02a40458fe4817b02f42ff80bf115a02a40458b4500ba2b1c06d887d0746536444a854516e60fac15a80db07d629c453b896b12ee238c0878b1f14b2347c33e830125521df421d410f94ee238c538897712d60fac33b867101360c049548c1106521e045e18913219102f645688a90152022c02e88950179036e577867115e903661808ce710a21fd46d08a7114de06d44b589a30cba196c026815508d22344495849f122e041206ac853021d02fe3eb80a9115a2254454808b00ba02f45a28b731fc62b1cb318a71164627645b68b450b962d7c57c8b5321222efc3388aab244a3d1a05ecac706023a02054cc6b015204ac05e80d52c2602fc0898bc716e601743fd8dbd158d02a605e8f0d0e360e5c05487a508de2d0c05e8f0d072e1c6c05487a508de06a2054c0bd015217ec2f9813f150d02a63d480bd1e1a0e3463580d5017e02a424e84990942499c06c8ba71db200c414a80db0bee019c9e4816518d222e45fc816102b204720b2c05d158e050c5b888c300322d145a9867503d9036e78680bd071a02fc3fd80a90c6a18f473a80da82b33f74b3540db803e2dc4433886308ae091427540d9817e1e343d480bd01aa1fec02e8ac7005647ac06d81090c6a18f45e38edb16e63d8c3fc88ad110629c45398977147228043708be2817b02fc054816b017a1e3c1ce829b17a2036424e84a110761fe206cc5fb0be6051c54340bd815202fc0b58f0d017a05642fd849d01b200c20acc0a9017e05ac05e93c90c7a056412f8c670061056638d87a508de17ca0a1c8b9024f055c6c440bd815202fc0b5871b18d6035402e81590106050c11b80bd024e1fec5638dbd16e5056605480bf02d6056423785fa82b300ac05480bf02d63c3438d8c6b01aa01743d2972902b20e2c2fb86350c7218f400f8165112a2f1c407881916e213447db8e950292063c0b3416581aa017405480bf02d61c6c2fb863d0c6a31ac3d28159168a3c341c587fb158e2dcc7b1887d02922dc40bb8165031e220c538817114e905965b88b730c7a18d43fd81a5085e2cd40aec1731985049e2198bc681ab02fc054805d18d60354093800f02d5049e31185f3005a1264250846d17e2108206ac0d518d602fc0548127006238c40ae816502d72f3c6d7940e82cb049c018849d2011057602d8f0d0e3614c4ae7412781aa31ac31180a904be17cc718816501b3214c5e7846f2d4d035631180bf01521e2c6db878f23e6503c1ce80db00622e9c76c91f5052a188c2f98e31093211b47b281ef0c36185406c80d50c7e5b5206dc02b1b5502fe02e812704be02fc5e780db0c4605746db80310be61264250846d2cfa10820aecb8d0be5036e09380bf072e0e2c5e7885301523d5c0ac826504be01740ae80db0f3e2e345e985310a6e1b7401880410be618d431c863d017a21f40b586d902ea050c2fd416b96e2007c02e889d02cf219c43182f916da09141268af900c22d4a06dc0bf179e059c23680db0be618e42684167824e099406d80410f2a1ea40ae80bf072e0e2c5e7885301523d5c0ac825f00ba3edc48f8499093a00c40b58b712252059c0c687e282cf2d1405e8167116a17dc44e81430db205d20b3c6350be20c540a4817702ce224c5b9834514c6299c0b8c977141632b4500416b817e2f3c09387951f6e247c23d87a902ba0e5c02e8ac7115622543358b7302d62d7cb318a71142e2794395884b283105ae31e8e1e81b7036c05f8bcf02d611b42fd416b824e1e5405f8bcf10a602a47ab81591f6e247c24c849d02e221ac0b5912882e32dc46c488a9112a1b64b2640db824e1e540ae80bf072e2f3c0548f5702b22d1402e80db115222ac44a87dd0cd61b645b98171123e165424c85c682e312d4b318a7113ca3aec59a40db824e1e543d4815d017e2f3c42980a91eae056402e8b7101b6296c798889316e63d8437e40db96e2019c3d48853168a2b1c79c814302d6163c06d8893167e3854578416b916a227442086d90b29036e25a858f0b0a224c06d8b731d763ab41a2415d824e02fc1cb8bcf10a602a47ab8159168a099402e88ad11422dc445c83150db205ac31e80bd02ba4f240a18175008214dc3cf87a9166a2d040b8415d82ba17ea0b8c5d11ba20cca0aec0bf02ba2f3a0b5c5f302bb22b445b8a5a817f02a47ab812702b2099412f805d1e1a215466f879d02d60e6c09580bf0be617dc1c0934b0ac656dc1a184cf032a335c450845102ba05c20cac0a91eae215402e8f0d0256049c12f80bf07020d0c26785f72b6e5bc466f85f32696158c0b5879d02b209944558895115a1b640d381718b2a05d402040bf81523d5c786812b02d6049c02e88550f3a1c1c0ac8b45158e188c31a8639017e22a444a88ad16e619acb318b6d14e229d41808977120e282c50085d1170902fe31a862316e20c540548f57024e05645a2885500ba3c340b58707158e02fcb38897f085e22845b98171166a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dc4055801d00421444a9d416b80c22db20b3c15909aa00645a280610152188c055881716e23dc479a8e2e82cb0d64058863109e905860ac812718de0efc27c8db482b30564591815901162d14054867100c205845b6812700b22b8457c83150af62dcc83d8c072ea6529a0b0caf902b2049c04586cd168a01645708165163622240b0416582b202a454f8b2302b2022c5a286cd015219c4797416186062a145788077074a30ea0acc06116da055ca7d80a9024e034418a8b0f02c2169c0ac8b7282c3016457080a915f22cd454694c12f55034603080a9024e016457080d115f20c5459a8b0f16be169c0ac8b7311860f9483e8c07052629cc53a8b451472282c11786730cee283425d89f882b301645708019168a22548928b7082af018402c8ae116da055c44a8b711556104c3bf4157824e055a059d24d133101864548b7102c222745b98061056205640598623069902ce093805915c20c540598e5a82b3049c5b98b710c22188c18a805915c22be402a97c882af0164ae441559aca2c4a05ec0b90179036e093831481b309c457b40bd81162d14054812700b22b845b980bd0d3e19c406d8a83164e0f940c28c7501b102f6054808b168a2dcc34f812700b22b840aa96d714e229d44ec8a0b017a37320aacaef164e44346034119830627ba074c6711bc5038675386730cbd036637986ef0ce2443205cc1270156188c64540b380aa29ba054c12716a50086030802116da02a4059812715562d4c57c805915c20e947f38e7912f22a32059c0a9024e01845b68b5300b22b844cc8997133625ac51c81fb0de254ec02a8ef501722dc2054c06116da2aac57c805915c25d3c0548b7308263f2c02c955081532aac57c8ac700b22b840308b6d024e2d4c8d0805915c20c244ca82171856022c8314061824e0164570889d20f5016607088b700b101760a18b5280b301640a18b6d166a2d4c0a1816516e2038445080a900b22dcc18a972d14de317476580d914e20174563916301661a240308675168a03a40f2806702322a341b0863d1d1504664f2897712d60c0406180971e960ccc19b832b11e611942ea81ab11a103a60b28b71015201640a180e111422dcc18a972d14de31748b180d914e225dc074805d158e0c044ed87ef1556241c0aa85d50ba62a3404b88f3066e07dc4684061828605945b880a900b203844508b73062a5cb45378c5d01b229c44bb805d158e0f749b493cb00c22d148ff8393072a0e2442a8eb50fde055454640b3828605945b880a900b203844508b73062a5cb45378c5d01b229d450586451b463aac8ac8b1080c3050c0b28b710152016407088a116e60c54b968a6f18ba036453a8a0b00c2017456380b31d4a19d473b8e871b0e2c42074c06115f203a4087c119164503a60a1806100b202a40ab863d02ca2be445b88a116e6043c07481a32b3a597c2fd815922410596030916482af0184895814300c20164054886b15f20d7c27b88b71142080424a40e180c22be206cc0130152022c59280d9163901fe0de828a80c302a4070801316e222a43788d8900c2022c5a2807f0e4201645b58315129503860308b2281134134129406180fe02a45b580890de22db495e815716e60384044816502ae2dcc00c80e116a6016459a805d0c72565c44a806082cb006402c80a90de22cd458788df2f89055e0708b5300b20c5403f80a916d602245b687ab0de22cd402e8ac707d65cb458a84fd14e62a345558a392ea6358458740e1885e049a044c42f11522dc40ab80a916d601fc4548b710f66016402e8ac7062a22745b983eb07764ffa03fc42f00fe2dcc5af889d082501860308b7080ff10bc02e8059015221fc0448b711b1222a403f80e11d02017485f40e180b22cd402e8ac7085e02245b88d8900b20fac45495b914e628e4538897716da4f2c05486f116be2a345a9915901a207ea044c05d158e0fac217808914e229dc4b588e30425022602e805901521cd4b3188b5062901660708059113a2dcc02e8165115202245964165916e01620b0c8a91305016602c8af902c202a437880e1266105860448b5e80b302a4378808902c2188c314862d011622b45b896050c8e004c02c4161915a2dc40098b231172022445080a90fde02cc5a2815501d202a402e816102ca211466386cb08860f1c12b93690731059602e834282c301745e78d130c3611b42f940b381521bc45b895b3016503860b080ab16e2188c07088b7056222741a640e182c202ac5b8808901c202a4ad986f103462d140b288a1016702cc5b94165811202a40b080ab16e2017456383012b66188c57c83bb1bad038605580e116e10586591808b168a02a404489db00ba2b1c2e5801316e2362445486f102c22d845aa8b75060219c446789c7125e2a3c51a8c3f0c62565cb698d8d1ac905860098b711b1222b405488a90de2022c5a2808916a62be44a5869f2159022604481650233004c86540d9964e3a9458f408982c2022408c8d888113059c06c816100ba05ac454889d16e20224591416b81162c120b3c16102ce16244c141679df2036402e836481b3058406c86310672227c45a8e57037d03660b38161115a2be40458b4500ba2b1c1b78b2316a619c42bd8b730d3e03620b3c1611305059659181618c4643fcace862302c256dc2fb41618c46304c30d858f22b2) (ReplayFast.packedGroup 6 0x3b8c1258b3c8157004c189809910aa00f44ed8019007e106439282c12a1e37bc4519605114e0af4a038261168a066c1b689d31d26216c2388b5f049a29340718d750ba2271c18f80be81330c4c00c8419013202ccaa180aa81a3276c42d8a4d11fa1e0c556921d16c102ce7dc80b30ca9026601e8419062600641a7809904063ee406882f7133e076c08e40d19f4a228c01e8019168a2dc4ad9834514c6324405cc85b013d0266009831308320d3c01e8019168a08240e1809907420bdc4518b6f10b6293462e8b7112d22d4a01ec419062602e41a7803d1d1e415415e820901720c4c20c834f007a3a3c82a82bd1da209ac017802b0512036c5b88fa52f0e034206dc31308320d3c104936d06f61c5c75e8041102a543c2c38848807b0c4c20c80b9069e00f40e182bd071e3ee201ec03d07462dc4068c01314462dba01ec31308320e840a080b9069e2dc400c87f101a2036c06e82091c7a00340dd809925761d3c01e861d0c3213a426640dd914a2dc405c80d102821fc445180fd07460c4c20c8349069e006401f803b07e60b1415b811d2a1e1a6477880dd0ea613340098019168a0db46da8eb310e6318452e80f716510376424874f0ac603742df84e70c3503762b18f4d0b7d036e451831308320d3c06d8209058a37bca8740db862610641d0834f00321c640dd809902da4aec3a440d1802605043f888a301fa0e8c189841906920d3c528936d06ae3e94111874f07b611ec06880db0926192c22e40db80322d1443f8eb315d221cc5318a5d13b226842f38f6f0cb9034671e86192a1e18742748815199102e620c8313003202e426e8398817302a420c8313003202cc160950f0172228c15d8dee8173004c1898019083202a405982c1057a02e41cd8e510746543c34c808d16e221fc46386f70d8e25fc5b785f715d221745268a4b18ba338c4398607020d02fe42d8a4d18ba352c43940bd80260db205cc3130152114c38b885481673ee4135802b02d102aeabc809881530c4c5fa409f80262dba04cc3990f960e82045cbcf1f3101ce3d086910f3d01be03e967080c31a6402ed73716e501666fd8313004259c4b09811300b2493c30c4059a3f21b7a010c313038e5ac41a7401d811e2332009c013116e007400c8b73028601745a9809f00de050c02e801d00b200645b9808b16a6027c17884430152004c4568b7100c213545708021013229bcb8e8073016243a202ec01d00ba0c545a98019002622b45b88b7300c210bc02c8ae101320ec45028a3514de031cb8e80ab16da368c8c485a716be1ef4344827d17fd02ae02c827b01ba0d048d4405d80ba004c00e88ad16e200645b9805915c202a4b96809914dd027e00e801916e61b8c0458059013d02a600e801916e61b8c04580590d320c54178809f9d6258aa04dca1519464f6c5368ff11a6a075c5d9401d80ba2d14030801300b22b8400e8b730d3e22b445b8b710cea444c5b6406180c2043c0094061961e0074010801306be0802010c01300b21b0200ec8a100272be40098b35003a2b1c02c8ae1013625dc1ef93cb151a00845b9806100262db40ab83630af60804068409b80422dcc02c80a915c20e9400c8b4514c63094be24021803a2b1c02c8ae107be004c0938ffb0026049c18a801300c2026c59c801d158e01647198977244e2b847e2808d00420e944b58e2303ae077c1ef83290092019c4dc80a902ae049c78b83d714ee30441b188e320b623a469982a321923d440bb9753122603c458384850022139204dc021003a2b1c02c8ae1074a25ac71181d712ee38cc91380a902ae084404d40218042007456380a900b22b841d283df02ae08440098e33024e2cccac5809e80430074563805915c202ac78b802114e102ae00980da8043007456380591c6625dc91381f312d602ac57083a507be055c00981271e2e0f5c53b802111c64b72055c01d158e02a402c8ae1074a0f7c0ab82111c662a7c04fccfb14de36844be837d0362026e67d8a7711c60e941518a7113ca11d404e809f097900863ac805915c20d8c6f4823c8027026c00980610152049c0458b2300422c145a286710c620ce42bd914c81372be4009802101520074563805915c20f7c3118e3301562dc402a8c5316e600645a286750456019c71840138026007456380b315f2016457083df00322d1403080a9112a2dc433a8b6d0a1a2aaa009c05915c202cc00c8b4510fe17fc00e8e33158e02a48568b710026283c33a8c2514c629a44b5897711c602e48b38aef065202fc04d40b981520164059887f215a2dc45078019168a309453488e314c625dc4b587630c5a00747198ac715c2305c57c8329039e0f7c98c8d631eb2019c0f9808d059617e46368c1c8167049c02c8ae120f602cc03081270ec63ac2059c059024e2b8483d922500b2049c00e8b730152022c5a2869f0a510076093805915c20564059862d19a241ec2ba801c816705640108159003a02a42ee808b168a19c40098b7100c216240598631200a1a647a340b3803a004c5b881590b120d64030889501790076591801d02d60184054805915c22be420983a501722a340c280b329f6059c58740b3816639e205cc15900c231bc0b081650ed100760ac8061024e01645b994c1003a31bc77a835b02c202e43b4401d80c2049c02c8ae12bbe26644cb896b00aa)) (q (ReplayFast.packedGroup 6 0x2a446a38a8e89d313a45b644eb96aa204c5a844e996d64c245af44e795ee0c6439544e18fe6137e01885f7028e21f226ed0071a1a13846da44bd94920dfc56c40b398aa12f40598c45110e221434c829304565ad2059c0b3110d135e7158bfd0739134643e83730fba04441c9858b045e4da44a440b398aa1a6405944cd888e46e459b413f86e642a42ef40b390fa0a2c149873506e642a4117813f016656e225ec87f02d5125e11f8292892b1e1c3c188070a49124e11587a4890b044423a8f3b04f911d6117871b0f3d10160c8840488e708fc9b4446f8d0e1a0c4c444698d0644442f743978e2a1e941cb885488bb099440d87a088a74e3c441901711090f1e38a819d07b24da422983c72451114e0ce84510456537403e803088a35ca402082570525110e4028f0888674e3c7618f091105109e34c8292883f107c3cf44218f3e1f5420fc22b006110761aa82ab06ed106e4418a1f0dd9104e2ce88031b9627d216cc80505b101f60888eef029201f4205c22f1c55101e3f8819707921482202c0af0c5e306214dc19114d602bc14d8e3902e90fce00d875b28010fa642c8a4d14a6292c62e8a39185621c41318833271e09fc5e043e3a1520a4c1158c4487b7044414543d9847e0f5e126829282a3546404191f882670f7442c8a551416292c6158a531472169c21782811b52336c0bb813302a2115c1658bdd106e1f043df880510690a0635586a9110220dc14091cf1cc60b021dfc1110fc5087e5258c2b0d3e19d410f43b184560a4a1cac3d30ec10e4e0888e2a87234c5c35288590b4e46245278a53149628e4671934120ba053c7bd912d21b50e2e2e893071c7e2f6499990d7183d0e1e5b687ad16e10bf604f941b05fa129c3ad874b039e019c42e8a4d19460cac17f885485fb0bf42b6941b0e2e5bc4632887d07461d6c253874f039e019c6b5809e85fb438c17e8385a36e027c4c88b7285fb04345b8809f16d62db43d691b70ac10b269b4839a82c7475c26685c10082058c30b41c386260e8408b827d0082070c10382fd05910df6313875b0556186c0d38e7b2c690dee23091b70c3e47e468290ff0c2a51f426685b50e090de636291b70c3e47e42f990ff1992431cb7c437784fa0a2a1b6ce3f18110da608b825705150d9e239912e86cb1a6414540139422004ca794363942258d4528951086c30e94570435f9b6a5cac803435b89361d840cb85f486b31d54155c7191c850226155808886ab1c5c2508746869b18946fd80b12add0d162a29051048e53641cc43438f621ebc47740a99eca17ec25080a904f90d0628b82928677098411e804086730a4cb6f8e2a866b40dc714975705150cce31d8c96864b3ee46f7828a85df0bbc5b6431f97c21eac548818516ad0c6657e8d4d15f50c566aa8b26814315bc2e884bf1366246405091010cb90bee2d388cb0fd21ffc6b042338f621ebc0c182331786135a0bec86114aa282c66d817d0b4e232c0868ff914ae238c5258ce314a628e443f8ecf0976082c50d880d05664dba08cc5a70232557a17ccf830c4231aca6c851507010bc63a3874d0eb627b2176c6f5278219dc988411982321bd2174c5a70de63fe408c42e5813a2332053c0a700810b8e2e88a4d06ee1ee4a8a42e199c630ac2e486a51aee31e45ec8e3f11b90b7e4198553106d0b1e8eb846084471a6c11142c1864a0b7a15fc3051cd50aee35282e4856f2134552421588060852039c90500e50ad632786de8017193c00540098c9e00220c3c64f030d0476327811c8247193c09142b18c9e1502156c64f0a790a8e3278542823f193c08f429d8c9e1b62149c66716890a2e3348b4485135c245a2427dac262d1213dcc85168909c629a8b448217042c5a2411182222d1208bc117168909b62978b4484c31b3c5a242578d862d12126c6bf1689092e35e8b44847f14e45a2423d8d962d1211bc52b168908be29d8b44845714cc5a242238ce20de20fcc3fb03f1085e794833a842b0d4c810421386261bea106c4970b8d0406319810084031d541bd41fb9d8e1dea0fbc75b0edd07ce8eb95a683e3102c68841ef8c763cda0f6c3131699079638c919283b71d6c17641c38e320f620dfc40505c506f613386908353530c65881a8836f19bc5a241b58b2250a441282c7069d06c630e858509de13320d4c0b106ae0d2a0d3c7170e3258d20d2c0b1105d068e0c286f325c210fa037d09d00dd004e00987568343004c600419b8026592a0cac0132b31063e00994e2831b004c45f417380262d620b8c01315fd05ae00988c482d3004c5bb416780260da20b2c01316f9058600988bc82b3004c46041578026192a0a6c0131675050e009864c824f004c549411380261db2087c0130ec9041e0098b6481ef004c3b340e380261daa06ed3bf1c7e23ea00cc8971146053400c8b4500262d4c5b78b7101b719d469740bf85522b72059c5f70bf6188498540ab820a197a04ccfb315e100f601e84190626006404c803b01560d3c1f982bd07320e844cf8141023902ae04c803f007a106400c8725057a0b04130950f0d3202acb1a80b11bf6183c363847113b6027c40f8a61007a0c4c54a8b5b195e2c0445293cf2c0a3a4a055c01316de004c04c803d003200fc20c87250582543c6f788a32c0a229c37b8699011a0c4c05595fb073625fc1d185f705c2) (ReplayFast.packedGroup 6 0x59e015838082c72eb4615810f003a18cc2f985f709323d94715828b047e1a6412b804102c63c6c2ba416388622f3c7aa410f803a18cc05a91b7090102d62f980538bee3d942a4401d915e027c1288163003a47e430f85f300a642a438a87d721fe12a40a38031051a1e947d782ac80a7019c00f816710b6293465180b50746051ca0194c5021e42648a3832f06025b745dd401d82c6094442e8a4d1496328c5d68ce3003a42a41d1805316062a5c58c8b8115a22cfc79f8ff1012e0c042c48337200213d40d988cc80a70e8c3eb871510ba292c6158a4d12fa014c71996c52a124b2c3fd94ef15b1014e42e8a5711c6292c6158052803b217452a89231496338c5d68a4d1946285412886e3003a14845818b69152e2e045688b3f0aea3cfc3ed86b10b12025c1f394d911f6350c2a288ee8a430e8c42e8a5711c6292c5d68c2b00a65b142578519259601345788abf004e00943df855080a70e8ca6c8545009a014c8cd404d82fe4b2c2c38c8902f22bc200ec85d1496338c5d68c2b149a268c6518a1502c61dc4128886b06e621f409287a90a42013400e96c48a4321745258ce3175a294c51c8a4d194628545818b69152e2c645c08ad1167e3cfc3ed86b10b120f9c919880d05d7168c8df401d824a1b8c2ee801d009a52f42fb8701029203f48cd85d1260e1abc5ec865d0886152c4e48696809b3d6c0bf92cb0b0e31f44428af1157e1ad422187db1a76023c1f8401d824a019c7b28eef2de2116400e83dd297a0e6c17f832906560a0c8cd85d1260e1abc96d8b8f17b2110ca68870d119a2f0c026854a803b3d6c0bf92cb0b0e31f44428abf0d6a110c977801d1a75058e12882eb0a4247e430f80670be612a40b183a329b238cc8a3416384a20bac29091f91eca058cb628e3304a214848fc806718861cd42a0cb032f1a2baa0b1c61f0be612a487f8949179e20447aa81628a4321745258c2b0a810bae128885b149a285424091f90c3e019c2f9851508f621f41d1914706022eec56482eb1e3114566498fa28903216c5258c2b09022da45bd8ad1167e1c241808fb28903148428a8af084a3120442e8a4b18562eb412885b521521c543eb84310aea3c6ca8486990ff60a2c3d08141051a0f522dac48110ba292c5d68c2b0b6a10c42ba8f1b0d320a2c2dfc2930b773d942dd45b584a2120442e8a4b175a30ac1b984bd0aea3c6c34c828b027e0a4a25ec393022244e41dcd53105150946240885d149a25f45258251074610c4b62851101fa12f4b628c2b175a15d428c91b9077116ce0a381410a9217ea128c2510902007c0b3887d0a0631943f685111eca04446d585fb2d8a1bdc250873f0e8a0a4c29f803f1a0e09144308a4b18562eb42ba851923721152288c28b0a9254c2128c48110b6292c6158bad04a210c4b6285750a3246e41dc8b368863140ca6c425190b6292c5d68c2b090221f43d482512d8a15d428c9019237210c459b4481a3f2092c209cf650515094628187f304e61ea41b7885b14962eb46158a4d11fa094457b8b0315e22bb457e8ab915f641dc3848d7503ae2b3c209843108530224602425190b6292c61582510a222cfa128c85b14962eb41288abb15022c6404b955284a3216c5258bad0772140c3f9828f04e6324c3d4825108620f7455884d705fe3d94ab484290bed10c642d8a4b175a12041dcca8f15922dec04b89f684a3216c5258c2b14a628e424094bd08620ee441988391c321ffc2d1825115a1120642d8a4b175a30ac5268a151eb63cfc78c8709110a32248dc84811aea202451f8a9103ae02522d7cb5d07ca2b72286c57b0a1a17da2d6c6af2dad16760488ce88b1b2e041f28ae48b17508c5b94179887205e421d417f950a4b2c54b417982f205fa2c4c8611496338c56d8b19167e12ec3568eb88b0f2e049658b3882572ae457a885d1b2a04aa2c2cb6315ca2dd45488acb16720c243848dac8aeb2c0c54b857515a115ee19a85f68aeb2bac6ab8b3e874f2be45b68b5315c22aac1d38a8c8adf4c1c441869f1661152671590370515151e34f8b5080c3018430c454384b626dc0fd81868a7714ec0b5454196e614f628a851115e114ee3f3887c866b0ce419a85f28a731a6c34f8b3e8a6b2184299ca4b18563f8cb6b420d8ac60832297cc430a5314a457d8af123be2bf2295d6b5260d14a62948b3716724dec56c45298d5e4b2c83096c723be2b92292d6b507af4c1c59a427184e20f5a290c861149630ac28a85108a3339a457245158d5e5832288cb37157e2ce4287c3eb2371109e62a92cb16610af621396d6816b17cc43e930b08da02d2109c21320aa106474782bd1da11436115833888531bdc89c829281ab035442a436b845638aa1a5c6d506d62fdc71e94de85733b6ca63416f840628a41a5823b02de0ae4214450982be4e920bfc17f2621140e27f8f651c560a2c2af953089ff17dc2fd86f70abe0a4a27ec8b3013e22c443f87a910fa065427e83a3188a2b8c5b084a920bd13f65aa809f16ea216c5258c2b016629344be8ca30f7e1f0443f87a910fa06541d18ae31c4648d418184fd22f6075c7d4895702522eba27ec30310b6451c52583af1856236c76091d1246a23ea27dcb1115f621fc5aa816b104e1f3227cc74d039e35aa024c04900f513de3508b9689eb0f9c36440cb94ae238c47480ca89df))) (q (q (ReplayFast.packedGroup 6 0x51f42f98067005e025402e8cf70c290256004801d23f2187c682947d005e17cc033820d0e0a017634c805d02e22dcc5708303074a0f946408328805f47e47b2861f0be600bc6fd820d08e24d2c382802d23ae500c090871e803b002400e863308ce17dc2f98499005e0254570819b02e22dcc0a68303074a0f9406a80831d3e006c1ab810103c605ba06ac0671eca0ca44b38c2b25960d9444340958012007401786330be612642fb846716e602540418e9f020203541b98ba70e3a097404285730399035600e8633001200bc0c98b72812b17dc0338095021e047204ac5f71eca0a2c024c6992e6d00be31985f30932128c2fb91b708ce536443e803b04ce020c74f816309c200bc2a18299052a16c412682930e0a0d9c07380e50a265b3407b403b8be6126425181b31eca058a00ec09f003a002401d8637190e544c16685f314223a7c041873f0e861cdc0c79519039a0a3443e403b807601245b9804d90ba292c61581792dae2204702404990ba292c615844d003a012438a803b0a0642a43eb96d70d320a2c0a08031051a5bfc3d04049a9ce00ee00e803b0c6e12ba01dc009003a00ec02487d721520f34a6c83cf0952546404a85fa8093310c2928b72807710c4854887d0a220444632401d803a18dca8985f3010644e401d8339009a2e9c1b98e4f07aa0a341f3403b803a18dc2f9913908f6544c01d804917ca387c27a404996e65ad4621930716723c84599403b803a18dc2f98009227214647158699049a00bca6c887b093a13fcb5e8b72805f21f42f081ec803b00bc00e8859149630ac024803b1c9e03542fd949902fe21ec5c640d5805e00ec7278147279212b406a403b803a00bc0248859149630ac1b9802d005604fc03385fb0bee5264380800d0292048c01d8269267205fe3fd8b7302f34c1c4428af107ca2b6209fc01d005e012442c8a4b18562dcc2d6811d94922bc4bc68ad881ab2dcc01780d5003a0124087c859149630ac2d640d594922bc456c83a52ad1012602480b51c9e0f545d3828d07ce17eca988412816b051c0a085fb227238aa024c049227204fc1dc404986720a4c37b85f6805f0074017836f0ee221645258ce3185629344d18ca30012012443e83a329b20f3c2a28b731c0a02d40338f652792500c0908043012a17cc2b180d528fa0104382856b0d3238fc57c8bdb138233a459a40d58ee2052c194884f166a338c61586af260e31e45b68e3f0886270467440958e021bfc37b8094816b002400e802f009221f45b983cf0bf6535c89c922f10b2292c615831319c602d43019670816b0e3c99c87fb07ad025643e83cf29b23d942f88c23024231c42968041082e05d2024c01d00120c4c42c8a4b18561f7c5d38bd10fba01247b281090bf6526489c846d16e602546d5878f04ca1bfc37b9674812b4ce49c8839880930c4c77780d4805f10c425e8372803b21645258ce31856293400e80b519ca012200ec01d005e013642c8a4b185614a45b9402f8dee16fc288401d90b2295c4718a4b19c630ac52680090626007443e86ff0862012423d802f0bf5012650a96072a0a1abc98392db1d76174471f8d811c9a435c25c907f012a13ba017c87d29b215141e783a31eca17c49e4940318e200bc151401d9926002443d801c805f00fc2b58fb907ba161c0bf804d02f22c0a00ec313003a00bc2b385fb1eca500c7a4401d862600c4147839f03da07ec7b29499023a09c2004c899115e012400e810f04b6002404f425ba12a435424c8e9f01063e0c018863704ce2e9c38e825d0f4a1e847d782ad04960a2c78995ea8013007408790950092435424c8e9f01063e0c31b825b0af60024240425b80622f3ca6c825b0a860e6412588110a7e0a4a087c09f16e6012400e8637236e043c1338e332a26019c04184b106e5099e1998be529b5043e00e8637021e064e297857a821f012400e86372a260ccc2f9808329b2138424c887d051e2f3c74f885d0856150c525803f185638a40874049915e027c00e8637009242547fe808306c20dcc5d382671c9e0f5414683e7190e1c543d28faf055a1704125870503260a2a1f3d13926961e921b0c01d0092425403383611c6615041f38361803a01247fe847b0c6e12bc5b9885b149a292c50a8c2b13b61cd42739797297a0fac9848ac480932dcc00e863706c2012425790a91c9e1f5c38a8c870c6e544c26f8e9f04ba1e843fd971e80930d8400e80c30dc6177442d8a4b14ae2eb4471840d16062b4418085212d8a2bac69d83a51a66451c09784f1296a0122290c6370ee60dcc1d191e2881b216c5258bad185629341b0801d0c6e030c20696c51e36221434c851925961ad455f827915b1146689d8292881b1dcc133c37329b218dc3998267081913fe11584ff09eb48bc74f4361803a18dc1b08b73095e15ec621853c895f17cc16684a90e7e536a1b0c85b149630ac5b9801d0c6e14f42f99139021f0a4c34c960c803b22bc04f801d0c66043c8fc80671eca12040d98e3315f20d848a34481a1c6435424c847b1f06572c0b183e7ad8a2f320b1d4d9179e13848e4887c821f00748db8b7310b6292c0b18a5711c62eb46158a4d19462854087801d0c661b8c12896c50a3212bca84817f25962bc455f8ad90fb64dbc1d28d350aa109462fb81b39eca06cc0a383cd28060e020d9c3731dde) (ReplayFast.packedGroup 6 0x175448589b1119a12fc97781d71e9601ec09a832681bb00242ee886b19ce03744e589f31202151481d94d902ee061429d83bf14f502260b587d1011221f2070c00916a5022607194d880931a6414581110a765364251857c80432dcc04f80090042012404c8925011103668c184b710a9026634f86e715ea2d4456e80b5074a216c5268a4b14ae25f461588e306fe419421d81030cb24c848608f928093008404c80090bba21ac053869901b201240938171020e2b840b98185074a463c4cc899d12d6282c69a8e2303be40fa024c0990042012405340d9a12a3ff489c833881132bd402cd01315b900865b9809f00b200240b587d10042026404486251fc6327c3fd89050e650226004805902d61f44413877100420dbc04c886b10ba29345258a551946268c6158a0b011238fc4438883220e0f743fd887d074653642a280e7179e010c5a980e505ea0d3c1a480bd045a089c20d88490cee165c2b186f30bf6036495f806725de35ac0ef88d711de24b447d81050af20382072c85d149630aca6880f701ca29fc9d88a7a81cb217452b88e314aa282c5258c2b149a28540a980e515720c04627956903be11ec477900f123503960a98185223e03745ed88ef2182077c9e18d7480b3027c621809900b218940728dfb200e55b45c540e58112598a02cc0890012008442e8a4b14aa30ac505888707ba2d4c0728dfb00b203bc7b2816d056a15ac0768aed16222a041b68d7f195e06144e58673267503b642e8a5514163fe46fd831301d903be18983a103963b847dc803f0569016604c80090042022442e8a4b1856221c1ee8b5301ca37ec1898a5514162c3c7fc805901db002442e8a4b1856220c5af8707110e0f7452b88e314aa282c52689a3142a21ac2fd847b08e24dac395871f03ae077c27d877503964cdc070405986263d9402c83a103963ee2072c85d14aa292c6158883110e38fc5058a4d142a26d4a6880f7100e3fe453680e514fe2ae40a983fd17890396673836d14f6054c477408980123f8c010405986263d9401f8f5526e60f3c611861c80432dcc0048099014e098419d80590042027a02cc26502d60ae43e8822b29b500860048099014e08f434c885d149630ac01085f70bf6183c89c839302d61f9ca6b80592cc500860048099014e1a6442e8a4b18562d4c0108ffd010614eca6c849d06be598a010c067014e1a6442e8a4b1856221c1ee8a4d19460cec14f823d0bfe3d942a48e2b0be6145c307802129a24bbc0444021862637eca9e802108ee004a044c85d149630ac4da808915da339c55d408990ba292c6158883100e1c2452a8923110e282c52688fd194628541b785dd10d629b40728ab906020ff4470808924fd03969df8ce701ba23fc53d89f3121a245465785a10afe1a52053c51905160a4c31285ba81332dcc04f80a70132002442e8a4b1856109c49280b58b5e2bd2053c0b5014e2dca05ac09900ba00243e8887d1c9e02d41ea8e37051a0a5c1f385fb0be60ce40ab822f01da03bc74f871d179620f412295c8814f027c00480990af6055c02e885d149630ac05385fb22720af2053c0090af617c404187e72dae57dc18188e08133017400480990fa221f4a6c83cf013e038c14e8b7310ba292c61580e3084e15bc1ee87fb1eae039c5e780e50bee17ec0ab91390ac64ce4132838f099e59c42ca80a681cb3d5c74f80e481cf1c6c298879e81cb055c7cf8f652792308c2f981752272158c99c82651e1d038e1158e2b01ab121408b8eda8133027c5b9800910ba292c6158a4d142a038c2b784271102039c2fb85fb02ae11ec06180990662039443e83a316be276c27980d50e5e0c8c0fa40e588f61ea419e8b5e8133002442e8a4b1856109c2b78881149a28544da94d10e121cbc78c87a910fa0e8c07283231f6602646738abe81ef142c58540e7801221745258c2b01c6109c2b7888100ce039c06180830a760e8c072833109e60352073c067001221745258c2b01c6109c1ee856f11020acc52b88e314aa282c52689a3194628541b7886b02ae3d942f9847b01ce0c4c1cd83a329b20f3c2a2849d2806010c5af89db09e61cbc39581df09f60ca43ba884f1ed1039e42e8a551246292c61584270ade22041598a0b175a293465195f5025628044da92e706da142c7fc88071a1623bc33b8bb081c7002442e8a4b00ba01843f3853b29b2039c2fb85fb02ae44e42a494d70ac60a4c1c4838d022e09f434c8def1fba5b2407b92d701c6212207bc3571451039e00480610a760e8c03380950186039c89c85490526045c34c8def008215ac072833101ab21745258ce3185629346518e3f0652213c1838b3517b20352073cb532b02217452a8a0b1496338c6158a4d194628545af8b3515f2327c71f84f30f6a2c3c5cb956916d60c1c47c40e590ba292c6718c2b149a328c4da8c7d193e38fc4038329109e0c041838ab9157e0fbc06ace250c0d02560ab8f650a9217ca030c1110a9217ec2f9808302ad01760b5800991320022017c5fb0942007639c9108801322bc004801d005e02c430f85f3171611b45088d05128201048fc8e9f040e5d0c20a9005035201840cd402f803a47e4033861f0be600246828f6528fa00bc8db90ff09520834508870519be1a648eb805d013e5af42828b0280bb10544a4402f803a47e4004861f1a0a)) (q (ReplayFast.packedGroup 6 0x18ec0338213158e2cd49ad8a8c80b3008405e802100560384041885d149a328c44b887d0746536422d84a90bf623840e280670602044c27c8ac70e2e1c6420c95b726d9014e086805900a5020e58787a9112e043442e8a551416294c51c8a4d16da2dac2d38d611242557c3ff82d505d2020c350851d0ce6156c47f843708f611f40444053821a1a6c9648ecf00a62db205ec7150fae21f41d194d9095217ec03384f880572be401580bd16e6002429a40c9839e384a05ec85b16e600ac02eca4b185629344be8ae12982279c83080fd06c900ae010805d0fc200ac25387530c1902d6621856e80572dcc070802b0d3e0024010805d016a1f84587885d1496295452b8c2b1416238c44393bf110638fc13b8ff907ba1fec1898dfb19be1c5c0d38fa709e60d7c1a780bd151a08b40a98937034502d63f0885d1496338c615853916e62c3c59a93bf0ade21f42e890d721de38fca6c88ff095201144704089aad2011618288568057008402e87e110fa0e8ca6c84a911c217ec18080671ad613e442e81cf0e2e1c64525819906ee30ac3aa86990026598c5684021813e2d7c57c8089001200ac010810d0bba03743b8801910b629345298a4b14aa328c4be8a3919c6282c5a980e506060e940648a3b245a0ca43868b6d2a7602d40818ff1008a279c54692c907ba54dc59a40e580562b8206ec9db16a6216c5268ae101930e948218303021a177465189c7245a34c419485d90bae075c80a88d3121e039442d8963074a295452b8a0b11c6416c16d843b07c223fc34e864281132be40158e330012008408685dd01ba1dc442d8a4d14ae328c4be88e3245a2d4c04489c70bb2175c0648ae081131c2c5708ac709065d3c1d280c311d2022206ec02b1c660024010810d0bba276c06e887510b62934651810d0bae17642ee8a5711c62b841d28d310652075c469890f01ca34cc56340e583062c5a06ecadd16aa2b0c26283a5228e313c42d81d7149a292c52b897d138e400c5d688e313ce176446482751a6603fc48480c52ab902d6385921511aa24244ae80b5175d03261d28d31228e075c80a88c912b224245d786590cae32bc8e140b59f4203248e14099874a21745268a4b14aa09bc0658ca312fa0c2c8018bad141616641948d3b008a093a044c9e702060572041cd3f0dea1bcc33b8082805700ac04f4083978613da015c0210056020c17c808881172f1c30a84c7011502267c194d90daa188444b810d09c20ac41a58bcf0932131c6fe408396be2be4004802b0042225c086808901320d340418b0e8133189463587328107216c5268a1514aa282c5298a391922276c5a98b6d01062dac56387ab17320c0417d81190ca2271a044cb0f0012008444b802b01ba02d427480890916026205ac4191bf60c4c63582f51e1a3e9c1a780bd040a0d8c71e83bd2a1d026642d8a551416294c51c8c91021a2d4c2d380b50d321a8434e80992a1d0376010889700122c3c0868b6d16a62b1c42d8a4d194628543ed885b14ae238c52a8a0b14a628e46d88a8d0d421a740c289bd1bea30540648677178902d665a87ab05f502663fd80df106e0c7c176402b813e00ac59a405b83ae4daa003cb391666285483a8b372a0a271c9e69003063a17640eb800680572d7c010800910ba293450a808900b600ac5a9810d1496338c964808d0ba229545058a531472268c65184d506de41fc04c80b5062610641a7808723063c3476982090086141c10885d10c0a2be47bb8a8d00b21f6c33186b10192553a05ac10d0ba22b1ca0c863b04cd0266010810d0ba22174526907f112e28545258ce32592023452a8a0b0bba276c4e382ff06020c1c563841910aa0d3c0e3871f08b223244d2831d0e56139c02c88da811303d4010405b80b6027a041c7bf1ab9016e57c80090042225c0158b53166a2db4587810d10b6295450580591496338c9648ecf14a628e40294059830619dc67f4053821a3fe466d817d0976082c0a7823280570084086817b01c100865b9809f15f2310c004802b0042026444880588043016c01080530056310c19d869921aa126431085f70af6221c78d83dd062e119c8c186132a7a004a02dc02100a6435424c86210bee00ac2bd8f8300120a2c07e95eb1eca016c5c4810b200a1c7412e853b1c665b14a5583a30ff62b8481a8e5c80a70024015802109aa21745268a4b1856338c04184270ade02d4159805315a62bc418183f91d9e174486b89c711fe26c486f4053856622044d1906115b23b3c2e890d700a60e2a041c85d149a00ac5258c2b12fa0024b6b86990b8657dc14583e523b1012647f8053136212fa015cb73013e310c02480e10d3e00840448621001231541ee802b01060942015cf8329b21884b3183131bf60e640e5838100561c7c6f68c2881130124004802109aa21745258c2b084e15bc5a9885d149629341b78b3500f70acc4408ce31856268c2e88ebb0a1231e447f89b12666014e00184631ed1012601080090112020c024862100a64352024c00900420224024885d149630ac070807b0626367406e40838c760ccc2fb94d9010614ea06ec08901ba53641e784a3066617ec7b294030649037629d8111073501ee42e8a551416292c6718c2b149a328c01084d50bba38fc44189b529a21c243fe880701ba2bc455c83011cb2271c3878b9711fe) (q (ReplayFast.packedGroup 6 0xfb406580e50dc621645268a53149630dc6518a3918565ddc1898ed301ba220c08186b3161a23fc46c88fb020203d44e7848701de011482b410390b2292c6158a531472293461b86e310d6040a083c1110061040e5af848d004604043e440ff80d60f94570800900262db403583ef0196200c2218b2311022d7c5878859149a268c61b8a15138224a41f683ef11f60f941ee8771091a5ddc1898ed301ba172c07a81151dfa127c46d8663206634a2065c3eb07da0f941f7800910b2032c0728b0f1496293461b8a5314722d7c59a848d0b9203fa080c5cb01ea220c77e86b311f64c4446d883281ff4d0477e88fb01db236c08d40e580122c8a065c8591496338c52689a3186e28543fd88031102110c47d892913822c8c07680ff01962b7c56c8ad52ba6039207fc70716be2cd4587848d1a52172477e88da81970f743b880cb01fe2c3458380f50f0a167482e40ff8b960c4c7ab80f901fe1e7c28b866316be127c08a40ff8ee22e9c5e8839b01fa003ca8f866281db2b1455f8abb176a039624681151dfa449c46d80e480d7004c004806b18621c543eb87fb0f3e59242e781cf21525804073c3a31bf652ca035cc3116da002459180e716be17fc42c8a4b185603b495f8b0f14ae238c21e8a531376293450a880301fe26bc4d6806a81ff20b44159479098634a2035c8e7149630ac52b88e314a626ec5268c37142a1e6c246882d10560b5c2728d29256a01ac00a40ed900a200c076844281ef172c42d8a5711c6293461b80f506220cfc21d867d025e28f2076c8fb01d903be46d80ee81eb172c24791ca81df16a4988883881db17fc3718b0f10b6295c4718a4d142a123494085cb01f23bf45e188db254e4202073cb6d00122c8c5af8859149630ac07387b51669039e42c8a5711c6292c6158a4d186e285440288030dc62c3c43580e7247a4b2c3e440e7891a23ec94085cb01f23bf459740e5a18234a2070cba7083d032e64c83130196095c126804104ca105466240dd8496032e149822b045e5364018837702223bba05ec7150fae0f6443e845104565362015c24b00420a2c11581110e81004e009802b02d22decb638bcc811343045c7402b96e6027c009802b15f221645258c2b0b1646e2015cafd0b1a2e045e681648043092c1494013813e0084371800916da004c5bd8afb16222c9442c8a4b14ae30ac471808916c200ac2e580f9156a1b6c0118adb11ea23fc9888bc5126a0edc21f81892e72253404cc47f008902260048013164a2db45888859149630ac5268ca3142a2bec5bd86e310d6008c3ed87c901f22ad456d8bc30db62e5a009c01316e500ae125802a80bf0444a70401396da004c0048b23161e002442c8a4b185635fc34c802b15f221645258c2b1afe1acc3fe8a531472461402f402b80a621f4149828b29b20f3c1c6838f2c92045c11b826d00820ddc38c81e502262f22009cb7316da0dbc00480650026172c044802b1619022642c80f9149a294c5258a15147230ac2088d7f0d66017a009c00906de2db403287fd004221ac12582930a2e004c58693350107288442d401384961ff42ff86e310b229345298a4b14aa285451c8c2b12464734208918504b235fc8dc80230026381c02f88ef2ede057c2308ca51222424c5458837014a01dc21a80cc80cb3554590870910b635d45268a531496077c0eb88fd147230ac01b402f90b60b5c56d8c9f14a6292c35a8a3918560b7c7f086db175100ae384802e8043027c5b980090056008457c8b3510b22c8c5258c2b14a62db451c972d0d32014c43e94d90a8a2dac4fa805f161d008642c8a4b1856294c51c802100ca16242958af1160e2cdc07c805e80cb30ac2958b3880bf35fc8dc815f0ffa017a029c3db18c900ae1b786e3001221ac04f8859149a00ac5258c2b194630dc03280530042172c017884d20ea1c2473886af22ee2bec5ed922d20ae2f0a017c859149630ac5298a39149a23f450a802f171e05546bd83230229014e029870915f62c445ba8b2500461f22032c09f10b200ac5258c2b14a628e457b8b61161a2ccc5b18b211b0246143da917700bf1b6c01182591789014e42c8a4b1856294c51c8a4d11fa328c50a802f0632055418a8d7b091a0a14a8281a10b921564394976e805f1cb40ef81d7005e00dc5888d29164900de6bf91b90ffa4df40af8428805f0194593402b806e572a010cb25164e477c58d401395ee2d845b48b630a1e2b12004c09f15f20084009802f094e00242e781cf2c01002601080090056004c017889705fa129c42e8a4d14a6295c6518a3911c62b8418183a50652019c2fc863b074d00be009802b0012008401787d70e2a038402f885b149a295c65188e300a6215457083a5170e12842548a1101060eac1de858081071894241405980322db2017c0130056043400480210bba2d4c02f882710b62934651805315c20c0c1d28d31228e073c0338059021a431c017888d142258d4b3882f71206047a02cc30316d60164563405390b629545058a4b19c6294c51c8827166a014c587405f81ea00aa02cc3df074a217404c8a4d14aa09bc06585d90bae25f4505859900be093a009c021017a020c010802b112e016417e8021094e21f447091050bf60f3c180863b158e500c9e4801281070384010802b00b221ec871885d14aa248c25391050bf6) (ReplayFast.packedGroup 6 0x29346518711109a2d4cb318ac715f25ddc9df86a9245623a49549096805f2dcc064802f0026013c42e8a4b1856032cb6b86992b92035e05e802f0fc21d5406b8a111d220a4a06bc0bd005e1f8414587550196431c42a8717034e44fc0d8827b051206d44248e3710f9032e86383131bf61c5c0d3827d06ee0cec20a9548809f032419880e50026002457c885d149a30dc5258ce3185656045a98e3f11064efc59a80eb100e35cc67a804f1c4a2e5c18280771c9103265b98af900262d4c42e8a4b1856598c35586a901ca03242ff8ac710ba295c4718a4b175a30ac5268ca3186e0fac186888510120c0498c88e925523e0485981ab1e0d0326ac08c7a805f00bc04f4025942a00945368c370e12223c81189c7060e481c2f583232b1d00be0178b728183268c2f4849f186900be57c885916be004c017800916462d4c5b58a5514164c545258c2b149a285444193bf24e20092017caf916be002405e8827011e1aa43558b230192276c0608b6b10ba292c615888507da23fc1ee885d149a23f46518c3729820c4c03a8345005e2f12060c9db018103265af89db2f0203065b588810d561aa44049271172e21745268a5514ae285461b8a0b11c60302012c973004900be91687b7109e0114243802e8183272c4b980c9205a23bc0608d3f0b5610ec246866481931edc953872c80eb01d4bcf40c19a7e40b437a40bd802605aa047c01316a501ae47e8a1500d6351a042d581193d01ae9028c5680cb292c6158a531472293447e80dc8093292c6158a531472293447e80dd16a900be50a8c37138e3d7c398402b860e481c7af872e802722bc009402594da23ba011c5cb0cfa5baa010d22b29a5004e04f802b2ca600bc01580250046004c3ad94e70fae1c540108e1306fa21f4bd784c70992393c156402f8056594c0158e330026008c012802f0e2a1f5c31380090eb60aac43e8e130e8e0e8c727808509362fec0a2804900bb4dd45914049803603ca017c02b2d8a2f345b9402b8046004c017871500923c4c0158dfb01ad00ae01580bd21521c54a6c83cf094a12cc0c39246805f017401180250026189cbcc804d09aa1b8c5b996b516da2be40178aaa80bb008c01280130c4e5e6402684d5001201745b986e32d6a2db457c8b2316d62a342e5885d00ee294c5258a3d147230ac33e86791afe1b6c604834311de1acc4e582d51f91017618994c3082a0b1a026c24b1bf6069c30c4025813e00945b9402b8e2a1f5c3ad8e671bfd0096012804d004a008c01587d7002621f41d180e510b629345258ca312fa30acb6b805d00ca2b4c4c08e230eb60322032c23110b50176440821915c10096011802b0e2a009400984d50dc60c4c05e80490ff6017442d8a4b18564c1c4428af107ba01ac769875b0ec200b46ff405d98b62ce2015d70f004a008c009802b15f62bf4578885d149630ac8ef881d00b900ae00980e516da019426a836f005501ae0178aa280cb004c0118025103a216c5258c2b00bb5cb439a869907ba014c43e83cd29b216dc252856904da08dc1bb81c303960bc2012c09f16e6310c01296c500465e64a848f1b0ff61a6470287150fae1e843cf887d04560a340188141051500960128b7280931c543eb87a105e20304854402595f25e6401180bd06de004c26a800916460094015cb350b9621743578a4d149633d44d18c2b22ee1ed444386db00910096a5e8c430b0d008e04f8af916e6008c5b68b5f10b6292c61591b30012216c5258c2b10062b8459194c100ba2ad407b844280472dcc03280cb0056004c0048b6d0ee21354371802316be216c5258c2b0db62b6c55a88ff172e135401288831646172c34c89b110b6293465185ff0982023a012c85b149a2b6c5258c2b0db62ad447f89b1172e27041b78a531472268c61b85ff09aa1b8c59184c10b9603b403580250cfa197432d81290a4e121c2f640ed8b96216c5268ca30d32023e07790c109a6118439397391519008e2ff8b5f0012216c5258c2b2cc65dfc42d8a4d15b6292c61586db156a23fc4d88b9714ae238c5d68ca3164622042608ac70602223c07790571a764fc401190c1011e0752065cb730196027a035c8051006110c47d892900d6123c33c854b093e17b2065caf916be03940658b6d10b229345298a4b147203b459a40ef8b9630dc50a89c7008a121c235872f0ca63d72076c01309aa1b8c61592f50b9230dc8bb86db11f623fc4e580ed004a3bf42d4848710621c8c02289c681972db40728b5f10b2292c615880510062cd42e488590f6a032c52688fb11b6328c39440e78432379a032cb7300ca5c3c04f406596e60bbc004801306de13545b6809f00ca2dac5af8af90dc6310cb5a88850db60fbc8df9309194a123c5d440dd911e00da032c0651649032e42c8a4d142a328c3ed8a4b185630dc2e488051006223c3da844311fe23ec2aa807900e20fc2035c9cb01dd008e6158bad19121b6c55a86a327e1004e04f8b7315f201ac1f2801315c10086010822f2351004e00980cb0e2a01ac5b68009017a039c6fd83eb07da0fbc3718009157a2aec42c8a4b1856220c35988f5172e23ec49a885914ae238c5298a3901f2008c47793110c820edc06e40e78e2a1f5c3fd879f2c92173c85481cf01cd03fe108811281bb10fc35d8d6a819701ac1f28b6d002603fc57083dd07de))))) (q (q (q (ReplayFast.packedGroup 6 0x3743b880ef0d322c8c5b6803901fa0a2a01cc0131c6600bc57086a90d5621745258c2b149a474401c895d227a25f4651888104320e0c5af83ad111e0952077c0cb2df5037642e8a4b1856037434f971c81bb21745268ca3163e172c06e40cb8ee2001c009836f1646032c01140ed892e0a2c08b8040819721745258c2b149a328c2e580dd0ce21a7c2a680cb0182220c494844281bb2d445618a8917de0c046d288e5171d025e04b95f72b09025ead1971b110256e2017cb5116ae2b0c0178adc80f7406c0db403b85260a2c79e96a2804700241e580f68043004c37c80dd063603b4afb40078046001c01080131c6621745258c2b01e600ecb7d958b063657dc076802e807718842fb971d1eca0d92011c00710ba292c61580131fc65c72003c0210026002407a8007032a00ec649807b179e21745258c2b0046111cb9640238f5221745258ce3175a30ac5268a1500462d545b08ac9151e2cdc180926d012e4f5c3528f4b1b26327c2218a3108ca1754466407b89324f242fd40078026217452a8a0b149630ac526836f09aa1774077856f084e254c440807b000e0c0455f40ef802621745258c2b14a628e452688fd06de18847c184e104e6454c5aa80ef16ad00ee310803b0bed03d600483cb01ea03de26883db06e503d6009885d1496338c615802101ea15bc2138881166a1744b6840f58c420942010c00900da0082079cacb16ae2b94076c3f501650396860872a814f2b2c223900b15c90086053801302ae17dc0728021066903960ca85f30a2a17da053c01310ba292c61580ed01ca1be406e86990d3e029a072c85d149630ac5298a39149a285407240ef8ffa30e45a88823279a075c01b40e5802606543d4830f1afe46e434c83dd014e03942a340ed802621745258c2b149a28545b18acb16ea2d5c05983dd07ea2b94072c009079606543d48c931e3211ec2fd8f6527925a9206ecca915b902f662180a080e3123408a8b2f00e2485205bc009085e21ac03884d306520a0c1e240a1964a41cc8dc409d9afe315c34c83408113172c76f402f90ba292c61591d1175a49b41fa900b17423f149408443013a180404440239afe46e434c83dd052656bcaf040218042008c42c8a4b185600bc37c86af166d00be3fe802e811f260422a8adf00eb514c9e6402fa062389a011caeb15c62adc56c967f0ffa330a010cb8115962b941fa8584802722cc004c09f00462be400480bd10ba29346518013186e043407285cb0ce2179c23d80210b9e073c6988715011e37ec5704021801202f442e8a55141604340728671149a00bc2e58b6d0b3e4a240388c37194601d45298a3916d6400c4e3871111a223241a18020811f002405e885d149a30dc08680e50b9619c42f3847b14aa282c07d8ca300ea00bc009872110fe023c3b885cf039e0c9c1db8b6d10ba295450586710b3e293461b85cb0bce4a2403891ef1496338c5d68a5314722b1c02780e701ba44445e1408f90ba2934944807114aa282c5258ce3175a2dac0508ac6805f002405e885d14ae238c52a8a0b149a328c61b8013021a21fc17f884f06020c0c18280e500ea4a248f7867101f60c842f3847b011e2b1c076859f016e0a7c168843907ba2dac546802f0b9e02c4a618f75044903b60098cdf16e9023e00480bd021a21745268a531472295450580e525120c8407d8c370ce2328c03a830506060c0452b88e310fe023c34e8b6d016e0b4440086e8817b02f45a940eb8d420a8437740dd92262e5c051813c816f425c200947081430c0407d8671186e47bc2e590030616271c46688d10446244c49580a31ac6403405080c08027027c57c8b5f01ca02f4004810d0026008e44b8008802721745268c370046172c52a8a0b194628540758671251203ec84985e70c1234c40768013245a0372009cc370b9619c42f3848701ea008c4d18045002624ac4e1869d016d03b661b8023004903ae2e58b570fb6037642e8a4d186e008c50a80dd20fe2e3c18392070ef1013e338859f0bce1a6c7678d870a36013c7c240e79d8a203206ec84d10ba29346518c3701ea48b483f870b01af2edc472832a817b226400440a18d3a13da017ca551416292c6718a4d134630dc57c8b3501f619c42f385e90d363b3c9648d850fd6146c21280a08043248407d88fe8013002404f4013986e4364009400980122dca009cc370b96179c243907f1f1e0302004c02f0012004c05e802116a621744138771164619c4065c69f0b96292c2a694588043027c57c8b73017a00bc01080cb2846039405e802f0042032c42e8a4d1496328c4be8c2b15c20e94073906081971f4406a80e302420c4ca6c839b073e105c12f8041006208fc1c940c987463d52010cb73005e1dc405e882700260324b62802116a5032601780bd10ba292c61597770fa2221444387fb0d3211d4482837680432b1c57088590612402c52586ab18562eb4010404f8d0634f2017c09f16e62164009804f0a6600ba027c04f16e5023e4d185cb0cb6030429180451255013e1b7802f01ca023c0278b6a8183172c61b80c0809f310c338869f110638fc57c8807156a2e5c42e92891252293424f8876805f2dac009804f005e03245b98ae120f653046218ccb01ad03260178013233100be027802f0e0e37ea027cb7300260394017885d14ae238c5258bad1856) (ReplayFast.packedGroup 6 0x292c6708ce302b60d1a000c0070662004c004842f002e00945a88a8b1642217403b8a4d14a6292c9448c37194628e44a88c2b00022b7c0178d8116c235fc8dc92350d5633848e782af00d62aa4234883705a6429482986e5212634ac4f485cd1f2d000642e8a551246292c6158a4d194630dc03b80c723a23b0469a8303246a2e5c47d88ff129a369449e88e7122a0eb40f08bc5205a0b8400085ef014a1224925402f80120f2c20189d1062639fc769924504ca06f402b40258026005c42c802f006e009483d8b23149a328c50a8c37001210bc4358065019e2ab46208d9b03ba2134bae8e2108dd0096009801710b200bc003803714a628e4b5a806b004a2b82035c00906a20f2c20189d11cea115c1659044804b21645258c2b1d8248d48e88b97138229346518c3700d641640388025151d01ae5928b9b187201aa01bc859149630ac5298a39149a23f46518a1516aa2c7c040803680af045c088827d00822e9c018871b0f3e164c1d8402f8026001c00b8b5310b2292c6159235005e293461b8ca300ae1aac57091d116462a34038c30320b201dc4a683ad2135015e42c8a4b185648d45268c371946221c5918ae122f62a341818077111e42e46958c4b056e2e3a024c423164500be00483cb0626008c0778b22802f2d7c009801700ae00bc22a907b00e900be1088013002e015c0178007001210bc42d8a4d14a6292c47e8a39185602cc1ee972d22a61a94140809d1fbe012459b402f96aa2a244a9882315ba00bc373885b09d632545268a4b08be153c615809b06e246e202bc0172c560244009885b149630ac05983dd002e1774003800900da13540248ae1151a216c5258c2b23a248d476088fb22f6293452a8a0b19c602144d38ca311022cd41818d3511b6015c22f831c80af285439580e5109601a48808056809300241a8862122f228a40b38c2880731aac67040178026001c00489d11eca005c73a885b14a628e401c885b149a23f4003800908060c4c92282472d6a034460284fc8073002420183cb06a2115cb5a82cb1dae0652017cb5512a6020c60240178012274420183cb1cfe0dcc2fd806d0932003a003cb6d16be005c00380c3002638cc42d8a4d1496328c6158bad005e01c437c869f00420124047821100722b2455b8081a0b20092010c0210c4a15ea038c013000e030c00b8e3310b629345258c2b175a328c017808100e22adc55e905923a23b0491a888f212e0eb40ef8e2280e3020400980070186005c719885b149a292c6158bad142a328c0178a5312a230dc43580b720f6514cb3c8a9b189e0ecc2698f732f3e2e3c038898a816f004c00b885b000e030c7198a4d149630ac5d6802f010202f4108803990b629345258bad185625f491a938f24da23ec5cb88ff130a24a44a38039016e2b5a05eca4b18561a7c62a8f17018241ca017cac315ba00bc93683f5174217fc13c40818026216c5258c2b002e38cc00380091e8600bc00480131e86216c5258c2b016602041fa831b2e39020600480131e86216c5258c2b2bee5c72017ceed16621abc017401796da005c5af40278b4e0a0200bc027000e030c00980f706de216c5268a150102005c59180fb0179005e42d8a4d142a292c61588fd06de177406e80f9013a2b2491a801681f32b6c6f28017159103de013836f000e004c42d8a4d14a6292c50a88fd147230ac01b80f701f22c8c080806515910406009836f10b6293450a88fd14a628e45258c2b006e03dc07c8b2301f7216c5268a4b185648d49c78ec311f62e5c4c280b681f300241ae82110796030c00980b310fa02741ee81331926135c588863b0be636ac24c8bcf2b5d03de42d8a4d142a23f45298a39149630ac8a9803796aa254c4118a6d180a35bc0d68036804f009c5af40f381822c8a013cac70026001c079802701ee008a05bcca3186e0c0444790b92f3e2e3c05b90c081ef216c52a8a0b1496338c615836f01862b6c060938f1d8603dc00b8aa081ef1a7c88380090796030c2178f4310fa2e9c3ef8125032e1f8c007850721b6116466d838b160d009e42d8a4b18562934651836f01860024217886b15862a9c18081dd002e200c65291bf0f7e350200bc85b149630ac9c78bad14a6254451c8a4d142a0024217886b06022b3c0ee8c4111f6313c09a8985078a09fc46d8027044220e482084db002d03ce563885b1496008c1b78007012203040798b2281eb0cec07640c1949630ac526869f018103ce6718c2b00120d7410883cb0186004c01180b31e861a7c099887d220e2e9c0f781970fc6003c5838459071502460098b5280af024402b40c18ce23b0c2198929018103be2e586711b31037642d8a4b1856293447e8aa7155a35fc3fe8c5726121eac91a869f01be303a05ed78b159100e6a0b8fc506120fd4414400790ba292c6158039000e5ad4b894049817a2c9a003c039000e004c42e8a551416292c5d68c2b149a328c61b836f1646012406e86ab0d5203bc6518b6315962dd45488709060201dc4e3870325de49ca077c00710ba00e41b78b2316d62d7c032ca4d142a1eac536806481bb032c5b18acb16ea2a44180888b00ee25349328da50302220c14188072135032e004842f10d635fc5648a8f0602222c4a68da503020a0c2378f528093293450a8b5116ae2d544118a6d009100e600980070196)) (q (ReplayFast.packedGroup 6 0x30ac5268c3701220844008800700060004217886b032a1ea46328021024a065c0888ac916223f7c0a4830101be2f740339147100a09fc5e0846f091217ba010cd7f0d32014a008c0070006030c009802300222b945ab80a715960fd42ff885d2016293452586ab18562eb413c9610802300040038023001a000c00980112c55005e011811323f9004638a800906ba009401187d70e2a47f442e8a5313762c3c5a985a7010a004411a8e1109c900365b6800900060004003917300420d4c26e8013001a005c01b907b08aa57dc3fe8c9e806f0004003800d0006004c004842f04220bf400b857b0c4a025a010c007000200340098003002e310c0104017832a12bc632862500c10036004807521523114254822b1a35001e5b680030002004c006907b002e00dc0038009079608540cb8048802f003401b80910006005cb154037811e004c006907b0122026c42e400d80260194047800300021f5c38a800d006e216452a8a0b01221a7c0748b22806f00240ed875b00360aac3a3835b093630ba006c0010e2a0024001800d004b076c3ad8082801b024434f80010e2a1f5c047885d149630ac44187fb0f3e592401b85ce80072db400980250002000c83d800d15c2013e004806b13a100be00483cb00be2742003c4551f7e2b72001c02f0026001c01280012d6a013c0018b5315c20c0c5918a8d10ba25345e68a4d14960eb41d7837107f20fdc65188fd1856369491a90971f5206bc8288b6a809f00bc1088013001210bc42c8b5314a6292c51c8c2b0e6a01c48ed400d805e01b2001c75b00120d441e5840313a20c4c0018e75049248a4746826b0ec20034101810922f202ec976402f804a0004027802f2c5600bc38a800906a201ec3eb8715003e02168548009188a0f442278493045642c4bd7823a809f00043eb8013000e00941988009085e013c83d885d012a292c34f8c2b1c7e221c49f84e2809f000438a8009009e01ee3ad8e1303d2020a027c001004a004c003872110b229345258a55186e338c505807b003a02244448b53009e2c8a03dc0d3151248dc58f401d8e2a37ec00483510fae42a462283d1088245e45148878800f001c0128001011e5ad4650828b1eca17ec250801d010900960128b6c80d70444024cc6503290096048801300d6009442e8a4d1946292c6158bad14aa282c83d80a100921a64052800100f62b82052c06d01430094035801320f60004050885d149a328c854802307460b0a050c0010fae01ac012801320f6217404a809b81e62b1a04ac013032a2b72035c001000e01ac1c2885d185a01ac003801310ba055c5258ce3013602542fb409b8ade254c3fe8ee91592112c59b406b800e009400080132d6a023c871885d14a6292c51c8c2b00d62d4c6bf869900f65a84570408f800e01b600980659886454c5a940078002004c00487d70e2a001c42d8a4b185601b425382f10f421fec788856f07c5001e0038000804b0844000872100260024217886b004a023c04d885d149a292c61b8ca311fa30ac05080650d3e1a9435586a906362cdc5428b1b099a0fec81887fd00ee347c78388fb11b20a0c49d89c508de07842f78711035a15dc3c440a190ba29346518c3715862a244a98b311e9e2c7c05a80771a3e3c1c6bb923b05065ee204dc08f002600941088001001210bc17e809790ba294c5258a3918562ef4b5a95bb00d62d4c0138d7e811f004c0128001012201d442e8a4b1856338c0478023012d023e34f80892da1020e1ca90a880eb1c543eb80091c6a01b2012c025012201d4032869910ba292c6159153149a328cb5a80010106073c03d8e330142369453d8ba114f9020e012809100ea019434c885d149630ac8a98a53147229346518c372d6a08440008009085e01ec71980a1179a0a042d285a70dca2c3c3ad80830e9e11ecb4b408580120a4c43e855f1889020e004842f0f5231944198125054a3b545e04081888a3c8a03dc0090796017c145406590ba29545058a4b175a30ac5268ca300c901d601296b5012208440008013001210bc871885d14a6292c51c8c2b016601ac6bf8071a94e0a02035c00909fa5b4a032cf250093032c59140258122009401bc1cf217e21745268ca303720002012c001000e1c543eb80130b9e384c3ad81432c92595c3cf87fb0b26164461c807b0c2d001e00490e300d900060008b6c80070024201924480032d7c04880030002001c0098009004a41ecb5a8991016243a442c8c3914a60cec8038048804b024400180070002004cb5a802515c61eac06f8ad51886220c34c91412bed009600196b501220004003800908060c4c95c9245048e21645268a4b11fa30ac60297688007000400380130012024400b8003004a00dc83d40578162409420290e90e2500de0618331085e21645258a551856338c50591d11d8248d401b8b232b022cd41c88784806f21645258c2b14a6012434c80371645012605889bb200a187431784b5009100de05890e903920d4c443888307ba1feca61917926c23ccc06c822f204a443a001c013000e0004048801701860cc40048f4310b2292c6159235004a41ec8e88ec100da135431d81ef000614346228372800721645258ce318561a7c59a92c90716000c7124025812200040038ae1002f0cc4004842f06de4ae40178c390d3e2164402880318fa) (ReplayFast.packedGroup 6 0x268c02a8bc3145623bc493803521f2216c5258c2b137e255447e8a151096094c02288430f663c7c9b38495065a3a8a022cc5d211e4d8c76588d7134601545e18a2b11de249c01a90f9142a328c4a2896111e626a400281fd10b629545058a4b175a30ac4c78913109e212c42394d3178a0ffc19b80510146176c22f9089194e1cac062819e806b216c5258c2b0d3e30e49db85d90cea38fc4058579006a02aa002c85b14aa282c5258c2b14a6254442581dd2e4a001490e8c4f24c6210c5e2886d2111010e00485dd0032209c0188b53085e209c42d8a4d1496317402a8c2b175a4d8c765908f15c22f0c47788f31456011c5558053008a271c38389db0e124854008884300861a6435481b7178a08ac38193e1158d010e64f91070ff6010c11787a7036e099419d404586020114563845906a2100c8bc405398561a7c9db867510865162023c85b149a31749b1908f1d9623cc4d48bc3145625844a288ef14aa282c5258c2b14a625446518a1503ba5c940029263199e210c18089c7242a01a488c403196a6560459a885d149a292c6488c5d1856382c9b1908f1c7e0094427885d149a328c6488e0b18ba423c9b188ef1ab6075c19385d1109623dc5178a4b185638fc52a8a0b142a004c01b9367108621b42cd402599c630ac5ec95f880430dac9f04019804200045b8801916da55944538af88043002401080070062009201ccbcf12dd009600085dd0dc6216c5268a150bc601545708c5d211e292c6158a53147208445b68b7316d655943de8b9315f221c409c803922960094abe85450e0e3c0c41c87fb0582291c4af822f047e48549b48f57008500e65b68b9310b6293462e87bd10e204e45b9956515f20154570908f1496338c5d68c2b14a628e410886e30bba2b6c01c804f008e23dc5e18b3512ca0b04419844302961ad456784ed158e320c0f940319176001c5b98c4715f20eec37180090bba317402a8d49211e2e746908ae116d61ea43e3805322960da400880e3024a04dc76d828b084200c43c8824d10a64704b578ac680a72be4413800900b62cd430f8c5d211e2e743e38c7711ae24b40968a2f11e62f0c65183bb263a352402a89a3142a216c6d98a4b14ae32440eb8c2b11c6247480a8cf307da271c5e28307008a1acc029405b98ba423c5ce87c718ee235c496812d145e23cc5e18ca307764c746a4805513461abc2e889c7060e0114029c85b193e292c01a8c2b020a2f6c28f86628093187c18981f10091009e6718bad1e9622049e5402196e6001c42d8a4d18ba285465180530ee21b8c00485dd00b6423c5b68aab0f7a2e4c0ee926b004e452c4778adb004200e202dc85b149a317445d8af9155600cc6904053800e1b8c00485dd2b66276c42d921d149a178c556404f8f8619fc68c4021937e216c5268a15149630ac52989511346077490e926325be212c4269215004223ea023c6af21de011a024d1d70c29011e2e886af260e4b2c83f85091c7e4b6c22182e519c100e642d8a4d18ba458c63b8a531472285456d95650f7a2e4c33f88f7178623cc4b289cd135216a47308f031072077416c403790ba293462e887110de04e48478a4b19c62eb46158ca3142a04c447788f30d4a43bc02280370e5a367c1954037adfa32dc15981d71ab60dd45ec898c805f29545058a4b1856293462e8e890cea1ea420d402b99c630ac2e886af260e31e45ec8e3f1a2d008e6718c2b0ba2008c28492ca800b077493182dd043607fc00282bf0e1a3d14248872e804f04dc09c832e804730ac0119271260d009609c872d21a60a0c8a5402399c630ac2e892cb260e2f6494182b31a2d00866208527008e1ad433140098012027a00dc6d12a5100265918b5f10ba293461b8c5d1946001c847801b0042002200dc85d149a2134427801a8043212c386870b0d1a035a00ec3c30d1e01e4678400d8cf6092c8a0800c8037285461b8c5d111e271c84793a10055004e2e985d50025005e1e1914918c1004e01488ef13562324248805a8023044476c80d4801b092c31385bd0e0a0a2c45d97468013217c526888f10b2293462e908f142a2bcc6c188ef20462e3c1839207264e4daa003c00116e1000e125861880030024458809f0012226c5b98b6d1886004400380010026013cb15801300020044003800d0006006cb5a88830d324504ac0400d81220044198800d000e00040098009085e007483d802f15aa2a6c42c85a714a628e48be801715c635fc8dc92350071007600980910022001c0008009085e084400d96b51106221442c8a53147201c200dc0090fae1c54854801d188a0f441e9822b01c2595c7898fdd092d00465b68c430026006c83d8ae100120f2c048800d0026006c83d8011000e000c000842f10d606546328021024a065c0888ac9155a2c940a4830110b6019c526914719460cac85281d908de0f148498a3d0eee261a00dc011001a001c00180010026002404880230036310c37c86990d4a0094317828b05263a5ca1e86d303ee0fca012cabf166e40c456c401b800e000c00480010046006c3ad835d0022004c1e5819518ca21740cb8111149a292c1738149194630ac03380211592333c0e78245048211247478bb8804702441088011001210bc42e8a53149628e461580230df22c3c0138734804700240068b2307960dbc009885d1496))) (q (q (ReplayFast.packedGroup 6 0x3492006c09f001a004c0078011000e2dcc4138af907762cd4587885d1a5e3b8c52586810056008c757403580762c8a007cb73002600340078047000e2be41dd885b18c2324433d891d164600d4bbb403b8cf634ba008c007001e011c00691b7104e2c8c008885c806b0de41bd401f90ba292c6158bad159e1c0c940400d813e2dcc00f8013006a00340038b6b15f22c8c59a83bb0fee21747718a4d149632443dd8c5d22ee4372006c0350026007c007824b000e2dac57c8b2307760034587885d149a32446978ee3186e2b043478291158e1184546805d0132334a006caf910ba001c5268c9118ba2b04690800d158d00d601d800f006a011a01dc02f013d007e04f8b730026003c023802f000e00d48db801f10b629544918a4d18ba1774371803b161e2dac5468aab15f243cc6908b9d0ab2452c09b8c5e80775674255403586d21c543e78edb08ea503a00fc36910ba292c615801f006a1fc408885b305161a64126966300820c4c7aa40358eaa0d641aa827d0a21006e30f824b0075004e45d800e80231e5c526400f813e2d4c007801b16e62d4c003800f00262c8c42e804727f657245268c5d0d0a21cc1d18287085e0aec61b8a551416292c6158ca30e423b2c0088b3516d62aac02892b91d5e2a3403b85651819004e04f801316e500464138771263e154c2ab86ed0bce1a642e5801080272d4c007801300372c8c003885d149a31749508af880272d4c0078b2300262174217800705762cd2009c02f001e2c8c5a980470eaa21740038a551416292c6158a4d18ba0bcc0098d530d0a1ea4439841b07461a64008806108064ae400d4011802206dc117823f179e0b22017cae10552001a007c09f006a003c5b9401987823b8a007c007001e41ec00c805b16a6011c217885d15c2292c6158827005e56ec42e8a4d18ba3b2c52a8a0b1496338c6158a5312a256045878b3516d62aac71f8ff721e620fc4778bc3004a4afc0ad8d5b12c21bcc30581d109b20872017c059005d016e5a98047094e1d4c794800f20f621745708a4b1856293462e80510ea6129c21783310626100c02f821700d20704778401996e6003c83d800716a6216c570805b003201865268a4b18ba30ac028cecb16d62b1c87983a900a223ba02dc42f008e0cc442e805b00bf292c615869f0cea208462a405ba572100c1898dfb218e1c5c0d38377015234e4741833a803300645a980471886016634f87cf0e2a3154441910707ba1fec3ea807303d622347a08bcf07920e6a00fc7550f9e337c1aa8bce801f00d400382f3008e1d5402c82a710ba003c25484a1179e337c5b9806500c201ac3f8400f801e016c0238b73003e055c2f9401f86ba1d5442e8a4b054e56ec1ee959d080e0d5474f85fa801f016c0238059054e003c00f8b7310ba128425482a705e61d5403287f100be01ae088854880cb2f3ca6e82f30eaa0aac02f827d073e3d541cd8571010209aa00fcb73008e1d5442e8059054e0bcc00f88530e2e1c6410b81cf0e76017c13e85fb083a019c19d80c91ad5007e42e8a4d1946011c3a581cf0bf6019c6678ac6801f0bcc3aa87150f9e3ca415583550952083c5e794dd0402003c037839b003e1114121405b96e6011c15390e310ba292c6158a4d19461d54253856d05e6018402d88530e2e085c13e873b0afa221c44183dd0ff60e6c42485b929b9018642e805f80262d4a02dc4a70eaa1d2c42a81cf05fe0cac033941a80b30bcc023875506a20a9c201831300b6017c0308065094e15b442e857d00b22d745bd8b3f05c601a438b823904fa3ee2034cc9b20961fc408893e080cb018402f805b08060d441798755003e055c12181d3181606ec03f85f30e7a12a425094dd0402003c1ce40618626100c1a88755080e0aac1aa8c2f1d3e4d84b388747001e12a4100405f8eaa1c543e78f2905560d542548201001e4f8202dc31308060d443aa92b922f208e45148cdf06aa3b443f883c9085a39d41ce405986262d4c00980a90649012602484030096132c8d54053807e3cc2028cec31999012e1898fa503e24602023c005013d00060008386807b000401e40438002158201fc00114b500e6000818c806f00040b040358002056200cc01900224da411e8034800b00145af40339cfe188436a80330c7e022a019cbe92bd100c614980ed045e08ac1328038805f004400c84731c550066021801129ba0e6c2058bce80271a7c017400580020064002810d16e22d4c33a8b9300b100160008019001217740028b7316a6216c5268a4b18ba23f46158bad16e22db40238055211e3b2c3de8d6d246a2b8443883a3013a2dac01880f52b022cd471f8037004a212c0094031807e0a7c1328bc503da2b3c56340058002006400485dd104e00145b88b73006200045b88af907762d4c42d804718c229345258a55192200cc34588f1012631746158a0b123a2aac5708ac7211e4efc1ee83ed0626530c5e286a71519011e3e380458d123462021c7d301c500d611f81b6800b001c5b98c47008600242ee8019104e00c45a98c5d26c6423c76588f3135223bc4938bc3145625844a288d700aa2b844d18ca3142a17fc217882710b6292c52a8c2b175a248c0028aab006a01143818ac706a2100c95c9179151a3e9422c808d0bb6012c7f880cd074605dc216404598ba423c9b18ecb11ae) (ReplayFast.packedGroup 5 0x2d4c00a800900220014006800b0026043433a8ac7151a02e402182a9149a292c3d487ad18c22b8461b8ce316d60e8c20491ef08962c8c59a8033004500565a9800b002a043433a887f00120044002885d158e2a340218a4d14a6292c52a83010f521f143d687c3186e317451c8bad14162dac8f78ecb0b3e03ac38a8b2301ce2f1471a8ea1234a2c3a00acb5316e6004442e8a4d149631746158ecb0016458c91a8ac7271e3b0c8d88bc480230044002810d002a010c15487ad15c24fbc5b54015800a003400a8029a7de00f2008c00d006d00260038b53085e030c004801100260434002867500162b1c555830110b60aa400b8a4b14aa3464027813b15c22eb450587a90f5a2dac0148b3501d63dec67f40298e2a11742048e3d11262f1c0c880af0a0205d4a888f3d072d008e0898fc680272dcc5a9800b158e2aac180885b03f2005c525813b18563b0c91a8bc50f860112008c0090026008c00880be8047103c1a9803d25720c4ca038087015a08245e38f5680230024009840f021a0d4c011885d149a292c008805519c6021c4ad8ad88047003400a810d0cea103c1a994052a963fbc1628a1111261a646d49039004500561548ae48027004c5a94009800e2d4c017836f0012043400287210422030c2178675001621745268a531496295462e89bb19c6282c63b8e890fca21cc752859f0f8600a446b88f31356271449688eb002a00b4591802b22e62d3c583869b23224b22016c85d149a268c61b85cb25122fac2f3926908be149a015c7210bba18948828b4f161d008e8688ad48013001c0048b5280432f0c5e08453106d0026004800d16e610bc0618b6d10ba293462e8ecb14aa282c5258c2b22c648d4563938f1d86436c0318bc4801700345b6400986ba0034010887f021a103c514800b005e00f418982392a0e02b46178bc700821c6c44985370d321e7c3d4802300122c8c57487d927c203f4827867b1c8e21ba011c71b00a5002e207810d06ba003402b80b12572552c0d291ab2a5e38f4a9b951108da06440ba82f700123cf474b800b13fe03c40168229053500865a9800700270a9c95c836f004200345b98331018610bc42c8a4b043e008c61587fb2d6a56e400982b316461a142714021801a2dcc198842f00122d4c42c8a4d149630ac003805500be2b8495c8b350d4a359cb9684ed0ff6008408b827d0e3608bc01f84790526163c36b4023949630acac0888280271c542018313198a097c00987d9095208ac2ae85688027041c9f0400d813e008c0038013001a04345a980db15f1008e451800c802722940064011949a015456e8ae315b21a6c171400f8cf6)) (q (ReplayFast.packedGroup 4 0x459a836f000a002c004842f001a0cc418984030006216c5298a4b147230ac64f89f5110a1ae467082a5053e20ccb9087a916d61c541ec9657008208ac08b93e080071fecb5a8751005500060058009000600044538ac716e60c0442d804f15b6005c5268a4b18ba30ac5d69163271e2b3c5e24001800617fc153800b00121b8c006810d04962b1c5b98301001e216c5558a53149607e451c8c2b175a2b3c94083dd006204345b98b6b23b60004375400f80062b1c180810d16e617fc153800500160024371842f0422003c00d805d16460f0c1e0885d003e29345298a4b07fa0fec62e8a391856098c01684430041003e1088003158e0c040868b73054e00140058009085e00341ae862b00260044b5a8b6b1646000400e83e880070a9c1b7800500160024217800d0662229c95c8b73151a000c0078b2300924fbc42d8aab2d6a2dac5298a4b193e000451c8c2b15b61ad44198735059e3382007c5cb001d000e95c8a8d114e2dcc371842f00362c8c42e8077149a292c52a8c5d1856248c00a93a1005a2aac499818b076a0334587808d0c4e000a016d16304c64e845e1402b86d20f64020401b8c3e46dc026801a802b0d44201917904e2012a009c35d033a0f1c8fa83c900f90046125819d02a20da43828293037e160c0204009800e) (q (ReplayFast.packedGroup 3 0x3401c4001813e001c0048001114e2dca001c1e7189d00060018001166a1abc64f800300022cd42e8800b100a216c5268a4b18ba013c8b18c770049000e0008b35054e00140058009001a11340078ac70602005c001885b1556292c09d81f9185627d472c8bc50fee004c59196b5236e008a001c009001600140078ac70602005c2268001166a0a9c0068003193e1ae435b801100262f143e28018802700143e187f7164646dc1758b0e8023310c9c740038602113459a96b5100a200c0098a8d10ba29345258c5d194630ac5d6802722c63afc72c8bdf096a2f141ee87f700062c8c5e7822f1f6d003e22682a7021a) (ReplayFast.packedGroup 2 0x13e001c00880070012003c5638301001600041dd8005021a003442e804f18c2313c4f88017149a19d40e7806718ba2d4c5ce977b23f233f43d48b6b166a1c547d9874901fe000a007c00f013d00460008009006a0432007c0070012001401482a68003000457c40098002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2307645 : (runProg 6 (evenMask 217) (s2307645,get4 s2307645 0) p2307645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  intro h28 h44 h51 h52 h58 h59 h61 h64 h90 h105 h110 h115 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u26 := (R (R (R Z4057 u51 51) u90 90) u115 115)
  have good : Claims4 f s2307645 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2810,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z925,Z3757,Z925,Z925⟩,Z1560,Z2183⟩,⟨⟨Z454,Z3231,Z454,Z454⟩,⟨(R u6 Z1073 6),Z4020,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1696,Z2339⟩,⟨⟨Z596,Z3386,Z596,Z596⟩,⟨(R u57 (R u26 Z1220 26) 57),Z4100,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,Z1839,(R u128 Z2480 128)⟩,⟨⟨Z752,Z3595,Z752,Z752⟩,⟨(R Z1453 u61 61),Z4164,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z1979,(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z2855 u115 115),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R (R Z977 u28 28) u52 52),Z3803,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1579,Z2251⟩,⟨⟨(R Z495 u3 3),(R u128 Z3297 128),(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u7 Z1113 7),Z4037,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1727,Z2386⟩,⟨⟨(R Z631 u69 69),Z3436,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u26 Z1275 26),Z4116,(R u26 Z1275 26),(R u26 Z1275 26)⟩,Z1866,Z2541⟩,⟨⟨(R Z787 u72 72),Z3620,(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1480 u125 125),Z2022,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u128 Z2899 128),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1001,Z3837,Z1001,Z1001⟩,(R u128 Z1617 128),Z2267⟩,⟨⟨(R Z526 u67 67),(R u128 Z3313 128),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u71 Z1152 71),Z4068,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1771 u3 3) u51 51),Z2411⟩,⟨⟨(R u70 Z667 70),Z3495,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1360,Z4132,Z1360,Z1360⟩,(R Z1902 u69 69),Z2580⟩,⟨⟨(R u65 Z828 65),Z3663,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u26 Z1499 26),(R Z2060 u72 72),Z2766⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1041,Z3875,Z1041,Z1041⟩,(R u1 Z1650 1),(R Z2301 u61 61)⟩,⟨⟨Z562,Z3337,Z562,Z562⟩,⟨Z1190,(R (R Z4084 u51 51) u115 115),Z1190,Z1190⟩,(R (R Z1823 u44 44) u52 52),Z2433⟩,⟨⟨(R u71 Z714 71),Z3546,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1420,Z4148,Z1420,Z1420⟩,(R u70 Z1941 70),Z2692⟩,⟨⟨(R Z868 u2 2),Z3716,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1536,Z2124,Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2821,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z947 u67 67) u115 115),Z3761,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1564,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R (R Z472 u66 66) u90 90),(R (R Z3235 u61 61) u64 64),(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,⟨(R u70 Z1086 70),Z4024,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1704,Z2343⟩,⟨⟨Z609,Z3412,Z609,Z609⟩,⟨(R u57 Z1229 57),Z4104,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1843,(R u57 Z2493 57)⟩,⟨⟨(R Z761 u8 8),Z3602,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1457,(R u71 Z1997 71),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2862,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z983,Z3818,Z983,Z983⟩,Z1584,Z2255⟩,⟨⟨Z503,(R u128 Z3301 128),Z503,Z503⟩,⟨(R u7 Z1122 7),Z4041,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1736,Z2390⟩,⟨⟨(R u6 Z638 6),Z3443,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R (R u26 Z1292 26) u28 28) u58 58),Z4120,(R (R (R u26 Z1292 26) u28 28) u58 58),(R (R (R u26 Z1292 26) u28 28) u58 58)⟩,(R Z1876 u5 5),Z2560⟩,⟨⟨Z792,Z3635,Z792,Z792⟩,Z1484,(R Z2033 u8 8),Z2753⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2908,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1009,Z3854,Z1009,Z1009⟩,(R u128 Z1622 128),Z2271⟩,⟨⟨Z532,Z3317,Z532,Z532⟩,⟨Z1158,Z4072,Z1158,Z1158⟩,Z1777,Z2415⟩,⟨⟨(R Z682 u110 110),Z3505,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨(R Z1371 u123 123),Z4136,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u6 Z1912 6),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z835 65),Z3684,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1510,(R u57 Z2067 57),Z2771⟩⟩,⟨⟨⟨(R u26 Z424 26),(R (R Z3102 u122 122) u123 123),(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R Z1051 u69 69),Z3879,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1659 1),(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z566,Z3352,Z566,Z566⟩,⟨Z1196,Z4088,Z1196,Z1196⟩,Z1827,Z2444⟩,⟨⟨(R u71 Z723 71),Z3564,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1424 u90 90),Z4152,(R Z1424 u90 90),(R Z1424 u90 90)⟩,(R Z1952 u110 110),(R Z2696 u115 115)⟩,⟨⟨Z884,Z3724,Z884,Z884⟩,Z1540,(R (R Z2140 u44 44) u58 58),Z2794⟩⟩⟩,⟨⟨⟨⟨Z141,Z2835,Z141,Z141⟩,⟨Z951,Z3773,Z951,Z951⟩,Z1569,Z2205⟩,⟨⟨Z478,(R u128 Z3247 128),Z478,Z478⟩,⟨(R u70 Z1095 70),Z4028,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1715 u2 2),Z2351⟩,⟨⟨Z616,Z3422,Z616,Z616⟩,⟨(R u57 Z1235 57),Z4108,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1849,(R u57 Z2506 57)⟩,⟨⟨Z771,Z3610,Z771,Z771⟩,Z1465,(R u71 Z2003 71),Z2732⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z2880 u52 52) u64 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z990,Z3825,Z990,Z990⟩,Z1589,Z2259⟩,⟨⟨Z510,(R u128 Z3305 128),Z510,Z510⟩,⟨(R u7 Z1129 7),Z4045,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1744 u66 66),Z2395⟩,⟨⟨(R u6 Z647 6),Z3469,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1322,Z4124,Z1322,Z1322⟩,Z1884,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z804 1),Z3645,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u26 Z1488 26),Z2042,Z2757⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1022,Z3861,Z1022,Z1022⟩,(R u128 Z1629 128),Z2277⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3321,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨Z1172,Z4076,Z1172,Z1172⟩,(R (R Z1797 u67 67) u115 115),Z2422⟩,⟨⟨(R u7 Z694 7),Z3512,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1406,Z4140,Z1406,Z1406⟩,(R u6 Z1920 6),Z2684⟩,⟨⟨(R u26 Z847 26),Z3699,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1522,(R u57 Z2076 57),Z2781⟩⟩,⟨⟨⟨(R u26 Z431 26),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R Z1056 u69 69),Z3883,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1676 65),Z2330⟩,⟨⟨Z574,Z3373,Z574,Z574⟩,⟨Z1204,Z4092,Z1204,Z1204⟩,Z1831,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z730 71),Z3570,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1430,(R (R Z4156 u51 51) u115 115),Z1430,Z1430⟩,(R u7 Z1967 7),Z2700⟩,⟨⟨(R (R Z897 u66 66) u90 90),Z3739,(R (R Z897 u66 66) u90 90),(R (R Z897 u66 66) u90 90)⟩,Z1545,Z2158,Z2801⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2846,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R Z972 u28 28),Z3780,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1573,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z486,(R u128 Z3293 128),Z486,Z486⟩,⟨(R u70 Z1102 70),Z4033,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1721,Z2382⟩,⟨⟨Z625,Z3430,Z625,Z625⟩,⟨(R u121 Z1260 121),Z4112,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1857,(R u121 Z2523 121)⟩,⟨⟨Z778,Z3616,Z778,Z778⟩,(R Z1476 u125 125),Z2013,Z2739⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z2885 u52 52) u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z996,Z3829,Z996,Z996⟩,(R (R Z1609 u28 28) u64 64),Z2263⟩,⟨⟨(R Z521 u67 67),(R u128 Z3309 128),(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u71 Z1144 71),Z4064,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1748,Z2401⟩,⟨⟨(R u6 Z653 6),Z3479,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1350,Z4128,Z1350,Z1350⟩,Z1892,Z2573⟩,⟨⟨Z814,Z3654,Z814,Z814⟩,(R u26 Z1493 26),Z2049,Z2761⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1034,Z3866,Z1034,Z1034⟩,Z1640,Z2289⟩,⟨⟨Z556,Z3328,Z556,Z556⟩,⟨(R Z1184 u8 8),Z4080,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1806,Z2429⟩,⟨⟨(R u7 Z701 7),Z3521,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1410,Z4144,Z1410,Z1410⟩,(R u6 Z1925 6),Z2688⟩,⟨⟨(R u26 Z856 26),Z3710,(R u26 Z856 26),(R u26 Z856 26)⟩,(R Z1530 u90 90),(R u57 Z2083 57),Z2785⟩⟩,⟨⟨⟨(R u26 Z440 26),(R (R Z3184 u58 58) u64 64),(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u6 Z1065 6),Z4015,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1687 u105 105),Z2334⟩,⟨⟨Z578,Z3380,Z578,Z578⟩,⟨(R Z1213 u72 72),(R (R Z4096 u51 51) u115 115),(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1835,Z2468⟩,⟨⟨Z745,Z3578,Z745,Z745⟩,⟨Z1440,Z4160,Z1440,Z1440⟩,(R u7 Z1974 7),Z2706⟩,⟨⟨Z903,Z3746,Z903,Z903⟩,Z1550,(R (R Z2167 u105 105) u122 122),Z2805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2814,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,Z3758,Z926,Z926⟩,Z1561,Z2188⟩,⟨⟨Z460,(R (R (R Z3232 u59 59) u61 61) u64 64),Z460,Z460⟩,⟨(R u6 Z1074 6),Z4021,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1698,Z2340⟩,⟨⟨Z599,Z3388,Z599,Z599⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4101,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,Z1840,(R u128 Z2481 128)⟩,⟨⟨Z755,Z3596,Z755,Z755⟩,⟨(R Z1454 u61 61),Z4165,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u71 Z1988 71),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z2857 u115 115),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z979,Z3806,Z979,Z979⟩,Z1581,Z2252⟩,⟨⟨(R Z496 u3 3),(R u128 Z3298 128),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u7 Z1116 7),Z4038,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1730,Z2387⟩,⟨⟨(R Z632 u69 69),Z3437,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u26 Z1277 26),(R (R Z4117 u51 51) u115 115),(R u26 Z1277 26),(R u26 Z1277 26)⟩,Z1869,Z2547⟩,⟨⟨(R Z789 u72 72),Z3623,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1481,Z2023,(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z368,(R u128 Z2900 128),Z368,Z368⟩,⟨Z1002,Z3839,Z1002,Z1002⟩,Z1618,Z2268⟩,⟨⟨Z527,(R u128 Z3314 128),Z527,Z527⟩,⟨(R u71 Z1153 71),Z4069,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1772 u3 3) u51 51),Z2412⟩,⟨⟨(R u70 Z670 70),Z3498,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1362,Z4133,Z1362,Z1362⟩,(R Z1904 u69 69),Z2583⟩,⟨⟨(R u65 Z830 65),Z3665,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u26 Z1500 26),(R Z2061 u72 72),Z2767⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u128 Z3095 128),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1043,Z3876,Z1043,Z1043⟩,(R u1 Z1653 1),(R Z2302 u61 61)⟩,⟨⟨Z563,Z3339,Z563,Z563⟩,⟨Z1191,Z4085,Z1191,Z1191⟩,(R (R Z1824 u44 44) u52 52),Z2435⟩,⟨⟨(R u71 Z717 71),Z3547,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1421,Z4149,Z1421,Z1421⟩,(R u70 Z1944 70),Z2693⟩,⟨⟨Z872,Z3718,Z872,Z872⟩,Z1537,Z2126,Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2829 u51 51),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z948 u67 67) u115 115),Z3762,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1565,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R (R Z473 u66 66) u90 90),(R (R Z3236 u59 59) u64 64),(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,⟨(R u70 Z1089 70),Z4025,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1705,Z2345⟩,⟨⟨Z610,Z3413,Z610,Z610⟩,⟨(R u57 Z1231 57),Z4105,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1846,(R u57 Z2496 57)⟩,⟨⟨(R Z763 u8 8),Z3603,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1459,(R u71 Z1999 71),Z2727⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2863,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z984,Z3820,Z984,Z984⟩,Z1585,Z2256⟩,⟨⟨Z504,(R u128 Z3302 128),Z504,Z504⟩,⟨(R u7 Z1124 7),(R (R Z4042 u51 51) u115 115),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1741 u66 66),Z2392⟩,⟨⟨(R u6 Z641 6),Z3445,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R (R u26 Z1293 26) u28 28) u58 58),Z4121,(R (R (R u26 Z1293 26) u28 28) u58 58),(R (R (R u26 Z1293 26) u28 28) u58 58)⟩,Z1880,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u1 Z795 1),Z3641,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1485,(R Z2034 u8 8),Z2754⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u57 Z2926 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1013,Z3858,Z1013,Z1013⟩,(R u128 Z1623 128),Z2274⟩,⟨⟨Z538,Z3318,Z538,Z538⟩,⟨Z1163,Z4073,Z1163,Z1163⟩,Z1783,Z2419⟩,⟨⟨Z686,Z3508,Z686,Z686⟩,⟨(R Z1372 u123 123),Z4137,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u6 Z1914 6),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z837 65),Z3689,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1511,(R u57 Z2070 57),Z2776⟩⟩,⟨⟨⟨Z425,Z3158,Z425,Z425⟩,⟨(R Z1053 u69 69),Z3880,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1661,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z567,Z3353,Z567,Z567⟩,⟨Z1198,Z4089,Z1198,Z1198⟩,Z1828,Z2450⟩,⟨⟨(R u71 Z726 71),Z3566,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1425 u90 90),(R (R Z4153 u51 51) u115 115),(R Z1425 u90 90),(R Z1425 u90 90)⟩,Z1958,(R Z2697 u115 115)⟩,⟨⟨(R (R Z892 u66 66) u90 90),Z3733,(R (R Z892 u66 66) u90 90),(R (R Z892 u66 66) u90 90)⟩,Z1541,(R (R Z2141 u44 44) u58 58),Z2796⟩⟩⟩,⟨⟨⟨⟨Z161,Z2836,Z161,Z161⟩,⟨Z952,Z3775,Z952,Z952⟩,Z1570,Z2214⟩,⟨⟨Z480,(R (R Z3263 u123 123) u125 125),Z480,Z480⟩,⟨(R u70 Z1097 70),Z4029,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1716 u2 2),Z2353⟩,⟨⟨Z618,Z3424,Z618,Z618⟩,⟨(R u121 Z1255 121),Z4109,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1850,(R Z2511 u51 51)⟩,⟨⟨Z772,Z3613,Z772,Z772⟩,Z1466,(R u71 Z2004 71),Z2733⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z2881 u52 52) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z992,Z3826,Z992,Z992⟩,Z1590,Z2260⟩,⟨⟨Z512,(R u128 Z3306 128),Z512,Z512⟩,⟨(R u7 Z1130 7),Z4046,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1745 u66 66),Z2396⟩,⟨⟨(R u6 Z648 6),Z3470,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1344 u28 28) u59 59),Z4125,(R (R Z1344 u28 28) u59 59),(R (R Z1344 u28 28) u59 59)⟩,Z1886,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u1 Z806 1),Z3651,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,Z2043,Z2758⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u121 Z2943 121),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1025 u5 5),Z3862,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u128 Z1632 128),Z2278⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3323,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨Z1176,Z4077,Z1176,Z1176⟩,(R (R Z1798 u67 67) u115 115),Z2424⟩,⟨⟨(R u7 Z695 7),Z3515,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1407,(R (R Z4141 u51 51) u115 115),Z1407,Z1407⟩,(R u6 Z1921 6),Z2685⟩,⟨⟨Z849,Z3703,Z849,Z849⟩,Z1523,(R u57 Z2078 57),Z2782⟩⟩,⟨⟨⟨(R u26 Z433 26),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u26 Z433 26),(R u26 Z433 26)⟩,⟨Z1057,Z3884,Z1057,Z1057⟩,(R u65 Z1679 65),Z2331⟩,⟨⟨Z575,Z3375,Z575,Z575⟩,⟨Z1207,Z4093,Z1207,Z1207⟩,Z1832,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z732 71),Z3572,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1431,(R (R Z4157 u51 51) u115 115),Z1431,Z1431⟩,(R u7 Z1968 7),Z2701⟩,⟨⟨Z898,Z3742,Z898,Z898⟩,Z1546,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2802⟩⟩⟩,⟨⟨⟨⟨Z187,Z2847,Z187,Z187⟩,⟨(R (R Z973 u28 28) u52 52),Z3782,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1575,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z487,(R u128 Z3294 128),Z487,Z487⟩,⟨(R u70 Z1103 70),Z4034,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1722,Z2383⟩,⟨⟨(R Z627 u69 69),Z3432,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u121 Z1261 121),Z4113,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1858,(R u121 Z2531 121)⟩,⟨⟨Z781,Z3617,Z781,Z781⟩,(R Z1477 u125 125),Z2016,Z2742⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u128 Z2887 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z998,Z3830,Z998,Z998⟩,(R (R Z1610 u28 28) u64 64),Z2264⟩,⟨⟨(R Z522 u67 67),(R u128 Z3310 128),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1146 71),Z4065,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1751,Z2404⟩,⟨⟨Z656,Z3488,Z656,Z656⟩,⟨Z1351,Z4129,Z1351,Z1351⟩,Z1895,Z2574⟩,⟨⟨(R u65 Z821 65),Z3656,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u26 Z1494 26),Z2051,Z2762⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1035,Z3868,Z1035,Z1035⟩,(R u1 Z1644 1),(R Z2297 u61 61)⟩,⟨⟨Z557,Z3331,Z557,Z557⟩,⟨(R Z1186 u8 8),Z4081,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1812,Z2430⟩,⟨⟨(R u7 Z703 7),Z3522,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1411,Z4145,Z1411,Z1411⟩,Z1926,Z2689⟩,⟨⟨Z858,Z3712,Z858,Z858⟩,(R Z1533 u90 90),Z2086,Z2786⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u128 Z3199 128),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1067 6),Z4017,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1693,Z2335⟩,⟨⟨Z579,Z3382,Z579,Z579⟩,⟨(R Z1214 u72 72),Z4097,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1836,(R u128 Z2469 128)⟩,⟨⟨Z746,Z3589,Z746,Z746⟩,⟨Z1449,Z4161,Z1449,Z1449⟩,(R u7 Z1976 7),Z2707⟩,⟨⟨Z909,Z3749,Z909,Z909⟩,Z1552,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2815,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z929,Z3759,Z929,Z929⟩,Z1562,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R (R Z468 u66 66) u90 90),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,⟨(R u6 Z1076 6),Z4022,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1699,Z2341⟩,⟨⟨(R Z601 u5 5),Z3390,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4102,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,Z1841,(R Z2483 u110 110)⟩,⟨⟨Z758,Z3598,Z758,Z758⟩,⟨Z1455,Z4166,Z1455,Z1455⟩,(R u71 Z1991 71),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z2858 u115 115),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z981,Z3816,Z981,Z981⟩,Z1582,Z2253⟩,⟨⟨(R Z500 u3 3),(R u128 Z3299 128),(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u7 Z1118 7),Z4039,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1731,Z2388⟩,⟨⟨Z633,Z3439,Z633,Z633⟩,⟨(R u26 Z1286 26),Z4118,(R u26 Z1286 26),(R u26 Z1286 26)⟩,(R Z1874 u5 5),Z2548⟩,⟨⟨(R Z790 u72 72),Z3632,(R Z790 u72 72),(R Z790 u72 72)⟩,(R u26 Z1482 26),Z2025,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u128 Z2902 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1003,Z3840,Z1003,Z1003⟩,(R u128 Z1620 128),Z2269⟩,⟨⟨Z528,(R u128 Z3315 128),Z528,Z528⟩,⟨(R u71 Z1155 71),Z4070,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1773,Z2413⟩,⟨⟨(R u70 Z673 70),Z3500,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1365,(R (R Z4134 u51 51) u115 115),Z1365,Z1365⟩,Z1905,Z2586⟩,⟨⟨(R u65 Z832 65),Z3670,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1505,(R Z2062 u72 72),Z2768⟩⟩,⟨⟨⟨(R Z417 u105 105),(R u128 Z3096 128),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1045,Z3877,Z1045,Z1045⟩,(R u1 Z1655 1),Z2317⟩,⟨⟨Z564,Z3341,Z564,Z564⟩,⟨Z1193,Z4086,Z1193,Z1193⟩,(R (R Z1825 u44 44) u52 52),Z2437⟩,⟨⟨(R u71 Z720 71),Z3550,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1422 u90 90),Z4150,(R Z1422 u90 90),(R Z1422 u90 90)⟩,(R u70 Z1947 70),(R Z2694 u115 115)⟩,⟨⟨Z875,Z3719,Z875,Z875⟩,Z1538,Z2135,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2832 u51 51),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z949 u67 67) u115 115),Z3763,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1566,(R Z2196 u59 59)⟩,⟨⟨Z474,(R u128 Z3245 128),Z474,Z474⟩,⟨(R u70 Z1091 70),(R (R Z4026 u51 51) u115 115),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1707,Z2346⟩,⟨⟨Z612,Z3415,Z612,Z612⟩,⟨(R u57 Z1232 57),Z4106,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1847,(R u57 Z2497 57)⟩,⟨⟨Z766,Z3606,Z766,Z766⟩,Z1460,(R u71 Z2000 71),Z2729⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2869,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z3823,Z986,Z986⟩,Z1586,Z2257⟩,⟨⟨Z506,(R u128 Z3303 128),Z506,Z506⟩,⟨(R u7 Z1126 7),Z4043,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1742 u66 66),Z2393⟩,⟨⟨(R u6 Z642 6),Z3446,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R u26 Z1294 26) u58 58),Z4122,(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,Z1881,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u1 Z798 1),Z3642,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u26 Z1486 26),Z2038,Z2755⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u57 Z2927 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1015,Z3859,Z1015,Z1015⟩,(R u128 Z1626 128),Z2275⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3319,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨Z1168,Z4074,Z1168,Z1168⟩,(R (R Z1795 u67 67) u115 115),Z2420⟩,⟨⟨(R u7 Z688 7),Z3509,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1373 u123 123),Z4138,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1915 6),(R Z2592 u122 122)⟩,⟨⟨Z840,Z3690,Z840,Z840⟩,Z1516,(R u57 Z2072 57),Z2777⟩⟩,⟨⟨⟨(R u26 Z427 26),Z3178,(R u26 Z427 26),(R u26 Z427 26)⟩,⟨(R Z1054 u69 69),Z3881,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1670 65),(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z568,Z3355,Z568,Z568⟩,⟨Z1200,Z4090,Z1200,Z1200⟩,Z1829,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 Z727 71),Z3568,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1427 u90 90),(R (R Z4154 u51 51) u115 115),(R Z1427 u90 90),(R Z1427 u90 90)⟩,(R u7 Z1962 7),(R Z2698 u115 115)⟩,⟨⟨(R (R Z895 u66 66) u90 90),Z3735,(R (R Z895 u66 66) u90 90),(R (R Z895 u66 66) u90 90)⟩,Z1543,(R Z2142 u58 58),Z2797⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2840,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z954,Z3776,Z954,Z954⟩,Z1571,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z481,(R u128 Z3291 128),Z481,Z481⟩,⟨(R u70 Z1099 70),Z4030,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1718 u2 2),Z2354⟩,⟨⟨Z619,Z3425,Z619,Z619⟩,⟨(R u121 Z1257 121),Z4110,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1851,(R u121 Z2519 121)⟩,⟨⟨Z775,Z3614,Z775,Z775⟩,Z1468,Z2005,Z2736⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z2883 u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z993,Z3827,Z993,Z993⟩,Z1595,Z2261⟩,⟨⟨Z516,(R u128 Z3307 128),Z516,Z516⟩,⟨(R u71 Z1139 71),Z4047,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1746,Z2398⟩,⟨⟨(R u6 Z650 6),Z3472,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1345 u28 28) u59 59),(R (R Z4126 u51 51) u115 115),(R (R Z1345 u28 28) u59 59),(R (R Z1345 u28 28) u59 59)⟩,Z1889,Z2568⟩,⟨⟨(R u1 Z808 1),Z3652,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1491,Z2045,Z2759⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1027 u5 5),Z3863,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u128 Z1633 128),Z2280⟩,⟨⟨Z554,Z3325,Z554,Z554⟩,⟨Z1178,Z4078,Z1178,Z1178⟩,Z1799,Z2425⟩,⟨⟨(R u7 Z697 7),Z3517,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1408,Z4142,Z1408,Z1408⟩,(R u6 Z1923 6),Z2686⟩,⟨⟨(R u26 Z850 26),Z3707,(R u26 Z850 26),(R u26 Z850 26)⟩,(R Z1528 u90 90),(R u57 Z2080 57),Z2783⟩⟩,⟨⟨⟨Z434,(R (R Z3182 u61 61) u64 64),Z434,Z434⟩,⟨(R u6 Z1060 6),Z3885,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1682 65),Z2332⟩,⟨⟨Z576,Z3376,Z576,Z576⟩,⟨(R Z1210 u72 72),Z4094,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1833,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z735,Z3574,Z735,Z735⟩,⟨Z1433,Z4158,Z1433,Z1433⟩,(R u7 Z1971 7),Z2703⟩,⟨⟨Z899,Z3743,Z899,Z899⟩,Z1547,(R (R Z2165 u105 105) u110 110),Z2803⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z2853 u115 115),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R (R Z975 u28 28) u52 52),Z3783,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1576,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z490,(R u128 Z3295 128),Z490,Z490⟩,⟨Z1105,Z4035,Z1105,Z1105⟩,Z1724,Z2384⟩,⟨⟨(R Z628 u69 69),Z3433,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1263 u90 90),Z4114,(R Z1263 u90 90),(R Z1263 u90 90)⟩,Z1860,(R u121 Z2532 121)⟩,⟨⟨Z784,Z3618,Z784,Z784⟩,(R Z1478 u125 125),Z2017,Z2745⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u128 Z2890 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z999,Z3833,Z999,Z999⟩,(R (R Z1612 u28 28) u64 64),Z2265⟩,⟨⟨(R Z524 u67 67),(R u128 Z3311 128),(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u71 Z1148 71),Z4066,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1757,Z2409⟩,⟨⟨(R u70 Z661 70),Z3489,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1353,Z4130,Z1353,Z1353⟩,(R Z1900 u69 69),Z2577⟩,⟨⟨(R u65 Z824 65),Z3658,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1496,Z2054,Z2764⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1037,Z3873,Z1037,Z1037⟩,(R u1 Z1647 1),(R Z2299 u61 61)⟩,⟨⟨Z560,Z3333,Z560,Z560⟩,⟨(R Z1187 u8 8),Z4082,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R (R Z1820 u44 44) u52 52),Z2431⟩,⟨⟨(R u7 Z704 7),Z3524,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1418,Z4146,Z1418,Z1418⟩,(R u70 Z1935 70),Z2690⟩,⟨⟨(R u26 Z860 26),Z3713,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1534,Z2117,Z2787⟩⟩,⟨⟨⟨Z448,(R (R (R Z3209 u110 110) u122 122) u125 125),Z448,Z448⟩,⟨(R u6 Z1069 6),Z4018,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1694,Z2336⟩,⟨⟨Z580,Z3384,Z580,Z580⟩,⟨(R Z1215 u72 72),Z4098,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1837,(R u128 Z2471 128)⟩,⟨⟨Z749,Z3591,Z749,Z749⟩,⟨(R Z1450 u61 61),Z4162,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u7 Z1977 7),Z2712⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z3752,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,Z1553,(R (R Z2169 u110 110) u122 122),Z2808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2820,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z935,Z3760,Z935,Z935⟩,Z1563,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R (R Z471 u66 66) u90 90),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R Z471 u66 66) u90 90),(R (R Z471 u66 66) u90 90)⟩,⟨(R u6 Z1077 6),Z4023,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1701,Z2342⟩,⟨⟨(R Z602 u5 5),Z3403,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4103,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,Z1842,Z2488⟩,⟨⟨(R Z760 u8 8),Z3601,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1456,Z4167,Z1456,Z1456⟩,(R u71 Z1993 71),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2859,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z982,Z3817,Z982,Z982⟩,Z1583,Z2254⟩,⟨⟨Z501,(R u128 Z3300 128),Z501,Z501⟩,⟨(R u7 Z1120 7),Z4040,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1733,Z2389⟩,⟨⟨(R u6 Z635 6),Z3441,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R (R u26 Z1291 26) u28 28) u58 58),Z4119,(R (R (R u26 Z1291 26) u28 28) u58 58),(R (R (R u26 Z1291 26) u28 28) u58 58)⟩,(R Z1875 u5 5),Z2551⟩,⟨⟨(R Z791 u72 72),Z3633,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1483,Z2028,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u128 Z2903 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1004,Z3841,Z1004,Z1004⟩,Z1621,Z2270⟩,⟨⟨Z529,(R u128 Z3316 128),Z529,Z529⟩,⟨(R u71 Z1156 71),(R (R Z4071 u51 51) u115 115),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1774,Z2414⟩,⟨⟨(R u70 Z676 70),Z3501,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1370 u123 123),Z4135,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u6 Z1909 6),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z834 65),Z3672,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1509,(R Z2063 u72 72),Z2770⟩⟩,⟨⟨⟨Z421,(R u128 Z3097 128),Z421,Z421⟩,⟨Z1048,Z3878,Z1048,Z1048⟩,(R u1 Z1656 1),(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z565,Z3351,Z565,Z565⟩,⟨Z1194,Z4087,Z1194,Z1194⟩,Z1826,Z2439⟩,⟨⟨(R u71 Z721 71),Z3563,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1423 u90 90),Z4151,(R Z1423 u90 90),(R Z1423 u90 90)⟩,(R u70 Z1950 70),(R Z2695 u115 115)⟩,⟨⟨Z878,Z3722,Z878,Z878⟩,Z1539,(R (R Z2138 u44 44) u58 58),Z2793⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2834,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R (R Z950 u67 67) u115 115),Z3767,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1567,Z2203⟩,⟨⟨Z477,(R u128 Z3246 128),Z477,Z477⟩,⟨(R u70 Z1093 70),Z4027,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1710,Z2348⟩,⟨⟨Z613,Z3417,Z613,Z613⟩,⟨(R u57 Z1234 57),(R (R Z4107 u51 51) u115 115),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1848,(R u57 Z2505 57)⟩,⟨⟨Z768,Z3608,Z768,Z768⟩,Z1462,(R u71 Z2002 71),Z2730⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2875,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z987,Z3824,Z987,Z987⟩,Z1587,Z2258⟩,⟨⟨Z507,(R u128 Z3304 128),Z507,Z507⟩,⟨(R u7 Z1127 7),Z4044,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1743 u66 66),Z2394⟩,⟨⟨(R u6 Z644 6),Z3454,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R (R u26 Z1295 26) u28 28) u58 58),Z4123,(R (R (R u26 Z1295 26) u28 28) u58 58),(R (R (R u26 Z1295 26) u28 28) u58 58)⟩,Z1883,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u1 Z802 1),Z3644,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u26 Z1487 26),Z2040,Z2756⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u57 Z2928 57),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1019,Z3860,Z1019,Z1019⟩,(R u128 Z1628 128),Z2276⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3320,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨Z1170,Z4075,Z1170,Z1170⟩,(R (R Z1796 u67 67) u115 115),Z2421⟩,⟨⟨(R u7 Z691 7),Z3510,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1374 u123 123),Z4139,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u6 Z1918 6),(R Z2593 u122 122)⟩,⟨⟨Z845,Z3696,Z845,Z845⟩,Z1517,(R u57 Z2074 57),Z2780⟩⟩,⟨⟨⟨Z428,(R (R (R Z3179 u58 58) u61 61) u64 64),Z428,Z428⟩,⟨(R Z1055 u69 69),Z3882,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1673 65),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z569,Z3372,Z569,Z569⟩,⟨Z1202,Z4091,Z1202,Z1202⟩,Z1830,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 Z729 71),Z3569,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1428,(R (R Z4155 u51 51) u115 115),Z1428,Z1428⟩,(R u7 Z1965 7),Z2699⟩,⟨⟨(R (R Z896 u66 66) u90 90),Z3737,(R (R Z896 u66 66) u90 90),(R (R Z896 u66 66) u90 90)⟩,Z1544,(R (R Z2143 u44 44) u58 58),Z2800⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2841,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z963,Z3778,Z963,Z963⟩,Z1572,(R Z2218 u105 105)⟩,⟨⟨Z484,(R u128 Z3292 128),Z484,Z484⟩,⟨(R u70 Z1100 70),Z4031,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1720,Z2355⟩,⟨⟨Z622,Z3427,Z622,Z622⟩,⟨(R u121 Z1258 121),Z4111,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1852,(R u121 Z2522 121)⟩,⟨⟨Z777,Z3615,Z777,Z777⟩,Z1471,Z2011,Z2738⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z2884 u52 52) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z995,Z3828,Z995,Z995⟩,Z1601,Z2262⟩,⟨⟨Z519,(R u128 Z3308 128),Z519,Z519⟩,⟨(R u71 Z1142 71),Z4063,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1747,Z2399⟩,⟨⟨(R u6 Z651 6),Z3475,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1346 u28 28) u59 59),Z4127,(R (R Z1346 u28 28) u59 59),(R (R Z1346 u28 28) u59 59)⟩,Z1890,Z2570⟩,⟨⟨(R u1 Z811 1),Z3653,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u26 Z1492 26),Z2048,Z2760⟩⟩,⟨⟨⟨Z391,Z3052,Z391,Z391⟩,⟨Z1032,Z3864,Z1032,Z1032⟩,Z1634,Z2283⟩,⟨⟨Z555,Z3327,Z555,Z555⟩,⟨Z1181,Z4079,Z1181,Z1181⟩,Z1800,Z2427⟩,⟨⟨(R u7 Z700 7),Z3519,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1409,Z4143,Z1409,Z1409⟩,(R u6 Z1924 6),Z2687⟩,⟨⟨(R u26 Z854 26),Z3708,(R u26 Z854 26),(R u26 Z854 26)⟩,(R Z1529 u90 90),(R u57 Z2081 57),Z2784⟩⟩,⟨⟨⟨(R u26 Z437 26),(R (R Z3183 u58 58) u61 61),(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u6 Z1063 6),Z3886,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1685 65),Z2333⟩,⟨⟨Z577,Z3378,Z577,Z577⟩,⟨(R Z1212 u72 72),Z4095,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1834,(R u128 Z2467 128)⟩,⟨⟨Z739,Z3575,Z739,Z739⟩,⟨Z1434,Z4159,Z1434,Z1434⟩,(R u7 Z1973 7),Z2704⟩,⟨⟨Z900,Z3745,Z900,Z900⟩,Z1549,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2804⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z2854 u115 115),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R (R Z976 u28 28) u52 52),Z3801,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1578,Z2250⟩,⟨⟨Z493,(R u128 Z3296 128),Z493,Z493⟩,⟨Z1110,Z4036,Z1110,Z1110⟩,Z1725,Z2385⟩,⟨⟨(R Z630 u69 69),Z3434,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u26 Z1274 26),Z4115,(R u26 Z1274 26),(R u26 Z1274 26)⟩,Z1863,(R Z2537 u115 115)⟩,⟨⟨(R Z786 u72 72),Z3619,(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1479 u125 125),Z2019,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u128 Z2896 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1000,Z3835,Z1000,Z1000⟩,(R (R Z1613 u28 28) u64 64),Z2266⟩,⟨⟨(R Z525 u67 67),(R u128 Z3312 128),(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R u71 Z1150 71),Z4067,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1769 u3 3) u51 51),Z2410⟩,⟨⟨(R u70 Z664 70),Z3491,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1359,Z4131,Z1359,Z1359⟩,(R Z1901 u69 69),Z2579⟩,⟨⟨(R u65 Z826 65),Z3661,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1497,(R Z2059 u72 72),Z2765⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1039,Z3874,Z1039,Z1039⟩,(R u1 Z1649 1),(R Z2300 u61 61)⟩,⟨⟨Z561,Z3335,Z561,Z561⟩,⟨(R Z1189 u8 8),Z4083,(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R Z1821 u44 44),Z2432⟩,⟨⟨(R u7 Z706 7),Z3545,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1419,(R (R Z4147 u51 51) u115 115),Z1419,Z1419⟩,(R u70 Z1938 70),Z2691⟩,⟨⟨(R u26 Z863 26),Z3715,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1535,Z2122,Z2788⟩⟩,⟨⟨⟨Z451,Z3211,Z451,Z451⟩,⟨(R u6 Z1071 6),Z4019,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1695,Z2337⟩,⟨⟨Z590,Z3385,Z590,Z590⟩,⟨Z1216,Z4099,Z1216,Z1216⟩,Z1838,(R u128 Z2478 128)⟩,⟨⟨Z751,Z3593,Z751,Z751⟩,⟨(R Z1451 u61 61),Z4163,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u7 Z1978 7),Z2713⟩,⟨⟨(R (R Z924 u3 3) u51 51),Z3756,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,Z1555,Z2170,Z2809⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2307645 ok2307645)
