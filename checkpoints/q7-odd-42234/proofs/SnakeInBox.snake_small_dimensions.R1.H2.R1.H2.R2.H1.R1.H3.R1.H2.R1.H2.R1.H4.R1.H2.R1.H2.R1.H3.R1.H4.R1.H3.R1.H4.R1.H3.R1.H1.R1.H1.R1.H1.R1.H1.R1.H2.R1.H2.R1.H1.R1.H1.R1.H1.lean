import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2441008 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1153061708850118878) (lf 286739) (lf 286739)) (node (lf 10920724719606218145828) (lf 119858847760436) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55531042021443) (lf 1585320401323032608)) (node (node (lf 99516339658901) (lf 3244315) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 131957099724906) (lf 4228259887) (lf 4228259887)) (lf 14027432139) (lf 1117024664621449384)) (node (node (lf 102815008776339) (lf 3244363) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447573) (lf 1531274456545656852) (lf 9298240007368016167116)) (node (node (lf 123156108116120) (lf 3457393) (lf 123156108116120) (lf 123156108116120)) (lf 68723570810925) (lf 51133398294605) (lf 811091))) (node (node (node (lf 147339658756124) (lf 1157564759124410592) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560118009301034123400) (lf 2031736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5839052867) (lf 7181475939)) (node (node (lf 118208171548823) (lf 3424553) (lf 118208171548823) (lf 118208171548823)) (lf 16040452263) (lf 7449731143) (lf 131407546245291)) (node (node (lf 6241361941) (lf 3473751) (lf 6241361941) (lf 6241361941)) (lf 8120639513) (lf 122610110881943) (lf 7449960495)) (node (node (lf 11476983971) (lf 3539321) (lf 11476983971) (lf 11476983971)) (lf 4228341807) (lf 53332690034775) (lf 25233924152))) (node (node (node (lf 3422724115) (lf 3547567) (lf 3422724115) (lf 3422724115)) (node (lf 129205167022243) (lf 125358553464916) (lf 129205167022243) (lf 129205167022243)) (lf 180325276237832) (lf 59930162274341)) (node (node (lf 10330428900450345582600) (lf 3391797) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 132503030833321) (lf 62128917192783) (lf 62129722712109)) (node (node (lf 4228112411) (lf 3408225) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051482) (lf 136903762026649) (lf 1144046262788145326)) (node (node (lf 10773348923201055662114) (lf 3539327) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 4228358193) (lf 105784551419033653416149022) (lf 1153058409375531192))) (node (node (node (lf 46730922074131) (lf 3293455) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315365933) (lf 128657491050586) (lf 7315365933) (lf 7315365933)) (lf 129206509461699) (lf 1062977070778040484)) (node (node (lf 7969822190145161576596) (lf 3440961) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 837768498751226002) (lf 5704933443) (lf 132507057873125)) (node (node (lf 1318945) (lf 3506535) (lf 1318945) (lf 1318945)) (lf 846779546229620890) (lf 50033349713947) (lf 141303419363561)) (node (node (lf 1026919682631073957) (lf 1376296) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 5033746499) (lf 140202699579599) (lf 210015244632158)))) (node (node (node (node (lf 1335443) (lf 1148553160883421374) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 131953475846196) (lf 128104447402149) (lf 128104447402149)) (lf 55531042086981) (lf 141302345490641)) (node (node (lf 810733705035423890) (lf 3211553) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7449468971) (lf 136355548954736) (lf 7449468971) (lf 7449468971)) (lf 15906513101) (lf 1925227)) (node (node (lf 837756402579759250) (lf 3211601) (lf 837756402579759250) (lf 837756402579759250)) (lf 828761849185206420) (lf 14497259668) (lf 9298226494919463764140)) (node (node (lf 3422855203) (lf 3391859) (lf 3422855203) (lf 3422855203)) (lf 103916399665309) (lf 68725718605853) (lf 2023651))) (node (node (node (lf 13691617436) (lf 3162371) (lf 13691617436) (lf 13691617436)) (node (lf 58827831894059) (lf 117660227125306) (lf 58827831894059) (lf 58827831894059)) (lf 712775) (lf 811075)) (node (node (lf 117658348609682) (lf 3195179) (lf 117658348609682) (lf 117658348609682)) (lf 26941189365801) (lf 14966989007) (lf 131407411962059)) (node (node (lf 10537361557) (lf 3391835) (lf 10537361557) (lf 10537361557)) (lf 136901614280857) (lf 999917878962077846) (lf 8523735087)) (node (node (lf 15235113123) (lf 3391869) (lf 15235113123) (lf 15235113123)) (lf 8523341855) (lf 53332690001999) (lf 141303956299961))) (node (node (node (lf 5570224147) (lf 3227913) (lf 5570224147) (lf 5570224147)) (node (lf 1053944578930204834) (lf 138552693194836) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 58829979639883) (lf 1603340847750348836)) (node (node (lf 101715631349911) (lf 3522869) (lf 101715631349911) (lf 101715631349911)) (lf 1466419) (lf 7584096337) (lf 68726792478797)) (node (node (lf 6375858207) (lf 3514795) (lf 6375858207) (lf 6375858207)) (lf 105016045559979) (lf 1117012018962530456) (lf 62129856946225)) (node (node (lf 125905424130211) (lf 102264782405656) (lf 125905424130211) (lf 125905424130211)) (lf 4094107681) (lf 140202833862875) (lf 208915598770236))) (node (node (node (lf 46731190542357) (lf 3227925) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 139652607492186) (lf 12684992683) (lf 12684992683)) (lf 1053955576194228418) (lf 7449894983)) (node (node (lf 1269787) (lf 3391811) (lf 1269787) (lf 1269787)) (lf 29140480991253) (lf 5839151123) (lf 139104127639781)) (node (node (lf 6509830175) (lf 3457387) (lf 6509830175) (lf 6509830175)) (lf 4094124077) (lf 12765561280206010400794) (lf 132507057856721)) (node (node (lf 3154452519) (lf 119858042454056) (lf 3154452519) (lf 3154452519)) (lf 13356277955) (lf 9371954918371161194654) (lf 1720444884026638398)))) (node (node (node (node (lf 1122313) (lf 141304358969585) (lf 1122313) (lf 1122313)) (node (lf 101716705222821) (lf 1523770) (lf 101716705222821) (lf 101716705222821)) (lf 125908377182403) (lf 1153045214564909264)) (node (node (lf 954862087519273109) (lf 3227941) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11879702699) (lf 139654620758136) (lf 11879702699) (lf 11879702699)) (lf 5436465227) (lf 59930565173291)) (node (node (lf 2214830107) (lf 3375445) (lf 2214830107) (lf 2214830107)) (lf 3825639465) (lf 1761367) (lf 69826572574827)) (node (node (lf 6644097059) (lf 3539315) (lf 6644097059) (lf 6644097059)) (lf 139100905971885) (lf 68725987057741) (lf 17114800375))) (node (node (node (lf 148439304618014) (lf 3227907) (lf 148439304618014) (lf 148439304618014)) (node (lf 102816082665643) (lf 128655343566906) (lf 102816082665643) (lf 102816082665643)) (lf 13826056386) (lf 15772459235)) (node (node (lf 18143619768329) (lf 3457325) (lf 18143619768329) (lf 18143619768329)) (lf 3288703017) (lf 16040714443) (lf 1071986469458690218)) (node (node (lf 12684861589) (lf 3277149) (lf 12684861589) (lf 12684861589)) (lf 136351858458776) (lf 123709622509781) (lf 132507192090799)) (node (node (lf 55528088969251) (lf 3506557) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866543) (lf 69825498701855) (lf 141303956185305))) (node (node (node (lf 10403094675) (lf 3244301) (lf 10403094675) (lf 10403094675)) (node (lf 3020251173) (lf 125358687682646) (lf 3020251173) (lf 3020251173)) (lf 12175328519692063703115) (lf 130307497681093)) (node (node (lf 101715631349909) (lf 3473723) (lf 101715631349909) (lf 101715631349909)) (lf 3959840803) (lf 132506252353743) (lf 62129722662957)) (node (node (lf 14966595743) (lf 3424613) (lf 14966595743) (lf 14966595743)) (lf 103916399583387) (lf 52233044189267) (lf 1657386792662171696)) (node (node (lf 99517413531813) (lf 123155503644696) (lf 99517413531813) (lf 99517413531813)) (lf 1441185969646010400) (lf 123710025162911) (lf 141304224653501))) (node (node (node (lf 10182981046451145187346) (lf 3277079) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15906250925) (lf 136354475212896) (lf 15906250925) (lf 15906250925)) (lf 6241755211) (lf 196819158614054)) (node (node (lf 50031738707987) (lf 3375433) (lf 50031738707987) (lf 50031738707987)) (lf 11363464594523139899412) (lf 1744981) (lf 139104127639725)) (node (node (lf 6509830169) (lf 3309933) (lf 6509830169) (lf 6509830169)) (lf 68723570860085) (lf 14899962010) (lf 141303419314353)) (node (node (lf 11275657378) (lf 131952670539816) (lf 11275657378) (lf 11275657378)) (lf 15235342531) (lf 1843297) (lf 141304358953151)))) (node (node (node (node (lf 1376393) (lf 141304224751841) (lf 1376393) (lf 1376393)) (node (lf 6789194545579406164104) (lf 1835104) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125358554259650) (lf 9445746397715736690848)) (node (node (lf 1252017190694215698) (lf 3227943) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 11745452199) (lf 5302214727) (lf 13355938164705535279146)) (node (node (lf 2214830101) (lf 3490133) (lf 2214830101) (lf 2214830101)) (lf 66524279119913) (lf 1540282755446259734) (lf 69826572574799)) (node (node (lf 11208532131) (lf 3424633) (lf 11208532131) (lf 11208532131)) (lf 1135011022429913244) (lf 105180088500219139439820828) (lf 2039929))) (node (node (node (lf 13825851550) (lf 3416479) (lf 13825851550) (lf 13825851550)) (node (lf 129205167038635) (lf 139650460008506) (lf 129205167038635) (lf 129205167038635)) (lf 5436399625) (lf 15772442787)) (node (node (lf 10330320810210796666888) (lf 3244337) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11216124826914795126824) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 2214846487) (lf 3277151) (lf 2214846487) (lf 2214846487)) (lf 34638710399003) (lf 123709622509721) (lf 140203773485231)) (node (node (lf 55528357437477) (lf 3408255) (lf 55528357437477) (lf 55528357437477)) (lf 139650796044446) (lf 69825364451407) (lf 1153058410315186392))) (node (node (node (lf 12013756563) (lf 3162383) (lf 12013756563) (lf 12013756563)) (node (lf 4094042157) (lf 138552827412566) (lf 4094042157) (lf 4094042157)) (lf 120410282221763) (lf 130307766132901)) (node (node (lf 119309428007061) (lf 3277119) (lf 119309428007061) (lf 119309428007061)) (lf 12148170915) (lf 131956429430990) (lf 68726792429613)) (node (node (lf 12819095703) (lf 3359079) (lf 12819095703) (lf 12819095703)) (lf 102816351084699) (lf 51133398278171) (lf 132507192107241)) (node (node (lf 810742502202319010) (lf 136349643374616) (lf 810742502202319010) (lf 810742502202319010)) (lf 1597507) (lf 140202699612375) (lf 16980476092))) (node (node (node (lf 117108257235091) (lf 3490073) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707709976289488486564) (lf 131956697071716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315529805) (lf 132506789388457)) (node (node (lf 120407194837147) (lf 3490121) (lf 120407194837147) (lf 120407194837147)) (lf 103915996995749) (lf 1531274456545771588) (lf 139104396091597)) (node (node (lf 123705863938201) (lf 3309935) (lf 123705863938201) (lf 123705863938201)) (lf 4094074909) (lf 53332555817045) (lf 8892402629997261095088)) (node (node (lf 26940786663461) (lf 1474612) (lf 26940786663461) (lf 26940786663461)) (lf 5704818755) (lf 53332555735073) (lf 140204310388959))))) (node (node (node (node (node (lf 548883) (lf 1153061708850118846) (lf 548883) (lf 548883)) (node (lf 10920724715757726105608) (lf 123157382692916) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5704884293) (lf 123710025179345)) (node (node (lf 117108525703317) (lf 3277083) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 136355146301546) (lf 7449485359) (lf 7449485359)) (lf 13758980293) (lf 131957033566376)) (node (node (lf 120407194820755) (lf 3293515) (lf 120407194820755) (lf 120407194820755)) (lf 103915996881045) (lf 119311307415701) (lf 9298240007368016167084)) (node (node (lf 1335331) (lf 3482023) (lf 1335331) (lf 1335331)) (lf 68723570810909) (lf 68725718605909) (lf 811059))) (node (node (node (lf 1417373) (lf 1157564759124345056) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 2064508) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 581699) (lf 6778806339)) (node (node (lf 118208171532435) (lf 3457321) (lf 118208171532435) (lf 118208171532435)) (lf 16040583343) (lf 7449862223) (lf 130307900334283)) (node (node (lf 6241624093) (lf 3490135) (lf 6241624093) (lf 6241624093)) (lf 66524279021593) (lf 122609976533143) (lf 69826438324303)) (node (node (lf 12013854883) (lf 3187075) (lf 12013854883) (lf 12013854883)) (lf 4228341791) (lf 53332690034767) (lf 25233924152))) (node (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (node (lf 837765199746654370) (lf 128657088397396) (lf 837765199746654370) (lf 837765199746654370)) (lf 180325276221448) (lf 1603340847750594628)) (node (node (lf 88520954929301) (lf 3424565) (lf 88520954929301) (lf 88520954929301)) (lf 97318457409704) (lf 6510223437) (lf 68726792478821)) (node (node (lf 6375596059) (lf 3440993) (lf 6375596059) (lf 6375596059)) (lf 11584834534455803985946) (lf 136904298930329) (lf 1144045712696787118)) (node (node (lf 10773348927599370608674) (lf 92369177608216) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 4228358177) (lf 105785658228184424664121374) (lf 2072701))) (node (node (node (lf 46731190509587) (lf 3326223) (lf 46731190509587) (lf 46731190509587)) (node (lf 90673421238059478307651620) (lf 131956025983066) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 129207314800843) (lf 1044961022799544484)) (node (node (lf 7969822186296669536392) (lf 3473729) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1482805) (lf 5704933395) (lf 139104396091627)) (node (node (lf 2214846493) (lf 3359083) (lf 2214846493) (lf 2214846493)) (lf 855786745484361882) (lf 12765570287955625001034) (lf 132507192074449)) (node (node (lf 1368103) (lf 102265856147496) (lf 1368103) (lf 1368103)) (lf 6644359235) (lf 140202699579551) (lf 210015244632126)))) (node (node (node (node (lf 1597587) (lf 141304359002361) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 136351522422836) (lf 128104984289447) (lf 128104984289447)) (lf 11953940565911115702338) (lf 123710025113761)) (node (node (lf 954848893111279762) (lf 3277089) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228243495) (lf 138554572243056) (lf 4228243495) (lf 4228243495)) (lf 15906480325) (lf 61030211084363)) (node (node (lf 981871590655615122) (lf 3342673) (lf 981871590655615122) (lf 981871590655615122)) (lf 846776247694688404) (lf 118761551593620) (lf 9298240007367613317292)) (node (node (lf 6644080675) (lf 3424627) (lf 6644080675) (lf 6644080675)) (lf 139100906021045) (lf 53332555767885) (lf 2023603))) (node (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 119859250413626) (lf 58827831861283) (lf 58827831861283)) (lf 5839052867) (lf 811043)) (node (node (lf 1253401) (lf 3244331) (lf 1253401) (lf 1253401)) (lf 3288719401) (lf 16040730831) (lf 131407411765419)) (node (node (lf 12684861595) (lf 3440987) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 1108007568621101206) (lf 110621361578709332567638062)) (node (node (lf 8338730055520019054755) (lf 3416479) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705583) (lf 69825498701911) (lf 136905775456473))) (node (node (node (lf 3422773267) (lf 3260681) (lf 3422773267) (lf 3422773267)) (node (lf 1053944579064422562) (lf 139652204838996) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 58829979607107) (lf 130307766132963)) (node (node (lf 119307817394327) (lf 3359035) (lf 119307817394327) (lf 119307817394327)) (lf 3959857203) (lf 12396716473473078771788) (lf 68726792478765)) (node (node (lf 10805829787) (lf 3539297) (lf 10805829787) (lf 10805829787)) (lf 105016045559963) (lf 1117015867454570648) (lf 62129856716849)) (node (node (lf 99517413499043) (lf 116558433779736) (lf 99517413499043) (lf 99517413499043)) (lf 4094042145) (lf 123710025195679) (lf 208915598639164))) (node (node (node (lf 46732801155093) (lf 3277077) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218155) (lf 125359358771296) (lf 15906218155) (lf 15906218155)) (lf 1679437) (lf 7449665575)) (node (node (lf 50031738724379) (lf 3457347) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608782372) (lf 6107586627) (lf 130307900350669)) (node (node (lf 2214830105) (lf 3178861) (lf 2214830105) (lf 2214830105)) (lf 8389107771) (lf 12765570287405265141786) (lf 132507057856689)) (node (node (lf 3154436131) (lf 123156577386536) (lf 3154436131) (lf 3154436131)) (lf 13624713411) (lf 9371954918371161129118) (lf 1720444884026638398)))) (node (node (node (node (lf 2751668233) (lf 141304358969569) (lf 2751668233) (lf 2751668233)) (node (lf 128105521160357) (lf 1736788) (lf 128105521160357) (lf 128105521160357)) (lf 125908377247941) (lf 1013431976446263456)) (node (node (lf 1237015) (lf 3309861) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 139654889193596) (lf 11879702695) (lf 11879702695)) (lf 5436465223) (lf 61030076801067)) (node (node (lf 1946378261) (lf 3391829) (lf 1946378261) (lf 1946378261)) (lf 3825639449) (lf 1540282755446358086) (lf 8523751535)) (node (node (lf 3422904355) (lf 3252619) (lf 3422904355) (lf 3422904355)) (lf 139100905971869) (lf 68725987057693) (lf 16712130775))) (node (node (node (lf 1433759) (lf 3260675) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 131953878499386) (lf 129204361732267) (lf 129204361732267)) (lf 14362927298) (lf 15369789635)) (node (node (lf 31337759301641) (lf 3522861) (lf 31337759301641) (lf 31337759301641)) (lf 62125695672361) (lf 14966972615) (lf 1071986469458493610)) (node (node (lf 846764701413228692) (lf 3342685) (lf 846764701413228692) (lf 846764701413228692)) (lf 136351858360472) (lf 136903762043093) (lf 140203907735759)) (node (node (lf 29140078338083) (lf 3539325) (lf 29140078338083) (lf 29140078338083)) (lf 140200551866527) (lf 52232909938767) (lf 141303956185273))) (node (node (node (lf 12013707411) (lf 3260685) (lf 12013707411) (lf 12013707411)) (node (lf 4094009387) (lf 128657222615126) (lf 4094009387) (lf 4094009387)) (lf 113813212455107) (lf 130307497681061)) (node (node (lf 119307817394325) (lf 3522875) (lf 119307817394325) (lf 119307817394325)) (lf 3959840787) (lf 132506252353741) (lf 68727060930637)) (node (node (lf 10671579287) (lf 3457381) (lf 10671579287) (lf 10671579287)) (lf 105015911276715) (lf 52233044189259) (lf 13577312605488510795824)) (node (node (lf 125905692598437) (lf 125354526933016) (lf 125905692598437) (lf 125905692598437)) (lf 1441185969645944864) (lf 140202833862863) (lf 17181941996))) (node (node (node (lf 10182981059645553156114) (lf 3375385) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12684992677) (lf 138553498501216) (lf 12684992677) (lf 12684992677)) (lf 7315497035) (lf 196819963920422)) (node (node (lf 10404224882845128286226) (lf 3408201) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464596172608667668) (lf 51132995625029) (lf 139104396091621)) (node (node (lf 10625756950164884652056) (lf 3342701) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 68723570860077) (lf 122060489179290) (lf 132506789224625)) (node (node (lf 11678318759) (lf 136350717116456) (lf 11678318759) (lf 11678318759)) (lf 15235375299) (lf 53332690051153) (lf 141304358887647)))) (node (node (node (node (lf 368669) (lf 141304224686305) (lf 368669) (lf 368669)) (node (lf 8560118009301034123428) (lf 1867876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1026937276964839618) (lf 1153045214162190496)) (node (node (lf 1252047977422446610) (lf 3309863) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 12819226795) (lf 6375989323) (lf 13355929156955920744490)) (node (node (lf 4093911069) (lf 3359063) (lf 4093911069) (lf 4093911069)) (lf 66524279119897) (lf 12617996332616565440534) (lf 69826572574767)) (node (node (lf 11476967587) (lf 3449251) (lf 11476967587) (lf 11476967587)) (lf 1135011022429847708) (lf 105181121531399715726917660) (lf 3080313))) (node (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 117661971955796) (lf 102816082649251) (lf 102816082649251)) (lf 5436383241) (lf 1053967672365564066)) (node (node (lf 10330428900450345598996) (lf 3309873) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 97318524526761) (lf 1712209) (lf 62129722712165)) (node (node (lf 4228128799) (lf 3318163) (lf 4228128799) (lf 4228128799)) (lf 33539064487963) (lf 136903762043033) (lf 1144046262788374734)) (node (node (lf 55528894308389) (lf 3441023) (lf 55528894308389) (lf 55528894308389)) (lf 1144019321196232862) (lf 69825364451359) (lf 1153058410315186360))) (node (node (node (lf 801725406134829203) (lf 3211535) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7315267629) (lf 139652339056726) (lf 7315267629) (lf 7315267629)) (lf 129206375243971) (lf 128108474179749)) (node (node (lf 119307817394313) (lf 3350935) (lf 119307817394313) (lf 119307817394313)) (lf 12148170899) (lf 131956429430988) (lf 110016382146554406048989228)) (node (node (lf 14966579351) (lf 3408231) (lf 14966579351) (lf 14966579351)) (lf 855787295844221098) (lf 51133398212635) (lf 141303419363565)) (node (node (lf 1026915284316102818) (lf 138548666662936) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 4765294659) (lf 122610245099679) (lf 140754468831420))) (node (node (node (lf 99516339626131) (lf 3522841) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 136354743648356) (lf 1433647) (lf 1433647)) (lf 6241755205) (lf 136904835899561)) (node (node (lf 102814874558611) (lf 3539273) (lf 102814874558611) (lf 102814874558611)) (lf 103915996995733) (lf 1531274456545771540) (lf 139104396091565)) (node (node (lf 88521290514584) (lf 3375473) (lf 88521290514584) (lf 88521290514584)) (lf 8389107765) (lf 53332555817037) (lf 9445818464107209818288)) (node (node (lf 22542605918217) (lf 102266661453876) (lf 22542605918217) (lf 22542605918217)) (lf 6778560579) (lf 1585320401457348688) (lf 140204310388927))))) (node (node (node (node (node (lf 548899) (lf 1153061708849987774) (lf 548899) (lf 548899)) (node (lf 10920724719606218145800) (lf 125356405981236) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 6778626117) (lf 141302345490649)) (node (node (lf 117110136316053) (lf 3490077) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154468903) (lf 138554169589866) (lf 3154468903) (lf 3154468903)) (lf 15906480331) (lf 136355080077480)) (node (node (lf 120409073901723) (lf 3342667) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163571364) (lf 14497259716) (lf 8855504637150434525356)) (node (node (lf 2617548835) (lf 3506545) (lf 2617548835) (lf 2617548835)) (lf 95509714816837451367415836) (lf 51133398294557) (lf 679987))) (node (node (node (lf 1679517) (lf 1157564758855909600) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 2080894) (lf 1400875) (lf 1400875)) (lf 5839118407) (lf 6778806307)) (node (node (lf 86871620378770) (lf 3522857) (lf 86871620378770) (lf 86871620378770)) (lf 8781505959783715651750) (lf 14027448523) (lf 130307900334251)) (node (node (lf 85837127663781805736280084) (lf 3539287) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101716973658265) (lf 135804653068439) (lf 69826438324271)) (node (node (lf 15235080355) (lf 3219847) (lf 15235080355) (lf 15235080355)) (lf 8523341883) (lf 69825498701915) (lf 141303956300009))) (node (node (node (lf 1812127763) (lf 3178761) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 131955623329876) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1663051) (lf 1603340847750594596)) (node (node (lf 101715094462613) (lf 3473717) (lf 101715094462613) (lf 101715094462613)) (lf 131953275027628) (lf 7583965261) (lf 59930565189709)) (node (node (lf 4228112407) (lf 3473761) (lf 4228112407) (lf 4228112407)) (lf 11584825526706189451290) (lf 1117015867454570708) (lf 1974385)) (node (node (lf 95119098552483) (lf 98966247473176) (lf 95119098552483) (lf 95119098552483)) (lf 4228325409) (lf 123710025195735) (lf 68726792364093))) (node (node (node (lf 46732801122323) (lf 3178773) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 136354072559706) (lf 11879686315) (lf 11879686315)) (lf 129207314768067) (lf 1062975421309026468)) (node (node (lf 7969822190145161576584) (lf 3522881) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661834789) (lf 6107619411) (lf 132507057873101)) (node (node (lf 2214846489) (lf 3391851) (lf 2214846489) (lf 2214846489)) (lf 1548349) (lf 12765570287955625000986) (lf 132507192074417)) (node (node (lf 25841275035683) (lf 116559507521576) (lf 25841275035683) (lf 25841275035683)) (lf 6644392003) (lf 9371954918371161194702) (lf 210015244501054)))) (node (node (node (node (lf 1597603) (lf 141304359002353) (lf 1597603) (lf 1597603)) (node (lf 128105521160359) (lf 138550545711156) (lf 128105521160359) (lf 128105521160359)) (lf 117111747289283) (lf 141302345490593)) (node (node (lf 954862087250813074) (lf 3457315) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7449468967) (lf 139654083887216) (lf 7449468967) (lf 7449468967)) (lf 1062963875027697860) (lf 61030211084331)) (node (node (lf 981886983952621714) (lf 3162451) (lf 981886983952621714) (lf 981886983952621714)) (lf 846777897163456660) (lf 14295793812) (lf 1957999)) (node (node (lf 2886000675) (lf 3473779) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 68725987057749) (lf 1859763))) (node (node (node (lf 647199) (lf 3195139) (lf 647199) (lf 647199)) (node (lf 10994520702001000833058) (lf 123157785346106) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5839118407) (lf 7181459523)) (node (node (lf 13745439023113) (lf 3260715) (lf 13745439023113) (lf 13745439023113)) (lf 62125695688745) (lf 13893198023) (lf 129207851638955)) (node (node (lf 10805813397) (lf 3490139) (lf 10805813397) (lf 10805813397)) (lf 101716906541208) (lf 1108004270018969750) (lf 140203907735787)) (node (node (lf 1351717) (lf 3441021) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 53332690001951) (lf 136905775456441))) (node (node (node (lf 5570256915) (lf 3178765) (lf 5570256915) (lf 5570256915)) (node (lf 1417261) (lf 119861129461846) (lf 1417261) (lf 1417261)) (lf 12175256455500821782594) (lf 128108474425541)) (node (node (lf 119307280507017) (lf 3391803) (lf 119307280507017) (lf 119307280507017)) (lf 3557187619) (lf 123709085573325) (lf 68727060930661)) (node (node (lf 10805829783) (lf 3375461) (lf 10805829783) (lf 10805829783)) (lf 103916399648939) (lf 1117015867454554264) (lf 62129722499121)) (node (node (lf 125905692565667) (lf 117657945423896) (lf 125905692565667) (lf 125905692565667)) (lf 3825606689) (lf 123710025162959) (lf 1711436585126035516))) (node (node (node (lf 46732801187861) (lf 3293461) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 128657893703776) (lf 11879686309) (lf 11879686309)) (lf 5436448843) (lf 196819964149830)) (node (node (lf 32437673615379) (lf 3490115) (lf 32437673615379) (lf 32437673615379)) (lf 11363464596172608782356) (lf 6107586579) (lf 130307900350637)) (node (node (lf 53328528777241) (lf 3195245) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504365) (lf 122610245001371) (lf 141303419347153)) (node (node (lf 1324083581899038754) (lf 125355600674856) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 15235326147) (lf 9371954918370892693662) (lf 141304358953199)))) (node (node (node (node (lf 145138219417609) (lf 141304358904033) (lf 145138219417609) (lf 145138219417609)) (node (lf 128104447385737) (lf 1753174) (lf 128104447385737) (lf 128104447385737)) (lf 116561924366530) (lf 1153045214564909216)) (node (node (lf 47830433718291) (lf 3162407) (lf 47830433718291) (lf 47830433718291)) (lf 12819243183) (lf 6376005711) (lf 13355938164705535475786)) (node (node (lf 4093878299) (lf 3424597) (lf 4093878299) (lf 4093878299)) (lf 8120639541) (lf 1540282755446358038) (lf 7584211023)) (node (node (lf 6644129827) (lf 3375481) (lf 6644129827) (lf 6644129827)) (lf 851282596235411612) (lf 68725718556749) (lf 17114783959))) (node (node (node (lf 1695903) (lf 3293443) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 136351925076026) (lf 102815948431523) (lf 102815948431523)) (lf 14362984647) (lf 15369789603)) (node (node (lf 18143619751945) (lf 3178801) (lf 18143619751945) (lf 18143619751945)) (lf 7583703085) (lf 16040714439) (lf 1062978719843958954)) (node (node (lf 1302559) (lf 3162463) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 119311441764505) (lf 140203907735727)) (node (node (lf 55528894275619) (lf 3359103) (lf 55528894275619) (lf 55528894275619)) (lf 105015844126878) (lf 69825364451415) (lf 141303956054201))) (node (node (node (lf 10403111059) (lf 3293453) (lf 10403111059) (lf 10403111059)) (node (lf 7315234859) (lf 131955757547606) (lf 7315234859) (lf 7315234859)) (lf 120410416455883) (lf 125909316706469)) (node (node (lf 101715094446217) (lf 3277117) (lf 101715094446217) (lf 101715094446217)) (lf 11289668610479358230546) (lf 123159329751244) (lf 68727060930605)) (node (node (lf 12819095707) (lf 3506533) (lf 12819095707) (lf 12819095707)) (lf 105015911276699) (lf 52233044189211) (lf 1657386792661942320)) (node (node (lf 125906229469349) (lf 128653061865496) (lf 125906229469349) (lf 125906229469349)) (lf 1441185969377509408) (lf 140202833862815) (lf 140754468831420))) (node (node (node (lf 86321931657363) (lf 3408153) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218149) (lf 139653010145376) (lf 15906218149) (lf 15906218149)) (lf 5436448837) (lf 1612349146315407398)) (node (node (lf 10404368998033204142098) (lf 3424585) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447603) (lf 51132995624981) (lf 132507057823949)) (node (node (lf 123705863954589) (lf 3162479) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860061) (lf 14698496154) (lf 9445818464107210014928)) (node (node (lf 11678310562) (lf 138549740404776) (lf 11678310562) (lf 11678310562)) (lf 1017924579749298371) (lf 53332690051105) (lf 141304358887615)))) (node (node (node (node (lf 630813) (lf 141303956250849) (lf 630813) (lf 630813)) (node (lf 8560081976655523119240) (lf 1917034) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125358554316997) (lf 1859683)) (node (node (lf 87421443301523) (lf 3375401) (lf 87421443301523) (lf 87421443301523)) (lf 16040452267) (lf 7449731147) (lf 13355938164155175485482)) (node (node (lf 6241394717) (lf 3408215) (lf 6241394717) (lf 6241394717)) (lf 3825541145) (lf 122610110881991) (lf 8523735147)) (node (node (lf 12013838499) (lf 3473785) (lf 12013838499) (lf 12013838499)) (lf 1135011022027194524) (lf 105181121531399715324264476) (lf 25233924152))) (node (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 119860995244116) (lf 129204361715875) (lf 129204361715875)) (lf 180325276237892) (lf 1876069)) (node (node (lf 10330428896601853558792) (lf 3227955) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 132503030849709) (lf 6510223439) (lf 68727060930667)) (node (node (lf 6375612447) (lf 3342687) (lf 6375612447) (lf 6375612447)) (lf 34638576115739) (lf 136904298930389) (lf 1144046262788374702)) (node (node (lf 55528894341157) (lf 3473791) (lf 55528894341157) (lf 55528894341157)) (lf 139650795946142) (lf 69825364418639) (lf 1153058410315055288))) (node (node (node (lf 1220629) (lf 3244303) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 123159932829786) (lf 4094009381) (lf 4094009381)) (lf 129207314784459) (lf 130307497435301)) (node (node (lf 6789122479188201341064) (lf 3375425) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824099) (lf 5839167571) (lf 110016824881924623630434348)) (node (node (lf 14966841503) (lf 3424615) (lf 14966841503) (lf 14966841503)) (lf 855787295844221082) (lf 52232909905995) (lf 132507192107217)) (node (node (lf 1026919682362613922) (lf 139648178307096) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 5033730115) (lf 140202699612367) (lf 2089087))) (node (node (node (lf 117108525670547) (lf 3162395) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719403) (lf 138553766936676) (lf 3288719403) (lf 3288719403)) (lf 7315497029) (lf 136905372803241)) (node (node (lf 120407060603027) (lf 3162443) (lf 120407060603027) (lf 120407060603027)) (lf 99517816152213) (lf 1531270608053633044) (lf 139104127590605)) (node (node (lf 123156108132508) (lf 3408241) (lf 123156108132508) (lf 123156108132508)) (lf 8389107757) (lf 68725987057755) (lf 9445818464106941382832)) (node (node (lf 31339370061863) (lf 116560312827956) (lf 31339370061863) (lf 31339370061863)) (lf 46734412128323) (lf 1585320401457348640) (lf 140204310257855))))) (node (node (node (node (node (lf 141841429446674) (lf 1153061708313116862) (lf 141841429446674) (lf 141841429446674)) (node (lf 10920724719606218129416) (lf 128654940913716) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 6778691653) (lf 123710025179297)) (node (node (lf 117110136348821) (lf 3178785) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243499) (lf 139653681234026) (lf 4228243499) (lf 4228243499)) (lf 14027432133) (lf 136355549880488)) (node (node (lf 120409073868947) (lf 3178833) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571348) (lf 118761551593620) (lf 9298240007368015970476)) (node (node (lf 2885984291) (lf 3359091) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 68725718605901) (lf 203416228479026))) (node (node (node (lf 1679533) (lf 1157563659344281824) (lf 1679533) (lf 1679533)) (node (lf 58827831877675) (lf 116560715481146) (lf 58827831877675) (lf 58827831877675)) (lf 647239) (lf 876643)) (node (node (lf 117658348617879) (lf 3162411) (lf 117658348617879) (lf 117658348617879)) (lf 1450033) (lf 14027448519) (lf 130307900137643)) (node (node (lf 10805813403) (lf 3359067) (lf 10805813403) (lf 10805813403)) (lf 136901614280873) (lf 1108007568621101254) (lf 8523735119)) (node (node (lf 12013887651) (lf 3375485) (lf 12013887651) (lf 12013887651)) (lf 8523341871) (lf 53332690034719) (lf 141303956299993))) (node (node (node (lf 3422740499) (lf 3211529) (lf 3422740499) (lf 3422740499)) (node (lf 1053944579064430763) (lf 136353669906516) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 58829979623499) (lf 1603336999258325028)) (node (node (lf 119307280507029) (lf 3506485) (lf 119307280507029) (lf 119307280507029)) (lf 131953275011240) (lf 62128917192781) (lf 59930565189677)) (node (node (lf 6375596055) (lf 3490145) (lf 6375596055) (lf 6375596055)) (lf 11584834533905444192282) (lf 1008925627905638552) (lf 62129856946257)) (node (node (lf 99517145063587) (lf 1245208) (lf 99517145063587) (lf 99517145063587)) (lf 4228259873) (lf 123710025195727) (lf 208915598770268))) (node (node (node (lf 29139004497941) (lf 3195157) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 138553095848026) (lf 11611234469) (lf 11611234469)) (lf 981897982156300482) (lf 1062977070777794724)) (node (node (lf 7969822190145161560200) (lf 3547567) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661834773) (lf 5839151171) (lf 132507057873069)) (node (node (lf 53328528793625) (lf 3441003) (lf 53328528793625) (lf 53328528793625)) (lf 4094124085) (lf 12765570287955624935450) (lf 141303419347177)) (node (node (lf 2751782947) (lf 117659019165736) (lf 2751782947) (lf 2751782947)) (lf 97322144410151951708749891) (lf 8265145767599913156766) (lf 1720444884026638398)))) (node (node (node (node (lf 13020446866) (lf 141304359002337) (lf 13020446866) (lf 13020446866)) (node (lf 128104447402121) (lf 139650057355316) (lf 128104447402121) (lf 128104447402121)) (lf 125907840311491) (lf 141302345441441)) (node (node (lf 954862087519248530) (lf 3178789) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449600047) (lf 138555109113976) (lf 7449600047) (lf 7449600047)) (lf 1695823) (lf 59930565173323)) (node (node (lf 1286173) (lf 3277139) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 118761551593620) (lf 7584211051)) (node (node (lf 3422871587) (lf 3506547) (lf 3422871587) (lf 3422871587)) (lf 139100906021021) (lf 53332555767837) (lf 16510632114))) (node (node (node (lf 647215) (lf 3219847) (lf 647215) (lf 647215)) (node (lf 10994736874783114616866) (lf 125356808634426) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 118211393151171) (lf 7181459491)) (node (node (lf 31337759301653) (lf 3309867) (lf 31337759301653) (lf 31337759301653)) (lf 7583703087) (lf 14966972619) (lf 1071986469458690250)) (node (node (lf 12684894365) (lf 3195229) (lf 12684894365) (lf 12684894365)) (lf 136351858458792) (lf 1108007568553853078) (lf 132507192090831)) (node (node (lf 29139809902627) (lf 3473789) (lf 29139809902627) (lf 29139809902627)) (lf 11732696719070832476190) (lf 69825498701903) (lf 136905775325369))) (node (node (node (lf 10134659219) (lf 3195149) (lf 10134659219) (lf 10134659219)) (node (lf 3288703019) (lf 123159664394326) (lf 3288703019) (lf 3288703019)) (lf 12175328513094859710530) (lf 128108474425509)) (node (node (lf 119309428007063) (lf 3440955) (lf 119309428007063) (lf 119309428007063)) (lf 3557187603) (lf 132505178595533) (lf 62129722662989)) (node (node (lf 12819112095) (lf 3391845) (lf 12819112095) (lf 12819112095)) (lf 103916399648923) (lf 1794139) (lf 1657386792662171728)) (node (node (lf 125906229436579) (lf 119856968712216) (lf 125906229436579) (lf 125906229436579)) (lf 1441185969646010416) (lf 140202833862871) (lf 1711436585126035516))) (node (node (node (lf 10182836931263069331474) (lf 3211543) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12685025453) (lf 131956428636256) (lf 12685025453) (lf 12685025453)) (lf 5167996997) (lf 196819964149798)) (node (node (lf 50031738740763) (lf 3178821) (lf 50031738740763) (lf 50031738740763)) (lf 11363446580124630417428) (lf 102157552558725185994768402) (lf 139104127639757)) (node (node (lf 6509830173) (lf 3244397) (lf 6509830173) (lf 6509830173)) (lf 33539064504349) (lf 14899962058) (lf 141303419314385)) (node (node (lf 96218610196643) (lf 128654135607336) (lf 96218610196643) (lf 96218610196643)) (lf 13624729795) (lf 9371950412022486253726) (lf 141304358953183)))) (node (node (node (node (lf 1245321) (lf 141304224751857) (lf 1245321) (lf 1245321)) (node (lf 128105521225897) (lf 1785946) (lf 128105521225897) (lf 128105521225897)) (lf 125358017388738) (lf 1153045214564843680)) (node (node (lf 47830836387863) (lf 3211559) (lf 47830836387863) (lf 47830836387863)) (lf 16040468655) (lf 7449747535) (lf 13355938164705535475754)) (node (node (lf 6241361947) (lf 3473749) (lf 6241361947) (lf 6241361947)) (lf 31339638497305) (lf 1540278906820018198) (lf 7584210991)) (node (node (lf 87650737709102135901454371) (lf 3408249) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1135011022429913260) (lf 68725718556701) (lf 139654621749462))) (node (node (node (lf 1695919) (lf 3350935) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 138550948364346) (lf 129204227498147) (lf 129204227498147)) (lf 5436399685) (lf 15772442819)) (node (node (lf 84626873552489231146975240) (lf 3211569) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 7583703081) (lf 16040845519) (lf 1071985919098699946)) (node (node (lf 2214846491) (lf 3211615) (lf 2214846491) (lf 2214846491)) (lf 34638710399019) (lf 136904298930391) (lf 140203773485263)) (node (node (lf 29140078370853) (lf 3383707) (lf 29140078370853) (lf 29140078370853)) (lf 139650796044462) (lf 52232909938719) (lf 136904835801273))) (node (node (node (lf 12013723795) (lf 3326221) (lf 12013723795) (lf 12013723795)) (node (lf 3288703013) (lf 136353804124246) (lf 3288703013) (lf 3288703013)) (lf 129206509478091) (lf 130307766132933)) (node (node (lf 119307280490633) (lf 3162431) (lf 119307280490633) (lf 119307280490633)) (lf 12550840499) (lf 131955422773452) (lf 68726792429645)) (node (node (lf 14966579355) (lf 3539301) (lf 14966579355) (lf 14966579355)) (lf 105015911211163) (lf 51133398278219) (lf 1657386792527724592)) (node (node (lf 125906229502117) (lf 131951596797976) (lf 125906229502117) (lf 125906229502117)) (lf 1441184869865881632) (lf 122610245099727) (lf 17181941948))) (node (node (node (lf 99516071190675) (lf 3424537) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906349229) (lf 128658162139236) (lf 15906349229) (lf 15906349229)) (lf 6241787981) (lf 136905372803301)) (node (node (lf 102815008792731) (lf 3457353) (lf 102815008792731) (lf 102815008792731)) (lf 101716973740181) (lf 46734814781461) (lf 132507057823917)) (node (node (lf 123705863954585) (lf 3285391) (lf 123705863954585) (lf 123705863954585)) (lf 4094074925) (lf 122060489179290) (lf 9445818464107210014896)) (node (node (lf 1384489) (lf 139649252048936) (lf 1384489) (lf 1384489)) (lf 1613893) (lf 53332689952801) (lf 141304358756543)))) (node (node (node (node (lf 630829) (lf 1157564759124410608) (lf 630829) (lf 630829)) (node (lf 8560118005452542083208) (lf 1966192) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1630279) (lf 827491)) (node (node (lf 118207768879251) (lf 3408169) (lf 118207768879251) (lf 118207768879251)) (lf 12819226791) (lf 6375989319) (lf 131407546245323)) (node (node (lf 4093878293) (lf 3424599) (lf 4093878293) (lf 4093878293)) (lf 8120639529) (lf 135804653084887) (lf 7449960527)) (node (node (lf 15235063971) (lf 3506553) (lf 15235063971) (lf 15235063971)) (lf 1564735) (lf 1826911) (lf 25233924152))) (node (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 123159530176596) (lf 129205167055019) (lf 129205167055019)) (lf 180324605132808) (lf 59930162520101)) (node (node (lf 10330428900450345598984) (lf 3375413) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 132503030849705) (lf 7583965263) (lf 62129722712141)) (node (node (lf 2080595991) (lf 3375457) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051498) (lf 123709622493337) (lf 1080995317913600174)) (node (node (lf 10773132750418941878306) (lf 3506559) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 4228358201) (lf 69825364418591) (lf 1121531562716496056))) (node (node (node (lf 29138736029715) (lf 3260687) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234853) (lf 125358956118106) (lf 7315234853) (lf 7315234853)) (lf 120410416439491) (lf 1062977070778040516)) (node (node (lf 7969714099905612644488) (lf 3408193) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824083) (lf 6107603027) (lf 110016824868412175078228012)) (node (node (lf 8191210140627843104918) (lf 3457383) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 52232909905947) (lf 132507192107185)) (node (node (lf 1026919682631049378) (lf 98967321215016) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 6644342851) (lf 140202699612319) (lf 69826438225983))) (node (node (node (lf 117110136283283) (lf 3195163) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 139653278580836) (lf 3288719399) (lf 3288719399)) (lf 7315628109) (lf 136355549880548)) (node (node (lf 120409073885339) (lf 3195211) (lf 120409073885339) (lf 120409073885339)) (lf 103916265447589) (lf 12544200348022960848916) (lf 139104127590573)) (node (node (lf 123156108132504) (lf 3441009) (lf 123156108132504) (lf 123156108132504)) (lf 8389107741) (lf 53332555816989) (lf 9445818463007429755056)) (node (node (lf 26940786647049) (lf 117659824472116) (lf 26940786647049) (lf 26940786647049)) (lf 55530505150531) (lf 1585320401457250336) (lf 140203773386943))))))
set_option maxRecDepth 524288 in
private def p2441008 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c1764baf80d62eba55ccab912b132c618a82cb06ce0baa426c84d004132be1bd8315174532b663287ca99572e843cf4aa7954e2662654c4dd194f01ac27d4ca5880e190a651c31b0f3d2b1e5be8642905720ac5634ca19086246c64fc4290a25327636187c699371e6c0358c99933e2dfc27d4c9786f61f2a64ac06b05d9324e31086c31923101c647c643154e2542646c6bd19171f1c632cc65135132262038c878c862dec27c4c85844e08ac2b2856301d603c4641c44b088e2b0247ecb6f0c891f9e1d287e68837268c47e439987d6120c20d43978732008c1cb4c0389a6300a640c057014931fe24484870cbd31f6585846698f729ac29b8a5098f30c5c63bc013018131d652d8533149531ce29a852c98e3265c637c3150f3d31b6580879a98d70a5c3ba4c6983de087a633c4fd1226319641c8c63932e1e6a630cbd30f3523de4c188f698bf1ae432f4c5d8b4217f262dcb73132d31663898c3298af0ca43de4c5586521eea5a3cb470cd9314e3e38c5196c6269a5c7c713171d313e3968b12989b26b43e34c4b908626d45fa4c4986f62d62623c5ab17ea31165a185129887266c48f4c4195ce144a61fc9b7123530f615b820698772ccc4a648d990be25dc46c4c398dc21e2461bc1d50cf21982615c393072230aa61ac627186710a43364c318c621ac2617c6310f1d30b60ea86790c621b843304be3892a2f8a615c6f9005124d64d1893490c724f441bc031106e218a614c3710681309e26485fe984b25644db88f0984713942d0856498431e343584c1f8b562f025f5cbeb0a01307648989ab1281306e3c284fc983317e42214c178992110a60ac59f0fc9304e1f484309823041c1b14c0f8dea00a2452c841114922864cd88a0981b2d8c4a64c0b8e4e1f82604cc010f95301e4da8843129a191a602cb7d1661300e37a877e97b71be45ed4c01954a230a5a3cb4712c12ffe552891497fb1c4c5fdc61f0cd92fe630f867097ef187c389866e97eb16ac3f24bf38fc62fc655c89b497df2d8c49f4b8b90062e2c4024bed853e00e25f5c9150c022fa641d894295b72b6c4da4be79182237a41fc83f133e1e7a5f2c5af0bfe2f8e24b87e0918326ac4604be197061f825efc8f317bb26ac4a74bdb8df600a25ecc99f10f3252443c4bd78f262ca25eacb410fc519d638e867497a720ec4cc487d934621f25e8c999133623825e7c7130fc52f360ae83bc97970b5c1ae4bc9806203d442d887f934a21fa5e3c6cd165d2f165db88be9787210c4da8bc18e261f825dfc79f177b2d943f24bbb8a2612843f04bb98e321f825dbc843136a1f925dac38b06b92ece4da884312f61d425d8c41300512ebe26e84fc91470dac3e5483d907a228a5d6c8bf136e261a5d5c5d71753118c2bb4ba7881a14125d2c6ff00512e4e3ca8b9297471e843e58ba1932e2e7e4d589a8973b15f441c89a90f952e6e5b188be973314cc3de489d913a26d25a4c7930a6e2d225cbc83912b52e562d287e4972714c45a4c5cf0a55080e5a482029723176c2974b8f908626d43f14b8d90b61ca401848c9908223225c5c5e317131cd401c4b87922620e45c2c9970f3d2e0e5b2879e97031e844cb89ab11820bba5bfc83f12312df627e8b7b92a6260c48b4b7992322dde4a488c696eb23cc5b9c9ab12252dc619387be96df2ba44624b6d8e4e1f8a5b5c1d504352da63898b678f461f8c5b2c99516c726dc4da4b618cda2d7e599899496bb26644cd897e96b717642974b598afa1f2a5abc4270cd92d5630f864696a723dc4c1899c96a314f43dc4899932622625a7c33f1197210c4654b4d90862d2e4ca87a09693228c41e899d0f412d1e21f88f9907e23e25a2c42d0a26128c3364b43923e2d064cd89ba967f189c3c34b3d89ca16cc216851296771e8457fcaff11812ce640e87b8966f220c456c97711592cd6165837105d52cce4db89589663101c3234b2f8c3e1912596c7911026150c3de4b2b89be1e1a594c5330a552c9e13e822c964b23f44d188ee9647198c330848b0dee00a2590c6630cc2122c20a4b1f896a2c5258ec2410d6d2c6e31086bb0d2d2c6631086c30d292c5e31086c3155a1a544d38963936e258a58ac2a300712c4e3c8881110012c46310869c961f12141358028961b12142ba489d936e2272585c4850fa52c261a78570960f0ecc1d88038960b18d43c74b038e6620344004b01929e2bfe4d5899695fb27440358a0295f7260c4af4af980ba13ea57bc2eb15eb06b43324af38f2a0ecc2f1880895e30d74577c15d0ae12bb6083857095d7190c574c83d12a52b9e56d891a95cb1f543f6878e95c70d743c5880295c3177c56fc5dd00712b7641c891309f52b6e421891095b3199432f867b03b12ade4218ab6957f001c0de8abe95af0e3c55a4ad58d621adc13b8ad3890a00a2568c29f03552b3e22e8028959b216c565c021105f20bc4274ac98e1e19ba563c829000d2b1631b84650d692b0e0368ac1800e2afe0108829157b268c4264abb92362ae642189950f352ade4ac866c956b1bc437780289567118c558c5dd0add2abe3668aad86f61f22555c007006220b44d2885a9553216c0184aa78f8e2a9641d89ac95471e1c3ce8987136e2652550c3ed07d61aba54fc1d50cc52a7654b8a9903aa2a6e18f89e095330c3c1828a97862a27e254ac1290051) (ReplayFast.packedGroup 6 0x20444a98e1b9bf2386639a83b11005385e2f08b029c1f0afc39a877c9c13178c2f0803892a720444a987d69a47137c6914bad8cee199a4a9c7931022383c3998735175a33d413b86f30df21d643dd87b9061e14ec4a985d90ae237de0958028975b0b2c70449538f321f0c6fb872d06ca254c52f89d314ee01ac3138b2b175a0bb270ac26f0729383e40887931b52200c2e785e10bc6383c1da82951c271ddc3be86f909a9383e4088793100636a42f185d90cee19f47058365076a0a543bd86b91bfa38347078e1185962842707ca1b15d60c445b74aeb8c3e27a457589e49c1b14cc2844aeb880e2bac5954e0b8ed21f4a704ca111bf300e458385e31009254e4068cf50eb21eec18786b90c3e0d94203864312a6260c46282ed00d6271a6fbc7330e6a37dc6fc8a1319ea37f470487591c021ee42998a1496df06ec5b78d549c13380452b80390a1a178c60988051c0705642974e018f221e5452b4dd19ba214ba6fdc00b001a373a6fcc72d1bf2187c39a87330e1a3804521803919ea04d435c8bdb021e0e3c0958a27059637ec51e84e51c05380630f8e009c0f04ac2ba4e0199ea37f4700850c9c0b10a43c38b970cd9380e3c3898d1312260c4d58969123a1a5434b8b3d088e089c7014e018e1a33d435c8e009c0708a455e485993462162575caeb13192dbe5b782ea9c030fdc2148c3a9bff0fac2344c3b8cda30ec3214dfd82622f6a6fccdf70e6a1cb453d8a7714821e443138cf50eb22f6c3dc838f025614cc29e8a2f14a229ac16584291bf234e42728a5f1bf72b842b84d398f0e34e42894df98b3e16842b88a5e9bef20344088a8e9beb209c4004975934625d2438c0310132217c4bb8870929f26ac4a74df385960baa6f8c4f916f6191a6f7c407087a2dd427c4ded835a2cba6f3c80b1bcd37ae3c888110f7137a615b87569087210c3364de78f2220026f2c6cd080e378e3e38bff09f124564cd891492a3266c4a84877933621da4afc95f13793786356857691eb266c47a4ddf823617f26eec6ad06c5376e02c81089bb30dec1764dd78c3e1b346524dd58e1a1ac26e9cafb12412d365a689589ba310c4005800d07e2373e170878e96831e1c3f08b41131537362d28bc09b931f946e489ba9b971b346454dc9933625745fe4dc79956228a6e2c70d0fc5370e16b8c2e9b830e944518b8f134d36fe3888d731a3136f615b87549b7726f46dcc7551303260c4c04db7885236d6264843c98b71e6c62d84f89b6710ec1034db189ca168448d4daf8f2a149a6d6c2db0f1d2dde2d28d50923324645bb82ec9b570e943f14da98f2a20026d3c39f16d13696018885b134a0ad442780209b4710a45fd4da18d7633f26cfc7130852367662287e090bb21740184b6196c21e6a6cdc943123f266c48f8c9e9b3310a46cbc5131242257e4c1895f0cd936562648d9382e218026c8c5fd17ea363e1e287a29b1b2fbc2fe4d8b8e3a35424a3c949128d362635e87c69b0f32ac64b4d858d9a190a6c1c1ad0c89360635c86609aff0dc43e54d7d8ff21aba6bdc997107320e44d48c969af330fc49f484392b2210c4d387c697331e4c5cc4d778f3a1b345534d75936623241754d738e9e26d64da8d71936e25ea6b7cc510f9535b662887e09ad72a9c3ce4d698e2635426b3c5fd0f9635965cf8940929f253c5974d638e1e189c33649999332351a58ec639163935861cf88029a37107c68d4d5f80ba35626aec3c30bf9356e1978085066535661fb850a9aaf34ec3c74d5583762cba6a9c53b18ad35465f887e09077257441d8d4f93761f825e1cd47178624fa6a6c7410d5d352e35c8642933326643cd4d4980d60bba6a3c4c90bf52e5e5cb89889a8b26ec6a1c99b12b935060dd82eb16de2cc264ccc990f4134fe1b38340923710a426485131236210c49f85fa9a7b0364067805a930f210c4c387869a770024005863a9a7324744d5898895cf137421484070a262b9c27c4be9864205c43cf85fd13332fa44cc4d3786ca1f2a620cc411a1934d60dd82f29a6706ec5aa4d31856e0812697c91b108624fc2fe491380d634344898839128234b60b885fc9a570c8c3d04d29987e2652693cb871a1920fe41f89229a4b0adc3a84d23880e13e2690c4dd09f1347e2648d1d8b4217ea68dc70d0cd9346638887e09a2f1c344004d1582e20302689cc6d166134462d58cfe9a1f0c9c3dd4d0d89ba13ea685c70d1865342663686449a0f1e8c58086449a0b13745514d0382e2309a680c79f132a210c4da8cff8e3a1f8267ec6210c8933ee1d28b9499f3013c2974cf7901a1f525adc79516b533d640687d299e72cec1794cf186421e82677cca5080e2df2472c9c107a2210642088e499db26d4421894d0c8933ae38e866c99d316ac3f04ce789ba163427d8bff0f9933965528cc099c707e43a84aa5954a2542670c4c90e9d337e264875699bb10a43384cdb8e3a19ba66cc4050c85335e1fd8421087d3356273882a99a7167c2b74cd190361f4a667c58d0f8d333640d87da99970fdc2864cc98b1e331e27084e31581331631086c50812190a661c4290a2d330636187c8997f205c3e94cbd8c4232ee35d8642912f001c44b882d934a20b2566c16f157b2b34018489580422af444a4cb9984a10f255bc42909921d3c55b897a996f1a7434b8473089932d63618aac9967)) (q (ReplayFast.packedGroup 6 0x145278bc79f1e2b2654789cb631dc53c463ce8f0f93c20c644fc497786ce25da786cf0d1e1e29742da8a4e9e1f16942d58a4c9e1b29d452d85a114d13c2e11986b29e1329c42be8a649e0f09047194f05898e130455e4f0393c20c8c4e34f0187d615d277fca1d0d86286a77ec15702153bee1918013040d3be653a857d14d13bde38180290826199277ac29d054206aa779c2411d2a1ac2778ce950d5d3bbe01b84af1ddb1adc49782429dd712cc25783f49dd3056c0534ee78952136266dc62719b53b965088ee3874a1f9276bced71dc32a1c3618a7e9dbf287c68c8a1c9dbb2a1c5468edb8e1e1a5276cc15702113b5e5438ed314fd3b5630f86c30c853b4e31086429d7b3af454086c314f13b46264801308813b3e25b87411d9b00cc2f64ecb8c7217a616c878e8bcb17a401a85e49d931d843b386ae9d8f18dc3c74ec582b602a2761c70f14d93b0616c878f033e0c1275fc9e1063a271a75ec6bd0d9a29da75dc6310822119428686af125e15d43758a949d7329ac2be8a5e9d6f286c4c789f89d5f00340d384670d6d2eb631b89b78c72003a493c9270f8e1f241b88a030afa28024d5c2650d61266e1f5840d1335263600482db1319269660087c893470094084499b8d5e24bc38549938d622646332892d833624b24c7c1bb1669263603f898b86120c1c13981da9307119422e84170a09249e49387c692ef0b2c188896d83760baa4a4c631082224ee23283f4925f1abc13586b6925b099c0ec4929954218c420984670d5d249e516857d1455248e0dc8b2e91b70a44757402191b60082018c93b0061001e49d8006920724ec481486d927621b2429c97710a520d64bb8834906725dc419484b92ee212a16ac99305a920c64c988309123264c4484869932621a2424c9931091243e4d2896c921b269449748ff934a23fa454c9a51151219e4d28866910b268c44248d79346235a453c9a3114d22c64cd88b091db26ac5d6486193562182475c9ab125123364d588cc91cf26dc493426391ce098a469c8e711a521ee473887a90bf252442f412592920492474c949125922f64a4892287cf260c1f348579306215a0cbc983032d1e1e4c887869167263c3c348b193161e1a446c98d0f0d13be48784ee910b243427743e791d60f9a430c8e907cd217e47683e685ab22f416a42639166098a42bc8b104c5065e4468196824b2214092403190c200c2429c85f0061008642b802090a32144010483590a60082003c835000d20ce4198006906320c40034c3b8c3e30ea6abc0591aad385e30f8e169d3b18c474e4eb58e1e30d233ac6270ce92ed616b8bb4964f093c5934dff890637fa759c67b0f7d3ac60e381d1048920a630f86290c56001c0e088291346223a757c26505893ab60b8831307a13aae013839c977f16945df4ea988c615ba59fc9b50fc526264d58989167d3a9e3bb84ab0efd3a9621b874e9d47118c25c4969930625a274dce9b0f3d3a8635385749d070bac461c99b118525964d5896490b71e44401484f9d0e1c8c018885b134a213c74186cb0d92008274fc23105493a7637586af0906197a74dc9a9132d3a660ab835c9d2f139451d4e958dca1b9c0144e9384720d6a748c1210f95216642c80309d1f09ac1224e39885238e2746c7950b9e2012745cc3514853a26220844307b6102a743c5931d0b0e0c3e54e838f921f1c1c183810b220082740c5b10fc939fe09082ec90ab008449d88549cfb16d473dc4e50a2539e63c086429cef1ae43324e75948639ce35e87c89ce315f451e4e6f8eee12243be4e6d8f221eea735c5910f8d39a63898a449ccf187c52048d991b200c2416c82d000d20be010882f116d3086610835a9ccb08fc1ad4e6380ba0bb2730c6bb1485397e0288129011d39760d181a106b5396e2be87c69cb331443e44e5786ca26a64d589a90f91395638688089ca7169467f4e5184820d6a727c59f1aa1393616b835a9c971e4c3df4e498bb22022723c2a71c8b078c10c4e399c7219b2721c67b0f7539063668e369ae31d3c4accd7112b138fe23083f49c7b189c5214e3b89ca28f271cc7810a2d38de3a887c91c6b2e7c4be4e3386c60d6c0958ad4981f00c442c88448e071bdc60747018e02009c3814e31804a008c3824e2f8fae38b62b8856f04ee0ee60958b0b00510ede1dc8033076d34a6214879b1a5214626efc9ad1286164c6ef87ca9c5716fc3f24bd58f06257c3f1495d97aa2572714c9eb14de29d451682b7074a0f3a713c29d048938962d485ff0926144a711c025004e0e52710c4c90e1e1af43a74e178f3a2d7c3384e1386120c14098808a9c170dac5184c8989121352643c61f19112e2e33e8d0e85eb1e4c70b881105ea2e2a4a9c40709be321a17ac8110f26385c4a982f50e6a0a546d485cf1c26382c3bd89f917b637461c987d6975b26243c34b97886e17ea17ac7931c2e0bd401c4b478cee286a595c1c90cc12ca63dd8aeb864e27e217ac8110f26178c400870d02b22ca470b8b071c423744295852f0a76107c609843107e21e3c1648aeb19ee0be417a8bad0f7619f450d861f168e27a44f2866d172e2caa5a3c9c71426101c0098b4695d71ae437987590f760c9c50d861f15d6284c4e384070026190c5efcbdf087d38863c98e171022176440288010e6a387e01c8e1d82aa15c24a9c7931c2e) (ReplayFast.packedGroup 6 0x32c2795c3190f3e265c4608bdd0f320b2c0dd8f2b09ef0bbc3c084f70c8d3c5678a89e085530aa45248a67151e169477187930b4a15e426f89bb138224544208ca713b614ec5e28a7d0f721ef433b830f074a0d9c1e782b715150aa615489999f4e3b8a223c7930a761ee433b8a6307cb1c4c6d5436d87561f8c3928f7314c10aa64dc88eb13760b2c4cc8a4714ca137c2bc85a5116215942b180eb01e203bc5e28a7b04c63dcc541426387ca26e447589c1190a18bc22384490d1e20b4415884d15520db40db82a904c51246248844e933326f44c089bb1332169451e8fb514be3edc33b8a630e263ee62648dbc9f6f1e4c4618877122a0b2c3dc87bb0a760c3c4e7806b05de0bb463c81af036e0dbc2fa8ca70a023eac201884c9f6b26ec46189769333266450b4fab89c2138c4154f958b163e4a4ccc999138221044dc88eb119a26ec46182cb074a0d9c1888ead068237cc176833f079e03ac07881af036e0aac11788af115621b442a80710af6137c2b188b107ca20c24ccc9c1108226ec6a188c3074a0d9c1888f94832f215c0cb8fab14e627ac52e8a6b1406266479b8a7093330b2c4f58a75066a14cc3c987bd061e266453683a512ee0d9c5e288bf1182232c5b188df06820cfc3f18e290abe089438686e3130e18743584999861e14cc16589eb037618844cc89b914ea3ece1d28fb18e3a1f8a7d5cfab13f13ebe27688309f5728940cb8fab13c13eb636e802112e53eae50d8fa717893ea611788ad10d536fe35d84c91b7d3e9629987930f713e1e3878d2493332f7446086471abe0bba0cbcf8713323e9453a8a7313d629745388a031ee60c642dc85bb032e29b27d2c9991f4a3e9e2d28a169f4b26647c38a9113ee2a4c5348a0f1ee60c642d185a7150e065e3ce8997032e26727d1c62d1f4313ac476419795f60b2c31388ed09da13ac5bb866f0e422174418822b035e065a5bbc1e903ce2aaa4cccf8716ee2a4453a89f7152629a45078f7306320b2c54386270f3a265c47684ed09d626627cfc36705d926665078999151a3e2637987d293330c643ce899d15f626044cb88c10c4e2664264870f0af61d5433782b31f113e760b785fc9f37059c42c88ee9f2f14d42824b779f0e2ddc53989eb14e2280c7b983191a0229b25bbcf8716ee28344fa8f15151d2dde7cb8b769f3315ec7c94f979dc626ec4e088c31a862f4c4208c6f06ce0e944f98f7306222a0c7cac3cf1be607e466d4f93898617ea7c8c6630cbe09d40ec4c7f98fe13527c7c2b7079d3e361b68f8b836e0baa7c3c8571f0e288a7c4c1e703f220c46f9836f10a13e1e29987930f7214147c2c6570fa53dd62648a809e97113c625c41b1099215e786885718963dd45248a6714e629647a58a929f07307427c4f81928e17ea5bbca0b14022ddc7b98a069eeb3c347c08a5b1496283c26e82cb1ee93e067868f81147629344ff84df05963dcc5a08a529f033c347c089fd140628047a5c4dd0af23b8c4dd89bf122a310c7a54f819ee63c347c082cb147a298426e8b409f030b2c7b98f0d09ca2d0450e4f7f8eea12ec21e4f7d89ba367a7adc06b0af213ea625c85718963d6c5114f7b97ea3ab47bcc84113813dde6cf8a8a9eb73c347ad8a5b14d2283c16584e51eeb10a469c8627150e3dce37487d29eb73d6c4fc4f718c4e36627adcf0d066a0b2c7ad89eb14ba293c27283a506ce0c443f289bb1382230c45888411be6187471481ad0de63dbe33b86609edb0adc18883ce9eb73c3450a82cb09e23d6c4f483a506220d9c5fa8f6b937626e44e088c3119a21047b4c2ed06823ab41e88111007e04dc7b3c0f500e221a44404f5b859613941d2836717ea26ec4dc89c1188622c446688410a26145419f83411d5a0f8c0ca80ef01e202625a0c6270e3a2d02625cf5b141e280c50589ff1e1e312a5bbc71d16ed3d6e7868f5b152227dc52d8a69063213943cf8f65994226527adcf0d1eb6295c78a89e69ec71c745294f5b9e1a3d6c4f98f5f97e23b8a7adcf0d1eb63b8c4dd8bd31ec23d7c7a08a649ec33d045384f5f9382210479a88cd11820b2c27883a506220d9c75682ed06820cfc6f983cf01d603c40c381b7055601c443288a7105618b41174f5b85963d6c4f989e909ca3d764768c629eb70b2c79a88ed09ca3c54532485790ae286a7acc62714ed3d5e38e8a769e2b3c547a04f55875a0eac55e4f4186321e7279bc97715fe31ba625c79d074a312c4ca48579e1a215c52d89e7178a27fa42bcf371e8229a21b4c1b906d20ac411388569ea720c4455822e9e6f3cdc4fc4f5181e22b0279bc4e505963d1c79b4099905a21bc04c4f4f90d221427a6ca6b14a2168452f4f4b928e144c7a485fa9e5727a453281bb06321e7c79589969e9310dc27c4f4789ca3cb27a2c61f130d3cb6165861f1e593d0e16588ec9e8327a45e28a009e7f1e444024f1b9e3603ca79ec2cd1062220279dc139008a044407948578d8e215a79cc6c712453cde4fb8f1d1e6b26e47714f3391da26e2798c6b90fa53cbe30f88b09e5b1e1c46489769e570b2c5b988c111da0bbc6f986230c4a01b4032836d10562134794c58b081213e2793c2cb1e4d240641889009e4f1e7c792cf1d132d3c8e2d08a289e4328042d089fe9e3f28fc51e85a114753c7630f88ec978b0e945e289769e3721fc5544f1989ca))) (q (q (ReplayFast.packedGroup 6 0x35fc3e4847f169e417c08b81210682419617690619186233a82fc5991e0320d44984b9982422cee59d82ec971b40b42a782cb032e0dc41d2905f13ca2e341878b990fca26ec4dc88c317a623341a0833f01d208943cd89f31fd215043de85090a0a1e243c587931e02017403c85710aea003c83082f097330c3c2d589e71e1e2e644f94b8d85960dc47e98b8d0fca26ec4dc88c3173e23346f982ed1afe0d0419f8251030e00fc2c8885110aa20d444888af1106070407a8cc1005608ba5c6cfd305960dc42d885af171a26b44d388c311962d8c1768341067e1f8c01f8fb4971b16ac4f385af0b62167c7e982cb06e235fc3e485910be62e343cf89f30f2614cc70685050a4e01741fb841f20c70bb446288f708792e361658997132a23044668b631be60cfc3f1825f1719417e188905ea0c312bc0d685ed035600cc0f9505f9fa6417a82ed05d1fa70b2c1b88fd2a0bf153c165837120be26b44d388c311962d8c17683410fca00fc2d880f5110221a482d8070a0bf153c82ec2cb06e235fc3e48591169e41643f289bb137221dc46188cd05da0d0441a803f207221ac09f813700e2004c05f4fd39d0e26b44d388c311963f4a82dc5af0b620b2c1b89059135a269c46188cb16c60bb41a0833f0fc6017c7da50598b5e16c416583711afe1f242c88b4f15962154554897120b21f8c4dd89b91186233481c8340a0b30b2c1b8872505121c6c19f86db119e230c4c74b4f85962d3a7a7cf4f00e1415e1658371132e26545cf88c1119a2d8c6bf8e8706821f942c885b1207141564d889470bf93e4e2c88f92a0a700f42748514a0a318c4332504f8e3a2a0a826c4bd0bfd412e29985411399412631388b0a08f1a44117504588ba1352821c509148d41066f98f8d207f06bc560503d89d2011428a503b8822141281cc2cb1f1a0bb441a803f206f220c07a50359182398c28444ef80020014277503396763eda816d02d144940c609d85fca05b065c1d2902d14311a4e16589ad134e230c45888cb06820cfc0ca8693045e006c0db80f500ca0bc2817c2cb06e2214c42c8883205e35fc3e485950b2e21345a7cf8d04aa2d3c45f502f859626b44d388c3119640a41a0502d8b1a35fc4d38b630fca16bc2d887e306e20b2c465833f05120d044d688c3122a153c81388531552220c07a806d05e213ec0c38ffaa05701b4178502985963f5c176806501e9409e271806509f5409657d888ca047151c3de4bbb8b7a2eea810c4a10a2531162de8c4518153fbe2d78fee832f065c4fc501f8c42281a80ec0690181406e3898a08a033107c21e501791fe2aa280ac6250c4620b2809c5ab1fbd065e0cb8a18a02318c4807c71d14d940361888367074a0b2c45f88c71182232c5b18b7f11be0d0419f87e30fca0f441e781430512128c08882b110b22aa441b8887109a21fc49e817301ea170403584e91a1a11ec27e500b94de1c445364197832e288a7fdc4e109c620b260cc8c710f22dfc46288f715d201ac00984071ff6306463c4fbf8c621982717c1a104850f7e1ef8cb0832f38bc0cb8fbf144940261b38fe6a00f137452d491992323432802cbf10fc9400e20f8bfaa003187c5984fff86823ff607485709ff7101c27c878116613fe6141828d04012e361448abc87fb1e7c4cb8b7307f90f7e3cf899516c61f942d785b10fc6265c4608fd7119a2dcc0d782cb07be06dc7dd8b8c87bf3fd47fc84e109f20f7c4764ff9906620c4441885d01ea3fde144834687fb216442e8aa9109a3eec1fe88311feb138c0328c9887fb13841fe84f89fe72f4c4674ff18f3e28827f7cbe30bf53efe4f083111f7d2dbe165836716dd3efe7df89e09fbb101c3244fbf915a3efa59bc0f5166e08ba456c8ad075a3f727f6ca790e2229da456c54f11593fae3108a52915b26ec4dc88cd138221044618fd705960e941b383cf1be60bb41a0833f05560ac40d7806501ea18b64408883115a08bc41884e10c5a22c27f4c31313853f9e0358ead17ce0bb27f2cab51fc718e47f0c2370d613f7e26e85149fbb27044208fdb86ce05a41e84f9d8b1e3e727ecc4dd11613f5e165836f1fab01b41764fd385da044c1a04fd1802608127e7c6e10d0d3f3643f88a9045e0d1401f80f49f9718c437686649f93004c2214fc78d9e131c3a74fc5932e268446088cd10823dae16583a506ce3daa7e1c1bb167637ca7e0c1bb0c913efe7168fbd8b3e3b8a717c1971c5e288a7b4c71315153d9e4e08841137223344dd88c305960e941b38f689c5f0cd47178e07149538be71789e51ece167c7164fb585122f227b5c2ed06820f3c75683d1007e0444155807110d22172716c7d71c5a1f4a7b3c2cb0a9e0e941b383111ed61f92795c03f1ecd38be19a8e078fae1f4c13b8e2f1c0e1ba437e8029025604c42ba850d1e4f12bc6ff4e078fae1f4c13b8e2f1c0e04c40148b0b0aea014476c4e0784ee1434245841700520fac7034197832e27e278ac5bb0b723e8c317882d15520eac469c7250fc5215e18c84df1e4d065e0cb8a1886db234c4e042a98e2629ba0cbca250596065c42b89e105520c6478a85a50b6216bc51e8a671e56297c3cf8997132a2dcc4608b6306da2aa442e8fb511da3edc7dd84f909f60f7c0328831031632c27ddc58f0b162b2a7dbc3191f1b0b2c7c64fb5947a13842718831035e) (ReplayFast.packedGroup 6 0x230c5cf82ed166a3e345a7805d035e153c49350478c5a065c0178693104540be1b882cb062e3d9c45f88c9119626cc1a08d7f0286160c817502b832a411a795c2cb0aaa38341a0805d20c938a646182ec8d2727ac1658335102e29bc1d28367062238a447088df11ba230c4668b631f1a37cc1a0833f0fca2db43f181af02860a245548711212118b64f0862d06e20b2c79583a520de284c2c68d7f134e232c5b183410fca2db43f181430596269c465833f05120d044d688c30062214c55488af11061a4c2718ffb01ea06bc8154fd3882a1992600cc011afd3d9e18b8c949e5718b41b882cb09e23d9c2d285b1074a42741888fd320ba26b44d388c311960bb47958340a13b1694278831720ba0c5c4d9884120e9257e393842712be302a7b3c4f1074a41bc7b387e4a10f139c289504b85661b543a850299afe35942fd4fe58afa35fa7e6cc3f11e1215e18990868c5b2784017819710ae18b45114fc58a76392a642c1e317ed2cde26e85128c5b0b2c40b862d166e0e941b38311056e0f3c47088df11ba230c4668b6305da37cc7c683410fca1f8c5b68113035e050c2d2871b0e223f345544b37859629145318fc50b4a137c2bc83a506ce26e45e288ed119a23ac53c861d067e32142b182251502111437486b48c5b153c59b89bb1372270446688412136230c1658a45074a0d9c1888fdb079e0bb46f98341067e3e34155803f035e18b48144b378a9e0b2c50f8bc10b620e941b38311056e1f8c1e7871b0e22238446f88c3119a3e341768df306820cfc01f8113035e2cda7d4c4c90ea9215e16584f11f52215c53385a5074a0d9c18887e5137626e44e088c3119a21046f982ed1f1a0cfc1a090a1079e06bc07580f105563f924ccc42914b1215e278802f032e205c42b8999137626e44e088c31082412c84dc3a51edb0d9c7b6504b919a0b2c53183a506ce0c441e883cf05da37cc1a0833f1f1a05bc155803f035e3f960388865114e20ac7d1822e9f8b33ec5314857832e00bc8518317102e0e9416587e50fc62db42d285b114c60d9c85088570e36238442988c3110632cc176805f01e93ea651183a50a9e13c47d48f670fc53ea6017854f09e20cd43868fa91ece1f945fa859f209615bc2b885090a0a120c1f58f15010601e454a8109006a003c7f28dfe9f53153c2788f6710ae1f940748f6b8b3e15c27b0ce0d1e2a15c2456cfc50add00be0cb802f0f86208219cc6e10cbd00be19c89bb17a600bc7b089ea805f0ce45f889f3062200ba1efc92d0d69098e4968660805f00bc0cb833917e2291c54789f3137223ac4dd88c305963f5c45683df14ca137c2bc88ed0ac6159430e844501e203bc1318bc5150629ec37486b50d5e24b43308761104922b619c802f17e227cc4568a46805f0ce484d909d13e62994851831109e2270442089b9119a26ec6a188c305963e341d283671fb63dac1a0833f079e37cc176802f01d603c40d781f900e2336c7d450338afe40ca852ca830c4229ea851c9c1108242861d2909f86ce3ab284ecbf10671426e19c8bf109e2153c4f98f6786223d9a84cc4c91a8e04742ff433986722862846c4c50d7e1d3a841c6390f1d40ce075856486730ce47714ff78e3a2a127fac013087d3f160ab85749f6b214c4454f418bfe11dc2fe4f158252014404443398672288242bc2cb06ce3ab41a088cd11bd0ce642b83389cff0b2c73f485793c20c647a085af0b6213c47e24339a11a29cc5388ee3147e27ac1658fb514ba16e42dd885714d6420c8198f410672265c2c08555119a2b2c83f8aa91fee1f8a19cc4df13d60c641658f411fea265c5b988c111d623b427c861d1e2a0fdc53686e90cca06b44968df30d6a1ac4222870d0ad20ce43f14fb593d60c6451f854f21063d044cb88c1119a0e943f18b6d06ce0b2c1768341067e01940a18fb4a11b423477183df8b4a27a451e83df14c9425e37487d89cff0dbc73f50959f762aa2849c47f15954246454822ea11f0fbc2568430a11b2784509854f14420f7e1d283191e82265c46083dea1170c6c651806b132e23047cf50898dd21992659c2cb06de32ca843c2cb2011421611286b0a1070c643cf8aff1fad40ce18c9032a1030dcc3e48255067d41fe1d683ab155141f61d29074832f065c4fc507b80fa04ca83cc33f06860b4c07a50778902135283ac36b20e705c41e8507183721b6459750598b1a371a5c6c997088f2e7c4514197944a2e340cb844720b1416e5cf8d7e9e273c4c4d344478622111a738c58d1ce1111e5c68197088e41664f589e9074a41ba223c4471431249e52e82cb06e20cd44938d7f08fe16244288e0d1e1a293c3f284e5137626e445888cd068203c43148830a0af40443304447971a065c1d28fd320de415c3ce8a65088e22fc4648b63136641643f24447a0de3f4c83884f1131e297c22389cf20b61f944dc8b9f20b9111e8379073134e2d8c5fa8447149941ce83784f120b941c61658371074a41bc51e858d1afe269c4658b63067e1f8c3f28b6d051216c4817506f8afa16946bf8c510fc941b623685fa827f04fc02280f4971b2e34512506b897a10942205069828a04ec05f502d829216a45544b8da05a153c0cb8b8d13d60e94188906785960dc45a789ad134e230c4658b6305da0d043f187e516da044c01f872902862f225a7c2cb06e2)) (q (ReplayFast.packedGroup 6 0x35fa8fcc72d104d47de29a850aa3eb163464b5039a07200528f9c891038147c624f866c9af716346bd51ef9072237a8f6c2a3077947ae11f83b106c547a639487eaa3cf0dec1e751e581523b140ac8804a07f06dc81f4fd586f23f528f1c79f17a20f428f0c14d0151477e3f28b6d10c547761bd806b0b1a47528edc5a92099476633e832ca3af1ef43dc867b06593cc67988642a3ab0bb446191d3935a325a60cc06b183147463918858a39f1b5c7e091cd88f61f1a8e5c03f01e542c61c090b091ab20d446a4ca1994224428e4c5950f8d0a161428858a38f12748e2c3dd08992de626f8b78a06316b481851c38bbe15ba5bcc06b16f1470629a80a49fb70e8c7ed4e81875a3a028dfc31b15fd46f61ea811b079d46ee23a84771a4146e68db83d1023a046468651b78246047c68651b5933e251c4ce89810eaa0f1c30051b38e3216bc3f04d9d8b7a36728d8c5c9100946be1b587c8a35b0dc474d51ab98ca1f228d4c06505d9469e0de837705d5469611f86b0a347139455151a18376341a8cfcb831dc946760b883d111c22f4c678519b9f56223c0df51998c4618944154c198376306417750e18376101c59882ef0f0243828cbc32b0f79465615b8200a327320401a8430a3231c4c71b518f8c2e1ec430949a5934a0bb28c6c0e701c605340be491b89ba246a8c5c037076946263389187812e2dda8c2c40908022b028c1cd170ce546064c389a6a2ff12bc2ba517d82aa0ed20a8c15102f945ee36c837d0f9d45e6298850899fb06f467e51778dda1bac0145175810a0c1a8b9c02500461c228b8c1ad22df0d941854dd39ba619c28b6cc25088145ae215842d155545a61c883930051459e70391658fae458e3e9838d071e122c0144f5b89be3d6a8b0c0ff0ae9457e4d687c8a2bb0ae41eb515b8e1a1dda8acc78b06ba0d8c134839ca2af0d741348362a2ab1d3c5aecb5d0f39454e142818d045945465e5836105363a3a8a7c1d50cc145361bd8311037645028a5c61d2293442432151479a4a45165ee897ca2870dfc0b583d6a2832544461913f8c8a44f63c182eaa277142478a89830ae944e63e987d704ee44d40148489226f184430d815102f544d60988508a1b7436c32151338dda1bac1828309226304c4014512f8c4a0b344584abf836a2afa894c381224f1b643e44ea58c4a0b344764ce38d9a187c3898ce30fc63a94336895b1a862e7c4bf87c907821d42671c7130c3e1b344dd89b9137a25446a18b9f13022cbc3218bf719c61f1c3e4825d030a11ec091885511262ab40df4ea58e26187c36691270fc226ec4de895113023a943215127a2521c4c30f86cd12fe25f44bd8951173e2d8c59786430f8e1f243f1825d080a048c893912d95964482895c5310a0944a6389861f0d9a1d3c3a884c5086e190c4a68ae916c626bc3f187c70f92449c890812304b22b2a893c7130d9a0a2c1408bf7224b25643a84b7986e2160c1768b7909f5448e0a980a4a243127c88fc1491551447602f82cf05d9446e1bd83131186254417982eb00ce017c3c182cd0c8a191c36b86d907f62b0288cca871593189c56451178cb2196c2464eed8f1a3bb288ac5b91815444e272910c9f870c647e1511189ce20b2887c52d0966304a886c5b5193d442e2de8c0aa2130fdc28251078b721f82882c9891709440e26f8564a203013c04450ff8e1a2f8287ec05d167543ee40d87d6a1f343dc19f4aff80d6328c57f82eca1ef061c128822ea1eb247c4d64d9d8e3210946ce50d9a1b226ba879c18b038143c608b905e9b0306b46c050ef90fa04fa876c9a711ce158a875c0f101d601c2874cb8f13c1431615783ce992b0c4c64a4b8f943e0c441d290c5171e2372873c277072943961f4841690c7218c2e050e39a86310c8604da183763682870cb7909f9437e65e8c0d1a31437619b87e2a1b72ba444650d993021d3a86bc3ab21ab1c6c3f14ba58dfa2e92869c40719794346096861aa19f100c21e50cd8e221f8a865c021121543262c084f8a18f2d8c1f250c586ce3e3a861c97714bd430621490bf8cda1e0428950bd863a41f285dc5910da61f1a85cc593216f0dd43e550b59286377c7c9884ca1670dcc858c6d50f91338e5fb86cd19c62cba857c3fb105942b6141828d040942ae12f87c8a1531b2c3e450a7863a05c41ea50a38da21d4284ec62b03ce19ba131c2630d614246282907387d641be24184169fc31e247f050678ae2419678a850c969f2d3c4fc505d874a41ca82bc3f716a9411e214843ca0732124428502f89ba327a806c17100e13f362898fcd08793f5e2fd813d0c013ed6263847d0e9d3e3626f84f8969f00bc5124927865e039a210c421210d1a4e0b781210bf918b602e850c835f3f241fb86870cbd065e29a8508805f0b2c0cb802f0c5a27ac3498a7306e2411c1d28311035e28fc49387e516da1f8c394902f169e26b44d389b31186232c4208fd706820f440a18f2b9f6a05ca5a7c3a5124e1f8c18883711afe1f242c186b9201a25dc59a8a6b035a19dc82b492786220dc416589bb137227044618b9f119a21047eb8d7f06820f442c18595026e40e20d7c311074a0dc416584f1035e167c833854f1e1a1e4c29985271e56107c6bf89ad1366230c47a884105da2cd41e7805d03fe142c1fb843e835f13c418883a506e20b2c3f289bb1372) (ReplayFast.packedGroup 6 0x17cc64f53a9810a4e9e1928308a74b0dc43e453a3973e2ab2648c61f19214e861bd89a4a73f13746f2539d89ba321a9cdcae924194e660cd81da91ab0e2c3ec438591aa0e12607cc0f00294e5e02e830ca72b0904358539386ca46aa9c8c08506154e3e1bd914d22bd39e65b98bdd1cf14e361e883d705020ae273cce7909f14e2e4758562a713101c9c3c58d191d4e161be87c8a70718940c28644912f225c0f653818b5e302a9bfc7290fc60a2c918512786e6449a4a7c79b129e265a93bd2770f354df60058088a6f713744c353799ade1f8a9bbc013063a05c415b84c90bfe250c4a288a111ea26041038fc90c82337a9bac40918b54dce12d826107ad4dc623f84790c014dbe12c82b8a09b16bc826536d8b624dae1d487e4a46f0c4c91b53698d861884660864526cf0d940d68304a6cb1b444264b3f8e222cfc69253638f261e3a9b0c9ad15594d7e37187d2a6bb3eec4234af58d722bd29adc11d07a14d661468aa8933710444cd53578fca4d560a28514a6a70dfc9a8c5970f954d3e2ca840309f14d360748bca9b4b0abc6d2534b8daa0ad43a8534989ba316a9a3c5cf0c254d162b187c7088a1ae43575343863e1e829a0c429231223c299fc837127a170a99ec37d0daa3a6a99dc06b05e54ce604b85bf0a294cde36a87c904b21d42810c4a320412eee61f8b6317754cd60e7830aa6670e9c39487e2987b004c18e8c3ca66326ec4dc8915173e13e4997c7c707ee317a996cc9717fe480a995cc6524094bfe97f8996a6530df41e75327892a128c3a7532588ca15ba991c61f19494c863a086b0a63f089498ec6270d2d306e3898bf295ff0c6c57f806b18354c6e1f88430a6331d241e9531784b60f3a98ac80f0fad4c4e38786bb18754c463cd8b010c8d4c3e3718cd0971b2e343cd530d820e0d82985c6c30c894c2636b87c6a60f161c3e34e9191822e7c1c18e9105e52a9e2c68aa6a60b01e42a553038b063622647c6cd191d4c062c68de38d7a378a97fcb9f25fb160c3e352fb8b3e4be626e8d98a5ef1c4c5fe92f58b5620ea979cae9135e2aba978d21507a14bbe0b88d8ca5db16346c452eb820e15d2974ce210b1a4b9e4be92e5973e3622971c4c9080e1d3c970d1450c8532462c68c90a5bf0fb420b52dd87da49ea156c4e51e6648b20f2c2ad03ca081296dcb6317714b6607380e5009e02a296bc0850a114b5601892d3913607b2968c6eb081e1abc25a83f4a59f0b5c966c36b142123f60dd88fd12ed4b2e1c58e4ca5931aec34a506f954241ba963c00b01154b1612086b4a57b0c24182813125794b0e16b830525830e1c1c48028a57f0b6431a8309060a1984331813109164af613b802895a318e434f827515a238ca95dc2dd25730b7c00752b1a56215bc2b88463020a00e495ac23f06b60a8c35852b1a56208fc95a856d08c60d7495bc15d00714ad63578575096e4ace0828038a5630d842b686b4a1ab0a0486a52af8f8e1f2c3698375109946265998c3f217e144c28c87270f02139c2749188a17f2ccc61f90bea55b03fc09952ab859e2b02954c6350cc94a9e29985049f5f13ac7d752a585ae45d2951c56b0ac6050408b8f1aa5431f5c3e9838f17b54a7e26f8aa29ba3374455a529d8a1a1974185529b92a2230c89e864699b31b5c66c52999f2617ec2fe84bd02362af294bc633195718d400745f599561f2c2fa91e2a52b0b6416d800ea5271f8c5b6921d05062aa2948c02112e61b6a947c63f22794a363ce8b0119794a2e03f8087021545fe8bf8570a51301b47ce8c1d1a194996263858b24c94a1e2c785fca50b04c40445283941227fc2148d9725031c3c503527f8f6e0862843c3db210d49f61b283d695732ae475a527b8916105a93ac50d18da49d293cc5b50fc149de4cb8bdd241949d61fb920ca4e7120c233519d86424672938c12b021149be2d290049e4b1e7c2728f24a4db099c121526b880e316a88fc495223d49a6183830b064e076a933c5bf07521fa2932c5ab0bf5498e40787d2a4c30dec3e74abf8812100455f525f82f6185a42fcb450856114442f525b8c3e06e492c8ff924b5497628b849f0a294966597892324b1496e5bb8aa90402096c5654ff983d23fe433741b9837249660d88ac0a4af16d45e05255836a0b341774b7d80d62df2929c67d167130066008b34a4a32034401524f8b6a3462870c75d0c2d2df62038b7d21c149361bb81bd05e5492e214924989ca168428952478bb614aa46cc8d9075d491604b85b71fbd490e21484071fe948e60099238a48316ec3f240678706019c179523f8b06316a91dc4e5247543860dd90e10f062cc291ec4bb054e1de2311c3fb0c46191a91dc5b50a2902ee0b880ba97c72f8c2655239884610fa91bc58d23ba1e1465352358bfa359464b52338a7a204c3de52318c3e19ba917c3a9157948b62da87e4a45713942d08514a453163469052278c5248963158830a44715bc910c4b70d5d487e39b85dd1011487609d813d0fc9486e4048761100948663879217856e0dec71b5215973e237a909cc6112fd483e145920ea423063c0c282ea912b22540f6520f84fe0f3a844c6312111483630f8642a417124c265520987f22b023a6c74d07ad481e1c5830aa40b160c3e5520389be160c27d4f8b86ee3e2a900c3b106b547fe1bb82eb23fb095c1e751fb8b1a)))) (q (q (q (ReplayFast.packedGroup 6 0x149c50a551ba52a1e3aa8cc05d01cd545e3c683088147028c297551583922c825aec31f056e2d72a89c53525ad54460e8830ca07305bc0b890389ea302148fb4b5d96ba337a075c0eb1ea13e3e18f8f8eaa1f1ae43588efea28f2034a604da19b421aec8a3550d909a542e43e80f2a4a31cd4928550986e239caa83c8bb271954160b8837b155e4e32a81c1b5105554063028504a9ff06a474754fd807210bca6d54fb88ca1abaa7cc37b07a153de4cf89470bfd53d614a877aa9e712dc0ae8b14a03b05ac80e54f18efa1dd413882c2a9df224442854ed88ca51aaa75c2b71c6d53a62be8be8813700f404d4b9d86d641d45ce88dea41710fc9058442a9cf088410f826d0589539639b8808a9c700a4209850497b32e7c72d40bd8646004c3d18bd90179080e19180130405538629f8508a9bf00642a280e2a9bb075c95e8664a9b73824297545b8b96516aa6cc731057e1de2a6bc1a3033a0872a6ac2d9001d474626e8d38a19f1c948e84f71a376433a6c8c71d1ee136361c588d5060e02045ed4d5d8b5616346c887cb1b1a1e7c4ca899f16c6251c6ae8bf49b1b16ac1df83c91b1a2fd26c8c58d0b5626b44d389b117a62d8c4a38d90a9a7160c2b454d18ee21d9c13c51e789be15e464c4acf8ae215bc07f8acea1270dec47089ad1376479c1e88aad192e096c949811d212531563418c54a99f1e4c29985269d270e3474954cd901e3a32a65c321138d532619089d4a98f2e9432b81310a1d3e0e2bc84071f063472a62c71d1076336aa61c1c7060953063eb8c2b0fa552fe1b583a5114646bc1e883cf0b0e162498b8acb252508f611e8038a97b05841e854bb8bce2022a5ccba50fb152de3b78614a96b0d840aa810aa96705ec30954b1911605caa57c7d9295b0e3ca55c38d005152a63eb87d3071e2e92a53c80d2541356e1828d5b0615529640d92a0a62f098498b51fd84ba47f2a51c23506b5528625b8038a93f0c3c1848f0ea93b1cbca4dc731007152660de8b2f04c20baaa4bc6e30d6552567718a24a927071c007530b8c424c2aa48c27303bd523e189911ca91b09d4185548b8bbe00e2700c59f0b4238044025489905a2b2c1668f8aa90f122c286548583aa453c331848b2579148e2918ee8a42b173c7468da907662c7c6d7507da0fa48548d7548390ce2222a40c58d193941560b485ad20a951fe319800ea8fb2ad4358547b88b215ba870c75b21c151e6258856ea8ef1e6c51054758a5651ce02780a4a8e30ec41ad829d10113a660ae8e989f373a247cd85fea8df109c25e8440a8db105c286546b8d6a1abc14e8242a1470ad485154678d5e519c35947fb8f121fec35754698e5a3bc4359880328cf18e4a32c29b048537466e887d2a8c709d40144c1f95f626f460f54618b56367aa2fc4ad07de119aa2ec00d08c20912a2dc45d0052516607c8570a8af135c30b54558af2137c93553ff82a64ffa3b6c6150eda184aa29c0c328a304b40bd544f8d7a281aa26c5b11551512e0ae8e1ca89303fc1b05447941228146718a0ca88b0dac90254438c4e1a52a20c37d287f0ad41e7543da2a6229c42651cb8ad2158c0a191caa87701f402d54398e662002a1bc1e3246150d62e685d1007150ce051800ea86326b448a8d20a85f1ae425d8774a85b1634a15c5ab15cd50a62529076a84f0274007542589ae1842a11c265058540ce02580f29e0b137426f89ff0bb22802647cdab18a246ba593c5370a4d09f62038c3a824b35b464e40638b1a32744d7896916362c644d388e7130226b44a889b10d8618846478cc50c8a1d3c3a88401030e0944260827d1e0a2aa445488ff1ff620b4593844d01e2018c81983750bee0492a10c27306b5507e0c9822ea83b2134453822ca837505450754198b7e1f940a2851aa82f10a438e8c3aa82b1c74503541393f6504678991aea81f2e7c8d7540d880e502e2148c3aa8131374a03d1810f8d501651781bb13c53ade75b89e0a8070c444f0540194661b3451753ff80aa04229f2c80527ca20029fecc97140936d62038db4a7f728246eb89fca5034a0450453f99ce228fc2c18a5ca7ef23d421e4ac389c206d456153f584760d6a9f9c5ad16ed4fc61cc856e817701ac18980baa7df04c41ce53ed8bc24fae39b88009f9b1374214840709923f329f4c2a30e7d4f9e14a8220a7cb056458f53e3902620029f0c2a100714f7e8ee89c6a7bb47744e653db8d861b34529872d14a94b4673887c699fb1e047a44c19862e3062017c2e3005d114e31b84528e7b1b1c67e473b8e7600dc39e402f8fba00ba229c45325a12de61658b78a3430c648d0499b87da266a757c78d1d5d4b2631092c896df0c445b751dd862647727c5c3111f153bbe25b8eee99d7189c67552c58c724b12919c79124654f663c88a24a05709548154e2f853238ba96ec65125b949b60cd926ca247015489153d78b1a2e8a9eac36500ba0c1a9e9c90f15514f462d58429087a42fc47853cf85ba1e3a566c16915994f3685c8f54a7971f2c2fe8261243a4a629e4cb731a414f1e17582f3059e01c29e2c05f05dd4f0e36593c18d922af2909d2130e9d4efe62a8546a77b24b41ad4d7189921c3c6b88eb4a777002404450958e2e42529dcc7950f1d4ede565911ea76b16346b553b386e226929d8c83912394ebe3cf8997118237629d6c43d2757) (ReplayFast.packedGroup 6 0x289465d87e513762f4c3cd90a48c1b167c2e295c081c3167c3bd961510421714302860d2a8256b41878f59181a5784070805d1426167c8028a7f1526296c77084dd158d56b6af395ff0fca26ec5e9879d2b5958563d2878e877758541dd56238732578cb1043bb8732578c1dd83992c432ac401c561988524742b0ac3990ade5854b0c83b6ac3f49c43ec4cbb944a1f944dd895117a61e6c53d8a8319762a22b0ec12b27fd58663fb87d2ac2b0e64614856f2c2a5862b0dc0512bb958661cc85750ade0edc2ec87fd14463d641fb8ebd1aae58641f6800eac331e3c1648a1b0c86436c57495c32c2f26bc8d75301948e2a3c52b84dd2601585614a82a32bee1decb09c7f7076d57067ac96090fca26ec4dc8951173e584475e95c0ac2329f45428cbb1515583e75e87c8ac1b2a4c77095ff2c172a948d7560994fe292c5498ee1192229d2b03cce31511580e5f895ecabff3b5c54949a38832107400589a2abef121c20e559f890e1deaaafc025004e0e6a614d55f289600e461495f72bfe567aafbc6350cb657f2acfcc292abe512c01c83b12a620d2c3ec8dff0ade167c16e829505460e7c1fb959f2bee4bce7ac96030cfa4bcc53e8a93150a2a2c3f286bb2ae54bce75e92f30fca26ec4dc8951173e190c3e4960586f62812979ca7f141e2a349798ed6ac07288c51287e5143626ec4a895b6abef0034afb960129861a0ab00c77b090e105aafbc7b30f4a3b02acfcc292a620d2c3ec955f1bfe15bca25803907620e7c51183f70b3e567c51255e586f63a6aaf0d5e1177a2a4aaf0d4cb2bde579c4ca8bb71dad2ef65de95ee9853557caf2944b00720a6c15195f70c6a196c20986b11bfe54c42b795e101d204ac3ec8c290cee19ecaebca232b9f287c5088a1d13c20dacae74c2997da00e414d863503560a8c16c82c90d620edc14a82a3073e1fdc2e485d909aa1dec614955c9fe72a1452c8ab9151530a6aeb8a33151228243cd8ff318513de67bc90bcabe73af4af98a7cabef57dcaffc6392bd557de019800d001254c40848025082d5796aaf800d2bca57dc31a865b2bfa00e4082815d0ae637fc22e8414abfb0b7414f95fb847606aaafcc3b3007157de0068418abeb3d645128a1b0fca26ec4a886431d7a57ce54286bb151557c651095efa9961e72af6c7e50fc61c4cac555eb85460a6c35855e986d639ca606cc0d1521579e4a68ae916c626743f2879d152157960068415004a120caf0d5e12bc705740aa8572abc300240848574abbf28e45178ce3146557760948108abb727fc5018a0f1412307caea4cdd99ba296aaecc2cb1851575eaeb879b1506295c53889599d6a256471055d7932e26744668afb2baa30a45148eb5146157564ff8eb5140d574e0d1878eaabf557cae8c037006a0ed2ae7c2b70e1e1af471b55cd81c60394096808eab97189c33755c994662824537885713ad571e26e8a14ab8b291426e8a54ab8728a426e8a26ab83190c3e3956baad62902adfc5dd0ae556862cf95aeaabf00dc16e955f22fe0d5cad086350cb619e4abf55a1801a105c24195a0ab772894add95bd9eb225446a186472b6956ee4dd87e4ab7325446a195b52b6f3d64ad855b594ee2944ad9c42919d556c63238ed5140e06ec4f755afab56401460655ad950629ec76a8a8e981b2a0c53d8a8f1f62303476a55ab95222a4cad4c79b16023b5aad3c8150c2156962c684f8aaf32a445498a4b2af229d2ad1d4c5150556865589574ab3f1f944dd895117a61e6c5418ed514f5567616188210ef5566e33d957ea9870c9ca615585ab0a2a2aacccf591d7a5644ac98bc1137625446a1864314ee565e75a8a50ab2b0c9c182559394ea2a1c76b91451c41564675e8a8d150229e4a0b8a54ab1f2a4c52c85ab14e55636671956faade2942ac5ca8d14aa16ac53755899376350c66d86732b0f10a45295585952629645428a73183e3ad2ac1ca8d298a2a027acc61f1eb1560616e957f83e606aaabeca93298a2a12abdd57b14b54c069808a88aaf729d49148a4aa6032a0c523930114e155e62c68c5aaabf557caba557794ae16ac5385575806e00d41de5573981a190aab8c8250fa555be2d58a6aaadb1e5c3c7556b8b1a29aaab4c30506160c9404555678c424c42ab2ca5114aa32f4529555f85ba557c3c88b050bba557c3c882dd0ade1e3c22a92deaac7293c51d8a552602294aab0c57306961f62aafc2dd0cfe18d432d955f22fe104c1ab834b01fe1a1c0d58029041609e2aafc5dd001a1054241856eaabb2a2c5478a5915722a12aadc9ff1416282455c8a06aab32674aabc9812aab287c50e8e21143132362c68c8caaa71fc43c755519d7a4e8aaa7c38f005155362438414aa9703fc0988360aa93176c01c554780521174778554585ae1ac43728e9528934b04a245543853e0ef2aa0c15300aa02a2a9fc42909ba10f447c88b2aa7b039c7598018969b2d34918553b85be0d8a259c52d0a5612cc98d553982ce17f40a380beaa6f07a4a9ac7210cdd54ce2038bdd16e63314561cb31204e140456184f8a40f0b5c9035531a2fe37fc2ba552fa52a0c2a87ed0fd0a1954b63eb87d30dd22e9409581312a5745fc2ba8dff0a1954a63bd87750522099433c82c2aa4f1e247788e9520dd549669084f909be2932a91c033006a1cfaa90c6792909547e1698986aa3b)) (q (ReplayFast.packedGroup 6 0x28c4a0286210c8d5b7e1d28a2eadbb28441d28a1517ea3ec453656db874a28dab6cc3a514615b5e0dd8a0cab4f1724ad356d58c7606a401c81a50e6a200c3b882a4ada729ec5208a512ad64d229ebca4327ae29b2b67d073082e1a1401284870aea2ac48e1856f021200e439a82bf0ef61fbc6ab5043ada2410c4d689f90c1a5b3c51a8a2f145210a470b56d194fa2a3c52c84292996385a821cbd30f36410ab67ceff27495b36b3b87cb193a382ab65ca3714e6283484f89daad935b143f18d452d915b1638996c4ad931f8c4de89810eaa5b1e52a8c3515015b1638e8a80ad87171c25c56c1ad66533ab5fcf59135a26bc4a889690c8629dc76d8a7883bb0b5c0ee56bd8cee105aa79c7f50971528614d829504f141be1f683eb0d6a57ac55083570aee0574a504cbda0de53cc5208a45197a290aa79d06f2aca53cc9a48a83197a2a22b5dc2390d695ae625c80389b0b29fc5468d8515255ade33c8416ad6b294c2d58a6cad67175c01c4feb9fd62942b58cf11132a2d8cb57cfb114395ab6891852883bb0b740ee56ab8bb25a9c58f8da89d47177439b8ea2ad531cb435856a78bb236bab37c2d72cdd5a96af582390d621ad42318740ad474b1400756a18e3a2872b4fca1d0d7a287a90cc6bd24315a7611a800ead372d3c508563dac7a296ab4ccce914515a5e51a8d7f14155a564519684ad27293c52992e914a95a466908a14ad1f36b4a6a568d9492137452c568b94863ec45255689941236245034b678e3a0c645b3550995062a3c5388a892a1238d471055d5abaa2822b43ca8514b23ad45455685944e570c62d56838356003a5c3cb871a415a0639b8038acff36b4007567d9b5a59ee765800eacf3016c0075677914628ba7f8cbd31fe153d615194f4aceb1f2c542567398da3b4ab33c79b132e2e7c3e58a73233a276aa79ca41269229ea837c95515d22dfc4ce879b148e348452b4c29949229649a48a8e81c330a4070906f29e61934af596670822512cb38d66d2cd759540075667acd6057483780e129e61934af596452ccd59be960830aa9e741bcb3580e120e653ccb32566d95da003ab35cc2901c241bcb34caed2cbd599ea5096658d660d5c2ba506f81c241bc32695eb185259940ae8eef00715996070906f0c9a57acb31ce1d2cc33aa401c565dac8a597420a565fa64a003a837d44b076a0384151906f28cd581e53d8a912c0e2a3ab2ec02728d5519e1518f0b28cd596e2089657aa625886083800ea24b35147d848d1856e1c3c35e912481c330a4070865b11a2595cb10565995da584c2b75621ac4258b41de5657806e0a6c14a8dff25d615d4007834b01fe103cb205655807212bc975562187622b841d8962d15da584cb105509946a2a0c5478a892a12282ab29ca87151a2ae452d563593de294cb1a89d4ac77571426e963aaca31f2c2c68a431ce62912b27ca871526292c54692e914e959364fc964ba1d22842b24c52f0a4e14ec8915637948e2a0cb1b8a8e991b32345494d9189ba3642646ca8714962a445468c8d14e9591e0668218ac8b120c1f5841491a323441db5643946a282c1658340ac8309e4014563f946e2a4c8748a0cac7b28a487489feac771af45295639950e2a3452d842909ba189c3878d96ac6f29c49748a88ac6b10a47fa5059949628e482c8a74ac672a445418a571f6210a4b18cd4519d5462e54386bd15192346070864d18522344208953123161ff43c78059001d2346070864d073e462c3fb85dd0b921ff43e98dff2c6219dc3c78575059203a45118a1106d60d04aab88d0ac63462c3fe80e10c9a1ffcb1685dd0bb217249798dff0fee1f4c614878f0aea0164b0d8ed902560b8432d83f7076a0a543bd830d26020c3c3d19559aab2288ab16c0351bfe578a69fc2cb1a7d3cce3138f331f6156f65048a03140e4ba44fe55bb969e28e28c5c5710ade05548c58dfea6c71e3c2b8856f00b2584a070c0e12b7a30a4a9881072c2615bc2cf834b0fb20d5407f835728960e7c1fb962d077a47b401b8295001e10341f6802904f24d8c0d695baa6c7171497993632c5f20843bd867eac5b0ec4b10561387d6003aaded5bd0fa641ccb09856eab272a4cac98a8ca80b50144fd562b937658a64a88d430c8656d2b13ca7b15062a3ca0bca570d86505ab12d61b0a11588e53f8a9314b63b84a0555bdab7a0edaaffc07f001d57d630186050ef53de67bc8ee2abcf37fc2b755e1a5e61dec3d88820ab7b0384614953102aa0eec2ee87ff0fee17242ec87fd25e600e40aa961b07ee0a543bd95bd00160fb4084812b0cfe14243c787b705c2288c18695c1835a570450d8ebd1eb2190c4a68ae9166626bcb0791af1c163ad451455c19d7a2a045198a792c164c2aadecd57001d56b65188a2f146a4a345195561864a0c1a979c48709a90eee839856e81c30eec1cc92f32ac21f4c3fb80e12bc60ef2ad0ca5727e31c7497c52f381c20e7cb1192f327e2167c1fb95f4a5e70eec07092f30732578cafb867d0832107401c83ed004e15d42b784b706aa5854161877aa5e7588c1cf83f72b424fc2606cb011da903861dd839918520e7c15183b1052a15d42b7810706960d5400787d901c1183618a8a2081c30fb4afb83f70b3e03843068c0d19761a0c97987e52b2a26ec0d695bc99772a1c54695ff14b625345998eb4981b) (ReplayFast.packedGroup 6 0x172cb9d8570af07118c2e3856ead2b212c11e800e90971ac49f0968284175784326820b0fb233d44259695182e04ac6ed97818f1e561e3ca96469c5f3dd4ac3843c982f15c42ba85dd1bfd212eaf0820b0fb20d943e9926319ea196c32683f70a9e2accbc185df0bb21fbc3f9878f2e2e1abc35882c90906089446d826922d200a4717800f021e00ec20a868709e207dcba080ab143e2884b7387a3133a23dc425807116765e044ff484b933a23dc4cb88cd10ca21ac43e884b002a305cbc3c3452f0b0cfc0a080f4af072acc10587d924c633d41fb85710ade04ac24193ff22d210c45ad8a212dce287c3d1899d11ee5352bc0cdb714055d0600b83310431470e3cd899d11ee535450f50418c52410212dc75504b61d3a65cc34506820a1c1174247899210a49148b750879082e12385df2bc25574b4a8689006600d432d864d0c7a0fdc8e18571090603e40a581032e2a00a4007870d0d560934ba0878b0f2a1fb40d5957f03c608341058279082a135c1b283970c2e0c240428cb90f365e044ce8a8b14e6296447b8db6997329c452b8a89099210a465c8672af031e6ca658997133a28645cf88f715f65e0451484290ce55e0685c8e9b0f9611fc010897329aa1b6aba0c2470bbe15c407c91c3090600a412680e12bc25574b4a814b006a19342a788052cfa591427884d7104e17c4309853f144628843cd8997173e230450894cb06d63a6c3e58a1f0da6417c73f89f8ad2b177c01a95e6aabb177c01a91c30ae2120c6ff872d2e29091eaf0864d01c25a5420982470b9215c4b0d91792aba2accba09745807203f4b9a8028aabb17242b7824b2aba542451a8a8314ae2a2475a86bd2e61591e5109509943e35f650e8d3d95722852125c5c9102a5db43968806848f5784b4a865b0c9a0384123824b2a121e2c3ca8d7d0d0e2acc413974100721ce4b9a970f0d62201c717850911b615b42a58d3d2c8e016aa84c24b048e038441393aa982f305c51654d5943236dc50a53ab900a5dd4401424bad2a091c55992f32bc2196c326872d0d62092c9d585710fde54a29d5c72d2e2e5de4ba28ef68497091caf0864d0e5a5a5455997170cf2196c070878f243639242cf800f00760b6c01c973514463bdc0878a211e223c3c4cb8995133e230461f8947142a27845088a1913f210847c9836b2081091eaf096950cb60384a98961b0a12091c9d5878b0f2a1a1c2a593a7072e0c2c12553ab8c9a1e3cb9780590bb2003c16c824baa121e6c4ce898115f65554b434247abc25a5433c80192a62586c284865b0c9a038412385d90bba152c979824b0f161fbc3fc95410ef64eac77b82bd00714eae095812706160cbc06e424b8cf20064b0d878f1bb60164093954101ba535419742478cf254c4074865b0c9a0fdc2b7972f1bfe5db43c58795006e123c0f982471dee0424004803b049653441b28a2114461e6c4cb899d132a2e7c46688f715f630fc3e593ab0f021e1450a84e713c228441a084290ce20e8c5bb53ab942a411c9d58a18ad2b5a542e49764aeff163450c577d993e28eabb3cac914d95a561fb97672d295deeb8b97792e8a00a2bbcc0fd001d5dde0358c66aeeb1ce45705695944628843cd8997173e284c50c858d2d295dce527858d14755dc639c80389afb35f42b7576fae9e00e2123cdff006e008c07e82470356584abb6cdff2e3a1774403576b94425bd43cd899713125da6ae38a12aecf1764bb2d6450add5d8ea7781beaec3319c0908c5aaebf0adc4f6575da0e622b2badd0732e155d6631c804eaeaf2d8ca4ad49514215bc6b7886050fa55d56199898aaea7042411e84b70ae55d465209723ae462922b87d74f08ba5c5c35882332e1d5d3e357829d0d695d3618d89c6ae971c4c50f5749adce1e726c2ca7f0c3e3612ba3c6b3006e090aba2d73500715d0e0f781aaae8300e439c9717001d5cfe0e281aaae7b28dc6d58a92ae7700cc3a09714ae73265c5cf97378f96288ab9ac73904661ac2b99c103001d5786af0867eae632becb0b572f90125c742b7572d8b8a149ab95c81f0c2e052c0bd572999c6287ab93d3a51405084e183821306155c962e28796ae47338c522572199c629bab8fd6f107755c762588dfead9f0eeca9885090bbe586aaf0d6cf2bc233d434296b709060eec2ba88ad0fb2167c0748365293a1acc1128a2514220e94771836d06855c6e8b4969aae330dc41a2404f809e003ab8bc639047a1ac2b7dc639046e1ad2af0d6fb2d9e1a14b5b8025004e120c20c83bb0aea5c2c4568ed90012527435982430a1200dc15f95f52bc15c5607c81032e195c4e7878be0ae2316ac5f0570fadfe00a2b86d70700515c2e2b796ef0ae95c26a028b54ae0f3f8c00757058a12014c0075703abfe1422b80d61b06155bfe03e800eadf75b3c3969073082e10641dd86850d5e1acc2ba91c30b9217643c6822501d2586c284854b2abe5584510879b132e2334b7d56fd993e2962b7dd6f514225be61a2836b14455bde41590b4adeb38444fc56f383762782b78d5310a125bbe0ab961aaddb167cb7556cf87765b3c8398417083215d40128ed900a214246ab851f0f2d5bae3cd899516c65ba63f287e10e3a5b628f0d1e10f355b9e30689f8a3c3265c5ee96e514452636073898d23c2038ab72ca1b143a3bfc76956e383e2092415256e1945e))) (q (q (ReplayFast.packedGroup 6 0xe6c89b857104d23b3c358576d8346196c32695d71fa6591432d80250cf619dcaaf976d2eeb5934512576daf9e5c2c18555d7abae068c40587d2abaf03840d197d92bae1e448398417077600942ba85df0bba5c2c76c80390a12355c39c87b110052e2640185df0bba2e22b47cecb2bfd575e0d187912fb2193433b867b0f1e03848d8968f07ee5dd4bb697cf0aea03f417081a70d6a575abbac2c92de2142402e977513c628dc5168a3313f628a421484c906f65f72bbaca232fbe287abb6c7910f62201440197752ed95f7e1b5805d14320b244fc8a1508521324831d40320c55f761889062afb35f6420c57db8f221e3abecc1a30f221934b22865b1fa60094be7878e848f28dc5168a271466091c5145773aee62962bebca232eff5dfc50957d59516163453757d386160c14194808aaf9f15d44568ddaa3631e4440991b0af8721047b64f139e26228a818d03125315e2651a8c51914631446d55685971a5a12b8dca59186a2a12b78c7952d4e392425a84309b6f29645458db714e558763e595e186d60dec4fd45c1ad0e09463e587c71c161af44518a32841732b451141a39442082c12895e103461f4c3ec85c12c3a104c8b488252cc319e4b4d561dac8a5f0c51253ad94961e6c4ca8c3f133a23dc52d8765269210a49d648298a3e1e3a2e0c20b04a257840d187d30fb2196c326854f0be2206c41495312de215bc2228dff006a525451296c50f36265c4ce899512ca2bec5b187e30fc21704b6c4829ac8a5ec4a84451b9e1e5e943ce89a11082284487489df074a3e3a128d5e10416068c3e987d906ca1934b8d81f70cf25984209922322d210c4412961d2f1228d45488a891416295c38982cb074a10a46d589bb1372230c6218d43119a30ccb21833f0f0203a42b8859f0c0a146c284804500ba0bc41288828af131f4c3ec88252f12488c218961d22d207dc51297cf2fa328cc4fd8a2900721c4c637842904f626744ca90bf15f616f42df92d3986619cc018862b25a55f3e3e987d9104a5e24be74fbdadce1e5c3ce878f132a52545b18fbd0ae15f3e3cd9223132a2d8c771859f0ae204ac01c8029046651f43868daaae371f4c3ec864d0d0e206c76484832e355f365bb86708347082c0d18a21144a5f2e50e97c98e3a1e6cbe3c99516c65f166d58a10aca72d8c50e871d0fc2594c50c57c399a65e4285ecfb314592d7e5188a8514da27bc85e89d492731c745af8c328b83123c6758cdb0e3a189c7d881e30d3a05241458225031a214c0d58939001e170401d916aaf8314fc96b57bf823a0f5abddd7bb0f362a0c5238d9114ad5ef631392f8af77265c4ca8b7316c61f8438e97b9950a294c536922914854f5e38e93d715095ede5258a5b0eca328665084fcaf6b2d4c7e457b3aca239cc53757b18b8a15babd7ce73143d5eb635e8750af572604aaa8a22ae57207c2e285730c2214e4b9553638f160b649b157a9a8a21852bd3d6c517c15e9651990e914115e8e51890e9140d5e8602a800ea89f513c504579f95222a1c3cd8627133a2bec66e57918f362654ba0cb632e1f5a843f0565d946e28b42c68a26aaf31d94abc56538b562852abbd5771521526e6748a2ca00f594c5484765a00e292a2f9d74b0fc1068e2f995e10c9a5974911820b0346196ca4d45f3abc21934b2e92230826082c0d1865b2e764bcc33c803303e65cec45688212ea61c343b286ab0be615c42cf85db2e8117ce08185f3001e0e5c16c81aaa9375c3c979949b10425d4ab87d2232936488cb8b86b10072003cb87829104661424afa8ef72f1b03f42b85753aa521ac2ba0d7412d3226ec6218d4317a61e6c8608a56ae832a444fb879b063e5d4c4ca56999b565a64516573b8b9615c4b8a814b0ec25a563b18616acbb57840d1864d2c8a597435786b50e5e22b411e5641826600a22f9d71501f21aacb2041a3841617ccaf0865b0c9a0fdc34396610826488c0d1560386e227e20d1d73b2f1a10c4b0185ed2d2a1e2c94a81a300a6015c01c979118e605fa0d1c2e10072069c0d19717052e09e4ba080290a6a5e3e0418508ad2b1e3cb4a851f00721424ba7807d2e1e00a4355829704f1580e218973b2f1a15c4b0d85092c0614d4891852f0f165a5401c80fd2f1d580e3cb878f252a2884b01979eaf1b5e0c26b978d0b8a1e5c3c792952f42014c01c85090c0e5e42bd0c2e10072069c0d19717052e09e4ba080292f2b020ca70578d903e5e3429f8610ae7700d4bc4978b2e761e5c2b8967d0b3e5e54bcfd6e70be9488e2319222af3b08f4425579b847a06aa910c4632441580e5129603074a5e6651697978b5628a2bcaca7115222a2452b84c90e264f42bc9d73b2c355e46ba7856d02665e3e0148233057609e2bc6c81f0ae2185c093972aaea72f8452d8429217d5cf673f905eac3b1714298961cacc3591420a965d0d5e1ad4ba7802500125d4c01a8740a92b04ac6ed45f58f465d5c4ca45f3872e557c10595e10cb619341fb8415252a5e341cb955f06ca1e3c3cb978b2f1e01fc1848509061e147c2b89661025609ec1cd824d04d21ac43868a210f36265c4ce8995173e23dc5b1973d14321f243e5847f0b262b2ca4a85f30bea448421e578fa4e245fcb4a578d872e557cbc19789252a1e3cb4a879700fe45e2b0ec5712c3a14a2bc5c0352e76176c2b85789af06) (ReplayFast.packedGroup 6 0x2ece68c8711176558d611a81aaac272a04a308a6c96eb58d45ba97b8984b36dc6129686ac0308241525593adae27d2ac8d59122962a32ac8c7df212555cebea8a44aac7259434b514b86f639ca87fd6370f36265c4ce8b7311ee5ee46db956321fe2ae452250ff98b62ae4bea4e378e3a366265dc995187e323664f8a14873309041b141a98732068c16b8c8d21fe06a428187b70f5641cc184878f25d6067c00741a98732142403f92d70346323487f9073077615d465d81a9001d32ee3c985d70862448c29641a9991a0fdc0d1839911aa43fc65d92d701c20eec2cf90731c6e4b148a5867d082e009c45682d70bda00dc25b8a252ae606a41ad8365143628549a08ce514454d064ea89ef268258d2ab9c67d05ae58541619600a2973d64ac995f32d8a1f84ab98a1a9c6f22b4284807f05ae1e442ee878f001e1e4446a82d7258a06a4b6a835b144657cc1b28a1b22962ba44d7960e99770e64646853d0a1201fc04380e123625f040d190ff07ee41cc20b83bb115a5ec424385c7001e005c46a82d7258a00e411d835b06ca0c0c1809137103a58543418a232be6069410c9591054e32ecb628e36a1ff0b5c326865b08261e3c3d692c2991b068c46a839907ee3234281969d20e6105c1dd92eb090e43fc16b86852d46524c342859f06124e9c18782170a961764b1795ab0e1a2f8451050ff81c20e640d18c8d0a065a7416b853120e64bac1dd85c70b3e22b446a83f70cfe1a14b0987970f1e003c0e392c5007206940d483092b560afc1878a2121fe0a92b4ec65b2baf104cb374c8d8732142403f800f03460e6407088d525ae1424043807f2d863234aeb84830ade005c34288ad090e5a7416b81c72fda4b1455885d7096e5fa418282172c5d5fa649c83651442532c77f8e9aabaf0b5caeb4c8dad3a0b5c326865b08263bdc9608c8cad3b5a7433f56c38732068c07085092d8601fc96b97e920e61a1400b83bb115a171c00797ed85ae071c01c823b03de0afc1ad830104315fa633f96c380fe021cb4ec2d70826575e9608029191b5a741ad439983460b5c0708399191a106432688292bae15143d5878e905320a42b755d7991a106432d81a301c20e6497582d72bae1edc2a18e12abaf03840d1839925d6323420c865b0c9a5534aeb97472c26003c16b97b10a925fb4b4197e92d855fb618580d9060924e65478a9314b22a143cd862712715fa62e386052f655b0ebd882d70ae60d44b61579f806e07cab61c1ab03c65e7c510879b133a2bec66d8a1cabaf5ec421992eb05ae1a1cb51800f2d06584c39d96c32bad32366468418afb7163452157b7973e583a672cce51da95ece01c8cd31dea0a4c3bd56d3ada629f2b95d37f15795a0e08285cb0ae5575e66981ef007132360d180e107324bac16b864d0cb6323433b8fd3004a575cbe955fb85ae5f6aaebc36525d6235416b96a30aea0d44aeb81e32d05575e50e8a1f2b32288aaceca93151a27dc543918b0e1e53aa9b1c711143d334eafd8038991b196c32681a301c20e6497588d505ae0fdc6468679082a009c24395d72e565d1c669856f0bae4d8c3a18ef5001d4d8e41095292b3a1dec9b1800e99a755e466997baae8f4bacb51572b83460b5c0708399191a575c32697b12ad9575eaae8415090e196c32681a325d61e3c2b787f90bba1fbc007877b2a5200e49b1c293035539d63969546991b068c46a865b0c9a03841cc92eb05ae0fdc3438415004a121cab483652e8e39d4b518c8d2d8a58dc9b1878f0ade15d4292859f02a20d445f0830f299603941079682a6c758dc64695852f761e6cac5899716e62e7c73997b89ceb207cb958611226e167c2e393a700ba5edcbad96c50fc226ec4dc8d43173e5a1c3e493632b8a58ec73a5363abae39cc9b1575b8d5e5d3c3a05747834603841cc92eb11aa1a1c32d82d7082a0094ab4836507ee5bc4ba396a32c6e1e6c4cb899d16e62e7c47b97b92f6636daba3c0e10732584e2e4856eabaf2a246338a44ab3339cc4d68d4315914d8e5418c6714850e6616b848307324b0432d835b179659bc0838a95046a584a0d1d75b03465fa49b195d72b325af48398025004e5fac29987ab0ade15d44568ed90bda00246ab80370e5e5fb2766c0371d992d7e5af96dcab335d6c0d197e926c6575c8398417004a009cba3558dab265614ac8958d2b315d1ebf585330f5615bc2ba88ad1d9e3b642f680092e8e355abf6c2430d655faeb85850896bf288c4dd89c112a221045af8ed514355d6e0d197e90a7a14249b1975aafd34d8c20c57e7935a2544b72538794fe2a4c5468a4b14ea187c9c357e1854a00e29b1d5d70346193433b867b26c65f84a9687d9082658543d891690a125f6409880530052003c7f189f9144a1c3450883a51b562704bf2c8412fc7287c7b689e0afc34d8c0d1865b0c9a3f4cb2280250fa65f3cb0a57dd937638be47a8d43143238bc67597dd2fbf10a452a57dd91ea5352b1cd63914954d8e9b181a30cf619dcaeb9774afb35c2ca988dff2edb00d4b0d5495a1d227e29b1d76d034619dc32695d726c65e4c32d9531115a5c2cbec94950a121edc1865793ae9e488c6a653638346575c326865b0cee5db420997931bfe00d425793632fb31934a98878f2c361eac284579388c6135cb3e878b0f561e4c3d287ad0a124b5c18280872f26)) (q (ReplayFast.packedGroup 6 0x5e7c243959e9b7736ec0d183eb0aea22b41f681a9161203fc2cf83f70d0a56ac88c83652aba44d401c92f3057e567ebd9877aa26b0fdcabc959b081a0b04014511987ee2c24ad5868501fe167c07091350052121c206957900720afc88c877aa26b167c160959b007208c489a8278ab3712a425b877a9b77068c1f58575115a0fb40d48b090b3e171c2e2803903460fac1f681a90aea03fc07083f70d0a0afc6dd922306b60d949fad79f2aba4c4eb7392e1ad422f82911c231053a567c0144dbb8d0a0afc1fb834f06b256ac89a82790052121c3bd870d1b76589a89ac209054a44663868a211b775b9c5f04b0981fe167c1fb865b082219e420780292af200e411882bd04f24b041a795892e4a4bcc3bd870d144a5c4c51048299376189c326cd43186506a645692232edd068e41481a307ee44d49fa8365035215bc2b896592dae2c2422284831bfe0d441c682732d7a00dc32695f32232288a326c64d2b3506a69fa91351052068c07083f70b3e3c9c9758575115a0d3c1a881a90fa6202c3d2881710325854ac4861d001e069439d93130bae00e415282a71b76584453a8a7f151a132435d870f25c21d52b08cdbb2d8a1f844de8981143e2ecc3aa86bb099229aa6ddca8714da3dd454096c51b761f82989c3f726265672b07ca5114f229fcada8c1f14d54c4eb078a5b14fe2a342149312ac1f5b143f089bb12a2350cada8ceb1da61aecbef559d950e294c5368a812d8a563660f8c328353068c9fa91351e4e15d41a788ad105206a43c885dd00725624a51836507ee288cbf3960eab1319343c754a38f22204470c41a9834620a49fa91351e4e15d41a783652d860d442cf83f70352528cac1cf592f3e5b143f089bb137225445cf960f2c21528e2cf83650c9a196c33d878f03561e4c0f195832b3a5b14ac48bc0835344d40d181a910524fd4793857501fe3aacb5e53f5a26a20a40d181a901c21f649fa96592dae0b74a5153f59e4e4bac456958d0bba003c16e93f500715636793857501fe22b42cf83f72f3a5b0c16e835b046a08ec01c85d70b8e563401483f70826593cb6297dd0fc15e7679388ad0b3e0fdc33b867d2d460b741ad823b0072175cbc0ca23144a5afeadc965793765c3a89ac1a32cae44d4576856f0ae22b3c584810504e6118c00786392f3944d6b2b81a301c25fb489a838f071a5e040145135acae03840d197ed2d4641cc07081a32fda20a40d4864d2b46591495c856d185e1eac89a9158acaf068c0708e512cda03840d18e512d7e5a8a425c6b506b21e3a414c8290346038442597ed2fde5fa4b2b57ef81c2068c414884b2fda5a8c41480e10346212cb5f97eda58a15b41cc57e9ad4637763c6856d1bb95e0624196a29ca30b7472856bf8ada4ae41ae5031ab4615b41cc92b906c608e411f80290262003c8189654ad675d6c2b6966ba5760d72b2bd5a3090615b41cc95a30ada4ae41b196570472056c00780290262016ab2bd5a30ada0d8c11f966aab4715d41a886b487330b741cc503182b6016a4dbc5df05be041c8f59654909720a40d180e10ade15c45678463047240c411c810515da2c2413989b7109540c695d835a9053568c3a296bf2cae060c41481a301c20fdcbc0859f1e4e15d445690310f865acc0fb96b708d61f648b183510ec21dc4ad78039091e175c51297bb150658cc1d383a925aa5312bddcf590f36265c4ce899517ba2bec5b18bb72b6a4c44321825f0fc24f4e147871d0dba0ea49e955af83de0a92a0bc71d13dd40c60d197811e4e22b42cf96bf2cae0b740c1882901c20fdcbf4835b047600e42eb85c72b5656bc49c94170f3640c4bdd54179506505c53d50319eb21e6c4cb899d132a267c5ee8afb16c6251cada87e10c863b5414786d90f8a294c8188a6cafd3568cb5996b7004e06a40d197811e4e5b542ba57bb932e26744ca8bd3173e2bec61f87c92b6a1b0c36c8a5314da34a42108c9f216a012441557b38e1a3542bcfca7f150e339454957818346595c16e882901c20fdcb6b823506b60d941c68a1b1446339450e56bfacae20a40d180e1182e0414ad196b320e62ac401c8735047607bc15f82a4ad6720a434255a3905219faaaeca83151e339453d5119ad7e583a414c1a303520fdc326865b2cae002416e91190cf20064aae96b3294a1f641b2838d071e3bdcb6b81512c8a023c2ba88ad06a206ac0f1979f0b3e0b742f6832f1052039c51295a31e22265c4ce8b7315f6336c5038a4315fe2752b59c64d0cb6595c88c86792aba068c16e878f2d663c9c456879705ba5ec42eb92f310425ecaabcc59f0bae171cbdd9578adab03fc1ce53d7a7ae2f82aaec1a305ba1e3caae96b30bba17243f792f32f655ace16e856f2dae37fc11a80372afd44660d1864d2cae0b743c781a901c25b5488c95710fb20e34b9296d6a233193416e878f0cb60fdc34391192dae167c7938575115a03fc01484132d66334c2eb85c72f76401ab59c1ef2d661e5ab6bc56f0ae2120cac8c0ff0051446616e82352c6a0d6c0f183652b325b9cac8879d2b0626744ca8afb16c62f0488c5591adce1e744cb899d17a62e7c57d95912d8a572c50e5591941e2a1c54995912b955b560d196570c9a0b74bc0559995062a24acc8a8eacaf595c0d156c39e4e5a8e975800ead3b00a4b1bc38d0fb1444655484e92221) (ReplayFast.packedGroup 6 0x196c33d840f2b12006401482c905ae0d3c1ac8c2504f256f414b885b0f621ecc96c8a1316ea287cb4986bd09ba2ab43139180a76f0fdc20895f31eb2309450d864317ba4eb64be9554857732840d183eb0aea03fc45681dd0b3e0fb40d4820f01c24eb401b82bb0bda1e4c74f95892c9e0b5c76f89b9173e288c50c95bd06f659429d6c59f07d622b401c85d71c5d4dee2c68a12a6032a145248a7d275a29ca88cd7db14d938be5128edf13760fdc7174ca183460fac45685c700720fb40d480e1041e46c42e2857501fe07742cf83f70576328433d95f31eb258e4b158ede99430fac45685c7007246c42e2857501fe167c6508e9e96bf2d7c7698a069d3f28946a7ca1b2e52288a650c00d081e1cecb1c81f100523b7cb628231137626f41528d4313020a9cb438a1f0ea22e2635e8a1c85770fdc208840d00521a0c15d873b2c220d94ac14b5f9da63f044f749a393de294c5038a4313aa13745be41dd841e32fc0d183eb07da06a40ee89a3041e19f433b859f001a002c1fb8b5f083a0094013955f2f9e3b640ed8c172c125f4cb748b4f13762544b704b5f81c2068c1f5820f07da06a44d181dd0cfa19dc1fb8ca10a8214cc3d887ab17122d7c9fa4ca1841e068c1f583ed0352077433b971e83bb083c65f89a3041e19f433b81a307da0fac1fb81a903ba32843d5878f05ae3a7c5094ca1841e19dc0ee841d004e068c1f588ad1a9e15d407f83ed0352268c33e83e901c20fdc65087930a5a448c5098e9f05ae585462b4e9f94363d6451195b114322ba42c689af1b77327450e4ca18cfa19dc00685ed006e091488c937b05ae58520eec1a307d615d407f840d00520fb410788ad1a9e06a44d1867d0cee0fa407083f703ba32845124d4f8bba528c01c41dd8f265b043c782bd04620d3c0ee827899431f7433e86770b3e17b498082d7258258541ad82652b35268e107881d0fa6068c1078ca107d6172c33b8d4f134615d26a7c53d2fd532860d185cb0b8e00e4107881d07d615d407f8dbb01c246c41f6974f0cee171433e859f001a0fdc74f860b1a9e1074013817b26f60b5c194898b00ba284c50a84dd19414dee1ce835b1eb20b245118a1b2b62284c50a937b1299353e40e83f7081a00a415e877b0e1a05ecbe08a232c4656e46a74e9f87d615d407f91b10b8a172c2e38039103a19f433b859f07da0fdc74f95f70c361eac3c782d72f014c06b5f8a229d3f207433e800d0a7a103430d802903e21dcc3b18e9e841f068c1f5820f0add096686a8259276d410e5428a6d13aa281c70596d91d59362e9389700961352dc309489584f253443b98616841f068c1f5800b112a083c2ba88ad2c3d083e44a81a307da0fac0d48b090bb21724107867f07ee1044980879b1b16265c5b98b9f2f72091caf48c24841f2c242e485dd03460fac45680390bb200341f681a9112a002c2ba8ed900460924093802524e25c2c07094ab0e6a10742788685057e0a940f18209041a083c186954101ba152c82154ab8e6a00341fb865b082219e4a5588030ee244d2a55c0190a8a1e2c1859541065e0394bb58b749613068c44a83eb07da06a458453f5ac1a28e29ebca7121ff16347894b098b3e2894b758a20912b068c1f5857501fe2c2487f8895294e19fa44ac1a307d615d407f8b0921fe225433f53ad8c421c44971531393fa06ec4f252f38fb21034a5548958e8a068c1f5857501fe2c2487f88d50f860fb40d488ad0b3e0fdc7ac92f308d6103434281f7275a00e413d94a526262a0c5488a7b148e282c538871d298a1f844dd89bf12a2251c598873d1f3a06d444a53138b3e4c4c5124d0194425b9c3ce8995187e5b0c6808a5b0eca36629d6cf590b3e123c2eb85c7275a2a0c54895a1148d4eb6bdd93ad14e94bce0d183eb0aea03fcb4e8b08a1ff103cb4e4b0983460fac1f681a90aea03fc4568b090bba17642e4803925e643fc33f81a307d615d407f83ed03522c242ec85c9115a177401c92f301c243fc2cf83f727ae4fd45478a5914921e6c26e8995187e5bf29fad6d3181a2a0c52396bd14e130363cd8c0d2e254f5e87f873507da1034342802905761decb0887ef069e1e3a87fc3f70cb61044207802904624f5c980879b132e2dccbdc8b9f21fe1a1c61295c5057639cc1b28278a7af08c432d8735057a1dec13c87ef069e56226c8d2c106b5362e522957326922952584cb0903460fac1f681a90b3e362cb038c6113763b7c5124d8b83460fac1f681a916121cec2ba80ff115a167c07083f70822103c3439579005200e415d961104620a941b2834f2582078cac495990f2e5b9cbd893d72c9d2c260d183eb07da06a4456857516121dc43b080ff0b3e03841fb8d8b06ca0d44acf955d2f3e4fd4960840d104255e42e280392e260a946c881e319ca55f29fac3f706ca167c9fa559f8ee21d8400683f7082219e4abc9223807244d60f882a49b2329446c88a409b1744d43b887610ede03841fb92232b3e00e4b088029081a56ac2cf88210b8a589c6c59712ae4b3d5c6a8571395765b0e521902f14a55af63618c90ac2308c4b008278ab3f171cb1752238d0a44d61fb865b0822103cabc8029007208c4a68511980720b0cacd4dbb8522488a584c1a307d615d445683ed03522c2407f8dbb05ae167c07083f70d0a44d401c82bf24460d6c1b292c12aba))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb74b678362899f0b7463c84ce977b19e4496852504da09cc0e6922303e22ac458392b9177a41440ab87f32fc12ac6b498ab0a0a324b495c835b177a055c3c5959b1c9f386401c4d018bba50e263cd55306b5133e16e836106b603fc1d88b0700520b0c39984cf0ef52ef61ad878b243514960708c790a4a18c433288d50fa62ef48258d01212e0e3c014845d2e8d34061399096977b18c433c8761125a1ac2292ca250a4a31e4ab88bbd0a4a31e407087d311aa1874b62929715da167c2e295011a012ef65108c7901c2199429296c5177a07240e987d32ae21f641c7802920a2003c7278aeca0a35e0422c8609222d2ef63438525944a2884292864f0f1a31e433c8bbd0716481c18286350c66003c03b8332977b149433c979f0b3e2c1678792e08a4b2894510867901c231e433288d5125a529400c905100120b740e681990fa61f643b787610ee20e3c014848d08aa4acc1cf834b0ae205742cf85ed160a147c292832f0a0a57345de52b796c62edc7d896b4a5670b741b182a52565414633c8c7901c2199446a8f0f125a0764139922320a2167c970522385be4c32828c0e118f2199433c81d904e61f5c3b78761001e3c444ce8afb20a258340ec826d125a4ae40829222a0a3117c25c841f206333ac50e4edda5820d7263ccedd0c6231e48289221206257ac95b5031a4425d6c232845d20625aca828c0e118f23b74828863115da56c40e68aceab630384007904b88ca0fd435784b52eb53b7663c95b115222a4c82586330c6a003c6318a870c4e462c4b28edd088a4baa825c33515225f3450780e10cca07544fb879b150e2a3438786272316265c4ce8b9f12ca260457d8d891ce63b7434b904b0cde5f3e091847128795f365438a8d18c62e7c8a557bb950e189c8c589652ed63b72bd9cc530fc55e760eb947aab6331e4ad8979d2f3f2bb494b55b198f256c4bcec59f1dbe26ec4de8d4317a626043cd8a89151e2a0c75a8e2114ae171453857818ae215bc07f8459005156c6ad897812ada0724bc4caed28f715c407f802928f6003abc0d5b101c2074c33246998d7a1a64bb5c4450add5b3e07f95b8ab6331e4343556d81c2199287ac58d09ba43d43e552b9925a56c40ec4c79ad9e31e4318867901c24ae416b976b0bb655b295cc631234a53144c892b8aedf5a34b7e52b9958a1ad42b6803902ba0e6495c8362aed718c48d296eba98a00e2b70c4dd19855b3e63c8631234a5314b6756d38e1a3f8ab67c0392d8304142b851a58e624692b5ec52f01421532a10d42103b1573e847852ea98b118c39786ae98f331e451250a982d24a6263ccc792b9e167c33c90a91506295c38e883b186942a62cf879b133a265457d8b63187e1f843f28c0b0e3a294c4f78421085234a4b5e8c9e9f370e048544c79ab9e167c33c80e10b8a31e416b8f9b0a0a143428f807f2c0d3e6eae7859f0b8a5b045104c799442531431e84f10f36265c4ce8995133e2f4c5cf88f716c621e44a387e10fca302c14794150e3a2a144f78a6d1bbe3e4c282850d0a6a01744ea80bd002631e40a28f9b155217e456583810f955316b608a4713e62a3c5418a0b14e2163438e94c50fc2079c4dd89b9137e24546a18b9f128e409cad58ccf1d0e3e5421186cb15815b063cd8997132a267c5cf8b63128e4f2e3f0871d0fca1f841478a85148629b42c693cb199d5afe282850d010a152a414c71d105233a2b5ec1450f0213a4be656b983ae59bab58c71d1b2d5a762118b76ad27117c007562b88be00e2b06c39f2d61389e71395289b0f5dcc6c355cf8cf20384576856f0ae2111407f960d2b9e4a5c332560d866a28945108f0f1e2258344cb899d12ca2bec97087df029228743138ceb19b61a7434a84270516063412a9629845a00c44575627995e283ab06cf0f1e2226545e98b632c19588e5e5836105360912b0fc3f5001d58363f194151f62424c5425607a52e1e3aae7c1d7039e00a422c800eab83149cadec539014956e6139839cab6309cc1af55ab99d62a0aad0c039020a15daacfca751f522a32accc951128534ce4f98a7b1a66282aac4c735100d560e1bd8a0aaafb1e4c2975579874a2892aaad78915214ede9db8a52aaa326ec76f5549a5820b5cbe954b78f262c9aa55c465001d4fd664b8a069b0f295c6c389fea76f2a0c9a48a42a75b09bc152530188665ae26c8d66f05ae099c6c851358e5a2a82717c677083936e626482b71b722512612ca6d1236290a107cc652c39068e5f489da81c3068c00583eb07da083c0a880e10add196e32d8a0c8493150496b41dd8a7a2c220a8c7d90fa615d44569615069e49c2070c1dd03460fac1f681a9041e002c0708151049217742ef80391c5e305c76c80250bb2177c2ee91b10f220fdc20e96cf0a821ec43db801710064f8414b8683184a570410c4e2fa36217641fb867b2b9e3092650d65114da09447399572849305440ee81a307d60fb40d4820f01c209225bad5f326022a2a124c2491d3d0b1e7ac962884932dd41f5800d001619ec39d85751db2008c12482c722692dd62cf82bb1c5e0d662eb95488577171c2e5803882a332840d183eb0aea03fc45681dd07da06a410780e107ee054415d87910bba176401c93b706b230945ba95bd18330b5c3c74b75984a55449d6465b949227d453e8a731832276a1acc79107ee) (ReplayFast.packedGroup 6 0x5772c0bd2c105ae0e7cc0245078a0e605603c800eb02752b437187d8b0232d3c5174493892619b2aa7d8051d26553ac07d1690fb160360358172b017014418550b79eaa165c85b580985221acac03d2c105ae60161ae835b01fe5fd2c01cb9f239a5f9ac00c99f128e265c5ee817126e2180423a920cafff1b9407097f2a70b1b649c2493b8c6e24eabfec5af0b622aa4565859306fe1f2abfdc1e90e5248c2bfcca49081230a4bfbc47f0c855fd611c8028afe71b94bf6535b934221044cb8b9f06fe4d6c3e551cd973e2f7436b91cd24195fc60aa8038afdf0e9c3f157ed88ba1232994c2b126515fa623e87c6a6a30e0c9a853098b224c226a5c3f71a9603829ccc26727315f9e9a9922eafbf165c8db87caafbb102436b8642afb73eec8e2c16f0c01312e24d91c4824b1f844dc8965173e26ec4a8812526163b546608b1908f609740918499189647129b4cbdd173e4da2be8c14b2f9b049c0bd57cb92ca5dac58c57c38f963274b0257bb812602fabd7d3a52ba95ace66d8a80a9bb009ca6e53f38e3a28c27decbf12ae1334603f850c8a37146c512464baf5e425a292c3f927e5146e3258fb319a21494b5986310dd2199428d8a89146a1c4c7de81c903a651ac22e90970fa600a44128131025636ac28685711376291c2cf85c5188640bc52b4fbd93e628d454486e90fb236ac1d297af13825f0c505451b9f66192cb5986e90c62199466885250a3607dc0ea81c903a651ac84b87d3104a1174014812b08c6516c2b885c51f7a5f4228dcfb30c965acc37486310cca334429286e90fb20d9428d97af84e61ba431881cf22d21174a3557499b56289aba3cbd31a8631bcaea57399b5627eab59ca2119a21494b5956b5943e3e3c4f056b38f3626545b19571074a2842b49cd2513dd3dae2e585708a4b192c2928ba501fe33443748a2117e23dac76f566192d226f2668c64b1f661bcc2928cd12cc218c433281d7039e51ac84b845d22d15986510864b0de61494be54cd18c96334437985252cc133463798cd08c97192c512565598c2259ab21c5970b2a2132a07c36b29d5192e3258a20a26719648994f6981020c324c9c6290cd91a66993849f12fe350c675464b9ed2192c4c98fb30d0e1a64508940f2c072a2cb6d8c1aa81f075431886650f361ae4a0789968d331a64aacd69f14451a66511950914221e6cb628997132a55645cf896516c617143e49571066e287434c8a1e9fe31b4c5564af591822e7c9d28af516693da64c98ff10c96580cb7a86310f360e944ca8b630fc6406c7b48997173e2f4c1b893a50d723752b01c64b14213fc6325899314221e6c4cb8b9f1446580c5b3d7af1439264e5128a211f66264c5b386e10c6219940eb864b039e19e44f0831f14220e947f85633810e14327f8d46b08ba00a42328ff113761f942cf960daef215c24c9c993144156fe41b890b2b7d375646789bb067e1f8c1128dd49327192c5b386e10cf23ecc4c955cd86e20b2c19f49939e2226545b18a110c6236ac3868992ab7f10fc220847509954c362df87ea96cf2d9c512416b82d62af25b3cb670c9619e47d98a210f36265c4ce899515f62d8c50889e1143a1c746758cdb1f6230d42138423075a28545bb82d31312138c0218049142602f47a889c69f67195c0704b678c9619e42a78b67152228e4add8a93150e27dc50782cb06e217c418c8b3b0f3a265c5cf88c1131235fc9d28fb709ea39fc23f905e96cf2d9c7d98a83141628d41d28b4f06e258cc7d885c5137215c446680e92c853ece788899516c628447d98a1c96cf2a3c51b8a8513ea28341d28b66960b2e0c7d8464b8a4a192c3759177160a03fc72bc2d725823a841b04b058a4a192c3768b0514421ae4b73879d132e2e7c72b8a93155a283a72bd6e70f3a26545b185f30b3e2b3a325d30d160a149432b864b14420b5c35c95bf0e0e12145118a252d8a15bc2cf8edf17c226e472b8a9cab7f0b5c01394dd070e09ac187835b073e2894ad8c79d16ca55c228fc51f0a0955c6b6287e2aaa7260471054399a863ad29d1caad2ba94c362928b050d724c349d1859f28725b9c3ce899516c63b7c54997cd141d50e65448a8f1506560c73953a3a61a288c3e495830ade1114b73879d132e2594bdd96c528862872986c9ad17a65d245104b058a4a196437086790dea2c1438151178f8e288a582cd87160a59bc961808106652c162cf86b914423c3c3ce8b05132e2a4c9d18a0e9b0f03fc2b8420b8f12486c6c386350c661e342e485d90b3e003c083835d06ca5afc510879b04162654bb98c3f20a3327c713c4dd1425361e31a86331b0e2c1c2ee966c9b0f1e2490d85dd0c661e3494b810722ae0d741ce8025177b11a497544cf9d7e1e6c4ca8c3f1426133cb9c8b372ee5133e4cc84291b0d076629280e10cca07640e784cf07620ecc5de8c79acaa2bb25decab10071133e070866503b2073c0eb82d70a4a133c9608c790ede12345de878f0fde15c25ded2c108aa073c083810506a22ef263cc52518f20d8c71384810ae931e6083810506a22ac45dec67903e200e439a800f054a11643b99116899f0b5cb11810701fe2ac4014800f0f1e11641fa87950869076607086650cf214944968bbd03b20b742678c792b7203fcaa9836298f307644968c7907620d2c58382c32b7e1ccc252877a98f3)) (q (ReplayFast.packedGroup 6 0x187cc018a4918da28342038d13037a06d44b7847f0dba25ac4b88fab2c5d600ec26879b132e26744ca8bd3173e473457d8b6326fe302c3f29803147e27f46ef9129245d600e5b187e51816600ac26c1f70e8a153c2f8879b132e26744ca89a1173e473457d8b6310824dfc60587e5300627f4894837b062a541e64b83a920be00c408e9506b0072f7430f8d13194a097cc0157ffa6a206d44268fab130e0ba427e528784124a1cbff879b132a2d8cb6d87e4afff4a1c104851b2ffe612e7af8a2eafff4a1c104861f12be5ffc3cd8997133a26545cf91cd15f62d8c9bf87e5309628fc51393cda24e4f32c25c7e517ba187cc0bd84b19495ffe94382092fe6605c014810f17e2187c4af87e10fca1ca4bff8ee3144d5ffe30f879b132e2f748e68ca50db23d54bff581797e2093430f895f0fc21f943948ee32fff289c3cd9803132d5fce26997fea50f146cbf98a490f36267c4a3899516c629f4636861f1a26097c34482090e8a257c3f098170e5229cc7ca86dd12d625c442c8855243a4a1abf9d81b2ad2082428d984d14821e6c4ca8b630fc21f94386839f1e0e601c01286e52a8e038431b97f3001e29acc168d5d14a16136104861f12be605c3cd8997132a2f4c5cf91cd16c61f943f0828f309a28fc6ef9385245d605e3cd8997132a2f745b18d4b0fca5fccc0b584d8c3e257c3cd8997133a26545ee8afb16c632949bf87e530971b64c0158478e7a2a94894582faad22b3a81bd4ed206d08261048a20980f09341718a35148e101c0fb9325305e46bc9a9800f0dae21540c18fe311261c340df8c071b5556ae3b394598ed2516474a4ac3880e2f745b98ac2998f140427c806d198d55a637395aa838b08e491181c48413146cc0d81f70a9e08247ac95691eae611c53b55698412146c7ac981b03ee153cab48a851fee611e3cd8997133a26544b28afb16c6336c6758fb10516127c89084230292217447f8899196e06340f65569841255a43cd584182ee586ac19c4850add55a64cb8a1d0b3e1c74be54c6d98da6102905caed00460b5c1c381d12ad12bfe66d8ceb1f620a2c24f8aa78292218a1a3c6c30dae1f1452184070b2e2bfc56588471212005490542098b3e146c10486b90ece1da474a8347308e29f452094590f362a9c535434784121b9474a86e70ed21d9c35c98330b3e146cc0d81f7068e611e2b8856f264704a473cd0730a190d1e087859f083a51643cd899717ba2e7c1a398410f8e4e94b2e43478f36265c5ee899516c6267457d8b9f068e39e43e487c706e6611c9918a3eb08f16bc2d885912e55516630b81270ae10826c19859f041253b42b8856f08ba00a407c80fd23373714007503781c25fcc01494592c190d1e524861f1a261e6c4cb8bdd3082097c4ce8afb119a2dcc2038a370d121d142a7984714e616bc2d883471e525d847d643478f0a138c8cd8185030e48c43ef8729068e0cfc4298115206d611e524861f1a26097c34487450a9e17c4bf99847005211fc0878facb03315c42b7845d152a1432b69d12910995166a2c8dc58c7253146e28038ac5f5d8442a5397835a4e5aa76c00d0c6e53b273cd81914593716398971684130384c1986890b3e146cc0d8745049a082453e8a2f2c5e29ac2d7879b132e26545cf8b63217239e46e28a051afe4e942c892909b8b28bc013824d2cee1644aee93cd1b8939e628d8e7914f958be517824d0d121d14b178a410f36265c4ca8b9f16c65b4c5028d7f274a4d442ca9290ada75b4c5174d1b8c6e11941fa8d1b1de1082628d859f30660824b1780e1303615c4c26984b00a21432c26c56f0582009caee81d12d7e1c34355850d1ea21e6c13c8301002e267410c8afb286d5cee5168d7f140558be0138571264a5cecb0d946c841360cc2cf820914461e6c4ca8b63132e2e7c73cd32530360b04013851b1cf215c42b7810308c65274b174e79b09a39e4b2e584d9a6e0712c1acfab12d55b4e992982f1cf336acb69800e841360ccc0d98350582167cc2685712f06040c01c949d04660e5c13c82091cf161362cf984ba64a0b041cb81c5801e071411b8278b06b1e6c4ce8afb0b3e4c94c17800f0c7208dc16c9834b05f074416085712f0601440818039293a08cc3589517041a39e61db82a492df2924506861f080e344c3cd8c5b036a265c4ce84e309c220c47d58b731cf223dc4b788450a021b74035982eb09300542215847949228dc30f84071a261e6c9a48c5b132e26743c288cd15f6466c0c2818724621f7c2518729068e050c431580b85b6602ac19c59f306661163738aceb08729f4c20d323149160fe0978616b067167cc1b8aed0ae215bcc19800eb07b11749625833820a118cc19583b873e0d8ac1cd44908ba1ad2c1bc63708ca53148d295a0ac5f1354b17544985ae512401458359fc65cfc3869436b06718e4c18d1a5007160be00a847908855fce26997f2ab570e1c160823903a209e26a2ca830e3a04943f08d452b5553ee783800f0c6e53eac16c10705be2bb45d583633057176c11f80389e0f18e416e8f06b05326b48499827874e5f9ac12c8c32125608e393842d0cd96086911800eb03f41c45529384b03b2f74466907110aa2b2c4578aa90286507e1a1941f0681606e28d8684b033265c4ce8995173e473457d8b63270a4dfcbfe55dd8ae24c94668850d2e2a) (ReplayFast.packedGroup 6 0xd72561c2cb130d25be118835a92d71f5c9af87d317b637f4095952a89ef2f7446084f711d91836004808a871b34ec16f878e824b049451041c5914e454a092c51b038a04941c6859f2e4a5bb42cf87c30e8a1834950876701c223543ec850d06ca52b402e846b0f3626545b1899711822f7467f8a07062a43f492a924d059e1f943f08c0b07520e9c9e98aa9215e4832306cf590f361d142cf899516c6267c4a38c3f132e2f743e18cff14865b0c6898ca50b8a1ae412f8a6d11aa3e543068a06908f0b2c0da8ac3199223b21c6c38d2f92071450e438d824a606c57685710ade38b408287670ec21dc43ec838d295a0d441a5978108aa003cad780388c1b1b7456189710b1e2152104c8473091071609287c30e8a146c34486e301c208244b78a7b0c3e07148958a35206e26ec4df88c3128e48bc50582cb12d6291c3ec850d06ca017430682ec92d725442038b3112d6190a917c6e301c2603c6e8876f2fd925ae12f82cb036a22c47d584dd12d6295c36e85c51f2a29c281bd12b206d0716c0d896f0412049437181c5146a40dc4dc88cd0ae215bc074845d301e282c1d28d3e92df0824092851b12de612c895c6e301c2604c012802708ba5fb497592c50ec6003c31b954692df1b8c070896f0fb21f4c286876f02621e6c4ca8b632fda00a41c68ee492df44ac987896ea2571e6c4ca8b630dc603843f087e50e1a0e7c895954f08ba12343b787d2a2571e34358834d0fb140c61c682392d761e341b04d5185d2319a4b7ca130f3626545b187e50fc21ca4605899f128e187c4cb8bdd1dc63294689825f12dd3516783800e92df28b45138f951f3a48ba104ca210a360494c0d82091435130e1b38315079d08262cf82090dc603842b8856f0fb24c943e9850d08ba1d8454a9715071a586a104c6e301c2082498784c2927328a416589fe90cf28b41658a0289871e6c30f899516c6267457d859f0dc61a243e187450ade130c22e87e30cda48c46d1980f14260a2c4ff8a4f1a2644840de8867121e24e2104c59f0dc608242b8856f0a0a143422e8535301e3c5241dc25f1f5908262cf861f0f36267457d899717ba26545b185110a9e082426187e30cda48c40a4828b1426127c43184071a2632940c2825f15523fec7dd8c5a8987167c2b7845d0dc6603c2b880e90f36187c0e2899717ba233434487c30e8a1f7c2518729107616c44b78d13194a097c429883715523eec4358973098525be2b880e9144e34fc4fe49399f76130a41dca2d1a7e280a261c61f0f3626744cb8bdd133e251c47b8b73080e344c6528c5b0a021b742718ffb003a130c9b881b5088602d4037451f81d234fa0e2c6e3306e2b3c1c682c10389082640d8e2c824b146c2a782090a3e049453d8d45151d04962a7851b0412147c4b78939024a3d5c41d95b4824b0494214879b133a2bec8184c07823a4e32092ca530e3a1f84092963092df147c104851b22565c9428d896f1aa23d645f887e10fca302c38e872914da1e6c4cb8bd3173e301c36c8d0904ba1f22895d725225635467fb8d50a2572fc47ac87e10fca302c38e872914861e6c4cb8bdd302d42de5ee8b9f19b24f3272bcf0729f6003c74a846522c1147e510851b14362fc428f82091dc9346e77189fa98db141428680871d2a00a4aee82c12be925bebd890732255147e5f88c6d0a3e25bc104861f0f36265c4ce8bdd15f6352c68d87e10fca1c341cf8f07001e041c16f8aed305a455c1ae8ecd18f2056ca1d839c9a3711948b08d1a980f42d41d488588a3f25bcc0d851b05ae60bc60386e508ba395cb5f92c525d6147c79acec7001d31b64b782090a36606cbf98c0717e2395c6368a0d0be21d143f087e518161ca428285310a7e1e6c52c89db132e26744ca84291a520c6c1d488c111ee30fc28995bf0092217421080ad24aa20c2636ce570a0a14fc3cd8997134221045cf87e10fca0a3c60591cd13f244a42f884f103ee1d142a7974d18d9395e070907322c23a52603d569180d31b61bd9506980f601ca24802906ae58cc72b80e092df1a24104851b3036153c4b78a7b151e291c30f895f180e282c636891d13721f843f2870d1e6a40de7718a349e6b0e7c5238a8f1e6a29c4648902f0d72295cc1694fa9e6b0e7c523902f14ae60b42e295ab29f531b6203861f17ba2e7c59897dd22524d440da884d10a2106c7d5845111da0b3c418842310c1301e5478a4718da28d479a8a470c3e28d42038bdd173e190c35c8ee31376310c8178a5727ae1714603903698db2a3c636891d13721f843f2870d073e601c37294fb205e60b452b4c6daad2187c4af840717ba2dcc5cf8b312fba190c0d6825f18da26ec4df8c43128e40bc52b90b714e216343e585fd0a020d9402e830d02e20c944ec50b78b8a2b3a636c7e10fca1ca4bf3496f8412146cc0d81f70e8a4a1cb17984b0d12187c85b8a4918da28dc5068d1304be0b2c3cd81b512de265c23f88ed306a1b7285bc61f0d12257c85b8a2713fa1e6c1658371132e26545cf88c1119a47345b18d7f224e1f9483f8f551152048408b82f1036a32e285bc61f12be101c689879b132e26545ee8b73173e47345b18ca50fca1b64bff90b713f558beb178a410f3626545b18c3f0fc21f94386839f1e0e40bc528982d001e18dc232892f0d6e08fcc01c359159d58be34481f70e8a))) (q (q (ReplayFast.packedGroup 6 0x1e2c70c420d8ffa3a5410680ff024a1cb43738acf156615d42ef89b708ca00e46a2c3b11a8908363fe8767024a08342e49458841b540c3fe86e30d7208343cd8997173e4114b32965caa071ff474a810f024a1cb43b398530dc61ae410695030b3e598ab32d1af1445598e3cd8997132a2f744608c3f2c0229f451b8a0d2dfa296430f8d09241a0c54165949909ce13a40da8405158158064cb8b9f235e265c5cf95dd955a27eaa81c57101f2466e1dd885ea08b1e6c4cb8b9f17ba5874c21485fa08a15c23fec7fd10bd414e34990531581217e092885f2336177c2e485dd18da1cb434284d50ef652ae15f8038a337049442f8c6d0e5a612a42fc85f01c20834092872d101a1dbc3fe83970d0a466c2ee85df0fee37140d497ed0072003ca55802900fa1432a55c771295608ccb0054d1836a13a4415519b8ffa1dbc42f80e1024a1cb499285712fda466aa55c23329a1466eb8a9045ac3614323fdc7fb0bba1352636c025004e59923fdc72d1002201c3c487fb298a411242fc1250e5a217c3fe8685233631b42ee85df00720afc3bd907709aa08cc012966498db1cb440088070f121fec35895eb08ba31b28cdc1250e5a217c2e497f3309531b6232983e90bf1ff410681250a9e203440a879b132e26744ca899f17a62e7c4608afb187e31b48cd859f0bbe17646e296d1084206a4007803b28d25874b2e956b06d61f2436c885f13fa28fc18a8b352a0642d2a34d02f149106a631b84650351466e396921b0f125314357845d08ca15c4b8a9745233531b6092876f01c21cb43fb97ed264a31b4c058dc498db04943fb820d0ffa203440a87710fe24c943b780e12fda1e6c4cb8b9f11822f741cb8c6d001e57ac14d85710c3a5b9c07e802904f206b4a34965d295629f45988a48a9572cd44fc54699446228c50847fd824a1cb43fe94691006201c3c485dd0bbe60c2a34c3b10766615c3c496ea8ffb1cb43fe946930b603fc751823f15c22b3aa34c3b107661fdc6e298372ce137860838de124454af6bbf961c9d471ac43c6836298db598c90d47fd8e5a08e435886b308c62c1c3b5c7891bba486a106c1250e5a08343b587671d2a1b9c3729853010e58cc750850925ba41cc20b86850d6e15d42b7800d28ca04ac2e4880330c6152a3b5c20d01c21a14b1980e1024a1dac013845d30b660ba3b5c72d005255a463696bf0bb2577217bc2f71d8d08563c58306841b0494c2c984d0e5a51a43b398530f36265c5cf8bdd0dca1b9c74a87690ed61ae434285450ffa610c3e48365042a003416c81c70c7210cc751820d100620042ef8bed2f3508360e382d906164af4b858129041a1a9cbf04215a956614cb68986510062004a32859f0bbe34a4049821502fe04cc2b680fd0d6e18dc0074215864a085407158658f16084ca55c07b29565c2ac31c78b01025582c2fc32501ce085610a830c8ffb0b5c07f980723d6615c3fe8aceafc315c42ef87fd2fc161762fe9850b0a717646d456659cea614c0145469b09a0494c2c872d2cca51a4012802329da1e6c4cb8995173e30fcc2e985eb0c355ac53e585f801e01ecbbc800f05b615c402d859f0bb2024cb6884290a315b46b688a58b0bb37142ef980bae2a15c2b68d7732ccf228c5145469acca038409296671cea00a43c4845d2fda1dbca345667824a6164c26980b0f36265c5cf96650e5a61743c4868515660744160931b0a9a5a9cb33921b0bbe00e411982a504f2078c1b296d12efe1f2ab33c24d0a9e0e7cc2f803929420d94b338a3f233a272ab33c79b133e265461f899d15f6265cb33977310be288ac2ec72d1fc66172c2fc5df1c39602eb32812530b21a14c058e7500520e6c3c6845d2e165582c05c72d1fc60744c2f94c50d621abcb9a82693015617e1928637309e545ac2ed4c50d621abcb9a826904ce602e232800f301600e42ef8570b07f1ff4c1f485f89ba55ac42f965caccb049439682d730ba009401180ff300e51248f583b32cca090463c94aab0bb0494c2d95690d09616e070872d1cea00a43c4845d2fda59943b78802b0b320346e858579a0257e2c2ac09f001d614e3c4845d28d161464518a2cb09f01dc007584d824a172440a97f328b2205439685c9309720043c488070ff657ac3588465307f15c4b8a8357076960f657d89810e2e48c413f87509faf1c5c3a38fd7155160e60328abeb06b1f5c3e9838b22d2122c242982fae161432472c8e51f61606e3c28fd48a37187c28d4ad795ae1f5a28dcb2f157e190a092c51b024a19fac0bcf152a615ffe11c922283430a640d081f4afcf09cc1378218af8f1e6c38997c6af932d8c2f95797956a1f626eac3a506ce0b2c6ea4ea181fe3a84a24574d9b565e5c85e5725925e2b3ab76cb9f0f924d4c476837d10a2062444881be8b370084499859aac6b09040d55631825a04bc183562f9392228c4ed55f594aa338c52c55af97ba2cc40de8846ab5737f43e950778ef641dc359554f89c601baa7dd51f1099217e30f88ed05a20b4c5ee97dd0b2e213420d94fb10563b5442f551f9f56547c41555478e425072a95c6e53079541e0ed819f033660e2a7dc40109e623b416982d1105550ee3eb87670fb14f5e1678830a7a723543b392a0a50f0b74b1a4125824a2892917c23f244544ae16e8360a15f211c32350378ed260fc5ed4cc98536) (ReplayFast.packedGroup 6 0x3fc342817b0c2e1da43b18481100e4b04014835703a22252905c1250ede0d1cc05820d1eb21e6c4cb8bdd1436352cb5f4c0d841a28721a3c1250ede482c1a385c90b3e602c615820d294e1dc21a3d20b024a1dbcc058c2b041a3d643a2854f0d0a07dc60685f1068e529c50d879b132e2e7c6148bdd276e51a6524984314b25fe420384dd0d8e5d842cd53b799b23b54660930b080e048c8e0c25d20bd0d1e7ac8a77140e290c529879b1a26101c26e8429132e26740de93b72ec22f745b988f7194a3dc41a3859a981b049461594a724161e6c4ca8c3f133a2bec4cb8bdd024a1dbcc05820d1eb22874a8197732dd6482c615820d1eb24704606520b824a1dbc4b5820d28d2172450e920b0f3551a6092876f301625ac615820d1eb251a450e8a230f36167c4ca8c3f133a2bec4cb88c1173e2f4ca7e8a6b14a228142108429193e0dec18a8aad0ce213a436592112ded53f63cd85df0bba265c4b28b9f17ba153c01c83b11c321e2c8e354698ede25ac3cd820d143a482e9058a7d141a0c54a7e520b985608347ac8a1b2383265c5cf8bdd193a3b5423d920a8edf0834092880d102a47042cf85d90ede51a4a9951c7993a3b5466086c3261611ec1b2812304ba0d6c426822508361a5c8e3869aaa671e6c4ca8c3f133a2bec4cb8b9f17ba3d64b89984b307d51a609285d90ece038440a96be981b1e6c4cb956b2a651dc63cd8995187e265c5cf97132a065dccc1f9469181a1b0c2038aad13f91dbe09291c10fee17642ef85dd101a1d9c3b887610ede2054615820d0f363d6450e8a1b14465b9c4cb8b9f01c20cd4ad78445091a15d4ac8868519820d94b088038a8e3002c234541daefe3272905cb9f193a33045ee930b04ba048c3618965066a5f2c2b784450d36061c144941ca38304946158761101a1d9c0708771102a08347ac868523825f0c3cd920b132e26744ca8bdd16e62e7c57d8c3f2fe251c450d984b98525dccbbf96ebadd629caa38d3fd28e15fc657987951c9215c42b783b106ae00e422a9448af870494be196bea3831a140928c2b0ec220343b88815066a08347ac96e70f3a265c8e0950327fa5f0c2b784452b5e6182be1caed15e61e5472485710ade0ec41aa908f208a00e43c78527014a2ac406780cd033e069410c53fda2322a128e0c125101a30acb738aed102a0cd41068f590ae215bc0828445211e47049fe8a1b2b5f1e744ce8afb132e25945cf8bdd2b5e53f45068a0313fe336466086c30b2610a41be869b109a071433854fd8f3a265c5cf8cb514454ff634281f7102a20347ac87450fba29dc5428a0714da0dec18a879b132e26744d08bdd173e23dc57d884119b244a49fe8a530b26368c214884d159619c44ba88b7051a4e34395903928dd47063ca90452382149a614cc9d1492101c614547185ae0b8c53b8a85148645ecbee9353080e1f2c42688512f72316c28083651f5621a4579879509c6060c037947115da588c00780ab224653f2a81cf592a66540c5428839140d54ce53e88391409540e5cf8bdd193a2924c218a0d0d8e54ca9fec997173e2034a8193fd2b5f265c5cf8c9d14454ff69fe8a7caa074fd45425171932e2e7c50e97c3144530ae092950322e230ac2e48e2c98570494a81917112d61e6c4ca8c3f041a3d64c0597f10b3e60dc615983f2b5e5b9cb7a8d05142560fe520902f14a150ee26e8ac2985733d4615943aab5f1e6c4cf8947132e28ec52789ff1f2a56bac1bca292b86327abf8d5031c5a45c2bf0cc3314a15a566d18a3aa9a300d401b8733076a201a6e7c00b001a0fcc6e7517194460494a6885c90ae204941068f592a0653442e496952fc21e6cc1b89972fe245c440387630e6a1cccad386170a9205dc01c517182aa586c50e8a1b0f162e7c5ee930b22e23302bf8c5c91a02200490d87352fe160de4cb8b9f2dea23b4ae198319dfe46babf0ce8d0f2a5f84c295695824a53442e495030ae215bc839850d2c3605540a59695100d534610694d12ce15f8668097e0a9a35344511511191820b2c18a83671fb623b49089110a9a360c42cf81252a06602c1068f590f36265c5ee8b9f29a25afc0708d4b0d7246bc5175831824a540c106879b1eb2265c5ee8965143615bc22285711a961434b0d8155100e1c3458c8a1cb01717643ca98531a02486cbf0c73500725e6e2ec974582b205548228576aa0708347ac8125101a2054a8185d92e8a1e6c4cb899d132a2f745cf8afb187e5774b688a732dd62a12ba2c125101a1e6c4cb8b9f14460494a8185d90b3e08343b380e1102a5afca68d6cd0f36265c4ce899513422f4cb0088c115f630fc420847f29a228bc5358a51140a29dc18a8fdb1d0e43043658acb0e3e1c8455454d18d861b645038a3114da294c64f8cb1216a1084a6856eb949213745a28a7d198a610cb7e84291866101c36385ad0ce20a34bb08abcaa070834092880d102a540cb38c79b132e59965cf95dd1445598e192830cabbb5b34b2e956b22321b0c8d75503aa0604943b380e1102a58cc2b8856f0a1a14149ff8085208a152aa81c125101a1d9c0708815041a3d643cd899717ba2e7ca8195dd14fa28dc5068a73150a292466295aeabbb5b34b2e956b235e1b0c5038a6d23f6290aa81d5032b9f28dc5068367062a0b2c87e55039dfe51668d795dca08b1e54ae747fda3d6)) (q (ReplayFast.packedGroup 6 0x164b3d4f8f9e22265c4d08b9f108246bc51989e313f60dec7c74edb9db6288ab70d45b0add598e35c95af8f36265cac8cb9f288346bc5084edb824a387c10686311f663f2c99281d91db65e0c21895910ade15c422e945b2c36135c014810f01fa049c09586130a9256bcbb888091cae510432c9662ab5f18c43c58039001e072411e9742a8831e6c4ce89a11082265461f8981132e2e7c5b9839f1cae1ae48d78a33144e28a4ae18039306e27ec9a796e104f6051c993831528822af2ac8c7952f6214bcb53945b0f1e015cade4edb9f6656443434e1fab5e076470f8a230f36265c4b28b9f267e55cc9fe856f0d7a3b6ab75c0550ae1387e70f81d92b5e5bb439f80332dd55bb6a3c8e1eadd708347d9885e8b83265c4ce8b9f15f61702b5ec267158956be1068e1f1f66049439b873903b21a1cac895af086a24ec31880392c2219940e49685801e040c2b85611a2ee1a7c07c8572ab5f04943ca80392f364c9421896bd2de15646c0c8fcb83a63f2aa1bcab914b13b6e222892e9c3f288c0ec8e1f1db61e6c4cb8b9f2efe4cfeb4f87c6a43755ccbb98eb527f93b6e1068fb3024a076470f8eda8ffb18c43fe4edb8f36265c5cf8827100e395c35c8a13199e286270fc12503b208347d988271323471c403492f8c4e3b6a279c463125d083651181d909e608323b5c79524362012106c20d14451aae1b38b3a841b0764106879b132e2e7c50d89912ae62a74b2e420d83b24cfc106876b0f36049470f8789267e083439c80390f16267457d870d03b21a0450d93250ae215bc08180f908ba1aac0078029286e5cfa106c125041a201ca99ce1d23354cfe01a919a9c3f0494106880510020a8ca3c8e1ea4370a8cbcd9479007108361068a22a0a331948d74e4fa4ba170a571cbfb14350e6e56a82690735083610681d909e71a040fb879b0be2265c50d8b9f0a9e2b8c5cf892714662abc2794ae3943e2a7636691ae89e7187c5cf8bdd146650045e387c909e648324c8c997173e249e3e387cb06d650023b5c73f0066466a267cb9f12ca1f2470586950e1e46bc519420d83b2209a105c80d12d50766510820d0cf200640928a9d19ea41442cf85dd0bbe17642e489910a8a1dac1058e4f03b21bd4381875901fe00e41d88ae306ca4b040978131124e133a3b5c76b0071264609285c90bb2177c2ee8cf50cf23ecc4c8820b1c9e076438185050a1a020c2a54e4f824a1e24727420b824a33d47d987670fee082c0ec5051841a2a74092905124364cfcbcf81d90eb22c1c403521b824a083454e9051267e34043c4921b03b14cfe3b3979f03b1486e6c38702a0a318c439686e10d6208e45674c6d8c62531254ec20d024a33d40928a9d0b9208342ec859f0cf23ecc90d90508ff718c439686e118da1fecba9521b944617242ec96bf24361e6a4c8c5c90bb218c439686e113221ac2828c79b132e26545cf8c3f20a25b4290dc997173e3c3cb0e96012dea1f1467cd0fd13f12646b5f8990953b08340928a9d19eb1bcc67a4a9d841a19e47d98125153a486c3c4879519f2201c38687590ec61cb499f8a23100e1ccc39a8b8d2a0715c430b94fd829600e299fd4fd267e1992a7ec5710a1a185ca0ec14b2c354cfe3cd899d15f628544cb88c1035a5afcb7a8f0f0a1a01741778c35140d33e6092881519f2482e5118b8daefe2e3267cc125153a486c092820d1f661e5440a96bf041a1e6c4cb88c11f661e243b38665035a19e4b7a8f0f0a1a017417789f8953b288c092820d19f2482c54e85f11f664edcc0587dd0a9e1e6c4ce899515f630fc50a857102aa0ed413d8a1d142630d482896e10e3e051c99f4b8d971a284254ed20b024a33e454e820ca7a711540144a9d9f664edcc05879b132e2e7c1cf96d12efe1e6c4ca8c3f133a2bec4cb8b9f0f8e1f2cb42985106ca0984705847d186a1c34390871f10021e2c54e905126b616b455e53b78e5a1b8472b4cf9944604941068fb30ece20543b0920b1cae1fc41cf93b727a600dc13d977f0f36265c5cf8995187e267457d8b7330a21f2c3e382611c161b243138cf8a7a7482c092820d1f661d9c40a87611cae1e6c4cb8b9f27a65b44bbf941ca8d31a3461a541d8f36267457d8997173e2dcc3e587c704c2382c36494691869193e32797010ae133e667c96d11866414438f85ad283a284a67cc36519f24b3c3c74cf98f1a18cc31a864f2636003c67c830aa8d31c8438f83b5142604d4a0ed1b715794f4e092979b07694ede09288150f36265c107965d276e27f42c68a02a76f23347fecffd2bb1482e1068fb3238f15c428681552c35395e31895eb0ffb1ac493686648ed71dac3b38e9501fe1ff23b5c23f0e6a0ec48d2876b0d6526de5708735076226dc72b508597ba2e7c4b291c69857118cb924c298dc633d2606ce952989225630f858d0f9626b44a897dd134e232c48a84071662324427c85010db21e142708341067e044c0c394fa8edf1e54724435786d62e7c46691af067e1ae4842420d841a28821a3c319131d083650d8685181a049444a85f118561dbc1a393d306ae0b8cc05820d1eb2153c0fb879b132e2e7c6148bdd28d22e7c5ee8cc10d864c2c76a84f388f60974091905f09e65bb244acc0d06ae049461594a714361e6c4cb8a23173e50721abc3470ede30ac092920b0b9215c4be0856f020a) (ReplayFast.packedGroup 6 0x2d1c02a827d112a606433b867d0c3e0e6c7138a2913c6289cae189fb280a10a4203981f06220dec6f88c4525361654c144e278cfa389c1b5861f103a1a242038d412dea50aca9f8543237312ec3084d4193ce27fc18882cb1a81389e4f289fd12ee0c441d298248737284402a867d04fa2254c0c8a15074a187c40e8a131c4e5f0c386839b216f278421483a50c3e271c92188f311e223ec5ee8b7316c62ccc61f88411d7e607c66c91b9283242da1cdc3290a864e5c62b8789073605e430a542b8c3e19f42148a13080e1374622942b130e58244888baf13bd582626e84070c3e490c47988f117ba2dcc5998c3f19b2190c6908da32ff6327c2cb87c50fbe6072a15c9c513860b2c0dd8987129a2cc29cbce270c3e284c602c407180a0b244c3894d12222cc49cb84fc980b101c183830500ba06b460241998332003a4b1d56f1e2522564b1951f28560e9450c836b2af6389c44a557b86d60e946238895912a28ea623c429188d50ae5148a27145a5974a1550b78c3e5fec85b84271579547e02a949bafee1e4cb248570a16f19b43938abc92c72d1c02a427d9446258c3b380e100aa20743d8850504f9258e511973f12c6289276bcc332f96256a61dd7f7299d258e02a86770cfa5cfcbf8896314363d6461d8ed71462294c53685ab12be2d3c1248a530b5610a44f789d526824624202894d134e41c49e690b917ea21344dd8c431a861464bfd809710b13b5e02a97f10cee258c50d8f5918761b0c38e8c8f145230cc57d89bd293530eea67841f143a1b0c38e8c3b1dab0fdc9534963afe2288c13ec0550cee5cfcb0498431eb219f43a28ed7143609f45188e0b14da5b6444a427d880e1e4c361871d1daa09f44a6895515d2107c21384231666258c47c89af0a4e336c58c8697199e14ec0c689eb145a547c4e84ed7a16e3d6476b8a7f14a25d4cab792f89daf101c76b957b14a629b49fe942aaaf71b0c38e82c7281626b4bb987c69daf55ec5bd8ed6a16f3d6451f8a3b144e290452597470b5633a44af89b9216e5ebabf8c0552fe214f430885050ed20382b78cb732de23482c21ca49144e290c5208a4b2e8e612abf8c0550cee5cfcbf88793164e107c50998431445612e3618c8eb087286c50e84070d8630ec38e8a24afe35fc450a55b7880e56daa8fcfc92a3e11b448384caa83b002c05241dd8ae214f40ee941d0a115fc67ac97f1144a5a84b6d8c3312b62f74b728a133073101c50d56f1ade213f2c0cc793301714dcbfcc5272fef423c2b757f19eb22894b5097c392ba30ca7b1cf6314b55ebe7ac8c3312b62bec5ee89bd0fc65a2c2038ed6aea73d5c53f574794861c74525573f80aa20443c88f3f10021d6407091c700aa20443c88801301619dc3869725942a5c4e5098a2314363bfca0657018f2a36a4b718804adf71bf43e956f18242166ab71d47927d15a9e3158098ad0b4c94b42543b89f6502603698389c931e54ae88e48a08b258c4bd4f118b1a502202ac0551441390615787171c811a065198a310e1e1a0202ac1d900aa1a1a340ca331a4a278a106c9ef0c4e27944f3943b13bd0156092820d03b21a04a7d8f111f660154a91885f0ade12c439f93e1052e591c092856f211e15c482296a727fe153406780cd0256086432c87d8ac370034b71962aabd300942344055841a07643408f1100aa591a7e5ca6d02e2275202ac1250f2a39247e585710ade586c82293ff00aa5744891802502564a5c23487d90f1e423c00686592d4e0b84067830cab7b4fa44024f1183b21a042b784450f36265c4b28a1d143e3c4450d55879c621f627e5c7952f363922084c0350016117c08485769e231c3c9644df7a12e15c4467c2731bed1a0610681d9119e1a0431886e91f6619940d6864b1e2228444cb88c1196227e2467c20d119e3ecc37486311f9619940ea9097072a556e0958570a9f7203c716549fadf6003aa1bca1313f2329c4e34edb88f65fda70fc61f1409233e0ec867e841b076410686868c9f1e6c4cb8a1f173e57a450e420d9db607640929587041a3ecc0ec8edb119e548c42f870d0c9e2a2c51b8a8514922ae4313879b14b2265c4ce899512ca260457d908d1ac6107c211852f0ade11142b8892f0d3a4ffc360822b021e53ea327c1d91db6591c09281d91db6233ca91864f0f1e527c70f464f83b23b6c10688cf252e50dc7c786330f1a2874aad856f0962193aaadc79b132e26745cf8a1f15f61af4bd75437a8f25bac98d852e919f3b6c70f81d9024a233c5458a852ab61e54a1b555b95162a14387862715721e6c52c899d15f619b420f852f2d4e14e47fed1230ae1233e76d81d9024a561c09288091c3a083470f81252ba23ff47d9839f1db607643c7949f086a3e3c46781d505b20b6c332800f07ea116438380231bb615c2a4fc56f0ae2423c82280592b7a5a9a7fec20d1db64a5c98d96eb0a5e0764b23464f88d2557c32748cfae8e556c4678ffc9f1f28cc5148ab914613b6e0928edb0e72387c10686311d523ecc01c96112dc2199413381cd158a5a1276dce1f041a3e3c76d8a229f1f3ecc01987fd0dda5b8276dc125041a3b6c7548f8f0f165bc435c865922ee15c4b0d812b293e0c2cb7bd6010f395bc631886af08ba1194b76d77b0ae13e3e092820d0c62076476d8fb310120e7c72b86b91f1e59ee992878f0ae2)))) (q (q (q (ReplayFast.packedGroup 6 0x91c1e9969a848f0154008867b02120774b1f810900aa004433d81dd142628949fd963d2c9613744fd8a0f2036277c1b583e5074a323c6288429137626e45ea86d50da6165c6218d43116223344288517213a18a41a080451061004602a82471876288c50d8b7500aa091c58a81dd0d06042450a8a112dea1b3430f827d235e26b44d78d43116260f427384e91b4626b44a88bc7134e232c3c8870d0e1e200440487b3073e0044ae681b5037a3d4a008c9ad12a22f1c0d689af1302350c47a86cd0c3e280c2648cdf085211041538671002239125bac1dd143d2c5602a824703ba2c545458a7d1526296430f842917fa256c60f8bdd14e6352c1e94b1583ba22566f78a1a84fb0f4cbae919a848f077413e82470f5701543c88b14848f09f402a879103ba153c1238a8b14fa292452c8db70be2204c68b9396848f286c13e80550f2204240ee87ab0d9a22545148a27080e091c5ba940a912b390450947ab8f22295452287ab112a2dd638693e28f57187c5198a552b8a28246d182cb20491d069cf964f2ae62dd4671956a84fb04240ee80550a9e526c13e4285880e436a13ec27d0be22f3caef8741131a290453f8a5109ba0a123a0d5df14aa2a3452295c514f2282430f8407074a0b2c7a190db0f5654fc4dc86d908f2165c8658be284fb1d041cd957304fa55ac5258df114e94feebd28a8ca73b2954522939d14f14e7eaf9964f16ea1f1ca0c89af14f229acaa98a76a2672a2c3898a92a1b329e43898a7ea05b28dc5248a9314e6276c50696db10ad3b5e847957c979f2a2c53e8a491526296438993968f57577cb0e89ad134e25445b187ab059622c4ae28bcf0ec91eae9fd8a048e830bf41cdca7d1b6e292217ec27d151a292c53f939f14b5042602a839b02123ecc17e87018f221c02326c64d14290bf60848fb3073601543d581dd02120e6c7d9963300aa30ec3a083d3143e14942f48cd10a1a15bc222800f0c661e3c17e8665144a5a6450e86b91372259449745e98c6a17a23a0cfb322ee1d043fe410987360154084879107761c0628291c70f622012340c7910d01042602a839b03ba042438080e107a630ec7ac960f2b3a561481696c51dae57d2816ca8d14b6149476b41098776015461d9633021233440078ecb0f571eac28241099276042421a4b8981c21412340d02d1e7d1496b62870f150d0f4e29e85048737288c34080550f220e6c0ee8525171243641e94b8980aa1e44bfc87b12e010f4e02a867b03ba2e243d983d2971301540ee879110025b8c79f495992b2290a292c39b0c621a0402a87912cf50f4e00c852517121af44ac92e907a628b24acca3f12b228ea5c4ca4314a6382c9fe8a6d09ba10a4b288f75135a26c448a8c43128e343428b860100ba024c0b080dd1f9514965198a5515022914ae289f12ae610a4537862704a226b448a8c431a8622c49148c9f168a19c416985248d03288c5c4913300aa0e6c33d81dd144a1e4cb629431164e107c50f8a1d0d7a358c57d8d43137a25fc6d58680a8635b1450f943114264ba450c543194624ff4628516da2da19b25c4ca23226607745128b89142143763d287ab0ade1844252848109ad2e26b628a1f1712285450e86271d6a256c57d8b9f12ca26f473990dd0d2d4e1eace8a530f02584a899c05507364e1c8998a22a70f18c43c9967aa26707741cd8a250e823ecc3fe8a1f0d72412c508474180aa18c433d80191f661e2c3d687ab264a53748998665039e51ac231845d0e8200a4019800f2c6201ec07e92d9014e016a825c713191d1ff631886652096073cb3f47418e821ff21cdca23073650c40ee95df270e29e453f871300aa50c453f98192ad63142a18c0550f26077458ad7f90f623cfcb808da92f364fb458a542b809e262aa0cd64f19c65c8c6488a6ea70f01540ee839b3032287c6719387080e292aa07c26d04de0c2a1cdc39b14454e5e26e84071b46502c4ad86d10d9e5bc286cd1b1102640b640095d127d10e6e1cd8a1a850b10a46cf8d9d0b7e1c4c51796df06d6323c6d58c5117aa1b5436989bb1372165c6a188cd109a19cc142833e87370e6c02a81dd205a1e4440988010e1a287c36690951c82503451450958d9a289cb989694a05b0774aef8a1f131b1b34671898d14953de622e856e9c8f43643e34defae5228926dbca7314b2137430f8a8b080e10a42648fcd1b6e37bc2d485ad11e623c45ee8b331662190c6d1825f21290e6e1cd8a2287a727ac761940e8737077402a839b07a6289c5178407048d0f4e19383d314f22904535956b14a210a426e84c92cee26b44d8891511ea310c4a384fb0882145c300805d0022024c056816101ba274a1e9c3271c4e0f4c44a8e418d9a2632713ca55149e28ec6f8c6cd19212636b058dd6912b55cc2039431124d0f4e51f8a4509921b3421491af135a26bc4a888f51a8626045e3844117f2337c0d680111c8d0e6e5088a1b03ba187c5098a1f0d9a0dac8d78e41135a26c44d98951128e2104bee8a150c3e2544321840109ba22c416982d113c2286492c882d056e3e740b7902d07a509f613e8a79148229acab5956f1236294213ec7dd2bea5c8c67197d52b162b9a0eec05504fa313c5128a2304fa0154627839b03ba30ec33e8677142200645a78895142a27844e38a190b563de244ac085065215044c6439b80aa) (ReplayFast.packedGroup 6 0x1b8432f86612c8a075c0e7946a9be337c4650c6312711015672092bd2b3a233c0088701194201540558a190b1a58744d689af1362245447a8c43128e28543189556a57b3904467801125795676516965d145228e4b0e85ab135a310cc1b52bd94222d3c95e957b8c621b8432f86612c8a074c0e4946a813310a426e88c3188622c4178902f0a2e18a43158065028e0262aabc9810b1a137491483f70cbe1ae4aab957aaaa737a4aa9557b89ba48a42c68a0908520b2c813902f07f2145c78885ad2d4d39067208a10a5d31e446f58811277d390650988cf1c822864aad863125d1556e0088a1509ba163445189ad135e26c448a88f51302251c91483f70cbe1ae450f9557885213249a784411bd21d5c3009553856a40e2974ca1f14324ba450e4ca186d63284a9fd557135d547e45894dd8c4e2872a18c1cf164150be32f941fac8a5066ba79401a4da1ad29eec32b0f7537c62c688a3135a37c448a86e127ba197a9c4c58d114637c64d38b632dba289202ac0552dea4e242c6961d1be226b43c08915194e27e29fdcb631dc94af6b7a92bd209326b44d38b632dba1d948248a868e0328fcbbf8700a7c7219c9c4c36b14064e2453a405593a227344ee858d00a94f761fb9690a19732544fc4f79801e1e3c75ec19d0cc139064088f3f1bdf2c4c39a8d179c3a0ed2593c8111c3a3cfa467ca231a2e39049ee88cf0f262c9c29b852b219637bc53c8a4106d629fc86c96df18a2323c6d585970b2a1ae475e86bd0daa26e499297831ef22154466978b007215c4457827b01d2507a9eec793204b14dc2959025164d432eaef902590264f926f7cd17119e37bc72087931a2e14dc8654e41943640944678d171c825004aef8a290f22204c400870d2819390681288cf1c82287a9cbc36b05964e5a865c0110f7142de3c888130f7137be4098deea12b1b3450f5025919e345c5208a452e46292c3c8881310021c3484a48cf9a2e207400888cf0f2639b629b87b8919f284450d8d17119e409450a861f1426207400884dd216e0ca4b7a8e6ca16f137440e80111bd642da812cd17119e284c0088a15103a150c26e9025216f28945be96f5064e42da812cc4f16261c34b894b7d89ba187c73648cf919e284218bc31716f939b681290ca919f345c0088a13103a1f042a18e6d0f761e2c4674e6d903a1f042a196f51cda27e41b58a2527a3271c9c4c3a5272d39b640e8e6ca1e3420487883409a2f345c5114db78a7636da68bca1b1a2e4e2451f8a2d1c8229ba467c8cf0ae14e2630f8a131a2e4e2450f4ed7ab8e22c268bca231a2e204479f879100221eec187839f189e3b5c1948a192bba26cc4208a1120ea271a76bcd1710223cfc3c88d0116261cd476b870d189e3d649e895dc9daf00e40aa81591dae15da9e8d6f5076a4f440aa84450aed4f464d689af116225a49e884dd14a22c6452953d194822c645214fd99fb226ea9cfca7314d65c8453a5397862601ac714ce29212547762038ce49a2f345c50c50fb89ba436e7718f431371345ea4d8d16919f42bc18383092abe233a68bca232efe345a865c4dd0c3e223457484071b4654fc321870d285d42be028812901152be6164878515f20c1a81bd16b0a25345e68b8a109be337c454989dd141e3d9e16591dc9be33d4c1658df09ea727fc02a8a0c92c755ec4b14e4597fe48da6f8cdf114b2563c48989da9be358744d688b109ba4f7268bca250e02288c4b1942d14291c065248a4b147601562d58f128023015400887011c0e1ec428485710a0a04a40708ab52fb11c0600880550e02307e4058e2c979f28a451d8a4f10ae27325bad5c914891c0602a80110e022dd440c87d70fa6556c5d24b7580220154380867b0f4a1e4cbfc87b1167e5a6a3d2c67b2d3619dc7d98b3f0f4a1ff451296c5270e189c32689bb2e9a3b7a3fec6e90ff92cfe3eb96fb22d11c0602a80110e022cfc40c87d70fa640dc13b8e23072a1c14095812f0ae6185c23184d6967f0154a4d870100aa2cfc33e96f516ea291453c861f179d2ff65178a0514fe290453589d317c70e9442b4b158c3e1c4c5f18c1f162a2ff436886cf080e13249e88a291b5626ec4dc8951215d2c5658a89fe97fb2ff45f14c1fa72e293a5fec61f080e4b8ca058a4e97c728ec51f8c1f2d292f3e52a958b2c312cfe00880550d06205c59f90fb206e1f4a59fc05500221a0c40b87013022187cadd8b4f1452570c516935f085216ac9f98d968e03004402a8be3167e547c1238bcf0e012cfe02a8b3f00212f8e40c87d70fa660cc8b447018e02583a5e7cb3f1ba220645bac70114fe55bc5208f7d14a11c06512871316ea28a43808a2c96eb1c4c6d589bb1a865a5447a840729a92cfe1238a1e962b16ac7e647abafda603a380cc1f1b4509f635d8b3e848f205ca6041098cf643a2008c0550022091c7d9870102110776bf289b28213077402a8011048e042413e88130d0201547d9867b23621e4440988010e6e18c415183b52c22053c332892d0d6a1174a2b43e5862e271a13eca2303ba0154008824702125bd433d8a1f13f228441b887ab00aa2864509858d1afe26b44d889b3122a230c4a38841099218040b089e11ece271c00c827d0f661ec4073805d1a1a285213ecf3f073e5f8a123c24700aa60640848055002219ecb4d424780aa004433d8fb30212)) (q (ReplayFast.packedGroup 6 0x4afa7f3cfe709ba1e44511880b143e10a46cb870d0e1e200c50e86e9076a18c4af550fba05e310c4a1892111ee260421484c91236162c3e984410bfe1ae4aa98cde9ac329e4203902f1ac224727f3ca1f14323dc67e68a1a9e630c4c4e34ed78656390a0fdc1fb142135865ee8f309a8318c4492c6e12bd507eea268a130b3e07ec4924b6f942a2df450d4ac394b243ec5494925859628947728ed7137507ee86381fb2086288a0fdd44d218e1e4450982cb0b3e0b8c5618b6f24ba07ec528820d86ce35020fdc59f218e0b2c5098b6f05960d9c1068a6b307e27b4944891d12422494214831116e6230447b8afb10820bac7c58f710ce23f6c426920f03f651bc42c420d90220b8c3e9935f041a1ae44a6840716bd2dbeb0c8a58958720442ef85dd0f2235843c882cb06ce2b0c5278039139a49441cf8fe695871374561420d85c61f4c9af86b916de08329eec367059632544bb89c295870d9c1658ac3117e32544e34d61859629cc4ed803906ce3f9c39a8d60a4bb205c33e93dca18f28445098a1509ba460450c493d8bfe35948d749378f865dcc7898a5a8ea719f43bb4669874a2a422e1c62b0c52189c30f84dd218e1b5415a90b3135a26bc4d38c431302232c33485170a261d4c82585c28ea7128c24a87528b87051c2e18937127a21fc41b813f074234fa334c6692695431e1b382cb2c961654b48925d218e22fab25c3670596137464b89ad134e245462188cb204e20c444088ab197204fc07a81430a2949761b382cb09ba5a4441a884d117e230c44188a71056232c61f89ad197204fc81e925d2c955a4642688511056224403282ed05e20c440e0567b8dc2205439688070d5e591472b564b86ce1f24451847f0596592c0a19651874634fab25c5c3126e24f45658837074242022c7c06d0b1e13eab24cf29109e2b2c7dd963d80da13ea427c6d1037a2cba392c725109d4abe85992aeabdb1f74af65139903244e2568c2dd15a140c63789030a9a7137ca6945258e8a14929f6c79527d958ee40d94c0aa0b0c4ca825623ae3e1412750cea100513e0e26e8f829fcf0c4c7f352db8b7a4b6a89cc53d227131162168c44ac230b5cb114d8d85ae3632568c24115a14a262c79288a2a30b5c8a841eb8c5607aa6c8c0271b21583e278963aac171e4cb244cd385ba334aa9bc6272a6d34762bc8d1cac1317642b753b385964eca6a2c7391a89577e1659718abbb14c4b9654c385b2530aa6dc79529b512ce3c484b29de718e477955c98b9253ea625c46f1895517601b945ca4e70fac93955c79596213455481eb10554606165858d230235faae2c3a302d2478a7dfc6e91f7d40de0b485f7206d567e2d6959d82d217f20f5c71703d619baabdc717241e19baaadc7151551513602a8a20a3d30e9c8f44c6d8dc231b2a0fc03f19715006b0e89ad27c75bd44584847874a1c4c30f92e30da213243f18847137a26fc4e28981128e05c43aa86010bfe41341578fbb2899211e389861f25c61b3c36887e3137626e44a8884716613df67ec8b15148255bc7be53978c621ba432f941f0cc13d9e31886e90c9619821b6c3a51b560db469f4c1f94b62a1c53a8a8d0e1e189c2148eb5099258e48b68d430b5216b44bf959f056e0abc6074055a936284450a8c1f1ece01549cb88192af22894af689bb1886284c26e8819143216ac64f53d18bfa05c44e34fd9962a29425e7c2cb074a36ac7ec8bce96eb0e945ba470194b627745078a750e022a329cbce2d00a94afe35d92e2a57b205c9af5043902e3e22804c77f1d4e13527b3c055102e38b25e7cbcf13fd307e60f80549c835bd45088a1313f2286480489c69a6f21f407a48e599aa34dc5138a3f1396290c1b583a502e223920eeca1103ba46ba66accd5149534de69b8a2d27c6274269bccd50b1a58744d689a7136624545b1884120861c74b9c8c51246e272266aca0f152628e453a8f6713b90156a4d805495f334dc57c4bd589d23352467c1cf257d015602a8a2290af55ec1ef46818a86328202aca11119e015442b86811c82289450983a5257a0b441698a1f0e26323c6288bd50da61b542cb884d10564e262158a14a57b0e94ba5836b271139063408011103a4af45938a11002e456c5128a1514261374720515b83aa0c9c95f8223043e0afc0fa4e419d7e3904a8f8a1d0f061c743264e41874a0dac47089ad13760f3c8d787e3054e1ae48ad4b278a860ca43e046818f2246c4409880105461a0459383b490af215c7208a1106d65bd451283a5143e1c4c9c4cdab137223347ff4e4180aa233c42b86809233185cbe685728d0300444098791236220041518681076a18c4b08865f0cc25914a00485780aa215c46743df8c621b8432f86612c8a0f7a42bc01110ae2462650c32b0f81246665087890ae2397caa08919103a150c3e0832b0032037c0bc8e258e065d9432f4def874a4e5a650c81d0f72150c48cd6f514220dac5098a2527a227e242bcdef23611c061b382cb09ba05c4035831310ae325448c83a3074222fc46388c1187e251c46f8e2507ae2aa415a8fba80ab288c72080550e02289c516965d145228e451985ab12351c0650c88cf1c8201543808ca12ab5015602a8e41119e004495e9389145a28a451c85ab2dba2d0cc1b53898022233c7209388aaaf3d8c62853898e0237c450c52bd8c62) (ReplayFast.packedGroup 6 0x50241678abf0b2e3432713ce270b1a24544a884dd0b1e409c7b84fd98066177c0828aed0732003c6c2c4652b41351639c823f1a8a18dc23286b69ac32a2c26e861f1526563c9448d9708563582216c61f09ba365c216894312fe26ec93291e924ce35b642c90a31099358630f87e11376254448a912f1162213c79492aa8f9f4e7c3e797510b1a3584ab790d91ada325a6b0cd612be91f3e9cf8a4b0eca29fc546858d06f61b343e789ad12a224546c2943b178d3dde53c8e2114ed3dc6366851a9ea7177cb604d1b8f3207ec68d8f05902e4a8268dc9f9144628545098d1b144a3c14ab7956b192e26b4621983e9e0b358450c4df18fca1f841cf870d1e0d35862d5858d09ba325c4d689a713622454621912f16c6251c81391e90bf640dc2fe4d1b8f3207ec62cc79129462044680948b1022528cafc8f3e988f57d45284b75aea2292a492c92514212cfe40c8b3e926f19ec8a74925942a284c02a85c90b3e55e48148a2490af16345b98b9f265e48a23d2c1d5119e0a4a325c6e90c9655b47b342938446087c14981f48b871aec3878ae912d260f480b85c283f707ec51043398c620ce20fdca1110ae189c30f87830f0201542cf81fb124a311c5ba893714361e947b38a872dd2547c4dd493780aa3b3c2cf8a13126e189c3c1861d2af2324c53a8a6d14e63b8c1ab89b896eb27f462c8e1f16ea281a623c0550b3e17742ef8c471a36202c6e88b3f1eb1346e02a859f142a284c50c8c9394460dac87a4c478f22189c30e89ff13fa280c70f8a07007209ec6238a0d10163f62623c62b0f020dac2c687cb135a26c448a8c43128e34347ef85132b3e00f48b5492580aa167c4928c47048e324c5094937926e2962649c61f1926286433b8df11445324e53e8a7f21fe29aa623c9fd18b2410c70f492580aa17742ef86271586187401c89251439215e5088a15143207ec509885709ba55e46238a249317613c4c5485790ae01542cf8c931016285450c89f9167e3dc46b04c9380aa215c2cf8c9295f32dcc5cf8af911d9324e5118c93149e5dcc52a96d11aca351a649ca19143e5dfc48d485780aa167c42b8c93048e283c4ff8d1b09ba3dda649c59f14462894bbf8f1298b3283c5018a0d0b1a3d4a42bc857048e27e242bc0550bbe177442b8c59168e4ba262cc8110f22288c50c858d18b21cb440183b5052a0a6c83b86b9192131666498a1c90af280c7828a0d0b1a50022e1d2c9198a11320fdca21289a167c0fd85c918b21e0c2e1861f0c4e18a43158a2f1462436c51b8a39144e0b8c42b8a330e261f844dd89b911862e7c65050db90323dca650c37b155a4d4c64b90b108fe5a422e1c5c90b8e167c17185c310321f5c3e9836504ee388c1ca812f21e220643c0861f0c4e258c65084d70c36150c86d91d10dd2367c54051d18c3e1e046cf8a78a1e3410c9af8f58994338f43748a4092c729fc3748a868b87153c2cf85f10b92258c3c0861d0b8e0b8c30f862710ae170c77190e921e226ec33d8c43194240bc52c4ca19dc626e45cf91af0d72197cb22975b1502367c52945c392c6296c5468a93205e170c48e8b9f26a5215e65090f10cee215cb6c902914a543c6b6f8a5120531f945a1902e994329fc543867710ad322633e8ca098b351340fd85c90b8e172c2cf8c891452570c01c8a39144e153c81488190fa640bc4908afb21e2316451950f18d72289c82186e3145e4fcca06502984f628dc214902f23a2311448e8c43059a0b3c5b989bb269e1f9467f83a9106e2aa4482882d08a20fe44304f77a7c626ea644d44d03f617242e3859f191220643e987d704ee0d941718e23072a04bc8148a1309ae186c2a18f7721b70b2c52d8a55139a1c4c64a8b9b0fcd431e9ec87b8a0930cb43e0502990321f4c35c82cb20861b8c509961914b629447b183a5080e1fac7f3c2c713753226a2681fb0b92167c6444f7785965862644c2cb0be2153c4b18c8914b6296478983a506ce16542cb8ee3137626e446188b1173e233427184e109ea420419f82f110a2061c4184c8989ba436c5124753857e1d4a4b1c2cb149629241b38f13074a5044771847f13722e7c46690f083f751344b181fa979f1e047bb8a9292c728446448ecd0c4e187c30e859f05c6258c7678b4f179e24dc5288a5314b219ec7bec6e91f7e49b43584bcf99120b8c4b18b4f0f02189c30f854f179e1f0c7be867b272e584c5434f7d94fe3df453c4bcf8f023f9c2cf9579179e29bc6cf8a74979f1e045e78c471525258e64486270c3e1e0c3c0896320864af47ac496385c63f9c5a7867d12c6215c8248a8523f629b24b1ca7d14fe55ac4b18a6a9fcf289c51d8a3f14960e946234c898bbe1774644880b0f22189c30e8039158628747ecc6e90e7257ac4014c899426167c5088a15144628645e7c78105c61634b0e9029135a24546218cfd0a252c563be8c890eed2b0e30f8a1a924b1e4449283cc8e0332a44ee43cd90221cd440141fb942251340fd8a130596431c2cf82e30a9e3f9c561870114aa296c52784c90e263f6477190db162a0d9c1d287a5137626f44df84e1272e230c6a18981128e4e1cb64866f211a096c7ce85ff079a4844b4847018e0202ac26e90db14ea2a3460f8fcd14fe2dd63d293968e030b8c3808b750e262f3a7f3d44d03f6284c863859f0bbe3f9c50a52bf8e1e))) (q (q (ReplayFast.packedGroup 6 0xc0c74c8ace9dd3041c02d8ee915d9027603b809d00b531563cc81fb00c60bf47498c55001d3a4e398823f2a893156232806305fa1e640fd88ad00720ef46068025300d0bf617e8799205207ea17ec9590f3207ec03182d71d261e2431b863912c64e7c411800f16ea041c17e8c551446151c2c68eeb1fbe37845e58ecd1d320ef27efc10705ae4b04180845d00b63ba42bb4eebaa2e4b0c02e845d1a1a15dc488859f1d9f2d8c6dbc5f31449151e9cc81db04e6488a17ecb75273e0c9c3de85471b6e163417e49638716258cbff800e9d2725643cc81fb00c60b5c74982411dd606ac76781f3053e0a847194ecf8f3207ec16b9595070e0e2456a8ecf159d36de6db8a7c9dd71e640fd806312b23a4c775939f048206b40e381cb2a0e512435c8485163a1c347678573020a47b4728836514461f244d689a712a22d8c6748b2f14fd3bae120800905ae0e2c96594c306c203fc55a97d32d4a541a749c79903f6018c16b8e931fbe3bac182830b065242bc1b08bcb047e512c1de4eeba5820e1c22e8eeb001e041c385857724425d6a7efc79903f60b5c7ef81db273209d413996a506b53f7e3cc81fb05ae0744775800f020e1c2c56792210bda5d6c74c8b0d88ba4b02385cb0d0e153bae2328ea10e16122c99288ad1d873bac2f64ea188ca5e4a749c2d70716374474983050f521e3a749c2d71d42076c13a96a51d253a860e8896391aa1bbc75049598f3207ec4b18c5912b1339e2ef966c92b3258c3cc81fb00c6252c8118ec30c6618d47ef906f0cf6256494b91d305ae545c182805d06ca55646734fdf9fbe284a837c6350c661e640fd80630f224a5c83791d386524a2401392eb15da12bc234506faa2e1efc03b85469fbf3b0c31a879903f6018c4b1902312964a5c0eb879903f60b5c0838aed2c22167c1b2830300b6024c7ef891d12422e7c57d968724361f2a761c79903f6018cafd896299cf339c5378ec314e653ac4f54ce799ce2a2c6b88a8492b329144ac8a48a0471e446e14c258c620b5c0e7963492c71e640fd806305ae258c612867720de474c8118635252e041c94491570dee075c1c3944b294231e2944c2d715da041c77496110602016a811d281204600340e78b23004a0e2407f9449179608ec1de803508d2578a811d28120464992940c02303ae2c8a932d2c1005203fcb0851d3a0de018c4b18c250cee1e640fd88cf23a6408c3c485470f7d474e16b92c125860c1c0eb90af2c21408e37a9022a0df284c5128c250f3207ec03191c50dea19dc19488cf12c6408c30e8a190b5641ba57ccaf9137141be9f88a1ca047197c24191d2984b258c3cc81fb00c6252c16b8823184a408c512906f147e291452189e5149216ac35e8bb3856e2eca837d06f1431408e1938de70f12408a837c5ab1dbe26e45cf8a232d3e333a612c3292b0a593c61289591489309650c84dd2d8a33a4612858d13722a043138af8984b33a42d5858d13724b9461249638f3207ec03182d70c62258c33b90f10dc2469433081cf24ca601c960906f077a3a64b36526588ba474e20796a2a38b0ca457750d98c621bac22e97929bcf19ec193948495df0b5c96092c3060e075c040802892c7284c50c8a25143e1374a30494b9bce252c1c588d5174a1bf437f80ff28922ed48a8823b15de0ef24a5c6e911a9244e33280e10cc1018e50a8a190f3207ec03190d912c61c3450989131446252c8e285dd0bbe00e4a518a1ea38b2c4c50f494b93f2163426e91d3122a48dc81391d318861c5438b8cc306f621c40b4959f028a25044a58b9f10824c649304913942643648e28a250e4e1ca44fc85ab0b1a325c48989ad136224546218947204e404cacf8870a38b1e640fd806321b2288c4b1c70d2086379c4b18a8d2d8a18c437491c492c7379c386863d0e1e1c4c29289630c62471635786b12c8a08e41208ad8a1b3436450c50ffa2ae091286cc9f900c6284c87f89bb135a1e640fd91c521b147462648da50ea947166f391f5144543fe87f8a18932710ac4c950ff942643fc621902f0b56289287fd0ff13f13b462148ed0a1ff1e640fd80631bce288c5098a19122a16348139229246e13746218d43193e16b46198e3907f25a9a87dc915286d43c633b8338a1b333a451250a39ea600e282ac039206f177c7bbc3b3100938d62c985911b49379e40594a89ac31b4c26385910e9e38d4930406393f2018c50d416d82da17f266ec94312fe1d5415783c70b6216bc55497db1b490f1e4dd897f12860f1c2ff406380c628521e3c7e9078e1d52031c06314311f3e8e28aca885b0d943ec406394261f3c0318d61085a187c26e8fcd1a3616a42d688f311e22f745b98b332c9233749ac8da29ac323d468dc4291b6910b62d58713251210b23e7cd1b143d018e50d806310161f4c35c8d1b1432285450987cf143d2afe15787508f9f202c87d859f281a1c346f3439ba8060bb2031cd1b0f3207ec1cd89ff13fa280c5028a0d1412338c507902914121634503968925024154031439b9a360e6c9cf87cf14b229248998d6114f90e6e68d839b1a361e640fd8abf14d63ddc814cab31fb13dde53c8a77229626bc4c08f769fb32c1c7ec8f71807235166a282df020e47aa55fcd1b1426287c3668abf26c1389e01985df1b0a59b255fc6cd12a2187c3218bc7122a389c52784dd1162) (ReplayFast.packedGroup 6 0x132459895990bfd1eae50d87ab27f625323d5c61f165e191c35c83f70f5521de60f88769b0719ec19387a48d4720ec04680550b3e1a8c43bca19143e289476f89bf128e271c43b8bee8d4728640468c1f1076015477380630bb6167c3c98db516e2289450f8a1b14220e946e4841f0a5a448c64085750f1e1a8c6c14db5944a284c423cbfd143e211c5084c1f8cf64e5a41dc08d00aa3b9c2cf80630f2614ec1958fc5232e3acc5d680ab0f8607dc60f8ecb1076292c53a8a8d14fe187c750894312a223d46a58db5083e14b449d98549d4313242ff81611b062ad43e8808130bd360e07087aa9077286450986891b0628cc53c8ee30c3e101c4dd89bf12a2251c59886431f2a3e7441d4d8394223b8c1d289bb12a2286c30f8dc9083e14b404f800f1a9624ea60fca2514321c2e5098a1f0e26307c77189bb137a26fc47a8981128e1c2c502840709923e54221825b207217fa385c7130e16286a60fc71313f628bc385c61f183d0236385808d2c9e360c6f1d49b00c5360e2cf8edf2f5626f2046c70b011a2eb26a4d7bb0a5d2fbe5368fcb1eea17fa5d9ca6b14f229dc4e9887782e2132443b4bad82a2284a5cdcffd0a552d068928cea929727e450e8a1f1b4227820a8cf5902a22872290c7d9091a52b20a8ca1b14324afc50f40919436287435d8a1e811b02340a88a12811b023431a86330f1a252c38580630a76003c0838aed25d6175c290846900b6009404848778bfe2fbc67f4151811a18d4319894b0e16018c3c9800f02a2167c5a0887709652d063198635001e027c25948778126289476f89bb10ee02ee4fc8a190176271a57cc9f9143a271c67f8b9b1a910546b75852a811b018c3c9878f05be252c57c853b011a526c2ed817f25762eb40a84af995f2018c3c9878f05be0b743858d830b3e1e4c3c782df05ba003c0a886b9144a287450f8bb313c105465a081510fb2378622c94ac9b071e4c007852707de15ba57cc0630f261e3c16f894b0cf62be429d808d2576526c2ed817f16822eb65d2838f25592d0632f87d9081e52b257cc67b0f261e3c16f82dd1d661ee4007832b011a2be42ed817f014a14b41f4865f174a1f449564af98a4e14ac1f791230aed1c2e5098af900c62d043e1939f0b1a1c2c31b8639001e289457681071756167c2ed8d8300720d94917470b95f22d043e180630f261c2c5d68ddda79e003a5d6caf916821f0c9cf8ea10d724c94512859f17591c2ec16810717561c2c5764d839ade17ca66ec297044131e613b839c8e17176c01c823f2bd6488c13b870a975b333cbe489a69683018c5118b410f1a2eb40838c7917560d84c158de095af2b5c3e94c799dd652b25a0c79316821e3a60fc40709924b8c36786d119ba254448a88f51662110c0da801526ba331a5a0c2dd05be003c23281a922c22ad257cc0630f262b6e61782df05ba003c23282d58c625e4c16a857492b3103c32f42fd95b6343216ac0ff22ed064e0ea9594813b0e7c11292ca80c7285450982fd0f3207ec62c82d512b2018c17e8247013a1e640fd82d7066a153c51184dd1eb228640c983291436163457c8f110f8e26b44d38951122a2d8c9148f291a1a10040208b4113ee277403492589683344450e4af98d86287216ac95900c60bf404e85c305aa28fc5208a4b2e8e1b1e67486c59376350c6d145c38f2220445c542d580c60bf4123809d064e25643cc81fb05ae0cd42a78a1903273d642e18193144616343e389ad12a22454686805d1b060c220c9c5c3032629b43618a728327170c7ac82e3032650b4770419389ba2a4cac78a851fee31143f08b410d8e1b144dd89b9137e310c4b289472026144c7ce80470856214442682d50836064c65b45c389ba3d645358a7f14fa5d4c2c68af919d10bf6509809d12b21e640fd806305fa31e42a78a19143e286caf98a2309ba307c50e870f1b12378c72389af1362100426085c3128e567a676c70f143931e61c5880b0fad0bf604e895918f228944ac82fd00c61e640fd838b1432027450d80091eb20b5c46a86b91c625f4c0d6819b25960e7c6768ddc85fb02744ac82fd18f357cc9cf8b75144616343e389a716c628942d585f2983f163451142fd813a25643cc81fb00c60b5c1c582fd1a76307c63c4ddd8b563772761cb632ae13ac65358a6f14da09f44f54c1f813a256417e863b0f3207ec031838b1eb20b5c1939595060e06b40e8961111aa5e0485786b90b3e3b340558eb1183e4b2cb62839f0fd24adc4dd894d18861914c1f42fd8f3207ec031838b013a0b5c17e810724461e3cb08915104ce1f543d4830485fb1e640fd8063071602744ac82d705fa31e663c80ff2fa6076c13a88d49bbb5b143f44c7985ae58441b0802700464e64aa442fd8f3207ec1c582d72b2a0744932961111aa122c24281050ade3b0c007409d8f3207ec03182fd18aa316404e4c5585ae18e41208e932a8a1cbc01c810506c254ac960409d80c61e640fd82d7013a1e2479a85471d9a1e640fd806305ae02743c48f3518f2151c0ae8ddd25d531062148c408a8f041c6f08b0d0aed027603182fd12b21e640fd82d71d263ba462a810718f2151c04e90231fbe512c5e55023a5863bae22e92ea988313746204ee98f3207ec03182fd1d260b5c193956918aa31e4774959525861b9422e95a29dd3041c16b809d1dd2)) (q (ReplayFast.packedGroup 6 0xe44fa89db09ba10a4313827b002633ac8b68d9712c212542df88f92b7d02a603180a912492b6e5178a391466338c51b40e398862d9a054c0a90b3e2b6cb1c80e3143655445098951143a434c50f4c918a86465c34187b895b7038c0318e9f05ab206456b40e38152167c0318ad315b61e243c582d5144658e4b6285f301c626ec4de8de71886260450f8a1516ce1af4692902f13c92d9e8178a4285ab2b6c3c5878900c62b4c05485cb0b3e436416a96450ada32441de95eb07e21ae41b28a250be626ec4dc8c43173e1f24bb74adb8152167c56d8a132c723b7c4dd8c43205e2852071cedf13722e7c51180e3199e1f145b34ccf9dbe26ec4dc8d43173e4e8a590d69f15592b4e40c94a893173214569865e8733275c67189d28153018c4c58e9f15da018c4c596c101521e243c583990ade333c5908cd514492c860068789039e43745904cd5888a288cb628a1f143a189c35e869512ce25a46a189af2745333e03180a9199e003a071ca23143e28740718d88999f1e24b2c978121ba32121ccc399077a57ac3d9c6ed159d0e6686c8aed300a601c992800f073203fc8bb95b91fa502a6031898b01523a7a071c9ad1a863ad450a40a98ece59642b880ff0ade2bb4b6080630152003c319845f08b25e043c784d7190a0b5c33d918f1cbe00640bd854301c61ecc3084cc9a43a0f42648c6310732601c8ab83630d4e2b62642c66304ea197a60fc1051ed52eae5d5810515da0e640074bab806600d46c24b0d86563aca4c5c8190fae1f4c1c794ad09122c2c30b86112d06150c0bd406380c602342ec949a90972a343668a7e8ffb511c507431792b633aa046c31700aa167c04680631096091c4c58b0d0cee1ff2586c019144a2c3429d83291dca26fc4a389b9173e26ec48a8a231432284c2c6967730ba101c0b095190a011ff63fe8a25161b284c77289bf128e26e45cf8a2314321634b17817130b9262e046884b048e018c18b80550bb6175c2cf87930cfa263419380170f4a2894772898b2cca26e24c5ca13002e1e9477289bb12a23b2c14981ad1316286477289bf128e26e45cf8c849317400453e484b80c60c5c02a85d70b3e02343c9898b102e212c3eb87d31c462f6c09585751b9e11a24c5c98b2d36263633e86a2931733548168a191dca26e45cf937b2c39212e95e808c8a8f0b5cbe980ff07e1148e16b878f11ca003c08385470bb6148c01c805b108f0c041f847678c6a4f3a1f8ccc906c10d6694b8ddc862f28940468f05062e0fc41ac42978efe1dd414b82c286b3288c6f1859f2e1e26fc4a38a19142616349e8431780c60c5c3c982d7011a3c141ac88e51d8e307c2eb85db1446284c50c8a1b001e00e4648949d047e1ae49118b0d0d650fc603183f1062e1e4c0468f050a760ca43df86770ece288c4c68a128ecf0b5c4728ec713150c5e5128a13143202347828317144616346f1859f2e1e26e45cf88468cb74a5c32f431787e202343b38a1300c60d644258a19062e3afc5d543179492276c32d8a0d14fa27d43c283168ecf0234425806306b20fc45118de30bae176c50c8767061e2eac50947678a761e4c47287bf0f7a00e43b3823f234a2b1498d800f013e14b25d5c58d143627844fc8847080e06ec1bd929b1359212e40b8ad68e771b0c50343f1944a023433e8f050e76018c3c9884b05ae0c9c351878f17560e3470981d1038e499431d802507e60fc4045830706ca288c667859f1a965d044d34d4b8f961f249fe86c32ad5333eb0585769757005c16b878f1d963b1c5d54c858b1a333c2fd86b90976536401c4c1f85ae3b1c765878f0a8e003a5d5c00f305a041c2a38bab0bb62fb401c82bf0441212e425808c931b286c50c8eff1921212e50980630cfa1a8c7828a191446163442548e585ba420a43bc1df0525212e4e389f91c8a325a39dca2500c6023433e86a32086005c8ad873b137621dc50c473b811a018c1ac873b14310d663c9863121e21b84b2291a510960d642bb473b811a410c39d8877922a288c50989c7246e27e239dc08d20861cec2cf8de2908f288c3d5cc9713f11cee4d6894327950236512808d143d14763a784c91431023639d808d0a3a01542cf85f3137a26044df89470e26286426485ff1f7205c44e1473b944a147404680550b3e018c39d86830f561ff61948fc48f5717cc4dd8951142660442038b4f2e111cee046851d00aa167c2f989bd1302006477380630a760edc2ed87930f56315c19488231c963ecc2f487fd143e1cecb628a1909921d3c3aa86b9054e1f64c078393072212340be961b01ce013c07247ab811a1474b4d4741945a28fc4e88a0306ce3252385c9fb20ba2712351c32b1f89147604680550b3e018c3c986a30e16005c43b87ab0d46018c3c9808d00aa167c385801710ee1d045ba939f104617cc4dd8951122a350c50d88471d960c9c3de87bb0a3a101c30f8b311a9606b449d800f05b60c14184955f0262017401485012fce3214bea4877904619ec6c18e4319aa0c3c51185f311ca26ec4dc863111862e7cb0e89f92cba20ee59a8d8115591c2e41181f70f2602ac29d8ed718ae4e7c38587ab94722a34549898d14fd1a8e04680550b3e20ec43b8a19175a023402a859f10761a8c43b80171dce018c3c98db51d96374419387b1052606b43d58a4b151a277453f861f02e2) (ReplayFast.packedGroup 6 0x12ac48c454786522cb224ac06307be172402a91b10f22204c4008b0709620d562bb810706aa581a20ec81d0cfa1a02137c2dd25660d6c1b1826f2da90f7e031808f0f261714c0543998732276a1a5c14f0c310b1e1c587d685774c74540423b88b212320f0caad13f1038e16f8c10811f018c04789248153268c53b408f8152018ca52881d04760aec04782d703c21cc414e82a31eb20d6c1b292c109a61dfc2cf80e283c3018c054881d04761bdc04782bb04f652940f0839f052a0a6c1ef841d058e134c3b492c128920934a5081ad144628947ac8a1b14262cc44a6895515d22d8c5bf89af0fca28545b684dd0b7e4d4c9a78abc858f02a403194a50576023c11d86f7103a078414d829507be1074a7a86b90696167c5128a1b1426101c163965686970b5c1a583f10c22185c2a197d086974b041a584850ae510767498c552fe618dc960982087bf39bc3bb92c12892488c01183de83c300dc21a8063083a0d9496084d315f2167c0f08b671eb2038e24a80e3149629fc8ee8a8681c7286c5098407142a5c3c67280e31375125652c8a4915263fdc97c41e180c6107496084d305ae207459381e0883b0b5c5e5835b01fe041c9cc97d283c3289401b84350066018c40e87450be22be43be87750b3e0a445b7835b06ca12545098a1b080e28546729340811f0aec0548063294a08ec047870d0e625c92047c2bb0dee02a403194a5047620743b9859f0e120e7c14a829f0536288c512808f0fca26ec4dc8951173e07842a394f483c300dc21a86b90f920d94b02922303c256dc50941e1afe610740f0408f80c65294511859f003220743be87770c16180c35c90490f721e2c0479223199f0d94601ce590fc91c263b9859f057600dc21a86f7003202a403194a504762074384860b09a6180c601803720921ee43c58c6b011e002c5de408f9d8a037c72f808f02620fc2635c78b0f1208fc71947098ee6167c15d8037086a1bdc0548063294a08ec40e870918072d9c5118a2514265c3c63589ba96cf08fcbf98b6f1c5e3a8c0838b668e131df43ba8291057a2dbc8b9870918f21214245835b24461e3416e961e96df1b9474a841d01fe54ec5b3477385761bdc0548063294a08ec40e8773073e288c5128b6f0a8f12ec2a34b6f944a0e7ca7a86b9308a284c6358c028ee72dbc15d8037086a1bdc0548063294a08ec5768af90ee657dc5b38a23144a284c63589ad1b0e0a940f88e5d06ca3bfc3e44c6b92a2350cadb95b496df0aec37b80a900c6529411d8a2515f212ec5b7839f0a8f27e4a018546980726ec4d68aad28361f8a0f0c033006e24ec373800f03c218e46694b6f80c62be426994a5103a361c2b880ff00520af43bb82a518f239740f84b679e0e24ec00743df84ea552215dc0a907be018c15d84d100710aee03182bb15f320743bfcccf0a8618423a9c2c304ca09bc1ad46f78152018c40e867d0d02005c57c85c70b9600e415f86f7064e1f04110860305421df237bc0a900c6529440e867d0d022be42e385cb00720afc00b823b0dee0afc2e585c70cfa529440e87530f72180c3be877f27c22d9c10e82dd162f09d40ef4753857e19f43c58b670ea639bc601878b22b20d8c11f917295f3018c054881d0cfa1a0400b8af9057e2c5c1938221044607bc0e89788962f02a457c82bf0066018c40e867d0d02005c11d94a5162e1bde1cf91ed2a861df411084bb0ded2c5e0548af900c6207433e823b294a15c407f8c6b1d2a31e46c3835b059215bc2228b6f14865d1c58b4c6b857e018c40e867d0d02005c3a9870d0e622d9c164856f088a31ac5218b179492290458b89fc98d720745b74c0381fe00a463c896e96cf00cc01b829d27c20d8c1ad96cf04392be603180a9103a19f434083df0072134466746f7861e28942a3ca151446284c50d89f9212610a420393f687bf307c031423b80c602a440e86770a8e171c2e58af907be00e411d8b6723da0a5414d8c030eee1bdca244b6796ce03fc85787031b2200a42698c6b18052d9e16b8bcb06c64b041488c028477172c33b881d065a41243dd8603047647b414a877c87bf2be403185470b96171c0548677103a150c59387b907be1e2401c823b23da0a5460187770e0603fc2ba964508d200347c8423b8f161e24a52823b01fe2c8cadc93bc84771e2c3c48363047615d4b228f9095f302a403185470b96171c40e86770d02005c6c1803919aa0afc6018b6701fe167c5128d8123da550c3a98221043a1ae418781ad15f215d42228db49b0302a403185470b3e207433b8681002e360c2e585c70072335451282bf18062d9c07f8d810d7236143c4878b0aea0d8c22296450532198c11081ad061e2be46daca130f06285450e902f0e3a1a544b2891c9b0b167c40e8681144a00e415f87b90f76180c187877d053a4f841b1821d059206b457ccaf91425360615f881d0cee1a043bf87530c060a748eb878b06c5335637086312349151e0548063103a151c2688d81199f185cbe885708a8f018c05496c1199e360466a8039103a2bb46c28547039e5e726c3caed047608c4a3d4d85a5820e24269925e99ab360433b881d065a33543dd4d818cee20742a187b919ab1e242b880ff1c49333e0318677103a1a0400b8039057e300c6c38b67857e19dc38180290ea6074c9f0821c892b29645248a851fee)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x27d25d4d72714592dbe69f8a36956f45c43cd49c59b765812290cba50fb2378429049a5a60a141249ec4d50ef123f65418a7b0d862a3a326c16f07a1016631088fc80a701644058a2300a6176429987912ff10f362a08b0c85c3177439b8463185615dc31b962080a7016402987911026204432688e5079a351417080390c6e177439b8c2a879b00d471342e19a8a339c0078039020e2dba131c4c9128225f48ed85ff0c02337c2d68e3483bf21340da8bd483bb0e7c72a405380a630ec0ee805300221e442a087bf00b2204c408880b049227e4511830f143e14141fb837b2dea535481a88f283bb014c3c881dd0a662e6a0eec0591016288c02c88131432005c029801100b220443c883cd134a07740ef880905c2548c31882630f1d0b86029879100b2004400b83cd03ba077c404801728f20044170893c83bf38740ef82e18f6a58942b841dd934a0164409881100a600443c889f90c9a18c43c781dd0e721cdc01c82638ae218c407c810322ee3af417041dd8c6220443c88809073e098c35c81dc934b016440988110f2217a43268631134a487c21a8d00934b18c46d685e92ba210d44a4800e8c9b287c50e86270e1e19321e6c0591026204450f801700a600443c88219138a0f34404870d1752335401983bb134a28a455b8a2e934b5bd41b591af135a230c4fc8f31134a2cd402e81ad0a161ed4a738293034a574a66ec00b001a0b847634cd580a61e4440494790f22202401c87392e5e217a5d4c791101200441938ba90066548ca738ecb03e92ea6404801128f224f601c93e119b90f3610c8011127a3874ae883b517da077c14a830f043a06b41e69440927b00441938e1d03bf57441da8bed27cd014e02c88111016204c3c885d900a6288c50c8a1106d6150450f8a15099210a40ef893d0c622c343c782c925ae141428489f907ee0174831493d93065faa0efca1f2d3e35c450e405380b2202c51180591026286450880591026204450f87911016167c2ee85df0fe6077c5d486310f1e3aec0bf893d0d725c5c357845d0ada177c2ee80392cfe003cb9a839700a659025d4ca23143e08645d44c178d9a286a5d4ca19142224f649e89c695bf41cc2ba493d82e2132449e49c5943e286c3668a11235e28643ffc9af130213246f489e083bf176402c88111016204c5d4405983be1e4456f80588ed735e42ff41df8f2201640ef8f3f10021ce468b43cdadea26b44618cd513f1077e3c880590bba177c6ed85c90f22271469d85df02fe381c3b58397002e01643ff83b503be0a6c14a86310f1e1ac435b8c1722ee15b4029813283bf381c51180590ffe177c1da8791138a57445f6829b052a005c6ee83cd1b92077c10cd0951435077e00b876b2dea271402c87911bc61eec10c81ad03be09d4b9a80e10c3a143402e8a1b0c8a255c46489f91e620bba6f1c0170ed6271402c830f0f6e08740ef8275004e2b1420b850d00ba378ca204dc993061acc6e485049bc75bd44d688c31bb337644fc4ddd8c725c5c3c78dc929ae067493f85049bb75dc44014ab78c3e2ada4e2c79100b2271456fcd45206e2b7c90f803895bf351481b8ddb15be20026edc737160d271602c879127561e443b58d8100220f3402c87ff138936063dc87bb0a820cb24e2c9c50a8236043dc49c59c0e27e451196f5065a1eec3418fb30a1a395c02e86b91d7e4e823b5c76b00b21e444e293aa8ed717643b58da8938b574402c87911d9610d44e286311a032524b3f49c580b254cc3c88ecb0bbe1ffc1da829b138a31668398dc90d65271649d8cd1001d0f3602c87911a021cb462785df0b920f3433e94ab16290f3662c8059189e17243fd87910e5a200c1cf8d0112d60f3414d829520ee1ae474a8dc92c6614142a08a23143651044d68de312a2270c6aa89c49b9341cc96e86b680b31e4402c85dd28f2200269dc541232d016602c879120aa016401c85df1e7e58b48e343cd8f222c4c40185df076901666e4879100b2386439a83cd052a2c5433b8d3b0a82588a69dcdc900b225ac3c88e190e6a0f3414a8b150cfa19dc511839f006634ec3c78ddd0d7245cc6ed8c1100a602244e38de3259e1f226f1cebf1366210450890751431377658a877b01c2135428684812e1534ee4b586771a7637746f185050a1a5c2c3db83f3001e11a4aaf8ec09bc734ec286970b01120fccaf44ddda5ba03826e4c3d30b92579a02cc79100b2200cc298dc89b9f1424bec85049b930ec47038ba9975236166768a1e80b31e446c280589b6b459c2824d858a821ee48cb8d818d0635be7d9850480b31c34151829d00b21e445de88050bb22ea266ac37b05d5305e33d8d8329ae0b825ded8350fae459c942850c80b31e440718bbd0f1e014c02c8c11982e14325d4d4dd17512ef63c8861d1c0e20142ec8ba99446287c326ca1d143219344bf8e2096df17745d44b67a28a1d3a596c8190f712be63848bbc93470ef448c494b96164baa492cd6f0fc1246687f83628c13180c30487b88e03292c3808a5a8eff08e437386b08ee71f7c76f47699fda29fa384c0251d550f7e310871107bd182e11a8360892b4d8c4a543df8d2a59843f140a9a01629d2031cebf0151015603183df0b92015462c806307be172402a84950f22204c8d88c910c151bde4bf89ad1a4a36244f7460b8b9220041d98b070962) (ReplayFast.packedGroup 6 0x282c165836b03b20af40d483f3118a238c4a289af2d2e0a9c21e85ff11e62f742fc863110760f141ab45f987ee105c699848729b10fce57488f7087a12ec3bc94d9052230c469942bd8d721b84b0b939b14f5077e1658a57085224ec32d8a7b0c3e34e41f986b903be585c5748cd883bf1ae474a9617021e2ba432281bd03bd0a9e25d85f90ef2536415389f306220f5a02dc5dd0bbe1e6c01c80530bb2267447b8997173e07bc2ef839d041626441fb87c51446252439681d9057a510435c8dc5001e0b6c03f8a150b3e10a4694843d012612ec02d87790ada60224a4c1ef0bb217744c883f7086a06a44a486b90f36265c5ee920d14351f164c883f703de17742e4839d00a6076410585d90bbe167c27882bd134a00e4396854f0f36267447b89a11082267c4a3899711822e7cb00827b156e3e4c3e28a2913fe42e4658831504be3f6c5658aa9097a109c21e47c58d721e6c4d08841133a23dc4cb8b9f085210f425d961d0ef253643e285f9054e3c3c1eb4ab78f36267447b899711822e7c5278a2d14065cec8238cb1062a11dc73f825f20bd26965398a59007228dc50684291a5209ec637831506ce0b2c59d899d2b8a00f447b843d087e12f40568870932307bc2ee85c9073a014c10585d90bbe5afc7b8879b086a24ecae796010d720fce6e283f3001d24f6148877887e72694286439d80a628842e485d900a614841f985d90b920e721f9c0530bb217241f9854b0a090fce0f785d90bba10d449d85df07e60af43cd982f08ba5dc428695cf00f2020cb0080290d725c1a1f9c1ef07e61706a9687d30fae2ad409581311cf215d2290c39d2d7d0fce0f782bd0b92176402983f308ba14842a585050a12260c31890971f6604c426c452183de17642e487f3057a0fcc22e8465073a143403c8083156a5c321f9d70b0a1a0e761fb91c2857b351457041ef83de0af42b7908f073a1e54aee439d80a628840f782bd0ade1114a7d80530a4200442e097c12c8e205449e84d309a237fc234963313220fcc014870d25023d64af78997133a259457d971b2fc22c641ce45c18a4207bc15e856f0ae2170440a893d09a237fc4c8873529fa185429f90648b8307bc15e94fb0a4215bc22285f109e2153c6e7853f156e3e3c7f98a81140e5324637933d235a265c2e086d311825cf255bcf8f1fe6189c3cd89970b822304267944f0d921b2c18a973c8a4307bc15e85210ae204142b78815127a134c26884692c560ec4ac4493d902a15c4ad386170a7e5f4215ec2bd00a6288244bc41f08723522107c20f14e629645428a0d146e189c6378429132e26744d08afb108230d43388721112d1cee655800e873b294c6d18a76857b07bc2b78571211e0e7455b8053127a076415e81ef0ae215bc39d97d920e65c746ff8483006a1294284854b19aa34043c4878b2502372401482c301fa1de432e8d8a99ab014c55b873b03de15bc8398dff127a082c0ec857101d23354680d5d12e5d2dbe5b78a0c99ab1e2454b96f50f3e265c4ce8b9f119a2bec5118cd513f627fc50396f928d246ba66aca9711822e7c41d8a108e77014c49e820b2d7e076455b8ddd0a1a0174ae78a972dea1e7c4cb8b9f11825b34a2c87c50e752ade029893d03b207bc2b8856f01fe2adc83996592dae1c0c655c635039a198255bc1ef0ade0af42b881052c5603fc5768053127a076455b8cab13152ade029893d04165afc0f7856f057a15c408280ff15da0cd4222803908aa2ac40148183049a2a5c3cf899712ca2e7c5ee8f591436288c55b8edb143a33043618b190d36048caa3493d83de15bc8478571073a148226ccba500521f641398660857b07bc2b7908f0ae20af41cec7952ff214bc29a9122857b136402981d9041607bc2b780371bfe00cc2b896bf10be1cd401b83b101fe361c404878b06b631e41ce8709057a24f226cc03703de014c26c88270a421e54ade8da88a43014cb2344d9806e13640f7856f1bfe00cc2b880530a1a141442f812900a20ec46c392cb011214d466a8521174a4a5c00786650cbe0724343435982d236920f7c0531442340402981d906b2082c2ec85c91bb63774bec95310822104c2ef85dd007217242ee84d50bb2167c70986b90e06197407e800f03de04ac16c830a83df09ec6f196010f3e0c3c78781ef057e086a709c7350eea1de43f782bd005203f494b8f789bc729cc52c8a85146e283421486271bc331bc4cb899d132a268457d90bf1082225c3384ddd8a1a1414b85854b010601e494b898a98230c549d748fdac021e6a39dca9714360bb439d48978e3e44421acc05306b2288232dc50d0a0a152c04180790e06196a3fcca7b11fa10a45418627151e282cac18aad2aba26b41fd89511886350c8a6930b193e19c40c284e9112d0d66680805303b20d646ed87f90fde1e2c3c48d010b92177463f87750e0603fc6ee8c109bb734041058ddb07ee47821accde11e4e4bac6f1841106b1378e1fb8d01041647826f0cd0100a607642e485d91bb61d9c28685050a96020c03c870328fe197a6eec0ff02620fc45704ddb8b92176402996bf1a02082c5118a970f3e265c5cf8a1d143632d44fc4dc9864a52126ddce3121cd355e6ab92712b0e3b626bcd7b7132d34060298ce78bb2591a66ad50915062a2453d86bb14ae2a0c5388d71151130ee53e8a0d2342)) (q (ReplayFast.packedGroup 6 0x18c2ec80110d1a20e43fc8a1e907300cc01b87390c621ba474e973529da5bb23fcc0530a2217640fd877195722872346ca1f00a614444a485d903f628643cd899d11ee177e68d8a1a8bbb42348e845d98a223514b2342a7901a38b2148d78d28f9018e0318ae08477288cbbf88a280c7252402985d900c635140fd879b132a30fc50a859f205d083e5cf89911431018e029805500c505f65cf8b73210a29acab5935324521f2cacf81e301c70df455e406380a617644db8063228e038c0fd817d041b3194b68417d8a9e014c2cf85d9136e018c8a380e303f605f426e8f650f3505f651f8a3b1486289c524836b1a5210a43cd8997132a2f4c5cf88cd187e42fc6ef87c92efa1a343658785068a43bc85a40e3936e018c8a385d904f6167c4a480e314e2295c547858d205e24746218b9f12861f2cacf837d2531038e02989b700c6451c2ec827b0b3e038c527977314b21e6c4cb899f173e251c3e585fd06fa42a2071c94900c60b5c1d88053136e451c2ec81d90bbe17742cf84dd02fa08343cf830f119e083c071835b252e003c9608c7f0dea103c11d420f87620a6414895ef16d625ba106c4dd132e26544cf8b73187e251c4718b372dfa16345cb922882fb1e6c4cb8995173e30fcb6188e32dfa5204c1f40638bb2014c13d859f02fa07ec15380631bc6083c10693fd0b1a1374214862710ce34e2031c17d136e076439a85dd101a2c5415f8f8900c50a9e51f8a3b148638f451389fd085237820bec9b70bb2167c0298a13294e05f45388a57151e560c87a417d80a626dca5385d902fa08364ff87f918e105f615385dd136e08340be8053294e167c2ec8a1303b2265c4ca8c3f0ee2238a0bec78902fa4a5a3fcc9ff2ee620e452c47718bb2167c26e88572df908364db94a70bb209ec2cf820d0ff2295a106c053136e529c2cf85d90ee105f600583b1020e0b7c9288af907e1018e0298acf15c61764b7a832f02fa018c1068a7b140a422c4e9420d9d7e18841068d051441083610689fe82fb00642ec80530a8a177c2ee92d902fa049c096802529be15d4a388ec495c728d45188a2f280a18846894acf948e289c52089fd1e6e27924b7c0190a8a4b640be8127025a04bca6f896f06b92ade5238a43148227f452483150d8657924dbc05300aa339a4d2d7731b1229624c8d2ed14451096264842519be0d642ff496f80ae3b124a4c053142524f66528a7888331f5c6dd87d287db0fb420c493b94763ad452248e3947e40bc527485f85221ac2421c0fd20f520ee02e85088ff75bcc50d47ef8d9a187c42147c597f629f239dc1ad2cdd17e63cd899d15f62b8a290ca1b143e4a3450e4475aa4605544044435839e4aa21ddc3b112dd0af66c39200854f2a5c3ce41efb01e45a4a4641e388f611d42fd41df9436024490641cb9c461f620dfc70f14f1040e50d90851439016e50c8d15138d014e0298a2100b607bc0ef857115664c942b7845d02061cb440a843510021e240a5919b0dc25dea0a5c77f159d040e0a581ef00b6077c9928571054e00440df96e102061bb439d41bf83de2accbb881df00b615bc1538571029653ec0f78ab308ba4c94511879b132e2e7c318977b0d7251020a5c1ef03be2acc02d856f08ba135c9928571057a00cc09a96e10206540c126800f030608dc31c879b133a2bec0a582e31d960b640e587ed035655fc35881e303ee1ae450d861f1a1248c45fc81bf0942223c42c8717143d052e02d81df03de2acc2b7845d09ae15c415e814b0c2614fc1dd9066857b016c153919a83bf016c0f7805303be1cb40ec8435057a18c43708c6d06723a7489a96ec886b4c942b7857108ba03e474a9714857b077c15e805b23350b866148a22857b07bc02d872d159e0b843bf8789160e2022153d02903dd077e15e81df0bf214840f7805b054e00d421a42a783de016c00887951d960a9c0298039104e4fb2153d685054d14860ef80530a41196e08185768bf3077c15e81ef00b62b3c1c3802705ae60141d9803905c31cdc2318b1d05c110d699285710862054c5ad43f3a636304c32f439d949e368c535435797aa23b20efc357073a016c0f78053104e0fcc39b843503be1e54402932502b210c45c841df80b60d5c0f783f30f36267457d8997173e10d409a870d002217e40ef91af0d724c942b7857108ba03e40818029001e32ac50d8da327b5077e3cd899d1302265c5cf8a2d145228cc4fd81df1ac216a474391d08bf30d5c1ce8a22886b0af40f7968107e70d5c1ce8053104e0af402d83c59a2e201a1cec05b002207bc7168571264a15bc153845d01f25a140148ab50c721f64b8a8cab06ca1fb4839878f05922a5c67c435783de0d5c39b8fd886af014c0f7805b159e0d5c4138df5100e1e246158b0686af1bc4b1b42bd80a607bc39c805b0066351400882a7104e200440387892bd61ae4ad781ef0066016c6a2801114460a9e42f83bb082637dc7df420b844a5e1a0efc79b133e251c4ca8c3f133a2bec4cb8b9f145a28a451989fb1f2610a469490bf193e108484c84c90e2a1e0427485ff216204e4ae3405b80a607bc2ee85c9073a1cb40ec805b15c226dc51a820b151e17642ef859f03be5afc1fb82bd0352371400782a70c621fec3f78dac854f41cc20b86b3090e24f20efc1d914ae10a451a8a71086a282c0ef83f7146a) (ReplayFast.packedGroup 6 0x20ac65c813f207a03b47274103826e044479540bb944202ec50e40c7932e328a05dc2bd03b2040c05d80630b921f0c0638011041a1c340cc88050f12284463180630b922e7cbe591af14361ae432f824b0add06668be8198841b018c2e483c483b3040c05d80630b923d4c0ec8e8d053a36a20ecca1d0176040c69e8f530072287c03185c903b2134439987750efa09c430b856f0ae2049c9e941fb8d921b2c428410383f602ec08181990f2a018c40a85c908ea083401c410383f6018c05d8199020a00e40838103095a5ec20fdc1fb14390e3636991c883f70af40318815071a29543cd81fb132d0e3603188151572287a1aac70f22a90a7601c8b1f09625aac5ad85770a72448a05dc0bb1441054674682a31b5102ee03185c901760af40a880110f86031c39a8807052a598c3bb41fb8d7a018c2e489652ed624ba0a8ca2101760af403185c90762201c14e88050f160d8c1ad812b06ca1cd43e1879b132e2e7c3e486b92be607ec0a895b9039e5e2215eca2304df572403140bb817628820ccc0630b9215c2067c9ad1a86358a05dc0bb00c6203c40a80cf1446287c50e86bd0c4e318c03184cf088a5ec2067ca1d00c6205450f8063101e172401980bb15da040c20f8a231ac6256c57d8b9f133a033c3ce82d7152d040e3ca80630b9257045ad40bb9442018c40788150176031e511864f142102ee50a80bb0fda018c40785c915da014c40a854f1426031c94b8c19152e1e7c4cb8b9f13f22c8451140c789ba0ec47ac879b132e26545118a1d1436421416489868177018c0638f5907621724404878b0a9e02ec3cd8103132d031e1d880630b9220243c5880f15da2054063829906b606640fd827730661c1a0fdc7891225066603185c903320544bc040c78762018c2e488090f16203c5768037018e0544bc0800f1b0e073c137415184e60eea067c0630b9239cc1b282bc818f0ec403185c910121e2c3c48033006e334c0079781077608c49d640bb80c6203c511406380a60154510806303f602ec10681fb00c61e5406381510176033c3b788050e66209a067c79500c60d543b3845f0969031e05d8ab303f6018c3ca85d90a4e2d6c05d8035071a029406380cf02a2014c55882dd0f1e067c1848ab7152e1e7c4cb8b9f1432288c2c689c52e6d176605d8063095a15ba25ac0632cd9054605d81fb00c60544106d4791c9105460fd80630f2a02ec0a884b516b61d9c106809f156112d63ca84b5095a0d543b7415181762acc0a8420d8f2a014c2a68b9a82a3018c05d81fb0f2a2c0c0298bac817702ec0fd806302a21e5401c820d1c3a215a05dc1510072512c0318151041a1dc40088053272e0834031805303f61dbc3ca8151007217e4b048b9108ca024c05085d92bde267c43c80bb142517e60fd876f0e1a107c2fc45d9acfa3b2c354865a841b07ec03181510f2a00e41068b9102a7054c2b8420d80c607ec0a8879500723874402876f0e7e08343ad80110e1a107c1f98f5916c108360a890a283f7014c2ec820d03f5177e8599643255d0836029820d0bb2482a106ca15041a018c2ec80110bbe18c43258fbf2dea2a5c0d6879f132e230484b836505d627e22efc5df0f36267457d870d1293368c50d465b8cb6003a467c16f1595177e2ec820d02a2018c4a480110bbe18c47be45df841a30a43cd899d11ee28642ef8a1e90af20248fc88048bb317641064771960e2eac01c45d980c60544b608ab30071111e07a8344841b288402985d90ee2287c0ec8857143a083450996711446189c26e977f1422228c2238caf135a265c4fc891511621e7caf78d0d05920c3c54d8dc900ba0754a8b4857942a014c2ec8771143e07640318949119e288c50c977f195e27e416b979f10ae265c3cf95ef1b922a6a467ca231432287450d8c6529011dc602985d90f36265c5cf8771134a294a41cc267048917662ec8a208ff3075419283048bb3287450a8d7d1292176450f8627228e2a5cb7a8d048bb335f4a538a1e854f0ad4360875085231d443a791bb1b4908ee4cb8bdd21a505f62038c6682a3014c02a8a210f3605440be8053132e2e7c11d8a10841f0dac7ff417d8522018c01b8151054e05f42ec89490f2a1fe4b2f820f0f2a014c98d97f90a9a027c5ad47f980c61ce43b7829b0f2a004441c8033006e18e4b8b947d0d72043c3c78ecb05922a5c3ce899711822f744fc8a1b06ce46a428d429182a22842107c73910120a6c148417d943e28743cd81510bb2267457d899712ca018c01b801102fa358c20f856f16b611146ff96eb252e317c497417d932e2594031870f0ade11149648a1a82a305f41d881510e6a1dbc50a4151841e252403182a70bb21e5457681510ece003cbc080270dfe52ba0a8cd4502a1176650a817d944205f402985d9241505f62ec80631a8a0ec44a487f90e6a0764404878902fa00dc2b8856f01fe37fc4c5417d9a8a1444029879b132e2dcc0be97b9080e29da0bec4dd0f36265461f8d451eb2265c5cf899d15f62d144cf89470762018c39a88090f1609ec029854f144605f49a988cf0b1a16b43e587c706fa4f02467d08514d51fe62ec820f80a635144a4879b132e2e7c03183b1104e2014403878b053a0d6c1b2820f27fa59d2107c79b132e2e7c1078a8b2faa1f2a107c79b041e265a346cb2303a600a22ecc063054e))) (q (q (ReplayFast.packedGroup 6 0x1422110c2c7102e236c03b82d707161ed43d88305057a005c0cd93990dde091414c82209c530b1c6a688d51016206416b838b25960d840aa8e29060e0af49458485091615bc9538ecd077938a616b83610f6a389e282850909162a526a6c8d5058e0b5c1c580270dfe0af43da87a90a0a4b7c3c7407787161f5c16b838b06520c1c04092a500aa01dc71283050336099c4058e270066091455a800f0c6e00a401a881708b63532713c2d702160fc41de8bca9c4b0b5c1c594b52595388650e8e1da1a6286a32cc6591ed1384e3668e5a9bef39845204df58b2a378e36487c69bc302544164ddd802656fa6edc783059a0b3c4188b7710ba1ca43374dd9907e330a6e7c1b51f5e23b2162c271058937262b484730f8d371627285b52546144c1f0844e9b770c548494d8b8b062e8a6c3cabb222535f61fc883103f5358601382969aa7261c4d38c969a93020c0bc80de9a8b4c5413b92629a6734cc3de4d3d88524bda699c7bf0cfa208a698c53f2075346e5ed808722f1345e5e995ee9a2b292c2c68a9297ff3d6c5ff8c969a1b1e4c6a94d018f1a4b04b378a9506c20fc435294fe99f31e2c043929c99cf1e2c76e4cdd88921c7c34a46a988221432347cb9f16e6137c90287c709f2098408f847d109a20d4010886b12e62dcc26f84f908fa23ac20383f90db61aa40378041007e23b434794d28d532dcc27c847d204e1aa44154cd5800600fca69910319a7126c2274c9d8b5616845128c718022285a636c5330f264a9c28489a5136a51cc2ed852698bf3e044df48fb8afa15e4511887b80f2284a3abc9c7143213244f08ebf0eae19ac7e4857907ee4a9c5094757938e004c0fb8a19099223ec47b88f510f62294420894512fe0adc75f81711a62429c7dc87570cd6016c9b981e920d21c549b881211579311e6e68a248fe71fcc768466b856e132400981710c02250c4a288a111ea260469884410cd63ea2618c713175a16ac3c08d9e985716d42728d9e97db3ecc1e94bada5ea30ca5d5d14122bd2e6e29e85089723015450b4b899df22a4a5b8ca4f14b215f45264b6b8afa285a5b3c915307213e23b2c765002217625adc62114392c869668a22963f0d841ad815523d92ace1cf835b15f1176655985d914752be6abc8a1095c73bfc5114ae1a40613f4567c40714f92ade26982969567176471d4ab1939a34b452749c5903a39b24dbc67d16e126d64d28c13006a51ca4d5d15727de0d72430c8610b3e3d8449acfa714312186299883b2dea218447088c313f23e7c50848619dca26ec46188612db65b2a430d6f51bb1072e29681cb0a4d17aea56966a80f301e435189908397056c49a409f943227e44e390a1142101e64d588610cf62644a89881910161e4c04f92a71c1a0fdc04180790052122c206800f039617ac5468a7514fe2a1c26485250d762d9c90641cb91ca072a2f5ca1f2d8a28644e284c912fe25ec47a8b631dbe167c80c94ce813f202c40c85330f2626dc2968527013e02842cf85eb136a5b1476f89bd1302287c50c89c5812233824daca8d14ea271453f45eb80462ad45c48023156a3bf42f584af206226d24e2c4c9150e149435d874f12fe254476a8ed2936f009c87292a68c170b7430549b599ba527a4c8d2a7132226962998793134926ae29987931a7614144c889a5a21e2f5a4c8c533126a25be01a815b1826533a49ad4730a11218633e88171f491b3e36793648feb208c7d247f391e230fc92547ed8a7a2cb23bec1d700511dc60dd86cd2281095e2118427155505b62bf816c83f32cbc3a8938304ae07e4bb1476fa7f2299c539857914911cfe46088ed1d4a0bcc167882b06f22132354cea5059a1b6c31788ec8cb70dec714464f9a4a26d46d5464b879e0f44155816a8bf3056c2f3c5e7002217b2092c0110249178e9158a3c8b9317642e484fa8bb3137c26e8a4c8b934fe42bc8a66899f311c52d44b586360b3c9e2447597ba4c2c0da873d173e188464e8cc11db60b941c188ed10a23ebc82f445f8fa6122430d43c5895612dc30c43bb90321f4a15ec2d7060e4b0c0439462853b423c357426f89e20152125c78b0b9e409210dcb4927ca52da106c37b056e47bc1e741d98fe61fd40af41ab8f16004435b81a71dda519401b8033297506666d7852d0bc2178c02b800f00721ce475741538e6e10c2088d6bd29d903b67ac8642817708b434d406380222892029ca4b080e29fa008c05300aa288405d80630b923aa405d811101da018c2e48fd90022014c50f872d1002201c3c4878b2cf604dcb708e7517da0ed42b8829b2bd603f435c965f03561e6c0d6899717ba05465978a1a826f1b9c4d5877681db02ec088813701d904fe0eb8660826f018c2e48e8d02a25d1401c40ed84de3f6403185c90022014c2a780ec822302ec5598063102a02ec50f8063102a203c7ec85c90022014c2a780ed022215bc2328a2314220dac09f80390e721dbc1cf8bed052a04dc5cf91af0d7215c4b8b97a0826f237c4cb96b5026e1e7209fc0630b92054a09bc30f152e532c10d809f2925044603185c916b64c9421840ed8d1217c43ee8a23142a2844509976906d61e6c4cb899d132a2e7c57d8c3f235e42cc2ef838d26a61ae4366841b143618c4076878305a60b445a2882b08a210ac32f83f710c103b649a88a710fa233447686290c56) (ReplayFast.packedGroup 6 0x182640b8cbf0fae37f4a6092a10df2410c58988172542530492e87bb061e182457c8e411c1e205c3dc85370a7a01542ec4e0f997e205c3eb92a10dc61ee492e94c12dea0d948218e0f0a7a3c2c45f8f59130d3c2eb7a8f0b1425383e65f881725421824371925d2982410c7ac96f5116223846fdc09f14491d067ac8dfa8c13205c92e94c1254232fc5ed87d7025e37f437c86e32086182458987409bf7286450a8429193a34e2589c50d24f64b7c6fd46098c12438458946098baa182470747418fba0bd43b2801120863d643a08a129e17432c4e34741adea1e1c46487411e1615e450b4f4f9e1e289279bd01f14093cb6401815d10013c8601c85e70e6a2c4a5f1ca390596283a4e1c9df13c6270c5f189e498f714445368a0313d631ec02c8a2c9e2322cc45e8c8c990f321c50d4f0f8f221e4c78696a10fd53c2eb7a88b316fe50da77ec327060d312e6d18a1492db27e450d896d13c1240e86989fc845b126c11688af120600c42dd8c4a9df30094a124eb18c5623b40c786709b7328b41d28eb09a3f36e468f4c5f98be3b8a776c9ff1e4216ac0088a0e8d032064340491b8b42246a32cc65922ed3bae006863528611d5e3ab8a169dd319ec6874ee785861de25dac39f17693b8698a8393174a498a03dc07b001d17562e985d49dbb1e4c60c4ed98c621b847b74ed78cf6005c3d245d58baa00e2768c53d103a431a47ac6550a1902ce54684c905c63b4462188f513ba10a4220843d01660fdc28c859f20cd3b4647a88c314720dc416582ed00ba14341fb904696d718c432f8661283224b43afd27309621ac23adc63111ca30bc7c882df0822003a039c0bf018200f40394759a8b622b239fd24d05de495417982cf06f24612350c3110376187c5ee88c11aaa191c92682ef08fa10043c2873e8d3f43b43e344938e2a124c3a743ff905a0ffc56540d58dc60354511415585ae0d8206ac0d50e5a289206ac72d0dc63a54370869f0e621cbc01c8b6b029e05740aa875f0eb61d64350870d0d720e7c1db8ea906c207d43c582d70aee2c5c06a87bb0fc65ecc4dd8bd3026643843b78f09010657ba06ac78b01aa1ee4768832d01b204ca768c32b002e087206ac32f0662087406a813296d7053c0ae870d2bc643841b2839f1432288c5b593791449398635884b10d69148e768879305ae00dc11f83f106b60a8c8918ed706160c1c472878f0a46076c73086370a66009c785805508cd148e01b82d711ca1e3c29681db1cc218dc291802708ce3c2a76bc2d707e21e4c0288ec711ca003a768c2d71dae0c14183939906b60d840aa8ed100713b5e3c982d71db24e64120830b0f1e18dc007804f00a20d7476b80392636380a76bc793006a3b5c1de4ed98f260d6c1b08ebb02aa448c01c8ed78bc24fb43da852a9da31e4c0288129215e042c29985d728e93b161bd933a9d83144c2d08a1686030c0428441f9909e1b440fc4ebd9286250448a8b9f15c24f5490244ff92a224544588b3105d213fa75dc36106b605541de4eaf947a28fc51d85d91b36347a471c53d29c6142481d96fe8b93310c48a85d911c61724bbe4eab89be480c27c934f00d201849044ea9848244aa751c72907561f8a750c57d21da396a749c6291f413a367c78a348ab71af4497855b0f9939d60a681329cdf55545474e6d829a184a5d8c6610cbe075c5d84e6184ea076a72fc15b25b139763c583049cb3285c72ac5791431380e0ae8e029c9f160ca924e4b8b06292a724c6e509a61dd2723ca470b062992722d07f261a2aa2721c011149938f65318a551412275c5378a8b0b4205c42be92349c77021c0144e35a1a244da717d22d168648ea714c1b500024954175811f1e9d389647389a69b231e2c3de4d73899215f47234d4d89ca3812680c0390ba64faa4b1c5d10149231e79689f88ca716d4b5844b7944a49e450a42fd8e920f5a15dc8190fae0d9456b8e11192a231c5bf82ba858f14dc59642bb89e20154203806b09fa067e26f8a168327430c4f440a3829a0aea045d5d1100612dc402407f9ae65f1203bc38b05ae0b1c04580090016064c03b807f060e49a43da8027082e142a03bc193033e0e7c16382210116202c40c807705ae0e2c4b1805d215e0fc4329878f05fa0ef401a8e992636028a329c79305fb0bf43294bb7988632324b1c08b00120b5c1c5926903df009c0f7465394b629345278f0d147615e45588bb7127d0886045800b0012015457692eb19a2258c793419f8116002416b838b176a01446c8926881170b1c40b880b103201dc16b838b11aa08840c9819f060e017404590af1c620d841f88bcb0d4a0e7c02a83bd1d32056432987a70f1d194e15d8a1505fb28645128a13142e15e417e922c85771e4c295419f858e064c110805511aa205c40582d707160c9c3d4819f2fa600940118d010f1d067e16b838b04ea4e640ed92cb06c22c7c712800d033e05540128e31077a1adc01b84668327194c46a86e907160b5c0c982210d720b1c40b880b00ee42bc1b08bcb044a0e7c15d8a8d150e27dc292931d208a3e1a15dd6c50fc626e44de896513024c74b4982ba8ca70e2c16b88d5058e0c1c90387a90ca61e3a110c8d5058e0e2c1108ba50dfa021c15e92070f6a236e32e850e8443353446a8e2904420b1c46a881711b61c14716c48b0a09236e55a8299810e)) (q (ReplayFast.packedGroup 6 0x5e5409280110d723c3c0ce8c689e1f18c4787878e98d3005c7ad833118d13d6e47e963e9ea71ecc12c8e83024e381c00886311ea6003c3cb85e89ea700443cb8dac9e9f1ae45458a8920a228ca7a3c5e9001d09663708a1f1c0e004437487b30d723cdc37486e10f6645dc35c8259002228e48288a9284b33194b018713021e1ae43e48f47144e1e6c1c6899d132a35a44c08b630e9e1d4412c87e29e8f1ae43e3871321663d1c23b92129e8f1c4c08786b915961e6c4ce899513022d8c3a790d70fc2447c3f14f37951e2a448258a349e1f049c70380110f2d049e703801122ee1bac37486e10b8a5e0c2b88127103e515a785c1c92e853a0e2328411305d381e8bb8e831c0e0154782c08717353a0e37686eb152a2e6c02a4e07a2ee15c42cf80552f2a2e6c02e87b300221ba435c8a251c0e504c5064e079c2221dc9d08a228f67004451287b322ee03fc2ba86e90b3e288c667c6b908ca1a9c95d836306c20e7c6674db989ba2eea6bac11b024617f26b8c7830852137c48e895b205e2cf428b8c330ce216dc023828d10e1355e386885a99a3185430d85d309ad194e21484e50c4e194a63ad073133649ec3574ac18aca158c08983dd158130262a080890a12020cbcb4bbd98120baa5d9d09306f63a0a4a9c57912a51fd603c87f48bdb17b433e80550a7a20743e0805506560c9c10f4aeda01e29d23e8c16f0bfd1ed63c98533136d0bee67f82fb19d5087e10f8b9a8bdb02240088e9e87bf208c3e042fb8b3e107ca6742df9432327450a421fb02e0f4a050c53b0142491a0d2caad06f63cc46ba408981120152083c0251c62603a044c059002213c40448e071032041c282850d0a825c2c22281a50fb21ae410f8ba5010e419c2cf82df150e2a3453a8d7118e90b7eb628edf137226fc4b2894728862fba10fc059020e022470381a50fb21434b8586b9088a4a9c40c801115f2286c5128a19143e0f7c57641a5820e14142a0801701121434b858e070f4e1ed43d892a71032016400887d10442199c16f8cd1301e0bec22c878f001e069410f8a251b72286c50f84959a7a285216fd70b1e2a2ecc711917f28e10886098827306060e52083c0891c0e206402c80112fb254c42848e0d01d21ed4083841305be45a411042df802254c407497d90fb219741868221abb6289450896c506d9041e0448e072fb214243d3953100b241cc4568d570add022650e8e411296206411080590022125429985410f4e0b7c28690671e2a3b348bf85ed2896041c04492851766008c1af87670489041e004810697670224942958685bf252c24a854100c6206402c83f72a6203fc16f90730ade167c86f8bb2892b018c11080590a0a0fdca9880ff05be125403c90730ade167c76f89bb1a86437cacb4495892a286a576ca81150e294c7ba96c50b56438c1e342df88262e94a5741078022041c16f8aed22fe3b342f6944b1231252e02a8db50fae1504a56894b17790a7e14f81f29df319dc6f54e4180b2287a707c81910263a7a700c5cf1b511dc61888aaf06f61dc44d6487b8cf621ea6e9d3f92659360653189d714122de45194d65903a2d7a65fd20514252f165e284ab8956184263dcbc5029f053c30a4c1d91be426a1ccc39913b92b7680e858515ba21d25fec6d506fa46425e2c6151df205ea5bec431094e18425afc7b923b21ef2589c5e10e6636a2574cd652409240e4818c9693871cdcbb8496b81ee0d8a481d0fb135923ee5358a6d0d7629ba464ca09120628123abc757143d231e6ca8a1e911b0e7c700487b8c6a5452163c7930cf60b1c50c807900b2015433d86a30f0e21ec50f8a17138e27e447d8f5b102f30746ca47878cf61a8c00b8d828df703dc74c835d02b214a217acb4f13c5091e2148dd3193d067e2da8a1680b3091c78282f5033e016433e89e1118e284217ad0431435067e37d819f05ea284a385c9cb09be273a17ac6fb0e161d042a088170f2634343de82f50b3e2f5c06285088e171bec3858743932228523a0ca150e17139450b4609993e279a17ad04314361c2c17a80590cfa3c143048a108e17410c50d8a151e0a016437d867d13f227845088f47142d1bee40b896b00a91a063eb95ab0a1118264fc89e1178a2892142c03500661d0a02cc70b102e1a043dc87bb0c1232fca6092a10dc6016419685430a761d94b7a90430e81016638588170d021eec18787b90c1232fc3eb836529824a8437186b920861f743c382850a6e31ec29d8bfd13861bec4fe8a4300b2289a37dc40716be255c46488410df63ab49ee89c8850b205c34094c10c1232fc37190430e161f743dc92a10d7222342a198112dea2ba4142808d0bb12ba679b8621005e28c2142c2851425223640b86810f765304304832c8f0f1f7440b92a115f11c2e304881729821a046c046fb8e16280a37cc9ef2b66279a340c609197e205c3eb8dfd29824a8437186b920861e443c98af90d0225ac284853d0a1a28941fb8fe71e1d1a06b7a8f590f221e4c0478a150bb222345748a1b0c8a2df49894609997e1b8c40b92a10c121e44a6096f520861bec3eb8dfd0df23d643c9808f0bb222c44dd8af90f0e1a047a74787997e1b8c40b92a10c121e44a6096f520861bec3eb8dfd0df23d643c9808f0bb21e1c46483651e1521de79889f88df3142428687af0a82005c93d800d10ed) (ReplayFast.packedGroup 6 0x26cc48a88b1119621045088a13067e0f3c6c08195055e0ad411788af269e215204cca1f0ede026451e8a3f147616847574099943e1dbc2ec867b01ce06943e389ad135e2e7c48a8981049602ac27c83f70cc606b41cb82f914ba280c1bd8d7101310be62d685a905f10e5e5268a4f0b4e168c17cd34f1b4a337a125c5d909f62bf47768ca7139a3bb465385a1139d06965338a730b422962073ca1f0ede06943e380e6834b286450f89b1128e1dbc6a340fd8dd2288c374807d01b603f43b780cd0cf61a8c03f86b9034a27e450c824b135a245491b870b1205069606d8a12833f4aec61740fd819a19ec06d86e90d461e4c03f86eb0d7218c407e8663035a288c4fc8c2f0592069207ec5370f26105400583e9296e258c29640db819a19ec03e86eb0dc218c406d87930d4614cc2828411134a03f43fa9179136a51cc2e894ce81fb4ee48c9819881b7033433d91770dd21b8406d83cd0a82020c195879129c20f7a06dc0cd0cf601fc03e86ed22ee1ba437086b905f214f447185091c4e42dc02e81311d5221dc07e96f5144a4e8406d819f09ca27fa17cc07f00fa1ba437086b9144627e471e8aad1362251c50c8a17138e15f46ca419f942a067c16dc5f3123e26ea131c05d2405033637080cd0dd201fc35c81d9943e288c4fc8a250e26485c4f040cd819a01f437486e10d72287c0ec8a188497498472d8a0083b3285c51187ff1cb506ae3c88df8828f3ddc01c40e794ce29cc48d8a5881b728049d98a2a819b01fc8bb86eb0dc2204c06692330a7a0cb40bc8cd0819b204c8bb86eb0dc203340bc854319a1033603f85e910261e448bb810f0dd21b8435c91d70a6e036a03fc6ed22ee1ba437086b900fe1ea416b82d9019a092c471810f01b503765db89ac81b71f743b287911026036c4d689af122a310c4c08a15143e284c2148c9f0a2e167c993814710021c3414840db94462c843e440cd8f520b5c03f87910dda45dc31880dd064e360c0ea8ed71d663ba433d878701b6033406b830d079a198c095964503561ce439b81d9007103763d482d905b6003c8bb80dd010e1aa206ec7a905b601fc03e91770dd21b8435c86310eae287c194801901ce196450a876f0032020417c80dd02c2288c3e38b9f04c6286206ec1332a82037217cc39701021dbc1b2812f05f2288c3e480dd0cc626b404983f7188654942f18a188cb3039c194917701021e4432c812f2a7a03743d891e481cf0ca48bb80810a763f14073812f0cb11d5e374807d0f520b5c37087571426285416f8a19192628423d4c07f0f2230ba303c05d0b9231322f4c791102614741d983b11a01147640987911e7e200c39c85d4872f1dbc48a89ad222d05d6ae894e4816736b479a407f8c6201fc16b8de70dd601f48bb86e90dc21ae476e80b302ea289450b839707eb16d450a4397943e1c4c2f989b9137a2e7c4c08d2513ea279497e89e882eb021c29e88db2cdd02ce375807f0dd218c496081751dba288c03e82d70dda45dc35c8c2f01662f2c1ad8a9501f61a9c67c966f001e1dbc2ec865d0f8e28541fa89ad1432107c6218ec0816701fc16b8c2f073e1bac03f86e90c624b0476e8a230dc201f48bb86b919f202cc512417585ae18c412081cf1ca257f475d407f80fe45dc37486e1144a1ae457c8f05104605d4af68a1f137a1c4c4c0851c82eb14cc7d286570a0902369168a1480ff01fc374807d0dc21ae404641278b06284a046c12710463ba40464127811a0c9c76b85431d6503f65458a9314b230ac533408d95f22894511808d1426160c53189e914561c4c327408dae965eca03fc07d22ee1ba437086b9011a1e2cb18807e816757b43b78c5280ff1e4c5128a230166167c78680fd097601fc50f40fd8c2e1e9c30940b38be656444dc408d8f2601f48bb86e10d7218c43d787ad0f5228940468299143e01fc25d86110c363bac77781750bdd01fe389807e811b1b845128a1f142a30c450c407da2ee00443d9807d016603f40469633010e049c32e85090f161ebc1844259a35e597207ec0fd144204941cb80b300221ba4370807d22ee1ae43cd8997173e1f241b28cf91dd609642cf93252c190e5e07e801101661ba4370807d0f661ae431881271b5a17a400793250b3e09643cd8a89152229c4523858d178509664cb8995173e2d8c3e385f30323345453a41278c623a0c6d68f4681fb004437486e10f662a4c54796db152644cc5f940b380221ba437087b3016603f435c88fc81fb580c54940b380221ba4370807d0f661ae40598a8b151a2a245198a09011a4e9401789a70cf61fd45b1958b0be502ce00886e900fa1ecc8bb80b301fa01545238a8f152229c4389858d1cdd03f6008978f0a8214d45488a711862295a059c0b300aa2882059c0110dd21b8403e87b30d723cdc636801101fa28e45498a7514b6283c9d280b3135903f600880fd14e6563c8998a59179e563207ec71301fa26e44de8b9f130233845d440fd8fc2167c7b082de80fb1ba400887b30dda45dc37086b91c0e049c12c97952f063d3c7a98759007209ec03e8a0b151e2a4451a8a5713b24e943898429135a269c6218d4316c64b6c4c98673186638e472281911bc101f612c86e91ea645dc3d98e8318d2003c07e807d0ae214243038397108531a637682592f061d6401c8f530dc21ba48bb87b31c0e)))) (q (q (q (ReplayFast.packedGroup 6 0x3aaa325c92115f63ad44908afb123a2e7c5b98a61148627542c184291d623aac1b986d50f990ffe511816b0a3a1f7429b853d0eca204c3258f3f0e1a167c3e986b9193e284c48e83ff167e503450d43ffadea537447642ab940e189c941410b9422042c1554369880e1b0ca928b7b1da50aae0088a630a7a291428e8a8102d614dc409862705560da454595f30b064e721b4c64b1e7e1c3497d42ab8a3a2a04313816b0a86275c0088a630a7a29143ee85370eca204c1558989040a0b2c5458b3f14110aae48e895b193e167c6858806840b160c5b98b9f13120b4475583730d961f32085c51d143a05ac29b853d0a86204c2f886270fba1d9408582ab04090c5e51189c7142e284c4f08b7916510aaeb7a85c313c1081645988bd193e167c403870d1c09042e02c87910022081402c8a23138e285c509858302162dcca928407168e1eea102ca110fba1d94008830f14460dac4e38a171426004c08585830b522dcc5cf89892a4a1f3416982d11af9078640994a30baa3cfa0b5c537142902de50d8a1d131a271c77f81e1061e0c5c4f080b7143205c450c801302d621d44a080bf012608145128011142e15f451585fd136a2852102c9b912b60bec6888a1482d728643108bdd173e0aac3218cd90f8e396c50a82df07f6164c50b9259002213a471b8a24816f02dc4f0410b80262bf205bc53d103a0c3c31089c70f86004c1ff8205055621d44ad89b905f6289400881ab1726173c50b8a1129a22c8404994cf1b5a46bc2188ce50a1626bca0e840500ba25a41b48135016e042c0b542ab97ba3b54321420583d20aac10285ed113d0ffe00985f10c421d1450a83ff144a004450b85ed15fb256c57e45ed97ba45221ffc42916820e9c6c0431783c20c3c4c689c7143a286c3a284f11dfe07dc33e832713f20c5c50c881d0bda14f47688fa5142e37ac38e8475137212da18bc37b0c4205c4c238aad135a26bc4d98951118645044b488410c86523c0da8ead271a0f5c45a88b70502229c41583ff07ba32cc05d41e194362874310898d138e3bfc18b867d1b2228640f08533191228520f0c7bf1bd61e2c3c98a25142a34444dc8b9f26d207826c8c81d0a7a1f0218bc9c71d7e278450e8013271e27e418b8a150f2614cc3de8811103a289450c907d02e2284416b936910ea23cc4ad89b9017e0304a378cdb19d64db401e969c862f287431084291912286440e853d246636445129369062d322650e81711456285c7378062931b286c50e86211dfe3224408881d144a286438e8bad142a26347414c899436150477f8c891d0709244f0938f13f139be38e8bac9c8b13942db80970a2938f61bf859317450a36338828d0cd933261d48cc89c574bc43e541ab9022528c58981aa9bf300946f0c4d3226d36b6a6783e916f9360e07083d29b0310a46758b4112c22bec1d48d7591f226f48858ddc9ae3230c62182eb0f0a327a697c5a10afa265c4ca899f173e30fc4a387cb04c223ac27285151aea17f447685650272011c426833b2a1534063658cff1f6244b46754ce18b123a1266ec8151c3217544004ca789be101c91f4c9389ca15f49d8851298db2d0c674468f8b061a3a634c5bf26ad314e2ea8806989b17ec2fe847915991f3e38a87470f9e3f5a605c043201911de605872723e1082600f847f08ee0ffc7e0820897af101c3c09311194a06ec0de81b51f562114426847f08f21404221806b00292e863cd8ba126a12f3e3938b568b7716ec9b54bb98c3e2f745cf88ed178e0b9617287c8965b150c5964ba98cc2075c0e788e29673150c62b45bd8b7a2ee2066c0cd16d52bf6a9b89d895bb19dc59c4a678c6657fa515c57d14031684697924a93b310a427288f3123a145c59e80972b7d01266218d430a2614645fc8049230d273e4d693850b5626ec85a87f510b126de2d589ad13763a1c88587f523d22af2430c5330f2601644c689b70cfa21dc4e28860936b167c5eb49638f22204c648491f8a821efa48dd24b1451240e2a0978f0112302428285092fd62ad411080e11f7e41ca47ec4d7006a12a4bd444f7836a13dc75248db9db64dd2251c4a305062162016c4df0aca158c66a80f3005a113a43dcf591545216e3cf8997173e1654bf48b8690874d4c6fa884d304e433c3f147ffa39a5caa368c6d106ee06f489f47f5875238aa3d9c71b2fdd1ebe2d8921d0bf91a3e5b9868f24050bbe167806505dd13de3c0878509ed0ffe80a86450c8606d41ff47a9a2ee2ec2385c70b00511d5e387931c8e1732acc0a46a38a7e142481d98148cd7135c25385cd0a4d196649785530f8d192e405885a848f187c12345e3863a192a0fcc01f03f109663e182588b5301a456e419980220662249c61f09250836188820c882b4a54a1543df801a21ea1cbc3131d89042e3138cdc811f004404740fba1b60222007c0fb001d0406080800e80eb01d4007405780ae003a028c051001d00ee01d800e8017002c085410d80160432004c0090215029600480a485f30c748ca424b863a19aa117c9cb139e48144ed41958af2567207ec4df0b02100c62d40e780fa1ba437086b900fe03f404c8a23143e27e45128713155a269c5b184b7142d026631886b90dc21ba48bb810f00fa01fc06680db0d1203f404c85d90cf642dc28e85e90a8621dc1cf96f5144657843e489ad134e) (ReplayFast.packedGroup 6 0x2f82255d80718aa117437285750352588224bc6a92529117e31a8a6687ff104433243e585ae23545d286fd010e33e4b3788f50f1d0f667dc89e086971e546d48803076238220a3c5d5028d0c5e68b89ba83b34b0429140c98a6e032496b80c90a6e1e4c62b8819143e022c0ec8055062e2844512871314465f144dc8b9f14260dac9028a16862f1e4c29b8b0d18ae206450f8055065a0c5c511432d85ae1e4c6174317844e07864f08a1d2d3e4b9c7c341d9819214dc3c98e0f18ad03263c980c903b2206464841d9819203760458e9e81931e4c29b8b0d143e032440c80dd011627e429b879314465dd44f09219143a053e81d819e81bb022c511879303b25dd4aac819f185e0f6416489f90da601544f08a1714260deca01858323aa2ef40368065207d03263c98537161a022c064852b0a5a12cc2e6908f182610c400680dd0c3605e40a7866515b209cc3ed81d92eea5aecaac414f8d722e940ec40dd89ae12240138ad881931e4c29b87bd019203742cf861481bb27e40458a1f0f2614dc58687bd018a0374569863d0f2627845118a250e2648642f98a1d137626e4617819f1186350c5cf82c907b23834509909d194103760459774815b5254512408b8f22204c05687bd03c2022c5a480c90659022e06e881303c202b43c88add143e2ce485b867b142a022c0a796f500221f74387862707ca0d2c51183ff062e277a1ffc6270e1e48646a689e887cb1d94702434ba4c6531c98a414f81ba2b4c0458a15015a1e4456e81e1143e204c59c90b70cf6053c4ef83171419053e06e80ad216e19ec4f0808b015a1e4406e8add15a6287c90c8a228117287406e88130f2202b42f4851d013218c404595eb029d0cb62e7861483c3037405688130f222b740f085e90a3a026431895d12bd6175463d41e181ba02b4409879115ba07842e7832d07ca548c5e2432d815a204c90a41e181ba02b485b867b13c2285450e80dd015a1e4456e832d03c2204c05680dd0f22475a196ca1f062f234475a421b8e2e556a0a7c5d5029e00e206ec0dd015a204c85b821b1e7e0a8c18b87330ec60d2c01c4317902602b406e8963095631ea10dc0dd0baa1ce439a88131eb2086c06e870d14360ffc5098407062e0cb21ffc0ad12c63d6410d80dd0e1a286c89c95f322120cb6321894d1666312a18bc6b90fa657ca113c127142d086e40987910b9e086a06ec8130f220c5c06e4205a83a10c206eca1b102602b411380dd1446004450a8547138e1e443de832713c2004c3a090b7040a28442f8868310021d1430f84290b3e34e42898d9705a60b4448e892117ba23dc66c8cd7088220b424b8909099503760088813015a089c50a8547138e1d043c887bd064e286c02c83bb2272374435c80dd1425089e50d88130f2202b485b8227040a0044196867d19220f942cf85cf0e82187c78843e5900e574463d432d9436204c3c880ad0f7a0c3c85b8227040a1a0c19683e500221e444098205142e02b43de84df09ca28542e78b491b5e53440628c130a16284a1f2c61f0d0601645118a11130e22fc75b43178b9e2002113c79110265bd4102c80310020ec42ea410ba95a143c068845e81bb004450b8a1d143e27842038e2100261884563895512ae01a40308b7f11f22294a928cd70b0206e461e40ad8a6e285406e8a110fba14dc29e87650a86204c056820511e624744ad8c9f0b3e042c64f859f0f2200445098a17138e10a42db85b30a2e025411389e1002610fc1fc8b772305089e0fb8ee90cf621dc18b410b81ba042c409879100b220040458f7327d10816056853701ba28443ee853d0eca150c4098011173e284c50b89c7040a2874a228f73144508160088a1713120814b7a81e19dc2288a056ca1b0a6e14f400880ad00b207845b98a13142e288c2038e4e83c301643ee87650022247464f859f189e287450b8a13044e288a056c5370a8614f43ee876501ba287c40981e10c3e284c4e384070852145c1f288f312b610f421f8da3015a1d1c67743e58c3e2f744768dd71c425bd46e88a2283c3187c29e891d12422f7447b8afb142605ae20384291b4610f43a3864281bb17a40f080dd02160ecc1d8803910261e442ea88010e661c3429e816b14360f941dd86b9281a284a1f2ca492be62b3ca0541e181ba2b4c51140dd82160ecc1d8803910261e442ea88010e661c342f487dd0a6e14f43b2801101ba07844ad8b9f143e259450e86bd125e287c50b85531b11078608583b3076200e440987910baa20043998a1f0a6e078450a42ab9276290a0f0c5e91d6a287206ec2ab01ba0decaea8a1f142607846f28a15193e286c6218ee92d3e1bda155ca1312b625845cf88bd193e2934529930314a9037650980dd12b625845cf88eb12ca22f464f8a4d14a629542ad85830ac9037650980dd03c3160c5268c3514c1037606e87ca821714dc29e854310261e4428e816b0216200c0f08f3f0e1a167c50982ab05ae1e3c30e92f885571f743b28f3f0b3e327c4908afb123a2dcc50982ab2baa5a1c4e394a930722eba155c7dd0eca327c48e8b731426004415589c71952160c50b436987ca27e2113c58306d1042e1ff810b142205ac28e87dd0a6e14f43b28543102600443258c9f0b3e201c3868a1d044e256c75a422792ca2dcc31386bd13121a5c1688227142e271c50986c38b06)) (q (ReplayFast.packedGroup 6 0x2e7c1b887cb274a11fc35c88cd11820b2c59a82ed15ea097c021841308222134258887d041521861a38011173e0dc43e58eb9073629843188a5d1d0e064c78487c30ede13c49d2847f119a230416588ed062a2cd41768af507021f9c1fb885510a24a4445788690f3a1324bda8512873700440c98b9f06e21f2c78483471d721f0c3b7831506e22e7c3e5858909e24e9423f88cd11820b2c59a82ed04be215442888af10d20f8c476861d0fce062c57a83f70f3a267447b883b0a2632e4009839b01d520ee4668fa30d2220ea1f1c5591f5e061caef439b87c610fa1a3c011032623344608b9f06e20b2c1cd8a6514ba0d1c74393a50f9644a4660847f0b1a2b2c42a8851116e22bc434831505da144c3ce8bd12a0920ee0758344873700440c98b9f06e24e943e5912908fe3c242c4885106d323041b882cb062a32c49478dce83270e6c1ab8b9f274a3bfc380808b119a064c35c820f06d21b345358fe514bd1f9e12f94ef175d083e3c8808b1022313c3968803073e0574ae682250d66316425792a71e41064e3808193173e0dc41078a69240a292a107c701173e1f0c045820e8e03064c031439b832628921abc19300c6285c1b8819306ae0e6c045905b083b15f450c439b973e2dcc3e18a6915e214f429b85431496160c380436994de3f945314357832623045cf83710f860b2c1ab8369218e1efc18793a50f962cd417686b9035a017433086310a120154563876f0d7a022c40e8a8c86d3064c4608b9f06e20b2c33d8a2500c6022c1cd87cb0f8620ec3b7435783264f6217ac2e306d23fa2117c02b01e9083e3b78d7e832723345cf82cb074a325caec87e711ba18f4117819300aa187c5ef8a3c83270b2c5cf8c97155a23341d287e711ba18f411788c112ee576408b847f21021f7417183350326153c107905f0be20bd2107c3a5119a2e7c55688dd0c7a3bfc0c982cb041e57640748c9722fe153c35c95cd044a1f9c08b847f210223041b883350cfa0d5c430841d0a7a179c09a861f11da21340268d36883b1efc284830f1cc50d5e3c487930d6237543868d431895064e1658b9f192e2ab435c88cd074a573411287e711ba18f477f95d911820dc40c983570f121ac435a872f24e61414286854100ba3cc417641938c7a23041658c1303250d5e3f383350cfa21841ab881d16a10d5e3f3867d173e325c3ee87c31e1a2dc446e8b9f192e23341d295d9022e2ab423f95cd059642044608371083a0c3c59a928f109a061c1ab441d9dc6270442082e3066a247c04f422f91822e7c1b882cb09e247ec64a920500aa23045cf83710f86064c52e841d045d23763f38745173e325c46683a52bb2045c556847f05964204460837111ba0bb442a89710db624cc27a8f3292672e7c55687e70e8a0b2c46683a52102325c23f95d9022e230446e885512e21b6c59a95cd0d22224c0c381c103ee00844998aaf973e325c46683a52bb2045c556847f059600bc47685f10ab2166246ed403173e325c55686b90fce237418982cb11820dc419a867d138e10745098a1b143215047f28a17178a142246ec3130f8613c4a0189c7083a01543b747e7973e325c46683a52bb2045c556847f2b9a0b2c84088c106e22ca401f885510a2213444988af10d221f450f8aaf0fce37cc1898071288a13d407a802b205623b23f3c1870382325c08b83a505c60cd40fb97a522963db487b88dd00561c6c5b180f50aaa1f9a594c2ed05e20c440c38a1f10aa2abc5944c138c3e2f7e2ac88ec978b017417881ad1226199c31897d8975f18fc8794b898b122e8a5bfc79b132e2dcc8138c5b0b1e46125bdcc590a0d2de626085a30bf52bf63188afd122522b645685e70add2d260438ba4968f0a3455441958b4e065259fc62505a2261a594c89303812bde3c682c915ed2c9641a8851110620c41ee91ca95e32e243e58a9295b3117437795a28237046c08f80c0913b36ac44e8c3c833b1b24680411184e644c2056c631122650640888af1033a1e4c22e8011015a142456c8a950ae102b650881d303ae02b20cec78f033a5c12578c5330c62244ca0c8111142211740088ad915fa289487489f903ae073c5784afd8392074c578d60d00512b6631889132832118c0088ecd24da4c82567cacf0fc12576bfd8729074e2572567c3f5142d2b1e53085831485299e936803724e51d7e3188fbf0dd224b432f875f0d69293695d878e86030c042914a2b8dae1b64428837b223a484441849d98a1214140418ab525e503169538e0d018a269205fc171063a02fa462c429118a230457d828d13b127a65ef8b5489631ac435a84b108cd26d65cf837b197d258e6da805492af3a6401c4955806e00cc2f7493b864e3aca484c097012a2aaa47acb3727922472479c31d002605c4264887911f203047e488d180ba332a452d5ff060d227e0358cee90eb202c3dc48138fea2d0c99c47db87520594a7c474785661b5466f410b8a7a20643de91650fae042c89c41bf837e29da39ac525151912ae2558c55073e3054b34470f943e358c50e46f78a6e1e4ca5b852d0ba25072354cb25089d192e2ac83448bd301ecb3c455b8ab60fc42b88575095e00e22adc10515e1151e38892c887030e04855913c8a3b16ec42c90cf220d125e78a89aa819f033c6c44309892e0c22289c0710002507a285c7190b72) (ReplayFast.packedGroup 6 0x350c50a80cd12911f060bb881d0a86039453087c094c705dc40e854306522c9c0728a618ec6056c30c425984b21f1a52eca9b1b8d28f63bd94f50585258e71d946c92a70154be083d30a7a37e420b4933942e286c4a98a18926314fc4078d45262a5f04282978f22c60e52471c8031b5257ac70448dd8e5e3c1a45bc2612521220633186670f1a18d4319870300f60c2a41dc81d0c62039c878877509a249cc35747c58afa396c3e585630aca0984239811525211a4602a853d1032258a334d7792cf103de1d9835b06ba03dc72881010c6e18bc55a8ae50d5d18fe7768a028c5f090411c810101ee116c014455b8ab6288a2efc055159d156e6f28a1a8a271b3453544f58a1a104c20891692a5d051e40a8cdd1c321ccc0a3444788be14321f1c35d0757003c014439b8a7e538404194e285e300045c2425589be3af2117cfbf0dd2197ca0c8483301d062e5498ff70f8904feb998f6a822f18c409f40f581ea16242c3885481eb1f2c3e3837f0dae2152075c0ff0ab502be40c87ba80bf19840e481d311c50136bca8702800f5ed4695400181d628945cf93a506e21f2c23f800704be000446682cb074a5734aec8187022e215441a884d12e224c402f88ed0ab23eac02681f7155d017e12f863f0d221b6a026c007173e4e9412f83710f9611fc42a88af10a2224441a8883119a0b2c0e08cc11972013407a802b028218ba021c42922d9001e165804300022e7c1b887cb274a11fc46082f1000e18f4090883b118232c416588cd173e420407581930cd1010e46082cb06e20bc45cf87cb02424e946f98193119a13d4021805f04aa42041a281410ab203d4440886900e20c6c510405f808613d4090847f106a21ac057400791820b2c1b882f1173e1f2c0908df3000e13d4021805f015f0c4c038405f973e0dc43e593a508fe03ac46682cb10ca21ac43e8835225209548408a7f068a0eb42ac80f4800f2304165837105e22e7c3e58121274a11fc6f9819311da001c18d805f14f64664b694007859623b45cf93a51dfe1a24460837105e21f2c090847f000203ac46680af14fe4a4412a9081068a00fc31586291066001c441886b115e0eac9028070815f2e7c1b887cb02424e9423f88cd059644a4752883510aa220c43588af0a2632e42c1822e800303ac0c988cd11822e7c1b882cb274a1f2c73990b108fe0004278839b0a9e16240c58df305e20174565883510aa21ac4578513063602bc5488f09116e295c2728d9d20fe38ba0c5c39b119a2e7c1b880eb0e8a39cc85887cb274a11fc2c48855115e062c2ac8893059623b45d78b8f14490e6e00084f1173e0dc407587cb274a11fc85888c105c60e6c1f181f706322d3c73f85f120bd0f8e1cd83e3173e4e9436683710f9642c473988cd11b90da6318891280032e7c0c9800101d61d1452385df114e21f49a88a9106d20dc43e593a5119a23041658b8f088e0bc427a8065045e23b41d5834080030da45cf80eb0e8a4e9436690b106e239cc3e588cd07c600045258b8f11bb111c08b95df0316061c8f988aa888f2e7c9d286cd06e21f2c23f90b11ce62334165883510aa1f9c4418893115e23b40e0818b009a111a000c3e3173e4e9436683710f9611fc8588e73119a230416593510bbe215443e88a71126062c11782ed063207040008447830e5e12117cb9f26a20dc43e593a5119a0b2c27a806511da03d40a0822e87c72e7c1b887cb274a11fc8588e73119a23041658df305e20c6c090883510aa214443588af0a2613d4032922711d90eae1d583ad2056111a117d5cd2bb208bc8154369973e0dc40c980eb0e8a1f2c9d2847f216239cc46688c10596153c90285891c8e292c41a885510a221ac4578b8f06d237cc178831b0a250da65cf83710f9616249d2847f119a0b2c1f188dc81d723344608b9f06e20b2c00885cf274a1f2c23f839b062a2cd41768e7f04be20d442a8883112622bc07583691ce6062c01f893301ea15644769041175d24ce01583a30c5f43dcae6436994c6481452240eb91822e7c002839b062a0dc43e58e7f274a11fc59a825f004225cc42885f109e2417c075862f06d21b6a075cb9f06e21f2c460839b062a39fc9d2847f166a097c42a88af119a39cc075818b86e20b2c1a095df050e43da075cb9f274a2304002839b062a2cd412f83710f9639fc165847f09e217c482f855911da062c31480ea91bb1f9c47648b7a2f2391a442ca450d9a2902317cb9f06e24e943e5858903f611fc4668371059618bc1f188ec8b9f0e6c2e78b9f06e21f2c9d2847f0e8a2304165831511da39fc1c0928f10772624948462f8c5e1b2c41d45cf973e0dc43e593a508fe00142f880110326233446082cb0b9e391c18a8cb105da39fc12f84f5116d173e002881509e222140a6c5cf0a622e4c30a814d28a645e2442c0050be200440c98885173e0dc43e593a508fe23344608315196239fc12f88b7a0be0f8c428488594ca139452b48618c3e29421cdc19314410d1e31896a884170fa425c4005868e00440c988c1173e0dc43e182cb274a1f2c23f876f1e120e6c52e8e87041607ec36588691122213418a8b3505da262402e84f121fa010c1fb850900e202ac651854b133a144447b8885000a48e40e0420b973e00441cd8a5d1d0e064c1b887cb1e120d1c75c87c30ede298443083150c62))) (q (q (ReplayFast.packedGroup 6 0x285c2da809f1446016450f87130be626ec6a180df143220642148da30e1e3dcc50d40df813e288c02c8793142a1e445128a170b6a037c2f940d5813e288c02c8a1f0f2628543c88a2501aa00940118129143204441c7878b01d504a602c83bb05aa2b4c38240d5813e288c02c8a1f0f2628543c88a250f12035416a9797143252b456c8111942e495c06fc13f1375035604f8a230f22289402c8a1f0e261e4c50a8089143a2b3c066d4391375027e3c98a15019a286416f809f142e1d042be80d5088a158c09f892a81ab033450c809f142e15f43c987410252037c50d861f0f5a044450f80b70f22289416f8a150f1204dc50880d5047208fc01c813502963bc4014870d08d633a449289bb137222c45cf88eb1cb6159436c804b022a54320a5c7ad0222287c06f80b7026e284406a82410472033450c809f142e15f43c5814b0f960d941bd89f9010e49a20a5c0cd1432027c50b8793142a26b409fcc43249503563c587890d6a1adc74a80d512d6527209bc0cd1432027c50b857d0f2228943c982df1e25027e06f809f0f26285450d870d019a28643c886c71449027e09f80df0f5a044450f80b70f2203343c486b10d5e1174232813700523f8c11c8e7914222894aff981513f2064c46f809e826f1eb40888a1f01be02dc3c4813f0d5e119435881291436187c3c88a25019a1e4c50a810f0296284409b86d70db221340bb818317aa39e404389f92dea22c46ea41778046090cbbc8ecd0ae1052e3c58789029609042fc96ff0cd104fe09480df0f5a044450f80b70f222894066879305be1ae474a88ad026e284407f8cce826f1e4451280cd0f260b7ca0841298f5a044450f80df016e1e243978129298a303427984630dca15d42b78a9501fe1434777800d24f504a63d68111143e037c05b872f091e286c30f8791144a033450c879305be28543c48a170e8215f40948ef10d5e043c35c87c7280e269c5b188e717ea47a42b2833d0096050478d4129819a286450b857d0f261d043d68111143e037c05b872f091e286c3c88a2505be28543c58789088a118422b85630d3e23ac47486d7137226c45fa87cb073e4f341b28a110efe23741f140df8f26033416f8a190222287c3c88a25142a1e2406f8a1d01ce04a4a62872f142e1d0435791130afa11149c5891c8253037c50e80e70222287c87887ad0cee033450c8793142a1e44512878b0f1231fc09b81291bce08d408b8087052e1e9c2844137942e24a4889870d18d904a63d68111143e037c50e90f10822104c0738ed90f2203343c98789115a04a45a7892d14221ac4a4e944b02ed04a63c58afd03a607242fc856d00525bfcb3c40df819a28643c98a150f2220a451240cd8222287c3d68791144a1e4c50a878b0a7a20741b480cd01be1c0c073804d143a087c21485090c4e285c3a08131025a16d43b6861b1a72255426889572de9037e06683690222287c40e87ad0a7a1e443c9878b016e3a5437385050a12020c098812d0eda186c268875d24f644ec2f78c59001a255474c8242819b03341b489f90222287c40e87ad0f2628543c88a250f1210a4094865f0cc2017c1fb8413082224b409b8a1d0e3a30d44ad896106ae23e45088f7f0f12197c2098411026e198440e853d0f221e4c3c58285027e538c284954b025a037a09fc7910f1609cc58f41378f1212c4358949d027e32ac3ac4129819a044450f881d0f5a1e2405b8129039a392409b8028839b286c3d68111143e02dc3c98a1508520da44fc8791144a1c34a4e8bfb12b62bec00089bd039a2842094c53d0f221e4c3c58789004a008c2828509082e41cc0988129025a00340d48aa128d60d7406f815d0c2903361b489f90222287c2f887ad0f2628543c88a250cfa19dc6c18a1b016e285c3a082f5019a5e5438040cd819a527217ac5b50852187c4f081bb05ea271c00988c513d2091c69c918900ce10141fd82cf129a28ac92c43698222287c3d6853d0f2228943c98a150f120a6411a8a1b016e187c74a83691b06285c3a085b51b321c34380d52707a50da60888a1f0f5a14f414c8789046a02dc50d881d2f82271c2f88791144a1e4c50a8d91064e37844f0802912ba10a409b870d293a2fec09a896115f635d211ac6770e062ec2088c7ad0f861e4c50a8791144a1e243a28d4f1862286429e811113f20a64a7181d71856285c5cd83d317da244c81d87a904ee09acaff97d90f221e2c3c48ebb2bfa3932088c7ad0f2228943c98a150f861d146a78c31143214f4389878b05c61f0450b8b9b07a62fb481d841302221f8c3f0859f0ae2014454a812915f208d46558c79156504463e18791144a1d146a787ad0f2628546188a190f82285c1e98413173610a43c58789137626e46a187010e1e2844703836902224ac23e0c791144a1e4c6158a148f5b1e4c50a8791144a015450b85b51426160c2ec83c588522b9c8178c4111ea24746218403173e23ac4dd8565022616d461587cb0f8e33fc45b41cd942a2b3c6748c1f143105de3c98a150f861c343c88a2502ee286416f8ce9175a26ec3c08bb682ef1e2c3c4853d07a6142481d84131356014454a8235039a3bd4ac040df878a17bc30a40cd8a86006440e879300b2022c386828502ee298c3e087ad0c2a1e5c2a1801902ee28943c5859f0b9605740ad815701be26ac57c87eb1376) (ReplayFast.packedGroup 6 0x4d3c3a38b248a8f0b5409c81410022285c26f8a190b1a023c9ef87ab0a7626b44d789b106f63be45868915118626044a38a1f2806278417582b7036e0f649a787cf19bd0b5650c81410022285c16a8a1b0b1a0eec4d685439c26287a1ddc91504f90b564fc81390282004450b84df143216341dd82d5097f06ac70843bb9022004450b808f0c3a3d64627872d0b3e38241a588e310060a6caf086b90d6e1f3422290ec85ab05040088a1709be28642c68d52827305040088a1714320b7c50a89f909be16348fa89ad134e26c448a8c4311ce251c27d9229204e48ac2b285fd210e0b5409c88b123023cf415d436d93f2271c0a08011142e28642c68bfe825316345748d4681f7351c4a189411a8617245cf92d10252098475880fa85ab2cdc67e8d1c815b18c404c942f01590b1e26f89ad134e26c448a88e7128e13ec2b28d2d1f3a00fc03742298e4e1cda0a0c4f1172228642c68a25028226e45cf85a509be23ac4df89471376350c114863d058e351c5cb8ceb0f890b1e0a089bb122a286426f95a48283286451285a509be08a42c6814109f20fdc6db90f12e1d0aee01f811301e5050651285a509be1634488891511ce26b43e387cb04c2159408a856308e61f943f091e90282127455e427d9a46286a114ca1909e22e441148a250b1a169450d8d2316e624544a089ad0bfa1f2c1e187e4845309bc50b858d144a26e45cf821f0d121f2c3e38261137e251c47584df0b4a158c2b28473022a08a46a39290845316344dd89151a4507964dc8b9f0f9626ec19a833b1e5e59da0c0c06b0d1d042e617970e821313c46e98a1681f7137c5b98b9f11d64d3c27c87cb1b120fe408f8851109a20c420d8cd4815f04b40c040779446150c03b80af021644e407d41039c6a121c47e40fb93f2022c40c8dd10112285c02c8d85144a023c07d87bd0a6e17642ef89bb1886443450a40fb811620646e88089142e01646c28a2514220e942a1830f064e287450989c713c2137c15b827d002616a46d5864f137a270436086bf1302210442a8acb0eaa0f54449889d107a12fc0b281c303ca2aa2057c0771446016415d8a1f0116289407d8a1106ce0b2c1d285430be201640478109058e17643f59397015e36141878dab06da26ec4dc89c1118623344208a13192a0cfc1e889d5139a08a46ce8102858f022c5128a1100b20b1c87441098116289402c808f02121fb215dc0771446150c0859139143628440458a2500b20aec6c28089142e3d641658dab06da26ec4dc88b112ca137c2b0854714850aee50985430576271a085ce41144501de51185431032023c03b82d50776252c569810b0d72285c50e89f91436271c50986210f811fae0848a248f83137c44f45438f8220640478543011601648cb8b39144a52a4b2647c19032023c02c8c908b0310242c08d208e6f16ec8f48aa88cd3003cb3c43df8a660f7a326d5f30cd21cdc39c80390c9a4a9a334c6692be51eb66c2870d0cd11ea63d48e0d0c6e18e4c0a47a9a54e31d432689c28f4f2a6c3ce47938c661e463ca8c1887d718cc1f5865e85b30b6499a45f78bee0f5a32cc6bd12ce26b432c40ad8c620264330407d80fa02b2217c42f1c7d1dae53f8a87251a2a32397c3190e5d1d769468a6e855b0e94156475b8f3a2c04324475994b2294452a84cf1c26390a397c1bb17011c661bd82f3227a01746ac86468e0f0df49b98e9a8e0331ac629420f862206ec4c78c01271e22fc73886b91196083a36fc61f180916ae1bd85ab1ae226da363c71915511a666c28da08cd34a9c70689a518ea266cbac4663811e0cac48f43ef87de19a21efc08f029d01fe047867b07be0c9c0ea893b0d32005c06b93a72a2e0c3494a89370cc609dc207807f0e0d1aa6047875a8d3f24b4a10469983aa19ec19382928d230a5458a4669885e5d6a2b9c76b193d0c7689b817b268e207a060c4a3109902fe68d8ccc813705c418e80bf01360302237c59f0ae63c320c6c3dd08de1aa40c6464d92de269230dc2d7163a4b0493445efa02e113a2e0c85512e21b7a2b6c3d9143d13ce01b87331dcd126631886651f9e198a247c6310f5111c61929510880b101450c440baf1e2ad2202ca1b143e271c4f082df26ed0f8e20892ba8613021419281d506110cf6209833c84ff023c29e8adc84a718c4a0c86648443088433241fd8c721ad20c6c46f081504de09b86270e261a643f089bb1372350c4b2866d093224ba09bcbf11a32595409b8c1b0292217444c8aa90e2624bc98e8253135a26bc6a18bd31302336c3ce8751031a07f40f642538f921f1c091825308e22b2a09bc6270e2609fc4de90cd21aa0a1c09b97ac84ff1c4c4c08afb0ea209fc66d412584ea09dc03e812508224a54bec830a824b14341e9845f02490da63198635309d0cf637a866685eb4b041f842978246417a11acb6518dd087e77f87c6824b049464241cd8822067ca9841c98e2e2afa0bbd4332cf1052e36586c9109904fe5388a572aee16840088a64826f558c4be412991d62e7c3b78d890f8e1f2c2b285630daa1b4c08a83e109323d2a088c3790c99037e95a8eba81ab187c156409f9c5a00a2047c791144a1e4c3c58789013e288c02c8a1f0e26035450880df011e022434885c11b5658543d389c12fd621040758f67130503ae4818dfa81bf1e4c50a8791144a)) (q (ReplayFast.packedGroup 6 0x2842052c4df142a16d416d40a389e202640458a25011e015450b84df0b06028c56e86770a6e029499885df0e1a20ecb8785b51ec502960648099103a028c33b808f0f7613c47758b391716022c3c686310c6602940538101021204a44239678825342bc0078703040a1df4b37410980720ef44d18753001e1c0c753410180660a14a7884d32a9a4b0475d81011102099cb0840a78132022c04780a315ba14dc2788055142e160c1288a24814b028c318878d0132022c064808f15ba14dc40e867709e23bac02a8a170b062ce451280932a82029c01981591232284457c8e2f2aad028e04780990192207459c8109025214dc09c80a3014a00d42e8931b296d04e6296852b0b9a4c6a051c0c90132022c40e81290a6e04243c684f100aa285c0478b39144a448c0a080a3006e00cc98d9473283a149c185863b0b3e0d9490289a716c65d5c3f2823f3075028e29b881d0146134409c4141903a14dc0478b3922462e2c0f887bd138a1e3404582ff2732076c1b0802304da0edc89b876309a20a9409cd31b00721bdca194129811e0264064881d167213c402a8a17171604e435c81290f7206ac12984bb03ca1dec1618023226d04a604c80c9103a023c5c584f100aa285c09c86b90212137c2c181290c6e07640f980370e6208143bb8467301104260a0810903b3026404580c90a6e13c402a8a170b06137c047881d171628943e1812902721ae40f9820503b2094650883f51e2508160138ab683b30b5c26f808f171613c451292c11d764e6411c966f058601743bb8ae10e1a24445b185de8213032404c881d011e2e2c59c81090976134c0d5820512a2094412a81d91eb2329450d4255813213c40648055142e207408484d3011e12ec0d5820512a2094497e89a7122a2ce45c58a1109be286c4e389e1167e41c4361425181920264047881d16722e2c77f81d91dfe081404780990192207459c8255134e094212ac91509e2015450b84df1422286c59f86d90d86271a128c0c9013213c402a8a17011e207459c8b8b0f8648141b2852316410816064809909e2015450b8583011e207459c8b8b135a481410f83650a464b320d5c099011613c402a8a17144a04e40d5825113761ca42ef4109828207940648099103a023c2788055142e160c26f8b8b025204e435c810883cb0264045881d011e1ee42788055144a1c343b180a30bbe06ac4dd40a383ca1744051861883cb00e42e686108283026440e808f09e2015450b85830116289401981410e1a527410f89a716c61f8493c859f142a14dc4e287630c210506019803701920264047881d1672050429b81e50b3e52dc102852a83cb026404580c9144a023c0f28c191dc907962788055142e160c26f80c9011e26e447585651832079450841418282094e04c881d09e20154045895504f6285c09c825103e646e2128c099011613c402a8a170b0628940d589ad137648142ef826114361b5c2039525122e23dc21e93530b76128455e41f3819213c402a8a170f6e06ac4d6920506ca286c26f86de8357285c2c183ba828313c404c8055142e160c26f881d025204e435c885f0eed04e62c184df25fa2d9c4d641299dfe321a084c6b128461dea064c9f9019213c402a8a1b142e187c26f858306f61f2c4d6840709fd039e4648a06819f023c6b240c98132022c512808f04de285c2c181090a6e2b7450f80c90282269c5b1970f0b3e2874a5b841f019d03260848099011e14dc56e80c9027221dc33d826f142e160c31880e70252198450881ad180227e20a0cd8927e904e60848099011e14dc56e80c904de285c2c1808b144a59340948139135a4cfa09cc099021214dc047808b144a09bc50b8add0192593409481390b3e52dc20f8d430e1d04e62c18edf035626e2094c08f0a6e2b74045863101ce29341f786f6821309bc50b858309be02640458a25142a16d41e240fb8b6a2d8c4738bbb0e6e159443f80f2815b07c40f9829f05423c1a04cc139143e03ec0a082510252167c50c81090022285c26f858d09e21f0c2ad808f013218c419680ad0f1e4a54129957d1b5e14ec3d88c811c063cfa129d08f07d2094a128ca1d02722864a9f92ec82532864094810904a20b5c0a08011142e137c2c68d2d02e2250c6b3891506ca13ec02e8efd04962782094c9c70212094416b8a190282004450b8329025216343e182551a8d04a608480fb065214ec12882d7028228640088a170f0e47143c98019004a4634c2781cf060a0d940944251943204e40a08011142e16346a384df1286250448a8b9f11d613e43e38251124e158c1fb86b9088a094a07dc139143e13c43e1814105be004450b84df1432163407d812883572e7c99f41398282204408484f1011e04e40d58ef90cee4efa0d5c141002206ac09c82df02820424408801114321634278808f0f86313c396880302ba3c8425782d50d721b9c74a86e506da3b2c77786070c350db631c863700f6186cae842d5989e12a4257808f10221cb440185c30d66566c1328a3c83573d6477f89328273050408485c31022343475f81ab1422004450b8a190b1a1e643e189c7164205c45ce888d1acd04264fc81390282042425f854682130b5409c81410022285c26f8a190b1a023c1b6853b143e2c342a387ab13c20b3c16682cb135a26bc4d389151302239c2c7810909f2) (ReplayFast.packedGroup 6 0x34ec4f087b901c219dc50f9219143a018c6188129142a0f7c50840638cee287c4f08a2500c6285c2be8c97041a26bc1cf89811aae15b2070c1a9143202242a0808f0f72315c4fc8d3b13c2286c341898d01c22894008820f189e285c508859f050a28542148c9281c3286c0448541011e1ee462b89f91a7627849c786d70db21ae4341898d037606a450c87bd061e1f74053c5ab169e285450888e5014e285c07082c3158a141a053c57d014d06a60448541011e315c075c1f313f102260478a1300fe288c03b80591432287c04480eb143606a43de853b05be3f3450a41a9942601fc0d48a2281d7284c03f8a2301d606a64058141944a284c03f8a2300b2287c03b8a1900aa396449a8bc281d7023c0448a1300fe288c02c80770f7a3dcc29d8a1d1b0a0b7cbde8a148113284c03f8a2300b2287c03b8a19061e0ca419589f913c20adc02a8a171cb2137c044880b01d6286c7b98d850ada25fc4c289151142251c81384f90b1e06545bc840307f240fc5bb820081d718f4509807f14460224405832b00b21a0c16a40899426015403f807714460cac512893505b501f619589e1065227e404785410f7201f451180eb01120044512881d143e1dc450d812902122842075c32913f207cc19589e1065227e403e8a230282287c3b88a1b142e0dec50c857d0f9626bc4c089e1143e0adc1ec8cdf1b0a1ae43548b6a80fb023c596807d01d6023c2a0805910ea289450f8713011e150402c832913f20cac4f0887514360bec0d48a1703760c3c3ec8365056a12dc4dd88c32536357c17942b5811e15041b2832b13c20ca44fc81bb10ea2894596830f254e0fdc94d89bb05690bee50f8699143906a62a0840a81d7023c2a08875144a24d40a08a1f14320cac194875f1b0a0f64ba0897a814340ec2848505302a020c209863509b1022604785410f720044bc785090a0a01f4411808920761c0c209870a8113028450d407d8a821424008832b06520c3c04780590112302420583650352605447296f501d601f45f3896c85b728943e1807709e20b6c02a8e5885b7016450f87c300ee28646a3894513021c4c2b642d58656278402c8a1f0f8601dc50c84c9011e1ee42a0853b1426285402a8a171cb23e0c68f8a1b1ee6361215ac059143e285c6e68a1882830164511807f14260ad44f08541142e023c48f87b91bd60c3c194881d144a27e450c89350afa1eac4d689a711862d8c473814105aa06ec50d42d5835a3b64b87414186f62ef460082f30f0a0b342b28563124a044c24e814081430164511807f14261504047891f065227e41bd87b9103a28646f58a25061e0ad44f081bb17561b6436b80a1142e24d42be87ab177a26b44d38785059a0b3c461929b11ce2b0417940a180b2288c03f8a130a8237ac512808f123e0c3c19489f906f61ee415a89e103762eac36b86d90d7218f405b881d143216ac5a78a1514220284472949d05862b145bd42c3847e08e4c0142b58cfa198a152c63d00fe284c3e187450d9a3a7c0088a170afa384c6b989ad1362361462189472496365450a87a9138d0a863c0861d173e23ac9a2429f87660ec401c87330dc60a8458184af053e1aca150c6e30f121ac414fc3490fa90a163ca8b131c3509be00886e30e5a3cb447180390c6e31f4a33426d8f8e1f2c9a9826108fa4a42133c92b135a372212ac749043604ee1e7813b07ad06169a5866f10a206148f9425386fe5efa128c3231fa108161b4951683e7017c03b41f18e7238220f2c4c70af6364a040c08106d22c8a0f0c99f128e26545b187ae83b3101cb3941cda62e47f44a7419382de359a0a0cc97134e239c3f283a923d20dec39b885d10fe3ebc2b282bb23aa0b3c079410198922862052c05f00fe284c052899105bd029602f80a5142201fc1bd8a1305c6023c50c89c702e2359c2be85090a0a285c78a81cd15bd036e24b8508818b16446f140a5944a0cd40c989b91dc9017e08080a50a7a023c40e87bd05c6033c062805e814f0dec64b8a1b13c206ec053405f814a036c08082e30a7a033c0ec8a17011e20743de830f0282017c0458a2506f6286c4f08a150e82187cc0f938f12ba06ec2da895f0dae029c64b8589109a216406483a913762ecc4a8912f059e188c41541d98a7a023c40e87b91b065e5474a41ab968639f20a0c0a50a7a0374080c08b00be225206ec08f24a5036e02f80a50a7a023c3e180db24a6037206dc08b144a017c77f8aad134e2d8c4d68d4312a2029406d8d5513de0bec37c40db94ee0becada405f814a04040a0867b01b618c402f4141814a09fc50f808b144a0dec052827f0202023c1e68a1d0c4e5b1417188770d7a452c64789ad135e269c4d989c71422230c4b48b631082523c3ed8109125e3b7c3d98a17089611242ae85531552501c166882c82730dec4d689bb192e1f240648589029504a61ab8c1c821314f404783d3039a40ec3b396208203022c052827f0a7a28948748a11011e40ec95d8a1f13c248646178a1c819316ec88a8858814f0c4430f89ad134e25444618d4316c6188c17584770b76376a052c07f1425028e2da861f166630fc47391892ff6608c99c8563085617ba04cc2b517f901fe04c808b0146225404c808b144a028c2788055142e029450f8099011613c402a8a170b061f0c06480a300fe28940f0832d1b82))))) (q (q (q (q (ReplayFast.packedGroup 6 0x287c0218a210022285c5118dcb0d9a1e6c2be8997133a265450c88f7187e14fc29889c7142a1d040098cd715f610a459e8cc3307a3ac4484404b808628840fb8011142e012c28885350a62271c7818a19002634ac4cb899f173e21e44a3805b144615f472d87cb2a721b6436b811b159621bc04d405b8f2a1cb44068ad727da09bc40140598dae187c697404b80221d0402589c70a7e0b7c65d8055808651da025ca150e8a010c5108011142e02ac695854b133a26542f888f715f630fc72280490b66187c214828d1bb9012600887411919010e03189c700be278402a805b1436187c0248a250022022c50b8a190086288c2be80590a66285416f87410852492c123801300fa34e448e892103ce02dc5ee88eb11ee1a2466c85630aca335c835844f0096240202cc049144a004450b808b1432010c511857d00b6017c50d805500c6271c04782a502e2287c40880b714022d7c3de8c4f142a0c042cf8b211acd01260248a2300b2287c03b805b00aa018c4c8806a8093016c02a8063011e1f0c6a780b7009214f440e87bd019e01e45cd82f712a501e602d8063138e015403c8991142a017c4f08a1b12ba607c50b87410b0e16246228813157901e6047804900b61f0c6a7881d00aa14f43de830f016e286c3ee805f13c2187c03189c7019e607c03c86371832284457c8f1318a22c844518e2b0e4e26b44d9813d12a2210466c85e280f3012402d87c31a9e018c02a853d019e023c40e8953142e01e42cf85b516fa547203cc05f13c2016c50d895d00921f0c6a7806300aa14f4067808f103a1ef42f880b719c6187c4e3895f1e2628441808a150e8210a4409918911e23772024ca1900b6015450d805f13c2018c4e387430026187c2148c9d175a46244af8729129a21cc478907119ae3fd402483f7137642d45fa8859243a051431680b880b7017c4f08063138e01fc5128079142a10a402d8a1905be30c450f918911e23fd41fb90f11052287202dc0eb00c6017c02a807f138e01e450a842913c2004c5128089143e09fc16f8ebf231221cc478805b11a23fd2044c05500fe01e450a8a25185630c450b8a190a7a2e6c5f681090532117c5d4812529c501e603c805480ff010c511808b1432004450b857d0c7a0154278805f13c2018c4e3801300fa19dc4088fa5142a1d0416f84292496247449088eb11ee158c8358ff5031a10a4925891d173e189c6cb868b1cb501f602f89e11446022c50c8011142e15f403189c70496287a021c05500c6017c4f089c70f86016403b8a1f1432010c0088a170fe61d0a021c059143e2894389805f13c21f0c03b8a1900aa018c4e38013099201f44c887810086285203ec7c300ee018c02c8a1f144a01544c88a1505be367a02aca1300fe288c02c8a1f00aa01dc72c8a1900be2784031824b138d01ae3a2805f00c6101202fc08f00fa01ac50c8077011614f406e87c31d3e24ec02f89f880d7018c4e380a50be20b7c0b8806b00b2287c26480890bfe0044767893e80d7029450a842900c6005c4e385f105be01ac03e808f144615f42c88593142e00445128c31143e19f405383270f4a286c05b861f1d96257c5d682930e5206b44e789511886191428c86d9012e2af2053ca23002228946188a1f00c6271c0b889f910ee0dec7bd8af9014e286c07088e1135a26dc9b98aac81c3023c3b388c31886327c3c282eb05da06b402e8ed92cb61432053c37b1ef60ea41d3861f12be2aa44e78acb037a446a052c07d00f3018c4c8406b80fa018c03c8a23014e14cc07089f900d60292070c079014e288c03e87870f6a286c1528a1e814f018c4e3817101c217c416f80a71429038603c8a230be201f4031808f01c20b7c2998129014a2bac699412980f2288c03e85f101c20b7c299859f299e107c03587870f6a286c50f87ad0fdd01ae03c8a2300c6271c4fc87ab00d626c46f58947118d03860708a1500fa14cc03189c702e201e451185f1011e359c2fe837b128227e45cf83270f0e1ed43e3864d1a65038603189c702e201e451185110e82359c2fe801116420dec49f8a2513f22d8cb8784ab0be501e62f8807d00c6271c02c807905be03843a08011144a4bbc2f940e180c6271c03e8079142a17c416f8171014f366c2fe407d9426015450b807f00ee396403e8a2300b2287c50c84df00c6271c04781411b2a202c4a18d0f21f501f603f8a2300b2287c03b8a1900c6271c33d881704f901ae33e8a1f0cf6286c03189c703e6286415281710992288c03e8011011201e4509806b080e39645f5408994320b7c50a87410ae501f633e8a1f0cf6286c51281411a7a01e450a406380fa018c4fc407d84920222031c06300fa0224053867b0cfa286c50f81f314320a94511880b00f2125451240a780c601f40448541014e19dc50f81f3143203844058a250e260f644bd8b63188e35bc50b40e1943e2864264940313c2288c411837b0022285c2be8c97135e26cc4c088410ada1d1c6f482fd04aa1b4c46740a7a8062784171807d00c602242a0808f143603840dd8a23271e1dc435c86d90dae2b8c50f8811103a28940538a1880fb02242a0808f00fa1efa070c0590d05018e0d48a190112023c2a08d3b0f72018c5118db5142e016450f86831ee636141ec897f1886492c50a8f85254d018e0d48a19011215040478c5713f2) (ReplayFast.packedGroup 6 0x2d8c8498acb26da0e9c10442db8dc20b5631886b10d5e50a4a9442c38c724e52092d16b059e049215ac61f062a52640e681bd059e1f7c988882d07b62fea152c859054a377c7a0884c854b5ff414fd3711cd50a261d29293079621fc565824f20f109fe22f86552bad09f6c2a8c7284df104c2234267810a5582125c7d906ca43f2124c63307fd083e396880d0dc633dc14f8803295a0e3c3c48b0b1de1083612f8997118226547ea884d0b82187c0da8fab130d06163f38184841308242d78aa88413265c4ca8b9f16c61c943f042038d960dcc74d4201862a1e744d08841132e230400d83791faa01b46798785059a0b3c6338c99080e0fe408e882b07ae223c15b81c083fb1c4c3c182cd059e1ecc12b866c83e70c543ce899d11ee265c4608b7317ba1b442038bd72eee319c62d80650412166a0f2c409241906364ca8b63133a2bec0c641ddaec201b4320873e835f4b042098665060614320d4c53129c5063638985bd08524b4a0bac0b51d11059e15b8fc1037636cc6f4415b804a14fc041850f13b2105a0a0c1bb0e3104a64ec9814824b13a44764109afea12c2075c23f047218bc01c845728ba0eaa070c6d71595027e013809f0a0a120c0fe40dd974e5c0a067ce810173187c23b87fe816f0d9c16588e111be230c46682ed067e34fc1448143007e044c5e440a78eaa1d4412f84791595029645a82b88137297c0088a7e812f1e7c4ca8bbb10b62af2047c2dd2c69022e5248caf148d02260ad8e6c80c7004450b804b143a010c510805b0be214fc29889c7142a1d0402f874500c6022461f8e450c4e1c8461f9021166610a43388987031e4b546958b531bb9018e02d8531142a14fc0258a1d00c602264ca807d808657c2031cb331869017e02d85310096010cb23405b809628740088a170086288450c805b138e152c3ca805f143e132419081710f4626744cf89a11302251c4208d93184e15fc2bd859f0b46169c2ee8da50111017e021805b0a96012c50c89c700be018c5114077aa724f0a031c011142e15f40218a210f2a271c50e83212bde05c45f48caf132e26744cf89a10b3e168c2d389f9173e2bec43c89471082228c72d87cb1b261c1c50886c906fe225c60c8acb0c3a2d1a02fc795008628844069147050a27e45088ca31342210484f839f100a4944704405b8a6a018a025c0431442012c29f853500bd012e02589e10022285c0218a21138e01dc50c854b00fa1e34318863714361e6c4cb899f13422f4c5cf89471082016c511857d1c26396c3e58a1f0d721b641b2808b0b3e38242fe85fb216a09ec0b384bd10b1022e3968011142e15f43ca8043144220241cf83210f5605c46c9968f042648f41ea405b808628843cd89a11082267c4a3899d13021e540088a1700b60c8450f81711b2a340c0f2857f0b3e168c2d38da523a202260ee83d480fb1e540218a211432278403e8a1b277202240458a1f09920c840b894f70f45015e9dc879510121ac41a986b10d5e395c0d3908f0822015c297408b8f2a0044396867906721b842088929033e17840ba4089943627842cf8089143e1cb433c86e110121ac43308d4106a649b2044c011142e286c26485a70b46010c510832102e21e8c4cf89a1128e21046c9857d0afe15ec5118da524fa425a03ec7950086288450c8011142e187c3cd8997133e2e7c4a3807d0112287c264878f0592364c2a88f5c81131e5450c8011142e010c510805b144615f465687ab18322c8203ec04314421e6c4cf89470022285c6818a1f00b653a45114077938e010c5108531064228540088a1700ee288c931880f15ae1ba46e896f51e4a286a03bc531142a10a44e380431442012c19080110e82285caf78dd9132e26744ca89a10126025c5cf88c111ee2bec61f88411d62327c59e859f00d6286c318807713f20dec0008aad14221ae403c807d00ff19940d6862d19e501f63188503082610442588239048219a4014407987c62bda03bc63100862884190804b13c2075403b8a1f00f24b3c94a87c9082239da03cc1d50c6201e48a7866507ee140c21e843f042602c41b2874d0f9101e635c91771d36021c8b740778e5a205461c880080d7187c5fc828d25a901562c382668097010c510804b143618c4035872d0dc21ac403b8795142a10a402a89c70a96004c40a8d2b133a23dc22084bb2a51015603b8795142a004450b853f1432015492540778096286c035872d0c621b84358801100ee28543a0807905be327c02ac8bd133e015203cc8151002180ca94407780862884035804b143618c40088a170a62016c9dc8a19144615f465692cf195e27e2035c04b1436004450b80431442287c03586b90dd2288c3cd8997133a26545cf883d11ee2bec61f8e5b143214fc29889c7142a1d040218a211c8a004c0fb8429167a330c7fa8441012a0fdc24c81ad04063bec5bb874b132501ae0258a1b0086288431881f700d614fc29889c71e0628543cf899d11ee1a1c214865f07ee3fd2035c04b1436287c0218a210c6207dc50c84c900c614d44e38f030f42267447b81ae80c7010c510805f85be2aec024404b808628840258a1f03ee017c54d879d132a30fc4cf8011142e018c35c92631432492c50a88f30a6a271a031c043144207dc54d879d133a26044cb8bdd056e337c6aa8a1913f2203c6e8405f8096)) (q (ReplayFast.packedGroup 6 0xf94614807d2dce288c080cb850022285c5cf810113f1089e03e82e1143230a41f28011142e1e6c4cb8b9f16422d62084c011142e3824084823f23d60d9435980e90f961114712856683b7010c3ca819f185201f403a872d0022285c113803700665c5c13288090b3e09b411f8c210d621acc1b2878d0c6e111423391eb004e1c24074805103b60dcca8b876f061e159c49588e917a626c43ce87cb151d09b6614807d002209b450b429597d23c0c4ed8dc7139109b6511841d07ca297450842658086089c01b819f0e5a01d400883b12bd60a54a33863708ce12043428778844f010c03a86850e5a089c132819f002209b4a2f802709023b9a136c72d033e4c6c35742658086067c03a872d095a129c34286b30ef20994279422780861e543968e091012067c03e826d044e0b0c5838daf0a5e0a6c31b98550096153214dc19f0e5a1abc3bf829a844f1e54396822685371294279426d80ea083a113ce091012380c1da420f80861a12002cb9f0022285caf08b59145a0014501419f8086067c35c8c2900fa28840088a171446082e63291af1cb628b20cfc3e500fa3a5437286b9185201d40088a1714461e6c4cb8bdd173e1f1c1ab876f1d72021c30f873b0c8905ee5398a5915764922084ce090fee3992075ca1b0c3e1e6c4cb8b9f1446285472d86d71a5d034e4758565173e0a845ac833b11d9032e146872a80fb032c51183e518c61cb403e83c5142201d440a88030f12314c0088b9f0b9e228c8d789f9044e543c02597c1053208cc6f08028819720549af407d8e8a1cb403a8815073e032c583935f1c02004450b80d3008601f40558a1b14422c843a08a11142a187c3d091e30852468c4d08cbb1bb2385c09e82d3108216cc907887081a7010c0088a1700fa02acb738a2314421e6c4cb868f2f82284a03ec07d0163010ca658a2080fb010c0698a15143628845908a11138e01f430f91e3085226744ca8cbb2346376409e80b11c2e23dc57d8b3f0b660b4c0358cd716ed034e021878509ca295c52c8a2929961e841b58997174623342ac83408197010c39688151c0201d401a85d309a2184430b80cb02f61524a2880250a1a51b4839820a81971cb440a85d310021e2c3c494d102f2032c0698ef31d2a3bc41e984612cf1036e78e8a1a80eb01d440a86310e5a1b843578347002254a4268927301b6350401c83b3276d036e0218075102a1cb437083472a52134431886af0022134c2338e01078a201c2cf860308060eac33c8a210fba1d9454d8cbb0f4101d61f78347047e1cb437086310d5e01d41d9803908c21294a9487f1149901d602183ef01b60d1c39686e1058618c435780eb053601d419c86650cf2006495c8bcb05fe0e24181918d05ba151203ac3ef01b6083c1a3872d0dc20b0c31886af01d60f9414d8011142e44d493984832576042425794e519ce0d7403a83652cf22a5c3cf8093132e26545cf8c3f033e1f2c1e58a72833f0fbc10783e50536004450b8b7109ca376206dc3ef041e0f9414d86310e5a1b8435784450c7a004450b87dd0d121d1406d87650ede57bc4cb8b73173e23ac2b181a51e3e09b427c40db8086067c3c583470e5a1b841f782c30c621abc075820f05360b6c2a587f10a0a0d7406d84832581067e021872d0dc20fbc14d83530a960eac0cf43538e5a0fbc1a3841710120d4c617441787de083c008876f0fba0a6c3b283e50c621cb437086af088a285c2cf85630817318449544059432492c50a44038dc218c43308a6706710fbe39686310dc21abc14d942907ca11141a39529101a0fbc0088a170f36265c4ca8b9f11d630fc1ff856309ca599c52c43ff8022285c5b884e5193d0fbe0088a17034a1e6c4cb8b9f083a0f8ec2888a31e450a6e1f286310e5a1b843578445068e00443ca88e3101a0fbc1f183ff006e0a6c93988090b3e3e5c0088a170ede1e6c4cb8b9f11d628442b184df114629221ffc72d0dc20d1c31886af07c61e540088e0910120ffc93993b687ff1e5439688090dc20d1c31886af2ba20f8e3ca8af3058608fc01c8e0907c50fbe39686310f2a0d1c1f7880907fe0d4c9dc43ff8f2a1cb41f788091a821b8431886af068e49b433280572c890fbe370872d0c621e54471880d07ca0d1c0088a170b3e382411f879b132e2e7c1f789db1392107445143ef944610745f4985087cb010c51043e388c212b4c2a852e868f1b841a343df9eb21e744cb89650d2e27bc53b91a1140d0f660088a1714921dbc88143d38d6203ac35743cd80ea59e21e5d22b14b10f1640a8701028d0eee1c583e48207010c40f810286b305bc1ac419b833620e20e2c1c50ce90ede457915286931e341a443ab954214121b9d2730a190db64e191ec86d3279c7dc8a54811f18e404742bda5820af21abce5b0f920dec50141ab835648b21a4c6370d4a003c1b0432d82d20ea41e8432b88be0bda194c79f0e8a06f40da81bb132a3d144d08841132a2d8c4cb88c109be3ebc27584ed117220b4419886b065228e41b3938d05da05c40b7807086531694114c2290fc104a60948508864f0c548d343119f5a1b74088816f12e20ea41d3904d00610c060dd91a10e5e0bac08f86ce85f713241aa42f78a1a13d4209865d301d0b7678382d71c661b840d786af01d62f2a104c37b062a32bc3cf8e9b0b2616444ca8bd30d96) (ReplayFast.packedGroup 6 0x12c43ec8449295a11141f584810d3a4aec3bc822505460d8a258c43f0fb218cc4ac94ac895b19e42558447087e0fac19944ab8c6a2caa143c2872c51129e31984110cbd127633c849c8943609c7d8449d83aa30dc13f8666893310fc2244497810a4ee413f91f684930924aff4495888a0cca0cdc15507e2066a248caa911fe18845888cb707c233aa1f7c41b07de00e2232c3332dde1122231cf271bfe5db4223404383c6010c3628d1087473ebc428434394aa294c35e8a58849f37dc522422b8af611920b4c4c9184e118c3e8816910b21b3c66f41638992309c2a88600827b0e8c077834306820f3c1e8824f04561e141698163027a320c2b544798c4e483ca9a446d8c4e1c7c5ab414f8a62053a233c37d1595110697f879a86b313246de874f0eaa0abc220842708c6169c42e884908ce0d640b88fb53091119e300937108cb15fc6d2444189921d54157825b1b7a110421e8fb52072309c30085a70b4615fc55e4463899217fc7cc835888c3509c01c445d95360f9222cc75108f21d520fcc01b03f1115e1668e288327164c0c941998f2a066209bc6bd026d00262a780088017153c005410d8a9e043222ac54f08cd112e2a785e4889315d450b44478ae2285a21fd621142d10e6bbc8a1681f303e450b40ff81fe285a082c105142d10be22c8a168837176c50b44178b96285a205c5c7142d100e2e28a1687ff118c50b43ef8bae285a1f6c455142d0f8e2328a1687b3117450b402d8b0600b21e9c58319a90f363e18d4a86270c4c3ed43cb8cd6136a1e4c3150da10f1640d8680876b30ec0bd43738cf21a321abc32318ed08be318822e86a718d478543478a7e352219dc25f175d045e3768116866715bc50b43318aee285a197d8550799010e021904e8117010c045431d80865b9a09fc043027d0bfe021831c85c3010c85242dd80863a32163c04310ad0a8602196be8537010c65e4295808656b2136c0431ab509960219006848f010c19942278086207a109c04314e10846021882483c7010c54141db80860cc20d2c043065d068e0218a88833f010c410417b80862a3a0a1c043104d0426021854a81e7010c52b40eb80861522069c043148d01f60218a0a80f7010c3cb407580861a1a025c0430cfd01160218a7a80574db48f4885880231a2403a807d185201ec01580d30fba1d94008876f142e1d14511804b1e3e28fc51d8e67008a2902025c0eb14d6293c3cd861f195a4d247ae8997133a26541b5837f06fa100420488eb15f630fc4268b4510fa106c227804a81d703ac9358f4c81d732bc5f4868f1282265c2fe85fb0f3e0f243e589ad134e0b1c48a88e710ca54942b1841b03c60f7424840d3808600443b78a7b14ae04fc5738a468097158c2b48143206500ae0cf802b226a012c282402b87ca00ac0088a1700ea01f4614807b033e1cb43a2879b132e26744ca8afb187e034c5b88b3d01e604240758a728213004450b84e5173e1f7434485890b0e3ae400291290c3e3a941618851109a00ec4188975019503ce506857d1405034e0158011142e01f4614807b021232bc4ff924b140500ae0088a1700ea01f4614807b033e1cb43a2929500560f94069808504ce4ea41b281ad0f36265c4ca8bdd187e03cc6568109933205ea079c01107fe143482b8f4c81a7004450b872d00fa30a403a819f00f61d141f282e309e21f74069841d1445034e0698a73034a068a069c68901a629ac52789d10c3e1e6c2728321195a265c4ce89951b8e35ac1bf837d11d62bec61f8a2d0dae21345a28e45058621f420d8975007603cc065844f0ad1034e0698a5110c227343cd832102e22fa4656899d133e60042d385a306fe0df457d8879128e2144426860110d2216403984390519034e27285a117d2274c30f80458f36076c4cb8d2f17b100ae0218011142e00ac5388a8f14f6295c09f89f31e12010c272861f021200ec02282c3123a034c51a410989ca076c0848193109a21f4108842b249224746218b9f11d6250c45185652b3e03ca108c85109ca20c40f3824683270dfc0c941db8dae2f64750894120d904268bd8aa520e1011678c84e5008e40f445988e90ac900ae0088a170fba1a243cd8997133a26545ee8b9f107a2bec61f804516e2139459e81090afa16242c38eb913d6187c18f90711eba03d44288979019600ac169803b058628b2065c42b0196264a015c83124b64274015872a82131e6c4ca8c3f167a13944d08841133a2bec41e899717ba29cc53e89f50afe15ec924922b0c3e0c7c2158f5d008e496c92c8145262e3eb2022c79b132e2f744cf8947132a30fc4ce8afb107a23ac0088a17021229cc53e8a59034a27d42fe861f09ca49245a2922b2b3e17ec18f816f0ac61594215804508da496a084c043252a004450b8cad06ca04240ed82c32bfe5d520edc79b132e2e7cc2883e30529042694a808527224e64359837308ae51b203dc26d04ca1cb40cf8227050a0f94614807d021201ec31b9135085d0426008876f05ae2bcc3ca8b07007220248f5859f01d2042420583d880f7010c396819f044e0b0c3ca807d0bc201ec2538daf0a5e61542a6407b83b6089c13295690e5a067c161879500ea293414d802900f64b0416b966f060e084c10887788537115c1f6848c84db089c396819f0586099416b87951d8e012cb8142658086))) (q (q (ReplayFast.packedGroup 6 0x943eb87d900922be4195405f850e2c6a024ca1d09061c141358e310d720c74024832b073e27e4559835f05923c5487e83bb0a110126af7899516c626744c08049143e0f043a8877314490126af7899516c628948668a1e804b0f94024805f004a544cbe084048443296c9258a74826729d41d28a2c804b00941c58af900be0f94a898551009204cc012805f07ca0214110838b0092143483983330b3e17d22a8d7c100bd153ebcc96e88a5b2a341d28a3285bb09941d282dc87271e8c4ca8c3f0a162cf452d410d951a48b452a405f804a04348b483930a5a0f94024805f021a10163d18995187e1014638452d8f2a3b2c03180dc872704348a3802504420f940248a1b143e287494683f7052b018c282405f821a451c01291690726203c931848900be44da086c295004a0e2c57c836507ca0434296854f14e914b657c95ef132a2d8c5ca8a18821b0a54086802522d20e2c57c836507ca0f64199859f143240142a74295804a0434987838b07ca012457c8a1f16d22892086c295004a0e2c57c836507ca0124296810d233a15ba296c04907ca00941c59169052a11ac1b2879f134221044ca8b63132e233457c8a190a5a153e8ce89dc8a5b5c3c3f185b127e60f3c1e8816f051109be1378508852b58ec012838b15f245a4110836507ca012429685310a0a0fdc2438a25052a55c42cf89c10c262104a5e452d8f4626545b1957104c912ee91580932cf203a461144b78eb6286a0dfca7913da06fc692448b873e4b2c57c4463a4f21f842d28a4e888b11247938446886f14b485e8a6c8773139423885b5073e11121ceca4f017e2ac21c8c4bb17b61f621aac3b914490caeaf78995060f2d8c15ed571144909be23284630a09090e3c2856882671e8c4ca8b63026507d647d835482ff0ecc005413388e22892086c5a714e902fe2d085a514b5016e576839c804b016c01280bf004a4c54a8982a100b6425c3ec86b907ca012401293152a261e8c4cb8bdd132a30fc63883f70aee483407bd24b14a102fe98a8c712f2e021c84b826f01ee07d4286863707d24ee415e94db006605fc0868132804b016c84b87d91ba21b8c10897c12f2e021c8bc8023004a0f9402483070a121434a36860f0c0a4b748398133066602fc03d8c18817f1e8c4ca8b63021a00cc1218c590e1a12da02dc0bf0fb20cac98a83912a261e5421b927b07d2016c0e5443780b614121aac3550aa10e4605f87d9228e0cac98a8c7107ca012421b808505421e8c4ca8c3f132e2f7435c83f709161544ab287050b4213941c88a1f16ba182221bc6b9143610dc1fb82a0886f1e8c4cf8947132e2f742a88ed32aca16845f7435594da29bc6b1843706a914b62d296e8815328b40548daa852b3c5c14a42f78f4626545b1827189fe285205fc271017e0f9402487d92c760bdc0838a250f4626545b18a151dbe167c27f8333161e14b457c95708a5b0b5c559957089ff16d476f42f796920bda238cb95245a293a138c57107ca1f5c3ec86b904e229fc543967307ee15d2138c0bf0ae21f643eb821117b61ae41f2804905420fdc83985770f3e164c4ca8b630b46087629696e883eb042428440bf87ca01242388531017e14141fb85a90ed60f94a8985a90a6214148bc8087017e005c02487d91c5a49ec2a7800d07d209d413881cb0f1609b4025821d03ea5e9c01b80330b3e13fca5945a9a2f2021ca5c45a794322be45df45a395f22e5457697c488e30f942b880490fae1f6410886b908e22f6c1fb90730aee168c2c98af90f3e26545b196e9172a14b22c9c5930979168e93b8a7e8b2716949704577a4ee29aa2b8c7d70ae208422bac2a108e3143428280870a6211c2137c7d92f2e49ecb194221a2d20e2c37e841304de088428640438086084a183c00d252a5e5c043830b060e071c12343bb8c0a0d268398332857b448c73a8c8081ef0e2c16b88d501ee5e5c37886ef057a05fc0438247026659bc0e383491c4e4ee4084432b85ee0cac1dd8087174a603c3ec8413044115c6379980f05ee0cac3ec8025004e0c0c77b456f93a249bc4ee456ba93a525a238cbdb042101261f280b12f82544c187856b0ade01221c8c39108e1012605895132f820b7c3cd8995144a30fc024456f8fba15b657c82df200915ae1c592a48acf187c38a8b568ac305249aa44838ac23c542248447090654022b0c5090a1a181424183328abb16945f043118fba29b410887450621156e33281ad19e5154e2d3806a8aa329b43ae8a6a8a9f1c142a6c0290a1204c43ec43b9972a0ee21afc449161e0d7a2a5d797212e4c8a1dcc7dd0422305413bc7d30fae09dc19983b9088d15261ff83328a8f1e3431c8637114915161ec86b48a8303fc29e8ef3087d14f61f186370d5d14ee1ec975a86c31e3431b843f06c114deba78039082e0cca299c71b0d8d14b62cf83328a471abc3bf83d90051146625384ab0961141e32186490c4a0974bb144ff8912135a27ac02909e703fc223440b87fe102c19944dba9c6020c8bc44d187b20cca25fd1291d0e1ffa072c0e51cbe185225ec0ff089112ee10887d6886350d421884d7007239b429444b1887e111a256c3a710c512864d689bb094111169a6856487d747a428e4363860e0c2c0ea8246857f19e425542a38c4e1f74a5482110cf212ac256859f07de33fc15f89b912ca) (ReplayFast.packedGroup 6 0x20e02d8025008608dc18e826a8087020c0218a248107016c0868017004a4d7c37187d91c4602841ca8e1504d209cc0ed850d0a0a119408483e301ae0364c0a863915aa1d84111969a8087005c021801700b609bc084810d004a0c743cf899516c6020c28690730439020e0128017063a09bc281808317b65ba431f97990596092a02dc10d002e009402d86e30fb252b41c783e501da112c18e879f132a30fc110831d0f3e26545b180ed08e2118c1cf870d1e0e03dc95d80af0a1214340849073090e316411f8351086659e425c8460815f3c1cc0a80ae81ef18dc22d86ae815f04240578f1526fa4404282815f20e6121c62c823f260103b61ec8449017f1504082949c80b7005c02d8a25008703cc021804480b7005c012831d0f3e265c4ce8995133e2f744608afb187e251c02d8a0f150e29fc53a8a5b0c421cf407b80bf1f3248ac27291a30842011c752883110a20de434980ec81ef016c5438025141e005c18e879f132e2f7453f873d0c42296c53a899f128e265461f899d15f62304278813107220d94a56846b01da0174284850d021241cc055833308ae167c210905281db29fc92a82ed1a6a1e1464f8429168a16b4035405b804a005c18e879f132a30fc5b1899d15f6265c5ee810d25421f0c0cb846308e21f7c0d5850d07ee016c3ec94ad08d60a4a02dc3f70d72016c07680f68357005c0128197051e020c1c883650156017418e879f132a2d8c23884630fbe06aa147c05d002e00940cb81090a0a0fdc18e879f133e26545b1847108c61f7c1478947132e23044fc8a1b1432287492683eb1f321c8cb39884d0afe31320cbc025063a1e7c4ca81970a1a41cc199859f2e81065e00b813107220d94012819685273d6418e879f134221044cf8947132a2d8c4ce8afb132e2f74ada864717c2190c12f941b19fe0c420cbc1970156017418e82df03571e7c4ca8c3f16c6265c4608a1d200a2f848f4872313f20bb43c282cf142a0ea44388514832f042478a84450a0904c607f84450a1a14140418108821b043400b8211144a009414987d70fa61ae455a810f014204c4095850d20e611bc0cb81a301e6284410983a51dc613240d589bd137e317c4c089470af610920cbca25063a065a149c0250831043600b8211144a2b5c149801704222b5c5128025063a1e7c4ca8b63021a5b14231410d804a005c1088ad704ee167c0864293834601140f18213027e36fa143c9ff13f616d47af426b8f3e26545b196e90b6a28a47b18daa846f289403e80f314220b8416582ac832f1e74be48994825f03fc5d2410d84ca5b1476f8be11376350c18a95d4814304c4095850d20e6112204fcb69021902364ff8a0f140e493c504401787ca005c0468cf524c64c546fe8a1b0d7249d2046c3e5002e498c35c9315011a2ad4374813124ea286a046c0171262005c9319315101e02345d286fd025e018c668408d802e203c9318d450e0a38c42448063226d00de01289f8802f00dc1f280170a7e009404681971f2e020c0509797156a027c711839504d2076c69886310d6a398422a84d70806184cc20844683b741cc96f86b48143005c046819700ba009418e80a12dea0b140508af9004a0c74ad840a1802e02347cb83f70a7e009418e80a10a41023651280170a7e076c04680a1004a425c71186e90c6234c429f831d29c21534c0a82370d62056e3868b832f8902365128025063a1e744ca8b6303b6005c29f815b15f23b942cf808d03bf4244199415b82b6027ebcb94ad0a7e04a4120809e83b7005c29f81db04ca009418e80a105ee09ba050c5050142104c32b94ae83b7009418e879d132a2d8c51280170a7e09c428290730666059e2cf8ede80972cec1b38a10802f005c01bc81b294a012c01b83e4809714c41e2403795f2009418e879f132a2d8c51287e50b3e023413b401787ca00dc0ef826b22f214c42828017212e18c4374903b082604c401482690d6a398422a401780ba005c01281db063a57bc4cb899d132a2f744608981107a2d8c0b3836502624eeca48804b052627e43fd82f282cf0094282801703b60c74bcb87d90d7249ec00683e9162e072c3c5804b052627e41438a7f151a059c4fb42878be643a42cf8a110a521beca39426b804a00dc512831d0f3e26545b18a150b6a17ca0efc037004a0c740ef826b22f214c402e850508260a1c1b294ad2dea2be4af78b3b132a3b0c5074287806e077c135802522f23c541438af9004a5bd401b826b22f2017418e83172ae20b1650786ab14710a1e2988505082640ec2f592bb2aea0fc4218426b804a09aa0efc037004a57bc4cb8bdd04d614c428283f703bd09ae18e82f7144900de012831d0f3e26545b18037050e425c31886e904d6289477297c50b3e1c3422386b1025609a41ca4287804a0c743cf899516c60a1c1358a251dca167c2238333057b3c5473c4287806e009418e879f132a2d8c3eb9797050e2894772859f088e152c1994287897a03fc8399501088d00de012831d0f3e265401b826b15f20c1a024c1310256111428640378092009400b81db063a1f5c3ec8483174a1bfc1438f1501fe389c2868af90c0a104432b865d066611a401b82c504461e8c4ca8b63144a287c86697a2850f111c222950080930094af7899516c601241358af9057909aea5684831616458c83284488093)) (q (ReplayFast.packedGroup 6 0x26545b1899d1302265c4b288c117ba010c1278d13080e097cab2829b09ba11fc0ee859a808719140de81b50086012c6528a42809734648668711264e052402f4043927a291201fc0530ed500ee5218a45249e28ea015ca1b16b6005c3cd899516c6286c1c587d90d72265c5ee82d70c86191402981ad04e20c14903802b02ce00be083838b0fb2005c01780d10c26122426b84a5066500be963860d096100ae06c80ea802f005c1f24025adea012a00bc03b004a00bc4fc831d0056005c3748631008600fc3ce8997132a230461f805b00fe4ee402b836715ee104420980630332054c14e40578c624ee43ce899f128e267447b89810dd231c41ac870d0d621abc02b81a7211e167c6138171049603544e4407f8f3a265c46089a11082265461f88cd002231c448d8367196203bc02281ad1f7e422403a83f703ee1e744d08841133e251c4ce88f718e21324221843d084e0424607405b98e20b249dc924b127101260088a1e802f00940178c71002e0c7450c803f0f3a267c4a3899d11ee260406b403f805e00ac67a8a1e807700ac012831d00760094015831d005e010c01f87d9295a104c14a403f8d72529c3cf8995187e00fc02482950822194495d93b88093295417d8a52807f492c638403b93f218c437487d906ca52b4209807e806f1ae45d28697021e50f2017c0a9006e00ac01f86f30e8a009400b831d09e201240178a75147256ec5f1836703ee19e4255879b1676129c01d8997133a268446088cd1d262bec4208cb101de06b47df8a87131211e4236885d006221a441888bb021a06cc8ae402f804a0c745a58025002e00ac01785a527f500be18e8867145a0d9c017879d0cf2265c4ca88c116c60bac21b81ad1f7d01260548037005600fc3798025002e0c7431e87d906ca388c098879d132e26744d0805b1182233457d8841147256ec5f18cb11fb607dc33c824b035a3efc0248445150e00a4074847908da09341a2885d030e47ca02dc025002e00dc054802b007e1bcc3ec83650262016c711899513422d8c42081330b3e106c1f796e9293a18c435882330a9a14d46fd41339c460d9422383330256423c9ff852f0a521e2429a837315f22d3c8ce89c880b70c743cf8997133a26544d088c1119a2bec5b18c3f1082016c1968ee3145247a46948429193e4304210878109d21c9c338887124222422098c025015200ac01f86f30fb2388c01b8017063a29d44338a2d0266092c01782350fc61044b5b8ee3202213642cf812b088d02a6512802500560c7401f80a900861e744ca8b630de616943f287e102be0e7c38686310fb237c4358877f295a0e3c1a6813082bf010c054813f9ca62872098cef71d3a19e434f4129859a4f5a085d113149d02a601b802b007e1bcc012831d0fb20d94a56841304961434164805d0ab61e7c3c486330c6a26542588b630b3e042c512403f804a005c18e802b0c7a13c451282111ee652a409483a502620b2c1b38b8f01520d544dd89b91382230c5e988cd108232c417691ff19e234fc19f8111030e070401f889310da01c2054cb83015104c60128017063a280c5c18354825328b45188a330e2215745f0859f04ed04260b88d9504560f5a077c0ef2ca100ae01583e4808b0e84862402b9436011401296f5002e0c7401589f918e213c409486890f3a265c46088cd064e286430f88ed09da13ac0848a108253011401296f5002e0c7401589f9143221ec3ce899711820c9c63884eb09da13c44cf89a1128e21045088367196225dc17681b51f5e20cc45c886b021a058c9c6410d82de302a084c36719622cec0da8faf105622ac4328cb90abe15645f490ea81ab14d43ca827d1b5e07c4550404587ca286c0128017063a011401594a718e2035408485350f2a239409441098f3a267c4a3899d15f623dc4c081f501ef287c06bcced06b1035601594a7004a005c18e80450f3a265c4cf8947133a2bec47b89810f2a31c450f8a1900c6271c0e583590ace05c4479841f0e2e05a40b18eb10aa5020e1bc86ce808b00aca53802513f231c400b8083008a084c07981a3027e1394264924b0852187c6d88573123a365c2bd8bdd0e2e1c544278acc81070094015831d010628543ce8995187e31c42728c8c8107005c16f405b8b3e18fcbcc8447074a147a021c0171431000e00183e1254500ae51283e5004a005c0158043063a467c18e85a510ce29ac5168a0302660d9c3ce8997132a26844668b6310820d0426183d101e2157c94990151e85010e1f280250056010c02d859f15f24012015ca2507ca035400b8ad704221b8c0418043004a0c74015853501422f8438682c3025102be0da8fae8057009400b831d01aa2b5c10886e301061e7c4ca8b63015e1f846f8870d0fb252b423580f70076286418e89f91436271c3cf89a11082267c4a3899516c605b40b8904d00561cdc4269015037a4dcc68440d587ca009418e8b832e1e02be00b80830143169450c4083944a005c021802500b6106c1f780a101060f92050cad7047e08442b586e307b252ba041c043004a016c2cf831d25c1016e0ef8447066614d415e4043944a010c02d8025010601f4079804514220b2c1d280d48107043404186e30086016c00b8025063a0a1c3cf8997132a23045b18c3f08c611c4b6f87df02660284194842d05d502863c28c9f1271) (ReplayFast.packedGroup 6 0x3563ce899717ba26545b1899d15f628fc53782a914d6280c3d984f70c3e2d345b484770fc2035442783a910c60364084806d0d41058e025802b04223742054c7e9078e3e741d483a7098235b2046cacd1f761802025c3e50f3626545b1804b00562894b62821129525f1203fc02b1431012e3cd899516c62894b628dab143e012c0548a30809700ac51296c5143e012c4ca8b631b5601fc50e899516c626744c087e3054e4db43d991b315523eec26491b480ff2894b628017148629046fb968b011a01fa025d6c5132a2d8c6d5899d15f626044cb896517ba29b453588fb2ece0a9c9c1804a82bf2f7446083c916e61ecc9b691b309ee2aa41fe8ffb0b1d01fe03f8a4482a70b2c1b390f9196104ce39e884c8263137c2c2963c821b27f4ba382352e9100ae1f2802b261e2894015810d15f204c45828a1c826358ec18e412f820a105c223410da94a00aa084c5bb222a1ecc96a41078806149a075c17326e5039e1ea936f07a10366554885915961b3c0f240d7874e0abcabd91bd08b20e1206ac79f133a2bec4c9899516c6499c4c0899711822dcc26e8db90f662aa442e81291eba3f543158291105a0bbc813847f041903361ec848c81071e744cb88c117ba216418092d52706020c90840a98e225f12053c401155502361c582d7073e4b2c112931d12ce25445e98b2f0f3a06b454c407f80fe290a015c02b07c9010e1ec980e806f187c0b5402b944a023457c802b00861ba40468a1f006e1c4c1d383a90be2005c509879b132a2d8c3f085b910a62aa442c888b11aa1e6c4d08841133a260407e831d13f208044268da5014e0ddc1eb980d19e5010e0468a1f2e9602a401f879b132e26744ca8b7313022bec5b18511074e0ea42f88a1b080e010c3f088630c3e2f3a054c3a707521e6c4ce8afb0e2602a400b8995132e2dcc4ce89810199010e26f80430fc25d842dc8d6c819b286c50a9769080e4b6cbb088590d9e0a42054c0172d2a290204ec439088d0236ba58bf280b717c48ef404389be1024864403b83aa01d201bc6310dd2102c3ec853707b252b2015c02b006e078c54396d91f7900de512803b005600dc1f280170085015e236886280871c44021879b132a2d8c3f087b30f3626545b190cd0292267457d85110be2189c5e7808d10c5010e5f89748807700ac01b803b01e61c4450880cd1b5500ee01580370f3626545b182dd219900de2968a8d1f7a068a017c403066500ae1f2802b0be2005c01d8037150e290c3cd899d132a26844c08b63108200bc53b805b09be03f42dd87b30086281c18a82010a16214c42e8da5157a222c1bb83d702e65ddc8df83f90251010e00b805b0b76235435c8ba52d8a2f0408787510b723692017c017006e290c01d879b132a2d8c4cb88c117ba2a1c2f887c3005e281c18a8201079207cc07e85bb0a162b2c3d98aa8805f005c01b8a430f36265c5ee802f09be05f402e88d5240e1ae40d68fdc806f00ec0158017006e010c02b8a0f149608043cd8997133a260457d805b09be03f429282a710a2358c4c484230251016e201805a80af00ec0218037002e284c00b879b132a2d8c68c859f00ae016a046c79b132e2dcc4ca8b631a3216e426f90cd02921c444ce8981211a2bec15387b30a3a2134ae58d63131216140c792d51e9236f202bc79b132a2d8c68c85b90e2226744c0908d00ae27e202dc05b0fb20ccc22394ad071e0d3c1a89645020a0fb42178039096218d41a98075131501fe6fb8a4113fa188418a879d1a0e265c4ce8995037a06d44b2898116c6012a01bc03b066a005c017804300fe292c3cd80fd132e26744b2898115f6235429282a70c4e00dcae5407f8e221e6c4cb899512ca2d8c86688d5073e1ae498f92ca808700ec01f879b132e2f7470e403f802e284a017c2d7071600ac00b840311aa0ccc2238485007e1c140f78275215e0c1429c802e807700ac00b8a8d0076010c5468a4509be282418a879f132a2d8c2dd899d15f6265c54096b3131233ac999818f00bf0b3c12b404395021e6c4cb899512ca2d8c46a86b92d8a55c404e931c8077005c5228a810a2217c43e184030666111c07f81050076282418a879f133a265457d8b6300862e943ec94ad07da00e4ab88edf04f6189c5e78aa6808729143cf899711822dcc5ee8a8114f2101c310873d09ee3314663805f3036166a01dc8d5007e1ae40ec8a7880570f941328017008600ac3cd899d132a260457d8b6300760aacaea96c52d8e01fc529908d0c4e2f3c02b407f8f36267457d82ab132a2d8cb629267133a2becb63899711823b7c3d985bd0b3e016c3ec94ad08d608040fe80a9031900ee3cd899516c626744c0808d00760c5403f839309fe294c07e805681533e2c55e407f96c613fc52a40579a3243340a4871100ad016e2798ba4808700ac0218a2501e6078c3298429007e2ed45a0404384ca00ac3cd899516c60e2cab8839f179609c401fc12f11a900ae19a85f1002e1f0c1f2802b07ca1e6c4cb8bdd01ce0c5401f899516c623045b9805b008600ec26f805f0f063fac2c085b51b721cdc1938fd51595017e7ae8d1305d205f2021c79b132e2f740738315008618845408a43040207ca02dc3e50f36265c5ee80e7062a00fc4ca8b63133a260453b8a5114f229043b4908d0fea36e402bc7b304020a9c55e40438f36)))) (q (q (q (ReplayFast.packedGroup 6 0x100c06c406780422134485882b09960fec211843c802b1e6c4ce8afb132a2d8c9bf8477132e2e7c89488f70852019c27384e917f21e1409887ff10b256fc5bb806b108a0c6c00a41318b7e40140a28d28821b0434509406b87062e645d140678f36267457d899516c64dfc23b8997173e44a461f88c11eba3a9463482cf22d61ffc28b806b10e206ec18c8066817f03fc74a80be821b286c4fc831d021a044600b8a22821b1e6c4cb84f70c3e1e6c4cb8b9f22522f745d097dd109a3eac7ae82cf230a354498840db81b61e6a084d069200904163cf8995187e2d8c634809681ef1e7c06dc68f132d035e19983e3096101fe208906480cb0fbc02fc549088e041401c404b945e329451340438666111c84796ac807f0a2c128402b89be3a5a00bc3e5007e005c67a802a807f00ac02189f900be0c5403f8c71007e1e7c4cb8b7309be15e427c91e700ca267c4a381951182057c4ce8981143e2de402588ec80bf010c01589f9062a01fc3cf89a11082267c4a3899d15f6265c4608b7318e21f743c182cb059a00fc0af91e705ce06542bc8a1f16f255ec02f407f943200fc0158c7109be005c40794a900865bd44fc83150f3e265c4768627143a1ba4931405f87fa2364a1f4017802e0f92025c6290c5620b410d8fb523a1005e021804b0056005c02f8011063a27e4638807f1435028642e808d9d264894476407f9426137c3cf899711822f747528a19143e15e41e48b7e80bf00ac638804313f200fc18e879f132e2dcc098879f132e286c0468a1c80970f94021802b13f20c544078c710fba005c02587a1132e267457d805f2dea01fc3ca94cd1c020db43868ac311da137c7019003148101fe3d0876501b6265a02fc80f15ad012e021802b13f20c5463880171eb2012cb7a929f1425012e015807f1eb2010c4fc831518e2005c02587a1132e2f745b98a1309be04c402f88ec80ff3d64021802b13f20c5463887dd002e1d9403f94a52dea2a8a03fcf59062a1e844cb899517ba2dcc5098131130e017e50d82cf0122146a025c80d0509010e1f2802b008631c403f80110c6200fc26f804b0f2208bc02f857918b60fdc01d908880ff1e6c0158c7100863b844ce899f130223dc4a38a1919ea03da025c05f005631c401f84df00961e6c4cb8995133e2dcc61f894709f228542d08b972491017e01580431dc22862025c02b00863b8463880171caa284a021ca1b007e00ac63884df24d600fc01580431caa31c2021c02b101e374450d803f2c76287c50e823b0f3500ae1f28a250096010c0158017063a1e7c4ca8b631426286467d807e80970f94512804b008600acabc80d68097012c02f80a1185a1174021802b002e1e7c4ca8b63142601fc50c40a187ca010c01580171426286ca2a8a188087005c025805f01420424021802b14222d3c33c9396808718c43718dd1045e010c76440a181420f92084c04b00be1b8c076805f3026012a06cc0bf088d02a61b283f08143289402f8689005602a40508af9063a28643cf899516c6265c46688c12f8a4db45b6872915522844454815313f1028602f804b002e00ac054831d0f3e26545b1899711822dcc50c936d142603641d389f9270221745548a1b02be187c27b8ffb07fa23b40de80a10251036637187e30fca1c342cf853d058612c2054c04b00be02a43cd899516c63b94025805f0dc6167c268980e81531b8c46a405f80be0f9203fc5790b4a2e5411485bb10fe01fc4a089971b1e17f203fc4df16e602a202fc05f005601fc5128af901af49bc50c407f944a017c03f899516c600ac09f8a1880ff012c3cf95ef061e363418e405f943a289400b802b1432036418e879f132a2d8cb8785b10b5e267457d899711822dcc03f803f01ae012c37989f902be1c7499997c505462784675909d07fa017c7c540d98f3626545b1807f00961bcc38e88d52f89035e16f970f1376310c50a9769193d01fe03f83e4811b2f74046873d16e6188427b8fab11da0b3c8c284fd05d2559a06ac4e309c2265c5ee81b9166101fe03f8a24815323ac27d82bb22050286200931080ff5e4401580a100fe16c42d7801701520c7406a8a1b0f3e2684420899516c6267457d899701ae04444fc40d78f3e2684420899701b2506a06ac31d14862904ba3810d13fa2d3419a879d132e26745f98bdd12ca2bec1d3873d00620edc24840a980fe16c42d796a117e628741d3848b14361e6c1128997133a259457d8490811b3314099404b87ca00ac108804b1ee6012c344802b144a005c3e18163063a03540848167142602345028be10f3a16c42d7899716e623040af89a1108226545b1899d13021f8c99980d70151057ec0d858e81af162c26391b481532af46d2825b06ee17da046c7c3002e00ac512804b0d12058c18e80d50212059c509879d133e251c4ca8b63133a26045e98fc701521e744cb899516c6057c2d885af0f3a26744c08fc7132a2d8c6d5899717ba2684420899f128e2bec70f8b4d03f2035c55484c90119059e06a879d132e2684420899516c6267457d8a4514f228245f081118c3e2d844608b7317ba13dc3f1933322423fec15a858f1e5244b2084ca250e26058c0158a252036005c73487c300961a2418e80d50f3a265c4d08841132a2d8c1088a7901b23b8c56b8a3281b31ca439385b10fbe13dc08881cd07f9) (ReplayFast.packedGroup 6 0x3a1c7cd828b225901e616d870d0e621f842cf85a500bd01de2be80771cb5003e0ec816b001e01e45078a0313fe5c4438682db282901e6007879f132e23045cf81d90cf202dc08c8a7500020dec64b8aad147215f435c85190956129c03c843f089212bc2f385f902ba06d4b3c40b78222003c3cf899516c6265c0b581d9000202dc03d8a1902be082450e415f8cf21b8461784a7257502deb4c854f01531c3416d400f93f2044451281d902d602dc0548a19082610440af800f0d721c0c0ee85a517b226e4b87400f882610440af92bb0cf212ac80482c10052077400785a5065e0c5cb87415fa57619e431886e102be0dcc255949d001e5bfc0bb40a98cf20ce47cb95ef132a2d8c50c970f0b3e169405484f30e0502a625584a70cce4aec0d680a8816f2be405b41dd81fe1112054c43f0a1a146402e83ef015233ca0a6c815029906663ca93ed06962c1c0f8819883b300541f24017802e0d0a0e6c01715b5040e00b81028117005c04541cb802e1d620e0c01705fd06f600b89988323005c0c841bb802e0e620dac017135506ce00b968c8357005c59041a7802e34520d1c017099d067e00b97d68333005c1634197802e2dba0cac0171d3d063e00b8b74831b005c9cf418b802e55ca0bec0171fed05ee00b96da82df005c113416d802e2a120b5c017033d05a600b817a82cf005c5064143802e050a0a9c0171491050600b8a8a8233005c549410f802e2962086c01714f903d600b8a3681c31b6407040eda456317479d8c2280372e7c64b8aad08fe000447588c1132a26845e98b63187e21046dd910b0fea4ccc554885911fe243448788870db6006c9b9825f0b3205cc25a8dc4802b286c088801501ea03b44fc810d09e2043c08c8a6e821f31c43ce8997173e150a07ac0ed002227e46388015021a13c43ce899702222e7c77f8e5b08ea29b2076c01701da00543ce8997132a2d8c4ce8afb0ffa4e7c512861f08ee4db45118b9f097d03b600a8a25002e1e744ca8b63133a2bec4cb8b9f17ba187c0768a0d1406019c9b68e3d017103b6088874501da1e744cb88c107062e8c05281bb02a503b63ce8997173e187c5ee8067132a2d8c4ce8afb17a602e41d48dba819723b45a280cb0251039e36b85911ad502be37280ec802b043427885f1002a31c44fc80e70f3a265c5ee8b9f118204446708119225203d4556889b0dae21440b3810f14aa14c438c80af0281059e1bd81bb16aa0bac1fd81288283287c3668bb881cf0054008881502223bfc07382852ded039e00889f918e22e1430f8bdd173e2cbc17288ed09ca32d45294015802e17c408684f1002a07dc08880e70ffa04640528a8c8233187c3ce8997173e44a45ee86cd1aee2ee45e387c91db606d409183a3052d039e088801501ce2892087c79d133a2bec4cb861f09ca3a9447681290856385c14681ec81cf1d140fb80a58f3a26545b1899d15f64dfc4cb91cd0c3e2f745cf806713422104041921d07524d6c41780e68107187c23b937f017200c41bf88bb180e2e8a033c6d90f92097432240418f3a26545b1899d15f6265c0208375171101065cf91270c3e11dc8e687ff1eaa490200ac9f9008217c408684f10f3a265c4ca8bdd173e230461f9129002a27dc30f81bb239e2f1c1bd8c970e320bac0a985310f0a417c52d8b3d00cd005602089f90f3a265c5cf9129132a2d8c4ce8afb1182020c2f8810d09e20054671937f239a27c40dd8c97024a046200ac79d132e2e7c89489a1108226545b1899d15f600040868015014a278c087837b199202e2052c5310281005630f847726fe1d145cf91290be202940dd81410a7e3a4405c80150626273200ac61f002902965cf912913ce1fd464b87ff10b20294129414191822f740a041258f3a26545b180c9109a03661bf8b88816b1e141698c6922d620dc5548e7d120a20b422883e6810701042f8810d09e202d404140bb909a320c45380ba816b3bfc7ac879d2342265c23a89ee81073bfc5078a0713be50543ce8b4d17c20f7c4cb899503d2079c5ee8b9f12ca2d8c90689230f922c643f183370459010600b861f1526564c4fa8a0d0be20434278879d076a265c4ce899513422f74460883d15f62d8c4208b5526fe11dc02080b5151644cc5fd8b6917ee2f841ed81491bb6020a05ac0170d1227d4ac98b5508fa187c23b937f0d7228342f884f10e8a049451b80b50fea16ec06c8a58816b20dc4b986dd06ee0ac49b9924d00e202d4103412582ce3edc7d64041802e2f745aa847d0c3e2a4c23b937f1fee062c5428be10fc6427479c86bb02920494020886282cf0dbc7e141638da6161c6b5415f8eea50a435740b78f3e2f4c6dd401f802e28dcb6d82cb06ce08d46d58ee316da02dc2618cc907a20a0c25188b50572006c00f91ff20c20a220a2c0c3161104660a9905e80e3006c0db82b11f160bcc1eb82cf02e6520c03841138b76057a020c79d132a2d8c2dd89a11082265c47588c117ba05140b18379251e34d417586470082044c08c8785059a090c1e8856507ba0e9c2dc8aaa82c716ec7d6884d02bf433cbf7851c828b05140a9c12102460bca0a2cf010b3904fe09186451db64702099c181132d043608683e480db0e0c2cb806d23a904c66758cdb1f620a2c8b540678f36267447b89971eba3a941678066821f043c6708e9501b3)) (q (ReplayFast.packedGroup 6 0x4463895e1009a1e7c74d8997133a26545cf800115f630fc6708a311452278c0a58429167a39eca9b85b710b1022e088800f00ee205414289f918e2022c3a2812c81170534007407780ee044203ec57d147d01de080800e80db189c3d0899d132a20f447b8afb187e28542728b45193e16dc4e389e1085201fa018d6f5220a139451480311399013e2c180c4806b004c03b40318002031a00dc17b245a043a007c3e50036003c2f881d90c7a1d1401a806d00fa00c46578583009e292a03eca0f01e227fa036c133023100c631e874500da296c1bd84e508521e6c5d18e9b132e26744ca89a10b0e16245cf88c115f630fc4208b3d193e16dc03e885d155200c442c8acb12f2052c1c080ca80fb0dec23c828d07024a42036c4f10be218f43a2804f86f61e7c6578e9b132e26744ca89a1009e161c2c488c111ee2d8c4209115266603244778907109a132c12f80f726e5013e4cb899513422e7c5b1884119c2325c55685bb266603242c3888701d6213201aca25003600d4027816713fa160c3cf80fd174626541be80f2809f00d4050801a806b27e4007853103b2006c31e8745006a04443ce8997132a2f4c5cf88c116c633841bd8c97155a4ccc2c381390a124a444f0805d036e0bca01ac00f00da14c42e880350222076433c837b1d361ae481d8509057e0fcc027852880e3362c509406d944a27e403e806d0036003c0ec81110be21d143ce8997133a26545cf88c111ee2d8c670911501de02dc4f2807101160dec99985bb1bba161ca478aa908465222077c79d132a2d8c5e980ef266604e450e40ef8a621b84a4e80ef058645e4a7183ab2dfd03ce5b19333024903be318949d0efd01f600d800f022217c40ec863d0e8a03bc079879f132e26744ca89a1173e230447b8b631082445403e89cb01160c4c1bd8aad2666161c42c812511de241c383825f099603de0ba82f281e703bc0ec853106f619e474d86b92076142428284ab28e65bfc20984b306e503be0ec874501560134069c0f7142501c64f2837b26862e8c4cb89951342161c4608b6310824ccc2dd807102490286088879f136a265a03fcddd002607a4856867280fb2dcc0c0920280db006c00785f100fe05a403e8a2514220b2c00089b900da0e94069922d0cb603cc02e917880ff006c050807f141e361c4ff407f80fe03bc099c10f01e320fc88940ef85e2361c51440a18036076431e87450142283c0b389fb074a1e746e38997132a26849ad858700872e7c5b18841008646ba050c07f003604cc07a817b05961e744cb8995119a2d8c0cb80ef222a3a8c771855f01e20282099c01b0e8a04b4af0801b001e45e402e96f515f20bb48ea88bf16c6232c77285552bb22842096c2f10266289a03fc1770231006e00d83e4804b259424a8694803728944fc801b001e076403f8025025a054c087816d0f3e189c4ce89951a0a2bec5b182cd059e1fd4098412d8be218f43a2812d0f3a0dec4cb899d132a26845cf88c115f62d8c4209351155a325c9998cc908fe06745299291028a36e438380ab1e5504b62f88a3b14861e7c1bd8997133a26545cf88c115f62d8c5568c971f361fd423f905f02420bb416682cf02610096088800f00fe009419a801b14261e7c28885f1025905164ea929104be0e5a096c997173e4d444d08841132a2d8c4ce8afb12ca5c3c1bd8aad266633248ef8863143a1f7c24d849f0c4e3e6c0a581c50d3901fe00781d9004a1b8431891a500bf102c01c841700bd0096512801b001e17c4012807d01a62844036c169000226e446f8371059601b46f783a51b5633241e88b6d0e523caa012c01b03b218f43a281112bc200944fe89fb074a1e7c9ad8dc7132a268474d859516c62104021d3171f624a42012c1110f3a265c0008a1080370f9400781d909e217c400d8119141e0dec5d1879d132e26744ca89a1173e000457d8c3f10822ab451c847f004a010c52d8a8708f211b4365905f00d64d6c3c2856111b1006e00781d9003600943ce899516c6010c03d970f0ece167c351844700fe12c2021c025025e18c4370949d00f614f452640258a6245e4201801f034e0ccc09684db211e32ac0a28528803f14c420180428037003c0ec84f10be218f43a280250f3a265c4ca89a1173e23345b188410036059c4fd89ff2bc258743e487f5074a478c23f935b05120f3a00dc9a1108226545b1899d11ee265c460801f02be1a2400d401f821e03d40bd801f037a3a8c3fa84c3221632c40ff95be8037265c000801b1451013602682bf0d450096007917900ba00944fc412d8e0604b43b641a78a62100c351804282ef0bc451c415f932e26740008afb14524fcc61a8a3082bb052c983884c8267160c26f80c58f3e04cc64c40b78b06137c64d868e801f0f9400780b7023229d40d39626816f28643a281d9001e18f405b81110f3e267c4a3899516c6265c5cf8b7303b218f43a2858d276a07843e58fef04c235ec9a9933310862164948886508fa4dc427c850102e2553a05bc79f134221044ca8b63132e23045cf89fd02a6022c5568e8727020dec104933326da164442c929110ca1c1c12f8171278d003e1f2800f144901e60b58078801f28640078b4f142207643ce816b132a2d8c03c8111132a2d8cb878a1d132e2e7c062899516c6267457d86270e3a3ec433689f92b96) (ReplayFast.packedGroup 6 0x1e542988b930532538c01383cb0112070200cc00101321e744ca8c3f018e01dc0078c71061201d400c80c9142a13940468cc3143a024c1a3848e8193544c00040c781321e744cb8b9f1436287c3669440818335e43ce407780ee044205bc0db148902d62898a6e814f1e7404eca19132a30fc4cb8b9f2496072a04cc111001e004463887a1132e26744d088cd11d62bec4208a11143a11b46e3836b08f2080c2c38589027a2af2038c429167a01c2046c0ab001e31c43138a110f4226744ca8afb187e28542728429167a327c8d18cc3051a16dc169887081175484000407f801e31c43d08997173e06ac65f4077801e31c43ce8997173e28640d58b5880e3391403f403588da54dc01a404381b6284a01dc7a10063265c5cf808a8027018c88496e4801f0444512800f142201dc3ce400f944a004c57c800f0c7a2da40188a3280272894009803b00f6003c0ad80010dc218c429e951a807700ec2f88511008600ec57c800f0c621b845c1805b880614442f897c51dca2db438687290a7a1ac4357886307b20ffc09a8039047a08cc04e80288083214ca58870680271e744ca8b63133a2bec4cb8965173e2dcc01d85f10026003c31e804300825ba4885871d0c4e336c7d885bf2e92264c14588371bea5f7c482819d089a1a52021c00f0c7a1e744ce899515f62d8cb748aff00835b640188a308077004c82c800f002605ac57c879d132e26545cf8b6304b25f147d886b90e1a2864509858d195a0b547054013944a000401d97c1001e007c3cf899516c61d140098c2d15f25aba009c00f0c7a1e7c4ca8b63133a23dc00983a50061004e2f889e3139228a43fa9333002610a488595be8077289457c816b001e18f43ce899516c61f8c38682db00624fca011c4130c621bac0008bb10076199200dc713266d003e007802301ea0464086810f02f6187c5b4879d0282265c4ce899517ba2d8c61f8ee31b56006c2cf870d02fa01040a981b300863412020c00106660f8c1ec896328da1b9cb478fe12bfd008e5128023145e5b7c018cb690f3a371c4cb8995134201c45cf8b63108246bc7d8931708fe4a42011c79d132a2d8c30f899d15f64dfc4cb8bdd173e019c4d08841001e2844020802300b600c405c8071874a4d6a02dca4f06d60e94664805a80d72f744768b63187e010e59f861f15f6608c1698c6911b63a8c09880a70169003e007811115f201ac53f8043145d01ae512811114222be4007806b1425010e5208b690f3a371c4cb899513424d6c2ca804280d70dac3ce8dc7132e26544d0935b0b2a2e7c5b18841224e3b8c6d58cc901820f3a007c111144a003c3ce899516c601ac04c807101190266772859f0a62077a046c99717ba26545b1899d15f6278c51791cd26fe41c4092400f801e0442038c0411435003e0358531001e01c400281f70f3a265c4ca8bdd173e233403b8a7f0c3e019c1b588a30b12161c28283f70c8e5d8c1688b3f030e192a03bc9a1108226545b18997173e52fa007c1f7001d01c603585310a0a100c1a4406b82222844512879d132e26545b1899d15f6286c5cf91270046286200ac37f1745003e0e68a39145e1d14052400585c600061f2811100d627e41bd8001063a01c46384001822202dc03589f906f60c7400a863d18e231bc0b18ba3132e26744d0857d0b122e7c460898115f621048588aad1596214406288890002001474982eb030a0adc81f83d70276523c0b940058f0604a49c4866c80030c74000801500d627e405b8c6f132e2e7c8a5800f1439000603b96f500d627e40008c6f1822265c02e9179000901de18e807713f1003e3ca814f001e00f60a18198800301ac4fc837b062a31c463781631746265c4ce89a10b122e7c00089a915f621048588a29018a2144272899302523044046803d1bb101de00782f1146501ae1f28a25016e04444fc80770be20dec18e871318de02645b4806b17c22e8c4cb899d074e16542cb8b9f1182260457d8851159644b45568891223e19b46de833b227901ae1bd831d18de02645d18997133a26544d08b9f15f62d8c4208ff100d5031617e8255023a2b2a035c37b19921ecc389812500d6417c15b825280d7049482f806b0f060b34337847725a901de1f28a19144a0c744fc811100ee02de0078a1e80ef2da46b481490f3e265c5cf899516c61ecc03b40a18806134427a40258b3e0092003c7a3133e21e44ce883d132e2e7c0508013000e046c3e5803f823a04841ab4007932a2d8c2de8013000e02dc565899516c6267441e853315521f8c86a803e816f1e7c4cf88790b7e0422050c6d505661f2412e8efa800f1b4c2628d6b08f6001a016ccd30059022e72d87c70b0628fa03bd0b11d0e01b68d98aa921762b2a027c50b02c62af2026c19d004900c62df83ad0fc9003e18e800e80472e7c85c80ce801f0f94088808b001e27e46388745004600ac0278a12804701dc0078c7113f2022c0ec80230e8a00442f88a1d0062051c3c4879f132e2e7c55686b900da19e415f84a70cbe198420981d300525bfc0318508804701dc0ec808b001e20544fc801118e21f740268335028e1e241cd824d004e008c1b98a1d0a7e00640d2879f132e26544d08b9f187e2104670815d11ae0dec55681fb0d4603940c181611f5e0f441eb8a150ac20a041d7404d80ee0764045800f13f2))) (q (q (ReplayFast.packedGroup 6 0x4ae60c8000825330940004121882a000208ec2a10001046e9d3800082335584000410facde0002086c26d0001042e960800082134b0c0004107a2a20002082cbcb0001021e0438000810b02140004103800a070a080c30b000103f616b800080df001403740f9870e000207bc389000103d6181800081e7075c00040f1839e0002075c1d50001036e0e3800081870c9400040b380020104638800f00fe0b5c24b80c280ff0444020807f01de004463880b315363bfc067c1271ad502ce0008041002201fc0778c710e8a02ac1928001001e0b5c3cd80db132e29049b48a4280ff0444000804100223bfc0078c7105ae02740228a9b0f3a35ac74d89970afa0d945ee8a6b1bda4e42022c001001e0b5c9c982668083044451280010082003c16b804500a61d1403f8a9b0f3a26545b18043011601ec05483f52e1d02a600082d70c6202b461280b28117000429c80851ea2136c20996b880ff0004020800f05ae0114029874502d62a6c3ce899516c6010ca8996530152118a020c001001e0b5c0228053015601fc04585f101de1e6c4ca8b6300f6015c50e80411f61015e6e1800080831e6c4ce8afb0df20c7c1d483a70f36265c4d08841133a2bec5cf8995019e4d4c0208f6314a6015c5f040cf94765d1c745408b800201fc022800f0f36265403d8dc32ca501fe000800f05ae01140298a9b0f3a26545b1807f01161f8c38696af0c621dfc050408b8be22a6c3ce899516c6267457d8511001e0e7c0458a1d2e1e11b40a484ac8117000416b80bf22ae028203fc001001e0b5c022805315361e744d08841132a2d8c4cb8b9f02d6032403f8b6d0fc61c34045974715da505c9b6932910862872045c6e10c62033a03fca9b0f3a267c4a3899516c6265c5cf8a13074e0ea49a98a19033e4ed47f78ba310b209841e1829f1099014e000832503aa081404540419b720104049404582222894075805315361e744ca8b63133a2bec4cb80450e8a01fc0938ba31ad60984055808d01b62902075c0ef008902362dd808c81cb160c2c389e514820394073d81f12ba049203fca9b0f3e265c5cf800f00fe031c10f407f95361e7c4cb8bdd132a2d8c4ce8afb173e2f4c00780c714363d645098edb00ce287423b84a0808b1d14055804500fe28940008053041e011454d879b132a30fc0b5800f05ae039c5d1836527224e641ad8ebb163e55d434840e7800215f4a89810a808b014c07380451449039e000800f00a60b5c000820f010a05aca8982a100f641cc3c7833308924b7ca4381570bce12a46b0408d86fe02e2022ca9b011a011477f93b5143102363cd8997132a2d8c4ce8afb173e279452080e5147e4db44ae981f01ce03ac05c40538222023402980012f82030e3a280438156010a046c00100a60c943a280ab001e0b5c0468a750afa32b406d836522ea292a046c053011a1d1405580db01e102360008325001e0b5c8ba8365083a32b203fc0db01e2292a029c1110002003c03f97c1018e023402995a8811b000400780c71dfe5f042f88325011a100c29c91ab06ca00bc223908f020e14a472e82150186074454a84d30c25031e00082d7017e112402f83d905e9023677f91ab0f36265c5cf821f133a2bec5ee8f592b6a3294063407f81e6289402dc0450f36265c5cf808c808b003c0228001017e01fa022c0010f3626545b1800f017e0b5c022815507e22f2c1cf8bcd077a1f8c19881590e1a016a079c001064a003c16b917506ca4b040578eff235503c63cd8997132a2d8c4ce8afb173e290451f8e67270a4c245e7936d26fe1ffc075d7fd0325016e35683e30d4e016c291408daefe087a03fc2411d5218e496086e50a890116000879b132e2e7c0078365258202bc1e6400f801e0114058404b84920002022c00f15360444000804b061207545098001008a31c42c1800f061e32b43cd8365132e0c345b98262809702ac088804b00fe0004088804b143e286c366808c809704440228011009600040888eff011b5f040888045041631c203fc79b132e2e7c0228c71016e01fca22808c813b3bfc018c0310f35020604e879a80ef00048d593671a11011651280452f8e287a035c001090e0a8202dc5e900010116000800f061e2a6c0588af9144a011402d807700d619e461681d5040a2a7c5918a1d01020c34045812b059211140158f3280d71e6c5088a1514365da45098997133a265430f806a80ef0004be080b080b715b451240458002003c08880b115360c3c0758539008a19e40ea8205229e02041868b230d720d940bc80771805011600780eb01620444077853906421d143cd8a111426265c4ca8b9f0d1e2d8c8d79831080636ac35c805b0e1a102c2238789008a4ffc29540efaf820002075c111171a003c06480b081cb0c7c4f240cf8d5e1ac41ec83ff09aa54a2025c04b18c5032e4fb832313b9031e733813e818b000404282d90d4502662dd804e81271374082404b9dfe2f745cf87c91c160dac51786210095023654e8a4081130004298951322f2040c282407f944e329c517407d8b0601f203bc59f0ed9011629e80f92e2e10e2007c00f022100663478a44801f01fc03b8099001e31c4063879d132e26744ca89a1173e2bec61f88410032287c0b18089142242cc6e391af06d6031402289c7142a30cc71c8993167a18ac48440898002) (ReplayFast.packedGroup 6 0x15f42c48a4f14d627ac53a87f520e202e2016c0fd015e02fc085802d0269004e007800501fa00c429881391d2a02b48bc8505002618e40478241234a03d475d4031801e00c400280191e0600dc2be858714d627ac0738a74806f001400c82471e06003c07e8d6b17461ae41b28167256a3aec016d3990219004e06e80290472076a002c019000a004c638802d1dfe02c4067402d802631c434480370043137c2c1800f066a1e6c6568c5b132e0dfc1be8b73173e23ac90187c708fa008441a89051106472c1ee802c806f284c002c01318e2001401c81f7003200dc7ac80b12bde35ac4cb899517ba2e7c4b28a1b0b12161c3228067026606240c3898709ca155c34d8a52806f004c63880050072006400895ef016226744ca8d6b130230fc2c38589006e274c53c8a511c8a4cf40e48b3d157900de00c80b10c3e018c0214013832a07dc00c8745016200da002c00500820064af7899717ba004a020c795001e03f49dc8637007a054c8bc4005832a00e400c80051eb2010450d80b11ad6010c2be85311431010e3ce85ed132d01067ac8511007213c40fb80192bde02c44cb8d6b14362e7c3e4812317ba19140338edb026620d4277818911d900163a2803903ee006400780312bde02c44cb89951ad62f745cf8b630b0e16243e4800514fe44542dd933301c500166b585890b0e15f400283f70a0a14c40528a748073305c77f8049007100f6008803c80730064058803880770064058403983ee00de51280a5143500c607e80af017e042c1f880648033044400c8a130062010c220403198e2289400c80310f4e01f454d933d0071006600c800f010a14fc01b80c50a1e104c0854037803214fc04280310086003c07e8a9b0f3a143c4cb83f7173e1f241b2815f035a12da018c043003203bc01d8031001e03f4021806a806331c4022801901de00c402081a3031e1e6c4cb899d17ba23dc57d806d006e026a036c79b132e2e7c1c6804323562dcc8db8995187e2d8c26e8db918d21ecc0714045801e03f4021803100822a3452a879b2356265c4ce899506ca0df41bf8afb16c605643fa80b914f1010e018806f008a2a6c3d3899711d601d40158043024e1af436986d5174601b40228a1280eb011403787a7153631c403e86d5144a00e6018899716e626545b18b9f008217cc5098a152fbe16fc26e8038808b01bc0228019008201d403e86bd143a045c1cd407d8082287a037c0450d7200c4020800f01fa030c0a780eb0292055c08d866500ba0fdc20796450f3604ec4cb899d258a2dcc57d82ab2c1e13f2022c041043100e63d980968063003c020801900620114045806f153635ac3ce8997173e1f241b281270a7203f46388403007200bc223816f0c2a121407f814900520344079810080df0114007803101fa01ae9c98158808b02ac0078041003200c435c8039011602dc36986bd008a2a6c3ce899711d6049c5d182611426137c036404f8f3a26545b18098808b003c020801900621ae401c808b015603f406180eb02b205240ab811b06ca02dc33286bd081e591409d92c52656290a01ccc7102de100c29c80fd005e111c09786150c2203fc24084a502160524014803901a203cc118812d04f100c6018807f019200ee0938c8a8063032403f80410156305c05b4019808202ac027804500d601f4015803115361e9c01d8997173e23ac00c87cb0da61af436a8a1300db02ac64c811f00422144482886907a601ba018c031008a0272018c04500d6013c020879b0062265c4ca899f016a2e7c4758c3f128e0202035c04518e228940368c7100d6013c03d800f018603ac0ab812a80d701045128045009e063c0c68d5d034501160278041001e011454d879f132a01ac0488a19008201d43cf8995187e265c4758b9f010a003c07e857d1cb61f2c35c8365094e053425d80410f3e265c5cf8e5b0afa1f2c130899f128e26744c08a5506d2058c3e74091801e0104027804515361e7c4ca80a700d50206020800f066a15f40e58e5b184603b43e585a109ca045444182610ac611cc41a406b98e2289403d96530152287c0c68c3103450116042804f0082003c07e814f008a046409880db0d720244085808100d60f64066840d0931013e0208143001e032402780d3153602cc51281992d3e00ea059c04f153602ca036ca9b00d9034e0278a9b18e22894059c0c900db1e744ca8b63132e2e7c0208a19143e284c0cf81e1267a1ecc9a9806c809f0324027809d8082003c07e80c302b203ac0a4836502ae046c8d58cad0d72062c33286bd2c8a103c88c92c50275013e0208143001e032403f804f03320272027c07d008202ac512818d0b4a1e6c8028193016e32b40f08031074e0efc36a804e80ff0104638819480a718e41b040418222010400780b301de03f403f8053153631c43a280ab01a502ce03f800f01fa014c0208a9b01661012002c0050a0d00060cd800082db10d4000416b893a00020b4c3b90001059e2a3800082c30d8c000415fa72200020aecc2d0001056e13f800082b31fe40004157840a00020aac1af0001037606e800082a75a3c000414f861200020a6c2d9000105265778000822f045c000414588be00020a0c48f000104f6aff80008277613c000413985320002039c00500e504d60aa800082670014bb14131a7520002096d40f0001)) (q (ReplayFast.packedGroup 6 0x265c4758bd3003602c46388a1f01b24cf40b18a15106a220c00380130b421964536401d801e001400180210002042c37a801d028e1e240aa401d80360072000c00f0006001400c8247004e31c407e8161021a021c078801f000205fc028401f98e203f41ad835d048a0144019800a803b000c007810b0826047200dc00f000a000c07e93b9002b056c0a2850c802300140018019001e03f4008801b02c2021c011814122ee00a40798239004e09e410b80148037042c07b80228027001463894e91431001e00c800f066a27344e8857d01d90016088803b000a001c0098007000a1e744ce8afb1302265c4b28b9f001e0cd48c58a87151a1cd46b587c915924c7449793372f9d004e50e8137143d001e5128007000a1e744ca8b63133a26044cb8b9f143e03643d9801b009d001e002879d132a2d8c001800f0be6167c50f80131b4e001a009c63107b21bac29d92c50662114c21f4007821603f4082835b01fe5fd2002c013000a289450e879d132a2d8c0038997173e4d4c4ce8afb0c4e3ec423b83a9003d00160028003001e01ec02b400580261e74001801d000a289200fc8591552052c6b58e9b0b2a119a002c7450f3a26545b18997173e0014b87859f26a62874003899516c6267457d89970c4e1c7402640058f3a26545b18997173e2dcc001863d0b06481497e826126a63e3423e8005252100764cb8b9f16e6006400780fd003a48141b2826302c100763708631234a0192009c01d00262854512807b0f3a26545b18003001e5c3c2cf85b502561d9c31984b0803b004c3ce899f128e21e44ce8afb132e2e7c0018019001e284c010801f048e009c0158025003900ae29881390351009e01380f30211007e00c801f144a009650c80190f3a267c4d08841128e26545b18997173e2f4c01589c6804303ac33c816b067a1c0c043810e803b27744fb8a8714ea036401a40138006003c0ae80131426000c370815d0f3a26545b1800f015a04a400e8021144900762988139003a1422010c00f00f2286200ec04b01e606a2009c07b0151001e1d388d28007000c088400582262132001c00318e2001400c800f01fa001c0098eff1eb23c0c060879d1ad60d944cb899d0b062f744c08a13021a06b432281be8027001c0018c71000a006434480131e061e744cb899d133e2f745cf898115f621e400e8d6b0f92161c2c48583148a272c52089e506fa124c9068de9307a2b2c428843b155221a40b28072803b00844424013801e00143cd899717ba2e7c00987c906ca00540d68150802b03f40864013800a0064781879b134221044ca8c3f133a2bec41e8007000631c4009801513a627b453c8a512ebe4cf40b18e45167a450c55e885103d607a4448810305f1005600390948027003c00c80fd277200f431b86391726091c09040078006004477f80050032003c7ac80fd048e01dc50d4003800e000c7ac8eff000a006400780fd066a3c0c50d87a11ad63a6c6848997133a26542c3858906ca0df40d6896515f62d8c428810100ba00e44fb89dd150e06c4a9b8faf017621ec02380bc800f003c0018f591dfe001400c80fd1e061e844cb899516c6001c1238076800f3d6477f8a7f14ee3d5c0128cfe80071a240098007000600840c74003800e006400981bb0d120014781879d132e26744ca89a117ba23ac4c08c3f108200540d18e45000627dc53f884b151a0adc8388d2502c6086c8a18aca800730fc72284e516c6003c19a809f247616d473e8bbb074e025439b8003254623fc227801d0b0e03ea00ac013000a0064781879d132e2684420899f128e26545b18b9f17a6022401640078032004c0dd8005005e068c3cd899d11ee00540c78f03000e27dc9218a7e800f00640dd80050f36265c5b98b9f2fbe26545b19333000e4e1404940158026001400c879b132e2f744d08841133e251c4ca8b63173e2f4c2788f03005a17c400a8a7f1096187c3e4813f1ad500560098005003206ec01781a30f3626545b1800f0fea265c5e98b9f133e251c4d088411e0600b402f827b2216216400391cd270a00c400a884c800f27b40038a78806317c427889a11082267c43c899516c6267457d8997173e00640dd91cd270a338c82f803f010500be00c8013001e001407e879b132e26544cf89a117a62e7c5b1894710823c0c01680a1080603e411c805301be01940178ad101ad00b600c81bb031a2894015c17126da1c1c5f293330549004e34480050032004c018802d005601043cd8021132e26544e58a4113ca28ec8e680370145010600c8005149627dc53f89dd0196296c2c18b871a4e1e8430f8409080201a40308997133a26540dc8bdd107a2bec61f86451ff2491459e80e1155100b600780c7005900c60098689000a0064781879d132e26744ca8afb16c600c401b8d6b174609840108a4b011a290201bc0e51c9500c600780bf005a028407c8239026900b600280191e061e744cb8b9f002600b452589f714fe277453a81910c3e60049a980d524d500b602d80138e8a003c00c80051e061e744cb899d132a2e7c41e88f715f62d8c61f8013005a00c42f880370b0e01049998125270a444c5284041803227dc4ee807114b500e62dd80b88063001400c8f030f3a265c4cf8947132a2d8c4ce8afb11d6003c0188d6b17460e741b2816914fe016453a403197ba) (q (ReplayFast.packedGroup 3 0x31c41b28cbe8003000c0078015000e003c0028011003257bc4cb8b9f003631c400180fd00260584000808701d6005c1d983b1160e51442ea800b001a0024219860b026a00a420984cd02da185c58794f28017021c025813d0016041a00bc011003a003c002801b00060064af78997173e004c000801f18e202c44ce80d901d603f40b08087132a30fc4c0896517a60d6c1ae8225034203a400b84e5193e391450f80550b664cf45658aa904f600849438029082605b435c81c880433a3c025401794aa294c00b8756803f00644ea89d715722732009c3650f921ae40aa4007800a004400c801d2bde267c4a38995187e) (ReplayFast.packedGroup 1 0xf940888001001e00146388003003203f4af7899716e6001c0b0805d2406284a003c005003257bc4cb8b9f0002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441008 : (runProg 6 (evenMask 217) (s2441008,get4 s2441008 0) p2441008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h44 h51 h52 h58 h59 h61 h64 h91 h100 h105 h110 h115 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u36 := (R (R (R Z4065 u27 27) u91 91) u100 100)
  have good : Claims4 f s2441008 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3258 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z973 u52 52),Z4054,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1701,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z459,Z3445,Z459,Z459⟩,⟨(R u7 Z1118 7),Z4158,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1935 70),(R Z2695 u115 115)⟩,⟨⟨Z618,Z3665,Z618,Z618⟩,Z1307,(R (R Z2143 u44 44) u58 58),Z2800⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3829,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1499,Z2334,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z3313 u96 96),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1002,(R (R Z4074 u27 27) u91 91),Z1002,Z1002⟩,(R u36 Z1748 36),(R u57 Z2493 57)⟩,⟨⟨Z507,Z3510,Z507,Z507⟩,(R u71 Z1155 71),(R u7 Z1977 7),Z2730⟩,⟨⟨(R u6 Z651 6),Z3721,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1394 32),Z2203,(R u51 Z2819 51)⟩,⟨⟨(R u65 Z830 65),Z3864,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1536 32),Z2383,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3339,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1048,Z4116,Z1048,Z1048⟩,(R (R (R u36 Z1824 36) u44 44) u52 52),Z2560⟩,⟨⟨(R Z553 u44 44),Z3564,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1202,Z2019,Z2757⟩,⟨⟨(R u7 Z700 7),Z3759,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1451 u61 61),Z2265,(R Z2857 u115 115)⟩,⟨⟨(R Z868 u2 2),Z3886,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u32 Z1589 32),Z2404,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z425,Z3388,Z425,Z425⟩,⟨(R u6 Z1077 6),Z4135,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1890,(R Z2589 u122 122)⟩,⟨⟨Z576,Z3616,Z576,Z576⟩,(R Z1263 u91 91),(R u57 Z2072 57),Z2780⟩,⟨⟨Z739,Z3791,Z739,Z739⟩,(R Z1479 u125 125),Z2294,Z2890⟩,⟨⟨(R Z897 u66 66),(R (R Z4033 u27 27) u91 91),(R Z897 u66 66),(R Z897 u66 66)⟩,(R u1 Z1653 1),Z2425,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3263 u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,Z4059,Z981,Z981⟩,Z1710,Z2469⟩,⟨⟨(R Z468 u66 66),Z3470,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1126 7),Z4162,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1947 70),Z2700⟩,⟨⟨(R Z627 u69 69),Z3690,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1319 u122 122),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2804⟩,⟨⟨(R u1 Z800 1),Z3835,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1513,Z2339,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3317,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1019,Z4080,Z1019,Z1019⟩,(R u51 (R u36 Z1754 36) 51),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3519,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1164,(R u71 Z1993 71),Z2738⟩,⟨⟨(R u70 Z664 70),Z3735,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1417,(R Z2218 u105 105),(R u51 Z2824 51)⟩,⟨⟨(R u65 Z837 65),Z3874,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1544 32),Z2387,Z3085⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3353,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1055 u69 69),Z4121,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1866,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z559,Z3570,Z559,Z559⟩,Z1216,(R u36 Z2028 36),Z2761⟩,⟨⟨(R u7 Z706 7),Z3763,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1456,(R Z2273 u100 100),Z2863⟩,⟨⟨Z875,Z4018,Z875,Z875⟩,(R u32 Z1599 32),Z2411,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z434,Z3415,Z434,Z434⟩,⟨(R u70 Z1091 70),Z4139,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1901 u69 69),(R u51 Z2606 51)⟩,⟨⟨Z580,Z3623,Z580,Z580⟩,Z1277,(R u57 Z2080 57),Z2784⟩,⟨⟨(R u32 Z749 32),Z3806,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1483 32),(R Z2301 u61 61),Z2897⟩,⟨⟨(R u51 Z905 51),Z4039,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u65 Z1670 65),Z2431,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3295,Z141,Z141⟩,⟨Z988,(R (R Z4063 u27 27) u91 91),Z988,Z988⟩,Z1727,(R Z2482 u110 110)⟩,⟨⟨(R Z473 u66 66),Z3491,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1139 71),Z4166,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1962 7),Z2707⟩,⟨⟨(R u6 Z635 6),Z3707,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1386 32),Z2170,Z2808⟩,⟨⟨(R u1 Z808 1),Z3841,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1525,Z2343,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3321,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1032,Z4085,Z1032,Z1032⟩,(R (R (R Z1795 u67 67) u100 100) u115 115),(R u121 Z2519 121)⟩,⟨⟨Z532,Z3531,Z532,Z532⟩,(R u32 Z1174 32),(R u71 Z2000 71),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3746,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1424 u91 91) u96 96),Z2250,Z2836⟩,⟨⟨Z849,Z3878,Z849,Z849⟩,Z1575,Z2392,Z3095⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3375,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1063 6),Z4125,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1876 u5 5),Z2573⟩,⟨⟨Z565,Z3594,Z565,Z565⟩,(R u57 Z1234 57),Z2045,Z2766⟩,⟨⟨(R u71 Z721 71),Z3778,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1462,Z2277,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z882,Z4024,Z882,Z882⟩,(R (R u32 Z1610 32) u64 64),Z2415,Z3199⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3427,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1099 70),Z4144,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1914 6),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z599,Z3652,Z599,Z599⟩,(R Z1294 u58 58),Z2117,Z2788⟩,⟨⟨(R u32 Z758 32),Z3816,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1488,(R (R (R Z2325 u105 105) u110 110) u125 125),Z2903⟩,⟨⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z4044,(R (R (R Z948 u67 67) u91 91) u115 115),(R (R (R Z948 u67 67) u91 91) u115 115)⟩,(R u65 Z1682 65),Z2435,Z3244⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3302,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z998,(R (R Z4069 u27 27) u91 91),Z998,Z998⟩,(R (R Z1743 u66 66) u100 100),Z2486⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3501,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u71 Z1148 71),(R u7 Z1971 7),(R Z2724 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3713,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1390,(R (R Z2195 u44 44) u59 59),Z2814⟩,⟨⟨(R u65 Z821 65),Z3860,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1530 u96 96),Z2351,Z3052⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3331,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1039,Z4089,Z1039,Z1039⟩,(R u36 Z1806 36),(R u121 Z2532 121)⟩,⟨⟨(R Z549 u44 44),Z3547,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1186 u8 8),Z2005,Z2753⟩,⟨⟨(R u7 Z691 7),Z3754,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1431,Z2256,Z2847⟩,⟨⟨Z858,Z3882,Z858,Z858⟩,(R (R Z1583 u91 91) u96 96),Z2396,(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3382,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1071 6),Z4130,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1883,Z2580⟩,⟨⟨Z569,Z3610,Z569,Z569⟩,(R u121 Z1251 121),(R (R Z2062 u72 72) u100 100),Z2771⟩,⟨⟨(R u71 Z729 71),Z3784,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1471,Z2283,Z2886⟩,⟨⟨(R Z892 u66 66),Z4029,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1640,Z2420,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z451,Z3437,Z451,Z451⟩,⟨Z1105,Z4149,Z1105,Z1105⟩,(R u6 Z1921 6),Z2686⟩,⟨⟨Z610,Z3658,Z610,Z610⟩,Z1300,(R (R Z2138 u44 44) u58 58),Z2793⟩,⟨⟨Z778,Z3824,Z778,Z778⟩,(R u32 Z1493 32),Z2330,Z2908⟩,⟨⟨Z952,(R (R Z4048 u27 27) u91 91),Z952,Z952⟩,(R u36 Z1695 36),Z2450,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3259 u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z975 u52 52),Z4055,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u36 Z1704 36),Z2466⟩,⟨⟨Z460,Z3446,Z460,Z460⟩,⟨(R u7 Z1120 7),Z4159,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1938 70),(R (R Z2696 u100 100) u115 115)⟩,⟨⟨Z619,Z3668,Z619,Z619⟩,Z1312,Z2158,Z2801⟩,⟨⟨Z792,Z3830,Z792,Z792⟩,Z1500,Z2335,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3314 u96 96),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,(R (R Z4075 u27 27) u91 91),Z1003,Z1003⟩,(R u51 (R u36 Z1749 36) 51),(R u57 Z2496 57)⟩,⟨⟨Z513,Z3512,Z513,Z513⟩,(R u71 Z1156 71),(R u7 Z1978 7),Z2732⟩,⟨⟨(R u6 Z653 6),Z3722,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1395,Z2214,Z2820⟩,⟨⟨(R u65 Z832 65),Z3866,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1537 32),Z2384,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3341,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1051 u69 69),Z4118,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R (R u36 Z1825 36) u44 44) u52 52),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z554,Z3566,Z554,Z554⟩,(R (R Z1210 u72 72) u96 96),(R u36 Z2022 36),Z2758⟩,⟨⟨(R u7 Z701 7),Z3760,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1452 u61 61),Z2268,(R Z2858 u115 115)⟩,⟨⟨(R Z870 u2 2),Z4015,(R Z870 u2 2),(R Z870 u2 2)⟩,(R u32 Z1590 32),Z2406,Z3158⟩⟩,⟨⟨⟨Z428,Z3390,Z428,Z428⟩,⟨Z1079,Z4136,Z1079,Z1079⟩,Z1892,(R Z2591 u122 122)⟩,⟨⟨Z577,Z3617,Z577,Z577⟩,Z1269,(R u57 Z2074 57),Z2781⟩,⟨⟨(R u32 Z742 32),Z3801,(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1480 u125 125),(R Z2297 u61 61),Z2891⟩,⟨⟨Z898,Z4034,Z898,Z898⟩,(R u1 Z1656 1),Z2427,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3291,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,Z4060,Z984,Z984⟩,(R Z1718 u2 2),Z2470⟩,⟨⟨(R Z469 u66 66),Z3472,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1127 7),Z4163,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1950 70),Z2703⟩,⟨⟨(R Z628 u69 69),Z3696,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1320 u122 122),(R (R Z2167 u105 105) u122 122),Z2805⟩,⟨⟨(R u1 Z802 1),Z3837,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1514,Z2340,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3318,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1022,Z4081,Z1022,Z1022⟩,(R u51 Z1760 51),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z527,Z3521,Z527,Z527⟩,(R u32 Z1168 32),(R u71 Z1994 71),Z2742⟩,⟨⟨(R u70 Z667 70),Z3737,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,(R Z2219 u105 105),Z2830⟩,⟨⟨Z840,Z3875,Z840,Z840⟩,Z1549,Z2388,Z3086⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3355,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1056 u69 69),Z4122,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1869,Z2568⟩,⟨⟨Z560,Z3589,Z560,Z560⟩,(R u57 Z1223 57),(R Z2035 u8 8),Z2762⟩,⟨⟨(R u71 Z714 71),Z3764,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1457,(R Z2274 u100 100),Z2869⟩,⟨⟨Z876,Z4021,Z876,Z876⟩,(R u32 Z1601 32),Z2412,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z437,Z3417,Z437,Z437⟩,⟨(R u70 Z1093 70),Z4140,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1905,(R u51 Z2613 51)⟩,⟨⟨Z590,Z3627,Z590,Z590⟩,(R Z1291 u58 58),(R u57 Z2081 57),Z2785⟩,⟨⟨(R u32 Z751 32),Z3810,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1485 32),(R Z2302 u61 61),Z2898⟩,⟨⟨(R u51 Z911 51),Z4040,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u65 Z1673 65),Z2432,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3296,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z992,(R (R Z4066 u27 27) u91 91),Z992,Z992⟩,Z1736,(R Z2483 u110 110)⟩,⟨⟨Z474,Z3495,Z474,Z474⟩,⟨(R u71 Z1142 71),Z4167,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1965 7),Z2713⟩,⟨⟨(R u6 Z638 6),Z3708,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1387 32),(R (R Z2191 u44 44) u59 59),(R u51 Z2811 51)⟩,⟨⟨(R u1 Z809 1),Z3854,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1526,Z2345,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3323,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z4086,Z1034,Z1034⟩,(R (R (R Z1796 u67 67) u100 100) u115 115),(R u121 Z2522 121)⟩,⟨⟨Z535,Z3534,Z535,Z535⟩,Z1176,(R u71 Z2002 71),(R Z2750 u125 125)⟩,⟨⟨(R Z682 u110 110),Z3749,(R Z682 u110 110),(R Z682 u110 110)⟩,(R (R Z1426 u91 91) u96 96),Z2252,Z2840⟩,⟨⟨Z850,Z3879,Z850,Z850⟩,Z1576,Z2393,Z3096⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3376,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1065 6),Z4127,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1879,Z2574⟩,⟨⟨Z566,Z3596,Z566,Z566⟩,(R u57 Z1235 57),Z2051,Z2767⟩,⟨⟨(R u71 Z723 71),Z3780,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1465,Z2278,(R Z2883 u64 64)⟩,⟨⟨Z884,Z4025,Z884,Z884⟩,(R (R u32 Z1611 32) u64 64),Z2416,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3432,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1100 70),Z4145,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1915 6),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R Z601 u5 5),Z3653,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1295 u58 58),Z2122,Z2790⟩,⟨⟨(R Z761 u8 8),Z3817,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1490,(R (R Z2326 u110 110) u125 125),Z2904⟩,⟨⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z4045,(R (R (R Z949 u67 67) u91 91) u115 115),(R (R (R Z949 u67 67) u91 91) u115 115)⟩,(R u65 Z1685 65),Z2437,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3304,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z999,(R (R Z4070 u27 27) u91 91),Z999,Z999⟩,(R Z1744 u66 66),(R Z2487 u110 110)⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3505,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R u71 Z1150 71),(R u7 Z1973 7),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z647 6),Z3716,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1391,(R Z2196 u59 59),Z2815⟩,⟨⟨(R u65 Z824 65),Z3861,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1531 u96 96),Z2353,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z368,Z3333,Z368,Z368⟩,⟨Z1041,Z4113,Z1041,Z1041⟩,(R u36 Z1812 36),(R Z2537 u115 115)⟩,⟨⟨(R Z550 u44 44),Z3550,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1190,Z2011,Z2754⟩,⟨⟨(R u7 Z694 7),Z3756,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1434,Z2259,(R Z2853 u115 115)⟩,⟨⟨Z860,Z3883,Z860,Z860⟩,(R Z1584 u96 96),Z2398,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3384,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1073 6),Z4131,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1884,Z2583⟩,⟨⟨Z571,Z3613,Z571,Z571⟩,(R u121 Z1252 121),(R (R Z2063 u72 72) u100 100),Z2776⟩,⟨⟨(R u71 Z730 71),Z3786,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1476 u125 125),Z2285,Z2887⟩,⟨⟨(R Z894 u66 66),Z4030,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u1 Z1644 1),Z2421,(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨Z453,Z3439,Z453,Z453⟩,⟨Z1110,Z4150,Z1110,Z1110⟩,(R u6 Z1923 6),Z2688⟩,⟨⟨Z612,Z3660,Z612,Z612⟩,Z1301,(R (R Z2140 u44 44) u58 58),Z2794⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3826,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R u32 Z1494 32),Z2331,Z2909⟩,⟨⟨Z954,Z4049,Z954,Z954⟩,(R u36 Z1696 36),(R (R Z2456 u44 44) u64 64),Z3255⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3260 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z976 u52 52),Z4056,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u36 Z1705 36),Z2467⟩,⟨⟨Z463,Z3456,Z463,Z463⟩,⟨(R u7 Z1122 7),Z4160,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1941 70),(R (R Z2697 u100 100) u115 115)⟩,⟨⟨Z622,Z3670,Z622,Z622⟩,(R Z1317 u122 122),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2802⟩,⟨⟨(R u1 Z795 1),Z3831,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1506,Z2336,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3315 u96 96),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,(R (R Z4076 u27 27) u91 91),Z1004,Z1004⟩,(R u36 Z1751 36),(R u57 Z2497 57)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3515,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1158,(R u71 Z1988 71),Z2733⟩,⟨⟨Z656,Z3724,Z656,Z656⟩,Z1415,Z2215,Z2821⟩,⟨⟨(R u65 Z834 65),Z3868,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1538 32),Z2385,Z3083⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3351,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1053 u69 69),Z4119,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1852,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z556,Z3568,Z556,Z556⟩,(R (R Z1213 u72 72) u96 96),(R u36 Z2023 36),Z2759⟩,⟨⟨(R u7 Z703 7),Z3761,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1453 u61 61),(R Z2270 u100 100),Z2859⟩,⟨⟨Z872,Z4016,Z872,Z872⟩,(R u32 Z1593 32),Z2409,Z3178⟩⟩,⟨⟨⟨Z431,Z3412,Z431,Z431⟩,⟨(R u70 Z1086 70),Z4137,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1895,(R Z2592 u122 122)⟩,⟨⟨Z578,Z3619,Z578,Z578⟩,Z1274,(R u57 Z2076 57),Z2782⟩,⟨⟨(R u32 Z745 32),Z3803,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1481,(R Z2299 u61 61),Z2892⟩,⟨⟨Z899,Z4037,Z899,Z899⟩,(R u1 Z1659 1),Z2429,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3292,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z986,Z4061,Z986,Z986⟩,Z1724,Z2471⟩,⟨⟨(R Z471 u66 66),Z3483,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1129 7),Z4164,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1952 u110 110),Z2704⟩,⟨⟨(R Z632 u69 69),Z3697,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1321 u122 122),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2806⟩,⟨⟨(R u1 Z804 1),Z3839,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,Z2341,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3319,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1025 u5 5),Z4082,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u51 Z1763 51),(R u57 Z2505 57)⟩,⟨⟨Z529,Z3522,Z529,Z529⟩,Z1170,(R u71 Z1997 71),Z2745⟩,⟨⟨(R u70 Z670 70),Z3739,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1422 u91 91) u96 96),(R Z2220 u105 105),Z2834⟩,⟨⟨Z845,Z3876,Z845,Z845⟩,Z1550,Z2389,Z3087⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3372,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1057,Z4123,Z1057,Z1057⟩,(R Z1874 u5 5),Z2570⟩,⟨⟨Z562,Z3591,Z562,Z562⟩,(R u57 Z1225 57),Z2039,Z2764⟩,⟨⟨(R u71 Z717 71),Z3775,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1459,(R Z2275 u100 100),Z2875⟩,⟨⟨Z878,Z4022,Z878,Z878⟩,(R u32 Z1604 32),Z2413,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨Z440,Z3418,Z440,Z440⟩,⟨(R u70 Z1095 70),Z4142,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1909 6),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z592,Z3629,Z592,Z592⟩,(R Z1292 u58 58),(R u57 Z2083 57),Z2786⟩,⟨⟨Z752,Z3811,Z752,Z752⟩,Z1486,Z2317,Z2899⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4041,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u65 Z1676 65),Z2433,Z3242⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3298,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z993,(R (R Z4067 u27 27) u91 91),Z993,Z993⟩,(R (R Z1741 u66 66) u100 100),(R Z2484 u110 110)⟩,⟨⟨Z478,Z3498,Z478,Z478⟩,(R u71 Z1144 71),(R u7 Z1967 7),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z641 6),Z3710,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1388 32),(R (R Z2193 u44 44) u59 59),(R u51 Z2812 51)⟩,⟨⟨(R u1 Z811 1),Z3858,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1528 u96 96),Z2346,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3325,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z4087,Z1035,Z1035⟩,(R (R (R Z1797 u67 67) u100 100) u115 115),(R u121 Z2523 121)⟩,⟨⟨Z538,Z3545,Z538,Z538⟩,(R u32 Z1178 32),(R u71 Z2003 71),(R Z2751 u125 125)⟩,⟨⟨Z686,Z3750,Z686,Z686⟩,Z1428,Z2253,Z2841⟩,⟨⟨Z854,Z3880,Z854,Z854⟩,(R (R Z1581 u91 91) u96 96),Z2394,Z3097⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3378,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1067 6),Z4128,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1880,Z2577⟩,⟨⟨Z567,Z3602,Z567,Z567⟩,(R Z1237 u27 27),(R (R Z2059 u72 72) u100 100),Z2768⟩,⟨⟨(R u71 Z726 71),Z3782,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1466,Z2280,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z886,Z4027,Z886,Z886⟩,(R (R u32 Z1612 32) u64 64),Z2418,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z448,Z3433,Z448,Z448⟩,⟨(R u70 Z1102 70),Z4146,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1918 6),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R Z602 u5 5),Z3654,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1296,Z2124,Z2791⟩,⟨⟨Z769,Z3818,Z769,Z769⟩,Z1491,(R (R (R Z2327 u105 105) u110 110) u125 125),Z2906⟩,⟨⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z4046,(R (R (R Z950 u67 67) u91 91) u115 115),(R (R (R Z950 u67 67) u91 91) u115 115)⟩,(R Z1687 u105 105),Z2439,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3307,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1000,(R (R Z4072 u27 27) u91 91),Z1000,Z1000⟩,(R (R Z1745 u66 66) u100 100),Z2488⟩,⟨⟨Z501,Z3508,Z501,Z501⟩,(R u71 Z1152 71),(R u7 Z1974 7),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z648 6),Z3718,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1392 32),Z2201,(R u51 Z2817 51)⟩,⟨⟨(R u65 Z826 65),Z3862,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1533 u96 96),Z2355,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3335,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1043,Z4114,Z1043,Z1043⟩,(R (R (R u36 Z1820 36) u44 44) u52 52),Z2541⟩,⟨⟨(R Z551 u44 44),Z3557,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1193,(R u36 Z2016 36),Z2755⟩,⟨⟨(R u7 Z695 7),Z3757,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1440,Z2261,(R Z2854 u115 115)⟩,⟨⟨Z863,Z3884,Z863,Z863⟩,(R (R Z1585 u91 91) u96 96),Z2399,(R Z3101 u122 122)⟩⟩,⟨⟨⟨Z421,Z3385,Z421,Z421⟩,⟨(R u6 Z1074 6),Z4132,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1886,Z2586⟩,⟨⟨Z574,Z3614,Z574,Z574⟩,(R u121 Z1260 121),(R u57 Z2067 57),Z2777⟩,⟨⟨(R u71 Z732 71),Z3787,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1477 u125 125),Z2287,Z2888⟩,⟨⟨(R Z895 u66 66),Z4031,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u1 Z1647 1),Z2422,Z3211⟩⟩,⟨⟨⟨Z454,Z3441,Z454,Z454⟩,⟨(R u7 Z1113 7),Z4151,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1924 6),Z2691⟩,⟨⟨Z613,Z3661,Z613,Z613⟩,Z1303,(R (R Z2141 u44 44) u58 58),Z2796⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3827,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R u32 Z1496 32),Z2332,Z2910⟩,⟨⟨Z956,Z4052,Z956,Z956⟩,Z1698,(R (R Z2458 u44 44) u64 64),Z3256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z3261 u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z977 u52 52),Z4058,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u36 Z1707 36),Z2468⟩,⟨⟨Z466,Z3469,Z466,Z466⟩,⟨(R u7 Z1124 7),Z4161,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1944 70),(R (R Z2698 u100 100) u115 115)⟩,⟨⟨Z625,Z3689,Z625,Z625⟩,(R Z1318 u122 122),(R (R Z2165 u105 105) u110 110),Z2803⟩,⟨⟨(R u1 Z798 1),Z3833,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,Z2337,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3316 u96 96),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1013,Z4079,Z1013,Z1013⟩,(R u51 (R u36 Z1752 36) 51),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3517,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1163,(R u71 Z1991 71),Z2736⟩,⟨⟨(R u70 Z661 70),Z3733,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1416,(R Z2217 u105 105),(R u51 Z2823 51)⟩,⟨⟨(R u65 Z835 65),Z3873,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1543 32),Z2386,Z3084⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3352,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1054 u69 69),Z4120,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1860,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z557,Z3569,Z557,Z557⟩,(R (R Z1215 u72 72) u96 96),Z2025,Z2760⟩,⟨⟨(R u7 Z704 7),Z3762,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1454 u61 61),(R Z2271 u100 100),Z2862⟩,⟨⟨Z873,(R (R Z4017 u27 27) u91 91),Z873,Z873⟩,(R u32 Z1595 32),Z2410,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z433,Z3413,Z433,Z433⟩,⟨(R u70 Z1089 70),Z4138,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1900 u69 69),(R Z2593 u122 122)⟩,⟨⟨Z579,Z3620,Z579,Z579⟩,Z1275,(R u57 Z2078 57),Z2783⟩,⟨⟨Z746,Z3805,Z746,Z746⟩,(R u32 Z1482 32),(R Z2300 u61 61),Z2896⟩,⟨⟨(R u51 Z902 51),Z4038,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1661,Z2430,(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3293,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z987,Z4062,Z987,Z987⟩,Z1725,Z2480⟩,⟨⟨(R Z472 u66 66),Z3488,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1130 7),Z4165,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1958,Z2706⟩,⟨⟨Z633,Z3703,Z633,Z633⟩,Z1375,(R (R Z2169 u110 110) u122 122),(R u51 Z2807 51)⟩,⟨⟨(R u1 Z806 1),Z3840,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1517,Z2342,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3320,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1027 u5 5),Z4083,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1783,(R u57 Z2506 57)⟩,⟨⟨Z530,Z3524,Z530,Z530⟩,(R u32 Z1172 32),(R u71 Z1999 71),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z673 70),Z3743,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1423 u91 91) u96 96),(R Z2222 u105 105),Z2835⟩,⟨⟨Z847,Z3877,Z847,Z847⟩,(R Z1560 u27 27),Z2390,Z3088⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3373,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1060 6),Z4124,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1875 u5 5),Z2571⟩,⟨⟨Z563,Z3593,Z563,Z563⟩,(R u57 Z1226 57),Z2040,Z2765⟩,⟨⟨(R u71 Z720 71),Z3776,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1460,Z2276,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z880,Z4023,Z880,Z880⟩,(R (R u32 Z1609 32) u64 64),Z2414,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3424,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1097 70),Z4143,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1912 6),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z596,Z3632,Z596,Z596⟩,(R Z1293 u58 58),Z2086,Z2787⟩,⟨⟨(R u32 Z755 32),Z3813,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1487,(R (R (R Z2323 u105 105) u110 110) u125 125),Z2902⟩,⟨⟨Z925,Z4043,Z925,Z925⟩,(R u65 Z1679 65),Z2434,Z3243⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3301,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z995,(R (R Z4068 u27 27) u91 91),Z995,Z995⟩,(R (R Z1742 u66 66) u100 100),(R Z2485 u110 110)⟩,⟨⟨Z481,Z3500,Z481,Z481⟩,(R u71 Z1146 71),(R u7 Z1968 7),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z642 6),Z3712,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1389,(R (R Z2194 u44 44) u59 59),(R u51 Z2813 51)⟩,⟨⟨Z814,Z3859,Z814,Z814⟩,(R Z1529 u96 96),Z2348,(R (R Z3050 u91 91) u115 115)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3328,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z4088,Z1037,Z1037⟩,(R u36 Z1800 36),(R u121 Z2531 121)⟩,⟨⟨Z548,Z3546,Z548,Z548⟩,(R u32 Z1181 32),(R u71 Z2004 71),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z688 7),Z3752,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1430,Z2255,Z2846⟩,⟨⟨Z856,Z3881,Z856,Z856⟩,(R (R Z1582 u91 91) u96 96),Z2395,Z3098⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3380,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1069 6),Z4129,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1881,Z2579⟩,⟨⟨Z568,Z3606,Z568,Z568⟩,(R u121 Z1249 121),(R (R Z2060 u72 72) u100 100),Z2770⟩,⟨⟨(R u71 Z727 71),Z3783,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1468,Z2281,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z889,Z4028,Z889,Z889⟩,(R (R u32 Z1613 32) u64 64),Z2419,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z450,Z3434,Z450,Z450⟩,⟨(R u70 Z1103 70),Z4148,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1920 6),Z2684⟩,⟨⟨Z609,Z3656,Z609,Z609⟩,Z1298,Z2126,Z2792⟩,⟨⟨Z772,Z3823,Z772,Z772⟩,(R u32 Z1492 32),(R (R Z2328 u105 105) u125 125),Z2907⟩,⟨⟨Z951,Z4047,Z951,Z951⟩,Z1693,Z2444,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R Z3312 u96 96),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1001,(R (R Z4073 u27 27) u91 91),Z1001,Z1001⟩,Z1746,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z504,Z3509,Z504,Z504⟩,(R u71 Z1153 71),(R u7 Z1976 7),Z2729⟩,⟨⟨(R u6 Z650 6),Z3719,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1393 32),Z2202,(R u51 Z2818 51)⟩,⟨⟨(R u65 Z828 65),Z3863,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1534,Z2382,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3337,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1045,Z4115,Z1045,Z1045⟩,(R (R (R u36 Z1823 36) u44 44) u52 52),Z2548⟩,⟨⟨(R Z552 u44 44),Z3563,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1196,(R u36 Z2017 36),Z2756⟩,⟨⟨(R u7 Z697 7),Z3758,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1450 u61 61),Z2262,(R Z2855 u115 115)⟩,⟨⟨(R Z866 u2 2),Z3885,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u32 Z1588 32),Z2401,(R Z3102 u122 122)⟩⟩,⟨⟨⟨Z424,Z3386,Z424,Z424⟩,⟨(R u6 Z1076 6),Z4133,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1889,(R Z2588 u122 122)⟩,⟨⟨Z575,Z3615,Z575,Z575⟩,(R u121 Z1261 121),(R u57 Z2070 57),Z2778⟩,⟨⟨Z735,Z3789,Z735,Z735⟩,(R Z1478 u125 125),Z2289,Z2889⟩,⟨⟨(R Z896 u66 66),Z4032,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u1 Z1650 1),Z2424,Z3231⟩⟩,⟨⟨⟨Z457,Z3443,Z457,Z457⟩,⟨(R u7 Z1116 7),Z4152,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1925 6),(R (R Z2694 u100 100) u115 115)⟩,⟨⟨Z616,Z3663,Z616,Z616⟩,Z1306,(R Z2142 u58 58),Z2797⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3828,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R u32 Z1497 32),Z2333,Z2911⟩,⟨⟨Z963,Z4053,Z963,Z963⟩,Z1699,(R (R Z2460 u44 44) u64 64),Z3257⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441008 ok2441008)
