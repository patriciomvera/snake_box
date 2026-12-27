import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2457882 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15504007363) (lf 155653) (lf 155653)) (node (lf 10805829789) (lf 3178785) (lf 10805829789) (lf 10805829789)) (node (lf 34638710399003) (lf 15033171985) (lf 34638710399003) (lf 34638710399003)) (lf 16040714439)) (node (node (lf 918828892453732484) (lf 128108474212521) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 127004935774371) (lf 3342661) (lf 127004935774371) (lf 127004935774371)) (node (lf 17114325167) (lf 116561655005256) (lf 17114325167) (lf 17114325167)) (lf 1540282755446358086)) (node (node (lf 117110136283283) (lf 69826438291535) (lf 117110136283283) (lf 117110136283283)) (node (lf 90673421238059478307651620) (lf 3424615) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 117111747322053) (lf 8191345281055680184474)) (node (node (lf 120407194837147) (lf 69826438225983) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339638579237) (lf 15033171973) (lf 31339638579237) (lf 31339638579237)) (lf 1663051) (lf 123710025195727))) (node (node (node (lf 1597587) (lf 128108474425541) (lf 1597587) (lf 1597587)) (node (lf 6644097059) (lf 3260711) (lf 6644097059) (lf 6644097059)) (node (lf 103916399583387) (lf 102264782405656) (lf 103916399583387) (lf 103916399583387)) (lf 8265082710607389065360)) (node (node (lf 1433759) (lf 13355938164705535475754) (lf 1433759) (lf 1433759)) (node (lf 10920688686960707141640) (lf 3342667) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12685090977) (lf 16644735060) (lf 12685090977) (lf 12685090977)) (lf 972895731106496662)) (node (node (lf 118207768879251) (lf 140203773485231) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449485359) (lf 3359091) (lf 7449485359) (lf 7449485359)) (lf 56630151012419) (lf 68725987057749)) (node (node (lf 6241361947) (lf 3219847) (lf 6241361947) (lf 6241361947)) (node (lf 103916265447573) (lf 1105937) (lf 103916265447573) (lf 103916265447573)) (lf 129207314800843) (lf 8265145767599913156766))) (node (node (node (lf 581639) (lf 1612349146651181094) (lf 581639) (lf 581639)) (node (lf 55528088969251) (lf 3178801) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723570810925) (lf 117659019165736) (lf 68723570810925) (lf 68723570810925)) (lf 14698602707)) (node (node (lf 3422724115) (lf 68726792478821) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034123400) (lf 3490133) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6644359235) (lf 138553095848026) (lf 6644359235) (lf 6644359235)) (lf 136903762026697)) (node (node (lf 18143619751945) (lf 1071986469257216176) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040452263) (lf 3539325) (lf 16040452263) (lf 16040452263)) (lf 8486430125394151096454) (lf 139103053766861)) (node (node (lf 14832345237) (lf 3195149) (lf 14832345237) (lf 14832345237)) (node (lf 104465954128038) (lf 14630469639) (lf 104465954128038) (lf 104465954128038)) (lf 7315628109) (lf 123710025212121))) (node (node (node (lf 237573) (lf 1071983720075411622) (lf 237573) (lf 237573)) (node (lf 125906229469349) (lf 3440955) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980091037) (lf 126455917625396) (lf 16980091037) (lf 16980091037)) (lf 121510599237843)) (node (node (lf 1220629) (lf 139104127639757) (lf 1220629) (lf 1220629)) (node (lf 102816082649251) (lf 3318163) (lf 102816082649251) (lf 102816082649251)) (node (lf 55530236715075) (lf 139653412798566) (lf 55530236715075) (lf 55530236715075)) (lf 52232909905995)) (node (node (lf 6789122479188201341064) (lf 136904768684216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959857203) (lf 10200743941) (lf 3959857203) (lf 3959857203)) (lf 119311039013063) (lf 53332690034775)) (node (node (lf 10805829783) (lf 3211543) (lf 10805829783) (lf 10805829783)) (node (lf 12416524441) (lf 10200743953) (lf 12416524441) (lf 12416524441)) (lf 7449747535) (lf 1859683)))) (node (node (node (node (lf 548871) (lf 8634112179769926238370) (lf 548871) (lf 548871)) (node (lf 15100813471) (lf 3293473) (lf 15100813471) (lf 15100813471)) (node (lf 34638576115755) (lf 15435874321) (lf 34638576115755) (lf 34638576115755)) (lf 53331750412361)) (node (node (lf 253959) (lf 136904835670185) (lf 253959) (lf 253959)) (node (lf 11745419427) (lf 3342663) (lf 11745419427) (lf 11745419427)) (node (lf 17114325179) (lf 125357748158536) (lf 17114325179) (lf 17114325179)) (lf 1540282755446259734)) (node (node (lf 117110136348821) (lf 17114718443) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906218155) (lf 3359083) (lf 15906218155) (lf 15906218155)) (lf 7822338331541218279556) (lf 999919527894007962)) (node (node (lf 102815008776339) (lf 1720444884026638398) (lf 102815008776339) (lf 102815008776339)) (node (lf 29140480991253) (lf 15435874309) (lf 29140480991253) (lf 29140480991253)) (lf 58829979607107) (lf 140202833862871))) (node (node (node (lf 73733) (lf 130307766132901) (lf 73733) (lf 73733)) (node (lf 11208532131) (lf 3424553) (lf 11208532131) (lf 11208532131)) (node (lf 102816351084699) (lf 119856968712216) (lf 102816351084699) (lf 102816351084699)) (lf 5704933443)) (node (node (lf 1187857) (lf 131407546245347) (lf 1187857) (lf 1187857)) (node (lf 97318121824421) (lf 3211601) (lf 97318121824421) (lf 97318121824421)) (node (lf 104466222612656) (lf 123159664394326) (lf 104466222612656) (lf 104466222612656)) (lf 119311441764553)) (node (node (lf 10671546515) (lf 16040960233) (lf 10671546515) (lf 10671546515)) (node (lf 4228243495) (lf 3506547) (lf 4228243495) (lf 4228243495)) (lf 98531217785703672605851654) (lf 68725718556749)) (node (node (lf 4093878293) (lf 3285391) (lf 4093878293) (lf 4093878293)) (node (lf 828761849185206420) (lf 11274616839) (lf 828761849185206420) (lf 828761849185206420)) (lf 1053962173398221003) (lf 9371950412022486253726))) (node (node (node (lf 1630343) (lf 13208364209366475784230) (lf 1630343) (lf 1630343)) (node (lf 55528894308389) (lf 3375413) (lf 55528894308389) (lf 55528894308389)) (node (lf 12685107373) (lf 126455112319016) (lf 12685107373) (lf 12685107373)) (lf 14698569875)) (node (node (lf 5570224147) (lf 68726792478765) (lf 5570224147) (lf 5570224147)) (node (lf 32438613270563) (lf 3424599) (lf 32438613270563) (lf 32438613270563)) (node (lf 13356277955) (lf 128657893703776) (lf 13356277955) (lf 13356277955)) (lf 123709622395033)) (node (node (lf 10330428896601853558792) (lf 811091) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 26941189365801) (lf 3441023) (lf 26941189365801) (lf 26941189365801)) (lf 44535120453701) (lf 123709890928797)) (node (node (lf 2214846491) (lf 3326221) (lf 2214846491) (lf 2214846491)) (node (lf 104465551376534) (lf 15301640199) (lf 104465551376534) (lf 104465551376534)) (lf 15906480331) (lf 123710025179297))) (node (node (node (lf 630813) (lf 128108608659625) (lf 630813) (lf 630813)) (node (lf 8412526037914533249156) (lf 3162431) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564735) (lf 139650057355316) (lf 1564735) (lf 1564735)) (lf 119311307415701)) (node (node (lf 29139004497941) (lf 15906676909) (lf 29139004497941) (lf 29139004497941)) (node (lf 837765199746654370) (lf 3440993) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 46734412161093) (lf 16913465468) (lf 46734412161093) (lf 46734412161093)) (lf 12765570287955624935450)) (node (node (lf 7969822190145161576584) (lf 68726792364093) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840787) (lf 12080021509) (lf 3959840787) (lf 3959840787)) (lf 128107132035269) (lf 53332690001951)) (node (node (lf 12819095707) (lf 3408153) (lf 12819095707) (lf 12819095707)) (node (lf 12416622745) (lf 12080021521) (lf 12416622745) (lf 12416622745)) (lf 6375989319) (lf 6778806307)))) (node (node (node (node (lf 9518817198302440767492) (lf 55531981545509) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15100813465) (lf 3457315) (lf 15100813465) (lf 15100813465)) (node (lf 11584834534455804051498) (lf 2031633) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 114912858317001)) (node (node (lf 647199) (lf 61030211084363) (lf 647199) (lf 647199)) (node (lf 8486285992611741450374) (lf 3457353) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325151) (lf 138551887888456) (lf 17114325151) (lf 17114325151)) (lf 122610110881991)) (node (node (lf 7822230220957885309060) (lf 16040911055) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12684992677) (lf 3309933) (lf 12684992677) (lf 12684992677)) (lf 8412670172896167501956) (lf 68725987057755)) (node (node (lf 837756402579759250) (lf 17114710206) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 93089501971846011145191444) (lf 2031621) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 113813212455107) (lf 122610245099727))) (node (node (node (lf 1122437) (lf 1062977070778040484) (lf 1122437) (lf 1122437)) (node (lf 11476983971) (lf 3162411) (lf 11476983971) (lf 11476983971)) (node (lf 846779546229620890) (lf 128653061865496) (lf 846779546229620890) (lf 846779546229620890)) (lf 5839151123)) (node (node (lf 663569) (lf 131407411765419) (lf 663569) (lf 663569)) (node (lf 101716705222821) (lf 3195219) (lf 101716705222821) (lf 101716705222821)) (node (lf 103366442483872) (lf 16644751446) (lf 103366442483872) (lf 103366442483872)) (lf 136904298930391)) (node (node (lf 7895918115861830975622) (lf 16040927409) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702699) (lf 3187075) (lf 11879702699) (lf 11879702699)) (lf 118211393167559) (lf 105181121517887267174711324)) (node (node (lf 10805813403) (lf 3449251) (lf 10805813403) (lf 10805813403)) (node (lf 12416606375) (lf 12482723847) (lf 12416606375) (lf 12416606375)) (lf 5167996997) (lf 53332689952801))) (node (node (node (lf 79791760605864921497911300) (lf 131407277777063) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95119098552483) (lf 3506485) (lf 95119098552483) (lf 95119098552483)) (node (lf 103916399665309) (lf 139649252048936) (lf 103916399665309) (lf 103916399665309)) (lf 51132995624981)) (node (node (lf 10403094675) (lf 13429788191944845393964) (lf 10403094675) (lf 10403094675)) (node (lf 58827831861283) (lf 3359067) (lf 58827831861283) (lf 58827831861283)) (node (lf 13624729795) (lf 126459138850916) (lf 13624729795) (lf 13624729795)) (lf 9150593986187843240088)) (node (node (lf 101715094462613) (lf 1859795) (lf 101715094462613) (lf 101715094462613)) (node (lf 11879702697) (lf 57349) (lf 11879702697) (lf 11879702697)) (lf 12101424440460528091144) (lf 139103053717661)) (node (node (lf 2080595991) (lf 3260687) (lf 2080595991) (lf 2080595991)) (node (lf 171527639466008) (lf 15704342535) (lf 171527639466008) (lf 171527639466008)) (lf 14832738501) (lf 123709890896033))) (node (node (node (lf 1417361) (lf 136904835915977) (lf 1417361) (lf 1417361)) (node (lf 25841275035683) (lf 3547567) (lf 25841275035683) (lf 25841275035683)) (node (lf 1432213954964602910) (lf 119859250413626) (lf 1432213954964602910) (lf 1432213954964602910)) (lf 990910679573217428)) (node (node (lf 83417800140907063963435012) (lf 139104127590573) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1417261) (lf 3375461) (lf 1417261) (lf 1417261)) (lf 97926090784102505085681668) (lf 122610379350219)) (node (node (lf 50029859676187) (lf 1711436585126035516) (lf 50029859676187) (lf 50029859676187)) (node (lf 12148170899) (lf 13422362629) (lf 12148170899) (lf 12148170899)) (lf 128107668971721) (lf 69825364451415)) (node (node (lf 14966841503) (lf 3522841) (lf 14966841503) (lf 14966841503)) (node (lf 136901614280857) (lf 13422362641) (lf 136901614280857) (lf 136901614280857)) (lf 14027448523) (lf 7181459523)))) (node (node (node (node (lf 1204359) (lf 1603336999258325028) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 3309861) (lf 2885984291) (lf 2885984291)) (node (lf 11584834533905444192282) (lf 17046683665) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 123709085556937)) (node (node (lf 1695889) (lf 59930564976683) (lf 1695889) (lf 1695889)) (node (lf 31338833174537) (lf 3195211) (lf 31338833174537) (lf 31338833174537)) (node (lf 12819308721) (lf 123159530176596) (lf 12819308721) (lf 12819308721)) (lf 118211661586583)) (node (node (lf 47830836371475) (lf 140203773485287) (lf 47830836371475) (lf 47830836371475)) (node (lf 1433647) (lf 3285391) (lf 1433647) (lf 1433647)) (lf 56629748359235) (lf 51133398294557)) (node (node (lf 1286173) (lf 140203706269886) (lf 1286173) (lf 1286173)) (node (lf 11363464594523139899412) (lf 17046683653) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129206375243971) (lf 140202699612319))) (node (node (node (lf 1105927) (lf 1892455) (lf 1105927) (lf 1105927)) (node (lf 15235113123) (lf 3309867) (lf 15235113123) (lf 15235113123)) (node (lf 33539064504349) (lf 98967321215016) (lf 33539064504349) (lf 33539064504349)) (lf 14430150867)) (node (node (lf 1712273) (lf 1071986469458493610) (lf 1712273) (lf 1712273)) (node (lf 6789194545579406164104) (lf 3375445) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5570601027) (lf 125358956118106) (lf 5570601027) (lf 5570601027)) (lf 136903762043033)) (node (node (lf 31337759301653) (lf 15906513073) (lf 31337759301653) (lf 31337759301653)) (node (lf 11745452199) (lf 3416479) (lf 11745452199) (lf 11745452199)) (lf 127007486173379) (lf 123709890977949)) (node (node (lf 10805813397) (lf 3383707) (lf 10805813397) (lf 10805813397)) (node (lf 12819259559) (lf 14227767303) (lf 12819259559) (lf 12819259559)) (lf 6241787981) (lf 1585320401457348640))) (node (node (node (lf 7379454313395251101828) (lf 1071984270166999238) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 125905692565667) (lf 3227961) (lf 125905692565667) (lf 125905692565667)) (node (lf 12685058221) (lf 117659824472116) (lf 12685058221) (lf 12685058221)) (lf 1531274456545771540)) (node (node (lf 14161207443) (lf 15906726061) (lf 14161207443) (lf 14161207443)) (node (lf 129204361732267) (lf 3178845) (lf 129204361732267) (lf 129204361732267)) (node (lf 15235375299) (lf 139653278580836) (lf 15235375299) (lf 15235375299)) (lf 1794139)) (node (node (lf 119309428007063) (lf 136904835801273) (lf 119309428007063) (lf 119309428007063)) (node (lf 11879686313) (lf 139269) (lf 11879686313) (lf 11879686313)) (lf 1477224663142137864) (lf 9298167940976811278492)) (node (node (lf 6375596055) (lf 3195157) (lf 6375596055) (lf 6375596055)) (node (lf 16711622837) (lf 16912449543) (lf 16711622837) (lf 16711622837)) (lf 1695823) (lf 1013431976714764448))) (node (node (node (lf 1679493) (lf 15638241481) (lf 1679493) (lf 1679493)) (node (lf 10846892702916925472774) (lf 3490115) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 17114325179) (lf 128655343566906) (lf 17114325179) (lf 17114325179)) (lf 1761367)) (node (node (lf 99516071190675) (lf 61030076833871) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315267629) (lf 3506533) (lf 7315267629) (lf 7315267629)) (lf 125907571876035) (lf 121510733373595)) (node (node (lf 10404224882845128286226) (lf 16980345020) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550824099) (lf 14362001413) (lf 12550824099) (lf 12550824099)) (lf 8560226109437932765320) (lf 69825364418639)) (node (node (lf 53328528793625) (lf 3277083) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614182553) (lf 14362001425) (lf 136901614182553) (lf 136901614182553)) (lf 13893198023) (lf 15772459235))))) (node (node (node (node (node (lf 286725) (lf 15504007331) (lf 286725) (lf 286725)) (node (lf 123705863954589) (lf 3211553) (lf 123705863954589) (lf 123705863954589)) (node (lf 33539064487979) (lf 15033573472) (lf 33539064487979) (lf 33539064487979)) (lf 16040845519)) (node (node (lf 253969) (lf 16712016073) (lf 253969) (lf 253969)) (node (lf 11745435815) (lf 3162439) (lf 11745435815) (lf 11745435815)) (node (lf 17114325151) (lf 117661166649416) (lf 17114325151) (lf 17114325151)) (lf 12617996332616565440534)) (node (node (lf 99516339658901) (lf 69826438291503) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686315) (lf 3457383) (lf 11879686315) (lf 11879686315)) (lf 125907840344261) (lf 999920078253867162)) (node (node (lf 102814874558611) (lf 210015244632158) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638579221) (lf 15033475168) (lf 31339638579221) (lf 31339638579221)) (lf 58829040083011) (lf 140202833862875))) (node (node (node (lf 1597603) (lf 128108474425509) (lf 1597603) (lf 1597603)) (node (lf 3422904355) (lf 3309863) (lf 3422904355) (lf 3422904355)) (node (lf 105015911276715) (lf 109961363914776) (lf 105015911276715) (lf 105015911276715)) (lf 1728595)) (node (node (lf 1695903) (lf 13355938164705535279146) (lf 1695903) (lf 1695903)) (node (lf 10920724715757726105608) (lf 3359055) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12685025441) (lf 138552693194836) (lf 12685025441) (lf 12685025441)) (lf 999917878962077846)) (node (node (lf 10671562903) (lf 140203773452495) (lf 10671562903) (lf 10671562903)) (node (lf 3154468903) (lf 3391859) (lf 3154468903) (lf 3154468903)) (lf 56630687883331) (lf 53332555767837)) (node (node (lf 2214830101) (lf 3227907) (lf 2214830101) (lf 2214830101)) (node (lf 103915996881045) (lf 1187975) (lf 103915996881045) (lf 103915996881045)) (lf 129207314768067) (lf 9371954918371161194654))) (node (node (node (lf 1122439) (lf 13208364209366475784230) (lf 1122439) (lf 1122439)) (node (lf 55528894275619) (lf 3211569) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570810909) (lf 119858042454056) (lf 68723570810909) (lf 68723570810909)) (lf 14430134467)) (node (node (lf 5570207763) (lf 59930565189709) (lf 5570207763) (lf 5570207763)) (node (lf 8560118009301034107016) (lf 3539285) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5570650179) (lf 139652607492186) (lf 5570650179) (lf 5570650179)) (lf 119311307448473)) (node (node (lf 31338296188949) (lf 130857723101360) (lf 31338296188949) (lf 31338296188949)) (node (lf 16040583343) (lf 3359103) (lf 16040583343) (lf 16040583343)) (lf 8486466154191170060422) (lf 139103053766813)) (node (node (lf 14832607389) (lf 3244301) (lf 14832607389) (lf 14832607389)) (node (lf 104465954128022) (lf 14630838362) (lf 104465954128022) (lf 104465954128022)) (lf 14027432139) (lf 123710025212113))) (node (node (node (lf 368645) (lf 15638257893) (lf 368645) (lf 368645)) (node (lf 125906229502117) (lf 3506491) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100905971885) (lf 128654940913716) (lf 139100905971885) (lf 139100905971885)) (lf 121510330785989)) (node (node (lf 29138736029715) (lf 139104127639725) (lf 29138736029715) (lf 29138736029715)) (node (lf 129204361715875) (lf 3342687) (lf 129204361715875) (lf 129204361715875)) (node (lf 46734412128323) (lf 16644915306) (lf 46734412128323) (lf 46734412128323)) (lf 52232909905947)) (node (node (lf 7969714099905612644488) (lf 136904768684216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557187619) (lf 10201636888) (lf 3557187619) (lf 3557187619)) (lf 114912455614601) (lf 69825498701915)) (node (node (lf 12819112095) (lf 3227927) (lf 12819112095) (lf 12819112095)) (node (lf 16711622825) (lf 10201735192) (lf 16711622825) (lf 16711622825)) (lf 5302214727) (lf 6913040483)))) (node (node (node (node (lf 286739) (lf 1876069) (lf 286739) (lf 286739)) (node (lf 10805813401) (lf 3359011) (lf 10805813401) (lf 10805813401)) (node (lf 34638576115739) (lf 15436226662) (lf 34638576115739) (lf 34638576115739)) (lf 53331750395977)) (node (node (lf 385031) (lf 9150634525732254580904) (lf 385031) (lf 385031)) (node (lf 127005338427555) (lf 3375433) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200551866543) (lf 126457259802696) (lf 140200551866543) (lf 140200551866543)) (lf 12617996332616565440534)) (node (node (lf 6641530511650192507012) (lf 16040943823) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879686309) (lf 3391851) (lf 11879686309) (lf 11879686309)) (lf 8412634141899923931268) (lf 1810525)) (node (node (lf 120407194820755) (lf 1720444884026638398) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538930286629) (lf 15436128358) (lf 33538930286629) (lf 33538930286629)) (lf 12175256455500821782594) (lf 123710025162911))) (node (node (node (lf 172037) (lf 128108474179749) (lf 172037) (lf 172037)) (node (lf 11476967587) (lf 3457321) (lf 11476967587) (lf 11476967587)) (node (lf 855787295844221098) (lf 123155503644696) (lf 855787295844221098) (lf 855787295844221098)) (lf 5704933395)) (node (node (lf 139273) (lf 130307900334283) (lf 139273) (lf 139273)) (node (lf 128104447402149) (lf 3244369) (lf 128104447402149) (lf 128104447402149)) (node (lf 104466222612640) (lf 125358687682646) (lf 104466222612640) (lf 104466222612640)) (lf 136903762043093)) (node (node (lf 118208171532435) (lf 16040960209) (lf 118208171532435) (lf 118208171532435)) (node (lf 7449468967) (lf 3539315) (lf 7449468967) (lf 7449468967)) (lf 113812943986883) (lf 68725718556701)) (node (node (lf 6241361941) (lf 3326211) (lf 6241361941) (lf 6241361941)) (node (lf 846776247694688404) (lf 11275395112) (lf 846776247694688404) (lf 846776247694688404)) (lf 1053962173263995074) (lf 1843297))) (node (node (node (lf 1122313) (lf 131407277777123) (lf 1122313) (lf 1122313)) (node (lf 55528894341157) (lf 3391797) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685107357) (lf 128654135607336) (lf 12685107357) (lf 12685107357)) (lf 8043744303020015894674)) (node (node (lf 3422773267) (lf 68726792429645) (lf 3422773267) (lf 3422773267)) (node (lf 58827831877675) (lf 3473751) (lf 58827831877675) (lf 58827831877675)) (node (lf 13624713411) (lf 16644833376) (lf 13624713411) (lf 13624713411)) (lf 136904298930329)) (node (node (lf 10330428900450345598984) (lf 811059) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1369121227842879504) (lf 3473791) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 44535120453641) (lf 139103322218701)) (node (node (lf 2214846487) (lf 3162383) (lf 2214846487) (lf 2214846487)) (node (lf 1515577) (lf 15301927012) (lf 1515577) (lf 1515577)) (lf 14027432133) (lf 123710025113761))) (node (node (node (lf 630829) (lf 16712016103) (lf 630829) (lf 630829)) (node (lf 8412526040113556504708) (lf 3277119) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216705583) (lf 109963645616186) (lf 69823216705583) (lf 69823216705583)) (lf 121510330671253)) (node (node (lf 46731190542357) (lf 16980484301) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053937981860438178) (lf 3490145) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 55530505183301) (lf 17047683198) (lf 55530505183301) (lf 55530505183301)) (lf 12765561280206010400794)) (node (node (lf 7969822190145161560200) (lf 208915598770268) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1482931) (lf 12080685108) (lf 1482931) (lf 1482931)) (lf 114912455598217) (lf 69825498701903)) (node (node (lf 14966579355) (lf 3424537) (lf 14966579355) (lf 14966579355)) (node (lf 16711622837) (lf 12080783412) (lf 16711622837) (lf 16711622837)) (lf 7449731143) (lf 7181492323)))) (node (node (node (node (lf 1204357) (lf 59930162274341) (lf 1204357) (lf 1204357)) (node (lf 8264866511433774596240) (lf 3522851) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 11584834534455804051482) (lf 2031761) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14027448525)) (node (node (lf 9961593105864873607174) (lf 61030211084331) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1384489) (lf 3490121) (lf 1384489) (lf 1384489)) (node (lf 12819341497) (lf 139651399532616) (lf 12819341497) (lf 12819341497)) (lf 122610110881943)) (node (node (lf 1237015) (lf 16040911023) (lf 1237015) (lf 1237015)) (node (lf 15906218149) (lf 3342701) (lf 15906218149) (lf 15906218149)) (lf 1630279) (lf 53332555816989)) (node (node (lf 981871590655615122) (lf 17114579134) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608782372) (lf 2031749) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410416455883) (lf 140202699612375))) (node (node (node (lf 1220741) (lf 1044961022799544484) (lf 1220741) (lf 1220741)) (node (lf 12013854883) (lf 3195179) (lf 12013854883) (lf 12013854883)) (node (lf 855786745484361882) (lf 16644243480) (lf 855786745484361882) (lf 855786745484361882)) (lf 6107586627)) (node (node (lf 1187977) (lf 129207851638955) (lf 1187977) (lf 1187977)) (node (lf 97318121808009) (lf 3227987) (lf 97318121808009) (lf 97318121808009)) (node (lf 1597507) (lf 138552827412566) (lf 1597507) (lf 1597507)) (lf 123709622509721)) (node (node (lf 1253401) (lf 16040730801) (lf 1253401) (lf 1253401)) (node (lf 11879702695) (lf 3219847) (lf 11879702695) (lf 11879702695)) (lf 127007486189767) (lf 123709890978005)) (node (node (lf 10537361557) (lf 3482023) (lf 10537361557) (lf 10537361557)) (node (lf 12416606359) (lf 12483354682) (lf 12416606359) (lf 12416606359)) (lf 6241755211) (lf 53332555735073))) (node (node (node (lf 110512261243017) (lf 131407143526599) (lf 110512261243017) (lf 110512261243017)) (node (lf 99517145063587) (lf 3522869) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100906021045) (lf 102266661453876) (lf 139100906021045) (lf 139100906021045)) (lf 46734814781461)) (node (node (lf 12013707411) (lf 15906726117) (lf 12013707411) (lf 12013707411)) (node (lf 10994520702001000833058) (lf 3391835) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 14161600707) (lf 128658162139236) (lf 14161600707) (lf 14161600707)) (lf 9150562459341049888920)) (node (node (lf 119307280507029) (lf 1859763) (lf 119307280507029) (lf 119307280507029)) (node (lf 11879702697) (lf 1105925) (lf 11879702697) (lf 11879702697)) (lf 12101424440460528091144) (lf 9298167940976811344076)) (node (node (lf 4228112411) (lf 3293455) (lf 4228112411) (lf 4228112411)) (node (lf 1515701) (lf 15704580202) (lf 1515701) (lf 1515701)) (lf 15906480325) (lf 123709622460577))) (node (node (node (lf 1679505) (lf 136904835915945) (lf 1679505) (lf 1679505)) (node (lf 56627600613411) (lf 3359043) (lf 56627600613411) (lf 56627600613411)) (node (lf 1564859) (lf 123157785346106) (lf 1564859) (lf 1564859)) (lf 972894631594852500)) (node (node (lf 83418980732527781374738436) (lf 9298226494919463764140) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3020251173) (lf 3391845) (lf 3020251173) (lf 3020251173)) (lf 97926681079912863791333380) (lf 122610379350171)) (node (node (lf 50031738724379) (lf 139104127525053) (lf 50031738724379) (lf 50031738724379)) (node (lf 1532083) (lf 13422862408) (lf 1532083) (lf 1532083)) (lf 128107132035209) (lf 52232909938719)) (node (node (lf 8191210140627843104918) (lf 3162395) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416524441) (lf 13422960712) (lf 12416524441) (lf 12416524441)) (lf 14027448519) (lf 7181459491)))) (node (node (node (node (lf 1335431) (lf 13134568224772871192612) (lf 1335431) (lf 1335431)) (node (lf 6644080675) (lf 3162407) (lf 6644080675) (lf 6644080675)) (node (lf 105016045559987) (lf 17046839422) (lf 105016045559987) (lf 105016045559987)) (lf 14027432137)) (node (node (lf 1302663) (lf 61030076801099) (lf 1302663) (lf 1302663)) (node (lf 31338833158153) (lf 3244363) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819308705) (lf 125358553464916) (lf 12819308705) (lf 12819308705)) (lf 122609976533143)) (node (node (lf 10256524826167014998022) (lf 131407411994831) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3288719403) (lf 3309935) (lf 3288719403) (lf 3288719403)) (lf 47834058006599) (lf 68725718605901)) (node (node (lf 2214830107) (lf 3162371) (lf 2214830107) (lf 2214830107)) (node (lf 11363464596172608667668) (lf 17046741118) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314784459) (lf 140202699579599))) (node (node (node (lf 73735) (lf 61029808365639) (lf 73735) (lf 73735)) (node (lf 8338730055520019054755) (lf 3457325) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570860085) (lf 102265856147496) (lf 68723570860085) (lf 68723570860085)) (lf 14698586323)) (node (node (lf 1204243) (lf 1062978719843958954) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123428) (lf 3391829) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6644342851) (lf 126458467762266) (lf 6644342851) (lf 6644342851)) (lf 123709622493385)) (node (node (lf 18143619768329) (lf 15638077617) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819226795) (lf 3441021) (lf 12819226795) (lf 12819226795)) (lf 127008023044291) (lf 121510733455565)) (node (node (lf 12684894365) (lf 3211529) (lf 12684894365) (lf 12684894365)) (node (lf 12819259543) (lf 14228185172) (lf 12819259543) (lf 12819259543)) (lf 7315529805) (lf 12986944728738600452128))) (node (node (node (lf 237585) (lf 1071984270166999206) (lf 237585) (lf 237585)) (node (lf 125906229436579) (lf 3277113) (lf 125906229436579) (lf 125906229436579)) (node (lf 12685058205) (lf 119858847760436) (lf 12685058205) (lf 12685058205)) (lf 1531270608053633044)) (node (node (lf 12013756563) (lf 139104127639781) (lf 12013756563) (lf 12013756563)) (node (lf 102815948431523) (lf 3195229) (lf 102815948431523) (lf 102815948431523)) (node (lf 8338874188302428700867) (lf 128658296356966) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 52233044189211)) (node (node (lf 101715631349909) (lf 16712007896) (lf 101715631349909) (lf 101715631349909)) (node (lf 1450157) (lf 1187845) (lf 1450157) (lf 1450157)) (lf 114912455614661) (lf 9298154428528259072156)) (node (node (lf 6375858207) (lf 3227925) (lf 6375858207) (lf 6375858207)) (node (lf 1515689) (lf 16912539772) (lf 1515689) (lf 1515689)) (lf 5436465227) (lf 1013431976714698912))) (node (node (node (lf 1417373) (lf 15638241449) (lf 1417373) (lf 1417373)) (node (lf 10847144907794593103878) (lf 3178821) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1564847) (lf 16644522042) (lf 1564847) (lf 1564847)) (lf 52232641470535)) (node (node (lf 117108257235091) (lf 61030076833839) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094009381) (lf 3539301) (lf 4094009381) (lf 4094009381)) (lf 117111747289283) (lf 122610245066907)) (node (node (lf 10404368998033204142098) (lf 139104060407996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550824083) (lf 14362386518) (lf 12550824083) (lf 12550824083)) (lf 8560262138234951729288) (lf 69825364418591)) (node (node (lf 53328528777241) (lf 3490077) (lf 53328528777241) (lf 53328528777241)) (node (lf 1531963) (lf 14362484822) (lf 1531963) (lf 1531963)) (lf 14966972619) (lf 15369789635))))) (node (node (node (node (node (lf 548869) (lf 15772442819) (lf 548869) (lf 548869)) (node (lf 10805829785) (lf 3244321) (lf 10805829785) (lf 10805829785)) (node (lf 33539064487963) (lf 15301640209) (lf 33539064487963) (lf 33539064487963)) (lf 8781650092566125297862)) (node (node (lf 385041) (lf 16712016041) (lf 385041) (lf 385041)) (node (lf 127005338443943) (lf 3211591) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819325103) (lf 119860189937736) (lf 12819325103) (lf 12819325103)) (lf 1540282755446358038)) (node (node (lf 117108525703317) (lf 13503516619794991923246) (lf 117108525703317) (lf 117108525703317)) (node (lf 11611234469) (lf 3506535) (lf 11611234469) (lf 11611234469)) (lf 125908377215173) (lf 999920078253801626)) (node (node (lf 120407060603027) (lf 210015244632126) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834789) (lf 15301640197) (lf 33538661834789) (lf 33538661834789)) (lf 58829979623499) (lf 123710025195679))) (node (node (node (lf 873787397950718084) (lf 130307497681093) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6644129827) (lf 3375401) (lf 6644129827) (lf 6644129827)) (node (lf 105015911276699) (lf 116558433779736) (lf 105015911276699) (lf 105015911276699)) (lf 5839167571)) (node (node (lf 1695919) (lf 13355929156955920744490) (lf 1695919) (lf 1695919)) (node (lf 10920724719606218145800) (lf 3457359) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12416589985) (lf 139652204838996) (lf 12416589985) (lf 12416589985)) (lf 999917328870719638)) (node (node (lf 118208171548823) (lf 140203773452463) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243499) (lf 3424627) (lf 4228243499) (lf 4228243499)) (lf 56630687948871) (lf 68725987057741)) (node (node (lf 4093911069) (lf 3252619) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163571364) (lf 10200743943) (lf 846777897163571364) (lf 846777897163571364)) (lf 981897982156300482) (lf 9371954918371161129118))) (node (node (node (lf 1237127) (lf 1612345298024710182) (lf 1237127) (lf 1237127)) (node (lf 29140078370853) (lf 3244337) (lf 29140078370853) (lf 29140078370853)) (node (lf 11658617006051033448476) (lf 123156577386536) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 14430134419)) (node (node (lf 1812127763) (lf 59930565189677) (lf 1812127763) (lf 1812127763)) (node (lf 1400875) (lf 3359063) (lf 1400875) (lf 1400875)) (node (lf 6644392003) (lf 125359358771296) (lf 6644392003) (lf 6644392003)) (lf 136903762026649)) (node (node (lf 10330320810210796666888) (lf 130857454665904) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8781505959783715651750) (lf 3383707) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466157489704943750) (lf 123709890928845)) (node (node (lf 8117414157133615939732) (lf 3260685) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101167016493206) (lf 15033171975) (lf 101167016493206) (lf 101167016493206)) (lf 13758980293) (lf 123710025212065))) (node (node (node (lf 630789) (lf 136904835916005) (lf 630789) (lf 630789)) (node (lf 6641602578041397330052) (lf 3522875) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139100905971869) (lf 16644472884) (lf 139100905971869) (lf 139100905971869)) (lf 121510599237829)) (node (node (lf 46730922074131) (lf 16980484325) (lf 46730922074131) (lf 46730922074131)) (node (lf 129205167055019) (lf 3375457) (lf 129205167055019) (lf 129205167055019)) (node (lf 55530505150531) (lf 138554169589866) (lf 55530505150531) (lf 55530505150531)) (lf 12765570287955625001034)) (node (node (lf 7969822190145161576596) (lf 136904768684216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3557187603) (lf 11274616837) (lf 3557187603) (lf 3557187603)) (lf 128107668906183) (lf 53332690001999)) (node (node (lf 14966595743) (lf 3277079) (lf 14966595743) (lf 14966595743)) (node (lf 16711622809) (lf 11274616849) (lf 16711622809) (lf 16711622809)) (lf 6375989323) (lf 7181475939)))) (node (node (node (node (lf 548883) (lf 59930162520133) (lf 548883) (lf 548883)) (node (lf 123705863938201) (lf 3391779) (lf 123705863938201) (lf 123705863938201)) (node (lf 34638576050203) (lf 15704342545) (lf 34638576050203) (lf 34638576050203)) (lf 12396576851988690042896)) (node (node (lf 647175) (lf 1925227) (lf 647175) (lf 647175)) (node (lf 15503515811) (lf 3408201) (lf 15503515811) (lf 15503515811)) (node (lf 140200551866527) (lf 128656283091016) (lf 140200551866527) (lf 140200551866527)) (lf 119311441748167)) (node (node (lf 7822122132367603810436) (lf 16040943791) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685025453) (lf 3441003) (lf 12685025453) (lf 12685025453)) (lf 8412670170696942895236) (lf 53332555817045)) (node (node (lf 120409073901723) (lf 140203773386943) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538930286613) (lf 15704342533) (lf 33538930286613) (lf 33538930286613)) (lf 12175328513094859710530) (lf 140202833862863))) (node (node (node (lf 303109) (lf 130307497435301) (lf 303109) (lf 303109)) (node (lf 12013838499) (lf 3506473) (lf 12013838499) (lf 12013838499)) (node (lf 855787295844221082) (lf 125354526933016) (lf 855787295844221082) (lf 855787295844221082)) (lf 6107619411)) (node (node (lf 270353) (lf 130307900137643) (lf 270353) (lf 270353)) (node (lf 128104984289447) (lf 3342673) (lf 128104984289447) (lf 128104984289447)) (node (lf 104466222547104) (lf 126458199326806) (lf 104466222547104) (lf 104466222547104)) (lf 119311441764505)) (node (node (lf 14429642899) (lf 16040960177) (lf 14429642899) (lf 14429642899)) (node (lf 7449600047) (lf 3252619) (lf 7449600047) (lf 7449600047)) (lf 118210990497987) (lf 105180088500219139439820828)) (node (node (lf 6241624093) (lf 3350935) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163456660) (lf 12080021511) (lf 846777897163456660) (lf 846777897163456660)) (lf 1679437) (lf 53332690051153))) (node (node (node (lf 40134926082057) (lf 128108608643271) (lf 40134926082057) (lf 40134926082057)) (node (lf 88253503491431971867082756) (lf 3424565) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091067) (lf 16644374568) (lf 16980091067) (lf 16980091067)) (lf 1744981)) (node (node (lf 5570256915) (lf 68726792429613) (lf 5570256915) (lf 5570256915)) (node (lf 58827026554915) (lf 3490135) (lf 58827026554915) (lf 58827026554915)) (node (lf 14161584323) (lf 138553498501216) (lf 14161584323) (lf 14161584323)) (lf 136903761928345)) (node (node (lf 10330428900450345582600) (lf 679987) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11879702701) (lf 3506559) (lf 11879702701) (lf 11879702701)) (lf 44535120437257) (lf 139103322218653)) (node (node (lf 4228128799) (lf 3211535) (lf 4228128799) (lf 4228128799)) (node (lf 31339638497305) (lf 15435874311) (lf 31339638497305) (lf 31339638497305)) (lf 14832771277) (lf 123709890961617))) (node (node (node (lf 9887797121271134814212) (lf 15638257865) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8412526040113757855876) (lf 3309887) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216705567) (lf 116560715481146) (lf 69823216705567) (lf 69823216705567)) (lf 990910679573217476)) (node (node (lf 46732801155093) (lf 16980484269) (lf 46732801155093) (lf 46732801155093)) (node (lf 1053944579064430763) (lf 3514795) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 55531042054213) (lf 139654889193596) (lf 55531042054213) (lf 55531042054213)) (lf 12765570287405265141786)) (node (node (lf 1269787) (lf 208915598770236) (lf 1269787) (lf 1269787)) (node (lf 12550840499) (lf 12482723845) (lf 12550840499) (lf 12550840499)) (lf 128107668906181) (lf 69825498701855)) (node (node (lf 12819095703) (lf 3473689) (lf 12819095703) (lf 12819095703)) (node (lf 101716973658265) (lf 12482723857) (lf 101716973658265) (lf 101716973658265)) (lf 7449862223) (lf 6913024067)))) (node (node (node (node (lf 1335429) (lf 1603340847750594628) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 3178789) (lf 1335331) (lf 1335331)) (node (lf 11584834534455803985946) (lf 16912449553) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14027448521)) (node (node (lf 1302673) (lf 59930565173323) (lf 1302673) (lf 1302673)) (node (lf 31338833174565) (lf 3539273) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819341489) (lf 117661971955796) (lf 12819341489) (lf 12819341489)) (lf 119311441649815)) (node (node (lf 47830433718291) (lf 17114718415) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906349229) (lf 3162479) (lf 15906349229) (lf 15906349229)) (lf 43435608825923) (lf 51133398294605)) (node (node (lf 981886983952629915) (lf 140203706269886) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363464596172608782356) (lf 16912449541) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206509478091) (lf 122610245099679))) (node (node (node (lf 1351813) (lf 1062975421309026468) (lf 1351813) (lf 1351813)) (node (lf 15235080355) (lf 3244331) (lf 15235080355) (lf 15235080355)) (node (lf 1548349) (lf 138548666662936) (lf 1548349) (lf 1548349)) (lf 6107586579)) (node (node (lf 1319057) (lf 1071986469458690250) (lf 1319057) (lf 1319057)) (node (lf 128104984289445) (lf 3277139) (lf 128104984289445) (lf 128104984289445)) (node (lf 4765294659) (lf 139652339056726) (lf 4765294659) (lf 4765294659)) (lf 136903762043081)) (node (node (lf 18143619768341) (lf 15906709713) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819243183) (lf 3375485) (lf 12819243183) (lf 12819243183)) (lf 127008023060679) (lf 123709890977997)) (node (node (lf 12684861595) (lf 3514795) (lf 12684861595) (lf 12684861595)) (node (lf 12819308711) (lf 13422362631) (lf 12819308711) (lf 12819308711)) (lf 7315497035) (lf 1585320401457348688))) (node (node (node (lf 6198790635083801870468) (lf 127008828350631) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125905424130211) (lf 3178809) (lf 125905424130211) (lf 125905424130211)) (node (lf 139100906021037) (lf 109963242962996) (lf 139100906021037) (lf 139100906021037)) (lf 51132995510293)) (node (node (lf 14161191059) (lf 16980484331) (lf 14161191059) (lf 14161191059)) (node (lf 10994736874783114616866) (lf 3440987) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 15235342531) (lf 16644866148) (lf 15235342531) (lf 15235342531)) (lf 9150593986187843141784)) (node (node (lf 119307817394327) (lf 1728691) (lf 119307817394327) (lf 119307817394327)) (node (lf 1450159) (lf 1089543) (lf 1450159) (lf 1450159)) (lf 1477220814650114056) (lf 8265136760400524181660)) (node (node (lf 6375596059) (lf 3326223) (lf 6375596059) (lf 6375596059)) (node (lf 12416622761) (lf 2031623) (lf 12416622761) (lf 12416622761)) (lf 15906611405) (lf 1013431976714764496))) (node (node (node (lf 1286277) (lf 128108608430249) (lf 1286277) (lf 1286277)) (node (lf 56628003282983) (lf 3391811) (lf 56628003282983) (lf 56628003282983)) (node (lf 12819325103) (lf 125356808634426) (lf 12819325103) (lf 12819325103)) (lf 990909030104334484)) (node (node (lf 83418980840616371454885892) (lf 1957999) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094009387) (lf 3424613) (lf 4094009387) (lf 4094009387)) (lf 112713432342723) (lf 121510733439179)) (node (node (lf 50031738740763) (lf 16980476124) (lf 50031738740763) (lf 50031738740763)) (node (lf 1466531) (lf 14227767301) (lf 1466531) (lf 1466531)) (lf 8560262142083443769540) (lf 69825364451407)) (node (node (lf 1318945) (lf 3195163) (lf 1318945) (lf 1318945)) (node (lf 16711622825) (lf 14227767313) (lf 16711622825) (lf 16711622825)) (lf 14966989007) (lf 106993846205060452603936802)))) (node (node (node (node (lf 1597575) (lf 1603340847750348836) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 3211559) (lf 2886000675) (lf 2886000675)) (node (lf 105016045559963) (lf 92369177608216) (lf 105016045559963) (lf 105016045559963)) (lf 15101206733)) (node (node (lf 1433735) (lf 61030076801067) (lf 1433735) (lf 1433735)) (node (lf 89462576903014139050622984) (lf 3260747) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12819243169) (lf 126458065109076) (lf 12819243169) (lf 12819243169)) (lf 999917878962176198)) (node (node (lf 10256777031044682629126) (lf 131407411994799) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3288719399) (lf 3342703) (lf 3288719399) (lf 3288719399)) (lf 56630151028807) (lf 68725718605853)) (node (node (lf 1946378261) (lf 3187075) (lf 1946378261) (lf 1946378261)) (node (lf 103915996995733) (lf 139271) (lf 103915996995733) (lf 103915996995733)) (lf 120410416439491) (lf 140202699579551))) (node (node (node (lf 188423) (lf 61029808365607) (lf 188423) (lf 188423)) (node (lf 1351717) (lf 3522861) (lf 1351717) (lf 1351717)) (node (lf 68723570860077) (lf 109962437656616) (lf 68723570860077) (lf 68723570860077)) (lf 14295916739)) (node (node (lf 1543675923) (lf 1071985919098699946) (lf 1543675923) (lf 1543675923)) (node (lf 8560081976655523119240) (lf 3424597) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5033746499) (lf 128657491050586) (lf 5033746499) (lf 5033746499)) (lf 136904298930389)) (node (node (lf 31338296188951) (lf 130857723298000) (lf 31338296188951) (lf 31338296188951)) (node (lf 16040452267) (lf 3473789) (lf 16040452267) (lf 16040452267)) (lf 127008023109831) (lf 139103053766869)) (node (node (lf 14832378013) (lf 3227913) (lf 14832378013) (lf 14832378013)) (node (lf 12013854871) (lf 14362001415) (lf 12013854871) (lf 12013854871)) (lf 6241755205) (lf 1585320401457250336))) (node (node (node (lf 368657) (lf 1044962122311188646) (lf 368657) (lf 368657)) (node (lf 99517413531813) (lf 3359035) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091061) (lf 123157382692916) (lf 16980091061) (lf 16980091061)) (lf 12544200348022960848916)) (node (node (lf 14161240211) (lf 130307900350669) (lf 14161240211) (lf 14161240211)) (node (lf 129204227498147) (lf 3277149) (lf 129204227498147) (lf 129204227498147)) (node (lf 1613893) (lf 16644882534) (lf 1613893) (lf 1613893)) (lf 51133398278219)) (node (node (lf 119307817394325) (lf 16712007864) (lf 119307817394325) (lf 119307817394325)) (node (lf 1450153) (lf 1089553) (lf 1450153) (lf 1450153)) (lf 119310502125765) (lf 9298167940976408625308)) (node (node (lf 86441664369572614550798358) (lf 3277077) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515673) (lf 17046683655) (lf 1515673) (lf 1515673)) (lf 5436465223) (lf 1013431976446263456))) (node (node (node (lf 1679517) (lf 136904835899593) (lf 1679517) (lf 1679517)) (node (lf 96218610196643) (lf 3195205) (lf 96218610196643) (lf 96218610196643)) (node (lf 1564831) (lf 138550948364346) (lf 1564831) (lf 1564831)) (lf 52232641470487)) (node (node (lf 99516339626131) (lf 69826438324303) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315234853) (lf 3359079) (lf 7315234853) (lf 7315234853)) (lf 125907840311491) (lf 122610245001371)) (node (node (lf 87421711769747) (lf 139104060407996) (lf 87421711769747) (lf 87421711769747)) (node (lf 1482805) (lf 14630469637) (lf 1482805) (lf 1482805)) (lf 8560262142083443769480) (lf 105784551419033653416149022)) (node (node (lf 10625473221738958618640) (lf 3522845) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 34638710399027) (lf 14630469649) (lf 34638710399027) (lf 34638710399027)) (lf 16040714443) (lf 15369789603))))) (node (node (node (node (node (lf 155655) (lf 15772442787) (lf 155655) (lf 155655)) (node (lf 123705863954585) (lf 3277089) (lf 123705863954585) (lf 123705863954585)) (node (lf 33539064422427) (lf 15302008932) (lf 33539064422427) (lf 33539064422427)) (lf 1712209)) (node (node (lf 647185) (lf 15638012073) (lf 647185) (lf 647185)) (node (lf 15503532199) (lf 3227975) (lf 15503532199) (lf 15503532199)) (node (lf 12819325087) (lf 123158724870216) (lf 12819325087) (lf 12819325087)) (lf 1540278906820018198)) (node (node (lf 117110136316053) (lf 16040943847) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992683) (lf 3539303) (lf 12684992683) (lf 12684992683)) (lf 125908377247941) (lf 990912328639266970)) (node (node (lf 120409073885339) (lf 210015244501054) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661834773) (lf 15301910628) (lf 33538661834773) (lf 33538661834773)) (lf 58829979639883) (lf 123710025162959))) (node (node (node (lf 1089541) (lf 130307766132933) (lf 1089541) (lf 1089541)) (node (lf 87650737709102135901454371) (lf 3408169) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105015911211163) (lf 117657945423896) (lf 105015911211163) (lf 105015911211163)) (lf 6107603027)) (node (node (lf 927837191354318982) (lf 13355938164155175485482) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10920724719606218129416) (lf 3178833) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 855787295642878112) (lf 119861129461846) (lf 855787295642878112) (lf 855787295642878112)) (lf 123709622509781)) (node (node (lf 14429659287) (lf 9372022478413690945710) (lf 14429659287) (lf 14429659287)) (node (lf 7449468971) (lf 3473779) (lf 7449468971) (lf 7449468971)) (lf 98530627489893313900199942) (lf 68725987057693)) (node (node (lf 6241394717) (lf 3260675) (lf 6241394717) (lf 6241394717)) (node (lf 846777897163571348) (lf 10201653272) (lf 846777897163571348) (lf 846777897163571348)) (lf 1053955576194228418) (lf 9371954918370892693662))) (node (node (node (lf 1368199) (lf 1612349146650951718) (lf 1368199) (lf 1368199)) (node (lf 55528357437477) (lf 3309873) (lf 55528357437477) (lf 55528357437477)) (node (lf 12685107381) (lf 125355600674856) (lf 12685107381) (lf 12685107381)) (lf 14698569923)) (node (node (lf 3422740499) (lf 68726792478797) (lf 3422740499) (lf 3422740499)) (node (lf 32438747504683) (lf 3408215) (lf 32438747504683) (lf 32438747504683)) (node (lf 97322144410151951708749891) (lf 126458870415456) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 136904298930377)) (node (node (lf 10330428900450345598996) (lf 129757943038128) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1450033) (lf 3408255) (lf 1450033) (lf 1450033)) (lf 1646665) (lf 139103322218709)) (node (node (lf 1302559) (lf 3293453) (lf 1302559) (lf 1302559)) (node (lf 104465954029718) (lf 15033491552) (lf 104465954029718) (lf 104465954029718)) (lf 14832738507) (lf 123710025179345))) (node (node (node (lf 368669) (lf 128108608659657) (lf 368669) (lf 368669)) (node (lf 8412490009117514285188) (lf 3277117) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298010295745849426076) (lf 138550545711156) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 121510599237781)) (node (node (lf 46732801122323) (lf 15906676941) (lf 46732801122323) (lf 46732801122323)) (node (lf 129205167022243) (lf 3408225) (lf 129205167022243) (lf 129205167022243)) (node (lf 55531042021443) (lf 139653681234026) (lf 55531042021443) (lf 55531042021443)) (lf 12765570287955625000986)) (node (node (lf 7969822186296669536392) (lf 2072701) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840803) (lf 11275378728) (lf 3959840803) (lf 3959840803)) (lf 119311039013061) (lf 69825498701911)) (node (node (lf 10671579287) (lf 3375385) (lf 10671579287) (lf 10671579287)) (node (lf 12416622761) (lf 11275477032) (lf 12416622761) (lf 12416622761)) (lf 7449731147) (lf 6778806339)))) (node (node (node (node (lf 548899) (lf 59930162520101) (lf 548899) (lf 548899)) (node (lf 15100813469) (lf 3424547) (lf 15100813469) (lf 15100813469)) (node (lf 32439015923739) (lf 15704662122) (lf 32439015923739) (lf 32439015923739)) (lf 12396644407632502292496)) (node (node (lf 385055) (lf 61030211084387) (lf 385055) (lf 385055)) (node (lf 15503581351) (lf 3424585) (lf 15503581351) (lf 15503581351)) (node (lf 17114325167) (lf 16644636744) (lf 17114325167) (lf 17114325167)) (lf 119311441748119)) (node (node (lf 7822230220957683957892) (lf 17114718439) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906250925) (lf 3457387) (lf 15906250925) (lf 15906250925)) (lf 8412670172895966150788) (lf 53332555817037)) (node (node (lf 120409073868947) (lf 17114710238) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339638464533) (lf 15704563818) (lf 31339638464533) (lf 31339638464533)) (lf 12175328519692063703115) (lf 140202833862815))) (node (node (node (lf 565253) (lf 1062977070778040516) (lf 565253) (lf 565253)) (node (lf 15235063971) (lf 3522857) (lf 15235063971) (lf 15235063971)) (node (lf 855787295844155546) (lf 126454038577176) (lf 855787295844155546) (lf 855787295844155546)) (lf 5839151171)) (node (node (lf 401425) (lf 131407411962059) (lf 401425) (lf 401425)) (node (lf 128105521160359) (lf 3162451) (lf 128105521160359) (lf 128105521160359)) (node (lf 104465954111648) (lf 128657222615126) (lf 104465954111648) (lf 104465954111648)) (lf 123709622509769)) (node (node (lf 14429708439) (lf 16040927441) (lf 14429708439) (lf 14429708439)) (node (lf 91277957943850287122169894) (lf 3449251) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127007083520195) (lf 105181121531399715726917660)) (node (node (lf 85837127663781805736280084) (lf 3416479) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819308723) (lf 12080701492) (lf 12819308723) (lf 12819308723)) (lf 5436448843) (lf 53332690051105))) (node (node (node (lf 79791760533807327459983364) (lf 128108608643239) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88255274378863047984037892) (lf 3473717) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916399665325) (lf 138549740404776) (lf 103916399665325) (lf 103916399665325)) (lf 51132995625029)) (node (node (lf 10134659219) (lf 13429720636300764741676) (lf 10134659219) (lf 10134659219)) (node (lf 58827831894059) (lf 3539287) (lf 58827831894059) (lf 58827831894059)) (node (lf 15235326147) (lf 139653010145376) (lf 15235326147) (lf 15235326147)) (lf 8265118743802991411352)) (node (node (lf 88520954929301) (lf 203416228479026) (lf 88520954929301) (lf 88520954929301)) (node (lf 11879702701) (lf 3539327) (lf 11879702701) (lf 11879702701)) (lf 1477224663142154308) (lf 139103053717709)) (node (node (lf 6375612447) (lf 3244303) (lf 6375612447) (lf 6375612447)) (node (lf 171527639564312) (lf 15436144742) (lf 171527639564312) (lf 171527639564312)) (lf 15906513101) (lf 123709890961569))) (node (node (node (lf 1286289) (lf 15638257833) (lf 1286289) (lf 1286289)) (node (lf 1368103) (lf 3350935) (lf 1368103) (lf 1368103)) (node (lf 1432179320012783646) (lf 117660227125306) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 8117540287063797563540)) (node (node (lf 46732801187861) (lf 139104127590605) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053944579064422562) (lf 3195235) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042086981) (lf 122610379350227)) (node (node (lf 32437673631771) (lf 208915598639164) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148170915) (lf 12483338298) (lf 12148170915) (lf 12148170915)) (lf 128106595131529) (lf 52232909938767)) (node (node (lf 14966579351) (lf 3490073) (lf 14966579351) (lf 14966579351)) (node (lf 136901614280873) (lf 12483436602) (lf 136901614280873) (lf 136901614280873)) (lf 100949364644900102929465414) (lf 6913024035)))) (node (node (node (node (lf 1597573) (lf 1603340847750594596) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 3227941) (lf 2617548835) (lf 2617548835)) (node (lf 11584825526706189451290) (lf 16912621692) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 15101206735)) (node (node (lf 1433745) (lf 59930565173291) (lf 1433745) (lf 1433745)) (node (lf 22542605918217) (lf 3162443) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819341473) (lf 119860995244116) (lf 12819341473) (lf 12819341473)) (lf 122609976631447)) (node (node (lf 47830836387863) (lf 17114718383) (lf 47830836387863) (lf 47830836387863)) (node (lf 8707709976289488486564) (lf 3211631) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47833655337027) (lf 68725718605909)) (node (node (lf 981886983818403986) (lf 140203706269886) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363446580124630417428) (lf 16912523388) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410282221763) (lf 140202699612367))) (node (node (node (lf 1613957) (lf 1062977070777794724) (lf 1613957) (lf 1613957)) (node (lf 12013887651) (lf 3260715) (lf 12013887651) (lf 12013887651)) (node (lf 33539064504365) (lf 139648178307096) (lf 33539064504365) (lf 33539064504365)) (lf 102157552558725185994768402)) (node (node (lf 1450129) (lf 1071986469458690218) (lf 1450129) (lf 1450129)) (node (lf 128105521225897) (lf 3342675) (lf 128105521225897) (lf 128105521225897)) (node (lf 5033730115) (lf 123159932829786) (lf 5033730115) (lf 5033730115)) (lf 119311441666201)) (node (node (lf 13745439023113) (lf 15906709681) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040468655) (lf 3391869) (lf 16040468655) (lf 16040468655)) (lf 118211393151171) (lf 139103322218715)) (node (node (lf 14832345243) (lf 3547567) (lf 14832345243) (lf 14832345243)) (node (lf 12416508055) (lf 13422878792) (lf 12416508055) (lf 12416508055)) (lf 5436448837) (lf 12986944728738600452128))) (node (node (node (lf 7379382255801213173892) (lf 131407143297191) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 99517413499043) (lf 3211577) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100906021021) (lf 116560312827956) (lf 139100906021021) (lf 139100906021021)) (lf 1531274456545771588)) (node (node (lf 10403111059) (lf 15906726093) (lf 10403111059) (lf 10403111059)) (node (lf 102816082665643) (lf 3490139) (lf 102816082665643) (lf 102816082665643)) (node (lf 14161633475) (lf 138553766936676) (lf 14161633475) (lf 14161633475)) (lf 9150593986187708924056)) (node (node (lf 119307280507017) (lf 15168323762) (lf 119307280507017) (lf 119307280507017)) (node (lf 11879686313) (lf 1106053) (lf 11879686313) (lf 11879686313)) (lf 1477224663142154248) (lf 9298167940976811344028)) (node (node (lf 4228112407) (lf 3178773) (lf 4228112407) (lf 4228112407)) (node (lf 12416622745) (lf 2031751) (lf 12416622745) (lf 12416622745)) (lf 8707854109071898132676) (lf 8302034753247350751392))) (node (node (node (lf 1417349) (lf 16712016101) (lf 1417349) (lf 1417349)) (node (lf 56628003266595) (lf 3424579) (lf 56628003266595) (lf 56628003266595)) (node (lf 12819325087) (lf 126456320278586) (lf 12819325087) (lf 12819325087)) (lf 990910679573102740)) (node (node (lf 86321931657363) (lf 69826438324327) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234859) (lf 3457381) (lf 7315234859) (lf 7315234859)) (lf 117111478853827) (lf 121510733439131)) (node (node (lf 50031738707987) (lf 16980476092) (lf 50031738707987) (lf 50031738707987)) (node (lf 1466515) (lf 14228168788) (lf 1466515) (lf 1466515)) (lf 7969930299079227113608) (lf 69825364451359)) (node (node (lf 53328528793629) (lf 3244315) (lf 53328528793629) (lf 53328528793629)) (node (lf 16711622809) (lf 14228267092) (lf 16711622809) (lf 16711622809)) (lf 16040730831) (lf 15504023779)))) (node (node (node (node (lf 1335443) (lf 130307766132963) (lf 1335443) (lf 1335443)) (node (lf 3422871587) (lf 3227943) (lf 3422871587) (lf 3422871587)) (node (lf 103916399648923) (lf 98966247473176) (lf 103916399648923) (lf 103916399648923)) (lf 15101206729)) (node (node (lf 1695879) (lf 13355938164705535475786) (lf 1695879) (lf 1695879)) (node (lf 10920724719606218145828) (lf 3293515) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12685090993) (lf 128657088397396) (lf 12685090993) (lf 12685090993)) (lf 999917878962176150)) (node (node (lf 10268893331) (lf 140203773485263) (lf 10268893331) (lf 10268893331)) (node (lf 4228259887) (lf 3482023) (lf 4228259887) (lf 4228259887)) (lf 56630687899719) (lf 53332555767885)) (node (node (lf 4093878299) (lf 3195139) (lf 4093878299) (lf 4093878299)) (node (lf 103916265447589) (lf 1187847) (lf 103916265447589) (lf 103916265447589)) (lf 129206509461699) (lf 9371954918371161194702))) (node (node (node (lf 319495) (lf 1612349146651181126) (lf 319495) (lf 319495)) (node (lf 29139809902627) (lf 3457327) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723570860061) (lf 116559507521576) (lf 68723570860061) (lf 68723570860061)) (lf 14295916691)) (node (node (lf 1812111379) (lf 1941613) (lf 1812111379) (lf 1812111379)) (node (lf 8560118005452542083208) (lf 3473749) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5570617411) (lf 16644784218) (lf 5570617411) (lf 5570617411)) (lf 123709622493337)) (node (node (lf 31337759301641) (lf 130857723297968) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819226791) (lf 3506557) (lf 12819226791) (lf 12819226791)) (lf 7896134315035445444742) (lf 121510733455517)) (node (node (lf 12684861589) (lf 3178765) (lf 12684861589) (lf 12684861589)) (node (lf 12819161239) (lf 14362402902) (lf 12819161239) (lf 12819161239)) (lf 7315497029) (lf 1585320401323032608))) (node (node (node (lf 630801) (lf 1071984270166769830) (lf 630801) (lf 630801)) (node (lf 125905692598437) (lf 3391803) (lf 125905692598437) (lf 125905692598437)) (node (lf 16980091053) (lf 125356405981236) (lf 16980091053) (lf 16980091053)) (lf 1531274456545656852)) (node (node (lf 7748434236364146507923) (lf 130307900350637) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 129205167038635) (lf 3342685) (lf 129205167038635) (lf 129205167038635)) (node (lf 46734143692867) (lf 138553901154406) (lf 46734143692867) (lf 46734143692867)) (lf 51133398278171)) (node (node (lf 119309428007061) (lf 16711876792) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466419) (lf 1187973) (lf 1466419) (lf 1466419)) (lf 128106595147973) (lf 1826911)) (node (node (lf 10805829787) (lf 3162391) (lf 10805829787) (lf 10805829787)) (node (lf 2039993) (lf 17046757502) (lf 2039993) (lf 2039993)) (lf 6376005711) (lf 1013430876934635680))) (node (node (node (lf 1679533) (lf 136904835899561) (lf 1679533) (lf 1679533)) (node (lf 11342766243) (lf 3227973) (lf 11342766243) (lf 11342766243)) (node (lf 2089151) (lf 139650460008506) (lf 2089151) (lf 2089151)) (lf 47834326425623)) (node (node (lf 117108525670547) (lf 69826438324271) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315365933) (lf 3408231) (lf 7315365933) (lf 7315365933)) (lf 125908377182403) (lf 999920078253867210)) (node (node (lf 102815008792731) (lf 2089087) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286643) (lf 14630821978) (lf 33538930286643) (lf 33538930286643)) (lf 8560262142083443753096) (lf 123710025195735)) (node (node (lf 10625756950164884652048) (lf 3522847) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 34638710399019) (lf 14630920282) (lf 34638710399019) (lf 34638710399019)) (lf 14966972615) (lf 15772475619))))))
set_option maxRecDepth 524288 in
private def p2457882 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x744089806100022d4408e89df13c2278c4ce89a1134a280452089f5139e05e4031817a9bdf1aac4b04cfb9c023812031c06300c22d64016802b005237bc5b28e09171207fc42b8b990ec633ec5b48361072e292452589b9135e2d0c513898b053a0c841a54cfb90ae2e645ad8b5316b200b4014802716a236246fb828f051a11f467d80a70bb214f404986a10d562dd46c98ab9157626e44d78b43144e262c190829c90af0f7c23f83c3078e255414788569c132d94099806316b200b40158029107238145cc8e0917021d8c7068b6906c20e5c5248a4b137226bc5a18a2713160a74481834a9c1b0f7c5a9802706d636246fb833f0522007c11483a50752116c0868e0b8d56257a704c02d005600a43588e0716d20d841cb8a4b135e289c1514e0787b2257a702c1f516a60f7c23f83c3078e12bc1ba8333052137be1f18def17120a1c43983c51b6a14ec6854def80c22d64016802b16a238045cc81ff0ec638145b48361072e29244dc8b43131624046f74e0596b62d4c5ac802716a236246fb828304fe11f467d80a70bb2024c481898b168626e455c8d9316ea35ac35585ff0d41364e017802b1b25380e358895e9c030f8c0fa847f078e12bc156895c9bff18e43504dfd8d6a256a6fdc4791a1937e64d78afe9bef0dac1e983c29beb1e54352499786ba12c242bcb5b16a6215c3cd879d014d215e5ad8b530d4a14f442b80a70906265a6f8c63b1be137ce2aa8b709be31ccc3814def9206024a6f6c9b714a537ae1fa8de986ba0b026f3c90f131d37963ce8917014d378e47289469bc3117c040400380062d945c88ddf910a0e426eec36b07aa0f126edc65b1bb326d45604dd79032375632d8dd395ee2c7c55f4dd18cb6373e1cb8dcd9582372e5768a509b932ce455d4dc787de25826e2c3971032370e69e8a4e9b8323944bb4dbf968a2d0a6dec71112dd36ee28e883e9b731f8c40c4db78c2e1f6a6dacb53004e36b61bb83750049287e5968a1e87230f7c4ae4003800609bc09e81d1022601845ac802d005200045a88b9107220a9c5128a27137226bc5a18a4b1b6a2db40bc83731b5a27d41e485d9134211a424489cd1732024c19589849b6b36246d7cda916d1368e1b08396872309bc6d1831d1b122da40308b5900022d446d78093139a26844fa817906c236841c88db3882236c64dc8a5c9b5f17646d74dad86e636b41e44daf96b62d4c1ef83c708fa11ec0534dad96b62d4c2438485014d36ae1af894e9b530d846d3c02d00560e5a6d2c3df12bd368e23483df078d36861a381f5086a0f7c2584d9f8a6a36426cec8790a0a15fa6cdc86512b536662aa8d97936a2a4a6cac8db12ed35fe29286810bda20fa543cac9165e2d2251bc3eb12b9288629a885c9353273c203cb2d150d000e0e883231afe101c207826f027a044c031806116b2000c0008b51146e05ec4d48b790c5a28841c889b9158a2c843b78093139a268451982d51b171fac4a74d8396e2147c2aa476f8c5a1dbc2928680872300b40158a490722362a510c62d064609bc5ac802d0056000c5a88b8904f6287c4d289cf01261dbc5c88d8916d20e445248a4b137226bc5628b21151a360c43886810a2621743f0894e93530c8c137811300c62d64016802b000600045a88679023a27844f189e5134226944d48a33139e288416a809304f61fac47c8b911b122da41c88a49149629444dc89af136a2bf45468ac11b2a360e6c18b709b2b1ad46ca8513107d3656017802b1b221a845ba86230cb5364e313865a9b2318e435486a09b1f243c4a24d83805e00a46c14d8d8c4e2dd26c0c45d096128de191826f0226018c5ac800316a227d44fc89a1135227344f08a1d146e024c16a8d811b172da45c88d8986d60f641e24d8790d6256a6c2c45d12ed360609e802d00560e4452489b915fa36026c1c5550bba15626c0c00300022d4408e827b0a4a1fac47c883e9aff018c0308003000205e416989f91afb2c6451b4d7b86c210ec1c94d79968a2bf26bbc5d1010135d627688189ae71f8c40b4d71820219c26b7c459010135b6313894e9aa7171c6a94d6b8c721aac34f4d69906620c42e988e90101359e41988310ba614226acc6011ab1359617388bc9ac70d0c48880a69ac3241c45e4d5f8fca230444f4d5d966a356e5a28b089ab30d0c0534d578fca229a6aac2e10865354e2e489749aa3255420f87029a9f123424580a69a9b1ff44ab4d4b922a263a6a4cb1f1605341668280109a8f038432c4d45847a20d26a1c42d03e21c0a6a0c18f0e0534fe27388149a7b26cc57b4d3b89da195a69cc6850cb234de6958ac49a6b235445a4d338f321e5c0534d318ffe255a697c909132134b632b8d2b93722ae2689c0110496344a694c7410101349e1bc837b0049349645b88bd062a17240404d23847a08ea690c9cd1a3f01b468ec9a11381266e4cd80109a3720142d188ba9a33201440380249a2f03bc68ac0111a2701b44cd8b31137d3446598899a91c72a5c5988aa691c3238c47080809a1f16843cb86fe9a1b0db4223842c9a17254c67a4d098a6a1a72683c4ed190d3416049899f16662732681c9cd012534064b58cff93622cea67ec4cf099622d267dc6430c8a009267cc28110b933de09386a099eb0a1c42e4cf3820e19ca678c19100260202677c03301a206cc0c880950101) (ReplayFast.packedGroup 6 0x393c4ae847b06d636247198abb135e2a346c14dd19c4e11fc5cc8da188d2018252ec43b082528ae73c898293432bf45a28a8a800300a4015811310ae00041ef8e3916da26840a68a2b14ba2da2549c6251ba129761ef8e3916da0d84016802b00520e5c5248a4b14a226e44d789b514ba289c5468ac11c76399c1378b65078e0a9c2348da1082528ae42b81131b4a0f7c4ae8029026600b46fb8d8906d611ec1378e4f16ca0a8c51689b51526360a4d0c02d005627a44f689af1366292c5158a911c5e2682728c62d0ec21b9a71bcac31bda0e6a706c953116d36be0c7870899f71904728485796f2044c42b83cb12ba33ec5b483cd1c6d33ee1e5895d026622144358e0c96b32aec59c8ae690af2de400081131b4a1ac43558b8116ea215c2348b59158226d452883df1c72389c6d78b6c96b32d6c017802d0056009c32f870b0e422e544bc8975086a1174230845f117e2da4040839b11de196c5278b85129226cc57b881a90af1aac5ba86b117023a0c5cc8b5910ae33ea741c6b117021aac5ba86b516e200bc015802916b23a0c32f8ab9157626e44d78b43151a261c3af87b10ec615445be85130c821a92741c02d00561c2c3908b9512f210d422e844d16d22db41cd8361149a104c4d88a6096b300bc0158029029a27a44d78abb0cbe1c2c3908b9512f210d422e8b589d0313242a0485590aa255a73fc901130539f63af89869cf7239c0404a2f88ba25e24dbc9b7145d28a65978a289cf336fc5784e779cb225ba73acdd51ae900060008b909ce700bc0168db89ce314144174e6f91d6251a736c8e7128d3986239842c800b23ac725400388fe37da000c003000a044c00084691c4e2da41ef8e39078e2db4200895d1b520f347328b6513722bf47364e5999fe2932000c0050006044c73083cb00022e6423f8e651c4e0f1c4dc8b6915fa0f344ae8e6d16c936666cc8b0496a733fc55e40018226000c0028e61079604cc73289b915fa2d0c0008e5916d1018e3f1883e80030744089836b1b12389c703847b12ba39b40318b6504de00b40148b53152626d45168001054139b61378287111221fc5c48b71170a147c735c7e3108939961e58133151639945b483cd1cce2d92734ce3316e9399e731895c9ccb2a2c1b58d891c4e381c23d895d1cc6360e0318b5396a600bc014802710720a4400f8229074a0ea422d810d0d82360a731c02f005238644448d8317113986014802b029a27b44d98a2b152238bc5b48da913d226bc525802d07be38e45b68405072d38e62398e389c6b0a1c42d4e2f805e00b40148d8907b209bc4ae8e35054638bc5b84b599b522da2030c767130d00060308b5900022d444c389850ef21dc41908e309cbf39345134da38c0225124fac53510b126866d18b68800b01840e8800116a204744f089a113ea05e400181131722001423484011c4e2da46d483cb1cb30f3472c4e5d930637966df8ae49b5300b40158029029a0e6c4d2ce5313d101964c88de5132500165c8806103a200045a8811d13c226844fa817b02f2278c4d289cf15322de40018113005e00b40158da90796257c35886ab17022dd438686270cbe2ae455d8ac1137226bc4da8ad116862b9c5288005173211fc71383c3078e2da41af83cd073225745b28435055a12a2002c06516b200145a887630dca1edc2ed80930b1a23fc4c54e5b867e029a72cce4f16c934ae6958b429b5300bc0158029029a27a44d78a4b157636a45b48e070d621aac5c08b750e1a197a72bc7bd1cab17844c14e35805a00a44448e349ca72ce45254e518efe1a7a727c88512b9393659c8af29c9723b404049ef95da27ba724c88312b5391e47b884893e72cc44f94e45930e17b44c24e438e1610d44bc4e418f12264a71fc36d085938c6049817b139a358e59989f480c721ac5c4400383a2044c09e800300c607d46b18b811c6211a423f8b990ece2e441ef8987168626e45128a8b157238ee017802d005238cc4af8b750d820a8c5b88b650aaa147c70c8b889c6f22145b24e31805a00ac0148b9107be389c1e183c716d20d7c1cb8a4b135e289c257895d068e0ab471d4d6383ea01845ac80010f5607fc500899d13e605e471f8b911ac62e540168e371c6235ec5b44d63805a00ac6b18b6906c238dc1cb4d6396b62d4c23d847d014e009c22e836b07a612c41d283c5061608a415482670522239430b88631ac624f271fc02d00562e441ef8e2709562da421a8e37073538f634085eb130538ee14e8b649c730dcc1e14e37805a00a45258a51135e26d45138ac11c662dd435e895f07c638d61518b649c6700bc0158e289c6300bc016802b005236241ec895f0d7a1b1c5ba8b710c4a196c55d89af144e2a341518e2f8aaa2d9428f8287171138b63c68d4a9c57141c0404e298c4a196a713c36b07b20f0a712c9b31455388e4a78e2194922d145904e1f8f2216843844e1d889a0dcc21644fb89f619b26f9c8f10101018e031846916f204f40e8811300c200bc016802b005200045a88b91023a0f7c6fb89e107862da44d0835f12aa36d41cb89f5149629440bd89af136a2a345608d9316ea1aac35085130a5a37ca70dc7210cbd38664398e1787ea257270ac90f1321384e29d86a49c231d3c4ba4e0f86ba12ba704cb39166d38164d78b3712dd38066df8a4880c72de45c88003027a)) (q (ReplayFast.packedGroup 6 0x3e347c289789f230a344304f8f851a21727c2c07300de3e127c6cc0f0fca3db4099839d1ea63e240708099012a01cc0378b5f12f21c2c3338bf7021a008406a80d10b4e1c243d38c131e92206c7c5cdd30cbd3e267c48bff0e6e25e27c4c0b9016a026404a86d91f12199c35387a90fb53e2636c80e1017202d404c809517ee189c7978bf30d5e1ea43ed870b0cb22afc7c3c9b315ee205a7b9c6b11ee62fea7c2c6670ea93de63f288169eef169c3844f53873a22fc60788c112ee305a1cec39d18253cbe79784ed1ba90e7609980e11eda303c3f2809900e601bc5af8f7717f61aac7a48bf7022204341ce801f0042035406885a71ef2206c57b89b3157e196c32f86270e163d4a7bcc80b017202dc45f894710d63e0a7bbc4350266202c05c80b700de2d7c7bb8f79117e251c4ba886b0cce0444086839d003e008406a8f839012255a7c0caf1102d3dfe49389449ef310d40708f6d181e1f947bc881715e22bdc4dc89b3158a2bf4527888317e63dfc4358c0a9eff147c422883f04de23d447b8c1b131e1d7c3408689129a044c1cc8d8917d53de67b68c0f0fca205c57b89b3149e3de44ae4f7d8a3e3dee47b883e9ef310d407083cb07420e6c5f54f779eda303c3f28c1711823d7c59d89b115ea205a7bac76713053dce36386bd17e62fdc31284ed1baa206a7b8cb5312e13dbe1ec8bea9edb304c7b683f507d62f9c1248bea9edb304c4ae823d18263db45f3824917d6202c05b80b500e601c425884af08ba23cc43580b9016e026404b894308fe249a7b6c0b7016622141614cff99fe2bd27b5c4351eab0f647aa4f698a3e21127b3c8f710813d961e984b09ec713ac40a4f6189c2145c2aa4f5d8c5e266a7acc8c112e13d4e3838bfe9ea33d4c7a8865909ce3d327a0cf4117ce09247ae8f589ebf23044b64f5d87a62faa7accf4117ce09245f58b37047a303c7ac8c17118225b421a8f549eb718a43158d149eb33d045f3824917d608f422e8f549eaf038475a4f5586d60e927a9c7e5118613bc40a4f518fca205432f8657118618a47a64f4f90d62572793c0b9016e3c9a7a6cb9f16b602a407280eb1a293d2e4358d8e9e931ad43558bf309da2fda7a3c8f510b1267e599899e9a4334840494f45914e22842da858a9e8703a41ca4e2981da38a27a0c23d1e7a304a79fc47f13213cf605b80b3110a0f8c1614f3b86c22fba6c7c0b9016e363a79cc75f0e0526fe4df806c9e6f09246ba4f358fca243c41f8c0a9e5b1d7c3b18f2c9e671894798c0ed0cb13cbe27688149e5b1bfc5ff4f2b9baa20524cec6810cb6144c26e8578933726744cd4f298a3e1a02793c8bf128d3c9659f8dd90cb13c8e23f84ae9e4303b41ca4f1f89da205478ecd0115e93c6e27688151e33374c32b4e1f8c82387a78bc093120a274c5708b1a9e2b03340bd46f592ae135c77b86f512e93c4e16582d10dce1b940b981770b12161468a4a9796622a5a788c4cb0b8a143a787c229076e0ea2786c63b0e0538467858de111d63842785c97912ee1d440024f098fc61f9466e890719c539b630e8e6c9e0f0f6c782c287058137862308de09e07173c2e5882e9e03190431c875a9dff244c145885a9dfb0f6c1e04ef99df23bee3a588ef12e93be66f9897512ee1d346f04ef79aa61692758c53d1d613bd62ea80810e9a23ca779c5d10a113bc6321853b10b21a944898911025e029a777ccc50d6232aa776ceed190e1ac46414eed8d6a1b1c6544eeb8ba2143a774c91312893b9e05a80b917f6300c35887dc9dcb011402486a5177d3b8e0388073017223cc4a34edd9db223bc4788edc9dc31fdc4194edf9db223b44758edd9612020476dc46112f13b664ba897708be2c2276bc3cd009a053276accb50d563292769c763197d3b4632087090dfe1a9406b874303213b3e34f85610d4934a60f081ed09592c263a18d288dc325c459a89b916122c8444f86e1129d3b3623f89929d970fcc10881689d931b243ee4ec788ba0e9a74ac53310b1292e74a8a4a9bff1ab46ff4ec58f0e1f52761c86d10b53b0613782a29d7f21bc4a34e4b837a17547254ebd86ba12a275dc46907853ae64a3833712793ade13f83c495232c7c5484eb586d60ea2759c7870a621a8a758c91110b13abe45f882e9d5b141433b4eab971a23045c24ea986220202753c3e512bd3a961f8895e9d471ffc42c4d999b3220fa750c9b9158a1a0274fc3cb12b93a764b58e9b9b7e2cd2749c6b912c139a67348b909d1326e457e88449cd300045b08e9316f20f944ae895f1d121b147344e999212263a749c00116c21ae4749895e9d2f38044c14e959672289a749c00107ca2d82748ca870d013a3e5978ac89d1b34dc3404e8b968a2b12744cabf13662bdc7394e879af22bc2739c86b10ee39cc5c4400180022e42739ce73170929ae049846f13a22c645354e8584de211a741c26110f620c2733c8ed08c625da732c51f107d398e31d89569cab1fe44ab4e3b8ff2234c4184e2f93be2cc45004e1b8bbe39526e8c3e71c1d265e1f389969b07181c2a84af3805e00ac70d4ae386da111c1d249d587ce0d7425349ad95c6215e04989ad13a9000642b80010796360c5b483cd16ca00bc016895d1cc6386443f8a8d17122e144d787e315e620626c1c11310ae00041e58e651372257c0998b431ba22e0435e8b751c4e) (ReplayFast.packedGroup 6 0x13b47d989429e831f944468f2712b63d047a4881a9f6722fc40a49a99352024a7d8c6b512c13ebe07683969bf337e45914fad96923eae5978b009f4309241c98dc31ae93cd646a89269e47049c1ee816890971ffc45a416382b201cc037875d0efe1d6a0acc099012a05647d087a682b301cc03781590eba1e0c3ad4159812a02647d087a10de23e640b1875f02b2304c5fb83df06ea25744a98bfb0e162e8c5af8877180e19844258919181634dc5f985650ada136c1bb80249097254c04b8071132222f421182e882b3058c4ab809501323e843d086f31f3202dc05a8ba316be212c79a87fb0ffa00947d286d11e46057c0ac80de9f4b0f7c05b80b51e453cd66058bf717f63e643af870b016e02d46038d3717e63e94609866112b212bc258898d08f225cc79a4fa9803e0084404484b92ae363c4258f3e9f4f2b1c59c8b229a6f189428f84ed0d0234dc32b4fa5817202cc7d184d5099e15e27d1c0b9016602645d1807316be151428785789f431f047cc4f9f86d63e763fb89569f33369460949b5872e29444da8ac11f093d46312887d10ca2fcc605851f1d1b3a347c24d3984920e6a37ac2491b71058e5fb8bfb0c4a1d7c38580b50166026404a807300de1bbc3ad87a90eaa3e643e086f502c6044c7d28f5107ae05ac0708d389ea302d40598fa282c702d40598f5117c6058c7cf8ea518253d465fb89551ea225dc7ce8f8501c203b45f583ab00e22d7c1ea88e504cd3e767a88f9d016e02d42564f9d957226e4562875f131a25445fb8625017202cc0398b5f0d02144c1da88611816147c5f985770afa209c266850e9ea302dc05a84b08deb1bbc7d4807300de1d543e0875b012a02643d48f9917fe25544a88bf717f61d7c38589731f423e745f18fa50786264447a80990dea3e9c56289b915723d447998bea9ea32b1c4d78ad30c4a2e7c5ad80a9012e01c4229839f17de0ba445d8c0f1e262b1c4d78b2316162b144dc8af11572195c26e8835180e1f946b688a106ce23147a84fa7932210d404b8ba31f4e2fac1e483d5121e0a427d3c62501da3e146e68fa69f53025403780dd03253e9e05c80b3012e2e8c03883cb072a0d843408bef0a260f2421982eb1232302c148851f055e15f45f94fa5812a2e8c06c81309f3b2fdc05a80b31f3a3e8e7cf816b07ca304a7cecbfb016a02cc7ce83d702d53e7631280b5016603847ce4fa1817202dc4c689429f3b3e141d08ab902d226e40898f9c9f3f01bc5af80d5021d3e7656286849f33008c00f86ef00e601bc3aa87890c953cd64ba8099012e01c479a82e9046e08e437a88b49e6b026403988b9116e1bc426c85a49b5702e405b890911aa250a4d9cc0f0fca3db43308f27102e2bc44dc8b2115fa267440580b9016e02cc0398b5f1b1e251460588f5107e144c28f8bf30d8215e45fb850f099a18942678dab12ad2676330899d1eda303c3f28c1b1e6a300c36586c70d7a2f8c5f98bf701da18942768d7517d62bc457b89b913662b145a18abf0cae1c2c05c80b7016a25143ed88f50ebe3e564c5868508d2044c7134f359836303c3308f6d0fca02e405b8f27102e2bc44dc8b43128a23d47ba4ee391ea2502330cf6d181e1f943308c1b11063e545f988171d0e3df2330cf6d181e1f943308c171182205c57889b915fa220c7718bf28cc33db460787e51f3a205c45f897511062fcc6ba8bf71e6a19847cc862d17fd3e7657889b9110621ac5f98c0b1f26188c312862d17ee3e645ff4f538c4a195a4cecf53110626747a986c117ee18947b68c0f0fca02e405b80b31e4e205c5788af7137226cc57e8abf0cb613742bc85131b1e25146058f9b91ea20fa4cecf530d822fdc60d86c718061d9c4ce80b9016e3e6a4d8c8f51305267631280b901662d0c5a489b913622ae4564899c9f37260c47a89449ea72fcc7cb862d17fe188c6078f6d1ea62fdc7ccc6c517c62fcc0888f6d1016303c04a807300e201bc5af8f9911e61cf433a89790a16132c26780210e0e255c20f81909f331f9405c80b7128e250c442886b11ea2f9c605804d0a3e20fc57e89b915162bc42aa881709ba230433a873d182d3e5e6078f6d1ea62fdc79ac6bd18063db460787e51f1a3cd460d87671f2a205c57889b9158a2c845a18685129e044c1af83c308d2261a7cac0b9016e026404b88bf1e4e21ac49389429e6b1af46018f8d1eda303c05c80b712ba21ac605851f1f2626e45788d73117e23044a18c1711ea25d479a873d16062ffc4d9876115961a027c9c51f181e1f945628afd0d0220fc3af88f5131d3e367b68c0f0fca02e405b89591e4e251440b88f515e226e457e8b431eea306c6c7839c9ee70f8c1e24f538fca3dca088cf6d181e1f94070811117c63d4c5fb8c130d721b345fd8bf31ee718942768e749ea71b14609411181c23d4c0888f7318253e261f7895c9f0b189432c4f73981e1f947b68f731806305c40b8af115ea26e44d88afd167625ac3908bf70d821aac5f98ee317f53d2e0fc87bc9dc701cc038880b11e6303c3f280b9016e3b8c4a1886b11ea0e767328c0a8223202c099839d1f0a3d2c0378b5f12f2199c088810d003e008406a837112ae20246c7890f10da263c3e086d69e9701bc5af89790cce0444086801f004203541b889571e9620227bec86b1efa302a7c2cc0f1eda3d4c3f2839d1f12))) (q (q (ReplayFast.packedGroup 6 0x114c0ac870b15fa1b045f9839d12b221dc60389b31d32306c3b38fce873b305c1ce8d1918350e7660b80b9016e263c4a388bf1a022c041ce4afd958a0bd43998c0309b2114c0ac870b15fa3b9e43b895a95fb305c33c8c0718161f8c7c58bf30a3e2bf4773883e9f17220c8024ee795fe2c0459c8b2f166e2d247ba8c1b131e24246078dad918225aa57ec8f5131e306c3b383df1f9d2aee137884485eb305c22984d902b202e405a806f00e61c2c5fb875d0fba1b2c3638be317e6302c312851f15fa301c05c80b710ee251c4a288bf11a623d460787eb05ea2ce457f883e85eb2aec59b8b0b1646195c32c89711142253c27484df04460bd47a64afd817202dc3f184ed0cae2ae455d8b4516722bf4546883f0aaa23d40268be7110a25126b0c3730791136626c8d6110d63ed26b0cee709b21ffc562815900de01cc3ae863b12ae36b43ff85a30e1240542148d609dcf056405c80b51dce2fcc36387dc9dcf114c0ac84d9158a21ac33c809700e22e8c04c8547120e3b9a7a4cb530cad2af65978abc9dcf1ffc42c853f0046191c2d188bd0e120ba4214895689b321ac26c4ed19ba6205226cc4d912b5349e1b9895695eb2cbc57a4d198ece3f2a26cc45309b20e42330cacd15da2d344c144d990ca19846034453958a05645fd86411826349c352845312ae0ef426c8c0b10d6217226ccac51dce1cf45fb8bfb18263e6435c8be30c82114c4ab8ba302b2349c04a836b17d603b45af900d181e1c2c3f58d19180e3db426c4d199dce3d4460944d99e923e2c40c445397f605646098ac50c82349c3528f990d722f8c773873d17ee02540378b5f013201cc38587e112a6346480b9011021a1fec26c8c0708a63b4268cc159158a2fec3208d270d4a2d7c5d1812d1a31404632086a512a61f8435c8be317ee02540378b5f013201cc80b85a7021a3b4480c8c0708a73d247b6881915ee2c7c55f865f01da2fac1ec8453074d349e5fd8c131f321ad47738ba30132404426a8d26a0232b145fd864102b240444ab4d279a4e15024f5cb2f13d54046808901d1b593fbe7f78b4aa03b13443844ee79826056480e87ab1dcd40765fd8c1300de01cc7e1875c951f2cbc5474fe98d523fa280dc1a50f71349e562864102b2025c0388b5f17460264039853b2036255c69390150e12169c46a8907116e08dc174501b909a214c7a0501996be2e8c0128dad1a99405e01080d71eed22ce4598432a02b0254037900ea0270f6c2584dad96be2e8c6d65011812a01bc1b9900f86ee0642806c6410d4a04b41b983751da2168c012500b91ea22da804c3f3094d2b165628c12a00f35245655005817202cc5d180990afa15fc27b8544a00702e405b88f511ee250c46a8c0e9e6b02e405b809701323d0479a8946a00302dc05a84691fc12b165628da49fff02e405b88f51286378c46a8c0b11ee303a7fecfad13053e5e140885a9f2b11a41e04f7d90f239c27a8c8e5017202dc43b89469b9718e434e4ac582b23df43d58ac51dce304a5a1cac11b960e52562cf7d17fe0564385862d18261af436586c717ee2f8c5f98f51180e13b432b8ab9168a2b1457e8b431ffa306c3b88d371816378c47a8f9517d603b44838f969ffb263c47a890f18163f5628f80629ea3304c039806f1efa1af43ad86c717e61b2c5f18bf717fe18b43858fd518361dc47a88d8117d53d460768f851ea22ae45a28ac516861a04289851f18161fdc4d888589b0302dc05a83eb1b01192e00f80230c953fee1ec8ff990ee25727fbc879128d3f1621a8976939f273c049439d91ea243c7e2839c9feb218c4174f7d97fe01bc03987551efa1d627c6c09313a22c644f2811a9efb300c0ac8c130d821aac5f98bfb0c5a1d847fa8f8d183602e405b8c0b0a3e1a045658acd163e2bb45818b4d1fee3d044a1887711aa301c60787e31ef93fde4d88c1a9f1b02e405b8de310d6241c4ae894711ca3e346034ff58d562fec3608bf3131e23d44878fc518163fce28f8ff18d022b2c7f7cb1f160620fa7f6c09313a22c6450381fc9fd70dac4ab4aeb95da2baa7f4c6391a1135766ae88a09fcf25542d18d1b08521c227f2cfd90f713f8e45f88309fc30f7c2574fdf886a25ba7eec43b12dd05667ea81589fb712244c84fd99d162b927ebcc0f1212250a7eac0b7016a11fc25783df18253f16487890918161fac6074d118022344450041599f8a056404c80950f4e1ccc3d44fcb817202dc7e54fd39bda0e4a7e8c10702d53f167e28c129f9f02dc05a84af096211a421a89871f9b3a6c4b74fcb928e251445f88f51f9325ac7e3ce9b13053f160ac8fc38d5636925f7c47317dd3f063dc896f1f7f38245734fbd816a02cc09383e502d13eee3f5883e9f730dcc2154f9b8a263e6a4dcc0e113713ede08083aa9f53049c6ff49b989ba19ca4d7cfa912ad058e1248d7282b301cc037815902c61e243c9875482c7058c0ac8bf70ebe306c4d78fb511aa02e405b894311ea241c6058983168626e45788c131106221443b897717e62f9c603845d09da1f8c5f5824910313a9635c8ea49f6b235405c80b7128d26be6078c1b135e260c47a88f71816378c6094f41817202dc4a24de3817202dc4358944935f02e405b8b43168e26e44d78af118263d0460388771bc53d0644680b9016e026404b87e51e82220c4358bf3124e) (ReplayFast.packedGroup 6 0x25e478690358dfe0c540da8d53010140be3fb853310b9406e59d8ae90e4e406c4b74f8f90063e3a815c53f0be618044a05029890e3562813c7510e9e02027e7c74b0e9a020278dc7650f7a17743404ee587520e940df810c9cb711f409183c29acf359c6ccc0371065173e2e78620876b1f8c78d4065876a019402280471b122eba348c8851f1101968168fa500ca123c3484d6d9646253a6a7c5490f692bde2768c848d233e948168690958309544184a53809a36621dad02d1f4a19e41da87930c82264c4c78ee5122e1a4624880a6876b0df4348901f15ee0ed4560801b003a2d5c5e5887711ca25744ad897512ee1aac35881c31de6294c22a87551c42173413282b1128d2b068168fa500ca1a4457b83b5205a407c7d28d4f2052294c35586b912f225dc38588e519a232e46698c75193630b431387eb06c203b456086588d2340b47d2890f1bce361c43589910f3a1a4442f8b03808e396a57bc8d512123f3c4bb43b59f4a0ed43559027089a40a21dace5f205a407c7d283b5117e25d44bb870b14a6122c5818af7176e2f0c5dd84ed0c4e195c560cac11ada2bb459443b5a05a407c7d283b52056122e48b848b132140ae581902b15ed40b63cd8d4aa057397c81543b5a0521aac80f8a5312ee235445f8fa5205a243c6f3886b13221a444ae83b510bd40b672f9033205e264c6a58b03092240b2819c9172063123c4c8502f8f3a1e6c72f8b03205b029c815cbb7178640345dd5029a03e294c4bb88e511aa25e43858fa51b0e256c4428929131e26443c9879b0f3a409c24780a7179e2edc5e18bab17a62f2c5dd82490fd6189c80c50278c723c2c812c033006e19ca811cc6d18d631c4810c6271a75407e35a8e4894a73f3c48b891512123e9433c8a53203e1e4c320874113263b9405381e903da1c2435284d10b4d407e22f8a5312e61c2c6ef8fcf122e2454484890f06fa3e94766879d014e006c5ab8bcf176e2f0c5d58bd304ca378470887eb0ba22eec3138e2117964076124901989da2bf2710c877106d294e7d28fcf122a245c581867912ea0c5447288eb125225744ad83cb0d72294c3c9864113261c0c0f481b519e134ce320870296070d7c1b08d3294a72c0c484890f086a294c6688cb9185a334c07687eb1ada38841ca5017934a0e527e7cfa51322263c3cd879d1f9d404631c86ab0ce1403627690191ad93f3e240845f08c212540538b57000a02044ba8f358b9a250a699cd3315ee0114023839c95ef029c6a78af69a672ecc7e74af78f3a264a529c975125225741e5895b117e243c4848e5f086a294c2768fa1102a2bdc58f8a4f072a03b41f18c1c94a725d44758435122e24544848b731dda2edc611800501da06d41ca8d3314a6321453886270e1a2b0c32c4b03922e24544878b03201a25d44948f992022256c3558cad121e245448b8b031e6a40344ba8f99202224a44ad86ab16f6001422b8c6f06c225741e588bf086a40141f18c40a00b09248028162a0232f5c65880a70c7219c48088674a02b2f5c053501181361aa43ce8e81132607b4352500d922e245464a8bbb1f9f029c7e5c79d1bf312444c94b03921e242479a8e5f122e245447a8b03193e2eec5bb8bf517722dd464e80a712ea071c45f88eb000a066422b81b518da0d846998c970c5a4032699cd3309af1c0c38284d70b4d2c0e48789091cbe24545818df912e9397e3f187e519b537e67cc88eb0c7619d401b8fb5000a36ae0da8706960723d44878909122a25d47e78f9912520c5445f89171f9619d433b895112aa18f431f8b0319ba2f3c5c5895d0d8a1b040128005079630bc645845705da0f8c5c5837d04da312411d8249009a09bc40b8e5f05452c0e80b86c10d7a2c0c5b98b831b562dfa581c6bd0d820c5445f800508ae0bb45818c711f4e0d84691c51f129e37e441f4b039606405428f8ff10ec240446394b03964e2c7c57b8b03108220fc137851f176e00946918d72a02f22fc5eb8b9318222f545c88ce3197e029c00281c70332115c63d8361201b253c5938b23163e2ce45878ac7113e22843b78585059640727e5c8f5121e242448a89751f9e24a445f8435122e137401b80050332115c8068fcb202e256c5eb8c1117aa2e446718cbf18f6029c1b081c7129e2c9c58f8af7161e206c44f88a10496161c2c2901d859e34824e5cb311395405e26e901720332c9c58f8af71029405e80a86c1202231ea80acc6b20230d844a7500d89ba337463b895d06c20f2c1f18c4904922054802cdc307253f3e7cc88eb117e188c316867509ba00dc0028fb50ce206d43838fa719763f2e28f8e869f6b132c2d34fa7997e1b046424e87907e3a1c40a4f99806606fc0024f35922e24244878cd517962e1c6688cd319361fac4ba8929000a256c22b81b50d561b0435e8c751956322466283610a3e3cd47c986230c5a32e469987029f27253c7d386809e6b1d7c3b08f0d197136ae28f87611fe134b601980370ce92c565988b149a330bd46094d0186c20e4a57ec65709b3374c40c445382261a1a1cec48907910bd617a84531ea2301c26c8dab13660e7226ccac505ea1cf45fb8f51180e114c39b8c0309b2302c3858c1b1e6a1d9c4418d3717e50e7656282f50e7a2fdc7a88c0708a6189426c8c0b0e16256c4418bf309da34b47c942f5958a0bd43998c03182e)) (q (ReplayFast.packedGroup 6 0x2ce61158b38975f1fe445b8831046e2ce25d5c2491af52e9e378873f168a02025d1c10117430ea41d3831104cd2d5e285866c96672ccc4b54b45916a0c2445e4b39860a0992599cc730e2231c2598c2471ae52cbe4008ef0965b0bd44ba402596f60092593cb77164d2c965cb8b2496432e0c5904b1f97262c7a58ccb9b16312bbe5c78aee95db2dcc5764ae196d62b8256dcb6315b52b5e5c58ad695a72e1c5694ad196ce2b42566cb6f15992ade5bf8ab6965711cc70e40a796be029a55acb5f156929be5ae8a6e808700c4021403996aa00e2594c03520d10166018805880ab00c402a40578062015a027c0ab009d01460558050809f00ec027405180760142053cb57014d007600e80a68037006c05340198032029a012cbbf00492c9e5dd8024964b2f6c0124b21978e009258fcbd700492c665ef802495df2f4c0124aed976e0092570cbaf00492b6e5d3802495af2f3c0124ad397960092568cbab00492b365d98024956f2f0c0124ab597460092537cba10049027604e80248137026c012404980920092023c0470049010e0218024807300e4012409f813e0092022c045004901b6537806c802329bc008409395c2024a54fcae1153d28265708a08938b2c644e249ab963226aa4d3cb19134d2a7658c8a9c94272cb450949a3965a268a52ccb2d14b1285e5968a1693c72cb44f149db965a276a4decb2d13791fd659987f4947f2ccc51f4ab396662b6a54ccb33153128ce5998a3293b32ccc4ec4a3d966228f2534cb3114d128c65988a3094372cc450d49df9662277a53bcb2f14ed283e5978a0e93f72cbc4fd4ab1967235b2263cb39098d27f659c89fc955f2ce45694a5f9672297a53acb4514e928465a28a1094172d1450549d1968a2742538cb4515a10c06538830093a729c44e941dd94e207720d7ca71035d29965388a6493e329c44f84a0d95da28324e4caed13912a965768ad695472bb456645ef963e17ba197cb1f065d27fe58f89fe844f2c7c113494f9656253a53ccb29129d29de592894e94eb2c844a74a73964e253a3facaef0fe918de55a8636947f2ac431b4a3d955e18da51dcab70c6d284e55986368bdf2a942f74a11954617ba263ca75098d283e53b84c6941b29e42634a0b94e6131a197ca3f065d0c0651e830093ff28ec18042279422089a4feca0d044d27ee507822693a7284c11349d19416089a0eec9ff03b906be4fe81ae939327ec0d7409393a6024a4e2c9d1012501b64e4806c9387270c03649ab938a01b2008c9ab0021269e4d380109347268c0084d65900e359285ec7e520193a1e3f18e869de300747784e4b816a392a815c049205526be06d89ae9f171b047c54f0f86ea3c3a723c7eb1c8d40a60249028a05f219c8174e1790fe385a81cc3752071418e1fc90629cb70f7472d4eff90063bfa1a5c0af069507f605681fc83ff02b40ff40f3805603ca07ac02b01e90936016824c849f00b4127411d807a047208dc03d023509e601f827884f700fc13d45278082149a294c0410a5113ce01784f289e300bc278404f8052013a307c0b10c1d1836058860c80a300a402840f1805603c27d8c87d1f6141a61829068a1770fac57145cf8172173a7dec6b91f793a060248e809de700dc7794eeb806e3baa2a2c0490a8914fe024853e8a8701242a1454180921502286c0370a19016602180588c4302e4310410b8066042a086c0330219043e019810e80ab010c02a40578086015a109c0b5042535660248d58826301140984509806e1422136c03504d90a4602382908a1f00dc287450b806e142a288c0370a2109ae01a826a84cf00d41334269806a09a2132c03504c9412e05a904aa0d700cc8354fb58b8a3ed2788c0371e2142e61b9903aa16f014c0b450b58b421bfa859c5a11175362e3ed87d504221b4a591cb391646362a858c8d512ed42be10584b0a15b180c2fa8944a15724fc2fb8946a15316843ff891b1169429e2d08604961f2c7c58750a5837a1d52851c05302d5428612f82c2949b2cbc526509f8c5a3a42845c771192d2c2e59c8b0a939b06c425549c1a11e23f404989cd1666270484588c9118e01b284ec4f909b5426e0f5842ca13318b464a50978c3a1f6a84ac0e3028d392e4bb8e4b12f1424e46b88d90101272e4e58092a1230c241754fbb8a3e3eea847c727211b110c4b7508b92da25ac22184410e4a01b2844c76d130d421e0748443072942160d58394938f01b457089c6a1071dc4840c62d0d0141fe4a48814a0fb1c4464b507b8fa6251a83cc1e5095d41de7048ac6a0a7414c34e5075841e12b2839c7e31935267e4cf80109a3b01b468e8a429c1b3834215507180da13c44e18a7f965a29fa837caa914fb2ccc53e506d889a25da564c62d165e2b24342506b81a206cc0875069845609aa833c05302c1419611982310855418e02986cd02d14186388896aa0bf08f413782ba966f2ce459b896ca0bb0c14215505b867210ca82cc8891f61415e47b8982a0ab0b9c21550538ebe260a828c88912c1413e27c882ea09b19044ab504b83be06c41094e4f87b6393c650504990fe2572823c59f09b541163168c96a087187c4a250418a0620ba81fc26f02260f1a81ec433085606d46924e7b91d239ea4d7c0dd135d2a0e5988a82a0770a1c1e04b01965e2c044205039851a0f2281bc63b0e7a) (ReplayFast.packedGroup 6 0x13bc306419b839603140cd8178a26f05cc0ba8ac715ce1ed43dc81f50b5e176c0fe8e2f1402280c34184ab095e2a5c4e58d1f097a10d41a3858d059e23144ff481187ca25722a5d0f50a9631a462b8c3918ba317c5b48bad17d2316c62c870d0c4e20446e48aaf0cae1b9c37284ed09de139c0ba817302ee44c43408aa3169a261c4c1846b0816179c6818ab10fd2267a898ce4d0bc644b455883671346447c54d89c30b1a2314598512d8fc61fa488f481198ae317462c86270e1a2fa45d6912c8a970d8487a854b194a326c61f8c951946092464b862d17722fd45ba8b7717ee20447268aaf15621f8c3f387e90fca327c852870b0dce1b940ba8177133e268c54d912f0d022a8c5a68987130611ac2f38d02a25f178c88f858d09d616d440e50a592ea25e423088e09023325c3168b7717ee42922a5c36121ea152c5c28c47179230146628cd9195632e4386862d102237245578ab10cae3e1437386e5097603b407381750b6244c4340912f226b178c899c4f314f62a0c4cd87ef0a5144c65518e8b169a2b944c3846b220144be34086850bc615243da8ae51b7e261c88dc46b1f192046316870d180a2f245138ac715ce2d1c34287b9130e044c0fa81cb08d644041ef84af079a04ec1e3834704de0a922a5c36121ea152c313911b188a31445f28b6517521c348978dc91562195c3f184ed1022312461e911510e23a7a897cc4518821c345d48be50c4e44b65638ae7168e1a143dc8987022607d40e5846b22020f7c09984af12ba257c1e383c30d9e0ccc438912b86ea0a42893cab1168d446e124862721ea446c8918ccd1706300c88b90a5958e1a04342851302260f7c1e1895312aa0dd41bb8bc3224e37844bc90a50955449e6a984db0ba617444ba511798022e045e283611c9a37247298ab10fc61f9c3f48cc7224e0f2c4ae8871190e13b488b5129917e25d2893c361072e340407780e7086a10dc4d1897913861c2c88851238c4e0d843869123158e2b9c34086850f6a1ee42ee8e690396449c1e68e2f0dce2b5455e911d14ed38be0e5817302ee07f4717811aa24f02c42ee80410492189c89387e70fd2447455c8ac314e237b437386e51a0205cc0bb85af221144763f487e70fc6010432b8f8509da039c88e512781620924313836114ee29e44a78ad51bb237b437386e51f0a34040b985af01da10dc892c1fd1356281a891c70d0c4e0d846e48aaf1562364c32b8f850dce1b943f187e70fd21f9427684ef01de03b40738175223e1a047458ae50f6a1ee42ed912183fa163454e8a06a23f01042f1911d8a520044544511b8492189c5bd8cb519662fec5fc8bbd19521c3488c8ae7168e261c236846b07be44041e690f6a2332ef45fc8b7906c2372455891150cae1f8c1e584ed195a320c438895c8a9743d46618cb71886330465382490c4a152c1e583cd185225744af86cd190a13b488c8ac70d02147c4358cbaa23339346e49117903a195c45f870b12e9152e312824917fe2dfc5fe8bc116fa44545138ac715ce2d1c3408685130e260c089846d08d617ac1ef8857078e2ab4137829f05460d1c25784a903ea37843de85ad0a96183288ac3611b92394c55883971a021f9c3f480ef01ce10dc4cd89bf22271c7c888c4ef0cad443e2c6910d93462a6a881c9932205441e64c8c970ec23252881d0f519d632845c88ccb189a2f5466a8cbf18f633a46588c650e1a189c1b0910316922d1c5a68abd14ee2abc57591071f09440e63d83610e1a09246088bd518262e4c5c8910307960f7461989b581da26d287dc7e721f5442e5d28be1185644046145109886e3452883c7e70fd21b9c3dc80bf033a03b44cd8175220b28040fe510386c2189c3868249130e260c236846b21ee0f348808ae915ce2af47478a77155e196434087e70fd21b9c05f85eb1a094406313870d0f6a1ee470d89c5140e07f40cd81a30dce196487fcabd15a943de4c390ff15d22b9c5268aaf21ee340287fc98708d611b41b087b50f72386c0fa8d0309562a6421a8de11a0216b45248a7114ea1b943f387e50b1938067008986a1fb358c68150fb8fd2341287cc62d0d0943de20086e6a1eb43d487b8cb70ee232a287bc7630ece329a87acccf196a1d8466150f385b222e2878c67309921a82877cccb0e2232fa876c5f50bfe15f281ec2e7207943ae084845b074d43a666787111985439e0f28212a1cb39ec04085071069438e19e83410475438666a8f5f19c5437e1739093116d437684988b4a1b702942fd90d9917a2d1417450d790da216286ac5ff0bf6136a869c049008a1a82868c5ff0a893d9e3f58f66a197432c867cce711823362866c1eb0321432e67390c319b1432604c80950f4d04460888c06a18f397c862c8c11029430e3f288149b3300d46cc4ba7802e1fe45d38bc6a18302843d350bf806a00cc1d447a3900e0dbc4ab479f8f46028c3cf5069813e026c3d34ef18c7a20144ab4e1d83de04c26b6c5010aed2f7e400885897b70e9c1d6836f04cd2f5e05980588adf05ac2b78058978f18ec3fc84ff0b4619d445a8b450e0e23746774b3396662f1c4b54bd38ce607043364bcf86e218fc4ab4ba782b21cec5d34bcb825a0f0a5e3c96d087631743888c5a9747007c1b88ba29787011402383c6977f01f40c84bbb806a00cc1d64bb78092011c4304bb3906a)))) (q (q (q (ReplayFast.packedGroup 6 0x44e64c188f7225f0f7c7a78cac844f089c6618b7f18862ffc62d8cc10a9632f41978b4915ea28a452687e504922ff45be83df22ae257c6148fa7079a44a602688171a020a8c15388c3118a10e4886c31d221334741a5432f930623dc1ef8f4f1975089e3169139225211a41138c6717b230545ca8c4f19da0d841248061169229347478a770d0a1f9c3f4910d0e261c3c8848271a2ae30d2113c4690c5a089c6348c3900c2456c5a48b4716962d347478a77155e2bac340868506be0d9c1b4832f0dca1ed437385af02e609c2197c7130e1e09c60898be9175a2fac5b48b6b0a960f7c8ab8c6312be0f1460f86c104de045c62a85170a36268c4e789c3069223fc167832e844f11a43168361225e29d453c8ab114e63e4c5788ae514922a8c5528b470082450c34289871cd22e6c60d8c510492453489e870b204e1b943dc86e71e260bc42c384bd0b0a072c0b981771a3e270c4d18d0304e2089a89ec24922ae30dc1e68d01086a25f445f8816a25f44bc3f2914d04921fa43f384690c5a01845a48b4d221a29347478aeb0e261c3c34086852286010473491090fca455c89e51298c5a44a46348c6722b62fac5b583df0a962574631915d16923a3c53b868522c30d7c8afc113078545764c188f710d631828adcbeb16d61f942a58c62a26f05dc68a5129a252313c5f38b671c2144be5b38be70fca152c625512986c218b41249137225244bc67680611692443453b512f86c218b48978a7514f22ac453b8f9315ca2a8c5528b4714c201048a187b90d0a261c0fa8e69229a3c4c208843522830f7c255512f84921f948868987229944363f287e90fce1f8c3168b49168e2bd47478aaf0d021a1437386e5008239a40bb910d225d44a61b0862d228229d45588af1168e261c89451418e1e1c4c38582490c5a1f9c3f4914117b230545ca8ced00c22d248ab8a4d1d1e30d43429109879a04548848d00a2831f948a087e90fce09241b0862d00c22d245a38a4d1d1e297c3408685008239a44bc84350732340420980bd079a05d48acc99f13c2046a8abc6c51d4d44f66188be316c6152a89bc24906c218b4326913d14ea29e45588a731f262bc45728a4915462a945a380410d0a39a48a79137225344a46765137a28609241b0862d0dce1b943dc84010732340409a83cb226d44a6124870b225145564ed89c2a25344a440b514f83ae450c020846b130617ac4e289cb13ba281c8aa86e70f7205cc8a7515586c21c4c38789bf086e0e6468080bd079a03ca89ec7e3227a337c8a9c3df1e9d45465138ae7054e1ef48a5c34703ea12ba89ec7e90fce09241b0862d0c9a44f47298aaf22961b9c0b9817708020e64680802b07960f344af80f30d8a275c5d2899aa2971c2c3f287e3049240041ef895f12ba1b148a8854b12f22d8c21a914aa2a321ac66d514f880207f48a5c3cd1a0144f63f287e30c5a2b1c5738b470d021a140eb9143227a1ed42ee914b229b2e6c60d854b19cd452e020846b1e2e260a8a4cb1b120944f63168ac7227a1a028a3c6c1228b21c44ad49a9808211ac4c185eb135214a28a1c0b1015a1ef289ec70b0a262d1c3f2913d2283339c89fc8d512e944f63f187e1130623d489e8b8b1816152c72f513d90d6216289ccccd1706300c62e83610a9633243f28f93226b0f7c4af895d0d82321c28f886b198d152e85287510e9e23846f089768337152c234847f033544ce6628cab0ec232e2898cbff003a006400d8ab6a2472bac340911da22e1ed288cc4f300222a0288bc4c10bba196432b80e70a9216dc899510399062bde3668ea6833743d40cd8af719d6261c5a48b47169a2af47478aeb199632fc66a8cb10c5a1a043428ca1155e364c38686590dca195c3da87b9034602f425e85b109da02c40209131225a30e4811c3611561066e87a8c7318da31fc5b68bb118ea314c6388c6f0e1a261c0cd8627169237245578e8f20463d4c7c286e70dca151c27380ef01ce44e257bd0f515ee2fdc6528b77193630fc5ba8bb9192e325462b8ca3130e0924316836116922d1c57a8e8f14ee2abc3f187e70fd21f9464f90a50e161b9c372817713462a6c897868095ef43d457b8cab196a31046538c591952261c12486270e1a44645a34af78c4a440c6618cb719722df45e08bfd16fe310c5ff8c5b1982261c124836116922d1c88a8abd14ee0f2c1e687e5185232f4852895f0e161b3457b8656a20718948818b851792331462f8cd90e1a0d844c38b49168e2d3455e8e8f14ee2abc57586571f0a1a0426086e50f6a16c42a480e72269440e312910318d230e462e8b69175a2fa44c3870d16922d1c5a68abd1d1e2abc57586571f0a1a0434286e50f7213b427784e7034602f48985103a206261c667912318a1440e1b0862516922d1c55e8e8f14ee2abc6c9868122061c3437285e32239440e6668c450492445a2a5d1031326152a89dca711ab63c4c450454ba1ea152c6398c6d18fe2db45d88bed18ea314c6388c6f0e1a189c0cd8dc9155e408c32b8f850dce1b942a384e701de039c89c8aa31d162d34572898713061ee40e685e7065a43f687e8178a2731a04342912d03a22ac40bc8363134627da0cdcc6d18e631c4313870d17da2ec45638ae7168e1a0434287b50f72261c4c185dd03960cb442b89c5155a27e40cd86e715aa2af481186570a8e) (ReplayFast.packedGroup 6 0x2ffc5bf8b49157a0d848c689490fca32f4852870b1e6246a68d98c28a31b09245a48af5168e2ac48c686b51aea32128c6ca4d15ea257c1e588190ca60e5a688cb49157a46a4688918d0c4e1c347988da50d7230c48c38c2ca31b326c64f918790ee461a688cda50d721ad468883cb079a25748bac877185934465a48abd168e0d848d18b4d15d62abc5268da722ea189c3868a770dce3cc43dc87f302e605dc0ba8ba51a2207f28bacb49149a0d846d38c9b190246348b99174a31b2ee45a68aeb22862d1c52f8b491f5646348bad175193946a65a48abd237646a41e583cd12be1ae435a8c25184634ee313870d1a7546a61248b49149a340421a91a916922934680843708720d841cb8da7169a2bac5a389490fd21f9c8de86b90d6a450c8e080ed237d47068a18bf716ee2ee464f8c2519024294071870b13461ed430589c2a37b1f8c4a48b49149a0d841cb8da7168e257c8de80ed07ee2f848dfcba5222946f66c38c9ca3532d2457a91a9102d46ee1248b4915ea2d1c1b087e51562189c5ba8bf51b4a1ae435a8c251902013440b88c3079a44365268a291a0210e421b910ca37321ac64e5169989e45a462651b7824e05928b4cc430ec630fc386862717522d945f2836122d2312c8db8ab914e236fc53a86e70dca261c4c1817702ea131423588f50bce462c4e78c470fd2268a8dbd1b912be0fdc8db51b98d7246de32c91b581da30728d9c6b91d4d45a61b0917322a631223a8c19b0ea23f0c66547518ea245a463351a78c6a268a3a8c19b0ea2469a8d6c8191a0616fc68f51a9917e25da468c8d100da2c4a8d3c9b91f8644e23a8c19b0ea23f0c6264ed385a227f23a8d1a71da6066c3a889b99f8633a23a8c3610c721d443af8763197232fc3f282490d561a744af8513079626e457f8f7b1b0e32ea894c6ab12b51d4689491a9168e1d4480f86390d5240948d64751930623dc47e898708d611b412487e50c721d445278a491a7a29c440b881911862314448802f09ba456c355866d0e160cbc3748d8702e646be6048bcd1a411d468d7898311ea0d8431c839701c2456c3559011204a19cc3a8874f05ea409c28584c921e2372c0f787a50bea00148d8c35b128546a689482490fca0d847268e531562206425c91af072e030c8d451af8796382c8ad51ad982638428d4c2490fca393440c802f102e231446188bf1ca622341b0863907f626e468086ab0d5a10d421c8b9318262f54608897d13861d4481389a306b60854134831705de028423d8213095944a665c8cd50d5644a44ad8b49168e2d347d58a5f15d646a48d5c883191146a68d48d8719a146a66028bc9170a0d848c69172a34f066c7e18cea93733934729881913720e5a8c9c0e10ce53b4e8c98ed31995469631c86ad227b049c34f4ed3a27a464c769919319d5468e3f891a18c662ac28b2c27504e6341289ed13d22ca33b289ed1931996464c0cd8ce9227a45a28cfc8f112ed463631986350fd623dc1b08f67107e09d4139851d134645ac4cd89cf08da104c21c8437137e1c3c8ce513da31a44f45a68aeb168e297c5a48fab06c218e46268cbf227223dc3f591731ece20fc13a82730a26467c28286a91b222f4c339812d024e042a8cfc63317222f5431a89a31336450c1b08c8f11ca14744e7916b08da104c21a8439086e25f44df870b233b182c3da518da31a33743fb919d1fd2367c4fa860303de1e928cecc130fee36644728eb1105e466428389471bc20d6c813897ca33720cc417831304c946667818620a32f049c1e15195886e09141c94a83950629ea8c9c19b23231aac7734ef791b63bdc8138974a2d718d431981751a093bde47887f912ee0c441838835116e22ec27f85fd1ded447654b89be8337066c8b5911d22ee33a2891c62516922d3455e8e8f224629da88ed17719d645dc658917718ca43d48bb9191230e32fc88e8cca9e8f144c7a3511d86c2202c316911d232645cc6715193930623d466e87f711ca24fc42d883106b60a34132519198ca32fc6658361101618b488e8983231a23d48b9918fa316338a88ec62d16922d3455e8e8f14ee2bac3408685008239a4650870d223946364318cdca3171fe446d88b512ea25dc6a99184a313298456a8f130821461e3fc88db12ea25dc41785d1230b070c3aa518392ba46061f286cea2ff03b48bec70d0cb145ae0cd917722d545ee43b8830a2f30fdc4b2517790ee0e428bac865072145ce3f588f7156245c65a38982a2df08a47c7885b22db180429f516ba2b633a28b4cb6b17d638428b3c8e51061459660d8b9b1c21458e518899b0fe20b528adcc131726384289ec98311ea44e447b8cdd11ca218c3fb882f127a21642828507044f17cc310419ba1ea1e7c1fd819b044e335c62f8cd9195632e41b0862d19aa44a45a48a77170e301c2a58cd30fd6454c6685129970e301c4c183df0a96257466988f710d63342113c79f07f6066c1138ce91962319487a8ccb227a44a465f514f88da11ac690512999d644a4626514d92a60f0a894c64d04922e441b0862d15622d1c4c38a79154a2a8c53a8a4915ca44a47c9513d8fca44e65c98c130a96338a894d14f0d09089e87a822716f632d46598c4117f631642a58caf22722d2457a8a29149a1f941248bf916f20f7c8ab895f184e1b041e6912919054436151910d054d)) (q (ReplayFast.packedGroup 6 0xc5431d8d2d206e1b6c46d88ef010206d40df87070cea38062fd8fb49b571cf44bc843517f64324786900102da01848d484128db71cf44bc8975062a18ec69690370db606fc0408d530e0e1d4606890cc8db70c5431d873d1a5a19c433a86c10ba6142c04084cb1b550c0618a84351a5a1aac808866d12be03840df85d3079602041ca90011c01066e0cd8751060231a46328c5718ba316c36d918da2ee317a36dc70d0c4e1d8c5f48bad0db6196455c8dc914e236fc57386e70dca0e448ae898713061ed40ba85e708d6102c2d7885714ea2a843f3858c8db71c343138763175a2da436d918d130e102c37383df15aa257c55e86b50cae13b462a518d86d20d9c386862716922d1c5a68abd155e2bac32b86e50f6a139c27784ed0bb6266c887caa70c191b6e38686270ec62fa45d68b690db6261c4c1846d08d60f7c4af86b90d6a307c62a80e509da195c55c8a7114ea1b943f387e90bce341236dc70d0c4e2d245a38b4d157a29dc5578aeb0cae1f9c3f487e50dce1b943da84ef02ee176c887430186021b6c66551678fe6267c681846b11fe26126e7c90710b11b6e3a88301193232dc3138c45199a333c1b0819b231a373c8c78cc5220230ac07686db1492294453a8dd90fc2196c32c84dd0e1644fc66487eb198e2194472882e8db7189c1b08397072a08f421a8d9519921b6c32c8ab914ea1f843f58cc710ca459a36dc361072a10e43bb87750e2a1b6c6008b81178a0d841cb8395048a10d468f8d951a06332423582cf11fe10648ddc985235329945a7518f988a0d848c78a4914a229d46ec87e30fca331c664913f0e163cc461591958d72361a8c7c249231a0d841cb80ed236630aa8c6c3cb079a257c35c8c2a9b9f373c885d1771989373e6018ccd188a2e0c1b0910b1992429438582490cf20f7c4af86b91dda30ac27680ed1b9e195a885d17322a6331a180c75103360c04661910b19d545a61249114a2173294386862718a230645ee8b9906c2442c66c9101186e0f340768d111e6245a411e8ab915861d7c53a89f10fc23b9c35a8c93009a052408988771066359c32184c90d4945a6386862706c23444798823f048a2ae46e48a7114ea2b9c37386e50f6a05cc0bb84c50b5e3452885c361049243dc8d98c3686031d440cd830122d13716391871f1a3d370e1b0919486930e5c197c9490ca62062180c301194633046748763065e261c8e091b318690cbe3b1870d0c4e2e545ec836116922d1c5a68abd14ee2abc5758f310dca1b9c61a817302ee05d435c918d1dce335a180c36106020cbc3b1876d0ed6325c5be8bc117fa32fc1a48cb91b8a340c4e789cb14fa278c8808c29079a03b46e1910b21ee3cc41228abf15862a446f68395087226fc77386b5190a462e02684e90c161562885c0ed079a0d843d787230e3e26fc21b8245073629245288a751bb227bc32d8ed7097613ca6e1c76b0eda1d8c3af8623129218a43158dc2a2031ae47734dc397822df44cf823f06c219e41e680ed072e370c52886b513de3214026811d02913716235898511ea23fc8c58cbc9b872ff45e08b7d12b61a7c34e887d10ca044c2898c85197601348b28845029227c45834bff952227b21a4c76306c209241a48bff21ee46a25ffc3490ec61ebc8d4824917fa2f045be8361079a03b488a839713d2292476b8a75190a1f8c35a914519750d263b18361069246a412483cd01da0e5c5288dd90cbe13b480f8c848693252412486510c9e0d2461486b912be0f2c6e24b7f9b860e5a1a4c249079a3712197c361130623d41a48c9716fe2ffc65f83df065e257c65e86b90d6a462c8528c29190a32e438583cd01da092427683971b9a197a1a4c98311ea261c235846d08d20d841a48ca117262f5460886270e1a4704619812707ba0f0c1e3895506ea0ddc023910b0d6e44046478ae915ce2af453b8aaf0cae1b94276889b231e3352885c6a10d3e14ec29b87a501420a421a4c98311ea261c235846d06c20d24313870d237647046d286b9185a442c8c58ae915ce30c453b8aaf11361b928e0c70d0c4e0d841e680ed1e622ae45618a711bda1b9c2008394a37709246d286b90d6a43dc8858c2315d246e6276910d957a195a87bc3cd1a2303b46e78f308693260c47a8bf716ee2dd45fa8bb907220f7c4af86b90d6a309464083cd009a0d2464f90a50e1634448c58c9a9a23261c234824921ee25246888ae90f7207d425784ab068e10d41538a4b1a0134461248af5103213ac886434991ee46e2180cb4d15d62d1c5578b49157a0d841fd8d1119422e445ea8c11197e189c386876314ee3cc437386e50fc205cc0bb81750b02463466a830119c6462c46d897712ea22ec0e18307067a1d5417485d1045620d2180c4c5168e2abc5a78f130fe616142c38895133e266c4df8d03086e09141a48300a31b13143f287e9133e00445018aa103fa1eec2d785db0b1934465a48d110ec6325c8c68cb910ee2ff45e08b7d149a27ac55e836112b6257435c86b5079630a464280ed072e0e5476b823f048a10e43d78f310cbe46f427489be9a23344464b918d197246ec8c38cbca3772ff45e08b7d169a2bac5a48a4d157a0d8477386b90d6a30a464283cd01da0e5c1ca823d047e091421c91bb137e46f48b9865b197613748dfc8651dc146f6314862b133546ee38f919ca31b) (ReplayFast.packedGroup 6 0x36fc4c2846923ca238488a87e514ea188c81a897316120c3c2544f5197c63ef45fd4119879a40dc1e5898316922d3457a8a4d1d1e2bac8b18979086a04641cc80e11ea202cc05a8be302c23ef408991d117f53d468fd83911b4a47cc31286811dbe2e1c8ee88650a3e2e2a08cc3cd005a092411f8245071e04647a88c0682333a3c55e8da523e6450c7c286250d021c8c38f8dc514ee1a1432d8041098226fc0368a0313362a0408c84f303fa15243de516393062d247478abd15ea0f3481b870b05ea477c8fd8da523e618947199162a3f722fc8f4881d102e13b43f291dd11c2397c64691f590e20e428eecb6315ee2dca88accaf236630c281bc97712ea117c38582f51612004c0138015002e2d545b18da50d9a46cc5b980250ece260c5a49123157a13b47a94f87860240dc8ee91150ebe1d9c4c091f51ffe0d847c38979086a34045248db1082605b438187050c82354c5bd8de09f0f476445f870b1dbe2dec8d98b6301da43dc1cb89491f0e293a8fac36112ee25d422f82f51612476c8f8d177170d445618091f523b2445417a900112f2261c21a8b49149a340288ac30123ea22fc1b0911512f210d480291f8a22b0c048fa9115130e11a41ef91f1072147e68fc8edea22b22fc8f4836116922d1c5a68af5149a2bac6d3881712921f948a1911516aa23845e851f586c225dc4ba843508be1c2c17a8d011612293c5248a51006a00dc7128e8b1b7e2bac4c3846907be1ee40fa84af068e0a7c13783c1078e254c0898835170e47448ed51ef89da20728f5c6b52289477611e824923ba47668eb8fff1dbd458e3408041224540de180836122c61d7c3b391eb23b226142349001206e0f7c1c891f523dd47de43b8b86a3df25dc4ba91ef08be00d4584503786c2476c45f91f7149e292469e8163206e47e68a98b8aa06f476c8f488e1206e40d4311864114ea1f94657503792e62c241879036a3ef0d846808397086a03b44bc83df09520c3c8f28b08a3b725dc4ba91db08be1c2c5288b091bb2004c00a801716f60f7c4af86b90d6a2d8c57680ed23c313b432f51d996922934680843512f225dc17a874323b22d245268d01086a25dc45f897905ea2bd41b08da7168e3b7c5aa8b5d23c147ae8b187670ebe0c041b0823d049247ac4c2846920020f7c1c891ef23eb47c48eb8edd206a190465551f3a3c63b745bd86b916c547c64b98937095147be1c883df12ee25d48ed845f149e2c246a48037170e20d443289530ff22e2c1e08b8f23db09bc7b351eb860209248b187670ebe0d845a48b47149a297c8ed91d723d2001417a8bfb12f2190421a870302da400420951e98e863b6a8edc97712ea10d422f82f5072a2c2407691e4a2c70c041b0898316922d1c57a8a4d1b4e370c8ed80830112458c6808397086a03b44bc89770e160bd445f91e12246479e8f18edd23cb2dec8d98b62a3c730b48d98caaa3c3205c4a49114a2c711b44c1808f0112020c5a48a4d1b8636ac1b08da7169a2bac5a38a5f047a092411f91dd23be25e421a83950826104407381c90f721c7c32889bf22c629da8efc24905ea47828eec97505ea477a8edc30113062d245268dab06c2369c8ed900123c634041cb843512f225dc385874323b9478e11e824923be47868f0897908c247628f0c74323b1477e4bb897508be2c2401b8e21170d476e36c830113062d245a38a5f149a36ac1b08da723be10d468083950826092411f80e702f627dc22f846123b62e7c17a8c07134625d48ea88db181d476e8f0823f049208f45a48a4d06c2369c01b8b55170e268c3148a7723b61f8441a51e1800a2c244ba51df8602260c5a48a4d1b560d846d3897912ee1c2c17a874323b60e5c8eec0ed117e2d345758b4915ea476440e84ef228644943dc51db8492476600291d791ca2e1a8eac6290fe229da8e9c80705ba22da8e8c6250d09473e3128a769b570d8421c80ef07290c065b3830084e3066c1388dab19d147360f284aca397007400c8046a3930e540ce8412a38f22842da88a6a38b358c51982d5082e470e05f817aa1931fdc46990c8a3831fe446f8834a35b182c8d4c04d0ab1463e3fb90c990c620c26d5d0c91b55454612487e302c6240c8d650c98c761cf46968c131dbd26e6124881c8ea311846f08d530ba61c1c3a8867486032f9c76f427183361b641808ca319da18ec13887670e633f0c65946db8fc61b6a138c2710adf45dc66b42719946313c2b783cd04e115be6278ca3137232cc12483610ade018423483df22ae257c61a86c1192201343988397149e294471289ef054640fc0a44731994626e46599157186a0f7c4af86c1192201341c8806108da11a41248b95182a2f6407480e30e6210d46808a4f1ca63894548915105463d8470d91650db51cc625584a903ea0d1c1538a27145a394c5758d01086e1cc22b7cc4f194609241b08b49169a28a45268aeb1a020e5c21a8439086e1cc40708c4f182e07d48648c350d8a0fdc339856f12c91cc65ca8c150f721ef42dc806d15be1cc2864c1f502820f7c2588347054d1b6e4358cde86030fec1808c1b0db63292180c3011b5538c61938e30a06f0f7c254503592f225d481a87029e733de464f4dab96ee2fdc76f4cef91c225da180c36107f618ec39e897912ea0c5436d80731b5640441808cef1e711b6e39e897912ea))) (q (q (ReplayFast.packedGroup 6 0x34046d58dc3072a08fc076920d23b2483a6b1c76b0eda313436c8d62a4230d846d5839501ce05ea6b1c7211fba2cec5268abd06c210ec5798bd51822340c6b18eed241705ec07783990cb208fc87b4eed8c56039c32c454d823211b4235920b0a9a311477683cd185646cc90852159a9229ca908cca90c4a30ac1ef8c0117022f141b0843b22ee331412492110e521cac90a8b3b149a3a3c53b83990fd21f9c073899f13c2340c08d87790d0948566548c0117022f144b688cd137e272c6158da507221b344358c87198e484e28d8e90a42309241b08fdd16762bd455e8a771f7a1f8c6438cc70d9a21c44b1511b8fc63e82776c3df188a19341b0843b223630ac0768395149229446f68dd916823f744b687290e5622fc77686790c4a29d432d87e109ba2034662882f12be21f43674eed88760d841ca8a5113de0f7c6008b8122ee33144668d1f140607fc76b8c871dda478e4418962a23731146008b81178a10ec8bb8cc5175629246f68e8b1b7e2d047ee896d0e521cac46689bf139646cc65486251c7b1de471e51038bd61a02748c7791d2239fa2a6c46b08da1b6421d87211fba2cec59a8b3f157a27ac5268e8f1b6236fc575910322360f7c5d48b6517ca0d8418089cb1a06273c52a8d6313c60f440768f310732197c7c2862b21ee310408e82190486105c623817b1f6207ec61e87bf0a9a051288dcba916ca2f94235846d06c234046d5839501ce03b46df91e30486092c2715103a4220f343908fdd167e2bac59a8dbf1676293455e8af508d611b41b0843b15e60c048818be1174a340c8bb8c2d04920e640739212a2072cd46df8b3f15d60c0459d8e8f149a2af457a836123c609247de839901ce440c3b386250d0a450c01e911aa42713041978a76a20746cc88151e3a3c61d9c31286850f6a1a0453a803d222d478e1c8887723c548463908fdd167e2bac59a8dbf16763a3c5268abd08d611b41b0843b1b4e34046d58dc3072a08fc07380ed24221d9c3128685228600f42715211a41a46cc907cbbd17f2138a906cbe1174a138a905cc4d199611ac236846912ce0fec3908fdd16762cd459f8fab1b7e2bac81a83cb079a2f546088c33229617863dc89830f6a07d42f084ab095e272c1868a0108ce06640fe514b972611a43af8767130232c4320812707860f1c352837506ee2f0c13785130a76211c66e50358e423f7459f8aeb166a36fc59d8a4d157a11ac2368361087634046d58dc31b4e0e5411f80e717aa3044271c19b06031dac180419b9396138c6814119833604648a547518e7a25d44bc863b0ea240d2478c97912ee23c4584520989da1552903c86d13e948163f18d74a297452c633516981d60394271c9bf09c6267a8a5cbeb16d63b7a76cc2f7082d13063f487e7133d09c63b391d08233066c08c8ccd18062e0c76f4119833609c408c8c4f19da130461a8ce922d23b6287bc6290c56267a76cc0ed06c20f3436c8ce91db20e5452889ef149236fc6d88a4f1c4a30545ec914b082610440308987130a07541938cb30ebe1dac3208d031ac643dc76b81471922044c35a869ea1ef07540fd87af02f618ac87b5203818a04728a5c46907be0f341c888831922013476b914b054d480652889ef1bb2293c5488d3d01da01342768fbd23ff3b5c3d985589db345a476c51f98ff220c276cc3cd01da0d841cb8a5113de29246df8a4f1c4a10d476c806119660f341ef895f0d6a32440268ed7054e07d41a384b09db311a41ef84a909560d1c0fa829f207e051a36dc23105d113066278ed9079633a48fc8133182a2f641b091b30982257c1c88cb30d9a1d9c3128c9110ee335c124839901ce1b6c5638b470d021a1428d8061223711b488d46db8db62ac28fcced919d20f2c1c68c1517b20d848d9895f072232cc36687670c4a324443b8cd709da196c55c8e8b1b7e29d4340868500c2260c3f287e30a36075c2358f16a3d31d7c8ecc6410d7244f276ccc4f19d23b648b4c2490add3b668b48ed91a0145a667484c194a237645248dbf1d1604cc60a8bd906c246cc65987670c4a0184340868522ee260c53a846d08d6130466b85eb1076476276ccc4f19d210d45ca8c1517b246cc65987670c4a3b644c38b4722d215ba76cd1b3196618941fb8b95182a2f6423484a909560d1c6d2839102aa21dc1e38cd704de45a4513829e823309c408c819a91c347a44708ed8823304648fc51fd8c4a32d2711c3970fca388a8fdcb431f093e0653a8f80a3f3306c5cd8edea3e7049c35b85350d41479e146853d2395476642b89cf1512278c08d80e70a52458e276865a8233046481bcc1317263b7a7dec4ed0cae25246ba4f8786420cac14f49a99396340c4df8dc509de197a271c62909c6195a180ce1b0f6904661808f87079a04643b38f5122c504661b0830102320f344d482f520022f8c4ba89871b4a1b3445f91d916922fcc1248af523dd26a61b0830102320f347de903723b247ec5788af91d1636fc6ec8aeb130e11b423591630c4a38cc340914314ea01042f5883b09821fa468189a9133e13b48efc0e70cb5458e8f28edea06f25dc4ba845f0e162c248ee91e5072247dc69b91f89f7b0f3411e8249071e47648f3897712ea189422f870b16123e1401b8b87157220d43f08a74823347a41e683cb206e04643af87671ea2479c12491fb15e2) (ReplayFast.packedGroup 6 0xd843b587670f5e27146818da913f2279468f82f7082e05ec9019094907b20f490dcbb922ae2e9241ec6d92296293c7128a4916763f74392870b087625b48478b4914c211ac2368af3244a15344c1921b0fea455c5b047f59fba1c9421d896d211e11ac23683611a3e270412282f7119a0be420b817b019a002c0068a750fea20f414f521b8db22dd4612921b246b46cc64a522588d611b41b0843b0ebe1dac3b38d03244648945b091b316f1488e61291d91929452e59d8fdd0e4a1c2c21d896d211e2d24530846b08da0d846d38d011b860e54911920d047e26fc0708bb9082e28c480882d5177a224c7ba4ba798222e9c59d8a4d167e2bac59a8dbf1b622cf45878fab1d1e2a3c514914aa467141441b522f824e059a915c8fd05a9452e21d8361072a48ac3939087034630cc3dc83dd229548ae650843b1a0208fc1b083951b86369c36c922f0e161c94915522f97aa11ac236836108760c044e28093139e340c5038a23148e347c8e288c7245e1ee44c181fd028248c647b834b04f709ec152522f97aa1d7c3b389811962469461980e313461fc42c1889e974f3f74847870b0e4a30445d38a4d151e3a3c915522d994218ec338522b98220d846d38dc31356277421d839501c2347c5d5846b08da32845ea8cd50c76340c3b586710cea13742828c8f0c1248a4071804d243e14542a85229994203cc61980c3017a1ab43428cb0a42315645f84ba786c22e9c908802b005200046d3922794a227bc0a4521197aa1b649118a4f1c4a2d24530843b12da22fc7ee87250e16423c235846d07f632845c9863b244e260c47a89c119c6484417888cd19aa1fe45e38957116e0dd41bb809d05d148465a4898311ea298445f846b08da1b641b08d1f1a0639fc66e87ff116e0b149088416a44f11ac236836108761d7c3b58d03244b347c17b841702da3c32911cb4914c23f74392908f08d611b41b0843b1a02370c906823f1a3e271c20b8d0314721dac16a89c113052e9e9118ba71865488e5ea8b911fba1c9421d896d211e1b6490d52218a0a19b290fcd011b86487611f8d14a4371d9c530846b08da0d84579854d1a3e370c17b8a49082e3a2c0bd92198c6203143424ba799622e445ea8ba69e2b13fc3364ba78db23c545d34221844209ea908cd1f138e26ac50e8a431a062c444fc8e7f02f60d2c467800b049209ec14f520d86c2370c1ca89ab017e3f8e4fc817a974f11b4235908f15e619045a48a61087625b445f8fdd0e4a11a436c836107f6049c7f189830a9a23d44e08d1f1b860bdc4668a49082e29d40bd87e1017632845c98ce319aa1ab48d283dd116e2e9c8698231078d3c567ee8725087625b48478f14a417002c00786369e2b2984235846d06c22bcc7f1854d1a3e0bdc78a84168a9b2d245748a030a9a340a7f1c75f234a3282579cb4915d227e44f989c514021dac2a6ce1b03fa1ef2033c6d906c2046421d8067199e2e645ee8c1918a21c847ee8b3b166a2cfc55e8e8f1b622bac16383cd19d630dc8d98cb50c4a3d4c7c28eed14ee12ec077854d0826104411289a313ee05ec3b481c90f7115362a681db141307343dc454d9f0a03bc7a984bb1dda18941b0854d064a105c0bd89f713e6278c4d18a0102361fa40fe8687222e1efa2a6c47114da282404981fd1e350b1e3908fdd1676293455e8c1917ba2e641b0843b1a0236ac6e18395175633ac11e823f01ce03b466c8c37220232d43128f5314ee137425d87e11066266c43e89bf09d2324a033c361023210ec2a68af3170230046228ccb00ce023c16383cd185646cc65486250ef648444c342c786c210ec163898716922d1c5268e8f1c12297c1ca8bab1fba104c0768651198a07446158685220232a2163c361087607543bd8413195229845268395175603b466291011855019e6658c45180630045c086d906c210ec03383191fc60f2c1e68c2b236632a4312920b130a2d245a38a771c12297c3f08fdd12da104c20887290e5622fc44b82c5058e26ac6648d1b13f222dc0bd88bb017617f459083751cb6006a905c9031e9e331a7f1cc0117020d8421d8fe3241626127f1c361087623fc48183271992331c20887ff10d629845328a4d168234045d5896d047a3f8c6624067999631146008b81178a1b641b0843b241a0f3461591b319521894033921196922d1c53b8e0914be3f744b684110e521cac44b822505ee271c51c82d480cf2f145c08c010876261472289c50126272c4fc8a3900ce3f744b687290e5626fc466910a80cf0d8459d8b35149a29dc6d884130822089444e82d500ce09140bd920f81ce0e62906c3610876358c722920b96922d1c5268e0914be36ac6e18fdd08261ca490889f3137d358e1b0843b138a272c4fc8d631fba25b4394872b137e36ce6e182f71b6629226b1c36116762cd45268db12422104a579c36108761c847ee8b351b6236fc2098411130a261c1938d630e423f7459a8dbf130e1dac3b6898508760d846d88411064e104c59f8aeb1676293455e86d915e63bb49058be51752271468189f902f603bc1cc8659043243da905cabd1dda261c3b5876d0ebe26141938061149a1b641b0920d079a483c5f08ba52415485e0778398a41f3bb436c920f23b22fe4905c9c51a0627e4905520fa3662ef2906cabd1dda261c3b6875f130a0c9c0308a4d06c2)) (q (ReplayFast.packedGroup 6 0x260c3d98d1f14320e64125896294330d8409c80e30d1205ec28f8417059624123d9c725233904fe3b3851b0c121ecc4c18b49151e3a3c2ab813f0d1104de3b38ba917ca0d8421d8137138a024c68189f9143228e484a9087149a406a84acb6517ca0d8421d8af316762cd457a8a4d1b6234041ca80e302f6105c10c82f3049e0b5468f84eb111a454c8634af396ca2f9421d8fdd12da1c945798d1e826f1d9c28d86090f66260c5a48a4d151e3a3c1ca8557026e1a22579c8cd12c721dc62347b3920217be4358c488ac31ab42f742978d121a04064811a8277019c08c813b052e15841e683cb0a9b486c235846d08d20d8421d896707f636944ae86c50d82298c5f08b6118461d9c2a68b3b166a2cfc5268e8f1b7e2bac2f087250e4e258c579824513b20e6405e80f28a9b1d9c5b08be108d611b41b0843b1fba423c4b68725212a347c2a68a4d1d1e1ecc72e8af28f67271c588876713821ecc4675095919a45d22b0c13b079a0f2c61291b30ac2325278dccff12d915863b38bf516ea486c235846d08d20d8421d896707f6158459d8b35167e29347478dbf15d6260c2f087250e4e258c1228399017a03cc4eb89df1396046c2f58688817b02f4318868492c7347c4b18d028ac31d9c5fa8b75243611ac236843b1fba423c4b68725117e37fc68f89e11406153468181fd1d1e15845a68aeb0f7a3c6c2ee863102361a222b0cbf516ea260c4e085609bff23345e3d17719352e9e1ad8946944723dc66e4843930639fc47a8cdd10da1ffc49f858390b622dc199835b051a0ba214bc11907f6019c09d8ca1079a30cc13d8c1117aa2e441e5846b08da11a41b0843b12ce0a5c5268a8f1d1e160c59a8b3f1b7e2bac2f0870b0e4a1c9c5d38ca10c76210c124839901c219c22c1c3cb079a328414b8e8f151e2934619827b08d611b4234836108763f74847896d0e161c945118ae715ca297c6df85831305288e1e68c3318222f545c88ca114462e9e3618c8f15e6276468f9229048a0e62579ca031a0607f430487bc9447328431d83cd186630445ea8b9317220f2c2f78cb11086092446683991a3e26ac5018d0313ba07f407986311e35210e650863b18222f545c88cd5245a4884070866d191e0e6426e82450536347c2ac86091a0517be09383c31bfe0f1c1ba83770cda1324023458387f610ec4b688bf1fba1c94385908f19420a5c7478a4d186609ec6088bd518262e4c5c8846b08da11a41b088f51382338c2c18cb10f6633542f787f90d8622dc45a8bd7058a2ce42d08417106a05b43348f0d0f4e07bc10281608f67092446683991a3e26ac68189dd0bd603cc05e86888bdf328431d8c131726335491687f9178e041407d866d116e2c7c28382dd0101160e8d281270f2a1e441e183c712a60dd445b833923950a5e619827b0c7630445ea8c13172211ac23684690db20d8421d83fb14c22cec5a4901b0a9a3f744b6898315e61c2c39288bf11ea270468f8ce305ee233420b8cd502da05ec3fc8bc71e1a1c1c05d88b70bf62c7c11882e3078e048c00d427b8ebe1d9c8d28cb082772e9c234813b015a02ac0578bf507be257c8ab86ab17c22fe43b3914315d227ac514814b207e0a9209dc4690db204ec4f58a2904f6050401e803b007e052c1ef81f5095e0d1c152414188760d84526839501c6421c680823f1b86369c514846b08da0a5c59e8b35167e2c3c6d88dbf15d6160c4c18141241a26fc20b8a312456272a0a0c98308d611b41b0843b0e4a0c043dc80931a0605045118a47246247122c1c46b08da0d8421d876b1302273c68189a31a3e47142c188c70fe2227a14bc43b06c229341ca80e3210e03845d58dc31a02369c235846d1fba25b4392920d137e271c90f89cb16221dac14b841714ca2d3c4c189c1119d0a5e5268da7210e1c944df89cb0ed628c44d589e50e1608fc7d589eb0fea0b5453b89c1113218bc25f8983023a2d2c2f787b30c12052c14b8843212a4044897509599363254640883d87be3ec213dca4d08760d841ca86d9107a2cfc575921b04f61c9c0d187b90ebe1d9c9118e579b4a298e35586c5184d09ee41e8b3f15d62cd46df8db1149a370c1b08da708d611b413d89638ed60c0470d8725224a1ef213dc43b149a340411f8361072a370c6d38a29138a024c4e78d0313ba281c5118a47137a347c8e280f303fa1c9406187bf14ee182c3f5834b009e09ea41ec43b149a340411f8361072a370c6d3846b08da3f74847896d0e4a48344df8d1f135628c450189dd03fa03cc00380c3139629dc3b587f5082e298c5328aeb169e395a3fac89705a904ee36c8a6115d22cec5a48fdd0e16452c5278a4914a234f47128e8b13de20f409d8041007a00ec5dc8149029603843d790110d122ef209dc29d1fba1c9421d896d211e1b6484a813a853b00ac0148001029104ee4c18e8b087625b445f8fdd0e4a1c2c847846b08da1b644e087f51c3639fc2f587bd0ac218ec09d42218b36188209dc46b08da10ec110824505f23f0c897868902760a9a110c361137e271c4e189f31436291c588834b119e0924110912f0d121a0408a813b0c5e05ec14e89a3043a105a110c6ab0cda137414f82211031158664f83df0ac11fd6235846d138a340c4fc87f48ac323d42ec8e7f193a1ffc4358859127a22d44b185c30ac2188284ac46b08da) (q (ReplayFast.packedGroup 6 0x26033800918a2329411687bd879a2834675422d80ce0024652863b18a230645cc8ccf0db20d8408c843b045a425467587bd149e29245288ded1a7a2a446d889ef1682104c2088fdd12da0bdc39289ab13f203148ab8c3714961b04649804d029605240fc91c2818b0744062817a8f7b3294675909518322f745cc8361087634046e18395175608fc66c889916762cd45478db10826104405f912f0f7a271c906921f1472023c16a87f114ee0f7c3178ed512bd44be6528a0da2ae30da44cc43b06c20e54070909518322f745cc8fdd12da1c2c39290110ce219d465a86c50d82137461b8c9301c6013490f862f0a2e28346e189c71472340411f836108261044906808f03aa1fd47c9422d80ce0024652863b18a2333c36c8361023210ec675822d16762cd45268a8f1b6234041ca8bab19b2455c61b87bd1b660d845268395186e038c6288d01047e370c60c8bdd173222644e3921f082e28e419282d50fe229dc317919119691ef6070823d194a1ef476a86c119260134305912f09ba1562897c5570a3e46fc67047bd8ce6137428291ad192508b66528c510c7633ac36c843b1fba423c4b68725117e1ef45278a511a7a389454889ef225e0bc446488cd19ce33643fc8877106209941168956a25f329460c8bdd1732347c8ab8c3714963b543608c93009a38c480b8329224b0c7c15250179a06395e304851b0aad38c60eb81cd0295292e38586710cda292c07084dd192601348ff4a4b8cda1374910914519b21bd467047bd8e1630645ee8b9906c234046e18395047e271c0708a39202219c433a8cb50d8a1b0426e8c371926038c026921f0c5e145c3de8899082e28365308a8f1d1e15443d686809133074c90647bd864a0b543fa8899141a29e2004c0670db204640048c4519321ef41e68ccb134b455c61547bd993230045c08ccb07be0e444af91570d8230ac643804d0bde2cec5268bab10ee33122f7c36108763f744b685c1026e04ec0d381ab210e26940a6413b8e5a26ac56e4137848a370c17c8a4b054d002603386d906c2046421d8137001230fc5f28b650c7604ec1e587bd130e2d245a38e8f1c12297c7ee908f12da104c208872505ee26ac4fc8c4d0722257c35586c1188230f490c817b03a21a2428f85ee9b531b144af4d7d80362b423dec3cb0ece31047058c4c82772d945f283610876425409d898716922d1c5268e0914be34041ca8fdd082610441798219017e1c944e189c71356285c51c89f9049e05ec7af808f05a904ee84a8ba917ca0d8421d876d0ed604ec59d8b35149a36c46df8395082610444c280bf1c6104ee3b38c410ebe0d8421d8fdd0e161eb462686ab202244a43368dcb01c21374289855f072a30f45278a910a9d00261b0843b027600241e583cd0392261c5a48b47169a29347478a5f15d6104c2088e090db20d8421d8fdd211e25b4385872505ee1ef490d8da50d8a298c8a18b61225d1ef636c8b9117aa304461989c31356276c4fc87bd224a32c23decc13172618ec8d285610f2a1e4423d901484f7006c58f41c98ece395c09fc27b1865002609d86d906c210ec84a87bd000e2cec59a8a4d1b6236fc6d38d011b860e545d58413082201844c28987047e02fc193876d02f627dc4fc89db1afa03cc16a88f7113a29dc509800915e62fe46028c0910ca44a2003d09506c210ec7ee896d0e4a04fc003898716922d1c5a689eb149a297c5758da7072a104c05f91431a3e07244e140079fba1ebc3b3875f0e160d8421d8da9000e02ac5fc91a5202235ac5f080e10226405c0a540079fba1ebc3b3876d0ebe10ec4b6813f0e4a42541b08a191356001c01e803b177a27e48d2817b174a104c0a589eb14c142561b0843b212907269068aa913b607223dec6d906c210ec3de8b3b166a27ac5268db11b7e369c6808dc3072a104c2088061130a261c11f80bf064e1db40bd89f713f2276c4f18d7d01e6047416a889d14ee284c0048af3015a02ac0a547bd8db20d8421d8fdd12da1c9409f8c1122aa261c5a48b47169a27ac5268a5f15d6369c1ca84131a3e26ac05f920d155227740e4c09103a2072407987bd0296013430651559fba10ec3af87670f5e45546d4cda916f246945b0515597aa286209dc6d906c210ec5ba8bf51772328409d83cd184a46cc64a876700c22d245a38a4d1d1e382452f8fdd211e25b420987251bfe44be4df89ab138627cc4ee9125a43203cc0bd839903a208fc3448685097e268a84ad08f16762cd45268db1239104ee5dc8bf516ea1b641b0843b027636cc579898716922d1c4f58a4d1c12297c5d58fdd08260f7c64d8725241a25740e881c9029621f40268c809b67423c72c908695e71dac3b683610876286459d8b35149a36c46df8395082610444c280e31c6128663b5876d06c210ec7ee896d0e4a04fc68f89c71a062c4450c898516922d1c5268a5f241a104a50cc361087623fc1938411119e29845268baa827f0d846d9413b97ea2dd41b0843b02761d9c0308b49168e29347478e091b860e547ee908f017a1c948aa80f2827748d4612413780ce1b6408c846d08d604ec61f8c4d07be0e444af91570d561b0460e8c41187a1d9c09b813f0e4e423c0fd8963967e2bac3dc413f97522f9409f8093163627144fc8d030ece2d941b0843b15e62cec59a8b3f149a3a3c6d88dbf15d6) (ReplayFast.packedGroup 6 0x51414d829913f50f3e61c8c5d18ca08843de8986845b01ac62e8c1f18ca1c845f48b69045a17845a38e0912de25ac21e843f079e04f468f8a568bc301844c391e918b108b6390896707f611a4236846b04422cd459f8dbf15d608b2163c5c30c4101ae62e8c6500d6286459d8b3516822bd455e89eb151e36fc0308985130e391462c875f23b2307c62e8c590c821db43af872117d22eb461c8b65139e278c8bb8c5f0a9a1784033cc5d0eda1c8461c806717d22eb45b483df16ca340c1638d1f18be3ec48c58c5496cb0f7c4818f4f18c1286662e8c3918ca01ac390896f12d610d421e843f1432261c5a48b4d15ea2af45758af396d22fa439087b50b76347c55487b903ea2eb41ef84ab08f611f452585d922ee317c004860c94972fac00c801d00362b8250ccc5d1872319403587bc80cf31743b38c590c821dac3b688bf17d22eb45b488f500ce340c68f88cb118e317c63188770ff22ebc4ab47bd98ba1d9c62c876b0eda1c844b588bf12de10fc21e8be9175a2da41ef813d1a3e340c033898516922bd455e917717d22eb45b48c5f0012315435a91e280cf23d448188ff18c2318c3ff886b00cd01ae3908be9175a30e44b383fb08d211b4235822116762cd459f8b4115ea2af44f58dbf15d608b418089cb154e1ef43da8a07231a01ac1238fbd0c19281e39087b903f62eb45f483011a062da468f87b318aa26a644183908f7b2eb4235846d17d2273c4f187210ebe1d9c62c86410b060c9c2f0c43f01d607ec0d79203028d160e390918d0a9b091c4668fbd18aa1ad434e85351ae63182193cbad17d2340c3908b691a3e04f48c682c79a06347c4e589a909de03948b484c10482206a116c3df17d22eb460f91b318b21d9c2f0422187be11ac23684690e422fa45d68b6907f625bc4b58435087a10fc45f84ab095207d409e8d1f1a061dac3dc8ae51b7e260c73f88f511fa3184631886b0ffe160a09ec8cb2319019e45a893d1d6227d411040099f7a13b446582411eb6195a003c1190012001c6288067194a1ef462890e91fba2cec5268bab19b245dc6754067a1d23f7459f8aeb166a29c459d8abd19862f745cc8ccf06c20b1c31383cd14ee33ac61b822d0dca1b9c0b9817702ea13143dc87b503fa176c5008a070fe6266a003c00907f604644b380070796019c6228be51752310c3888763173a3f74234846d08d62cec59a8b3f157a3a3c6df8aeb064e30fc6269157183a257c35587b9188204f487c43278ec60f2c3138f310bc1019e003800902320f34033854d196e332c6159157045a32644c38717064d15365ce8cbf1852286411681a314950c9e74d8fdc80cf001c1e6800906c20464236846b00ce2f145c08c01196e332c6159157045a326438b86271fba2cec59a8a7714e236fc37286e71306179c0bb8d030982442a033c007079a0f2c004811900ce0c9c326854c9433455c6144327800e0f2c1e681190012019c0e4846b08da11a41fd896721de2f546088fdd166a2cfc6df8aeb0bc1019e235846d08d20fec4b3806703463f7459d8b35167e29c46df8aeb064e1d8c4c18a1917ea2ee42f04a198ec62af423683610c4e29dc37286e70bce226c2628173140f195c3dc87b50b6e4482193cbc117fa30a42f0822da36643d20d1c72120f9019e235846d06c2328465f90ef17aa304431387631fba2cec59a8b3f14ee29c46df8aeb0dca1b9c4c185e7113613140b98857138a2a84503858d03fa16bc3dd400780120d8408c843b000e31145f28b651752310c3888763173a3f74236846b16762cd459f8a4d1d1e29c46df8aeb1a020e544c18c4d07be019c61f915712be307435587b9188204d487c40678c4e039c53b86e50436019a003c0090232001c65b8ccb07be068c64c895f0d5643d4654862d22ee33145d58a49226a3a820d1c7171fba2cec5268bab221505063fb8e70800f002408c8141212a2e745be8bc117fa32fc0038a491bda36fc5a08a19130d001e5ce8bfd17822df484a822d0c9a2eac65c81a318522bcc4c38b471c12001a0d1cb9d03462cd46df80612202329a0d1cb9d0c9a001a0a0c22d07f611b423583270282293c6f68a9116822ccc7ee908f0b821c445be8bc117fa455c1ef8c2912be1aac7d38ca7009a04dc68f9016828308b4193846b08da0d8421d8da71a02370c1ca823f02821c443b18fdd16762cd459f8e8f14e236fc57581a31b66038c3b191430f72358c09a80410d123f0c5de41a39fba2cfc5758b351b7e193490d914306021ee44e581a3220905063268bc117fa452c8ab814118510c9e235846d08d20d8421d896707f632fc3888fdd16762cd459f8a4d14e236fc5758da71a02370c1ca823f17aa30441938db301c6358a6d5c6390ce5358e3b183010f6a340c68f899f0b5e18cc372432798222f543b18c3307ba1782116c361087608b45ce8b7d17822ff464b87211fba2cd46d88dbf082226144c38e45064e1db46b14b9d8e221d8c525cfdd09c73a6c4c3422d845a138c64b87111fba2cec5268bab178d138e1b0843b0e423f7459d8b35167e29345388dbf15d6369c6808dab1b860e5411f80e709c61d8c31389830dca29dc2f3889b098a2264506c58d154201b45ce8010913316bc3da44e381ce1c847ee8b3f15d62cd46df8b3b157a11ac2368bc117fa138a116d0351941019e2f384c51a09)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x338c3138dc119aa0924711405984220f74257830d08ce070c0df87df02d6187c02c523f8c3a1f7a91ec21107ba05aa91dc9831cfe23d466f886310b224f441b861f0c3a13242844fa79cf6083c7d3523986b612b291bc6270dcd48d65c98c1319d23844650522b819e042a913d18d1869367630f8d9c9f4f12b449c87de85e7086417982d48437086c1274e699f4e340a6d3c13b0eea453a5b0ca61169248aa014c02b005239a46d3922716c148c60a58acf93e22b3a915c41111262612914c71b0e3a453a912cb3514e21b92911ca65168146de1ee91b6963b146c58e52178cb6483e6ec8a78a41b08443ec52038abe132428551638c761ccc33849ad81da458a3bec9ad0ef927ae026862501da0f341b08abd13d6293453b865b02920e5c0338dc309d212ec08a921ca3ff13442fc853e95270f3407684ed152547a66e6865aa3931b1c6d24cefa14a1d3467751c39a7a29ca8dfc03b007e2f2412482a29be703b476b48ef91de37ca8c6c21107ba12aa8a5d14b197a2e3c76e514ba2961fe446d8035006e20d20acd18d016a02e40ac87dea35b18e4338519d84221acc7914cefa14a33bc22f8fcea31b02d405c87dca317010401e8686a2eb16dc8a75169854e0a8c18e834aa2bb01b455647158dda1b940bb81730e2a34528aac3610872485a8a5cd9508c23be289ac21d05a934263578d08a25f147c890c83f12921a02885c727087e25ba0eec37503b94416574901b0f6626fa09ace8f157a474409a8f8486430c8419582a4a2030d2c17c90fb887a25b258ec46b08da215c8a78b1d087a2414874c8c912d942563f7827310814216265907d8b8a142a81ac13d0ce90506433814092c7258c7ee501795d61eea7f7c51f0d113efe31386569f63145c6b147f58c721aa43364225844a1fd27d3c249241e13027a1c831106a21f42844e599cb23f72790c3cd1e413b5672c83949d4318e431d90f49b67240428e8fef1cfd358e317868097ff3a043394beb805600b41cc4baf9fba3efc3da4b6590ca25825a7c6250d012cce5388ae496370f340338dc31a3d2bce8668706943317e42d3429b85361bfa503c8d3105d27fe4cf840c93f720d44f1cb391175277e32487bd86ee255a193c713064d1ebe67187e519a9182e336922109ba1bd466a45e186ea160e40389568a9b0dd46a6432782e61b9a164c04d0aa90a6e0f5870685330a3c430422d822605220eec289078104f60d980d1021504764ef811c80d70d84035411991b625ea035c4392109019e1b084391e85001e08c800718d230e462e806718ae077462d871118ca01ac5a48b47169a3eac575829a80d7317462d87630e222fa45d68b6907f6261c4c1839108da11ac1ef917712be317c3558c590c5a01ac599896f027a10fc19341dd800e0464634806718ae317461c863b045a0a645a48b47169a2d3c4f58a8f1d1e3eac7048aeb05361c9439382c903b9100621e896d05ee10420eecc5717d22eb45b49157183e0f7c4ae895f0d561b0462c8c55009a395c2008d1f1386276c206854d1a06045c0fc81dd028a486407a454d90ee21ac62f8c610a3e240c031440d88da11ac6814401887a25b4466887718bd0a6e7048be916d225bc4b5843d087e0a6c2008fc318b21ee43da81f90b76347c5f48bad07220f7c4af86c118aa1824681887710d6317c63087e30a3e09d44224401a2ae307a14cc007023231a40338c57045a18ec5f48bad16d2317461c82990e161c9439382c9130e260c1c8846908da11ac8ae9157183e0f7c8bb895f18be1aac3608c55009a1004193896d16762bd4547840d1a06024c68f8b1b16622412206ce1b0bd6155a193cbe9175a2da44668326880310d421e84ab1a3e412c6818f0d0bb207943d342c98e161d7c3b387af0f5a31643558d6b225240446e5895f0cda044c07085130796054426e855f183e31540a38bff0a9d0a660338c5717d22eb45b48c5d18720a6460f82c916762cfc57a8aeb0536261c4c1839108da11ac8ae83df22ee257c62f86c106021ee43da8c551a06024c0fd860b1636347c48283cf919a2cc2164c06718ae2fa45d68b6912de25ac21e843f0592261c1c8846d08d604f4193cd1f1a0621ac73f8c608593317414dc7671f86316214cc06722ae315a116c00718c908864c3846b08da25bc4b587b5060210f42dd8d2080cf2fa45b48c5d07f61c840338c5b0ec6189c632822116922d1c5a68e09155e2bac599896f0dce1b9417f85b5087e10140368a771542131444a858d0bb61ed2110cc5b0c4e31743b1872117d22eb45b483fb130e260c236846b22ee317c0358b3312de0bfc09e843f0802347c3738d0314e22b94180406b96762cd453886e70dca05dc20585e721f629da033cc5d0e4230e4632806716922d1c5a68af5157a3824575896f12d608843de8435087a10fc579406798ca30e4035822d18ba1c845f48bad079e2cec59e8b3f16822bd455e8a8f15d60c0414c8061130a261c62c91770ebe1db43208b6518be15344e58067154e01a407581fb0cbe1efc276860c85331c841808abd07962fa45d68b6908d211b42358d030532281c8bb87b9087a317c0fa8143048e23342578659068e43dc16489fe85332eb42368be908d6273c4f18d0313d62af457a872116d21d7c3b38c590c82160c193843f01d607ec32c81af1292253487b840d2406) (ReplayFast.packedGroup 6 0x11a400386e3023a15bc21d846d06c2001c3d5813301da3c846098ded00aa2d047ee896d0e1622fc3a8867f93d6323a0e2c509106d04762b78007023a07143058c330d7e3282305c46b079a328435d8a410c15071623486e319420f3421d87ab0d761a9c6478cb1009a07146f68b4112da04dc33f489d920e216a33fcded16823f7421d896d0b8222fc5248dbf1d1630445ea8b91101611a41b085ef19ba463c33f80e902762a4c3168a748bdf3f7402683cd17d617ba0e2c04d18222f545c883cd08760d840338d7b1b860e5411e823f01c2038c5888fdd16762cd45478dbf113a304c5c98e7b0e920712588c36108760e540708d7b047e08f46e18c1117aa2e443d5870b0a2a25b459d8b35151e36fc0e2889da31e337428f8e22838b36fc6d88c1117aa304c5c98b9108d2234c73d8ce3041e12b40e2893902da1f6c20b875f130623f444e840d14ea18bc4cf45159b8630445ea8b91117e17048c7813b243e453c66e862d0a2a3a4208ec00708d20474371829d800e05642b7846b08d204cc02a8ca1053a2c44520c3cd08760d845278a491bda38946d88b411fba25b42e08b911822323c66a804d04923d7c46682a3054e44045208a431462347c0d09135082d2c461e6860a853b0a74588870b16763f72588c3cd149a182e5d58cd4853b187c0ac843b053a1f543ef875f041e08245888a4f149237b469e8dbf1682260c4b688f5117e24f44a1886d06b63374040860b1ada18e431e90d096231d7c14e83cd026610ec1b08bab072a03848b186770ce213dc4a886230c7218fc3d48e1d15a6180c2fd903921ba33448b98cd2823b001c234811d0dc74634619429d806600dc33b411d972632840038159026601542b786e31bda2d047ee870b087625b445f87510f560474647829d0c7219c4070843b1bda2d044b68fdd08da27aa549c5c1138e369c5888983111e233a14ec04d087637b45a0896d1fba29444f78a491d160f343d5829d17aa30446588a9310c604dc2f78cdd17d71dbc9144a9399620f3452889ef053a29241b08a750fc222fc3858e8b08da1eac418882f09fe27ac07080e322c619c465f863f0ee22c7c34082150452144c42e8b9693d730441e68a5113de0a7402685c11dae069c0ff8a03026e347a33fc04d14a227bc1e68ed7029207d408984ad20720d6c132411d8ade37b45a08fdd0e16188c338866d09ba03842b78ded16823f743858a5113de293c548846d000e1eac647867f0cf20472451c6171d89047602683cd1dae05240d381ff01920474500467f809a0f3476b8149196207d433f8d830fbd1d460ac861f10f215f43ef8947127a228c300820906aa0d6c00d82648dc7001c0ac813300aa0f342b7843b08d20d848438d7b17d6370c1ca823d047e038407187511942458c37189eb231e3a5c33886730e161d243a28fdd01022cd41ad84ad0f8a1f444a18a931b9618047404e97994210ec31c8a93166a3f744b685c117aa30446478cdd1962484c8a74a9386c23a2c53a8a93196232fc5cbc7710d02010428f85170a3630244ff4a93990a2fc45da8c8b19061fb43b789fe93d7056473d87491f4d1b8e311815908760d848b186710e161d243a28fdd1cf6020459a835b1b6236fc25683170fa20b144a1841711ea260c3718cbe8ea3056423684690c3e21e46ce857d17ea2ee445188bf11a639ec7d3875112da327c39c820f0e162cec59a8c970fba29dc5388dbf0ebe1fc437289830bce459a451d18f128e24f441883550c021fe4493475197722fd40ac8469117e234c73d8fa712da327c39c820f166a325c3ee8dbf0c661d7c4cf898311fa10322b7c361000e1d445498ac51946228c21a8da50d961ac43638c35196632440768f210c4a29446ec865b09da15ba451ca93158a328c1ef8c17172a2e5c60a8bd908d20d8491384ab09520f340fa820f06b602042d680ed1b4a1ac43638cb3192227ac3128ed7161a2d244f48dc91ca62ac432d8f2116360e5c3f084ed07fe103411e8cd711461de491d4ac58d7a3692549c36115262b146d286b10d9610d48008e9716c62dec1c88f210c4a21dc4358a4914ea2e1c3f18b8a9d2f118422f8fcf000a25d2562ca9306c22b146d286bd0d622fdc5bb8c951dbe0e448528e9695270d8477c8da50d8e1ac43658469200237048a08b8716c62dec5b98249152545068a0924112f94506002820f22813be66d286bd0d622fdc5bb8c951dbe0e446778e97992e21ac64f87710c5a45cc64e4751800e3a5c3a88ce9086a0d84230915b19423be49218cd49e130f3479080ed149229446ec8f09129218947d08cb10d5e323a784ca750cb61f8c78484ed19ba24f44368c8ea48709246098b931dbe33bc65f8ce30c4e1f9453a8af114923c8461986c91aea323a77ccc1317263be2908c5071fe945d605880ab242144e64728974958b1d1c3a58737158a2ddc6f047518ea233a2451c8bf11a6228c6724e238aae155470d91748ea311a41b083fb0ea2388c650475198262e4c353874722721d44658897d197e18b445f88e519aa09243f28f80914723f44c185e5114549063e792409e7322fc46a8f38a48312b41ad8fcea46b1dc46554e9788d20d8400392351726304c6748e23086a37843a5861d11d61f543ef875f094608444a18c3311ea3a5c7904e23a31a30cc07683cd18262e4c76f8cef197e)) (q (ReplayFast.packedGroup 6 0x264c1a1895516be01dc03a80790922029c67890d98bfa1c225aec4791325009e5bd8b83018a1c2c03a807912ce1d644aa875d204a1b0400b8013002a1b1456d802707212d561b98acc804f40044358885170e005c009801515ae1f8c5b9851f06be2b4486c8b9b0ece3e4c31786310ece1f8c28f8b5d16aa009c6d9913515d22cec5a4901b0f721ecc4b58983130e07e4466832d1a4144d65ae8b55004e3a3c7d586892203211408b9164a1b343643cb87992066029a86cc955002e01e44c78e991326245c48a85a7014e07a438440c597062dec4aa8017002a004c6968b77018a2c9486c91f0a1c31d7c4c950d9802a004c00b836b15c21c843128391110a2b44124888316e613b457e87e3214b21ac5c5500192a600dc01a887710653e9e00b8015002621ac442888315ae2b4488d8b729e1313bc2d5c4e71a290a6653a8b34818b255469683911b4a031444186ce818b25d445f8da507be3c245cd837312aa34b45bb80150026005c5c18b7b0ece18941af895316be01dc03a807902661b348ee8f4719e23e9c3818ab70e1a16ac8eb90bd076a03145778b8b0a7e029c48e8298818b02941af8017002a004c85e83b515de2e2c48d80c48b57004c00b8015156e01e42c085ab0dca236c56a91b9170d3e9e4aa879f0f4e3de62fd87069e8f00cc018820502460582784c97508fe0e4449489909df3255435590249db31a9c8d64ec584963de246fc8df11ba0202754c107074d3a5e03e807b11e539a63438e2ba00e2112711c51f009a21144d0c9a10aad373e441857e9b9b134c2f985449b4f148c2928d0488c7118c23280809aef25dc4ba846308ca35da6cec97712ea20c40e18ea89b07189c8bf4d6f830e1c1a689c62501da2d0c32d4beb899215125cbc42d060e10ca58ec323043a0b4a588c26110612b6657a8a4d102e2ace4a58392952712242154a8f8b6213c2520d1c31029283e601801b00322c824ffc7e906c629da4f5c2431a25210e1378f9490531ffc6e74751888223344b646e38fd20d8c558460b87b20f022f7c43b0e2e15be1ca8dcd0cb115461f48ae28a2f0a1c1f182be8a2b038c1b28394853b19c433981c31c5504de8758d6e823b20a441585d6818b254c86c40598ade10ec4b3846b08da11a41b0800707f6047402c80c517222e4c6098bd518223354124829d18661b2435986bf04220f745eb8c8f194212bc276830d06aa119c0e181bf02c2044c091811f026e07fc5788a490bb239a440c429d99aa10ec2358361079a182c5208baa818b0fec4b3846906c22e4c60980c518661b2435986bf04220f745eb8ca1095e0c341aa8467038606fc0b081130246047c09b8b351fba1c5c65f81ff0c2e1e046c541ff803600740224137994232c43128c8f1d1629d434286870fc21d7c289851f1b16337449d893310b103166088b91087611b41b087ab079a04dc0768f21149229446f68db11bb227bc5a08fdd12da1c5c394872b117e2a4c647804d1dae05240ff8a01140627cc68f80c51db104de1e68c1117aa2e4421d846b08da0d843d58ca10d761a9c6478cb1009a04dc59d8b35149a2a3c7478db11b7e35ec6e1839500ce08fc07080e30bde32fc31d87330cea137414e85511c3610348a791c5133e16bc31787f1141d0a7628b851b13fd04de02683cd18222f545c8843b08d611b41b08fdd12da170409b8a4914a236c47458dbf13de0a7476b814b01d2038c28a862d0bde1dc453a86810fde2c744c145158b821cb409d8ad905ee27cc0628416853b069c0ff8a011406272c55987790a3642043964137887625b47ee83cd06c235ec1ca8067047a038c28a4059800e0fec2b78967023a05642348059026e15bc0038843053904de00383fb0ade259c08e815908d204dc02cc059186519fe108816a826f001c2b78159087611ac23683610f5604cc02a813701da3c845ea8c11149229446f68e8b13de2d047ee867f0e161c5c3958c8f197e3b5c0fa81ff0fb228043af877f139632c428d8b4e826f001c2b7811d02b204cc02a83cd08760d846508d9d191e013409b8b3b166a29345478e8f1af60e5411e823f01c2038c8b18cbf18222f545c98b910bde32c431c86710ce61d2426e8e7b231e33742aa851d0a3227fa2f7cdbf0c5a1dc453a8b9713061a043f088631e8d04de0ac813300aa32846ce8c1117aa2e443d5875114923a2c371843b12da22fc7ee870b07f6259c0ac813300aa32846ce8c8f009a30445ea8b91079a11a43d58cb113d6337409b85ee93d7463c188826508ce007c81c81bb1c3a1f623a8cfdd087625b42e088bf0e160f341b080671af6370c1ca89bf047a08fc09d80e101c6266c8c786d90ce218cc74b46e38c7210ec4b383fb1fba25b438588bf0ce219b40df810b08ce033c188869f0d42463c3c38e808cff10ec0038fdd12da1c2c45f8750823b15bc21d846b06c2001c08e89eb0dc63c8433f8cd5148337b45208b410c3e25b445f8f088dc711a4371467f887611b41b087ab01da3c845248a511bda37645a08fdd12da1ca445f867f152736fc6088bd51016151c30f86af10f232c449e862511ea196c53a8983097613cc3bc8a7d081927ae08e856f08d2001c4f586e3108710ec235836107f63c845c88bd5182233545248ded148236fc5a0861f1fba25b4870870b0e521cac45f88cd0faa453c3af884293d7) (ReplayFast.packedGroup 6 0x34045b751f783b629aa8f8c70b12d547a62ee860e8bbf1efc2ef860ca3cb1c5c4b751db8c4e1c5c32c51d78e423f726d5c6ad1b55471617284329c3317a441f4923924638628dcc339116d46b61758430a31b091490e451b8ef2146c340517f90e625828b3c7330ce92d0e0768b431e6501de076807680671b2c019515b9daa25b28a0c885006d44d647e89caa1b3218c77049b9919626e42de896aa14b18ec33a50898ec6261c3738469204b05b421650018d5618e4812467f92f225dc385895d0ece42948eb403387ee00cc018867e9f4f1b2c33f44938752124c1d54f43896e162a533c6271e8528263b48a08888b26ac53384449e8703b42f74ef9889a10aa742c4470855390e23690889c3324940534dfd850611ec1e34d9985ca22da696ce091a5a25aa69ac907240d34b66e48ab1101a195a678c8130cbd009e00b80150026009c58f4b6b88fe385201bc031006a00da5afc1f103d610ba013c02716d528563588e06875f46f450a824c80f31f9c3f4899a80ef09249008396804f004c00a801700ee2c940138ef916ee254c03c8d9912b625745c386b50d720f2c5b98adb09da03b41d78b5f07c62d9a5afcb7306be1f061248cf080f347dc013867923ca1f044418b73004e3be45bb867923ca03b42768013002a005c03b8b2506be2d7c03a8079075e33c41248b6710e60fd456b895f0fc61ac440a88bf12ea476c3aa4cf189da35d41cb894923d12eee00b8015002621ac4428ad70dea2b425aacb430cbd0ebe1af8af915f637646f683951c86197a03bc017002a004c03b8e85004e3be45bb8cf1170e13b45dd8b5500ee19e41af8017002a004c4af8d2d23ca0fd40768ad1075e09244b48b7f103934b60138ef916ee33c45c38b5500ee0d7c7d34cf190ee01da5ddcb5500ee009c77c8b7706be005c00a80130d6a1ae43588b7315b62e0c076872123ee0ebe276865f158637b41cb8249075d2d565aa83cb12bd2e3e0198031245d2d5603b8027002e005400986b915b61f061e683af910a2d9a03bce9f004e37f44a98d99170e009c77c8b7716e613b403b8a4f14a234f46ec83af0f822d9c1f189610d62197c3908b828f83254c6cc8b87004e3be45bb8b7309da092440c89490cb50ebe0138ef9075e2dda03bc0271df22ddc03b83af81da2d8c062c6b922f101de4a98d99170e0d7c0188035072e09245b383f5006f0d74161402786be005c00a801316f6009c06287c116ee18941b58ae1075e2b6c0768037170e01dc4ad895d0d8e2dcc276865b158637b41fa915b072d01de0768017002a004c4358883110a2b5c5b98ad104922e2c1cb4037802a004c00b836b15c2009c3e08b77075e2b6c5bd8077164a0d7c4a98037006a20cc43e886510fe2dcc56b8ad117163c8421d8b54959f2b3c0a44b8b8a3e01340768625149e29245288a911d1637644f785571e52196476b86070ebe1c2c0fa87da875f0fdc1d780268f83255435e9024818b2dac1e58027018a2d8c1d7c6cb12bd03161e68ddf16cd01de0138b7b06be255400b8015002601dc696897512f22ddc45f84350c4a0f7c4ae895f0d961b1c56d8b7306d62b8407680c5079a2d9c8248e19170e2b5c27687e31e55031668984ed23ed01de0138017002a004c03b91c915d901de013874716ee2dec0098017002a1cdc55b807720022e1c312870b09da195c55c8e8b018a256c3e091670ee22e6c1d78992818b2dec013874716ee40045c3870b018a1d7c85240c580ee25643858b7b004e1d1c5bb8013002e005439b8ab720022e1c0628d871715031631284ed0cae2ae46bc87e30a3e34dc41f877111ea263c5cd407796f6009c3a38b770c4a004c00b80150e6e2adc385835f12a601e401a895d12be1b2c36387c115b62dcc03b8b871e8621944b988db15ae2eec5c78ae10fd6483c799407792ba42943b88ecd1735009e86c895f21b22dec5c18013002a005c0138b25018a1c2c03b8b7719e2254c4ae913511062e1c8528b7280ef436403b8b9b16f62e0c0098015002e009c5928cf1018a1c2c39e86c1156e2dcc3168f4f15ae3ca45638e8f155e2d24372858112a6005c00a8013130623d447b8d3515dd43665bd8b830026005400b8027164a33c4062835f12aa254c8a0873d204a1b0455b895916e618b46cc8b8722ce2b1c55887e30fca2e2c57790d90a7e246c1d8885aa2cf3ca43408b8b0a2643628a0cb770c4a0f2c385835f12a6005c00a801307ca2b6c8a089591b322e1c1b58ae11a220f8c8adc24915a12dae1b58b6aa2832e0c5bb8cf112a6005c00a801312b644d45c38e85214b34dc8525135802e01e401a880b23ae3d0a742c88315d901de5bd80c5002e01dc4aa807500f211fc4c886031d0a2494053879903de1d5481286c10a7e43644ae8851078d43664a983b112b22172742c013002a005c23f899111ea2dec0628077170633c44aa807500f22b5c86c879903de2adc3aa862d204a1b045b98f291596352428f91351d0a0f1a89acb730a3e254c4ac8d99170e1f8c7f850d996f6031403b847f1322180c48b80a680ef263c4c9834300ee248c24880a680ef0dcc4c78b8319e20d7c4aa8075002e005403c801315ae01dc55b87550c5a40943608b730a3e24245c787eb1f2533c64aa8017002a004c3af87670ec22e6c55b898f13260d0c03b848d084a43640534077931e))) (q (q (ReplayFast.packedGroup 6 0x19c294ec81912960e5a94dc57d17d615fa46ec8dd09fa22d430084daa53311cc94b81b31a194a5e1e983a6a52b0d7449f507d99fa41f2949c3c5244e0f0a948c02102194a3e17388baa50f0ea41d281bf250d4a361b683a52517113c2288080a5130dbc3fe83a9074a20c441981bf0ba64a1e18a8080a20335e474591210d021a2448089490c5e18c488051219af23a2c8905285954a2d32940c63925014a0e3fe8834a5031aac336527f8baa070c04051a78c66469a93ec9110f0e181293dcaaf0dca48dc4c385e703a602fc0ce832d138a273c68189f9134613040bc83671561115e22b874d1f9e001422a8976a1fb1bb437281d3034243f222bc97912ea115c0024ab395ea29345598818a4f3187c35d87d4a4ef21bc93ac28510b53d8e4658f62840329a42558201010129a61ad84a888df10ec220846f14d226fa939c7b30f6a1ee430481a51a4149c64929030a4df0d744a3526d8e663b62935c61f0fbd2076017802d103949a60368b13119d3de631d8f791e19499e06c8e1c956f255455b4dcd8afe37342bd5265837e042a6b1c56d1de503561d480d51dc912d625a8d629aef025c04a80990c4618ec34087612261004e0098d76826f004c09b44638026118a0ffc01303fd23be00988ee91bf004c46f454b8026152a6cec0131b390a76009829c91e3004c478456180261582470c01311c1479e00991e6a397004c8e550e58026439277bc0131ded437e00990dea07b004c81e409d80260272834c01320d1437600990dc8137004c04d4045802601125e1c0131785027e009809e808f004c02350d38026434a024c01300912ede0098bb69c97004c72550278026409a73dc0131cf53f3e0098fcea127004c8494ee580263b92785c0131e153bd60098ef4800b004c0024e118026384276ec0131db937860098de09dbf004c76f4b0980262c226b4c0131ad1020600980809a4b004c6925263838606dc21750719c122ac44b5908f09721c943909070a4c3174c285525f8ee2260a92ec1b50321496e3a38974a4b30c14174525788ba06f44bc5255837212b2928d25107d62c7a929c1bd0425494655a845d24a20d741ad8977002600144728bdb038225e2928c01308ba392c2584cef8ffe2182598c01319dd27ae3b387b485f313bc27389ea848f1f8c1238b31249e0be2925c61f10da15e2598cd731662492a17cd1651a060a7c17c8d1ea49f09d47c38840a49b045c34281cf028d091e123924b84823452924c3db08e642e290fc3db078d45163639144a40303b45c951dd8d8e478a8dcc12f0785450644289649cb339646bd50e18ffe24746cc49199232264285fc04d235247a42aa500183ce04c25ddc92b0fb52e6e4378e34972713b46ea87c0970f147c5c1c62d0ec21a025bdc5410d492dde343826f02260f225b9c51f09da0b22013c61f0aed005e0268b7a802b0d848024013804e005c00a801307be2c7a5b7c777130d2d9e22180e907352d8e3bc8e7e95b7220c58f403380660a42013c017002a004c013895d163d009e0138883172500de19984ae804f005c00a8013004e2c7a01ac47f1c8100ce1a091b8806318b45cd402796c62dcc01b8027002e00540098035006200cc593900122ae450456d8b671c720f0c5b7847f000d2d9e00a801302620284435829095b7009c0098ab787820f14156c47d026100ce5c1921f170e00540098017006a2b84276914115a209241568bbb15f22bec6ec8ded0cae1c2c3908b25240225e2018d21f170e00540098017006a2b845b9803315b62b145bb84ed01da42fc57c8afb1bb237b432f865b0e16188c4a686270c4a0e5c55b802504921dfc3588b670d3a1f5401885f30a8142fe00b8013002a00d45708ac516ee2eee90f8b8709da2eea3e0c2490f82252c6ba4b6392ba2e4a156d21f170e00540098017006a2b844a6862500ee00941568b629e8f23dc4c24ebb89c21f9c40c4e9f84de0afa5cdc7710d092e3e30b893c96f714642aa492382263aea053c771130d01d631687610d0900de00b8015002600dc5938b1f0796005c00a8013006a2b848ab8074806f0f2c00b801500262e4c01a8ae1006e01d656d83cd22822d9a01bc075173600dc5a38ac717260f2c00b80150026029c23480331706018401282ad8d722e3a053c3cb004e0f0c089812716f609c40198b8280eb00dc56383cb1726009c23f83c3022601d409390bf16f501d61e5802708fe0f041e180150026005c01a8ae100ea2b6c1e68b671d3e0ab425781e10262380c1094037802a004c00b83cb006a2b840138037173611fc1e1892315b60f345b380a703de264a491c3cb004e11fc1e08f47014e264400a89232439029e1e5802708fe0f0414189931322180c053467f8e423d4a01bc037172611cc5b7897f002a004c00b83cb006a2b844ae888515a20f345b18033000d00de4bf80150026005c1e58b93006a2b8490f8b87004e0f0c01b8ad1079a09245b18033024e2e0c5bd8007159a4384592844d0cfe4772870c03317063724726921f170e2bdc3908fbd16e500de5c98885079600da85fd0e123a100d601390be806300c401a851790e6145a923c6250d0d491637f92438c0622d2920c1cd039e261a91dc0ed23b548be1ee81271c7148a609386b319f5489e19f8290a43f45dc5c9521d86820a42909c3dd0422129a900c435089a) (ReplayFast.packedGroup 6 0x25b25f9c3e707492fbe1fc896097cf0dcc72a4b5790ee258255dc7e325612ad611582668a43268c290883e933b03841d642f585ce22da05cc27f078102ce00f810e8013304c00480b2816b007c05a40b7803e08cc05ac2291dc902a6011850e813321bc1604097921e3b0a04ac44d12f901ce481806f930a0ca49634009982636045f38bf705ea202c037807300122d5c80186770ce218f4285400997ce2fdc3558bfb001225fc4ce80b9016e21ac4838944801336045f38bf705ea25fc405800900e6302c3f18f8b17f636944ce8095004218fc285867501a6255a04acc0b1f162fec0548c030ece2fcc28f86c5012e025404c8073026202d45258bef0c4618ec31e8d771fe22ad42d28aa311ea29e46b28f3a816b02a460180b7016a0fac257846900c22d246c48fab15752fbe3628f8b012a04c46058bfb0152300c3b38bf30a3e25fc04c87a705ea02dc05a809700de01cc525810b0cea142c26583df1c7212bc0c88bef0e023e4c3169130a007455c703810a96af008431f8b569f170bd4037807320221aac94091b31c0e142c7a8c021021536065f38bf71b02407c7c54d8197ce451c5fb4c17a0fe195a5f3cbe722a6302a5f3c099012e02548018c171b02292c3f180b7016a0f7c25784b117de10d44ae8ddf11062f9c5f982491f4235d41e68af11ea2189453a5003a00602a4601872107be02dc05a84af096211a421a92cd9f9a2612801c7e30152300c05c80b711ea400c60b8943128a22fc44192b117e54b2e390896aa0ef1d9c31287210d0241dc4b552c984ce0e92963c7e310814b161b5860aa58723043f28f5f102e10d411e83a4a58308a413352bf86e6413295ecb491d1e474295dc2c3058208a413552b989a2150295bc32b1a054ad631687711e51056600f8190815302a45fb81590d7a304a68cc98703ae1a12054c0a91a320562895c8f51f4711a44c24f3d8e5625ba274c72909d2195a696c3c322560f1a68cc6cb18252f8e3af847f132902a660980a901652e7e432895c96b734b427940a982b202e405b80b51a321f6c3af8f3d130623d44a28c131f462f8c5cf80a916b61b1c43b888510d62fcc6038be718162dcc959c51f22022a2a79ecfa312fe02e405a8d190fb61d7c0ac862516923a3c340851318261b1c5f98f29181621ac41491771e794aae3238956a2bb045c3bd8684a2070f6c81d4fa58bda440a71ece8b1b7e38f26a0c6491a813e8e5fd92ab18253dfe5a48b47157a382475786569edf2d4c8ed4f6d821a0eaa7a6c5a30dfd33d64348cf49e8313344ab4f3d933a301a796c3a9019e3b92793c1f90f71363e26a8540983713542a24c0f87aa0ae2157c3c9055e0f0a5c1c18f08612cb646088169367232c4b548af92a60f6c1e140098012304a455d15d0c1922a6554860c82231c5c4b540b39f4a306a004c009180e21dc05c80b7128a002460387f70ff2025c04c8fa5124d00267b782f512a61f84039880b1b1e302c00486ab0d821af49598bfb17e6300c088851f100e201455a80cf115202cc4ac8885252522a604c8097012a002403982f51ede202c9598111100e201455a8101149603446c78c0b0d822fcc3558bfb0a3e1af4601895111563cf43838af122623a2c5c140b3817202dc4a088f5121220fc60d80719a922d2c7ba40099b1e202c7b780b9016601cc5fb8fff00122fcc35a88831f4500267b787e10012303c7b689b31aea2fec57886b11b7e356c6018071165a305c46092b080e33dbc3588c03181e363c605880b05ea1f840388073117e23cc0328c1b11ee260c44f85811e590026454888517ce3dbc2768d8f18161f8405c80b70012250c45f88d5102a305c57c92b11b2e300c35886cb17f62dcc5f14009915222145f38f6f09da363c60582f50fc22e7c0548b5b11ea242449488af183625d460b8f2718064ac47968721119a232c4c18d371e9a2d245fd8abd0d72197c00480eb17c53c9e17a80b9016a1ac43ed8bfb0ebe378e3128ff291533dbc05c80b71bc62fec4d988a91e81378e7b787e1017202dc3588c031bc63c9c4a088bf11aa4ac460b4f27817202dc454c8a9128d378e7b786b11806363c3f080b9016e025c04c8f272562305c0328f7e9b1f3dbc17a87e1013201cc3ff880110d63db46c78de30b4e3c9c60d88f5133a205c5fd8af10d6236fc6018f2d13053e8e7d184d50af13cf6605880700e20df4405826b117e058c79e8be6a567254436092af0ce93ffe267850e9e5b25447964fd7831e1c1a7b7c95b10ee301c7eb8c1b02b2300c4ad895f05ea25443f080b9016e01cc6c388851106302c5f38bf3255e19b45fb84ed1ffe305c95888bf119a232c4a188f51e9a20641248f6ea0a73eb44c24f4d8e42220c5f9888517ce2bc457c8dbf1af237647ba9095107e197c7a885191e993ffe7eb8c1b1b0e302c4ad888317e60bd44a887e112ea3ffc45f8e87102a144c28f8af117f636fc8294fd782b2300c4ad82f512a21f840398d8710ee220c6058c0717e64abc3368bf709da3f5c60b897500ca22fc4948bfb102a263c3128af10ebe3a2c7944fd78fc23f5c958c7211e3d3f5e05c80b7117e23047eb52af899e142a930c4cf24c14ab61b083cd20094aae358815897df0d845f752a98c5a449c05352a788d237da952c63d1e294a8e26e882e9d5f1374757896aa5430db44ab529f820e)) (q (ReplayFast.packedGroup 6 0x4f1e2ea830f010206dc931842d06620de446a82eaa78b22e445a823905d144d647f9134a7870f7471c53c190de49ba9dfc48313214ef647b87eb1fe54eee2458991122a07fa9dcc103074d4ede14383c4a76b1b241b59003024e465c72d8eb316054ece38b86eaa763116c22c8080a75b4eb438153af8c763c349d6c6ff030e166c04053ab8d56372a9d4cab704fe011a9cecf0b273a4ea2724c6c11c914ea64bb89750e9e118a9d3c419082a0d9c1b4843f087a34529d2c25510654e8e47b8ffd1ecd4e863a49092a73f094c1d2539d91d6118a8b6c85b22da21729cdc5072733096c41a539785c6006a9cac481003524964928990a727121400d539188961124040538f8b0a34826aec7e51ebe23046ae538d8ee23fca9c5c51f1f254e262139358a70f242c48680188403332c3868cbe80130024100527f801249fa943c009250d4a36004928c88af002422b528980124a22598c0091661004e0048012826f002409b44638012118a477c00911dd452e004914a91bf002446f454b8012152a6cec0091b390a76004829c91e3002447851e78012479a872c00921c93bde0048ef6a1bf002486f503d801240f286ec00921b9006e004801a8033002400c401d80120072813c009204d39ee0048e7aa05300248144fcf80123f3a849c00921253e660048f98965f00245974f0b80123c2a77ac0091de9001600480049c2300247084edd80123b726f0c0091bc13b7e0048ede961300245844d69801235a202ac00900a9015e00480569ab300246ac408180120202692c0091a494e1617f8444a70721b4488853310bd4e0600491cb0032007400d804910bd4dfe004873f0e7602029b9c3d726e505be4e1816f139d2cb63f28b2ca6fb0c44135537b9006200458f53798ff61ff458f427b8012007413d501580121e5c3cc90149e3f230478f537793224bb41e453758012098458888330ba64a1a945c00925154dce00481371d514dc618a831307594dbe08183e917b54db63908dac9afb002400e8d7ca5e700241e2885d25e6216a9b5c1b7260d426e0f8909aa6d314743048556a6cf19c433a86bb0a154d9600487450e9202029b1c377003e36241ec80cf17414d8639d8706a6bf22ec45a833d05d14d76004801b00320074566535b916a22e4403935986760ba2470c00911c14d5e00488e5208236729aac0090a0a4884417883317a617541898080a2830fd48a05007a00e1a229a9c0230b3e0baa510c87514414d4609683c8a69f0954871534d804204c2983c1e7260d49f629e861724f92b76431885a8e5b1f947af88c11b5a23fc40b8f63035a0bec4d58d1f15ba340c3b687770e594d2e433885aa69314c434e534791ee318a977c88725dd4d1610887dca68728c44df5341910e251a99fc26f258d4cf61ad84b0a677002449f893d06b618747e78de112f94ce6095809a915722fc303893c8be31c843b38d370c4a2d245a38b4d157a3a3c7048aeb1ea63e14340896b12de27ac27781a90a4a233445542c78be20b1a99bc00718a54cd600487cb041e424c4a1533385063bf2998c0cb02f14cbe09a87b8a65b13b4743532b851e216a994cab1168e262a7e3cfc71b594c9e2c08d5ea64b0c44215422384460b52991c77b130e075c34553218a3e23dc7434f179b7e29c44c389830dca0cb42f38f16a63f0f7c1e050c58fca431298ec8c11d0d373e00488830c3e1b1c8f187d507ee0fd402a8dcf0afa1324775531b89da4c6628f8e86a62f18941da53158b8e169a989c7610f694c46312930f853225aa986cc75049230ea985c7090dfe06dc0c8530980f61d72983c0d7032107fe004801903fd068e0d18c990e2e32da68bc6290486345a982cf110e121bfc0db93038ba21d72980c28307814bfe1f192fd886608c414852f9891e4be297dc79b123e263a97cc92113214bde004801b003a006459252f58af615f42e5850ea5e707b46ac52f180a60b0a977c05305814bb61a091caa5d704bc34f51cb8012472a974c047008a0f2288bc949222d01661be805880ef0f3403b45ef8c4e17ba908c37d2421237640288dca18f22348634ec5918a3b125e5c37717951d5e00481b301011d4e3a9807d0ead1c56313871488df110c23740598526016278fc7e31e3d0be601682f89b4f01046d345ef86c217ba908c97f000d459601f916491bb164446e4a6786c2299a7f6c0ad1fd943c631e90f0a35f2e248d7512d91ce48422b0c6390ac1447e25e911e898b131489650db8c06436a7bdc7eb1ef549de4899276a51f201c9474dfd87b637f2547c4b7151d2a4e1b98a92844b0bdc11246db86721b6a95cc5f9257149864129260a4b308ac92c52e78af617cc2bf52e58012006c00c801d15ad3a5674a8bb6a003035c8004bb78012006400e801b176d4b8e626828719b94b8607d80de9607002458151cb8036472a609c9f11585301e2268978801300246039177182534463908d10a5bf08f426e8836a5bb0f4c23f83c0a5b710d407083a6a5b3007c12d8ee4a5af0f641d352d586f2255a969c96f0f720bfc9209272a5a31d8c38887b4a59f37247a952b186e612241e0515b8ece1a245438060a0ff08a4949500386d6049c1eb83c49f17049c1ee8d2c9e77007c0854ec386d63b94796801f2525360601081909aef10ec8ad4c0b8ed639fa601c10717f70fb41d44bf78876) (q (ReplayFast.packedGroup 6 0x33ac4c38b4915ea4312a6cd0850dfd535e34f8dcb03fe04b429b80488f8f1f1c4a154d5a97e50c2a69c4c90a7d534606b8130a99b339447b8cdea95b51ec31d943103d252fca668797091e007400c94ad0321533e2b485cb0c415336a3d94a3a86207a4a5f863b0dfe171426594a2a99736fc4c354bda1a641a2a3dc47305da11ec4ba947aa94f0dac763547b9e22527c9c9846928f652f4a538bbf29921bfca61c883298552f6a498f110e0e1c144aa86470c821924286804520d2011c2b694bd078951ee78894cb09ba2efca3d54cb8f2e1bfca64c6470c92027aa3dd47b0e0e1c1400e801916064bdc4a88623131a1e0c5938a0f15de2b4c43087211e32431a5dfc01d00322efc28754c786c2531628f93c6a9871d7c3c08ceb130e53065a38e09194233546718ce926da332aa5fc0d1293552f624d87dea977432c67654a78a1a14440108bbea92715a42e58510a727157c264850c85db529c1769493296a4e4aa5ccaf5102952de12b8316a95f220c4a185cb0a15529e1769493296a006c19d8b03295e1ff441594a6a96b07c40f48f0ca967083c04054b18d7a1e9aa57d4af100e52a2a57c0a1292618ec011801f28620644a4d94ad80fa528ea48850aa9270bb4011949329461ff441594ad003606340f887051f6a166ca3e54ad86f20cfca55c2e10475528ea4982ed1e22528c0f89392a9471c140c69392a9270bb4a498879294552a61a1833b116d529e1ba823aa94b297c52e54a385da524c2b48f11293e006ca50c3350686250aa49c0230a1a14243fe882b00fa1714a49949f83e207a43825493803e006c581819106761c1c4aa823aa72b12449ca42ed88e60bb4a49856d014618ec00f8f79293619c2a4ec3752906042412b8080a93706cc0c8549385da524c31d854ca93317f44a15497800e31f2a4acdbf1e8d524e051847305da008c00f850b00fa06447bc4f69996a33847b48c92a8eb001c6298c7f261a51d2a48c56d0ce1523e1b08a5ca8f30dd44ab42ed804651e4176859328f952360b381690372043aa45c7eb10815226320869c85db51e443b82eca90f327ca42d3a31939520e9d8948187a60e92a3fcc6f0c4a31b2380c023003e1904380819100fa14242b6855f0d390bb60518473014a51fc1ba947910561ff4011801f08d221e4431850900fa01fc0c887050e0e1d7c3c886030c46510c67582ed130e08ec5a4826f1d1e33749d18c8d1e5232baa3fd47908e6028c011801f28f6064403e947d90f21422a3cc0230a1a220ca3c544fa89e326aa3cc4730146007c011850f00fa0644a3c547b8f2e1c12a3cc50f00fe01f42868f1108d2137443694490e0a1c1c301895128863b7ca3bce7919d551d6a398e5f15ea3eac40c946ea8e72d244c354719cbe51b2a37ccd319563344644851f1ef551b640c90c728d7318c1248c4aa18b338c66a90c519d151a624c8942a8cf0fa47544e7999c6335466e8ce91e8e39e48634a239446338aa32ccd311ee3342a24c797122a5122a31c3a507560f5c086546199da32cc3b38ccca8a35144655545f998e1d9c6564e5f9cbe334c3f58cd0a8bb32d4667867f1949516e6588767199551661ab8316a8af200c4ab5455930e39e440a545384fe08eaa28c7671989513e3908cc4a89b0e941d583ed0219512e40192d4a8931bfc31d850f0a1a172c2af8604a88f172c28454458e6649e2a21c0810b364372a20c1ed03ce10caa1fccdf0e2e32eaa1ec51f0c4a153c6cb8a78a87701f403f84669e9b191c7a6543987ce0eb2a1bc1f90f7207640a548fb84ea23ec42053f780364fdaa1ac351286711ec257409986ba026268bcd751dda197c68b8656a86318ec7bc8fb50e0d50be39e863b11e225d446d88ef036a06fc7bc87071f6a19d2a16c90b121a07fa9dcc08127624ee2a15c18d1e19065e3208645036e3c040cb85d50b8e4a3a764c61f1d9150a6740869ca84f0da453a542592a60ea2095c64502561a92536c25d075911c60498a6d08e136ae0838daaa8471fdc434885aa26f05cc89b542183d60dcc219909b060e0baa911c43b17ee488c209541f86ea026a720c1270d661a8c720898f09223562a0ec12728370f741e35419922e2642a0bc6a92691505614183c8a827123c248801ca82319cc5e9810aa81f19d40a9866ca81b21d42978d0aa8170d4415c53f982460f1a814c5a31169213629e9029090a121c42653f5a7ea4fe267ac7f719e9502640188611222244c00d5407825e11f41e453ef8a7a11f423d93eea80b14ec4305403850e0f6c43793fca80327c411683c8a7ff04b49ea53fda5e6440a9fdc33512854fe60f8860306864fde00c801d16314fd630181f10686006a9f9c12d0c8a1a929f8c47d16060dac1e9847b03fe0f129f7c01b27c14fb6488891303fd4fae50b89c2a7d310d46de53e7921e26529f2c5a326bd4f8e1b583d520754f8629d853d00320122012c01d0032006c0124bb786d60f549db484da7022edc42689510d494f7e14791e70d494f7622d8212a3d3070408645598aaa47a42ac53db80aa15f29ecc36b07aa4c029ebc0810a0e19b29eac803100201129e9cee5021a01ec13353d19c1241829e7c85b051e3a529e6c5f30a7d4f2e12d83a8a79312244cc4e5d9cba1eea9e3c6251f250c262ea93c7095a12a40de83f701020c24217842b2096077c1bd87370325) (ReplayFast.packedGroup 6 0x3ad2212c42505da51d41dd882b10f621dc39994c30ba204da212c2ed28ea0eec31d8821091e1092a3ac3bb05da4e4e43c8ef295b70daca414acd87ae3ad2212cacd2726255a1ddc2ed07762b6c0f886f121e6109467e8603003910961dd82ed15b61bc487981f1293e4dfc3358733084a1744285856903e242cc4418887131a1e9c9c99475298526364c691b0a93f17447758fff0046436c00e4adb87760bb4826856915b619aca4f94fca1670b7400d8807216553f69bf8733110e46c4486890b08fa4d7400d800729f70daca3a54d98bc207b40f4809b06ee037aa4fc2ed077641342b485d1121233f428791b126fd41362e8949f0a2110961dd82ed0ba2480c21281f10de21e44879801d03fe143c6c8850a884b0bb42e89203084a15b4a4444258c82174428890850e7e19949fd43bb85da1094399937f209a53640f883bb0f4e4d662fa9358a18b4ec41d343bb85da174490184250c76199486286a111064abc1dd8e62a18b53643af904d05da109439e90c4a9b353ec44194d8a9f71094a6c84f7209a0bb431d873308f619ac44394c30ba24ec45669393252d536617685d1084a527e31d9085293e142aa61c00718f5527e010841ca7f71a8c9838708a09b0bb421287330ba241340f8898d0f2e533ca4f93fb003a52d6441850aa93f26349fd9014a09b109431d82ed209a00849fac4cb08394136212863b05da4dfc2e8850b0ad2123c8268acca7270dd41bb809ea09b24548d84acd959a3ed400c841d883a1c22566c0a303d23ed4384442585da1744788939329263bac7ff85110042191c2b6841d159a1c2421281f11612191c826801d26b3180c8d8504d8e6e07c405287a7209a0eec35051bb8c4a2bf2687caf91bb22c666508f5319612b3617685d10a223bac7888469159a2c640f8847b2986007258cc2ed15b73c447758021083a191c3844acd804210743238709084b1e5ca09441d836e07a40c842ed85da10745668adb104252a458c84ff296a1094a74809f1a1d109631d8f0d084a395258cc41d15b62084a548acd05da2c640f894e9237621f427c8b1ea3772c640f88acd083a2b6c41094a905da53bc5df8603003a343e43b91ba9633107456d8acd1a1e2c62592d28b07552b6ea7d8b25296a2b349ac949f29d2107417693f509ee2b6a9fad4b529d21d7c31d8469210a2efc38388f50c064fd4213801d11762bb48dd87e10ffe4b944c58b491f563994a6c8024a9f72c94a5a8acd26b2527ca74841d05da263467e8bbf15b64212a4fc48515994d6659294b50c762b3420e82ed1e9a350437f809d013e4214441827a964b2b3420e82ed1e22527c7eb8b19164a2efc301801d15b614325dfc8b5117225442138706964b0d0c67e809c96331bfc3828951084e22ea566cbbf29f613fc17694b5083a2084a54882b0a0e2b3486d801926ba2c9458c8137149646ec43f8ac5242146ee00c8b1e964b53eca5a841d177e2084a5482ed105613fc2838acd21b626343c188b7299e0ba41818942959b18eca5484691e1a1bfc85a816d03221684566807b036a4d644bd88b7164a23d44848b19026e292c8dd948ea9f710745df882129520bb4a7e81f121b60074a7d54dd8c825372a7ec41d177e20841768f4d29f721e483e50b58c9242d400c54f983d2026c3248702a0fb53bca7c85089a1f21e4a774bbf88f60bb420e8bbf296a18eca648d0f004200647bc8603297e524483e4d0f88f60bb420e8bbf296a343c31d94fb0ada13dca6e809f20d22b1413d54fba10a1c1c0c8807d00f64abc9af4d0f85da10745df94b508f618ec687801d003253244c68adb20f94d6e8d88080a0fb41f49ad850aa99318ec37f8703210a52fca484bbf9e22527c8798bbf29921bfc86d86031ffe4d6e03f935a977f3c445df801d0e0e143c4a894f980fe4d7a879c34321e64d6aa7bcfad1e8d1076239841ca9eb3504a5186fea9d300642fd8fd6a8f70dcc9554fd78c923f5a7dbd3b106e23eda09bc36b07a604dc1d24a5399c6323c66e8c4d196230cc3f588f70a3e294aa2acc8d1896336c65794e918614ef631293bc883b107443b841d08fe5154176947b29e221e443194f388d25392a78c47b0efe1e449fb801d00324d749f88ae110f64842a2ac2ed29be107441082ed28a953be2e284cb0a1153b69d883aaa9d731ec632836108251ef63de809ca9d3147c16454e786d63cb41e254e599d6338c6478cb119ba3d1c28f94e39f5a3deaa70c8211fd5537e32394ad8c922c7aa3dc0a31f6a527a893cca118f6338c6588cdd18ca0d8431287eb224e3d1aa34c00718fd51564ab87030dfe036ca51441da8f618eca3482ed2862063ca5186ff083a25ec21294b50ebe11a426e8485091252b43c093f7003a5152a56c63b295a255c267906929b31aac86954ad8ebe431623484dd2189528e7da84cb013d51a64ba9468a61b4c3462954778d4e535a9a3d34718c14c8666a8ce319d2323c6588cdd11824c82a34d469295a51eca5a82ed08d2137423d94770ebe1e049fb801d0032515697b8ad315de1f944609454a8ef51eca34863b24f25362a3ac3d3174151a6a56947b296a11a426e94a30ebe51dc2b6866929be1e9c30185f528d24314442886b12860d6c24a8bdb28e9537e23d87910d56536e00c827aa8ef536c6d29476a9bb1e4400e801921a5536e3af886b218b))))) (q (q (q (ReplayFast.packedGroup 6 0x559632486feaac7472c0ff83c6aabb1a7caa7c5ff0a815356a6a926c9f6b10d407083aa81af035c0224df585b24fd406d887910c621ec0518fb520fa15046fa84dd2a9d37d63208df4aa9f507c6758e5b14a5552663e8c730e4231b283ec1ef20f954ae183823aa967516c67551fd9eea31ca83ec1e70e091ef68fe8ca485b3036c410907d0c76491428393f510f620ac09b954f05b22b6c00394b326ba54cc3de42d98c764914a5988b72a660b64786952b23620c1c1ad87cb095954ae174952b06aa1f1c33854b3921a4e1ca5942d9aa92439416c9516aa9f036c410907d0c76553aa96c7851e1a54bc0ef9397925e1f6a83ec0db10f2208409b94ef20fa22d445d823112164e5c11b952d2aba0f22922c5a12489558616c955f869a0c5aaaec1ef0e09490e2d0924297e70dac5f9555b8b421e0437f5559a5da0f1aaabc7030e0e1e5c7da555586ee0272a0cc9550792472ca0c8046a7eb54349fa5553882e104c19282d4aaa31704934554fa83e255aaa6cc5918ae19fc62e550d8f3204dc4c94bc387b62f0a4e6c1b513994fd609b950d0c924fd44c9541992aa0a241e453f58f2e4fd4a0c801aaa97327464a8f29190149560df9254aa9301ec0c2809d05d1543606d88212a19551e8a18c00aa8b32a43908c94a7eb1e5c9fa5543895212b41f9904a849b4fac1265541819e0112a9fc721198d54f645a833d117554ee1418344aa7332cc6518c671c5230d2a9ac2510475549e16c88b68317062c04d541f86ee507a4ccccff17ed212e4cc884b0dfd547e12e83a491631894520484b8bfa3ed206dc0db026e212c4a889550c761924775850f0a1a3c4403f8887116a22ec9af89091262242c115939711621e14a9148b1a9860f4c25782051dc9212e09b951f10961744775937f2a2a52a41ad94c327620f4c254484baa3e036c425829b0b363c4484294a90ada549c49888b12a6e530ca9a8670aa6f08249355535821204049d88081296e026aa93c0db10960a6c842856d0b3652a4788951f2a5e3c3433887852986042408095269097036c09b884b2952221c03e807f0b8a548438390cd01ae007c457935eaa6310ec20b484b81b6212c4869387121652ce00d8b1e9097036c42585690abe15b4a8f95310a02532433895290b4254cc86987a724d646c4a5950d38d42033c8695533900e4e5c45b55318a1e3c4403f88b51172201ca8c82e8aa5f06040c59527aa4e0202a96c1e703160f24118809aaa57020417480ff013954a637f94150e0d212e842888b120e212aa93d1d30135547e06d948792123cfa3ebccb319be3ca464840db826e1374a8f80db0c46255431d86410c923bac287850d29263c442b6886d110e3b7c03e87d719d6521c3c287812a262c7c13d83dd051204c41e4551387860f04022828903fd521e3af8e5f20d2530c5e783c3078209bc787948701c233546718ce911823caa3ebc70503224c1c0ef87d71bee530a06dcedf01b550560f594be9457213c44583d529060aac1e3484f92ae213c1e440dbaa3e544c06d886d09ba33ac3af8cd519c633a466e90c711ee28aa06dd51301b6545409b850b00fa5052a92cfad1315542e4899518a82b1e047da8785282a222c38393071bfa545aa0ac707260e403ca8b828f0791036ea89951f026e036c2b6855f10da221ca0a8501179e5494a85937329855496a92950b29862e8c8348e1d078e08a41d4866b02124334a1855258f221e543508bcb03fe077486954159dd6143c788870700fa433498381eb003e1a843d380a505220f1c5e7c3d32985036e26e90850a161434675807d26c2433498381eb01b62f3c43793210f225054a8b4bcf91160f244278bcf2985544ea8f9521110e544ca8a9522a97733646738ced297633fc6d65513aa424c14280950b29864ec41e995130cd60e9aa91c56d0ad21f52a90d0850a16174437f551f826e54764c994192029546e1248c66aa330d544a1551780320642a8ac7331dd5544e37f94c901463ed2a88caf52a1f431c671550d92ae542e1ba8377163d0ee659283b8aa1318ec69350db8c764eac86d86a0964b0db459254b590ee52d28d6c48506e646b2a6cc2df117551ee267947aa95321ec443850aa8eb32bc3b38cc8a1b71e440ff50b39042255a09bc473026d2c961bc8268884b1e4ca44442386da2c9220ed3931dd5106e2138708877707b40ff43b98846106c18b42ed8f26109209bc2ed0776208409b94a9083a21dc1dc441d8046107486d81f100390ee61dd82ed077218ec9c943b985da51d439983b89ac719946b143b988fe04dc1dd882110560bb49c9866b26fe52a47f594c329b242cc1ed835712ae0ddc1dc80430571541e003935ca9e71ccc9c954f198f63f74632441d8c8e00842d1841c884b3bcc6b1855f291104de1dd8877084a0eec09b84f92a0e53cc21294f0931b1ce40404425826e10940f887830f2e0074a6794a0826f0eec43b898d05da51d41dd87331056174409b887b298553c61dd842503e253c2a83c86307752636176947526fe1ccc2128797299e2632a78d4f108f61e4400d55059946189465953f5813a536a212c2ed084a008432393f4a9fb327ca7e8ca496332af458c5503994231ec6718cb119ba31943128f530fd60d849075501a9fe25bc67454ff966a36fc4c28ceaa9fb3d1c64e549f8382070c1d5548387aa) (ReplayFast.packedGroup 6 0x4dc82a8d2f29521714a2549b19362254c1e449b19c7e510c4d893f6a0ab0de482a5163831e2c7a697d16328aa222c2af856d164a15a413d80db026e34bca2585c50dfa3c44216842f0ce20dec16f90d320d20204107926aa8ab15a413d8be701b5512638384211175213e1bc884e964b09ec37f85c5295251242b480db04f64eb416f8137089210ac7068b2528a9512606d856904f64eb416f8821116e20aca24945592620c5aa24c56901b609ec6a88e549edb09f41a245699eda09ec06d94491c020a6c8b1856928aa0de4a6f813709ba528c44394ab08560b8400d879129834c8467554aba9be458c26e843529c1528e2b494df073e036c13d94491c021c1c0c3829b22c651541bc8e5f026e1374445856d294610ac8328b3905b608e46aa80810f221e0428094ab19aa4acca888b3b19c6332c9b68ca0a9473804383842119d6061c14d837909ba11240408501086a1d7c00f8957046a528ca8d879100360d541a288f52982260aa8dce5f29563354959855119c5528e3c0923f0942544aa24c0db28aa0de413d813729460b6c224842a82a308d40a8484b8c4a45ca2b4d45529be09ec06d81372aae06342b48887210a512400d891705c209f41a983448ad3537c8b1888b0ad2212c80a950d922e5462425c27b026e212aa70cce319d2154466a54df84f6036c41092d528a952b63af8791277b4ef467554a38dfe1c0c2e281870101515613d80db29ea3804a25cfd7163d4dee3ff8d26a2c709ec8b180db10da42147eb944b163d0a2e145801aa2c7036c13d90e39042349a13dc63b04f6538443b827b81b6025431d827b1e22192406d937b01b609ec8b1863b0a1e01fc1cf850d110e09b4320856d1e22524c31184dd295a5154a5190e2a8ab397c66a94ab256651c45788af914ea3764ab5954d070a1542959d51b189d438e4aa89512ade438a8b1c63b04f621b4286427b90c620ac3248955026e21e413d92e901b618eca7794a30a12172c320895512a2362c3c090e2a1672c2c450427b8c922c7c320863b10f253bc06d928f04f6417667594b3277909ee31d887929de255413d4f6d812a036a4eac2db0101213e1738432873f036c09b836d073e213c2e8866b26fe4a2c82e8422909f0e7c31d80db06da213c4ea8f6d0ada19a44ac850b0752255c03f822f110a099a7b6c39f0c7619c408080db109e27541b6813711064214a9090b30f223db2859c84f01b60e7c31d89d5253e04dc3388883210a04048b18e26945730345e88c8d19b62e346188c4b256651524eac36d2165213e06d839f0c760db409b884f0ada19a44ea90851fae537ca8680451455543631d836d28ad53b61b6844728cd537e44594df04a62c7aa6fd48311154dee9478b1e93ab20ac2838422909f036c1cf863b0ce20404427937b1a4d213e06d839f0c7604dc94f86710212040442794df29da17149b0904b0a02222c22389d4a9db0db4a7654df86da2084415850721ca4a2ca6f484f873e18ec3388101253e036c1b681372a1a54fc43690850e02458c427553f8c7619c4a868101253e54fc842888b00ae548414d87812ae602741ea9562aae70db4129801b05c209f41a9842b07420ae2a9fc63b0ce20404084836d0a0253b2a86c10102120db428394eda5160204a6fc42b083b0b6c58f439f883a0e7a4d7c3ab02be0e9237dc721193d0e7e37d80db0a1a04dc4d78887073d15468638cff1ebd0e7e7eb850f00fe01f41cf8550a1c7006c6aa90e30666250aa55ccd51032343c6508ce90e42332a1cfc36d04ce4b04115842b073e0f02a51c18d20fb1e143824f6d9c4e0f6483e95129aab52ac00d46fb9056036c09b89af1fae21e4284807d0aa30db422385511ed909eea86882101b63f5c09b895729be264c3cb86fb1aaa09ea71fc909288526be1b685c51e224a2c415842b1c7e108c0c7875705be0b6ca5140db81b621ac4d75163a0fa04c24d7d16301b653b431d949f2a7e220ca5a908500fa01fc2e895710d561bfc383829b219a1e9c00f89af014a242cab950c1814a4302ab9c2e9117155c631d95290ce1545614783c0a2c7036ca7686bd22c6527ca8a863b11064214a945569aa824a4aaaac6cb1c0d54fe06d813729da527ca9f554599fe2052a9fc63b110652d44c9908500fa4d844c887990f2e245ca8b54f386d60f6475a8957045e2e82a76c0db293e5386441850ca93f21dc06d539385da3272807d54519650bb6a9f8cde85b32554383829b201d036e06d82d905da1cf49c942ed85da0b642e880db105621e443d8ef30cd61ccc63d80071f6e53b41b78b1ea7eb1a742898f7a85db04dc16c80db27ea0bb431d88211326255c80a83752aa90bb62e8870b105613743ae82ed19d232846588f53157a2ceca78949f06de53561b88b1ea7eb0b64a7980da9beb048c0ff47018c821dfc37f42d9a7ea036c431887b10f237d416c882b026e55a438094d52986036cab4864129c11c06380877f29860f4cab6c36b232e3b0a380c50900fa53bc32087010e0a4c1c80786a5079215040528290aad34fd406d82d92ada20ac43c886310f6141c56d9568aadf1e043ea4151878205441e4556da7ea036c43188791bea0b64a77850900fa33ac9de875f2acb1c14ab28190a77b33746718c8f19424ef4658556b99ca32bc664867f193d55a66758c7b189a5394ab3c05918c9)) (q (ReplayFast.packedGroup 6 0x480c288856d27f62c2438580131a360c1c4bb401389ba004ca814d0f99ba313466a86f518c91bc620e810b0ba21bc46874fd78216174420e82ef0a1e191c7ff8d269a1f042c2e8841d05de143c323839f260a1ce47888709004214442b694931a1e06440ef87dc9a1f3f5c08585d1083a0bbc7ff8f110a1e191c1cf93050e720204a6c85110e1604dc26e888727220d6c25483d319d2343ca388cd49faf042c2e8841d05de3ffc95f4b258ba21bc2212c42505210bbe08585d1083a1bc41774a538e721f3c22ad23901010bbe22a949f0996191c1cf87090042042c0db819103be10742e880810992008c415813705de33f468d8931060e12b2177c709036e064405085d101021c2c26e82ef14a60d6c18b93b12a05294e0db93070d4923c63e884ac88ab0e7c09b8877132610741cf810b0ba221e4a7785090c8e1c240db808114a611544784a5390424afc20e882110f253bc08585d1073e14243238709036e0204a6c81370ba21d74040887910f613741ad9391095a08445298cea883b0e7c09b8993083a0e7c08585d110ee52d40108883255e4214399937f0e7e18ec3848b251a4e064405180a1299e249c8d84b25883a21dc44190850c760e7c384810b0ba24abca5a937f026e33f468d953d121624c4183801d03be12b220ec137083a0e7c4c9441d821619941cf85d1083a2c949019488964b107441084ff257e036a58cc049008a1a8a20ec10b0e7a2c64399937f0c760e7c385813709ba107426584f70e12222c592932129752c961ad8d1b060e550a20ec10b26fe174409b80db27220dcc216842b031e1072134d39105be415413489b0963318ec27f90e301b526c61ad9391062d1bc643b88830a211bbe9c8842e87670ecc66944cf9f76147c80343b3a8d62bf21cfc39f02161bbc2e8813710ee220ca5a92af0a22199433590cd099e43c44ab83b312bd133e085839f10ee174444185110e661cf49bf866b296a008c44292af10d61bbc26e90c1099e349c17794f304d2001c1ad8317292e10d4a2144cf82160e7c43b85d111061444399937f255e52d409b8cfd1a36490c4988307239a1e9a212c33913610e7e76f839e877b0daca31439f884a133c1cf9455021617441de875d038606f409b8ad6899f042c2e883bd084a1bc41cf875f0e16133c3cb8799299e3f5a267c4dd19d2133c2888cd51a1e21b4a8744cf89f2218c9de44258216174439c80810f8a1f0c1cf944b0de21c2c09b84dd069e250c47a84250f061e143af8ce92976260c5a38e0912de10d45924425873e512c08587c30ba21ce4040834f1286244c37887830f8a0ef409b887b224e042c2e8873901021bcc09b8b18877b51f4085873326fe1cfc332839f09ee133c26486ef026e49142129455069e3fac350812712ae0ecc1de805721ce530c15c83111aa14916378810b0e7a51f41cf87330e7e174409b92450f2e4054a67950ca95b33fc59654ab98ca33a463d843b29c1491627b84ff248a21bca6193b11c7e439ca54c36b28cd51f609b810b0de64dfc58cc373172d1bc61cf84cf02161bc426e8cfd248654f447a9455003a51f43cc875f0e1633ac4c18b19169151f61cf810b0de2133ca9e9243003a346c9bf8303060e079409b84ac873f042c09b839f01b5358e1bd8b1e873f17441cf947d0a1d0e7e3798d630dde4dfc39994a9172e0dec1cf54a986f20b6c219439f813a4054a5e410b8216191c265839f0dfd528e362929ea8f71af43ec54499cbe5122a2ac7910f2a007286dc6ab21b5512e3c08785003921c64388bd68df71bec664544995ea3eac40a946e979f10ac19884a895e70b5c040439f8216132c1cf8bcf0c8e008409b8af2a19b1e5c3cc8991122e0072579c88310ee4334288807d15e5510e63c855118e94336ab889590e0e273486652e99912326c65594c519a12f3e08584cb0c8e2f3c37f526599421894658525d847a2b6a922c4dd2981449e3c2877f164a4ec46758c7b224e559c6264bcf979e1e0c3cb94cf0216191c265829b1faf543400e4d2f86a654ea5e7c13702160e7c32384cb0536133c0a887070042497486681b11a5e2c942558e3f110e2f3a71fc4ab1c7e21bc5e74b258f022c9271fc88b1aa30d741ed84a69a5f13fc27c80210996191c38390cd03620a6c92e8863295a2c9600e8ad786aa12b2568cc57049230fa50fca1f04f126c619983168ad3112416b955e8a1b1894794441f849231321cfd47b021509ee2fa8603128508e65a487eb1f5639920a8c64705364914a9e801c821709ec06d839f026e26c411c810b1a821bfca7a8d5121c65484788856d0ce2349c0a892648217036c13d89b11c020a6c2b48ad102161e5c245801a821726c409b80db073e09ec2b4823915a23804383841f030e0a6c7eb8877110614340858603295e127c69382350781042e8ab810b0ce24044a584239936215a413d80db026e2b441bc842b0472349a568c86b10ee202469349b18ad209ec4d886ff0b8a52d24d8c13701b61bf42b4887701b6220c8428fd715a62214568886b15ae13741cf8ae1049236e45788dbf013e0274022804704f654843af829b296a01fc03e8137136115a6697813701b615a459286fd04f638fa37ed28f0dfa213a71fce3f12a622cc7eb92e89167254c37e88b29c7f51242e294490dfa0dcc21982df08960202697c56901b6) (ReplayFast.packedGroup 6 0x1ee43da924113962a9c30684ef0b76205241dc83b0d01553673f914f130d550e885914eaa7f424c9ad553b921a0d5423a93350959546e945836d29a310b4215818729a1544646b80db299d543e1e9836b0a6214b49f88bcb2a25540e32094890d3e14c4296812d2a662c62a74c2091ec9539613a8903258d53862e08814a9bf187c87388d92361439e040820f21cd534616f8080a99f235c2cd87350bad532e020803f10893cf62218f3c93671c944d94fd78c761aec7eb4fb389ba3ecc0094ab5860a2ad2a62c00f04e6149c42254c389de232c40a54c19dbe337a88ec5e51e850bee4c18b47161638245a48af51f8e2cb48638f5f1abe16f417d81ad0bc644747a154bda586255489352c39c9a382496154bb8bd219ec25f8526a96b084476454b18c3e1abc3ea54af963a229aa4fc8f715fe2d1c7bd89830a261d7ca4a546d8c3e1abc3bf91b1131a1f528a8c90122a1193e4608e4d1c122c2ca368b2d1b5a3d7c56884351142193c1628ab106be0e142018c5308e610aa874c37308e643a2a4bc249165952563549488a24f2c2c7048dad224e357aa49c6a70cd951f608983c4a8eb4fc41e1546b8202429208cd46b04c62c2408c546b8622236c3fc825b08c6166c9af54638b02227aa21cb0f16950a5676f8294a8371b0c6795243823e0112914cbf9177a1df28b3c36b106a0ea43fd87fd2ad140d63f6883e99e718ec67943ff8d4a159434f4307a6424dfc81a429599d60ffc46987f9060e209c14a883504c6096c9af85a322ce2c7a8e3c7f91fd5459e3248feaa01718ec08492429a8b06143814295860e0ffc469887910f6209c6748c8f18f60a540034bb390ae2ab48e3429598ca31ec1b0843b189a33743fc888d101601648058a4d1f56459c658851f1a8a2ecc6328c7b06c210ec6088b91130a211c5a382951c12297c1cc94f1080225b40d595509a8b29346a28d7aa2cf19049148c33079a3c841ca8ca101c2459a805ca61169210444c282c52015073e0ec81cea7f7038c8b2537988760d84208512584ea44925d9c8f5176622da0e7c1cf0295471e2aa85570b6e183a26bc77b13150ffe6758ce926f20c1c43c887b104e2e445ea8c1119ba338c6478c7b11ee1fac9fd94e519623eec57f8d491c122c2c5a5898316c61d7ca2d83ff18f630445ea8b9112de25b438588bf0b8223248a7872b194218ec6f886750dfe040426b43ff887a10fc1ff91c7229d4fee1e9836b0c823fac3fd87fd104655a4a12503f88d240fa9f9ca990819209e4138012a6f30c1c43d887919d633a49bc8cdd19c631346328c7b00b2001c21d94e51e8e19043bf8b470e06297c0b694eaa77b03b41e68148a6f333ac674870b19ba338ca788c4d18ca31ec59a8059292922b69d6870512aa22b42184307860e239c73d8187264b4e44730c3731cc14c869bf8f0ca61332043908c86a60b53a46a052d38f2e352a95fcc910a3e32ca957c61312850c1e76f8306a48b36fca65945f1e8e51d25c1c37b17053a7674e8984a4874dfc33a52038a5a136a893c70b0b021bfa878c18f1a822e5c216870926fe26340e185c70eb943a6162842aa1cf26342b8c7db0ae21f62871c3e927710c1e18387f91b323ffc43d80db29b6439c1b6883504b6438a873c7f91ffe3664a6d8835031a2ce468d90e704ca121c42750e7862209646b18430a1c739543238649013536664868d98931b1cd44c650cd8d664d1282ed32504c9401e95c86a496f700740ff8b7a9fff168448588b49ffb04f42194307860e33aa6d7c47328352b5e23a8ad6860f36bc183875f10f233746478ce3196223dc7fe8fba9faf1ccc3364f11888243a26d7c3070ebe1e443ca8cdd19c64e8c1378373257e4de49a884850031294e4c38983065a551c5e88b8d19ca323464f8cc90e424b4c965430799d6294c43c83071b5d38fe3368675020e1b526d7ccdd191e338c6588ccb11ee08e611c8f74873f240c4e5430790f20c1c31d92bf0ff61ff41cf841da7e61072592cb9726fd294e183863b01b61ccc6f88d410dfe19b433a86bf027a135e9bc883504c6096c3ab8597163d0c1e43c830709ae41724e8c8f71fe1135e32084d707a63fac4118ae289af135c67546f1847e0d8c13989d089af0c1c43c887b0db22e446088cdd194231346478ce919c6319466587eb11ee1c8423984d715fe2c146a48e091616365c5758b4b211e4b2c4b78f4713060c0446388c903b611bc0368319064a2a847c588a71e8630cc00b858a89af338c66e81911ece144c1379489283a1b5a212c07f2611107617786a4860f107443c887b060e362c30e861709ae061c2128080860f107432088790e024ae46a083070d49143e0c78d0c883b1cd439c808110f61074212c47306b64e442568373242608245cb842b29a20b6c1828425079110763208879083a1a7467d92b90e12063c183441d8e6a4e442398a52873f4ae46d78048860f4afc177c7fb0ffa01120c8ccdd1ef6338a09bc3eb1741036e009886b073e04dc4c980da8217191c00e818d0e11036e009839f021604dc177841d01b6174432384cb0e1206dc010819103be0c1c39984f710de530c9d88e3e883b107431d801302161744177886d255e349a20ec2ef02161744009830790da1442177c8630027004c20e8b250215004e20e82ef1e22042c2e8850f0c8e0e7c37887431fae))) (q (q (ReplayFast.packedGroup 6 0x11c6ee43b985be097418b42699dbe0a5466a8cdd11161b6467482690cde1d7c25c944529661bf42af949484d30ee463d8ce9052a09a44948937117e313466a8cdd18222e44445854711b2424c46b8199082a266466580070fea07d44ff900b194127fe3f192cb0e4255a4a628b35167e347c6df8aeb15521eec73f860c933331ec6268cdd131a083c93586c918661fd4632843b25591fd622d8f64882b066463d8c4d0ebe105480587f4882b1d7c63d8ce90fc630445ea8b910a8e32844cc8ccb29661d9c3b5876d2ad25314320914f082926663af94de877333a414a8c4d19aa1b644cc866f097218ec1dc499984d252448494843839a1eea134cedf01b60a5466a8cdd11161b6467482690cde1bf425c47f5a88a001a37ec75f19c65114a5987f50e1636b4704949e87731b64337875f19ba338c47b87e307f6449c1dc466f99ba338c47b8c1117220bec4c18fad032112e614a8cd519d2338c4608c4d19ba12e463d866f18ca26640b1466f8ebe337467188f707a616ae1b594bd15fe2d1c7b388431e8d14865868d5e89731d7c66e8c4d19c623dc3f183fb0772193c1e994bc8773338c66e8c1117aa2bfc5a3819111f63d1c2f491f684d333a414a80db189a3354445852118ca0924134863b0b560ee463d800708760d8435d87330dfa19bc5a480e1149a0e621dcc295111614846268cd518ca09a42d5952f0c9a33a406d8cdd0fc630445c8854713fe4e4466583b916922d1c57a8e091a1e0f3c84789b900da2a0427884b914ee0d7c23994d088370dcc31d841b0ae22efc485890d29b606345cb9320977f40f458f88052051106e243848529b61684485841b117127fe06d8fd68b5718ec3af944529661aa41ff812f285a540a134c52118ca33a414a80db19aa33743f18c4d18222f545c8888b0a8e328413485ab1996001c3909569298a31ec9c49053157a3a3c7d594e5177e439c65886250be209c43408eed13fe261c0eb8da6a1cf19049018b1f214f19040c7837b21e2387c219879505ca006281ec80706f240f2829cae916762d248478e7f130601b468f8903155a340c3068d63a4821eea2d5c521052a222c66e8269194231946748cd50fc631348298cb10c4a1bf45a48af5079e530c2d546fd930e1bf402c8c7a8b57319466a8cdd0fc630445ea8b9116922d1c57a89ff14ee382468783651e7a16aa37ec61f2a224e444c1898711ea11a44a194df0dfa53441aa944b1ac5414e30f877f0d5e51b485387dd121a0824a6d426981b61d7c1348007296631ec3209203214e55ac2b88b1f177f4a3c82a859b272115c61bd90f084d31d7c6328ce9189a187ca8894df21ce23d4485890d04d2536c63d8209087601642b8870b2a0109a6ab582688a4333a414a80db19aa33743f18c4d18222f545c8888b0a8e1484a97941b1fae30cc6658bbf18f6414ca5b8cb129d22d245a38b4d15ea3eac7048aeb079e5394885955113663d2e0368d1f155a3d2aaa8c9010a4a20fa7a5cd030c1a3d2aa74d3b1130e11a41b583d321d612ac1d3821303c25274050955ea96f54bc9d8863b0d52480c3fa867326fe04041ad94b7163d414e7eb863b0ebe52cc35492030ce604043d18b18977f54bc1b6928b2a3655ac2d0890b2aae2efa290cce9052a036c66a8cdd0fc631346088bd51722222c2a38ca129d2332c39095692ade31eca62957120a6148465885f100c239fc4c1832d2aa11486a6287e32ad21c846088bd51722151c32092030f2a1e44a6d890d2a662c7c05d957516922d1c5a68fab1c122bac885806d13862ab4ab98901212a1482abac98708d20f4c5e55053999653146088b910a8e414c65885f11cfe55da829c547214e4fc4aba89011cfe414c5a45575999653143f195690e4230445c89577168e2d347048aeb221601b45569574aaef1f8c66595690e4230445ea8b911306261c4819551aa862cec59f8af515d65542abacccb2ae718343da557199ba0a5466a8c4d19d2328444587e329d2332ca6280db2ade31ecab48c1117aa2e442a3875f29661d9c3b5876d0c82559c20a807d0b361c2498383feaacf1dac6088bd5172211a44c095431676414e7d5836b07a64b1c13783c0882b1f8c20a890320a6539220acd03139e101c20a54c5879e2334ab344159466223468f8199221610fc3ae8b3b166a1c0c7d58db102da531416a8414aadf0db4223956f2712546c686842b0b36458c0c682e5100a3ffc00e5389999632846748c11172211a4ab589870b42242c2f8928f177e22e465884252712387aab7c75f2966190490190a72ad6546c686859b22c5429e48586150a62429aa74c61f29d21e143c094db121a5462a74c61f2a224ec487394df06b6242c48694e929b555ae243848529b5458e94791629f47546c7d18c1117aa2e4447a89031a06347c0cc80810eba474c6a08b1eaad3232ca61956799fe4b2a111ce4d14be0f3c4e38d1f1472340c0ea84150446104a9d7d37f275d52de16e94b6a40720142d19202aabf0a441e35491830e112c730500ba6fe18ec805810929210ee64c1898711ea11a41dc5069a01602021dcd52f272253441dc826920aa254c1bd87f5275e22d42d19068aa5f235c2cd861b0a021cec2eb43b9a7224dfcaab826906b60ee2a4dcf0d1e9a51ac852952f2935555e9bf82df2aae22e26bec0191af9555e37c8430aaa3) (ReplayFast.packedGroup 6 0x10566088bd51722261c23495430322332a1dccce9110e323c1dc8ac7168e260c4c388f508d2546c46b8bbf0a1a429c65843b987720fec1be8887191e1f8c2768c111722393470494c3102a22fc2878b49169a3a3c575850d19621054665872112de1ee40d29384882b1dfc20a450f9306261c47a84690a1e2efa2f4c2432aa50ebe1c4865a832304fc0c842e3981e550a0c8c35d07ce4ec4254413f8c3a5442095c29504d2221c36c8bd51822337466a8c8f19d21f8c0958ce3118223dc09f8ca105c631941d78c7b29562fdc27584e116762cf459a8fab161e36fc0c8889f130a17a49f9858a875f338c20d8cdd11ee1f8c6478c1117aa2e441fd872d15fe2d1c0c88f67130a17a419481db0126272c51c83ae88373b1467f8750875f230458e8d5d1142110c58689bf15ea3d8a171ccdd11ee33a43af83e70b550ade7b3898504de11a4126c36b078104fe66e8ce311ee335467488c118222f542768abb265a39e486393190bd2076c578877d1af20ca47b3412b99d21d7c134824d0c760adc63283af18f60d84095937f26423d3437f816d0b3616840408181030a536c58f890d06a60b8c7b690f108d222fc911412b98f6319431d829519aa33743f18269110e323c6088bd517221d7c178807b11b20d6485a80db19961dac3b6841b16762bd47d58f631f3604ac39385ec82572cec5268b3f19961db43b594b305e20d8421d863b19ba30445ea8b910ebe17b409f91a5210e03a40fd805707960e644e4823d02da0ae43848e1f050609fc8e592b902562c7a20dc76b18ca31ec1b08c1117aa2e443af94f10e161c947869543073e05b4a528b46875f1d7c9d788d908350ade126863b0ebe09a44438295056e4dfc7a686ff2a42166c83442b784d21d7c12682b718f618ec674829519aa33743f18887191e0bc403d88d906b242d412e80db199652cc6d58057075e2cec57a8fab1ec63e6c50588f51319282eab394fe931b01fc8e98fb7163d17b64df914f1396240ca7f43af9366442c3b6876b18222f545c8839f137e2d244e58fab12062fec96342b787724eba126cce9052a335466e87e304d2221c6478ca109da0adc1268c65075e1d444669544875f2e445ea8c1118f60d843f183af16762bd455e8a771ec635d431586290486268c4e1872b01de47821d7cc7b06c210ec27687e312de1ca41d7881915e22bec53a8ded0ca20e621d7cc111e7a2e444df8a3113e60d8421d84ed111a1f8c5ea86d91416090c55c91bd14ee2984aa981d523be05ea126c2b718f632846748269110e323c14a8cd519ba30445ea8b910ebe0a4c36c837d075e332c0d886d904d20a4c14a8b9117aa304466e8cd5110e323c6748ca1056e31ec1be83af19961d7c1268203a1ce080a1d7c4ed0fc655a43908abb119a17b41cf8b3b166a2bd455e8fab1b620eba2f6c4ed0fc62d245a38af5157a3eac52f83af9aea0ebc32b420381b62634101424d856e33a43af8269110e01ec12694b3084a414a126c2f106fa31ec1348887191e0a5466a8ca109da33743f18c1117aa2e443af82930db22c8459d8b3515ea2af47d58db11ec635d41d7865714ee1cac1b3824c875f0ebc314821704324b1c4c085ed274e07547f142b7994233a41348887191e0a5466a8cdd18222f545c8875f056e31940378ccb170606c649a88d90362424a5c1cb83082901be27687e30ed61db4ab48721157601bc4668b3b15ea2af468b406f8fc61d4479e89bf1396240c37e8aff168e01ba37ec4ed1c9a372468b44158dfa036c20a898d01024eb46a0818712a22c7c42782e721e2078c9cb88b697071bf4134835908920942456c65f0cae03bc7ad42b7994233a41348887191e0a5466a8cdd0ebe0ee415b88bf126a424c55d88ad19950ade1b68269110e323c14a8cd5194213b46748cdd0fc61d7c15b8ccb2ad21c8455d88cd1f462d245a38af5157a38246ba865f12de08f47da43b991b20ee21cfc76b0eda442caa189bf073e2612128c2df1706094458f4203882a02041018d45163d282e27687e31e7a090c4df91bd152e29d41b2899b0a32282c2f2858e9f471d7c37e82b7199652cc3b5876d0c823e8c2cd91630e1143ee31d866c9a67318c21d8c78981f233487d4bfb84de303a396ce091c9a18ec326875f1182449c40e88f711fa30245e6872d1915083612e8bf2836326343ea87db041a06c469986d28407221c129836f21e2080c0c087d90e0619045fd4fe3929a18ac1d7821704324b1c4c08903083210444e2819f1fc547de3a889bea1e3201c7ff900ba016006a4cec23d1339439e011880527c935163248d4497f71b4c0818bfaa0172434a994b2186b201ec12e8b210e163f7c1f389971fae0eb4805810c9f3720142d184db1f36437285ac63b00fe1ccc6f88f4d2a5a52fc9b350538c821c0c37f9029a60e401a021c25d1fbe010c128c25105ba0c5a590c25d06b201ec03f83e727622c847eb9561075a42d4086500b84121f449c389429faf0fcc687c21109612d1640285a316892c8610489968087010c0238c0e915b061c4c688ad03761f6a4ffc59b251d26660e080808feb2c9c3908b208dfb20142d18fff1b32042a2afc1c1075912e68e9953511ea4cfa15bc0db056e105630e94ce856f105415a82b725190ee62278359077110561b6928b077202044c681871e9a350421882e7008a)) (q (ReplayFast.packedGroup 6 0x30242638bf09edb12249dd9376964b006c00e8ad287771e4c1dd8fb48df741a464446f38de62c921ffc6fb19c90eee3208f6d07fe4b4c4c98917077541a66688c9b0a1a32aa829cc81190631543128b20a05331dc6378c6b28fe3ca27bbc4912a2e00747bb4fb58c821e4c7b692d31326245c7da8b7a9fc74b4c4c78fb79326245c24892f69f6b1e4c0f681e91f6a1c2232ac65510313ed61ff90069f47083c3ed4f9b87e612ba0a8c8050b4605427b6c793131d3d6e09080449e1754a48524e798fc635cc17c88149c3f2c241ab84a89adf408c8b84d659f563d9a56fce0912da0e14838427d84fa502a397c06d15be1cba11dc2e7047535760dc81bb074d35561ed8473078d351606180f28027004c67542d985b240a43814d178102097456d4c0fa37a509c4cd4bfb86f210c25dfc46d13152e0e0f891cc86770cec2164b2186c229d258fc6250fc62bd47478fab14ee430c6bf915d1ece0da4273916494bb2ae47994a0f86aa243499a4a0b87a60dac03f95650bfa250c189928693cb03847c249c988e612b24c6c47b09591cf639e8f0b227e25d40028f99036a50c485247c786ba243499a877d87b650d2396c8ed08be25f2380c01d141d19be9c8847509590d267268e5306922ac22f6c01f0219163e5188b1c8a1f516c69b8cb08973322c82b8c8c80273b7c00943b987b60bee05c8bcb17850b76637836118b10a56639836118b909a66418767190d02c605880ad0f7d06c62348de102570f6c75e4013852a1b64095801319aa19bc674419184de11a490f404396e22fc464688f713060beca71401382560a541348887032218ec5c88bd51822337466a8c8f19d21f8c6d981b11996004c63d80431962147c14b82dd16922d1c57a8e8f1f56382452f82511f663d8c8978689181e442c71f89031a3e319468181d1291d0b7628f87e31b6630445ea8b91130e11a41288ac715fe1df434442978a3e1c2c9bf82f1052e2d245a38b4d1d1e3eac7048aeb225e1a244b787b91206072c93942978a3e1f8c6d98983130e390c4818251138a2b1c57389e50f661ee414b81fb229d010e0098c7b0362332c1348887191e04ac6748cdd052a33543f18db318222f545c881910c76193444686d90cf2010c1dc8b49168e2bd47d58e0914be09447d98f63181e442c4e389ab1472143c63290a528d60424a948f9b0b3602048498b1f05ba201c1b784b88a1f27e41b0948f26f229dc066817b0c6e023c00782d48773332c4438c8f19ba1f8c6d98c1117aa2e4431d898708d20f6c5e5825115ce2bfc3d982e316762bd405c8b1f0b461c1c4e68fb31f3502e61ba80b884a339347048f6305c5010e31d870b26fe1cec39f88d906b2036c1288b49168e3eac7048f9b29e209747db804284a323644c1898711ea11a48e983db17962c7c40285a321b9004e0d88ccb04d2221c647812b19d2337414a8cd50fc636cc6088bd51722064431d801316922d1c57a8e8f1f5638247d98f630b1e09441dc8cb11c7e44bc7948fb118ca240c318908f0ea2270c4df89a3139608540e38b1f260a43046a043b98322337414a8cd50fc6004c5a48fab15ea3ecc2c7850f214e2c7c39683b88a1f09a414a819119d2004c5a38e0919ba33543f18b491f562bd47d9858f04a2143c485890d29b607c4a15450f852a06440098cdd19aa1f8c5a48fab15ea3ecc2c785ed163e063c70f956a84a31c2c9bf896f11b20d6421a8250802706c40c8863b025609a444382951306261c47a84690772063c1bd8571214e2e5c860937f260a004c0f792e10daa43ea1dcd03d0c762efc58f88d92126168c9bf8d6e836309a44438c8f025633a466e829519aa1f8c6088b910322193436c87ab027e143c658851f036231ec1dc8b49168e2bd45268e8f1f56382452f8fb31ec639ac732826f11ea303c3808f290d123194a78894d022604ec03581a10796297423483c6836309a44438c8f19ba0a540c8850f1962147c399863b2ab604fc095801303622d24747868902260dccab582ae8efb39ac089826f243d0ee64c38469130623d41dc47018e6618ec33690a50212424c040949b06b21f1a287c7330e024214287472d909e24a40c690f08bdb201c1738d6506f2437c45b85a100f622fc9d78d730f2a08f45818d548b1f18ec2d18f9b030e1cfc383450f8e6618eca4941b18e66260c4c388f508d206c487d44c7816202ac5fc851f0aad004e00990851ade424a20ad39129a106c61ae9391095a1f4c107953e83232234095829504d2221c36c8b9117aa304466e8cd5191e33a465087e309da36cc0c88c6504062b1c5a38983130e23d423481b118f611b41dc8ccb2ad21c8455d8fdd119a2cec2f68abd01de197a1dcc3db06ba221c09f84af0952083c1048211010254fc02b83110c2e0ae414191ca836311a46508ce9191e06c46658abb0a1a22fc65890a7177d06c62348ca1191e143465890a70efe06c45df420389da1f8c7268e091aea530c3a88f3d048626fc4e18a97237a163c558836513461464263419199d232844438c8f0772080c5638b470a1a261c6588469032255d41b582af1dfa332c9ec812f04fe011c55d91cb100a22fc7ff420399421f8c63d8887191e36cc2768e4d1b9238246ba94c3102a303c11e88bf082a2d24747850d1962080c665872112de197c21a80e12871080e3bf8b210405) (q (ReplayFast.packedGroup 6 0x47f258fc8f706d652f457f8b471ece3d1c13784690c151cbe35593ab0a261cbc63c8a539c0e001a397c8c111ee3dec7438aff09ba38248f892808b5733646698c75000e381c355945128de3eb482b42b78766430443b8883056e33446638cdb193a322c66f88c109da0b669b68cff21850ade1d98f77218221dc72f888511060b6463e8ced19ca328c64894cd056e51841cfcde319650ade66b8c91194633b48d983df000e3b0c11e8d7515e236fc6bc82b685b3430443b83b31eee22142d582d9170a2f2466c8c0519a631d46238cc5289e4cd400383df06d61cbc965896f086a0e9c07088c72596232488589bf073e2d2455e8fab0cb242548de439f873e415a397cb3b166a3eac6df82b685b3430443b88851eee0ecc4418aef0b560b646468c8718d62304965800716760f7c57a91b31d8608f459642d9a18221dc4428f770766220c57785ab0c82397c27682d90e5e31e45c68bd1181a312c6648007298a55a470383eb0d723b0c11e8d7515e22be469e8dbf15d62cf41cf8a528e5f13b446088f7218e4cb45788af91a7a0104289851d0a3235e46ad8d97167a1a747b38d5f11424b2c35c821d188a2e04639872f18550b6632090c110ee3ddc442888318fe433c8658ccf15f234f43908dd9167a197c4b880e1086a10ec63483eb17b60e9c03d842505b116ae6368c9f1936329498e800707d616aa577c25107fe32346498c8926124cfc1348fc687ff397c1ff8cd919564cd4a288de287ff13b45778b1f195e33241ff8df18ece34da58fc8c111ee512498c8b3b201e25aa577d45d1ba6432a128ce5f193232546368b7517ea2ee46408c9b194a4c743b38f751b662d1c1288b1e94d32cec4b6472fa352303c2d7c5af154e183a290cc752046317a1d9cf772182221443b888319f60ecc0ef8521196a32b46418cb3195e3254655907f118213b4863944915e22c346bc8d5f1ece16041ef826f078e0f044aa93048a43397c2908c7719a2336c64e8c8b19be13b4460862507be2904795835f06c203841e183c118c23c3c09b41df8c761ccc6f886bd28f6077c33845219cbe0f7c2908c7d19da33946518c91299a3eec312851f15fe100c81181131c4e319a290c3df1cbe148461e8c8d192632046358c890c4a1cbc1af836107860f0462a95551e5a4b04505c45914d11cbe46083df14ea2c8c5788aff165a058c7b3823d18aa09bcaaa94e68a430f7c72f851f0a42399457f8b051c9a2a8c397862515624584343472f87be327c64d8b2d047a2b44327d5551d85148628f8e5f263a4cd431284ed0806044c71383c328e20d7c8e144039cd21a1c1378ac707820d7c55843b39eee43044418cfb0f56221443b86d908d23c3457780a30bb20ecc47a8403196a31bc6208cad190632cc6578c951956230427690c728922bc45308b491af2262ca728f67245209bc0ea948f18b255546c493630261100e860888310ee33ec7868aef07be3f8c72f864f2182220c43b8f7719f63c3457783b311ea3f8c30b80a308d21eac36c840319ca2e5460a8ca31922335c7dd862509da2bfc98c8dc91186231432b872f0cb5100e860888310ee397c4428a0b163e30f46468c93190231ac46086250a421c2c8628af11a7a356c53a8b3d1142100c4b850c591822cb40b1823d15b63152577caef08f611f40124cfb8d62190467d869d209b4ae49824aef9cbe11ec23e93f126ba4bdc00d8019003a292c5938aed15a62bbc1b0862509da23045204f0d90ee220c3998df11e1a07a482643b39eee430443b88830c2e2b141d990c5196a320c6598caf192a32ac46084ed28922c346568caf118241fc9968513264e1812862c6b10c8233eca4485f9260941fe65a88f7195d0ece7f190c110ee2b141ef8e5f11060ecc327cc7719a2336c64e8c8b19be230431284ed14823cac1af836101c2431463043b39eee3f8c8608877158a397c44183b318fa33b46728ca31922335ca668fbb0c4a2bfc8118e4d18ce49746ba43b39fc643041ef8ac508d221dc72f888511060ecc5058b1f191a324c4c28b47297a193a58fce5f1cca2bfc6a48e4d16962614a7e84ed2195282e33c83df1cbe33646448c9b19a631d4a37851f0c4a2bfc5828b2320462a8c1af8c5f0d0e2b6c089907f1b1114864608c6b17e22dc43ea87db0d96083c6119565163e160429043b3a1822b1430b80a310ee397c4428883263a189499a933f09da0ecc38587db041e12740408943141622fca388a411e5634f459e9347070e25b29a3d34718d10ece2768f1f15fa49741d9533f991a23dc6495335a8ca336298ecc9f11ee32927f1c0a300fa1cd42c995649eef264c969898f122e24a406d8fe30c763c3439d873f1eed3f8e860898f122e23d496983bb132621dc4418fe309224e54a0992e5004a00645768ad315de2c9c28f84ed26394c46185831109591cbe0d5872ea60b1bfc9b58708a5c3097c18b52ad8e424c428e7d1cf19614a362fe85a6a50f0984a415223836a0202901c12f03fd477e2de94e0a3a7317c3f18c60a39b0f9c12983aca2e30d5c2535163922e12044ca45718c9215c2893c7f91ffd43ee25784ab06b6119a0efc1df297d439e1b593729e1b3c3485281e9297d430600990c12a3940568199014a18311fc009504da09a532285ad0931ffd429e248848f25a6536a7b6c3731ed941c647a8f3e9f6b) (ReplayFast.packedGroup 6 0x3a7e076843b06c2189453a8ab9166a29247148bf710260e620a3cc81192a329428f81469d0f0d7416082c304524df413584b1062641ea455d215115539d611e8e9e96f729247d741e98c821ad45bd81e903da401c3844e738622020270fc3df1c3d22ae31287e314e634f42768fd5287a205447a88aa9c3f2c6c4ae4df1866e249a068c0d1036604326a3c6b917dd344e1af894d1a8e0e9a67dc7e309da2ada37ec6fd18e930262ea85cd128d2e8e0038c769717257c0b086ce964b04b49494b1f98d2324c6288077186d2c2658487430e820f8c6f083571c3e12c423e821296373b7c0214ab7a41e195a529cc69192631443de901c81a70c4c9b880d3074926867338b09145d207e43f83d90cfa3faa069c0d302191cbe59a89708cfb208c40f91668c1718ec39986bd0cd9100e4d0883e87670dbc96c42b7aa822e82134c4ed1925080e0898402834f0064592413f847a3d5a021d0c110ee22140218e99027e31dc15b813f19be43040218e9918ee221444181a7040633ec003420398ee318421d8361218221dc6688883191632742768885189232b400381df14a630ba0efc3cd1a25069e86088771106010c442826919f6080a09fc04321823a644428877027e069c31d81df052e51a20d3d0c110ee010c74c813f19b21f8c63f8883192622146288ca5034e33ec3de82030cfa31a20d3d0c110ee010c74c813f19b2220c6498ca509da1f8c6768c7f110a3144667872104d231a41b0824900ee46ec61b91d9196904fe02190c11d32221443b813f18fa069c15bc63b03be0eca0d3c13f1946430443b8cd70fc6220c6488c7d0086221415b8cfb196618941018c6725660d840d342b7827e430463e80431d3222140038269a18221dc0218885056e182a09fd0c1008604fc0ef863b1d32221443b8269076631d2134d0c11106010c09f826903be18ec74c888510ee1cbc1d98c6a8e5f1f8c8608043027e077c44288770e5e2db45f68c6f18762ec46398e8712062adc629930d1636455c6104b1b8ece147c3f1804d079a44045788b35144a3d8c1e7908f22120a9a55bc63b052d1cbe8608043027e077c31d8e99110a21dc1d9c297000d04fe860888300860ecc67d8877110a04fc6448c9b18ea311c655872f18be0d8421d8ab714a630b255bcb8b1e411cbe43b872e827f010c09f83b2926b1b2c753472f910a080a32acaa314f1080e70383d9052e1b2c32486470e5e3b0a09fc7e32182220c67d813f111a22145eb86d90caa2db45f68c6f187631b4a3f8bb118d6147c748893518a6080c5468ac716e61a1c610811307be08443658168926b0fac9d8899c8cab1f8c860888319f604fc446888510ee24d455b8c3d1902414c62a8af1166a29241b0843b04923f7432a8398956f1f8c3d588850db2294c1118c41192a309c62c8361087626061e68fa084471f8c442851f028e13b43128e91156e088c61c8361241e38a2111c62509da1f8c5b98a8d151639346e490231af23a2c7398f63102a3d4c5d68be91faa5394794872b12d226041114ab7983e307433ec3610492069e53a8af11ae9051e3f18b7517ea2ee461f8c5715a230941b0843b079a40146808e591bfe232c5248a510276440453a89ef01d2069c33e814694a70f7c441888517ae0844365816902d61f6408f8739021d26762768a2b06be29d45788ab91aea267432d4a2b89da0e9c1d280e1047a39d249ac3eb052e2b6caaa86490c8e1cbe55b85ab8452011a1d9c3b32182010c74c8885110616ac37e800721820ecc2d5860b00851bf66378c6d18d631ccaa48df08c170fac4428877110636941b582970d9e254432486471cb6150c30585a112163ffc49a86048c170dac9f895128b57430443b80431d32221444182b7000e2db45f68c3b18da2ec4639954918a64c34635806fa98a1f8cab484ed00de1bf46ba8afd1b662b9c57f8b4715ea25343dc94e5130e406c03b81cd1fd90ece860887700863a644428883170a2f246448c0518ea3314a278007076651448348ac71d1e38245748b49203608821d9d0c1056f190414bc3eb0f460daca79895725262014aa040439eee430443b8e5f110a220c36c83b3056e010c63b8c4919a2331c6708cdb1916337c460829728be001c46083eb052e32b46048bcd1712455c1b58c2f258601345468ac715ce2d1c7b08e570f660184234840d05c60f0c54c8b3d0226162c5878685114a18c4168899e852f1aac4af83cb07d6318421d824917ee2b6459d4043856e0ecc7bb90c110ee397c4428883008631f46768ce5172a2f6460a8c9119ae313c66694cd052e5184659851f1cca455c89084cf1a9230d45248a8b02262d2c026898b0aaa395c234840d09d6389c58d8c66852f1aac5294043856e0ecc7bb90c110ee397c44288830b56010c673826928d20f645d183eb22ae0dac9618aff1ed209bc6c482ad0c1509a631d8d6b209a4eaa021d0c1110621dc4428f7707660adc2d5863b1cbe1b64397804304d231e45c68bd1181a32bc66487671b660a5c00394a3195e1d9c28f8c4b181a2f445c68c31145644042758af1166a0f3c171910b00c226fc5a48e8f1f561a24a728117139509a636c90c111060ecc43b88851eee0adc2d5872f163e010e1348042963f23dc860888310ee22147bb83b3056e16ac72f872f1d0e001c1f58b1e9d0f31bc7328d491696))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e043c2875f028e4b941aa83df22ee11ec72f8a0f095d051e470894b06fa1f8c0a391c906fa043c8bb805706fa335c6558c89185a10ec2868ac71ca63c8475c8c4684070fd4828402580960bb43c08785004a530464e8cad0c4a31dc1b08a75149229e46ec837d0876043c25c8c2f191603b47148f21072a13b462483cb20923342012c04b05da1e043c2875f004a31b49ae947f18de2224635851f278e0d7c1ef847b04060f0a444c37d0971009676f836100960bb43c187810f0a1d7c1be8147004a32cc3128a791546143464884b9821e220c44440258f0a1e043c1875f06fa051c1b0810f004a22ac3128a791546143425c8877235512e644484b8915745dc65544b98c4a29e45588f9315462d1c28f86fb19262fac25c48898d8e187c8a080552535043e7bb821107ee1b2c57b888517ae05ac0b4811f03fe043c1aa847b24a9009621d8361004a22144418889184e31044c08c8291130d843128f931d3e147c6114025901610ec1b0837d1156009461388891906015c7438ea691131b1c37e914123c622fc4448c4091570d8431288ab14ea2ac459a8b471fba3cf45fb87510e161ca445f8a7b19262fc45b88bb52a9929ee363861f24d629ec8f141479afe328c36c8bc706aa47240a3821107ee50ca0a3c80b0f56015c0a38eb9910a3a1e1fa8e87228122261e590048dfb220c30f8eb885db012c37e88e1254632b464e8cc718ee25243af837d05da337c8a58ba3200e2ebc7ee88891676322c55e8e8f0cfe152434052a38fc64a8c8bb8c74a5474a8c1be856aa5bf0fd41ae90ad0f4e07c483c52a38fc64a8a470cedd11c2397a951c7990f2e40cc00c801d003645dc5695117957a3a3c88b86808b9f25142e7893e8dfb012c3af86fd179a331c64e8b89195a31dc3128361229633848118a7714f22b9c5a38b3b1bb24d3c76f82ed0442337a8a5c7970f3240cc97246fd8dfa012a831cb5312d51bf676f875f20c631bca3f8c6d18e655248a58c7f2546308457b91770df94a8e7988ab91b7e3a2c53a83df00c247441af8922a2971e5c3cc903326b9418e1be856b0f2e1e6481983df08fe558a6bfc019003a35fa444c6cd00a6222487687a703de07948314aed8032007400d8aec9aff006c59349e3861a250a2b5cddf000d076631785231f25012e70f8b1b19ba076402587e319aa1fac67187e119420df4469856b14a237644f18cb118664a8c7144a7b894a251a2b5cce319aa234c63d86d9229633a421d836119420df44f18c3301da3c841ca8399189a0f2c11e835d106e0b0c4a3856b00ad012e0ec8e1f0096335477d8e1f19d2387c6508c7b06c232c43128a7514922ae421d804b19aa076458d837d14f6234c6bf90a781da38a496f83989aff30cc4f1d4b513c529ee70f8ca118f60d84658862514ee2d2453a8b3519ba2f546088b9119c629ec675843b12da3cf47a38b631192231c8a74a7b9c3e1da2025c1d91c3e31ec58d9037009528065878a7280970d8466e8ce908763284658862515622b1c5398d4914ea279c5248ab91156323ca5a861f186603b47908e291e660e541cc8c4d09de1c2c39583cb047a35fc1ae87db022a0b0c0fa804b02891da6853899283b3387c6508c7b19ba32c458d93511dbe1f8c66a87eb19c6234c6658bd5172233a4390843b0fde1fb43f183610c4a25bc7ff8b3b167e2af4575867f269e3bb426e899b106e280453d823d0ed216dc0ec84f2a6a3387c9a5cca1269631ea737c61b1cdd4d3e07787230cb14d2e6658cb10c4a449c93dd03719d12c96313927a95bf00b456f49c191fe2702584c7371611208600f8b248cfb208433e533f8f2a53724b9c1f112e50c26184906ca64f21e49ab52b788b64ada989c62727654c261bb9350a3e311448f84ef7a85e3bda8a1ce671f9e28ba77dcdc11df63782110d143044149ee015927a9e97450c7a55273a28649ca88bc041222d207e7cf881ea60b202ca38405992fe0162748c5251d212c961bb8b248cfb1fdc33e4bcf88ea2f3a978c63929ad4b6631c947692e70284a10430992e60c2295bc07b26dd26c603f89b0a53307c4a7c48fb8fd623ea944c3d7276949fe38693129aef0d846bb46f18fde1bc220ec9510839499e47691b0a4bb0d84a984f9190063e42914c639282d48563fb934a9c831e2472052018ffa4d3a8fec63b26c147c61b59298a3cf0a3c8f350df900e437a88ec5b1223947661e994a6a2f30dbc9e55167814a4d4a7a1c5b11e8544b63fb912ca2c31a5c9335159862a49fa893c3610e420a647ee4d7f9afe30445ea8b91047a090c124824b189a347c4df835d13361efc2918c33108a20fc3438117256d1efe1f992f08ed3189479887b50f7e1da40fe51218ece415a865c0bf2aa543163fc88db023220c283fc15325252c7e58f8cd88c43251c8558620a0f70e54834cb21149107a64c7899325a6245c0f4505385a23d127aec6311eb9413612d9288a01f17444175007a72630bc7ffcfdd16a63cca5f5cf770ff2234c4f19127105e1b1c30f8beb27b645041ae8567128d278e7ff89e297df1b2c5f749e38ff2234c417883129de278a7ffc7f911a620bc41894ef04be09549af41d98a3e18945268e8f14ee0e6428686870fda1fbc07381d922b13f8e12d8d66915718943f188aa9eef1b2c8bc4f578a26181c2ba4f0d879a4802753c9811881) (ReplayFast.packedGroup 6 0xcde503843286670cdc199885aa3a70ce419e885aa3570b7c46c88b6a30336d45818d5910b5457e44f94431309452e2768c82a22f454c38050b9808e012442e4e9b8bfa17e47c84b09803a006c5844e87994a324c6348c51186e3c3466c4a538fca294a70fc3e3217136d642e92ed10b12fbe2fe85f910b12b8642d860110b929be9c884aa91bf22145f747f587c63ae2380c013004a15c63588da4804b004c8e48024873f078c3ee410f8fd62282012c013004a004c087836d088e0fac1d38473088e3434255821101a1043e239801308ae1c0405280a1021e0f7c1cf8e390ae204c2380c01322ee0eec1b983df126a38e41e0900125f90eee4428e8717de015a1d5c9871d3625b201bc31304d500ce011919a804b009470f87810f0a00dc0198c52869b0d3433741b9837212c21cfcda508e60f7c3e484af13420cccab141e98ff20b7c46f88ba834f015c161410b90660c4c417406f8142028c085403984c60eaa009c01300721e4c1dd81e912b500e6009901f1dbe45dc00991b31bbe0e7c70f87950f220f7c6d28821082a1a4c8e5945515da006c97b87011afe4fdc6be92e5034e40d41e28db514de2b8401c87f500dd444e3fd8feaa18b03b41cc441586aa11ec20a4c07a63a32725e5cb8d17a230346904bc3970a2f246028d209613012402286a4873f11cc1cf837307be004c8cb89a10c82349c11a829106660ce4219904b095d0c261848c06873f004c1ef8e39025e11cc5e589a106e6465c320839f1d7202e48e58bc30b3a1c2437f818716121d742e685d506ba22144a350b586a60a0c160505199be481466b4d47910a351a824c7fd25a90cee19d8430a06f2534786406f849201ba76ac8c118c5160e1bc8582873f0f8c75c8ed507c63ae41cf50359b122c0c7134b1f98fe32946678c6906c22c7a803c709262a1c0a7efc3e320b13dce2348f46873f1e443ca869323960e7a76ac7910f2a006c99f4eb986e612149804eb7a9ee3dea757c25f106128ae0938eb693ff011402383c4882b12bc25481bb0425004e0098ca91dbe32cc65691771956325420a8caf11822aec4d48c828a1f3b544b743ffa41e3cc21cec7e31455004e009839d22ee3b7c00983fb082a397c1ff8c9d198e33446708cdb19be2304956835f13fe0f7c239915e87ff1054009847307be268413783ff1932327c75c8ca487ff10544d48edf22ee143c66683ff190d143e009837308e60f7c1e18113134209bc20a91771cbe143c1c849ff8c4a09c47578ac71b92444a287c625110639a428f8c8d19261d9c287441580260dcc239841511ae27fc1ef83c31342377c1c88da502320a44441809d023e1b3a75cc76727453abe390876704e22b1c7478dc91c122ba45a4901b1c664b2c4b795470f723dd4030938524820cb4237439da0660e72753d18112b5143e95e9056873b4b4c287839c9d1b18947464beb91ce4102577c07b04c635a253dc83501b620c21ced1cb03fe0dcc1ce4a07972e0baa4d0c373078120ee2919034904f13742aa478390ee09423b4c8771021143e3cc848d132512e60fd87b8873f0dcc7b94297808200f401f8e688217168c085422386e60f0c97f83c8828f261c4c1846911ea40f208cc805255500de1f58da506d64fc41e087c9006e558a019d1771c3e1e0c63487810f0a1d7c8e98c5f18ae316463087ab0db23b7c08784b918ce31546f188f704460e42009c04b028e32846588cdd18ca332c312829719d6004ca5980330fc21f8c3f58cd519c6046467487210aa23dfc563883b130500ce0a3829719d632c463d804b18ca52cc0098ccb0a1e40dc650862519ba33a439083d3209a23845638b4704e214344c391210226323c2348ce3078e1fe4469839f0065143e6508cdd19aa49ec65886251d22332c5ea8c1117221c8428785f11306390c4c3890313962a9c3b48ae713d655a430647699b92382488982e2852f051c14b45518e4237247048eaf0cfd0e7e1308881106641349ba84f929a90a5e80a87688233236c08c90c5104e20d2128c7f9140d051e025825114f6051c3f08e1f22ee0dac6ef83911b4a397c44186cf256e396c85a87a684a3387c1288c6122960dac4d08cdf193a0fac656862522ee377c1c88da519a2220c64586cf133a13b495b8e5b086a15443d3829719b5094653d81471342387c3af825117d61e9c8bb83911b4a377c44186cf256e0a5c5778ced192253341cf4beb97d6387a74fcabd0cb109460a389a11c3e328c5f587a722ee0e446d28ddf11061b3c12892b7052f0a5c4a890b497d707c40f78e26828f387c3cb879907d611fc96281472ac529ee70f8a7b18a52ebe1af931e94f729ec003888525bd29ee3cb87992066292a4c0d1c7052d23866e48e0915623f7c68948ab93ae03c2176c26f2589051e1a089908097012c0128ca119ba31ec0a387850f021e0ca6d801305da1f8c3f58cd519c622261aa88d3121a24fa176c78300260d846588cdd239e2c3459d90370f0633ac3c2878129b61d7c674843b0c4a408c563850d191e2d1c57f8bd518222e441aa861f2086251c47a890d117e262c671897111421ca439582cb2aa2453a0a3c02519ba32c4650804b028e1f8c66a8ccb0c4a31ec5c8875f06fa3b74674872129e22ebc88b8b3a828f4d2c012c04b06fa0bb4012814718ee1f8c3f58c7518f221dc5f541478f06)) (q (ReplayFast.packedGroup 6 0x4b565d080cf25a9505e64c8d070cad50463b38061150e2d3a3dec7bd0f26411682294131929433e8678ceca81732e466088c119794fde8ed865b27b332442768cd6821b04340e0897ca08b504c822433386663ba298ac86b146d4bd68ed9251982605326e3c8851b8d4736a8f80809ad718e43399411019e00846b5954f0d41419e5c38cc2a083049ca464f079d162e1a6f4c263010137761438a20963323947be49af847a0e6a477c5190a3a341225cc71309711efe0d18cc1199a1c3465147a780f21fc446745ab8dc60d8c46787f3156115b60708ba08abb21cc97b413f827e196a284c55d0a1214fc3348ed88acb2fbc2d343bd83de1e821a8c2c1057e0d5c135425d8fee38d467a847d1ab1083629784f90af1057604088ef208101261ae8f06808f2c6402486c327ee011c22e815d0ada159412e820d0101097622e83f304ba3b1c8e6837124a20d442e3931484bb03e422e825c86a3254c4aa84da84bb0ef41558ddc82bb011c22e8b1900921b0c9fb83f300a605741ab83510102097407c940b24a2509c1b589af055211f41e3425d88ba4fdc1f980531d8e419c8e68371040a509c928415d808e476458c87bf04ba02041f980530582011c22e804901f205742d594170f4e509a13ec0f924a1011e1f9827d01c2011c1b893d9074d011e44383f304fa038402992f504a6011c6f4542789ea509c00e4047a7ee0fcc13e80e120ce081458c8a6d00a6011c27a942d1606509e2959426a85b4fdc6fb53d984fa03849fb83f320ce4cfe24b8df6a5eb4fdc1f99067075a128c3df427d80921adc36186c90d9a4fdc13e8513000632c46508ce9199652cc3908e8c9d9711f425547a785521e9a13ececb01f22c641f98053110e0d7416087bf045209f2765d3f707e6419c6fb836b092e0e9a58cd3f707e6040c10590668f4f11f4804427d87e6014c99f808107e6014c1ae861b25de15e427a804680934fdc1f9805302ce50bc85b80f9040a1e9c765827d16320124a1a80491d964fdc85b820500a60fcc0b3810710ea4f64a16801d25e950d6443929b0af6172c99f808080934fdc85b805307e6059c07c8ecb040a09f4a1a804896331a8c2968b189d974fdc02983f302ce03e444383f300a60d7430a82c10f7e15f4114852b008d1e9e02987a7110e43b23d3c05307e64fdc85b820504fa3b2c3d094350f4d09f6129827d00351e9e02983f327ee059c07c804720051e863d087930f4d50d66fe801ca85f0fcc08190a38416428a9fbc88727ed50862958576a837504ca108658a827189c3128ca6a817094c1b7845d28994fde091940b07e6014ca0d941326de07fc295811f27ed506ea0583f300a603e4081814f285e5504a0d857b0a5642d40ff542f80464fdaa0dd54109ea4ec40408357283550b61428351058150ae29994278c2215e2a05c15507e6014c1ae88870f7e506c9d88253023e011427a8053110e186ca058578a843068c3868cc0a8370b041df84a6a82f0294050835105822c0c253541387e6014c851857d0af6082c2e58a6da76229b4040540b87e6014c1ae82c106d6396c08f828303fe14ac9fbc04504a609fc15f4ec59c9a2cb41218ec51c121f946d68f5f23be0e142218ab11386469c09d53f38bee180c3ee53e587d643aa9edc62719852c2634f8125161135de63d8d7718c94f663fb88691b6909a6652826919b1405680a8ca0a7a70c3c18a84ac962321a458853cb918e23244e14f9b840a3e6a9ddc8731f114ed6268853ea00f063480353b391d225029d6c7f710c621626c7cd8f1d0220ba584c01916111e4e3c98ecca757266c4d189bf13ee0b2c21b817b082d4e9e48793c896ef2ddc42453a590062e826bfc9931a9612446bf5397860a0baa1f6c26107da0e923b2c5250ec94e4e1439422a48f010401e924717791d963b28b4ea02b323c2768cd49a0f32646838cc495bb1fdc56e47999ad2097c04047978fca3e4a3c9c7930f2e1e64819901524ea1c027c6c03d1f194e2625484af27224ec418a81bb08cd4e1e3f28b20a60321d49805377a9a6466a9b9ccc71932321c2868ca882b712b40ad84a8a6e3494c25647939d9a1e4c80a4289891e0a241ba83c8a6df0f8402990b4a6db335c0318cdea6d722049d2410b90ce1fdc08550b787e642da941c25b25054d9e2de85b70f694d8667287e519ad4d5e02a8578a6a721d415d53519026153a8e0c263238107663f681d8a69722fc45c4331a10a142c45c85cb06622502906c6bf241942861ab90a0a67f0d6412e82c29dc7181c77142598ffa0964418531f86b20b0c1898940a62b17244bd5009840a4022985cce319aa23046745301850a217a969c37528ad0c1e31d830699e74b0c57f43f18d8a0fc467980db12c1498684288b9210a498445e4df9a4c2036a3c9d2d30f264c044a98df9003212044c892ed263d1e4e6fc863b0f261e5c5ae898f0bfa4c2a980d3010c7651e2980c9df1bf218ec3c98797013e16745ae930a8f27455c6fc8ecd08fe0f7c3c989911c3a5562955c47f07be34b293ac86b255537e63cc8df8923b247493a52ff8a7e36d297ecd672336099403f8508a5ef0a1c1f193fca5bf2fbc2688db4a5ab4f4c5d052ab921e4e02951d443114d49ee050809b06f60cda77fceff00353f367e689828a231744288525586060baa907c7bd1d0d281e2ff860310b1) (ReplayFast.packedGroup 6 0x112529ccd9194a294c6735235a7b63292710d235197135c624f8c08953f21dc4728a9f12ba127c4bb4beba5ca25d254fc8e510ee251c4ad897512ee1f3460481c30c4202042b383111c4117962f282d314722a7c04987772239105605084148f1321e45f541bb86d611fc1e081bb1dba26549f3891525da0a441048229095e2b6c76189330e8a1f6a0ddc47f00060dac1aa916326a6077425487890f961f240dd87c52a1a35c473d949f1e5947a681991e889030d5424084aea7f7312c4608c46a7f313fc41a53ed9c5a264299ecfcf08be4cf29a9c35528654a1653a8af1157235d41c7865aa3d33b74766518584221b243ef51318fde2ac410f88449fc744c46124f898e8e25f27a0c45d12f92f6e94286e685df008c3fe8fe2821b0e8c086411f823e0bbc7a0809a90ff21fc7c441b988ba0014476893703722f6a869c975230a25da067d1e90042033caae90d29feb1fdc7fa437186de0dc404d531f82060f5c1d340fd81fa026a2adc55b288d3b763c68edca30703441d3517b879a052c0a481f927f538b630187a09aff38b48198a4b0f1e35fa8b6cde9074940ee3fc88d322f527ee6a985d113f53b763c78a4a86f70dec04d4da38a7e4f346d14563850e21bc81d93b703da4bcc9f693d51006217c096811f0ac64f3402b931f04d60afa2b1c28710de217c9c18a4b06a642d49a98563006e2502570c3e127f12176011880322d900ce570885d22da534c0194dc192162434525487d90fa3bec667487d90fa324c6e0844d18fe117463483611dba330c3b0870d0f5619e4313864d1c2e366c6708b87158e37245578b230cae1b9467384dd0b0227ea6cdc8652306366a43ec87d072153dea6b8f9ca9d3078c0f083c8a9cf48944b554e3933e139468f54e188fa292aa6fc36d086153764a894db916e17f445d54d78c8a190c04d54d587b638e28e2c485238953463868cc29a17342c9db52db95d22b9c55e8e0927ee4b6c8f251ada35a10b2a67c64b28ad53263ce8a4aa8370ed47774fc98ec63f227a6c73f0e0103fe07f809a9a833d346a0809a959f2b3c8e853739d1e2af482293732836552a7b7c68f1fd535767b7811092b30dac1ec9293014207b414892c4903f1ae44ac86ab076621941b58ec3252620ac347881e842735741094bfb85ce2feaa60c711244a41828d0c7ed234152f6241848114954dae31f863d01362544282936aa96f13dc2ba54ab900214eca53c69d0f0e1a8434d869ca7af4d949eb54a5906220bc13185070101042608487490ce1527e18982669ee3281c6da40d592aa0352763c7631931192666c8cc50ec632e215ad1db0e2e3dc2156c477085509f66758cb10cc232fa04fc3e7013e09f422e836b050e2edc9f191d917e6053c97982b5096109f64a98801100609f4763409f855a11741b58bb717e602740968253013e4f543218956855b2edc9f191d9019e0ab2323c6490c8e026aa4dc6a50d3e14d436b53a986d647342e985d5293e0f9ca4d802304a6200c60189570c724ea2a51c86f06ba0aeaa4fc1010c7e19d2a4dc36b239a174c2e4809b100218f426d8539013b4fc49f1409b813602728e6c3e721d64ec48e6409d813e0274525545d84d25172a4ac9070ffe235c4a085c3116952460c08706a91b235c30e893ca9134e4423b84aca8ff0a1c437889ca8f721ac408547999421c5c65f54779226244452554718fb61f6430f86d2a8df1dc466044d7881a135c681546d8d4e1a72a35c53321ad22763ff889ca8cb309c6208c83192a3c34655546199d23f34675415782ae015aa2dc3d7232d5156188918ea8a3189c987541f814e2a1c0184d59a7262c4c1438cf51ab207b41e2853b283d513638889491c122abc4b588950dc9427e3b8909e9e174dfc785544b93060cb44c34e0f87e6383a0bbca33133e05dcaa95443910239c29c6c627271927463b889d091b71fe446d92fb92ea20bc972c5d11b39472e2e9866ca26313b46114f419e8220ba269d16d09a621727e5d2f925f637ae7e580189afb231c4b54d61a6ce195a593c04d17652bb62398d6095a737dc00349fb91b61fe44fd4a4b8032536a4ffc35d110e410a024c86f0091198601887710cc107fe55e8d82803b22146f5401b90d620a200cc1ff003a006c8e580191b12292c1ef917713fe2b4c1af83911bbe220c4358d7d15da4b9412487e328862c9c6ba870115e244c43138a74a88707fc8e583df078e11fc71c8d89158a541a9c5c761271535b630c8d6ca87b18bc3f88ab09ae307bc09891611ae11a8e35785350d4550e62e585d10fb53c5635f8f14a7ff32943908ceca6eb0dac9ba53f5824a048477f80448d371a6c0f78db4a5ef03ac32c4b25964a260a176c46905d94806439836b176e4ffc97b50b980aa15fa5adcd4927e92c4e67a853b050e21a43fb8ae127264c2485c83752072480490148cf8c0215f23d3c58711f2227a101c6c7040516ae31e84ff0cea456441a40f18f26521c65e400d9c12372431391e512d6195c17f81a90b7e26fc4d5806d13ba2a0458988cf001a03c41c385ab0f4e2ac2006c00d01822d6a467cdc90c4e195c2df8aaf09da137c46785ab01e2030405f8ab1112a4c4a2d5cdc90cae16fc77685ab133501c60388e6494d32b64534543599da1d8c66052cfa59e2b1aa17d38303fd50b611492d4a84f32a46598711194d))) (q (q (ReplayFast.packedGroup 6 0x49463f18694a2ff494432c4d1580563452032c06518c1033ea6b80ce921b064c8bf4331921a0cc215bc371056d1e9e3f587a694570dd4515527b831249ea972c64729e94b4e1b5931e8c87190ca554197832e535a7f3cfe706f547161b991c48c7f0daca2d4377a81a04020c9c63d06ed04061ba81928137040404d41838306026a0bec17d013506260c4809a825b04b404d40f781ee026a07dc0fb013503e607c809a831f063c04d40dd81ba026a1bbc63f0135064e1bb809a81b3036404d40bb8176026a010c0210325007e00f81928263007c09852bd98861c5c61f525384aa0ae415d888100ad3ab608287491d5946066608ccd0ec232ca8bfd2fd099a466a8b0c0e10226059a8a5c12f1a5924864c9899112423b7287fd43f1939434e9ff8cce9e173c2c4efc9df0bc2026a820c7211e6106160c2809a9fc7413407e83a69e1718ec2d184ff1e153f2672a837b86f20dea74aca4b12363a52759c6af1d653e662ea84ab095206f418780809e73254c1e2823525253cd65eb8fa69dcb147c31689d18fd62742566c10715993a7e3888fc89a4305d4690478da56212244c989910f1e1e349764d158dce1b940ce84b71a2939de0478091120938763b387210cfe2ae46e48abd1b7e2b9c59d898728961ecc4b78a0908dd370e23c84aa824304849ea43939cee0e4a6bfc1f12301347636091e295bf230472f8f7500e22d245a38bf118aa2bd4a248e090ea22b7c5964351850e21741a8426ba8ee217a01bc03704d601fc310451790e60f8c28b43f987f21b2c8bf4bafa2820eec3674b8b90e60f8c82c92d300ae145e28b8f05061609aa58fc4b10952078c9294a9f87c645fa529c28710bd288629d8bde8e7b1fec69346458e7a535c4aa83e50c8a28ac5eb46458d7218e432283e520811cf68bb8da50d1e377c2b8873d0c72188c1ef8e39266e001c49b49ad988a3c34662493798da30846358c3b1e1a31d2494cf310cae3f8c6164821986a328c4108c908abb25544a8855c9043319c6278f0d19ad1cf6a6b873d205a4e5239ec6450c86264c3ce879b22c25062184d4d119490b76984809a83731d8c82b410d85022882033c587271d00a6708802880cb31649a38ff2805306e4086806500521cf41c8888310d62a7c64d8c81192e327462b87e318da0d840338935236632649c58c9480cf01940dc8c6d021a2a7c64d8391110a2b4462b886b193a30fc4418c8117ea2dd46d28029184a019c6528b1f1afe1b3a033c3cd009a0d843f1902314ea289c57f8af114920a9ca7288191b86019c1a584eb1a3906e62398308821b0f7c6d2873d0722221454f91d9273a11740dc897d1eaa0b7477292c11b124d8c0a9810c8f3f0d8453c46958a3e38ac7944649935a30722a1d0ff0dc914861e183c11c3a007c14842dd8f9e4cf2032c3df0722150c4bb897500ca0a563a58de080cb0e441ef854312ea3694326873d10d6221416e91b3082a434c6a985cd00ca34b4349812f0d2a292c9298605126212ba032ca9f0722220c01482dd23660194442864d07be21ac410810d1d0e1cf42a1906d12ea1c2c234847d125223d46e08e5f0a42192414a8a79156e37643cf8d06852b4f6c14a8763190a4b9462d4521a652262c14a8b49168e2af432b85210f3f19342768fe3190a360c62a454391d624dc6f08e4b09610b7639e864d1dca0f7c6d280650722220c87a879f0d9e0b74529815502464d4c5258543125223ac49b8de10961150e1ef9353072221ac32680291106221454f8309095612bc6f0893b126e354c4ba93c50c0a1c2c72f85130a86008c1488baf25d22adc9e3914a94a70b741ef864d0e7a0e44435888514a625d486989290b9a54646964a539b4a0e44441864d0d9e00141058391126e0f7c3268883110a2f5c5c58f99096124a6326873d12ee25d486984951e690b766d2839111061934367873d00ca43d443583df005222145eb8a9f11ea24a44988d8520da25dc4ba870b263a3ce44858e5f14a60b746968469092e262c5c58b4901c23a7a16ec11302aa12bc234932913164af416e531d86860d049a98155078d3ce6525812308fa34b2032c39110d6221403290331d9a3cfc8f492ab122a0ef2769c68f12ad00a639e8e11208a46cca838391110a54444419517009a21aca8d8a9f2a26019491a894d1b4a0f7c3588821082a0434a328ee5079a00a4124951d17ea325c64c8ec70c6a18cc7698a27151a2d1ca3e82a326d2254c1b9837522ca31b4174846d131623d498e88d5116d3b4e39e8e11192e2ee45fa8391110a544454f951304920f34435951b1106545c4a6894912ce3934729816310320e4c1cb84eb1e720bfc074906d18da25344a488d11386469c1398ed2a8fb0f3402689e9144e2a34151936904de51f48bd551d929a189c03b8cb69d8f3b1c64b551b9976189c64e5517990a189c64055139972189c64d55119886189c61f5507984a189c6144ee580fe01ec3aa872c821b47641b581b9021a3b92a81c11722c9540665a862d198553fe251820529fb37044a154f99cbe2ac239ec39110d61cf4380546598b6189c62b5447a8ca3162a19c0a30142249a58fca9f0d62019458f53db98760d8461c52df90024b7a06fc0df0135498e76e8992a2c7292c3d09162846f06dc931842d046e0baa972c36118da3c34610412998fe0d8463440458252) (ReplayFast.packedGroup 6 0x3cb40dd861d05520aac4a34e21809a45fa5c7d315026f0f944af8cd11cbe334c46388c9180a2f244b386cb0d721b143668d19289e004ca3e87011e6e2e3c312851f281651d409b8e8d158e2b2c0608dc9155e352433f86e51a2a224410f884899f322443724c219bbe001c07a4b8f8ece44cc3c990ce96c30d6c9b24acfa8ee2e3c67c468d8d1a3ddc6379465159e451479b4acfa8fa4c5450580ed0026259c2a383bb00124fec026885501ea4dd488b90cf1c422b3c510c11307be38e242ad3fb12ce0024009862519a6231c4648c05170a2f24533843b06c2502c7908b430f262924526872b219e347c71e840d16c11a3645f8a210a7a33e47b8868d184214ec9f7810110aa0f2234cc48327cd1a3610489670c721a3432086990fba1f6430e875b036e11f40f94a2194423e3ca6b4a21917e3dc4352812f1f1e51dc510812c9ee31e1c3c58cf9a8ee292c1aa893e984314ec29e8c20824333e4350869d024a04847b84cf992a233e4a6b507f8a7614f49fa4f05859a3d126d4c0571e09346668c8cc4979736a466988cd179536a646488c117850026004930a9b274ec424a92ae9a33230466441538d9249aa012c77b1a31004e65788c11955002601280090796004a09bd045156e29e42768aa328e9004e8d993151b4a24d48ab8013026e192c6c9815329e5364e1b58f3912ad04de1b5907f026d00961e5930b1e9e009400493fb14164c2c1e58da928fa2bdc79b91b30e02502c8228717126a364aa3ecc9f1182326a79bcc8d118232226c9ce5f1b262ae455f8e8b1a7a3cdca3ad1330df5364e8ed86571dda364c27480ef09da137c6698bc9180a32ac89988c91386268c3f98cd104e61a52012c00907964d8466b802518ce4acc9858af7192236a465193d91aea2be469e8dd92366328ca82865b070629ca012ccd700120094985545b88f65382a24c36b28e94fc69f8863e804b2bdc98a8c911d4a455c66f80251dab328c7529555196646043df8d369da701c465546139d4a5554657945b19910026309946527f60f34505836b26160f2c45f83911b4a3d3c4418e5f09264b14713826f02260024a3e944925823b4c20a84471d8623043558cdb195e5344646400980fe116400494e29da7184c9fd946526160f341c8888319120f2c7a78cd1141622fc2498e2702264b141378e5f1b4a0daca3e9449258210542238ec30d561484a558caa94173b5462f449388f611f45258f4f1b4a0dac2494613879622fc6278c35079a319c985836b262a381c50593f108fa124ea71822f1eaa124c56d8ec3092a184c33386692932175a117c36b04ce4b041178d891da604c2a71d31506d601fc22c835b15b63d9412b821325262b1496a4a0b986a313c1e68c670796282c6278c3526160f346338e2702264b141378a371106324470383cb262a337c1b5936128fa51249608415088e3cb43558cb329a31484a55c51f008639a4316940aa8fb2b1496292c11d85519661888c11859512698592c525823d52a1fd3b1095612a410793d386b602024cacedd13294e76436861512794dd64878fdaa61b4c340f3801ea61b035c0f38020a0531a9c29e869c9c3339fc4808e189fcb03d463d4e0fa5e60f026acc243103131fe4808dba98f321bc94a4c778422383a63ac35b27a6251a5c5d201171531ce1f18d5898e311a458949df8ffe277a637c6bd12b531b61ec836b078236240f6934c98d707b40984c538d7a361a07ad15301e930ee1148264984304b40978efe9767083c983414591f6051207ad17701e92db69ba9287209a24de3fd809a8f3b1c4449b40f581ea1e7463990331dba264c9ce898e926f1d847f28b868f3b31dc07a879d18ea392463589371f8631ba49bc79318e21f8c316876120e23fca0a2c51f0c5a2a3456386870ede045c5d940f5926e31bc63a802918fa31dc63f879d0c9a1f8c5b68bed17622b146ef91571c920f7c6398c3b184210546358767009a147c0388db32202240c57889e715163d8c1e78f6101922d2480d910500c2270c4e58469039a276c0e381171c6234b40a283cd269a04c405d80f481933a3c7d586810d1239ac0649502926f3f0c3cec70118e21e746398c6d0e1a40a463b862718ea1f8c1ef8c7918d613b457e823d1bbe3b0c986479da0521e743808c7118ee472463f8c6d0c4e31d4635943f18de285462983bb126d43ce55c8658a0531e7463b8701289231b23cec9a90f3931e6441895c8f3b31d43808c7118da00a463e871718d613b43138c77076a195c45f88c1157231e47458a711d3224243af89910dca40a42c090f30f39516e3b08d36a89331c463a83f718fe2bdc635943f18de1ae44af543f8ee234dc38b802918f94d1e12193470dc5506610883dd095d4f7657c8dd91ea541be279906f0c194d761ae847f000650646e881e127b91e763cd879d26b9506623f940d87b612a29ffc35d0c3e221c4ff894711aa239447680051dea4f6e7d1820f27ab180c5c184ad0686292a9e3ce6d11ca37848c7897d04be3f3a351c78b024a1a8a9cec491122a4d729cad24103f94e3e92087b89e4f1db4793510390d20974881400d9b9200348ed538b822601d29b1c36501ce0e5a9a3c949129a0d22260c4c1102e205412194e2a66f20044019540a63f07540ed94eaa63b01140be80dea6131d7c6e552fd8d6644f2974c5490cad)) (q (ReplayFast.packedGroup 6 0x397c6d286ab07be455c56284151bbe39244088ce1186e32d4649851f045e31a4a4b83cd15e22bec6bc8ded108a2eac13780f511c711cc4d0422f872221ac8ab8ac51c92377c1ef84151b4a1aac4088ce1192632d428f8e5f06d6233c23e94e3045e3ad4471826f1b1231b4098809a91c7147c6798e6a919f0dac65a8ce107be4b14713852104de0a441148113217639a458d950090230f7c4088c2f198e322c656945f009a233c1b592c3158e2d1c4c38469258a389c29082910452044c85d8075163632ea467c3df18c22e8c1249497079a11cc57d89a1136e3b02408ce5f07be004c40888cf05da3164003949701ea2bc42398d7923da2682176c36b25862bfc5a38f6705da3d1a467c8f70a3e4c640388fbb09d613846158aff160a01345858aa30806227c95a85db0b16238c307481191ee321c6418f7515be2d1c1b592c2828b013457f81448ee72d1c89046fd91ee01c2304c8cf124d124e3168773022e1a12006c71700190fc6a578e46853314b4a5b422d8f0e48a2111c78b25d506ee3008926826f2114195883e802721547778e5f12ce4c2c40881370376282c1118f3705321aac35e86c50026346428f822d01ea0f7c6ef8473082a34b44d0811304de38ac344429992ce3694985422392ce26a498541bb826e259c98583eb0376347479b41bb92ce4c2c0dd8acb1a9228dc4b3930b026e455c42a94990026147c1f58eef1cbe22fc442884504de124c96241bb92ce4c2c09b94990026204442a88bf1e5206ec316946507e2502a0ddc13312ce4c2c1f581371022215445f8ddf1c0e124c1b583c30d56044c7f78012826f20444b3930b10aa3bbc899947d0e02502c38b813707d606ec68c82991e6e088c5c794650d224fec004804d0c1227a45138a8d15ce50dc9b484b9179609d4151823d1d8518264b3930b026e51f41f58eef0e02502c31387171cbe238214cc967261604dc4418a368447230460688cd037634644b3930b026e51f477787012816189c38b881110aa3aac8998d3709da408488a8ab9157e372455e8a7115222b9c88286910dca1ed454b93fb0c12005c2c641bb92ce4c2c09b83eb28fa3bbc380940b0e2e204442a81bb142a47740098d371e6d04dea3e896726163bbc380940b0c4e1c5c72f8a0b026e433c1118d19055603d47ee836105310aae2458edd16b9088e4b3930b026e433c5058eef0f560aac07a8fdb091611e45ae89151bd6458c1de820383d6088a09bca0b28fa259c9858eef0e02502c31387171022215472f88bf12fe080c68c86fd27f635ac4418f37203a334c09b90571a5624a26b5c85512ce4c2c7778701281651f44088e5f1d5622fc6b588f511ee24f45e88c0d0c0e1c5c9688ae915ce2af46c1800c9ad7189c38b89831f9a2d2455e8a77070e476a37ec97f110a0fd41ae9475252a251c0fa88f50c0e3972101ca0b12ce4c2c6b586fd04060eea6b5c967261606eca3e8eef0e02502c38b8af7205a3cda37ed3fb12ce4c2c0dd947d1dde1c04a058627117e519402a8f0d1e6e220c30f86fd0d8e373c49e90ed124d20464b3930b1dde1d7c40890cf1ad651f4380940b0ec61dc438b86271a32004c0dd8dcf142a3cdc50583bb205a4fec78694649ad7259c9858d6b158a34626b5c967261620448678eef117e1d8c3b3940b002646cc80f91290d56036c699ce071ad520463af896726161e4ca058b5d01ea20446998d190ec208b40098a0b29331aac7034d3392ce2b14985481192ce4c2c3af8b5d0f26502c7778e5f28fa1c5c31388111a3206ec6e788c11e6e13b432b8abd1676479421a8d3307d62672408c9670f26502c98587611bd6004a309c9670f26502c98588551dde455c57b813728fa3cdc46087170c2640b44088a0a82cf03ec0b34f2387b61adc0298a2b26de3c8ca6b8205227a43b4525547586ba4a541548343095d1e6e3cd94c8a6830d7430f9340a11b1c7484648559dde2152a27d1b126c94c169b2920ca05b13b457b83f70c4e1b2c46f8bd71f4e038432e8abf1a7a381c9824deba06640b46f553f5831e037a957c48b1dba263a93ac20912661874a4446998f1e1a62938c61514952e6e4378b9b06ba294c400902aa267232c4638cd29ee31c5c74648619f2204b41df880110c13c1e3c3878b1495294e4378a529ddf454c4b3930a902308b468c478da8ee2c0c42f468d88fa2b8204cc05701310aae4b3822d26150aa649f90ab124d08b64b3822d10d60aa4a3e87010556502a154cddf06fa1eac4b382a91dde502a154c9671bbe002411688831e6e4fec43582a91f86004a155c22d10d6397c4418f3712ce377c00493fb08760d847d08a67026e5192116c9671bbe00249fd837d0f562044a32878d0f2608b4a0582ab002644a43464eef8f26001a42accd11182336a3c6cddf06fa1eac003468d94ce51f2155cd190e22282c21d836105523cdc57b8e4928ca2d0ca3e42a986c20aa44608bab19b63c1c52442a98c5a334c6688b8716462b1a116c8bf000e21ac938890f1bce385449e84910bea49d20ddc1bb10d61a320ddcac528fa259c380940b0e2e544c09b946519a2397c3d583df23ba3cdc0dd90cf266a4e346558eef142a4504505800927f603b4533804d0cb203d45618e3913e208b20ddc3df28fa519445f81bb0f1a377c7018a0b10aa03d20ddc47f06d6000c1e9943f0782) (q (ReplayFast.packedGroup 6 0x4a455c91171d16330c1ef938b1c710ade98a8269203e09a457b83eb04d20dac15b92c51c4e3924183c0b525a90ade1f5847d060e4d3415b430786d60fac1e29293016a1b047034269924234641838c6907d645dc66c931519c21f8c1348a8b1af23da41378d89258a31b423e82b782620ada134c30718d231446498453124234648bb8c37262a33841b58ccf07d609a49f28cd90fc632d428f804d0aae155430384dd005236941c88ced082a233c117945b08fa424c4858d9329c61b1c04086670b2a175a134ccd919c21f8c6498cb5194a1ef41348b8f027e2b1a183cd19186e114c490837d060e483c3de8ca5196a324c667887d19da410455c8e8b1b362e3a183c307005233b48bb822e860f15cc1838c511926346461b804d124232d43d68d971a56209c3c147ad94a20c1c3fc8c511a3230dc1e6837d11a640ec3c1823d167213fc2838d7b01ea542466d430798a2346461b83cd1926013460c8b9919b209240148ced060e2be45168a51054e0a8c5b3826f063a058c670868190d6227218ec31d1196233488443079926248465a8c5108a6346461b8cd9049200a46958ced1b4a0f341be804d199e27bc6cb8aa30aae155426e8681117e34cc3af8ea121ea1eb43d88e59029a052c18380f501c2044c16f8fe71a3617849fa4d339926248465a8d2b22a6114c6678c93124232d46708b871e5251a43448cc30c46160c69383731166044c402866727e91a065518c93124232d42298d2b1a6643d4a8086809a67324c6288d19186e01344908cb508a6333c66c8d971ec2395c57589ef1a560f341be8c19173218ec6998ce102c651a457888b30bc2349c6bc870b100a39aca1b80bb22c934ce1be84530ffe255c1b994689a57144c28f801b19c13466490845322ae32d46498ccf005245dc676945d15723a2ca3d8b8f99c21c048334921a36600a47e1892122ee09a203bd03700ed24867e1845321a633b46528c51192630dc0268b8f13d234644908c689a330f7c1e680ed0292197c0898abd1c722cec7ee80f492430f7c7e1845321a6329468c92350cae45dc7a78abf19b233847618d3d1241346698a8700971f3724704865f01c203b45c78c68921b1aac6c38d3288a72b142298d87121a1c0491a845323923b9c49a8e86921b381c229cca5005233b48e48c9318a21ac43658cb50f7a30dc4868ce10e02330c38b845318d228dc1ec88771d863364134823d0fc62bf2229c02919da147c229490da3921b2c358886b262a483c3fb8b9f00660a341d8890d12ad33ce45f8970971f2e3c4b744538e2e0f7c1e68a671e6603d455c8e391d16114a673c209291115ce0148cec861b3ddc1fb8211095e12aca1d830d0102070c0df87df1f4e15cc5eb4cdb916e22ec2fe85a499a710ac668c487090a292a08ac117022a3412657d2cf169d3236753895c9897254c401880101364e92624c0ed1e5d0a2e4a894d710b2216c29e828a9863144c8414c27a46200c260ec12d0d4104fe7268dc9027e2062606caf115f234f46df8aeb167a01843d982e297971af470342ed87b20bb2459c373023218ec69385e11a82063c8e287071ef2292c94c88b2975f03845c74ba3a8b654545254b8d8d621aac5c64b8f886a1b1a5c6d11703452e2e48388b695bf31cc5c54a5d94ba0cec38187070bf6292a52ec18d1a8516ae4aa866c8753049c11191a51bfa1e1c525429d8752098c14e8673074e13fc1b843a9875216ac1d64a0b81e6002c86549379cc6445a490c23d1b7121561bd8f9c8d8f0dac96b45ab92a616ac1b845cb8ffa24da247c833106e1ff43fd8e7b11d2112c0c191ac873f02049b287d50b9619b214bc48f052e256c363899306862454497839f14951b1e24789171db9124606e8f82891f263c8188edc86df0dbca67448b8fc613b46ed879e852f0a5c247849114963b746a54297891603d450589210d8e1b2c35e87930052249414b8ce519b632f46468c9f18621c5c42a887712ba0f2c5338a3718c521566698013262d0a5e49280f50d8e1b2c35e86b10f260a5c65d8a5d18c21a4442a835f146e0f649628e2715be3b0a42ac9250d621af436586c701ea1e4c65d8a5d18c2248435e8c9d0f2632ec3638c8b0052337c7fd8e5f19a221548064a5d985e32740148cdf06fa299c1e68c491c2e2eba14bc3df1072282c3f587ab0d621af436586c712422974149802901ea25fc3de879312ba21dc14b8b8d258a0dac713942d1d852e364108c5b18ae315462f80130e2e4c5a14bc7eb052e0a4c41c837d06c22c844108ab115e22a2ca4b8fb5197230b40a28c8894bb03d450586cb12fe1ac435e87bd0f260f7c6ef8029189e30fc60e92bd171a2c8452e4b8d9872257476192c506d6389c56fc8772859282e490897f0d621af43de86c70d961e4c3d58c83194e32546138925195a2b7c38b8a0b10ee25741e5848b01ea299c51b8c588917122c9314adf8d6200a46594925924a498a505c01328351bf6400812c845f455c56283911b4a39246ef886b0d56397c4088929045e31146248c4b187a310437e8c509253397c6689335191233647698cc4845f455c56283911bbe3694355881110d6397c7248013045e2f446068b8d19b632346738cc9186232bc3b3851f22022bc459a881702c625b411e8f6b18c5204643583df082a4aac7668f3f0c060ef2117c39110d6) (ReplayFast.packedGroup 6 0x38468083cb10e204cc1e68057189a269443d947f034e095441790b519ba13fc55887ef0fda040466780df0bb2011452540c380f2394c1b0843b073238244b78bf71a02247c06d887114be0fec311865101860bc446482f7082e1b7c6718ca1197e1fe478540c381861944311880b03561c2c2e088bf01c200ac1e589ab24d2277444680f302660f346508c4d06ba21ec33a84ff0a0a040402b9103027342d415440799ca60d8421d83991c1225bc0d5870b17ee170445f80e10056340448f80db10e2297c009888d00f21944061822501e604e41e68bd519d633546508c4d0ea251fc4e38cdd14721b8c209925d2aa6453c007821d1202275c36c90ef1db209f2505cdc1116d275e48089bf129204ec51e8c0b0a4a2d247d588488dc726ac4fc8ca10c461c2c0b686df027605ec65f87ab038e05443818f7921e21e84525812d1bf90896704843b12de2fdc2e0891f10e2297c1b089d713ba27cc4d5875105ee100466c841708da1b7c0bd40799ca60d8421d83991c1225bc0d58bf70b8200ac06d8871156208940718bd519aa01e48fb422586c238245fb8013111a394c21d839901b63354704843b12de06ac5fb85c1005621c452f83610ea21b8c4d589c713f2277451c8a0b2aa61c5c11241a792a225540c98255034e514a53dc7ab02751f9e3fc8a7a844b382479e843b12de2fdc52f83610ca2039c558817b03a64de4a4787e70449203e704843b12de1c745fb85c110e2297c1b0880f1a09344617993789a0b086c55847bd90e2382421d8bf712de1c749e585c110e2297c21d83610f7a203c55847bd8fe623243de4cf3895250ec9c44ce18fc632aa66dccdd061a338c55888d30fc6335248fd1e9123d0c361868cbe999f2f545c88d048d331a645674cc390f64a525e3c0db17222f544388a5f26f2523c16781731a410c36658830d19b92e2e5918cdc934b21ec1ae83db0585247e3c980db1c1210ec877896e8f7b297c8d188970f79203e36f91a7043249723ded137082d0c363168b2281b7036c8bb8e0917ee004c52f830d117e10ec4b7870b0f79086e17e93eb04351ef614b8e491d3224244c8846903e24de416288b924c217ec940916281b7036c0944331940e35fa16ac9912556247c1de41a7858a08c47ca841081b7036c562830c81b70c34729843b01b645dc66281a71a020b546ef8c4485ab0f344d241a7847a09240d38c4481b745dc704843b12de1c2c5fb85c1117e423c6de830d10e2394c1b08013111a0b5465c8b8524d20bf41cc80e1214a036c1c842d59c122fdc009888d087625bc2e0908f1b7a0c34438875105aa2df44e389ab14722774198823d0492069c62143318c9a297c729843b06c234041cc8a0b079a377c62142d59c122fdc009843b12de1c2c45f830d1ca60d841fd863b02a20b541cc80e10cea404433880db0d82142c84283312a4201f403f87bd23fa0a6c301815905d2498216ace0917ee22fc21d896f0e160544186863b0ea222342e0908f1b7a21c452f8361005a090c4e389ab147227e4aa985e1017605ec047846d05aa4de23f3c08f02f50cbe612832f079a30fa186d11707be0c32197c43b06c20e546bd837d175646d4568430d9e9e394c704843b06c20c341978c9719721f9c4078c291e42385c621480f90ee3dda3f3c9670f7e3f72197c30d178e382421d91e4861b382421d8967061a2e2464e8bcd197643fca8d89711182232c466887114be394c21d836120461b8c3f3880f226e554c8aa9342861b382421d83610fc62ac4822830d192e0cbca889141171a3f72197ce531c9a09241978398861b38247ee8627208a297c729843b12ce0d841be83fb0f7e1b7c5c68413228211a456892bd061a34041e68c2492b71ffc5c5487190e22fd46088e53198635ec11e81a717ca09244ad41a7a28222141fa835d0d8a1b040d34cc3a2ae377c5f083cd17c9329651a95528807147c47b8402980b22fc5fb48719c1221c47ee495ba2ee3012438c64d1ca61c8438b8c0117fa30443808ca501c203b45f086cb10e23b9c60248718d96394c1fc8be517560f2c7d3887112b532963268701010e0214041805f00b6017421d8361072a0e641e58cc317c21b2c5b28bc304923292661c3cd194b377c5f2421b901e086a541c5050d7619cc33b89510e1633cc41a45298b7e16f44b844f3809a46a42ac85bb0b7225c2262c3550422343c2579159294112ee25d86e5169e16c426285e309e62a0c2944c93a9ae47ca636c36b2006489c8cb4c6986d64a5a628c4f71ea219ca094cddf025130de0c78430973319ac332829c971f191c9728e010e0d248643190c0919f21bc86044398872554a43ec36b2901209e7048f3c8f7b0a6c3d086fe8f631fa41b38a748f5b0a1c15d47838c8e070c0df94910b46037a363d5151bea0f0a333c0fb0ce515cea2d921288a7232c78e94c28613186415bc5030afd09a68458c94848f3d4c26e87b51eae2d3a094d17704d23924094845319b2314415b8c6904d215cc1ef8bdd173230646708ca5199e1c04184923519861f8c1248af723c630dc35a83cd1a2203b46c18afd196a43d41b28e8d15722afc5618abd09de139c80d85251af23a2c69e8e2513e24934123455586f6255a094c26923d609a457b8cb518a2336415b8c69049209a42298ccf186e0f340148e4919da32943de8d112082))))) (q (q (q (ReplayFast.packedGroup 6 0x722efc7711ee1170e41984c91acd16e639491108087010c5f28ddf182116ae4728de11f11154e354850526d62f4a294cde112ed142630b90ad0fa913ce30b8a4a89a71d1491f44c792a2134a20bd36b24410c6e1ae831a877f4d049ff88eb1bc10c6e1f992ee860f060c04040b18a623cb434e825329ad02b63cd8e2c8157244404e408790f639b2042c3772205020e60182530325017e08084f70b55010e0218c1080bb0dac22e948080b70dac96e404386360efc056804317d226a45f8805b22ea3ed426e91b3121a2f845fa870101da2ff476b8c1323b5016e041808500ba021c02d805f00862fa45468a9500f226dc5f683df22ee11cc4d08bc304de02aa021c9670106021402e808700b6017c1df91af06d60e448bb8da511062f0c5f887e3060e11cc23f8c1901622fe426384170a3e2a2c1378e8b1b12420c0898bfd0d121d7c02140b187d6259c50a9499171a30045fa870101622ff420fc62725b50c1e041808500ba021c02d805f077e46bc8bb8bc30fc60e444418bf106d60fac14992c51c4e09bc20b863f29320c1a20bcbf9098e147c7448a8a88070db47aa92c504520a44052833919a5100627b866c87eb4c4413243bfa2a6304218dc029182902be4e6930c8157092405780ab05410c36469895a85fb1ffc48388d5116a24f42e1827d9bc242c212ac4f70ce5093e67694cd26d909169d88c68845b42541398e6b0bd6149a112c7ff1a69086e2ef87b8843308243e894fc834f0fa4687415185be10c201bc3e715c500761fa835d110a007434882c3045200da03cc0db123e01e467540f38d7649aa047c6bf0d66499203cc0db17aa03cc03c802d10e2297c704843b17ee25bc17e85c102a2069c9bc8219011e0a4c1249269112e01e40168e0917ee10ec4b785c105fa21c44df891f06c20df43de8ab1000e46f453d408f9c122fdc21d896f0b8201e417e802d10e2270c06d8bd506c2086c407808f1561069e03c802d1c122fdc21d896f0b820bf443880f302a226ac52d89dd01b604cc729836100b2086c1e88395156219446a2415181b6297c729843b12ce0d841be83fb03321c9c0d0806b1996104c1e5821108d243ea047c0791c122fdc17e843b12de1704438802d138e28e44e18a17135627e452f8361049e3d7caa980cd02f6023c0e98d1081e7382406d896701e62fdc21d896f0b821c2c03c82fd117e00b411e891f10e2297c1b090ef199608948eb908f1942271c51c81a7189a086c1ae8ab107b60b0c15d805704fe48cc66a930b04863d7c0a8955301761b8a0d5c3db0f59069e1be8293000d03ce03c80db10e210ec1b081a7035603cc6198e09047a092466a8e531e4232841e6839501c22a0c647804d0a2a421c58582450b5a08b44b8870b0e3616e42d98ed9197e32c491690a509fe142412a8ce30b4e09f473d8825054a33747c7818520fa4bfa152c7eb080509f6418918f0fc2337447b889e84ab234c3f3422d917e231c11642459942092466a824517aa1eac016823d1c12463412a8cbf027649b44b88cb1287a49a212ad1a1234633748648ce281e7036c0d581a712ce0df41fd8c4d07b603ca116d1f919c506ae03c802d01b621c452f8e091c9a10ec1b08bd51866089465f81ab189a21ec443886f19aa323c66e824b048646843f18ab11ec6469c89b8a351386554c38e8f588357036c03c8225197e21c47298e0908760d8412483cd19aa421c28a887910c606ac6478cdd0a521c6c02689710b7616d4116851d0eea24045088a8b0aa508b606d8079044a394c1b0843b049233547048cbf10e20f34843851503561c6c4b888c7048a00b45ea823f10c633748d089a3146a297caa9817513362a9c4cf8879191e013429487ab081a4594667937906360a945168d9709e5089649088cf083e33520d5cbd5005a09248c68cd510c6468466e41a78c2e069c06d8bd50bb2028c03c802d10e2382421d8bf712de22fc2e082fd035632fc38e914f178e338c9348dc10492250c1ae8c4c835722fc49090c12152004a0d3c61700f208f406d8e531c1210ec4b3836106fa0fec61981a7194203b47908395189a0f2c1ae82c30576251c02b8287117e33cc4b883bf28f23acc02541a781b601e41b08617047a06ac626824919aa069c3c086030f0e32fc49e8cb10c5a2ac466d87e1140d069e30b81a7215620dc1ad850726ca3e8c04041ab8c2e0d741ed82c3215a0aec4a28057050e242c1169445061a338a0d3c8e91cf64d947d1414182c205943648bd681e70d74a2d84af19e608249a08a4b0187015c85a40998c2e42ac4a290ad22b22eea03cc36101b6030c4388e09087625bc5fb85c11ca60e640158079101606ac0799269171620e445f8d010796069c61980ed079a328462692e3028202620d3c133123e036c6758e09087625bc5fb85c11ca60d841cc802b035621c40798d1f14ae01e44059269018634041e88e0917ee036c52f83611562016444b937881e7394c1b0843b073238244b781ab17ee340448f80db14be0bdc200841703a602fc0798717218a05ec4fb8a59044a33aa079ce5306c210ec1cc8a5f1c122fdc17b8417017e10044b781ab1a02247c06d8ceb1942069c07989d914ae089602c83d0834f38245fb88bf00f2036c4648ce30ff23df41b08a5f0802247c675846b1ca610ec1cc82f7082e02fc0b681d30186) (ReplayFast.packedGroup 6 0x46f24d1c0431b89267e021803b22a1103601d80430819266e021803b229d04ee021813a92bb00ec7f6419b8076010c0cd422180760882008c03b0021256e01d89a6926f00ec4cf492f808600ec8c449258076010c8b549218076268a48fc03b1335242601d80431a05235601d8043139d2346021803b1395215e01d804310ad233e01d80431389024e01d80430125225e02189aa90ff010c4e3406d808601b2439c043138521c60218d1e90cb010c4df483d8076448a419c04322c9207e021803b1381203e01d80431e251fb67d68fd48fcf00947ec8a088f83147c74647b3840e1b2c0b48965125e07bc3ee46fd888e0ab235bcb2d19ae328c9b093d910311ad636493568d570f1463583c08d07330466b8ca30c4e4f6457e4667a6ca3b62262cd89258a24d4635446f910e15d21f7c80110064ce2158c2110d6e0ac4935435186e20d42054c0a904cd053e0a783a6866b1e4c1f4844706da37ec23c8335139a0814010801f06a303e41d34335888e370a12ac6c328ce0dc44aa810704a90ac630f9345098a3c1a0a9c21102a504865c187dc81b70dc47f140c58c4225f41ad9026811b14d443a83db1bba342c7c786fc81170d7443793c68113396c020d477279d00fe43a85350d6e048201dc03b17a900f623f8924807700fc5e6803b23ea2ed201dc2b1177a00fc5e6803d008200a45ec803b17ba1e4c7a78bc10c5a199c3418ac707d64dd45d680db176100ee02182b1177a00ec01f8bcd18a62f140148bd9011a022c044803d16a201043b3868922b62b1c7478e0915d22d243d98f75018a2f2498a901b175a1d4468f846f162e3d7c48240c5808638240148bd9007e2f34045808916a21fdc98a8bad01b603d4237837312de24dc3888bc0807700ec5d2803f28f62f3201dc03f179a00ec1e58b9f00760f2c2a3813300ae0ac401f8bcd066a2eb41e68ba910e60d4201dc2b1177a2ee401f8bcd018a189401d803d01da05244f38e8b23150ac601f8bcd23d60fbc02b82b10d564eec1dd46ab87de2e9401f8bcd23d62ed41588bc917521ad435886ab178a2ee403b80c48d6b00fc5e691eb176a0ac45e483ef174a381c5d683cd237e289c72683df1c162ee422fc0ed0f810fbe01f919517990ac61ef803f179a21946f782b1222e2f02158c03f179a2d943588bc510ca3a4c5d28def177200ec01e82b1158627c419a8bad01da05241e68c7317510cd601f931517990ac601f8bcd1b06031698a8bac807f117c5de8bd5007e010406287e10fd61f8c5e88bc911a61f9c42388f510ee40ec49f895d05623fec41e9129105e20c4a778b39117103165ea845f177a532c57f8b071c9a26dc3f383ef0d6a2ea419a91bf079a03145d246b5a9961f9c5e48b051b2e2f5422f8bbd007601041f18e0b20b22ee49048bb487df532c3f38bc9160a365c22f8bbd17aa00ec0208bad0d6a3f7c1f78bb51c1648245dc46b597aa2eb4a6587e717922bfc726845f177a20e41ec8e070fde382c35a823d177235d45da47e7960e26dc22f8bbd17aa20e401f803b0fce2eb443f8ba90fda0a8c11e87ef9d4a0f647058ec28fdb117c5de8bd510fe0f2c4ae881f12bd1f9e58289ef0fce2ee45ea845f177a00ec01e91b31c2e2e949de8ba88fcf2f5422f919117791ef676690330f351eb6485903c8deb0f84515426184c22fcc1f3887b04c20d74161904d2762116c4738d69106e1feca12850301f2015a36fc4ff02011a2e0cf8a0c8b6b010c388906112de1b9437382ff0b6a067c93446678ee21d8409482971789117e5ea8391107200fc01e804117aa199c5e487e31cd62bfc5828e4d1546117c5dc868b17821e4c7d98bdd0c162f143b386888d172f544418bb5008200fc3338bc91cd62c14551803d0c5a2e1c3458bc50ee20a5c094466790ee2f5222fc679248d0cd65e487e3110622145da8ba9237e0f341248d7524350bf63fe87fb0ccd085e4368ee9066a3852100c36b050e4f8c1ea8bb725e64cdc1d3417785ce0b7c0c4817f0b320202025c8d5005236146328201042e05dc025897685ef0d841ff421791aa25dc48388d50ffe22d46a98de0840323546c2802919aa25d46ca88db1bc221ec4fd41778052235464789770052152c65084ed19ba1f8c46a8d8518ca113463d8edf06c219cc313820102ee0d7453a8c4d15e21bd2100c029089a31ec6f08edf0ce6152c650862711aa3614632836109da33743f1861d04022ada0bbc0430052113463d8de11dbe19cc2a58ca10c4e23546c28c6506c216b421a8cdd09da1f8c4468b9117aa0bdc4a18ceb11ea408c53a894f15fe2bc45328c7f107e210440c8519042e092c89b8177081a104a025cde111aa00a430d845f19aa0bf466e804b189a221c937445f8ff24c9a025c0291bc2186c17b804b19d50bde22f8de1089a2354484950d1aa64f12025c2490dbe00a42a58ca11bc23b7c3398627089a31ec1b085ad086a22340258cb114ea29246f0861b0052113463d8361086a152c65088d51e420e6461980e10d6e53fc8db404b808600a463d824910720d846508b9112ce19e431291cf009629d48118a610ce62bc45248ac715fe1dc440b91551e420e64a72955111a2039c17b91d10822075c7c646e3910e4a5236fc0290fc61f9466e8ce305fb21b417e4673805232fa328d46f196517ae7ee843b1676293486243bb8776)) (q (ReplayFast.packedGroup 6 0x32e462d824908a2293c69e864f18520f343408c9708be47246424681863a2b1465b464fa2ee32e48ab8f7715ee325c4358c85240a32ea228c673198206cc07a83611bbe310c8bb8cb9049210d418e8cb71af60e641e583cd01c2477479a8c2885db0f6498a8bcb0c9d06ce057844b27220c7465b81b318b60bb46ef84510d02127c362948d21be21ac1aa829111c51b166ef91dd17ae321462191771972370449887b318de25946148c970d62504c786468191ae18744a18dc104123f82228d39111ae11dc23a84951b820ab64a186170c3a339c52540af87be38e423980af1cc106ce1ec831d196e06cc35e895e836745dc6ef831d196e0bb41b681b317421e8c701864a836745dc6ef82ed036611441d182ad252203542aa87ff1d850ab618e9555196d06ce1b683a7074a2ad4a6f82ad01a206cc00f802101f10bb63408c5b197a19cc660812905da4c5465d4681997a45dc65c86731982377c621831d196e525c57d8ded15e235e4094840319763d9c13783df11c5100e6ef8c4322ee32e4124914518a621ac6428c971eee30a41e690371f5d0c763d58ddf063a03d40038baf192e100c61486c51c0d100e0949177197219cc66093151976377c62187e3063a03d45d78c970f562df47249499190a329c87a804d0a3e36cc4e28b8d166a2a2c1e78f6322163d844cd80c928e50c766ef831d18b64c54223847308050c765d78c971c9232146ef8c4322ae30a40269177197219cc6608b7d04920f34670890d15ea28a452682a3054e2d9c137831d02c61a0465d490d82522ebc64b8ce1111a455c6148ddf18860f348bb8cb904923924642804d0ce633043d58b7d16762d243a8908f136621c45218b1722d2289c5168e4d13de365c75d89b9103213744868ca721ea01847ba8e57289638c44cf890493730f344a587e9137133868bb8673045e3302176d17705da32e25d7c7ab0c9a33843398cc1236630a43df91771972377c62183df203e3d3c6428cbb09da01dc62d8ec3047a36e457c8d3d1bb22cf432f8baf12dd33863d58ca721ea26a4642867322ee32e4276864d0f5604a45be8cc10f7e34dc5b28cbb262a316a123cabd1d1e091a5fec7fd0fee2ff266dcb3920b920963fd87fd12a239ec41280ff030619d48ac842c99b32d7407a4ccf923e2f12101c4891322180c8198f6d03de080a16acfcb25f20a5c23f82d498e73bdc8c34c6b86da3a1258cc0a501421e82232c1c108ca0e9a50fca1f11a903163fb8b190189306e3fb916f1061214636d88b910a2487260ccaaf158d2cce1938b33097130566f0897c8d373784a2c45aba40e3fa46cf886d12221a6a062c8e5225a218c6f085ab0189274628f89d098270b3c165806698234d3404d4c0f84521aaa203c40711a91aae1ba86aa981b0404096929292b3026c4ac934c8af714142bd857f0be6306c6e69354917b2ad445e4be597ca1632601c1930ce9300631c8fea97fb1fec9218f3897f323448874bf5813619c25f9c7ff123622f25f8c0a501424bfa5f6c6750a0e4ec25f4c2d113ed020e4aa8082963f00144be902706b62c7a5f2ca9912112f860c98639098f0a34263485d83260a0442e4bdd82020edc06f45db80f64ecc1858d688aaf178c2ed855697b318e408383d70d5a0a725b6c87b07aa2db25eacde915b52f464a8939903252e3e75894772656292a5afc87924651e0e28385d68743063c5c7429b8ff61ff407c424f99be4afc127403784a600da0d6c1ad027501be3c183a10c7601bc2d1880505364dfc16f94d9062a2d7a3c1c3a1004606340508373090e0cda379c01312d50e860c683a126420dec2438b9687430e841bd863b03e207bc379878305350e8631d837b0146401c0f886f30536169c03e818d086649ec118909b0c760634a18867503de07c45e883a1078d2f4631d818d286219b433a81ef03e23cec0af83c6979b33a47af8cd48f0706342168b970b36213c3c18080979341247e4927a974b0f141e1826f17492f1e41e8986978b232446388649787332c65894b30ec21e4c65f4bc1864e019a389c6ed0dd2271c389887294bb18ec52e4bbd9c96265a123caeb048d256e4ad89f8977731643168c5a977341cc64e474f8e9e409c6f0919e976f33846564ba588d22e925dac3eb23b92ec648f8864975b00a46484ba991a221924dcc2491c9a382472989b9072e21cc0718920974b54949634b9fa72212a2021c043199d00ee0219268801b00ec021800c822b00ec0218114971b010c01d8c0c828b00ec0218144863b010c18e4067808600ec03344c1808600ec26040c980860322535c03b008629aa5c5c03b008634525b2c0431c39179601d80430bc92d46021917a89af010c01d84d6964f010c01d918c91df00ec02188ee964b00ec0218b24952b00ec0218f089507010c01d8ec494f700ec0218b2694cb010c01d93aa94b7010c7c64a5980763d72515c03b2231285e01d8c0e85c7010c01d82e29423010c01d8e78888b010c2224a0d80763d2a238c043007611c2456c043007622b24fbc03b008644da4eec03b008644d20b7c043007605ba2f8c0430be12766021938493af00ec0218f16939f00ec02190fc939700ec021913a938f00ec8d349c5808600ec88049c3807649ca17cc03b00860be24e0c04322091c5601d80430e2926fe0218da6935700ec87b49a78076) (ReplayFast.packedGroup 6 0x189ca0b8afd076a2ae455f823d0482232c54890bb0ab2005c07a8a17154d0076326801d222e03c200ec62722ee015c6158c87003a26b228bcca90a6634da1fcc43f13350eee3248c3c873b227c45085870b12161416782d105960dbc53a8ab9073a21c438c92f6873b1034484877726510dbe1b48409126e262c3bb8908849f189c62442478052006e4d4801a83672b1c7478dc916923d4c32c84e71649055e5a48247169904fe0c4842c81932d1c5578b49157a1c6432c819d0dcd006e00d813f0e623244064917719ae4c5476a8cde8037055c00d947f049d006e09f917719ae2f5c95991b302ae1cc48bb80c919464f646488cd70f6633b4659865103661efc69b8caf19be144c00d41b399220324651813f07ca1ecc39881b322ee4f6467686cb06de2594435905086df189c57883f915f1093e66f813f0e6232440648ca322ee335c3d988df199a1efca1a8d371a8e32ca09fc0c919461ecc39881b30c4e45dc02b813f0776208209fd3151bbe1ecc39881b319da32440648ca319be45dc66b83d927b2189c3f1813f158e4ad46598ec3047a1a0c50a87be82af032465187b30e6206cc313917727b2324466b8ced19ca4d841278c7d06e6055c28b8cdf0aba20841ec813f073a3b0c5a3844f25820dba2aec0c9194645dc9b087b30e6206cc648851719be33b4a66938d1966093c9178c7c8a2f055c0648ca30f661cc40d9862722ee4c544108517232a32ca28bcc910192328c1f2917719ae055c6278bd726c233943d987310366189c9ec8ced18ce4acc80e86b70f7e2bc457c86cb07f33a2c6ec803122c2196a0abc24f18fa0dcc8bb83e307f215b454f855d276e515c0ab85168adb0fe41f1824f18fa0dcc8bb93610f661cc40d98c910192328c66b8ced19be53349c68cb30c8a15b435c8127227a1d7c5d2456d992245dc66b8cdf0f6633b4a6683f918ce0f8c0648ca30e6206cc31393d9186a015c076865b15722afc4428d791a7a4b1c73a905087f3093c63e83e322ee4d8467280c919461ecc39881b30c4e4f6466b8ced262a337ca66813f15fe2d1c963826f06df3dcc4d0424fa2ee4d8439880c9194632443d98ced06de32cc328824f262a337ca668de2849f0324651836f0f6633b43988651049e313c8bb93610366189c9ec8c6706c2408c5908ab7158e2ae43df87d707f254e21b7c24f189e032465187b30e6206cc313917719da0dbc633864506c215b48ca86b919ee5334a7c8513121915b68bb80c919464f6461a8adf01da18421b7c24f189e1cc48bb9361019248046a3836f047a1a0c3df86b11b8d0dbe1b583e329063d540df80d50bda4a447c1424fa2ee335c149824f047a4acc1b78cb3262a1fba1b7cce50192328c3d987310366189c6488ced13a24c5466f424fa2ee335c64882930f661cc467280c9194606cc31393d90d6e2bc457c8d791bb21b041af836118ce0f643b38a15049e0dbc2b6865a8ecf328c3df90208d8345dc0648ca30f661cc40d986270d811cc606491168d83335c672936123861ada308c7b30192328c8bb8cd719be1c043f181b30c4e485a064c0c9158a333208cc373116601bc31d81191e9a4dfc6e085e121260b7c30840c98e621eac8bb8cd722a6337c3f187b322ae30d46768b950cf21d9c6d286c119224afc6d98ddf07be313c20a804d138a279c5458f6101922d2403084691a5a044c3448acb1a9239ac1378b51258a319a4c0ce1b17f1257e9439292921b2bfc9b647b38722220c3d948e784520a423d9c391052e1ecc659879301e218b48c0887710d6335c66f87e3257e41c47f847b39e7e245448b879b1f6d1236050848d066d132e3fd84cb105d15ae473900e8a6714cc2b5897f222e43d22b5c1290ebe3b32299d177045e1d7c74c81290a66454c07a897f21ea1d7c58d8a370ad514ce4bf90f50ebe445c72485328f4713b46ea91ee8d8b28cc4844681836a4c32339c0e701de2ec2327c7010c762602309c2c71171184645c818f0b42160e8e28a4a8a6701bc31d93af0b06370446c82df168a3f9c45c8c37058e278a241c4831f3513de29b9046866b041419a445f87b60ddc14393fc85fb14147be895105f911464a88670880f393440c4403910e186c2bf433587e6428a185c5330c2a15f2160c4070a4d0afe09190b682cf014c1f0833501024b9c27b82bf04fe490c0b342bf857e0c2c16043358a0218442bf4203997e03c60d980f1066a316c6ef8c43080630a41e69177197209240148cc10366525c57d8ded1af603d466c93750405100e8d9917719722bdc64281b322ae325c276829700521efc6ef8c43066a316c1248ca723761f8c65d886b19190cd60148cc103660a5c8bb8cb9262a32ec51b8883190a100c61491571d4a0cd464b87bf194e03d498b8d370c261d7c74c4403836628dc14b8ddf026620446f581b2863b0fec1018cd88367114418e8cb722ee32e43408c970366316c50a83eb262a2ed48228cbb190a1f8c4ce41b38d02325c18e8cb71bbe310c8bb8cb9036632ec4358403228a3ddc5278c85185234f41e6845e836706cc07a8673198210ec1b08ddf188645dc65c8681192e0c7465b83df23ba321488d83cd126a30a2228d17719720c7465b84511796325c5da8c8509da28548228ca72aaa30a41f58ddf18864c5465d87e316e604fc5464451863a32dc6ef8c4322ee))) (q (q (ReplayFast.packedGroup 6 0x24d48e48c81193e4c541ec8b45193a301c08984ce8c23006c00e812904d2411410187bf0c222cd48bb86f296e7427c0534b698052006c00e8e4e96cf04a46754b518b1216145d84b4586d60f1405a9292915321c445442f5900e0bd2592c279043a003c7a2484d86e6349c6988803100249ec09693df0791057e0938373227a1a9429d884d232e0f2481c815f17ba06248f3495f87ae0dac23192d322d90a6e3fe87f70536490c1eb895e9637004451d4af7a6ce13c256fc7fb27f12a7e17f858a95170d944904a2d916a22dc17381771cc11d3e3a7913894530ca453549e7916a0b1c4a049e388ba2ef24dcc25b21b109361e9824c935b535c17394dc933f06d400f499d83d6123235bc6b725f9265e92c918e901b04bc352455991021562200c193080220324b3c37319a61a06340843292cb2c2c453492f87ba0dcc363492b925624b447580051bc21d349ed490d868607c43018a4a91bf425c60a408786ba021a459c61f10f224f2455c8ab1bc21d2c30e88eb0fb6128c4a148ab860e22ac002893920e922ae30e933b182a24ec47843078c8a25f47d1800482ef0b9416f8177149616548b38306910b11f4a1f44a786ba0f9c2544213919621c20f0c3d306d6516c253821303c2512227dceb5181e13ea441c36b239a1d14341923f0faa220c24b80b909f7064c27d880c91070dac8e6835d09520e94a2d825304f6064c8e5425584221afc2698fd12762265c12a8bd690d72f5c8ce433598da049c9f8863f27de535c86a86a4857f412c6a841678d860cd415f86c3110e059a15fc205057d111640b838b12d90ea635f8639075106a60d4844486f3128c25283ac84770de411d48618a6a535c35240978fee218404b837712ad218643387f70a0a21841bac36b06ea466a430c7f7012e255a085d47715b9025e9b585050216219c770886118764854817863b0326255411e87f71ce221ac472912d228e025c77f892b125a53a4441857f07ba0152441c3cb0d76001ca448c7d21de319472c8c7a90d7219c3fb8e0f0a0a042c4338ee1050e0a3461d81931f3d2186282819304b63b82410c907128120360c98bf483c70d742548997252a078ca3b41378fc639ac09b8a1e8fdf2ba459d8b4920361ed44b5896f044216ec4ec42fd8d860bf23ebd3ed1d991ece73d91b08f6329dc49747699942189c59147679b1a271a37dc6af0df51cc610883d7088e11cc25546fb8a6a21b47c7864329ae3072366d34118ee1b4a365c35b29111b0643c85050d76187c20b857f04be015220bc8790a0a1aec30f9365082e42e20b3c16726de292a35cc3f3215d1ade37a94d68d070f4c30e861728b650fa328c21107ba4cf2322d2671f9d17be1ae8fd68abb455c380455984be48ca276c7251af90f96a258a6a87774b54a2442ff92422a6a176c7710fc635e47458a71138a5394aa8915d0dca148c5f240f997de4ed2057c803100203e49d2401d815e3fec17f801d015e555434893150c9a0eec35882ed06d60f644738d89098a4b521ddce07015d0bfe057801d142a0284052801d015e5554348864d06d60f6481a813125a9081e0e087de8223081c091816881e30e5c5248a5114ea3764406865c815f0bfc4b3917707ca377c2ae80f10c4e04440578c89185a311c02680ed079a17bc9fb80f5158627c45108148815f04442ae80f10e2e189c00e8ddf07ca45dc17f864d015e2cec57a8abd077613b46118f330ae2511a276c2491f7902be07887171fba479407a8435015d04462ae80f10e2e189c00e8ddf07ca45dc17f87ab16d2317c62a8c1f187213b40268657157e2af45488b3b235204448f285bb119a10d42ac8aa910e210fc05780f48abb193488b441f89da430a1f2c93500390bfe8e4801c85ab0f7c23980af07860f04225930d109e4714148414f94e248da00ec01d16d60bfa05ec8610d4900766d2841f003a19344d486ce803b369417f83e5003a10d423f84a909560d741aa8155255500766d286cd029e2dc420f8c83191604cc29982ff0f2603c4313801d0e4219344b38769063a322407a87e31c0a2b1c5a7852312de2cec59a937314ee29c43d880bd06c20c9c50b88aa829f3694366841f0a660074390864d05aa053c3b486fb1c0a2b1a0a7c2d505fe10d41f2831d01ea10ec3b48c5f08fe000c255836b029d0b5620f853305fe1e4c0788627003a1c84405902115722af45388b3b0dce0c7407a896f080a29d46ef8e5f05aa3a6220fcdeb05ff0074094864d0e420e446ef886b0e0203c43b182ff000e191217fc01d025219341c8886b0e0203c43b186271106377c8bb83df12ce1c841b5841f0f7207d49a9865111ce4b14234898716922d1c0648abd1c122abc470865712d625bc372944d0b62203417f855c8ca30074094864d072221ac38080f10ec6220c6ef83df12ce3d5475a87ef086a03848f29373167518466df8a71130e18444c146498ec636fc53889872896302c37381d314d5191632680f5222e03c431380af086a47947e68b351b7e29c44c38611a8961b9437381d30bce29aa2b6c16d1cc102fe05f819d02f115765c2803a8a2f03b400643f79b7e29c4844401d935200741fb8ff90aba321c662856d0c9a1c0466381a30a2d15b6a3d801c8abb46cc00ec01d18ba19346158c8717023fec98a8ddf198a341c3808cc7188a03c40d187e3009a) (ReplayFast.packedGroup 6 0x6d411442478c3215e2117c48920720dcc3c9807b045300844ce93a68197032c1b98489079208bc8328a9306724244175807f00f60c0c1b98489079208a4157879912a21fec5e48a4b122a4f242fa8940845f0dcc24480cb079208bc118833908420cda117c0cb29aa1ef4155837309120f24117822906822c649e4422f86e61224219879302ee07ac4c942298522243c9d68863279217fc4b99380819712241b9879301961a0421540cb819612241b9879304520cf49e492af163204b434b873c84530cdc175807b2619032e24483730f2608a417080ca845351040bb40cb855608a49e480cb025e245452540cb8252085408980190f26080c5c88ce3196243bc5e18ccb0c5a43e45638e8f155e4f4437386e511922254558901b01962d42114c3730f2612242b892b103de1e6c0d1422195922cea0d1c3dd026105de215899f086504fe1b28b508253006467440f586f604fa05ac8b702ee22d2032c0f701bd00a6849893c803b0b942428d2e80371b0c2bd4019803200a400d8065262a1a447fd801d0c9e08ba00cc0651c0e00745e580290036526429993150d223fec1be82ed003203d410180b50252068c4a4862d16f232b46558ca9284e298c14b8c4083470074032949907d64c5405a812904062f2c014801b0a66455c3488ffb06fa068c6178cc7171232b4388822f0fde182c4468e8f0d56124c11489d71eaa2cd49f441a3803a0194a4c83eb262a02d409482031c0e2f2c014801b0a660bb48ab86911ff60df400c80f503462de46558ca9284e298c6208bb70fde2ccc57a8fab14ee182c1e78f6306ce0da4355886504de247c28c8e6a834702d4094820300ca00745e580290036526429983eb262a0bb48ab86911ff64ad44e88ac71c122abc30586ab04de49445c285b5198902d6032801d22ae1a4451b94991796204200ec06505da151c00c80f5016a068c0148ffb262a006c7528701003a14cc10187bf208a2dd464c8c9b192a3274aa59251158e3a3c1378e09155e2ba45a4805b064e088409441a38b8a0bb405a806506fa006407a8b75193230940148ffb0d224c5400d8bb9193630fc3808c9d0346080c12381291d8e0a5e6d987ef15ea3eac7b183cf29ca0a5c59a8b3f1b7e2bac4c384b913350a5e00c80f522160b8c438898712122d345758f26848f02d4176854700ca381c3de86ce816b019498a80b500ca0dac6ef9555146e0fac5a2887725a902d6032836b2aaa28541f580b5098901968a98da500ca1c046ef8793003203d435e800680cb171403287ab052e315c1518c9d003203d48bb8c9b0052006c3df843b048e3f2c009897116762bd40b18ddf187d0a8e00c80f506c232741769045192a441c7948ac716462ac403c8c9f177231cc00d4297852e2d9c8ab8fc300ca1eac1c88ddf10210a5e4bf824780ca1eac00c8c2080cb171403282471f863262123c5c50a961ac456289350b8a309400c80f5048e315c03c8a2708760d8410182ed1dce45045dc8c9b187e0cbc568804d079a2924151900514ea09cc6ff87670741019610182ed063a1b1414b812907be31646308c6317761dc43f580648d8b080c18e85c5193231746638ca91992455c61582ed003203d46ef8029188a006c03c8144863b171418e83df158a315a1efc5c507be152e5628c9c87bf080c14b81290b8a0f7c00c80f5048e01e456392b505d90f7e5628c94863b171410182ed003203d464c8c5d198e32a42a5862d003614cc03c8ac71e510bb617689a9190200745d642ed9c920bb47e18c8285db0bb47248ac5190d0bb6724802907be3d3c8ab8ddf187a19e4645801b16e20f7c3d5801901ea308c8bb8c89072220441178129111a001c305864f0d5608a41018adb1eaa18b438885ad086a0bb418e417b812205ea332c51f0c5a3e4a330c79304051956389870f0dd118464508c13113d02be4a980ae8c170dac5d089592525171600e82468abb1dac6d944e39e4e270a1f1c22b272d0b4e36282d2874329148b442d58baa472a134c8b519fa16645e98080823318b432a868480df171433a401986e609a416a863b00323bc44ef811880330f7c1348d1d04d2382c13482d506e618ec4ab806f07c600643fe87f70ff63ce45ab954109c619941d044e385aa0dcc134863b12ae1ff43fd818f0cea1cec992406f8d7a182c6fc896080330b54014801b0a660dcc134863b12ae1e4c094806f0aba200c400818f0c2211a424280191ef21c2c27186f28c230dcca8a83368abb0f8c16a837304d218ec4ab806f1e72157423489a1046a20248ab934c8abb0b54014801b0f2624a4299801306e609a431d89570fc204a492283ab15e22cd421a8817102a1bcc11e84dd0e163d5433a940f027a29721f1c4730fea0f8c16a837304d218ec4ab806f1c3e02e41e18337031e135486d855d200115c6118868120c90b5616a82468477201c11d42d587be3fe48a9826906e6377c16a822e87b31fdc6934269a22e09a45b4837322a60b5218ecb3512dd09a613484891c2a0c72134c029003609a4094801d193e445c2b883df11c63b1c1378f4f290909a61fd911716d200a4308801b003a325409482690cc20f6462b466187f6445c014801b025200743088c95193e445c101802900362da400e8c3f07f6472449a8c81184a01341e68a21184e1984a0f88ff11fa07360e68a6a87b3)) (q (ReplayFast.packedGroup 6 0xd846c2831c935309c41ef448d9016123434049a193164ca45a3863314be104c5f48410933f1bfca0a82028fdb124417680190fda448248ac3730a9612441ef912105da349c4018801031e0cdc58c8702908305cc5d4448990161a04244848d9c220cba244c80b09221a04244848d0edd12265f184890edf1ef41ef44898a9619843868627118a230c3f28533117e19e44c8898f277e2c6452585f5127a267c18e89a105da34dc21088870ae226a447484891fc912362a586610e1a124446288c30fca19e436a853311ea245c487891505da292c0e3848d158e2bfc4e19081018e1dbc2b8852310662102246c6610c5a12442998dc9155e2ac44748f850cae48dc1af8fe501822e2c0b682150919270e248890f05da198433c86d5158e18b4342811315fe245447a87e5108209bca5e921e9353198433c86d5158e4204291876f0fca152c38680c715fe14cc79f88f51c5a21040e388329343152c330870d1bce38544878b1903e2292c44c85f5084224f480e886f0ae1267e45f8d8491d32abc47485890dc923e629184e7195d23a65578ab1246e0d9c4fb40e581ca00ba1ebc539275902be401880106d60f5c92193b7015d1bae29a8f8f1925103e5858aaf129a252c452840f0dd51b0e3f588f91b751b0636086c31cf60bf2360c6c1082e23a45af496199fa13da1f9c3f3096206fc0b2410b9606042a48ec36120f502be3fb80ae9233200c1468e0e8f530a1413540b18d5e3c1c0588a4a867f400c19f863e8f4b3c1c35b41b38ee206ca134c80504d10cd6011833483ab25340ea41e390de078a3cac62727ed08de03d823681a701ec06940b585ea02d23c8c95312c10a6e3fd829a8f0b1e1c48e41e980f607a236cc6d90f511d6636c87588eb71b643d247558db21d6a3a9c6d90ea9007e36c801e80431b6401047078db21d4a325c6d90c9516a636c85a88b4b1b642d241958db20652101c70704051c0e38182028317062c101418f831e080a0c2c185040516762ce82028e771cec101473f8e7e080a3a1c74304051be637c8202830306041014187830e080a0c6c18d04051bde37b82028b2f165c10147418e82080a3c0c79504051dfe3c282028e731e0410147378efe080a39ac73904051cce39b82028e4b1cd410146478e66080a2d0c5a1040519063c882028b27164c10145a38b46080a2cdc59b040518f632382028c77190410144798c76080a19cc47929aa0dcc1e4843304620ce41488b2b123202b21f3c36114c908d63928234836718b40d942698c7a09a219ac3d7066908b6007822c80671fdc01941e387ce078a40ec0231835123e128848e8983207426042e393660b8a064c62701910fe621e83f88faf11fc3eb488387ce220a412c953104917ae1b085ea811321b404447998c7a314211bc1c3046d158e080856281a70c5406942d991820b62032d4d700c91a6e43d87988b6f16dc837467380fe1a6a015c02b0ce52676080931c8d6b0f5c63641158d6a15d2000c0010229264e4438f2292e71ffc74a4967a3d24d72016c02d164d00be0178a9492c31fdc9d24959805e28aa49acf0725b124be23d933285370dc414d4875a8b624ba12ac3e904a913de40284f690bb18e442e430b90da0c2a22fc87508bd198e3318b988dfb0db437e492986e6334a14cc6a90531247631c9028921b0f4ca24489992224e72445c7f7189521de8ac8f988d871b0c7564867922251aa408c3e714d90836433820c90131aec6b647f58c7a3c5212ec86904b90d3603f834c8f7f1ffc48e476787c21d9a3d7c90f15b90436401810c8f371fdc588455b8992156a1bbc0530d9204441bb4793a8ee13521bbc28700a60dda3b3c1270dea535c3b34769a90e02b237fc6ff04051c16382820286ef0ddc43a93b7216a50ba3b3c287276e0f1c4a981010a76501448686a48e131c2410144d590de0a1c52994231c6a13544a985628e7b0bf428286c326d62f4c73d470f8d4a17cc7678540851f254c401828f10021c3a389c7fb0ffa04b2387c12d079101967ad80648e030f041e983db000d006600c8a228d9b006436646d780321da236ac01917851b4e00c8bcc8da30064a4d40438032010a047c019011d1b3e00c87ae8d8b006498f46bd803251c2358c01928c11a5e00c8d768d23006480a468180324c2a327c019239d186600c8e3e8c1700646c545c5803253aa2dac01929e115ee00c92e280b3006402c4571803231322a5c019199514ce00c8b90898b006436844918032338a210c019191d0fae00c86d487bf006465843a180321b4a1c8c0190dad0cbe00c8ca0863b00646324303803230ca176c01919b90b8600c8cd4855f006444542a3857a0fcc02b42979bfa11ec5694289a896296a0eac6e50dd60754998423591964f44a608ae71131031e87c862d018e486453c8aa50dcd03e607c8858845f22a43da4229809a45a20bbc88700a61b2494d40cb80321e4c1018cb10c5a2f0c67490ef0dc902b6065848906e61e4c05680a102ee0f241448339051e10ac2198491036a00820bbc0ad0f2602942448967067a3cfa056c1771fb62d740f78edd015905dea6a837309120f240bb8957046a4dd4148417780320dcc24483c904de032c3c982290522397c118906502ee10cc21a81eb279223d46718cdd179a2c0459d422986e612243c99039066e037411782eb0856) (q (ReplayFast.packedGroup 6 0x22fc18f848d0cc653b418e836306ca48bc1ef86d50cfa25ec09480ad11921c44244467d80560b84060831f0cc648bc36a848d0a9610d42269391025202b43888b67225a0064358466386be3f941b083dd063a3aa408393b122f2141c601448d863e00ac17080c106be11e42468fe506c20f7418e8ea9020e2fb2246c66116ce11e418f80c10266152c45f94ed063a0d8c1b281c9245e11cc48a8b49168e3a3c704848d0a8b0254094448d87be00ac170854b092214cc45f908f05fa2f142108fb1123d0c7e060835f00560b8445f831f0e760c147f290e706c20c7218fc0c100560b8445f831f1fca0d841ee831d0cc60a6c5e88fea863f1c2c060894d00560b842488533117e53b418e836306ca48bc1ef86d5063e2cac09480ad1192122617e848d08422f145a8891f0dca30647d8431f9c2206dc0b6870b00560b842a580ad0eb22d9c896831e88471cec39f808104c626c416d842315be026a18fc019083103f63b187ee818325344a5835f00560b8424888bf091204a418f83d301fa1c2c15b8707065e0ecc06086611f3e2d9c176826111c2150c5a386d520ad0ade1e98b6d21d6198c5ea85cd225a2f4494185431fd60a765e88b6d00aa0f4c3fd85cb0cfa0a7449e83eb0af218042a240fd87a604a41af88bf0dee03f44a880c121d6064c9cd8bd4818325441be81290606152c299832f0766535c1ef86d5098a03045b5886316ce15443f78ae7265d03061d994d707be0cbc45f89511d0601542b883030a660bb45a280c101b2108427c88791b9903f645f835f0dee0f4c4a585331f3e0bb4130857100aa0f9419783b30a860adc5ea93b1033247c46348d13178a3f9407e8ab906ce12cc50b45439f3e444c60642b7865e0c0c29983df0daa1314060842110f203ae30d82b6818325344a586950f82147c13980eb0182150c65743e587a60f9237bc3d30a961c44390832f08f20f968758bd50a0e19d433685cb1efa30041f5431f891204a44a5835f00560b842a58491063a0d847f280ad08e62d9c18f83e50e221c8419784790eca4c9410184330e0644b42c082c50ebe0bb400c92a320ad0f9618f8489063a0d847f280ad16ce11cc0948303129a00ac170854b09220f9437b8f31065e11e43b28e61264a1c0c21a912d0ebe00647e6476588f204f433a84ff2092063a37bc3611fca252c1af854b0a662ae46e48abd1b7e356c5738b3b1e4e25bc40f8435130610ac3af86d5058a18ec45385ed8b021bfa18fc489063a0d847f280ad16ce11cc0948303129a00ac170854b092214cc38585ed065e410455c8abf1b922af46df8e2515ce2cec1808f2712de3cf440f843506fe0e145e289851cc223448258329063e354414f85708bdb1c2c18e83611fca0c0c1af854b117e0f94182c4730e761cfc9c89325010210ac18282db15be063a1f2cb6706ca0d8c1b08129119225342998763091a2d443728aaf15ce2d1c793830107ca261a2a1c4df199d1236094894d211a110c59a86b114e233e2244c8bf20da270c7f24419929a1d8c5ed8982864f063c37b87fb12ad053e0a78ab8851f11cc21588e3179e12a4832925483631d04040402b90161a0401588bf20da3f920bdc54b0ec6189c8b9415fa04a48da031c63b02be078c2428913051e4caa015c80b09121a0445f80630055019e52689a310e206c48aa82431355018e2a58b670ec61c8a015c8bf0922202c3408489091a270c32687e50056018c18e817b00cd078e3c08641149505ee22e805d23b21c8c0f1897d03821d4c03f82672582400c2f6406796ce0f7c3128a791546474408992a714ee51ca031cb67118a230c3f2854b0a661d9403188fd11fe019c1ef862514ee1e7c5308dd915464d3c8e88871133624240e8841880cf23fc47e88f5118a230c3f28533117e019c0bd8c790ae209248aa88711212071c9c38af11aea108444c886d13ea516c1478a4a82f71f9483440678c4e1c8a031c76516ce231446187e50a661e5c03383270a8618ac31480631316090c5a48b47149a297c5859155083201b444b8aa113f205ec7a2454396ce1f9499443278fca152c29989de80cf23143f2854b0a6622fc235846d0e46189c38686eb06060c9c6c180670a850c9e386862703622b5419349d387960f348cb83028f2f2d9c3f2854b0a660f7c312879714ee1e7c9948b0d1bb2355c9a785e313351d965b388c50fca152c29988bf1126277c391c97712ea1d046f046eb8ece15c480e842110da1baa0d8c0ef157a293432e881322a9018e2a585332652262c4d38b4910ca2af4526872322aa204c456402b90161a0429984910a961f94462848916ce123445f88c3138600644ef82ed1b0a0c74015879f129e2c8453993291bb22a8c6f68af11a9211a403189d3036215c41248db9258e4554137802f283a4d8c2eec3cd0605018e2a5853307be1d949a7899a805714cc2a587e5118a277c46188bf0c52274c01589ab134e2a14432872300c615c40d8898b16922af45268cf122a9018e391862507be18a41249155149e29245288d3d1a9236fc5758d75258e018c4c5826f0a4e11a42ee941d0f6e07ec18149d38fca0b441218a150ae209cc84a89d3160d285616881b113162d1c52f8a14836306c43a08974942b3f1420849df8c4e1c3453b932915aa11ac2368bc10dc9274639192f69353044c09389a89387) (ReplayFast.packedGroup 6 0x974143812f243d0b4e2a5853307be1b545e342cd85c221a43fb92fb02510ade43487f712260a141a9885f1282156c417423f90f6003a0bdc87b128e0aa449f8343067a10bc215818712a63c0c34d4011917e00ac170805d001600440bd823f09220bb43f58019065e096431d82b7089a25ec3a187410102097c2b4867303c60b1416d82cd08d2109c7a38709168e16044b242cd859a254c193842c859b255c418883508522204a778708856f00ac170805d001600440bd8491065e0bb412c863b047e0dcc23983db07863ae405c8713025e04b40f18337149616740c385370dfe4c0c26d423f9fca00ac170805d001600440bd849105da1fac00c832f0a9608fc094872104c20c742da912708762cf431586291f9a4b34587876d0ed609de235822a847f22fc391422b90ae010c550905282f71244176817b065d00461158fe50ae21244176801900160cbc02e802b05c2152c239837304b209dc00893a30c460b8413783c9042b1c4c4ab4011865e18a43158fe50a9614cc3b6876b106600445358f471aca2d22008c32f0c5614cc2a5876b0c521db4419875f0c460964917830306e611cc18c82150022151c02683911ece1a7c34e8b070e26144c4db92a11d6e0c744e99124842b0b141928ef9085604a421a872125990046210875f0c4e18a431586230fd614cc11f8e4715fe2c2c4538f450b022a843848011031a0854525818f0a621fec84e423f8ebe18a4315862306e614cc28994bb083a2a149508937063a1bc44e9823f16f509de3f5917314ee2ac43b6876b16922bfc7a388fb14d509661ef86d5109508ae248805d00160cbc01582e112fe001c1e982ed06d61fac2a58259169206e482b86d50c7608aa12cc36b0c9e29dc311822b9a9a150a005c97f00560b842a58491117e384409488c9118e002c7f2822b003209dc7be8259084221ec122800718020f7a13bc2ed025209dc130831d00f22d1c82b8f470daa11a438988ae84ef25fc003895312a20a6c15b83e484b317044bf81290a9620bc2838259000e0dc4a5283d321d50966176853304c21a6c18e819900f221c45a38f4718161032122c23905d908ae3fb8097225a218c2e0822b10ba0d7434d800f01fe09148158cf4848b218c00787f71d6249dc4ce8a4a8457463c7f2897f0456096c003422b90c617048968fe512fe001c04d8244801700ac17088bf00161fdc8968863231e4e442e0802d1d6233441158277171d08ae8c7886304b208ac77f808102fe10ba13bc0a103120f8c217402d812e44b443185c12722463c43187f708e62fc440e83e3085e06240c1947725fe02049d685f30bb5002e708812900560b8402e854b092222fc1768019091a11e400583df0daa00b4a76842306da0f92016d121168e2c2c7048b491f56231c46482e10a6622fc18e908f287a45cc5e28a1b152e296401687eb1ece554413b8b24805b18c48908b4d15d62d247d58b470fd614cc732802d04e610844fe8e4705fa0b342928a0d0605002e1768129118e232445f8679001612242b8400b85da1fac1fd864d0a6622fc130887b063a17041bd800b001e02ec0c783f116922d1c1698a7687e311e44c18f470ebe11a4381842d0e764e42169c7eb118e23247048b0b211e2f1444b8a310c6e130c25f83f0801f1ff4560400b863a231c464864d0a6622fc57f8e091646423c1698bc50016003c51e44898cf211e43f5812909123524539864d0a660b4c005800f09710b4e6a48b4b13061db46058f4715fe2c2c3f583fb0c7e0b4c26188a689133d9c137847306e61224693463f88f21fac1fd853315fe35247048b0b1696260c7a38c0b0ebe1db416988a71e8a160455086ff00da108c847831c85a70c9416944b98fd618dc58d8a3f153a09cc84a93a315fe1db43b58b0b1e0a2422246c2ed0252152c299876303722d245a38b4d1f562bac59191a10c5a18d41ef848d0ae2425448f922f178a12e4181448d8e220bb40dc8b471c1225bc21a848c8b831fec27f882e891b2d3457587110ec61ee40fa84731aa1122638983c887db1fdc4348eae86a318f47cf4335a9ee1b520d8c74303610c7e7f2836116da0c720e8c18f0865047e31d8f9c818302b47f240758b7617042df89eb16b23d4a02ec94d129600ac170854b092214cc0608133063e0cbc08f8fe506d20d8418e805d02522324463872103a20cd41ef86d511d22b1c5738b4700ea044c001848916cd0cd62a581290e420d8418e83dd0f7a18fc5b384690ec6198c4c341d182520cbc3308b670a961c841b0831d07ba0da4099894d12960d7c4708663158e2b9c72189a90602046c31f833f0c76078c8018e5b08d24f7c7a382ec823725341ef86d505121a1202ecfe506c20c7414d83dd06ce0da4197813306be152c299845d23b201744af83ed01c2096c1a884b309fa24dc19a89e107be1b5408d863d0b2e1d044cf411b929a1c347c28ab91d1629c48e886e703a2046a08fc31f065e030401582e10a96124445f848d0cc22d9c83681290e4248bc1ef847307ba0d7c331912105da21d43fb886310ce0f0c40e811e8cc725344a58b49168e2af470488e10cb225bc1c3831c891b22fc836854b063e0cbc38680c1245e1b541ef8133129a252c2998129015a2d9c0068ac715ce2d1c06391d10913512c180802514b50c7e060894d00560b842a584910a66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d9c1aa8994866322fc005834528b6124409481e705da1fac46388c90ebe14cc1988a4b06aa50644a3893f0606187c34187c30f96245c210831d02961df49a984ad16ce3f942b883cb086a01e457f8b47291639947bd86c313160f7c28c846d13361cdc41980e90c6a24721a2c6170c0624f2198c49105da1e3c3bf878b28662d9c1ef88b305b73b9421041e78fee2b3c198820903de37dc81c81e707ea20c20f3c287243d0566431848c828b25f40948fe5092214cc0a2846908fe516c5b386171f461f6c5ea808103ea127418e91b1215601e4488887b10f227a457f8b4705da522c7bd85710842262c84a8275079a013476b81cf01c623ba0a2cfe5092205640a28705032a292c2d38209095a1f6c49d84ca832b185c2fe8fa326b505164be8129028a292c30b8fa30faa2f54040831d06b646c403c84a92156244457f83cb10f20bb453384210fd6399419786a707bd05163d58209095a354425587db03e615c41e9861f126604bc1db831d08422b741ef8079028a0bb20accfe502b2065410481e7095a1f6c5b389331329065652581950c2e3e8a0f3c97d0252082425684ab0fb61f641ad83cb07a6187c49d8081063a10845338079065e2b1c35385c107be4f340be92b51f1e0bb20acc1590412060422a41599496185c7d1808102b236048d8863d251a1bfa0a5c00b117e0dcc23980950d02052c0f384131cc210ac0c3834501020d6c16b82db055a292c31e8603086717f437f434588e60dcc0f3842b1cc2104c03f861d094a0bac52590650e72164c1e487d50dfe1a3c80041e7812a02b42398373272218741a28433031a079c80087370c76130c37f84d10b26292a0f3c61d07860f2424f84a109a212e43ed414b917e025409480ad16ce0cd4340800b03ce025405683730296440c43d835d125e0aa20a5d3910c3a0254244831d02520c0c2b883cd0296130c2688f070fb61f540fa86af0d4e1084197804d01da4bd2268c3550682250a261d3910c3a11cc1b988e30792128491f86930fb5052e9c8861d012a02b45b3849107be18b43b8814b06aa542c736848d85da21e43f5848c8297122418e83030ae20f349c8861d012a02b45b3849109861f6c0fa82090942128c0a581311c71130e9c8847306e612e424f8e390a4207bc25fc863159d12e630e8e6d128609ec4318926868b4e4430e844908e60dcc25282eb068a08c435583c9094204c40f787da894b0d5419e8942868b11241758f0704621f6c25088e283cf002c45f80950d0212240568b6708e60dcc18184911cc210ac1a2835b06aa0bac832828f079212940f3900114963c1c6db4345863a11cc256820f0412007c01080dd068912367f98420868b11cc25483db0ae20f2c2568209041e07d40a5848d1286187404082d7085e0d14010826f076e1f2c49f860710c621e417684210fd6388c38783de891b02941b992ed067a0f24217802101ad052e2b88095025211cc1b982ad149624442fb860321560bb414887d510f20f2421081131dca01341ef814b0d4e27a41978dc92475122623983d3088e2b8c254826304b60d541758c6a88531c9439a93d32156251c66888f0884f06343bf82090e0618ec35e44238c2e1ce43ed4413831a1dfc21689550e05104656b8a4a87e306240f943e3810205fc21643538c3e3fda1a8c303065e388421043358016004c2488533117e23d400c8863159e24fc49e81c706b618744ee808103322f1215ec87b06ba0824736948882af3ccc18e407589a22862031ca611692104c208817502e6224c167886513161dd4468405d8bde21ec1ae8cc300ae0aa41a082bc8057218c34c400b8922018c17687eb00162d9c330805d0056055c3de8074864f1e2457793b885a71c3431383fe845f1b54210866507bd055e0058b6702ae1ef436a415780162d9c3308157033f18b43b7415780162d9c01582e10e9e04a424888c71192017403187bd0cc2152c094871105da1fac29983df14ea29e459a8ae515462a944b78b8701961b9c0cf8587045d01d62a5832f0e1a189c17683df0daa193c55b81d915d23e4c93f851f0a4a16da031c00b00232dac5b3400b80560b8445f801100c60c7403a800b04b6463a03ac06306d60c72005c02b00ba1244005832f0022018c18e8075117e0b843fb8863105e13740ab425d9b6a04bc4864157866a53dc1ef86251ea6097455c407585c2152c45f870d231e096c1a84063802200ac17088630fee124402e800b02ae3f9403a832f00c6188c31382b70aa90b3638487030b8e15920e8c37b14963bfc8e981d0856f2cbc3c08b8e80c70b8443187f700ea152c031875f0ec62cbc31d855480c701d4197854b04ba2ae41668b49168e29dc5578895056e0b844318063065d0b3612e8ab905c2218c1978983111e224453c8aa5056e018e79886e500c60c0a03ac32f0a9614cc1ef86d50c4a01d412e8ab915ca0adc7a982d3107a1ed45048983289626042a4888f1f250ade45f870b0e42151212ecdbf14ea223c4c14157a42200ac170801100160cbc02e849104ba31c41ef86d50c4a0b8445f879b063a21a43fb854b0a6620bc26e815702521c8441e82b7156d055e43487f7105e31e49e088f5122246642b3872313061c340ab42b7911e3dd2151c35d0546528a12ec8bf05c20adc3cd831d10d21fdc197854b059a1c841698eb11496) (ReplayFast.packedGroup 6 0x5e6a2d83c8822b0bb434081e70016124445f861f10f222cc4a38355038a0f7c08a91e9124d0456a5a830311ea22fc9a0861f0fd604a446388c90e1614cc2ec8d4b0c022d9c08a848d09ba066439a8f53178a21c43b88ab913e636fc7458a711316124c0639237081a05e20e2c8790c3e251c1aa9341296a015445991e90d5e18220e1c1e7001622fc1ba81c5052a1a041a081c30c3e21e4357894709461f720e1c1c3082615c48f48b6700320a54094843508422f5c8ce8303009a10cc22484591fca0c7403c822b079a27a45a3846d039e262a219c64d0866070c2098bd7233a0c0c1768571084247a45b38019052a04a4385843509220204392849503963b0c18e846701da238c8ed826f157235e4a4541cb8c4e013429983cb07a60c7407691db0ade45fc55c8ac306ca0d8c6bc89f111f63dec0a481cb11dd12562098bd7233a0c0c0948435047a208c24a849f07960f4c18e80ed1c6e476a24fc627010218742098bd7233a193424f8473092e119c3ee8f6f1689127e2b8842117ae4674181804d0c9a122425780ed079a07d48bf449586aa127c24a88e7049a238c23344338386104c8f48295086612241be84a10102119c2e88c0906e620dc24f8c3b0781128614a81c300fe0d6c1888f01128e42ac41b87cd2851104e35b83db10f64d0404383b780ae4284040434180160a5434088bf0fee104a0e2c3750c9a079c00588bf076e12841a086fb0fee2e3c23e8209025e2c4c3ed8df720722cbc30e83f503890d06250837503ce002c45f91e908660d0435b83db06ba04e69a08057027110ce23d849505510d062508375001622fc1a0893d127e185c1aa849f2296292a1a0c8bf001619341ba83b709120df42b891e916ce00642508435286610cc1aa83412832251c73684c30606187c60a8fe501da0f340948361072a01e4524822b168e36c43628bbe88670edc1ba81e7001622fc5258f8b029610ca250c3b706ea10d432681e7001622fc431887b10f215c45eb8421233a0c0c0a5804d1fca10cca2d848906c203b41e68f2114a227bc245cdf30292072c115c57106c23c845278b0f1a92124417687eb0842105c313862b0c521ef436188fb16ce00641154489863a0f4c341956d049a134447344339fca0c0c24882ed0fd615c421a80a50c2e3e8c3ed87d5092e12842518d2d12864c1c389868f0bfa1c1431384171fd60c7220bc0ed079a24721dbc37503ce002c45f868105c2113422e8de111be3f9418e861d0412084424b84a109461f5418188ab128e1abc076947708420abc02b82ed0172122c9be94d70c4e0ae421992ec86eb19340f3800b117e0dd430b8417076e182c3ed8681092e128c6f08e6f1156548c2fe85d6882f22fc00581e706ea028c20b8d4b16ce0f7c0e1845505da00642468489052a1a02246c617215624f41ae835b0c02020439285d10ee204546f184208913189443c84211cca4e3457f872527224ec47f29023063911560058617117e2444322893d10c61a0220bc4910d9e1fac25f82ec86eb19340f3800b092222fca2d82a50fc21b3c3f582ed06ea104e0e18863231e15ac739437590c60edc56782090fb21af436694191cb624cc080837509924eb2152c3df08261894152441387be079c0058491117e0cbc8f48b670826115422e868304aa4ec422c8681082e1d14896850708421f6c1768bd1041219d477294bf0e05115619784131fca22fc00583df23d22d9c18e84550e8e4d9434094550661115618e832f08263f9445f800b03ce0f7c8f48b6724f2115460a86810662218c7fa918f103a534c1888cf504c9115692d943a8827079c005939108921d14982814a86630064176800b0d0204a4360807908422bfc73242a5801647a432683df03ce002c45f8b67054a0c7422e868327621a04094833506620ede3ed860b09463fda198cb6709221c942e887711fea05647368df112790a965b383df086a079c0058491117e0a947f29391089a1a040948087066a15c41988303029603b41e6870b0e4a17447998771158605646f689af106d0cc630e887504223b2417687db08424e3439242a586fa0f7c21a945b03ce002c45f83fb06c22c8455c8a49054a1a04198830304220f74a0c935306b6292c2338123139a07ca198d0a71e4221ec2b842a58c9a10d46f0861d0e961f6c3ea82110d9a0c0c790857083cf002c45f81e70d020a944be8fcf0f8a1f0c322835b27a90b76a2d84ac854b37843a5897483cf002c77d800b23d2002c09481e710f2218c176887b0ae20cc4152873716ce11ec1aa9419060610843af88bf05ba134434187c3063a0f341db42dd8252079c43c886305da21ec2b88331054a002c39b8b67084211ec1aa9419060601343af88bf049a0c741e683b70e161f1425681c305ba0cbc3aa80ed0c4e1964a1d8ac306e6500216ec7c508f618e49b2931115be153416e43b7863a0cd418184910fd6231c464800b0a66052c7f2843b00f20d845338aff13420cbc7bd86c30d4e18e4289899b1db21a840cc922a854b2d9c19a8421001611ec1aa94190606013405080a509221fac3af88bf07be1b647328de3054a133c57f832f0c0e044c32384d102960f1c7f283d300f20c72198c4910842002c76e8f0716ce0f7c1988a4b1dca1ce2198cee50efd079e0058491117e079c176834528b60cc447a88f7127e)) (q (ReplayFast.packedGroup 6 0xd467838b08869f260c77187b486831c5c211430786ba0c1c00242ff85fe3d0a19ac2430bc90cc69568e4d1c122ac43a8896d1366423c317806d07162a04278881a862339347048444841739ec105844b095508161029009024a0c5491181f2860f118435c42f78b4222d216ec5930dfd0a9e3fb8eb0854b08ac31e825b8b42079e39c86fe839f112422593d682bb11840ae401b9102025c029801a8397334421640f18d4e03c20e2c921155505ce38c8173029e195a0e1c3cd1e820c720bcc6230c4e1bfa0afd51524060f0a0acc5130a3a1a74357842082af3994210414b831e1c0a0a2d2b507bd047622b8fe4822b1dc4286406380fe01ec3aa4039865e1ccc3138fcf0e161bec21086910a2200e4080811525fa018c1818a4b28ee195c1a78abf128624fc548860710de46a42b8411592a2535c4bb828d062254aa031c12f0df61084197870b25fa088c35283030f9a144c32b8abf15220b242b883591d7d00e601188010a76535c26d402b865e2d245a38abd14ee408c32c835f063a03842318038803f1fdc4318b8e8017002c45f81e7003e0cbc015874726ca1a04094835b00c6506408e8145022a47a419a8b66828b1b043a4874517aa1d1c78086a70d3e035c111922b097e2ffa08ac11d0016007c197802b26ca0d6c3a386810e92191c24888bf07be18b48f48b670ee2056408a8311054a1f846b4411d8016007c197802b26ca1d1c34086c10842191c0f38491117e352c30b845516ce46c4176860101e2035e3a287490e8e3c04a364063803e0cbc005802b0e8e1a0436084210e921d145ea831d092204a4463936506b60bc43238533117e11a423f847328b62d9c7f2845521560cd403c843b06c20bb443d8aff00c61fac4d08571107e425447d8a770eee18d4477402b803e0cbc0f3800b117e4834181814b0056035c23d945b092e127430b8f8912861a0447a85fd0f06051206bc00b003e0cbc45f925b01ad03c677283de81af002c0158209003e0cbc0f39279117e1a0425f80d70d4e372c3ea92a50c2e150206bc0d7092222fc00586810056082425f82ed0fd6007c19781e7241a052c7f283df01e2292c8f4835516ce12a419883d3063903c61ef80d7092222fc00586810056082425f82ed0fd6007c19781e7241a052c7f280a51a962d9c198831d07a621f42538c6911ce096c60883c681af124445f800b0d0200ac10484bf05da1fac00f832f03ce49e421084a301ae1f544a186a707be0a946a585fd16ce3b9423c86fe81af124445f800b0d0200ac10484bf05da1fac00f832f03ce49e430b87d3054a4a942a08dca8057007c19781e7001648340a59279092222fc3ed87d911be1a0c30b86a70d0204a4a2d91e916ce0cd401582a50fd60bb44318ff5231e2074a698cf507e900ae3ed861728b618749068303095a0d540a2401f83ce002c45f864d0386007c4be812900561f6c341861d0c2e0c74a2d84ad09560d6c1aa83cb07ba0204525830302961af47f2812f14ce06040f9402b838622fc005801f12fa1a0432681e7041e0824108830302963f9425f802b08fe11eca2d849d09360aa430b894310f621e43ea85fd074205e418e836b074a04745ea402b8422083c326802b063a0f4c1b58683094e0e945ea825b18d21224948860b2a8245343c4402b89220bb43f582110606083c0fa897d0252193403c843b13d200ac3ea80d70ae237cc21081c507be189420b40d788261b32015c2110606083c0fa861f0c3a10840408df306b650342b8401f838619340f3800b092222fc385802b0e663f3c3a6862706b604540ab81f5041208443e88303060e51dc0af84a907960f6c1e98571063a03b41a8887905c20924078835f06c23f945958ef9003e008416b829101ae2bb20afc20928ee0bb43f58211060611cc7f2815f22860c720afc62705ed055e005802b1f9e0d6c39986270e16070c24884ad1eca12c4239945b063a0f747f2845506060bb407687eb164243ca08ac94721561f4416e402b8e16070c32681e7001622fc3408129022a1154431802b159e516c5b382091aa212b4255835b07960f741e9822b06060c740ab83df0ee23ccc5338ab91fca29c41b9815e82af082443186fb025e2cbc81c8ef307ea20da08ac1290d02070c0f3800b117e0454210815723d2073c0e5894705521f444c641cb839e2d9c385864d068e0d741ad8bd70456467418181cb063a0f4c17782a6839f2d9c385887b17ae467418181cf068e0d6c11581cb063a0f4c1b583a504b60a9ea6b85428397189c2b88421009a124417687eb025203b41e681791fca11cc8ed917f15722afc0fa8a751c4a12ac15383850395073e43d857108422f5c8ce8303009a1934176870b0922033c07683cd02f23f9423984ad03ea1f3c1a8814d0c462d6c4f641798ae20f340768421009a04a403c843b13d2122a067c31d07a60dac7b283a504b631a43e780ce82af124417687eb0e160f7c0e78179068223d44988e6515fe37240ab847f08e62d9c7f28ee500f21c9439a8bd50639055ea0c84a906060f4c0ab4341931e46c45b38ee504571c9439a8080839f187430b87d128b612b41ad89330102263c39a8ee516cd05e617683df0a3e189424887eb0e16251c49e835d06aa23d47328d2315fe2c141af8dc915463d4c34384dd022620dc47381791a962d9c2468ee50e69) (ReplayFast.packedGroup 6 0x1fdca3b83ed2332057433e403f90f6236c4728cc301160efa01ace11009600fc4c98035001612442a5832f05c20c1c210869121862be46ec8d3b0e4500fe3de803f006a093c13e82eb11da0d744438e6f1bc203240d8897885d70d744438e6f1bc21b8c154897d28660d0c9b840c9807e093c13e8e5f006a0c74197854b06060b4c17580c884fb0d744438e6f04f9093e01a8391007e012c127863b07b60bac20a81e30d3e1a7495c86ff0e121d0c983451d9cbe14cc170831d08420cbc348800b09220c0c176801921863124076932d15e22be431586290a3a35e46ad8dd91ece228444f91e1043a16cc54f424f809600fc72f82e1063a1084197800b049e0c0a01ac673006a2d9a339c03f16620052226c44d051d0efe1ae892b055249bc1a1861d1bc223c460a4015802a1242086c20908fa12ba01fce11077e21bc1ae8673007e043429a8e6f29ae378433e9477128a4c04938467d9a522e0c368467390de19961ae86448cc71c8c476800503623b6a1dfc35d10de0efc322465199a212b2322c3db0ece36a2175c3db089a11cc59583731d7202e477c904b22e20baa31fd29118190f9e3f983e68c6f0c043da87b9130201a44ae4417a8b6057a0f4c7f9082e16840f4433f867e239c801440f881e1846a2d86c6881f1ffc55a94db081e527a304c1c714d517f6070881087ef189c38683f68bef168c38445e58ee200c4491898a8bc7189c84c4451a66e11422dbca01114116a62598042817f372405f8eed12b512d628684b512b1169e4838adc8b171c7c6b040bf8c4e372405f411f8c76047c00f81010f0204bc70940bf955e196405f92368b0f28bc73381b08aef38cc5bc43af9c9a372455883af103515ce1b2802f075e20622b4c8011b45159e3bf8a0a8acb218c3fb8beb1fe915660c6877f0e0515563ba85e30dc9076e0ed8a2884f318ec39b869c843f087c13c45538c7634222a2ce4d1b922ac41d78d748a231dfc52544cf830a1c0a265c2e701e9052e31e814a89930d8c545443986c2271c4fb8a35087221ca261c16d109d12e60499148891342144cf44859a4e200c693884d10021214243812d27c21a92230c59b0406115e244818d1b81102e0c3840b0cea19b408283ea836b11e40df81b5081619d2207ce9b17e5102e1018e010e05100e3da87610ec632d20f3c59d03cd020e31c8193010609fc355439d8b2e026a1b7c26f274615ea1afc0191faa0bb219ec2110d7e134a18cc4730422506435f923d09a60d6c3ab93248567054c5b09418852b0a3435541c38d5218e491085051102154c73d92330ab2020420182b3181100e6446800b008605e4168803915fd05e684a8042819f253420586e6812b0cbc313888d001614cc5398a7726522c3c56a846d1142184438c880e80732c2c087402b876a1082010c88d00161c2c3998747065e189c01082ed00560b8401c886d08421a4478c841e80732234015802105da00e47e788ed174d00e67e788ed0e8e1d2c399870b0f86187c30b84a70b5200e41ef402b80420bb47e788ed0e961fdc4318d9c804320e400ac2ed11ee223400587eb0a6612e418180150842008438587330e8e1d2c7e78295065e0d6c31383b505c2115c7f2802b073a4e3458683df14ee0d8406740218e5a00841af8095000a23ac230820f02f20c747b2868307a60d547d190eb1e0e081a0bcc361023902567a08095063a03261b08fe480433bec21082e111ee223400587eb004238441978691201a4c6c86183df15e21cdc6ad946302f1008621082e111ee223400587eb1a4629041ef84dd0d2218e4a49401585da0084446800b09720c0c00a8edb000900561df85711e8225f404a8efb03860c7421a8fe5002a0b82010c2ed09720efc02a85710c3e23dc4bf888d00161fac299870b0e661d1c7e782950c8a1d3419782f106b623b4a1986271df60b8406487cf0042249c18c8343067a0c5c11e8d7315e236fc6bc8d5b14ea3dec84a889f021e1e9c1af84bd06de3be47f2402185c20cbc31388f7111a002c3f585330bb218042bb84dd1dd6430c52084b300422bc46df8d791ab6539484a810f06de2cac7f240c9865e189c30f888d001614cc25684692942292c9f986af07be11cc3b88fe513164ca41b48367168e03245a8840e897312e4210865102a512e63f584c31bc23844197821111ee19444be84b91272185c2b944b98fb612e43ef44c39c220cbc10888eb0c3a1d2c91f88df1e82461404a86b30ebe0c742108fe5298e0f7a25cc75f0d66378c1ef43c18b421bfa0d1c02306f611cc14683c103460f22253c00b09221084170832f0d224f7420f44a18046029446e82ea8583002c2488b6705da006482b87eb29163dec70c889f021e1db419184bd0581127e009854b05c21244a5692ca89371fe440392c8874f1c5c8318794840f020487183a70742081a24bc72504564ec41ad88d9043212c224ac8a5114223f42c542bb85720aec443805686e30dc49cf809a8927166c45d448d8e2e5142245c0b51a1912260c3846321be063a231c5a3100a22d222ac8cd0496205a222c9b319fe3d8a219c8031f2d105e16f94d919a21be437744138b4233421a8c6b306a10d5e1ab844905be4b821e1c5a103d24a3c152438ba1c21ffc17a88b50b42168c2cd8cd114960dd69c880f485ef1ffc48d82f686b322d48d5859b0101))) (q (q (ReplayFast.packedGroup 6 0x27a457f814d045a0142025c0050a8e1f8c0948533156229d44f48aff168e2bc45248e1900e6530c43889bb12124904025830301da3ebc0a6824900a10bae221872b05d61962145c005063a0b84094828b06ef23341a1c441049629a2145c2e105da1f8c18e828b05550d065a988ac851700141b28363129a04a4025830301da0a2c01783399e7a1cac792428b8516196a183c4430e5603bc2b742eb95862af46f68b3b0736204c4b842ab800a0f7c3128b6705da1f8c09485331d2209f45638aff168e009403988d10556193c53a8b3b15e21d4479e94c310c90aae31287e30a660d8c1b289bf00861a1c09b84e714b6092426c8e2885173cac55f88bf1a7a4d0440c82490ae109f67268dc91c124d1c55887511e7a15ca117c1271bfa1e9210bc06d10ca2ab448f860f09c214642a7415d917e10d422b8e60829f061c849845682331abc30f94b10fbe283c783408b86ba0f6c08682bb1b820a0c2798942807b001401e8129063a0cbc0458661290e0aac10b87170c4e002c7f2869108763d244b8408b807a022c0a7876710d5022e197831d05c200f404581190d2200142108907111a0f7c3128b67025214cca3f857104920574070865b0f462ae455f8ac3117e23344658e8b14e234f46f6822f0a3635d475d87170ee2252c3f486e70dca0e6490c868a82bb51fc5eb89070c4a08441ee935302c2044c0918a4b02ba195c55c8abf1d1634f401891ef117e08ba0aec70b06810466002808b07be2d9c19782e1025208ec13587170365022e19783df0c4a0c74170803d00161b3c0ae827d08420464045427d800a04a40a9827d0e163f9421d826d96421cba0aec6cf00160cbc1ef862516ce0c74170803d02ba1a441d78b4704da15c41f082870f2613548958ae084db001421086cf00160cbc31282e1025209245c9808b070e29a20aec15d000a04a41ef86250ae209b47f2827d82a60f7443a847310ee2262136cb2114922eaa10bc90f290e21b4364861f042e251449e8edd061e3bd43ea426b920e1ffc11d8c3121ad093e39b863b25f908be17b84630a7e04047c8822e8477241c3ff886d21ae2274297828d020208be31e8d3083ff1cdc31d869e82bb0f841bb414f8d4621b48f994770515027e3858152807b00f404f832f0606053c002822508420c74170812928fe05742b88fe5079a3c341b0843b12923e820a7c00b06060cbc18e809f029e0f340d8c0c90ae1053e37d831d01da001409483a7029e1a5a0bec7370aa5057648387ff28fe4dec8d594d704da0a3411d414f8e6e18ec242411d8896194204fc00502520b8418e832f06062d9c1ef80ed0c4a03242b8809f079a2e4c3ff89070842219c86b886d0c3e516c289852f113a4cac49e828d12e6424c022817d041207cc3af8f710efd03261ae83db021a1e4a04fc0050d9e124419783df0c4a0c0c07682e1025214cc02a8571079a2e4c210886d0c3e03244a2893d06b60d5477a88f3013e174c1238fe52856144c1b984731496177c06240c9907223d4a3b847d041203243bf86bd18ea08aa064c0ed079a18945c982490ee2476c38b8ab9136a3a346ad836306ca447c6af40c5831a109c5cb822a802b21b41ae828708be0f6c4ff810d10a609aa002c0151df600548a18e11002a2cc40024021843212b2002c2e10d9e198c248800b065e0c740028571002a189c0648b67004203141e6830302a6108485e811987063cba064d1e9002903162488627000a15c400a8021023a027e124836116422bc45248d751f5e10840a98302812b334452582090955012e1ee82b0807302542484015802a0dac1e980390b0e28bc6c284650baa1d4a01cc45d28ce43ac58f40159c22005447285650a960054331832f0e1a00e41ef862d063a23948368fe506c2012c248800505da1fac11782d3156e21e418184dd07ba2ff441740399c22152c00a86630f7a2d9c3b1831d11ca41b47f283610096124401c809585da00643f58094809700146ca913f13f6378201cc8e50ac900d643f804d148e45a200ac0050ae2012c18e82e100161b3c01a8b670f7a11fc76683df1c2a00541768af102c500d62a586630ec600d401c8fe5165648bc708816d06060cbc6c1870d029d00e63b1804b001600142b8836100723844197870d0c4e0b4c375830280730d8424882ed0032058c5788dbf1af2356c53a898b29ca1e9c31a863308da00e201ac6630096152c1ef80351fca2cac1b98e1102da0cbc226870d07ba394418181ff15a900d633183df0c5a152c3b1804b09220d848118b210f3e2b1c55c8aa51c220cbc04a80350e1a0b4c13888ff11fa039c728817514b500d61ef862d0a9645f4197401588fe264430186610cf218b43eb83bd164207ac19c8fe4800b001477d800511ca21ec937835d018a39bc2944005802a00148f48b66802b001401a835d07b62d9c766847f20f21f5a002ce11065e012c36782e106ba0a4c1ed800505da15eca51809f0ac61e4c011847d26fa12a2002c3db006a0f7c312804b0922002c1ae883911ee4c6c00a84210daa221c7378de11d7a12c4234847328b64ca47f290ab06c2001492b831c81170b841978691116100fe3b88118806b0d743de89e3006a239443d88db24de00fc062899301160baa062c8e50c42173489c408b8f7a278c01a803f10f6239400794d724de0d748558cc3018a) (ReplayFast.packedGroup 6 0x187c5d3936482bb185c065c20f0239023e145804880ef0f7410886bf26a6108c0888a4a80d321b435d81532a6e0154a3b830b2086019e1aa8a4a80a3062c0f9404f8882092c56c403d800a04a4197803d0a961c8418e8533009e25fc33094870ed2189c00584910d9e3f9421d8971166a36c453887bd0daa032c40789cb0dce179c9bc8175065a11c2027c005009e04a4197803d0a961c8418e82e10a662d9c02882ed0fc6023c2108691157607d49428069119a232c315862900ee0a4c0ae830307a248bc52b8fe50b6a019c59d415d800a1f8c2ae81290e4203b48f08ab9157e37246df8d791a7a2b9c0398d751e4e090c021408f80a20bb401e8b67009e152c197831d05c201a4047899304d5023e00286790a8e0b8417687e316ce0f2c0948721063a0c0c1e6857106ba057416983ff0c76023c10d80050c5218ac18187e302521c8429980790bd62b9c57f8b47047a090c7938301057626ac021826f150a240c0a6c5271091023e00281290e421bcc59d8b3d166a3eac5878dbf058101a600287e30252152c39085330daa0f7c31285f11d22449c4c3944b0fce29aa028c32f05c200f4028869105f10146002804f007a2d9c1e58129065e152c390831d05c20a2c2b883cd060608ec90886f31fca2cec71c8e8f1351013e0028129065e00f42a58721063a0b84027842100a21984a43814d0c4e1b3c176901d054215c2028c03d065e013c210831d05c20ce417682ab000a04a42a58abb119a1f8c5b395690e4214cc03b806900a233ec15288650606269c91782431cb23f92034c08f00d20c0a19cc03d065e013c34882e105f300145b3854b084204a418e853316ca0f7c03b804987b6012203bcb670a9615c490880771fca0bae9178302809f0cbc01e804e84d748bc9088fe4809f0014094854b0e420c74170826b05da1f8c0278005290e030400581290ed23f9421d897116761ef4327404f863a09ac02742a5800a04a42a58721026603b4287843508763f94239827d857e39820aec00507b60d7444381290e420c74170894d06c20d8c1b28fe502ba410432b934f060600bc02982f12575057655c8abd0c922cec379896f02ba25aa027c0050a6604a4170854b0a8e0bb45b3804f0ae20f6c3f187210556264c18180ed00d2014428783ff054a10ec311821b9fca349c239880505f501a600283db0fc604a4390894d06c20d8c1b2827d1fca2b9c57f8b4708e60c0479380730b520bea027c7e30e425314124956900d201441a4887310e2289c5738aff168e26f45218aa9249e0c048b4821b121207e40274069929a0d8c1b28069005e2bf2135c0050252152c390831d05c209aca43937500163f9421d897116760a2c5268bab0ae109ae18e826b051615c2152c0050252152c39082e100161244367849f05b24c3c31582f885170f6c145426b85c209240028b670a8e04a42a5872105c214cc11d800b0d9e1bcc59d8b35167e2bd455e8a4d1b7e2bac40d84e709de1c8413583970ca64c3a135c94d09923cc49a78a0515564e5410d423b844a08ec1ef81b304d501260248057050e1a343c942a190de243c1ae85cf128a17d44c7428b88be20042b1422d920e0e2a10bc211233a4d4c3d28bd6811f0d849178fe481170d744ff83db021a0aec141827f25da3c1ca6b9348809711cc9a089ff06ba0f6c77e8877021a1424976403d800a0b8401e82ed0fc60cbc18e804b08421a44045814d16ce023c1e592850c46189431383df0e6e4bf418183cd0ae214741ae810d0bc2370410b88d911ae0a94a2d9388842f1cdc4a18463025a1c3a0a6c00502521984a4386270e2e002c1da408f800a0bb43f181290a661eac5b382170c5618a4047822d04862484145824b029a1ca4439428b88861cac5aa422d96fe35d2047c0050f5614cc0948b67042e189c31283df0e6e188c0768303011e44f210bc7e30a8a33ec1838a751482485c5468aff0e522bc446680e718fe35d4121821681171f8c19781f501162d9ca4380c083eb25341c083831bad022e3f1832f129a151457f8c7f151a0d847f281f517263cbc6eb8571117e002c11e847318ee022a0fac00506ca0d8c4a687e3065e04a429987ab01de0e241c3901915661ca459d8751042d012e00282e1007a0bb43f1832f063a04a40258661290e1c5c00580c1015a3f9421d82b512e203b459d83031c82193a060c00506c20302025c03d05da0cbc18e82e116ce012c1e581f5045a188c312862707be1abc111827903fe14b4298812d149611ec0ee422d800a1f8c18e812914ea2bc422a822c84e711cc7f2422d800a04a419787e314ea2ae42dc8af115622bfc5138547063a08b432c870b07961f8c0a98303079a15c4443934113fe0d7445f88f5102e417c963422d8fc614cc07780ed01ce0e3c43888191376290c52b802f009e0f44a72827306960a820fac2ed000a0dfc1c1838106ca0d8c4a687e3065e04a46eb81f5005e233478d8a1083eb00144a68383067204a2025c03d00960cba034c363129a01a479e872b01de0bac1a0404b96ce0bb418e82e105560a2c025414d8c56269c01788650cbe374ca61404b800a0c740948377000a04a418e804b00a3110c39580ef0a1d012e00286af0cf2187c2a387e3025214cc02586270c5618a439b94b1296a1f74385830303ea114c076887110e626ec5428921268e)) (q (ReplayFast.packedGroup 6 0x754248841b0a66423c4328a9720c2109c21a86cf130e260c234881f038e023c1b98e61034615c4215818f292e0b142598af11ab612520eac88d03aa2cd46df8987028e11a40c982df0e2218b422b409390720b840948533117e002c460822d0ffe241c388862d116a16043728ad5155e2a947478b47167e512c4c1908f04262c5c7d2890480db0c7409485330c9a0bb404983fb00da0a04248801922423a7c5a384791c120baa140c3fb03aa2cd46df8987028e11a40c982df0e220a020eac96b20c21c2c1cd406d87f604a4299800b03aa2cd46df8987028e11a40c9806d05be1c9c140c62d0c910756094800b0a66423c10988cb119a0fec326847300da2d2474781af0e222e1c0ea896e835f11e41c8406d9196233443288c107f6302ca25814711a2064c92082df0f3a01b2049c31d02523f9404988c1035d08660948079168e08644c3417186e653544979202812302440fc88a90f7501b610987630e22232c4668c0b289622a4036890915ca358a031cae91692302ca2582f2809f152c170803d02e20bb4027800b0922114418e82e10252018c11dcb3b15ea525c114c08f0ae1018e170831d0252106c299803d136636b4847906110fe1c2c5238063165a2bec4db823b0842023c917857104520c0a031c639047a09242b8886f05a60a8c142828103c61c0c37f814b031a4b7a027c03d05c205c41768b670a960c74094822508a60674388876300c641849e88b3b166a2d1c0278af508420bb4483888d025214cc4c384571292205c22a8249033215c48498c7888af29c44eb81d30dcd115657a8f63102e2054439824309c2271c2648a7680c7152c0948711120e08943ff82e1117e018c05a88b50ae216041248e61086a0e4c4b7894d2449114e01e82e102e20bb4228cfe5044f023c003406386ba21bc1134005800a018a226c0050eb110ce0028754815b00140564427800a1b4a004c0050011109600286b0882700149c443ff800a10921f7c0052a71065e002819687db001474b43e1800a2e521dfc00519c904a60028128877b001463343af800a30d21d4c00519450e9e0028cb2871f00143ae4385800a119a1bbc00511e50cd60028c4e8653001463e4171800a18e45b3854b063a04a429988390fc605c400584910032106c0d782eb16762cf459a8af51f562c3c6df90c7102e357c0878073066a260a175ce9f08361f8c4d98dad211e1c2c43f8871147207dc3af876b0eda1bfc484858122be357c1948d65161907de82b93a3168e2c7485941af8fc60d8403c843b200a2bfc5a38a691c323d9c0398e430486287a0b8c00516ce1f8c31c854b063a04a4326888d01260fec0ce8763035e4f448308e9f168e2cec59a8b411202240c4c38af5009e205c40a824305d605c40fb42eb800a04a48308b3514e214cc2d884e52982195431a81d3008507de00281290a6621cc4e38388835f00142a58b670ec60fec44687e3025214cc1bb8b3b166a2d047d58dbf1c3201cc4c3806d02e329ac002812908861c440fb8171035e03a4175406d8ec636fc4c38a7111962334388806d04262a8448481d3071e19221bbc005025222fc2a58711107225bc21a847306e648bc73090550856412c1728d5105220f24a03812d1b82258452541d5912e27e443987630fc607545738aff168e386403982f3930e22a4421890883ab29fc3f18e4d03aa468455884f11ab2271a0eacaaf1ca639340ea8387070a2a3c94e419d8c720b7c0a78cd10c820dda049c0050fc60c7409485331fca0d8403c843b15fe2d1c70c80731c862354049890913b628e41d383a912da1a5c5348b3b166a0bcc53b8db124ba06746a243a988760d844668213211e1c9c59a850f072636c40ce85e8874f0014094831d1fca10ec29983a7042625b434b8a691676038c1258af50981084e4668212874f10ec1b0872701d2143a196d34127420cb210cc469077100760fa86a70c72088c6e082f5043207d43538639044624d418a801d055d0e6e23c814f05be104c101438b8c8e1a9c19c87370fb21f549069279041e185c74085411ea219da16fc38b029e4e44377842d05be0dec04085a30e7e080a163c243058d0e460a7838b26490e3e31987110b1a1ba21c5c73b11ae11821c4c7110c910e0e3af87088703053c216833b19a2078c1bbc5a10e110d464a182ad0c3a0b949c88e0c83eb1a9c8498749041e112c0fa87d885f31a9c1b9892f05f10d2e2f7833d27210d2601e811906ba0f6c1d4834105764ae411e8b29269635ca1a0c6a71b961f1c78343398d4e09e208cc11927424d02196c6bb13fe54dc6e043159b8224f449f861700cd0c3e3af9278860318b431786310c8e24dc93c840d1cf9086608c93650e8a23641ad8301043252246e043018c3e513c08c4121a96a054c159936528b623649ac40698d7621b430f806903164d9418a830f128a51dc104812085f33c1c6e542a18d4e0a82169c86f0b563fa429a8d9f07de1ea40f1422d917e08b400942c7870a296455842ab8faa48343ec853b0c3a083c285922b0ced0a9616388b4854321bc321890710521efc21993e11e0e4ce434f4227917e004c4108907292a089c751428b9d1636fc316877124be38f4012944b097109ae43788bf0026241c94a40f581ea292a11dc5ab1b3e1aa4228421b84222b5c1a841f5aa763c1a0c5c86d00d2) (q (ReplayFast.packedGroup 6 0x1fec247818f1672099422484308297052c4128d26829748bc23983730c72349c2a683050ff61c4c0a5876515da416c0f1419f803a18e45f34147828e11a447a91ab016a099456f90e506f6112c216418b8ff2234c7be89e683073c4443240df86e611cc1ed887b0416003c2e08193248603ec45780df105e060c283869a82df21ec3fc88d304a2003c2e085070d36060c99240b986e611cc1ed887b0c7248bc17d8eb9017239542e090911cf6112c6a8904b085d013e7a3905703b63d9a00ec01d23d2013a0b1d2ed0069012e1b986bb009505762ac814f04b6160a079c47304220cf41ee8a6e814f0be423981710a6e0ee2035c42f027a3b62010c03d0696191c23c855906ba01ac23983db0952029c6aa80210575029e1b98559050609fc525833703ce063a035c03d033e0e2a01ac35d07b6516ca0c82bb078e12a4086802182624df200ecb67003a0f7c010803d0c9a0c74299804f0f560b84094849115062d1c00583430d9e00d43b8862d014e497ca25801911fa03cc04785710492525c5348f8115e2110c1b1836514e22d444e74035809e00f4326831d0a661eac170812909222a0c5a38aff00160d0c3678647006a01ac7f2808f0ae20924a4b8a6915e234f421a8d5b167a36b40d685b321d2229209dc4731f7101ae18e8129087603cc534875f049249e40248570806b1244176835f20ae0c3c2104021803a2d9c44683df009e0c741708129007a008401a877100d603cc7f2813b0ae201a45eb824914d210d4210883907be11cc1b983191cc20c0c800804d05160f245128ec08277241c1ae886f18f225140ae909281e70c74094843b075601640d8406b920e1ffc1ef82e1025214cc45f826b031615c4124822d1fca438445a82ad23fe0d1c4838839111a33bc137829f0516289201ac04f063a0b84094803d00d63f9421d81f5120e1ffc1708129117e09ac45b8571058a2eac02c8a491b624de2010c04f111a0f7c18e82e1025200f417687e3004200d47f2806b0ee218b4079871b12d6539c59d85b1297103ce1ef803d009e0b8418e888d05da008401a8fe500d618b409483430fc614cc07985710492058c5348af1088636fc6bc8e8b14ea21cc0538b6300e613245358523264503ce1ef803d009e0b8418e888d05da008401a8fe500d61dc41ae81a12126083c225901280d7191c1cd403582520d0c3f1853306c201e421d8bf715fe2d1c5348b3b166a5544039824315ea29dc6d88301102a18bc318842109d6248451a816f2aa5008617082ed0fc622341ef804f063a04a401e88bf119a232c01a87710c5a01ac09d81a10ae209240108a7907262a9421a856d0dcd00862b8824907be18b43b881290a660d8c1b28473004203cc26488730886423459d8b35149a2acc5388b8b1a7100869b2835b089200820d0c3df0c5a0b843f1804f06ba4d042108ff311ea11cc1a8413b87be18b43b881291196233445f82ed0fc614cc38589690e3a084c4398a1d027615c412480f309923f4c4a740f38ae20bb41ef85330966148c079842117ae3aec18c8af1138a0c0a079c6bb24f2187c079953702a643441078dc100aa20249ad413b87be18b43b887e305264d0421086950a3e3fcc195821f1f2501ae31687710fc60c7409485331fca0a8c1b08d6f0e3a4aa4480899a806b04a417088cb119a1f8c02787ab063a00f4326864707363f941b0807915fe2d1caa8807300d615c41248bab00b239645248987006a29d433d884480d70b84094831d007a013c323839b1fca01e457f8b4700e61f8caa88a8d1196233445f87ab0c9a0d749a084211faa147c47a88451286181c01a93511cb100d6094831d1fca10ec1b08533027601ac0d08a491b6229d492e85c50c5e18c410e846d008500765b3801d007a193418e8533009e1eac170812909222a0c513800b068618e40ce8785033e08a47f2808f0ae201a41249497084229a469e843508862cf410d8dad06061c6c01a4229863a0b84094843b03eb29a41248228833f00f435386470e6e05f413c82ab03fd0676326831d0a661eac094849115062d1c57f86a705da3dec82b8513261100765b3801d007a013c353831d05c206740cf8fe503ea08ec3ff8907058d08ee170823b033f223431c81290a6610ec0cf8a6905da09241508570833f1f8c1b0807908762fdc57f8b4714d22cec59a8e1900e6092c1218af514ee36c40cf91df0509007601e804f0d4e18e418e82e1025214cc45f819d003a0a843ff89070ae208b47f282c7a1c202d48d58f07055a39849b284a30fb108b612480791cb201645138b470e3a261c4c28e4504261ddc7c38908803b00f4027812905c2067446588cd111a0c7417687e3045a0074151c31d025214cc7f285b506c2396459d8b35048629dc6d882858c6610e2116c2e105da04a446588cd0a661c74109822d047700747f2422d8fc601e457f8b471c3201cc4cd8b6f1211067635386390c8e1cdc0ce87d90e062ecc34f419f86c24c3c4e389251949013e2a58129009e1984388831d290e002c36780c1033e4c3a036c7511366423c438404f809e0f7c36a8b670a960c741708129007a01b441c82271fca024c0ea84910476068e170831d025200f41ef883901260754248841b0d9e14cc21389b3211e21940d18b49168e2bd41638b2c834704a417089b3063a00f41ef88390126) (ReplayFast.packedGroup 6 0x43c34382c5022604ec059844927220e84115861d0fa90656197857102ee0f7c31280f509221fac005880b0a8e187c43c81d3060601540ca8ac715fe061c2bc85130355061e28184f927224c9409d818713aa063a0d5c47306e62dda0cac6250fd637245858b231c523ccc44f836306ca16f425b895882ef03d40058491065e1cdc31d813d0356108418180ed009a05dc4f48aff02923d9c089826f15d905de07687eb1b92394c585810f113e0b142c086ff0e161cd411586591cf626c44a68194809f1fac0bb8aff168e31fc02741779c122c2c4b5889f0e1617b20b0c61f02ed02ce239821107ba36bc9a9816109560a440df80b283a752d410881530e721dfc115834d149503d63fc88d3029e0f0c66880f5109e370431e85590e4a07a4115411d810e21ec08e93910e6a39ec21441ab8e6e084486686b30fb2187430b822b2722334491c409f96ce01dc016801d025214cc18e82ed065e3f941b08079158e2bfc5a3809f084206ac1ef86250a3e146c18381d30922002c00c87eb1c8e16dc53a832305962ae426b84e910e1072e43d835d0395074e00e88d30ff20c74197809f025201e45a381d3130a23d466188b7116a2ce4a77883483a701642b8887b06ba0f6c0e5c10d007506ae197863b0e6e007418e8fe5013e04a421d836125fa0c0c07686970a1e22fc0d5800a813f04a421d836105da04f40dc83df0922002c31287eb0c9e247459d80ed12e2027c18141b990f2187c3fc88d3007620c4104877f08fa4c4411587da83571c2c0bd4195847a3eba09ec737296204f439a8e7a82f718ec39b825b0dfe4ae42d186a5025e402c096413d8e6e52c41a9835b045501de0168647003a1b0423c838b00ee3f94094831d16ce0bb421083df00f2147c5468aff03563dec24888d304b605ec46987f90ae21b04210864708f20c0c16484dd0cea20d409e8b390ace1c0a03bc647073604743608bd7032a191c23c855914960d54065807708e60dcc73d81b90c3a141c2528ffd0ce906e69c8808105ae24a20cac64708f2185c39c8fa30dfe39ec2c9819482f71afc90687f50ce21dfc80580fa823b0d74043939102f639ec1078423023906ae1ae887b010e191c36083db02ae084410783b682af108ca2d84ae8077234c18a402d805a055c19786270a962d9c3b181290e220c7401d801d035606e4248800b03964b2c74f93d129820d8c1b28b3511fa23fc5a38589008629c44c381d3246d06ae016854b007649240d541cb8c4e1d8c094849100163a7c246889b298106ae09487110355055e016801d0076152c5b3876302521c440a58007037212440058e9f27a223f447f8ae7168e261c0ab83df141229aa0abc609003d00b6094854b005a0cbc3908b67063a007401d88630fee072c0038fe50372055c00583df0daa4b2c312907716762cd459f8abd1d1e36fc575867f1e660094a258d4f0c6d072e094854b065e1c8492481ab86ba0c74094801d10c63f9472c823d035500b600e803b0396001c0dc802d1fc9072e0a5801c82af3ac415b8cd103a202843c08156805b025c23c81cb005a39ec39f840a8397218c3fb82b710a906e61868b392191055e758863b19a2292c0c687090e0608dc2e3838e8297025c024403b803a052c0ab8007063a2d9c197854b02521c8417681cb0a9604a43908fe50a66202c0dc8b49168e2d3455e8e09104e2bac965896f086a110401d41b99fca152c094872105da06c660581b10c4e1d8c324898728962b949c78a6a82af052c5b3832f0a9604a439082ed063a00740ab83fb0372072e248800b00321fac9658e9d167a2cd45878dbf1142302c82b83250eda29aa0dcc2ed035b234c3fc835d0a9604a4390853310f6202c0d083df0daa18940d68b49169a20f455e8e8f15d60d8c1b2867f0b1612d20d6c3fb035a0d3c1c48ae482af152c094872105da0c7400e887b1fca16d41b0843b00f2396459d8b3d0a1e2d1c11e8b0f01ce390c6058e3b092200643f581b91e8e475413b403b911a00ec2dd85bf0f6a195c3af86230c4e055a0d8c7f911a606b2006cdc90e2e3ccc00641ad88e603d40a788f5264a213c4c1859b0c7a0e0a07ac14f109e22dc45a835908c60b942d0844b01e9068646983570ff211cc0b88183077226b4a6d84a12721067e31d94d502e2060c1dc87132722167429b84fd09b5060e239922f04f9055e0a787090b4616841bd81ca8297007418e81ad000e3f94176854b16ce04a40a583df0daa051c248800b003244843f58e9f169206847d58156828f1fe446981471efa2d242108e8f1f562e1c897839b11ea1cfc1ac414b9fca0bb42a5831d0a6604a40cf8491001600643f5814b16922d1c7d58e091616522c78881830b1e22820a5cfe50a9604a474f8639003a3d1c234814a828f234c3fc8983028e261a0d6c2ed0a962d9c2998129035a0fec0d883df0daa05bc248800b003244843f58b471c123c440c18a3103ed06c605c81ac8307423c2768182835b0d7443d82ed0a9604a47f28079168e06b41ef91211eea124447a87f911a62504a2182a4835b3f940948079168e390c1768c0b08760c7c3268679001e124400587eb20ae06e47a38bf708d211ac59d81c910ae293453b83b90a2a12cc51d400f8c7221ec3fc88d304a2003c2e0850704321a6c3af87630e7e133a0d0c8790a0a11e4824919b12a6))))) (q (q (q (ReplayFast.packedGroup 6 0x124405f87f911a6071c6e088b480eb04a4197871716ce0f7c3b8831d10f201d418180ed1e66032c55c88d3007629c49a08209246e05b406b407590f2187c18e8153296a08440ca807508ee07ac06b9433016a24f206bc47710f2234c42783f5106e140c27c837480eb52d40a986c910f2187c1ef862d16ce1dc4176803b0db212440058019068a17fc2ba84dd00ea2d1c4c58469016b0f7443b407582520cbc38b8dc91c121b5c32e838712e10176028806b07be18b45b3877105da02cc01687ab003a1b04210851f01e60c0c95a8ac715962abc7128a911a9201740e382bd08ee15c40268ee50592042c24884dd0aae0dcc3fc88d3106a1bb42618cda80bb1b042108b6705da0f7c07992b515962a44181851f00ba15c477282c9092213741b984730ff2234c08e88350f5a336a035c02d05da2d9c18e8129016601443d5801d00ea1084035832f0e2e48bc18180ed23b62ae455f8ac31af229c47128a9113e2032c3fc88d31b32051478381c704120af423b80b50fb615c4002804d0292044c0f9816d02fe065c91b931301021dd42c0943902164a3c28984db0311032e09491db1572356c31382ed0a66124400580190fd60ad453a889f0882110c1b1813e80d700740168051016601d41768b67063a14cc09486390d4e05840e780ff0922002c00c87eb00d61c2c3a4936501ce39ec1ad89c90f8a032c57f80d681970bc43f58e091ca62c2c4b8810f113e110c16285850b120c5c43984c9047a20ac8c9839680d71a9c31c81cf02c23b64451866d14963344283835502b6032c579806a81ff1a9c31c88d31b8205e417a866727ae09a407f41798ff237048d5410b94f6013413a8321108d035e06b883e80bb021c0b7835d272201743a4820f0cde042a02ec0871cf6020412f805c82170d7443d80871496042c30b90ad1f4505de6e4851723b502d630e9275016a4c92092c78b04121acc09290cd0fb207cc30e81b7086505863c582090d4e134c3ec8b612911035e28980d6828b1fe46e0811d11a622d405a8595264904766e08a4b19a20d540658e7b06a101d607c887900ea04740b08055056205146b8939082c301d435786c110f2187c2be83090a6210cc525835501950516a5a821115ae3c1a08ec0750d5e1b04043835d13fe10cc10793f3019502ce7f28129063a01e456382ed16ce02cc028802d02c210840a282090f1605dc08e86b3219a049443587d90c3a0d741f9843282c308247f28129063a10ec1b080a3003a1b0407c832f07be1c5c5a1830302a652d40b0800503de07c41ee8141095607041c241778c7205da07cc2090c3e03e20bbc6a70445042e73d887b0d361fe415440f98f161abc3ee40b39fca00740168051063a042c210812900f22b1c21d836105da2d9c059832f0e2e04541ef811d10d621ec07c411d865e04a45338302816700740168051063a042c210812900f22b1c1768b67028a00b400e8051063a042c210812900f22d1c57f843b06c20bb45b380b30e16039c43d8571023a124400580190fd623ec3618f7b0dc225c428c898b167611b453b863502f104763a48e7b26ca1fe46e091b10c2e549c52540b38d4e18e4094843b06c20bb476c866d254a228c07085070b4a0e540598a4f14922934248800b00322c3c59d87eb1642227c36e8970821704a421d836105da2d9c43c86c1065e1c5c07cc03b0922002c00c80390fd61b82073d36506b61d2473d85c1128e42ac3e1854101ad03163a48d688167292c3fc88d32a7901de3c4808080eb1abc30f926b0faa083c7838e7b06aa0d4a028c02d003a01dc062831d0252007403b8863005a3f941b0843b01f2071c08e842100a21c2c3238735065e39ec03a83df23f6189407380ef02523f9421d83610a66027c005849112e22cec59a8abd23aa29dc6d884e907cd01d611581770f9a2e9a028c02d01f21dfc03b80b300a2060403b831d005a03e4028801d023a042c3bf88630fee027c03a820908fa00cc3ec828d23360fd427f8669133a35a20bbc63b044502ce00e802d00ee0c7407c811d003a1fdc43180b302ed04760948fe508760d840be809707be0cbc0c6870b16860474181418d812e05f43bf811d0303082435e40f9803a01dc431802d030203e439a8e7b159d03e603b9477003a218c3fb802d2656292c00e88630fee185c758873910b64e4c07c8859051a1c1429c81850bb609946b44181a8ee218c3fb93ce8217218c263863c818b0604085818d08ee0dcc062418d90c651dc0d5820f0369042e08588630fee08440e981ab031a1c94365822a831b06343bf860b0e0a49d407c41ab90c651dc0d581b59cf624f449f861d27a506ae39a844b084610420cac087272217ba0c0c47907b1042e43187f70e6e18ec75882b7021606342ac82cd0e6a241c46983588217218c3fb810b03a102ce31d86b3016505de108842307ba4d4c28883dd0422108c0ab87db28b61b1c499895501f21bfa08ec61f296a054c3bf8735045651dc3d940758c8e44b43fb869b041e108c1ae847910c606d438186ff095a060403a878c80a3007443187f71d621cdc00f945b056e0824097903900a102cea53907f03fd027e431830d11a622244cb407780ee0cbc1768b67063a027c016801d01ea12440058019023a1fac2b8817707be18940ca842117ae147c7328ff115fe2c143af8b0b1546) (ReplayFast.packedGroup 6 0x1f040d694111d220e340778fe508da11ac4ae8fc08037002400786d50a960bb45b3831d025200741e5801b000e3f94239820b05fa0cbc39080510922006412c837f1f990146390887900a206c40298b468037151c09986d50a962d9c094801b06360cbc1378721274612440d68fe5087601944818424801304cc00786d507be152c1768b67063a14cc094803d05c21f8c00484210a3e1fb42ae80711206017428f854b16ce04a400e83d10526001c7f281af0f3a07345b9405d94aa295c468806d16762cd47478dbf0d12075c4c340098daa0f7c2a382e10fc600f42a58b67063a14cc094801d02ce001c7f2805700121244188877280af1f8c0d782810e2218b41c488cb119a2cd4847806d12de018c1bf8a7680a737242bb817680a3061c12840338e7a037c43d835d0ff2234c12885c1106208fc283924301f6097c0c9869b1bfa0ba44ce8dc10c2601da007c00f16ce0c7400e83cb005a0c0c1e6857106ba0434019887b0396021c05a805300a2015c19790b5214203b47838a4b0102032c30b822b1f4500ce17682e1003a0f2c016831d06060f342b8803d0252067400e83cb005a00f40538fe500f22bfc02e805700650176353861f02324d04035808b08de174c189837680a7187c357934100d6022c416846e80a321ec36080c3126900ce1ae810d1b820d0428992b91cd609bc1a482b91a7a2ca459e8c05117100b61588216801f007418e8b6705da00b40288303079a15c4019800f0172393c0d080ed0195003e5b3854b05da00b402880330ec604a4388831d003a0c0c1e685711fca16d421d8b3b084a2af400c8d83001e0cba019c01d07960c7418183cd0ae20d7405a94d710f6152c094809f1fca014c19787210bd608f415d82c30506015c0f1806b0d4a1074097812d149616740194053825201e45a38e43181610ec1b083030cf2193400781c30922002c02b87eb1e8e25b44d2846908d62cec11e83b911aa293453b83990966038c5094051805a0bb45b3831d003a0144099854b025248bc7f29211173a01e4149846b08da2d1c1e88c0b11a22952028c3cb16ce48bc05d8fe500ba4842016c54b05da2d9c18e8129003a0f2c01e82e10fc6014c18183cd0ae2017c3b18073005a10842ae844501420dcc0b888e301660dbc028849081431d8c094871106060c742998fe50b6a2e741b0843b12c62cec235846d03f6050c52688d110ca092c1cc402d910e01ac35482991b22372c30a802c80e70ee410c827280bf0c7400e8303079a15c431c864d0a9614cc094867900be10840398fe508e605c40c183b90c8216749c8873b0dfd01ce3f1855d06c201e421d8aff168e01cc7218909119e28cc0368b3b166a293453b8db1241604dc50f88ef1ece038c06683990496554a02fc06b0d52372c0f1892f0202017c39f879880a718e42a58b67079604cc09391a50d5a3ea40e485ff01ae1d6c05081e503e205a40b28561232e0f1c8a68d2d00a604141b9823305264ae4226836f00fe0b549af849081af46940f180bb824e48bc14b8fe4816b09fc929409f88e6067a03bc8d31b822502035c52d0a62516c1dc406580f22d1c5738963248218da02ec6f529ae0d7443d812703c61a9402e945b0c0214dc2f98101128239ec0c2806480bb264c37a94d7024e078c35292b906ba21ec1dc914d0a6e1bfc5258d8f0ad60812028c8051b82167c86e844b030500b6097875a803b00b418e94870cc202b400e80510bc604a429983df018212440058fe5065e01e421d8717158e2b9c5a1897106062cec59a8ecd00ba2af453b8a710ebe152c7a987eb0dce43e48408eed0976152471787b680bb3b341ee821109023b72028c7bd005900ce296909c803b00b4a4380ad063a19843de801d02520bb41ef80c10922002c7f2862d0fd610ec53a8b3512e21c448f4854a803b0074016847f121e1fdc43187af27ce025c9c993ad140e0a349bb402d80a202d4035801d005a017405f80c508fa082406488630fee00cc14683f52336463c6b385c3099a2f7c4ab892d07620432028c01d005a017403580b5017e031410480c900aa187c106810100a211f43fb878929124e441ad83e280a300b430f801d00ba032405f8055041a040403580b5018a11f41048051013e01dc0cc861f003a015410688630fee255c32580d901ba02ec8cd81f309ba1d7c07380d71fc9039e2f183e1077a0ca41d383a9077e0cd41d783ef06c2077c55c8a75086e29c43f887f316a21c5203bc01d005a01743fb8e7b06a60d6c03b40d7863a0c0c533832e818b218c3fb9477279e4cac9d683a1149614e42ff93cd0faa1f7449e81bd1cf502fe064821107ba4d4c05f80a308fa048c08684ab02820d6c0df8875070902fe43187f728ee292c42d93ad0c2e0a3429c893d248639ec07b8140816b02d400e805d10c6025c3fb8be10a9a255c36f919a816b00740a5805c8167121c8dc406b803a017443182a700a200b403580b304121e2c05a832f060604a418e8a671fca3344597812f20720fc205ac863054e516c09240b380d6218c15387f7149636d477f833324ee156c8cd406b803e1a9c31c88630fee08243c587d90d3e4d9406281ed262101761768b67063a14cc09480b307f60144016801d00d60f7c3b8862d00ba0cbc38b80750842147c2868caf158e2b2c26f8aaf1a921b942c08ee52262)) (q (ReplayFast.packedGroup 6 0x14d4112808d016a004c00492d510c2190448640b5800e1fdc153825c8113001c1b580af0111029e02d8003000e041c78794fa80eb001c13087bd014e01d204fc00707a6016c20a829111ce027c05b40b3887e25c204fc00706d60f4c23f805b159a09bc20a948b11ea263c3de8520801b001c001847f23d20f4c1b589671ba200348e6808302aa0b52043c63b0ff201b2038c09f00e2021a03ec00700fa01ec107845b040d022e003868307a6098443c808b00aa02cc03e845b01b650fc27c945b0a5615e2059c00704c2022c02a88790d0639ec5ea88b306a6140c1aa857904a206ea033c00706d60f4c34190eb1cf62f54283874517a24a0c33a85d70b96026c2c8883528b60e8c25584a90412019a053c00706d60f4c8758bd50a0e39ec0458f7d0c360a72049c0930143001c1e9807d041e1cd4a1f842328b5024e00382610116015404988790d0639ec5ea835311661c942818355048e175c2fc8926813f001c34183d306d611e487586471cf62f5428392830bae0e7433a40999cb6370203ac8790116131402a80eb000e022c02a887907a64ec45ea80db0ff613e42bf92e700ea20ba049c00707a621e4826808f8c7a471a045c00707a621e41b5829b064d021e00383d306d611e48758e7b17aa141c39d86750c32172c7be4085800e4a24117886a80f3001c130836b07a600b41d98b4529ae085203bc00704c21cdc1e9824f0d062d1476183b3181a098c1158fa317aa4c1c2cb870480eb24e40f04021801e0082039c00704c218e41b583d321d62f5473d85072506150a038c00700ca18e41b583d321d639ec5ea873b07c901b67f5800680cb2f6400340638ebe182a02fc0070d76100202ec6bb1105016600791e50352476a00bc241002e071485f4051800e014c1e9805080af001c34183d3021a22fca7e801280a7001c31d86af0446543c13c4051892e05ea025d45b0e0101262d08604807b001c31c86a70212088c01e945b08f61e1c45192f1073e1d1412b8ada807b001c34183d30c721a9c084824d287e01fc16a839f09a23c1a01dc883000d00d613784690e01008638880fc803b001c19f8acc8037001c1b585e11de2026ca7d400f86fa001a004d06112d61c5c64c4007800e002400e80c90ae2003c2ee831c801f0074004800701920f2c05f8211007a4d4c03486bf067a2f5c0b58111020a51dc52580810c2e0d6c8d887df22b2343a003c00916d60074004800f0ae20c741e683030796006c43180071fca0dcc43a93c3123224441eb9242800f0024007800680372d9c00e8009001e15c418e83cd0606152c0948839007a0b840e48249044e3f9491783df012607542488b2d19fe068a007c049010a023a004c00f23d20022007c009290e02b418e866102520304176854b0922002c7f287110fd610ec3de897107be2cec3168a76801b0d743de8ecd090609ec3d04009803a0f2c004831d001a0c0c1e6857106ba003c0e5808710f604e473d8413041e516c04c84b0801f002418e801d001a0c0c1e68571001e0f7c1768b6702520b843f1801b084200d4248835f1dca2bfc01080791fc900d6170801d07960d7408683df063a04a46e0803500f23f94239805111ae0d4201ac51f007a2b1c57f92b51cd611e4323826f04b600d200dc03d063a007418183cd0ae20d741ef853302520f2c19689ff26821aec443804b09223f941b0843b00361424385864710ee18b43b884690f61006e00e83cb06ba04340b1400d801e0f7c00e83cb0012014c00d803b17ae015c197862505da108428f8b67063a04a40068491001600643f58f7b1a462bfc1bf8b36801b0cbc312851f003a0f2c00d8bfd04224d4c2b8831d11a600345638b47169e1a1c08a875f022603d40a08fe520d601644c288f5116a1684525945b03e50036299812900f2003407a8fe480af08449a986bf067a04440b58a4b020a185c9f98e7b26b500ee00e83cb0012006c0298bfd001e0f7c176831d02521b040a9832f0e16189402b8fe5087600ec248800b0fd609b201dc8790d92054c3608211007606e4091800502ca1e244cc40578012014c360800f00ea074a029c0090422006c00783df16ce0c74094801d079600f417086bf01e63f9403c8aff168e014c2108bd7055e0d7c088816b062a04148494053856652d409084690ebe00644c5405188e62e7a00dc35d18ee17bc108945b0132185c43d803d0d7e4fcc3ef915912850026007801d02520c745b382ed0a960f7c36a800906060f342b8801b00a20cbc07687211f0a3ffc55c8fe51b7e06b4890849080a321ec1ae82ed16ce04a40288e09161601e47f2816f0922002c00c896d021e10d4874405187be152c5b38b4722423dd424888f50315006e18e801d079a15c41768533025200f417087e30036147c3f680711b66240c0198e0900f201b47f28909035e07e43ce4033958e2bfc5a386891cd6261c089819080370b843f1864d0a6604a400d8fe500ae12440059121168e3824198837f084d006e3f1836100f210ec0ec8ae7168e261c73f840d05c629f459d8af715ea293453b8631126e090c40d839901d2084a004c009001e1b541ef854b05da2d9c18e801d00361084019800700a2124400c823880a33f940948147065e1c842868a87036100ce176854b0066124400c82448067147c099854b025200cc19786250e42) (ReplayFast.packedGroup 6 0x12609482ed05c200d42a58033065e1c8433c804909221bcc59d8b3d166a3eac5878dbf1e3e0b02024c10b020201240a980cd28b605240ee813e806b04a42a58033065e1c847f282e105da00d42108abb001601ac1ef86d51a6d01ae080892f019a012648580a4806b14cc094854b065e1c8417682e10fc62d9c0238303006a0f7c36a86250be2003c53b8987026a0ff47e040358252151c08581010a960bb417087e316ce19e4035892f03c603342ec86150092124400580190de63f1c74e8b3b0eda11a42358fab05f63bf442b84b304de2a240a640339fca2d9c176803302520bb4170810b02022d9c00d8491003204dc57f8b47258e00d47a3403388f2042c08081410e76036401980db125e078c16e80cc80670b8421081010a961f8c09980d5028a07241ef8131047a147c26e840700650366085804701b102c60588a4a82a3057c091863e81f3234c0b087f900da26b406640a7814e03e407d814f02a2029a095c241138e29d201bc18301ee11e4323818b006e04ac0c781e719a1062e07d833b01be1c0a0c4c7ff01ee28b20c3c10b003d0616109890882ab03dc0aa84770995060e07b813b156a055a0b0c47505ca05820c0c473025501960a2806502421d9c146826682df05bca7b4007867e001a0bfc207000d05f624d800682f74a0c0034179892e001a0bbc48b000d020e0418006815f02bc003417186f2001a0b7c9b9000d05b61268006801f003c3f7416b8d06001a0b4c731000d059e12a8006806f00dc0034165a382001a0b1cbd5000d0586635800682bf31a4003405b80b6001a0aec261000d056e35a800682af21f400341558dfa001a0a9d3f1000d052ea5480068293243400341479116001a0a2cacd000d050e1778006828347340034047808e001a09fd2d5000d034e069800682731e440034137a586001a098c619000d04bea768006825b53ec0034125a762001a091c3b3000d04868018006823b003c4ec4119a3e2001a088d0eb000d000e001800682170f4c003410988b6001a083c107000d040e0818006820b3434003410186d6001a07fc3a5000d03f61d6800681f70db400340f9889e001a07bc447000d03d622c800681930f5400340ab87d2001a053c22b014e18f40ae40a7800e053c1738bfb100e4a2c46b84928147001c31d844706da0e0203dc7170c4e02cc4b88435087a028c1b4836700f600bc8868ad48147001c7c08a75047a2ae44f283ac80f710f41b48367080a2d449894069814e001a022c00706d62f5403d90e2805b001c0208069014611f4486943f008a13d4297924a803f001c1b5802d007a023407980a3122214f43c3801f1f22535c064409d800e0dac437828728060d7404e80ab14a64e0c2b440c3800e0a1c04e9383018503ce003836b082d0236437808d0cc9030e00393a9018503be6e09093128501be003836b239a1d144418083007a0d7408681570f9201bc6fe82dd149501be0989001269a5504037870480bf393469f805e81371f8c7f885250a46017c5638aff168e1a14963903f1315017e7268b0b1562205444f836906ce0bfa02ec05d000d008e00386830d76008c9b2874508b250fc56d8c6928b6095c33594210135008e003927900be008c86888092762527463440ed800e0954002836b276250fc219849b28b6040ca6d8ab50759020600380e901420dac1aa835b01be08ac04086bd002a128c525859323061c12075c0070c8e11e435d805f0cda19c4280949c81d3001c341821126a6037c3ed872504564ec41ad81a681bf1ce428840a98142037a013c007010a015401e86af01f2543c01380e9000a17449d884330152157a074c0070d5e03e4a87808500aa009ca5888a31e0e516c0ee943f09ea3032073c63b0e6e1a9c32383392962228c740866c81c7001c1b5892f019a3c1c042803d0142038c38587250bfa4782071c00701420d740ab80df0b261c140689307267e31a206fcd17000d02c600380b11d65023e047800681bb1b6c15d40db800e0dac04191cd0e7603641f58619091213ea06cc00706d6473439d808306ba140433a80db07460aec13f80d90135036e003808306d6473439d85010cea0dc406cc597133d029631d80a50c82168438483c107fe06dc84993c481af21e482740d5800e1ab48e6929f0ba236aa066c00724062432024c90b0091032e29a863b0f022032061c86f06ba191406140c5818a0a540c940c5800e0f4c445806c816b12fc104800707a602d476540bd817a031205ac00710c61fdc41793b11e0613f449e8911016a51da059c71d0165032696a800707a60dac1e28df70d4a11f48f340c5800e0dac1e986830c161dfc39c8ba2817b001c39b863b06d60f4c34187db041251dc05e815f287e164c93e40bda7de02f2061c00701562e6a060d2b7000d02fe00383d306d602e417b86108177001c31e825301a902e600383d306d60bdca2d890d049a54540af9001051a292c31e804503de17da00dc479003502de00387f715dd01a64369477159e410c1f6835506b6020452585d328550056104877f0d79004e003801500d202241e986fb0fee03143c488848013001c020808900121314436836b07a62464009896d086a02dc02a830b077502de10080068083001c436836b07a624643ff882910ce010429780b5808a2432004c00710da0dac1e989190112))) (q (q (ReplayFast.packedGroup 6 0x45b388f500321fe4469811906b1005e00382ed002a12443f58b670032002c7f2801b0a96005c1ef832f0c4a000417680a1012605ac0b184210e4a018c7f94015804623d400380010ff2005c5b382ed002a14cc09483df065e18942a586d50e423dd40078f7f1d1e21e428684208047001c00088d30ff222d42cd810b011e011409140178252001c000863b16ce0bb400b83fb01ee028c248800b00321fac002854b0e6e04f40278420800b04a407d832f0e424b2c74e8b3d08d22c3c002842a802f001c0008b6705da3f9400b84910016006400d80770a95006e29981290fd60cbc39092cb1d3a2cf459a8b0f1b7e228460582d1081210344d5930e802f021c000400780e20002002c2c5114100060038001000a008c07b810b08e605a409d8e61095212ac55a80d102e1001607b8180800304a4003801b05da0b845b38fe500460cbc38b80290ae2005c1ef87711a6e1084015800502522d9c1ef877105da0b8419786270e2e1f8c18188f9005e3fc42928031004e29cc01f8d49212a0002018c46b2a4a5392017c1290a660bb41ef8b670ee20b8438b88f90c4e1f8c4808903004e193c53a803f156e2b54578811709de48dc1e78840804f04a43b8871706d20d9c0008043006205d45638aaf246d001630f9185296a0014013402b8a6604a417682e1065e189c38b87e316ce124400580390032272c1b4836715e22cd41e790c7016600ba013c1010132042c0808027212621dc8ac810328b605f407e85fb1179009e085821126a603b42e393c4802f00a400d80231fca001c094853305da0b842b8832f0c4e1c5c3d587e30216009c04284210d220c0c01590191f7e0ed41b48abf11962a4400b40298a6604a400d8023065e189c38b8fe5000e0bb417087e316ce03241ae802907be1dc469b842100ae04344ff88f51b8223e4248803913960da41b38ab9166a24842dc8971016610f4439402982520cbc3138717005100ae1978cfb084100a6094835d01920cbc170810100ae0434042892f016200aa011c00700362d9c01a83df0c5a1dc401d82ed05c2059c02a83df0fc60404085816b0222008c21082af1fe623d401480188077006c5b3800705da0d74064810102d600ec086805d0222108407780f1092100d601e8007825214cc00d82e116ce152c00383fb01f603dc01a832f07ee2ae459a92cb1366233402c401d9d1e0082003c1290a660b8400d854b0e222d9c3b1804d111a0bb43f18fe5003a0cbc31380470ae20124099800707be17c40d98e9104e2031c7218288809314cc094832f0c4e3f942a587630e220b843f1830300a600847e68a77080a1062003c10b020204840938153000e056c79c890b01fe08c40608d24808f14cc0948b670a960cbc02884210202189c3b1871105c21f8c0238021046a0c0c55e8a7700922ccc8ed8fbf06d20d9c27380e5124224bc4668a9b019a53042ec858c80a304a429982e11a7600ce55e8020803b006c01981290ae23f945b3854b0ec61c4417682e10fc60144181801d02960f7c21a862d1b7a2cec59a8a771b7e29c4067806080a304a429982e11fca1d8c38887e300a63a7c4c18fcd119a232c5a48b47169a10d421f8af51f562abc575815710e6539484a883f047a271c2aa8db91a9e0142029c53302523f943b1871105c224044818053119a232c028805f130e2d1c5a68e0915d6138c6de405f8a6604a44cd83f903f63f02029c1290a66240c48082e10ec61c443f1906127a22cec59a8b4715ea29c472189871ae6033c09588d480a304a429982e1119a232c0288b47169a3824575910b01220612028c1290a66232c4668e43130e2604171899b167e07ec80b403382520b8400d854b0e222d9c3b1804d05da3f940808033028216b4024404d82522d9c24880191f8d0126094853316ce152c3b1871105c21f8c1ef862d00423a447478a772102031c79483670a46247c49b8aa7081a18340308de5080500ce080814111ae01fc064808306ba035449780cd1216165445c925901b9006e019801b006f029c07b80fb02160a3a00dc53302523f9400d832f00660bb417087e316ce042c07480150922002c00c80370ae201241ef862501361dec3bc805f15fe2d1ca728f671076135c4198a9906d2193c5208b0d223a357a024c1290a660b84181832f0f561f8c31d80530e6e1084348932d083e056428c8af115f235e46ad8d97212a357c8d48a170b5d00de08580e9065e0b8405d803707be4c6c2109341009202a42e4804d1bfa4004101404d821603a405d80df0dfd01269a0810b01d2034c115403782160cbc17087e300a610843488ed101c5005608580e902d602840bc909300a2005404080ee803700cc01b803316ce04a47f280e707be059c18182e105da042c03780eb0ae21084026801b0922002c00c835f26322bfc5828d491616365c0878d5f059e155c7a18a991696135a00dc10b02ce01bc00d40338a6604a41708b6705da152c0198049065e1c840358b470be238241ef80a30de501ae07b806b029e028c0828da107bd01ae09480fb05da124400580190de63d1c59e8469161e10ac162810e809300cc01ac12f01ee11cc73082bf030500ce09485331fca152c17682e10fc62d9c019832f0e4200d42b894c500920f7c36a86250be2003c53b8e911c86512c55e8e8f06d20d9c0cd89d10235) (ReplayFast.packedGroup 5 0x3f9469d876315722afc6e48abd02e627046df8a7115222b9c109899b152e2c544c486e50f72280c73b858d03fa12f416440078006000408580070142007c0b580e907be027414a808100aa0434077802d094e1c2c05e400782520b84001832f0002152c39080070d22002416c8491017222fc9658b3b15ea2af460b40098252000c00386910a96042c08082e1065e0004057940305b2124405f9093081e040c08480fc800f04a4001832f0a961c84000800901122cec59f830315d6001c1ef86d5265d001e0858101000221b448c863d0112000c04680f301964e0c320813f27bd000e00080030fee218c04b8be100d900160c3800080070014001800102160314000810b028e18e4036400581860002001c1670a9602ac08380010202052c0a280c3025a396c07a92c100d20194a04816d078a2d9c1ef851308d2044c8ad4001800247a400280010cc20f7c31686d500060bb4a4384910fd601d402d842104de1a52001c00123d2001417082ed0002521c24887eb000e0cbc05681290a661b541ef800b092219847f2810b000601ec0898220800f0bb400380050daa0f7c0009487092219840018069013e044c5828aa321f1001e0068000800b1ef4000c00516ce0bb400b8491000e0f7c16d8129000a2d9c00b800b00323a7c2a5808b0001001e0948b67000a005c00580191d3e152c000815d000e005407b810b023205a40a84017802a03dc00380fb000a00043fc88d302c2005c00d801d1b82242c0aa820924ea426c04a80d70fba02ac1d0401d82c2234c3fc80f701f622d48d58177055a22cc668849d0932185c2ca817e8037000407c8014802f04a429980f7065e1c5c31380fb07f62d9c2a5876307ee2ae459a8ae50b164b2c8f287b9034a047200ac129000a00045b382ed00360f7c00a84910016006474f854b01160b6a00ac129000a2d9c00d83df0ee20004003832f0e2e189c17687f911a6005421081150a3e2b1c6578aaf09ba1b940b2817b0b024d7a00ac2ed00020014003801b01162d9c00b8014803704a4002800700022d9c00d800b00323a7c03c854a8037000400380790a6604a45b3800111a605740028007065e1c5c313854b00422af48ed865701c213740b2825102f6535c7f281010216057c60681250b3213dc428804a802f04a4299854b065e1c5c43c825109ba00cc7df40078252006c002800116ce0bb4003801707be12440058e9f0a961b0416d401b96ce006400bc0010ff2234c7be800516ce0bb40038067002b04a429983df0ee218b4210854b003a3ca2003c07300010016003801716ce0bb400d80150922002c3f580f7000a00dc2a5401b802e)) (q (ReplayFast.packedGroup 3 0x1c43180b7117e002c18689070b4e062436d40098002047c003c1290012000c19780070e2e00044b58b3b001a108400a8010801b2af4006849115ea00241708003083e0cba00ac12900060cbc38b896b166a36fc59d8e8f021600040808d5d01c200541ef809d2106179409c851311ea435a00ac10b00020234079813910cd00360948003065e001c38b800100821a447df40098252000c000800b00821a445b58b6705c2230419780070e2e20e400483df1ea60a2c55c4009825214cc001800100160104348842128fe15c45b58b67120e0b8446588cd118222fc085832f000e1c5c3138839030e03cc0c4854b0bb2) (q (ReplayFast.packedGroup 2 0x4003886300060404009810b02d6050c03e8e7b01690016002800980022dac299812900060cbc2a587210002001c43187f716ce00241ef86d50c4a15440078f7f158e2b9c55e944b004a2d3c4f5858b25d22602004c12900060cbc2a587210002001c080800900164b2c59d8abd1f7e13740b7400b8002) (ReplayFast.packedGroup 0 0x50012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457882 : (runProg 6 (evenMask 217) (s2457882,get4 s2457882 0) p2457882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h44 h52 h56 h58 h59 h61 h64 h91 h96 h120 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457882 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2528 121),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z768 96),Z3469,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1431,Z3999,Z1431,Z1431⟩,(R u71 Z2003 71)⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z2689,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z928,Z3641,Z928,Z928⟩,⟨(R u96 Z1569 96),Z4102,(R u96 Z1569 96),(R u96 Z1569 96)⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨Z457,Z2823,Z457,Z457⟩,⟨Z1079,Z3787,Z1079,Z1079⟩,Z1730,Z2324⟩,⟨⟨Z610,Z3231,Z610,Z610⟩,⟨Z1271,Z3923,Z1271,Z1271⟩,Z1852,Z2410⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z808 1),Z3503,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1462,Z4018,Z1462,Z1462⟩,Z2059⟩,⟨⟨(R u71 Z311 71),(R Z2722 u61 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z974 u52 52),Z3670,(R Z974 u52 52),(R Z974 u52 52)⟩,⟨(R u96 Z1625 96),(R Z4120 u60 60),(R u96 Z1625 96),(R u96 Z1625 96)⟩,(R Z2220 u123 123)⟩,⟨⟨Z504,Z2847,Z504,Z504⟩,⟨(R u7 Z1120 7),Z3833,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1758,Z2341⟩,⟨⟨(R u6 Z642 6),Z3320,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1307,Z3941,Z1307,Z1307⟩,Z1892,Z2430⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z2616 u52 52) u59 59),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z849,Z3545,Z849,Z849⟩,⟨Z1499,Z4038,Z1499,Z1499⟩,(R u121 Z2102 121)⟩,⟨⟨(R u1 Z376 1),Z2758,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1002,Z3713,Z1002,Z1002⟩,⟨(R u1 Z1656 1),Z4138,(R u1 Z1656 1),(R u1 Z1656 1)⟩,Z2263⟩,⟨⟨Z538,(R u120 Z2908 120),Z538,Z538⟩,⟨(R u71 Z1155 71),Z3879,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1795,Z2363⟩,⟨⟨(R u70 Z677 70),Z3373,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R u91 Z1370 91) u123 123),Z3961,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u6 Z1925 6),Z2462⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z2646 u123 123),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z886,Z3593,Z886,Z886⟩,⟨(R u96 Z1523 96),Z4057,(R u96 Z1523 96),(R u96 Z1523 96)⟩,Z2144⟩,⟨⟨Z421,Z2787,Z421,Z421⟩,⟨Z1041,Z3756,Z1041,Z1041⟩,⟨Z1696,Z4157,Z1696,Z1696⟩,Z2287⟩,⟨⟨Z574,(R (R Z3102 u122 122) u123 123),Z574,Z574⟩,⟨(R u57 Z1223 57),Z3903,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1830,Z2383⟩,⟨⟨(R u71 Z717 71),Z3424,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u91 Z1409 91),Z3979,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u7 Z1968 7),Z2488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2537,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u96 Z775 96),Z3473,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨Z1439,Z4003,Z1439,Z1439⟩,Z2016⟩,⟨⟨(R u7 Z292 7),Z2693,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u91 Z935 91),Z3651,(R u91 Z935 91),(R u91 Z935 91)⟩,⟨(R u91 Z1573 91),Z4106,(R u91 Z1573 91),(R u91 Z1573 91)⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z466,(R u120 Z2834 120),Z466,Z466⟩,⟨(R u70 Z1093 70),Z3801,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1741,(R Z2328 u125 125)⟩,⟨⟨Z618,(R (R Z3236 u59 59) u64 64),Z618,Z618⟩,⟨Z1277,Z3927,Z1277,Z1277⟩,Z1869,Z2414⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2580,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z821 65),Z3510,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1471,Z4023,Z1471,Z1471⟩,(R u57 Z2072 57)⟩,⟨⟨Z315,Z2727,Z315,Z315⟩,⟨Z978,Z3690,Z978,Z978⟩,⟨(R (R u96 Z1635 96) u128 128),Z4124,(R (R u96 Z1635 96) u128 128),(R (R u96 Z1635 96) u128 128)⟩,Z2251⟩,⟨⟨(R u91 Z512 91),(R u120 Z2886 120),(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u7 Z1127 7),Z3840,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1769,Z2346⟩,⟨⟨(R u6 Z650 6),Z3324,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1319 u122 122),Z3945,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1902 u69 69),Z2434⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2620 u59 59),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z860,Z3563,Z860,Z860⟩,⟨(R u96 Z1509 96),Z4042,(R u96 Z1509 96),(R u96 Z1509 96)⟩,(R u121 Z2109 121)⟩,⟨⟨(R u1 Z383 1),Z2762,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1009,Z3719,Z1009,Z1009⟩,⟨(R u65 Z1670 65),Z4142,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2267⟩,⟨⟨(R Z551 u44 44),(R u57 Z2926 57),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1164,Z3883,Z1164,Z1164⟩,Z1800,Z2368⟩,⟨⟨(R u7 Z688 7),Z3380,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R u91 Z1374 91) u123 123),Z3965,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u70 Z1941 70),Z2468⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2677,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z895,Z3606,Z895,Z895⟩,⟨Z1534,Z4062,Z1534,Z1534⟩,Z2158⟩,⟨⟨Z433,(R u120 Z2792 120),Z433,Z433⟩,⟨(R Z1051 u69 69),Z3760,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1704,(R Z4165 u60 60),Z1704,Z1704⟩,(R Z2300 u61 61)⟩,⟨⟨Z578,Z3178,Z578,Z578⟩,⟨(R u57 Z1235 57),Z3907,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1837,Z2389⟩,⟨⟨(R u71 Z726 71),Z3433,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u96 Z1413 96),Z3983,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u7 Z1976 7),(R u57 Z2497 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2551,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u96 Z784 96),Z3483,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨(R Z1450 u61 61),(R Z4009 u60 60),(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2038⟩,⟨⟨(R u7 Z296 7),Z2703,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z947,Z3656,Z947,Z947⟩,⟨(R u91 Z1579 91),Z4111,(R u91 Z1579 91),(R u91 Z1579 91)⟩,Z2201⟩,⟨⟨Z473,(R u120 Z2838 120),Z473,Z473⟩,⟨(R u70 Z1100 70),Z3816,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1745,Z2332⟩,⟨⟨(R Z627 u69 69),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1290,(R Z3933 u60 60),Z1290,Z1290⟩,Z1879,Z2419⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2589 u122 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u65 Z830 65),Z3517,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1479 u125 125),Z4027,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u57 Z2080 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2742,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z988,Z3699,Z988,Z988⟩,⟨(R (R u96 Z1639 96) u128 128),(R Z4129 u60 60),(R (R u96 Z1639 96) u128 128),(R (R u96 Z1639 96) u128 128)⟩,Z2255⟩,⟨⟨Z522,(R u120 Z2892 120),Z522,Z522⟩,⟨(R u71 Z1139 71),Z3866,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1777,Z2354⟩,⟨⟨(R u70 Z661 70),Z3333,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u91 Z1350 91),Z3951,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u6 Z1912 6),Z2444⟩⟩,⟨⟨⟨Z164,Z2627,Z164,Z164⟩,⟨Z872,Z3569,Z872,Z872⟩,⟨Z1513,Z4047,Z1513,Z1513⟩,Z2124⟩,⟨⟨(R u65 Z399 65),(R Z2777 u56 56),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1022,Z3733,Z1022,Z1022⟩,⟨(R u65 Z1679 65),Z4147,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2272⟩,⟨⟨Z556,(R u121 Z2942 121),Z556,Z556⟩,⟨(R u96 Z1194 96),Z3895,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R Z1821 u44 44),Z2374⟩,⟨⟨(R u7 Z697 7),Z3386,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R (R Z1400 u27 27) u32 32) u60 60),Z3969,(R (R (R Z1400 u27 27) u32 32) u60 60),(R (R (R Z1400 u27 27) u32 32) u60 60)⟩,(R u70 Z1949 70),Z2476⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2681,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z899,Z3620,Z899,Z899⟩,⟨(R (R Z1559 u27 27) u32 32),Z4081,(R (R Z1559 u27 27) u32 32),(R (R Z1559 u27 27) u32 32)⟩,(R Z2166 u122 122)⟩,⟨⟨Z442,Z2797,Z442,Z442⟩,⟨Z1057,Z3775,Z1057,Z1057⟩,Z1715,Z2304⟩,⟨⟨Z584,(R (R Z3183 u58 58) u61 61),Z584,Z584⟩,⟨(R u121 Z1252 121),Z3915,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1842,Z2394⟩,⟨⟨(R u71 Z732 71),Z3439,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1417,Z3991,Z1417,Z1417⟩,(R u71 Z1988 71),(R u57 Z2505 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2565 u52 52) u58 58),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z798 1),Z3495,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1454 u61 61),Z4013,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2048⟩,⟨⟨(R u71 Z303 71),Z2710,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z959,Z3663,Z959,Z959⟩,⟨(R u96 Z1618 96),Z4115,(R u96 Z1618 96),(R u96 Z1618 96)⟩,Z2211⟩,⟨⟨Z487,Z2843,Z487,Z487⟩,⟨Z1110,Z3823,Z1110,Z1110⟩,Z1749,Z2336⟩,⟨⟨Z633,(R (R Z3263 u123 123) u125 125),Z633,Z633⟩,⟨(R Z1294 u58 58),Z3937,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1884,Z2424⟩⟩,⟨⟨⟨Z88,Z2594,Z88,Z88⟩,⟨(R u65 Z837 65),Z3524,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1487,Z4032,Z1487,Z1487⟩,(R u121 Z2093 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z2750 u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z998,Z3707,Z998,Z998⟩,⟨(R u1 Z1649 1),Z4133,(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2259⟩,⟨⟨Z530,(R u120 Z2901 120),Z530,Z530⟩,⟨(R u71 Z1148 71),Z3875,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1784,Z2359⟩,⟨⟨(R u70 Z670 70),Z3341,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u91 Z1359 91),Z3957,(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u6 Z1920 6),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨⟨Z190,(R Z2641 u123 123),Z190,Z190⟩,⟨Z878,Z3583,Z878,Z878⟩,⟨(R u96 Z1518 96),Z4053,(R u96 Z1518 96),(R u96 Z1518 96)⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u65 Z409 65),(R u120 Z2783 120),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1034,Z3742,Z1034,Z1034⟩,⟨(R u65 Z1685 65),Z4152,(R u65 Z1685 65),(R u65 Z1685 65)⟩,Z2276⟩,⟨⟨Z563,Z3098,Z563,Z563⟩,⟨(R u120 Z1202 120),Z3899,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R (R Z1825 u44 44) u52 52),Z2379⟩,⟨⟨(R u7 Z704 7),Z3413,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u91 Z1405 91),Z3975,(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z1958,(R Z2484 u128 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z2685 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z919 u27 27),Z3629,(R Z919 u27 27),(R Z919 u27 27)⟩,⟨(R u96 Z1564 96),Z4085,(R u96 Z1564 96),(R u96 Z1564 96)⟩,Z2170⟩,⟨⟨Z450,Z2818,Z450,Z450⟩,⟨(R u6 Z1073 6),Z3782,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1722,Z2311⟩,⟨⟨(R Z601 u5 5),(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1260 121),Z3919,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1848,Z2399⟩,⟨⟨Z746,Z3446,Z746,Z746⟩,⟨Z1421,Z3995,Z1421,Z1421⟩,(R u71 Z1997 71),(R u121 Z2519 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2529 121),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z769,Z3470,Z769,Z769⟩,⟨Z1433,Z4000,Z1433,Z1433⟩,(R u71 Z2004 71)⟩,⟨⟨(R u7 Z285 7),(R u120 Z2690 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u91 Z929 91),Z3642,(R u91 Z929 91),(R u91 Z929 91)⟩,⟨(R u96 Z1570 96),Z4103,(R u96 Z1570 96),(R u96 Z1570 96)⟩,(R Z2192 u44 44)⟩,⟨⟨Z459,Z2824,Z459,Z459⟩,⟨(R u70 Z1086 70),Z3789,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1731,(R Z2325 u125 125)⟩,⟨⟨Z612,(R (R (R Z3232 u59 59) u61 61) u64 64),Z612,Z612⟩,⟨Z1272,Z3924,Z1272,Z1272⟩,Z1858,Z2411⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2571,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z809 1),Z3505,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1465,Z4020,Z1465,Z1465⟩,Z2064⟩,⟨⟨(R u71 Z312 71),(R Z2724 u61 61),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z975 u52 52),Z3680,(R Z975 u52 52),(R Z975 u52 52)⟩,⟨(R u96 Z1627 96),Z4121,(R u96 Z1627 96),(R u96 Z1627 96)⟩,(R Z2221 u123 123)⟩,⟨⟨(R u91 Z506 91),Z2849,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u7 Z1122 7),Z3835,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1760,Z2342⟩,⟨⟨(R u6 Z644 6),Z3321,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1312,Z3942,Z1312,Z1312⟩,Z1895,Z2431⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2617 u52 52),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z854,Z3546,Z854,Z854⟩,⟨Z1500,Z4039,Z1500,Z1500⟩,(R u121 Z2104 121)⟩,⟨⟨(R u1 Z377 1),Z2759,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1003,Z3715,Z1003,Z1003⟩,⟨(R u1 Z1658 1),Z4139,(R u1 Z1658 1),(R u1 Z1658 1)⟩,Z2264⟩,⟨⟨Z539,(R (R u120 Z2909 120) u128 128),Z539,Z539⟩,⟨(R u71 Z1156 71),Z3880,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1796,Z2365⟩,⟨⟨(R u70 Z679 70),Z3375,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R u91 Z1371 91) u123 123),Z3962,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u70 Z1935 70),Z2463⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u120 Z2674 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z889,Z3595,Z889,Z889⟩,⟨Z1525,Z4058,Z1525,Z1525⟩,Z2148⟩,⟨⟨Z424,Z2788,Z424,Z424⟩,⟨Z1043,Z3757,Z1043,Z1043⟩,⟨Z1698,(R Z4159 u60 60),Z1698,Z1698⟩,Z2289⟩,⟨⟨Z575,(R (R Z3103 u123 123) u128 128),Z575,Z575⟩,⟨(R u57 Z1225 57),Z3904,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1832,Z2385⟩,⟨⟨(R u71 Z720 71),Z3425,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u91 Z1410 91),Z3980,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u7 Z1971 7),(R u57 Z2490 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2541,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z777 96),Z3477,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1440,Z4004,Z1440,Z1440⟩,Z2022⟩,⟨⟨(R u7 Z293 7),Z2697,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z937,Z3652,Z937,Z937⟩,⟨Z1575,Z4107,Z1575,Z1575⟩,(R Z2196 u59 59)⟩,⟨⟨Z468,(R u120 Z2835 120),Z468,Z468⟩,⟨(R u70 Z1095 70),Z3803,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1742,Z2329⟩,⟨⟨Z619,(R (R Z3237 u59 59) u61 61),Z619,Z619⟩,⟨Z1280,Z3928,Z1280,Z1280⟩,(R Z1874 u5 5),Z2415⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2583,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z824 65),Z3512,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1476 u125 125),Z4024,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u57 Z2074 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2732,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z981,Z3691,Z981,Z981⟩,⟨(R (R u96 Z1636 96) u128 128),Z4125,(R (R u96 Z1636 96) u128 128),(R (R u96 Z1636 96) u128 128)⟩,Z2252⟩,⟨⟨Z513,(R u120 Z2888 120),Z513,Z513⟩,⟨(R u7 Z1129 7),Z3841,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1773,Z2348⟩,⟨⟨(R u6 Z651 6),Z3327,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1320 u122 122),Z3946,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1903 u69 69),Z2435⟩⟩,⟨⟨⟨Z141,Z2621,Z141,Z141⟩,⟨Z863,Z3564,Z863,Z863⟩,⟨(R u96 Z1510 96),Z4043,(R u96 Z1510 96),(R u96 Z1510 96)⟩,Z2112⟩,⟨⟨(R u1 Z385 1),Z2770,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1013,Z3721,Z1013,Z1013⟩,⟨(R u65 Z1673 65),(R Z4144 u60 60),(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2268⟩,⟨⟨(R Z552 u44 44),(R u57 Z2927 57),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R (R Z1187 u32 32) u56 56),Z3884,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1806,Z2369⟩,⟨⟨(R u7 Z691 7),Z3382,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1375,Z3966,Z1375,Z1375⟩,(R u70 Z1944 70),Z2470⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2678 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z896,Z3610,Z896,Z896⟩,⟨Z1549,Z4078,Z1549,Z1549⟩,Z2161⟩,⟨⟨Z434,(R u120 Z2793 120),Z434,Z434⟩,⟨(R Z1053 u69 69),Z3762,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1705,(R Z4166 u60 60),Z1705,Z1705⟩,(R Z2301 u61 61)⟩,⟨⟨Z579,(R (R (R Z3179 u58 58) u61 61) u64 64),Z579,Z579⟩,⟨(R u121 (R u91 Z1246 91) 121),Z3908,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1838,Z2390⟩,⟨⟨(R u71 Z727 71),Z3434,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u96 Z1414 96),Z3984,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u7 Z1977 7),(R u57 Z2499 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2560,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z787,Z3486,Z787,Z787⟩,⟨(R Z1451 u61 61),(R Z4010 u60 60),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u120 Z2040 120)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2704,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z951,Z3658,Z951,Z951⟩,⟨(R u96 Z1614 96),Z4112,(R u96 Z1614 96),(R u96 Z1614 96)⟩,Z2203⟩,⟨⟨Z474,(R u120 Z2839 120),Z474,Z474⟩,⟨(R u70 Z1102 70),Z3817,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1746,Z2333⟩,⟨⟨(R Z628 u69 69),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1291 u58 58),(R Z3934 u60 60),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1880,Z2420⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2591 u122 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u65 Z832 65),Z3519,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1480 u125 125),(R Z4029 u60 60),(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u57 Z2081 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2745,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z989,Z3701,Z989,Z989⟩,⟨Z1640,Z4130,Z1640,Z1640⟩,Z2256⟩,⟨⟨Z527,(R u120 Z2895 120),Z527,Z527⟩,⟨(R u71 Z1142 71),Z3868,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1778,Z2356⟩,⟨⟨(R u70 Z664 70),Z3335,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u91 Z1351 91),Z3952,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u6 Z1914 6),Z2450⟩⟩,⟨⟨⟨Z187,Z2632,Z187,Z187⟩,⟨Z873,Z3570,Z873,Z873⟩,⟨Z1514,Z4049,Z1514,Z1514⟩,Z2126⟩,⟨⟨(R u65 Z402 65),(R u120 Z2780 120),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1025 u5 5),Z3735,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨(R u65 Z1681 65),Z4148,(R u65 Z1681 65),(R u65 Z1681 65)⟩,Z2273⟩,⟨⟨Z557,(R u121 Z2943 121),Z557,Z557⟩,⟨(R u120 Z1196 120),Z3896,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1822 u52 52),Z2376⟩,⟨⟨(R u7 Z700 7),Z3388,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u96 (R u91 Z1402 91) 96),Z3970,(R u96 (R u91 Z1402 91) 96),(R u96 (R u91 Z1402 91) 96)⟩,(R u70 Z1950 70),Z2479⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2682,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z902,Z3621,Z902,Z902⟩,⟨(R u96 (R u91 Z1561 91) 96),Z4082,(R u96 (R u91 Z1561 91) 96),(R u96 (R u91 Z1561 91) 96)⟩,(R Z2167 u122 122)⟩,⟨⟨Z443,Z2804,Z443,Z443⟩,⟨(R u6 Z1063 6),Z3776,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1716,Z2306⟩,⟨⟨Z590,Z3204,Z590,Z590⟩,⟨(R u121 (R u91 Z1255 91) 121),Z3916,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1844,Z2395⟩,⟨⟨Z735,Z3441,Z735,Z735⟩,⟨(R u96 Z1418 96),Z3992,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u71 Z1991 71),(R u57 Z2506 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2566 u58 58),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z802 1),Z3498,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1455,Z4014,Z1455,Z1455⟩,(R u120 Z2049 120)⟩,⟨⟨(R u71 Z308 71),Z2712,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z965,Z3665,Z965,Z965⟩,⟨(R u96 Z1619 96),Z4116,(R u96 Z1619 96),(R u96 Z1619 96)⟩,Z2214⟩,⟨⟨(R Z495 u27 27),Z2844,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u7 Z1113 7),Z3824,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1751,Z2337⟩,⟨⟨(R u6 Z635 6),Z3317,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1295 u58 58),Z3938,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1886,Z2425⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2606,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z840,Z3531,Z840,Z840⟩,⟨Z1488,Z4034,Z1488,Z1488⟩,(R u121 Z2096 121)⟩,⟨⟨Z368,(R Z2751 u125 125),Z368,Z368⟩,⟨Z999,Z3708,Z999,Z999⟩,⟨(R u1 Z1650 1),Z4134,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2260⟩,⟨⟨Z532,(R u120 Z2904 120),Z532,Z532⟩,⟨(R u71 Z1150 71),Z3876,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1786,Z2360⟩,⟨⟨(R u70 Z673 70),Z3352,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u91 Z1360 91),Z3958,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u6 Z1921 6),(R Z2459 u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2642 u123 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z880,Z3585,Z880,Z880⟩,⟨(R u96 Z1519 96),Z4054,(R u96 Z1519 96),(R u96 Z1519 96)⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u65 Z411 65),Z2784,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1035,Z3743,Z1035,Z1035⟩,⟨Z1687,Z4153,Z1687,Z1687⟩,Z2280⟩,⟨⟨Z565,(R (R (R Z3099 u122 122) u123 123) u128 128),Z565,Z565⟩,⟨(R u120 (R u96 Z1204 96) 120),Z3900,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,Z1826,Z2380⟩,⟨⟨(R u7 Z706 7),Z3415,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u96 (R u91 Z1406 91) 96),Z3976,(R u96 (R u91 Z1406 91) 96),(R u96 (R u91 Z1406 91) 96)⟩,(R u7 Z1962 7),(R Z2485 u128 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2686 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z924 u27 27),Z3632,(R Z924 u27 27),(R Z924 u27 27)⟩,⟨(R u96 (R u91 Z1565 91) 96),(R Z4087 u60 60),(R u96 (R u91 Z1565 91) 96),(R u96 (R u91 Z1565 91) 96)⟩,Z2181⟩,⟨⟨Z451,Z2819,Z451,Z451⟩,⟨(R u6 Z1074 6),Z3783,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1724,Z2315⟩,⟨⟨(R Z602 u5 5),(R (R Z3209 u122 122) u125 125),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1261 121),Z3920,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1849,Z2401⟩,⟨⟨Z752,Z3456,Z752,Z752⟩,⟨Z1428,Z3996,Z1428,Z1428⟩,(R u71 Z1999 71),(R u121 Z2522 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z2531 121),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z771 96),Z3471,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1434,Z4001,Z1434,Z1434⟩,Z2005⟩,⟨⟨(R u7 Z286 7),(R u120 Z2691 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z931,Z3644,Z931,Z931⟩,⟨(R u91 Z1571 91),Z4104,(R u91 Z1571 91),(R u91 Z1571 91)⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨Z460,(R Z2829 u56 56),Z460,Z460⟩,⟨(R u70 Z1089 70),Z3791,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1733,(R Z2326 u125 125)⟩,⟨⟨Z613,(R (R (R Z3233 u59 59) u61 61) u64 64),Z613,Z613⟩,⟨Z1274,Z3925,Z1274,Z1274⟩,Z1860,Z2412⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2573,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z811 1),Z3508,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1466,Z4021,Z1466,Z1466⟩,(R u57 Z2067 57)⟩,⟨⟨(R u71 Z313 71),(R Z2725 u61 61),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z976 u52 52),Z3684,(R Z976 u52 52),(R Z976 u52 52)⟩,⟨(R u96 Z1630 96),Z4122,(R u96 Z1630 96),(R u96 Z1630 96)⟩,(R Z2222 u123 123)⟩,⟨⟨Z507,Z2850,Z507,Z507⟩,⟨(R u7 Z1124 7),Z3837,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1763,Z2343⟩,⟨⟨(R u6 Z647 6),Z3322,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1317 u122 122),Z3943,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1900 u69 69),Z2432⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2618 u52 52) u59 59),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z856,Z3547,Z856,Z856⟩,⟨(R Z1502 u32 32),Z4040,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R u121 Z2106 121)⟩,⟨⟨(R u1 Z379 1),Z2760,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1004,Z3716,Z1004,Z1004⟩,⟨(R u1 Z1659 1),Z4140,(R u1 Z1659 1),(R u1 Z1659 1)⟩,Z2265⟩,⟨⟨(R Z549 u44 44),(R (R u120 Z2910 120) u128 128),(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1158,Z3881,Z1158,Z1158⟩,Z1798,Z2366⟩,⟨⟨Z682,Z3376,Z682,Z682⟩,⟨(R (R u91 Z1372 91) u123 123),Z3963,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u70 Z1938 70),Z2465⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2675,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z892,Z3596,Z892,Z892⟩,⟨Z1526,(R Z4060 u60 60),Z1526,Z1526⟩,Z2154⟩,⟨⟨Z425,(R u120 Z2790 120),Z425,Z425⟩,⟨Z1045,Z3758,Z1045,Z1045⟩,⟨Z1699,Z4160,Z1699,Z1699⟩,(R Z2297 u61 61)⟩,⟨⟨Z576,(R (R Z3104 u122 122) u128 128),Z576,Z576⟩,⟨(R u57 Z1226 57),Z3905,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1833,Z2387⟩,⟨⟨(R u71 Z721 71),Z3427,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u91 Z1411 91),Z3981,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u7 Z1973 7),(R u57 Z2493 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2547,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z778,Z3479,Z778,Z778⟩,⟨Z1442,Z4005,Z1442,Z1442⟩,(R Z2034 u56 56)⟩,⟨⟨(R u7 Z294 7),Z2700,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u91 Z939 91),Z3653,(R u91 Z939 91),(R u91 Z939 91)⟩,⟨Z1576,Z4108,Z1576,Z1576⟩,Z2198⟩,⟨⟨Z469,(R u120 Z2836 120),Z469,Z469⟩,⟨(R u70 Z1097 70),Z3805,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1743,Z2330⟩,⟨⟨Z622,Z3257,Z622,Z622⟩,⟨Z1281,Z3929,Z1281,Z1281⟩,(R Z1875 u5 5),Z2416⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2586,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z826 65),Z3514,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1477 u125 125),Z4025,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u57 Z2076 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2736,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z984,Z3696,Z984,Z984⟩,⟨(R (R u96 Z1637 96) u128 128),Z4126,(R (R u96 Z1637 96) u128 128),(R (R u96 Z1637 96) u128 128)⟩,Z2253⟩,⟨⟨(R u91 Z516 91),(R u120 Z2889 120),(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u7 Z1130 7),Z3854,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1774,Z2351⟩,⟨⟨(R u6 Z653 6),Z3328,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1321 u122 122),Z3947,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1905,Z2437⟩⟩,⟨⟨⟨Z161,Z2623,Z161,Z161⟩,⟨Z866,Z3566,Z866,Z866⟩,⟨(R u96 Z1511 96),(R Z4045 u60 60),(R u96 Z1511 96),(R u96 Z1511 96)⟩,Z2117⟩,⟨⟨(R u1 Z386 1),Z2771,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1017,Z3722,Z1017,Z1017⟩,⟨(R u65 Z1675 65),Z4145,(R u65 Z1675 65),(R u65 Z1675 65)⟩,Z2269⟩,⟨⟨(R Z553 u44 44),(R u57 Z2928 57),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u96 Z1191 96),Z3885,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1812,Z2371⟩,⟨⟨(R u7 Z694 7),Z3384,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1389,Z3967,Z1389,Z1389⟩,(R u70 Z1946 70),Z2472⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2679 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z897,Z3611,Z897,Z897⟩,⟨Z1550,Z4079,Z1550,Z1550⟩,(R Z2164 u122 122)⟩,⟨⟨Z437,(R u120 Z2794 120),Z437,Z437⟩,⟨(R Z1054 u69 69),Z3763,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1707,Z4167,Z1707,Z1707⟩,(R Z2302 u61 61)⟩,⟨⟨Z580,(R (R (R Z3180 u58 58) u61 61) u64 64),Z580,Z580⟩,⟨(R u121 Z1249 121),Z3911,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1839,Z2392⟩,⟨⟨(R u71 Z729 71),Z3436,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1415,Z3987,Z1415,Z1415⟩,(R u7 Z1978 7),(R u57 Z2502 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2562 u52 52) u58 58),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z792,Z3488,Z792,Z792⟩,⟨(R Z1452 u61 61),Z4011,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u120 Z2043 120)⟩,⟨⟨(R u71 Z301 71),Z2706,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z953,Z3660,Z953,Z953⟩,⟨(R u96 Z1615 96),Z4113,(R u96 Z1615 96),(R u96 Z1615 96)⟩,Z2205⟩,⟨⟨Z478,(R u120 Z2840 120),Z478,Z478⟩,⟨(R u70 Z1103 70),Z3818,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1747,Z2334⟩,⟨⟨(R Z630 u69 69),(R (R Z3261 u125 125) u128 128),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1292 u58 58),Z3935,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1881,Z2421⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2592 u122 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u65 Z834 65),Z3521,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1481,Z4030,Z1481,Z1481⟩,(R u57 Z2083 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z2747 u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z990,Z3703,Z990,Z990⟩,⟨(R u1 Z1644 1),Z4131,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2257⟩,⟨⟨Z528,(R u120 Z2897 120),Z528,Z528⟩,⟨(R u71 Z1144 71),Z3873,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1780,Z2357⟩,⟨⟨(R u70 Z667 70),Z3337,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u91 Z1353 91),Z3955,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u6 Z1915 6),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨⟨Z188,Z2636,Z188,Z188⟩,⟨Z875,Z3581,Z875,Z875⟩,⟨Z1516,Z4051,Z1516,Z1516⟩,Z2135⟩,⟨⟨(R u65 Z403 65),(R u120 Z2781 120),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1027 u5 5),Z3737,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R u65 Z1682 65),(R Z4150 u60 60),(R u65 Z1682 65),(R u65 Z1682 65)⟩,Z2274⟩,⟨⟨Z560,(R u121 Z2944 121),Z560,Z560⟩,⟨(R u120 (R u96 Z1198 96) 120),Z3897,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,(R (R Z1823 u44 44) u52 52),Z2377⟩,⟨⟨(R u7 Z701 7),Z3390,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u91 Z1403 91),(R Z3973 u60 60),(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u70 Z1951 70),(R Z2482 u128 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2683,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z905,Z3623,Z905,Z905⟩,⟨(R u96 Z1562 96),Z4083,(R u96 Z1562 96),(R u96 Z1562 96)⟩,(R Z2168 u122 122)⟩,⟨⟨Z446,Z2806,Z446,Z446⟩,⟨(R u6 Z1065 6),Z3778,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1720,Z2307⟩,⟨⟨Z596,(R (R (R Z3205 u122 122) u125 125) u128 128),Z596,Z596⟩,⟨(R u121 (R u91 Z1257 91) 121),Z3917,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1846,Z2396⟩,⟨⟨Z739,Z3443,Z739,Z739⟩,⟨(R u96 Z1419 96),Z3993,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u71 Z1993 71),Z2511⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2567 u52 52) u58 58),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z804 1),Z3500,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1457,Z4015,Z1457,Z1457⟩,(R u120 Z2051 120)⟩,⟨⟨(R u71 Z309 71),Z2713,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z972,Z3666,Z972,Z972⟩,⟨(R u96 Z1621 96),Z4117,(R u96 Z1621 96),(R u96 Z1621 96)⟩,(R Z2217 u123 123)⟩,⟨⟨(R Z500 u27 27),Z2845,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u7 Z1116 7),Z3825,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1752,Z2339⟩,⟨⟨(R u6 Z638 6),Z3318,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1301,Z3939,Z1301,Z1301⟩,Z1889,Z2427⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2607,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z845,Z3534,Z845,Z845⟩,⟨Z1490,Z4036,Z1490,Z1490⟩,(R u121 Z2098 121)⟩,⟨⟨(R u1 Z370 1),(R Z2752 u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1000,Z3710,Z1000,Z1000⟩,⟨(R u1 Z1653 1),Z4135,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2261⟩,⟨⟨Z533,(R (R u120 Z2906 120) u128 128),Z533,Z533⟩,⟨(R u71 Z1152 71),Z3877,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1789,Z2361⟩,⟨⟨(R u70 Z674 70),Z3353,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u91 Z1362 91),Z3959,(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R u6 Z1923 6),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2644 u123 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z882,Z3589,Z882,Z882⟩,⟨(R u96 Z1520 96),Z4055,(R u96 Z1520 96),(R u96 Z1520 96)⟩,(R Z2142 u58 58)⟩,⟨⟨(R u65 Z412 65),Z2785,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1037,Z3746,Z1037,Z1037⟩,⟨Z1693,(R Z4155 u60 60),Z1693,Z1693⟩,Z2281⟩,⟨⟨Z566,(R (R (R Z3100 u122 122) u123 123) u128 128),Z566,Z566⟩,⟨(R u120 (R u96 Z1207 96) 120),Z3901,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,Z1827,Z2381⟩,⟨⟨Z709,Z3417,Z709,Z709⟩,⟨(R u96 (R u91 Z1407 91) 96),Z3977,(R u96 (R u91 Z1407 91) 96),(R u96 (R u91 Z1407 91) 96)⟩,(R u7 Z1965 7),(R Z2486 u128 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2687,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z925,Z3633,Z925,Z925⟩,⟨(R u96 (R u91 Z1566 91) 96),Z4088,(R u96 (R u91 Z1566 91) 96),(R u96 (R u91 Z1566 91) 96)⟩,Z2183⟩,⟨⟨Z453,Z2820,Z453,Z453⟩,⟨(R u6 Z1076 6),Z3784,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1725,Z2317⟩,⟨⟨Z607,(R (R Z3210 u122 122) u128 128),Z607,Z607⟩,⟨Z1269,Z3921,Z1269,Z1269⟩,Z1850,Z2404⟩,⟨⟨(R Z760 u32 32),Z3458,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1429,Z3997,Z1429,Z1429⟩,(R u71 Z2000 71),(R u121 Z2523 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z2532 121),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z772,Z3472,Z772,Z772⟩,⟨Z1436,Z4002,Z1436,Z1436⟩,Z2011⟩,⟨⟨(R u7 Z287 7),(R u120 Z2692 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u91 Z933 91),Z3645,(R u91 Z933 91),(R u91 Z933 91)⟩,⟨(R u91 Z1572 91),Z4105,(R u91 Z1572 91),(R u91 Z1572 91)⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z463,(R u120 Z2833 120),Z463,Z463⟩,⟨(R u70 Z1091 70),Z3792,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1736,(R Z2327 u125 125)⟩,⟨⟨Z616,(R (R (R Z3234 u59 59) u61 61) u64 64),Z616,Z616⟩,⟨Z1275,Z3926,Z1275,Z1275⟩,Z1866,Z2413⟩⟩,⟨⟨⟨Z35,Z2579,Z35,Z35⟩,⟨Z814,Z3509,Z814,Z814⟩,⟨Z1468,Z4022,Z1468,Z1468⟩,(R u57 Z2070 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2726 u61 61),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z977 u52 52),Z3689,(R Z977 u52 52),(R Z977 u52 52)⟩,⟨(R u96 Z1634 96),Z4123,(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2250⟩,⟨⟨(R u91 Z510 91),Z2858,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u7 Z1126 7),Z3839,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1768,Z2345⟩,⟨⟨(R u6 Z648 6),Z3323,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1318 u122 122),Z3944,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1901 u69 69),Z2433⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z2619 u52 52) u59 59),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z858,Z3550,Z858,Z858⟩,⟨(R u96 Z1508 96),Z4041,(R u96 Z1508 96),(R u96 Z1508 96)⟩,(R u121 Z2107 121)⟩,⟨⟨(R u1 Z382 1),Z2761,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1006,Z3718,Z1006,Z1006⟩,⟨Z1661,Z4141,Z1661,Z1661⟩,Z2266⟩,⟨⟨(R Z550 u44 44),(R (R u120 Z2911 120) u128 128),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1163,Z3882,Z1163,Z1163⟩,Z1799,Z2367⟩,⟨⟨Z686,Z3378,Z686,Z686⟩,⟨(R (R u91 Z1373 91) u123 123),Z3964,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u70 Z1940 70),Z2466⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2676,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z894,Z3602,Z894,Z894⟩,⟨Z1532,Z4061,Z1532,Z1532⟩,Z2156⟩,⟨⟨Z431,(R u120 Z2791 120),Z431,Z431⟩,⟨Z1048,Z3759,Z1048,Z1048⟩,⟨Z1701,Z4161,Z1701,Z1701⟩,(R Z2299 u61 61)⟩,⟨⟨Z577,Z3158,Z577,Z577⟩,⟨(R u57 Z1234 57),Z3906,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1836,Z2388⟩,⟨⟨(R u71 Z723 71),Z3432,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u96 Z1412 96),Z3982,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u7 Z1974 7),(R u57 Z2496 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2548,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z781 96),Z3481,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨Z1445,Z4006,Z1445,Z1445⟩,(R Z2035 u56 56)⟩,⟨⟨(R u7 Z295 7),Z2701,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u91 Z942 91),Z3654,(R u91 Z942 91),(R u91 Z942 91)⟩,⟨(R u91 Z1578 91),(R Z4110 u60 60),(R u91 Z1578 91),(R u91 Z1578 91)⟩,Z2200⟩,⟨⟨Z472,(R u120 Z2837 120),Z472,Z472⟩,⟨(R u70 Z1099 70),Z3806,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1744,Z2331⟩,⟨⟨Z625,(R (R (R Z3258 u123 123) u125 125) u128 128),Z625,Z625⟩,⟨Z1283,Z3930,Z1283,Z1283⟩,(R Z1876 u5 5),Z2418⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2588 u122 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u65 Z828 65),Z3515,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1478 u125 125),Z4026,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u57 Z2078 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2738,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z986,Z3697,Z986,Z986⟩,⟨(R (R u96 Z1638 96) u128 128),Z4127,(R (R u96 Z1638 96) u128 128),(R (R u96 Z1638 96) u128 128)⟩,Z2254⟩,⟨⟨(R u91 Z519 91),(R u120 Z2891 120),(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1132,Z3861,Z1132,Z1132⟩,Z1775,Z2353⟩,⟨⟨Z656,Z3331,Z656,Z656⟩,⟨(R u91 Z1349 91),Z3948,(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R u6 Z1909 6),Z2439⟩⟩,⟨⟨⟨Z163,Z2624,Z163,Z163⟩,⟨Z868,Z3568,Z868,Z868⟩,⟨Z1512,Z4046,Z1512,Z1512⟩,Z2122⟩,⟨⟨(R u65 Z396 65),(R Z2776 u56 56),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1019,Z3724,Z1019,Z1019⟩,⟨(R u65 Z1676 65),Z4146,(R u65 Z1676 65),(R u65 Z1676 65)⟩,Z2271⟩,⟨⟨Z554,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z554,Z554⟩,⟨(R u120 Z1193 120),Z3886,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R (R Z1820 u44 44) u52 52),Z2372⟩,⟨⟨(R u7 Z695 7),Z3385,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R (R Z1398 u27 27) u32 32) u60 60),Z3968,(R (R (R Z1398 u27 27) u32 32) u60 60),(R (R (R Z1398 u27 27) u32 32) u60 60)⟩,(R u70 Z1947 70),Z2474⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2680 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z898,Z3613,Z898,Z898⟩,⟨(R (R Z1555 u27 27) u32 32),Z4080,(R (R Z1555 u27 27) u32 32),(R (R Z1555 u27 27) u32 32)⟩,Z2165⟩,⟨⟨Z440,Z2796,Z440,Z440⟩,⟨(R Z1056 u69 69),Z3767,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1710,Z2303⟩,⟨⟨Z583,(R (R (R Z3181 u58 58) u61 61) u64 64),Z583,Z583⟩,⟨(R u121 Z1251 121),Z3912,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1841,Z2393⟩,⟨⟨(R u71 Z730 71),Z3437,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1416,Z3988,Z1416,Z1416⟩,Z1979,(R u57 Z2503 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2563 u52 52) u58 58),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z795 1),Z3491,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1453 u61 61),Z4012,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u120 Z2045 120)⟩,⟨⟨(R u71 Z302 71),Z2707,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z954,Z3661,Z954,Z954⟩,⟨(R u96 Z1616 96),Z4114,(R u96 Z1616 96),(R u96 Z1616 96)⟩,Z2209⟩,⟨⟨Z481,(R u120 Z2841 120),Z481,Z481⟩,⟨Z1105,Z3820,Z1105,Z1105⟩,Z1748,Z2335⟩,⟨⟨(R Z631 u69 69),(R (R Z3262 u123 123) u128 128),(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1293 u58 58),Z3936,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1883,Z2422⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2593 u122 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u65 Z835 65),Z3522,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1486,Z4031,Z1486,Z1486⟩,Z2086⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z2748 u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z995,Z3706,Z995,Z995⟩,⟨(R u1 Z1647 1),Z4132,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2258⟩,⟨⟨Z529,(R u120 Z2898 120),Z529,Z529⟩,⟨(R u71 Z1146 71),Z3874,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1783,Z2358⟩,⟨⟨(R u70 Z668 70),Z3339,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u91 Z1356 91),Z3956,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u6 Z1918 6),(R Z2457 u44 44)⟩⟩,⟨⟨⟨Z189,Z2639,Z189,Z189⟩,⟨Z876,Z3582,Z876,Z876⟩,⟨Z1517,Z4052,Z1517,Z1517⟩,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R u65 Z405 65),(R u120 Z2782 120),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1032,Z3739,Z1032,Z1032⟩,⟨(R u65 Z1684 65),Z4151,(R u65 Z1684 65),(R u65 Z1684 65)⟩,Z2275⟩,⟨⟨Z562,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z562,Z562⟩,⟨(R u96 Z1200 96),Z3898,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R (R Z1824 u44 44) u52 52),Z2378⟩,⟨⟨(R u7 Z703 7),Z3412,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u91 Z1404 91),(R Z3974 u60 60),(R u91 Z1404 91),(R u91 Z1404 91)⟩,Z1952,Z2483⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z2684 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z911,Z3625,Z911,Z911⟩,⟨(R u96 Z1563 96),Z4084,(R u96 Z1563 96),(R u96 Z1563 96)⟩,(R Z2169 u122 122)⟩,⟨⟨Z448,Z2817,Z448,Z448⟩,⟨(R u6 Z1067 6),Z3780,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1721,Z2309⟩,⟨⟨Z599,(R (R (R Z3206 u122 122) u125 125) u128 128),Z599,Z599⟩,⟨(R u121 (R u91 Z1258 91) 121),Z3918,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1847,Z2398⟩,⟨⟨Z743,Z3445,Z743,Z743⟩,⟨(R u96 Z1420 96),Z3994,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u71 Z1994 71),(R u121 Z2516 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2568,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z806 1),Z3501,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1460,Z4016,Z1460,Z1460⟩,(R u120 Z2054 120)⟩,⟨⟨(R u71 Z310 71),(R Z2721 u61 61),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z973 u52 52),Z3668,(R Z973 u52 52),(R Z973 u52 52)⟩,⟨(R u96 Z1624 96),Z4118,(R u96 Z1624 96),(R u96 Z1624 96)⟩,(R Z2219 u123 123)⟩,⟨⟨(R u91 Z503 91),Z2846,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u7 Z1118 7),Z3830,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1754,Z2340⟩,⟨⟨(R u6 Z641 6),Z3319,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1306,Z3940,Z1306,Z1306⟩,Z1890,Z2429⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2615 u52 52) u59 59),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z847,Z3540,Z847,Z847⟩,⟨Z1491,Z4037,Z1491,Z1491⟩,(R u121 Z2100 121)⟩,⟨⟨(R u1 Z373 1),Z2753,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1001,Z3712,Z1001,Z1001⟩,⟨(R u1 Z1655 1),(R Z4137 u60 60),(R u1 Z1655 1),(R u1 Z1655 1)⟩,Z2262⟩,⟨⟨Z535,(R (R u120 Z2907 120) u128 128),Z535,Z535⟩,⟨(R u71 Z1153 71),Z3878,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1794,Z2362⟩,⟨⟨(R u70 Z676 70),Z3372,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u91 Z1365 91),Z3960,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u6 Z1924 6),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2645 u123 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z884,Z3591,Z884,Z884⟩,⟨(R u96 Z1522 96),Z4056,(R u96 Z1522 96),(R u96 Z1522 96)⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨Z417,Z2786,Z417,Z417⟩,⟨Z1039,Z3749,Z1039,Z1039⟩,⟨Z1695,Z4156,Z1695,Z1695⟩,Z2283⟩,⟨⟨Z569,(R (R (R Z3101 u122 122) u123 123) u128 128),Z569,Z569⟩,⟨Z1216,Z3902,Z1216,Z1216⟩,Z1828,Z2382⟩,⟨⟨(R u71 Z714 71),Z3422,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u96 (R u91 Z1408 91) 96),Z3978,(R u96 (R u91 Z1408 91) 96),(R u96 (R u91 Z1408 91) 96)⟩,(R u7 Z1967 7),(R Z2487 u128 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2688,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u91 Z926 91),Z3635,(R u91 Z926 91),(R u91 Z926 91)⟩,⟨(R u96 (R u91 Z1567 91) 96),Z4089,(R u96 (R u91 Z1567 91) 96),(R u96 (R u91 Z1567 91) 96)⟩,Z2185⟩,⟨⟨Z454,Z2821,Z454,Z454⟩,⟨(R u6 Z1077 6),Z3786,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1727,(R Z2323 u125 125)⟩,⟨⟨Z609,Z3211,Z609,Z609⟩,⟨Z1270,Z3922,Z1270,Z1270⟩,Z1851,Z2409⟩,⟨⟨(R Z763 u32 32),Z3467,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1430,Z3998,Z1430,Z1430⟩,(R u71 Z2002 71),(R u121 Z2525 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457882 ok2457882)
