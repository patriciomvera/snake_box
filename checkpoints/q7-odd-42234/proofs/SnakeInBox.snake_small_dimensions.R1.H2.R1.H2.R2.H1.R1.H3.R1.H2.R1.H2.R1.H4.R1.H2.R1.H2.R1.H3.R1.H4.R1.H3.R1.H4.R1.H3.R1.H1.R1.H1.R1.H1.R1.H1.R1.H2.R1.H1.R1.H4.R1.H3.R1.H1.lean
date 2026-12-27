import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (lf 128104984289445) (lf 1153025970560958624) (lf 139103053717709)) (node (node (lf 117110136316053) (lf 3244397) (lf 117110136316053) (lf 117110136316053)) (lf 11745452199) (lf 128107668906181) (lf 811075)) (node (node (lf 2214830107) (lf 136351925076026) (lf 2214830107) (lf 2214830107)) (lf 9076626847213796245654) (lf 13893198023) (lf 131407411962059)) (node (lf 11476967587) (lf 68723570810909) (lf 14564270233) (lf 136905775456441))) (node (node (node (lf 13423149193) (lf 3195157) (lf 13423149193) (lf 13423149193)) (lf 10994736881380318609451) (lf 1017924579749298371) (lf 12913153249393756454942)) (node (node (lf 12282175639) (lf 125354526933016) (lf 12282175639) (lf 12282175639)) (lf 3959857203) (lf 113813212455107) (lf 59380406698020)) (node (node (lf 14832378013) (lf 138552693194836) (lf 14832378013) (lf 14832378013)) (lf 101717107974297) (lf 123159329751244) (lf 68726792429613)) (node (lf 55528894341157) (lf 16980091037) (lf 423388948615282762) (lf 68726725247036))) (node (node (node (lf 1812111379) (lf 3227943) (lf 1812111379) (lf 1812111379)) (lf 3020251173) (lf 117111747289283) (lf 17114587295)) (node (node (lf 88520954929289) (lf 136350717116456) (lf 88520954929289) (lf 88520954929289)) (lf 12550824083) (lf 6241755211) (lf 1062975421309026468)) (node (node (lf 10805829787) (lf 1867876) (lf 10805829787) (lf 10805829787)) (lf 16711622809) (lf 50583239688212) (lf 1135037413527748780)) (node (lf 1026919682362613922) (lf 12819325087) (lf 53332555817045) (lf 69826371108926))) (node (node (node (lf 46732801122323) (lf 3342661) (lf 46732801122323) (lf 46732801122323)) (lf 15906218149) (lf 113812943986883) (lf 141302345474265)) (node (node (lf 10404224882845128286226) (lf 116560447045686) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996881045) (lf 15906480325) (lf 1925227)) (node (lf 10805829789) (lf 105015911276715) (lf 16577716375) (lf 811091)) (node (lf 95668787273890) (lf 17248542909) (lf 105180088500219139439820828) (lf 17249067261)))) (node (node (node (node (lf 1335443) (lf 3178765) (lf 1335443) (lf 1335443)) (lf 128105521225897) (lf 5033730115) (lf 9298167940976811344028)) (node (node (lf 954862087250813074) (lf 3342703) (lf 954862087250813074) (lf 954862087250813074)) (lf 16040452263) (lf 8560262142083443769540) (lf 15772459235)) (node (node (lf 2214830101) (lf 119860189937736) (lf 2214830101) (lf 2214830101)) (lf 31339772813353) (lf 16040714439) (lf 1071986469458690250)) (node (lf 12013854883) (lf 12685107373) (lf 123709622493337) (lf 141303956054201))) (node (node (node (lf 1417373) (lf 3227927) (lf 1417373) (lf 1417373)) (lf 129204227498147) (lf 46734412128323) (lf 123710025195679)) (node (node (lf 819742003801809042) (lf 138548666662936) (lf 819742003801809042) (lf 819742003801809042)) (lf 3691405347) (lf 129206375243971) (lf 128108474425541)) (node (node (lf 8117414157133615939732) (lf 128657491050586) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622839) (lf 5704933395) (lf 139104127639781)) (node (lf 95119098552483) (lf 1564735) (lf 423388398255423514) (lf 140754468831452))) (node (node (node (lf 5570224147) (lf 3309867) (lf 5570224147) (lf 5570224147)) (lf 4094042157) (lf 125907840344261) (lf 53332690051105)) (node (node (lf 119307817394325) (lf 102266661453876) (lf 119307817394325) (lf 119307817394325)) (lf 33538661834789) (lf 7315529805) (lf 6577242150)) (node (node (lf 10671579287) (lf 136355146301546) (lf 10671579287) (lf 10671579287)) (lf 34638710399019) (lf 121510330671253) (lf 7449960495)) (node (lf 30239321546787) (lf 17114325175) (lf 51133398294605) (lf 141304358887615))) (node (node (node (lf 46732801187861) (lf 3195211) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 113263121064130) (lf 9445746397716005191888)) (node (node (lf 102814874558611) (lf 128655075131446) (lf 102814874558611) (lf 102814874558611)) (lf 846776247694688404) (lf 5436465227) (lf 59930565173291)) (node (lf 10805813401) (lf 855787295844221098) (lf 135254830153878) (lf 2023651)) (node (lf 1384489) (lf 17248542881) (lf 139103322218715) (lf 141304224751841)))) (node (node (node (node (lf 1122313) (lf 3293453) (lf 1122313) (lf 1122313)) (lf 8560081976655523119240) (lf 5570617411) (lf 1826911)) (node (node (lf 30238247673875) (lf 92369177608216) (lf 30238247673875) (lf 30238247673875)) (lf 167129056133164) (lf 8560262142083443769480) (lf 15772442787)) (node (node (lf 6241624093) (lf 138551887888456) (lf 6241624093) (lf 6241624093)) (lf 66524279136297) (lf 53331750395977) (lf 1071985919098699946)) (node (lf 8338730055520019054755) (lf 103916399665309) (lf 136904298930377) (lf 1153058410315055288))) (node (node (node (lf 385055) (lf 3277083) (lf 385055) (lf 385055)) (lf 129205167055019) (lf 55531042054213) (lf 140202833862863)) (node (node (lf 252219172996694036) (lf 102265856147496) (lf 252219172996694036) (lf 252219172996694036)) (lf 12282405043) (lf 129207314800843) (lf 125909316706469)) (node (node (lf 4228128799) (lf 139652607492186) (lf 4228128799) (lf 4228128799)) (lf 12416622761) (lf 1744981) (lf 139104127639725)) (node (lf 125905692565667) (lf 69823216705583) (lf 122610245001371) (lf 1153060608667254972))) (node (node (node (lf 12013707411) (lf 3178813) (lf 12013707411) (lf 12013707411)) (lf 11879686315) (lf 1026932878649893058) (lf 53332622835744)) (node (node (lf 7969822190145161576596) (lf 125356405981236) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 270246767524986916) (lf 14027432139) (lf 136904835899561)) (node (node (lf 14966579351) (lf 2064508) (lf 14966579351) (lf 14966579351)) (lf 279256166205636650) (lf 120960574849172) (lf 8523735087)) (node (lf 3691307043) (lf 105015911309471) (lf 68725718605853) (lf 140203773386943))) (node (node (node (lf 86321931657363) (lf 3342673) (lf 86321931657363) (lf 86321931657363)) (lf 7449468971) (lf 43985364615176) (lf 9445746397715736690848)) (node (node (lf 120407194820755) (lf 139650191573046) (lf 120407194820755) (lf 120407194820755)) (lf 279253966913945622) (lf 6375989323) (lf 495455339820105770)) (node (lf 1335331) (lf 855786745484361882) (lf 15101272277) (lf 17114800375)) (node (lf 252224121671548936) (lf 17248526513) (lf 121510733455517) (lf 1157564759124410592)))) (node (node (node (node (lf 145140367032329) (lf 3244303) (lf 145140367032329) (lf 145140367032329)) (lf 1400875) (lf 15235326147) (lf 69825498701903)) (node (node (lf 100615582834835) (lf 109961363914776) (lf 100615582834835) (lf 100615582834835)) (lf 11879686313) (lf 58829979639883) (lf 59930162520101)) (node (node (lf 12684861595) (lf 125358553464916) (lf 12684861595) (lf 12684861595)) (lf 66524279119897) (lf 123709085573325) (lf 59930565189677)) (node (lf 55528894275619) (lf 12685058221) (lf 9150593986187708924056) (lf 8389492828))) (node (node (node (lf 1695919) (lf 3178789) (lf 1695919) (lf 1695919)) (lf 1053944579064430763) (lf 11953940565911115702338) (lf 14967070879)) (node (node (lf 88520954929301) (lf 123156577386536) (lf 88520954929301) (lf 88520954929301)) (lf 12550856883) (lf 1053962173398221003) (lf 130307497435301)) (node (node (lf 6375596059) (lf 136354475212896) (lf 6375596059) (lf 6375596059)) (lf 136901614280873) (lf 50583239802948) (lf 1135037413930598572)) (node (lf 125906229469349) (lf 11732412989545260630046) (lf 999920078253801626) (lf 8523726910))) (node (node (node (lf 801725406134829203) (lf 3309887) (lf 801725406134829203) (lf 801725406134829203)) (lf 11879686309) (lf 1630279) (lf 141302345490649)) (node (node (lf 1269787) (lf 138550545711156) (lf 1269787) (lf 1269787)) (lf 270246767524872212) (lf 14027432133) (lf 136355080077480)) (node (node (lf 53328528793625) (lf 139654889193596) (lf 53328528793625) (lf 53328528793625)) (lf 105016045559987) (lf 14564253847) (lf 139654017663182)) (node (lf 100616656707747) (lf 140200551833775) (lf 68725987057741) (lf 1153061708313116862))) (node (node (node (lf 117108525670547) (lf 3342685) (lf 117108525670547) (lf 117108525670547)) (lf 11879702699) (lf 114912455614601) (lf 7181475939)) (node (node (lf 981871590655615122) (lf 123157785346106) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 14027448523) (lf 131407546245323)) (node (lf 2886000675) (lf 68723570860085) (lf 15101272265) (lf 17114783927)) (node (lf 128104447402149) (lf 855787295642878112) (lf 139103322218709) (lf 3219847))))) (node (node (node (node (node (lf 548883) (lf 3178761) (lf 548883) (lf 548883)) (lf 101716168319113) (lf 1153024871049330848) (lf 139103053717661)) (node (node (lf 117110136348821) (lf 3309933) (lf 117110136348821) (lf 117110136348821)) (lf 12819226795) (lf 128106595131529) (lf 811043)) (node (node (lf 1946378261) (lf 138550948364346) (lf 1946378261) (lf 1946378261)) (lf 9076653869361651826838) (lf 14966972619) (lf 131407411962027)) (node (lf 12013838499) (lf 11658617006051033448476) (lf 16711884953) (lf 136905775325369))) (node (node (node (lf 630813) (lf 3227925) (lf 630813) (lf 630813)) (lf 102816082665643) (lf 1613893) (lf 15101321435)) (node (node (lf 10671546515) (lf 128653061865496) (lf 10671546515) (lf 10671546515)) (lf 3557187619) (lf 120410416455883) (lf 55531914428452)) (node (node (lf 12684861589) (lf 139652204838996) (lf 12684861589) (lf 12684861589)) (lf 136901614297269) (lf 123159329734856) (lf 13429720636300764741676)) (node (lf 10773132750418941878306) (lf 139100905971885) (lf 423388948615282714) (lf 141304224653533))) (node (node (node (lf 3422724115) (lf 3162411) (lf 3422724115) (lf 3422724115)) (lf 4094009387) (lf 125907840311491) (lf 9371954918371161129118)) (node (node (lf 119307280507017) (lf 138549740404776) (lf 119307280507017) (lf 119307280507017)) (lf 6863008549520194945170) (lf 7315497035) (lf 1062977070777794724)) (node (node (lf 10805829783) (lf 138553766936676) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 121510599237829) (lf 1957999)) (node (lf 1026919682631049378) (lf 17114325179) (lf 53332555817037) (lf 141304358953199))) (node (node (node (lf 29139004497941) (lf 3227975) (lf 29139004497941) (lf 29139004497941)) (lf 15906349229) (lf 13490512067) (lf 141302345474257)) (node (node (lf 10404368998033204142098) (lf 119858981978166) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163571364) (lf 15906611405) (lf 61030211084363)) (node (lf 10805829785) (lf 105015911276699) (lf 16577519767) (lf 811059)) (node (lf 100066833784994) (lf 12819308705) (lf 105181121531399715726917660) (lf 141304358969569)))) (node (node (node (node (lf 1597587) (lf 3195149) (lf 1597587) (lf 1597587)) (lf 128104984289417) (lf 5570601027) (lf 9298167940976811278492)) (node (node (lf 954862087519248530) (lf 3252619) (lf 954862087519248530) (lf 954862087519248530)) (lf 16040583343) (lf 7969930299079227113608) (lf 15369789635)) (node (node (lf 4093911069) (lf 123158724870216) (lf 4093911069) (lf 4093911069)) (lf 31339772813337) (lf 16040845519) (lf 1071986469458690218)) (node (lf 15235080355) (lf 12685107357) (lf 136903762026697) (lf 136904835801273))) (node (node (node (lf 1679517) (lf 3277079) (lf 1679517) (lf 1679517)) (lf 129205167038635) (lf 55531042021443) (lf 15101321423)) (node (node (lf 1253401) (lf 139648178307096) (lf 1253401) (lf 1253401)) (lf 3691405331) (lf 129207314784459) (lf 128108474425509)) (node (node (lf 1302559) (lf 1785946) (lf 1302559) (lf 1302559)) (lf 101717107875993) (lf 6107586627) (lf 130307900350669)) (node (lf 99517145063587) (lf 34638576148527) (lf 122610379350219) (lf 140754468831420))) (node (node (node (lf 3025491222364862709779) (lf 3178801) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4094009381) (lf 125908377215173) (lf 53332555735073)) (node (node (lf 101715094446217) (lf 116560312827956) (lf 101715094446217) (lf 101715094446217)) (lf 33538661834773) (lf 6241755205) (lf 7382548518)) (node (node (lf 12819095707) (lf 138554169589866) (lf 12819095707) (lf 12819095707)) (lf 34638710399003) (lf 120960776315076) (lf 69826438324303)) (node (lf 2751782947) (lf 17114325167) (lf 68725718605909) (lf 141304358756543))) (node (node (node (lf 10182836931263069331474) (lf 3244363) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 7449485359) (lf 1646665) (lf 8302034753247350751392)) (node (node (lf 120407060603027) (lf 1490998) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163456660) (lf 5436465223) (lf 61030076801099)) (node (lf 15100813469) (lf 855787295844221082) (lf 135254427353238) (lf 2023603)) (node (lf 22542605918217) (lf 12685090977) (lf 123709890977949) (lf 17249050873)))) (node (node (node (node (lf 40134926082057) (lf 3326221) (lf 40134926082057) (lf 40134926082057)) (lf 8560118005452542083208) (lf 6644359235) (lf 53332690034767)) (node (node (lf 30238650343447) (lf 98966247473176) (lf 30238650343447) (lf 30238650343447)) (lf 97318524526761) (lf 8560262142083443753096) (lf 1053967672365564066)) (node (node (lf 3394471143134332141588) (lf 139651399532616) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 66524279136281) (lf 1513254010252525640) (lf 1941613)) (node (lf 1351717) (lf 139100906021045) (lf 123709622395033) (lf 1121531562716496056))) (node (node (node (lf 148439304618014) (lf 3178785) (lf 148439304618014) (lf 148439304618014)) (lf 129205167022243) (lf 55531042086981) (lf 140202833862815)) (node (node (lf 252215324504653832) (lf 109962437656616) (lf 252215324504653832) (lf 252215324504653832)) (lf 12550840499) (lf 129207314768067) (lf 130307766132933)) (node (node (lf 6375612447) (lf 125359358771296) (lf 6375612447) (lf 6375612447)) (lf 12416622745) (lf 51132995625029) (lf 139104127590605)) (node (lf 125906229436579) (lf 69823216705567) (lf 122060556427466) (lf 2089087))) (node (node (node (lf 10403111059) (lf 3277117) (lf 10403111059) (lf 10403111059)) (lf 11611234469) (lf 1026937276696404162) (lf 53332488618016)) (node (node (lf 7969822186296669536392) (lf 128654940913716) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 270246767524986900) (lf 13758980293) (lf 128108474212521)) (node (node (lf 14966841503) (lf 2080894) (lf 14966841503) (lf 14966841503)) (lf 279256166205636634) (lf 16577716441) (lf 13503584176538449985582)) (node (lf 3691372583) (lf 140200551866551) (lf 53332555767885) (lf 1153061708850118878))) (node (node (node (lf 99516071190675) (lf 3162451) (lf 99516071190675) (lf 99516071190675)) (lf 4228243495) (lf 119310502125765) (lf 9445746396616225063072)) (node (node (lf 120409073901723) (lf 109963645616186) (lf 120409073901723) (lf 120409073901723)) (lf 252231819058266134) (lf 6375989319) (lf 486447590205374506)) (node (lf 2617548835) (lf 1548349) (lf 14564368585) (lf 2040055)) (node (lf 252227970163589128) (lf 17248526497) (lf 139103053766861) (lf 3162371)))) (node (node (node (node (lf 110512261243017) (lf 3260687) (lf 110512261243017) (lf 110512261243017)) (lf 58827831861283) (lf 13624729795) (lf 69825498701855)) (node (node (lf 10268893331) (lf 116558433779736) (lf 10268893331) (lf 10268893331)) (lf 97318457409704) (lf 58829979607107) (lf 55531981545509)) (node (node (lf 14832345243) (lf 128657088397396) (lf 14832345243) (lf 14832345243)) (lf 66524279021593) (lf 123709085573321) (lf 68726792478797)) (node (lf 29140078370853) (lf 12685058205) (lf 1794139) (lf 8389492796))) (node (node (node (lf 13825851550) (lf 3195173) (lf 13825851550) (lf 13825851550)) (lf 1053944578930204834) (lf 112713432342723) (lf 140202699612367)) (node (node (lf 84122774184073) (lf 125355600674856) (lf 84122774184073) (lf 84122774184073)) (lf 12282388643) (lf 1679437) (lf 1062977070778040516)) (node (node (lf 4228112407) (lf 138553498501216) (lf 4228112407) (lf 4228112407)) (lf 136901614280857) (lf 50583239802900) (lf 1067481769849749676)) (node (lf 125906229502117) (lf 11732696719070832476190) (lf 120960977551514) (lf 8523595838))) (node (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (lf 12685025453) (lf 4899528771) (lf 123710025179297)) (node (node (lf 50031738724379) (lf 139650057355316) (lf 50031738724379) (lf 50031738724379)) (lf 101716973740197) (lf 14832771277) (lf 128108407095464)) (node (lf 53328528777241) (lf 105016045559963) (lf 16577667223) (lf 139654017663150)) (node (lf 100617059377319) (lf 140200551833759) (lf 68725987057693) (lf 1148553160883421374))) (node (node (node (lf 117110136283283) (lf 3277151) (lf 117110136283283) (lf 117110136283283)) (lf 11879702695) (lf 128107668906183) (lf 6778806339)) (node (node (lf 981886983952629915) (lf 125356808634426) (lf 981886983952629915) (lf 981886983952629915)) (lf 7010591510958326464662) (lf 14027448519) (lf 131407546245291)) (node (lf 6644097059) (lf 68723570860077) (lf 16711950553) (lf 2023607)) (node (lf 101716705222823) (lf 1153025970829459632) (lf 123709890928797) (lf 3227907))))) (node (node (node (node (node (lf 548899) (lf 3211529) (lf 548899) (lf 548899)) (lf 128105521160357) (lf 1597507) (lf 9298167940976811344076)) (node (node (lf 810733705035423890) (lf 3342701) (lf 810733705035423890) (lf 810733705035423890)) (lf 16040452267) (lf 128107668971721) (lf 7181459523)) (node (node (lf 4093878299) (lf 139650460008506) (lf 4093878299) (lf 4093878299)) (lf 9076653868811560468630) (lf 16040714443) (lf 131407411765419)) (node (lf 15235063971) (lf 11658900734477227884572) (lf 123709622493385) (lf 141303956185305))) (node (node (node (lf 630829) (lf 3277077) (lf 630829) (lf 630829)) (lf 129204361732267) (lf 46734143692867) (lf 123710025195727)) (node (node (lf 12282159251) (lf 1245208) (lf 12282159251) (lf 12282159251)) (lf 3557187603) (lf 129206509478091) (lf 59380406452260)) (node (node (lf 14832345237) (lf 123159932829786) (lf 14832345237) (lf 14832345237)) (lf 12416639145) (lf 6107603027) (lf 13429788191944845393964)) (node (lf 10773348923201055662114) (lf 139100905971869) (lf 423388948615217178) (lf 141304224522429))) (node (node (node (lf 5570207763) (lf 3195179) (lf 5570207763) (lf 5570207763)) (lf 7315234859) (lf 125908377182403) (lf 1843297)) (node (node (lf 119309428007063) (lf 139649252048936) (lf 119309428007063) (lf 119309428007063)) (lf 1482805) (lf 5436448837) (lf 7382777926)) (node (node (lf 12819112095) (lf 139653278580836) (lf 12819112095) (lf 12819112095)) (lf 9150418326558640242840) (lf 121510599237781) (lf 8523735147)) (node (lf 1368103) (lf 12819292335) (lf 68725987057755) (lf 141304358953183))) (node (node (node (lf 46731190542357) (lf 3342663) (lf 46731190542357) (lf 46731190542357)) (lf 8707709976289488486564) (lf 13893181639) (lf 123709890896033)) (node (node (lf 102815008792731) (lf 123157516910646) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163571348) (lf 8707854109071898132676) (lf 61030211084331)) (node (lf 123705863954585) (lf 105015911211163) (lf 135254830153926) (lf 679987)) (node (lf 100067236446375) (lf 17248542905) (lf 123709890978005) (lf 17249067257)))) (node (node (node (node (lf 1597603) (lf 3244301) (lf 1597603) (lf 1597603)) (lf 6789194545579406164104) (lf 6644342851) (lf 9298154428528259072156)) (node (node (lf 954862087519273109) (lf 3187075) (lf 954862087519273109) (lf 954862087519273109)) (lf 8781505959783715651750) (lf 8560226109437932765320) (lf 15369789603)) (node (node (lf 4093878293) (lf 128656283091016) (lf 4093878293) (lf 4093878293)) (lf 66524279136309) (lf 8781650092566125297862) (lf 1071986469458493610)) (node (lf 12013887651) (lf 16980091067) (lf 119311307448473) (lf 1153058410315186392))) (node (node (node (lf 1679533) (lf 3162395) (lf 1679533) (lf 1679533)) (lf 102816082649251) (lf 46734412161093) (lf 17114603743)) (node (node (lf 18143619768329) (lf 98967321215016) (lf 18143619768329) (lf 18143619768329)) (lf 3959840803) (lf 120410416439491) (lf 130307497681093)) (node (node (lf 2214846491) (lf 136354072559706) (lf 2214846491) (lf 2214846491)) (lf 136901614297257) (lf 6107586579) (lf 130307900350637)) (node (lf 125905424130211) (lf 34638576148511) (lf 122610379350171) (lf 140754468700348))) (node (node (node (lf 10134659219) (lf 3211569) (lf 10134659219) (lf 10134659219)) (lf 7315234853) (lf 125908377247941) (lf 53332622934096)) (node (node (lf 119307280490633) (lf 119858847760436) (lf 119307280490633) (lf 119307280490633)) (lf 29140480991253) (lf 7315497029) (lf 60479716769830)) (node (node (lf 14966579355) (lf 139653681234026) (lf 14966579355) (lf 14966579355)) (lf 33539064487963) (lf 120960776315028) (lf 69826438324271)) (node (lf 3154452519) (lf 17114325151) (lf 51133398294557) (lf 140204310388927))) (node (node (node (lf 10182981046451145187346) (lf 3342667) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3154468903) (lf 40136872591368) (lf 9445746397716005191840)) (node (node (lf 120409073885339) (lf 136351656640566) (lf 120409073885339) (lf 120409073885339)) (lf 1499191) (lf 6376005711) (lf 61030076801067)) (node (lf 15100813465) (lf 855787295844155546) (lf 1108007568620961942) (lf 1859763)) (node (lf 2066251531580122365960) (lf 17248526521) (lf 121510733455565) (lf 17249050849)))) (node (node (node (node (lf 145138219417609) (lf 3162383) (lf 145138219417609) (lf 145138219417609)) (lf 8560118009301034123400) (lf 13356277955) (lf 69825498701915)) (node (node (lf 1252017190694215698) (lf 100065759117336) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 11879702701) (lf 1663051) (lf 1876069)) (node (node (lf 10805813403) (lf 119860995244116) (lf 10805813403) (lf 10805813403)) (lf 31339638497305) (lf 1513262256791076940) (lf 68726792478821)) (node (lf 29139809902627) (lf 139100906021037) (lf 136904298930329) (lf 9445854497302006923448))) (node (node (node (lf 1433759) (lf 3211553) (lf 1433759) (lf 1433759)) (lf 837765199746654370) (lf 11953868503918762827842) (lf 14967070927)) (node (node (lf 252219172996694024) (lf 116559507521576) (lf 252219172996694024) (lf 252219172996694024)) (lf 12148170915) (lf 981897982156300482) (lf 130307766132901)) (node (node (lf 2080595991) (lf 128657893703776) (lf 2080595991) (lf 2080595991)) (lf 16711622837) (lf 51132995624981) (lf 139104127590573)) (node (lf 99517413531813) (lf 69823216672815) (lf 999920078253801626) (lf 69826438225983))) (node (node (node (lf 12013723795) (lf 3309885) (lf 12013723795) (lf 12013723795)) (lf 12684992683) (lf 1026937276964839618) (lf 123710025212113)) (node (node (lf 7969822190145161576584) (lf 1474612) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 252230719546621972) (lf 14832738507) (lf 136904835670185)) (node (node (lf 8191210140627843104918) (lf 138555109113976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 270248416591036442) (lf 14967054487) (lf 140203773485263)) (node (lf 10846928735012546469922) (lf 140200551866543) (lf 68725987057749) (lf 1153061708850118846))) (node (node (node (lf 117108257235091) (lf 3227987) (lf 117108257235091) (lf 117108257235091)) (lf 7449468967) (lf 128106595147973) (lf 1859683)) (node (node (lf 120409073868947) (lf 116560715481146) (lf 120409073868947) (lf 120409073868947)) (lf 279253966913847318) (lf 7449731143) (lf 495454789460115498)) (node (lf 2885984291) (lf 33539064504365) (lf 16711885013) (lf 16712130743)) (node (lf 252227970163572744) (lf 17248493729) (lf 139103053766813) (lf 3187075)))) (node (node (node (node (lf 11275534473) (lf 3293455) (lf 11275534473) (lf 11275534473)) (lf 10994520702001000833058) (lf 15235342531) (lf 69825364451407)) (node (node (lf 100615985504407) (lf 119856968712216) (lf 100615985504407) (lf 100615985504407)) (lf 1466419) (lf 12175256455500821782594) (lf 59930162274341)) (node (node (lf 10805813397) (lf 1736788) (lf 10805813397) (lf 10805813397)) (lf 12416639157) (lf 123709085556937) (lf 68726792478765)) (node (lf 55528357437477) (lf 16980091061) (lf 52233044189211) (lf 8389361724))) (node (node (node (lf 1204243) (lf 3227941) (lf 1204243) (lf 1204243)) (lf 1053944579064422562) (lf 117111478853827) (lf 140202699612319)) (node (node (lf 101715094462613) (lf 128654135607336) (lf 101715094462613) (lf 101715094462613)) (lf 12282388627) (lf 5436448843) (lf 1062977070778040484)) (node (node (lf 6375596055) (lf 139653010145376) (lf 6375596055) (lf 6375596055)) (lf 12416524441) (lf 46734747664404) (lf 1135037413930401964)) (node (lf 810742502202319010) (lf 12819325111) (lf 122060489179290) (lf 69826371108926))) (node (node (node (lf 29138736029715) (lf 3195205) (lf 29138736029715) (lf 29138736029715)) (lf 15906250925) (lf 5302198343) (lf 141302345490641)) (node (node (lf 50031738740763) (lf 102266795671606) (lf 50031738740763) (lf 50031738740763)) (lf 99517816152213) (lf 15906513101) (lf 1117020815994978472)) (node (lf 1297054836638056472) (lf 103916399648923) (lf 16577716423) (lf 131407344681134)) (node (lf 100617059360931) (lf 9371806279240076607646) (lf 68725718556749) (lf 141304359002361))) (node (node (node (lf 99516339658901) (lf 3318163) (lf 99516339658901) (lf 99516339658901)) (lf 12819243183) (lf 128106595147913) (lf 6778806307)) (node (node (lf 981886983952621714) (lf 128655343566906) (lf 981886983952621714) (lf 981886983952621714)) (lf 9076653869361651925158) (lf 14966989007) (lf 130307900334251)) (node (lf 3615787041520735256611) (lf 68723570860061) (lf 15101272217) (lf 2039929)) (node (lf 128105521160359) (lf 1153025970829459616) (lf 139103322218701) (lf 3260675))))) (node (node (node (node (node (lf 141841429446674) (lf 3227913) (lf 141841429446674) (lf 141841429446674)) (lf 128104447385737) (lf 4765294659) (lf 8265136760400524181660)) (node (node (lf 954848893111279762) (lf 3285391) (lf 954848893111279762) (lf 954848893111279762)) (lf 12819226791) (lf 128107668906121) (lf 7181459491)) (node (node (lf 6241361947) (lf 116561655005256) (lf 6241361947) (lf 6241361947)) (lf 1515577) (lf 14966972615) (lf 129207851638955)) (node (lf 11476983971) (lf 12685107381) (lf 136904298930389) (lf 141303956185273))) (node (node (node (lf 147339658756124) (lf 3211543) (lf 147339658756124) (lf 147339658756124)) (lf 102815948431523) (lf 55530236715075) (lf 140202833862875)) (node (node (lf 12282224791) (lf 136349643374616) (lf 12282224791) (lf 12282224791)) (lf 3959873587) (lf 120410282221763) (lf 130307766132963)) (node (node (lf 14832607389) (lf 125358956118106) (lf 14832607389) (lf 14832607389)) (lf 12416639129) (lf 5704933443) (lf 13429788191944442740780)) (node (lf 10773348927599370608674) (lf 9298010295745849426076) (lf 414381199000682522) (lf 139104127525053))) (node (node (node (lf 1812127763) (lf 3244331) (lf 1812127763) (lf 1812127763)) (lf 3288703013) (lf 117111747322053) (lf 53332690051153)) (node (node (lf 88520954912905) (lf 100067638165556) (lf 88520954912905) (lf 88520954912905)) (lf 31339638579221) (lf 6241787981) (lf 7382777894)) (node (node (lf 14966595743) (lf 1917034) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 119311307415701) (lf 7449960527)) (node (lf 25841275035683) (lf 12819292319) (lf 53332555816989) (lf 141304358887647))) (node (node (node (lf 46732801155093) (lf 3162443) (lf 46732801155093) (lf 46732801155093)) (lf 1433647) (lf 13893165251) (lf 141302345474209)) (node (node (lf 120407194837147) (lf 125356540198966) (lf 120407194837147) (lf 120407194837147)) (lf 828761849185206420) (lf 1695823) (lf 59930565173323)) (node (lf 15100813471) (lf 102816351084699) (lf 122060287819926) (lf 6577340466)) (node (lf 100067236438178) (lf 17248542897) (lf 123709890977997) (lf 17249067233)))) (node (node (node (node (lf 13020446866) (lf 3260685) (lf 13020446866) (lf 13020446866)) (lf 8560118009301034123428) (lf 5033746499) (lf 9298167940976408625308)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 8560262138234951729288) (lf 15772442819)) (node (node (lf 6241361941) (lf 1638472) (lf 6241361941) (lf 6241361941)) (lf 31339772715033) (lf 53331750412361) (lf 1062978719843958954)) (node (lf 15235113123) (lf 103916399665325) (lf 136903762026649) (lf 1153058410315186360))) (node (node (node (lf 13691617436) (lf 3195163) (lf 13691617436) (lf 13691617436)) (lf 129204361715875) (lf 55530505183301) (lf 15101321375)) (node (node (lf 18143619751945) (lf 100066832859176) (lf 18143619751945) (lf 18143619751945)) (lf 3959840787) (lf 129206509461699) (lf 130307497681061)) (node (node (lf 2214846487) (lf 138553095848026) (lf 2214846487) (lf 2214846487)) (lf 136901614297241) (lf 12470404363979179180050) (lf 139104127639757)) (node (lf 99517413499043) (lf 69823216705591) (lf 121510733373595) (lf 139104060407996))) (node (node (node (lf 10403094675) (lf 3309873) (lf 10403094675) (lf 10403094675)) (lf 7315365933) (lf 954875284611965122) (lf 53332622934048)) (node (node (lf 6789122479188201341064) (lf 123157382692916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638464533) (lf 7315628109) (lf 136904835899593)) (node (node (lf 12819095703) (lf 2031736) (lf 12819095703) (lf 12819095703)) (lf 34638576115739) (lf 118761551593620) (lf 8523735119)) (node (lf 3691323431) (lf 105015911309487) (lf 68725718605901) (lf 140204310257855))) (node (node (node (lf 10182981059645553156114) (lf 3178833) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 4228243499) (lf 43985364631560) (lf 9445746397716005126304)) (node (node (lf 102815008776339) (lf 138550679928886) (lf 102815008776339) (lf 102815008776339)) (lf 279253966913945638) (lf 7449747535) (lf 495455339820105802)) (node (lf 1008894837821505688) (lf 846779546229620890) (lf 135254830006422) (lf 16510632114)) (node (lf 252227970163589156) (lf 12685025441) (lf 139103053766869) (lf 17249018081)))) (node (node (node (node (lf 145140366901257) (lf 3211535) (lf 145140366901257) (lf 145140366901257)) (lf 8560118009301034107016) (lf 13624713411) (lf 53332690034719)) (node (node (lf 1252030385236402194) (lf 102264782405656) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 11879702697) (lf 58829979623499) (lf 59930162520133)) (node (node (lf 10537361557) (lf 123159530176596) (lf 10537361557) (lf 10537361557)) (lf 66524279119913) (lf 114912858317001) (lf 59930565189709)) (node (lf 55528088969251) (lf 139100906021021) (lf 136903761928345) (lf 2072701))) (node (node (node (lf 1695903) (lf 3277089) (lf 1695903) (lf 1695903)) (lf 1053937981860438178) (lf 11953940561512800755778) (lf 17114587355)) (node (node (lf 252219172996677640) (lf 119858042454056) (lf 252219172996677640) (lf 252219172996677640)) (lf 12148170899) (lf 1053955576194228418) (lf 128108474179749)) (node (node (lf 4228112411) (lf 1835104) (lf 4228112411) (lf 4228112411)) (lf 101716973658265) (lf 46734814781461) (lf 1135037413930598604)) (node (lf 125905692598437) (lf 69823216672799) (lf 122060556427418) (lf 8523726942))) (node (node (node (lf 12013756563) (lf 3277119) (lf 12013756563) (lf 12013756563)) (lf 15906218155) (lf 1026937276964864197) (lf 141302345490653)) (node (node (lf 7969822190145161560200) (lf 136351522422836) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 270245118056103956) (lf 15906480331) (lf 136355080077512)) (node (node (lf 1318945) (lf 139654620758136) (lf 1318945) (lf 1318945)) (lf 279255615845777434) (lf 16577667271) (lf 140203773485231)) (node (lf 96218610196643) (lf 140200551866527) (lf 53332555767837) (lf 1153061708849987774))) (node (node (node (lf 99516339626131) (lf 3277149) (lf 99516339626131) (lf 99516339626131)) (lf 7449600047) (lf 128107132035271) (lf 827491)) (node (node (lf 837756402579759250) (lf 119859250413626) (lf 837756402579759250) (lf 837756402579759250)) (lf 279253416822489110) (lf 7449862223) (lf 131407546245347)) (node (lf 6644080675) (lf 33539064504349) (lf 14564368537) (lf 2089207)) (node (lf 97318121824421) (lf 17248428193) (lf 123709890928845) (lf 3195139)))) (node (node (node (node (lf 13423018121) (lf 3326223) (lf 13423018121) (lf 13423018121)) (lf 10994736874783114616866) (lf 15235375299) (lf 69825364451359)) (node (node (lf 10671562903) (lf 123155503644696) (lf 10671562903) (lf 10671562903)) (lf 3691421747) (lf 12175328513094859710530) (lf 59380406698052)) (node (node (lf 12684894365) (lf 136353669906516) (lf 12684894365) (lf 12684894365)) (lf 101717107974313) (lf 114912791199944) (lf 68726792429645)) (node (lf 55528894308389) (lf 16980091053) (lf 51133398278171) (lf 68726725247036))) (node (node (node (lf 1543675923) (lf 3309861) (lf 1543675923) (lf 1543675923)) (lf 1417261) (lf 125907571876035) (lf 17114587343)) (node (node (lf 119307280507029) (lf 1376296) (lf 119307280507029) (lf 119307280507029)) (lf 12550824099) (lf 5167996997) (lf 1044961022799544484)) (node (node (lf 6375858207) (lf 128658162139236) (lf 6375858207) (lf 6375858207)) (lf 16711622825) (lf 414377900465750036) (lf 9298226494919463764140)) (node (lf 1026915284316102818) (lf 12819325103) (lf 1810525) (lf 69826371108926))) (node (node (node (lf 46730922074131) (lf 3227973) (lf 46730922074131) (lf 46730922074131)) (lf 12684992677) (lf 1468216364308684866) (lf 123710025113761)) (node (node (lf 50031738707987) (lf 109963377180726) (lf 50031738707987) (lf 50031738707987)) (lf 101716973625493) (lf 14832738501) (lf 136355079848104)) (node (lf 1297089471455674396) (lf 103916399583387) (lf 14966907031) (lf 139654017433774)) (node (lf 819750800968704162) (lf 12819341497) (lf 68725718556701) (lf 141304359002337))) (node (node (node (lf 117108525703317) (lf 3178861) (lf 117108525703317) (lf 117108525703317)) (lf 16040468655) (lf 128107132035269) (lf 876643)) (node (node (lf 1286173) (lf 1523770) (lf 1286173) (lf 1286173)) (lf 9076653869361651925142) (lf 16040730831) (lf 130307900137643)) (node (lf 11208532131) (lf 68723570810925) (lf 16711885001) (lf 141303956300009)) (node (lf 97318121808009) (lf 1153025970829394080) (lf 139103322218653) (lf 3326211))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa9c1d7835296d300ac014873a96cf17bc3d689b38b6e16cc1318119134a00ba181c14f02a626ca17dc3030ed60bea59dc5db16761e725b2c6030c0200ba5b1c5fd0bfe00ba101c2050406124a5b0c3ed07c20bf25afc2e705c6048c0434b5d878e027417f4b5b8cee2a625acc1ad0d792d5e2928a9c96ab14945674b5385420a7c46e4b518aea15325a7c38d0f592d361ed86410fad2d2e0a7856e969304642dd4815911a20525a3c417096d2d161e187da96870a841684b418fba1dc43e94afb8e8a2bea4dfc19f137d2cfe3f287d6967b1f943c84b3b8216193a59cc67f0e8a2b7259bc00b00a62b1259ac08f15552cce38383709663015c07b4b2f80ce1502596c2b90edd2cae3a1870a96530cf41fc4b2787521ee2161c2c30edd2c9619f86da964719dc3b34b21802607c258fc7ef0ce12c7615b876e963718543db4b198eee159258bc7770fa5206640c8032962b00cc40d8887106e0572589c2b10edd2c461d787ba961f1de43f08a76961b002c07a8ac4961710f436b4b0786e62c1a584c7770ad12c1e2df879c960b0de43ce4b038e121db41b54b018e261e62501c77314052ad633b8ab495ff020406b4afd865e035257dc67f0d8926b634889ac95f30a7c1684af785720da257ac7130f552bc602d8af095e701ec1744af18846153a577c6930edd2bb60cf89b88e071c0c1b84aeb8b0629a2574c7430f6d2b9e3af870895cb1c4c34f4ae38afe1e4a570c06705a92b7e33b8add839e1b1a56dc0a115b30c9c06a4ad7853e1d9a349c00900161a4a56ac3a90f752b4e2118ad1833e276a567c4310a712b360ac865095971ddc3b74ac98bd21eb2563c7450f6d2b1625b85bc93c31ddc4f04ac38cf21a82560c6930edd2afe1538990957b0c8c15882e295771d143634ab9885e1a7a55bc5d50f312ad60e786c89567149c2948978956319e438b84330d3d2abe38a879a955b1dc43b7498f854e1d9a3fbc88f0fed1fe63fc842b131d260e4c1803295570a7c1784aa98dea1bc4261849c954f018c1694aa58e2626e2551c6110b6d2026404802695430dcc3ce497d87520da23fac7f512f92a7e38a8798953b019c29d4a9b80ce0b4a54cc4310d3d219e4468866952f105c2698454952b015405449eb874227aa549c32505f92a3e54785fd0e661ea2547ca0d151d2a460b585ff0cd92a3e3d487ab0bfe27aa546c9a509692a2e3e987d7079a26ba39fc4e3005e17fc39f4a8989be113a543c57b12652a1626f8454950729fc3998735131600bc540c3a10f5929fe3d487ab073e262a53ec315002602da53dc143029e0ffa4c5c5f5131529e6233842094ef0f243eb4a75867a05b406a4a73873a0b92538c5770ad529be0eb821294db05fc1714a6b83b20c022b6c62b08ca15b2534c33b0f21299e19d878e90af00cc1dc881b110e215a532c1c50d95298e344876e94c3119c2218a22947313b451c4a5f852e0fe240fc2b3070e0b8a400c0331002207a52ec37906a5296e3b6870a94b303d42de4a57860e29563b9879094a70a7c16a4a5186461e4a527c41508d129361ce87ac94971d3c3db4a498e261e6a523c44b0d7529163bc83c913f1290e33b86c4948319dc3644a1b877a286a4eac77513a928fe3a887b8947b0a1c01d4a3b8c32194451cc4ef0f6d28de19a8790946b18443db4a338c4615a2518c33f0f2528be3b989b2945b28a42b44a2b888e152a416c88d105928a630887ba944f1b544f34a2585660daa417c88f105d287e15c8a1e944712842104a21896616ea50fc38d06d528761c9836a94370ae417f4a1985c21b0250bc67f0d8d2856226802e94271dd4158832305fd284631a84b10b79283e220854a941b1cd401749f78eee27da505c33f0f1d28263b9857b140f1fbc3c64a058aea1e4a501c5750f21280619a878e93ff15fc3c649fd878625b24fdc6150f7527e6158831d05fd27de2b8862d0ad127d631c856e93e712cc2de49f18bca16da4f7c8170ea200ca4f6c6370fad27ae1cf802e93d31fac3c849e786721e4a4f2c74f0f71278e19881b9041d278631b856e93bf17143ce49dd88ba1b124edc6770d452106445884093b30ca43c749d78fc21ea24eac3290f21274e39487aa93a3162c3c648639116218a4e7c67f0ecd273622c86c4939715cc2b549c98fce15e43168670938f0ac43ba8323060127163f089c3873a1eaa4e0c2a106f20b424dfc29f06120b524dec4df005d26ee21886a2937319dc35049b7873200ba4dac5250ecd269626a89a4936715d42b449b18d7e1af4270844e935f14244d449ad84661c424d5c6790e2a1bba4d4c28b0075269e33c86f4934b135c3d449a386ba16da4d0c68d0edd267e44f8067119d267602d853a9337064c36049998eee0f5c32087da932f0dac0a985b6932b03d42db499387820daa4c8c1cf05dd263e3fb8006931b1b0435d86d1037925de00381a112ed262e2f9802e93130e5c4b949878e161c44131898589ae00ba4c1c8171303009c3fc880a92ff1fd4030897d8fe6001a4bdc68f09661c3a4bcc00712ef009c3f9888d101125d640a888d10dd25ce398872f005d25c6258896f8c7616ca4b6c2b3070e0daa4b5c3af0f71118623084ad084125a60e881d312cf001c01987f7111e205a4b2c8170065258e20c84170e112586050856a92bf01ec2a7495d83560b9a4adc0810a9d) (ReplayFast.packedGroup 6 0x24ec45c8925119e2a3430e861f194624d2645c577121302842b440b3990e18446458ca70c2a186c30c88b7119a24bc4968a8d125202cc2b987450cfe1b144b5845911c607ae3bd856481672a34494831712120a843a2867f15761b144b58767039a072c22c845b11c620643fd877b009201142b282d50aee07ac059889c994f321c46289591262236c54686130c2e328c4a64ca58d0a14ac3b34ca3854219fc3b3852d0a563284363874910321fec10d819502f932860e681cb12cd321e6438952993f15dc2a54c87990e254264ec60116ca27ac39a87aa9937170c64cc5110c99325e35f86bb04c206f264ac0a105fd324e1ba819b05a1316e40e85c70c96260405a819b18b5322e2ba87730f22322c497893b12b21854588832911dd322e6458953192324ac647c615126d2a363948a8d16ca1ea2646c52d0a5603744b34c8b990e254a546c7350d121eac12f82550d821c2c38784450a0a2a32644c3730f61321e3db874518f1321634487290e121ea43d589a5024e181a641c5c10a7532061d7899093b31dd44ec4c7f875e0bc263ec9cf117931ee62b890c98f3315c4a34c77888a108263ac745125131ce33f893e98e31d1449f4c6f8d42259438b898098db1eec3db874b0e2e1c641bb8c6b87660ec44c14c698eda0bfa4a4cc571291318e3ba8c6298cf1c4c3504c658eea163c631c32f0f21037e06f897898c3163c6284c5f98ae228a62ec8231019316e15085c70b8620241ba82d7168600fc18a806c98b3253462bcc4d0c06180462ac97313d61eaa629c8b7125a067c18b8c44800f10dc003886098a30d043c84c4f8ee21f5a626c7a90f5a312e1d08972989320a440c4c4782ba1ffc41b4c4585421d9c16a8b430cf619f4034806106ea1fd440485d3188710cc29c4c41913e040444e4c3f90660572080c5250b8219343278a39101e20dc0ae81010b4530f6327815707fa30ee1b98b4298731eec1d983b109d317043b3853b0b46168433d867d0c9a01042748966986f193c51d85d3130522b64568311062e231a456c8ad061a22ba61ac2a705dd30ce112870c986324e42e2892c985f18fc320803a985b13f428384909857003c20e856a8e7308cc39c4c2981060e6c1724c27984e22bc18d8894984f0c4c1888890984b23a438a88e698470c6c00981f4984324f42e28930983f051c0b74c1d91da24045888956983700e42818c198e2221d411a4c178a0e140c2104c159622225255dc67f157530366068c13929a1c544a24c11962223aa607c14d01ed30364a68c091289302e33b87150d3d302633c869e980f251c38a8940980b25144628ab511e1300e2858643180300d43af4bff8d222ff615a876e97f71a3c3b74bf9888e122a5fbc43d09152fd615a876f030a0b8a5f9c2e505d60ad40df4bf181ee16ea5f7c68f17cf1a44007486990d22f9c3cc4bed97d6182c2a54beb8a9e04942a54a8f8bda2a3a5f4c0a505fd2f9e3cd8379119e17144664be585360974128870a97c7105c2208be0943f002415b8a1e97c31c2443a874090e706044394bdf833e2702547c5ab0be221d40174a1f80f6223e17382e504be06fa446c4b3095616ac228854a90d321a43cc488b89661082443c58b10fb1b3c3c948758e12095c388487384a606f2434c8f90b8a23da42dc7ed151d21161de8a1e804f216c013400790b6001a019c87d0065203e443880e8fff221c3ff47fd910e1ff2409c88b10251fee44587fa907b222c41e4829911620a2411c88b1045201e44588069087223c434483b911e2112410c88f1075207644788208a5f2234297481b911a210a297c8730a5d204e43a852e80672074019480f903600ca013c813004d203640680268fff203c01340078ffe001a3fec7fd000d1fee3fd800695df015c5774a0b8da2282a5aec32716b928761598a1c95231fb45484ae38d9e2b8a5cdc25317350c0e3b98302973b1fac5ce4bdd866a207a5c1c33117052d1e2698b4697b71b443c948398cee1a0434187f3800e06943f9888d10712f66344872b0d792f5e00d80d497ab12c42d94bd389621c3a5e8c51709152f3e1c68ac8979b026c2cc4bcb8036035a5e4c6ff0b752ede08a83fc902f1dc43ea480b97761d2c0198817111e202c5db871d0e36009a5e3c74512352f1621f8420978701740584bc192e61eaa5dfc22b06d1205640a8032977b095c11b44398eee18b43eb440788de11c420384389777176c5dcc3810f392ede3cd879907020dfc2ec8026976b09dc13a82ee97670edc5d8c61b0f75018e031838105a52ebe1c0879d175b043c1694811804e21f44084bab8b8a24525d4c57b0f212e9e2c18790974b17643cc47f78fee001a5d1c4110ecd2e86308856e94b7296c1b4485f9116217a5cfc05b05a52176447885c973b0e343d54b9b8302070a5ccc189030e0da25cbc5c50f312e5612983689727074434186c69723135c39e47958daa15fc3ca4b8f8c2a2b1a4bac51312ea00ca5c6c23306d12e2e231856a96eb1dcc5ba4b8985660da25c3c37303260b42571c77315c52e163b98792970706e440f4b8188c615925bfc6370fb52dde3b98b7696fb050408a816e96f71b443c74b7986e61e6a5bbc6d515c52dd636a879496e71b543c94b7188ce15925b7c4af08412db633f891a930f112435d473986e20da408c89868e6f1cdc016873896d7)) (q (ReplayFast.packedGroup 6 0x200c419884b101220bc629815d01c6194c1ab851102f2005c14881ec998703642db4cc1886214e43b089ba84d709ac13a81ee997f09c44c14cbd8b3606540cd8c7b197732dc4f787b507660ec45258cb493df1eec30c861b0f7231ec0ca82a11976066c62989ee997732cc65d85270a721036206876699771ff43fd88311032038c1388356997320544b2880918a610cc2a04cb798f61edc3dc861b0c320ec465ac815103225944048c53085232cc3fd4c458542067c61c8c44996714a4030853a8853149c214853898930bc45da8c49012932c63bd8908995714e433a84230d81324e4198835102a314c642ca390c9930ee45f8c3b062a29fc6558aa5833e2a9261dc8bf192632cc658861105420d1c6428c3b0f5932166568ae1131617cc3a18c84996332d43dd83a9162232c265acc3b0f551a9621886a49967067c6598a7e990b32144524cb3995a2a0c4b98c709927324c3dc896b075229fc658c2a116860b541b980670f5a32bc1fd825d131532be1a083291129324e45f82a1033e1ee44b583a919261dd4194879114fe32bc3d68373153632ae5418caa995f32b43d383fd07f6097414d80350b0605ba656c5f5150127fe3b989fe9957308c4504ca98b062752649ca8311cd32163b985830ad2159404f809b01ee16f4280841b096e003c4b98c7d8d2208a43854c7b85420ddc03482d2869f02cc1a7895098eb004c0f94c6f8de2130c37a4c6d8d121cb43604c55802611c2576ca8312890d3e1a7891c9477067c33b8aed0ea228ea5e3c6790e9a31ba5c7c317129d2d9e0cf8b429693067c352434f8bde1eb43d4834713660e844f589a509c216ec1a7855091371dcc18383150f22160c44d49b38f5a26cc3d446eb989a17cc2fa8c5481bb17bc3d687a904c62d9c06e87290e6600bc08c81230b761544274c503168d03762f787ad0f52098c5b380dd024600bc4d285bb069f013c60740dd84c617bc2a685510b161384228802f082e2d22059c0b3171e236c46588cf11b2233406e88d11196233c46685c10a4a18542d185a10f761edc1a787430ece321437588d281bb170429286150b461eec06e83b1069e13a25d3c6810d06259a5c7c93712a602cc5c78ba7178e317e30a892a98a7175c2e9898098830c5c60ac2a119252f1e5c78bc70f6e30546208927125e1d0c6428c7498830c5c3be82a1033e314c61cc2d50a6f1d8429b86a2982b1eec1d883b302012f1e5c7891512421eec3db8bc7182a24625e3c743190a2f1a60ac317033e2d0c63683730696246c62687ab0b7e1c4c2d187610d412e9e60a8921125e255430a877316222d5c47788a906522e9a60acc150c2a186c30c8915125a30e44938c5f12ca2054611889d18822a7403383150bae174c404837503360b62620c5270a523102611c773184531063fb81951881317e1d887b90e861d34642892898830a846204c398ee618541508c3d1871310618a8ae0982b0a8458887b70e86305448a892d11c61dcc1948ac70f2224a42c18c85113a249c61ec31500ce067c16a4c158f760ec41d98c15123e04065ab8100982b1eec1d883b30ee630f45ab8c150b0631025abc5c116ad30f63b987b70e862c4447083290f22160c44d83150e8a246c62685bf187a321448c4c3d8f760ea40cf8c3c98b7149c29487f498b3174c64c4c39913a308e2c18c50982b1e444ea834118292e3e15088c3116a22dc29286150f6e1d0c5c788bb190a31f25c7c6150a4a30e2546c0a101a1071e15089ce816702cc0e3893d127622e44928933119e067c1508a8d12720c5c5a1837706ea315c49a867918da10d4350861d0c3e15dc2b98717113e242c4068809184632a41348814951b15d43b98791151a315c49a4a8d860e15d41508a8d11712bd63a287b8838f071c46a49498a5a1fea488c3af157d071e0e380b3171e31644a48cad1956067c18b82a105a21eec58883a907660ec41a58af5125e244462f4a3b8d462594266898092230c5c15082d106e614c42bb8573115224440098c23051e0ffc0ab8a3b0ca2193c4b288150a22316a62fc2d500b6153421a85bf0ec2168a57ac19f062e0b441b982d515ea15dc2b98c7b18be004c611805d051e0ffc0ab8a3b016a2064414809695eb0b5402d854f08462bd43524949929232b64a18c57127d25264a48cab8c2a24bc62b892892932c444a4895511de321e2ba89d49293252433b819f0542321a62ccb8f1186315c45e4b8f838e31645c788b6995319e41508767194a14b43fd8199043605f24b0c77b12c131660e380b318b131b60cf8679062e1a846368b4298b30a8462c8ac70c2a249c4968679033e321a653c5750ee61e3262cc2a10a620c5c5638615124e19e40cf87670d421a8c16882d5008a1c5c38c840b06ee14bc4044af1833e10d20e3c0b312b224c446d81c70c26185c62c82a1128a23140cf867915e2255c643c5750ee61e44183843495e3251433c82a1118a067c18b84350d420b442bb85730e2e1c641bb88ab122620240098c23102a09a40f841c791b625644628945038e255c62c85750ee61e4418382a1151b067c33c84358d462bc416a41c785422514462819f0a620c5c16a82d118b20dcc1bb83750cf2329435087670d461c4c38b852d0f62203440487fb0b7e208c42f821b0c9a193c036843502fa143c0ac81c7102902ce64380b3127a) (ReplayFast.packedGroup 6 0xa8462082d5032a017a089c113117d2996308877b014215bc22c83a90f6a0c9c53282fa8227044c622c91d129e2e3e3dd83b1076631046628c3682272474089859b129e09ae18b8c4504d5044e5c78cc50226229a662c31718f5044e3bd806906ee0ea430880a10ad2160401083270ef602842b780ff05fe0aec15e808b019e055c08980d90b7a106c0074b8f998a2e3c60a4cc58762186430d8611195220544c0883302ba194c28888a50ef602842b48581121d09161bd879b048a0d42654c3b30762259251cca3909ea11ba63fc2a718fd011602288d490471eec1d883b30f3a1e6432687f906f613244c1412d930228fc4b240b3833a1c844dc4045816604b40228c211609011609680b3198a011418a83170612208c47289391952227a411c045062a0c2409680b31046331c20988e318ca2272663c045062e02cc0968c30975717545d54c3198622c12022c12d01660114662c8b9187f104c45b4045825a02cc61f8045124a0de41508b0506a616743dd4c878b962c12022c3791686065415082d3182a2d9c492834710d22c1426785d1102221244418045199632943914c3f81662f0e5e18ce082131fe43278815021230fa5e1c413199d2e8e193887781421dec17f482398762454209c5c5160904b66628877118a248c0968309062e0c54478895718ca22aa096ccc510ee231449e859b0166104c0964135826a011c071412d960a0de415082d300b630544918b67128a2eec2df85d90aa22034225882306a6244c6638041026a04b403680130169104e6628877127a02cc20988c4913704ec09880b488270de45828bbb0f3616fc2ec837912462d9c4a282a1168630541698195101a204402d882310921544211844b122601140368ccb002611b42098ba2808b010402283550ece09bc5e14877998a166c059889b1172245c43b8cdf06120c5c18a8c8711c9337e1508379160a1e6c2678c150bc2041c1a94877922e0ebc4728877062e0c54643c93918ca227a43bc3af11ca245c66f8c87127117862f087ff10ed337e1bc82a1160a1e6c5d68cb7899e178443c8c41004d226e66280b3196e226c45a8cbf0f760c1c65e8a03118132f64568319197a224265fc7bb0c32186c5dd8379160a1e6c2ec82a116860d443dc824d197d226e44d8cd7060e0c2418b831519be1eea674c191006a0792673cc8b103618e4672c63519c70f1401d4cdf940623b465e88a699bb2eec66f4cd78b36335a44dccdd113633865dd87bb19bf186430d8b050bb230544c089650f720a841bc827106a1317662e806c99bb166c48f831719af0a841bc8b0517760d4c3dd85d90c36331a65bccc501660ebc65b88b5115e335c64388c09933176464c4cd78b3619241838319075e0ea445a8cd3915e224458285bf103715dc66b464987620ecc150837919a62c145dd879b16860b4c2ec824d00ba19243ff880910221edc418881b1106202c071872306aa066410f4cd386f22c145dd879b168617641268c46996f33140598cd119a633741d78315196d337644d8cd0988f2604623896499b31a243604cd3816633146688317075e23b41d48b050b7e0c5418b8cd319b1336e0cd82d699b30c5c48f8315114e0c1c66bc77b01420bfc53882bb057a152c20a800e997b18446454cb78aea32f2623c6190ff228e42ec8c470ca12f0e374821e8c930ec41d783b305421864324880f12ca20c44158981048a0d540718cb71785335622586c299171dec6454cd3923e15dc4534cd18b36333e58285d917760ec41d982a106f22d0c60a8cc7032a2604408835512ca212430c821f10161eda41ac3b1076620d2666c44b0a95332e5a18c15032a25e241acc151302259430c8834999311142a54cc78542305416987ff008220c40714b9f8aee2e7c2a64835906a259451c815d0ca133160598c3b126d1bb6376821e92131dd42c18908997b308c4ea8894905b0c5c1508379160a1e6c6208b4318f60b4c267819500c214d4404880d0ff61d9c416881b0d0a038c10f8354990b071422c86ca98771754582434f869e1fe630c8c84869f20541a78964816702cc46a44298f5a1eac39a898a80bf20544b28c5300be32ec29d405f80ca017c1a7c80908521fda0bdc17b0ece1a8c15687f882f719f433d87f6816702cc0bd893b069e22e2576c4cb0a790d3e5418933033e29fc3758713158624d20bdc0b3069e2bb4461895902f630ec4544cbb8a4e14a43fb4cb7808e025a650c6890d7930ee03383150542166c63d8c1505aa065465d41ed830e08d20bdc8c302f60c5c0f6417b8b3605ec46141ed984625520bdc0ab188a2d0c60a80ab188a09ac1d883b318f630dc30c896518a620544048803196a0ebc477832707520a841b98c3b0ece0fec0bd828f03da14e42168016988b305463d819513de32dc1d983b10f6a30da61dc761182a31ec05582a104d60ea41d983af07620d2461b88ef0c320c9c0508cb505f607140be4aed869e02cc61d88c5188a255c5768315184622aa576caed1189311618b8aed988a2bb2649c2bb057a003a61dc8bf192630ec5c74c938542166c45f8cbd18f6305416a806100ce09ac1d983b1186e186465a881512ca0014401883310962024629815d0ca6144400b8291194207b261bcc9302ba30da135c2a105aa019c0308c1518f61ee43dd861b0c3209ac65a881512ca))) (q (q (ReplayFast.packedGroup 6 0x2834548895098f32d442a785f7182311d420a845095b717942a64a918af61fbc4ea88eb06122a444a0819f0ee61fbc3c88341114a0a8416a8b4300ce0dcc134891c952318445484a818cda19cc27e851e941b005c618897f8fde30442bd89d490b71fbc426c85b0bfe2a0200bc017117d20ce2928b228c4331342ff884c8b9318bc04bc62b0075005e00b8cd7012e30c20bdc7331419025e150894f12a2243c18b80970c2205ec4a0819f05aa17242be8571114a019c48e45c9862e0a840cf82d500b620144958195123a33044dd85c90cf619f44bf41958bf215320bdc1951506251c0bd892a812f253c18b890f004219143dd8b110f6e0ecc1d888eb02ba22945538621102a2064419882902be025a0aec16d0afa2b6a00bcc31002e0572569c6790ecd21366268bc1073e2d8a402c5e9136509a62fc87ac82f7187430f8ca2802f18444a78951062e11ac1508c4115a6247463c8941033e0b54033853700c205ec402884d002e07c60fa81f104d20a4263cc57915232a4442d4ad38bf233745e18ad31281057666b815d18612bb62f486230cd925fe1508c1518f60b544bf8808832b274c1d0885a82bb253c4a887bb07520ebc475815d114a05b42c9832707fa0e7c4f58b630a3a19ca0aec7b7062e2a9c60a83b305421d3c6548c6b02ba247403382d5032a32ec576853a82bb337463c815d1281339e0b383fe99c310b42e4853899af335c6184cdd8af217e46664cdb8b0a17946664cd78fda2542669c5db19a30df43ce484f8576213a667cb3b19322022663c37b0f35091e0f981f1048e0a4265fc71d0f3502b605681f2997b105c657c4d308a130c661888d498a716dc2378550988b2c142df854c987f201c4064c378d0e1d9a618c04512a530764c888f0978f0b4c02d8550978715cc2a54bad807e025257ec5770a992afe29586810ecd29f62f7854c809704ec0254a658ae63332022c045126d1676150859d06a5017e2cb887c808b22fc022805f103528ee35e86c10d9e113a48fc3151535206e58283758baa2472089c44b0a9d017e02f804510361854495891f06ea1844089830919b90dd62ba8b050bb618641ba8ca8923f02ac308891f0b7e2c1240dc045103628e6209892a9037017c51c8b11195e206a1bac5bf0bb2153402d83751301206e3db87430f760ea458888eb114a1dd4645881b01420bfc3b68745151e251a51cc0450b361eec18a8cce939b160c5c249a18142160c57e49398cea2732324cc0f0b75011602f864900890dd6150837519b524b62c58ccc923f2d4423785b68c931fac4a84109821216ca02fc05f0c9224b448f8c3b127124b6324805f1862017c582864900be2304496830911da0c5445383070b7e339a496c93911822684209892c8c9324dc02f8649062e28e461d88b49473192402f8317197a0c6418683070f760ea4669464980be28e461f859b0c9232fa51ccbc300bd26866688cd692231b04439870e906b0af43b7405f80be24da288c2bb09831a443b74097802629f405a805d012d12f615d89a084e3168c26085a880bf253c022805f0fe105763a5891080bf017c45f4109829a16ea02fc05f04e212f43dd831707620ecc08488351496203c41b815d098f1944263864e897b0c5c3dd83b118822a9c288892b149632a44c085c30c9a12f42d085a5069632340ca8b428c43004c51c45118f760c5c5538c4107661edc5258ca913021884487851118aa132c32646218bde15cc6668620909f077417e462194762502237c117009e0212084c7bb07620ecc150837710f604241694271929e254445f86210c2a017c6208abf0f7224ac18c8aa70c220a841a385ef14ca16dc06c83570c2217bc2db82710ae6243c00983190c32186c308896500662604427846f052223ac0e781f2957f310430a892b06322a9c30882a1068e29942b986110bde16dc1d78619121e23ac635846f8ef602ac009851108de11c422c84230ade15440528117010929962f7854b0a9a16dc2d9805b022e013c07b841709a60b4c01b8373096e27be4b987ae8c43188402f487b854227ba310c8bf062e1844310887a9223067c5e3487b957e044a310c611075e044e4528c8b11d5017e02f89368203203c43d862080bf044c62f87bb07660ec402f88b7020222d202fcc45123a2d5c02f892c82e70ddc1694113822605cc45f891114ca24725c7c7290f5d29964a7805f8f760ec41d98a4b00bd2446488891c93df0ddc5d649118bae253c3dd83b10766310461b41738b7e0a84308861b0c3205cc46088b50b6e036448888910632019c169837518a632a44f749118c32186c48889ef8f720d5c1a9824304e2314c4b24911875e2994457417393de24742cd894f0c3205ca135c41b0a0211a20b9cc4118a632a41354113868e044c0b98b11183a22bc4708cc7171d05ce150861b0c32244446088b5115e22b41d7896b1966312461a8bb500ce2a744b282d502e632ea488c91113df24742cd894f0c32186c02f83b113dd2446670891f11c20c5c4884ce18b36253c135834f875e23aa089c113069e22fc663c91d0f760ec41d98cc7129d332e0ca82d4998f1fe402f434f869e22fa662c7290d810d3e1a7891c954f0a841bb8aa6869f166c1a789ef80ce0c5415089ef05a90d3e18a8c7b0c360ec40338315054232cc60a82d5032a0d3a02fc067062a) (ReplayFast.packedGroup 6 0x18645254e4d8ea21ee41398d929c970ac4724c77b0edd34061bd8d009c8f064c3504e4580160212721c4cf0992194a720c2b119f938fe38a8679155e1a841b9819305c538f60bf81be8387085c10a817f038538ee3bd8b2c97c711145f14e398bbe1e7271bc5dd085a14e271ac0d701aa013404542058d761b0410286de9c671a5c21b4e3183660ba2717c4b30b6538b600c80b69c571d7c38546f18cfe1bc2714c2e7009a2d7a641c525190505660ac864e9c4f10742344e2580a616da711c7a91c430f843d741fd860a07f417f4e1f87da083270ec0f506dd33de1508cf69c371c7c3cc4e19814a15ba70bc7150d4138563b68769064a0bfa371c5a10dc61eda709c7eb0f5138462e587989c1f106422a4e0d81ea16ea705c41908a1382620c8dc083bf2e640ef4ccb8546332a703c0810a99381639584430e1214242104e03877a380408b896c9c030c741724dff87262e22657c963195d37f646e8905167223f26d2cda5060137ee0928a891bf3002c0434df784661c3a6f7c2e705c6048c6f74df585660b8c6f9c38f072200ba6f8c2b50d1a0b9c17186bd0d7e048c2708def84c600ba6f6c2bf1bd70b040074de984620da4145870a9bcf1dac1b58371024e09540174de58d1a1b026f1c63901e216da6f0c5750a95377e2718127005d252629589489bbb045407b4ddb8c2a2c6c29c8433086230543dd87f90c9a04dc13b89749bb325cc1d287ac9baf154435c82e895731c7c55c450f99321934327850f0216260a6eac3cd0fad34ce3b98d329ba71a2c346800e9ba317946904dcf856a373615b800e9b97009c44287229b93048c0424dc789022a226e2c7430d8d370e093811b06d9370627084509b7f135c25b4dbd8b1a02126ddc4d3096936e611e82649b6f049430385490a8a122a6dac74312d536ce12982349b630a743b34daf824205ba6d6c11b01f12be61868af89b570b941748339037d25de219842b12ed18863f68620833b06740cb89789b53066415182d49b4f0c9417d4da59b060bfa622c7ef1889368e2c8878c9b2f004c6cb4da18ba21e726cfc61f0f75367605383049ad735ac0f04d9b879233c26b5c2891ad536663f883fc9b2f116c2364d9587a61f526c9c6770d8d29de3bc8a769b231f943c74d8f8b66363628587089b171d5431d87da9b1304c409987ba9b0f0c9c0508a1a9b0b02842be8a329b070a1c0f04d818b7e1e626bfc1670cd533163448cc485570aac6bec5290ecd145633b869e89d713ac28a44ed8ca613b42894d7b8ec214f26bcc39305d135de2e5879c9aeb14942e5853a9ae70f541b44d718aee153a6b7c23106e135b627986c49ad70a043854d6984620f541b84d678f76279408049bf80ce26fa6b2c3b705e204f43dd4b498e3e2d246b1c4cb0f31358602080e09abf0edc04982f0844307440be82ef04de08826aec6150f76168c1d480d906d5214e1c287ff10a5356e3b9876e9ab30b9c1ef82e8893b102424e4d578fca1f526aac7ff10a60e0a6a9c06719ed35461c683689a9f0e1c1b44d4d8aee02a26a5c27f05352ec61d98bb095370c6454d4d498a4a14ea6a3c7e115152b263f68ac89a8b16042b44d438fda1eb26a0c3790f35348e69185b69a7f076c1e282fa9a7b0ed45da87b88d2f1a5c3cc4d3b8ece1a6e34d853c8d2f1d9c34b85388d3b0b5434e85409a73056c3294ac3833e2b0a69bc19f0d4134d60a9814d06d934ce2bd8d318fde28da697c67b0cfa1fd2696c3430f2134ae3168cfa9a5319bc3c2866a967f0f0c59f4d27886610ac4bc4d258baa1e72691c5030b7534862b8854c9a3f06845614d1d8e5a1cac0174d1b81020b9268cc3a3074a00ba4dec7ab0f520e8c1d289bc9a2f03742f787ad0f520e541cb8d1589c200ba689c0ed0b75344612b836e9a1f0dac12a837084db0504335421d84da05e410e4d0d944a0dbc1418bbc9a1706e435e4d098cea3106620869e87d717e43d487ad04c6342401784dd07d619ca684c1230329341e1e983689a0b06e4396872b05c60b9c091802e92ef06644bb4d0386fe3406390879a99ff19f4151876699fb0c8c17e4ced930233b267dca8b0ac933e63b382f105de1a04048809312d133de1bc82d299eb0ccc40f4cf38fca308a678c7e7087133be0a480a899db13cc09f896499d70bc413982f299bf017415282d299bb15342a781271429335e61489b698331db460c4cc1888e2f0a65bc61d149532a62b58507149d328e2b28509149d31162c389d49883108c2a54537833e0b5429b8b22982b14942d14b67809a0212416c017117d09060ba8241043d16762bd887a82ef05dc0d24017802e30c42ce882c92ff1fbc61148838fde31822cec97f188216742ca8587114a247418a88828b3b16745b3888386f22c143cd85dd0bbe30544088883188a2f7c3914c458542328a2cec91d0b3a0c5418488a511d61fbc632459d8c8a0de4582859d19bd31062bd8c4096cf0c245b34c41875e2d9e475887b8fde2752416c017186231141bc82a10c8a253c18b8b6718822c143cd887b099e20444418723105a328e1a886e50f7120b658283790f36133c18b887b07660ec4635861d105a32da622c01706f2253c18b8b6718822c143cd87bb0f6e21ec2678c6b10221d2c4418722951b05b41938a8c95230b4c02d8c44802f005c45f4a0d82da19b200bc0171862)) (q (ReplayFast.packedGroup 6 0x3f061748cf5010d3ede31a8fb69f730ce41714fb79f6e3ee42d985011e912b464a188c315a223627dccfc10c6a3ee27e2c9531576251a7e1c1e503213f061e1800d08aa2a5c22984d908ea18d47dd4c738cee31ca7dec9591576252a7dbcfb70d6e3ef4691844b089a0d941ad80ed005e3efe13282990dbd3ef631a8fb91f6d3eee6fb86090a193ee635b868d057e00e40068e3b0b6616dc2518365089e064436981e49f6f3edc691835b01da0d9436b8447005e1b640d4829904c93ede54b8fb58c6a16ca7d9c5d512653ec617182e9066e021a7d7c6790d453eb6159846e99f303b4091836e974f33e43b383b5174d3eae31c803a9f5303cc01d4fa789c61c22765cdf31d953e960a7814906e13e8e2f88b5087570eac1d689649f4306e419882ea9f3f07343a486c69f3b0a5c1e284009af30acc6bc4f9b9a462d1c2dd4f998876123426884209f2f00bc4db8f4c9f2b00d401b875c9f27137c4db4f91855e1d9a7c7cdcf0edd3e363b682e69f17028c2b74f898aee381a7c3c5771f0602042a684df16ca34647c2c1b505d53e0e0408d7081bf036c06f4f81823203ea7bdcf7b06e13dfe4eb87ad074205ea7bec0a1064e0bea7bdc28106093de62b98ec89eef007c1064f7583b60c127b9c3d907b600ea042c54f17d602127b8c1db05f5196632c86570a953dbe14b820c9eb300ec2338f589b3b0f6c6ce4f6d877a0daa7b5c2990471338e1e38ce29ed320f44064f6789663b92661c5bf19853b5e0928ed689d7138c017446d88da13ac2384f658eaa1f6a7b1c2b1063e3a9a7b0c02f089a152a5afcb5f010e00a40df4b2186362c827afc25905353d762c48ee90a993d6e0d982e69bdf06ec6f786c09eb330bc2b74f5788ca159a7aac3d30fb53b3e3148ece9ea709ec14d4f5189c61fac7a883ff07f604841a0802f04ae0db41b48b7d02820b042f480f89ea3138c12e802f1b8609e414d4f4f867e0fec1fe8299024200ba7a6c07d05c915b62c982b10ef63a0c0508c9516ba15b451e4f4b8b96169a4dbc39b136d34565a88de102463452736c5b70b6603b4255802e94cf299c7368a689e931dcc2ba85649e8f0e545df4f458daa162c19687929e871eac3d486011a3102760b283db013a05527a0c39d0ed60b8c3d58a4d04c2138c39d4f3f835a1afa79ec7eb18ad3cee0d582e29e7300742454f37845e00ea79ac1d90dbd3cce0bd87ae9e630dbc0a580f89e5f0efc01d4f2d87160e240174f2b853e273a794c7af1e4f0e5c1ca802e9e4b1eb43d4839702f53c8e01b8c009e430f0c1b44f1f877a0bf278ec22706d13c6e1278d549b5b0dbc1b4814b1b593c66293852912d13c5e0d089b9049e0b4278ac6570c093c4e2f885ed005d3c461738f0f8356003a786c0810242153270bc6791c2d3c2e68c87ab1e1309841744f078faa347c1824f0596ca1cf2685c1b91a161afc2708dee9e071da476c4f018cda19c426d851e9dff098c13082ea9dfb01f41998bf29df725cc3854ef98aca15bc2c080a89def00bc4c584a70b653bd62828ef38b7a27842d98ef182363a52777c04d01513bb61ea8369050a1f6a775c54d0aa216142284ee98bee17ec0174ee78bda16ea772c70f0e120a1411a4ee38e121c34348828304693b862f985f51dbf34645e04dd99bb21ea276ec12505c93b6e3f586ea9db3112c66686bb0d7e2fac76bc4e31dab09840174b3d8ee22cf2769c501083612d2768c00d095e08da767c4ab005e17ac07385b69d9b02941824ddb8b8214946ed4e9582923a52765c0ed06dd3b262328564918f0c4c4634ec7854e26d2762c67f0ddd3b0e0b686709ac3169c2d081391ac13b060a7805885ef0ebc15382f69bbb05240298ddc9d7f30c44644a9383b62a4a75ec57f04d53aee22c8afa9d7315ec2b24eb791920a9c4634eb589aa12da759c8fb033e22c2758c5bd0b66046c07b4eaf8052183a74ac05301ed2eae3eb8e950fa524965d589170b962492756ceab0b7a16cc08d84db0c1d3aae27c84d10a413aa654b85bd0b66046c26f860e9d4f076c17e4ea582a2347a751c3d91d393a8631f8e9f8eaa1f4a74ec7570fa93a6e145875c9d33123c24884d908a93a5e3898709180d3a560a789ae9c0b006c10b4d1f851200ea615c0a70ad1005e0f48016905b1ecc4164045858a0112250c68f09411c6638c8d1e97d31da4615475b857a2fa23acc117005d18263ac80390eb51816302802b0c11005e3d98016905b0b1441640458f660112250c4a11c09354e1508d5297c710645f14c1b8a16306a5f4c77b17d137de3488df69b0b1dec6c24d3f864a34fa0cac5710329341e15c8d0698ef1a2c63b41ed850207b2704c6ad1c1136ce0c08db299df014c6774e9380ea0162735c31d1cd53a461d78c349d1f00240d98b5e9d1b0afc3b74e8b8fd6329a744ccd318d53a1e30a85c50c993a1602e82d49d070ac43bd80a106420c02740c009010939fe1588b5f1c5200246d24e7d801603da73dc06706160b4a73cc0811cef0cdc1734e75837239ce19882e28493092c12481ee9ce30ae45314e6f8ee21f946304e6d8b2e1b6a735c3c905f939a60c081be9ccf0e4c3d74e6581422912731c2330e1539860ec82fc9cbf160406b4e5d87861f5272cc0091cb1396e1ce87e10f5939660bf8b5e9caf003422a4e55853e0bca729c3c9152539461c687ae9c9f) (q (ReplayFast.packedGroup 6 0x371c24184751632022c2fa90468117022c0464ad987c60f94338408d811a17ac823408d89be183c08d8567029e16f41ee8039168d022e26f8d59024a183c7e9808b011a01340b68ad89fa70ac47e9505f8322003a6acc5bf1926356482d505d91ea248c41688caa0b7254482cc8d5160a23fa82bc7e115053b0e3f38ec2a0ab00dc01a90530ebe31f25e9c22900761a445e94e2185623882829c14f0296003c15e8058a0a3264445842c38b6a137c60882c30eee18dc2b2848120a10b0e16185b520a6054c2d5863519ca00ea829c2c30b6a137c6089051090215940f585670ed2053c7fa83dca0a3137c22b8cbd0be2150c821504f936e0b92826c9b705d5412e3c89049865a1b6a823d04303d6159c5a3814f208b00e41ee50438ace3a542de50418016105c81a42c3858616d481bc5ef202716fc81e4bf1806e052c5a385bc858716d426f8a97150a383c0058bd517e20b0c2de4fcb8fd627523e7c7eb18450b0e16187cb8c22404a161c00d00161f2c3e7863b1ee61eac68c82c297e316d45428a9708462fc47e59036a07b40544a84fcb8c220ea47e550378b6a2a5c542800b206b2f542de50159ffe1e62657c67107c61e425f8c00b17aa16f40a9901497ab046c0a580f68b6b16d45f88bd5195e1aa47fa9037088a400c7db9035001d40de5f88caf0d523fd45ea85b5207a054c81a9037087e003a81bd03d02a62f545f88caf0d523fd48189036a07f37cc1744caf995e400c5ea903d207e40d45f885b5208210f40075041a00632f481b503f877e2f5281ecbd517e216d481dce2f1f6f26540074caf97aa2fc42da8a971f6e38342d98caf206f40dc81cc50b007540de38683650b7532be1458963001d2f565f88caf0d523fd42da8bd52053306c800c15300752f565f88caf0d523fd48008bd5007540968189025089d32be2da8bf12052400c7f18caf2006406a7f1c5b30b6e32f48058fe2995f16d45f8902905163fd46728963195e1da4007848108ea153402689caa0532a5c7db8ce5007616cc60d850b1c1e00b47715025805a3b92672c28b18663b8a5f8c5b517e21adc6729029204a406c819502980720a0c13e8b471c1a16ec007835b01da110c81450358076140c7065033932a388c2d9502b936e2bce15b8af299af0ac418e8cd705c5407e4a588ef1672230a1bac3750f393fc62b785650b0633ba672d02b204a33941ee8039168e0ea42d98611202137f66fe88b099cb1dec8128ce5203d240648089571fe2230280fcbf10d5216d480f503189a6105c227502f8f72254a815cbf10b6a1aa43bb902aa05b26dc174502b8c6e407a814c265005d409e4818959105a2362812c037168e3eda811c8d5105a23fa810cc311209407e3b785b70b66015c7114bf18b6a400c5f88f9b01ea388c2d9901d877e406a711c417001d2fc67118bf09f9b0ac41734eb39d6623227dac5712031388618e888e97e33ed471083a908463f345f8501b8c6a00ea80cc77b0ad2159401d80a508ce003a80bc4810dad3ed67cd814b1f6a405631d83cb00753ed67108bf19f36052c80585b309a6105c5f84b2d8eea2cb2710ce211f69404e1d49010a01b0ac45394fb5952e3edc7da803a9c4340347108a7ea0231eec4a9500f82323a52806ca970b660f2c1d484231f99402e0278fe6a013014c6778fe701ad4016603879a9ffb11fc26c84569fbb11d420a84528c931a3435b8ffc8b6b19242da90031e5d19262da900300760a0c14586490d1a1adc3858b471f3616cc7ee80d902321ebc51e803b05061a340c882b5053a0ea431b8611200a2542803c74512d540163dd890514ba236a801c1532003052c2db4fff980e2542715c79b11f60de446846498c921a447fa4649806a192400680091f3603dc7f3802b17e33f8c22846498b6a19245f8868d0d6e3fbc7fe803b01e6054c2dc8b47046638aa7fec2bf050e3fce11681909fdf0f541eb803a97e319242da8a970b66054c7974649801a00245f886a908aa2a5c01586490b652fc62da8fef08ea12045f886b70da61b3c7f98b471fea00ec0a98ffb9fea00ec7fcc14f0acd3fde448899111293fd614582830e153fce1d485b30c22054c01d8a3d0506064414e82b505760f2c3dd8c1c9fe3005c46b4c1d918a255c46d8317183a23125f8c00d08aa2a5c7db802b17e13fbe006844f0056134c7eecbf11f6f054c0a585b897e300245f845b59f6e16d47ee8481006e00246918fe70a993fb661888fe9fd70aec7e980831fd306bc0174fe7822e03da7eecfb71fba3f9c01b803907ba1a347b5c2bb1c91030e15d86df1e6a3dac1928301003e02ec061854c9ed70aec36f8f35064a06447b5820c9fcf00dc7db800d0012114401580f71a453f960d581909fbb16d47db8037001218ec2d98d230946140407b81171fba3f8e240854c9fc30a8452e4fdd801a11443468fdd0a993f7e3b781910ef207927eec9e1159615dc15d8a948b6b3edc01c8037001a16d425185010a06113c2408b1903d60f727edc7e70cd13f6606980d5023a022a7ebc67f15b916d67db8037007225bc1ee86350b693f564f587ae9fa726dc7e8c31d05c508e615d800d089e3cd411c45b5806e0034004877b0b6a03dc015844f1f9f120423a85648473064401682389f673ecc48c4fcd8c223f2e3dd8c0c9f930ccc68d4c0d981a25627e3cc710f71) (ReplayFast.packedGroup 6 0x42764a9909ba03a1eda1acc0f706b21ea280bc33105cd16d607b8f370a1616e2136c5b50f8a405c314903f0b6e120423f826ca02f16d43119016a1331c24142870ea02f16d43e285b31fc62a5a619c30d06322252600c8fb12d6239a2dacc010c7216d436b8c01202e1fc4619509591d6424e58888fe986718d401d848108ea41a422386110116424c2a68f130b56426461950938c6a00ec84990950c22089438590998e86425e3db8952a12700bc0918079023a424a84ac7690d22420a849c03b001e41fc13f83fea0d32a1422a8a97005600b42dd8e95181e00248348ee4a1231c3401c8234a11f075c0c8508b91d6235418682d2a02741fc0074c018b6a1b6480b86d71d52111c23a8481180216fc2a48f130aca1dac809905aa0f706a40c84eb7806a1d7c75b4c018b6612c42a68fe3180241ea80bcb350dad404e0da902c9c3f0a640c681a90312387c1324e2b9ffe254434f8e2aa00f1f6c84585b28b6b404c80390170b6942360da82e2a113188c2b25007a112108c22a8a97005616cc2dd8c0f15de1dec8035089a026423480b9088a11b114c7ee84811fed16d62da8f9b20ea1532845c505168d42262da8f9b0a9a18f4805508787fe0fec1998daea10b0de41aa50838ad64206026800ea0ff1a4479b870aa0d31da42b54eb781ce03c475b802e97cf1dec834876f014a2f9a83ec5b320ea16ea83dc5b70eb2013c75bcc7d001d2d4e5a98eb6a0f30bf400781dd007541de1d788e094fb3e6c53e9075829a402a803c611200d41a63bd856a9eeb1dec7ba5007981a401c83487baa0e7240c1d788eea0d330941d79068a00f240c4a5900711dd41a683488fa984b30944735071854e0ebc5b5896b1aca09144f2837d176a260a834cc0b11f930964748c251811419e7f5906380f6003a82ac5b30b6a2a5a81fccbd08a2137c2d950398bde2a1259ac48108ea3fda52ccb7d07fd1f162f28a848b6b16cc7f1835b806e2d1a1acc7c515dd022e2da84df01160d641ad8417083240e45f88a59088a2cd401483bf00762e7430786250b7a0d8c6ad501d8e8a251a59acb35005d404619a82e494b3022c1ad903906b216d42df8b9d20790d6e1ac808b0b6a137c1ad8a590d521adc51d8f13078638d252cc35b0b6a137c1ac808b18221154789822b078638d43488a590b563d2252cc70d05161d7c2858a59001d0d6e1ac808b06b61aa46f68d5a96170afc0074429a0363d221adc5b509be0d6404585bf0846115422885490bde3c4c36a842906b52b6634f894088530acc6f98c1d05ca06bc3c08ac086b73ffc3cc8ad086b3022c2da8359082e40e45f88b0b0d6e0d6c4c5839508523efc01d83e704ca0d9431a85bc86b70d645858445087e1adc045903917e2105c2da84df15b217ac1ad802e9f7f0a0c13e826486b7188c2de836506b63efa56cc3a90c1e03b42de861115b2404259ac0ed203a16f2585c08b06b240e45858b34a073106420b870f1fea258c1b285bd2053054c81c4b358b6a137c22b84811ffa0d6420a841701162fc47fb8609077e00ec31a850c95b30f5431d803a8c9308ac3874359811616d426f83a917a62b642f285490bde3c4c81490550fe2418c35486b7089638d460e8e3b0c920f041c4829904ca0d641b282270ede40fc0f38b35080608346d780c11d26003a59ac3072022184446a88eb166a159a324c6b70d52022c2da84df007209f4324800f06b203d402c8b0d0ac21dba831c5b515b240a40458f13071217bc2df903d045638d4348876d1c3a003a82acad920aa1b625f8c15317e1415622586dea07f09ac2ae85bca06b33bc2b34ffb8c6e3fdc4d78b169fef18dc58c4c1d856640fa56cc5b517a6022c26f8423150a2a2435486b7090611d423f86d3205230742f5802f15b238d67fa822b0e161c3c258875e95b317a42f585bf07523fec1de894f12a222b446a879d20c6254c3dd861115b23fdc0b68e349fef150416580671fed3fee2f48df520822b6260ec423206a30747fa8ff91ff612c438783650b7930762df83a9077a0efc1e08c1d011e406c2b34c1d929e22b483185390eca307417887b90e8a23a281ac4df056602346fa860f07ca26f2814c3c301151f46115826486b30d841ac8264858718dc833408b8b6a0b0c354808b1fea1f44006902920691f4604582c30d523fd43e8815320353fe62d587091b8f142c3af4bd38a86371a3e8c7d101160b0c3548ff50b6a3fe422585490a863c4c5e9904507ba053c80cc4690acd2f4e7fa905517a640627fcca891b8e11d40f58ff907b91f4604582c30d5216d43e89068a0df1dc43f28a368fa316ac3e88708a0db0b8c17582b7010d41ae18889909b9b1dbc5ff8dcca0d3022c16186a91fea16d43bb876f206a419c2a18f130ad2053c02a8bd3001d40d600584b32069419e5448dc708ea2c62832c7eb15051f2e2f5802e8117022c31b87caa083188c3078dcf0119022e2da90410115418e48d8af51245411e58288d492ab1e74481892112aa236445482a115350236092812705d1022e16185b509be022c2f2844b0be2150c0469063208e1adc66b86d11fd9418e2f785430a9217c422586b70b7e1b7c8319047a08a11a48235045806e4112831d05b20c30c7c7e64d59936e3e82046c5b505861aa40458bf10a8617c42258b1904d62b2c59885bc81170b0c35b85b51512))))) (q (q (q (ReplayFast.packedGroup 6 0x37cc51280f51c2516d6061808b0b6a3834826845500563f04007838705660da40c0826ca15b175448d4fc1a09a115401580c3011616d470686d9001e06ac7068fc0a11339344c150699fe6075c01d504d81861adc5ee904c9a4b284c1918d2520f13fce7f9803a9f830acc1c38fc0a09b030c04585b51c1a384c5c186dea07337dc0074fcd8e1242643af4e138d6e0acc2248df3183a0da4512875915df089c00745b58566134c54b8df30d6e0da45128c1d01ea1d641138e228187030c57485b52072384a2dac0c315de2ba42da8cbd08a2137c7e6504181720fe27e6c575181f41f42a645b5981e16d406186d51fda2bbc22380c30daa2ba419a89b7143e3f342a48f1305d6407e0d7800e9f9b1204577854d217a2bbc06184810a9a11d43b98bff2105303e0618aef0b0e2b6c57487c5181e32f483e4c0f818616d436a8c0f19fb408c4a94c95a1023692607caef088e030c2c38adb0116020c0178335136e1fbc69883fb0ed609641714aef95d216d406184530daa2bbc7f68ae9152e2a1482f4aef81862ba422986d5090211540158fdd152e2a142da808b192a1da42d985bb20d22bbc6074c95805a00ac54b8c95066a254c1048cfd20fa0b927e3c8e71c7b0ebc7e34cfd86e62b9c7ff879b203d325619a8775056233f471e8c9495d3030c36886b70b6a3f342268ae90a9217947f6833520992ba67e6844d01861b3c36886a90b6a41045748575217a1532574c5750a9a158485985b70c2211a43b990ad21122ba484150bfa03e256285ed07d1f362d1c858c037201541067e6844d01861adc19a89b72033373c1714ae7a13215845734fcd81861adc3548a3b00561b3c8188a890d5208246ad4bd385620c8c7e6876f030a223a2dac0c301161dc43f289ec858725442ea893684db0ba4171833b010d08262dd81091661030e13686b7018608242f78a890da60b0c2da4a7b811e159a2dac5e91fda17bc26f85bf084629ec02d85b494f7373c81642098586030c5e985bf04da022c8208a890dbe17c478985e50fe20a6410483730f3a2542104c20907f60cf40b78c1f006e29ec80c504197a6137c2df86b708ea112c36990bd208226dc8588fcf0ace04943b5804d05c602f404350bda0b2409a858c4df208240b43b58fce8b6b150448e42c38116030c5e9826d0586112c1acc7771fee2dfc28484688187253c1ac85b504da030c3d487af217e42f43549031089e00ac1ce83ed07e642c4860d01d146a16ca858c373120a248c46d82a1153616ec83e85b3021222ac74a90b101a2154c3b745b584da0d6406187af217a1aa42da90bf889a27aa85ec44913d53256158877b192a39fa0a3c03903c1030e0a38359018642ee85b8952a173141c23450b7a03a42ae3dc90a791d60ebc47f50a18c22425282fc6230b6539ce4db8e7284733a542db40c3828e0d6413686b70d52022c3bd905f0dbe08e4192875b001e213c06142398dbe1dec192875b001e213c11c505f8ef61adc36984491f9e18443118fd321364082803c82d11a93746029800e9a4b05440a485b8828f0d648538d2504da1aa404581470dbe16d422690ad1ba21fc410490070ede417c84b85b6a0bf04545985007a00e16dc2a9854d023a00bc60f8299067a0fea803d00b15fa2df2104cd9904120ffa6e8d0ad1ba2188c2db4dd1a01637426c7c07f0a99051e13686a9028e15862588d8e828f022c13686a90d6e0d6469290a70da642ac3f88449028e11d424090070c2215843b5856b152a026c00782b515d341fc57490208ac31dbc2b0905f007642642d880591d6e00bc8508071023a0d146cc4eb7844a320614a826497cb0a9c1888c80828f00dc01a8eb70ebe2f941ff81470b6d42ae31190a5200f09b41ac8449215a11d424086b70d5216dc7e785670ed6014c82f4f379e6e401a853cd2506b209b435b86a9011642ac36f85b5064a113485387f11b320fec14b8299005e2edc0b090a99a4600ea853c6df214a429c854800f05763cd485acf37032136362588d8ca1673adc80550af85620c7c17150ab890211d4812cc9317cd403e12d83a69a4b42ac1ac826d0d6e1aa469286df0b6a11348079025212f1844838d09512a540964db83730b6616dc25880d91d6e0464805803b074e15341338297047e095438585770e86347c00f820d060e2d4c8389025212d41c6481895920e60d4a812c79b0f3a133c4a987b9027e40942ed86191305409647c907111c9403e85284690c4615c480745b5a062113c81287090e1e426401580090b6a00dc3af4d2586b209b42408475215e3492858c119166142be311900f8b6e403c2b350ad806e3adc31c85b6a15709b43548c931c9134961b9844b0da611244db905d1862409c69288f8a1530c9401d81db1a7e0a5c04c8f76a14f42943148eb70b6d429625886250b65417e8038f37001d401e3858d1f20bd09be1aa835304de087a1acd0070c7a16dc1368149006e0d64225846913c1401e3bb9007011618dc4b887db21471d5c01d500781161ddc8034bb782322eda803c637200d428603b902ca0ab0fec1ff833d16f90d6631b87770b663f3c81841a39ed2068a136c26d20720d6401b8109168e29f62558fd486b30d6413690390dae120423a8a7d088e3f5253ed039152e41a42d9435984da40e482a86d7090229f422a8a97005616ec1ac909f8c22) (ReplayFast.packedGroup 6 0xb4757445388a6255a2dac5bd09aa37cc22bca2506de0a0c11b4453918a244c47888ab039e2c82149c25f06d9077e19a888e818700ec07985bc81171e0486880c303be114c26f8457090230447fb80c303be2a5c22984df215a1e042fa84570902304482180c303be2a5c22984df215a1e042de898b1ffa383c608808b072a192407986d90c12143401d82930b691e064aa80c308a6137c0ef84570f02115400584811ffa2a5c8568ea90b7a17ac07b8141163d2556061845309be077c7078a97215a16fc75485eb005e192481e47818116114c26f80c303be42b47548c111d72114c26f80c303be42b475485eb152e115c2408c112086114c26f80c303be383c54b90ad1d5217ac01786490b7a03cc7fe8c1101161b64304850d0f01077e0ef90d112a92ba63b9856e83bf114c26f90ad0186077c5748417087e2554005808b0b7a046c07b802f0c1e00dc0a087ef1e021e2c1fe825b08012cd608d85bc92ab2cd482b8954966b077c574800b08a625542fa8417215a16f407b8035006e262c21f800d0d6e1aa426f89eb0dbe3f3414c8db892ab077c5748417215a16f40058453018610fc20a86b701161b7c26f811b0c1e03dc0a0802f1d2a16fc2b3856f0afa19843b58dfb05320ffc816837312a9077e0ef905703be2cd40ef80c3215a114c26f808b2062113c20a85bd0236183c75cc4390cc23fda0efc6b70d52030c856845309be077c3678a3b206210542de90d10236183c332c7731d71077e35b86a9018642b422984df011619944c585f50bd20e5455690cb08ea11fc21f90550c12405c58686d3087e1adc3548fcf1c76003c3b581df2099432e818844f0a46192420a86090b7a14347d44665a15a114c26f808b0cca00bc076812706d60afc1608e230b793c76259800e8ccb1aa485684530116199423a847f087e41543048f1d202f14342d790169e3b022c22986a90cca10fc82a90ad09be2c3421f8fcf001e1dac86d46658186114c26f80290c1e1aa4856808b2062113c36f86490c12405c07984150052137c7968f1d053200ec28686630cca0ffa061c0c3215a114c26f90cb18223d226fbcc1d0566094c6fb40c388a617bc2df808b21961b5c21e80c3207a3c4c82a876d0d22437468750cb88a63c4c856808b088a030c865901721bb03d400750558c9216bc82a50db844e43667968368a02f16f480b8d0f0582388a12ac2550e1d435e45f88eb039e3f1286ac8bf12a2250447f88d5114a067c18a89c0a1a7184484d50d18fd629fa3c3c3ff0f0e0fe2856d0ad2193184431b909ca18f3cb41b650ada15a106422985ab21323eaa856c4530116030c26f85ad1bce42b422a8ded1f6d42b62d68f1320ab405c6f58d0ea02f0afc11383709f5718d47d54e418eea39027f9c1b51ce53f0e159876e9eef42b449a4f3786d209e41fd4f1d8d6e110c556cf2d155a00ba4d1c76b06d1114e22984170b6618dc4d14df79be60da2640c7f120a92bbe1c48aad844632024d1c453082e10642b0909e8f0300ec1498f2d0b6b088c80b82648ac304242b090990075114e3c080c30b6a108c5778df706e6114c2d985b7206643344d18b4706be0e5412f8039155a3f0c81f4aad8d521b4478e44538f02030c5ce80c31bee2bbc27485bb06ba04243c085b5218e3cdc3b8863b00763edc556818503160dcc2118f771f86114a7bbc37308463ddc7e1c6d5200a2b427bbc6db1cde0a5c19f8f769f6f1aa43b74f3781861e046fb8aef09d216ec1ae861108463cdc84d8c0c9e6f1aa46ad4f1d965a3f0a6fbcaef0186022c6fb9033219a0afc78e4df789d2042486382bf1fe52bbe0618aef1bee26542d985b71cda268c079825f0962003c3488f369bef2bbc04580c31bee431406184d31e592bbe061808b171a2bbc7db50c386ce1c3a577c08b01862e3486490c48f031e04061808b15de37dc86890c316664312868c08b01861e045778df7218a1e0404580c315de43246fbcdf70b621b72599c76d0b622cca5c6c2bf1719430e86184d31729433e7e690c98b6237ac1b550c38b760d7c3874b958ac218dc7e685b1172a1b7615f86dc972b430c3b5837104562e52577c0c30f0239b4115899501162bbc585836895df1e0406183891cd91e0657780c32192022c3c084e90212433c3d780c301162bbc864878109d204241c690cf857e254480283731fe70da4116901a8f030afc3c090cc95df030c864808b0d520afc35b8aef219643342748109219e18d47f950cf83ae406a866c5b30b6e134c076802ea1970afc3c04aef857e1b7c22490cb09d22bbc2dd50cb857e2bbc2db50c9818640cc863c4e9218b383400750c39bd61dba859c3950f5d41361138190a02f07e41464e1398e61b1a692c2c312392e561c5802e95df03b4017878187123c7236ec23306e116d6061808b056616d436e84df0a923c4c6f98b9518391b762da86dd0aea16d42a6807b1c0e030c36e87810566022c5778cbd08a240fc77387730c6a11a46928cef0ad52bbe03d808305662bba3c0c2b30d521adc226876f0f0237d236ec0c30b6a384c2408547209a32f470686dc9e1f0acc1c38fc88dbb0acc36e8f0f202e1b72826c6b71f83113460e4e138b6a030c045854d1c2601ec04182b30dae2bbe2238aee9c2701ec04182b3089a2bbe6f9802f15de0da22dac0c3011616d426f8a851512)) (q (ReplayFast.packedGroup 6 0x43fe115802e9ac71c7c6b18514a1f719dc72687b5027e43ec36250fd8956139271cc3811c7143ee27981009c37176470d4651804e260443889650a2636243284db98b0a36e2572c42315ca022a734c2531cd1438655b85d51676208c78d879c94f7116453d4ef788be1b2263dc4330e3e1a7a55dce1718162a7c5578afb1c9a2bd412584cb022233b21dccafb09e62aec38c8ab115ea04fc1398ced0066259463d806910b236a41dc8cbb15ad3b1645d8add11cd26ae54f90e1135537be231800e94fb338c17f435d805a37ba0fec1fd12a5081603d855083fb41540fe82050e521a24360835d1d8a06b40db8ee5131629f2762d05503fa081439486890d820d748118da7873a06ec4c58b8e840b43ec0fe820505620c741ce82e30d6a2a0e0dd898b0f5d081687d835d03fa43f4541901d1d72426c1d48611040a1c4c3d185b3092a3b144a342058da6415487f87af07420e7c77b8da703f23cd43608205001d369e11c8da6a1ff2a0c2f9898b0f4a06dc14c86c104ca1a3470a8dd3047a00e459b50fd86ba408a87dd0b706bb07f41ae817b0bea03b43948aa3a03a2a8c3db41fd83fa254a87cc6230af2159a87bc689096616d47178d058b7a046c68e41fd83fa253a593c58d12b524e60dc86891a0a1b020fec1fd12722c9a64ac099001d2cae15886c105ce1da4345868d192924e6595901d21361844725893914492cae3448e4a964f2c9c59586d3219f433c47f50f180fa0baa867d0f1212a1ed447582a720d622fa59ac8eb062222fa595c1fd164e415436f90b712a206e463686890d821cac38987990b7e425430890cf1ab107f659381fd0da6408a23dc56f08f615a20fec1fd0dbe2cac82a86890ef61dbc64984b30b6a108468e90f7166a16ca87bc55f21eb34fc7d54e258b7e2c02595c1fd164e38945a98689069e23544a883791a821c4c5954e25964e23fa53cc7590aa107f65938609204642dc0fe88fe840b389470a41fda03a1ee41d481fd040a1c4c53c41fd8ef61db46e980a503f929e64a8823b9a822352102c77b0ede0af415d86d320aa1b0410281b703f2080411d82fb051a029c53c50f3a03a43c64b588eaa1df232c18688e0a1cb020c8724b2b86a21ee410c8b2a826704f409950ed86f20a841a850eb862e0c6c449499b93360b52099c1330169433e3ac85b6a1970ac43bd90c196261a2c34686ab192a3e32856c77b144a2c4a82ac6b3011540067968e34964f0d745938d1d0e5a1cac8004b0b99b22c2a800c0ed0e263cb46408e6d0b761bfc25890c71a6a3cba7d4c79912a13ae680e87b8964f0d7435986a7164e1b4c75c4f6d8712095c1b44eb98c12254c7dd901d1d721cf426b84e321813ae6016838904ba095c1b490c7057e03cc8564b2786ba1a9c71d909f06ba2c9c39e84d71ccf138c2d94c819b022542593c95106ba095c12e871312a61b7c1c48d81203a16cc2db826b01e62c9c1b48c810ed615bc2b2857d152938d615c8f6c920f3c4c2db45b1920e1754485435d81160d742d886890d8216d471a898b171e0e5c01784ab1c1a40e271ac68904be38d482a8b8e8b63254c2d8901d06ba39444c58395164e1db41b58b9581ea374a2d8c35d01161b042d881b7172916c61ae808b0d821b7c2d881b1172b262c72845b18d822e543048873037a097c66c84610b6238761e08f2e9b1b0afc1b8828d1f5133661608e1c972b399c0dd898a8b6306f412f825910e60da414982b901e6432a1aec35d0d1233646c685b11fea40022d8cd8d1f9a12cc2d885ab09561b745ca90ce99b3022c1ae8cd90d1216d475c903921d612ac258823303621c2c736802f0ebe3fd46e14eb9858203d486f89950b7a38d47fa84ab096200bc75c803aa1d7022c874c00f0b6b12cc210870907df14247e6435d92a60d742da90d305660fba2dad0d306ba022c360901d164e16d2872cf130aa116d60dc81b30566437c0dd90e30566437c2da85af0dbe003c826c46308410d761ae90d30eda0fbe80e8dd3164e437a1aed01d21a62c9c1f786d30116413410286c1036e08041ae85b70b7a1f2c26a87f1005e049c1fd435d85820afc076835d005e439400750e7932a438e00785b70b6603b4253802ea09b0fbc304808b21c641340d6820103f2439c1b8828d01ea03cc53c50e78ede437c87385b70b7a13546f350e781da00bc11b835f001e09e4872c4a70b661f2c64050e387de022c0db86c094f300ec00784ad14f143862df84950b650fbe7dd83ef0eda374c86990df81ea2654687836b0b7a3c4c3e5812709aa183a86dc68b001d0fbe8698fbb01160fbc07986c110e60a4c15f83709f77407459343efa09a022c36f90db037a0afc004887306d20dc408c802f21c60dcc0de817f10e61b7c3048fbb00760a341f883ef21be4382871cf131b7b15446de854aa1c32544692879ca1bf1f2c7cb50db90e64074304825904be06c485650cb83c60a3401d50ad964e0da416082b903c60a3401d846188c2003a826c08b0d81405e33483f30cd53eee28b84a308ca3eea7cbc66f090a19b2149c873052606f2780c3331f2d3ae60a7812500b11f2e2f387ca9d5f15bc04f85989c1f09ac2b74db98bca152a65fc37f197d2c861bf879c963f0acc00480f5132a01ec2da85ed03763072512c77b1c32374a4abcd0f1e250a4640a884b05212556256803a8f03) (ReplayFast.packedGroup 6 0x660fe89410032253a01ec677007903564c487ac807b26e44bb869e803307f436b801910f2035401e847703d6235433b83b917ce3e6c240846f0a9907ae0f581fd0dae006443c80d5007a1c4c46a867708ee2b9428a8bc30e26229435081a1063225cc07f8797123a2bb42198977068e204466f8855070907ae0fe86d7003221e401e871312e603fc46a86450cee1e5c2cd8ae5137214546dc81a1123a10cc4bb802703d632ca23bc5ef13161cc46398476807b035443c81fd0dae022c01e8c73090a23545f3cbc3077340741dc4485807a07f463980d510f200642f78477a03a23541dcc91d114a251c18c83b90f6d00f601e808b01aa00640fe86d7209a3f5425590fd15ce16ec23b84850ed21db42b58be719dd2bb646a88a5126e247447f831900ce0a843b38c3905a6149c294819903420ddc3fd8977101a174c2a049759d56148427f8708807b00642f989eb03fa1b644c5829903521b5c045904d0bde16fc33b80d510f2003c01e88d5114a247418c8067153a1d9461c8541032625dc1328aa7045623fa06ac0d5129d19464c587a305320fea1f9c281030e079a06ac1fd0dae16040fe86d90dae006443c80d5128e235433b83f3123a17bc572854a87e719dc5638611077232c418688ea81ab0cf406a838d13d6312c2f984ab0116139424287a920fa0fcc5e540d58b0203545768677067a006c328872f12e605a406b811715ca1b1422c848b14221482328c08b0f5e19dc2f9898b0532364c36281c508b208342458b9b1d56148427f870c81ab16043a8874f0e862bb449b88d50cee0cf400d846b01aa1ebc389897301fe05a406b805b00fe247435081a11972145430d84330ca1035623585bf0bde262c48e873118fa022c06a904d0ca7026c00740d581a6035402d81570a82193c32984330c3625d2576c7ed02da164c5764d398b1a152a61fc7650a75096e12f825b04192f2603f8ada959314143af4879803207f436b86d9073a21e45648aab0f5e2da41988bc9103e0b8c17582b704120ad40438e2317852f263898c731c8d2b26639839d15920cc400d8abb0f5e2da45e48cf5215e0b8c17582b704120ad4040800f1d562a5c26b841b0e76122c14c91210192079c14383f895770cc41ce85f3131606d414c91211fa60b8c15a81e7050e0a041fd87a304c921e600c839d03fa1b6419886d710f22aac3d787131372064c1ce82e305d60ad455d4bc98e26391a55dc39d0f5e1cbc4b98731157601dc78e907c957703b45e48eca95570cc41ce85ef131617d40da906c90f30cc41ce801b10f21ebc4b9807d02d2397a43cc879073a17cc4c587a3036a0a648908eb71fa606a40f348799dc23762289c1b5005d006600c895285eb21d488541339dfe3c4a00cc1fd128207f436b801905ea24dc46a89510a2619dc4a88d6315ca340c5dd87b721361eec5258c6b0e8641341d4813311fd144e30c861b1ac6340c88942f585ea144a2f1cf830bc610f46e7451388d6254449b86770a2622946b18b3b2232393452588708a2719dc1628d6315ca43847c1891c85eb11ac17a8951126e229433b86190c36358c88c8e4d102a21bc40485130bb634e217ac46b126e393417a45e39f0644b47c98fc885eb19dc4a880ab1ac62b947c1891d2232440a00cc01903fa25020ebc1d71edd006600c895083d721e42f1401983fa1b5c00c8677225d00660fe86d70db2006433b8ae50f6e426c3dd8743075207ac8268325026642520f5c743209a04cc84a81398ef6446a099c739221e003a00cc611123a19dc32281fd129e1b5c36c859b1576358c4a38ae51c9a43ec3a787b5003223540808139027a3f8447f813311d638ec15c83bd21be2fba099c30d1555006633b87430e9e1ed430886450b3615e45c0904d020204ac09e8d89003204cc452831303d623aa099c579066205b400d856d14ea035c475809b21022fbc0d5813311fe3f9c17b8a11038a42d2099c9ad096241a200cc13d08d607a417a88a5026602c488c801900ca30fa17ac579066205b400d856d14ea035c475809b210231fc17a8bef035623fc0e2823303213e5e08e811f05c937762bc8f970cd211dc87c8ddd0b6d2e063b58b811b9d44be5728db8a25b1634703512b80f615cc2a74f9198b63e443fa512988b22902893c2bf06dd4496141836a83d741e40f54f3984460da232dc65b02da3ce261ccc390ecd448e0048086a2430cc40da820c8d271a4c88fc2c10edd44763bd8325223739843ad800ea2331c84350824b0f35398615d8e60a1ff0ae41de8f2d21fd38de55c87611c6d3a26166853c825b19dc63d8b5b0e42186430d8cd31d1204b2739c02d036a0acc7394a799e26241c2d984ab14f13d9e006868f1ecd37266e48550835306a41148264a22f0cf40b68402a22b1a3c25988749cef01cc73b511397764222760c2c121be3b0401d4ecb85663b2c0174e6d8f9639b2888c5bf153d443e07a82c121be28441b88639221b08c401d47398d220afc39c4acd8582437a438c027130221c44b285131599442e7898e6ca09b1a3c259904c9b0f1dec6c35109986223ea883cd190f5d33462ef8cd0a20b26dc1fe50ff86d60da407690fea1f743ec3dc51038c32186c2ea8815188e1e74437810b0a26194a83cc31d05621dec232846319c61d6c83c488b8d1e222a0e6c1cd0ea2364a880c4cf0d3d))) (q (q (ReplayFast.packedGroup 6 0x36c483482e29fef3fdc2b44bd386462ffc1588bd30ede369434790809fcf28bc7f38f48a0d3064c4dd5051801602a2827d07711e9411e3b9857b14663fde2b28fe784d6339a3a2c90d0e8a244a7aacc7112893bc648d874512453abe2f789b29a9b1ddc58b8d4d0fad375618488d69a9b3bd474d4ce78b663bc42de4cc3836e099263ec33305c900f601e894e95cb1cd40d886c094ff06ec3604a198a0a12da23eca190f5d0ee60dc9060807b00f400c83b90fc211f21dcc03d00320ee43f089b2877300f400c8a7f0f460ee253fc03d00321f8453f4ac5806e002c25680f70b7929e6051803a94bb1f8437548d1899644023e6c1b5215d0d6615090591986297211ec5090a0a1084007403d803200f41ac823d1dea3a6c678435980321ddc572425b8fce375201ec019047a00f4344825b158a4154468875700760d643608f5f18fa1f0c3e68ce714f131f601e823d11a20064344825b0dbe2b1475743599a3a1be42f5835895cb006411e87e70fa52b163aa84b110ea1f2c2d9425b807a1b4c11e868920aa00645bf87cb1c5e4294234825a94f31f2c76785b286b3039c2dc425b8f9638bc3bb905f0ade3fdc767876f00aa003c2be82bb015108f6562823d14f23f9c3ae803504b61b7c01e905500321ddc23d8b371ba625446928ae506b21e64007871308c61b0477c8e4b03792cde0298b370b7a2f3626a85b6958b08f453c8fe70eba00d412d86df007a415400c88c90eee2b121acc7990e261b040d9905884b729e411e803d20aa00643698fe71d36096c1ac89511a4a3d521acc7770d16374c7138359179a15ba12dc23d14f23f9c3ae827f051200d474d803d0032415446485ed1e2617c4369877704b6411c3b78b310b7a09ac25b8c7d1fee002c6a650478d16389c25b8ef284b7322c192801f02de096c1fc4fe7847a006477ac5091de93abe3ab8eae94f300643bb803d14f208f400c87570eaa3abe82a8eae9fcb1e042db4fe19c5e3f3e3c08d049d5f1a24826847b0ede00ec0a480a3001e16f40c186f90d8129e600c803d20aa1b7c53c823d0eae1d545bf8eae9f4f1c4c68e86f90f32039c2df85b89d5f00643bb803b1afa34142348eaf06b134162598e2f1a0a3d9a53cca7916ff06dc636423d92a23e9c00c870516fe08f2751c76d0d560b8a5bfc0370eee2c5c5bf847b08ca0f841f28ef900aa014c02685b705ca399a11ecfa700321c1401c823d0eee2c5c5bf83e707c20f9469286df007a41547518f558f321c4c36081b920b13a8e36f803d00321db434686ab1ba6079c171820d003e026c63e85b31ccf16fc82c48d1807a00644688fa692730cc449c48d18d1200e425888750e2208d40c68aca847b08f47d3469d8be23c4c68e8c6d04a61c2a11ec03d00321c1482a8037007223242df8f13047a1f643e983a90ed21a7436987990e262cd447588d10d8108f600c803d20aa00dc4648f130b7e00e4382869d0da600e411e87db0ed22b963cc87130d8206ec82c4875896221d211ec3a907ce0f843cc8713166a23ac11e88d18376411c5a990508f93347475147058ef20f243ed469d8dbe06dc14c879d0f320dcc389823d98da1b0411e8264807b00f400c83b908fb1ddc23e87d6890712c45f0447d851635f44d78ef5007500f600c87e712a200f423e8fff1a4a1e6201ec47d09061b5c36c80191eaa1d0c3ab87c90f861c144a1803b0cee364c3628ae511a2071422c85bf1242240c8268ef30ade3e2c73384ab013e003c477860f11520a9c07f8125024e0c4c7f188d9007a019c34e47058dae120c23e80191eaa1d5c3e186d90e0a00ec468c5b7029211ea382c5bf0f3a0dcc3ab874308f63f3c826803b0146052400785bd0d2212ac382860f024a23fc5828fe111a23f8e19881ab05d53f866c99059038a0ad47f24fa78032320472f4f938662413a7aac48300321ddc7aa4f6f89563e9a7aac01919021f6a23ec47d12a12b162f685f10ae62b1223ec47d09063dbc3ae80351ea92b1623d8ff71d2a118c5624f6f88fa1cdc0458fff0dae1b6400c8f6f079a1f6c3b590050f320dcc2df85b70aa2152c0a0858d08de0cc41fc820105c53dbe23e8f559ffe36044bb447d89061b5c36c847d0031399e1928c9305f9387e14c83f899030f2c1e6803a88fb1ddc2b9847b1f9e3fdc826847d19022dfc3ab803b0146052400785bd120e1a4437c8e1f159532061e58d7d0075120e2418fff0dae00643bb847b08ca3bcc2b285050b021f6c1e48cef190216da243c7771ef1120e00c84b109063d5473384870e813d5624184b100321d5401c87090e1a1a4411a848792e21f9c3c04483896200643aa8039006e1b5c36c89710b7a17c47898b31201603dc43a800905321da43ed83c907ca0f840f382e51eaa098410684870906153a7aac08b0e1a153c5cd848704193b861eb8acd001d339e12f8ce69d9713542de423d8d1a08f2751c6891fea1c2c6d986c085eb12c417a4e5f8eee2dfa4abc5ad12ad252e7bb894a9c8f1de47aa4e0f92aa12da6bec637029e052c2de8c7d8eee11ec7074be787aa1ce40074aed8ef23a8a4bbcfe3119316dc805855090f3232457c88dc90ab1a3c2598560890b1a44385818d0edd11de01490e488671dac17243b98c6e2c5a00cc01912a500f633b803d054a35f20fec5ef0f5a1ea41c98d1909c2135c0f5d07d0aa1) (ReplayFast.packedGroup 6 0x2a362be8a8c9a531de47294ccb89c63c12656c77b1d99328618b8cca987b0ac47014ae58d1a2b925efc5ef0a952eae18e900c97230ad47ad4abb8eea3d1225fc0391da1127625f849c936715246fd4977882e36ea402c2631bbd1f1619e8e048e931ca465046a78e92074c50b447b808209ba02ac0551db601543f5847a890b1dcc2b48ebd15d111fe26b873a88f7015401e880513b211ec4d9805488f701548328c2300aa17cc01e847b0472346435383391f721dac3c7447b8b7e121402a803d08f61dcc3c6857f08fd11ee4c590d104ba09842f989eb067e194423d820e890b015401e87710fba121202ac03d141201544d48908890b1e343b98b171a9a313c75087570909015e35d8b910841015602a89770ee61f1401e878f00ae2a145c2858315c6007c85d82b1154236942ac90ac954306e485783f1042d26c654281b91037085c109829703cd015e4a8881b154224da02ac7730f8a00f457186891fc21dbc4d88183001e015c02a8a1108d22ba2550c5d520b1206e47a89171036232a096caa102592aae0dc90ae95171a245894a85836637c2534c7711b21299e03982e494ab06cc4d84897a13236cc38747c5807a282444b46638cc6124c24884150f89225e44b89a98fca41b46a6499d9232232c5ef88b492ef1dc43f2803d0f1d12162bf803b0296053c24285bc912f225c484c335067e3fb244bc951219600f43b987930afe437c44b8e8f0562377244bc77317fe00f43c9857f0f02236c7b3800f056e1dbc71384d50c1e26dc76e4087809e045c043478586861e4a375c8c518fe22ba096c29d0eca267417240cd87360494219403d807a04b406680dd0bde1e142a685b70a96045c04589732179033637580cd20ae04b2375c03d025a03343ee8805007a1bac06686d503bd1bae36d80cd025a00f43ee8c4f16821dc48688a8b195a1bac1e68e9b0a0a13fc2d9898b0f4e097444b878b068200742458ac51509225e3c884030b2e05ba11cc5f31316346413087aa819b04b401e9065007a04b406687e91009033611c812d007a1dcc06686d51d1e3fdc3c587850b06007c4c585f321a227ac14c82610ca2083423dc403208a051451e40cd807a1dcc09680cd08f615fc67385650836140486887eb0dd636fa066c03d0ee608e40668e8f1fee16fc2c1847e847300f411c86d5208e00f411c86d50eea04b44848ff70f0a26cc1e3c98b0bea17cc19690d113d60a643288403078e05ba11cc03d025a1b6c3ba847b0afe029467385650836140400782bb0ede1a4411c447fa21230c475f88f5116223cc44b8431187a1d9429c40cd825a00f423f8edb067243443f58a4d15562aec7a0898b14d2033477f447f807a04b423f86a6847312dc01585f304711a9e86887eb066a32b41ce8a4d1e82262c533805184c23bfc02882e288ff00f476d812c83131b4419186a7162501460288086825b00f40c486cf03be04b401e81890da21b3c8238fec831300f40c48773145e3d245d5803d031204b44bb86d508fe3fb24bbc03d1fce062223fc5e51b7211fc69489f1028225da0c4c03d03121dc483b81df807a1dc44d44189807a295436a904703be00f452a86d521be062484841df83be167401e41df94aa437c0ef8e18a1bf349481e50cb9a4a416252ac1df14a9424601e8e8f8ee616dc2d9826b1fe13866717803d0daa324c6eec7751c5e16cc3b7826b0d2238640074a55825a00f436d8fed0fde37720efc5bf207a077c52a8189007a1b548234189807a1b5409687810ee63fdc3c587851d1e0622713c69119ce2ba4713850921213a3e46d8f670d22003c3b98ff70b063a3c258826b09aa3e2c0178daf0076049c14b84029d1f1dcc7fb858319ce16f4574811b16fa389c1d3904507f906263b98ff70b06007c46d8f670ede06240078ee500aa12161358ae8831306340c1848503121c3c282820d04fe1d7a52ac03d03be1b54823803d065a1e0446d8f6702720f1c1e2803b0962339c771850915d1236e271874083bf077c183812d2046236c8118959120a25145ef88c483bf04b47f6803d0db616443f78a54825b00f409681df0d9e3f9a5fec68d17f9077e01e81df0daa3f9c09641df825a00f436d858b03be1cdc04584771d1e2c9c2a585ed1e260cd44db90cb0ed61dfc171825907f6100c0a2816e980330044a250cb825a00f436d858b03be1cdc045854f00f6152c2f68b27003a3a3c23b89b717ea003c562852108c6122a595cb7d07f11a9e35586a716553a3e2f285870a95335e2f68f13036a335a096ce8f007a04b436790cb007a1dc47fb87851a99432e01e812d0d9e411c09686891d1e00f43b88fe11b993a3e74790bb007a04b4368832321953a3e01e812d20aa1a243b990f71f1d35f615a8e8e825b25446be812d128135f601e877321be1b544d4cff70f0a313c6a68b171afa3a844d450df807a1dcc36d90778afe11ec58c8bab8fca2eaa096c03d20ee1b540968fff123a2d6c487412d807a41dc36a88ff208e437c4a9891d121e23ac49b83af025a1eea86fc03d0ee62ffc36a82b10ede1a3c0078e19014a09ac23489c70b7a00dc0fc900b20c141de0ef907721ad42d645f8b3911d541de01e87730db615fc2b2847b014e41e20efc6db007a1dcc2bf856508c62e0423d8bff2102077a836c7710fca313c3e98755190141a63f28a769b63)) (q (ReplayFast.packedGroup 6 0x1a94486488b807200dc4aa85b28ca30cb47534055909e1dcc311857b00aa222c3f78c2310f64244328900899b309e41b44bcf8de2251a585cb0b21592cde6f385b695cf2654116822321c52b46344822b1a3a1c3a4c2c94b130a1aea545c29f1cf5290e74690db1659252e35f82610d75242648480f3159a1b740074909806a00dc79b434386862f6a445c7e9179d213e3b980c30c6e2cfc02a483587861f5a39ec03713320f5c7708f9486eb3f1c47d40c381860dd484f80548d271a2c58943758186015431c86350c221dcc76d83750afe20d44848b770e7a3fb45ff869317f6223c8418459212a301241acae306520cd419f883486eb0dd4061909700a91a4e3b682b70d26003a41ad09520410dd676d80c300aa18e431a877306520dd439ec03b078a1d6c427800f17f61a3c349c4b31f3a3c2c104841f805600a43a043758652030c02a86390c6a1dcc344876f106a0aec1ba90550076003c1e284b31116157c20f437586ea1dcc344876f05762a2c19480c300aa1e4c64b855520623eac1e2841f85f60a041e3c2890e210dd63b98329018601545ed855521e9030e39e86390c6a1a4c20f83c701860dd44a5891d126e3ffc55b90be929715fc3b98ae31d1a017c367894b0f1a0b0407a803b07da42b239ec6930afe107c1ba8773201215942b48341013e11942318b370076182400783bf045a0afc1b487730f221dbc1f8818b1b191a4e20f909f078e0dd47478781083e030c3b990df1d1a16d4349868b001e03d456685bd077e135411b8f2d19b11a4e3b98e8d0ede0acc0de86bd20aa26322dac4e30e79107e1e380c3083e19442da86390afe0dd43b984c1001e252c7d58bfb0d1e12cc826805f21320acc211891d126e1c4c55b8ad08ca315fc3b985650ad2119423184c1001e420488783bf154116d631c86351e5e443a20fc3c70ee624742da86350c72107a2dac651078e1dcc26085b48ca30dd41e387731d1a3e1c53182c10ca218e431a8f2f06ea0f1c3b98e8d1f0e298c16086510c7218d4796803b0462003c1b684b30b5a2b9a328c6511d1d0f1e1ba87eb1846030c3d383c10ee6419476d869301520efc1e38459203615ba1e3d0651db6254c80e8a432019030e0618611078e42727a8c8d911de0a7c46c88ef11523c761858ae0878f1dcc31c8635078e247420fc4c1126e00ec1df8231221e003c4bd8713156e2542061c3c706ea3c7486f833f16ee3a3c1e3877314162f6c3688e8d0b06007c06183bf07ce079c10a40c38ee63a343c08acd018602a4242856f0b7a003c076841f082a183c27186ba818700dc01a80f3018608dc26a90c69e3b0f1c19f8b770ee6130478e85b59d520dd47478f0b0b6a003c88780f507820efc508803a8b6b107c2da4f1d8ee613041e3833f06ea298c57182c11d1e3e1c328c60f01da3c742de43c7867e1fac868838d169e308c4c5865105323f9a1bac3bd078e1e9c15c83291ea207143ad8773165a062c00781e117f60a041b48373126e0dd47de47a78fd61e9c5a743c78ee60ca450d80a7077a1d6c15c887720723a9c730803b001e12b423385bd0b6603b41e3860f09b6137c286888b0c1142f621f8c969d1b1a3474650ada24a0dba6fdc5690aca026c2318dd31d1a003a20fc41f083a37ea5c5c0a70075252e00780a917151c563ce879b12961c547d94dfb9bf616f2260c2bf098140e63b9832d1d4e3eaa21bc02710c210da804c5650ad240242329038a12315942b4826b1ff14216248848f09b2148283bc6d520db0d0c4e650578da20ce44d849c7938e28f45095047865a2dea81cccef1d6b16f475a85b69d4f0ae41e78ea6a01b2bec49f50098aca15a420d8ff999de16f27f8c56504d616ca535c0a114d53ee636a878c95cf1a245738fb90b75047e08f816e9fcf100c1e08dae9fc312c42dd4fb981da347202fc34100bd3e7e6b4803a9f3b12cc57385b521323fe47544f878d121cac25590991f9a2b9c7fc84a10b7a03d481c4f71856637cc6fa82e5037601f40174f5b8d82022c35e4f599a1e08da7a8c77505720bf27a5c63d07ae1f5a7a2c5d71e83056c3274d6987ae3b825f3cbe7058203d46b44ee181e61b7401a863d1e6e3b823c2c5970daa1e1279bc4b301852f9e3ab823117ce1a3c4b7c4b30e210d9631d8d8b09621d544b785bd0f02236c1b2870c9e171e0446d4f0788b21222782c7bb0f6e0ea43a187389dfb100c13e83fc8f2b0ce43ca412d825a1d9a779c1e11dbb06e47144ed186563dc2416c82d16eb0cfc5ba4e9d87963a72766c4dd0a413b0614c81b70f8905962c981650cd9202e034853a8e9b1d3440543c78bd20f1a0c4c77503110fae3f483ea8f4f1e9c5ce4e058736381275ec3371f0d3a862928f4a9a2b201468a4cad8eee3a8261ec2bd19590e461c88c3c909b1fb442640578d16015a550c0f51d81198e18e8aa0878f1fac1e346618ef23c1a1f5c58707d5197e33086628cb7197c32d4651900a1942729c3bf1e6d115e15984569c4f052480447a78f4e3d4270cc02d1e1538160148efc9a1b0acc6864017858a005a34ec6890d3937de0168df69c07152485e4dfb8ee63fc26f8c67f1f3d15b6190856c9bbf18dc7794bc98b122f225f3c75717cd096e319825a9bbb0a648904dbf8542421204ec633013936ee3bb8f589a2b098c68a4d9d8eee36726c8c3251f39) (q (ReplayFast.packedGroup 6 0x28e051862701e227c42c280f7009e2b6a07bc1fb0146189c4f880f119b61f7c2f289711c5e03dc01d80a30c4e1794078858513e205043f3866c81ef00d43ab80f7001e1a4426540a38c6e0bd40fd80f10eee121c2b985690146232217ac1fb0c6e1c0417a8af28e0303c43e4844b0c6e2ab42b98b190e0211643a188c695b30d141fc4aad8c6e07ec3bb88c980761d5c4c247c981e21f2489588c894f3201478448c98f9207ec0788777209a2ffc00747c98c6e2ab407887c90eee121c2b98a790ad11f2607887c91191231e362867712811f2631b87c9155a07ec2f785ed15b22bcc29088c695e700dc2588eb095b307ec17a8f9e955b07ec50cc7570eee26161e587da919315cc04248c7807a03c42c6854f092602ec58440f7806a2f9c07b489383b634a2265c02b00522f843a084b320250e3e3698f3e86b730cc463889283f703c40fd85e50c4e16142d9835b168e146c7ed435b83f636e407841fb81e22324225863703f60e3c223835b08462b621adce030bde16dc2d9835b099523261c781fb0c6e286423b803d11921da44c2894b1e2616ca464c03d17fa232478981bb12961b0c345880515e523262db863d119128663e485bf155a40f23e4cbc301e10e3e0fd8aad01e20e3c22584230f91266e0db820e932b140420d8eb4871f07ec1c785ef12ab16fc82d438f8c6e0e3c078463d9f2a052c3ed4461867a2f5a1c7cd3918a507ee31b899503f62c7c23082b31e260e3c71582051cce00ea230c63703f62654078844b163e0acc2d985b70aa203cc230802d071e08147338e0e88c31d6426b90e704cb06cc6f241fb932a18dc07881fb087a111c1328f130a923b6c60e80f5203d099607884471be60acc8198461219907ee4ca81fb1e2617b431e826501ea3cba31ec2b3071e11861138f2084cb265415981fb1e260e3c1028e2b0bda18f431b80f1164e00ec230800f0ed210745a284ff1fe61cf2102c3d51e7107ee55687370c7a18dc4ca80f1164e0acc2d985b7040a3aac079899b005a0e3c5738955001e286425b8227035e2d142808df504ca1da439e81fb20f52b9e5738d72933716dc07985b30aa21d6425190e7070e3e724cac63701e218f4636844b132a17bc586899b129d2c363bc82b907a61dbc5668dd2933718dc63680f1089626547898eaf0a9e266c73380f500ea16f475585010912122c369801c933703c4636844b1d5e153c02d8637161a36f438988eb11aa0c3414f8dd3133536f631b8c6d01e2112c4ca8d811b793abe2b980f09ccf00e4078844b1ba611844a581b1044e0afc3698fde9b7b17bc4a849958b6e26540768dbc9c570f5c0798d0e98db40dc6364dcd84a20fe2636c6370b6e03b44ca80f11b7a108c7578ad99ffe2b62562c95111aa0de447f44cba20e2da439d8b31220e346478444c58996131432647c998e638aa39ec6d9003a123234ec3cb0eae1f622a1c1bb18d903c631b873d202a1f24810803d0eee3fdc5ff85770d3a00dc68480f11e26150c0f387010e862f5400f894111d619dc6ee8a1f95ba22fa380c3cd1cbd1a7639e86370eee2ffc7fb803b195a25c4508875509622b146c5800f0be217b42a1854516621a741f28f93143d03c631b873d0ef21c14158851117f63734007870101e216f25eac68912950bd63aa84b1135a0bd23e4d0150e7a408455687c90eaa00ec5ea89509a1338bc2db8469029227825eac73d0eaa1ddc31b8ff70aee00f468486891f4e2f52684cd091cce314a5eac7770d761af45658a4f088a060c7c5800e8f9340843bb86371fee15dc00f8aad007a405439e87051cbe2c5c1e683e707ca00ec4b88a110be2150c5ea87c90012079c10a90d4a043405431b873d221640841e1838912122e3417a803aa04317bc39890b2a02b1cf43ab83cb1cbd40263f08c56941b16245064aad8c6e3aba39ec637201216fc78985ed0bde1ddc556873d1fee00f42a1903d03762ff44a5868b2056003a556d0090bde16fc82d873d8c7a40242f787770bda3c4c2f885bf0c6e0f0c72f8acd0e7a254480a8e8d001e1a2c222823d129600ec36f81b716022ab2579caf3001d406e34681b10d79402680486370b6609ac2db87771fe215bc2bb8149007633bc2828704a01b05ec01787af04be1af2804c6370b6609ac2db8039006a2d1c1e587771fe215bc2bb8e5f0fae33bc68f828511923f9e15c8b611a0d3abe3f08eae9f7302041754f9d857e00ec1168fef06d12b666398ad89f0f250c46c8d3711853d660788eb48fbf1f7c7574f37928e1bbc33c89409e5f01ec76d4f0b87120a541fc4b2982c62ca2561c941128e235456188be9dc3339c25b8eb500563a5276dc2b3183a0e3c129836e9a1340fc2a18e2e8c77444468442f58c761d5425882f50b7a1a3c86e4ecb8d123b626e4c0750a9d04ce2c78e0701020cec099858f0676256c04587929a5b32f43868cbd1c121c4268bc58f1a592f7e704808a967f345c5ef41fd8bde07f43d68d171b9126a62c58fb88c7b1dc431e863b167e26a24e8c6cf13a127b62ba8b3c8c7b1dc431e87e500760f2c4f6463d8fca18f41e68c4e9d1f1fa43c64b5f96be223a61ac8ff186a23aa562c5bd0b66046c5624e0d934a383273dc035001e0b046f3cf5906e11a9670b86a4961b03d458689949b1b089c1b74b0d9d962c32550d0ad154124363f58b4e8d4b) (ReplayFast.packedGroup 6 0x6c39b89e31b9e003c4ce81ab1ffa3f7454b81d70076143431f8ec3135e3ec2286c6090a1a18ac508d03d13eb24944a849f18c7e2c624f1c58113c202842f182f90daa1f14369801b001a118c4848995091610ec4db802f036a37747df81e693c30cf403e89ad82d22f2a4cacffd0842134427c84b89213118c04f80a105f21b543e2858100361da43b6841903f6122c27e803b147a0f2c6ee86430a3a3c0228bc2f90daa1b4c2f1809f01361f142c0833d003626544ce8463091626b428e851709a200ec21082970d1e3ffc48483f9135f0dcc4d749098eda19d405c8f8d05ca064c1b986a11212250a4d7c90912a126b62c0833d135a2f2c0b48212935b0cf403e80b912a926766e7800f0356075c01d84650916145c4db82e2932b027c050809b067a006c4ca80b902d2267401d82130876003c0d581d6933b00e44ce800d0876079c6ee802e933b373c78849958bc60be421186d50f8a160419e8bcb00b6261648e853d0a4a24aa3e2c05700311cf60d582b5073a3ec217cc09f0b020be439e87c512e3119401d47c58b021cf414b87c50356026c6f742f98b020cf400d808100fa02e44b8908105f2118c2474971801a06ac5428a6f0076119474c42f9a10210ec4db802f05320be24aac9b71c3e00ba484c9250f390be63e4821507f20be40f347c9807200d414b8215147a0fe239ec33d00362f2c248848f02d21364109c9b71f0a00ba0ecc1ab03b2084a380c319054a3a12164ce1703321c6433c8a9f155e234416483810ece20344a485e08ce313fc28586708c6f010c08689788c4f15d45f545fd8d9e162c78145b581060cec2c78f0d01ad10e6292893087af0e743f587aa85eb17f468c426d8a62015211ac6891a3a1b040dd81b31dca1354017413191ee185447c412f8176159a051c131025e0bc202bc26d00ae189c05183d700721d5417a82350fa50f5e05183d687cf06ec35e43d780ae189c3bb8439047a00ec0a7814b146627842de857904d50bd6258875500ae189c4d68e6d0b7a445486e426d80ae189c0518d4d014609b402b862705ea0d6421c8b17007626bc7fd850513c215f47fc43658e361c7440643598ef20f4c3eb42f580ae189c1eb80f31e962cdc2f385b684db015c31380a3047b10e41458b1681471f9c02bc0a300aa015a0efc99d11e906c6046826c817f03cc75a4057847a18dc0d88ef51cbe0f2431b81b1047a3bd417a80a306ca015c50889710d122bcc075898480af0d9431b81b1047a3bd458b8e5f07c20f9405182f5006e1ddc02b89e10aca00f405f858119de3bbc54a85b70b7e1e042da891d05ca416455640bf85ea18dc0d8823d1dea2c5c47f80571bbe12b43bb856513c20d9472f83e507522b9c04d80bf001e2e441ac4057847a0bd41b2863703623bd458b8e5f07ce0fa41f283a9006e015c232850103be23fc5738eb10b7a339c004900b03ce033c01089e306b323541ac895086cb18dc0d8823d1dea397c17a80a30f9212c44b8878111b63b8a11ec0a305ea06c43bb80570c6e08f44848e470a0a142427f85b30b7a27842b280ed0142183c2cc84df0e02391c3a182b90e7a384c0e28d28847b06c43bb8637132a0d9405182f503621ddc31b83c31cbe2b342828dd30b6616f47e185bf01da235430784bb09be08f40b8891d12a2251c475867f0f3a0a7c3b38e3906fe2aca1b2c2f503621ddc05183650f930bd405190de8e031ddc72382b90a0a1c0217aca5d0c6e1f2417a48c785660b920d8c63713e2015c3bb803b143e35a446381b11f16377c4fa84b30292003c2db8bfd12a92ab64548f5111b2064c03386c308e7108c2a041b18c6e015c3bb803b13e2287c6b488c7079a397c5568ae70d1200f42318f8f12aa118c6f185b70212003c0a480e709561be42b4802f08e606c43614aad9ad21ddc051809f143227846848fcf08d1231e4f880a3143e18dc75480570eee00ec6b483cd155a2b9c8268e5f0e863ab446384591f16377c4fa873d001e12ac0a485b70b7e183c09381251fc6416a573c777014616647fb4aad9ad21ddc051809f1432278468484690f02236c7b34a1f94ba27c250cc09f1a8927c631b8057007627c40a7814b03ba27824f8c75d1cbd08d6258876910ea1c445798009046926ae071817506a9266e1538b2292131de41e98d8b121200ea4cac755168926167b7860e8f9318dc3e448c991d60c3446a47df80e60ee23e4c7e107860e343eb87ab0ed63db44c58b4e8e031dbc5ca85bc8997094c11b448d83720cdc17143d581da05ea161c4310a79015e051805500ad07ee00584ca80af18dc50c863700720b0c1ea8777006a261401e87431d36347c13f87011efa30f47588495168e07ec02b8fff1e6d07ee01c8ee101e2003a02bc0a31d5a1ddc0fd85650b32123400e83251336015a380c0a305860f5431b88ff0eee261413f8039006a347c3a1803d123a24dc4a8894711d61c0433f8c3b11aa278c50f43d594ba18dc16182f58fc23532161c3d5006a00e431b87771cbe1f5c68f82851fce0f540518be705ea397c3a187770c6e2b3448e89510586251c475867f0e02374c7e188d5053e1d9c3ce87991c720dfc38d88091726316a380c9ab1281132e2318ef885eb18dc1ea87e1071a1f5c3b58ae7040a262a0fdc41b1d6107764ca85bc81ef0a041b440f18ef20f640ee82bb0609)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28ee08e879587fa100c13e829a884b049419a80cd0f2a2fca12fc6890e52274c3d48127005e097c2128a3a934b1cbc3d489a509be2442319c6330075063658590ad031a37aa757c7ef18613aae2c58eca992f1dcc19f857517b502de5378798816b1a242608a63192e0b04222800e80df02d405b803f00dd3aa6159836e9d3f1c2c282870e9d0b0c9450d4d6f879e35ba73fc07f024e15324e6c341139930f619f8b7685eb376417a8c3c9cdb0cfc5bb8e6d17062352736c0551ccf38cc4954e5f96ee007a719c90f16f72d544a04a878eea411a489cb690f55242e02a892b00aa181448e8b9d0e26244c30287eb067e2ddc3b9890b13d22dec5ad8a8692270154302891d0fd62e74271838d1e9e0f0c19f8e330c2a2ddc3b9891316f63722719c91d00aa18143f58b9d09c60e347a783a907860cfc3dd8b770ee6244c5bd89448f7b18543de4e2f8be20152715c36b1eda046c0174e198b0e37942a68cc900f301e40074e17853e3c720c4c5830f1615d43b98e7f0d6e0622707cf530801380e7cb816e9be708cc8934def8ea20ec43dc438f88960e3a6bfc62f1afd257e228895f001d37967748f60942b1af435d81bb1429378e04185fb0a99377e13081be9bbb42ac4a94dd78f3225626e4c945126618544934dbd8ed60b8a6dcc3c106d136b61e0803a8e8300ac014839b00fa3e843a04dab91d60c4c4524b4b82a62d2a500c7eb140136361988c29136e26ba6c5c76b0eda015c3f084b9182e1f4a073c0e70b7535ce79683c107fd244e34a89310b8214944898acf128935a649185cb126135362e4856e9a8b1fb44f583fc9a730ff42008bb7201d27663f289d89a5f094414d4d1fa0fa3eb42dd4d17864221da685c083005d34262c28ccc99b709dc2874cab9e2644b262ec199000236a4168810d18b907ae78981ea99531dac3c842778f6e09dc3dd4a698da229a2636c77104b61f8c74e803b0c623a7a629c3c30f4d1a16342817b0bfe0e5c3d64c3d8f5a17fc5e04c21866a27a2609c4e10a952f9e2a5854d09c21d620d8c7eb07261eb45f381b117d317bc02a4be787261eac3d684e308ae0acc0048be7178200bc686804f1c312f9e01481251b5506c61c987ab0f5a138c22b82b31b5a095c5b2802f036204940c08daa97c30acc1c98f311bfd2f5e616908488af0acc1c987ab0f5a274c0bd8735023602340d9845697a31dcc3f28e9d195a00ec1e68641189d08f6316823c972b0e8c3d54b918e361e625afc2d505a204341278852898b131429c4b458bba2a7259bca4b0e9e13cc3654b278eca1d8456e87b520d52446394868912212c866558766930f261c342474d8e9a1ee43db83b50c32205258fc7f9162a193a586c5c5164111862c08460930f26244c34af38bfa221a575c02904563bea573c54f09be2d4256dc9230baa2562556c2b11a150196032853a910b1dcc57548618fd62ab2373c76b0106375a304c775065a2f6a24cc4990e8e1bba289c7ef0b222dd212ac805024e1a3c12a4425900a049c34786c104ab137c20b8255005d0b2e2228551100a1b02035c0571255009e2928d770f3214e4127810d099a20243ff8027104a218444284250dce01ac16585130c121d9a373c003008638ca212c5250a72133421884250e46144c035804300821d9c3738ea08a2714e42668cb30a261fd2278c00300823a8460a84f1093d2b365a8854f089a182a559cb1d17fa3f0c0078445046a3322556c7730b1e16d40998f831c0e137c3054a9f8b0e2b6a53ac0290c1529be6108958911f223c0268b5e94bb304c4ac4a339352293c01b8eee946315d43b98a30943f268477749f19e4e278e6f6836a81531fac05449e18b7e378215fc2bf1b1926be846802e935315d43b989ae815315d43b989a9194e1e4468b86d106720cb44ce80a9135f32a451740a98aea02a44d0c03702a2293c7a440a99dde02a42a6800b0c0211424cec7730a9e0214026800b145e42e42b549958b1e37224c3c7ad0e622d8a4c2c9a107d221da4b3c1bb005d117622d845d12cd24262e38f40903718ac7ab473d8fd21a163d587a9072a2d8a304cd2f0d0a1c8a289ccff054630dc39143c783da0f1a286c02f02f6261a100c5810031075e3b684208033080419e801b01a611840398163003214340eb8def0acd143600c82011ead0066100801b067a034c040805b003230b428384fd0daa1f14245842313090066100846102c6006c19e80d300e6075c6f7801b067a0804230816303ae29d4069807313c2006428641d78356075c01d450d80360cf410080d305f301cc0074019801a00ec5f48d3f0ad61ddc3b986430032206c7cc851284030cf400d858105f21b4c36a87c50bc6026c050809f13c214341ce873d001e118c4848b811df229cc1718769017206d4100802f07f210ec3048995091524262c082f90daa1f142f189e10a1a026c39e800f08c624241ce809f0142006c4ce803b0c860a5c3f69116933b00e427e81e70916377421d802e92130e743f08e5b16321eac316851789c6181a286c5170a1a182604f809b05f21b543e2858113c203e4050833d003618244ce8297050e08346ee81ab005e003c21d84a908c62424210499d80760f74232838705660dbc1158233005e003c21d8bd08c130f2c01d846513e1143628b858113c20be436a86d30bc6027c04d87c5067a) (ReplayFast.packedGroup 6 0x1b84397897321fe2e3411880e501d224ac007803b0c2a101427387fb10d616a4138849e84331c4c10c901d179d0fbe1de838d169e0af43d54343873a1ccc0bd81b902d6351420183c51ebd08e61ce8a4d0f56049411c817b04c225cc271873f1996181a19cc29d054e0a7c47f88d5071a29cc52687ab1dae0b8a13dc77905fa09ec31843098ec21e64299869e857b138c1fe83fb02420974017427d9cb6138c3d54255876a2ed43df420b8ed21db4180818b1b4904ce13e8f5e8133020472d83331e863bfc5b240198b0600643f580738ee6314200cc9cd1c46026400c834100e61dd40508a1b11fe21ec61181330da200844c28c3082670154495891d12a2172c719407391d6254c04c8055125624744a885cb00e623fc1d790591a66026e4fd893680e701cc47588d50682026402a892b123a149400c877312fe24dc55e8acf117e008486b8689039e0c2488f8fd9011e3952039c7730682026402a892b123a25442e5801905660e1c1728e6700e6374c7e1409984aa0264105858f00320d0473789530ee61e4c09986d1088a408c86b809b0982003a15bc07f0be2153212ac2550f9e254212acc2304aa04cc1058797132a02642c789cd0efe39bc6b8807f1106254c8118de121ae374c68e84c121d20af212ac58f0a962fac099858f0da20d0c3b4894b09d61aea105c58f0102153c00c820b056e020419d858f08460ce43b582b51952381c4f3800f09be0fbc17587a504aa25444a38c0b17b625021f7c1b5040e16d4017433981020cec2c78e791a360ce40da800f088239fc01742b78b1e002400582b7132a39dc70381b909be257a105c0210cce221204cc58f07de02644ad88d481330cbc2c78b3d12a60fbc2c78beb18ca082c0508775065e1e4c17689e91436026447f86d100890fbe00c80a11351082e32c8cb08267163c00c83411cde254c3e789cd0db604cc014807f02d2153406b85f11dd2049c105892b126e1e1c30a8ad4858332f41f741338ee600644418937058204cc00c809b17de1dba04dc09b13522652160c951167e3ffc5cb892a826700642c78e6f11061db409982bd0a9632f416083ef97c6370438442c19806328a15ec60b09aa138c38483ef1e4104ce00c858f1cde02644a88953057a23fc6da8132857b1db41a0858f09820b0400784b3057a3fc42a6854b0b763eac4d484410eb20d8c05c8f0a857b12cc2df8f1316021922099c76d007a223454782088133254400c88eb01320aec15e800f0eda311436d8e6f0b1e02846588961135234fc7d58c030836378474b8d80813323ac3ba876f12a200644a0858f01322fbc4a38fff0c7502663ba8b5d0682265404c8e9317be286c07d40198b2e0064495805700aa04cc3c288eb157638323c2c019125601541a08af3128204cc46a85970f0a0a7c33b830915e104ce1a08cab026602041cc84328f0b2ddc45f401998460d0400c8ae3128100663f58951003202ac3c288eb053e19dc83b88bf0612067c168837f07021d9c61c8b4918ba3c4200cc7730682165c59e895311aa00643c288eb10fa34c449b8615162223fc15983871c0a166c5368e6914ce0e1c7548db901f1078e0bf81e294db33d484947858682165c3ba8e2315fe235463187850562028474188771b4a0f845364e2386822cf257fcaff058a165c706c3410eea028450d887b1fd92bfe2898abb157a24da333c33b0b06381c430866715fd2af655e9077123a015449585c10ee6160c1a18e32957b24744528b5714870154495488796ae2472026c0550f2641542a585bf0a9e037402b888717b62af4706804d007a3eac4ce83c51efa071482c8fbc809b286c0268a429c1b015c86b4abd80aa1e4c82a854b1e262fa41cc81bb157a207c850803c97d3015c4a94b3f8e6e1b6a4aecf130a9615347cd84470eb11cde02a80dd0e6e2cfc04580dd1ffe25746c08de0967f28c402a495d81ba2542042c95d0b7a388c042495d801600dc7ac414588060fec0a28dae81bb037402a43398672257206ecb3f0fd6037259fc5ef121907f65f48055167e1eb42c78f271c1a07f21cbc36f215a08da029c2b907a60d643ea850b1f2a1d7433082851a0e0dc41cb805301f11a163f486849e73273c46941e5850e0792567c64513ea243c56789409e6f18b458b4d53914a23546a988fe9e631d548514f2f838e24d2795c935119e3cac4724f218aca15ac0a88c030c86140c3844bf38ee62fca72fc6d120da415c19c8e5e87d7161c1f5879095af19dc56b4ec59eaa3b1278ed04f12453c464a4880c80b301640074f0d879a0ffa21cc439124536b61b590ad1b5939763b887e51cb93c2615983931af20dbc027811717c13bee3ce85a306e603641b64e2b89c620147154ef98b02258277ac2b907f23364128836899b30ae466c829a8c631de453b825b0c613b8e0b685930ce53b8635e86c30d162a243d74edb874a00a43948b8f198a0234585c2b516153ad619b90f097830e745a6c7ed0f61145e3d685170f55244e1d28912884b1fac1ce8c4d07ae2f0439884248c6318c401d49a5995a2bb45a6803a84bf269412f49858562261252ac00d0d1a2952758c6bb088600ba4e9c68d037926f603e832105c908d622b87291bb2274c4de8127046901de03b800e8e6b1cd41f346338c6218ca6f5c08705c92fce3f58a0a96170acc15b8e231dc9)) (q (ReplayFast.packedGroup 6 0x30e231dcd1d142918c6774854a8c4f15cc76c451f8a3e13ec31585648bf715f465845b58fba205a029c05700a5165e0a6863c8a672cfc3e244998cfe126215dc2bb14d5146e0778e7a89d70ac44de40f9857235ba074c2b11a2d003e074800e81df03bc00740a5814a003a038c071001d01d603a800e809f013c007400b801603e207ec00b01f9002600480f887b71dec27583db0eb6374c58943db87b628f2275c03909d635f41588ef3148913ae158877b1a2e028474183db07b236ec5fe81e10fbe003a250c4650b02159a242c9cf128d11e635b848a88ef146c232848886871494670411d8bf6348408e8a8082671f9c075caed0c61022609880b50da204cc044872920da0d0c07588d9125e248449d8b57115103ae3898729011204c40758343816a05ae3688a0882c337b45314131992e02d208ac33f17b502d668e80b50eea0454194857517d61acc3c94115816a1ca45e881330e5a34743958131204e0ca41de90011e5a045466c83f88263022409987130262233470888ca826302d40448bd102661cb468e872b0e2604c482e8915172e245c19487ef02d63cb43ca4131816a1ca4044871301d604c47088160847700644524161913a165443d41318e26022405a81330d12019c70888b7062a2cb411d40b780b635d205ac0b509d604cc5e880b50d9e1dcc2bf8ae30f1a0f941a140b58e52022468e872b0e2602d44a884a1123a384449540b58e5225445e8872902c202240998713186202dc07587bb011234743b9857517d61acc05a813082c31ca4044847702c227d43898fa8816f02dc4ac41619412006429983a917a204cc044872d1a3a1cac34486b319fa3cb40b0816b0f0e0a6c13c87ef0f2a370c3c5847882c33cb42428787022a05841b590c71bda08c437f803b08ce075a242c29b1a9609e401c803506d21c443218a95090914ce2bf847707522f44099877306871b3c39487130d1221f43c683ed0fde30c41a18b8d14c642f46f64343868623e223bc47709d71b3c75544778e5202240998d1d0e561c4c250847710d2254223bc72b07521ca438986891e5a2e3423b44a18fde17ec2c3847982d62a0223bc9510f3216fc3b9911f0aea33240074405985e15921f7c7e513a908ee4668cf711ed079658e8bfb001d04ce68e872b0266020c19a89b705d61ae431341338e52254439589b7066a1dcc39480890e5a347438981e50da21ad4175811d02661e520f2c3350f1e04ce3f780eb93ea1e62061c40302660ff2044c72d1a3a015c07a8089047603ac0618e2f08ee020c0f286b90a9a1dac3c182e681d708ec3448e4b0e26347407a80890e5208ec1f787c50e5a1cac250876b09d611e4075844b08ed03ae02b879b0f320dcc2df84050c2216dc3ac80eb05d206cc00744eb8476015c394808901ea1cb468e87130f361e641b985bf0dce295420286111a0a06442db44a187de015c11d8729011203d439687130d12079458e8bfd001e3414308840488f310fc82644058f3242540f5cadb1279079634481eb163a07921a1d027156e417211dc72901ea1c4c4a8823b11fd011664b804483cb2ff400740898e5a1f2c68e905f0c4602242db84b3032303ac007408981121cb43e580f500ae3474395868920be188c8528ecf0dfe16dc01d8759023204541a184050ed611e42508191036633f20c8c191205a07947a98ad8894306b484744799e0215f4335851f19fa0cf45e544058c4616dc006805717fa1014677857d1fe2159433584791c4e0cf467e44058ad215bc2bc846886871a247b541eb896611140f540898e5a1f2c04480091c320152044cd1d011201540418a9e8113347402a8bc9153e347408e872d0f9642943958089125a161c28f87ef0ce506363ba84bc81eb03d41a186290c4a3474076872d0f9600ec2dd84b30e563cb40c6434386860fbc02b872901ea184468e8713080a12843dd893d15b61e82250c0ed06e61c4c25081531b023f8401d8a21031912861b987130941101668e83ef01da1c4c1d4840506e612861b686ff1b0216ea202ca4907dd0d0e07a8d1d01da1cb41a143ef8e5225421a1cf130b7612cc37f8ded06de33e4531855319b903d668e80ed0e5603d47968df281eb347407689f31bda1cb4394903b01ea003c4028125154103d681d84b10b7a046c07a802f0942003a19cc3331ee108660b685930cd501ee3b1829d043223541ce82e3032601ec20287ed17820ce438988eb06860fba202c21911aa01ec72d8953053a0e74171819314e6016c3b18937080a247461f85c112561ebc38986a112822e3c0bd81171545101610c88d5073a0a74539808300f60b8c0c987630f5e1c4c0bd83ef8d422502157c615213501ee14e821911aa0e74171819314e61e5c3b287630b7e0fbc47f82a7055e0ab44758533126e13ac3008b650bde3f2403d8feb047e09640dd892b001e05144a084050fc21fec4a986a10d46220430a84cd0dc61c92299ca73073a0b8c3f6823889d7247414e821911aa29cc2df805b187d0fbe2df805b04e230fc48e4271824a2d942f7807b04a62f8210cc29d05420a7c47f88eb071a0ef44228d5101b20fbc3f687e1126e254c10c827104a20fe443b8b7c84e316fc4c58b651256247430a8c1484330a7415088ff053e23ac1f787e112a61fb449b884501b20ef46a8838d054a0a8c3b287af0432) (ReplayFast.packedGroup 6 0x18cc01d87d9024e13fc33740df80ae24ac4e083791a821e742e88365099e0de415080df06aa1d9a06fc6870e3a037a2cfc7791349037e65286e901bd0d562cf894902ea36fa0b5c05702d5037e06f835482ef09347b48176806300c45f4404580622fa4022803106f21e5c2ed893114da35dc2c389228bb701141bc83e30f2e1e742ba89f482d728e449b404586f20a840188953167a0c1c169805b07c6015c3cb879d0b7e15344fa403186f20a840b580310b0e2a44018816b0b0e1fbc52b403182d60de46a0879d099e011434a8d03155e401449b823b13be176c49588110ffe0824424883111d62dac1d7830b21da270466f82410062038a022c16b008a25020b5c05506f20a8434c816b122a249c48c87ef12fe2274492891f11c62a1c45b49198f2e27d4582416b8d320de41628347190e24643d987970f3a41740b589f48d330a8433b876712561036292891c82ef1a640bb440b88161032551c7ed18ad183601680290c1914fe4c084c3099a358429f4aa185623a0c6c18876953f3c4c4ab8d0f19de28ba547c43d1c8a153a540cbfb20c5222e478831111891e063c0888a932703cc4c94a7d85623f420f5c1eb1bad29562b98f831786153c5f5801d20c600bc2318a5494df0ab43b340d581aa1ea2536ca6f0f3a2562073c1270246039c2598058948f01d42a7495f801a1a4425a49138bde1eba280c71b12bd10963bd83251a7e0bfc7d58ce30a0215ba096cd33066a02d402a8425123a27d44a889411256149433b812c884b0e743f584250d7b244c28b40b580aa29ac3f780b512a6407464887b6816b015453686890d9e0cd454280b50d7a1aec0dd8449087e2c2c4db8a47005d29b636780890d1229b2494c9290b96246a536c6bd0d7621cc224843f096929ae36789fe92ef1a243a48729112e1aec4bb8449087e00e46d984b494cf37b43b74a5589b6122a526c44502c1292604086b8948f01dc80849d58aea1dcc7a4856b02a2275251ecde90ebd165603a854c80e716540394a338296002225ac70b0e1e141425a49e786d20f441e7803a938f1fbc50545fd8a2a251202fc5fd00be2bcc19a833f003a13ea3c7c4231811032e367844b0f1e032c6b84995a0c60b922dac57516a226542a740dba03a036c3a189530b6a2d041e58c2e8f3f1704719477196ca201412e81448dcb161c69840dba03a1dc406d88ea8d531e2c354854e81b71d0c80e89531cba23fc02b892b128e19fc4a8879f0e361c7437280db0aea3b1c48e40db8e8640744a98e5d11fe015c49589470e8e41bc46a90ed1b7e0eac06d89808f3f1d0c80e89531cba23fc4a3867f07c624dc4a88057125617144c78525123a15d48378ac50f3d1dc64a987430ee20f246ab47758afe41ba104c20901f303e42f690fe841308242f78f1313ce1dd428880190aea02948128a2f0a0e18e44e38469157643524f3c05712a612cc88a87430f6e18446738a2e84131dd400c89e717f612cc1048d1f1f45279e02b89530eea37844f38abb17a6408a4f3c7750a221f2a07cc77505722fec07c4997980a25ac47f40f98eea2cb4288903b21ba03e42dd8d230076400c59949878fd2261a332c57b0ee619942b5862f20a124961bc8a8a909f24ac2c188a50afe213c492890f12a61e743cc824f02b2185466d49258af624da427c5750af6213c49247bf88561a8a3adc75b215a42a23adc0f3132d025e2c480a1137a322c69f80968d730b2c0dd8cdd0a9e0b942228dce85970b9c16582ea88f701b4000847a89f7112c367858b0926123c27d87be85971db41658dce88fb11f41d1cb650746279a23ec47d02f6020c1d285510d7211143ad447d947a28cc23e878b8d1a1e2a51ec5511467113488349e78c062d940bd81bb13ce0ba4510c76d1b9e281e22286c093cf2d940dd860302f615243608ae50f152786495823b16ae2352446c7ef12fe15ec3b989e70cca15ac3178a0713c23bbc4464a078ee615ec8258ca693e73914740908293cf1dcc2bd8791194e27cc82489e693e715ec63c49e792fe28cc2bd8d3312fe26724f0c57b0ee619942b5862f13ab3bbc82884510a9d274e091836c8fc7095c1b646718ba220321f1c62d18da1f8c3b8857b0f221f4c6278e9b07c619c212fc00b1bd908d611a825e93a31a7c3cc842313c127363158f78937b1dec3178c2a932b137c70542758d9209d436249858642346a197c575065e0c8c4ce495f8e3a2b1c57a8ced15f5256e192877b1d4d24b62e88bb891b33ba450648cd81e625b2280c5070a0216ca446c5f716a1009e2e5802685530aa461b4885856229f2440cce301d11f6631987d8829322040a48008910337440a4800a90fb1da4634416782ce3c3209bc0a50ad1012e3dd8277102a04dc025487b94961d3c6b6480388621d843518a99033e06840cc8c5b1006202426784c90a8211c4033801490d70c3414f8d6490d30a7c1868bae8faf320461787d6902f161c50347df97fe418a3e5c0a513511efe2258ecd0a42291c361802d13a51e862fe89d08f1f15d45c2478d955a0ee4542878b8d16418a3c2c9a90a9d0fae3f483ea8c7b066431e8cfe8f0705b419384008eff17bc7ea475b9b9e0ba23acc4a91dc9076e74185fb03b61722399c3c9064a0fea392c5df00c91b8e6b190888ccf186c6c4864e82b3186c0ac4027804e35d231ec7610eca))) (q (q (ReplayFast.packedGroup 6 0x15c2c088eb0b1a080419980ab005a1fc426e8795070e23dc22c84630d6e262c3e28a8493170be432980d091ef00ac2b390431d2a2f3235bcc050d6e238e153896b16220ebc0238d6509ee1bb60008c488d6f23ec55a88b0808f0a9c4b58b11075e31fc69e8d6509ee31240198049008e21243b38b6b06ae090c37645ab8b022e042b380b905c91246159838708c6119401d83bf215a2e2411690dc8473058c02b81e30b02178c199877d0fe213745c08ead092211942d58239007512462c085670f8a030424845ab83c6058c02b88eb02ae178c05584650076099c4a99095123a24dc47f861b054e0ebc4a88ab71c86334c1228c4689bb3eac308805703c61df43f8833309ba0e1c1598e5289bb015c8384239870e394a0f1c58111d60804199877d073a137402b85ab02d2058c35b80c701721f1447b8b810942159c171803b08b208e447181e307d20fdc7348b89132d23de2c08bd708c615745fa82f88d6f0e74175843314e6238c5fa8dcf170239a46ef897b219116ae2c0820106661adc5398b81219216ac2fa89288d6f0e742c08201066601f42d58b8105c6238c35b87af125216cc130847e8d6f0e74199858117020b8c100807d11c639a4201805713161e8c12c81af07f20be41d4897b1d72254a2d5c39d066643247d5892912e624644c585ab052a33941fc44dd8402178c47b89ab09ba0e742c0820106661df453982e3018e02e44d88465094230b427e848b0d6e1b624d8c4dd066629cc05c839d05c6058c0b482010bc623dc2c088eb0c8600ec2b3851708b2118c1f483f703c60be40d981811bfe265e1468743132d13764d883330402100c2f188f7073a16043d1892909ba1db43b582b31b9e2e04231856b013e190c60b904509c210fc1fc825d0e751376100833308061e8c49487130bc623dc1ce8a7305c601f4130817b1e0228ac23f84e109ba064c3be8c73138211643508c051b92426a4d8c2010bc623dc1ce83330efa1ebc4d58a7305c601f4303802d09b6137c26a89b11456283449b4a2b830a0be434581be941b08043be8fcd1382116423182f90366301462f909a9383160424486d90366108417c49b18b021194244848b0176128436c81b31d46305c17c49ab8b021db43b582b3056a373c5c084630ad6027c3218c1b2175100e1ce879508062e5247bc39d066623da4d2c2f905c925de13c8d2e918f0e1c4634929873a27bc5c78e04924b09dc59d8b1e923f0034772489d8fda22721a8c35106ae041409a4919877e24565c4827907f122761ce8201066605b444e48f78fc2145c3d58169080523d60d782f891c705ec54148b78a3a179c33545938b2605b419982e305ca06ec0d982f91e021a2c21d84630a3a108426a866a90272b541fe458d90260c4447542cf9b9e1634167489d8f56100e201825d0f290b3e04082ce8cdb18343ca416582da0ccc33681651dc618ac28e803b136e3bf241ec76905c637ec5fa81be9027080445f432b9dde2a5417442bb8ef60cac15d41658c5e05923ffccd5036e2d923c6c68d0d16291a29fc61d0c3e38446bb824f0b96259429f8e390f1914fe41785250a7d1e3612785250a7214ec266810d130235543c6861f0c3a25923c6c5a306961eea3c1c57d1d851cd647a89031aee23da072c233045603bc07284a9005d1ba62ee8c428d3b1f843ea46998ae6112c5f54687871a1dac5a786719c561eaa337c6d31e05198e007802e8bb73d7403f8de48a6b0c7c369878c89db06e41d3447b8da62ab2212c35519250f9e15c8f1e874f0ac41ce8fd086f31de41588e6a86cb1dcc2ba8c20816b017c05a4355887a152a16bcbb702910b4e3a48da70e6a1ca435d889712ee134c8188b65220d0b3e21e854e84df1a241f34177856238020b5cdcf1b19043e276864e81c70cc440f409d805e3ba451540978cc626c2022c4b31bd9005e3448b2c800b02744a98005008a253a002c37901c60b5c15082c5002e05ac4958005126e025c71c82d3059e36148454097926e0d1c04e82c519fa35041bc879d099e0b5c12682a1123a178408780972115001600b816b12560d1c04e82c519fa35041bc879d099e16fc16b824d0e26038c05582a118762eec3ff880d102205dc41288490ece001434a8aaf200a11ec42a908b192602842124005907a09340d28001000a204a071c2d7008a0de4150894f114a005c6a0879d02d60c6454d806319be093426787ff101a17840718831107a2abc0d28bb11355038e6a083790f3a133c16b824d05420c6403187ff102217846e58831109206641378bb101c50b4e15082d706f21e746a084cf02ee1d9c126864505a614d42f0816b85ae350412683790f3a133c0b5867085af0de45a18045129e0c64452830d11d60a8416b87970f3a16fc02d8afd151a34920b5c3790f3a17446a084cf05420d540b5423d925635dc48e416b82ee1d9a04ec045013a253a06fc62d0fce1a7406f409d82d608f406f809c84b71d5401d40df8fce1ddc656825b007502760b583790542027406f82d300b6015c3ce85bf1a4224a211ec16b0fce08f206fc7e7060e0c5c18c88bf0f3a037c31983cb052e10040b688a315da30ca06fc5bf061a1f9c02b82c514ee30cc4718a0d1aee43ba04ec16b0fce1e5c162834701be0c1c18b830d063222fc47588a5079205b43c18d3907fa364414c809d074e) (ReplayFast.packedGroup 6 0x5845f88d0e84b31dcc74680f30782343c3b682b312961b4414986c104c61f8a0a7c0f302a6241c146825901e6054c483814f20aa2fc422280f51bda406c02c428d81e6054c2db89070a9209663e2803712962f5434580be847b30cc16842198e3a1c6c40442058b5216944a485c7101907d645688c11baa23b20f5c1b319e9078e3f083c30d0d07363fe8830830b10c44dd869f049a068a0b2c3871b7103f67748d0b1dd5030e7748d20818342542fe401180ae0e743f086bc800f0ccc003816d0b02178c100877d0022188c3e288b7170226dc07e849121f20b9417180bb0186123c32f8a9720bd00461998007113a05b42f1858104021df40088387056605943f380c10b7e183432b80fd107a1b644a988db207a37a414d83f907520f043dc803b0e8611dc54b870882e3301c3cc40c1800e22741998011070e05943f382b302da178c2c0820102e214746bf866b0c2218ac01d83bf01820fe44988959087235a44bb8efa82e3001c44e833300220e1c0b287e7068e05b42f182011ee2254c48e817112a222fc4958941039a14fa0b8c2b3070e0ccc3dd83a90f0237341b440c18c2218bc315909b0f7600ec118897c8023001c2c088eb0b1a08040558011136e03040b880fd02ca1f9c4a988ff0d6e29ec63f4165913a05b42c085e304020ccc336816482e3160432a865d02c903f62c08b810b25030647585e3000e22740b689c912a200444db858104020ccc07e80c10c2208645c0860d0f0103f611e89508023001c44e816d0bc6160447582010a3a27244a880110cd61844060879d212a35a2060d095118a24c448284391ad2168c153834b20d500462c688eb0bc6001c44e816d0a3a27244a8802d0efa16041008333015616fc26f879d06e61e5478a8b810b261b6478386b6800f178c475858d040211ac0f1817100220dcc4db8387097603f434a89f50f3a24bc490893b1206320c29282a7157e1d9c29c80c10d0600fc00340fd86e627d43ce8735125e24844a180c7854e20ca060c79d05e6073c46140118666004406084632031030619980111b7a0bac06085810ad602ec80c843b091613440eb82e28023030401681e30b0223ac2c6820106661df400881bf089203f4231868b0842134424580c708660b942b5829d011e0bcc0e788be818f031c05d80c30ad61ddc3f840fd9b9e2692008c1930182078c2c6820106660ad40d98181030a03f40fa80110aba1dba008c6110b021df400882050db2123c06381ea840b108c27084d30e1e31cc60686a31eaa1eda008c777185e0f2c00841f5856a31f2008c77d0b021b6419c8bd707f2004414781f5117d07ee0b1809f01a103f615a833305ca06140c081b3056a2b2c15a800d018200ac0b885e311d6163410080fd00120dbc3be858101561adc22c856701761b6474c40fd8b0202ac04f8db90906159a060c1710b020ccc07e81fb040a0a5412c81630c8630b406080c7086615aa12cc295040a05c407e81fb0b020ccc14680d10ad601f43b58dbd005e096412981af07f2262c0a9800b06ba190a146c295040a05c407e81fb03c6178c302858104020ccc04f8643185a13f405d848905d60dd4017828d02522a1421f8dd086eb0ccc175817100520964129814907f226ac1aec36f20890a5610281e302e203f40fd85e30b020ccc5c085ab0ace027c17282e31e0201f405d819304a609840dd82590292123c1fc836f08462a5c1ee8ce518e630343518374840b05c407e81fb03c61604475858d04020ccc3be845908c61194102829502d200bc1ae8569086623d46de435d8172194c0d782ea852b1df419980ab13162a1435b8295013e00ec1df8d98852b03442b4807d1fd236f2102c3330c86058c0a98d9883f716042f183330eee07ec31f8c2f0c820a540b4802f0a420ce4231855f1b9e081407d835d018e0be42498a8508a90d766e782eb035e016219cc5810ad603045eb4295985e0f2c31f85810bc6080419983f9052a1484017807d01a20bac2af8489051a2a1421f898a851b395c0df41fb8eee16042f1820106662c6450c81fb0ad21194329803b150a0f2c22a8521092603041fc82951a961f6a07ec17111d6163410083330efa03f40b4802f102613743bb8169005e0804199877d185e0a541e583fb0f8e0a3423184750db2373c1ae428d852a0ccc0b48581067215ac129808f02920a344b681c505e60a9c47f481382c605c40f1858104020ccc3be89530fe2137430886430f7611941d4833904b20fea26ec581170216ac23a86d906bb3a8c1ae448388b21ada19cc2eb1b7a02e42b54239829215aa07ec17103c6178c2c0820106661df407e8b8105c63c040dd86d881fb1814199877d0c2207ac3bb8c2f0c820f2c1fc8295005e01f409486d906722ff407e898a83d71df44a987f1102505c63be87c50b0205c426e8b8082e30ccc11c88f7136e16040f18491132e05c44c581eb007624642f184dd09051e067a6802e8907265c4db833305ca3c048058fe483d716042f1863517021e0478041718b02078c02b823911ee26dc24885e311d616341008333015600340b88a8508aa12244c981eb0d22120c2904997813e18e42b3448389fe120a0f5cdfd008e29740f5499392323eac756449180ae1604475858d04020ccc055877d08b2118c3e28dcf13162a1435b8993092123de11c81e30efa)) (q (ReplayFast.packedGroup 6 0x1dcc74641538d161ddc7e1412f856a38c2068c773007a2f743558fc280d304640a4406180c201a44bc40c1902a0862025cf3d18ae4024025839d008a03443d1872912e61cbc39880831756030475e89288183020c36b8713003e03042a88e0908a2105420b800d1bbe0cc46c68433025e0fdc10a83c703cd04be09487c919de30646e3856e8183020c81682eb0aa21dac6e783f50846105409480c119de2e82068c04b008a0e748048aa312261ebc5b280d104a60e9c097895281eb0ccc7dc40d180960e743d78b6520122a8c068876d1b9e1c2c3878f23082e141401d8ff51d6e09fc16e82db0a9e0fe42bb8dae81a3012c1ce87af0c022d943019009008a244c26d8aa31e7a3f246c680d101ea40b45d5819308a604be648909481eb418c347870b0e1e3c8c282816f00763adc13f82df07f103461ce87af09b6402462b83e514e6418c347870b0e1e3fd45644045873a315c159804501a239445b2822b1e8e3c241f2827114e503461598c570e5225cc3978c29010636341f28d791cd237fa025caa3201202e409780f5071a011402585bf16ca08fc4878937114a324449580d11936056465b89090ea2260a025caa3025e03d41c688d5008a39444f78b8f0e2603fc495890f126e32444a08c9b149614544dc8423084e06640d085511012203402d87f512920a9402540458bde27bc0768d13008a1d6a07ac8d51e7a2a8c05c812f02a6253c4878937114a324447f892b13f6393c18c890919360a84635823f1e2e2d9407a894082a704bc05c801f1e7a2a8c2f78153171e27bc3d780ff0e26253c47f88d50542243c49b88a512822ec472783191bde145478b8815085e20220a9cc570f4a312c4f583ed07420dcc8048f3d15461f142558ee709ba054c2b08e9518622404759820b10f1054e1cf83f107da070a097d00912a503d662b8f3d0d121ca426e8b8f0dbe0dcc1d083e107da27ac2268cc50326225c0d681f90952154402d807516ce0bec1ad82d881a324dc4958b1b12a502e662b9009154615dc14d80d1069603d45b286010bde1e9405c822b0c922bac25a8ed3095e0cbc2b2876b1479034662b85770536402455181531ca20e345b286010bde136c115812f1bda01d4329836907d20f94068412f8aee10f4231868f044a35c44ba832f025e122a0a9c57709ae23fa07acc57053640245518e5101733fb419e834b18ae3cf405c87af0a9615341f889eb0882113426980750e1e225c0c386d7041d02e619e834b09f640245518c571e7a180c5b2860109b61e9414c80f50a9201d411281530076190c7fa90991c3e3b4c05c856682a7027c5948153093e159a112c46716dd03d614c833d1ae207ec07d8225088a105420b89610e1e225c36b80f4844b194c25a8059044a1dac01d8c1b0ad10d2e344868f0d2201d41a58a4689af0d1c27d8aa30a2e0cf400d84d712e6147426d851b0d1e01d432980d28a3b27bc66089ea8a37180426d89750a3635c4069843d0ca5146e03a84631b6d145e8048aa31861135e03f84d689f717bc15b8c0f13de12ac4f544dd8d121ca43a486bb089a11144f5877f096a2e3c1298b6489b718045b285ef0452257a26bc33d13590576010815c89a31eac5b48516896f19dc6d842d78ee60ca450d83bd05ae38d2241c4831bc1127e20d849e812f0cd457186d120da007c04b449f88ce3f320ebc1d71bd9097e1598d4e83c7015c0f190c706d2165c12f43a5824a0e9417241d5903221040ea4493927211346c64491861e2642247c9eb1699122619f8a68890f1fac630448396a2287c4d4447786e20a046f3418d8ee615d40c6860908aa1a2c2228b131339115664980a51b4910ee4d089a886770cec03a868b13190cee2c7833b14910a4e149849e865f34d432140cb8152216c27d80cb003906360c68445065d0636197818d0f9510e63698a650d3205ec3ff43f38c7e121a1e8c68b192a082a1bac02d14e90d76344863a8697382c300854c868b06ac83043398562261219bc3371f090b46831854c85371e8c6c78972852b0e746a140cb819613ea149c84312c90a3e040833703720b2a101c44b09c6136c1018cd4851b259c7e9425981061e2c53f802e84a3275c3d5860113d505460a88a9484231a4438741dd8d161a3417c419b80720c946718a5e817f0ae405f803a82ab066c1bf8af8829f06ac07141098222178205fc3d11bcd021605f800d01e600d41e081091bce1dac31c81dd010a050c2b740f587e6083a042c3c1119a03d407986390b6e17b48638b9b120e094408485ef006e16f45a383890b7e02fc00680351bce0ae414e81551ae60fe40478307018a02142b98789003e0d143e28211038a05c417988ee818b031405e854e82130f0405f80f3096604247738f130456431a073cd93128902fe07980bf120e37b41e08d0e817f02fc6f6815302a2255c0738108817f00dc31c80be81eb03cc01b8259029e03d46f6828f1a1e0dc43b48f13120e04240a880e7096e146c26b81811eb5039e079836b1a1e12ac36e80e7005d03d614680f512f621541158f12851b1114345825901e60a4c146890685271f144a5428d801a00d47898237021234d42538f2c84b303cc01a87731d1a096478989070212054c1468551051e129c259802f046e048c69a428f9d1a058428d428d888a05847cd42598ee603cc12c84451bda) (q (ReplayFast.packedGroup 6 0x37b4533836f04561bf438380f9018612fa0c6c57515cd03e63b98079210200bc51784fd0a0e03e42a2908281f31dcc2728547210503de70e8fe1096217b478985bd1e5a08ac21b836f0eda21d200bc5fd002e03e4194832d002e0ae42fe87730ede06342c580f712b9063619682b9002e17f43b9876f140a14cc34683d103190cb61de87730ca20cb400b82b90bfa1dbc0428e611bce437420e842883fb163c2ca4017802e07f44a843e79e0a426a00bc605002e1dcc1948a1b07ce0ef415c86090ede1a2c6e884768c13061c5cc83711f4a0e2c00446058ee60ca450d8605125624dc2e2817105722fec26080a48c0b31142fe46038d1e1bf4007836e8bfb07f42e3c951003224720fec7eb03f906260c4836889371dcc56043d5925618441c687af07aa16da24bc49b092e25e22d5cb6506450c0615883011cb236922d4c6911cc5131e59d84c71011010e7218ba4807f010c01f45a38ade0714894459d8562346427589ae808f279415386ed008d079e3c586b11f81044e2b9811283bb1a343b481dd192a0c840f3459381d23dcc050863f094116463b0869a8b1b087c1a845618d16281a2afc7af14b608ac5b2455d854a1fea2a4c97707f114fe78c876683c70e3480487e107862d3c3d58b650c02180c12b81e28a431f8428ec777195a3a743eb43838fc2327426b431584ee0c52087c3b70f7504361da8a3e8217093c428886f10fe0e0c011810d0216043c391451b870e0acc17482e5066206fa087c5410862043a28bc71d198d13ee2df854b13e91376158831d0ef603a44fc83f9014e380a17ec31d05620bf226dcd071c8e08c461744d78fc23dfa25fcc910f7512d608c8008894b082c6014489838a36721aac5711bc90c8e1aa832285a30d5416844538572279c034c06906e10eee42c83ba886f0a2c814443398fe357c0488968885f0a7c69e44279be219fc43d8b3915ea2b1c09f885681cb08c411580e50076129425f8662883f1c7c4c042fb877a0bea0afc0a302bd10363f6862113860a54130873e85f727e41c8814912d9050e18e82b119c60fe47018143006a05fc17d439981023d741cc833687ef283c16843f597620fae33b887b0dc50fa62b6800687b704346aa43c78da63b2a1d8c06906d10e3e34187fa84b71f640b3825a87030f0c6784359924e015c4a240cf867a01c4067434b80322542197c68d071d0476015857102390c8e2a5854d088e01e401743158cce1fe442b42f18cce249213ac677148209d40ea40b58b1602d203accc90a9a152c03a807f089a1a3480642df967619343cc879d1046132478d4003800610da14dc4cd1b9509b618d8c74843305b41908387077a3bd2107c1dd1f19082e3ab8c2e837b06f466a41c9853e33aa0adce910392011a06cc5d91721022617582e30416373a01fc03f05e100660448d330031022600c87ef0ee6083c00c808901b21b6c504412d899a14e2044c0190ee6271c00c897f025a09b449585cb07c6254c81180892136187c30e8d770f32235475c838111d60ed440a8219128d02263b983e30d120224533849f0cc904b62ce801881b304b447f80190b2214c41f1895301b2144c803412d803216742988019025a23544758019053e14c402a892b0a4a1dcc3f78c230ece19d453384630cc904b62c883e301b31dcc513812c8033036400c877502b623ac00c80d90536397c45f81cf17a2036c50b8946853724dc06c80570f3e24aa0c4ca3306dd006646a80d900ae24ac29289370baa006416b415b81b20fbc0ad80d90afe276483486db185e155469f415b81b233cc06c848901b222944ec829b07de062446a8d53062a22fa081c69308a9036606c893712a614c42ea8103058a0c8c02a892b0c2a0b7c7368b7711fe0cbc4878e4f0f760ec41d9864f18b2205411d894102b620243908b5a865f025c54342df80aa0c8c1588773025a213c52890c10db5040e49b853100aa278206cc531148624dc4a986150a4a03642ea8d750a72016c21189530f6e1d0c84d90950d12022435d86c10e161b444398335118d0106020810301c1036616f89370baa09b4495832f12a624dc30a8b1111fe1edc3a187bb075214942ea834b0b42168c3cc879d092a0364389837316050d2e3a28b5518e10cbe46f8b5511cd0b7e49b8c3d0a620154495812d11aa006429285d505af2a7445242b59f2221ba14dce5d0fca1dcc194835907ce286c2858ea484ff1f94535427187b60de2129c37d18d5085630a8b10841737e40148a3a80e7254410587e900e608540fec1fd071a0b5a10ac73d0e26261c342877307d606c41298215053e2352129c8e911ce237c470867915310856342877307d6261c48e87e903fa24ac63989b480e7254410587e90ee615ec3c8833f060e23fc699859d16a60374495862100e6103410a89cf11d108561f18953075e273c4c888bc80e701cc2fc8482841f0cfc5d440738fd201ca105c9510b223f2c0c541f98ff6211a0c5c7730b223a3c36a83e312a6062c1d487a7214d066e85a894683170f8c31080db205d03be077836a82df1dcc2c58b7281ef0f9c1de8389031603dc0f0408b8ee61cdc518851103f21f2c045843b0882304468a841f02de066c21441f98aea378466b899c816b1b3c0fc8773022a02d20fcc7730fde368a0f3c3b91b4905fe0bf81e08387280c5928ca6835b) (ReplayFast.packedGroup 6 0x644a880dd1256149402f839d066a12da018c073002e03744a888ff00622352039c07900e6247203fc00511fd01ce2ba807f1f9624ac03989510b8a005c82c407f80e624ac00b88ff0ee601fc24389510826235203fc01700e6191403f895311d624ac30a857500be11ac47f8773133a120c4d4843b09be41442288115017a25442098ebe817b005c47f83af1e7a036c3e0407f8aea017c235807e80e724dc05e8079002e23fc0398005119502f61f189530fde005c47f8a03067e401a03cc05f003201cc4a889e1002e233c3f585311256149447f87731846267c1618933141608d4797405f921e01e402f88eb0afe0fba02fc07919e601e42bf8b3d00be01e406480d117a21f943b9857f146e1b5400b88ff054e0f8c02b892b060e032c2688373123a149479c8a8b0179032e00b80cb12a103463f289fe819700640ef40c984fe01e602f80c90afe005c47f87730b8e01e4610818b186103262bf8fcb0b8d017e3b9890f0b16032406a80cb0dca178c02f801d01a203e47208a13038a029c83c8f491f8a082407b40f9856203542f1801d0b161dcc51b8ce307c23de423284fd20222fe45fb906681ef190c01c84fd02fe2fe47e940d192a6005c47f88eb075e0a9c06585e3114a035424888be819703542c588d512a6034406540d5867e05ba068c0171d5e23fa065c017105a23fa064c58b0fca1e845ba83ef11d62f4406d88bf15be250203fc3ef00fe23aa026c575066a1ae40418773140a1aa4559804c8187184430a80d1125502f659188a0816b373c5c0846302a2272a054c2dd1501021610285c30b4901fe03f8575167a0cfc45f407f97a201fc4a881e90fba329c1c186da80ff15d400b88ff00fe41bc00288d280ff036c7eb40798ee60cfc4f440558302132a027c0c91c05005e03f804f002e15d42bd80551422015403f838d0fd6134200bc079009e01fc042879701ba06c43e7838d0fd624343d38b9d00e613445b2830316d2070c12b8017151e062424d408592a2006448e804f00fe3ffc4a88c7313a2250200bc0170ee60acc6f68a950ad6118c20a899c80f301e40548951009e021403f8c070e6e03dc49540858a26223203cc91d00322544039890b1219013e0278079123a2fcc1a5407980f2013c02a892b00fe005c06d80850a4a00644a881b118a61e9c795895307521ef2042c04f123901e6027807f002e23ac1f1807300322db445a8ef115b9013e2ba804f001a11146648beb00f225fc05a808502f62e7205ac54f005a0d8c19d40858ee601fc3058341009901e62ba804f088a153c5f5868b0ee63f0c722404f8ee63a340278ded0aea01fc03c90810a9a02140148127072d021603c9081010a15d42a78ded0ee63edc2ba87731d16205c566408580f2194c84085750a9a153c6f6807f002e1dcc82a804d153e0f946534079809e37b42ba8773145e15ac02c850720c601e423487a115e6112c36780cb0cb2021402b80b4810b33341ba860b04060d8c0de404f8aea06b40278dd102261e1203fc08500fe01ca042c08512a201fe00c807f123902165ce8085131225cc0618d5b12e61fac06a811b1312005c07c86fb06da0a2c0eb875f006e142c28480bc83af1d547f740f992e61fac06a807f121602144c480c31bda1e9c1b08e1d095e1c42061c76d0c0502f63b9856515d2160c54a4085973a26244b98df30236243203fc0850186005c3b984c1017a03e403f800f047101fe2ba8beb005200ac3b9868f087a111420b841513aa42642b58565056e01fc7ae8405013e142c32140f9817a1dcc2608085018603e4017818d03ae07f411ccded0e06299a0fec773098202f407c802f031a075c0428bfb0d1e110425482b31bc2089484c8ee71c8a3ba401d809f094a28ba0ebc04f17f61a3c25490c281f31dcc0618575017a0e24062c22b06d20db43b68ded0c9225ec20d8238817b1dcc2ba808501861bdc1b186fb0df234543b78fc314ce0db407c802f12e6347412e80bd03fa075c2a7846308de22341ba85ad145e031482041fd8aea1dcc21e8415111a15942d68374817b15d43b9854b16a21054237856b017a410207cc0291b862f9a042c0c30ee61ce407c822b046202140fe876d1bda15d41948363005e2fac20a85650b920c8a1b1c4e318250ca6384896309522fac01743239e7a2f8c2a58bed09c6135438441fd8ee6030c39c80f90456005c5fd832903fa15d41918482865303e4061822b16ca25441948b0706d50ca607c877301861ce45fd822b001e013c0c6802e810b08c4115808522163c4c01d85031a4643141b38bfa81f3030c39c877301f20ca43b6896f1bd90ca65fd90dd06e103e606187390ee603e41948bfb009e0dc2194c32901f2030c3b682b31bda1c4420b854b0b1e391423789d2865303e406187731b860cb4017832904c625cc1b4836d0c160acc441846e86533cb452d40f981f20ca4196c4e309aa1c32194c0c301f2370c79e8f2d0c160da42c38ded17c6153a07cc7730a9a15442c58a4d1a59030e3b980c306c603e43b78bfb21ba298c0078dd1009e3cf470e857516a216d40c6881b0c1503e63b984c081871dcc26080c281ef2e5c49b40c381ee030c1f083df140503de79e89511c3a03dc495877317f61a3c25783610e221c3c21b84ff0e262e5c49b85870fde32ba061c3c312a603dc70e83a90ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x15cc337832f02261b4c313868b210215a4617908308ca112c3c6876d190202f47ba8c32817b15cc337832f02261b4c313868b210215a484184650872112c3c68bc300b61a640358c8113ee30bc1818c1f052e138c0ec86c307f2064c1b982d8812f15cc337832f02261b4c313868b210215a4841846508961e343c5876d178610e434c80bd012e254c0358c8113ee30bc1818f75183e0a5c27181d901a21b0c1fc829f06162e1a214c0890d7510762df8d490475106e0e282fc88330b3c169441794de3e42209c1b30205101611c8253005d0c3e80582d283e7004c18781f2843b03cc13d82d283f31d84294852701ee125437a821d02f207e2190c321150a06c2067c43f0a1a05a406740bf83a20bda045c2b90ef638ec746808b215a02fc13e8a2501de119413543ef9e4a1eac13f8f2687db00ec16784650d162f121f1c0dd1c290f7e3468b5887b31a2c22286ba87af0abc141439785160e5a1e9c08706e10e8e2b9844b178609945f583a314aa00b418142df8c2a0b7a1e8d123025d040e3bd8102878b1e2c72543b1892a03da045c08b059d0e5e13f802e86eb002c00482f886e33aa4856805486db00d402a8db886cf25944218679134e2aa42078afa86cb030c2b2427d84fa08b401d421b8f561ea413f89ea82fb19e410d819903a205f21b0c5d700c90d7e07b907505b90a262748b4721620b4a01cc77911aa0d7c1ec803905120bf201cc0390ef20f6434e40398ef20f647b1803500721c4c7ff875720fe0de418e8d6b0d1e06f21afc8d506be3ffc6178705148a029c798435f985e2c3a1a5c67f0e8e27721a0c7e10b3d0cfe14e8b53071a19c219dc46700750cd618c88ff000a22a2143c5790b923b2401d40e99d060a1c07443298b9217ea191c00d0361081e18e820680a71de402940b58ae602d20ecc6d303b1075e2fc81d680a300a4028403d8b5200f2186c6891db509463f0825083131a2c0c4414d8fc20532182c02915a10c0e2cd860a85f7166c30340098b360022005c59b00150b862cd84b881f7166c07d42dd8b7624aa169c5b712550b3e86e892a8323064449542c3895a24aa15ec5ed12550ade2f8892a851717d449542858b5e24aa076c0ed125503ce079892a850717bc4954281894e24aa13fc5f3125509f631c892a84f718a4495426f8c4a24aa12bc6231255094e2f5892a847717a449542398bce24aa11bc5e5125508d6258892a845b18d44954225894624aa109c4b312550826255892a840f0ac413d4205861a10ba101c68f093d07f620b8d8a83eb172c27841e18f2e1c520efd08b019502d616780b483bb0dec12941d9840633320ebc7a30ee1070e28f852280a3098c028409d8b0a02720dec77b08a906c61908aa0835b0cc44aa418f8b923ed20c6c3c51525062e190859c8313373c0ee41878d1e08920c0c68905a505be18f847a82cb0acc0b241678fce059a0abc31d1109054618f81d8829b0e7413e414b900a0af20a4c777080902663f08098828f1db45854131863e2ab2093c6d31d81046e198821282330efc78540e58466039208ac601198103e6396826e81ef16cc49540f18b7224aa077c5bd12550376345868d0149036e0508ed0802f005c0fa40d5802e3cd2068c01711d9032e00b894e8193005c3f840c3802e166205ec01711ad025e00b88a68113005c36f4079802e1b5a039c1ab211d015e3bb8bff00ae0c7c1588bfb014a1f7c02c82ff05ca052c7c040698a9a15442b98dc080bf00c41e982b90ef2015c02f803500d20c14078828106d20dc45608119001501a602f803900620f4c3bc805708a60a04142822d1c8e029471d85550c5a106463984fb05f605c401882b91a523ffc7c3405f8572015c1e9805f00d21de403c818f0edd01a66f380890761017e02f877905720f4c18281c50062015c0f0818700e60dc40a68e470e86384a018c3d305721de4018830500d22e64683828103c200c402f406985720f4c3bc8031060a01a40c3828106be379a034c77900623a1415c83d306e21de4018830500ae025c039814700d1025e3bc859680d31de415c83d305fe0fb4330405f8ef23a12018c3d30572015c018806906d100c63bc82b900ae0f4c02f8089050a00c4140809716c20daa04bc2b900be1de46e8808b8d161dba044cde7046e00a40a440799f4a01ce1b484b506e1017e15c868d159501366f680ee807b1c2c072870880631de46ca40198ea6200444440178ee600c400c86e500be11ac01e81e900e61b6c0448017018624da00bc05f08d600f40f480730db6006404580db026202243a787510e8601e44a88031009a24ac3b986e5126e171400b83350aea1ae404186a904763264484864f02b2055c40a8809047e00bc2268de10d820cb417089771b660a0c3c3408b8f6e02260188019066a27b44a94079803200c43f5839d07461eb2039c7730062006419a8a04807b1dcc01880190dca0cd402f846b007a15d451b8793114a0204430818d0042081c4db80f4807b00c400c833513da22fc3b98031066a0064055895300e6280c3728951007a0b1402f846b012e24dc03c808b1256171416f4079802e4252039c03106ca006201ec61112a61dcc01880190dca0cd400b8a05007a324200cc0190f9e171a00cc031066a1dcc48e801912a21fac500839d00e62fcc04486b507ad01ce4a08031123a) (ReplayFast.packedGroup 6 0x186422a894111d6251c46a88a50cf20a7c0338767040a36a425e425588aa2504475894711aa229414f825500ce2a6c6af8ae11e8a1edc125874b19710a560048117052a2d4c49b82d70c362474173c455128223ac46a820509890b5e14a90948543092c23542958dc2045c004891d047606a213cc49f05a603cc01d423b8a4a0a4c22a893311ca227c467899f053e34ec57041f9873a0acc40f83d314e5076607b82d304d640d20d4c1c9071a0a2c13f8973005e08ac14c81a908f507261c687af13de076410982350dfe37b470e8d508247323c84a4117801201a41c681170662011473980e3029e0acc5398b65072a0dc41b690631852002c80e8a3501ed045e0e4811703f20a0c09141f980120abc49b41238ae6048c2a64117871a07e4141811708a227ba0fcc1c9039b315c1c680090ae60d7c3d18c8f08fd072602581c880d323ac49b88ff075e01a20e4c1c900122504475894711aa2294487893710d61c64102806907520ebc47f81cd0b7e0a0c3fc861512ca242464d8980839b0e34728871316d23024211855108de39144f141c986620e7400488eb126e01a41d483af11fe038c12f8a1d00aa09e459541c7a1d622fa0e1c333080500264268008834324744a388ff11aa14940e34195873a39d20b9cb39117d00263108008823b063445f406191d62b5c46a400992a62504004811d0fda24744a38679203a068446a81c3032a1d9429285270c7a08ec12b8ab10e32316c7e28061098205cc0fc41c386320344452816d1b220ca20d0cbab074e016c0c986a1083a1c4c5e0400992a64074639811d123a250447589470012115446a829f18720724155863d034214942938ab10fea3f1403088090476095c0fc837703bd002608e891d0386002429282e711fd0726569894080131fb40048b4e838708ec14a4195923a23544a381950b7e2b4c03d832705ad06563f6867915a601ec150832511fe22fc1c6819f18ce1ec2004c5ff0c421fb40048392823b21340e48aa30fda17e40ca85710ef6073408e8425022a27342478ce316d22e8c5b3909f0ad104762b8854b023a070c33486730c5605b452789f2839b15c40ca85f917820e9c04183631da9072642681c90fda17e45a78b530ae2152c211819500b6250428a81df0e2632220e4c5f9052901060208cb3039902563fb80948147185c051864e812b209c4b2809503910e3e55f838f0ecd13de030859105a9129e30984a689e3266c47f42e7928e23ac33c898e8527170413bc6150a4a199c17385390b4209dc65b84090525006627b8018896719dc43d863d098a206465a84b303421efa274c4d105a60a2c01744c58cee393c31e8767097b32ec4b243cf9aca359a173c5d309890106292804081171dec25e82b91c761a2c06e82cf0116106413e83cf1ef5022e1f787a501150b366e782f905cd0a9626087190cf218f462d8767054a349c29e82cd1f5d010629d8041182913963bd8e830142168a260cab10981134613f831689973764145827f1dbd0e4e1c987aa87df3c941f7828b02f512fe1528d271d121a8a151c19f0a4a19e456982a3054a1c6435184bf1a4d130638c8808897f14942e6880a8973247446a8a9b114912de3bd82571c7603742b440b184ae159201ac8ff11d630d41538d650a7d00261c982b316c608ec53c8009006a0be4058423383720222026c233009901962e68064896b03b479940b1a246021c686406d8d122bac5b286890e521ebc1b98f27089a154402d806c80bb017404880b089670a8c2ae44b19e622c64231804c88ff1eec3db83a90e86157a1cac47f1ca1048e2a5843d088e048c2378394894b1ddc2b88d2a80eb152c03a844d0d663ca21cacf271bda129468887ae86bf1534091c46f06be048c1ca8e810b550d7e4f78df3057f00a42d5428985121532004c227057e36e4004428986be0a242a544af811e2c220e1c4d9038500d60068d0d001600d45de8db884df0b0c13744ad87ee00ba255cbfb0fbe0ba21a2c77b05620bfc7b180a70076398416cc3f720c6151c2ac8a2281f700ac15883450aa21104052813900b2414c07d406d8d82064c16c403f807e01b2253c61712c9129639d802f16ca153409187ae894715cc04b406993f60a0c03489eb0f761ee430880f704124072034c0690f75045e14187af13de1cbc07681d90a06084c70e89f080d327ec30882830f5e0b4c07b8eb913de2e3c109811700d1127e11a80f68937373c79d9062892b1db4348868f13291246104870e890f06e45108492878f0b8c3b68dcf0d820d7c21f9030807b00f44b642f792d2206417b88290129027e0b1809e812f0f1c04b448384123f3223dc36f1d3e11da1b7c76d0d1e0b3c1b744778456192470e8285218d11ae2eb85d310a511a65c9845d0d021fea22ecb930d8e1b140e9845c88770a641c4822b198509ee344816d0876387413d83891c3d09ee0b6840504f608247968071005d09ee84c803b04f603da21dc235060a10ea230cb151c8501c60768df3025201c410982dc813f027c23042638532098c88b44559192032a229c02f08a303b4169443b880a10de11a826f84de03da217c389071637921d0c6150b8a0bc2197c27d062f082407b430b874214320ecc0ed05b9034618b88be812f1b4c31381130f160cbc34585730cde42042b486112136025c46a8953017b)) (q (ReplayFast.packedGroup 6 0x1fe40b981b716423c647e2407b926e23ac5d980ab1ca201ec0bd87f901fe2c541ea864e811723ac5d988ff21560ebc023407b91aa23ac14f893708aa1e5c1a3838d1ca205ec0b480ed0252016c0ef82a105a901d622a8041004602ac022800900d223fc49b88eb075e2c4430d8047215501a639481c9072e09fc0bc404b80820114025802305120a0c2bb807480970a0c0258b8f13d6113410489108083008c0048069126e2474292808b128e0104193807b139d01062e085250c2a23544758b11053e199c1548ca50081022e004893700d224742e086e104ed01b66c388f88037049c369801b07be1aec067843f192901a601188d500d2408c6c380d10012011449b806d21ad01a60048937008a012c1574023808a008c08b8023008a05d4034808b01cb408c0798114811701a448e8175001224dc45288d50632008c022832501ca01ec4a3901d09722b843dc87b704961864045867f11fe2a9c1a48c6f18d501a60ba8009126e229446a831900460114036806882eb002449b88a511aa0c640228b570316247208bc4ed074e0c7420940f3908a0ae417380ed01e605ec7288397050a088c11383ec822b0e3442282b905ce03b4439817b01123b82072c0e50d120c9408b86d30e9206dc1cb8114822f1ca410d8689003e045c5c7813f872e0a2c13f8b7f2062113c3848fcd1e46142c73e80ee822f27ac1cf83f1092208240f68897041903a63448e3b0ef60c943948c4d171e27ac1cf83e1027239843ac4069a03a28d414182d308de154422280e919261ab47244023808a00244758937114a01a448e81170046235409f817f216d04fe1ce81230a4a17041598d5c8047002449b89471766247402286951516385c1028023203a25aa011c24b00ce2d5c3cb846b153a32cc3fc85410ec2149c40a88191002214443f87fb10da0e140ba849d00461c9c379411780d2002447588a5123a24dc02286e1027e23541ce8117171e22fc2df8277052a0b5a09fc0671516385c1b9813e817316fc23940698012011449b88eb114a0c4c0368069032a0a0c86980b8832b2294475831303170abc036c04b08fa2354811825500da1d0c58d417f873a115c0fc82b307ca0dac04380ed1bee05ec1cb8e5082f31a2423b8235060904fe5c781930b7e11cc6624117832a373c1ce8fa10372012c1868df8822b0c2c5c740e981ee1ebc26989ea81730e3425a82d2809710e40254045808a250408a80b9073a0e9c0bf83390326251c48e8679137603a448740b9808a045405c8d87204502e60228009126e0bb40f4813f008a0454004893703d223544a082ed01721dec6c380a1123a23fc69f8ddb0cee09f42b4856f0b0211645d88e4f121e09d40cc89ba822b011408b81150ef63f147dd841a822b011408b8115008a002449b82ed03d204fc022811700120d7c49b4117801222944a08937008a1e5c46a831902f222fc8118c31033e21142378117128e2b0c7d7871708462d7c3b2818b123a0f5c2a8418b86320d84152411781ca045c4434179801224dc02282ed03d2062c09fc947128240747e282af1d72426c7278273027e0d9c0bc81d48317002449b88a511aa0c644a08045057e24740d488ff154e37bc5d884b281d30804074417f808a0e9c5d582b1073a0024275833912e627bc0c58e6902fe06bc10884d51e0105fe73482f9037e1a3c016870f05f6084a074c0e902fe3a0a0c5c39d008a13ac4f78973074e2eac3e6818b0356135417c868f1b0e3b9208ac31d05621dec08a830117fe223a08ac77b074e2eac02581151fd602a21afcbab074e06ac1ce87cd00b60ac43bd818d015224740438c8304fa13a217bcdf903790b9e1de8d5084771dec0508d3f163609f475d856e813f028477c809f1a7e25c2072c38d077a211415c8b8d1e8e354411880e501e603b4167803b12e600bc34787090a1613420d4c38d057206a411d891c857f012c3bd82bf0ae6144467185ab08ca00a45479024857f0c943bd85730272398415f8a8e822f0ae442283bd071a2e347a38b6513de1544025843d001d01160048117015601144a088eb126e23fc1d787bb0c361864034891d05270a9c33b8def0ece0aac29382f685130a0c2bb8288812b0ebc023896a808b045c4a08045128e19e404a800719ea3c3c48781931376247204ac045001224dc475838d022e115446a829f012a24745d982e6812b23544a380091282025414187af0e261e3c1418c9e812b250449b8615053e19e405587b70e9632943b3852d176602542bb8199086901164a081170526001c1998045056633d4487891d14e6064c218805b1af626ea149c94111d6045c22a88d5053e0a4c12a81a9123a14dc45f42938dc2002449b80b9052624720e6c27d04f1045e0e68117219d0b5e5f288fe839b045c0e6819a847714942e08d5c839b002411d81cd05ae323c14a42d7822e073416b423b822e073411d829505af250447588bf123a23544df88a4852b0e3415984cb03920a2c13f802f04563d1c75483e51bd508ee00481cd0dc23c143dd83a9052a08ec48e4295856625b47a380870a3507360e68255850607220e6c045039a012a08bc2550012045c14a894111d62474452893711fe0ebc18986190cee00d214ad09504ab09541988009022e0acc0fc8a73010e25b41d4809b0351095614a81170012247449b82550c36) (q (ReplayFast.packedGroup 6 0x1fc46a401580ea24dc00a806b0b8a23540d48455008a02ac475829f004e24742bb892d172e2c343ce80a3012e243c0e1826719d630bc25741c38b8a143c30984a7162a390c4c040bd921e02f448e401580ea235449b81a912a607a405581c90386247422a80450a622eec34a80ab121e23ac727829f1766043440c8815162a201c42f801503a6010c623840706fe191c3ce403f91d60a7c22a80450d2a00fc17781df14a607441bf81a483a702ac1788ccf0b7e0dfc5cf41c988aa01140558581012e24740e1c4550baa1e741bf87f90cce2adc5dd80450d2a23ac09f810d08c2372a0d4c1a911a907060b988f8836f361c47f41a980ea06866c3807e833f118c2328ce32239066666983f4832b171448b418f88c62f120c5c7990dde16fc1d84183916a109c48d418184ae07620bfc5cb0a4a2a74013417d884e22420bdc0ef042608d46f68dac82f331ac57a413f977604fa0bac2b7005d04fe65f80d9027e20220b9c9fb0c2a171418a416783a2087a0adc51701b22602060cb970b8a028c060406980d20ef40958467223905361de8af682970ef415c8d871c6a0da45be897707fd04fe5d9874c82570ae43bd8e85031a2e2a004c009060504a6004833480bf002402f412780120b02092c0090e8104860048d24823f002483940c98012032208ec00911dd045e00488a8822b002449040ff801224ea079c00912b103a6004860e81cf00244a140e58012230a06dc0091205035e390841e819f2e342b983f3019e082c25840cf9332443452d4045808a2502066c00912862e5c499407b846e03da030c96908d21ed4177404580ea01ec06688d500d6011429880cf126e1b8446a806b125a19dc88c80050b8a386c82c879d101a20441b9884901ae018447587651292066411040d78572136c3a18f310912364a067cc07172e0b2449a40cd801201ec46a895112a6393433b887b126e358c0028d03177623fc1f5886b11d6186c84d82b90f76361c3bd88a502b221c444d85bf0b8a004c08e81cc813f2ed40e980e68133185459d407b80f623543f380750eee18b441a807e80f7011403d807511aa254c29886450592001447f8947013208dc12b81cd01ee08c41df8213041237b486c4099800a23fc681892d07d604ac30f886b07ce23ac4ad818e811702141be8da0810b340433b887b1ac61b8c6358d9e80d315c43bd82b9031a01a203dc953008a01d446a88bf033e276c211857100f608dc2a5407b808a15c445f819f13b6108c33b8d370e26001447f8d03125a0fac095886b0c3e23ac1f381c1031e2bbc31840698b921592022c0cb123a01144a040538a4a0e3a022c05311aa01d4022845506320344452809f00d1014e029891c808b19dc02288d480a7250446a805308aa034418c80511149014e029807580122542036ce3b077a1a3c09c4069863238e4002806d0baa01a434b880311e6361c44c406d80da227a034c5d5058e30fa029cd0300a601a402240538ec61d9402940698ec219f433d86e909ed014e31e87671a0638e425f4051814234fc194404b8bba10b459740458c7a340c71c8c7b1012316c25f87668083065c0f7401198e63b12004c0cb002201041ce8009138a396c5b1825d02ce213420683a70fc20bd467887770c5a3cdc6a38e9b09fe1e0c195856e8023010402580090fc2396c0a6806b008a0bec09081c3024a2eac1ce80290f2a27143bb851d0022014c3b780511b9e105421f80c319f615ac3208a9480a71db4357808c80a300243f0851d0eee012c020814d00d61dbc6e782db0d7e0224231842103fa1414170404580820024022831d138a396c5b2826104ba0264804814d073a1f843bb8051162e351c67d856f1f2a151454a902c80a330bc32083cb210d012e0048041029a271472d87e100d60cc4022804b05f600bc1318050809700240208e5b0fc22714198814b07960f3401d83c3073a03341d281250eda3e847f18b6918363cc43e94045938a396c04c81d68083002402084d707061f84035851d123a251c29281a1139e014c1e1833e8083002446a804100d601144a088bf128e0a8c48e8aa504a1010600480411b362c3c3bc87e107921f5428583411f2a1d7406d82971b22047c399404180122354035894111d60a7c33b80690096002422a88d511d60a7c3f0804104a1012e004806b11aa23ac14f89410cee012c034c9b51239012e49b8455001223544758941008a251c035825103c61c4c47f8677053e1d9c652817d1e2e126429686a70fee32341d584a7010a0d4c1bb8496808b1484004404184d217e41b989eb09c22f1a011c33302d201f406b401b81ea3f240c18dde8013254c0228023003600242768bab074e06cc19182f8801300240cd802300360e740228e7503723e84147876d1d6a016c0bd891d0f5e02e436040098046006c0038333073a02ac02280090dc22e3c23e85bf0082012c03480890301012e02582771239012e472891711721494188853b00b60b94159815b11f1010623e839d171e1a243948e7503722e0c6e78eb5198a40c422189631f9a0bec791850b166203ba00dc023008a0024020804b00ea006c0728947203a08ec49b401b8e521a24034902300361ca43448069027e03a203ac0450046012c03a891d11d6002449b88d5053e251c22a8bb300820814055808b00f616fc1cb83ef0f46) (ReplayFast.packedGroup 6 0xc5c109816a80ff095c4de830e800301fc0198001017a02bc46e8905116223e447d8cb701662ecc04c86e2817b23fc05c88f1127a0d644628c050cee0a9c70d8cd301662b744c8898109ea0eaa05cc0b911762f9447340b99a02066445c8be511c900ce06d80f301ce03fc08e811f0cee0a9c08689fb0f72279457a8bb11d2231fc019880f008e10cc424883108160d4412086a2800301fc47f8001015f02bc4a28933042a239a057c08b12a5023e15e8cc08003000c19881e900fe000405787690ed6363401682bd0412021418b82dd2132154c5f34001980e31cc0b880011f8e2512000c0670f360dec1be8531011e1a7c35088d1053a102c0d188090ece000429740af80060cc44a986e1015e24cc4738def1c9e2ec41538e9118fe0ebc4b281d1048a20bc41d858c815f000c29880af06e60df424a876f053a34040cc83eb1aca2392057cd010f3a1e6c267819911ca17840838b6a815b000c0408f89056e0af408d407f80fe01d2042c2bd065d01fe03f877b0109025e2e282de810b025c00182b1063a02146038c7302e2023c3cd8945126624fc1be837b10f617640bc408580060ac4042409780060ac448288b1084e23f4042c51117f6418c710407f80060c7c15882ed010a025c03f8373215e0b940568c0718e6023c06640ad800606ac3bd80a8812f07044824085810a024e001831f0ef60ac46c6818d09760af413e8317180e31cc047879b128a24fc1be837b10f605e2047c0031c7e253449a911903310216001831f0ef60ac447d8d8d031a38fc15e827d062e23f203fc79d0b8a174449e8085126501c600185730ef60ac40c6819f04fa1592033c2c5000501761c48bbe800b095c344804b005a0c143968213046a3874002404b84ae101418b84528007000c06540458766367a01fcb970f32172c48b4003800601d2018c77b0af2067c058401584ae17ea002c38908ee2e3420c4003800a229446a800301a201fc1a388bf008a005448e806702fe32840358953084e251c3448e3b11d60a7c0e78d5f021a395459b8965012232ec5d34015800a229446a800301a222fc022807f002a005c01888eb053e073c0aa8abf1caa023c049809113ee254c65b810d174e2064148876110c609b477b4031868e0ae4018877b12a6298c2138946802f15c411b8d09096e010a002c0ab11aa000c06888bf008a01fc00a857d1b0e23ac14f81cf02aa41ac4348e550752023c09d8005123a05fc035825712a6159c0868b3708b2203c4b286c9105626043b08bad0bba14ea002c57d13ee176c2178fc5005208ac39689a30189000e46a8003063222940d08454800707a446a80150c8a011400288ff007e229402e891d00ce05fc03888d502fe01ac4a98e39114a011434a88eb053e043443581290006012c00b89828007385c435810d053e38e4033809714961d3c27980030ec214a429386cd03a21fca001ce3900ce2a7429e87670bba000c41c40178e9e21ec5c987610d022d1400b4097901e206441b880702be38b2038c325077a04e4095868b058609bc23380b90841017600a805d12a6018e3f384a480c3161404b4031826600c202ec03f114a235400288ff008a005432280690ae223ac04b829f021a21ac48780630252010c65b8abf101e20644b28831106e26040af85cf00ba1e6403080e109861692021c571046e060201fc8d5000a23fc00a80ab02da0cf401f895300d61f9c1e1802707fa100448e8389052e18cc46c403f802a011446a800511fe00fc48e817f0086251c33f901d035223ac0868e3904ae14040c54043867a05b413d872d1a3a10141c58070807f235400288ff008a00540db88eb10d22354475886b021a1624298833d02da02ac0f48043196e176c2178033101e387c41f8825075200fa021c25702da08dc2ed821d0cd603dc08c84f90075005600a8074802f2044406883f015d005649b88d5002a005c021835b008a1a5447588bf00fe229414f81cf20d600140aa8baf07520bcc04980ad12a601ac2e2817f172e1e7448e871306e602f406c84cd0992251c62a80cf121d02f66e588110d4e0eea056c1cf05e60244049906b166e0ed45d3881505222c9c05684c68087010c49b40af834a1c043fd4043808601ac2e288d5002a005c1ad80450d2a23ac452829f02fe2eec5868b9720b224743898777017a03044a38dcb02c2390c26484cd0ac211c40c980af05a90306353834b0181010e46a893712a601fc00a801706b62eec02288eb021a393c14f813f1766251c4b28129130217643cc84c91d0e010a094c37f0f36093411e40438976176479687990e26132421d864d005e1844076817a802f005400b88d50086071c022807f00be0ae43448aca8087005c02188d5002a04a43bc83251d4e017c1e4812b185e3d92021c045002e1de403589370b8a4164738805e802f235400b8015038e01146188953117e109c4a3868912a638ec8114017802a005c18c88a4802f254c02282ed002a24dc002817311fe0ef43bd812b223a08b4161868b08ce063c63b8364802b01d449b8015035223540558043002e23ac45f829f039e41ac5d782f3011e04ec03585c501561ddc013891d0aee29c42b484590c2230bc365864f0c9a099c2778b148087254c49b88d5002e23ac45f829f039e41ac0aa8baf076e0ed459b8b1512ca010c4c041a99b0e)))) (q (q (ReplayFast.packedGroup 6 0x372c03784c9099a315445f407f80062aac53e8177011206cc1ec906280330024000806b003200fc49b869500d6014e2e289df049e23fc6698029123a23ac2928539054e273c14d402980060c7413840198012000403584a300fe00c2004c00100d623fc014808d0012243c49b800100d617140b886e1172e277c12787b3128223ac33b84f1054e14b4051845d176a0064287402991fe00fc60386e1126e171466989df123a093c2928d750a721334404880d10ce07d402982ad0c6e0d342048ea08013000449b808d00d617144ef817106e6000c03587770ae602d4255876f17fe125416880a90662153c0df844700520022046c93700ce01ac01c8b96809301d4055800100d6009c01a80ab012a000c000804906660232024c0030092001a04ac001012301ac013c0271239023600180810aee3e247c181fb0b7e137c0b88e0b1e62049a024c593000500060008074808b1a24024401d800615c46f1835d003a00c404440018002254a00ac003063a005412b80990ef60ac40dc83b9031a3f4c71480871a9a08e413580f0803b113401686890e560274009c003142a08cc360400d804a2392000c8ff002600340228001212a187447582a71a7a31fc04a891d1032024402940018006000447f8013001a023418e80511afa007475c804902060ea41f1401d80060c740288d7d0d2a1b8400e890f123a0d0c6688d771c220dec6e5401d80061a24028831d0ef615e40b789bd003a06f483c843f031e159424581870952196c32e8ce322090146001856d00a20572046c0c901360ea403d83af212a1854472407b80060ac43bd831d018a0a3401682fd174627e40538e291c0606e4707400d802623fc000800d0c8a01ec475807780060c7400a8d7d00ee0e6c555810280ef000c00a831d1afa02643bd82b104ae0a3411c80b71d720ea417f80a51d2a0a04078400d8006004c47f8001019202c484a8611123a020c85b8689016600ac014839b001a02343898ee50426373c73a801d00ee02bc214408d82421e62006c003001a06cc0978dcf011a021c1694077800600ac344897500523b9410982351b9e01dc0c8876f205a01642ad856308f24212059cd1d0166025c06180e903b102ce0018d1d019e112413280b2819f000c01780e901f2150c1698475090240d2041c00301920ccc00390f3010600a41cd807d02d23e843ca4083810602de68e80968107020c3898ab7126d02c6001877b063a02c46be80c5051a02dc05980c31d72407484d83a90c220bf46428564818b000c18e82b100520e6c7cb8aab0f2902de001831d0ef60ac414680b31d720ea417f80dd014a0a040c740b3805a1a2468e82091dc902c60018189009102be818891f089d025e001802d0d12082484c8ee504fa00341328a8901ed020e00189b7005e03a40dd8003078e0baa009c0030002004c04185711bc63794016828d0062000c04b808906ba066a018c003089629940188112812f01bc85b40838002048c023c00305620c74614828d008e01fc0448a85020501fe0018a6509c60e8a023c003078a0ee2012c067012d004e00080350066004c2b8825700fe011a009c001006600d429888ff0d2a00940448083016202bc00989368107000c158877b063a30a4542828d037a369415e8cc90502156463b4025804a43cc037c003066206e416580831a3a121a012c003066206e4165878b05623f4c24982bd1f760d12009c0671bde334c5d88e4f12ca2054417881d104220ec42e815b109602cc009824700de072c05b802506f6101c325879c816f019c0d381f081671bac4578135054e0ebc7488357048a059a057c8b317ca237a04fc24f025a027a045c003016e05da024ce4b0005011e11b81d8806b000c1998577149100ce001844b14ca044c04780319c4a0962000c0350062000406d80f301ce00cc08a811d0cee191415387670a4a01ea01ac0310092191401a894511f6239c023807b875e0a9c03d8b10806b00d44a9407b9a7a279403d40358092191401880010cee393443d88ff011602bc1a780348163238c44a40af91c23c7415383ce813f019c6bb83db1ae901ee6b28100806301d44a089530cee01ec32280011ac600c447f808b002a22fc48e88a50132243c0098431137611b46cb819705690266001877b0af226f483c80b08063000c6b18677063a01ec322877b056200040ed818d0b9223fc0458031003e0264603891d00f2243c4dd8193042e0a6420283171fa5026633b91190f321e6c28a837d021210ac4048309082d01ee03a804992a6000447f8937123a2adc6698bb11c9e37bc4b2804181ae2502000c0750132031400088f1120a25144628c05054e19dc0e780b31322027c1798add0ece0eb427a841100920a4440c80410ff500060628099000201ec02388fe80f7000c2b8823704ae15342a5842311fe02bc03d8317197a084c16980fd05a22e0480581af04521a4467440c592a6000403f88ff0116250203fc571046e01fc2a64099813201d205ec003036a06ac77484ac8133254c05e88ff0132011e022808b196e239c60082a7075e3a440238abf086502f6000809900060c7c2b889bd0ef60ac40c68d8d0b9200ec2fb80fb0aca14642339017093502660008571046e153447f807f12a615c411b854b08460264057cc0718e6309434f8e3c8133000c11b825700f6) (ReplayFast.packedGroup 6 0xa006c3310005002e12b80f6800f000c00082b3070e0ccc0038f7103d61234172802b05f2003403589fd0786002c12f81630a91003603a800306660004159838705ca016c787800d1aea2472006c003066600041598387000e0b940f582f91ee200340b68239043a09bc70e891500750036001833300020acc1c3800705ca07ac17c8f710502123401682e31456110c21080c90f2a394c0b1833a800f00040068013000e01d2009c00306660e1c03589fd0786097c734897705d60fe403e816306e9001e4a08003001a000400d8219000e3c3c48e890f0026177c71b88bf11d610c40e7867713b62904155845b0339006e001800d00023c3c064801b000e24744878941126e1754009401b80060ccc1c383bd07f625dc0a6400d80ea000c0008f0f0156024400180011e1e02ac013800300ce08040008f0f123a0d1c0068c0702e240142ef85dd1aaa092c3528940801b000c1008001001a01e40018333070e15f412b804b036a0a6419b8dbd042e02ec2b4400d800600041a38f0f040200343708953123a24dc2ea8ab70cce361c3ce801991d6005603385d50ff200041a3810b021a2052009c79d0f32093c00083470e3e10c4031400d80ce05c40f08fb30b6204447bb867922322ae46aa40018002003400d8001001a005459a400d800200340098daa801b01d4006806b003202ac0134019802600046d580030102003400083070aee3e247c1809509be373c4db811b082a03d40b48023029207fc1e583f88027000c0068001060e0ac4522801500263b7403a80670006003415888930ef20f240468c2f1eca00e4009806b00321f9c10380208033014c0b8401380060034000830707920ac46148d8d00320ee429a80130f1615141a2402196f21cca00cc003001a0ac41bc81c51126015c6178c731b8a1c1200ac0031cca003601a8001002a0034613801900420294051808b00ed00860018001060e005400c8035001a309c6be80c900060314146807b037a338c3458a60801b000c00a8037000e0084000888b006a0c1c0248089001a000c0b680f9150a1a242be802313163474758400d802a00dc00080a7111623fc01a801901360034041891c806f00d400a8001060e254c00182b110ee3a0c050888103620c841d480d51452128201ac0150002006c00180350c8a006400a800111fe247402883e9014e23ac4878311008100d600a8001003623fc00a8001006a029c05c8952806b000c4a98001060e0ac443b83a90f76184400184e51281006600a80010032006e452831b117d006601a8003002a00041838019004202042bb8f891f06034c2df8cbd09be02844db8e0b014e006c07a889702e100662f18002802b000400a8dab0002006400a8037060e011c85d4049a03a3772023c0030afa06e4107816d008e00b439586c109b2137c22181470cd60b342e4822f00e5011e00181b9136e39d475a8dbd1b9e347401781ad04063adc5a583dc806f000c01b8015003219140f4800111fe23ac6d5891d0402243c03a804192a6019c0248b11075e33446f789411ace19dc6b1813d017e061201bc015003200046d583990005005602080370032005404580748083000c01b8aab136e0e6c00c80610ae2004a01bc01911fe0144020800305621dec0c685c9011a00dc1438075123a254c273890f0092011c0b88eb9200a17740ee40498b962dea023c003086e08d41298239009203ba020c0030002006402882b1060e30a46c6802d0bee027403c801f02a215c41fb400d87420c4c0064019800200640208daa8027000c1dc878b089a0d8c0094041800601c455589b7077206e400c8041056203244a98001060e1dec0c6808d006e402c02380c300f638a41d48a2c808f023402382bd044a09f407840718032010447f8003003e01e40a88953126e0164158877b031a023413e80710186026409b4071812601d2020c003056200644a98001060e010455585350da606e409889b71c522f647dd887c8083000c4a9893700b223fc5d882b10ef6063404684e700e224746f7896500ea334c0208ab680b3009403a4019800601644a980ad216e00640928d1c8033000c1008059015a0a3c4a98075003242dc84a861103720004183820f0d8240c405780971e4603bc8058d58815f254c38490b6815b0164055895311fe24dc47583af0f7627ec30c861b015a2474149894080b3000c158895300020c1c3bd888110ee028415d83a90f7618442b7846700ea0be400c83b900b1029e072831102390296072831b022d028e462831b1155026e45c831111c902661168b70812b000c2bb8d8d1c0e137c7c1405980060ac43bd818d04fa023474180a1057607142b7845908ce142417c80590322046c01681ed012a31cc3644095865a0c5a046c0030ef62e2c0ab408b923a35dc1b9808a80ff1c6c4a3406f8006150c12c81750aa1018e033879d07b61502029c5cb03290126043811a80530f44001401992a600260128936800301d4000800900920064014806b11fe24744758525054e037c24240198002002400c8049000201ac4a088ff123a031c47540498002018c004401980061f9c18e83c901d6081c1fd83732009002603a8937000201ac00c803f00121a540294019926e002400c800100d62e5c38989df06e601fc12780490d2a23fc48788eb114a334c15380c1128e)) (q (ReplayFast.packedGroup 5 0x3400380010022017c613879b00d61e642e885cf068e00ac03388bb11ce073c124401380020d1c0c189228023000400c800d00260044015cc73180e00041a387990f364464468811100cd006600c802b004b009448e402b92a6006400680070002004c015857111d622940618cb7021a2504400886512ca19dc0539119117e0a4406b81cf0ba229040f9879d08be0414295840f0b4d00ae49b805912a500660068049123a000437080270046010c0e685bf0f3a1e6438980190056012a00cc0070f32254c0008023114a032449b814b02b20062024c001004e008c0218049010a073438982b7005e00ae02e822b1c3a02fc74f401f8046024c1e0804c8027008c0a68e690129003600f80130002001c0138023001a0234043802a804b172c01287988027007c48e801318e6301c00083470f32177c2ee879b00ce44641218945127e31c43784013803e24740098e11009300040218d810399010e1df82310135004e00f891d0026009629285cb00020d1c04f879c802700043898013004a1b8400f891d000e254c45288eb0096010a009c02300260a643e84043926e04840ac80150f390096006806c803f022c6398025000e00040138023001a028403e80970092064c05b80690f3201ec2df808f050202c41b6801f00f2010c07b804f0f9209f2034c0970ef60ef403481f70155022e01280010f3216fc3cd8373004e0034050807d012e012405c808b016202a42a384a90aae1082053c7990b7e310203dc7990b7e02c42b886a1019901a601183bd00d2029a012cc07004a00040138acb0eee1a3c34880af009301ec05640258182254c0008027004a003404b8049126e15c405e40c38c3e043a060cc070e2600040138023001a028403e807b015a02e415e80b7090637a413c8441182d018e15e82b700c6008401740bf8d220dba001c2d9000502ee2558002807b00f400140b9892a000a05bc49b000502d60f28002815302a4001404f809e000a059c1e7000502c61fb8002815f1f7c00140ad8a36000a055c2fd0005029e26e8002814b050c00140a382a6000a050c14f0005027614680028137097c001409982ee000a04bc0e30005025653e80028127059400140918f16000a046c9fd0005022e83180028107378c0014081942a000a03ecd8d000501ee739800280ef1b9c001406780ce3552039cdf7000501c6816800280c7307400140619afa000a02dc0671e35015e1c8800280a337d400140499852000a023cb83000501064fc800280770c74001403992da000a01bc2e3000500d6174800280570b9400140278566000a011c387000500860dd8002803706cc0014013836a) (q (ReplayFast.packedGroup 4 0xf0c04d8977000a02340118027068e028c565877707021a340598091001e154401a8073005e16fc02a84bb0f321e747768937049e184459d8066800b0f0c0468023004e1a245c680b5000a00f479887c302823c32002c689004e008c5c680b51a3a38ac03b400380ea254c001800d00020d1c75c83a9008e001400c8009123a35dc708801100fe016a004c00d0002000c75c8047075200141578937004e0d1c2b88049010608fc0168021006201c4044809101021c4c3cc879b0ba2173c03340058002001c0118047013600e44bb80ed000a005c043802900e60b3c202802f0502002a002c0c914b1000e4a98003004a003400080470006007400440038006004c00680010dc2010c00281cd0b7e1e643ce893711d6199c00a40138002010c48e8001039a16fc3cc8713001a001c019808500c626cc0374003801a000c29880070002008c023803b00ae026403082f68007254c00680451d720ea4022877b000e00040138023008e00ec02b8099008202ac01b8013005602741aa80911ea6006c052800301920512024c57101060d52015c02d0042014200cc00700020d1c455817d114500462928064801b01d400c8011001a00040038027004602341e1808700ba2e34056400d801a0004008802700460f0c5c6805d037e1ddc05d4019980e) (ReplayFast.packedGroup 2 0x19601d40008003070200240008003000a01ac0038347007e014c48e88a500fe1e74292872500b5002600680050002011c00183c3013625dc011804300121f9c12d4009800601ac006868900020f0c01f8713007a3cc4051801e800b003400080470006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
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
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h51 h52 h56 h58 h59 h61 h64 h96 h105 h107 h115 h120 h122 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3328,(R u1 Z15 1),(R u1 Z15 1)⟩,Z990,(R u96 Z1638 96),Z2372⟩,⟨⟨Z463,Z3813,Z463,Z463⟩,(R u71 Z1148 71),Z1839,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u6 Z635 6),Z4087,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1372,(R u71 Z1997 71),Z2738⟩,⟨(R u65 Z824 65),Z1500,(R u107 Z2258 107),Z3087⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3413,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1028 u5 5),(R Z1687 u105 105),(R Z2404 u43 43)⟩,⟨⟨(R u107 Z510 107),Z4025,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u57 Z1223 57),Z1879,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z674 70),Z4121,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1404,(R (R Z2061 u72 72) u120 120),Z2771⟩,⟨Z863,(R u96 Z1523 96),(R (R Z2297 u61 61) u173 173),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3501,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1063 6),Z1724,(R u107 Z2427 107)⟩,⟨⟨Z558,Z4045,Z558,Z558⟩,(R u121 Z1261 121),(R u6 Z1914 6),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z714 71),(R (R Z4149 u56 56) u120 120),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1420 96),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2805 u120 120)⟩,⟨(R Z895 u66 66),(R u96 Z1563 96),Z2330,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨Z431,Z3641,Z431,Z431⟩,(R u70 Z1102 70),Z1773,Z2473⟩,⟨⟨(R Z601 u5 5),Z4066,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1312,(R u70 Z1950 70),Z2700⟩,⟨(R u96 Z768 96),Z1465,(R u107 Z2215 107),(R u57 Z2926 57)⟩,⟨(R (R Z947 u67 67) u115 115),(R u96 Z1617 96),Z2351,(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3372,(R u65 Z31 65),(R u65 Z31 65)⟩,Z995,(R u1 Z1647 1),Z2378⟩,⟨⟨(R Z471 u66 66),Z3825,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u71 Z1155 71),Z1846,(R u121 Z2519 121)⟩,⟨⟨(R u6 Z644 6),Z4104,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1377,(R u71 Z2003 71),(R Z2747 u125 125)⟩,⟨(R u65 Z832 65),(R u96 Z1509 96),Z2262,Z3097⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3425,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1037,Z1698,Z2412⟩,⟨⟨(R Z521 u67 67),Z4030,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u57 Z1231 57),Z1884,Z2570⟩,⟨⟨Z682,Z4135,Z682,Z682⟩,(R u96 Z1408 96),(R u57 Z2074 57),Z2784⟩,⟨Z872,Z1534,(R (R Z2302 u61 61) u173 173),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3524,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1071 6),Z1731,Z2439⟩,⟨⟨Z566,Z4049,Z566,Z566⟩,Z1274,(R u6 Z1921 6),(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z723 71),Z4159,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1430,Z2161,(R u51 Z2819 51)⟩,⟨Z900,(R u96 Z1567 96),Z2334,Z3246⟩⟩,⟨⟨⟨Z440,Z3663,Z440,Z440⟩,(R u7 Z1116 7),(R (R Z1795 u67 67) u115 115),Z2482⟩,⟨⟨Z612,Z4072,Z612,Z612⟩,(R Z1320 u122 122),(R u7 Z1962 7),Z2707⟩,⟨(R u96 Z777 96),(R Z1476 u125 125),(R u107 (R Z2219 u105 105) 107),(R u121 Z2936 121)⟩,⟨Z951,(R u96 Z1623 96),Z2358,Z3302⟩⟩⟩,⟨⟨⟨⟨Z141,Z3378,Z141,Z141⟩,Z1000,(R u1 Z1655 1),Z2382⟩,⟨⟨Z477,Z4015,Z477,Z477⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),Z1850,(R u121 Z2532 121)⟩,⟨⟨(R u6 Z653 6),Z4111,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1384,Z2022,(R Z2752 u125 125)⟩,⟨Z840,Z1513,Z2266,(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3446,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1045,Z1707,Z2416⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4034,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u121 Z1246 121),Z1892,Z2577⟩,⟨⟨(R u7 Z694 7),Z4139,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1412 96),Z2117,Z2788⟩,⟨Z878,Z1549,Z2317,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3598,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1086 70),(R Z1742 u66 66),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z576,Z4056,Z576,Z576⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1935 70),Z2688⟩,⟨⟨(R u71 Z730 71),(R (R Z4163 u56 56) u120 120),(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1450 u61 61) u157 157),(R (R Z2168 u105 105) u122 122),(R u51 Z2824 51)⟩,⟨(R u51 Z913 51),Z1572,Z2339,Z3257⟩⟩,⟨⟨⟨Z448,Z3696,Z448,Z448⟩,(R u7 Z1126 7),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2486⟩,⟨⟨Z619,Z4076,Z619,Z619⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1973 7),(R (R Z2722 u61 61) u181 181)⟩,⟨Z792,(R Z1480 u125 125),(R u107 Z2250 107),(R u121 Z3026 121)⟩,⟨(R (R Z975 u52 52) u148 148),(R u96 Z1628 96),Z2362,(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3385,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1004,(R u65 Z1676 65),Z2390⟩,⟨⟨Z503,Z4020,Z503,Z503⟩,(R u96 Z1200 96),Z1866,Z2548⟩,⟨⟨(R u70 Z667 70),Z4116,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1391,Z2039,Z2760⟩,⟨Z854,(R u96 Z1518 96),Z2275,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3488,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1054 u69 69),(R Z1718 u2 2),(R u107 Z2421 107)⟩,⟨⟨Z554,Z4040,Z554,Z554⟩,(R u121 Z1255 121),(R Z1902 u69 69),Z2586⟩,⟨⟨(R u7 Z701 7),Z4144,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1416,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z2801 u120 120)⟩,⟨Z886,(R Z1555 u32 32),(R Z2326 u125 125),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3611,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u70 Z1095 70),Z1746,Z2467⟩,⟨⟨Z580,Z4061,Z580,Z580⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1944 70),(R (R Z2695 u115 115) u120 120)⟩,⟨⟨Z746,Z4167,Z746,Z746⟩,Z1455,(R u107 Z2205 107),(R (R Z2853 u115 115) u120 120)⟩,⟨Z926,Z1578,Z2343,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z454,Z3749,Z454,Z454⟩,(R u71 Z1139 71),Z1832,(R u57 Z2493 57)⟩,⟨⟨(R Z628 u69 69),Z4082,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1365,(R u71 Z1988 71),Z2729⟩,⟨(R u1 Z804 1),Z1488,(R u107 Z2254 107),(R u121 Z3038 121)⟩,⟨Z981,(R u96 Z1634 96),Z2367,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3351,(R u1 Z16 1),(R u1 Z16 1)⟩,Z991,(R u96 Z1639 96),Z2374⟩,⟨⟨Z466,Z3816,Z466,Z466⟩,(R u71 Z1150 71),Z1841,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u6 Z638 6),Z4088,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1373,(R u71 Z1999 71),Z2739⟩,⟨(R u65 Z826 65),(R Z1502 u32 32),(R u107 Z2259 107),Z3088⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3415,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1032,Z1693,(R u107 Z2409 107)⟩,⟨⟨(R u107 Z513 107),Z4027,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u57 Z1225 57),Z1880,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z676 70),Z4122,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1405,(R (R Z2063 u72 72) u120 120),(R Z2776 u56 56)⟩,⟨(R Z866 u2 2),Z1525,(R (R Z2299 u61 61) u173 173),Z3198⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3517,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1065 6),Z1725,Z2432⟩,⟨⟨Z562,Z4046,Z562,Z562⟩,Z1263,(R u6 Z1915 6),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z717 71),Z4151,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,Z2154,Z2806⟩,⟨(R Z896 u66 66),(R u96 Z1564 96),Z2331,Z3242⟩⟩,⟨⟨⟨Z433,Z3645,Z433,Z433⟩,(R u70 Z1103 70),(R u107 Z1774 107),Z2475⟩,⟨⟨(R Z602 u5 5),Z4068,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1317 u122 122),(R u70 Z1951 70),Z2703⟩,⟨(R u96 Z771 96),Z1466,(R u107 Z2216 107),(R u57 Z2927 57)⟩,⟨(R (R Z948 u67 67) u115 115),(R u96 Z1619 96),Z2353,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3373,(R u65 Z32 65),(R u65 Z32 65)⟩,Z996,(R u1 Z1649 1),Z2379⟩,⟨⟨(R Z472 u66 66),Z3854,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u71 Z1156 71),Z1847,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z647 6),Z4105,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1378,(R u71 Z2004 71),(R Z2748 u125 125)⟩,⟨(R u65 Z834 65),(R u96 Z1510 96),Z2263,Z3098⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3427,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1039,Z1701,(R u107 Z2413 107)⟩,⟨⟨Z527,Z4031,Z527,Z527⟩,(R u57 Z1232 57),Z1886,Z2571⟩,⟨⟨Z686,(R (R Z4136 u56 56) u120 120),Z686,Z686⟩,Z1409,(R u57 Z2081 57),Z2785⟩,⟨Z873,Z1545,Z2304,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z391 u137 137),Z3545,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1074 6),Z1733,Z2450⟩,⟨⟨Z567,Z4052,Z567,Z567⟩,Z1275,(R u6 Z1923 6),(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z726 71),Z4160,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1431,(R (R Z2164 u105 105) u122 122),Z2820⟩,⟨(R u51 Z902 51),(R u96 Z1569 96),Z2335,Z3247⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3665,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1120 7),Z1799,Z2483⟩,⟨⟨Z613,(R (R Z4073 u56 56) u120 120),Z613,Z613⟩,(R Z1321 u122 122),(R u7 Z1965 7),Z2712⟩,⟨(R u96 Z781 96),(R Z1477 u125 125),(R u107 (R Z2220 u105 105) 107),(R u121 Z2938 121)⟩,⟨Z954,(R u96 Z1625 96),Z2359,(R u96 Z3303 96)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3380,Z161,Z161⟩,Z1001,(R u1 Z1656 1),Z2384⟩,⟨⟨Z480,Z4016,Z480,Z480⟩,Z1190,Z1851,(R Z2537 u115 115)⟩,⟨⟨(R Z656 u142 142),Z4112,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1385,(R (R Z2034 u8 8) u56 56),Z2753⟩,⟨Z845,Z1514,Z2267,(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3469,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1048,Z1710,Z2418⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4036,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u121 Z1249 121),Z1895,Z2579⟩,⟨⟨(R u7 Z695 7),Z4140,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1413 96),Z2122,Z2796⟩,⟨Z880,Z1550,(R (R Z2323 u105 105) u125 125),Z3211⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3602,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1089 70),(R Z1743 u66 66),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z577,Z4058,Z577,Z577⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1938 70),Z2689⟩,⟨⟨(R u71 Z732 71),(R (R Z4164 u56 56) u120 120),(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1451 u61 61) u157 157),(R u107 Z2202 107),(R Z2830 u56 56)⟩,⟨(R u51 Z916 51),Z1573,Z2340,(R Z3258 u125 125)⟩⟩,⟨⟨⟨Z450,Z3697,Z450,Z450⟩,(R u7 Z1127 7),Z1827,Z2487⟩,⟨⟨Z622,Z4078,Z622,Z622⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1976 7),(R (R Z2725 u61 61) u181 181)⟩,⟨(R u1 Z795 1),Z1481,(R u107 Z2251 107),(R u121 (R u107 Z3028 107) 121)⟩,⟨(R (R Z976 u52 52) u148 148),(R u96 Z1629 96),Z2363,Z3317⟩⟩⟩,⟨⟨⟨⟨Z187,Z3386,Z187,Z187⟩,Z1022,(R u65 Z1679 65),Z2392⟩,⟨⟨(R u107 Z504 107),Z4021,(R u107 Z504 107),(R u107 Z504 107)⟩,(R (R Z1212 u72 72) u120 120),Z1869,Z2551⟩,⟨⟨(R u70 Z668 70),Z4118,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1395,Z2042,Z2761⟩,⟨Z856,(R u96 Z1519 96),Z2276,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3489,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1055 u69 69),Z1720,Z2422⟩,⟨⟨Z555,Z4041,Z555,Z555⟩,(R u121 Z1257 121),Z1905,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z703 7),Z4145,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1417,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z2802 u120 120)⟩,⟨Z889,(R Z1558 u32 32),(R (R Z2327 u105 105) u125 125),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z421,Z3613,Z421,Z421⟩,(R u70 Z1097 70),(R u51 Z1749 51),Z2468⟩,⟨⟨Z590,Z4062,Z590,Z590⟩,Z1297,(R u70 Z1946 70),(R (R Z2696 u115 115) u120 120)⟩,⟨Z752,Z1457,(R u107 Z2206 107),(R (R Z2854 u115 115) u120 120)⟩,⟨Z929,Z1579,Z2345,(R Z3263 u125 125)⟩⟩,⟨⟨⟨Z457,Z3754,Z457,Z457⟩,(R u71 Z1142 71),Z1833,(R u57 Z2496 57)⟩,⟨⟨(R Z630 u69 69),Z4083,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1369,(R u71 Z1991 71),Z2730⟩,⟨(R u1 Z808 1),Z1490,(R u107 Z2255 107),(R u121 (R u107 Z3041 107) 121)⟩,⟨Z982,(R u96 Z1635 96),Z2368,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3352,(R u1 Z17 1),(R u1 Z17 1)⟩,Z992,Z1640,Z2376⟩,⟨⟨(R Z468 u66 66),Z3817,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u71 Z1152 71),Z1842,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z641 6),Z4089,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1374,(R u71 Z2000 71),Z2742⟩,⟨(R u65 Z828 65),(R Z1505 u32 32),Z2260,Z3095⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3417,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1034,Z1695,Z2410⟩,⟨⟨(R u107 Z516 107),(R (R Z4028 u56 56) u120 120),(R u107 Z516 107),(R u107 Z516 107)⟩,(R u57 Z1226 57),Z1881,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z677 70),Z4132,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1406 96),(R u57 Z2070 57),(R Z2777 u56 56)⟩,⟨(R Z868 u2 2),Z1526,(R (R Z2300 u61 61) u173 173),Z3200⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3519,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1067 6),Z1727,Z2435⟩,⟨⟨Z563,Z4047,Z563,Z563⟩,Z1269,(R u6 Z1918 6),(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z720 71),Z4152,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1425,Z2156,(R u51 Z2817 51)⟩,⟨Z898,(R u96 Z1565 96),Z2332,Z3243⟩⟩,⟨⟨⟨Z434,Z3651,Z434,Z434⟩,Z1105,(R u107 Z1777 107),Z2476⟩,⟨⟨Z609,Z4069,Z609,Z609⟩,(R Z1318 u122 122),Z1952,Z2704⟩,⟨Z772,Z1468,(R u107 (R Z2217 u105 105) 107),(R u57 Z2928 57)⟩,⟨(R (R Z949 u67 67) u115 115),(R u96 Z1620 96),Z2356,(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3375,(R u65 Z33 65),(R u65 Z33 65)⟩,Z998,(R u1 Z1650 1),Z2380⟩,⟨⟨(R Z473 u66 66),Z3866,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1158,Z1848,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z650 6),Z4108,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1379,Z2005,(R Z2750 u125 125)⟩,⟨(R u65 Z835 65),(R u96 Z1511 96),Z2264,(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3441,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1041,Z1704,(R u107 Z2414 107)⟩,⟨⟨Z532,Z4032,Z532,Z532⟩,(R u57 Z1234 57),Z1889,Z2573⟩,⟨⟨(R u7 Z688 7),Z4137,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1410,(R u57 Z2083 57),Z2786⟩,⟨Z875,Z1546,Z2306,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3546,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1076 6),Z1736,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z568,Z4054,Z568,Z568⟩,Z1277,(R u6 Z1924 6),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R u71 Z727 71),Z4161,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1434,(R (R Z2166 u105 105) u122 122),Z2821⟩,⟨(R u51 Z905 51),(R u96 Z1570 96),Z2336,Z3255⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3670,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1122 7),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2484⟩,⟨⟨Z616,Z4074,Z616,Z616⟩,Z1322,(R u7 Z1967 7),Z2713⟩,⟨(R u96 Z784 96),(R Z1478 u125 125),(R u107 Z2221 107),(R u121 Z2943 121)⟩,⟨(R Z972 u148 148),(R u96 Z1626 96),Z2360,(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3382,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1002,(R u65 Z1670 65),Z2385⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z4017,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u96 Z1191 96),Z1852,Z2541⟩,⟨⟨(R u70 Z661 70),Z4114,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1389,(R (R Z2035 u8 8) u56 56),Z2758⟩,⟨Z847,Z1516,Z2268,Z3103⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3470,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1051 u69 69),(R Z1715 u2 2),(R u107 Z2419 107)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4037,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u121 Z1251 121),(R Z1900 u69 69),Z2580⟩,⟨⟨(R u7 Z697 7),Z4142,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1414 96),Z2124,Z2797⟩,⟨Z882,Z1552,(R Z2324 u105 105),Z3231⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3603,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1091 70),(R Z1744 u66 66),Z2463⟩,⟨⟨Z578,(R (R Z4059 u56 56) u120 120),Z578,Z578⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1940 70),Z2693⟩,⟨⟨Z735,Z4165,Z735,Z735⟩,(R (R Z1453 u61 61) u157 157),(R u107 Z2203 107),Z2846⟩,⟨(R Z919 u3 3),Z1575,Z2341,(R Z3259 u125 125)⟩⟩,⟨⟨⟨Z451,Z3701,Z451,Z451⟩,(R u7 Z1129 7),Z1828,Z2488⟩,⟨⟨Z625,Z4079,Z625,Z625⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1977 7),(R (R Z2726 u61 61) u181 181)⟩,⟨(R u1 Z798 1),Z1486,(R u107 Z2252 107),(R u121 Z3029 121)⟩,⟨(R (R Z977 u52 52) u148 148),(R u96 Z1632 96),Z2365,Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3388,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1025 u5 5),(R u65 Z1682 65),Z2396⟩,⟨⟨Z506,Z4023,Z506,Z506⟩,Z1216,(R Z1874 u5 5),Z2560⟩,⟨⟨(R u70 Z670 70),(R (R Z4119 u56 56) u120 120),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1402 96),Z2048,Z2762⟩,⟨Z858,(R u96 Z1520 96),Z2280,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z368,Z3491,Z368,Z368⟩,(R Z1056 u69 69),Z1721,Z2424⟩,⟨⟨Z556,Z4043,Z556,Z556⟩,(R u121 Z1258 121),(R u6 Z1909 6),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z704 7),Z4146,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1418 96),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z2803 u120 120)⟩,⟨(R Z892 u66 66),(R u96 Z1561 96),(R (R Z2328 u105 105) u125 125),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z424,Z3633,Z424,Z424⟩,(R u70 Z1099 70),(R u51 Z1752 51),Z2469⟩,⟨⟨Z596,Z4063,Z596,Z596⟩,Z1303,(R u70 Z1947 70),(R Z2697 u115 115)⟩,⟨(R (R Z760 u8 8) u32 32),Z1460,(R u107 Z2213 107),(R (R Z2855 u115 115) u120 120)⟩,⟨Z935,Z1586,Z2346,Z3291⟩⟩,⟨⟨⟨Z459,Z3756,Z459,Z459⟩,(R u71 Z1144 71),Z1835,(R u57 Z2497 57)⟩,⟨⟨(R Z632 u69 69),Z4085,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1370,(R u71 Z1993 71),Z2733⟩,⟨(R Z814 u145 145),Z1491,(R u107 Z2256 107),Z3052⟩,⟨Z986,(R u96 Z1636 96),Z2369,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3353,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z993,(R u1 Z1644 1),Z2377⟩,⟨⟨(R Z469 u66 66),Z3823,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u71 Z1153 71),Z1845,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z642 6),Z4102,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1375,(R u71 Z2002 71),Z2745⟩,⟨(R u65 Z830 65),(R u96 Z1508 96),Z2261,Z3096⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3424,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1035,Z1696,Z2411⟩,⟨⟨(R u107 Z519 107),Z4029,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u57 Z1229 57),Z1883,Z2568⟩,⟨⟨(R u70 Z679 70),Z4133,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1407 96),(R u57 Z2072 57),(R Z2779 u56 56)⟩,⟨(R Z870 u2 2),Z1532,(R (R Z2301 u61 61) u173 173),Z3204⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3521,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1069 6),Z1730,Z2437⟩,⟨⟨Z564,Z4048,Z564,Z564⟩,Z1272,(R u6 Z1920 6),(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z721 71),(R (R Z4158 u56 56) u120 120),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,Z2158,(R u51 Z2818 51)⟩,⟨Z899,(R u96 Z1566 96),Z2333,Z3245⟩⟩,⟨⟨⟨Z437,Z3661,Z437,Z437⟩,Z1110,(R u107 Z1783 107),Z2477⟩,⟨⟨Z610,Z4070,Z610,Z610⟩,(R Z1319 u122 122),Z1958,Z2706⟩,⟨(R u96 Z775 96),Z1471,(R u107 (R Z2218 u105 105) 107),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R (R Z950 u67 67) u115 115),(R u96 Z1622 96),Z2357,(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3376,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z999,(R u1 Z1653 1),Z2381⟩,⟨⟨Z474,Z3868,Z474,Z474⟩,Z1163,Z1849,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z651 6),(R (R Z4109 u56 56) u120 120),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1383,Z2016,(R Z2751 u125 125)⟩,⟨(R u65 Z837 65),Z1512,Z2265,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3443,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1043,Z1705,(R u107 Z2415 107)⟩,⟨⟨Z538,Z4033,Z538,Z538⟩,(R u57 Z1235 57),Z1890,Z2574⟩,⟨⟨(R u7 Z691 7),Z4138,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1411,(R Z2086 u43 43),Z2787⟩,⟨Z876,Z1547,Z2311,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3550,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1077 6),(R Z1741 u66 66),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z574,Z4055,Z574,Z574⟩,Z1283,(R u6 Z1925 6),Z2687⟩,⟨⟨(R u71 Z729 71),(R (R Z4162 u56 56) u120 120),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1440,(R (R Z2167 u105 105) u122 122),(R u51 Z2823 51)⟩,⟨(R u51 Z907 51),Z1571,Z2337,Z3256⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3689,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u7 Z1124 7),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2485⟩,⟨⟨Z618,Z4075,Z618,Z618⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1968 7),(R (R Z2721 u61 61) u181 181)⟩,⟨(R Z787 u72 72),(R Z1479 u125 125),(R u107 (R Z2222 u105 105) 107),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨(R (R Z973 u52 52) u148 148),(R u96 Z1627 96),Z2361,(R u96 Z3309 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3384,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1003,(R u65 Z1673 65),Z2386⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z4018,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,(R u96 Z1194 96),Z1860,Z2547⟩,⟨⟨(R u70 Z664 70),Z4115,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1390,Z2038,Z2759⟩,⟨Z849,Z1517,Z2269,Z3158⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3472,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1053 u69 69),(R Z1716 u2 2),(R u107 Z2420 107)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4039,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u121 Z1252 121),(R Z1901 u69 69),Z2583⟩,⟨⟨(R u7 Z700 7),(R (R Z4143 u56 56) u120 120),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1415,Z2126,(R Z2800 u120 120)⟩,⟨Z884,Z1553,(R (R Z2325 u105 105) u125 125),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3610,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1093 70),(R Z1745 u66 66),Z2464⟩,⟨⟨Z579,Z4060,Z579,Z579⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1941 70),(R (R Z2694 u115 115) u120 120)⟩,⟨⟨Z739,Z4166,Z739,Z739⟩,(R (R Z1454 u61 61) u157 157),(R u107 Z2204 107),Z2847⟩,⟨Z925,Z1576,Z2342,(R Z3260 u125 125)⟩⟩,⟨⟨⟨Z453,Z3746,Z453,Z453⟩,(R u7 Z1130 7),Z1831,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R Z627 u69 69),Z4081,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1978 7),Z2727⟩,⟨(R u1 Z802 1),Z1487,(R u107 Z2253 107),(R u121 (R u107 Z3037 107) 121)⟩,⟨Z978,(R u96 Z1633 96),Z2366,Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3390,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1027 u5 5),(R u65 Z1685 65),Z2398⟩,⟨⟨(R u107 Z507 107),Z4024,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u57 Z1220 57),(R Z1875 u5 5),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z673 70),Z4120,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1403,(R (R Z2060 u72 72) u120 120),Z2770⟩,⟨Z860,(R u96 Z1522 96),Z2283,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3495,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1057,Z1722,(R u107 Z2425 107)⟩,⟨⟨Z557,(R (R Z4044 u56 56) u120 120),Z557,Z557⟩,(R u121 Z1260 121),(R u6 Z1912 6),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z706 7),Z4148,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1419 96),(R (R Z2142 u58 58) u170 170),Z2804⟩,⟨(R Z894 u66 66),(R u96 Z1562 96),Z2329,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z425,Z3635,Z425,Z425⟩,(R u70 Z1100 70),(R (R Z1768 u3 3) u43 43),Z2470⟩,⟨⟨Z599,Z4065,Z599,Z599⟩,Z1309,(R u70 Z1949 70),(R (R Z2698 u115 115) u120 120)⟩,⟨(R (R Z763 u8 8) u32 32),Z1462,(R u107 Z2214 107),(R (R Z2857 u115 115) u120 120)⟩,⟨(R Z945 u67 67),(R u96 Z1614 96),Z2348,Z3293⟩⟩,⟨⟨⟨Z460,Z3810,Z460,Z460⟩,(R u71 Z1146 71),Z1837,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z633,(R (R Z4086 u56 56) u120 120),Z633,Z633⟩,Z1371,(R u71 Z1994 71),Z2736⟩,⟨(R u65 Z821 65),Z1499,(R u107 Z2257 107),Z3083⟩,⟨Z989,(R u96 Z1637 96),Z2371,Z3327⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
