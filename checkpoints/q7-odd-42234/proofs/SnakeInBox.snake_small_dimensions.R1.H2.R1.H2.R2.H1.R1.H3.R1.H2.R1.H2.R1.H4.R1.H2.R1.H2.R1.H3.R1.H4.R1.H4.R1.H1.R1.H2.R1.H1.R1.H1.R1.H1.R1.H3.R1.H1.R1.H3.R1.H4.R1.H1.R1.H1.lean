import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227907) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 425991) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5033730115) (lf 69825364451407)) (node (node (lf 385055) (lf 3457321) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 139648178307096) (lf 129205167038635) (lf 129205167038635)) (lf 8486466157489704943750) (lf 61029808136231)) (node (node (lf 87421443301523) (lf 3342673) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187619) (lf 126459138850916) (lf 3557187619) (lf 3557187619)) (lf 1695823) (lf 1071986469458493610)) (node (node (lf 846764701413228692) (lf 3408249) (lf 846764701413228692) (lf 846764701413228692)) (lf 103916399648939) (lf 122609976533143) (lf 17248919785))) (node (node (node (lf 873787397950718084) (lf 3178765) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96218610196643) (lf 15704342535) (lf 96218610196643) (lf 96218610196643)) (lf 55530505150531) (lf 778321)) (node (node (lf 270353) (lf 3375413) (lf 270353) (lf 270353)) (node (lf 7315267629) (lf 14362001460) (lf 7315267629) (lf 7315267629)) (lf 128107668906183) (lf 1044962122311188646)) (node (node (lf 10330428896601853558792) (lf 3539287) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 33538661720085) (lf 14966972619) (lf 15906726093)) (node (node (lf 14966595743) (lf 3383707) (lf 14966595743) (lf 14966595743)) (lf 8389107771) (lf 1117012018962530504) (lf 1851570))) (node (node (node (lf 1237127) (lf 3227925) (lf 1237127) (lf 1237127)) (node (lf 31339370061861) (lf 13422362641) (lf 31339370061861) (lf 31339370061861)) (lf 125908377215173) (lf 15504023779)) (node (node (lf 10134659219) (lf 3375425) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 138550948364346) (lf 1433647) (lf 1433647)) (lf 58829979639883) (lf 136904835899593)) (node (node (lf 50031738740763) (lf 3424613) (lf 50031738740763) (lf 50031738740763)) (lf 104465954128038) (lf 5704933395) (lf 61030076833871)) (node (node (lf 88521290514576) (lf 11275378728) (lf 88521290514576) (lf 88521290514576)) (lf 138551150198940) (lf 14899962010) (lf 1153058409375531192))) (node (node (node (lf 630829) (lf 3277083) (lf 630829) (lf 630829)) (node (lf 8560118005452542083208) (lf 16912449553) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 98530627489893313900199942) (lf 13134568224772871192612)) (node (node (lf 83417800140907063963435012) (lf 3227975) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 136353669906516) (lf 12819226795) (lf 12819226795)) (lf 1679437) (lf 13355938164705535475754)) (node (node (lf 981871590655615122) (lf 3195245) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416524441) (lf 14497259668) (lf 17114718383)) (node (node (lf 11476983971) (lf 15436128358) (lf 11476983971) (lf 11476983971)) (lf 17114325167) (lf 8389304397) (lf 141304358887647)))) (node (node (node (node (lf 548883) (lf 3326211) (lf 548883) (lf 548883)) (node (lf 125905692598437) (lf 13422362631) (lf 125905692598437) (lf 125905692598437)) (lf 5570617411) (lf 122610245099727)) (node (node (lf 1302673) (lf 3195179) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 116559507521576) (lf 129205167022243) (lf 129205167022243)) (lf 44535120437257) (lf 1612345298024710182)) (node (node (lf 118208171548823) (lf 3277139) (lf 118208171548823) (lf 118208171548823)) (node (lf 11289668610479358230546) (lf 139653278580836) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 5302214727) (lf 68726792478821)) (node (node (lf 4228128799) (lf 3506553) (lf 4228128799) (lf 4228128799)) (lf 105015911276699) (lf 999917878962077846) (lf 17248886961))) (node (node (node (lf 303109) (lf 3293453) (lf 303109) (lf 303109)) (node (lf 127005338443943) (lf 16912449543) (lf 127005338443943) (lf 127005338443943)) (lf 55531042054213) (lf 193520355377184)) (node (node (lf 1319057) (lf 3506485) (lf 1319057) (lf 1319057)) (node (lf 90673421238059478307651620) (lf 15704342580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128107132035269) (lf 136904835916005)) (node (node (lf 119307280507029) (lf 3342685) (lf 119307280507029) (lf 119307280507029)) (lf 11363464594523139899412) (lf 16040845519) (lf 139104127639757)) (node (node (lf 12819095703) (lf 3506559) (lf 12819095703) (lf 12819095703)) (lf 68723570860077) (lf 1117012018828214424) (lf 25233924152))) (node (node (node (lf 79790579942186610048679940) (lf 3211543) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920724715757726105608) (lf 14362001425) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 8412670170696942895236) (lf 15772475619)) (node (node (lf 12013723795) (lf 3506497) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 119860189937736) (lf 7449485359) (lf 7449485359)) (lf 120410416455883) (lf 16712016041)) (node (node (lf 10404369013426501156891) (lf 3359079) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 104465551376534) (lf 6107586627) (lf 69826438291535)) (node (node (lf 2617548835) (lf 12483338298) (lf 2617548835) (lf 2617548835)) (lf 4228341791) (lf 745557) (lf 17181941996))) (node (node (node (lf 1679505) (lf 3457315) (lf 1679505) (lf 1679505)) (node (lf 25841543503907) (lf 92369177608216) (lf 25841543503907) (lf 25841543503907)) (lf 127007083520195) (lf 130307497681093)) (node (node (lf 117108257235091) (lf 3424585) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 125358687682646) (lf 16040583343) (lf 16040583343)) (lf 663629) (lf 131407546245347)) (node (node (lf 4093878299) (lf 3285391) (lf 4093878299) (lf 4093878299)) (lf 136351858360472) (lf 1761367) (lf 140203773485263)) (node (node (lf 15235113123) (lf 16644087928) (lf 15235113123) (lf 15235113123)) (lf 4228358177) (lf 6376087639) (lf 140754603065534)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 1026915284316102788) (lf 14362001415) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 13624713411) (lf 140202699612319)) (node (node (lf 1433735) (lf 3457325) (lf 1433735) (lf 1433735)) (node (lf 1053944578930204834) (lf 126455112319016) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1477224663142154248) (lf 128108608643239)) (node (node (lf 14429642899) (lf 3473749) (lf 14429642899) (lf 14429642899)) (node (lf 12550824099) (lf 139653412798566) (lf 12550824099) (lf 12550824099)) (lf 7449731143) (lf 68726792478765)) (node (node (lf 6375596059) (lf 3375485) (lf 6375596059) (lf 6375596059)) (lf 855787295844221082) (lf 119311441764505) (lf 1153052362329948336))) (node (node (node (lf 1351813) (lf 3244303) (lf 1351813) (lf 1351813)) (node (lf 15503515811) (lf 10200743953) (lf 15503515811) (lf 15503515811)) (lf 97926681115943859833552900) (lf 6778806339)) (node (node (lf 1543675923) (lf 3440955) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 109963645616186) (lf 15906218155) (lf 15906218155)) (lf 7969930299079227113608) (lf 15638257865)) (node (node (lf 119309428007061) (lf 3440993) (lf 119309428007061) (lf 119309428007061)) (lf 12416606359) (lf 5436448841) (lf 15906676909)) (node (node (lf 1318945) (lf 1089543) (lf 1318945) (lf 1318945)) (lf 8389107757) (lf 6107586587) (lf 141303956185273))) (node (node (node (lf 6198790635083801870468) (lf 3408153) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 15301640209) (lf 101716168335525) (lf 101716168335525)) (lf 47833655337027) (lf 15772442787)) (node (node (lf 29138736029715) (lf 3391811) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 136352864600136) (lf 4228243495) (lf 4228243495)) (lf 129207314784459) (lf 1925227)) (node (node (lf 102814874558611) (lf 3506535) (lf 102814874558611) (lf 102814874558611)) (lf 8120639541) (lf 5704933445) (lf 16040943847)) (node (node (lf 2886000675) (lf 14228168788) (lf 2886000675) (lf 2886000675)) (lf 69823216705583) (lf 8389353557) (lf 140754468831420))) (node (node (node (lf 1679517) (lf 3309861) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 116558433779736) (lf 58827831861283) (lf 58827831861283)) (lf 118211393151171) (lf 130307497435301)) (node (node (lf 954848892909928580) (lf 3162443) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3288703017) (lf 138552827412566) (lf 3288703017) (lf 3288703017)) (lf 893005) (lf 130307900334251)) (node (node (lf 4093878293) (lf 3359091) (lf 4093878293) (lf 4093878293)) (lf 34638576115739) (lf 12617996332616565440534) (lf 9372022478413690945710)) (node (node (lf 55528088969251) (lf 17046741118) (lf 55528088969251) (lf 55528088969251)) (lf 11806195463340117327904) (lf 6376054863) (lf 17249067261)))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 1597575) (lf 1597575)) (node (lf 56628003266595) (lf 15301640199) (lf 56628003266595) (lf 56628003266595)) (lf 15235375299) (lf 1004422578034032798)) (node (node (lf 1695919) (lf 3260721) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 139649252048936) (lf 4094009387) (lf 4094009387)) (lf 128106595147973) (lf 127008828350631)) (node (node (lf 13745439023113) (lf 3408215) (lf 13745439023113) (lf 13745439023113)) (node (lf 33538661834789) (lf 138555109113976) (lf 33538661834789) (lf 33538661834789)) (lf 14027448519) (lf 13429788191944845393964)) (node (node (lf 86441664369572614550798358) (lf 3473789) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1548349) (lf 136903762026697) (lf 811059))) (node (node (node (lf 188423) (lf 3490067) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 426001) (lf 26940786663461) (lf 26940786663461)) (lf 125907840311491) (lf 6913024035)) (node (node (lf 3422740499) (lf 3244351) (lf 3422740499) (lf 3422740499)) (node (lf 12684992677) (lf 125356808634426) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443753096) (lf 128108608430249)) (node (node (lf 7969822190145161576584) (lf 3539297) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819259559) (lf 941365585509941392) (lf 139104127590573)) (node (node (lf 270367) (lf 1187973) (lf 270367) (lf 270367)) (lf 139100906021037) (lf 12765570287405265141786) (lf 140754200363192))) (node (node (node (lf 368657) (lf 3522841) (lf 368657) (lf 368657)) (node (lf 101716705222821) (lf 15704342545) (lf 101716705222821) (lf 101716705222821)) (lf 56630687899719) (lf 59930162274341)) (node (node (lf 29139004497941) (lf 3227973) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 119860995244116) (lf 11879702695) (lf 11879702695)) (lf 129207314768067) (lf 59930565173291)) (node (node (lf 120407194820755) (lf 3441003) (lf 120407194820755) (lf 120407194820755)) (lf 3825541145) (lf 1531270608053633044) (lf 17114718439)) (node (node (lf 87650737709102135901454371) (lf 14630821978) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12819325087) (lf 1024085) (lf 210015244632126))) (node (node (node (lf 385041) (lf 3309863) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 126454038577176) (lf 102816082665643) (lf 102816082665643)) (lf 7896134315035445444742) (lf 1062975421309026468)) (node (node (lf 47830836387863) (lf 3342667) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879686313) (lf 128657491050586) (lf 11879686313) (lf 11879686313)) (lf 14027432133) (lf 131407411765419)) (node (node (lf 10537361557) (lf 3506547) (lf 10537361557) (lf 10537361557)) (lf 11584825526706189451290) (lf 12617996332616565440534) (lf 16040927441)) (node (node (lf 55528357437477) (lf 10200743943) (lf 55528357437477) (lf 55528357437477)) (lf 1441185969377509408) (lf 8523603999) (lf 3162371))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (node (lf 95119098552483) (lf 1105972) (lf 95119098552483) (lf 95119098552483)) (lf 5570601027) (lf 69825364451359)) (node (node (lf 647199) (lf 3506473) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 11274715176) (lf 102816082649251) (lf 102816082649251)) (lf 1646665) (lf 1612349146651181126)) (node (node (lf 10268893331) (lf 3162451) (lf 10268893331) (lf 10268893331)) (node (lf 3557187603) (lf 128658162139236) (lf 3557187603) (lf 3557187603)) (lf 5436465223) (lf 1062978719843958954)) (node (node (lf 1302559) (lf 3424633) (lf 1302559) (lf 1302559)) (lf 103916399648923) (lf 122060287959238) (lf 17248919761))) (node (node (node (lf 1089541) (lf 3195149) (lf 1089541) (lf 1089541)) (node (lf 11342766243) (lf 15704580202) (lf 11342766243) (lf 11342766243)) (lf 55531042021443) (lf 778273)) (node (node (lf 401425) (lf 3391797) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 14630469684) (lf 4094009381) (lf 4094009381)) (lf 119310502125705) (lf 1071984270166769830)) (node (node (lf 10330428900450345598984) (lf 3391835) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363464596172608782372) (lf 16040714443) (lf 15906726061)) (node (node (lf 10671579287) (lf 3408255) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 977398781112287384) (lf 2039929))) (node (node (node (lf 1368199) (lf 3277077) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 13422960712) (lf 26940786647049) (lf 26940786647049)) (lf 125908377247941) (lf 15772459235)) (node (node (lf 10403094675) (lf 3408193) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 139650460008506) (lf 3288719403) (lf 3288719403)) (lf 58829979607107) (lf 136904835899561)) (node (node (lf 50031738707987) (lf 3457381) (lf 50031738707987) (lf 50031738707987)) (lf 104465954128022) (lf 6107619411) (lf 61030076833839)) (node (node (lf 88521290481808) (lf 425989) (lf 88521290481808) (lf 88521290481808)) (lf 138551150084252) (lf 122060489179290) (lf 2072701))) (node (node (node (lf 9887797121271134814212) (lf 3408159) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123400) (lf 16912621692) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 98531217785703672605851654) (lf 1603340847750348836)) (node (node (lf 83418980732527781374738436) (lf 3342663) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452267) (lf 138552693194836) (lf 16040452267) (lf 16040452267)) (lf 5167996997) (lf 13355938164705535279146)) (node (node (lf 1286173) (lf 3309933) (lf 1286173) (lf 1286173)) (lf 16711622825) (lf 118761551593620) (lf 140203773485287)) (node (node (lf 12013854883) (lf 15704342533) (lf 12013854883) (lf 12013854883)) (lf 17114325151) (lf 8389304349) (lf 141304358756543)))) (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (node (lf 774711505958748292) (lf 13422878792) (lf 774711505958748292) (lf 774711505958748292)) (lf 6644359235) (lf 140202699612375)) (node (node (lf 1433745) (lf 3244331) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 117659019165736) (lf 837765199746654370) (lf 837765199746654370)) (lf 1477224663142154308) (lf 1612349146650951718)) (node (node (lf 14429659287) (lf 3375445) (lf 14429659287) (lf 14429659287)) (node (lf 1532083) (lf 128658296356966) (lf 1532083) (lf 1532083)) (lf 6375989323) (lf 59930565189709)) (node (node (lf 6375612447) (lf 3539321) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 122060220711062) (lf 1153052362330144976))) (node (node (node (lf 565253) (lf 3326221) (lf 565253) (lf 565253)) (node (lf 15503532199) (lf 16912539772) (lf 15503532199) (lf 15503532199)) (lf 55531042086981) (lf 1859683)) (node (node (lf 1450129) (lf 3522869) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 16643981364) (lf 11879686315) (lf 11879686315)) (lf 128107668906181) (lf 128108608659657)) (node (node (lf 119307817394327) (lf 3318163) (lf 119307817394327) (lf 119307817394327)) (lf 11363464596172608667668) (lf 8781650092566125297862) (lf 139104127639725)) (node (node (lf 14966579351) (lf 3539327) (lf 14966579351) (lf 14966579351)) (lf 4094074925) (lf 1794139) (lf 25233924152))) (node (node (node (lf 79791760533807327459983364) (lf 3227927) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920724719606218145800) (lf 14362484822) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 8412670172895966150788) (lf 15504007363)) (node (node (lf 12013756563) (lf 3522881) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 125357748158536) (lf 3154468903) (lf 3154468903)) (lf 129206509478091) (lf 15638012073)) (node (node (lf 87421711769747) (lf 3408231) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 6107586579) (lf 69826438291503)) (node (node (lf 2885984291) (lf 13422362629) (lf 2885984291) (lf 2885984291)) (lf 8523341883) (lf 745549) (lf 140754468831420))) (node (node (node (lf 1286277) (lf 3522851) (lf 1286277) (lf 1286277)) (node (lf 58827831877675) (lf 10200973336) (lf 58827831877675) (lf 58827831877675)) (lf 118211393167559) (lf 125909316706469)) (node (node (lf 117108525670547) (lf 3457353) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 126458199326806) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315529805) (lf 131407546245323)) (node (node (lf 237595) (lf 3309935) (lf 237595) (lf 237595)) (lf 1531963) (lf 52232641470535) (lf 140203773485231)) (node (node (lf 8338730055520019054755) (lf 16912449541) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228325409) (lf 6376087631) (lf 140754602934462)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 14362402902) (lf 1368103) (lf 1368103)) (lf 15235326147) (lf 140202699579599)) (node (node (lf 1695879) (lf 3178801) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 128654135607336) (lf 1417261) (lf 1417261)) (lf 1477224663142137864) (lf 131407277777095)) (node (node (lf 14429708439) (lf 3490133) (lf 14429708439) (lf 14429708439)) (node (lf 12550824083) (lf 136355146301546) (lf 12550824083) (lf 12550824083)) (lf 7449862223) (lf 68726792429645)) (node (node (lf 4228112407) (lf 3391869) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 136903762043081) (lf 1153052362061512880))) (node (node (node (lf 1613957) (lf 3260687) (lf 1613957) (lf 1613957)) (node (lf 15503581351) (lf 10201735192) (lf 15503581351) (lf 15503581351)) (lf 117111478853827) (lf 6778806307)) (node (node (lf 1812111379) (lf 3473723) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 116560715481146) (lf 11879686309) (lf 11879686309)) (lf 8560226109437932765320) (lf 15638257833)) (node (node (lf 6789122479188201341064) (lf 3473761) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819308711) (lf 12396576851988690042896) (lf 16980484301)) (node (node (lf 2214846493) (lf 1106053) (lf 2214846493) (lf 2214846493)) (lf 8389107741) (lf 6107521051) (lf 141303956054201))) (node (node (node (lf 7379382255801213173892) (lf 3424537) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 15302008932) (lf 128104447402149) (lf 128104447402149)) (lf 56629748359235) (lf 8634112179769926238370)) (node (node (lf 46730922074131) (lf 3490115) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468967) (lf 138551887888456) (lf 7449468967) (lf 7449468967)) (lf 120410416439491) (lf 61030211084387)) (node (node (lf 120407060603027) (lf 3539303) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 5704933397) (lf 17114718443)) (node (node (lf 3422871587) (lf 14362001413) (lf 3422871587) (lf 3422871587)) (lf 69823216705567) (lf 8389353549) (lf 2089087))) (node (node (node (lf 1679533) (lf 3162407) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 117657945423896) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486173379) (lf 1062977070778040516)) (node (node (lf 954848893111279748) (lf 3195211) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11215841098488869093392) (lf 139652339056726) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14027432139) (lf 130307900137643)) (node (node (lf 237589) (lf 3391859) (lf 237589) (lf 237589)) (lf 11584834534455804051498) (lf 1540282755446358038) (lf 16040960233)) (node (node (lf 29140078338083) (lf 1187847) (lf 29140078338083) (lf 29140078338083)) (lf 1441185969646010416) (lf 8523604055) (lf 17249067257)))) (node (node (node (node (lf 1335443) (lf 3211529) (lf 1335443) (lf 1335443)) (node (lf 10846892702916925472774) (lf 15301927012) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1017924579749298371) (lf 1144036915530088606)) (node (node (lf 927837191354318982) (lf 3309873) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 12482723892) (lf 7315234859) (lf 7315234859)) (lf 110514274869385) (lf 131407143297191)) (node (node (lf 18143619768329) (lf 3424599) (lf 18143619768329) (lf 18143619768329)) (node (lf 33538661834773) (lf 139654620758136) (lf 33538661834773) (lf 33538661834773)) (lf 14966989007) (lf 13429788191944442740780)) (node (node (lf 10805829787) (lf 3506557) (lf 10805829787) (lf 10805829787)) (lf 4094124085) (lf 119311307448473) (lf 679987))) (node (node (node (lf 319495) (lf 3522835) (lf 319495) (lf 319495)) (node (lf 31338833174565) (lf 1187892) (lf 31338833174565) (lf 31338833174565)) (lf 125908377182403) (lf 7181459523)) (node (node (lf 5570224147) (lf 3277119) (lf 5570224147) (lf 5570224147)) (node (lf 15906218149) (lf 126456320278586) (lf 15906218149) (lf 15906218149)) (lf 1663051) (lf 16712016101)) (node (node (lf 7969822190145161560200) (lf 3309923) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819259543) (lf 5839167571) (lf 9298226494919463764140)) (node (node (lf 2214830105) (lf 10200743941) (lf 2214830105) (lf 2214830105)) (lf 139100906021021) (lf 122610245001371) (lf 140754200232120))) (node (node (node (lf 630801) (lf 3162395) (lf 630801) (lf 630801)) (node (lf 6789194545579406164104) (lf 15704662122) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47834057990211) (lf 1603340847750594628)) (node (node (lf 46731190542357) (lf 3342661) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 125358553464916) (lf 12819243183) (lf 12819243183)) (lf 981897982156300482) (lf 59930564976683)) (node (node (lf 120409073901723) (lf 3457387) (lf 120409073901723) (lf 120409073901723)) (lf 8120639529) (lf 119311307415701) (lf 16040911055)) (node (node (lf 11208532131) (lf 15301640197) (lf 11208532131) (lf 11208532131)) (lf 17114325179) (lf 696349) (lf 210015244501054))) (node (node (node (lf 647185) (lf 3375401) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 128653061865496) (lf 129204361732267) (lf 129204361732267)) (lf 8486430125394151096454) (lf 1062977070777794724)) (node (node (lf 10256524826167014998022) (lf 3408207) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 797232803100295312) (lf 136354072559706) (lf 797232803100295312) (lf 797232803100295312)) (lf 15906513101) (lf 129207851638955)) (node (node (lf 12684861595) (lf 3539315) (lf 12684861595) (lf 12684861595)) (lf 11584834533905444192282) (lf 122610110881991) (lf 16040927409)) (node (node (lf 55528894308389) (lf 10201653272) (lf 55528894308389) (lf 55528894308389)) (lf 1441184869865881632) (lf 52232909938767) (lf 3187075))))) (node (node (node (node (node (lf 548871) (lf 3260675) (lf 548871) (lf 548871)) (node (lf 125905424130211) (lf 12482723847) (lf 125905424130211) (lf 125905424130211)) (lf 6644342851) (lf 69825364418639)) (node (node (lf 647215) (lf 3522857) (lf 647215) (lf 647215)) (node (lf 129204361715875) (lf 102265856147496) (lf 129204361715875) (lf 129204361715875)) (lf 44535120453701) (lf 1612349146651181094)) (node (node (lf 118207768879251) (lf 3195219) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959840803) (lf 136354743648356) (lf 3959840803) (lf 3959840803)) (lf 6376005711) (lf 1071985919098699946)) (node (node (lf 2214846491) (lf 3449251) (lf 2214846491) (lf 2214846491)) (lf 103916399583387) (lf 122060287959190) (lf 17248919729))) (node (node (node (lf 73733) (lf 3244301) (lf 73733) (lf 73733)) (node (lf 127004935774371) (lf 16643981319) (lf 127004935774371) (lf 127004935774371)) (lf 46734412161093) (lf 6376005665)) (node (node (lf 663569) (lf 3424565) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 15301640244) (lf 7315234853) (lf 7315234853)) (lf 128106595147913) (lf 1071983720075411622)) (node (node (lf 10330428900450345582600) (lf 3178845) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11363464596172608782356) (lf 14966972615) (lf 139104127639781)) (node (node (lf 12819095707) (lf 3441023) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 1117012018962530456) (lf 3080313))) (node (node (node (lf 1630343) (lf 3293461) (lf 1630343) (lf 1630343)) (node (lf 89462576903014139050622984) (lf 14227767313) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 7822338331541218279556) (lf 15369789635)) (node (node (lf 12013707411) (lf 3440961) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 116561655005256) (lf 3288719399) (lf 3288719399)) (lf 12175256455500821782594) (lf 128108474212521)) (node (node (lf 10404224882845128286226) (lf 3506533) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101167016493206) (lf 5839151171) (lf 69826438324303)) (node (node (lf 88521156264080) (lf 1089588) (lf 88521156264080) (lf 88521156264080)) (lf 1564735) (lf 14698496154) (lf 8389500989))) (node (node (node (lf 1286289) (lf 3522847) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034107016) (lf 17046683665) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 98531217821735768159698950) (lf 130307766132963)) (node (node (lf 83418980840616371454885892) (lf 3375433) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819226791) (lf 139652204838996) (lf 12819226791) (lf 12819226791)) (lf 630859) (lf 13355929156955920744490)) (node (node (lf 2214830107) (lf 3342701) (lf 2214830107) (lf 2214830107)) (lf 16711622809) (lf 14295793812) (lf 131407411994831)) (node (node (lf 15235080355) (lf 15704563818) (lf 15235080355) (lf 15235080355)) (lf 1144019321196232862) (lf 12839492371139302883356) (lf 140203773386943)))) (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1026913085091496068) (lf 14227767303) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 97322144410151951708749891) (lf 122610245099679)) (node (node (lf 1695889) (lf 3260715) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 119858042454056) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12101424440460528091144) (lf 13208364209366475784230)) (node (node (lf 10671546515) (lf 3391829) (lf 10671546515) (lf 10671546515)) (node (lf 1466531) (lf 136354877866086) (lf 1466531) (lf 1466531)) (lf 7449731147) (lf 59930565189677)) (node (node (lf 2080595991) (lf 3187075) (lf 2080595991) (lf 2080595991)) (lf 102816351084699) (lf 119311441764553) (lf 1153052362330144944))) (node (node (node (lf 1122437) (lf 3162383) (lf 1122437) (lf 1122437)) (node (lf 11745419427) (lf 17046683655) (lf 11745419427) (lf 11745419427)) (lf 97926090784102505085681668) (lf 6913040483)) (node (node (lf 1712273) (lf 3359035) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 16912449588) (lf 11611234469) (lf 11611234469)) (lf 128106595131529) (lf 128108608659625)) (node (node (lf 119309428007063) (lf 3375457) (lf 119309428007063) (lf 119309428007063)) (lf 12819308723) (lf 1712209) (lf 16980484325)) (node (node (lf 14966841503) (lf 57349) (lf 14966841503) (lf 14966841503)) (lf 4094074909) (lf 6376087579) (lf 25233924152))) (node (node (node (lf 79791760605864921497911300) (lf 3277079) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920724719606218129416) (lf 14630469649) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 8412670172896167501956) (lf 15504007331)) (node (node (lf 801725406134829203) (lf 3547567) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 4228243499) (lf 126457259802696) (lf 4228243499) (lf 4228243499)) (lf 120410282221763) (lf 136904835670185)) (node (node (lf 102815008792731) (lf 3424615) (lf 102815008792731) (lf 102815008792731)) (lf 3825639465) (lf 102157552558725185994768402) (lf 13503516619794991923246)) (node (node (lf 3422855203) (lf 13422862408) (lf 3422855203) (lf 3422855203)) (lf 8523341871) (lf 1024091) (lf 17181941948))) (node (node (node (lf 1417349) (lf 3178789) (lf 1417349) (lf 1417349)) (node (lf 58827026554915) (lf 102264782405656) (lf 58827026554915) (lf 58827026554915)) (lf 127007486189767) (lf 130307766132933)) (node (node (lf 117108525703317) (lf 3490121) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 128657222615126) (lf 1450033) (lf 1450033)) (lf 630853) (lf 131407546245291)) (node (node (lf 2214830101) (lf 3342703) (lf 2214830101) (lf 2214830101)) (lf 33539064487979) (lf 47834326425623) (lf 140203773452495)) (node (node (lf 1351717) (lf 16912523388) (lf 1351717) (lf 1351717)) (lf 4228259873) (lf 8523604059) (lf 140203706269886)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 14630469639) (lf 56627600613411) (lf 56627600613411)) (lf 13624729795) (lf 140202699579551)) (node (node (lf 1433759) (lf 3211569) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 136350717116456) (lf 3288703019) (lf 3288703019)) (lf 114912455614661) (lf 128108608413863)) (node (node (lf 7895918115861830975622) (lf 3539285) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339638579237) (lf 138554169589866) (lf 31339638579237) (lf 31339638579237)) (lf 100949364644900102929465414) (lf 68726792429613)) (node (node (lf 6375596055) (lf 3416479) (lf 6375596055) (lf 6375596055)) (lf 846779546229620890) (lf 119311441666201) (lf 1153051262549885104))) (node (node (node (lf 1105927) (lf 3293455) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 11274616849) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 125907571876035) (lf 7181492323)) (node (node (lf 5570207763) (lf 3522875) (lf 5570207763) (lf 5570207763)) (node (lf 12685025453) (lf 117660227125306) (lf 12685025453) (lf 12685025453)) (lf 8560262138234951729288) (lf 136904835915977)) (node (node (lf 7969714099905612644488) (lf 3490145) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819308695) (lf 14027448521) (lf 16980484269)) (node (node (lf 2214846489) (lf 1187845) (lf 2214846489) (lf 2214846489)) (lf 68723570810925) (lf 52232909905947) (lf 136904835801273))) (node (node (node (lf 7379454313395251101828) (lf 3473689) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222823) (lf 15435874321) (lf 101716705222823) (lf 101716705222823)) (lf 47834058006599) (lf 1876069)) (node (node (lf 29139004465171) (lf 3178821) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449600047) (lf 139651399532616) (lf 7449600047) (lf 7449600047)) (lf 129206509461699) (lf 61030211084363)) (node (node (lf 120409073885339) (lf 3359083) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 46734814781461) (lf 16040943823)) (node (node (lf 3422904355) (lf 14362386518) (lf 3422904355) (lf 3422904355)) (lf 11732696719070832476190) (lf 8389353501) (lf 69826438225983))) (node (node (node (lf 918828892453732484) (lf 3211559) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 119856968712216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023044291) (lf 1062977070778040484)) (node (node (lf 1237015) (lf 3244363) (lf 1237015) (lf 1237015)) (node (lf 11879702701) (lf 125358956118106) (lf 11879702701) (lf 11879702701)) (lf 13758980293) (lf 131407411962059)) (node (node (lf 499741) (lf 3424627) (lf 499741) (lf 499741)) (lf 11584834534455804051482) (lf 1540278906820018198) (lf 17248936173)) (node (node (lf 55528894275619) (lf 1105937) (lf 55528894275619) (lf 55528894275619)) (lf 1441185969646010400) (lf 6376054815) (lf 17249050873)))) (node (node (node (node (lf 1597587) (lf 3227913) (lf 1597587) (lf 1597587)) (node (lf 10847144907794660253702) (lf 15435874311) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 1613893) (lf 1144036915530023070)) (node (node (lf 1187857) (lf 3195187) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 13422362676) (lf 3288703013) (lf 3288703013)) (lf 119311039013063) (lf 1071984270166999238)) (node (node (lf 10330320810210796666888) (lf 3473751) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 29140480991253) (lf 139654889193596) (lf 29140480991253) (lf 29140480991253)) (lf 16040730831) (lf 15906726117)) (node (node (lf 10805829783) (lf 3539325) (lf 10805829783) (lf 10805829783)) (lf 4094124077) (lf 136903762026649) (lf 203416228479026))) (node (node (node (lf 581639) (lf 3178773) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 12482723857) (lf 22542605918217) (lf 22542605918217)) (lf 117111747322053) (lf 7181459491)) (node (node (lf 5570256915) (lf 3309887) (lf 5570256915) (lf 5570256915)) (node (lf 15906349229) (lf 128655343566906) (lf 15906349229) (lf 15906349229)) (lf 58829979623499) (lf 15638241481)) (node (node (lf 1269787) (lf 3375461) (lf 1269787) (lf 1269787)) (lf 12013854871) (lf 6107603027) (lf 1957999)) (node (node (lf 270365) (lf 10201636888) (lf 270365) (lf 270365)) (lf 103916332482716) (lf 14899962058) (lf 136904768684216))) (node (node (node (lf 368669) (lf 3195163) (lf 368669) (lf 368669)) (node (lf 8560118009301034123428) (lf 16643981329) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687883331) (lf 1603340847750594596)) (node (node (lf 46732801155093) (lf 3162439) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 126458065109076) (lf 16040468655) (lf 16040468655)) (lf 1053955576194228418) (lf 61030076801067)) (node (node (lf 120409073868947) (lf 3539307) (lf 120409073868947) (lf 120409073868947)) (lf 8120639513) (lf 14497259716) (lf 16040911023)) (node (node (lf 11476967587) (lf 15301910628) (lf 11476967587) (lf 11476967587)) (lf 140200551866543) (lf 1024077) (lf 1720444884026638398))) (node (node (node (lf 385031) (lf 3408169) (lf 385031) (lf 385031)) (node (lf 102815948431523) (lf 136349643374616) (lf 102815948431523) (lf 102815948431523)) (lf 8486466154191170060422) (lf 1892455)) (node (node (lf 10256777031044749778950) (lf 3178833) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1466419) (lf 138553095848026) (lf 1466419) (lf 1466419)) (lf 15906480325) (lf 1071986469458690250)) (node (node (lf 10805813397) (lf 3252619) (lf 10805813397) (lf 10805813397)) (lf 105016045559979) (lf 122610110881943) (lf 17248936145)) (node (node (lf 55528894341157) (lf 11274616839) (lf 55528894341157) (lf 55528894341157)) (lf 1597507) (lf 69825364451415) (lf 3195139))))) (node (node (node (node (node (lf 286739) (lf 3293443) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 12483354682) (lf 125905692565667) (lf 125905692565667)) (lf 5033746499) (lf 69825364418591)) (node (node (lf 9961593105864873607174) (lf 3162411) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 109962437656616) (lf 129205167055019) (lf 129205167055019)) (lf 40136939708425) (lf 13208364209366475784230)) (node (node (lf 10671562903) (lf 3227987) (lf 10671562903) (lf 10671562903)) (node (lf 3959840787) (lf 138553766936676) (lf 3959840787) (lf 3959840787)) (lf 7449747535) (lf 1941613)) (node (node (lf 2214846487) (lf 3473785) (lf 2214846487) (lf 2214846487)) (lf 105015911276715) (lf 118761685827734) (lf 17248886993))) (node (node (node (lf 172037) (lf 3260685) (lf 172037) (lf 172037)) (node (lf 11745435815) (lf 16644104312) (lf 11745435815) (lf 11745435815)) (lf 55530505183301) (lf 663585)) (node (node (lf 1187977) (lf 3473717) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 15435874356) (lf 7315365933) (lf 7315365933)) (lf 119311039013061) (lf 15638257893)) (node (node (lf 101715094462613) (lf 3277149) (lf 101715094462613) (lf 101715094462613)) (lf 11363446580124630417428) (lf 16040714439) (lf 130307900350669)) (node (node (lf 14966579355) (lf 3473791) (lf 14966579355) (lf 14966579355)) (lf 68723570860085) (lf 1117012018962432152) (lf 25233924152))) (node (node (node (lf 40134926082057) (lf 3162391) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724719606218145828) (lf 14228267092) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 8412634141899923931268) (lf 15369789603)) (node (node (lf 10403111059) (lf 3473729) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 117661166649416) (lf 4228259887) (lf 4228259887)) (lf 12175328519692063703115) (lf 16712016073)) (node (node (lf 10404368998033204142098) (lf 3539301) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465954029718) (lf 5839151123) (lf 69826438324271)) (node (node (lf 1335331) (lf 12482723845) (lf 1335331) (lf 1335331)) (lf 4228341807) (lf 122060489179290) (lf 208915598770236))) (node (node (node (lf 1417361) (lf 3359011) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 17046839422) (lf 1400875) (lf 1400875)) (lf 118210990497987) (lf 128108474425541)) (node (node (lf 86321931657363) (lf 3408201) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452263) (lf 119861129461846) (lf 16040452263) (lf 16040452263)) (lf 7315497035) (lf 13355938164155175485482)) (node (node (lf 1946378261) (lf 3211631) (lf 1946378261) (lf 1946378261)) (lf 136901614182553) (lf 118761551593620) (lf 131407411994799)) (node (node (lf 12013887651) (lf 16643981317) (lf 12013887651) (lf 12013887651)) (lf 4228358193) (lf 1826911) (lf 140754603065566)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 14228185172) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 13356277955) (lf 140202699612367)) (node (node (lf 1302663) (lf 3309867) (lf 1302663) (lf 1302663)) (node (lf 1053944579064430763) (lf 125355600674856) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1477220814650114056) (lf 128108608643271)) (node (node (lf 118208171532435) (lf 3424597) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466515) (lf 138553901154406) (lf 1466515) (lf 1466515)) (lf 6375989319) (lf 68726792478797)) (node (node (lf 4228112411) (lf 3219847) (lf 4228112411) (lf 4228112411)) (lf 855787295844221098) (lf 136903762043093) (lf 1071986469257216176))) (node (node (node (lf 1220741) (lf 3211535) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 17046757502) (lf 127005338427555) (lf 127005338427555)) (lf 97926681079912863791333380) (lf 7181475939)) (node (node (lf 1204243) (lf 3391803) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 17046683700) (lf 12684992683) (lf 12684992683)) (lf 8560262142083443769540) (lf 16712016103)) (node (node (lf 119307280490633) (lf 3408225) (lf 119307280490633) (lf 119307280490633)) (lf 12416606375) (lf 5436465225) (lf 15906676941)) (node (node (lf 8191210140627843104918) (lf 1105925) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107765) (lf 6107586635) (lf 141303956185305))) (node (node (node (lf 110512261243017) (lf 3375385) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824421) (lf 14630920282) (lf 97318121824421) (lf 97318121824421)) (lf 1630279) (lf 15772442819)) (node (node (lf 1220629) (lf 3359043) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 128656283091016) (lf 7449468971) (lf 7449468971)) (lf 129206375243971) (lf 9150634525732254580904)) (node (node (lf 120407194837147) (lf 3457383) (lf 120407194837147) (lf 120407194837147)) (lf 3825639449) (lf 1744981) (lf 13503584176538449985582)) (node (node (lf 6644080675) (lf 14227767301) (lf 6644080675) (lf 6644080675)) (lf 8523341855) (lf 745501) (lf 16980476092))) (node (node (node (lf 1417373) (lf 3227941) (lf 1417373) (lf 1417373)) (node (lf 58827831894059) (lf 109961363914776) (lf 58827831894059) (lf 58827831894059)) (lf 127008023060679) (lf 128108474179749)) (node (node (lf 702645114753925252) (lf 3539273) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3288719401) (lf 136353804124246) (lf 3288719401) (lf 3288719401)) (lf 7315497029) (lf 130307900334283)) (node (node (lf 270365) (lf 3482023) (lf 270365) (lf 270365)) (lf 33539064422427) (lf 1540282755446358086) (lf 140203773452463)) (node (node (lf 29139809902627) (lf 17046683653) (lf 29139809902627) (lf 29139809902627)) (lf 4094042145) (lf 6376087583) (lf 141304359002361)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 14630838362) (lf 56628003282983) (lf 56628003282983)) (lf 15235342531) (lf 1144036915530088654)) (node (node (lf 1695903) (lf 3244337) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 138549740404776) (lf 3020251173) (lf 3020251173)) (lf 119310502125765) (lf 131407143526567)) (node (node (lf 1253401) (lf 3359063) (lf 1253401) (lf 1253401)) (node (lf 31339638579221) (lf 139653681234026) (lf 31339638579221) (lf 31339638579221)) (lf 14027448523) (lf 13429720636300764741676)) (node (node (lf 6375858207) (lf 3441021) (lf 6375858207) (lf 6375858207)) (lf 855786745484361882) (lf 136903762043033) (lf 811091))) (node (node (node (lf 73735) (lf 3326223) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 11275477032) (lf 1384489) (lf 1384489)) (lf 117111747289283) (lf 6913024067)) (node (node (lf 1812127763) (lf 3162431) (lf 1812127763) (lf 1812127763)) (node (lf 15906250925) (lf 119859250413626) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443769480) (lf 136904835915945)) (node (node (lf 7969822186296669536392) (lf 3514795) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416508055) (lf 14027432137) (lf 139104127590605)) (node (node (lf 2214846489) (lf 1089553) (lf 2214846489) (lf 2214846489)) (lf 68723570810909) (lf 50033349713947) (lf 140754200363224))) (node (node (node (lf 237585) (lf 3490073) (lf 237585) (lf 237585)) (node (lf 128105521160359) (lf 15436226662) (lf 128105521160359) (lf 128105521160359)) (lf 56630151028807) (lf 59930162520101)) (node (node (lf 46732801122323) (lf 3195205) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 117661971955796) (lf 11879702699) (lf 11879702699)) (lf 129207314800843) (lf 61030211084331)) (node (node (lf 102815008776339) (lf 3391851) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 5704818709) (lf 16040943791)) (node (node (lf 6644129827) (lf 14630469637) (lf 6644129827) (lf 6644129827)) (lf 12819325103) (lf 696397) (lf 210015244632158))) (node (node (node (lf 253969) (lf 3227943) (lf 253969) (lf 253969)) (node (lf 10994736881380318609451) (lf 125354526933016) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 127008023109831) (lf 1044961022799544484)) (node (node (lf 47830433718291) (lf 3293515) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702697) (lf 126458467762266) (lf 11879702697) (lf 11879702697)) (lf 15906480331) (lf 131407411962027)) (node (node (lf 10805813403) (lf 3473779) (lf 10805813403) (lf 10805813403)) (lf 11584834534455803985946) (lf 1540282755446259734) (lf 17248936169)) (node (node (lf 29140078370853) (lf 1187975) (lf 29140078370853) (lf 29140078370853)) (lf 1441185969645944864) (lf 8523604047) (lf 141304291885304)))) (node (node (node (node (lf 1597603) (lf 3326217) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 15436144742) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 55530236715075) (lf 1144036915261587614)) (node (node (lf 139273) (lf 3277107) (lf 139273) (lf 139273)) (node (lf 4094042157) (lf 14227767348) (lf 4094042157) (lf 4094042157)) (lf 114912455614601) (lf 1071984270166999206)) (node (node (lf 10330428900450345598996) (lf 3490135) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 33538930286629) (lf 13893198023) (lf 16980484331)) (node (node (lf 12819112095) (lf 3359103) (lf 12819112095) (lf 12819112095)) (lf 4094124061) (lf 136903761928345) (lf 1859763))) (node (node (node (lf 1122439) (lf 3195157) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 12483436602) (lf 26940786663433) (lf 26940786663433)) (lf 125907840344261) (lf 106993846205060452603936802)) (node (node (lf 82814444134824463330082835) (lf 3350935) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8707709976289488486564) (lf 136351925076026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829174300739) (lf 15638241449)) (node (node (lf 50031738724379) (lf 3391845) (lf 50031738724379) (lf 50031738724379)) (lf 12819161239) (lf 5704933443) (lf 69826438324327)) (node (node (lf 270361) (lf 11274616837) (lf 270361) (lf 270361)) (lf 138551150198956) (lf 122060489179290) (lf 1153058409375531192))) (node (node (node (lf 630813) (lf 3244315) (lf 630813) (lf 630813)) (node (lf 8560081976655523119240) (lf 16644186232) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687948871) (lf 1603336999258325028)) (node (node (lf 46732801187861) (lf 3211591) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 128657088397396) (lf 11745452199) (lf 11745452199)) (lf 1053962173398221003) (lf 13355938164705535475786)) (node (node (lf 837756402579759250) (lf 3178861) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 118761551593620) (lf 17114718415)) (node (node (lf 12013838499) (lf 15435874309) (lf 12013838499) (lf 12013838499)) (lf 140200551866527) (lf 1024029) (lf 1720444884026638398))) (node (node (node (lf 647175) (lf 3424553) (lf 647175) (lf 647175)) (node (lf 129204227498147) (lf 138548666662936) (lf 129204227498147) (lf 129204227498147)) (lf 8486466157489772093574) (lf 61029808365639)) (node (node (lf 10256777031044682629126) (lf 3211601) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959857203) (lf 139652607492186) (lf 3959857203) (lf 3959857203)) (lf 1062963875027697860) (lf 1071986469458690218)) (node (node (lf 12684861589) (lf 3375481) (lf 12684861589) (lf 12684861589)) (lf 105016045559963) (lf 119311441649815) (lf 17248936113)) (node (node (lf 88253503491431971867082756) (lf 11275395112) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4765294659) (lf 52232909938719) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x270c62889bb01ea16442c385850a4a2f1e5d480f5178d220661989c318a226ec014802706c226fc60189d30f52260440688a306560ebc4f587f113de17cc4404c0398a226ec07a85910b0a179c440cc3301ea00a401380250f4e25fc4c08987102e2034408899f114622041938bc504920bf44e3821306920f141ed8c0299a31acc34f4ccf93c61c244ed4bb5805600945da4cb78f5230a463ccbed130131de22085629867279c63c8c3318a226ec63b8cb706961eea666cc2913a5332e3448cc984260d1265bc59d0b2e273c65b89d2998f205c48b856e98ef0d2c3dc4c3398f2279c4e18c77069a30ca63bc34b18a226ec63b87bc997f2f8c4c84cb58b2e1ef2658ccb30d1131e64f38cb118a226ec65f89d306ca1ee43dd8cb50b3a31e2662c753170d32fe62889bb0b2e32fc3dd4cb193ce31444dd8cb118ef167463b4cb1997e270c3de87f51961330e40b899f18dd330636387bc994f00ac0148027194d2f1e0148027064e2f1417e89c7178e0d0a658c029004e27ac1d78cb117d20caa65fcc5106ca26ea65ec5f318de32ee5dc856e9237261448d4cb99342245a65bcc29196b24444088943196132ce5d1893c99631abc35d8caf93be32244ed4c818cc2276a45dc83312d222ea639c4590d05318e32187a098a331cc63189e6906f1414628480b810e202c41b4c73990231ca656c3a706e9324e4a489a111c931ce64981bf1386317463983af18b9324e0df8c9299571e7c37f4c939386324c62e4ca982ba171a653c8a3121a0c9c652c79b0ab131ce1cc8c729947103c23d4ca18e921f5a63bc9cf0bb231da64fc5e70fb532760df8124993705741cb4c998e5e01d2442c8151109325e38e878e90ff261443f4c9597c624f2649c3af18ed32461b18c8f8d921ef2646cc550655322e5f88ba0991300ac0148bd6990f11043394b418e662d02642cb2f1149320e185839099030d3c4e14c7f8c5a1a0a63ec45918f718b43444c799852273a63bc7f513d531d6115869e98e71f344f54c7186160f6c1c84c6f8be61f6a636cc4b10f931ae2358bb298d3184c633c76d0fcd318e0df8c6298cb11bc34e4c6386ba009c012812518c3215c40989890f51317e5f1892c98bb00a40138025024a0cac62dcc4f10a12fe63f48bf90fd53166172809a98af203c4984c55989e230a629c5f70c52314628387d6989f26544514c4d8d921ee2625c995127d31264c48c47926e215a622c6c70f6d310e207855c8d1b1cfc3464c41887a157261fc80f1305216e4c6885a987b260c4c288c498771f6c28987d898730fd461bc3990f9930d60438147105e21764c7885c98671b244df4c318f522f943ed4c2f8ade14443eb4c2d902e267c3ed4c2b86160d0a614c02b004e308a613c987129e1a12612c6bb0f6d308e29d8558984320444404c1f8f3a307645089a112e1306e30484d70b8d1ce639c807498331d643f44c1788ea162a60ac981182726544c94c1197c62282607c58f0f7930362c787ba98171abc3db4c098b1e161a603c5ed0fb52ec65d8824897ab2f544404c058c1a162a601c7db13dd300640b899f0fb12ffe26c85c6915720544554bfd87761f3a5fdc7590fcd2fe630a876101352fde4068bf593021ea25f9c981132a228c19349139026244a5f8c559128625bc4884bef922624dc4544bed932a24325f5c3270cbe2fa65b388a697cf1f645f2c97f17c726844cf4be18d062f7e5d1897e97bb2dcc3d54bdb8c16162a5ecc4570d052f5e316865e97ab25bc4c34bd3975e267a5e8c9af00462f3e187830d00412f364be887697971aec3dc4bc986e622b640b88ac978f26d44d783d907ae026a5e2c2ff178700a40138326978311bc5d94bb1976222025dfc441097123b640988ec977b1c943e54bbb88be15bc28986829773246c4c289a491c325f44704bb78c6a1e725dac459091d17ee2a185fb08be15ba5d9c58d0b0d2ec640889870f552ebe40b8bad92fe1eaa5d5c7590f252ea63d58b7196e2228a5d3c861111b25a44464ba585fe0e9c1914ba3934225225d0c4290cbd2e7e316865c973b14f43ce4b9b8b1e16125ccc2c304e52e5e33b867509fa1cc403a4b898a4e2e225cac76f0a4e026a5c9c2890e092e463a88704971f18bc38486de971b18bc3848b370dbe2e2e4c88955934225525c4c2e901352e1e3f987e6970b19340104b838c5e1b9a5c0c4f70f912dfe1c185c096fb0f7c1ee809a96f71fc43f54b798c8e1e825bbc7f116eb1d7c3f34b73927e2dc64ca8980929f25bc4a74b33966600325b7c32303da19e25b6c7f10fd12dae1c881ad0b812da60ae85c096cf20444a14b658e3e1bf25b1c6110c1e026a5b0c6490f412d7e33c86730d86082a5a1c00d03fa2d0a5aec3bb0e512d6e37f8705057a13dc03a4b598fe21f2a5abc71f0f9d2d563a986fe96a71fc43e44b5189a201d25a7c82f169b018c3ff882296971fec06b8b498ff200325a3c64f09b21c0a5a2c00d1687018c3fc898d10412cfe59f882c96831cd403a4b3f931a23f2395c7f10f991ca6395872900e92cf626b8b3b8c1e16f259cc79f16492cde1d787c6966b11bc2c14b33810e1ff44c7882e966320bc0434b2f901e265a596c971134225fa595c41308221bf2594c36102712c9e0858586964b08ac3504b238d320d22590c15f001e01d258fc02f018605e40af808900e9) (ReplayFast.packedGroup 6 0xd6c6cec32b1b1b0e643e74d4b8c5e1c242ec8a470b3a366452f480f890e36344078d9d1a96297a6d1c58f1ae5352e52d862f090e298c03480670caa1cec05680ab0cba24f440b8949133e176452385990b1e290c5258ced0f5e1e3c3f98d4a9b4306dc3144ced80d2019c32a873b14b618bc05680ab19da1e44357873d18e6295a6cfc0ab014e0d2c67d4d9d94b6366e3178d9999c61972596c79d165a1eaa6cbc6af1aee295a6cac7a514bd364e11886a49aff08c4350480f901e35fc3e64d918f522604406893f0cb935fe6bf87f514bd35fe6bf8d8d090e296c6c7c62f0cb936364078a5b0e0e1c243e78a629b1713742e34d898796301a6c3cb5314cd36161e58d83837e0fd2407c80f14be0e64067848714760d5c6c0cba9065535fe49f880d130220461ae87aa901f045c03289b9101e292c2c780f2901f0e6440788110e0e35226bec6530f41232e4d583f5102b205446548118732203c3fa88109af7267c40b893d0cb935e63b8879290230e64067848714b618bc6bc865d127a250c40b8811122e252445386c7148635ec3578a569af71164341873d0e7e299c3f385e70ade1e6c1948a3a9af3121c52d862f0cba250c40888a71ade1ee26bbc4591aeb1cfc3414d6f8732033c1a5832b1475203e2438a5b0c5e298c3848d57132e203c4a0865c9a971cf45338d298be61f5a243c1ed090e297c6b78d291a9535ce2ec8a469ae306fc0238359024935be2438a5f147607ec1b18a369a5302ac05386c904c92cbe597894099bf02ac0538d28890f337c2434d6d88b21a226b5c73f0d0935a611c83f29acf109c32d4d65883e11442474d638a8a2d226b0c1bf023d357e2ec8a629abb20842ed80629ab71c1c3e74d59883a15926abc7090f8d35562ed8d538a7e15045a24d518c5e1c2c215865a9a9f090c0924d4d815a02ac6844487890e352e51b80db83f628ea069c9f3136a027406980db168935263fa87c89a8f0bf43ce4d458b26163c5218429148d350e40789a50fb1121e2438a5703da02ac05386b30456097a6a0c73d0d3934fe0dd80d9023d34f61e283489a77003443a87fd931e1ff25a7cb4f010d34de05680ab00d2019c3ac8bab1a671cec3c7487785460a741fd4487932607b452d862f090e34cc3d98a5f0f4a25fc40b8949133e28ec0fa8d3714ce1cfc11b89f30156029c04e86850d06084c12f86cb1486115c3eb87d905a2065c401c0871062200c43b821a9a731b9c37084e7098934de3f88a631a6b1c2459b4d33932618bc05580a704b6099410987af14be1e944bf881712921a1439f8a670fe2298c3848d318f8e0ebc51d448794b6121c38387090f92298a611c81710af25fc3d2481385fa0bfc51f83db069215f43f547ff81b20c92343c0dd1845121e49f81ed14b618bc32d8d2b14be121c1a88a3a890f296c31781ed083a1a1c5218429148e34ac52f87ab1312204c42b8983101e24c4462897f102e252420f84870e7a1cfc53387ff0d121164525859114661fa41e283db147628fc0df8d2f87360fd23ffc73f14ce1d0c39e81c9046e22bc45189f3136a086c3f48a3b10ea0f141ed87ff147e1ff417f839b06ea00340598324890f1a0c2278459090a121c5258591146606fc31481230bce03d42c54d2d837e048a695c0ab014e1b24694c36304c91a1e05680ab014e1b2c3c9825f0966099439e8213089e0d2c3438949102e25fc3d5836314bd349e12f873d04261a12692c3511a470bfc1cd8322975702b405587f117553486359825e9a3f1dc43c84d1d8d721a7268dc82100c534462f385ed1a2134661ab87a89a2f1dc43c74d158852196a689cce30cb534462de8a4e9a1f0c0c5a44d0d878a0e3a5a4c7fb1691342e22c856e9a131c1c3ca4d07932e341640789830f51340e06e83249a03021c3a68835125625aa67fcbe90cb923c64c688f08783104427a844a877f0f0403783be99fb18b43178b0d0ea22c4a67dc22b04c533e627d84f90ce533de3ae822f0d3d33d65c084da980711dc6014cf388ea1a742c5875d0eb6044c04d4cf18eba1e4a677c041008a162c5094ced80ce01a4056873b0f2933ae320867699d30d4c023812499cb2bcc2c78ae499af161424e858a994f1d7c29a8792990311b434e4bb58b22161a440cbb5137e30cc44089c306b600ac01480270f52260440688a3127e0cac1938399075e1e644f587cb0e0e1cb46404bf788de161a5e3c6b10d3d2ed66198ca718a226ec1b08c3313862f1c4e58bf713a603d401480270f522ed44c089df101a08ac451834505fa0c9a5fbcc33194e31444dd8cd70b22273c6198bf71385335e07a8587089e30cc5e38cd713952f1e6198c511376270c67289d3178e166c4e78c29121a20344c08ce786a21ea2671cb730f492f1e62889bb009e03d44e18ce3027204dc0be8c3306a226d40e08097178d339662889bb009e338c62889bb01ea165409c8585034204dc0be89b50381338e6288361137522066198ca711013386111834499bf203466ec9810f49336e4d28cd9987e1e9266bc02b004a335a475c96f11d52ed666a8bb499af123c66ac8eb1022334e4c387a4994f0d444e148819866270c44089cf17ef2fdc6534c038eb61a72440c8811866270c07a8029004e300c4e987a912fe260440b880d133e228c1938bc505fa271c1a183c507b631bc4f74c039866)) (q (ReplayFast.packedGroup 6 0x397473a87610ebe1cf47338adf141e27445228a0d139e2b7404d8b5303061c1c5a08163077605ec55982ff16c62b642a18e689ccf1d643a98e750ebe399c7378b529ceb18b43178b0a9cdf397c3998565006639945a08e6d82f61712733cb531cbe399c2b24e698f3a25dc4b9896f132a256c48c86df0dc217ec25e826b1ce9399e39e87590ea61d7c5a98e690ee61c1c1cc8e5b0ec210740198b4102c60eec7368e671cde1edc5138a5d144a279c5898afb157e026c17f81830f3a25dc4b7894312b6198436f86e103fa130425e8e7584de2d3a416c98d105939be20e8e6f1ce725dc4b789430cb539c61b187b89cdf39c42cc8e6f157d39c65588e6f85fe1e72736c41d161a2aec3dc82ff06960d8c54881fb0cb639ae5f483229cd3397c39987070a86159420e8033168239942b0817b0b8a398c57b8e6788b23982732c41109b9398e57d8599159139863418cb39966196a72fc02f02fe2d0272ece5b0ec21d4c3ac8b05143627745808b0315b618d45a9877316821edc1dd817b0b1e166455c8ae915960bfc22c8e5d1b52150c57a8b6396c617026d4c79d1b5215ba72ec5e70bd2170457a4e5b8fe21fcc58c4e59805e00cc2b24c2397f6299a48bcc23122d395e17f83229cab0f6c1a44e538fde1f9a728c7f30f6d393e3638bae9c9b084c3444df7815a029c22784591bed392e18583489c931d4434e4c97815a02ac3a88c969c231664708490f930a243a723c7630fcd391618587a0928326144a04e43923e24dc4d487d690a726144294e3b9c76269a720c6bb0f79371e3168dc691d326144744b358b1a2cd271fc6b3146d38f65f387a49c77253c3414e39979e1e8271bc7ed06721a7a71ac6fb072d38ce04480651c612f3e4dc89f7179d38c6187815e9c5f042c5194e2d83f60c9a5fdc7f117f538ae22c8e298ade1a0c713c94f12392ebe05680a713ee023425b84b9086612024a4cbaf12912f965f287d69c4b336c3eb4e23815a02ac39e873f0f221c7c52d4e21815a02ac39e87911b8a1c7c70fca570e7e296a70ecdb90fad386e09a8a329c3302b405587070e121e3c3a88a5a9c2f089434f4e15878a0d02709c6a90d3d38463608bbe99070f141e58c82977f02b40538bbe9c1f04ec5194e0d8d7a321a705c72d015a02ac3fa86bb0f29382622785829c0f0f2c3ec4e05932a099c45783729c070d3c1cd82ff064938063568672906320c40434be197c21e926ffcc150f4937f635386729bf7021c4198969109a03ea6e9cdd30f5937e635f8a369b3f0d7c6cf8a36926b24dc49a4df78962290a6fac7530fd937ce5c586e09be313645a3838d0b8d1a4e3398693083537be22780f50aed37b638386749bd70f6c3f44de9997224b26f3c6cb146d379652d87530f21378e3ac875314ae18d452d4de18fee1e426efc3a1147d377605480a702160d9409c4ddb8c6a1a0a6ecc30b071d375e1e287e89b4b113c6d24dd5819e37326e9c0a9014e0d2c1ae8a330216164409c4dd182162ed26e7c44f164d373620e85629b9736ac3d04dc983f62e7a6e3c1fb0cbd1bde37b83969907320c51f4dc5815a02ac3fa8dc38d5e1e4a6e0c7070cb536fe2c987bc9b7b03741934dbb8d9228da6dcc9a51b6f26144a64db583f60c8c5f48ba09b67192437e4db1821604e26d7c72d0ce936b603389b903be082a6d5c01b003a194a6d4c919132a25ca6d3c0ad014e02344fb80691372120422584b29b2f0f6c1cb4b8593ee26e43258b849a8f19043d04c578152029c1a5835d027228ca4c1cc57130533b60fd832a933f32e44bf493f8832136a486c0ad01561d4c38f8790902f296c3178487121a203c32e893d102e25c44a4893f0caa02b405580a700d226e43f98d370f26295c39e8683089e116452185990966291c225853b0826351c3d0493f94ce296c48684870c5e195405680ab0be6203c32e893d102e267c49f87930e7a34a249fc0ad015601a403387f50fae1cec39e878e921b121c52d862f121a299c363893f1486197449e88171292365a486c7af090e296c317890d14c61c2432e893d102e25243638ced148524363d7848714b618bc486865d1a3f1c1c3e4490d927a205c36386af1486295c486853b0a86291c68f8a4e9b4b1cf43414d4d8e7a1f5a6a5c44f0965228e1b188a29a3f16745198a430ff6195452d808900d2019c03289b90fe6347c39d85650f9a111c2088413003a17143d0838302bd347e31780ad01561e543c886c90d5e1cf451b8a57008e11643418949102e23946ac848e99170f143ed493f94b602b4055808d01161c1c40787af0d5e347a486c4590fe6296c3178917129215bc34185e70e7a1f9a451c0ab014e33ea410c3630689203e384882114c51fee2438a5b0c5e033c4078a331146291c3fd85970b3e292c521853b0852322a410c7f51a991fee52f8a5b090e203c51988a3148e18bc3fd8a4b0b2a290c406cce317411fee52f8a5b090e203c51988a30ad216842418a5b090e203c51988a3019e352c5318a470a7618bc4f989b5013a1e944bf8981102e203448b899f121a24fc2ac865d1aa2176c21187070e1a018c4108b530ff6299c46e85f30fae15bc3a2873f08c5228e0678d4b14c618bc05680ab0b3a164452f8a4b1476339c4bf8981102e20344cf88a3127e19743838b5314ce17cc3eb873d0e7e1e3c52b86b3146e) (ReplayFast.packedGroup 6 0x1c9e32187269c9f16647274d3f869e34fa346c6350d191f061b387c09ccf01147334e8d861a3a3275bc3671d6d33de3268cf6972b01145ca4b918c922e42179c0a305e5038e01380e281cb009c07241ff805207fa100c029040103fe01c80fe81f700e407d40fd807203f210dc03b0435087601d821c843f00ec10f4461807a1182232c03d08c9118e01e8462885f00ac217442d805610b2025c0250095012601280488a670294299404d804a0132070c02701c136fe3608dbe9d7b0ab475e44fb815a13ea6eec5971bb9325e3538c9699470114651490d8fe22432451c6b711451206022848088f3011423c447d808a11f223fc04508fd11ee022847a889300cc2244055807e015229cc0ad0a7103be01780ee81e300bc07842fb81560bea0e1c0a90385014601f8050838b02a40e24053807e014a5ccc29517312e260228b88822b010408a444580661112079c02f01e508460188210838302a40e04235808608d2225c0330895111e0198446889b00cc226420f8062083a106c0310419082e018820a9d7f00bc75f4e6589ea39921e0c03307813bde36187bc8ff318b431b8639001a08043fc898d10d93bd61858e8e9de706fc1a783f49de301cc1e14bb789ae16f24b9c99512e62eda777c5290a361e4a28ec78d0a3a1e52776cc5f0c51256e4b7895a9dd73b9c3d44ee99a0e355a76bcbd31a51255e19188a5930a2292417c99512ad208e2ef8745010e20bc4c788231dae1c4438780628e4f1c9c37e84f50ce53b9e4c989809dcb069c1c84ee38e421c8c03a4ee185020e3a416c82d010d3b7e158828c9d37116474d4ddb88b2376a76ec5e71db714b43144ed9854a0c8a218c49109260ffc2184ed78f8e0edc1da85dd00c53b562fc87da9da703641db83249da305cc192482980c624ac4144ecf8bfa150c2b74ead9d5a160a766c62d15b522ee45d80868ffb1ff40064ecb889e1f5c2f3858a995732ac1c74ec980c610b441288d992fa2362763c287071d3b161cc8ec3819e0c9246bc98f11ad1f06366859f0f813b0622785769d7f030c0bc80f09d7b07741074ebb8a5a113c25b41e383c607841c74eb98f3e190c323828d071d3ade027859f0271264e4ca89930f8d3ad616f83968f7f1b342c987be9d671cfc3eb4b3f967e021a758c5ed1c493abe144838e9d5b179c3eb4eab8d9a1ef2754c21304c53a9e0f6825c9d4b182c3f64ea3889e3a8a74dce9b0d053a8e29684b09d43099c1cb4e9f8d861ee274ec54315b13a6e3cb85749d3326943eb4e97887e19ca74ac397071e05ec5ad4c998e623262749c7cf0f021f3246ec98d11b93a4632e86630c6210b2747c22b06813a3611883489d171f34744c5c10b7a0af40bd8b8100e93a1e22c8d7f8f4a267c2bb4d438c9a35fa4a6cd43129939fe23c85190a4e1e3a733c3d9171133d6171828c99df17c431485030add32ce0388073077931660d683e497f31e9c5ef8688928700cc33b44fb89f614e2409c9431406204a5acc2fd0f41204e73f88130fe62fe41f08b58981325cc3ce4b59902639fc5ac4b63840a19d24a1ce7f0fe6204c2b489430c161fac3f38cef0ec22d661f1809a928730243f98b5916c6250c50d8b7d8e5a1f224a1ce7f10261fcc5fc8e7f10262df44a14c099cfe204c3f9875917f6302c35787e90c2a15ec3518b9d808631625acce7f10261fcc38f875316b21fa4733837d16fa1c0400c8cf496c739fc3f98c1d102639d4659858f0f6e1f344a186c907323a145ce8c0916c532ce3f98d1f1cfe1fcc60e8813128632cc742c7611d070f743f44cb3973a32cc5b14e818d9239c273fc61316ed32ce73a8a0b142e32cc5074e7b8ec239be1f087e892871fcc60e89430f99396e01780330ac530762c98c44981301040228a0b181227fa590c6bb0cf5250e3f988131cce1d7c3b08b9d16a60af439687330ee61ee43db834b0b2e250c30587eb0b8206940bd8b20973b0bf417f8e6e92871e8c3e18e5b0ea61d641cc894316022bd453b8b0301ba18d45ce8c1d064939ce15a83bc9ccf0e6440987f30fce1fa430986151ce61ee43db858f0b2e164c1b1834b07c2399c04d82ff141627fc50789fb008e06fc06e81251cef316c1924e738fe6204c3f487e70c2618541cc86af0d761b1c36483e11cce026c17f8041008a287c5058a1b13fe18b4604c34d1b6a30245074d458b1e1582659c4291ce62e72409c7f300ca019c3e683bd0fe61f341cc8b530e0e382c529890d14b618bc51d8cb30ee61ee43db834b0b1e165c2c98d45090e291c5198a430cc20374409894711560c92659c7f31bd5204e17f879905fa1cf43ac875f0ec239bc6a48e0b1026295c3838a53042610a465986849cdf399c5b18041008639525b1c09b16fa2d8a733ca071cdd2d8e30a87ea92871fc45a987730f720d2c38387590ea639d41cc8b63085236d432d894312de229c19280dd06c629a25b1cb530ec227345058b4102f62d8c72ec5c91591396e72d87610ebe1d647338e7716a61dcc72f8e7b0f6e163c57587590ebe1d8472d8e671cba39dc5a98e5f1cf61dcc3db858f13aa2d041dd8ab505fe1ee41a58707073239ac1b18a8a9cd707ec7358dc89cf7289c577809b0ac239ec2b24e7d944e026a73dc08f0b1a185465187eb1cf306a42c54e778ec21d7c56b8a0f1cdf026c734c61507c61faa733c7590ea6))) (q (q (ReplayFast.packedGroup 6 0xe74177882d09d205d468d4f998d5e2a9a7cbc62f1f2b3dec5544f9382862d127afc54305fe3d7c54c8f9111a63d927c8c9fd137e0bfc2a786310c660f2c1cd8c6f134a268c4d588a5115e20541ba8ef3027e050c5348b490b3a20f43dd80e306960c927c7c7fd1efb212407d4f5f85fe150c7be8f5e9f1b21044124f7d9efa3e2e7a58b1c9f131abc3dc4f8792d61d327c2c5991f071ad43db4f81814a02843144f7d8c5e3d2c58b8f7b8e3e1f227adc6af0d39394e7ad8e531ea13d0e57485e915e9293e5278019002a005c4834e539ca63da47a18a8915b22b5c54f8ae10a860bfc1aa87a91302234c7be87e69e873d0c5778a8b13a629245088ae715420d540fd853d1ef53d0e7a1853b0b923dfe4eb8a15149a2a3457d81fb06aa3dee3d48f591301394e7298f699ed22b6a729cf7b15122b6456b8a9f15c6150c17f8e531ebe3df6316862f15ba1d8c56f4f7b9ee614ec2e48a8d15462bf417f8e531ebe18b43178af70ec62be27bcc59f1eef0d943dd4f7585fe234a7b9c5c915cd3dc65468f4b15453d6e7ad8f509edf3d1c0a24f6d9002217a154c70d05513dae1b287b89eb73d1479c8f5b15ca2b6c7a58a889eb73d6c7b4c5c915e93d9e46889a91e153d6e2e48f5a9ecb268c7854f6391a6268a7b0cd1f0cc53d7e3ce88ab13b13d7601e850908c600344714f5b9e722bfc7a58a8c9eb30bfc62788d3064e395c318863301be035c1d18b491eaf175c68d4f55954617a45504f539e7a1ea27a8cab30b922ada7a7cae51e9b172457f4f4b879627647a4cc110fb53d1e42e8b309e8b2a7c7a1c5c915453d062a185729e7f314c2eb8b4e9e7b0d6c1a88a829e7725fc5f18f0a93b30e6c4ec4f399e7217b42f98ae69e732bcc2f48afe9e6f09ec3804f358ac6103c2c34f338b9a2bea798c6130c2a0062797c51b0a4a12da796cf11082e161a795c3a107e53a561448e949e53129c255878e9e4f30546ab4f2586be011c1264f238b9a2bfa790c08d0112187278fcc9900ea110c33c4f1d85c60b9c0f5422f845e1a9278dc2891dc61bfa78ccee30df93c5e04c85211e2b1c144c7828a9e271ac434e4f11808a01042c34f0f8a4a12026b5c6351ad53c365498a7b037e0d641fa4f0b87961f6a782cf051e132c5c3848b089e0f069c0af4f05962e3be45844f038ff6294a780ce751dff1c2432d4efd962e2c241d08d569df725a44918ef98c5e196a4a1c0311285186e04a861e8c2f186c04b86169d7b024c047861e99e71ddc3c086fc9813193c3d04a2f83560452515c4330961289e325869c80ab029c02a4a2382be171250fc5cd15e9286e0888342942f0aac37f4a138b9a241a507c07102bd282e02280430d49281e3d085610aba0bf406280cf08760c94186893a940719e44c2c1dd130927fe1b28a6a93f707ec5d249f786ca29da4fac59913db1ad43de49d985fe0d344dcc1fb064526ce186830f12c126be321843b1343136420d49958d821ef24c7c6fd05621c124c6c1bf06b20fea4c2c2ad041525f60fc8b9e92f7192c679402193aa00824bbc9d112ed25d64f6897492e327a44b8496f93e225ba4b4c9e512d125864e689609277271449d4937937a24da495c9e11255248e4ee8922923f270448f490993922422483c9d9120d026e4dc809a920b26e44824903936e240a01fc02d007d00d64d88034917f008c45f497980623af202ac02d00a90146016805080a700b4029404b813e012a024c09f0091013604f804c809700dc0254049806e0122026c0370099026e4d9809a8033006404d4017802e026a00ac01501350086509802092ef283c0104975945600824b8ca27004125be517802092d3288c01049619416008249dca03004124de4fd80209257287c01049239436008248fc9ff004124265038020920f285c010490593ee0082481c9f5004102460488020811f023c0104045808a0082021c043004100fe01f8020806b00d401048bf935e0082049c09300410106020802080c722fc031400d917e003240fc8bf103d021e4958086900f24ac40348f7925623da422c92b1089209e4b48826901325a4404480592d2201244cc9691131219e4be8866900325f4400486f92fa21ba425c97d109521064be8840903b25f440e486b931e21aa41dc98f107523ee4c7896091e7263c4794889931e222241fc98f107d21a64c68868916f263445b4887931a221a439c98d10e5211e4c68846913f261444f48d3932a3022206c995081923364ca8922915f2654457489d93422272431c9a110c520d64d088349073233441c4199919a066205fc8cd017d22d646688b490b3233442c4865926e2192415c9371055234649b891e855325bc15441d992de07623cec97b0f39233e4bc879c913f25d43ce489d92e21e72448c9770f3918fe49d863e8a9b24242a6486b920a1532434c9030a99219e483854c8a2b23ec28a440d91a21032432c8d30819218e467840c8613227c184483b913a0c22154c8910551076643481d8907321ac0ec483590ce07620ccc865033120ce4318198817f20ec05f482b907202fa043c835010d209e419808680c720ac0314825904a018a404c82700c50036404800c900f201c0064805900a0032400c80100192e4e3288b929cc318b473046938c961a4a679c01919e539fe0228e7e9b97032c6e547f980521fe25fcc62d17f1) (ReplayFast.packedGroup 6 0x234c10b8215089e114c4188801017602d42c183270b2208f40908a7483b33f0c7e38b1b163a2bfc5578fbd0bd617bc58b8a9906aa299451689ef0f5226044c38c4f03b23f7c5884fed8c763fae2a488d283b3253c17f863511a6152c2a48fe90d0a1d0c418880104e207bc0ec4fe9842e08545994fc39f862df458e4fe78a5a1e427f2c1b71fc720b446a4fdf8d4e3f7a7f0c5910ab93f7e320872d0cea07b46924fdd8e7e3f6e5f287a69f873f1c7e18aad152e3cec58c4fd197a63c2a7e1cfd11f853f664d28fd3987e3d4a7e8cfd11e1626944d588a51b6e30fc40a8f5307360f2c54a8fbd069a2c4c1f98e57047235aa7e8cfd307961f6c4d288a5187e3f443208ce707362a541a6872d1cae07b433a4fd7966a2f046328529035618727eac6770ce60aec1054cf999f214e27e9c3cb0fb6269461f86a71fa32c347cf8a909f9f042c1a14fcd87463f2e0fb83229f93237446a4fc786e23f162c78c249a83152c2a48141166518f64788d1a86e30dc431e8d411e1b2b8c2e48afc9a833d3c7868f391a822bbc5458f3b154135067868f391a823f0e5418fa795563dce7858f67934a30fc7b2c35b0f51350679c8f0d1ece3ef47b282ff15b22a3457d8af90a760d547d887a915ee25fc3208cb917c615bc3eb844f1a813d9678589a5187e3d943d483550b922a22663ccc712fd3d9e7b38aab15463e9c7de8aa89ecf0bfc7b38ad915f614ec3d2898112fe234c65c8be30ade1f5c33f86a715ed3d9e78589a5187e1e947b2c5c915c13c367a78f0d1ee62b5a786c6bb1e8a3ef479c8f0d05fe2b6457c853b1f622bdc3dc834b06ca29d406e8f0b134a243c4528559064e10740f68cea9e1b0bfc7de8f390a863d947d88f67159e1edc2cf83cb073631bc7d78f0c9ecf150c17f84590ade36a448e88d10c5623ac4d4872d0fae19cc39e841d0f1614b42454f659e723d9c66187b90696150c17f87a30ade15cc01e844f18663d9439e87d7134a26ac452889f102a102c1e5839b07ea395c1928ef30372073c0588f8e9f8320144264cc38b922b7231ec371198618f45568af1163a1aec3db859d07960e6c53f8fbf98de3bcc7d7c815135518f679c8faf15322bcc57f8aaf0a860bfc35d834d0736299451689ef0f6e16742cc8a8115aa06fc0238fbd162e3efc42988a5113e048c6748e570c7618f407b80d903ee2d242e58d1a9f7f06fc1cd88c512623bcc4c68629078e0f2417885cf0b9614bc5a74fbd8e4a1f227d7cf391f5e2a0c5518aa10a860f2c63789a51356246c40a856f0ae63ef451c8a0113861edc3dc859d0b320d2c5358a9d037e03e422a83f907ea173c2e5829f05de2d3a7dec6a90d822a9c22c8a9c9f7718d47154fb98d7619d27d7cf391f5e3c2c4d5881507960e6c7798a730b3a30927d7c2ff0a9e3ebc54683cb069a0e6c6378fb7934a268c4d588a5115e20547dac32506ea3bcc1fa8165016606147d9c14701c6210442f4faf85fe150c7d789bf13fa0f2c1cd8c6f134a268c4d5891b113e22bc40a856f0ae60dcc1ba8ef30816075c0a081431f1d3ec631a873f11a6268c3eb4faf8a860bfc2a783cb069a0e6c63789a5134626ac452891b113e22bc40a8e57064a15bc2b983751de600a40f780b1007a102c7c2c13f1f093eb629384789ecb1904354869c99870dc479c8cc3155a2c6454b8f3b1639330e7b28aaf1556330c5504fa79d621cfc3538aa69ecb195479c82ff1eca2c6c4f78a2d15322bcc57f83550a861ea44c0897f189e234c65c862b0ade15cc205839b1a4a0c940f681ef0162201c6d78fa7162e18fc39284590cf23eae2208ad49f5306342dc4fa78c6a1a9c5884f659e723d945778f3b15153d9679c8f65152a3c2c7b8c9a5187e339a7b2cf391ee23c2c4d28c3f1eca3e7c57d4f65934a30fc7cf89ab102a3d944578c4f05fe153c4f38a2507960d341cd8ef3064a0dd41b98e5707e604fc0a181cb03ee0bbc071883d1f4b221c5a4863b04e93e5e21d841a9f171a9c34e4f7185fe3dc454a8a8d0a8633764698cdc9ee30bfc7b288d30a863cec57d4f5f8c8219ca729c5190a710dc679c861706d6394c1b88aa516123d7c5828f0b135620541e5839b1de629dc2ce89f70f753d7e5478f3b9e763e7a1b8c61706d6394c79c8f5f1f163ce41b88f709f231974598870b16990dc679c8f91155e270c5008a3915562a8c2a18f970f4a3ac44c0897f119a234c65c8be3060a0c1c2b785730fb614440c983d106e220c42dc840710013e8e1e983d1169d3e863cf83429f3f0d543d44f919e723e4458d8f9d95323e564ec8b7119cd3e467a58a9519873cf43d483cb198625fa7afcf391ebe3dc65798a8b1e962a827afcf5f1ee22bfa7c2c0e3100a210a7afcf5f1f0a3e2e5568f8b152d3e161e285431f222abc5418c6f1f2e26944d3891b113e15bc1828307138628047c288011472173c2e5882505523e527c2c45d08a22a9c7c28a9c855307e41ce82f104d60aa27c8c3c50a860bfc7c8889d11a622844d187db13b22a627c8cf9d1f222a627cec62f0c6618c417f83c51e9627bc51689d9069a0e6c4508c4f115a230c1ba837307e6050c17782f11002222c13a4f9b8b3a3dda7afc5431ebe2abc54189c3140228e45568f97079631bc4d289a91356246c44f8935102a15cc17e80f506860d2c4ff80f9037e18a467783f507f2)) (q (ReplayFast.packedGroup 6 0x1eec2cb8a8b0a76227c2b7857303ae14442058d2e913326ac40a89a3115e2694452839b079627f451a85ab1cae40848118898863f0c7c1e987d7134622bc4d2891b204e40ae1a582ff07360d3c1ba8a69031a1eec2cb8a8b205314ec2b95027863e0f4c3eb902593562054810c39b03720fd218fc7d7134622bc17f831f07461f24810826b0e3e2a4a811c3a305fe0a5c810c3cb06e522664d288a5203e26ac40a89a3115e0bfc1e5839b1d160fcc1ba8325010a02cc0a3886111320bca18fc5db063d3df629d889e863f1f5c2d5831f134622bc4d288a5137e28d417f83cb07360dd419480b3028e3d1e43085d710110c7e7a3834b0fae268c45789a5123626fc51a82ff063e0f2c1a7837514d21eec2cb8a8b0a7615cc80480b71ef93d1e3eb89a5114a407c7a38c371cad407e17f83a51f6f037c1924f47934622bc4d288a5128227f44df8a3505fe16ac1e5839b1d160c941ba8373010a035c0e5814710be2184437888d101208046a882749d1726ac40a89a3115e269445282ff07960e6c1ba8373064a0fcc059814705863d1a736c1d91cda3a2c7db8b1ca03b006400a8042a0371b8427386e69f6f2a5c58c85ab1f6d406642e888904ea0de480bc0b3028d401e320871d200d40560238492a01f1904803c6a70ce93ede1aa8a6114520f2c7da87d90fb6144c2fc900e9d170dac74589f114ce2a645728b1b06aa1f343e48e8907320af48098b090e4a401c1de4e8b9d163edc570500383f618b46e4874b20053e4631787471f213ede5448355141a29147db85f90bee403e3d4900d9302262c62788af102a059617f83cb07360592745d00d069a40343e687c9057a0e6472c836b201e3c2c2f38e8b0b8216f4034808d14be2c7c809856514a61c94732501383f62ea472b501183f6198a807c5ab1f69403654a8fd91cb228dc74485e71e1539b60ec85ab1cda2b8c54b8b1d201a17cc578858f1fea403c35d8b06a01f1eec1e589d90736313c4618ef306ca29fa806ca97069a3c2c7dac9ab102a268c45789a5114a0bfc1e5839b1f6924a603189290bc939b61b58e6d14ce0dc45724e6d9cda291c4e88a891f6e402e2f38e88986b0b3c61a4165864a0dd41f98ef307ea02cc0b282ef01c621044184e898f9a3a243e44fb785fe16ac1e5839b069a3edc3ed4fb381663eca736c36b1cda0dc63e687c9057a396474583710e4a1cdc03a900782f605fc2e285651e9f14847324e6d8f9a1f2415e836b00ca0ef25c0c42f06e90dc63e687c9057a3964745837102fe01d45c085c501863c1a1b8c2bd1cb215842b2859909fa111c03a84111cd907660ec83711e893cee47e853293ef1d1c3ec442f916a26aa1b8c1d91e9e07641b88fa7085e0d544fb85ed0bf217dc56c89d7142a293457e8f3b15ea1ea44c0897f189e2f8c8038b311f9a40262ed85d716993f361aa8f7f85fe3f3279dc3550f5226046278c4b0f460bfc0fd8f7f17d70c9c2aac7970aaa197a4fbcf3b1f4d10be78689f71e1617b42fc85f715b2275c50a8a4d15f62fac57a9007166220c441688d71096309453a900901ba0d4c17f86230bb6175c68d83a303ee0cac45088a9113a244c623855919d2101421750098bee17e42f685e70f2e14fc2a09008984b165c6125009942a275c3fe81ef05fe15a41a980dd064e40244548593188e2b2402380ff0241401e1e887d90e8e401a804ca4d142a275c3db85850b061b0435480f5089e2b2457b80471fd21a24090885912a5354e0f781f71aa53d6647588549a5f2cc405b87fc97d72fac0fd85ed149a28544eb8623201229d42cb87bb06963d641e588c31a5d40260fd8a4d142a275c17f835301ba3d641938851114233a444e8ac90c5a164c7c18af697d717b417f879703f6154c2a8900914ea165c3dd834b17d540260fd835317d527de4fb8ae1200b172457d49f7934a27dc2f68ad9200a2bd435d88530f6e165c2c98a75159203743118ce8a00b269445289d893ef27dc56c8f4b15ea4014803cfbd15f140165268a1513ae2694452890f05fe30942cb8a7506a60374193832503da07bc0fb83a50bae346c7fe8fb10ab22bdc20e86a919d53ff629f8541169127de7a589ab102a0f2c1cd8ef313ee165c2e48a7093ef1edc3dd86bb13ed3e9e54485c915193e762cb8f7683b30dc47ce81d915062ab455185ed07961f6c4d588151f4e163c3dd8ffd037e27fa7fec58f0f760d2c61c4ff98a9620020eccf9d03b20dc47fc8ffd06aa3e5457a8fd18bda3f42801c65f166213bc5a650018e32018c4b24ffd9ffa2bd458285ed0b1e3c2c3dd89ab102a3ffe1e5839b1de627da7fecf4b0bda2bec2c787bb079627641cd8c4f11863bcc1b28a749ff7163c6054ff99f3a0dc454685ed07960e6c3ed89a5135630fc40a8ef314d216447fc8f5315293fe67bb8a689fef09d444688429feb163c3db4ff394aa28745a74f9d83b23e741b84ff1808e34b27cecaaf05fe2c7454c8b091f3a2c6c2c7839b18162c442c787bb06963fbe68f8e6a9fbf197c7e3c41d0ab93e767ce8b089f871644704c10b0b0907667e185e71f8e0dc40ec85ed0bf217dc5468aa315fa2bec1aa8fbd15f23f7c59a858d15ee1cfc31a87a7130e253c70486829fbf3ef457c835515921ea44c089871312313c4a78c471fde3f7c57b4fef989e0bfc5268a1513ae1cfc31a8d6b0d06) (ReplayFast.packedGroup 6 0xc942ef908f0bba3e367c680e2a13b16ac84085e721373ed43ed5099948a273c2d58ae106aa1ea484bc2ff074e26044bf8c4f115e2f8c2ef83750fb617742fc906ca12b15dc2b780bb01f5424e2f385f31f862a2a848cb2f0f8d423e05885470ae5423600380e2a1171cfc58650898a5e18a2843c5e70be63f0c57750858b1e167453950838db209d2840ca7120a22b5a83fc4410cf541f60858136a0f70bfc1d38a5d148a404c528809f014a1ea44c08987189e23ac19280cf0aca107422090798926290283bc4410ab941d672b8f7f20e707bc5a250718a8e02dc2b9506f88761572836c2ff1efe0c9440480b3206721840a3502d97523f32805c5d903b12f267bf829b179222827ccc0df065132ee4a78890987318b46da4c2f8c0a30ba1b8c5110add0c7e3028cbb194107661b581d9063e2abc54189c514762ab461c8a9f06e23a2455585e71ee530e65568a8320662aac1e58b7d154a30e41a5835914d63dac7ce87bb1542167c2f9853b18de2a744d2891b0ade11647cc4c39a0161f6c4d58815205a2a847ce8a6b037e30e2816c53b20161f6c4d28941205a07c40fc87c9128228e45008a3b13862714383871f16822aa40b1862f1aa2196c44f8d1b084641ae1838b48a05b1f24383871f205941a63178aa8a01728ec4e2900aa0672ab451c8a0113862a0c1e590330f4a26044c3897f131630844758be3102a1f643ed8c6f0a26179c2fc8aa11e7a25ac0fc8d8b05de0fe4312904320cf06fc5355043a0c2042c54e858b0852113c245496b947228044e19025010e25ac821906714d606fc1fa839d1b15419e8308a9ca0cb10a424750638d623192830c5951c1140ce51d8f3d0f5225fc5f187db0bce40ca82fc6330c621ff2816cd8f155139b62f99028863f0bfc0ec8e6d063e2a5c58e902d14fe0d4c1e5904aa0bb14fc2a087fca0b722a462388a711d60374023842920b333a482bc627092541563218674a0a70784145502d952e0d34816504f9002063442f8146a05b2a5c2d5904f16320f2c82989d9160e309457885f318de26944d189ab115e2054810902ca0a722845f18c6f0fb62bc42f390518b2e3822827ca6114521ea44c08c4f079610162028d24863f39b418f81d89e8f037c06b8d1b104a2d2440e82150096092222dc9650e310c7e18f8a99069a0bfc22d8f471502412e1cd90229f8327645844d538a762bca22dca9908b62c6c5328a2d13de0bfc6a98af30a763d1c54080dd07360f1c1e481bf064a22844548c4f197224d44618cef131a176c2eb882d1ec30bc468d4f479532116c58d83650f761ee42cf8ad51e8e07ec35d8b089e8f0e6c72b88a716ce1aec58484291ec1354e17f839b1f3a2a0406e81bf064a22a46238ce9183a2b5222dca6513de0bfc2d583550f5226044c58c4f115e205480f8f7f07360c9406b8f4708b640840a3837488b70d543d48981189e0bfc5328a2d13de0e6c19280dd01ae34940f78f7f12fe32e41e383c91aa6362c57985f10a7615cc2b780fb08b63f026a9c3550f52260462782ff14ca28b44f7839b064a037454080d71a4a07bc7bf901f130e253c47583c5078e0f246c5904b15aa175c2978d531a36234c5a485570816122a825c10b17ee16545888587089e119c44c87a1069218ac7264899861a0c3c4b7431f863e22648258f3d152941360858bf6a0970d3444c5049a08e08c42c5860920392fde2ca8bf6a08f08c423b901ca087312c8218ba0a08b027c051824ca08718bc316874ca0830dd481ac13d0b81409616482d3048d18fe1678b4e880b1ea44bf8be30fb617dc2fc87d91302313c80f88af17da07dc0f781fb00520bfc2eb90091aa620a459888d30e8e1d2c167863f080a0dcc19085589b1740245984899863e226481a85f30bce0bfc1e5839b20461f243839025202627647358a7d15de2284586810b115a162c1ba847508ee04f438f87331b1540961b59024a06330fc4585025a062409281ac5ab1e16348e4d288a51efe407c17f8bc3135620544d188af187e0f2c1cd902107e60dd41b98e57064a0bbc0e580d70f4a051c512885f10c22004446902b04e9226617f85ab146a27f454a83cb073622643d487d90fb626042fc85f7189e22bc80f832506ea0dcc06b8c34863f0c7c1a68d229d1728cc6ee8a4a9a470c7c81a8e8b20821f5469188c50f9a0e6431183f4a0830c7c7458d23134a3c2a81fc4290cc540ee2c98f829d173a2c0fd836b1e16179c8189033a04a1f22818c06500ce0ef43e65025a0623a225d3c147174e09d2745ce8b07a64092745c5ab206617dc7455035a06a40ec703503d8c5e2bb281dc9a51a4722946915035a06a381a81cc597137940de1098d6aa06b0c7c81a85f70bf23a2e1e589a5114a407c0fd85ab0f9226ac40a839b07ea0284745872d143140d63eb89ab102a40d41e990209f4b175c2a98d1b1f4a227a81ac5ab063e1f5c819c9a5134622bc4d58815205940c639689dca05f164c25c502d914a407c17f8bc307960e6c7a58ef307e6395c192837506e60bbc17881ef01ae051c42f8861111a09d4815880113f228645e5c365179540ae29f863b113d409e1a78a68863f28dc4e0900b063d408e06e8ef318aa0c92697c65104fe1bfa18fc9fd137e28d417f831f07960e6c3ed89a5134626ac48d88af102a0dd41b98ef3059e29a444c834b2056)))) (q (q (q (ReplayFast.packedGroup 6 0xea43e387150d762a9285ac00503b22abc2ec8a9f140e3c2c7acc5e70be6188c3108aa10b1e2e6c7fa8d450b061eec2ae80f5019e113c1a58127083a12645358a9d023e3d6424550b38e2a25f2858c34b213f0f2c6c14a07800a281c4d28c3f0f4a2aaa503c0051556076455785d9153e427c5038f0aa15b03ac0c04a0795060d7c3d48987184226044578c4f182616ac51c8a011386179c2fc85f70be62a842ee85df140e1f647928b3110ba2d341d487c7053642ae1b98377060e051a792c35f2155281e1af8a391402270c1e88b31169a0ea43e387150e220a841528aa515523c943218a9d0b1a281a855c2c90e960b4c553824b166a011c54e50a58b3641da84fca6b0bb22a7c78585e70be642667e18aa0a12f13cc29c4d838742360a612ca3b002a006400b893a800b07640028f23000a076484b834d000a076461290978b9a2a32612c00503b20f2c2ef85cd13ae285452690970f522bec61288a111562f8c4ce909f0fb530962e68a4d142a275c2ef900b0a9e27ec57a8c2514ea428c3ed89a31826000a612c5cd213226445f18c6f184a2b9a84cc5cd0a9e000a80bcb4d2155402e2e68f838bb22b62002d00b000a2a645728f8306aa0d4c8568b1a9f07402c0028ae5153229944f785ab05fe07641d390990bbe427458d90a5114e228445488ab16ce23ac4568c47133a0dd41b987c7053617744048861215e3e6c5408f830b322b540238123024206dc80b50af831a02dc0a350a595ca427458d83a7214a267440a8ef315ca42b67cd8a80a14b0e9c17f8325019e177c5328a2d13de1f1c2ee8d450ac21594579859d0b3210745408ad501a2011c83a854508a242947bf8829111e395c0f782ff06ea0dcc83680810322420c6d4509d97520e9c17f8325019e3dfc57290131612177c53289ef0bba34142b288251162110442083750f522b5483680b3131206340c280e3188e011c0915099a01600145728a990b5607641d39093163642644cb8991114a22b44fd8b091f3617742ef82ff114a0c9454080d11532395c0f78f7f14ca28b44f7909d105241d41bc888f059a09d431d889f0a8a3f14579509995ca2a648498b1b0b560e9c2ef87c70bba1c1c84c88a711522d9c4758c47215a0a4c3888715162e2c2432186bb0cea082c0ef87a0a15b2b945328a2d13de2d347cd8a811f0633942cc8ad5008e429c1e390ab966242a629784550921429e0c98189024512362978455091941660cb85f116613e0e2b0855d1f06033c20e8ad5008e41627c1c55d083a41dc7c18b091b8e2c4284cca65145a27bc17f8e571efe0c940f78829019e223c6a285610aca2bcc2ce8599083a2a0456a80d1008e41d42a28451213242741bc90a5916223a448d848d0c4215ba84ec18f20d94266166827521061b6c43288cea127341c1d385df0f8e17745d483a715ca404c58482ff1a0a22c45328a2d13de395c7bf832503de209441480cf1082223c2b2841d08821ea456a8981130e23ac84980e320ea011c247840b0812234a849c0b3016a0de446982cd2105421e45288b0a04f316c0924c5d9012249a31fcba90649001680585ab03b20f2c0028a890c7e0d2c62e87db134a30fc3d28a95204e41ee2ce87ba9cef005c48f4c5d869617cc5458c5d181a2a5262ec3571793424c534463f937e28d417f83a70bbe18fc3ed89a51346229460988af1cae0c941ba8373052e072c05985dd104a20a4404886f111e218410081471aae020413a463f8bbe27f451a82ff074e17e42fb863f132e264445288ad17c60c941ba83730fb202cc61a463f8be62a2c2fb85f90bce177c4fe89bf146a0bfc1d387c70bba188431f87a9152a163c6a28ff50aba160c067841d089e12641928a87114e23ac245463f85fe26044bf8c4f115e2f8c72b83730fb20a9431f4005869a0012446c0b301c5219e00b89708dbb421c53e4005a13216ac17f83a70bbe41ec0018997132222944568be31786395c7bf832513f60dd41b98c6f0fb21f6c0f780b3059e17e40a3885f10c2210444680e304ea1cfc36e889f10ce00148518a4914a229543548ff48007177c17f83a70f8e17745e480030fb626944d189a910a62294457893517860c941ba80b31f022d3484e88248007188c2f985e705fe0e9c62e8003013e29247e18d45173628c406780f51cee048a001c6230be617e42f383a70f8e2f242ee85df05fe427c4048003007200dc50888611f86051c4fc83750246214c458509da0da23fc42090a4a0f716ac17f83a720f6265c4c88853114a22b45f18bc31cae3dfc192837506e631bc3ec87db03de02cc16785f9028e217c43088411096223407180ff04ea1b7444f8867000a428c050809f024541ee2d582ff074e1f1c2ee8bc920f642743ed89a5134626a442988a5115e24d45e1832506ea2d3440480b320da23fc42190a5810606340c280e30c52048c0238532a13b0e9c2f385f30c46427462ecc5d13a63f0c4dd509da12e427c3d48a24a13342641a68a0d148a273c2d5909d0bbe426c851c5f70bf20bfc1d3909f132e264445288ad17c60c941ba83730fb242860688c34a13f17dc2fc82ff074e1f1c2ee8bc9169a20a45988963213e1f644d289a3114a22bc8368374a13f0bfc1d38747059e0dcc38b88b1114a27ea5e4c2ff1791427652289cf05fe0e9c84e85f318de2694452891b1efe) (ReplayFast.packedGroup 6 0x13d409e817b083a2b5403a82af1b5e2c5c1ba9019078e035482c87fd08a2151431d840c9b5f299c4f8864316b61ddc6d75019827a17d41b58375078e416441f901901c61b440578e65012e057a87bc39b05fe2a6458d8355064a033c69281ef145a27bc1b58117037e3bcc4c680d106d20f141e48243024603d487b856901fe0d0c424889907fa1ff287bc5e71e7242fc2b284410b4d24a60018a99163624a487b50fb85fe0c9487cc0cf0ac143de540835507360bfc87b85910ac2033c1928b711f3d43de1cd835505fe2a042a78a2d13de2bcc673898112fe313c65c8d25064a07bc067908f0ac2166c56a817301c620f45a490a388a243ca494c3550736404c5848a65145a27bc17f8d19037e04744c0898712fe26244c58c4f11d632e46238935102a349419287ff0c520fd44c680cf01a213a41e383c9048624a483a90ed024615244248b3119de03fa84dc4411f553ed606785649f5716342ae4fa58b2215825e4c2c7049524a62a78a6513de24a427684e90aca40547d5499583ae420a0b2c59f1329000e7d2800302ca1764544416580063e943e18165000a0dac1e585cd151a0efc7da87db18de179c5458bc9022e43627daca8d0a9e270451b83a705fe26944d18fb5114a304c457834b069e1f1c1ba837314d21c1c09e82670b3a15842ae87bd019e03b43c4832903da0afc03a84f50b89000e7d2816500060f2c2ec909b0b9a0d347da87db210331bc2f39080a13717641a985cd21360d4c7d985df0b9a273c50690a2a1ab0d4c6814c85990a0c927d9c5d91489000e7d283a702ca0bfc2a790d50bda17e41e590f7069a177c00189971322229445683251f660dd287bc5ed0a9e0d4c0018353133a20546c150f58e92115c71d8ca0a1ab153c1e585cd21aa1f6a879c5450add43c61d385df0f8e177438a8d1a9eb30d3c7ac50e3826e04e40be81c09f1f246c17f853b0ade41c4814889f081606340eb8f8e9f4b3e9400281650fea2a5a850c54311a53e960b2800521421fd457183cb069a3d6453f90e3069a0f2c1cd89eb14c228a417f87db134a268c4d588a5115e20547bf901f1cae0c941ba837307e607bc05982ef1f4943be1b28cb4a1d714ec2b750e78d6a31924f6c59f13d9428617f854f2142439c51489eb15fa17b41e5839b069a1f6c4d289a31356229445788151cae0c947bf837306ea436c1f981ef027e050c17790eaa1db0d4c3ff8f7f169943ae071883d110e2d247f68274a1d319243d8869f065e1e82850c54f0b560f2c87390d50fb631bc2f38af121423f0c53f50a18fb617e461d87d914c228a42d582ff06a60e6c86d90c3118a230c45288af0ffe0c948508372a1cf05943fa8004a1c7179c2f990e2a1cb166483b50e3a0a22bc286ccd45216a1702864d0c90b79059600281650f861fda802c71d0ce50a663fe90b882cb0a647ec8a95069a0592691c9850e0505960b282991fb22b846919004a1af1ddc33a4d23853205947ec8ae1152a16ac6914ff7a15e0dd2422c30f0f41059614c854f02ca17b442290d682cb0a6486c8845152a2c6457d90dd21c62c341a68a5d144a153c4d58815134622bc4d28db7114a0bfc7bf83cb073640840b2837506e60fcc72b8325010a04fc0a181ef0472038c6b58ff6a1c72a544d288a507360d347a58e57160a07b4870c6a70c8236ba86fcb130c5e2c1286ec9ab102a436e1e590d387363bca422c299134a30fc86c8d190a9e434c54689ab102a268c45789a5114a0bfc79e83cb073634941ba837307e60c9414e813f02860b0c17980e3108a226a869d0d3053143662d5854f05323dc486bca9521ab0d347da50d3934a30fc7cf50d1861a433e32887a0a19b0c345bc429985323c2a865c047091d30d63a28c34a193069c2e250c789d218a2862c2330d4942d60bc80c301dd403685a87a885330a642f385ed201a2bec2e0813d07961b74861c2ff07363bcc1ba90bd915e230a806d0bd06ae1ea44c088af0bda179c17f900d151a170409e83cb2161403685e83570f5226042fb85f90bda0a642a783cb21862854526900ca18722bc2f390c185fe170409e90b0a17f39642ae85610b8216f406781790186057c20884f5064a025c044839909ba1ca43e750bd853217cc2f38bc9217a28c47e18a489da30bfc76850bd8be6179c85e89f91f86284285ec3551f3e17dc2fc854f201930d60fd8f90880b0bfc192837506e6035c0c88c3485330a642028f0aa16b262449a8f80880b17b450a8a4d151a2b6457d83cb08090a6614c8f0a9fa71c943e74ed1874a3b4214cc2ff0bce42d454a8a890b8204f44fe89bf146a17dc2fc83cb0fb20a647e988b085330dec1ba8299059e362a85dc4f1169942de2278490a16b188c2f382ff0b8204f41e5839b06ea22b4460834d07e942c61cd8374880b0d547cf8981189e1012825c1ef064d40b639286788fff0bfc1d287fe9eb30bfc8254a0784ce1bfa0ecc3550f522dc480f411d86aa40b2002c1d9000a04742e68aa2823b00140ec8aaf0bb22a7c5418a07216a26944d189ab10a623a448d8db7182617742ef8f59023906661d487c705360dca08ec815153e28e450089c31f3629ac85887b90f76163c2cc8aa1153a011c85490b7169a209442090b921762cc407c81b70332047483880e4a1771aec3578aa5154e11643a58c7ea1730f4c1e88b30a16f)) (q (ReplayFast.packedGroup 6 0x2294898c65d225f1e64191512d87b60e3a895c4e3085944a65a5865aa24f18cc180889e968707d45a14e1584263852724c6491c9144961da87150f8d448e319830111a5448601e8b4d2239447e309876d0fd9447628781971661446e115836304c1446606883030649445e1d7834f114a2504195832301b203443cc83010cba197c3898715083e2d1288ac04f09693c563cf8f14a22710f47d55111802e0064020429988a2115414c46018c023282809c3552025443e3a8869ea21b15143fe510b8b0e14946515109888637f283cc0a5013e41e2883c6010fad441620e8fb4a20703040775101a1fe0dca5b8c0dd1a322dc419250ff83960a5c13a50fd839e080287dc53b0ae6267c3d44ded83da37b287bc0dd024143b645889a521d943c642c8920a1db0dcc36b87d8a1d322d44ce50c3828604fc0714d03869e340a836c4150a3e11e27cccdb7123642fa5f7cbef0ab12d4606b905e96972d9c4484b1f806e00ec50c81fb04911ce639b873893ff41140fd8a50884b10942454241807a00e42ba423b85fe0e947cc40d59696346a002c36b000a03545578a8303b241b411d85e70bda17e42fb85f315462a8412085d9153e163c6a28b9b0aba160c06090d9021203b4093815f213216fc28f8ca284830f2c51c8a010482164c3ec858308de2a9c39f874b15522cc451c89c306d6177c2ee85d90b7a17045a68a9f09a20a4c58f8d4484770f2c1d08a830fb626944d189ab128236dc60988150f8e17642e68707153e2a8c8498a6b0b3a157420e8b5113fe426455387bd0d7608ec55250bf88b2427634187970add2d46535859d0ac203b4074855d1476271439e89ff21322a9c39f8aa9165624ec32886ff0dfa09fc5a850998d5e1ef2849c359213d09064d18c130bb22a7c2ee83a10f8e177c4d58815134a36dc4a083cb1472270c8728599154a15746ab8715083a2aa45a6824121262a9c11dc62d17ae1a1411c823b07e5424e3a8909284830f2c51c8a010e7a424c55387490e962f5c59881b907ea09041fb5093a1d227d2841c5df0bba346a836c1d90f861fdc0025043883e1ff280cc2a50f8d321e35e8643190d3c9638887c683b303540028aad0fea07624b5c3590c4b06fc1fc41d981aa2ab45578a391402270c5418aab03b22a7c80c87a51302261c4bf898b184223ac5f188151e7a0f2c7b98c3b0fb231bc2f385ed0bf21cf45508aa31e4a29ac08586250b162a9c227873f15521c7c8218aa508522fe44b5823d091d410e32187a10dfa0c3418784d91275189639e85e7138a042c2c5844f08ea41b4552842912d6410c247862504860fe2836c6410d4e1e8434f830d061e010a792c3cb037e36141fc839d1e49406606a8aab1e7a035454e8aab155e1ea44bf8be3203229ac1e587db18de179c8308aa0a03303545558aad03b22a7c3d4898b102a25fc5f18aaf147228044e18a83079606fc6c287db18760fe41ce85f91e4b0bbc6c54efd8c72085434241d981aa2aac79e80d515562a0c0ec8efd0f4a262c40a8989188e25fc5f189871842120c55783cb1ee630ec3ec8c6f0bce17b42fc8aa1154616f47928a6b0b22405e2ae8fc188223dfe27a84469e4b153c51c8a01008e06fc6c28f25024a048c1cf8b31016220fc0724efd81aa2aac54e80d5155e2a0c7b985e70bda17cc5518aa10b8216342b090612169076606a8aab1e7a03545558a830f5225fc5f181d914d62abc1e58f7318de179c84c41d98f52262c40a81d9155d24a685a856483b336141cc872d0f9d03560018a9901aa0d3454c81d916360e9c53289ef05fe24a458481fb13f6229c45088a91156313c5b388ad188e24d44ce88c30bbe1f1c77e90f10e0e216c4438fc11efe2a027e0c5d915ca27c42ce85610aba03a420e8bd716221d4432487a116561bfc0f38a0a9eff176457289ef0bba299438a8b4d145a06fc6c183c707922cc47bf8ce50b3217c48448ad49eff176457287150b9a15842ae80cf083a047c857865f06f218cc84149299532076458d83a71252229c45488ab189e23ac623899d1186177c3e385d915ca1c1c53389f11efe2a042ce85610aba03a4076843b088625bc03a8647040e3ee27bfc5d915ca439456a85dd074e2a645328a2d13de011c7bf8ce51b0626341e383c905e2405a7bfc5d915ca439456a8561019e06fc6744929925236be2ec8ae4925324a454c81d916360e9c17f854f14ca28b44f78daf0b3a339454085e90bea17c476985dd21da41b459883c7218536be1d390fa92532a640ec8b1b074e0bfc19280cf12522b542a78f7f0caa299451689ef21f216746728a811da603442ee882920ea258c2a284510ade36a448c863b18261c5c3e349298b3231da0ecc3550bb21734849909c81ab000c0028b1d0fea035208ec1bf01c503560018a9916363e7c4c08c4f1f82000c58e80d500062a6458d8f9f1302313c4bf800515ca27bc17f835507360c9406b81d914ca04745168d2503de07b4396836b0f9e32cc6d78929162d36be32186790cea1ddc35e8b2b088924a62eb8553104a227431d880081ab000c54c8b1b06aa2c74002839b20262c243d489811312262c6278c47102a24a42f390f715023f0c54085e707360bfc1aa8c4f064a033c69281ef03da3f34457872d0a9e299c5328a2d13de27c41b58f3915e616ac85f85bd0b8215943e7859b0976) (ReplayFast.packedGroup 6 0x19e4383872d12ea1e9c4c08c13166e27126b4c9c5002600440079199123e47543d6898b102a26044578c4f0c862794315867d136e26c40118d6913aa47844f8916b078a0f6c1f083e31392026c1cd8d2505fe0dd42808373237a0fcc0f788d3017a06141618545166547864bf8be3130e253c4c0864313ca18ac0098011001e466448f89b71362008c39f87d90fae35d46b583cf0ad6143c22e8fe923bf0c0c469516ba2d647760d880110fd21fac8b0876123b706ac11a83489ad326040098011001e247c8ea8d690e7a1cfc4f891db0fd21fb43f8860b12ea396480551db915e304c0098011001e0f141ed83e107c6272404d839b05fe184c1b98b770dae2cdc4ba4d69930e253c0098011001e247c3d181b10d0a084c6b483410692476608583689ad3262c40a897f17c6260462783c50fb227c41ed89c9073635a469251d586aa27128ccc011001e004c49d83510026003c00891d512760ebc4ba872d233147568ea870723310b1616882c4a3af074c0e48322858b0b141f9502d8c8640b28eac0130022003c8cc872d1dd625d28b7c42922de34528e9c4590a65461e4ba915d8fea302a376c9d10a76004c008800f0fd21fac39e85290bce1bb48c3809b12561dac8ae46ed836201b40088095034e0e5c3e486ed05193f2e1d58fcaa3a30eac191829d853a0fca05fc0d7017d473e3ac87eca39b0eb40de91bca39717644ba51c9850e0e5a72dc5911cb5471e4378200a38b143c34151878eda461a8e1c2870e09470614383dd072d46fe1d783f2a0e707dc8394fb7875a3eda8dec7a9187a0fd28ddc60508aa15ba8dcc89305e546de316892aa36b1adc3de51b38ffa44728d8c5f1211146be1718396a35b347c32d4f8f81ba3e3a642cc850f8d46ae3ae82df0d3d46a63a2882ca34f27843538cea9a1b099c68651a591aa206402580dd0859468e38984ed2021468616f828ca33f109c274848aa33b1ea48cdc99f0ae9466601980310d7e19ea8cbc125091214ca8cac4010989464e2c5858d08f5464630885bca0430f24810517581ea042c8ba518f87a63b528c6c175231705bc1fa518987020a2a8c3c76f013546161d38eeaa2db2d340ca8b308b5b07f41d583228363003c008801322da003c00880131cb227440d889f112760e6c2d65183879645b28bfc2870dfd250e0098011001e250a8bece5912ed06c60d8916b801e004400987f1214325d44a1c033005e17648be41b1836242844a189f1065a1fa24a1c0130022003c3cf89b70066008c018916b1302261c4bf8c13105e253c5f1894313ba19dc33c86bf0d4e1c1c38e872d123e24ac4f289751ad618d439f86df0f8e0ec43eb82171aea1f641d984e52241250e0d8916b1302313c0098011001e250c4b8834b05fa0c2c49d89c91cb20e6c4ec89d113822dc41b089bca2d706c41a5917ea14306c41a5917f0026004400790a113e21cf44bf8be31c0e45b2850c1b10696004c008800f128625c417e87590ec21d7c3a9892b0136279431a87a7130245ac0098011001e185430889d52142241a8c0c75120c545fe0098011001e250c3d48970836300cc017800f002600440d8917d8aca25da8bbcba9064545563ad869e8363004c008800f127645dc0d84d9183f636420d8c011001e004c49d894312e20d4417e81b116e224da0d8c011001e004c49d85ad13e2250c4b8835100d600bc016917d036200848bf813322a645540e0517f8afa04248b087e68363004c008800f128625c4035802f005a1ea44bf898b197220540d8813301ea40a42f3833b0fd506c60d883f5078a454c3f5517d80260044007894312e200bc016813701ea41f44ea87a9067625fc3f58cb90bce40a22d6c30b13920f2c0098011001e250c4b8835105fa26dc4d887a9130225fc62788af17c6407c1ba87d90fb630ec2d68404a2f706c40995175a05227528b2c1bf07ea231461f8810a2c31d848b249439286271282dcffd10da07fa4a1c0130022003c8b089750fea250a81cc6310c662d227c7c1fb20b60c9a4a1c00f0022004c8b089751f1e455c4e8879f2072250c3db87b913ba164c2cb834b126e03748ba917b06c627028bdc9cd05fa2fbe0fd842917420c9c3cb8beea2f3004c008800f0d5e1b244958dc7123d40e67c7915713a2003c008801305fa40e461c9177873645b281ccf8f06960d3c81c87baa2eb0bf44a388ab186e0c9283ec02f005a41f28b9c6c9138145c61a78936a2c33e3c8ab9160a2df1e5c2ac516d8616242261cc6bb187227728b5c32d0fd545a609d8137033a07028b3c3390d4945963af809aa2c71a2407c8fe89f1f004c008800f1cb23e3c4ba91618bb2274261cc0130022003c35786c90d8e24ac48f8c391399457e215915988462d127c7c9d522b227c42f98e5913a20bf44d880130022008c007830b127627241cd83cb18de3d644d289a3115e0dcc7c78374a2bb3eec4f2515b8a4217128acc06d00d61fbc3e6830b0779455e2c78e5aa2ab067c3f55153834207026c7c1fd1b1d4546038806f0e75453e2ba8e279c4e1a22649c459008e1a246498490a29b1b1c25c514b88ba117c599514987720eec03a84fd0f91451e2ba88d3123145160aa85c4a287265c3e35141881e120289fc2f307f544f61c882af072d44ee16581d104e544e61d7834d226f07ec89951358c563f1c32d51339282))) (q (q (ReplayFast.packedGroup 6 0xd9449d893701ba06fc8fb8851123224bc674896120fa17642f9897513e245cc3f791e4a0fb00bc019802d0ade18a4227852d09621ed42594edd801e004c008917c917722ec1ea49e9805e45c40098011001e21f461089870f5a27a41b2893b126e03748fb4c3980da27740098011001e247c316802f22e20d944b8893b0f4a36440fd898117ae2e846278c389cb70bc40fc824689cf03544ea853b00da27740098011001e247c31687a5130e253c4bf8cb917762604625898922e226dc4d880230aea2fe434180f901ee085c7f48b3108462194479865b09ce1b542634ceb88b210a486540d580260044007891f005e45c4019802d127603544f4836522ae24dc4e881bf01ba47dc428892f19d633a44b085930b0a3b748a640d580da27740098011001e247c49d81fb0c5a00bc8b887a30f4a36441b48981130e396c6258bed189e30844e88bd701aa30e68fb84ef084641f40188c38a3ef01b44ee81fb1896313c6e48bd706560c9c15383ad23dd45e60239178a3eb0e6c17f8e6aa3e725fc5f18c06a3df01b44ee89b7004613bc8f5c4230062346a8e5c3cb0dd945ee0898348a2eb0edc06c832aa29f181465050a18a8647aa4e4c1fb17de1e645d046ed8e7e1f6204dc52d05da1e3a035c41f0c62197a018c9b100460c0c1808b48805f00bc4e48011001e004c49d839b05fe1bb44b8806d13ba39644e89171036201ac4b0809b006247841a183411302313c4ec83251382037411391cb137900c64e48011001e004c49d839b21421bb44b8806d13ba45c40168031078a1ea4809898b13822054132832185da0fca04dd0a10026004400786ed12e239644e89171006600b429a84b3089e11ac23689d5125614ec3d4899f23dd00be8508033005a004c008800f127600bc010806b12c20c8404d853508d612ca190c0130022003c37689711cb227448b881b123c20d0c4c48c4719d5026e1ec83d7013501ae85080130022003c37689711cb227448b8806d13ba00b401884290f5a26044c58c4b17da313c40a80d513820984115826512560bb43168d15174207d40fe916901ba0c844de917b229d00be008800f002600c449d90a10dda25c472c89d122e200b429d87a9130225fc6258bed189e32e401789cd01aa2704130822b125611648f7402f9cb227440098011001e1bb44b891710f5225fc65c853b214206c4017844f0aea47bc07a89e106860d14119846d07b2026a017c56913a200cc017802d096612d429a85a500d604cc07a810722ea39b404d85e713e247c63b083d70fd947be8b8806d13ba06c42ba8bf9199303d466451ed842609828f5c5fd0ae533ae0098011001e03d40858ceb126d428685089c4a397041c04d50a1a2e2004c008800f0dda25c43d6898711d630844c08c4f17da312c03689dd1cb2274485089c10d961acc4e6892b085218b432d8ba1054a07d48b480d701ba037c27889b71362008c5a68d1b103646965a4804922f3114c2475169989e2fb44db89b1004615643cd8ffd09e23edc68d50a180da27744db89b100260044011800f03f603544b086b1125637245eb842b084630e418183011692200483e832b07560eb4412507d80da2774211842b03f626dc4d8802301ba46947a382a1049930e603689dd03f626dc4d88023064e3f2c06e8f4681ab01b44ee81fb136e26c40118429174240443cb87990c6618c427885591f6e3f2c06a46ed8022003c0098e5913a245c485089f122f226f483e91690b3e27544e691cb13a20044007801312761fbc3dc86ed13920bfc1cd8c388ddb1fbc1ed86eca2f342844f88011001e004c49d8e5913a206c408b9173068617644ba87ef22f21eec3f5857d0b4545e63dd8593145e1faa8b9c3c507b63d644e450a18022003c009893b1cb227440d8894312ea42843dd87b922f224dc8f58343068a0f148b989610d9a1ad46865173837e03748f68ce922e547b642988c5186e3bca8f5c1bf01ba01b44ee91710362004c008800f01ea047c428884f189632e473680210b2627343d084290c5646b28bcc00f0022004c85087b90f7624ec03689dd1cb22744017802d20fa167c03589d5139a04cc21480f51cda24646259178a143003c00880130fea42828f4c3cf169d478e2fe87daa3c345c43d6412b8a8617a42b9406b836201ac09581c1033e0d0a8b4c06b005e00b48b451718026004400791e112ee45c44b88351127545c61a580130022003c49d917100d600bc016859d22d141f62cb907ca29f01b44ee862d03620d0c1a080f50216084c4ea853b08b2453a8f0c011001e004c49d91e1069a247a8f0d1e113d21b241a591e2a3cf1fcc3dc51e58bce1faa8f1c0130022003c3dc87f52395446e35b911aa3c30d444e2517b805e00b41e2833f22f60fda8eec53b0ae9469e2de85290df945860c4818b0fb535a63f687770fd5341e6838b3680db00cc0188d6913d201b43968b209a1b0b9411a4ceb837e037408f406da2c227c40078011002625d46b489e9127606c4036806b006600c459086bb07861c1c38e867719d62cdc4f2862b125626644c8873f12b62f8c70386e10fb2343448451619ad227a4036803300621fcc35d87b919d60d8c8ee83e107c60bec04d91611dde2e1a6b4c033006235a48d351d58f8e466660988c2a2d7084c1a44d69802600440079199123e475401980311ad2) (ReplayFast.packedGroup 6 0x2e8c65c909d0ade15dc3a487970a8a151c8b1509d974632e484e51e5854a0c740318d1b11a6259432b81cf0e2e18ec5a451e18c1a05642e051b78b1e15727fcc5491ff13dbe2dc818f02d63dba8c4c7cd0f920eec5a051878a7a2cb28c1c941114a44bc32f517d8d6608a434f4d678e26359a8b9c623237945c63ec8c3b22c20b245985169805600a43315165937628c4414515b80c6259438b51578cae44ba8a4d15b0b8124de51980170032005449b511182fe03ba46ec41d0f52262449a8c4712fe32e44c3894f184226046258569037e045c2a787a313e602740458089136a02342b2855d019e169c08f8125090603e407b9111149e150c2f4856f19de43cc27685cf085a235446d88dd103e118c4db804ca22310742ae8565037e1ea44c48c47019e047c07b85690f46045c2d3848312fe32e44c08c4f0a9e27cc4da91110bce13b4879842d11aa2d240118a3aa1e70ffc87951118b82045c494400f801e452283ec00f22211ce600787389d13003c7445047801e411a80ec00f2039412600790489e3f003c78f4f1b801e3c6a74ac00f1d29024600780909d7b003c75e4f19801e3c62047c00f011d010600780408127003c0494043801e010a788c00f1e21011600780449417003c5054f2d801e3cb264cc00f19313b8e0078ee29683003c5a04b97801e2e5a5afc00f16bd01d6007807496b7003c5ad4729801e1ca25aec00f16b93b1604e89b51cb303740df8edd024a402440d804c97e3234c2ef84030bba17647644907801e011401f8905120e1c1c72c89231d8a41f48ab859912e21e944c08c4b17e215942598e5f0f061f328abd1570f9a45943fa8970a2cb003c8ab87cd120e396402180450f3e41f4350892b12461c1c01f87a51302312c5cf81ed1276372448f878504bd41f67628907120a41f43e691650956397c2b25165a0fa1f348abce59120e24148ab44fd89fa111a8abc7331cbe111c2b2507d8f02241a762c00f120e24145a0800f120e157427e8e59088e1584022803f02fe1f347628781096d3b163c189069cb31cb44834d5d8bfa1f5a63cc59b01dd2fc6007879f0086011420e84ab0cb61a848db4bef8b3604d25a1c4f509b527861579188920f003c0478041008a024c3e487cf16a61fd41cc896f12e2460c48389e10c3e2ed449b89e586ba45924f0c5c116fe27760bd815e920f25bc8c189070bda1f6c4d28c3f19ce24ea4eac635113d274639e86a4939b0ab414549c98c921a924e2c42b08462d0a4e0c7cf1d8a1592432cbbb08ba131c43249b78c5a155406a89b1136d26f635884b281ab2e7c4be80d4936f3fa4598824705422d324d8c217204a1a124a1c0f90ae6062c08f455583f203560f88b4480db14ec2ac81fb0046108c193832b0f320c0c0ba865d10020a9c412402f801e010c02082fd05fe3954484402383ea0c04193401398f21562008c0dd0065003e03689dd002600440079171005e008c4de836506c225c449d891f03f61eb44c080d513ca18bc6c8870d22fa312c03689dd0cbe39642aa80df23de234a48ac6490ece45fa488c7630fd1008e01189c483771c541d887c683630f1477940d5836203545b089e08063068c08a4023801e004c008802322f900b63598c748047037403689dd22e2004c008800f00460eac76e8c4f118626044e8891f05e22632011c0dd00da277408b802f22e226dc00980110046003c0dd823703f60da40168911122a2d9c455832706561e641cc83ad075e25d44e0806d13ba198438387f50f9500b68b880d513c203740dd802f022e08dc1b4802d00621562019c42917e22722016c06d13ba07ec0098011001e1e6c29d83270042229c0168b6717de2732018d17101ba01b44ee81bb03f63964428802f022e08dc1b480d513c226dc4d880130022008c007842b0852108c4b08031064e229c5b3802d13aa176c68d80330f66250c0df8975023e03dc5a487c90c661c1c32e4033837603544f0802f022e08dc1b48013001e00442ec9186805b1ad4019802d08de164c25a4031936e008c0188d5c9cb301b44ee89b700462fb4627832706561e6c1d68559138310ac8f541bba2e227044e889811312311c0dd49d180260044007802f06c647844b841bb81ba01b44ee89b700462fb462781bb064e3edc0fa907d17da312c03689dd0ab245a43cb865a81ab00bc8b8806d13ba004c008800f01aa08dc1b1836112e224dc49d87a5130226245f68c4f188e39644e880dd1dba06ec193800f0026004401780d512760d8c4b88361126e39644e8806d13ba45c411b87a513022fb44c48c47189e037476e81bb1f6e312c31681f522ae45a432d515780da27744db802320fb10ac2148b4d1036013464e41bb81ba01b44ee89b700461e6c2ac842b0852108c01888191a3601340dd81249dbb0eac0fe832a9d47116461cc5430bd215ba4f8c1130c1a16124f4c47b0b15139e10980f50691035606a89d500260044007891f00da2774019802d1dba153c29d89e920fa25c43d28981130e25fc4c48c4b11d632e449a8c39126e16940df8ceb12c2139c2b78ea30c51139e009800f002201b44ee891f01aa275476e907d12e21e944c388eb13d226046258c39126e33ac4b0854f0b4a00cc01685e70be617a44f884e7089e12c425a87870ef21f9a83ec0d513aa3b7429d80130022003c48f802f22e2)) (q (ReplayFast.packedGroup 6 0x29c0348a4724121ba452185930d8e369a374cc830c561ba424388171742292c49e8be312aa34dc6a48d5e9a6f296c4078a570caa18ac03380690e0e1cec4098a670e7e1f5c36f84bb1a211ba63748c830f5e02b405592031a6e1e42901c6e919061ebc3b987c91abd34ce29d8e2a8dd3203c52b8c830c561ba452588170a761164699873d0ea638a46bcc5f314cd34ce05680ab1af11ba605680ab1a661ba46bcc78f1a6f1c7c6af46e9815a02ac37492030f2934ce40780ad0156022c04685d914c61fd44098d78901f1954641862b011a01a4324864b0d5e296c2438d371a6613744078a670e7a197449e8be31a221f5a699c0ad0156019c0348dc51a65369e6d384170965466637a85bc9a57295c32880670caa083c3838dc91a5628da710c5991c5a1592641d205148e157471080ad0156022c04687f31906294c32086430cce19a468b4c839c421fcc53387f514c64814523855d082615840348655088e1b1c3de834b23322e1470c8c82a33301a49028a470aba104c32a84470d8e1ef41a58e210fe6299c3fa8a630ac202b4055808b00ce0234727920d19062414328873b1a2d320e531808b0112019c032808d018603a45198c25078606fc1d78b37190646641fa520d815a02ac044808d0e0e1c243c78a5b0dea194448280c30182171430e8584a4171944327890508f604442c352098826112a903c08b0112023403485e70be6292c2c185850bda344420b8a4f09ba170432880c71209481671092038fea357a756c15d0b8938863db86bb14a61edc03486c7148638b42ae8a470852357c9018a671816295c3db86c7148618ac3e48e210e0e398432d844f08b224f45258be31d59480e3db862b00d2302c35d86c714ae294c5218e2d0aba291c21485d914c61f2440987070ee6292c32d87e70a7624f42f3904b9972342a6f2c0ad01561c1c3848de49c7f1d4c52d4e2d8826111a70dc8131496382c40b8a529bf3312c48c4c43882613f25dfc5431ec6478a2b6c7071a0d0a666fc8a5718861a9c14c43098602412a14cce3f053215b42a285470f361e5c6fc8a571886294c3d2897f17c617cc5df89811896290c5f6898711d632e41848a470fb61f5c16a8193189e022c044808d184a386c283848b083a1acc2af8a37019e38b270dc9f3013a26d459888310ffa212c0fa90950cbe0d5c20e802308a3033c2af42999bf2295c52987a512fe2f8c2f98bbf13020a645218e3f19721f6c3eb82d50e7a064c62789f3013a022c04489b5011a46ec2b78831089e11443528c250456448c51b880106aa07ec0588303064d0c2607a84291c3628ea14cce3f01ea2efc5218df914ae27cc04e89b500d218ac320864b170a294c22380af0be615743d28a47130225fc29d842918962fb45f18cb90ade234c70d865f0fb611440e68299100a0c22621ce3f01ea2efc5218df914ae02b4055806924061ea44c0897f18962f8c621862b0c82192c52984470be615743eb8a470e7a383c68a4c43977e290c6fc8a571c7e03d490187a912fe2f8c65c898711d630844c08bed0ad202349028a530be6481c52387d70e7a1a746218478a40f03d44f980a9014e02744da853b085215bc2ac844f08a2033c0b9908f026a28cc08c849309d21a84109822b146e15541245205977e290c6fc8a571c7e03d490187a912fe2f8c65c89f3013a26d49028a630be61f6c3eb81930e7a0b5490387071dd605d49048a470a7617848dd8b3107622d32904d06f0ad2023423c869ca40f02b4055878ea40b1cb46fc8a571c7e03d490187a91302313c5f6808b011202343398675083a07b46128e1b148e15846cec0cf1b39386e05480a70a76156406780dd1c35480e05480a7240538fe71f8a470f4a25fc65c8e6c9c7f38fc6fc8a570be6245c2b985770f2e113c3d28be50e7a481c115869d146e190490252078e7a1a8a71fcdf914ae1a9c6fc8a570be61e944bf8cb90ae640a43cb8a471c7e48163d28981189648142ae4e2d86aa38b2902ca53083a367e06d865e977f37e452b86b11bf22efc2f98a5314ae02b405580a7096e12e4227840f083a367c3d4898112fe312c5f18cb90ade1e5c3eb873d0cb6383e383878e9b3f02ac05480a701160224046834b1b3e28cc09c813b018224141188c2504c60d5451b4bbf9bf2295c05680a9014e1aac5df84b70972291c227841d0a76481448c88d117da26242ac87a9019e0d2c6cf8e0ea40b14ec2f9856ea4070d2c09c8d9f146537e605680a70be61e944c3897f129e32e49018df914864814523853b0ade113c35e84b69bf332e45f189f3015a02ac04e89b508b2342c2bb909d0f2e151c2a2873d0e7e1d243ed868914b6064c38e8fe91bf21e3a902c67d0ad21af45d752038be6294c3d2897f1972261c4a78981189615a43e9808d0112187c6fb862d1f8e197c51d862d0cfa15a40fa81fb146e480c22c8a430d962eba901ccb917c627cc04e89b50ade15dc344909d0a8e1514169874918de20040c98830a40314cc31451ff8f4a25fc65c8be3130218b44f9809d136a150c8f190a11d62234c2b782d501f203dc0e6914a9bef022c044808d148e14ec2b78df7078247f62e485bd149d47ee32f8799064d450625b9141097147e620a86fc99ff07ec67f89d89eff2cac7bf51f7868a34341a151ef85121c0a8f5c5f30fae15bc2888462a2c7) (ReplayFast.packedGroup 6 0x260462780c30f3e171437786fb13821f3c17f8399147e06c41cb46e98c82190c12d8a630dd202b4055808b011a1cb43c787950fe21dc2374c6e9134a1994034808d0c86191426e825b14c62d4c5338d111a2e1f5a374cc3f190517560ae839484b71b0452f8ce300d2096c2ec8a470aba1ba42ea8e2d14a6104c20e8ccb0c56022c044808d0cbe196c3848a5b0c92194448280c10b0a30945d781fb1bcd17562ae84130d82297c046864120ee11ec2c187a51496261c4a785d49e8f1c2432e4d278852290a665c25b0ac235ca37ac0a9014e0d2c08181328bab190452b862b0882290c22c86830e7a332a12dc08901160234374806904b6190c32284dd0b7a34aa12dc6e90d82297c045808900ce023452986f50c9219443278a57120a1e940578981189e096c1a58c25041e349c89a8a470bc217545258f47146603742e88a4f16d228fc17f83a706493d1e2ca810513d117563608a5f0f4a26046099125189e2fb48ac80dd0d82297c3d2898117da313c609912522b2037c29d8987184227cc04e89b523ca10a421189c50baa3d1c51b51e581be312c31589f3013a26d432d91e50cbd456629d89f3013a26d401185590bc617848ac5135811a022c0448c2500ce1bd4328820f1a4e1b0452f8a530c92295c3d289811826096c1a5912512fe32e44c3894f189e193c48280af0dd218ac2b280cf0186030401185c1149e480c525854311a60bfc51f85d32269480e3278649232544d63cf862b0a8644d4344856f042617f41a483db14cd44d64f9809d136a1174787cb490bbe346a70fc62b13e602744da86830d0a113c2c58a4b08b2150c2fd845d1486250c3658fe9146d349e52986c114be1bd43248a570f4a261c4a78981189618ac05680ab014e01a420e8e2d0cb6197c255870703f628dc693878e8bab1b0452f87a5130e253c4c08c4b0c5602b405580a71b322e843838a430d9612cc6d2878e84b7294c3608a5f0c92295c3d28987129e30844c08c4f1896262c3278651120a02bc36886e90f3e18ac045808900ce0234612820f0baa1c4c38a825b146e08d41aa89fb03f6197c4d8841d1c76387c2118a470aca03041a24e1f936a027441289f31c3e3ae610a88009c77313c1db8e2182e60caa70fc9f3013a26d44128d1b1002221c18082771071096e52b89050c5602ac053808d04ca096c3658213148611ec344845914963656088858a8bab1b0452f864914ae1e944c3894f1302312c3278651120a02bc374862b13e602ac053809d011602244da808d1b32196c6e481fd03ea10742768a3704b6084c34483ff1692346c2f185d5148e293c2b280c30b811bd652986c114be18ac71046e98d82297c31586e90dea36545298e1f0c92388652d84870e12366270fc6c114be1ba45338d9514a6179c3e180ad0156295c3d2898112fe312c6098be30fae1f6c650873d0e7e296c6f083c50f3e18ac4f9809d136a1c1c37887c70cb619741cc8175054613b41c78fa3147d36563608a5f14ce179c68b8e248deb1bd452186c114be1ba453382991496179c315808d190626044bf8c4b17c61f5c39e8ccb0aba291c68b8a531a2a1c2452d86492415345e32086431c3d332e05680ab00d238b433386690f1d320e3608d948deb1bd437480ad0156022c0468c8314a6190435e8e3b1a2d320e37a8a5b0e12320c89a8d7299071b046718a5e8deb1ba4533864f0ca224143608a5f0532292c05680ab1e4235cc2ae8561018603042e28bb30dde1bd424c878e8dd31ba43e18e2114ae332c5218e3b0d82297c52987070bce18ac3d2898112fe312c6098cb90cb634dc52590f3190538ee05680a70c8a1af433484b3097215ec7874e2180ce01a432486410e75332e71086e9199602b405586650f261cf43608a5f0bce1e944c3897f129e32e485f8d371495388637487070d82297c04580670fc61e944c08c1319961f1c1cc83a11d7228fa665c6c109061ba43e1806700d21cec71685d90ca2193c52389051a6e23762ae880f8aca03a42d346e98dd2203c69b85d9148e15742b286c114be292c3d28987129e120c3cf862b0b4e04c40748129170a295c22c8cca8dd3203c37486c114be022c044808d14861af435886cb14a6295c51b8d370bb2292c523855d0b3628cc3d2835f1302312c61281fb11ba2f5a6d3c8ff0a6534de0458089011a182c695c5cd149d320e2768483013a022c04489b5011a17642ef842d11b630948928062901f104c20e86c114be18ac034880f14a6111c37486cb146e1e944c08c4b1b3d203e33386e9815a02ac3c787e10f291b0605680a7011a320c3748a530c82190c3228d2b1486164c3608481096619a44074d2b8dd2294c7058a63190634ac6d18a4a9a571ba452986410c861aec52d8a570c5602b405584591a561e4c3f98a670e7e38ec6944d2b8dd2294c3208a5708b2190c35d880f0e0e382c531862b01160224046873d184a2cdc4cb8db70d05203e05680ab011602343c787950fe61dc2374cc830f3e18ac0348655101e295c374858f0b3238845258a431e061164328864f120a03046958d370f6a1b248fb4d2b811a022c04486e900d2320c32a8e211e0619443278905184a030c4078a570b32290c2c78a4b08b21bbc69585c5127a293c65c8c389a6f02b4055878f0e7a1d4c3418a6712ab253c4d38d288dd3203c32a8c83015a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f8c6a8865b0e0e1c345a98a670bb627063ed87d71a360f341e791a88903120422d8a57170a1b0452f8c5706ba040c51949bd8902116c52b80690dd206c490480ad014e12e434784b08deb120422d8a5704b6298c2f3920718451206034808d08b6295c324864b09ba096c53184810bce34446114481890228cc374845b14ae192478186f5137a294c24381b1148e1b0452f862b0f52260462589c117ee2e8452149c18d82297c374845b14ae1924781848114661bd43d4897f197201a40d89209148e02b40538a4b0b4214ec3588d4b0add26f622d8a57170a06c452386c114be03d408290fb14951bd622d8a570dea2e12240c45b14ae01a437481b124121b0405680a7022e16942d4846f1379116e12d8a6308b6299c2ba86e914a61b0452f81b1148e27043d2898b102a262462389811896120431589f3013a26d432d8d15173e10ac2118a43090e1654328864f1466241405785db037e0d7406a88770aae2094092881d0099116e3748a530d82297c0d88a4713821e944c588151312311c4c08c4b090218ac4f9809d136a176c22d8a430b2a28cc0df835d0bae329432d8b9f0846155c2438877024a19443278825120a207405780d5009932963608a5f1382120412d8a630362291c3d2897f17c6262449a85db08b6290c2ca8a3306ba06fc4c5881513e602744da87070f9e0e641fa83fb079a0f3c1508f3e88b71ba452986c114be06c452389c10f4a2604625825b0c5602744da8ba11a2a175c24382a508b5270624086e914a61b0452f867d0362291c12d8a630c5602343d289811896270452188651a2a10a42c387070f9e042c1cc86c114be06c452387a513022fb45198a3b06ae2dc406e8ca493831b0452f81b10dd21e944c58815130e253c4c08c4f17da270424080692412096c531879f0c5602b405384b1089e1604344821319961f3c689834514660e643cf834b037e34f41fa4d13873206c452386e914a627cc05480a7013a022c0448065136a023409c81350696033c6b78c2501e2176c19280af0f3627142ac4ccb8c561ba43608a5f03621e944c3894f00d2482405680a70962113c34189c1082e06c45238481011602240468ccb0ca2296c39f8a670c1634362e48a4e99971ba433e825b14c61c7c32949c18902160c2c28417138206c4523808b0112023403489050ca213748fe49c182221202432c41708f51fee3f887e68aeb1c1c5a944818dd2294c3608a5f0362291c31589f3013a26d4525853b0f4a26044c3897f18962fb4475894f19722eec2408a431742345421484591a160a942ac86830d1215d48cf817305a645b2240c08d0cfa120437486c114be06c45238a4b0f4a25fc65c853b00d2482405680a7096612c43fd80f50ae61ba452986c114be1e944c08c4b04b6298c43287c90e0e1c7c2438b9e90cb1fc46bc4481882e12023fdc67d0f3e1fec1a58345068607943658d0c8ff7292c3fd89c110ca28ea22dc0630da2116a432c25b14c61ba438387cf0732294c3608a5f0362291c3d2898b102a2604627853b0f3e18ac4f9809d136a21944a1832b0856108c89180df01ae20041a48825078a2ebe15083f290cb1ba452986c114be06c452387a512fe32e44c3894f13022fb44c4853b0c5627cc04e89b5090e196415281f50da2156427880df01ae209468d880111e2172443249c18dd2294c3608a5f0f4a262c40a898118961e7c315865b173e0d243748a53090e19443278905015e28ec1e281b1148e1ba452989f3013a26d48c689c48ff719f404581e50d9608d20d8c6c114be1ba4529825b14c61e7c31580ad014e022c044808d00d206c420e84131c5a1fec2b080cf1382194448280c101d228cc61283570f4e26046258c4f0cb6197c38381fb0f9e28dc1cc832505fe28fc5d784b71766292c14c8a6707b6320e1a4825706852ebe3748a53011a022c04487fb0ac206c420989c10ca22414612862b0d82297c3248a57083a03a451983570f4e2604625865f03f628dc033820f00d238b405580a7089e12645fc821304bd270652d89c114962ebc37486c114be01a40d88e2d0ff602b405384b708de295c2278c83129e261c6e94c8384b6298c31580ad015635d43418a670e7a1fc43c94baf8dd201a40d88e2d0d82297c3658a37175e2d9c4c387a706aa28ea5d7c1b1083a1ba4529862b1b3d27063fd81b1083a1b0452f86e914a6096c531862b0532299c5a987071a251fee37481b1083a1b0452f8a530c561fec24389438f4a2dcc32f47fb8d82297c03486e9036238b42c68a4b0b3628cc255841d14a618ac05680ab01160224046864914ae1e944c08c4b0cb6197c38387fb14ce187c2f991ff149e46643c747fb84b6243453141b18dd2294c05680a7011a15942ae87fb0c92193c4a181b109663eac24041b18362096c53186e90aca294c2ae87fb0ca2193c48280e90d82023406085a71382480a4a1c089011602340d88a4f04b6298c374856514a615743fd86510c9e241461280e914661b0452f8357019e192452b87a51302313c0118989188e25fc65c8987129e030405789f3013a26d45d792031496150c4a185e90ade452c4868e1f0e96299a5d7c1b10dd2294c12d8a630aca15743fd89c1921a3c820d8c25b14c61ba42b28a530aba1fec328864f120a03a451986c114be02340458089184a0d5c3d2898b102a) (ReplayFast.packedGroup 6 0x311c49a881519be0d2407a811f024634fc0688d5f05a2087443a8873179a417c44988b91af6065c1ea839b1a4a0fec43b82f29af702744da8629218e122441281fd0cbd357e8698d4a99bf0f141ed90d3147d32c60d880a914ce084c5e34c57836202a45338bc78eb22f1a451c74b0fb20b4471c42999b6e393212dc01d01dd02a66bd825b0152292c14c88a306c6295c6f38a630d92368c3de429984b602a45258ddd00ca28dc14c8d45167f03bc0d888448533291c12d8d7b0532096c0548e8b06b2292c6bd873d0362439c521804708522cfc247844f1eb52cfe12d80a91d1606fc4778859024a037451d40a99af6096c39e80a914662cfc5218cb1146e367c5238c5714ae37146af4c578be627cc04e89b518ad32c659f8a4304b635ec39e80ad0156029c451836314ae18b422c86c919be1e3c13181ed0e0e084c658865c9b3f096c59f8a43015228cc0df85f30ad235ec39e87d313e602744da8a371c460d640238d9f14ae1164717d163109e23940929105091d367e0d880ad0156022c044808d0d5e1e4c34e8479081e007472281150aba0f943d98342967f15a412d87d3167e393c4518f3e9a9f391451f4b3f9af6096c3e981b1148e2cfc71187a0967f228c14cca571bce357a054cd7b04b61cf41b280a90532295a10fc875043d0a666e28a630bb2291c09dc59d213102a612d83650be635ec6f38a631ae619f42b480a9014e022c044808d0b3a393c3de813b0272309452186c9019e03d41d78459146e15dc1a681fb1232313c195425b94be38bc52b87a5131224d44bf8cb917c6261c61087d31af61cf439f8a5b1b3e1d2c3a489f3013a096c52585f305322cfc6a786291e42045c2d384830a6623f4812882c9e43096c52585f314be38bc52b87a5131224d46bd87490e961f4c39e873f14b6367c4c38c2112fe32e414c8b3f1a9e18a45f18f21204b0f3c6374f2193e60274418880b109624048e990949a9f27cc04e89b5037a06fc0dc8831105a212c68d90950d02116452186cb146e0d6c72d4b3f8f4a262449a897f197227cc04e90c7037e06e451988311096425422c8a430b36175c523425b94be38bc52b87a51302312c31690250cb613b452f8e2f14ae1e944c5881504b628cc1ae81bf1302312c8128b9f10ee26246238d7b0e961d244f9809d136a2cfc2fc87d5010e20b41fc83f51136346c17981711a9d2cfe52f8e2f14ae1e944c5881504b628cc1ae81bf1302312c8128b9f10ee25fc5f18d7b0e961d244f9809d136a2cfc7908d1a967f38bc52b862d14be1e944c08c4b204a196c12d8a3306ba262449a8c471af61d2c3a489f3013a44d459f81bf0c5205cc8cb513594be1e944bf8be322b1409652f8e2f14ae1e9412d8a33037e0d744c5881512fe2f8c6bd874b0e921cfc39e87d313e602b4055809d0e0e13c43c887f70f862c9438c895f1e4345644164b2585420a9c1fd425b9af638bc52b873f14be042c592825b1e412c960858a5f1c5e295c3d28981189635ec3a587490c5a02744da85950b22290c523880d1a2a4574152900916493c863d28981189e312c31680a9014e02740458089136a023409a8139019e0d846128edd146e07ec6c88bd7065613bc1d683af200138be52f8d7b0e7a1f4c0458089011a1e944c38c21226a292c790825b1c5e1d1c52d8d9f0d6628dc22d90249c5f44d45258a5f1e42096c3d2898b102a2624623897f17c627cc04e8e2f0fb630ec2f385f9010e226c70485850b0628cc07a846f037e048c52183f907ea011c8b7c29f05e5457621487a512fe2f8c4c08bed189627cc04e89b522ba45bc2ac87970fb630ec5d085f922db0a946c5515d88521e944bf8be31302312c4f980a9014e02740458089136a0234067813306c2309451b81fb01ae250c03586330fb630ec40085f9106142262fb9088a2b3463c6a5513594be0a64790cd7b0e7a1f4c79086b31e7f388c6fb4f2194be02b4055878f1b3e1c1c52d84871b353b166af8a469ba7374c1074e398c5a1a12719c5f31c4935ee6bd8e2f8796352e6a58a3e9c3317b43eb4df783621e826bdcd7b14ae18b471e8a5f1c32292c2f987dd134a2504429887f114a246c6db90bf0d06117c22e8a430fa60234044861f1496295c6fb8e4f148d37de52185f30caa27cc04e808b011226d4046854f0a7639b42ed8df70b3e3094519834f17ee03dc2eb89b71d89386671e8a5f0ad23a2c3ec89ab102a352c51f90db147535ee3ec89a5134630fc60987a514be35ec5318d310d5e38626bdc7d9134a30fc3d28d7b14bd388e1858005147d387e4d2891b205135ee05680ab1b8a1abc3fa915d0ea21e542438a5b0e0e18bc6bd87d89bcf1fd47114dd38156029c13281db04c5370e20a847a9b3f02b405587930f1e1c7c3fb4d79878a392a6b7c1b1087638e26a5c1b11c89345e2a185fd1a15344e00d815e9a231f6c675c1930ae5332e1b287bc98570f6c6154ca5815a02ac3ac8dc298af33ac22c8c2fa2c62392611c1e1072d2fde07c86070ae50dc62898370970b32e45f18c2e964b27cc04e83cd079e2cc24dec3cd0e961f6237ac0cb1c660c4448246e987421f1a360c4d90b7912063568b2488b707ec612425b98ae0d7471741b18362291c3748a53137a290c21486f50d82297c22d8a570c92296c12d8a630c5627cc04e89b509021eb44c0897f1896)) (q (ReplayFast.packedGroup 6 0x27cc0338a53036201943394a3786160f6c1a04a338aee2ee463749f380ca019c52986bf00ce294c0d886791b5a37da4dac01b01dd01960338a530e0e1cb40328a628deb00740af4069874e3212032cd7300ce294c0328d6f0ac9019637a8a5f00d201940338a53121b1b0c258406580ca2cfa482c5f7194122e61cc8eea90eb15742b2859101dd205e1d387c689631674056c3670f7902ae68c89810153304c59b4069946e01a452f81b10f42022c044808d061628fc612835523090276353869e80d328dc0338a530152163c52580ab14ae027422780ad0876019c52986a903621a7439e86a10426384452180691466011c2a78d43120a02bc43a8a671a5226944d189ab10a621fc6098815037e0d6459b8125049221dc45c40ad946e02a40558a570b1e02b204eca37015202ac52b806714a6163c5258e11148601a45198047192e21d452d8a67013a123c20e80ad90ea299c52580691466022c044808d015a1cf469489a3182612c2056c359037e06c40338a530d5219dc0f68e111486011c34f82130492159444180cf188e049204ec5f313e602744da88e711ca304c5f18cb91a5231bc2bb82d50326208c51d40ab8b1e292c0338a530d763844521845900d228cc05680ab102e299c3f987930e7a378c3418bab1295205e1ac81bf08b2011c4f9809d136a17cc71740a980ce294c7208069147628cc0df834b00ce294c7088a43146e011c59b899710a643e4092406980ce294c2ce86bb1995019e0548a6700ce1fcc40b8a631ae6019c0348f9b1465205e03380a914ce204c525890d00d228cc40b8f76989b0d9c62640d3882a3c52033c0a914ce034c3f88066993b166c2b0406794c6022c044808d184a019c64e8a5f06a20ebc65881fb146e1b2c52186590f5a262c40a898711d61c4c38a8069013a26d42ef8829169a226c40d8c570092415a658ca5f0f5a260462787130e2a01a404e89b51c760c8c195880906061764652c84301c5327637a8a5e9757304c69844b1966e3092053c2890dfd019e03380a914ce02b405587070e1238fc3c7406780ce28dc2438a3a80cf01a451986550156029c03383611ba60992069ca5f01a6298c25886f58116022404685a5984a0ebc77387a4890f0ebc89c914281a7034c52f421d84460d0206dcc4b189e44c2069c0d314ae02a45338bab0d62290c05580ad0eb21e4438386b3146e243452d862f1eca2604625865b1a2a197420e8a47090e1572069c0a914ce243452d862f015a029c3d289811896034c52187c90e0e196c32e841d090e12e43658a371b9228ea069c0a914ce24343d289811896296c31786550f921c1c32d8d15083a0874523406981b6298c0458089011a01a41d78c2480d3034c06d8a630962424403444b18152379453340db80d22d9c4c380db1022297a06dc0a914ce034c3e680db011a022c0448c250732034c034894711563a0451b81fb03622d6419140d380d22d9c4c380a914ce1e943f98a5e80d301a452b862d0152299c0d884b114c6034c2d287f314be1e946cc898113161c1c3848c4f102a296c3a986fd14760d74531808b0112019c032808d07860ebc5d2832319be173451f82fd0fda293c2dd83908b4b298c0548a671bca1972069c0a914ce01a406984b114c606fc0d8809d011602244da808d0f4230940fd81fd03ea0d3c1d78c9d0bba177c5a6889518ae231445285a507fa1bd42e08d370bce246c5258d0514be428c7278a42993b022c044808d1a5531960df83af18af0fd41fd82c705e52f3e1fa83fb169a0b1c44a82f28963034c0348a570c5a02a45338655121a1fc43e487070cb6107410e40d3948e02a45338ec500d2295c3168bcf14be0d743d58989188e261c4a7890d14b6354405680a718ae290c6328b9f0cb6121c20e8423097212c4365844f146e1a244be81f1047a034c64e4c65815215d45334c57948e02a45338ec500d2295c31685751a292f3e0548a67121a352470d87071ca21b1c693865a8b4b27cc04e89b5069e0ebc88c8f0e81b71fbc1a587b906b236ea034c0db14861ac46528bcf01b6290c0548a67022e19543ac81b1015a029c034869d18ca11a42d2844b09712f3e06d8a43011602240468ca514be2f3c52d8c5706ba08ac51b8c2517ba07ec31780a914ce02b4055865d0e0e1d64358878e979f036c521811700ca2f3c00e843301de15925e7cbcf16c13296054887514cd08762ae8f030ac9036e0548a6703621d6406d802d146d036e06d80a914ce21d452f835d0f5a26246238987184206fc3f88a63043a011c72d8123024a092405881fb0bb222e604e89b50bba177c404884301c9036e0548a6710ea297c3ac80ad01561e4c3598a3706be2f7405580ad0152299c3ac87930d6628dc3c887071172036c32e48b9815602b40548a670eb21e44383887514be18bc3d58a5b130224344888c1314c60f6c6ef87c690eb1fcc652472b8c66072432e421d8152299c3ac821d14be084c0d886af0d3d08766588a43043a011c0548a6706ba084c0df87ad130226244c58c4f188e205409180f510ea0d241e283db07ea28fc1cc83a10e56298a43ac08b011202341858c2513b228fa10ec2130caa02ac0538067146e0874186820f1a4121ce69d821a843b02340458089184a02a4533835d1962290c109867d13e626d40df87ad130226244c58c4b189e) (ReplayFast.packedGroup 6 0xe5c16f834896db1d845b64fcb8b1a3f2a94ec89b18ad4a6e1138348a53307d45a4529787c20f8c00c5295844e0d1a094c56502521572949c6b908d22ce2948c3db16f54a3e00c847124a148163b69204a51b0f8c945c107068d33463ac8cd0a513136437e528788ea0112929c11324a54a168bd8349220a494c92e9281008145ee1f1917aa4f30ebc1fa468f88ee399c1eb83d90d1d49d693a9278a507368c35044818c821202940c4750d4949fe5e0927d82224972515cb350b1a146c515527b85b61e4293cc1ad0a520ba493bc015003225ba93ac529035a0ba400b52738eb61d7470542b78f261e2c15b82faa4e321bc412526f8c2a044c34d858aa4db13648a54f0f9e1e0e3a935c47508ee005402252698032005400b80208d1f480c52f868f0b15499e11990470b15499605880fea4c71d7c6d152618ec21d7c83e525f95962b4c6ab8acea4bb1934325804098930d7c02387ad1892048292dc35f008e2ec292cc6b90d45495e1f09090a4ab146423c52538eda1dbc70552519e62162a927c3db0fd949363ab924b85ee1e3a924c53b1b51491e38086fd03d20a2a8d4c7472351109627484249f771cfc7dd519b8a76466c3d252459d0a1fa43af8e0aa48708ac1a252418f121e0415f523f8b8216f40aa84d100e942ee1d788c5132e26948df83f5166e0a848b8816f217548f61f9923b98aa0c8a91cc36506c6014291bc58f0b053b861dc8ee0a46b1b342cc923386c61ef2918c5990d8e3942917c73f1c3a35aa60fc9d90c5a307a916c69f1f5a1a82915c1ab035a3a32914c285002d489e3b787e8a44b0f5c00b52238f9e48861dd921f877201d290ec7cd0f920eec39c521b897a2d3a90cc5cd15cd485e3f88064a42b0f6c51b87ed06920d845174df38c5e355c3848df2a42711646d44d018fb230ec6804baf854e2eba14ec2a3053948463aa87570029483e907864f0ca2247a907c6fd0e060b8c3aa8e76a31303a464e406580ca4622007c065001d41f6032907c8e73019439c4e8980ca3a22823c065208d412603290489e3f019478f4f1b80ca3c6a74ac0651d293c660328f18802f019400b401580ca005200cc06500313cc60328f309933019464c4e6780ca399a771c0651dc5397e0328e5e92f701944bd4b4180ca2d025cac06517292e5e0328b9680a30194028405380ca014a5c4c065171101d6032807496b701945ad472980ca1ca25aec06516b9483629d8b2ca41707f45cf82a70645481e358875b240b11b4351520380ca076400a8019002e011435151ff8c5a196a6d8c3611b6147f638f87009e8f18bc7a351f586c23f3a8f7c34f22314796322864712e1219e032801910cd39f6032860f0c2239f28e9c7fd169a0c0469b519f8fd2368c1a45199878a1fb28cbc0650e521bfa8c6c06500ea13342de4e7780ca006473b4dad80ca0d143508dad0d3d45f629185bc9dcb06b47724fe588623f94314515d88ae14bc24851598fba36e471c514b8e061bf4171828aa26b019400b801500322422896c6fd225a1c02898c0650ea63c6438087e9225b1944895c2e10515447628f841509b5135600f84d50519442635b869ea20b04441a450f9840a3c72873c095013211e484cc01d022942463b787ec9c37068c70d50578c5a3452829c1ad1fd14076214848a9fe718bc6ab87090e8e19746b3817505462d342fc8b309fd306942e04fcb88d6160a7cbc2f904c53e3e39f8aa89eef0f8c1f08c249ebb44ec4438d1a9eb703ac066410f821e023a79fc517212d0406080808e9e43001454d4f1785560bea787c2670dc13c0e7038cbf0dd13c062148e609dff08cc34f4ee791a6268c3ef4ec585720e3a745cd1b110e09ca727c4590e7e3982726c6e9197e3c2a71fc62f1dfd38be26c84789c472ae40fd8a849c37031c0af4e1180ca1fac6d687e69c17019400a907c9bef0b843824de78bb22b726f2c3c10b79378e11383409ac303741a78d609bbf07040e1817d009e04da6eec17f0785374e1b1839703c208d26e2c3e11b891da630987690fcd37163b587e89b87019400b8019002a25d26ddc4b5096e13e42254dad83522e226d1c2e703b301940ec4d9f80ca18547988017002a364602180410691363e09e83969b0f0d4c7c74b7186ae2dc26bdc6d11e0135d63868d8e94370c3c50d4d7380ca05e403a4555805215524e2c029138935be01e914a80071f4c0014d5f80763fa26a7c3551b21352e4ef8ff29a770d348fa4d37869a3f2a698c72f2211349e2038f5c9a4314a478b4d058c6a35d266fc75d22f9332e01e911c845f19341174cb18ca247ba64bc76313911006200912a990b0c2c896499585362652640c6451f2d310e16f90529757147c6e14b9d8cd2310a4f0c1e713c127360ee89cc967f019400b8015003224aa533cc8114bd298e2368f128063031c0184a5f80ca005400c80171415294e54a822b1619291e07480cc93e701945ce41d9802e40720d8cae3163a39b45784165841619e2046c36502c9022e6278e5680cf0f143ec406580ce294c4f9806514c617646b78a46811323ec598406580ca361c0338a530fa61f0c0d8808b011202346128a5f0d7e07646a74a5f80ce294c7058a5f0f4a26046278065036219d40f68d251a95296e6c6832294af0c443d04a4b86460cac521c30301c528fe3878b4e9477011c1ac824c93e7))) (q (q (ReplayFast.packedGroup 6 0x4f46fc927b0fc6183c95e87a105fa032c0af809112ea00fc020890902ee0e8419683751eee04cc457893711863bca981d3031446199c9af860f1cca1f8c3e487b10f42171406583e1252e4d129b0d34312e94d7e04b8e65263942c617f90b09ec718d47b186ec978b2f144e353039446199c3d8927b8f4217042de80cb26b5288e511927b0f624b040ae935b0b7a0dfc3e7838907b64c0c3d084131d7a4d762c78f10a607179c1e2841d26054d6e7328411012549ee511905324f61f3c9608df902f615840af84ab003a32cc22353599c462a6a7c7cf8f154d4d5e5828b1316322b44727caef161a1c247274f998e7e1f7c7cc89a4a6ab182400c80151e214c0e97f87db134a250461f9302a6a712649a8527b9446414c93d83e505d20b6c9a98099269a187c3c887f71a8a37e4960532fa65e3c2a9a9c0991cca16f29a8c40f08f14d3e0638114a6972c5439f8b0ea63f4d343c887af0fed49ee51192c1034a37e49a5860f0fca1f8c9a6927b003200540af8071263d4d3625484f90a714d2e51192c1034a37e42de84f508224c7e98c84469df71e24365820d077e0afa511ca2307824c7c77d534196122c5c31792eea6033c4475e4efb8f62288c9808efb07821b1c22484130b8a0e243d04efb9df60f1420e93411bc94cf65b98d7a9df70f0498e841d1676006400a8dc3089225a449187091df62d9c4c387a50d8e219a980c3d714470f0498e87b114464c041f283c1263a2cec507933d0b854c061e0931d07ca0f0459d8a0f26024d2600c9347802a4d166e193438bb225da507c019002a283c225524988b249229a0c5e725fe1f6c4d28c3f0f4a4cfe57093358bb22c62999c9dd0f9d288e04a83c10b8a4ccc2de933d266a12ac04c8a230c3e161c70d817b0f9d4cf63f187c8a6670f042e293330b7937e60618df8a667025499a82db05d24ccc3c886c70fc61fda99dc5870c3d4ce62ec8b1ca66f2ab44ec8a96a66b1124226801d141d4cce25484f90899288e24c840f08911ec651187b120a64892998c3af1549288e3d89053002e288c33789f3002e0b84323830d03d54c9e2bd847894474c9c511532f9f5e424a996c9990dd1288e04a8a2300364cb425585611bf24b02996c095003e006c223807102be4b02993c6512649288e3d8801f14464c9c323866f265a005c0ad81ad0b863994268930aa65b0c44172932b850607aa994c3dd07be005a993ca230f620f042de81ad24494c7e3e7837f0b89288e98f86bd14454c9617482e10dfd4c8e4578cac9447007c22583c1263a01c45114c95992a2c6a990c2db05d21f8c3c8531f803e111403884f514464c760d681a50b85288e00d8a22a6370f8c1f080169bf305e40af47b1812e1ec404c8df907c935b65798b111ada2b52986cb1d162a48bc5874df99bf21ec404b801b0c1e16f48a484c902be05e498693198956158298bc2ff19594c3600f90cd088d37e600f8df9261a1324985401380261e92078c137027205f407853158c6a1a12989cabb154e434c53c531195be18d456e530f956a14ec55945bf803e006c2df815f00e2111425584990b054c3604b87b101320f946fc87b1012e007c00d930102be01c4985c6bd08894c262ec8ada9bf31ec46fc53018c1e170a6fcc3c10132025c59d83e48f630c445bc801f083a4c04363844700e613d427c8b3b0b7a182429485e7196245241bf87cf0622295c0f287b09aef25046db9309260d1ec63578e750d921b1c04c83c505f61e443d8834501ea37e43ed89a5128236dc983930915a62bc458a8d77161d4c2673a8f04a60f2c0c5748b0115964c1622c8d049e0b197c6bd8aa903f62a4a6fccad5163a2bcc58884591e0a37e42bb5301a2920dfc3e793010a4232c420e83db25fe179c1e287db134a250461f87cf083a32c4981c7a516262c1471f8b18a60345241bf83db003e16f426484d7088e1ac4365841d0f9e0f1497f8c951e7a3d4c4c0897f187e312c5f19301162a1bb458753018fb24bdc97e80291af6296451090bb155132565898b05161a2c643768c951af54bfe58d8b1d0f4a2dcc78252f79cea4bdc97e89432117422c58952fd96061cfc58052fb96362c745578f3d075e46f297ccdaf16394bbe9778aaea5ef1f644d28941187e197c3d28b04a5eb379c58752e9a5d22c72979c943160d4bc65868a9125da2c02977cb1b15322c24976c1fb12854bae17d8de0a5d32c6c54c8b091e12353c55752e7963a17cc57852e58be62ba2971c5f315d54b8632687a09ceb39d4581863516014b7e3238e44a5bb17cc57752db99b61f6a96cc62f12854b5e1dd8074a5ab13e422252d392ee2dc449b52d180ea134478c52cf8352068c1cb52cd83f60d3412452cb929238e2964c6410b0e1614963c52510c94b1610b92c38e861a1293bc01724ed4b068a48e650b894afe2b280cf0c7d4af63e687c90e4a1ce40bd817f257745242e28e650ac94ae63aa87571c154ade3c8878b05ae0aac35f82faa56b056c2e052b3860e2272958c7630fd922f645e83d4a55f1904356869e9f2704fc7c9525988de4962956c6150c260762955c10306d14aa6187830d120d4a9e0d3830b072e3b94157828ca50b185430992a504664a143cf830d250e1a92942c23306924a142c0822ea54b0c3c00a8233220943a61d3881721d20dd2951c30d011d4a860ad8b3ea53f) (ReplayFast.packedGroup 6 0x2aec79e87a7279b2dcc5eb53cba786370a9e4c5870f4204443288040a78f16f49df85c4a78b3f0436787511b654f0e00a8e77226a219c612931992460e84809507d8b824c646b980c3141f34bc047445ba78a1b2c507845a9df7005483e8348941f0c34187893b12ea247c49189090742404c4b8445b871204d46b486110ea61fa49e284ab0d962cf43d0865108b6283c21e856100ea37e42e286fb1df5283e1e08a0f0e02171416f93c288b701c4225856101da03ac1b4845aa78b0e2409a87531f82111c37e87010b8a01c4039879f18864f0e70d8348a77b342c55d53bb95e22c3c6858ad2a6af2d24841515395222aec9718f72895b2bb49d08c6e88b70d0c1a08041045a382a09ad357274e4eec25586b108b61b2c24c84ad07124f041e085c5089601c478380c30036069c70d85e726ee161c30f8099046a0d1c1a587cf22a60e649de8135157e29f47858faf1b094f069608561277f069c6fc53bd8bce107422583c100e213842e281a71c36161c30f85010f4a25fc5f187db0fae4e849d5873f25b2295450e89df15ba2a4455d81f90bb63e8a9ddd357088e4ee665987cea76f2f8c6a653b584660d229d9c01520fa07641a45357a74e116c1c493570d96366a9abc5e7083a3f0422392ff00e213842e28f071c36069c0658d9b0d664d5c304929b2321325664a87a5130225fc6258be30fb61f5c9d093ab0e7e35ec5875357a6ae39d43d28981130e25fc62588eb17c641e43ed87d725fa250c32d8029054a4d2c6bd8a21157a2bb4585914f2763177c7d153af957e2c145898a9516322aac317870919fd4eb655c8abd26b218bc32f53ab87962ae29d4c3cb15754e9e7bf8de4a74b3f042de53a387962b0264acabf079632529d0c3cb15794e7e0fd8aaca733183c308912ca32300540af4f7f8b7a4c6404b8e6488b70e249cc8d690c22183c9cf91910d9610747bf8b6d1cfa005c00a8e7712d2248c22d92d8a73f194c0f4801703ca1d843f4878905d53dfe20e87a10f620c3418789710122023c7bf8974a73b176456f539b8e1235ec5b38987265a1e9455f519187124e647e0844700e217148c88a22a7331ac43ac8fc1088e1fa43f6807100e617143c486110c1e057c718801b002a0a4417586910f414e5e0fd92d8a72b2b0455690d314fd4c2e35d930aa7270b8416d82bea7230f743078018a71f104c722538d8d7e1b2c223538b8be62bb29c4c7a106260c44788503da07a2ba29c3c6ed25c54e16188820ca7071c0c37f84d70e7a1f6493b53818c164e045c487e6a703182c2c1438b8716171a9bfc1a91c154de66948ab4a6ef0014561537395c614ec578535381224dea990cadf15ca1bb456e531d83520694047830f0199366e0028abd15722b0455f93590e12366a985c6c7088d44b66e18e7d1eff006400b801512d2248c3848ce31df13cde31586a51ce9288e6e5815e8f630c34187809287130f143d88a231e6e3dfc333866f264a44b421d905307124c2c9ba809326fd4c2e91f85c105020dfc37f877b8ef60afa1c4c3890fca1bfc1c387a0871317041c48c62a25b3dfc35e912d035a3cdc5118f7f0cce4c9498587b1078a4d94895852900324dfa985cf7f0cce3cdc511912d0fca1bfc1c38c62a25b3dfc98585bc9eff44b47bf90531e6e4c749bb937514461ec41e2932108661b1c9b95321a0a64dd42f383c51f8244ac2e2873d0a5249d41c580190e0625849be862b0c922cfc3ef89a51b6e31cc9ae9268a25b414c79b931d26ee4dd451187b1083a1f94305860f165644ac9a989f31f82325c59f89230c5a4c848968922a6ef0f5c79b531da0a63cdc51187b1083a1b045b4923f0b7a0244491809305023f0498e93770dfe18ac363912d10cd4dde4b7809101260f1439e86c71c7a219a98ec3db1e6d3dfe79b8a230f620f141e0931d1d5a16f47bf912b0fca14a400c85e708921b1c9bb512b8e020e2c2e24f7f85d22cac0484f379e6e3dfc21d87b120a6288c3339325225634841e2937926ff1aec9bec01526e54de68298a231e6e199c99287b1225634843f187e50dfe4d3414582ab0f2144ae99285c12412057c037912b0dfe1d4c1f24f7f94463cdc33393250f624de40d68d2100323dfa9bdc01500324d0a9bcca231e6e199c3d886c11eff1af47bf5209976e00527bfd36526f2111279bcf3720a60f943d88a232412414c79b8b3d0032005449189f3008a325c59f862d083a4c643f28f7f225a4c863638970a25b006400a89430d96116c48f4f7f9efe44b422353198b7a17047e08df926313cde3d88a232412414c04c82e91e6e2cac7bf80910956126425485611bf203042e08bb32642187a904c3c1263a3cdc50785bd1a4214a4904912d80e644b2507c3c1141e17129bcc07322953cde1748f3722594dce4b785e725b625c293dcdb90dd9288e511937324f54dde4b892db12dd4dd600a85211d594dce3338e44a6e32da49ad85bca6df1bb455d82ff074e43b440b536d85fe43a29b2c4f5082211129afce0b1946162a985c4f508224c2a93dd35f1446199c93d83e5013239949b287cf0b8a05ec9b5c84502bd4da655f8aab05fe0dd29b2ca230d764d929b3cf5914fd4d9693d935f07ca0b6c1748099269a37829b1cb1b16262b445778b0d0dda1164981cdb91a094af662889baa4f74d7c51186670f620f14981843b2582)) (q (ReplayFast.packedGroup 6 0x4d41c493710bce3d3c7568971125625a4a028f1f026a3ae49b88f4f1d5a024420e8b5327313ae609a866714ae3ae2a1bc155078550b668587970d114d4e2de85c109ea055403a4eb98cde199c9e2813507124dc42f38f4f1d5a17148648971127624ac4b48155280a1afc35e891f12c23ae478fcfdd12dd3ae64b88635120622fc01a85e7242e182c017897500421ea422c9353130e36a478f894f0bbe151c2a282930d12177475c8824a80b01040219404a78b50b435386b10d664f12a1ac135247e0ee43e7543386aa3f6aa16c6a7026a1ac47e086b31d5a50bca16510d9662151c8865431a5b23be4384939ea85f193452b542d883a4e5aa15c27d03d53a660fd834d0e7e460c74c539792e224ec491891f272e25a2129c25305d54e7e9cf8a96996f32dc4e7542985120e5aa13cfdb12dd2f7e58c8b1d161e2bc458a8ad30f4a18d45ef54259af62cbc6ab52a996322a5c587873f2551508e5828a8f25fa4aa2a10c2d90f21507ea0e8943267d50769848b06a837228c5a7532ba656005a954c35b1fb5454e33387a088931d4c968428b9cda2baa09ac1350d5e04d4224915325521b1c9858fc100e201cca0c858f0b7a17148648f070c3e006c6e580990eaa0a2a30dc0990c350a2e1458700a8334f1c2b0541784660d02a0ad34f23ed50069e392c11cca4f5e04b8df8a5530e2409a915325514f565808a9113b22a9a954c6c726161fcc6b48fc100e217143f486110c1e1d848c84449826a454c3638448a2a71aec09a5015a7ae2bc27b3c5d9161d2e062e290c91c6126ce6ed8b14888b0e841d78a9a826b04d435389b31ece11143e78399202a2afc5898b0d16361cfc960813d15560bfc5c0501593663d9c09a84450f9e1af4960817b1c361afc79e901497030f2c5c08e06a02b4ddc00287a7157a2ac455d89870e7e18d44a78fdb1a0a31cc2f3844f0b162ad27b3c1350d4e3d9a7cfd2a90f413d9e09a89b3088a1afc3e487cf0d7a0e643378667071210743bb8cf30dfe135c9b28267055e3c7c621817b02fe17042b085e71ece2afc58d8aab07960bfc9ea8f0a9ecf3d4c4c3897f11d6253c65c9079000a2ac45428abb1ece16442be8369068d3d9e56189c70bce187c55a81831a1642fc85184590f2e151c3a485c39abe1a22222c9b3026a1a9c35f86bd28023d9c1c4841d22a611140028abf157a2ac45428abb15862a6c1aa873f1f3e3f6c4c385e711d63f0c5368621202916fe55e8b151526424c53d4445888a179c0029377157e2af45428abb15360d547ee4445888a01c49b285bf0b86386c718858b069211ec04c8234a2a726cc09a86a70d7e1af47b3841d22a64ffc58d5153a82a1e944bf8be3095a4de439f9152a82b2b0c58e8b1115322b5457993fd08b21e941d0835b130e262c47588150916123c313823f07f5049e1a0812706912f7e39f8bdf18e5504e1e58ab0a82325fc5f187d7281e1cfc97a540fa73a2c52a05c7db28164e82a06c1d91c160d1aa05c73f27515026292847a89d313a480a5407957a35ac55d540586960d1aa01c0c7008150067b380971cca43229ffcabf07964d8a9fecb1b162e2c443d28635130e253c6b653fb95824fe62ec8ab2a7ef4b7458d4d539aa62b927b3c1350cce469c4d986bf27ee4d347b387f727e93d9e39e8757242244d493b8e7710ce3d9c70353f7826a199c8ed87a0a7eb4adc37f53799c0e4de28d3c4d7234d4d7e9af8d950f420c3404853f38be62ad29f8c351155d4fbe89a8f0b24ed4fb60bd8e3093672d4c4d953eb8b8217143078e64a7d30de41b993df831e051a4d9d3df13654f9e1bc8375059a09d29f2c5d915660e9c2ef89cf15662b745388a89102e11741af911927c713c483a53e18bb22a7a9efc611071235a29b5c01502a64a8c03a4bd19786270a4d9d3df026a199c3a9936b167a48a422086bf0d4e0e246b48ea50bce1e8417e830f17a226cc49d897512120084481803512e2247c4958ce706a20e84743898112fe18fc2ef8c4f197202c42ee90a320e94f7e09a936b08824b046fc85610a9e199c1c48f7f0bce182c2d381170d7e1a9c3d08e310196058c17e830d17a226cc49d897512562424010890312e2247c4b48e87074e0d548c2863f0e221c3c0588f8ca7bb2b7456b8d0b15894f6e2ec8ae0a7b3037400953d78bb22b5a9a9c60f26a625d29b5c1350cce1af49b284450b8a01c49b553c1a4e207fa9dcc1730025282e52f822f14154ece3d08c830ca24d3e0608040a6771bf417187028d0f2bc45718aad0d0e29fa98fc20303d54a8e3b5827b0dfd491e0ac808ea3b70c3c951507da766089c1a0834906c24d3a7bfc7ed0933112c2de445ba7823dfa225c5231cc90f067bf92c10ac218446fc413588b604d49dc938c826b04d49e286b1093212ac1c4845b16a63dec3e78777078210f42b093c720fa05fc1de84d71a5e0abc8cb879f263e187c04a91da8783112c1e0807100e616f42e290c9248e3c1c063809926754f562178372a79f0e9c1bc531f8b0e030478852298ca248a437f445b88b604d49e7938d0d9601c403984f508924e942e293c721923c1c00d92110e020a2c2b0809905ee4c7a507d0c909a202549e985c10356033450792eaa7a7053c0ac8a0f00e94aae1a48341255601029e7c45b026a4f1435893cea7a33cf47ed53cf883a001455f8ab926b2) (ReplayFast.packedGroup 6 0x4bb2197caab16322afc1d39438801f003c19784110b7911362268aac8f5f18243068018889b2b4c5718a97160e361c53f438987123be455443899df24044549432f865e35240078411082604d46c8832f0d8e1b2435786bb0bce007420e8389089a01c478393eb25f24e1400289a512824eb21c4c389001e10441978413026a364435786c90d8e1aec2f3841d241e163c3d78d7725d3183c30887e90ec20062907c32f001e104420981351b221aec22d4f99800a2b026bbd2e91f3235dc4d293849fb3183c13e80189f332c545698b0f15e24e8c7cc4e3f9c562c0271ac94f206d0cbe0078411065e16f264ad3ab1c7e4e8a19ec36906850cbe0078411003a364419785c521924cca197cc950c1e003c20890c90032182c00f8413026a364400e85c51e0e01bc148817702c6103c1fe8389083a0cbc19e84330d621b2c73a941f283a00a471a8ac11452298458c8ae3152e2bc40fc81f106b6175c68d8b49060e483271ad39b281d0cf63b0833d0b430bdc907433da18a1b3a197c761083a10d421d86a70d7e168402a91530fd21e241758213067a0cbc09c940f267e1e944c0898717da304c62788eb129e1a1c83c8de727c240542ec86350d1228349f24c95801e364420890c9082604d42e2801d1e0e3f64037840f192a1acc3fb8e3501321d749a694210d4932562f3841d192a4ba65618b1d07424ba27ecc43b0bce1a9c35f92f9267e3f649c2538d99b64e16a0587d6a7072a7c0fd8a88a43f1f3c21b921ea6bf2f3410d4eb99d722b3a99ecaa915be358453d530b8f4a4cf478e52ed85b20afa907c22705d53c7e97e8e249e3b2b3c48b8eb995be2c2c5768e998a76342a71ac01905f62dfa6c8d38f001d2dfe28d85290f21283e9e887d716262b445868aef0cdf269431a84a99b6e31ca09ad0c9234e4cec00c400f801e12a40078d49026909f63f98e84826b09f409a800f0cde3d3c2e281551de24c2a337c27d001e04d41c4866f06220e3c0f48e448cdf1abc35d86531c8909f6007827d095316f427a930a84fb0e2409a8a0f04f9112665c942c871b1c0c1c687a084fb003c35d81350d8e3f0475689230d92247c357892b083a24ec0fd8bd7127a2f8c04980910082010c9d285e721924c2c039807107121122007c389026a003c13e8a0f0bce3ae4254938d09ea3ab42e28971070a5014380873d0ea6509a254ceb9071204d4007827d141e3a649e286cf095219ba507ccb10b76200a337c66f0f3e1be47568d908df31e7c2dd8e348cdf10745bf84f524423c745bf85bb06160e5c14082870df201d40bf866f141e4dd275cc27d0bce003c09a83891d5e3ae49c6807100e613d475690c912e2010c0208091012650143d3897f17c611262248d4d8f3e0d22224c44925a2353493b4eaf86223aba75cce9904fa003c09a8389083a3ae4315879f071e0e4477286fb02ba483c4b8893b25da248a75cd3c51d3209f400781350712107475c8f1d8ef619ba75cc5e7083a3ae42dd8391062619ba75ccead21921bf49078971127625bc39e94329d33003c09a8e4f8616318a5bfc5c5070a1c0a401c31128511dee308831302ba47049ba427d8b7a13d49c6827d001e04d491f82810b82056c2de84d7278a0e2420e8803071e32ac9c2877a90072da45bf82b90cde194474a8f1d002d19be4b8893b124624ac48f8f5303f64f32333cc4b17ad09f635f8135001e48fc14086670dfe19bc3bd800f026a16f426b85c102b648fc14086670dfe368c337943505262da49e28b7f285625c44ba8f53130225fc6098be30d7a24ac0488903006a24ec02286670dfe1cf432a86d10ea625bc9c183cd166e1f5c0cb84f10e2e257c9af882d229e0082007d3c527323c7c0e38eb91cea04d41c4841d287e179c7a785c5219209f43e18e4f046e1b2c9c684e10f9e003c1cc83850eee1e2497880170a02182474c943d144a29745898b0d26c60f341e78803245d50f673a87a51302261c4bf898b189623ac4a78be3185a205483c93071286196c15287d701133e3c16a94230e7e288438c83cf0111508e50e8351079e20b46a5889325ff06f462b4e9996364fc474c52f184420baa74cc7a7131620544bf8cb9130e253c56a8b11145a27bc2f38af31ada3a1c8518d0b058a02ec4394e4f84fa50fc9e293991d721f3c2f3841d07324d047278aab16262a545828e991619393e73a93d128463e3c4a192f103f61cfc549427d826a50fc7a790c90bce4f149cc8f1f0622071c75c8389083a09f43659441071e0a0c00b860925fe2f7c72787a5288650f2727cb1315a2393c58254439cea1e944c089871896253c98387c50cb5510613e938d00e604d4a1f8f4f286e1712a1ec981130e25fc60988eb129e32e43e39079260e1c2438a8a211616278c5768acf1d0e428c685908301762d22974cb09162e509458e427da7323ae409a943f1e9e17140aa85e7278a3c7c1888e750712107436792e9287a0e3c13e8075087a507ca0e9411273e1e949ed543d9cea4ba42f3841d0732508ca1e8b13284a2c62a1fd399026a3c7c1888eb907124e942de93530952112c13e838f07720ad46f0543d9ea626046258e7528463c149cf865ea87714ec7d85399826a3c7c75c838928762d4c9f58155062210749cc876105060e3c1e182f505d607943d0543b87123dfaa1ccb13163250945824f1fa78a)))) (q (q (q (ReplayFast.packedGroup 6 0xbfc321867906aa07b48bb44318cca1afca15866526de1c7435e86bf0cda10c20cac195286910c62188e9b0f4a190ca1f9406a8870e9c17f83729d37190c4e38a3d15822ac455d8a8515362ad4a1f83550f4e25fc5f1914f1972261c4a7845918e63a6c7ed868b0f3218dc0ca8d5f016251061d7863e88633e642188bc9800a2aea218c0050c861954a1f8a9b150a0d543d3897f17c62ac451e8a05138e3f6c3ec85e7086229b47e193fa886317dc0cb83550f4e261c4758c211302304c0238bc91662235c59b85d909e218842184bc9842e2f22a1fc73d287b280c37f54358316048aa19cb31285b177c5a6541191e642e2336c66d001d4dbe33286bf0d7a4ddca08936f2857001455f5427827a4da29b7d36f15363e3c3d2940792fe2f8c703536f8f4a00144bf8be3130e253c4c08c13187e271c51e8ab115762a1455e940706aa1cfc9b78d051fb6376c227850f08a6179c0cb8ab51abe0c0c2c5897301ea042c05a8c4914d9508606e8353024150465878b1915822c5454b8aad07960d545e986ec8de71bcc1ca53fd85620e3a332c5c30cca39129f5ce8720522b729b1d36315a54e2e1ed86bf1ad2183c322879f2716057489e8391078601c426e8eaca7171e7c9f553758c6a1a24912901508b24d8e2ec8ac499534dd45b44a57801e19e435f8ca914ae082a269c4d316754bee3078b74a44b2b4c22c8af099531afc4c285c3057232122e1c00f0b8632a48d0c6430cf21f2432186bf0eee261437f517f87b24892654c6bf1c8a1e7c3228647195225bc0ae8b6922fe06b41eb9374a2ff44f48d04ca99c8a191c322879f0d7a1afc65491e516262c345b485e7245e084c95583c507b20f5c9b18609002932a672286470c8a1e7c2e186bf001e3cf48bf85e725f61f243e7878707760ee403a84ff0b763f748d083d9195146861cb91a125553f764b48fdd12554bee04b809926ea024a8bfc6470c8a1e7c5b487cf0b824f14021837f069130b65f18c2d25c61bb49c54fe586220e5c175815b002d175618985d49e1f119c20d44cd8b8216f40aa84cd00e9376625d85bc98f30e647874be78aca31e42ae45c3801e1afc2e18be70c86469c762927702b60f644018fe497cf170c3218ec5234e1afc0078be71bb2219c0ad81ad100606b47f2c679072726141c9820a9bb32f9c2e186bf001e190c76291a714063762763d373277537665a386ff0e061cf42dd8dd9035a0c2c1cb4dd98bce005c00a8c252866247a5f3c5c30d7e003c5f38643234e3b14433867902b626145a38dd904160f644014dd98572081c1ca831312e1219e00a886697cf170c3218ec5234e1afc00786430f4a19e44c286ff0e7a2f9c1e292b5130a005c10582b91bb13b163ab917e9c3b4c9476349e99d8a082a337cbab0b15178600c8e0b13d1170e2e186bd15aa1afc54c8b1b162e2c444f78a650bc2179c3378af327fa116474387a512fe32e484e90a31a161d042a38d5f030e064c97d466f8c12183493b830b1c8a0f5c322864712de057475a91048b8719bc2f085e70d7a1afc2e18b0d15a22c4c577873f17bf38746ed45c38bce2f7c3d285c3130225fc52a8a1d13be2c2c5538c1317c61f5ca1587da8b871e944c3897f129e2f8c65c87d70fb6328439f8a5913c62b3c5768a932146116474385c31a153c961da8f248cdf17842f386bd0d7e003c304860d0cde2c34589922f04260c2c72291e5220a32a61eb80148cdf19bc6548a55143a277c5878a91159a2c2c5538b3f06aa0b043d58fdb130225fc6098be310461f6c0c9855d0aca16440678c4914f132a633786550a9e1e944c3897f131223ac5f18c47126a1f5c3ed8ca11f020b547c7873f1442278c58a8acf152617742ae85650b22033c53d804719d2189c7f2466fa67e50443d245e18d7a003c2f0866f19524ff4109830b0aba15942d3813102520d12337c6bd0d7e5084a138b0d15a22c4c577873f0cde34a2a13cbdf0f4a26044bf8c1317c6509c52a8a1d13be2c2c55392e3185a1f5ca15c747079e208aa13c7a512fe32e45f18987129e16f425d942714b2278c5678aed152631bc2f98459229e3a1c68590a30b87064c3cb85470b85509e3d28981105e18d439f86df0e22509aa14c74b1059509e3d2897f17c6261c4a7873f1a0a35ac376870f1a521f5c1688a4913a6177c89054218d7a32a672286450c8e32a4a0fcd9527c913a627684e8a8171cfc714532183de0c0410a883489a7134c0494a0f89a600622f0c6bf0d7a4c845ef8daf0bc24bd4a058b1327ee1cfc507540ba5ea3d4c4bf8be3202a34a43ea873f1e394c8635e85bd17564c829f2d3c50b154c862c58583021616a26ffcf3d1ea625fc61f8be327c917869b18dff1e7a3d4c4c3897f131630fc4a78be3197220549f2932114ca27bc5168b11162e2a649fe8ad5163a2bcc5578d5325f6178c31a8bbb042e2cdc2f08d0b031620b45d78d1aa80b2e146a553eb8c8a191c02192aaa7cb1f647c793e50dda295450e89df21762c3a9f2ca591442278c85d8b14a79b078c6bb4ca9975632a4022439385720e4a9e2c6450c8e01029cdcb0d1a0a2c4a9ccc01902b6171a6e3cb0d152a2c146e38aaaa71f0ebc5554d779aee08d29a6c7a50e7e2f9a999ce1b0b154bb63168c7296571d4c59552e988b2483e31a86889e0f011402085889b231fcc9744d7785be) (ReplayFast.packedGroup 6 0x7e621885510d9e5154a2381f915221e941ad897f13162f8c40a8a1d14aa179c368906111ad387638f923f05020ee45a385d51256194418891a71c3a4a841ca5061878a51c49d448d78bf23404177862307f107e62f381f9137e27f451a8a890be61e94545897f17c651bc54288d71c0e1d2c8ef835d20c229a28efc7a5131620544c08c4b0c5a477c14e8baf0cb951be38f923f05020ee45a385d5123e194418891a71c3a0e540ad8e7691af0f141e59471150907e61ad87a703f229143e185e70da2120ca39944528de235aa39c3c507962acca38c30b1dc248faa37c05f0bf229143168987129e51644c08c4b191225fc5f187d920062a7a46bc5f9130e253ca32862d28b217dc59888fb11ae26046258c891316205438c8b4d23fe2e7c0de842d07fe1a0c34487d504720fe20fcc98b102a1c7c0fc80a128d3028c6c683fa83f3120ca348981189625f43168987129e5164644898b102a30840fc8baea88f4bd4a23946d9512176454b54478f4a515421894470d9d51ae07a811e9343193c4d04f078b0616142358467022248a47835469930e253ca32862d28b226046258c8923bf17dc8ef5447930e253c31694591302312c644898b102a25fc5f18c21090651a4530944715c551a67d98981189642cca2d8987129e519431694591912519e2fb85f92865519610b874b1c7151164c588151302312ca22442b95c610aca31c4f10cb551861408074a8bf0a046978b47004151764c588150766462aa2dcc4b0e2613b48ff5459807a00ec344545794720d544ff54558bce10c42a8941d28a2514e0028ab8a8a31c7c91f828107722d1c2ea89230ca20c4475791a71d8a0e540d28016a89f0f343ec544d89a213faa25c063169a2404598853322c218a26e0c41d1b82003aa24c5e323d1511e1ad85f90bee07e43ec874b1b1651165d7897c83f30d6c2fc85f7079a477c418897d03f20a84153881d049a263402551df8bf2362a41dc50b232918f63eb89a3105e304c4d289411e8e35ec6ab8b8f09da0a8c0ba85090c7a46522b5c50f0ad610242304551886239d42a887c31076296451089e316062c2c5548a931a9e07ec1aa87070f4e003c4c08c4f1b3a26c456f4d9b86aa1c644af89631052037c1848d0f9a1e0c9a4d8c1fb06aa1e9c4c08c4b0cbe108c6a784ef130e253c61089b1131620544bf8be3189e366c3a49445079e477aa22c355105a257c38c805d24160c0c4db51df975e1c644af8963105a20a48b08dff875a0fd26cdc1fb06aa1e9c4c08c4b0cbe108c4c3894f184226c41aa87a7130e253c77e86830d0a25fc5f189811fb61f6428781971996357c82e91de907710c42a88e7510762a445538b011a9e07ec1aa87070e1a1e9c0078981189e367456e8aa715220d5458081fb1b3536766ce85649b371e9c4bf8be31302313c62589df143a29546ff87451b361f6c1e78f9101be0eb41954d9b8e8a1d1c2fc8d9a9bff1e9c4bf8be31fb61f640cb83cd0bee366e4ef8a1d14aa362a41dc73f0aa210c436793d10bce20ec74485c10f02003c2ae85650b3642d241dcf53130e253c6b5897f17c61bb4168873f27a23414287803b184226044178c4f18963cf473a85ab1bfe32246cd8a3915062a7c6658efd0796354444488f320ba234c41d8009098a1b7c373870d2275366e16881970a1e00ec6ba8d9b146a2a2441680871aa2346c43c80df0046086a6cdcd7505a2143c4ff83cb1a9e07ec6cd4dff9ea625fc5f186ed078a261c4a78d05089e35ac109873f27a2179c73a8dff2756160c18583410b2a0da2a1fc8db08594aa67ed92a90d0550d639f894b134634143eb92a9889e179c64a4bf19896304c6ba8f051e8e355c18c8bf0a0071d248014dff8e7e276c5288a8f154a2b6c57483550f4a483429d8fdb130e25fc1818b850c0e253c6b58d0508ba357a6ecc1fb1e8d15462188e750b5637fc7a98981130e312c417894f0aa229845878b07162a4e8c54b92a926962ab46b58d05273e0dac1e68d751a9e143c6cdcccb0cbe1c2c44488f307fe44ec2628b828aa310c47a9897f17c6261c4a78981189e304c6258dff1e7a39d436785511b36296451089e316062c2c5548a931e0a228c1e7912523460ebc0fd841d0656033c0b9855f169a1634598914f15d9366e2a884311ea6261c4a7898118261b3c69a873f1a0a4f4422785e7192a179c63c92e4992b16342c14c79905e37645c7455188623d4c4bf8be31302313c6098c4b1e7a50d469a873f1c0e10c47a9898118263cf46258c4f286a34d46ff8c7918960bf41858973192a15445594c7988623cf47a989811896304c6279435130e253c69a8d6b04261cfc9e8882f1bfe0f1473a834106920da40858d9b25ca355c3848c78a86b39d45818aa915262b7c78283af03f6501e2ab832a9a6b2a9c69a8b009b2b044423380448b872aec39f8abc8863365421886bf0e5a170c9bb53e59c0e2aca9b7c95b134d46865d585bc9b2b10c439685c30d7a1afc33691a1000a271c5028a3d157e2aec54d8a8515622af479e8f530e7e18d44c0898712fe3f6c627894f0bce17cc2fc85f71a0a3bf49628ab51662113c2298d9527ca1ff433c830303da227405a8326a3431cb48d051778206010274dc6370d0512862c584a10b09199649485c0886319949b78431163a1afc58d871d0cda2a645578ac3074e)) (q (ReplayFast.packedGroup 6 0x25fca2d894f17c63c1e2ef941a9b3b193c26c91a71d8a4e62687c5391bc1304632882030622088c0f54a438ca23b1400b438b857e17540f68203101a25820fccc1107161c7c3c081f9086201945214c1183f22c641c58707152a10c45828b0d1e0e2aaa521cabf152a2c145868b130e7e381c4d288a5137f2764555438b83f22c341c58b130e7e290c0078a9508622c1436789bf1f562aac96e81fb069a1f5c6088d9c937f07e4586838b16261cfc54a8431137e48bc3eb8215134a25044528ae1160a354454a8a5d144a279c5558dc703f60d346ba84230bb6346c2ab8d0e937f179c21881f915c22c341c58b13160a18b454a8a5d144a279c3678aab03f60d349fb84a101ea042c53e80dd1ac2214442a884f1896313c4a78be31b8e36f4011939b258a1bb4211830323650e2e0fc84310d9e290c4df8a95160a0e2c55f8f4b15550e2e21886cf03f2290c007944707160c2c95081ad07ae219c26b875522550e2e0fc8a4308621b3c007944706160e2c95049bf8bce4fdc00789bf285648fc1dc82810baa25c41c58eae948707e42188b050d9e2c64521933f0b564ae42f38b13161a1cfc63c943525b94ae65868b130e7e29744f3863d0fae36e49cd4f079b922cbc59b4a4388621b3c0fc8a95160a2aac52192b9001e3d2c55f830b1e0e50b430d92eb0c3e06b40ad8ee5227a0f0c0bf8564a5d71fdc26b87550a6a2dfc38082ab25d550b61c58b6925121d543ab92b510cd4a2674a89710c9e4a221c5c3d907ae219c26b875507161c02783c58d1e0e183430488670eae0a1c76283d70df21c0295cc5e727ee1634783c4a102264ae4783540782ba0c4c5b48c1b072e183414380149d2b19441888e949b43018c5a689011b41477e3a4845f0d05368659885331b413c3e879842c948707e499f49b184260d0246bc3d907ae219a2a8d0b3165e06ea0fcc4310aa226c454781f90e0e1c7c5838aa506aa341a0fcc9b108621b3c2a881f91ee6235c5ab945291af10c44d88a8f1602286452881f90a9e15443688b07154a0d543d3898112fe262c6098c4f17c620542ef88d71fb632843ed874b079e2cc459b83af107e23ec2ee871703ee0bc469b832b131a290a46bc43113622a3c55283550f4e262c40a897f17c62604609800515722c1c50c8a5113b6235c59b83cd0c4617745929466937f193c26c8f0e936310c4367855103f226c438f800f0f9e15747d585650b3642d41b491110b82452400d80c10c3e186c8298235068d26c621886cf0aa207e47b989b123be1c1c4df8a91161e121c55349bf886226fa9e8ca9b1a9e2a128efc1f9001e477c5488b0f154e07ec1aa87a71302313c1d78fb50655477e2a881f9136210c43678f73137f477c4df89fd146a2a5c7a98f3d27a22a0c4c08c3f0e921d2c85d8c1328b64aa61e781bb2865477e316854f000a3d4c79e93d11302261c4bf898b0e921d2c6258c21129e2f8c40a8c8928ae51643ed83c5189e312c31686d1079e2cc441f88fb25522b04556939f1a9e2f5ca30830b09de0c0c8ef8719073201741788edd25af263407152a99896516c859942c936310c4367855103f23dcc2f389b125c6163495487230b8235cc2b052a988621b3c2a881f91ee626c45878a9106b64aa455d93a9074245ca954c4310d9e15440fc8f7313622c3c54887a51302304c0dd897f17c6312c4ef8a1d14aa235c1e6946723462a9a7b9c72109a2325629b843d09fd26c62a881f90bce26c439185c11ae6338c3168dc10ac926c64d88a97146a27f44df87a517fb26044c3897f1826516c4a78be30376228ca3349b199b61e944c3894f0c5a10c436781f906b626c45fe87d525524de25fec35b0c5a261c4a794591302312c644898b102a30fc5fe80051f3242ec54d4bfd8142028c1fc49b1930e30842189457130e253ca32862d28b226046258c8908621b3c0fc88d70faa1a0c22789b12166516ca3349b18bce325497348d7801e10c4367855103f21f6439e85e716d248fc7d585f328bd07e62a884310d9e07e446b8a91160226c438f800f288e1e944bf8be30fb60f1400292d7157526c64d8872109a214dc00784fe93632c3c56e835b0f4a3dcc4c0897f1576312c6098c4f17c61f6c1e2830b23be0e643e38aa722ae07eca03865e91af07e421885510d9e235c38f800f288e26c43d2897f17c62ff25abd22116ad2ff63ed83c525ae4eaa4d8c71f001e511c24189b115121e944bf898917c624d45fe546d802a39da5feca3513fa26fc3eb8ca10e96175c2ed944b000a0a4c5428bfd00e926c638f800f136151863168d4f06b61e944c08c4b189e0c8c69b8bd7075a13bc80054558a061a0a4d8d44713621e947b9897f15662f8c3ed83c525ad26c631687a51302261c4bf89891896253c5f18935191251647c089b0a88f1c7ca2449b18fb60f14316871f0f861b447b989b1288e5126268853709fd511e54d92d786164a868ef8ee125ad235e218941d11ae51b2830ca2913d62ab49cf8dc924162f5c2118d9a91af18b40fc85510f4a26044c3897f1312312c609894f17c624d4644945928ca3e0446b8ae30376516c65087db079e50ca46bc7a50c5a261c4a794591302312c64486d111ae42cc83051df87220e3c0aa946091af261c4a794650c5a51644c08c4b191225fc5f186d119421f6c46b906193622ab246bd45b2891) (ReplayFast.packedGroup 6 0x501c4b894571db137863d78de10eaa1d5c43381ad256937861e281f908621ebc58c91451346304c5868b050c5a26946db89411b82512c36591c312e205745b491e11d5a306c9be84d10a720bdc6f08aab25131c1c59b51458f5e0a140b481f90d9610c43eb87db0e7a0f1476c815d06262da4a03861b195250a40d58a470b4e157276cce95251225c477184d92289260e1e283468f5f05a421889830f4a25fc5f187db275610c44c18b0702d207e43658acb0f4a25fc5f187db078a2c043eb874b0e7a26046098a1914a2276c6508cb9189e2a943d78ae91a1651843cd83af06a23b6459b47af9d2a501c3d789229307336c4c14f07a86a3c424c1c98302d21e944c489351f02261c4a789811826312c3ed86d127524e8c3168c8928b23284a2d8f5b253a44941e78f069eb73c2c54d498399b60a140b48983161e18b43d28981130e312c4a78dc128963d6aa2bc8030ee64cae0ad9434a38719441448b9306223c6c37f84d700de1c1c91f8b9f0c1a07b44f9932a9eb71f5c3ed873d078a3a544ba815d06262da4a03913d0722186c65481ab1eb60f0a4c1c983050a05a421881f90d9608dc3eb87db05aa1e944c0898712fe26244c58c13129e32e449a88151f0250a48e1945713be2a9c57591250bba177c84183af06a20f3c5a68847284622542888c652129515e3eb873d0fb60f146098f8118963a5416a862d19125164650946f078a515c550815d06263ab4743913d09a203d47ad8074a3871f5c39e87db078a3a54a03947112561ebe32784d90d82470c3d754718fb60f14a0387d70e7a304c7c08c4b1d2a0b543168c8928b23284a2b946fa24a518684183cf1059515e49d944b89b245146d2542d814a027c5248459092150a60078fc1228a3b8a4c1c1f90d962b4c5668169153a1e944c0897f1826516c5f191250bbe272c5208a0919421f5c3a587a51306512a142c285267d50467858abea763089c0ec440d88a6103294ec2ff074e26044bf8c13189e22bca2d8be307521f6c85c8fa3111205cc0b5832903ea4f9a0b7c16f25394c8e18e8558a5531e944bf8be327521f6a82bc3b7157130461d493b097fb3c2c55943b799b63c2a142c43103f21b2c1428ad315c62c1c5fe8b0f0c5a20341528a6113d61b44197c5d70e32258c2ed8828850b10c498492f502d218b414290f50f4a26044c3897f1312312c609945b17c624d43ed894f0fae0b547c08c8928b24aa2142c1f90d964d8a0b4c43103f21b2c2d58169144a29745868b0515a22c64316828516261c2439f8aab076e2afc1978817084e107c4cb8999132236dc4ad8be327361b7c3ec850f282213121dbcb13165e2c3439f862d15a2297451289e706d630444a589a3273635ac3ec850f05a2065c043882d111e0eda597cd75165e44921dbc709227637cc37083b712b2346c4a08d66850b05a458c85e703f22aac82b8abf05fe4c8c2e086c10b7a04f426884d700ea053c0a9886712e21d5c17b828525e250d41e2870721d14c8e58682930bee2aac55f82ff14ba28944f385e70bba17049d88ce3027a4c8c4d150578bce48fc391942c99c717dc2fc85df2762346ca1487d882d310c40fc86cb046e16ac0b48e7519c6294450c8b0125fa2b2c82b8b0299c705a42188e7503f21b2c11b85ab19c628a45308b0f162a2b4c9a590578f4a3fce4c0898712fe20bc4a78be31ad6341437682d10a1e332c2298197106223cc5e68d3903a2086a671c16903f21e943658ce287531c541d487c699c725fc5f18987129e26046098c1114b228844f18b0b28b6228c554912528cd30466098c4b0bce1c2463c91690e7e1d1452a8a1d1fe62b325fecce320ad05a62f381f90d9610c45fe8ee302d2515ca0e416997fa3b8c3838c110bce10c40fc86cb046e05a4a2bc5c10b7a05e4687cfc10ac905a60b187a51302312c609816920ae205c9fd41698f4a2604625916912fe2f8c4c3894f182605a4a2b87c7075217dc2fc85d90bba2b745068a4528352ff660885e70862343c9368bfd0b8216f42688075029e054ca1a892297fb343c0078c110da2179c0fc86cb046e51845fe89eb14522c3c5698ae3158218b440687a5130225fc6259057054a05a417f81f5113a40ce7fe84f112be1c620b4cae315a62c3c316880d0f4a26046259057054a261c4a788af08522b045308a2913d61b442d585f70bf205a42eb93b9200105a63cd854120b607240e58e390faa1d2c1bd8373104e05a481954618b8216f42688d730ac92ff65fe87a4a8bf449468d4bfd8bb22b745068a45139e2ff2a1ac651234e50d400b526d803e193c9365457938e281451e8bfd157550d63ab92289b4b193c26c841b1b4a3c62687c5e71822343c00781f90b8250d40618564a86b1b0417c806f286a0efca194f07938e281451e8f071575343e0378c110bce07e43658d0f25ce17042de92119c3619ba687c7a512fe2f8c36081f905f201cc36594570b8216f40ac84d72422343aa2bd3fb268634bc39e8e06a86b023c0af85c0a867080c13f82bea857193c26c898e9823179c6088723247d46ce5839057961e2b4c82b8ae29823179c2188d9d18222da42e085bd2366248a975c4d1196130462f38d9d03f230445b485c10b7a24ac8d9c15b09ae290a608c5e7247e0a0460885e7247e0a4c6ce8b69006a22fc48189750bee17e43d28981130e))) (q (q (ReplayFast.packedGroup 6 0x2c045288e750b5626044c3897f105e253c5f18d6b1a0a3acc37682d10a1e114c665888911e616f469c84bb22760a6c36f4049886207e4365827500920cbc31085c1274e16f42b287a5175605e44bf8e1b17c64e142c592e28c432aec5858acd13be287452a8e7515ba20343d289811896354468a870d154e0e0617f81f51aaa234a197c275009210c40fc86cb02d239d411b85ab07020cbc39f86210b824e9c74485650f4a1e040bc8df9130e25fc4c587cf1c36414c4a78be3102a0e64a2c8d6b1d66084c7f983470142028c1a583fa8c4316ac3d2873f130e25fc475894f17c651643bc8eb2865f0e0413a8049086207e43658169065e17049d385bd0aca1e945d581791bf225fc70d8be3180a12b21c0c1f90d9609d4567804928264d32024c43103f21b2c0b482751cea08dc5b48381161601242e085bd1d12056c3c087770f121f3c55383b924420e141bf8351099a13247ee92f1167d124e6a88d150fae1f6c38687470e8a176c1e78d4a80932b345b480490b8216f40aa8fc110ea4b8a024c9df143a295456e8429101a1e944c08987189623ac6a88d150e1a2a9c0fa85db0c42402468d849310363ff49ec8048870305a40fc827516d20e042e085bd1d12056c3c087770f121f3c1dc9221070a0dfc3d284cd099225fc5f18eb312d24bc400b432f9cea1f0c52c89e315be20343d2898118960cba1c0c169086207e4365827516d239d411b85ab070217042de81551f8215742b280ef0f4a16444c3897f071630b4475894f0faa50b4a2c92ed1fe62bb21c0c6cb046e16ac1c087a5130e23ac4a794590c7a1cfc3bccff3148a10a483c463d9302312c64487c30ad7296456f880d065f3454152832e8703272c5048acf0e7e1e944c0898712fe16f4625882f129e12ec36f870d17c60e02230d13b1a710e065208acf158a1bb46828d6b0be617dc2fc8d5105a2202c4168d1b11c611842b58423277109d60b487c303f21b2c21886d10e3e003c13a8381161a2c14568862d0c7a2afc3bc89a5134626ac6db88af102a2aac3e88ae10f9e32cc3e48565079642c43bb817f027a01d46d290db1a5e25c453e934f061e291a3e8c94108522e8432d82a5144a279c17f81f52066227a3bcd4110c7b1c7c00787d116ad0e0613a816903f210c41c090570e3e003c5ab807100e61344a268ead19621de4491864f25a10e0631e8381255118f638f800f0c5a18f43e787c90aca1e1c3bb817f0f4a261c4bf894f17c63694a268075055e1bfc3cf87db078a4eca31ec6cb07021e944bf8be30c7a2ff21c0c7a512fe2f8c38f800f0fae1f6c39e83c507024a843e8c4d109fe1e1c3e443818f3e1bfc1c087ce8f5f48843e8463d8f4a25fc5f187db0fae1d2c6508989126a18b44c3894f28b226046258c891e162ac468a880d054a3e0455985d70bb647a213ac27525ba09d40b485e70e3e07e436586c10b8216f42688bab1ef61ddc9e9943512e2031c2c54275886205a40fc82750f4a260445785e728a22ae455293ab218111961cd835107e509d62f382750e3e003c2e085bd0f9e1b043e4856509a21ddc6b993d3077237e213ac6cb0e3e003c23292e30d9609d22eacab505fe2a821c5c5f3158d09d63d2898118963224316897f17c6261c4a788eb0bce09d41c587d90d0638e4a1692ed28e60b44550880d199607f480444658bce11942e0855d0aca15362c890b488cb1e944c388eb0ad2153450e89df159a2b7421485f70baa1e5c31880130c42407423288df16a22a9a2eac5f90bee179c70e8abb13be287452a87a512fe2f8c4c08c4b0e3e203468a82a50baa1f6480490b88bab287452a85e70da21cf43ea8d0105821b042e085bd09a2135c9e98b3e8a9b179c31687a5130e253ca2c8981189632244bf8be311d60e2c13a87d90d0638e40cb82d128e6143c2ea42758bce1e941c5862d04ea261c4a794591302312c64488eb115e1f54289874b0bf215342eac429101a345483c916c8a9b170409e8ab321622a7a1c5c5e70c5a09d44c3894f28b22604457897f14822ac42fb85f9153a0bfc44e90c10faa0f44341880b11c615aa142c13d216109d638f8d9d247e0ee417c828128660e2c2ea897682d310c42d5816904ea0a1458292b916310ea64e58a41159e1cfc3eb863d26050a1613a816903f21b2c2188f1f08620a1473a854d14aa28744ef8acd16161e944c0897f1896304c5f185df1ace0ea44e0454d88620a1473a8cdb0fae1f6c650873f0e96296451089e30f4a2604609946107531c546cc82a30f8d0a169a58e2484eb05a421881f90d961ebc4f38a2514ba2c345828ad1163218b487a8de1157e09d457784591e1626944d18941123636dc60988af1822359c85f85770752177c3a58b4d15562cc40c6931684eb1ebc6f08abf03f21b2c568816916322c342188b050c5a43d452e8a2513ce0a142a786d10b5615a478589a51346250460988af1822359c1d485df105220244478aab10c20bfc98b9443113e02f40a3854d0102002c13a421d861a0872608cc4b1826359c6084de18f5e07e43658ad102d22c645868431160a18b487a8a5d144a279c8a289a51346250448d8db7182637046b3944b1bc22bbc85f8d0b21462aac3a585470bbe44944128d1b100220b40e3818312e232a430d8b689bc31ebc5868431160a18b48a289a51b6e25046e0944b1bc2) (ReplayFast.packedGroup 6 0x4882206c351154d0e064c7923e83f30a240f540ef98962e840fe83808093012446f86cb15aa114420685e708622c6c5888b571d260e640fc87810f0e003c3d2897f19722abc9f892bf0f360bfc6858ac315e64884a2680ee96af012446f86cb15aa08dc2188b09162218b458d8a2d13de29945728429101a1e944c08987189623ac68a85db0bae0a9468d8825103a2abc0fa8ffd0026035c06e91a491bf01242188b1b081a114436784831532179c5848b110c5a28b4532835b0f4e26044c3897f1312262c625894f1972311c49a88151b82237c2a785651d263eac2ae80cf07322bcc2cd8a81037e27944c690c70c52049408f8193058e090c11f865f0d0a43cc2838fe30859237e0249377009210c458d84510d9e2a641ad87a715ca176c5848b110c5a26046258dc1189e1f0c51689ef14ca2abc97781fb1a9e13bc211830b11be1b445ab8d9b078a511246fcb1b16122a643168aaf1a9e4bbc277835b0f4e26046278c4b13de299458b8d7511be20925abd4472541291e17f83a7174a0c940fa90ff016a4f9c9ef944288a3012422886cb15aa10c45848b1d162218b458d87a51302312c6b3898b102a304c11b89ef14ca4be42a78a471586177c1d086e90e2a20945a68841112a2abc9f882ff18ca234c31f8b51816a038a523c04908622c2420685e708a21b2c56a8b1b0f4a260458e8b110c5a1fdc4bf8cb9130e253c6278c13145a27bc5328aaf27e20ebc8928a4715e635b468590a323ae151c9ab4a47875e355c58b86090c1a49dc17b8757050e4a244eec791212e1c0231ece3b1d91114621886cf0906012454c8b1d081a179c5848b110c5a2c6c4f78a650c7a1e941ad89311302261c6258c4f129e37048598daf12de2a042cd8aaf075e07ec228832a92df06fc2ee85df0c522d3447f85330fa3141ca2a44c99ffa4acc5a4440d809210c45848b110c5a27742068ac307322c6c55793f105fe1e9c31f8981019e312c6278dc1241615945618aaf27e21e9c4c08c4f1a4a28b44f78a6515ca175c1c0440d93ba1f440248431162210343e889dd07760ee48c6804916d225bc9108733001e10c42e08be70b7a3a241c2837f02b61b3c26487770f124bc493b440da4421ccc1dd83b9231a2da44b792eb16364fc420649dd9d261f42206caaf16122c5c58d87a71302312c6ba8c4f0c5a28b44f78a6515ca35442ed8d1b104a237c3658ad5085220340fa8ffd0026035c2de8b490976103246fcaaf161228b44f78a99268207ec211855706120c9c18188008fa301242188b090c7a265c3e888df077d270610992ca91bf2c741cc8d57162e48fc3918d9d16d21704995896e90eb056c1ec83968fa318f44cb88c51162012458e843116122c6c4f78a650fa22b0c1d086e91aae1c4c38a88750a9e170409e85df1a3620945a688871082225455793f120260bfc31f8c65211a4f9a43ac04925f121b6003830503964fa240dc3790792051a3e8c0490fa210c4024863d132e2c7478487c702ea0ec458b836b12b22c24588862d163627bc53285bd09762e3c3728d990bba1d0c0e58e8a8fa32da4360896f05120c447578395034a05543bccee3286918f6024862199b22c6a2b5c3110729143e16b8790892702244a5446185c20e4213ac2ff113907fe3e681f99ef61f245a08e5f02f64aea0b4c1fb06aa2fd4044cc4b189e2fac4694049886207e4365816904ea39d40248b0d15a22c4c39f808903fe179c75989a5135636dc40a8c7315de18340778abf08c2003c96087811b9627743e644618aba164453e90db155503be0328781001e1f3c2ae856507761644077832f9b560c4c3d041ff82d2022413a804903f21b2c21885c10b7a3a247e08bab0f0215940bc81ff26664ffa0ffc5c10aca030c3e7855d0b7a056c1dc922106fe42d426684c9025204c44b8886704420d1a044c27500922c4c586873f03f21b2c5688431160a297451289e71cea08dc2d58ae1085202242f38eb3245e43d44d289a3128236dc4178d5117423be49cd81c90e1a114c19781ff157d0cbe52e89e706d6176c68d888711e21182044c43103f21b2c13a804915a22c14570842916262c3452e8a2513ce39d411b8089157e0cbc4d289a3128236dc6a88ba11df24e6c6b581c90e1a114c0ffc38103fe416c436906b11a50cbe8e58abe811310c40fc86cb04ea01245688b0515c210a45898b0d0e7e29744f38e7506d60224759922f134a268c4a0882f1aa23be438685bd0976176c7ae86e681132b845688b0508522c4c586873f14ba28944f38e7527ee17dc2fc85bd09762eac55580890dda4bdc4d289a303fa36dc4178d6b0dce40241658b3081130f1418591f50b52160a024c43104ea05a40fc80490bce3c7c04485e7271902262f38e750f861b2c11b849300ca1e0400787cf0aca0e6491080cf09c21e944c0897f1312262c6258be3126a20541978f8101122c2c5538d750fb61f5c1e68745284502263d28989126a3e044c5881512fe2f8c4c3894f1302313c6258eb3191251645548351257e008c76e83030fb61f5c65083cf079a0224598904323fd124e73a87a50bce26044bf8c4b17c60cbc2878b0b09262b72287c5e712fe2f8c197898118961f0c7598c890ad50cbe5668eb3159d012613a81f90d9610c4024832f16062c043d2897f17c64eac376432f86d61e945818acb25fa)) (q (ReplayFast.packedGroup 6 0x298451489eb189e312c55682ff06a20e6c4ec8d251aea234c1928a9703ea15142a381730d9620045a3870b10493f8e0248f5d0c16179c01087f11d9339d476484830d963d4c79e898112fe313c65c8fe313b6294450c8a8f15722ba45528fcd073634942ef85dd05fe0c940f78d1b11a6423c6b14fe3989e312c7828fe30dd20e8438486591cae2aa27f1cc4b1e0a00ac54d8a3d17e22af2764c7a51302261c4bf8989131626e4627894f197224d440a87c509e23e0492f8ec913b628645808ab915d22a9458183512042177c85f8711169a1d043a18b309d931c2438a8b0b155228844f18abd15da342c692908321463b227eecb0f15c614ec5dd8b071aa2298451489eb15a646cc9dd845918e610a438685f50d120b4c9dc8b4e9ebb01243f88781001e008473a87a51302312c6098c4f19b23c7c4f58a2914c22c1c5608aad162a2b8c4ec8d5101de2a5c3658ad29e3f4fec98486e90e124e7273bcac1155a38ee1cd83511b3b0bfc95f4cd98b8215946fc81a51ad124ae250866e8b4b005c9a1402180423b8c495815500921d4c391871f0e0e48fc59e85c50c221dec26c8bfd0b4a370a5fec3dd1d2a0242495c0211dc6058c02487530f02366c38f87070f4a260460992fb0fce179c3088b470d962ff4374892a97fb2ae455d862d27a12d1e3d2898112fe26246258c4f197224d47c089b913d628a45878b0715822b4c55693bb15e218b46cc91ff06a20bfc90585450a8e07d42138b449373260460986e91302304c59b8a9a925737146e14511802a44d461293191ced060666c85c0804314440248753168e366c0ff818113721b2c09a87e70bce18443bd94350f4a2584481893b125600d449188bf004225d44c0897f06a20ebc017862d1896313c65c83230c7e482c6b390a303ea05cc8478b44830301242888b471b3a04d430894350c1e179c34287531b36003c71d86cb279650d410683bf026a024478f818117f93c7e1df875327261fa271dc6cf0a721e943c8898112fe262417b8c13189e32e449a8dc31f023c7a6cec049148e2d1e288800f00921d4c3f88787168e0efc6ce86cf1c76179c30786110c161f8ca1a87a5130225fc4c48c13189e32e449a8f81026a51341298f1f1b85094e048825300ea3786075856484a71e246f0827b04a53c7e00a9135184a2cfc9348961006a248c45f8351174a428c685912521063b260fa8547169138ee5a387870a22003c0248d2f8ea61b042e0944d1a5d38961f08df49b3b01243f88b47077e144400786cb1b3a183c3089435041a04d49e58e1d9ee602446f080750303054c075855f0302166c0e14de184f649026cec5111ee62d1c00780490ea61b046aac5c11a5f4f4c66ccdf90ac92d1e02487f113721b2c4ee85e70c22182ca1a87a51302261c4bf89891826313c4a78cb9126a3e043bd813512c224ec4958035124622fc010897508b2342c1a883af005e449431690a30d12151c19181c926ad27761ed8df4937301247a98f3d1c3a260491f8c4f0ef604d430894351276248c48f8975075e26e237dca470c1e14e2342c07100e62ff2288c04916a601243a986fb0d0a14443658a470c1e1844a1a813526c2005417b879113ba14e413d807117f9291e3a987e68df71a1428886cb00921fc43d2898112fe26246098c4f197224d49b186fb1ad2179c308860b1f0250d480a90a327d600e4440813526c202bc3d793fb26120e843e387150bb22a7c1a88ba52532420a3d7cb0f1d322b8a09ac64f09b204d237dc0490df60f8ca1a46fb80921f8c3f883e11c491a160248b530a221b2c02487530d0a1e944bf8cb90fd21d4c1ee83df286a3782342c7530d0a1bec74a8cd902aa3f741438d690c1e18443bd8ec88df70f741ef87e3286a367465493608d0b1d4c6978281168e1bfc38084d71c360f741ef93468a2301245a98e3b0f5e49b402487530a224bec3f387e90c2250d46aa451180921b3c3d78e3b001e512403a926d0ea61e242889361286a18441f18d688a23058c3e980af02a62cf42e285c10bce184430587e3002a144437d88448a233cf47a98981202a32dc1608989126a3e044c3894f189e312c36885ab0dfe0bac315821327f64f54a2c86850d1214443a7845d12ce217444487fd060a291c5838ae3152e10ac8304a47a7f622bc6278c1326120e843e388d3241a1c545238a9e8f5f1b3c00780491e3e1fc4a2387ae9e3f3d4c4c08c4f1c7601243a98cd902aa37ac0248f5d1d261dec308860f1e7a1d4c78f87e307323f741438019184a39dc49189b9805e26e27eec6ff0f3e0e5a7aed43507be200a78fc0490ea63a4c30786110ef61f8c65582871d9300649a24e9380923a2e1ed8d689c7701245a980491c3a1d4c697820d077e38ec97d87e70fd218449c993489c77012470e83bf0ea634bc106924104f6389430786111b8600649e14e258d8235a49b08fe924113876024875305021bfc38083db1c371be46b44dcb802a00646e54de187be366c3f392fb0bce4e4400a8dcba4d22cfc4bb8e9912c136963f492fb2635366e30587e697fb2ff403a4d55a6c20f8400a4d018c22170266cc00f0ea601d4268944d22561e1c3f44cb187be4ca400c8c11802a25da5fec4d122612fae0768c9c96bb4f1c2b24b5791961bb246fc62d11bd263e5ae87cc91bf2e7c4e2865a88a3166c2ae443189a2) (q (ReplayFast.packedGroup 6 0x2c645828b130e122c34555938f166e50e44cb8941123636dc89c892b1529281e50387811d09281e143876107ba3b1470d87008ef739f43b083dd0ef63b624dfc0491d16094a1c0c4d70701094e010804904a626fc6b48b6d1cf926fe010804904a61fc431e496f8fe2291a129c02116324f6c010804904a618f46b48e7d0f5f1d843f4463d87c60f8497d886684a7094c0108b19160a2afc1d08d57132e25046db891b114a50943848b0d00921ddc31e8ea51ad2179c73e82c10f5e24ae5778a2513ce08dc3658ad108b2107c6858c7b0a8e1cac439463d84a6008458c8b05157e0e846ab8991115a01243f183c516322afc1d094270b81094e010804916261d4c1298a470c7a1fa23c3c3a1182622bc37483730e0e281a31ec02100920f8473e4253809200845898753161a2c143c0863d12961e1c308860b0fc639f4a1a82530d9e1e043089435001e0efc10681351c39094e57787890f021b2c568845918f6084c175827b24da094a3c3c02116261e04024800f0f0e34ba31ec781001e1e1c3a98abf189e04d4a26863d0c221f8c73e943504a61ebe4df8a9484a71e1c3c0800f289a0efc129463d826a003c3a98d5488570c2c03643c186aa27ea077ca55285a2902036c3db248a467a010c0490782128407780211cea18f477d85e708561b2c0364169802e0064491406d80da485c0b4406d9e7a1e944c489351f0226046278bed18962c0c5858aa91442278c56f8a9315da07ec5eb85d700d910ae02483c10c7a3bec2f384a101de008490b87ae82d305a45838f531302313c5f68c4b1e7a05a4a1889eb145229845718aad15e22a5c215806c8943182c250892a8c7b012477d86110c1e0f040ff80ef0c7a3a146e1463d804201241e081ff168e1b2c7ae854f1ea626044bf8cb909063bec2f3863d131224d44c3894f182639d469a8bf113b629445528b370e0e1c44007896f08a229da5f8cf53131224d44bf8cb917e2260277dc0491d1603ba5a3c6cf00920f047ae81ff01de00843d28987129e3bec3078611203a0f6c5a34efb80920f040ff8f5d0f4a261c4a780ef00423f8c77d8b0f160e2b4c7878af09df7261c4a78981182601241e08f5d01de008473a8d3520b62b2c5748efb18e5416e4c080491df631e27f1c7a5130e253c5818b0b159e2bb4787d2ed1df71cf4927497d8e1a25f246dd05b15950f0602483c10c16179c3f880211cea236c3d289811312312c5f68c4f126a3e043d786cb1e7a503c0b489eb14522c1c5718aad15e210ac54b806d286105a63d28981189605a498447af8f4a25fc65c898118263c749b1901520b61ebc985870908522cdc54f48db80920f043f1860b0c22183c2f387f10f02003c3bb878701de008473a854f0f4a26044c3897f1312312c6098c4f129e32e449a8fe309061b2c46d863c97e3304c6258e751a6a3c146ab8c8909da05d46098d5718963d1c1518f051f022fc44128aa111b23c3a46dcf3d0906153c30585e70616236c4ed8a5114322c045478b0715d22a941d78b370bbe1c44387882512de29dc2cd855f019e049c184832504260c0c344845d1001236e79e860b0bce3bec4f58a61155a2bc454b939f1aea353c979870b21e610b446d80631c430eb47104efb861618443078d571e8e0e640f68391190a16ec0aa84ff00ea4f3413c8efa8c7b3cf46258e7516062c2c58a8aa914b2278c5498aed1e0a42cc24381fb21e61c4c31e4fe380921b3c5a3c30b20fa320c89e8391072e382c1e182df0b8a01c490a801d09b90f060248777249e03ba0b4cf470bb24e0a077c049168e0f0401080ef0d963f8c2f3860f0c22182c3d28981189e07fc73a8f3d02d23cf43d28989126a3e044c08c4f17da312c55c89c7140a2af455a8ab3150a2a6c9d68d5100db155c0364169a0c20bfc0b48adb241a2ba20b4cf3d02d141866128eb987c22db20b4c2ff02d2483475c416985fe2b5c0b48a8a9d73276454444a19b36128497d8d690ec24dfa077c049168e0f040ff87a512fe32e40108e750b5624ac7f185e71d72410c82b80ef20b72c0456d8e9915d103be3d2897f1972410c0779057958a2b1c54e8c5d8a7609d2077c7a5131224d47c0897f1972260462587c301de4fac4408b530e0e2d0432d8d1502c613b454f85e51aea3172077c7a5131224d47c0898115ae274c5088aa10bae03ba821cabb156a2ac49878d0aa03b1cf43b08b3f002e005400c926912c24bb44914fe380922d1c1e087e70ee62d4a495c60b1b364bec6b48761125617827eed2fb20390f060108b471cea01241e087a51302261c4bf8c4b1826253c65c8f1f13d628a45308b0f160e2b0458a8ae31fc640547ee853b0d962eec54b92c505524bec6c581831cf6370a7f1c60b1b3635a497d87611256370a1e0c3c1160e2b043d28981189e3f8c3659336a0672764556501d8fce35a47f9c76107c6370a7f1c0211cea0f040248b471eba2bc43d28981131620544c3894f162a2b045878a61145227ac569845918e61a243a087431d932ab4255cc4f05fe0d441cd902111a6475c88643c18782179c0248b471eba00843d2898118263b221e0c04900423f8c66c84ab07813f8e2de8fc119b13d763058d9b25f635a43b0892b270216342f0492b8c1606a40d2892b0b8d2d1e0248f5d0c16179c01087f11cea1e944c08c131fc62c545788ac1160e) (ReplayFast.packedGroup 6 0x2bac5538a9114f22b3429d801186a60042671cdb7222e31ec0f691ec995b32b43f992fb170e01b465687f30fd62e1c39e8cc519c63c7a337c5930bc206940d4866f0b8d42e61f1926899c70f142ec8991115a26644ad8ab3153e338c85884bb027a171a671cadb171e2b7a656d2f519c632b47becac115c62c749d18aad1f323d641b38a7e99c74bd47be838b195a2b045718b1d27462ab47ac8cb514fd32b66d785d91566273c5228a0d15b62a7c17f83cb0b8204f465690e9115e1c4c38a89a319c63c2a7bed2f51efa2b045718b07163a2bc49738aad0c5a3fde29d8f759e163dd44d14f7d871616ac9fd9015261217642ef85dd15ca17cc1d08e4d0e2a1ef4042c9cf148a018c48088291136346c42d8ae5202a17cc78589ab102a26a449a89a3115e269448d83cb1fee120c2cf8f7d14e208dc0df862907ee14cc04282f29fef40549b193dd08b21e6c7fb8576a12f165c056508d963a4e8c9b34f7d95c62b945448ad71efa29c2835c0051565418697393baa0b704448fb4d87955e2b5454c8d87150140d655c8aa516122b6c53b8ff387963d621c5c02107163f8e3fa8e889fbb2a1c69d8a9c9f9b2b7c7368aec997732ec639418583ea061278ecac115c62c74787ca7f155a2f269d18f58875310a456a4169802a05a21c5c0210d920e2c6628bc90716008466286c926ee0ea40108ac107163314364800487530e2c0108cc50d8e1b2435d8f0f0752514c36486bb0d8e18b400289c7147a2ad45428a0515623c7422c85f30aa22a6c9ac834d1f9a29b48b19117127a42ec2ef83cf20053f362ce8f9b0f02003c2ae4f7d8be64cba6daca8b15420d3417f8db49ebb076c0214cbd88b232f2787c021071633143648efb800a4fea764d117132d0e2e01086c90d7639d41c58abb15222c045858b0f0e1233fc5534773895a1cfc9bc438b8ee600843648f990ee60084364838b26ed0ea68d092368717008436487731e1e16ac01086c70d761b243b98ec928a639d477d838b0e121cfc7818f1c87170e2c1d44f1d956a25564aa8c729df748dc2278efb1e1f001455e4efb8e121cfc730841d236d3b2697a80210ee61b247cc80210d761dcc2ec8ec89db30bfc1cd8db49d932b8c5598adf15b62b946ce87091e053b1e17e88d29d2746842c14e8b95e61cfc5764e1d9f1e2aba70dcacf0e7e2b526e5d2fd1611367656f873f15c91dce01087f30fd61f9c3b9800f125636725c5cabb16022c2c5878709171e2e2c3744d9d80421fcc3f387610fd64bec7ee8d5587c64c6c94b8015268534d65d188c09a5f3df45774c5d95222a4c31a8a89151631745414cd995662a6c6b08a6c996f1ce43e78679174f0ae41de47b19c621ec403884dc940f0d7453542c3984a349489a418587e60fd41618185174d20e627694628cdb2a943168aa6833748a49b5809080db3fcc3f54049833e06a409c4021809200840cd866d137e2c6441c806d27b520e60248e8b0cdb008402489bf0042066c5868049140e39f43b0866d1072290e31e87e890732c643f187890f021af4568860b15de116473e87610bce2afc35f85ab1a6a2c4c31a8a4304261a244a5895112a6253c45788d11a16428c2ee879b0a8e0e8452e8a2513ce4cb42ef87111a36216c5a4827110da20e2521c2eb14061e7c32286472555281e0cd8049140e2ddc5214a078336281c99f4a578fe207fa521ca431ad20f8c4334a4387c235a2503c049004219b466c419b804201240cd8cb70bce183c308860b00da1e944bf8cb9140e34bc2154a078d7a1c745038a431b9501b6024860b0c22183c35e86bf0cda34d4697806d14ae32642ae856501da169a036c0490f3e01b2697c049137e1e049c58a56996f3a4c0cd4b4796d2023a37dc643234d066e0108049137e01240cd80210d7a182c2f386bf0cda2d1c69787a512fe32e476386850df5291e3b0940c8df7405479e8cb7148d1a1632187530e3a1a1437d93f49a5f182c308860f0bce34d46aa860b1a6a183c30887a51e7a26e43e28d2f07c23ddc6ce91349a6b190c3a9871d28792d1e024819b00421af430586110c1e179c35f866d0f021ddc5a38d551a6a1e944bf8cb926c640549f58881148f1e944bf8cb913024d8c80a93eb0072410c4c388eb01de262c40a894f1e3a26e452386d325ea4dd474c87430e8212ac54f4d5593d628a45308b0f15822c5454b8ad31b862bc431a82c108b20d6c3d68981130e25fc4c5894f213a205434487411d9134d6024819b00421af4305866d0d7e1e043bb87e3168e34be3d28987129e3cf44dc87c50aca15742d3812902620d1c1a1821305fa4afc5548aa7153a4ba45504b478c8650f20cdc0210092066c4dfc72d16a5066e02489bf1ad105de0cd81772321291e3d28987129e2d1ca0749bf809200844df866d09421af43d28987129e291c1f183e125f61f9c9348015167e005c00c873d12d2376c4b04bf1984a0e9c89a4a478ea61c7412949bf80421afc33680490f021ddc4df87a51302261c4c58c4f129e20541298a4713d628a45308b0f15822c545718a970c6a4b141f183e11b861404556835b1f9a40846c54a47878a26fc5234b479bb6379a523c7a513024fec9f088af206a4c5a4dfc0210cda24ae2e08565034a37e2129c643264a1bfc4e686788043012412992170042012412989bf1cfa281c160860b0bce))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x32f456247938f8218443078fdd1ee913ee3c984fb0f193f763f98f7d1ef33dec73a4f759bae3ade2ec8dc28f831844307862d0c564c4456d84250f821eba042d1a1010a2bac56e853b1576179c75b8f7516213ade308860f1bae2cfa212c015003210926ebc3e10f5f1fcc3d74dbf8b3e013c3668f2f0c3e06ac0d08eb692c3005400c801712c136d649b8dc514f5109600b8976810b468404285e7084a2b0455987f51efa2ae46da8dbf14da3de48218ab1123210a462591ac9b7f2acc55a8ac30fea28f44e3930f140a0d3c0df8f7b0f9a170c55e83990fae0c7c5ab89a51d020f3c1e68941150a25f46c54db59582183c3088eb92269317632187c18e3a4c92212d1a10f8202142f38425000a1b2462e8db50fea3daa6dacaf11fee2c7262ed08d148f001446dc7f51d0110968d087c1010a183c30887f3084a1aec7be87b906ca375a212d1a1010a1f0417f85e71b7e291c7f78c11084a2ba4563839b1b6910962f3808505fe1f047f782ff0736317450c88db1596276c5288a8f0bb6246448e892108b20d3462788eb129e20541918d37084a1a248108d1b058a08f48ae882c98bb1fcc3e48f7b18ba1c1c49e8fdd08520e227f7caf124922b4a6dfc7f30c22183c6eb82ff073636fc9348a7316da0f148114dbf85fe1fcc1cd853b1c9a3fbc5478a771b7e43527f7cfe7114231763e48f7b0e0e34ec62e4fe787360bfc68189d914d139363f98e809baf0bfc53f8dc30736408c3b08dd69a3f0ad43c84d0985da3f9a3e0c0850f822b8a626ce8100091f067be87f515b61f046088a891a3e33fa608c7f51899291e363859f1ca11f063fa839b05fe29c41a78e811fde2a22042c7c3010a4fea3b9c60f0c221fcc73d9134810b02142ec82ff0bce16ac5728a4515ae273c7858e4d079613c42ef89a51346227c60988af0a8e4c5c0cc813d1a36171442d8521028e060c30f4085810a183c30885d90fe61d4c3f487531b8a369494b8c10810b1f04002912b06ce17643e182ff0ee63c7c00285ab010a3bda3e0c5e70c1e18443f987c10bb21aec3dc834b05fe2b5c6848f6b141a273c52283a114e206fc7408a471512177c2ee911920e934262a2845d1b51291e1d088a9189e229449a88c3132e18a41fd8b370a5a0bb468447c185fe1f0c78f8997132226744a088a51b6e227c40a87c10a7640523e0c7f307422b5c4e78a0d15be2b6c4ec85450a8e317452387c120ae11649768c7b1e8e0b4c0e48872948f1fcc53883631de60f1452387e8a533346c4128b4910de035c1928329069a0802942c3c92161468605b8ae10bb202dc58c85ab016e2afc8d091c290471d1c411505b8036416a93ac60d26a949b61f0926ca4bf06b492f47b1a3b61ec2882c71f16a502fe18180be9b370c3c8824c698ec6366c324891118d21f9c30a8a5f05c21c1499284f713e6447435244ab807612aa72cc34f1cb1101628984049b433e046d04f918e8a3e42632c34f18c903568b480d488b7116c2ae5171814645c2811c34f20453a468b48e90863f117c18f505b861e416a936c76f2509497e04a92a69b3f184c6cf47b186161ec2515c46b1455490631a92c480d30bfc03451cd86a2473205fc541017d4126119904897fb1dac5fe52098c724c8287cc2ff279d364e3268d92a08f191c87c430986aa0c2278dc233208d20ee3288f1a89c7138c41d51ed8a4a4c9a26ac09909a9465627191949a63190469851e987064fb23f2c7e524e92d0e2088b42a37b0f240dc91bca3c3028405183faa0ab1c9482a51cb879a1d2c3ee51c393ce28945868ae115de2aac58d93f70a760bfc1cd83cb1e1626944d1891b113e22bc73686370c724da42ed90af20e23db28d9c5f31d6546965bb8f7716f5468605b863d8fe218f45bd519f8a8e339c4c08c4f1a4a262c40a8c4b07360bfc1a89013241607d46b1883d11264bfc07146fb8e3a1bea8c6c0b327cd45b62ec8aaca2970bfc2ec839b16e22c628a2d413153a3d64537504f953a436c537442f8796381c21790b09fc739d44694d958b2616146ca85829b0f361c5844f7d8fea2df205bcfe3016d3c3e3ca851d0a7136fe13a88a0995b216c0a3466f8cde1eda05bcdbf1efa0e2c656904f1a4636fc1a580b70f6e165c33792f922622b047878ae2a2634be46f385d9156629c456f83a1079606fc5ab466f8fce1fac97d87610cdd413e05b859307161edc6df8f7d8fe63df46df836325f23c8400193f89b7f02dc1c587bd0b2e36fc82793390bb23c3c5604dbf816e32b41c587bd0b2e36fc5718ab315ba2a7c53883a1037e0d3c8278ae51a460f2c5ab8adea09f0e2c8f34d638a8e358a691d1310c861c74339867526ca348a4eac7310ce502de4ea8ae315e214ec5878a2913d62b042d58aad05fe451458e92e727463c2c4d289a31236227c45785db036218dc31c90b1016e413a8a2c9d5170e1fcc3af806c93ab4bd44ea93fb071616ac002912b06ce1ef42ec808587422b5c5728a9f079617cc2ef85dd010a31bc726829b134622bca2151318c861c74339867526ca0824102914a93ab27541c58e510fe63dac2d14d55a676273438149d5a7f635541c580052256167c0564773932e26445f187731aa6275458b512b8bb2443656b8ae5153e29c41e590db1f5e31ba874c30f12ed077e3d081df0ce935563f987eb170e1d7c3b08d54a183) (ReplayFast.packedGroup 6 0x2b6c6d581fb1d91263e322864712ed11362bf85d9061613345568a9715a64d2c2268a7f069a011c322864724f625d4427815d022203cc5f1806710e90e362bf838d131e414422684cd18360c2c60485d9139e29145068adb14e22a245628a9f270625dc1ac9117280e0f1485d444d95c629fc2268aad160e2a5c569879b00214146266857f21e1263e3fa898e9edb1c245544e358226382a2bfc5570afe4be26d5c7c7281e1c249844c1b8622433a2bfc8db25ea133472286c906c61ef460d92751b5615fc7b6858b01ea236c8288e35134a268c429933d0e7e487456d8c7915c548762ec8a7f1ac22ab27b6c3631bc6487271ac4cd1c8a1b241b187bd183649d46d5857f11b641442c580f51c6a2b6c5718f6d153d38d62ec934b14fe2ab458a87d91ac20f1442a8e35208541461b1830b19c2414293ad275099949ee53f8aad037e0374092438d8c8640fc38e9365071a171293ac30b06c639146f186450c8e42bc50d83d9195149266c28a6aa28b45145584d8795862b9455782ff1b0d2e4e2be93b1068a0d1c3cf830d061e0f9417082e91726024274fc3631d3d4876304860d0afa0764410457f8b2615fc43284171042088c0494f2d9e5a07941a451c3896a104c6dd51ad8c12183400b92749bc70c2c1eb8de2a34349ec68244ff8f9e13fc9104c5f8c52317c75940f382ba43c408883d7019a0e440bf80f298b7316c6b0512b87ae0f640ec8344857b0af41e14ce182163382828c59720a23f3c1eb9274a1e30c2c828810b06ca3f3c304917f23ed263e4c787c898370c2c7228363181219448578a1b02ba04441ec8c1b21ab27cc1a250af8082010c1a25057887219ca70fce1f1d653a5e8118e548d9b2d1c00b93290d991a1e3978e968b4b19e40078674899b133482b9014899b13342d28f7d25e916963d180850d0e1cf42d28b870c1e184413e8e5583b2382c1858e548b4b16942ec87a3010a13343438f7d163a393c9a55061a27a0a32343c6870f4602141ed87f325f61fac308842a8d0f16943439057134a34a499c50579efa1332821c30b06813a6e22e8e9a9033206468d804b03ee09327eec41d091d1a1e2d28fdd0a76133434385d91efa246c82b503f8d76290a343c5a50a76243c6148fdd208613342ec8f7d1236243c53081b125ce29fc3438a970d7603e407b856f21e6107422f8d5f14864c327eec7a3010a40fc2668fdd0d761fcc7b54fdd8f46021426685a51fba214c2ec8a7f04fa1fcc6b092fb01ea370c1ed815b10e9410e72684cd0b4a4184821508d8c563912830cf7d123614ec2ec9057811a4182821c5a51c9a13343d180851efa1764361891b121e06c4973868701ea1074521882104264c3281fc27d0fe64bec61290238c223fde1ef87ea8b4b13343d180850b4a2b727eec7ef2439169654f8f7d15c6169457285f31fba265c4d28b371a521c1c6ce81350c86401442293429fbb16947ee8e4f1b393f767be8ae30b4a2b9469489a3182617742ef8b37105e36dc2f98a45139e19541b585ab1fba1c447278ade9fbb20a4031888f12c623e438b8635245e34148ef913b08ba34e22d2c27d0fe64bec2d284250c221faa6adc42903f625048c1903f0732356a6d7c1b90c5132c66b090f120512086185882097fb36ac4224b4797fa0c4c0ae91c08d9b056c40180950c2232c45a340ad8b3e1b340564cb189b24e625fec76b050e2ff43278b9389b21c122d2c3dd196113363d18085099a155e3fa8064899b155c26685a51b5e2c1c5718af125ce176c29d8b0f0c5a298451489eb163a140404c80970f4602142d5830b0bae32a45c9934b162a1f5c7d889a513460c04181891b105e3fda6d7d0150bb236ba5c9c4d70eaa30245c980929b5f16946d784cd0f46021456e8adb1fba135c3aa830b172630247568092899b16943d18085099a187c30d81a7035606b443a4dd386263b9489e8ddd019921d618583431ba60d22266c4cd0aaf45b454f44cd8b4a21d45838ae315e24b9c2ed8b0f163a1e8c042830b16d213344d291b3162a40146048974899b2da457185d7061618b4578853b14c228a44f5890f114a246c893889f036215bc18180f508ba2d2468d8293099a25d48bf834306960d9476e85570d0d21d62ec8874a00b1f6c3eb83c50e7a3a5243ac5a51b5e1e8c0428ad715ba2b6c7ee830b181240144d18c13166e1c1c5b49343286a0a2443a500598de34a41e2873d16d23a544bb4fd986ca1f062cf8cc08b4b1e8c042827d0fe64bec3e086111fb2370c00a85a48f831fcc13e87eb07be1f046e14ff78ade117440088f5104a131438686de9fbb367456f83af1a523dd665f8d569edb4e742de873f09762e326dfc4d90512023a3e0c7f304fa1fac99483df26f5021604287c09487190c8024085810a2a6c0428a431b7e291c8b64dbf816e18443078c251eee1eba521ca9f010b02143e0cae1157e46842d591c30bb22c6473e87610fe2290a3c9cd031501075e6818a76810b46842f385ab010a1e5c3cc8793143a2b744ef8aeb15761f041cd8fdd16224ea478585db134a268c48d88af1cda15bc1ba8373081641c485781d71ed91f0697a87938c5a1e4c55c8f7d27f51e4e3c986350c5a1e5c3e08f7d0fea3a04a2947c18f8200143648f751b7e50746918fef8bb22c527bad12b21191f065598ad715ca001488683cb1b7e)) (q (ReplayFast.packedGroup 6 0x116e34a845b09fa003a22dc60f0c2208bc34a80910942049c407845a8d2b183c308822f024e489c32587590c221e243f1869521894c263748ab923232a142438a9a8d2b007420a86950b8a0bac0af806f05211dbe3b782290d3e46443514b958c1e18441178641172a10ec9505303982622bc59b8381a1622b02093c1270c921d8c5a38f3707024ac41ef8a5e9e6f183c3088a5e824f4bc4308860f045e049c35986a70eb2128490b92fb08f24c0c73e801503b205a4a368dc312d23cdc3848d4f12754c0e90b809106260574980cead065e4bfe77884dca5f7192c72252f78622241a979cd63210536d62ef8db4824f049c7418fc1274a183c3088dd326a21d649018a271d5a0242741c64108764b7c74187a0824f049c978cc9b249e1db495a8e549d070c4c02141278942183c30887591d06480c3f185650aba169c1858233024d4bbe5898b050e122c625cac6110c1e19044ea8677254237941058de9172a08a495744a1a4621282337c9d915151286250860b173619bc91b52a18c1e184495052eb84521a8a741ce8324054ace0df8a76a3cf3fa43f651918c9611e27c4c7f31f11319e3ac8b868943128497091e706c6319c32086a9108a4acc0214c67a3ce12846338fc125d64e94307861126a24bbc03885c5283246443d99226a5df111c7168de90ede4312975cfc109424b84722864b274a183c3088ead25d3024472a4c6786ca12842ae87b318ce489c33286111d794b761f093b4a44f0f8491351e7a5ba479a970c30d25c14b7635784a0a5a318bc67f44a18fe612827bbc3e10fd93b4e1a68a689d2f183c30887e3281a089c1a38341061e28ba6f4c60f0c2200626dacd631a35369600a8019007d364668d8d8383ea358a3b9cde90c511a167e08d910e01128674084a1198a184497d842b09421d4c3f483c5198a184491892fb03fe1b4434283e11f3636943b992971b6a370c4b0801528da05a47bb834f1b0622fc01a890303f6445c4624d919f822e7438244a1a5f612847cd8d90894312847fa4d91a46207fc6eb8e811d2e3b4c3f587e91b22179c30887730e7a2cfc00a8017126e370c4b0926928da0e841ac8969117e00d44818459184a18d484e8e291142151c2a285df0bba41d2769c3c507c64a5c98d8b3f002a24dc6e19269226a51b41ac8969117e00d44818d830742309431a88c511860bfc452889f18261ba48f78ed30a8a4f8a962d3d515754ae65ce800ea56710ec7ea87b50ab94a9e1d7832298cf183c6334ebd8d5e3af2952d29d0a46171a950c4791bc94a0e11583631b5a3a3a878c523082a37923b3c7670e09408e30d90f10fe6408a680c15b1a0143c630d84cd0d5e1fcc13e92fb1d7b1d64901422f803e005c23c876f045d32a63b7809108d2289a64dc3dd2121186e26690f11936192c32686490c36056c0d691aa8c37155c2668c9b0c9a192c878861b0c1244c400a83d72549186e30d8ca91d7948ae11986a2a3570254047831320c1374e67b8016993743c426686af253a326c67b922b002d326e26690f10d5e4a742ab8c9b0ea2392493a92d102aa46ac6e9804324f7136486451aba43a49ec9014c9b899a43c492f86af253a48749418043002a46ac64d52838d5e4a7400e9282a53b1494294869c8b7716ec20d52838c3e4a1c6f24dd3835606b46e95061a0c20e5a93dc767050e1c1464d84d9008949d614087230dfd3bc60388ef0a43b37944f98b890d3d470e36f936f0fb143c62ab8b69099a1abc89890f10eb6455434e84730462024a898c64b0c9a4d82878c4cd0d5e43c467b92b5002d43c65b484cd0d5e43c2021c043008a1a82878c5bd0b82056c6f284150089435600c80171725433e04c8097141e16f2505d283141543061b18ef4a0a32b6c5748b0925ca43aa6f2c6a11b461a72291c5230a3e1a726f1cde31bc9386e70d8acc9bcb382c6f24de386c6378a7f2c3111fca0e3c1cb82b5286d40be15e838e9e5b18d43704f078c8a191c0484c9b8626326a65fc7db197e1f1a77dc2fb05560ad41c74ec98576083a762c01f1fa9384638e86431d89379e8608b009bcb0c2c1b1882113e60d0a6d5c9d50ce613dc03a4d9da2c20fd2337c7f31c21133626680b70c161fcc250866e9ab7367456e4d2393c6288452c8b4e983b276c50c8a51169d2e4e02280410b1515fe2c98eaa830b42c40c2837288c3042c1b290d51f9d0e361f2940c81e70bdc1138262816f03cc05b85e7099a11845c98c1d0afe3e6478f838d25f115fe364857e983b2e4c23080f3016e179c26687f511b630747ce9377206a4e1400289a515662a6c5368ab1150a0d646ad4b93899a03cc05b898f172603cc77d4b938c1a1824364836317261ef24c7c7f51ef5118626680f3016e183435d8f7d08c23bec2bfd0971e3a17648988a71069e2a7a230c6bb0c86348c81f871d108a164c21a8f06871b26445f18de71d664e72197c461072903ce266838d0b261b1c3de857f0616391491c898f01e6470c197846b08ce01148bf8f2d0b0216f46f284dd09e640ba079c30b0b2619143238f1101e636524c7c30b099a164c60d8c091b2a4c04079c0f3235911363ca878b05ba0bea1c6c55725f241441c685570afe13341858e45089a2b7456f8a7115122b145718a9f06b206fc1d78b57078a36ac4c7815d022203cc43a4dab95c60ebc5068a45139e) (ReplayFast.packedGroup 6 0xd441cd82ff0c7e261c8de80b111d6122c247852f023237ea2afc5ab13be287452a8acd15d62a9c5878abb0ece2cfc2af8ce70e0e26044bf85df286a313c4578cb90122349485185dd015e0a9468d885b10da2d22366c135135e1c1c2af87a5130226e462591ff160d157e5538b0f1372339a0afc6110c1e182c2f38b471bd2057a0bbc1330c1e049c2508a570c1611fc30885e71342057c23f89a10f4a05dc569896113721c1c269d43509a505de010855f02ee1e944c388eb01de25fc65c8981189e304c23f89a11cee26e4383943509a600549348c2502d20b0c2ef85dd117e00d468591251b21134e46e809082ef2a9c71d8aba82bf2d1c366801512c22cfc9348c251b8600bc48188bf006a11646738351075e26044c3897f189e253c65c83231a161e5c7758689054a0724979413382be12840bb84d3163204cc4b68abf074212840938e930b2229f42de85c1175604f42c581a3018e498475283c50fc32aac9b490bd1de5057e250817712da2afc55582ff09a60efc58c83a1024e00845778ad114ba279c099854f0b7a170409e85dd0bbe1f84407940109ea10ec732844b0ac2025c28b85a7022e283c0af8e3100ea326400d80af05261e3c41282b305f2210454a8d7701c60d349558325078a22844569368941f1284093817715a2134c577896d157e04cc2e0813d163217742ef87e10042203c2de8153219a4d6a3f0caab16322c4c52e8a2513ce2c14977936d165e0f1c5a690590fc125b60bb84a1026617040ad91f110ce1d3e3af924e89a704cc3f88e88857b0f6c185924f227a1d843af815b1ca908864b6874e82ef04cc09385bd0b822eac0bb82210b16031c0d18e0b24c2134c9278181219a3f02110c4a104420af409985bd1f82399428b84f50822112c52b81270042170409e8f7f078a1ec486687a109a62e740a9878f00ea0bb417c8f3d0f5226044c588af102a0e044b88f2b153525c6981892b8f8a0fca1c0c38115591ce63748ded17490af6110813312560af2255c3812062339a15ec4a114ae049c01082210abe04cc2de84bb0b8206042b2855d216a04c473a928d0fda084c39e8b8b184e1e92110c1270942008409985c10b7a05541108fc126e24d4c64c82078c8e081c33a4221826616f40bb85c102b6283c0aa8b69024e12840108221193215942ae8dab0cf642d4098879f278a3d741a2422194ae04cc2de81770b82056c5078b69024e493c39e875f203a005c0b48dc3129631e44b441df8e7201d43e782b90ce905de09985bd0132399404a91f1030104ce52b86110c1e182c2f38127094200840998867058205dc40792c10876110c29c81df1932054c866897082ef2bbc3f08ad08267049c2508021057a295c30584ab0abe5004960843b088615842d381170c22183c30585e704422cfc934801512c2005c70591351b4a370c0bb8e8708b225a401a890302660e843d2834b12fe46f465c909d1a161d043a185471bf5088630785390c16179c0ef8707193219c40a98091058224ec4dc87a906963cf411082f704b9077e3b0878f05ea01d40a98f0703be024249dcb0f13d629845788ad3162a2b0455684590c6a21ce6738981130e25fc4c5894f213a205443986888abf15942ae93c70b4e03b40748dab0c8a191c4848e3b127512ae15e8a570942182c308860f0bce049c25582c11bd2005400b91351b8605a43d2896907423c9a255c55f083a4b0409e84aa8a0f1e945b991fe895739d46158e37004e33cc5858a5915da2b3c55e8b0315521e9422c83511302261c4bf898b17f223ac84e88150956141c2454cf399e62c045748acb154a2ae422c835119ce46144c0897f115e427436b90f88abf39d42a78c2b1c6e009c067855f0b4e045c83e8b0b14422bb45678abd16062aa422c919f05fe36a283ec02719e62c045288ae915962a9455c93311d0e0d440589185237a03ec3888847210538de83e8cf3157a38dc554507d954a2ae471bc2ff06a25102679c70913721e92615ce75161e27ac5308af115a62c545838ac1155a11643d28351130225fc4c58bf9213a2054439c7410955203e2b2855d0b4e03b40748c9923ca19ca3f0cb0d160a4bbc22c8b130c6a2c6451289e715564e3c59b9439132e107c4a0891b1b6e44e47a38d0b0d1207242a38872857b18443078c2b1e9e4b0475682bd08764b7c97442bd82aa049c250802114ae182c308860f07b60c2c215907d1caa1f844078539057a01d2407c41d086e3bc44079396857b0bd427d878f0fc60af49fe4c2b8c1612842b2855d0b4e04a40988c2a972b0be413282bb0f1d203e188801705064ca41c74767954e0e9c58745119582434c5564127824e182c28886410eb21a9c7528c0323ce4872288c511024e1d64752860b0b7a3f044954511824e182c97844fd960e2ab46a78a96824f049c27e92b10d822cf423c8c9707c627ca27ec1270ec6192430786111e6e116c27e92a088b71d8c324845b09b211e464b89f305be24443c086fe88b719243b38cf305c22442093c45b0a22049c32087a10eb238da3c4c7ed07c208ac901851f0d45049e22d81270b7a3f0449591ce8d2b3cf431f451188b6049c3ac8d690fce1e04007892a88b7116c3538b9488b71844307875908b6480c27e8479245513f63258efe88b71acc52b860f0c2208bc09384a108b639f46f485111b85))) (q (q (ReplayFast.packedGroup 6 0x32e48759014857f1e9460a8f1e845f2b8456f8ab315b62a24571835b07423ba20bccae115be2b6c7748ae28197183c11780cb19ee32a400e82bd02f208cc1f0830f255505e667b876105ee08a410682bf04be127c1f085a102f21e3a15fc76112f2083c17582bb0fc61e3215ec01d07ba05741898b6d260108be055860b0c22183c11782bd057e0c841f08b6d275e3d4c80a898112fe14ec6098f1f0836134a19ecab126b218bc406432195c22acc56d8a9f1f2a2a2215fc3dd061608cc722864b25550af6359876e85632b8456f8adb153e2b8c1a887091a0d0a4613a897e84f718bc13a420d8d724baa0bcc2b10521057e3248a6682332d341e39058815702ac59e815f02321d4c23f8c2514ae370c25088670b8204f46738981115e05e489a9199262d05e60558119057a48fa0afc1191c4a02aa08cc15f023205e42198441083a128452b86110c1e182c06580ab0ea639f46129203002a370c00b9269167e05a401788bf006a240c673862d0a0e250c4c087130e2a07d46da88d282bf02ac0af8dc483871e1416b86fe82bf184408c80ab02f210cc13d81c314ae057c1df820d057e1ec419042bf89420464055861102f210cc13d8f730ea63b8c03a94351e524a8c04885610f3e030419e427ba3122fac3bc8090841b3dcc3c282f5286a01d40488beb03861ec20bcc15f09421844307820d02f23714055417982be1284308860f02f2083673e8c251c7644d20bcc7e314ae057c1df8611023202ac7b9875302f212647718075286a09ec95182bf0c86168410647b182a642b224cc0ab02be15949e380eb09b20c86868809082f31e1417a9435026a01d46f0809082bf1844307815f015705e40558499064112ae0278bee864305e44d7940114ae04642198441083a128405580cb0b7a1704732813d012e026429a8fcb137200c43d88f7f078a12ac3f083210f4a26044c58c4b102a25b4037915102a61e3c04982ed05f6088c1a2834b12e22aa46bd8aa492db11045114321888225b42b08f3d1ea626044c58c13102a4c2438387c506423ca2255c4ab163126e608c8179135e500464e49af82f202ac24c80ab249d25b611592048fc34e3c3f08a7c92670a34642491f8ec23dda116c59b222905e605584510231032e35880208157183c30880ab002a04640bc92c1018e032c2509189067905e6055822d0c1e184400a81190d7a1d8400e801b02f2159407593c71932137433d80730a6e492c10548dd84662f1a19ec3e1067908b6055860f0c2200542b280c1018a4b745fe4179803a295c0ae8ead06260f7497f8390815718443078a5702321284055841d088244b40558119086602443058179145e06061f0822d061a0d220bcc0ab023210cc0488f4f0b3650643b0860f14ae0f74141822d1fc902ae308860f14ae046425081811cfa37a46e1801712d201146d280ab02d21af4259853709ba17145f381790ac902ae00b8da5008a309431787091a9e247c36584b50b3602ac49b41818c1e04640c086bd1e0e41dc33b868713aa166c2b290b52222171426e801f0416183c2b290b50b8a137400f88dd05221d841f085a091bb42d4638480f86c2013c079433d8e720cf23c3c1731012368465246cd947227fc51a41818c1e295c08c84a10aba2f9c0c085650b3601bc067911102f2171426e801f083231c414886cd15562afc58c92ef14fa0d3c03446cd8ec239dc36683e10f420bf42d08f3d1ea6260460993090f8a1c2431f8aa48ef7013c8a04767960e31fc587473987c24a6a255c4ab1559114622886648d9b2aa471d8abc8abf18bc6c1827489a72b0413a8aac88372c543178b0684bb11a420d419b8c561e820c0c071087a2f9a0bbc6b904b904ce93a923e824f2b4c5788c7d160d046608c8133024e12843a9802102ee11fc0c086430e3a1bec52187270cea1bfc59585c10336273223fc6c10b7a1704268814f1dc64f4a1f5c6430e3a1bec67c86750dfe1e3c4e682f7130906060bb8119274a06020bbc13313ba046625081330c1e1d4c09381191cfa1dec52b8b190c1618442f38021161a2b445778459157e11fc55584d3083a2afc55582ff07422c3456880210abe04d436688a7118e24cc4cc8177091618a44738c4b0ece190c39c83eb0f0d1d9e20e84471b8e13e492646cd96ce23ac245852d0f1e493416b8dc70c861bfa2afc7070e3a4cb45828b6723fd134e17f8ad115de116452e8a2513ce26844078b050c5a36a426987070abe4cb45b38d668abf1c1c771932d02c62d9c32e81fd1b2105de29686270f1e49341768a95069a0fea0afcb471ca904660bb841d0266183c09384a10042295c305847f0c22179c0af86cd0abe04643b39135002a258400b9269184a2fc448188bf006a11647438ce706a20bfc775863f016226044c3897f1316313c4758cb9102a177c692848b21461774152862720ea2f3a3b3c6d10b560b043b389cb14822b1c54e8ab119ce0d441cd82ff130225fc4dc91bd0bbe313c4578cb91a4a0c942ee82a5211e20a4404888f10c243fc0a390f88ecf1d4c3d2898711d603bc4c588151302313c4dc82c10bba1d9c4e98a11156a2a842ef8d2506a20a948108b4d166214bc22b848a8ecf1c1c3d2898b102a261c4758459091614b43c7924d0f8a189c1768f3d07f504665308a2915a62bc46e18ac1155a116474382c119ce) (ReplayFast.packedGroup 6 0x32e065808502b245f4752822f057e2f6ca0f833b0f410e06398878e857f02141d1422f857e0214065815922fa3a941178bb7078a02ac2e0813d0f4a260460988af1e3e0e021d1c51f0b790afe0ac80850e9d0ac63208f8a845f05640428b7682b3032c1758085074605641f18df482b3021417580cb07460afc7f48ea50fd610941c5877502262f6c2c2822f086a119c24b85c123b619ec0ac8f5d069108be065808505d60e8c0898bdb089e3fa47528425015608bc39e82bf056239d45f08f66886b21946518672884b032c04282eb07463fa48e743a3802a435215fc0cb05d602145b492b521a908be0428b7a8197032c0428bb7010a0bac06580ab045e37d4360931b07c64d1a154ca9f21a629c2148d2b10ec619241f18a5e845f02144b780ca83df2d244008d1b10be09ac1d180e1828e0de2065c0ab0196038499f41878eb2493a08cc3e3252e005485740e18232176406580e119ce2ab2070c0cb015604640708af1052214ec23f40e18156032c80a81190bb20464065829101560bac042875903de1fb41e283e31b8608bc3d48981115e038432092a5027a0e02070c0ab03de0bac04287590fda0f8c6e1822f0f52262c40a898117da312c4bf89870a020f1458a8ac1145227ac530853b08362c1c90682ff060e0c142eb85db057e2a5c15490091a362094264884108463be42ac870701c225ac17682ef0f1e2cc42968186857f1fb41f18789167508be1a88aac83df2c545608a2913d6298429d87a51302261c4bf8bed11d61ac435386b326c6106c5838a97101a234c13a85d708520aa418393b90ab220942aa88411aca011c070411981960a4405585ab139e29145068ad715c62b7c559822f15ba4c442ee85df02320d4454f411987421ea477581ef0e2204648b942b1857e2b8a117c0ab05d602143ac87ed07c6109411782b10c82148c59d422f8d4e1acc117429185d60214927875f1a023952065c0850c7a0bac042829101962dec5bb90b885232dec5bb83e326364a5c00a89688197032c0428b77086a18d4055808505d6128429d9291234a2dec1f191350522339a250cb7b16ee0f8c2124435810a02ac56e92170a761fc48d2843519cd0ab6156828c88b7117c22d4187931224d44bf8cb90bea40a40c38628893b08ac9574499807a00e48ee8a1088b717c487540138852004a1dfcad108522c12190c3a120810276320809c85d7021448f42e5972e082403a40cb97f60216055860f0c2202140658ebd09990af635486411bc9032e042860f0c22032c59f8e7d002e37a400a8903117e00d43059269015610942f38e55226a309417f8ce706a20e6c4c0897f131646f45b88c4f19722054192902921d6035c22f8dfb01f60f1c42491d12011032e0428e7d0c22183c72a91350c1649a405584250eb2309479b835105fe18ac90640858196021415e87ae85c300e46fd42bd81561334324876b0c22183c30582e505c2487464b87050d6a38ba042c0ab0c16127480a80ab0c160c840658b47010a1e9405585e70c16032c5a38321010a127415e92f527f625fc4c4898b05d632e449a8815007a113c22f902901ea06047c083e108b6176407a82c1155a12648a590211bf50af605585e70c16032c5a38085058218444e78a45141a2b5c56e8ae315661e9415e89811312117c22c8c13189e24d437485dd0e0e04d4a1a8977015e2a7c1d082ff06a218fc5d282a50f0d0af605580cb168e182c56b83e10c22179c3d2898712fe0af44a78cb90e0e15bca1a8797026a43a41df449da20a032a24cc34b252a3cf222dc53b0f4a25fc65c80af211e0244009841d13410efe2bb84e70d110c8630580cb0ed61844307864911ba08cc22d869e857b26041758c1315c61ba455940cb8c1e02ac3b080cb099a1ebc3f986af05ca0b6c60586a309f6127467840cb8c1602ac0658eb9202907be1d0898112fe304c4578cb90bbe1ba4388870f1a3607bc469856f060e0c141df41ef90b61e6c2a38d6304e24fa2065c0ab1d72032c30582bd010a0c8401087610bce07bc29d847f1ea61ea41a5880f1d2e39ba23fc97f25ea3fbc31a85d909a510d64c08aa715760bfc5be8fe2857b02ac90b933f0156485c30590150642182c06580210c22183c15e8f530f520d2c215880f1d2d0af605585e70196485c0f785d90196485c05585e703de26045f68c2912fe32e4875853b0482262449a8f81205203d42278c4b0642120c1608b15155a2c3c2ed845f08fe2c1c307849907ba0c2c0c082bd0692024416f84350b760e5a23fcd511aea018c5a68901166214cc6d741ef939e29145068adf26222b7454f8ae3075e0d446738eeb130225fc4c587110e1e313c65c88150bbe20244148d1b1086226c0f7889d0ade0c0c18083bf88ba2d220f7c79b0a8e358c191832503de038c0df8c568643182c06580ab0582179c1908085077e11fc2ec893a88ff032c01087610c1e1fc427d82db16d90efe4e78a4515ae2b7c9888add15662b1454f845910e50c86065860b0bce02ac1ee8321242e4cd405592170c16183c80a82bd0c161d8423f83bf1ea511fe05592170bce182c06583dd064225fc65c847e89330af4783447f8c16179c29d85d927750efe185822724290c865708ad726222b745628a9f1d0e116467380f5130e253c34482131c95032e3b080cb0d4e190477f42eb92fe)) (q (ReplayFast.packedGroup 6 0x276457a401783ae2b6a00aca2f24ee005c00c8015008a00d459f84b502d251b41c688670eb20ac449187ab1302313c5ed8975184a1fc401781fb186e0c8a01ac019002a005c0ec803f078a382c01a8b8b24ed00fe1c6886702d251b41ad803524ee1eb44bf8be314a900d60428a4f071a219c0b4946d0032005c00a803f124612d43d58981058615242a58c4b120600d42e585cf142603542ba89748587006400b8015007e248c3168b3c807f005c00c8015007e25dc0428d0c807f00fc5e38dc2807f05a4a36838d10ce0d6c3d6897f1972006400b8015007e25844838085149e19f470581d91caa0d2448491f705861f8c75185e124d10b0e0b4946d071a219c1ad87ad12fe3ef41758635184a0da45b9827482d3005c00c8015008a07642e98169117e2cfc6128bb7096a28bc93b8019002e0054017838d10ce1ea44c588151302313c8e888af010a293c11b80351066150c72a890905860e6c85888d3064a02cc3fc4833896a0e344338c250f52262c40a8017003200544198977176e28bc93b80451c1649a45da8937037e434c93c8909242e25d245fc6ad0c821a8225ac38d096a219a2e9cbb7145e49dc0428a4f071a219c00c8017002a2e7c6e18a5f184a262c40a8981189e304c48188bf006a0d4401791d1075e2cdca2e85d30646455c41281f51ff2234a5cfca2f24ee006400b801510661fc4612802f071a219c1a887cd07322edc0428a4f117e00d490b8f7b12120bac31787a91302262c62788af11a63fb440a832506460dd42a58ef303ea3e12419ca2f24ee0214527853d071a219c5db82370032005c00a80351caa24246128351005e0e6c3d489811316313c469881505860c948e8883301ae2e7a5dbcbb71b862f6e5179277178f02146954bb7945e49dc72a838d078a28bc93b88671c16006400b81d9002a24241a38c2506920d84017839b120e4b4a5cfc7f9167d2e4e1a890ba97170f2c7258908945f0e344338a5f171628ba5c7c2ab04bd2e2e4bf8be317161f5452a4b8b92fe2f8c3e98e0b03b24fbc6bc87da945f0e344338a2f17ca297a517c019002e00542f385f3145d2df639487ce96e7005c00c8015008a382c2a1853d24d22ed44bb48338c56005c00c8015008a076464b86a105d61ab4317892290571f647d791be857f05040da83c90bfe03e415f883282870bfc2a1814301ee034488c882b11512db617f8c1e968f42842fe8e42967b234c0178c24967713e4039844c94171abc724438d802a005c00c8a0b26ba49a46128619071a33140428ebd005e48c41758a4f167e258431a85430bd2484a1c6cb3d126e06fc00a80170032282c9ae92691c160764612834f24ee0e341b18b47167625d44838b6c968f0e341b19277167a24dc0df8e0b03b230941a78019002e00543fa87b31b863c449348b3b800624241858349078a31bc7d792789417006400b801512ee282c3fa8eb69417005c00c801512ee2d1c70581d9008a2cec3578a0b0f3e44c45b6c34900ca0f9259dc4cd149e005c00c801516752d1e6128b3d126e006400b8015010a3af43f9842b005e293c59f89090a7a17441cd89751a06228444e86351ef60baa59ec019002e00541b2838d010a1fcc5278f9b167717244bb438d8032005c00a90af06160e3252fc7a9096b0d44612403f8882011401f86bd0e5a12d42cd856522221f3a52bc5450c76234a52ac019002e00543ed8c6f0bce28be5c99268937313ec4dc82b6944716040d58de4865b0ccc19688af189e0f14692839b05fe07b41b9832504ce033c98e864d03d5010e240847504561ab43209155093a366c021830d1d1a411c71a4a1786c63bda507c4c10e821b7a4ffc7ab16e63d1a4eaca4d010a29924e5d133228526e629c807305f526be4b5808512d1268658e85ed15f9263e9038e0a8b7f4de44d289a31356214c41788150b7e263c5c78a77151e424c55c498f94fe2a5c6b88ad292f3486457849718be631bc5dc90ea92df354c042891f923e19ac56b496d95722b046ab8abc92d73c2458e496995ea2bf43848af892772b4c2148b06923f19ac74e48e381320bea15ec2b10eb60af246ed13d1bba0e423d7d2210f5e0e42439c58f22162e6a406c09703561f8665192368c43188424183a915ca2c2448787e103f607d40fe8a99101a2b945328a2d13de3ff42ed8f568fc32c2457287e112822e82406c55901ba17645408c1116391f863178b170bb2263c58e47b183b648b23d7c31325ed1e560f6832a8f1333a417880d91699115e229845716651e1e8058f0c8ef3172457144a5894a01523b7cc4f11a6448c19583030ed72d241d68d1a8e9f06ac30c47319016238c29d90290ade37ec00484628e0b38e45cf873d1c1d1ad63168d988c331864042861e8cd714f429d8ae68c7b0bbc1e3896a8c230d5c18180d1064d183e32086ab0ce5182e57f85bb8b9a2c7228ec66b0ac9129e273867301320b74253878a89cf19cc28e8795094f129c67c44d390a6047a264c085156d01a655f806915550ea657283a9161112861df8ae088ff1c8c50b878c85234ac41f08290886b1c3c3888824884b0f6c3f542eb8032005400b8968819707b451d40ab873209c41b94085810a032c0558c67099908be20a84788197032c0558ae1266a02145bb822e857f22bc858422f81960bac04288671fd22dea0acd26f22f5) (ReplayFast.packedGroup 6 0x2e3e46d87f50f7235243e687b70b32163c0ff834b1cbe1cd438f87071efa2fac57a8f4315d22c2456585431cf60bec5c789b90e7a1d6473a8e3e97d707fc5f58bef151a2a645438a8b0bd2150c73d82fb171e26e439e87591c562a425f7c1ff17de2abc5518aa11eaa2a7473d854305f62e3c4dc873d0eb238ac5534bef83fe01940fd8bef15862ad455b8ab11cf6197417d893d171e32e44dc8ea30eb22aea5f7c1fb0f9a0e6472b8be917dd2fae3158e750c5e2c5c73d875917d62fea5f7c1fb1ab219825f5d29d13712f6e3e98f390fb60d2c4d289a3135622bc40a92bd17ce2f6c7ff8ab897cf492454d4bdb90fe1b34452894122664d640fa81fd03f60e2417f8375209e00644fe8427083e3e4a5e7ca93150e4c1454540cd819a023a5e3d06915492ede3f481ad0fcd2e7e00a86190ec22e1a5cacaa5157200be17f802e971f3bbc5bb48f795860bfc557410d9cf61d645fd8ca7002a06b43f44041821a0102273ca83150a29a47f98a8884b30964253c4e7094e19d2271c50b04e6223c47b80870c06138a343c6bd0d0d25965498709151d226621d86788ed7008c76e876b06551f962fe8f0a8ed31da46e28e6900291e4e5508f550be618960428aae8c43191c10544a7894e0acc17d461f8c8237f22dac2fb0f1d14763af80148a2b259438d44a3892a4b5224dd25f0c310c4e2278480851f14a430c425f8c861c747dc42038d6e425a0f5c313011d05de1b3813a818f14940d5801481831acc584883304562c5c317851d11322abc081834b06c605dc1a480f503d64974088810d018e2bcc93986a3089e030456182ff228e150c57f85c10a4a187a060c22b0d66147444c8177069220cc081834b06c60d840f5925d021a49cc351844f1636044457980c70182193407a9061227a0bdc873820f04be128c24d856312de46720f5c899069203d458d86a10d3e113c3f18113034606ac579919d0a8616d20bbc51d1132040c1b18b1b06c20d2c5848aaf10662c5c317822b0d660f140bb86a10d3e455466f921d0e7a399c3f281a515860bfc1cd832d0c42145469283250f2607b40678ae5263a07ac147820300a6128c24d855c8a2b113c58b862f14ca28b44f788a71142256c456837506e609c4135826f0a2a16d62e08afe8a2b35042a485b50b6e14547c984eb0dbd18861cd82ff078a227c44e88b111420dcc692832504ce07b406781eb26390cb61a5832c82ef0f1428e889902060d8c58d836115020d2c5848aaf10662c5c317822b0c9a05dc9038621002a0f5c561839b13c9188698e83d9034a06b40678ac30b820bfc1cd8aff064a228413a85430a7a2bcc59a8ae482ef147444c810306c62c6c1a58aaf0f5626040bb83d9065a2b0a0bbc51d1132040c1b08a8106c62c6c1a587ab13162054029864d078a08ac35987e30d4605dc12f82ed0c4905de359820f1d9209640398e7f0f1e11dc29c410384561acc7479243035236b4939925d0c9a1a8c088810302ee49540298b9504c3083c130417784561acc3519207002a0bdc0798177093e3b243c7451d8d6608ac32586a108ea1a7c3f1840f19be007c4198b09155e1474359822b0c961a7c3f18b090d4211a45c783d915862abc56a883311b63a041b187bd163a25ac3bf86e919f6265c029859d0c412e3e55786b30456192c35084750d3e1f8c2078cdf003e20cc37d8a810a3a098c46d92f88a3b147458d46fb86c24a2a28ecb170c5e0d443d5898112fe313c28e8ac305fe09d41cd896f1f6a0c9228ec30b1cce0d240d1906087d7007c326922c84c7045c91a805311b62c742ef85dd1e4606fc1d7854f0d920d8c3de8ce50b1e48d456a834f171e2e7c28e88a71142313c4a78cb911860fec176826319f6084c5888d6d08b21e5c31a856f0d162c5c2f3873d0df60faa28ec1ed174a0cac56180cf0a3a39125cfce8106c61b2488d826504c20bb43c2821307f619d4462862b1b6e35b25c7c1bf075e0d8c5328a2d13de2c245c7911b04ca098458882ed042611641fd8d3518f52e3e0df83af046e07b488b88c51de60f1410e820f05262f3a5c5c6431836318c7ea83130876023a072c123024a02c40724b73a2aa1a8491693511d892da63aa87570029067e32f8b67130e153c3d5819f16351dbe1a681fb0c5a312c6278dc90cbe3b7419384ef08461e6c3b74b3f88ce2c9a0cfc4cd1e9906760cf819d069110863fe842116992cf605489a294bf1ecc2c24a5587ae4722517cb392485284e1e28ef492ef0f7c1ee80148c2b185400a40eb81d6023a4bac6c112c32da404749379d7e23722b5c2890ad51bee32186fb0e3a384437e86ff002a2da46df49238e960f443ec49098c6e3faa101c203171e4c7a257c469086612ba483c5871446160a481d29d1bc91bae32484f7223a1baa45fd2870d4a02444f940938b16161423785a8812306b473c408f811e024c04880148dd71bac34e4867829e1712419c22b0d6617823f1c75d0fc51fe62fe8afc8fc71d6c00a45e18c92443a2e9ca7315162b1c56b801115d112d63248f1885d71d6483142c383ea001c011832302e23e320ecc7fd20ba0ffc2ac41d7809e38240858db10342377a021c49d008608ac2408b8903520d1423a91da82d31f5c16a87da808b17f4a05403f86c62a4a01ac3e3002900be4b7889d1142005e1cd8323002e3f9c9c14019951a)))) (q (q (q (ReplayFast.packedGroup 6 0x17cc4cb8991123636dc5f185770d1231bc07a803f0426260a2e9cb0b159e255457645a39d6634142f3844f246d167e101817782ee164e1f8859900a6163c35b85928aff1f8c3514557955e25ac59b43e5a16a4b02101c4cd0aae0d9c4f6855706ce133435b80850c36167c101857f18ea0f943cf8e8e84071adc04c822922121a8c325820308f1167e2ab84cd010a186c3ae87e30aff021411586fb18b23fa22abc4cd0aae083e35b83630afe4b84029911b041e33ea2c9c3630456446c67d83eb041f0acc10745578022021430d8f1d0bb2443455943f186c646d21d4c475144d0afe0bf8ba6843f0f7c00a41ff872a0cbc146419f80221e1a0a1c1191da629aa08cc34f06b22a0a086c61316e902de2f68eb2808b130490d402f8c9224443b18e47035a186469085251b2500462ab87f5008a0044086802f0d8e1abc3648f7d0b3e163c3dd8b950ab901960028a84808b1fd40328011021a07fc01786af0d923df43fa819f02322ae451e89c7150a2adc55d8ab3156a18b47cd8a6d008e0d6454d9359008a1cd405b87cd173e0e6428085e9037e3a8c00b89191242312c627885900d647bc5f34045808e11644e38a05147a17f40228e2b22c62af439e887b11ca1c7c51d8d0909210466008810d005e1abc3648f7d0b3e04340ff802f0d5e1b247be811915ea2a3457b8b6d154504660cf87f51f36043401786af0d923df42e9811913be2c0450e8a9114f24f54553804703f60d4c45388ab07360bfc610879d02864b3451d863320be0bbc10f41199efa00bc36486af021a067c2e987f51f361b1c22c8a470f9a0e6405b8b9f0a021d7c5bb87e90bce0f146858919123a24844688c4f11d6253c42c881501de04641d48aa5151e011c1a982bf037e173c24883f10a620bbc1788c1c875311643168c7b047a2a0c4e1804706b206fc6b28125024602c45c7423d85fe233a08cca7714d2276453540b788b22edc1f1873d0ea62dec73a85e71c51005e22c8e271a150046008802f0fea39ec00b8d6916ee00d200bc0110aae04641d488130a9e043401786c70d5e1b247be85e7002e02da08cc0110fea164c1d480111026043401786af0d923df43fa8365047a04642e9423d805e1abc7be87f51ef1046673d85a308b2046439e87e70bce36a411e8aa505fe2ae208ccd331976179c17e8d6916ee4c6c08c45a3954e2c045488abb069a3b622c9c42506ca0c2c1ed8343035649121d4c7f500ca067e01786af0d8e04343648f7d0b45004601786c703fe39742a781ff1efa3da43fa819f1f3a04340ff802f0d9217245468aa3002229d20cfc54f021a07fc01786c70d5e1b247be88db0b262abc5848a9916220ea40fd834d0c5a067a46dcaf515ce2a3457b8aa3085207ec5eb893d1e72412a2c9c7f500ca00bc357810d0d923df42e985fd28a608f455389131521005e6f3854f1a162464627823d154a2ae453b82ff069e005a11ecd0b123a253c475891918961164214862d11b631ec2478ba1047a2f6a086c1ff0b2604340ff85930fea247c7ce8bef005e1b1c60f8f7d18221b245fe879b0f2e0d4c0fd8c2517422fa46de4c25805e1b240ff85930fea247c409806520d5307e564853d1589304657a853d15b52ff6546853d15112fbe538853d14e9164e2c9858f0fea3df401786af0d8e15742ab87bb172b21cc19887cd0f4232cc7164ac795d648bc57645938fea3e6c2ab879703fe00bc36386af0d923df45ca89d315d22b9c5248a11158e2a2c5758ab514e62a841a6804703f627640df88a711522d9c6108c470cbe4b3451d8125084e085417880d90b252e562a185450a8e2bd45648a8d13ae2a8c53a8a4d156e2bdc1a689d9008e06fc45388a9184223ac6238b9497cf2e3c0914b9582464b348ae8b8f81f2357a566caf30a862bfa489cf4b1575236e31692128e6b2abc5848ac315322db458845d395d22ad45508a8b16da2baa2d1cacb153a2ac45438b6d1599167e56d8ab315122b745b68a9e83ff00bc35787f503fe13322c9cff91049139e4ec8c5521b50436551853d153d02de2e98aa0805f3df43fa8d490e3e01943e6839911b61ee43db834b171e02dc2c9859f005e1f4ca298bf1021a2a840018ab4821b1f4c0028a9b261e2acc7118a3d140a271c53685f31962037407b80f9065622844548be3197222745c2891302d243ac18081d9166100be46d87f50f7235243db80b70b3e164c5c7834b00ca1cd438f87071efa00bc0428e7b05f6043473a8b951ea23d147d38d3b19862bda017caaf16122c5c561862f005d02de5c787f50f6e1ee446d8065016e0d942d18f7d1026361a05bcb8f0fea1ee41a587b711b635243e6839900ca1c7c3838f7d0fa602dc5f7859717fa40d42738be7153e2b7c9688ab297cf10a41c48947115620545f38ef31fce29b25fed14515892fbe3fa87b906ca2fba5f8cbc70c5e000c55e4bef8fea2e3c2d187b6816f2e3c3fa87b71a922d043e6817b00ca1ccc38f8f6b016d2f6e54282ff150502de3e985a317b62fac05b85c50b82148426e860d0c9643c25edc3cb0b922aca5c7c7f50f6e1ee41a588db1a922d043e6839900ca058c38f87071efa07fc2c785990b3a2e3c5ed93a1275618bc5f58bef15422a2c67f8ab497df4e841e583cf153628f450289c7150a29b489b88c5134a35744c685cb23523d825f5c3cb156d) (ReplayFast.packedGroup 6 0x6dc2998503106e30e44d741b794a2286458187c30c5217340db8969010a25ac8d48d288b071f8c1d4811088ab11d423b878482130d8422a41058b0e160c0848105120511560858a2f248611d40a8411b8be61ea42788989126a3e044bf8be30fae32e44c388eb0bbe34840418745170a314c22a89e31606151c2bb8715104a42a4425811b01f534863d4897f17c605a48128d159a222c0c38a8d229a231c443848c1c8c0f181c6884d0d95da1c245744d0995be1c2456d4d03959e1c245654ce599ca2a5c1a68aac9a0313343c34cf392aa2ba2672c965069a331a671c54f19c313342e88968998f3db45524cc194f61c2453b4cbb8d6214d43c54c69a3e61ea262ccc590346006a62cd4030346007261bc0b502392e06650874923892d7e2148797128634540fe81f51ffa13c468d40218d5a00825aec74917b1180e30183cf0fb527b61b289ec96730d8c021402f98d200ba422c649108916fe1b2813a89ef06a408a44c980222b042e68ab709921abc62c8ab309ee163c6a291b708c243648d682330bc2500227bcc59156613240088ac10b9a2adc0428ac309ee004461b84c889ef4b8400886af0f4232ec0a88b8100de2d7427b84bb082210545af85650aba2ce434e80cf01da166439e85be97032e04208873b8aca15742ce825a89ef1e840a892e116ba104420a84f716723f5439d4b5da1922d742de840f120532ee42286c109b24a74864861898f3076c1054c598a9e00449fd4c2f8bf236ba3c2c1110226374a078c59701e113262648c588af303d42bc44c9953632ec5588785150a00445608445185e16742c78a6d156a173466384c8985f00445608445153631e435d8785150a0d3455d8cbb1562271c51e8a051ca21ef4561836514da011c0df8cc1185e071c6638ab50aba21cc20e80f50246214442a8853189e23ac85d91ef22ba45e41e783cd1665331e0df8abb069a271c51e8a0508b217cc8b18991125a23042ef85dd23620fd41e78ca4985f2ac43c28a85008e2aec63c89c7147a28147ea841d0876330c55a84590be630bc2474cc3822221ca660cab1157618ac32186470c8a170c4aa8ab502224b2265dd0e518f11e1663c86c31576285c1b192351d3e24342c78ab100a62ad422c8e4d158617cc65d879f02a210ec339871d157a3acc4d28db70f0a3aa43464cbb8b1e2ad456185f315762ac422c8c791952318c55e4ca99d66269448d8db70aee33243464ca5869e2cdc93c8b25079a2d3a63ccc79010a2adc0088c7c968b18b46258d6700d6312c62790b322ea44645a24c7998f22ad40088ac115762b0c62c8ab90c5a271c51e8a05194a16742cc8a6d1562014c2f9845912aa43d43a5861b123636dc2b78577214631ec05d80f91abe2a1454d86c906c6338a30dc9970376269430d4ca599523292658ccbd1c2a2e52654cabb18b22b0c63c8ab500222b0455c8551046e271c51e8a0515364d642228487069a1c4c65388a5230637541954ca78be626942ef914f204a05a45a74c79802231e463e8ab6994b32445424c7d8b9a2b0263ccc590b1e324462c858f157200445608abb158618b463c8abd0b861c248db841d0cb6398449e8be3089e160c2f38eb298f331642c78c7909b2506263ccc591536434455c8a850b1e0044560876302222e6c304860d235a11ec5b484871ee61c1c36391b71a8a1254075878f05ea01d262cc4cd156e2acc2e88011158131562ce87bc986f2b043208ab90c922af43848c2b15362cdc4cb8c3f19ce2afc2cf85cd156d30ae3208ab90c922af4384919097d307d45f49122985308ac0b08348984f17dc2f584c989922b0a289c513059220b2612d45b2835307e0df8c5293a3179c2c089d10fad30461aa90110cbe4b6480082a722ad2ff61b0859503ad2fbe18180d7064d2fa63cb879b0111108682f865d0cb607d42104be78c9619349a74ba78082052c0664b958c5a005a202d01f080903c623080f0971f1f0c78f4a3382a24aaa507c5f314651d8e0a893c885bb18d4507415f8ec6057a0e1c2dd03852e261868ce096eb055c8d544b58ea212d2594cdf103d529561858a54861f1d8c6d94161a52605461868160811f0544047414b8296023a0abc157011d0446088808e81cf039c04740e981d2023a0aec15d011d0316062808e8193032404740c38186023a0b0c30f011d02be057808e803b00740b0401b8036058208ac01b022929e654b925b15a529a62e68aac94cf026404a86191c49291e0278b2894372bf42f48af0930707ac631491f837e29fa422c84521a2023a0a9c153011d244e26c843b16b9244629d8cc70f51236e29d8b8483d70c440f547958f9e19ec1cc87948ecb00543b28a66917f431c90048138f3e0d140f291f681e3042c1b2805520b603c2252c10b10e50706085836506162c9c02484a5196901261a18139026e012407681c0820b041492e446186ca165c7048b2708ee204c0d688bf0f3e1182409ca1b102522fe2cb8b2708ee38240d6846117120c3418788be919f48748aa929d067e499a409d2870b023a323fac1ad24391eee2ae8561258210f46b9479d8b32330239ac1bd0c5100fe042859f1c3600446e5934b0d9239d4101873f0e921d2c7c7803f096229ea01fc4590be608dc01f85df224a1cd44d289411236359c2bb80f91a451cd64f18a591442186ea308c6e807f)) (q (ReplayFast.packedGroup 6 0xcb423a815108ee113c05d87c306663c6c00a834906820b0407a845502160d2c35786b319824bbc4b280470f5631244c3897f131223ac5f18c47092230ec3ed812309d606540b6c16d1a290cce196847502a2069408983490d320ccc24dccc71a660f8e72284c886671f0c977832d08ea05440d28113069208ac4b2834306961eac4bf8be31876060c4c5881528ba1f142788332834b0cb423b87c3078a181400a83e312d6069435786b325de2594672869b0f560bbc4c588151255069619687c308ee181400a83e307b20ad405d8483034a08ac4dc849b0fed069619687c308ee181400a83e312d606941ec81ad02260f1423a8151068a0d2c2e089690bda12ba302c32d078a11d40a882b50e0e1f0c160823307c20b6c4b586050d3611543c6834514be1fda34dc7c30d661a6c35792ee8d371f0c67287ab12fe262ca2e8be3102a30ec3e284f11b3a3452302c32d0f860f844b583d704660f1423a81510bce16041a2834b095f1f0c61892ef093713246998cc6865b0ad43e1849f19ca126c1e28091067e162c2f384af065a1a8c35792ef0f4e25fc5f1860507c20f5c4b58f0b185518162f387c3002a184c3ed896a865b12bc38382b509360cfc2c3858b01221f0c119869113e64ab428d878b065a1fda257c2b509360cfc2c58091078a1f0c24f8ce5119e1a9486286af20924ab4977896918d225aa19fcd9302220cfc32586a489370ad424f8d930e0e1f0c24d92ef0d5e331c1d4869d0d4634cc0a881111f4230ac11985871df61ecc3c6449b856a126c24fc6b304561a8a24dc0bb056a1f0c4b28ce50f562624623849b0b160c246ac8d3a893703d40858ff1198111b63cf9166861308cc6a690c4856b331c3e1830925de1d644b587e3056a3434089873d06a217343d4896912fe30145f184750d361f640a88d3c865b17642c78d08856b0ad4184ccc70f861d743f18d3309920c2c1ec85cd12d2056ca179060856b1f0c3ac896b0e7a38cc977420d8f864bbc0db875b013225ac3d4897f17c64094106802d22aa1a744b2823108e6126c0a882b4841b1f0c97781b70f52262c40a897f19722f8c17680990f3e1934325820d12ca0ad424d420d8c9619343cf875b0f8608ac3518525041a03d4a0190a1061108361158349198e0f148df41b786a2331a05dc7071a0602ec3ad8cbb036e083215ac2fb056a0aac77d8395078a05748f18968841b1f0c2c187c30fa61fda0dbc0bb1a0614d4236820d0d6227b402885d9096e166468440bb9a06127c1968d0d041a1ac43e180bb0c9611a45138de50e7a1d644b581b70be6001469484c913520c2c1ec893506860d9466085d9037e342431485990a5a12ba0dbc7c308d21ac4513875912d64bbc1968d0d0e7a08346728ed68177340c35880bb036e1f8c9158014836f06dc66087c3198e2d1c5c792ef0c0a34625c7cd3309912d1e3588d4311030f645ba460583060cb468687c3041a33944b2849b0b0735244b5449b9302304c27887c5131620544bf8be30f8625b478583cb0c0a5174199c3f305de3452184c5c112d106de24f81b70d62350c0a887c3198e0c241a1834906ca08cc97780150f86339c4c08c130b9a2e3c4b480e9248e0332184c32d1a1a083435887c3078a111418483e312d631bc00289a3182625b2184c7e313e61a8a0dbc151036e44ac1a141b78d62350c0a881b7069208cc5ba8014836f0ccc1ec857e8177340c22781b7065a34343e1820d19ca25944f681170f864bbc3d4898112fe313c5f18cb9187225a4042896b0be631bc48885df0aee15bc01c80bb1102064c07d8545109220fc3fe8cc701c60c220dbc44f1a060cb468687c3041a33944b28cc109364bbc3d4897f13122f8c65c893518724af44b4808512d617cc48885df0aee15bc0db8f81007202ec3cb85450e2a1c4c2aa8063287e250a24dc32d0f86331c69984c90b9a25a4a17815d0936170224fc32d0d62127c23684690b0600c43e1874f0b8234ea4d7c5f312d5160e0838dd322ed127e19687c3041a33943588d43093e01043258a270d421cf43ac833701ea34343e1896b0be62f945a387a912d24bbc3ce89ae893f1ac46a187c30fc61a8c5138233280600548a48d3a865b1ac42378d43065a044c2c1432d97821764684420d8e0e1f0c1158161041a0cb4686811308de02441a4432d865a1d643e1896b0e7a1c1c106818303520d8c9778cc706c233041a587a912fe26242788be3188e1f643eb83c5079a18146148d1501ea34fa196c7c30e0e08340d48cc7075e0d8c977834b02c208ac016864d0c9601043d4834913020f64609832d12d908360d483630456481c35880150fc60bdc3c692590fee186492b41a98456481c0b086b11d1e490c0d480150fc60b6c079820d093e1e3a6acc60d0c120052699c7c31a7634cc04280049a6b2c043848b0a9a671f0c3648d5312d634d46868d3312d234ac1014d538f8635260428d3b8b9a25a269ac5f30bb234243e185cd12d2167c364836b06c6315466090dd270934ce36485d11a1234ae2c792329a431c1c00286af0fe6489c3ac8c6718321e2c1f1851b1d7928be3e18365145e33866708d08945f04ec5808e750b3a1f0c83d8c550f821fcc3648d0312d6372c4aa8ae9000a070426449af810a408c1018785800a13220dbcb030e1e1c4452889db0f86177c0318d1b1202) (ReplayFast.packedGroup 6 0x2a041a988bb0f82403c0f68ba51d06132245dc81510b2004458e8b1715322b5402a8a81008e03c45798a65145a2c446ed9241000a1d042524597919e22ec54c8ad500aa2a0402380f115e626bc47685971fba40fa4d7c8a91176190c54c805515020d4c12f81ed174a0f8a45dca9900aa2a041a98ad5008e29944f78a2d161207ec0088b1d1176251444188a900d609248ba8213135e372458886af0bc126be3898715104a0ebc88c91d7100122ee4688ad501e22bcc2cb88bb1e722b342b748bb8df24dda394c7a106164dda2cbc44f08b2282c58844a5875e239c77980f9117511562b0855d01da1ca490f40558aae0d9402a859d1102004435d8b1d01764ddc1858c090092306c8bb40f188aa165c0788ae508c212942ae40f188aa153c078445588aa155e00892f888ab2a6456a8a81008e29944f78a2d0b1e11542c380f502260d64473885110aa304c62788eb00222c742ab85dd1622177c8db8d45083a033c8bc8aaf075e0cac8f790728aaf004458e82bd0d5e39242ab445595322b545408047089e46dc20e845510e603d44bac48f11de2164473c1bf06b2048a22ad1b7081e054420e844f0b1e2a6456a8a81008e11dc00886af02862abc22a8975161207ec24788e71a8a312c62780cf23f525d62c286410fea0d2411991ad0c1525b6074856092cb0e3c1ec83d7002924e607c80f7166524ae04c80950c32326a467c011163922061b28c54905743746c447fba04a2ee45fb47eb879e06d493c46f98616302472290d112ea057452a85c52292005482986f88f831aa47af44798b1e402c2cb84792016083c266477d8ea21bfa107cb39041d1d76211865e8d371a6c19787378b82171429080148d37056c5b543b5876a40648974615869a0bbc1e6874710551816301882d2352441a2ffd0b511b9174e0718007231912de5e0846f096e0cdc3be86a28b073f5433b867303b61dd470945059892332492d416580e61cdc0b244af8bce1fea23cc00520461322239cbb71cde00521f2ca7501ba2b62196c6b718e90b4e3248e44856b192c088421f9cea2c046e58acb19e62c220e0c75f043e1faa09dc73f12a902ee2ce800f06ca3e6c09d87bd0f821fcc73a86c901760ad42ce8e1d154e3c84557895503822a8215ac59d001e2cdc4cb8db7056a2c0c5808b09260e373c68242b5966e265c6db859d090e2a440328a9903822f3a05dcacb150e121c54e400f8f86003c68181b725de02ec7ec8cc08177045c1698d0901761f0c0db92ef0b9a35148db83e512d102ee3e181b725de0b4c6848473037e003c681923112d6083405d8e75199e0cb46868479246a25946728cc7056a14b462f8629144229645818931125e24b449c81fb114a36dc6098be3102a2e048ba902519490ad63e181b725de003c68182d31a1248d43638599022e014405d84b72282173415a896888e71f0c0db92ef001e340c2cc8c4485a71f0c0db92ef0176338a10bc5430bfe03e42b941b78f86160c10681b712fe2f8c4de832d120a0cc410b41b7836e1ea2007cd530f8625ac00792ef0f4a25fc5f182d306630f3c76a42d3841a1f0c6a9896b12fe2f8c4de80bb1cea261c4a78b5d065a085e2ef8d14832b1a241698682807f0f3c6ce400f8f8634ec01f8d0d017613348db803f1a1a120c05d84cd0b1e1c1c00787bd10e61f0c0428c9106620cd400284c91c8a104c71681111de207a41c7403f998e06541068569090602ec73a87c3042e1c246a9896b0ba600fc69d4217832a14147404195841a1f0c4b28ce5032a00ec10a8217198211cc10680bb1cea1f0c2e68969010a12ba282c20d017639d43e187f3095f25ac6e5895488e7011c1d7820d08b202ec73a8ccf065a1c1c3e187090e2a07ec52c9117168a21f4473894b049a124463982ed0a5a1cf43c887f3194e25aa10bc965041a065410b803b01761f0c67283af1cea333c517870903f629642398f9b0fe611e44b590f50c36126e452891b06461e6c685447381761f0c67041958176083422c8e750d12252c625847308f206546608f9b145e34242148f04832b02ec3e18ce512ca083422c8e750d12254c4428951188e0cb40238c93259a0654125850516060bbc2ef8d1088f31f0c3f989ae88e702ec3e18ce512ca083422c8e750d12254c4428b1f0d9a2544468894b189e0ebc667832d002e428c3cd854706460c940b9907288cf119c219822c8747184c30a43338e223acc37691211a09083605d8d3482db150c596411b8b3a302a05dc16d1a1a1f0c6a9896b01760694672820d02364bba196c7130e1e2c0a15ac525074508360d28d530f0a083415a80bb090605b40d292fb0d5e11e46c986a31a4208cc26488810029083635781a50f860ad41068d93144e34842648d3b02ba4522106c1a50f86354c23985250a3e00142e684c912d2171ca17815c834b354c0b68d0d056a02ec24187070d6600b424f879f0c9639fc23c820d06c6040a0b6c2b50f860cb423a8151034a05b44b587ed24da367a0b6c32d08ea05440d2816d02260d2434c8e8d0666126c0a8811306860d2c3e192ef0f5626046098cc7075e0f2c5ba896c82db0ccc0d2832d08ea054423b844f01761f0c78d801506920d0416080f508aa042c1a586af0d6633049778965008e1eac624898712fe26244758be3188e124409190a709d620dc0b64333834a))) (q (q (ReplayFast.packedGroup 6 0x664584837907a616c40a340e1989e0bfc1d38329182605cc40b84f1004e395c131802111a603841ab80d1144a2c1481c945e81c30bfc4698c13102e003c3688c4f074e0ca40b984f1004e395c1908263004222bc09a8b0514322c248ad829b03323cf44198379160202cc31c8637100a201c4308843111e03841e8c5d101c504d660983a702e6205c2788027004222bc17f91252246202441488611086223c2e993e70ba2304c2f18817115e0bfc2a980d711a6051c0c7813481c30f441e9899501c104d6a219317026a2652438d0ff288521b651289e7166521a63218b548c17179c2dc4403888215921e0c0cf0a9e4afc05a841d088215840718ac9022e34642d389870ad223ac434800b22f20802190c5cd010a098c7998351010a0c8460985df13ae0e9c40b84f10042313c5d282a51a36216c4128841105221c417f832503da28541318f330f861e1c50f854f0e0e22bc436900f0402456c57b823712e63d4c05a8987257e038c475844108062b22190c08504c600844578c4f18260e9c17f85cd15f6275c1e085df102e44946ab84f10bb22d344148825112a223c4208351064a174c3d38c3d18c9098e131860b064222bc60988170e0e1ef400747f5854a49c447747bd8fe648c466287530fd20f140d6944304ce1c043428521236e2e7a131c26300ca3c8a305d00b04c70c840328263010a030402a4263864201940428b09189e312c1d382ff1622133431682630aba37043de426380ca16741318a808643182c042806506421f0c97c859d15020214131c26300a91f0694e87f48c1701943e1860b0d761fcc72687b91ed60d2c1f2cc4f174a07b412f83a705fe0c945e183210042304c3e185cd151a285453a8af907ca205c2ef84f123de163c83a8a5712f10c8635d8065142e394402a41b788b232a209ac081028d01964578c1305fe2cdc1e5870728864c5c13387c10caa003c2ec89bb00ca2b74266862d026a2b62032c7c1189e27643e9836b00ca0f2c4578c13166e1f0432a800f036e0bfc19085e7262e04f48a485ab0e0e510c13389bb02d613c40cc8021189e312c1d3836b0d92282c78589ab102a1ef42ce86192626060c3168c8911a6346c05e8cac8f7b1ef42b0834b1d8506de6098b370e0e22bc1e5944304ce1f0432a800f13764c5c4f68655189e0bfc1b58019036e4b124f6c9ed14171b2469549ed8d920bfc6098b370e0e22bc1e5944304ce1f0432a800f13764c5c0b584f103321f4c0108c4b0f860dac79c89791e1626944d5891b1b6e205444092352626413c22c8d170c5a06542bb90f51912285453a80f9169d26ee324877c8f83304c59b82ff115e0f2c0cc84f100424c5c0b58c4f0f822f0c4148ba5288621c40e58201129b08dc00147c186960d342ec87c11512050c547859d1c811f066098b370e0e17641a7834b115e0f2c98b816b09e2510c17f819900420e9c3e186c9129a32d40568c5515b61e1c3e084cc929b45944fc8a7114ee26ec50b89631a36421438b827121da1b646b1889e8f83120424e87c1081e3eb2010c0210b4b17344ea40218bb229140108a5d014602846278c13074e0bfc59b83cb0e0e0fdc4608be30b4a28d44a680cf064a0d3c51889af8b3a32424a6cd4518de29222d2c3cb00f601e403b805b0142015c02c83a713b20d345288ba503da097c8078d2316ae352a010cc4f074e0bfc01080cf06a20c920dbc62d026b16c44694021982600843838816804300842e68a4c804300842ec8a45182616ac4ea8817036e04d42b08565083a16942b0807b00f201dc02d805700b20d5c5188845193a16446a58a4119aa50b22d2c7a9130e2624475893520f23e042c685f3149100863d185d9148a313c60983a705fe0dac2e68a4d13aa205c3838003004216942b2841d06a211043d4898711d641e22d2c0cf065207b42d2867b0c865002477c65721f913a60428a14880725cc2748801080645e2274c4e91049158e219825b0ac5233e1318aae91770d84018488382ba0e52433d3711e9e1712231c4631f9210b2182c633060a22722cbc79f05fa2dba29ac17f10ce136406644a581d2158a199c70f066512360a887a0886305742e284310d350af6a32874b079a2532105c9cd01322d0a02ac0110416015487292f884172a645578011057a082c9bb42bd963a2c244b584868417004437c860a81e30c2c2b184b9216a14d446e8a5507b20052065c1eb0f410156557855700aa2a0456a80f115e6165c0088b1d0196003c15e40cb802201545408ad501e22bcc10580cb0e0e0af658e8a9906a6011c5328a2d037e0ebc59b8997133626744298935102a46c493c898d058e0014252420b8b2e004458e8b1715320154540835315aa011c0788af314ca27bc516887d110630846098c47126a231c0df83af166e239c2ef91b124f22634387871101f20b1c5a740cb8b2e1aec0088b1d162e2a6402a8a8106a62b5402380f115e629944f78a2d117626744a988ef01962c4432087c116e6403c20e843b0426076c0f6848d0416091414982b31cfe0af42ef8183166e0bbc51f40cb8d762c5c0238af308b2376c248848f0e7a14b420e878f16420bb406548bb80222c7454c805515020d4c56a804701e22bcc5328a2d10b220540df83af117649e44c682c7000a42a425248bb91ca2e8c45585970d76004458e8a9900aa) (ReplayFast.packedGroup 6 0x4840a68a110b2a092c4fe836103ad092e1ad824a824327e409089fd06be092e122803b006e00f43d58987184223ac4a7824b0d1a31ec34582ed1442286439e871d0f1a1e4435e8a090a5a1242090c9f914020d5c01d8037007200f45fc8d191432261c4c488eb129e311c34681211442037435f86430e3a28347068a091fba290a122c24514010b6e2c68c76848b09145168085142a1fc416d42458fa6091401e803b144a0d445fc8a190fee1cb43d48981130e313c4a7868d1442190c1b380051c8a28121b3c6bf0cea07b47228d251409091650087f3048a28640088a29029a284401d8037007a31ec4a98885259a11e464889fc848b154c1b380110fa60014264814d142228a433e84790bb2091450691b720de4b7c66145538fe628b21b3c14d14220d9c23fca0d00220f462ec8a2886cf163c50b428994521764506414d851228540a682db8b9a28a20a6c14d002228920a6c289142a150c0a64289807200f40428a2d051228942f98d7e85130214516803b007a17cc144891d1236253c4d2868d14423c2c37c84c88513021451685f3007200f42bb4241a59a27f20a6c9170481048e3238645094903be3588cf105b63062052c2890502055c0a684cf00e902860088afa80b71fe4578405780b6297405080a5149a13340918a4900ae28d41e88f81126223a491a80ee814b02942e68a608247015c51a805b14ba0d8c02d8a5d00ae28d409186c9181d048e050805b14ba291426685c91499028651c805b14ba015c51a83f108fe292409180a514c21f4c1b380a1125e0f1403290c1147911fe0528057146a016c52e83f114c2016c52e858f1f65029602d847e8143028405283d11dda31ba091c057146a016c52e86b714ca169453087ef1ce1034e0108bf48147023c03a409f868222ec1a4405b9472034c02b8a350146027c05087a90aa626244c585e707a2311c40a8a4923c20fe402d839907360f145308a3d06160e448fa90b51462048c09280f501ba29142b285610f9e1e842c584971739154e069900c87a317a42f989d48577318409140d386a228e203dc0d302a101e6338815080af015c52e835b00ae297403c8a610f4e262c40a805b147101e611b80a100f2261c4c58c21102a1b34396946880f3015c3d58a5c80af015c31b40778bce3f0a02dc3af23c1015e02b8a3880b302143c34057846e0d341d791e1118a21fc366805714b20ebc1a691e1118a21fc12f81ed2089015e1d7834d23c22314474887f0f8601dc03c807b00ae016c02c85d10e0e3444122904503da0f445904245a1ca340202cc07b00f201dc02d805700b2091469185d305fa195c51c82bb14ba004453083af0ba247842a988c503da255a338c4330ab9195e1a68a388ba7195c52e82bb8ba607b41ad82ba8caf091402c805b00ee01e403d80571a8e348c0088a611a22004453085d11471174e02c807b00b601e402b8077048a348c51c85d314ba195c53086930ce22942349c35503f6376463690448ce3174c52e8a3906aa195c530856d201d195e51c85d314ba0d5402c807b00b601e402b807721c230740fd82ba8ba7174c31bc01114c1174e1228a3900b201ec02d807900ae01dc69185530ba30ebc1a691d523c1154e03d807900ee016c02b87071a221904354867488ff004452e43d1883a41e21b3ca651f0217cc23c8a48857711fc3d34245857609148038a50848b28e41e88a6106ce17841098245075e3084463834d23c109160fd80a3013e0d3412242bb8c9208dc4c2855304220aec3be45578e3a26ea2a9c237130a0d9c5218671137511fe5ea904487a3004452e835b06ce028c04f87a7130e308412582130bc10b5e37f878d08fe0b5c17d436786ce1abc1ad8a5c86cf0d9c3578a5c86cf028c04f87ab130e3084475824b0426192404f80a50ea21ac435290b7148106a658e934b0ecd04d68bb80cc81c319248c0405580224be402a813501c20d9c64740e181c2015209ac0550aae1674070c8cf150102f624680b5882a1dd4207869280430c8400280e1046e02d40148021115e304c1d382ff0b9a205c15284f110121fd443088d3026a02f400381cb1035063e22b8c7a81c30c8407082631636313c9f88ed0826b02d44579443262e072c2d880bc81c3304c40b84f1016a0a940148021115e0bfc1e59443262e072c0b5882912c6038446985b1129a02f2070c2a50cae1b6438b40bd816a304c40b82a5074e13c401080291052223c412886f1012218445782ff0402355c9f380bd028e02040c78870816b313c17f83a70652009c72b8021115e304c40b84f102e6038432a80b5026a20248ad8861108606a41ab88d30db20dcc1bc818f01660f440a341a98642098c58d8a250042304c1d3881709e2313c17f8329004e038432a8173026a456c68d80b50e0e395c1a588af07960d34a2193171ec62a5413880b3161a294c35f8b490352010c32083fd245904d66278d2505fe22bc60981990642098c1e58b1a816b038462782ff074e0ca46098173102e395c1318021115e0dac2a980b5026a1c4414d819906f2063c2d8814710be2104071835716262b8457d86431226123209ac0b50aa605cc27880271012210c1e940e1989e0bfc1d3832902e6009c72b80e10aa602d409a83d3869e038a09acc13074e205c2788321004222bc17f883d1086216c40491250536)) (q (ReplayFast.packedGroup 6 0x2036406887293ab35148db80cf28d621ca4dcc7f3170e26e428d82b6938b23c409047e18c3a1f824dbc9b7087646da4dbd1b7219a330a4d6c151069126565a087ce8b6b02643af85b49307098c79d497588ee15fa471c43b03d50976325825c8e671ccc64a472f8bce17b42de8afa889b113478788e30a710fae221872e844b08941f5433782a20cdc066438180de0e041598b968b0719042c14967889e0ac201ac3e10069255e15f867882cb1afc0b2495395323624542494d98061f8c77f801492731af483f49219eb62aba433c15d10cd14d6185853500291cbe397867a922727bc4ef873f13c5241e28d878e89bb241c93d84dc920f137400f815b012a0c2c29ac3d920c113760ad85c109ba07ac0d681ab0a6a432226ec1eb012e4ad40d690c909ba01c40ad839716ea07840ad92c10aba15940d581ad136a04c41a348ef9632355c582453582b60e4489e84d1100614d403a48e9a5be260c5ba48df821e0332467c7110e1e0482463caef27ee17a40428afa917716e434985cf04192256656812090fb2bdc6858ac890e30eb48c5486d9542150c55148599d9a2b720c7c35f0241015e1318120806f00dc02b818e9063015c436482d80ae456a414c03700ae2d7a413c03700ae24e2199c0570665181601b80570c09011602b80370089209602b8c108843015c01b84208a27015c01b85128c37015c01b861a9047015c01b8c249037015c01b8ca689c700dc02b84e283b300dc0ec42c380ae0b0a3b5c057006e1daa40cc057006e41ca3b7c03700ae1dba22bc03700ae115a40bc057006e2e4a3c4c0570f111cc601b80570e61202e01b805722bd07be02b803703dd202602b93c08abf00dc2af443580ae10d2170c05705c1201e01b8d62900b00dc02b92989003015c80047fd80ae20623fcc057006e237a3fac0571cb11fbe01b8da08f7f015c01b94668ecf00dc02b8f928e9b015c01b90ba8db300dc81c46cd806e015c8d446b780ae00dc8e946a5806e015c7b74693806e3fe2346c057006e458a33bc03722e1155601b80570aa9195e01b8057138918de02b8037136d035602b803701a9174e02b8cca8ba3015c6b745a580ae44822b8c03720b9154e01b8ffc89ef015c80444e980ae00dc7c84499806e417a202c057006e1012248c057006e400a247c03700ae362a23fc057006e3e8a23cc057006e30d2006c03700190fc601b880487c700dc3fe43d1806e015c6a04367806e20021afc03716910aee01b805716610a2601b80571061098e02b80371059097e01b80571015092e01b8057104d021e01b8057010d091602b8808841f015c414406380ae018a106c0571049069602b8b4c8243015c68d411b80ae357a084c057006e208a082c73d0fb901f66dc92ec80cb3d1c5838ae3083624ec32f403d868a13dc1a0403b957e2ad44888ab28073192c326810e806f0194512803913fa0d6c08d8065144a01f4508803913fa0d6c0908a1d006e00f4082904d0c8228243d5803b130e07b4475848f083a1a9c33b403b80ca289401d8037176104160328a250f4e261c6108b1f140100e601c810900fa28446e8810513f101f6032807d144904260328a250072048450e810914020d440d289f906c2490c17e830b02a22814207839b257d06960328a2506a2092a0a6cb3710660692084c065144a042415d89f882130194512810b142201f63d2897f197201f2082c06506bd00e60328a25141a04144fc835d0f5226246238039140104160a6810513fa28340908a1d130e25fc4758cb9093201fc504820d14321ab4084420d806e00f4832414d80ca1e94512411b849627e2082c065144a0d6c0328a250f5628340908a1d007600dc4c38c21049207b45008b1f21c20f4201cc037007243da03fc6b908de1654082407d807200f42bb812b0be60532032c47f00ca28440908a1d006e00e401e807d145a02143f98f89142a046c1a585430bd227e42b8892110b234b203ec05700ca28440908011145201fc03e8039135a00f42f985771232246c60989a50bba34a41068a190bbe28048928b4d075e259c6ab874c841b00445148121143a1904500826307c505362748a2c80cb048450e8037007200f40a68a1900ca40ec504820d13f2083c4fe8245141a10a44ba4245824228740328ffa841f0834090820f1439083609084611439019600880650b1e0a22032ca290242287403283f113f901963f98a2d029a28640908a1d14021abc01d8037259a121c43e820d00ca1d4432484c907524e220a6c14d048a1ecc0908a1d0d5219046018259920e11d42464245824228743548ff508fd05360908a1d0d52303c23f41218242091401d803d029a18ac31a862d1442286438e83670d161cf435d825f0f1a1ee412c87b684831fa43f393250745053601d803728b2254c442836714322804120945906ce28644a888ed024209140a68a11006e00f41b18c0d0f7e28348328a0886cf28044a88c4706ce28340908245029a284401b80391f3a3a7c4fc942113f90d9e0908245029a3f145084121944a04841a88a00824328940a68a11024228b412287a9130e253ca2c86350ed228821afca2505770d74125c037007206fc15d4121849604845048245007600dc01e87a5130e23ac4a784910d1a31ec345852d1442286439e871d0d7e1e2a125c24b13f9075e1b08b888243) (q (ReplayFast.packedGroup 6 0x2d6320928318ea120405a815084b3168c3328a7f155a190435d82590c36163c4f8894c8c3710ac58e861b15c509663c385a30d761904601858f04b1199623085a38d7643bc53f808d0b4626dc26645a38d7602345698665152e2c3c2158b1d01421e1c8db8873155a03d44158583158221544278b8b129e2f8c2d18b148ccb1aec59c8363181e3402046d0e5011a0d8c215863d800a167e3c3902315810236215859f011a29fc58e89f515c62ab43c3861ba0462f24264459f8b3e16642668f0c8b3f41dc26690e50f0d10ae21580850b3e16643c3459f9ca21b1c215447387b63a52215ce4d08562b4c2398af1010a02a42a18a1b0b3e2c3c9dd891d129e375c4dc873d0ea626ca2cfc75918ce28244dc442b88e62bc404280a90a86286c3f986c90d761abc54b8b07161e18b49128e290e7a2e1c21584c916da2ab22c1c04711cd11ce3f984730ebe1d841d1806c88e71fcc0868472882302541ef9060871719142088672817b02f41c587f31e7112c60bd8c58865b035c06f818e817b02f404280550b0613240018792817b021402a858309920f2c1c586c9065a1334419822b0b3e18f488480bd0d410cb61b1838b010a1b2402a858309920f2c2f384b1246a014c079832d0c36190c9d286c90962199230dd0d10992021402a85e70f4212345ff84d90f2604f478a873d085d0cb636484b1246a014c04280550cd218f4196861b25c50cb61b186c919f61dfc196463d8cd2021402a863d25c619042cf463d810a015430dc6ed134600843c94583a046160c30d87930d5218f230dd0231c8a13742f386c90962378c2e0803110420794867815c8b0713742f3923f16d2306c391828128561c040ae84d714aa00521c5c5e70716186c3348cc51e721b0c26490230f6e16642c146c38c3619a42f38cc51899186e740863d0da21e4c30d86a9810a015435480850bce0014264830b0f424b7c35bc64512c11aa6972800f090d18f631e8a8a8cd32bb431ec5f30bd2015404280a8871718f402a85f31e72179c35786c70d921aec1c584cd15162ba42c18d0d090e1e4a31ec0850c3717340544615808e18f40db89fc8b07137491f8c1b16d21c8c140942b16521c044418f3f1a3d154659a846f0c1a240a253c79906020c0c32f800d287d126e22081231c190d561aa81fb17e61e9a116c6cb04590f961b0917706890ec61e58bbe856f083c44d41b790960a220a1c3af065644bc0678dcd0cbd04e6797874f0c32068409c413b87622c9477540ef8d621d6407782b6815304ec54680a915ea004457e8aa3028604ec5468aa301522bd40088afd01421fcc3a987e9036e0f6c26441b7869a27ec24388a120161c1c45687bc81e305ec52a40a182761e143d180a115fa02a457a813b151a2a8c078814392d2121a078c7a301422bf4551805501522bd40db8ad902762a344eb830b028616643ce86c706ca48e4078841d03822b9c2ee83e516c22bda1f2c3af069a07ec2a89183103507062cc830b181203843b190d108d63654088861d012a0f643c441438616302409d8a8d15460d340548af503f62bf44eb8ac9090e1c5438982d31c8a2bdc328814315ce163c661855c82870ebc2f9849b103504ee3d180a10f0e04ec4d78a7482773a045518117015204ec2c98af68277282c57380a915ea18b44eb80110fe62bf402a8f39075e3efc1b183c5079a2fac09d904308b243d4109861b1b6e31ea09dc7a31592398c75540a9827602a43f980548153070435d8881028604ec35d81c1015219042c1820788761232054c1c114221f4c35d8a75037e050c546835915fa2bdc55183af000a13241858e4f15f21cfc31a8b57078a02a4323820704fa41fc56489b712aa2b9a13ec98513d1081e3228647193219a40758564815328440a187d315ee00142648afd1546393c57c80a90e0e2cdc4cb89911b6e2f8c8d985a315cd02a657b81bf14222bf455183af02862a341ac87d3000a13247278af916ae0f3c31a873f0c2a1aec4eb8e0d0ce62b24221843b008e25545738cc3101a21cc10387e101ea01d428088e702c6098c42888cf0151050e0a181c195b206de50885d915f9050e0a18ac90d86284457e87d3121a29d41b18c0f15462b9c79c83af1f7e0f145f5830b18c62be477a81b715ed050e5088afd246a3e0a09dc7a3141a3a7c35d8f6b14ea2a8c35d87b70f720d2c546814300aa1e8c4eb85d915b2398c7fa8ae71e72070459b8707094e18ac320864315ee04ec57c41c1875e06fc2ef85dd132e26444cd88a512362f8c49a9119214605a419891b10d6e0aea0a1c0110d76050c5738ff50f0d050e0088afd028607041d08bcb14ea06fc35d87b9069639443d189d71d3e2a3455185d907ca2b6442888c3125e398c674898d204218f48d880d905e2098c2ee81208383132413e81c10fcd050e0a186410d521f0460c41438bce050c264842b87b61fa42948dd7085606ac3c4c1a710e9050e74f8a8d0f46275c00886bb1ca22bf47b58aa302860e841908a750bb22144461892f037e2b64810863d131a431c3148e630f1214bc15d4a118f460282506c0a115f9088612f82209413026404a8618940b4d7c14447b18c821ec433a4a01a0c62cd45e086b10eb6288a4fec1bf06b2239c9328124808b09bc135804493f3394c15b49ed91c20a2201ec30d0079279e0a8811123ed) (ReplayFast.packedGroup 6 0xc844c043e787b60c2c3af828f0e9e069c1f3452381522bec57a806b159218c432f865d15ce15142cd8a7506ae1eac4c0897f189e32e487985e71e72148c4b48275242e2ada291c0a915f61d4c9278d25156d139e56c912501522bec4eb912f06560c8c6ab8eeb019e1e6c1808af909e204841af865f09ce0ffc573856f0bce277479c44e78cbe01ac20e8ac90b1a159a263c97f1972261c4a78bbb08ba131c431445181521ea457d43118ab22b620fcc31103f10c36320830d02c21e82218c5e708a23ce2186c6ab0c8211046a3830d1fa90e1e2ae8561087a03ac03a425383d610c20f3c087117903263d087ed0dfe0e1c37f86fd04a6079c5d5843b0192162a25bc8e30b2d12963168c7b032a281224dc21324b511862cd849a821b043401a442b96fe2dda1bec3df07ba00543af871f16ee1484380837d0f950f9e92f8c2306910d4e0868e85002a0e8c7fb433f97f61d6460c849f0a4a00d20c4c3f303120fea012c0250052093215ec087113509862b280cf0f2909665d7829d0d6909264828745161508be2ff856084070c0c0a241c1841241fa0dac1b5079e2d5a0d4c36711e905f6291822e824f1bfc78b8790823710a477c4119a4da0e8a056c477067e162a046c749008d01960a3885d0575016e0be81c4807b004400bc03d00b629fc056842b163a005c55680030b3d016e00b861a80a7055c1c840478c0605a415d403d807a005c3c3403d802e2b8c0468b07099a408c2648aad05fe080c54b939f008e2c540328947115600f42308a7f06a636f201ed3730079011e0468b070856005c1018a97273e408c2648aad05fe1334571893b163a19249d1834d073627648c188a711622d9c1b9901104ce1c1c3be403d960e2c5420d8b4b00c9005e00b8af1007a0464587808d0b1e10ac648805b00a2247c58e86c704b2011c029811b162a06a475d8c5e82371be40e040539922016c48f894b12a2312c49a8edb0949011e215805b0bce43644d0403d802e2bc42c78c91152e016c53f8ad3008e00f42f39237173603d4473885511d6113c5698a970b1e016c53f8fc7219500f602d8a7f002e2bc42c7842b19222a5c1ac891f02322c3c58e80531d661f6c01e8b1480a7269442989d4807b163c08c842b163a4e8c1858c1b0aba3024661401782322c3c0468b07057a1664569842b163a17cc31690f50ad2489402d805314fe27ac08d8a970d9200f41098016807b0d8c2b4803d1f2e098200bc119161e023458382bd0b322b4c2158b1d0be615a4316930d024e005c4a78543134e2bf463786f92745046e0df85f306b2011c346892d10f6213c47290c70b0604946b280f701f205cc08d855504910af62158b1d0be602345838119161e18b402d8a7f13d6247c6488a97057a0d641f384b7126224b443f8db717c61a348ef91b318de40943eb8681162a0aec72d8889155a4e8c5f1836b0616401460480af04ee48242e844b780b629fc2158c91152e0d6408c8b0f123e2c742f9856913d618a429684a515a64894023868d109e23940928dd52195129602d805102322c3c0468b07229a10749cf8bd687cf17cc49e894517c61a3449a902508b2129208cc3e702322a5a253c6cd02410f9e02d808d0b25046602d8a7f011a2c1c2158b1d046e2ab49cf84e7158204642c7908d1fbe016c53f81190b1e1abc607823700a23fd425b8ad3155a247c4a28c4719d2033c6a2411988562c7402d891f25ce0f9c2418119127a25145f1893502d20cc4252c629218e167208cc9eb011a2c1c02d8a7f046e01442158b1d123e2ab408c939f25ce2bc41f385990a9e12942538be30906139c560830b0fae0cc42df806100be13a45b08b148b7f0cc43eb81690b3a18a449888a51a6e0c8c1d6820d09d223644008e908b3b20dc4c144a7925a228431490c71a6e0c8c193852d075a03448a68121083a1b6432f44a589061e643cd87fb094a197c32e841d09de4534253852d0ee643ca252c93d128a2f8c5c2893502d218a4863898287cf016c53f8af108562c749738aad011a2c1c2738ac1046e4e7c48f89eb15a6129407b908d07ce1e6c180859d127a2f8c65c8b8502d2428c413459d80b629fc0238aad011a2c1c2158b1d09ce2b0411b939f0232247c4f5806b0cbe0d9c21382d3162a35d410680d9204e1daa1f3caad011a2c1c02d8a7f08562c742738ac1211a2bc448f8237273e4b9c56984a501f227ac1f38047128a251c62388ed126a22144558ce92152431c0b98a3b1a6e069417782ba87cf016c53f8af108562c7448f808d046e0464583939f155a2b4c32f841d07ce3ed467443e790a221544278c4f18422f8c1918a3b07ce31ba252c047011a2c1c4738851109e214c6258cb9126239142bb86290c56121432f405b935e0d942df82590616016c722881302162bc458788810b3a10ac58e86c7244a4ae49738ca9162a302486884a484b310ac7cc405b8b7e0d94440859d00b63824593810b1f9e14941a280a1835a27ca02dc42b01422c3c0468b07163a2bc402d85430d8e32c4569408d84b22bc40468ad308562c7497386a1161e18f41858c63162a4d2c5ef463d84b210ac31e8a7f25ce19a458e46a18c7a10ac12c8a7f25ce2c743208e450cd313249d18f0b135620542884665811e033230dcaad0c361e1a31ec42b0d763dac4408d01016a18f22d1d0230f0d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x138402f84790f5e2a34a018c2888cf14cc39a85e488a70d4485183e31aea008c0fa817309d110d61ee80b3156e0c2c1e28aa30aaa26046278c4b0f8602a457d89d7086a29d408591f506922a348268ac91a8e2bd42298ad9176a1a64722445383f6176c2eb8429104910d62b4801907ba0f34551855512fe2f8c1988989126a311c4c08c4f13ae06fc62982bb0512212c2168aa30aaa26046278989188e00644bf8be306620f742b483cd126a06fc6298289109610d41318925078a02cc55b87c307de179c86385e4886b0eb469f91ef01fd10b66b084f701fe0eac8f743ef861639145b0864d0c962dd4088926706910f760548afb00322a8c2aa897f17c60cc44c58815130e23ac0598ab706a2275c4388c6f0fb61f6461d8ae70bce0cdc53a81bf1de60fe41d5851302420fbc1ee927d1c890fbe0548afb13ae0f7c56c433782160c2c704858b08ea1a3c7e783491d1a04c419b81571e350f7e1a881bf1de60fe41d582c9091d0f7659a858b1592113c29884ed091502ce0598aa287830f2c33b83ef10ba069414a90aa86fb0f2c5e991731e15006600c8aa286a706e42c983f4831313b421641438f9e0e6495f401980322bf457f818902850b3e3228898847328247bb41a9835213120c4c6d101662adc1ed87f116f60d4c1f387e88287006457e80b3156e2bfc57c87530fe20df43f4401995fe062400c80a915f60d440a187a912fe32e44c3894f1302313c1d78eeb0e0e17742ef8af90f8602cc55b8753059e08e404c828707ba32ac38086ff1de224fa167caf90ea602cc9278ab6847302a457d867d09060d444eb85e707462b9c43e90a308b21e5c3cd85470d120c8c8eb82a5031d006657f801915ed050e8058af9075e1f0c0548afb01662adc1a88ac9059e26046098c4f166e1c1c11c875302862bdc32486b114c60c3c48a87650d3a0f7c234911d1de215120a1c0a915f6402c57c8ac9059e260460985df13ae177457a912500c623e4107889b041a23640908351166e262c40a8c4f1896434431683c1151a31943658a750b36050c0fa8659086a2b9c233896c886b201c2638cdd07ab0c0c1b343c195ea2b242a780a915f60d440fd8bd7028610b42c68522847312dc6314189859e02a457d8981182617744eb85df166e1c44107889b086a210446788b720160ebc57f801915ee262c40a8989126a311c4c3894f189e153c1a880b303120c8c195830301c606fc7798c5724820f5404181970326160c3f7418993ae02a457d89811826177c59b843510de21042ee8711034a233c383898b102a261c4a7897f075e167c57a863520160d440f683c106020c0c100835f248224e456484530d06483c3a0823903120aea1e0caf520160ebc0548afb06a222741e0863e8b3f355c60a82ce8b2f165c2fb82ba8b2f26044bf8c1317c604243eb45459d5e07ac1c8838f02ae0a1c52742d195f218d457f85f715f21cfc3ec901b0dce341498a82d1080e131447985d289cf166c1c344118aba1e1a1d0cc85249e0a1c1d1432195f21b343eb40a585aa0292167c2cf08a10a466b48674803705ec00d4187834e104200cc1870bce046457380a915f600645518afd075e0a4455b830b059e1ea44bf8cb91302313c60989d70bbe177419080f50ae61e6c2a38545166e351c191881912d220cc5464321830e179c08c8ae701522bec00c8aa30f0e153c57e83af05222adc1ed830b059e1ea44bf8cb91302313c6098c4b069208ac5468d4715ea07ec676908f09cd0a460548afb00322bf416787a90642260200cc0190fe2306200cc1870bce0f6c00c418781522bec148822b151a0d6c5fd80a915f62fd457e8187156e0c861908aa28523061c55b875917f6027457e8af5059e0e8422889811826355c3748af90e0e0a4464b851f061d164e0c98197205115de76e855909da108c090836706063eda2afc6411c890e1e338838683831b140e0452981d20da222ac45501d1142e1858965096312c41cb44e58a8e234a26ac0710886159412d90b5018a0e42166c2e9035a14a400a40a5859a1392051c2870502029400a84cb09aa028a272c6e10dc618ec272850b138a1312255c713034910ae3168b8110450b3e0548afb06a22a8a0c8c4b1071d02ce1cd82ff06d602a457d835108562bfc5f58f711c0e3c2c61d806507ea0fcc8b08513107a15544c08c4f115e0c9420290b1037a06fc446406587360bfc46288c3114a22bc192837321620b3c0c880b302ce0192215c36b0956179c21545558152339c57d44ab81522bec1a887a9130200842b38afc885702a457d83510f522adc4c0897f00422f8c57e8f0b15fe006655b87f101522bec4eb8e7b0ace0e8c573842b18321fa457b87530ebe0a3c57c874f034218d455182ff06a20e6c673920d130226244c5855515b2313c49a881508b2117c69283251592033c0b9855f14ea166c2558c770031157e0df90d310ee431c1e387ee88572a8c2b38035078a02a457d87f11cf60e8c5738ab713ae0bfc1a8839b19ce47344c0897f1316312c62788151a4a47441f982ed08561c1c396871f15ea2be42af8ef909da04822b3cb7b16ee00d22aac981189e02a457d835105fe0e6c192898b102a40844bf8cb9115e2b9c2aa908f0aee159c3f483c5006a3bcc1b9850104de0b822b3c73d0eb2427457b455581522bec3f88afd19ce) (ReplayFast.packedGroup 6 0x5e1e58fbe802300f401884c9000a015400880170bb200c426480b5153e00841e588c31346436c8408f0a816b02f43578177016a3a0205ec011033e00f42a289af00aa00c400b84450992324491a858f017a164c4e18aa714d62a745508921079632f422c89a30b9a1e6c2a38a0f182622bc07c85df03320dd42ee88948b2700c422384c88a8b00f40188784899b021400c419f899a067a26ec5cb1175011637080450dbd111e785802113450e361358804807b021401e43658bee43d2156c0850b3d07760ee82ac86c7223c89d421f83d61bdc06540bb96861592018c03d0df200f42c9830b002202ec1b2821f0bfe4aec01e80110616164c3d080bb06ca087c2ff8d4502aa00c41a481e50c79087e05d803d071a087c1b283630616164c3d084dd07ae00548a48155216a15842a285650f661ed42238b9d16750e3610f803d0616164c3d08641136e0e34322864702ba418450486b6871b00f42c9830b0f421914323815d09ba0f5c39b421f807a02ec2c983650b321eec037821f136a158210fc0bb06ca164c2cc803d0f7601bc2b1830b09ba05741c6913c8177164c3ce830b007a164c3d080bb181e4ae48db40bb807a0c2c3d083630176191c320864510264d3c43385650b2502ee01e830b0b261e8426e80bb0c9a192c0ae821f071b0f5c8a4838c843f0c2ca0b906081770d8c01e8011002e0c2c2c987a109ba204c10f83c52086079432980bb2131087e01e8011002e021410f80bd001e0c2c2c987a10c5601546168cbf127a0e6432d841d0aca04a485a869a86c7164c1b1803d0d92303c18584dd1bc6220431d87a1104207948a481550c7b15140ae463b8062452230dd06118b201bc0bd89328ba3078425881e2807b167c01e45bf90b604820fcc65103f116b61858c09183604422d1c52b0029167e2e6801885170a2c56e45978c9e279a2c9c0110b4515de30080468aab06e41e783f48a8b1e84209873a8a63038c19444e589922afa25ec0551635124626184bd031d02363d4897f17c600a40fe81f503f6254c248897f17c6023444e862d16224ea4603408d931620544bf8be31302313c29e86930a92152c44b83e307e2210c0468ac30736315c19281bf037a038a046c5ed180e1f5c04693a8892325fc5f189810caa20cc11586b3018217b460381690fae0f149d0873d0c5e1d1434f88d30f3e193432585430d260d241448111231e2ad222ac4550ac111463bb8bbc88130d442d6432190021c6443881bd12c60f3c1e69089010d0c4644388f104e646543714277a18e04840b983ad064902ce39a8839024102a60d28da6806f16342b0401981522bec5518351006e2bf41888af904ee2bd40598ab700321f4c3fb89d70bbe1774228898112fe30fc6098be30e9a2cdc0dd8331079a1c1c09087bf04c63f6c3a4873d15ee0bee3248833122a49d437e82fb024e1e343588f3e86232a8c01b8afd01522bec00c89d705a30ebc1a887a91dd6177c2ee897f187e1c445f1874d034a0cc41e6859684ef02cc7278ab684371cf40b2c71d0c861bfc70686fd1e7e4ada01bc0a915f62a8c1a880b3156e00642aa898112fe312c6278be306620c8457b8905137a0aec44481650c5a0b44368821b25961cf438f80a7006e0c040fa8835241609da053c651014d00de00c80a915f62a8c2aa897f0436275c4c08be306620c8457b89bd02ca18b41a88bf9086a2b9c0598ab70616113c16889050576261c4a78bed1896102444e830307c600dc1fe83ff1592044432f8bb3063a0c42204c9d708120f8c60480ae886b174418184e484370b4436880a915f60c8457b816500322a8c2aa897f17c60cc44de89050512212c65c8981189e312c3e189d704361f6c3eb8681092210d45028ae709df1a3484a44918c5a0d44180802303ea1cac9058173128613bc400421b81522bec1908af702ca0064551855512fe2f8c19889bd120a0aec4c083510be6086c003800b22462fa4435421b80321f4c79c80a915f60c8457b8165154615544bf8be3066226f44828289179a0aec4c58815130e253c4c08c4f18960d444eb83dd086a21c43ec8491043510d61098aa30aaa25fc5f180a900320c8457b89bd120a0cc40598ab7078a0c2c5028349068208dc8ec43dd8c5a0d44905825903fa0c0c3ea894307c60ffc63f42d186422bdc0b28019154615544bf8be3066226f448282bb1112261c4a78981105e312c05987d315f23acc6ba8d6b22760b420b2c0a900322a8c2aa897f17c60cc41908af7137a24141448bcd057623cc4c3894f130220bc0598ab70fa62bd40b28f3907ba1f641e2830b1c9e2be431a84350916148e6b584c7843607440058d38891708dc1b489b11ad510d6085903706910f7600c8af506422bdc0598ab70e7e393c57c416586422bdc551855512fe2f8c0598ab700321f6c3eb8eb3078a1cf457c830b200a1c7c32186ff16ca028c1c8922109ea0594393432181662adc190855f15e90c8600c87d3086a3ce457383dd079a02a457d8aa30aaa25fc5f183311302313c5f6835113ae0c8487d866b11b6448c13182890aee212c06b80dd01f50c8600c80a915f62a8c2aa897f17c61f4c21a8f390fae2b9c0598ab707ba0c2c1e683c50662262449a8cb91302313c62587c313ae2b647228b610c9a192c57c8321015e1d1447e89250576114c564846700c2)) (q (ReplayFast.packedGroup 6 0x3b8c3a980c91dc6031c3cf86510c9e1bc40478d96818f04540789105010a00640cc85cd220a1c1c0788753249e11cc53380c71bd61e0c3c08071160e2c3c283862d244a10740bb84b3009e01320ccc5cd0301031e1ed830b018e14941a48343002a08d41a583611dca22e4026411581e21c1c88280710ea624ac08a819912ee480c3f681a703560c2c638883306860e641a58f531dd626045838aad273e036a0ccc753022a1a74292924e83032bc448b8c38822b1d4c3c08dea81e3004488281c08193493c1d080f10745028e365877a80e303241ed80c900e21d4c38e80a70c861bf40518115148619e435f8392822b03243a9871d0c861bf40428b430a42493a064c6430ea61c7437e8071010a032435e86750416290a064c7530c861c7437e80c9022a3cfc0c08071256e1fc40cc87a512fe32e4042801912f2150c2e693ba8333021400c85cd143503263a981990fda0f6c3a981990fda317438e86430dfa01c44e686750cf2401c35e80c926c9066638e87530c86090437e8071010a0e8c30981c31686066435e8a4283333cfc3c786bf1405060632187530e3a1bf4042818109e6145c79f84db0d7a0e2a0c0c1db00e21c743a987f1256d045615886a702f901c638e886880b30d84365804f0271007604280190bce0e8c7a08af0803701641ed830b010a006c04a80710692060416f8233071e0e5c6be817b003901c600d809907b6021428582e30506493c03881111c8a15f4209841080e3006c042809907b6142c17181dc80370c2c04283db0036045403881e90f4106460088b1916262c149c79424822b418408a81908037006c18583db00b20d0c1a482230332095464181e124be0e8c1f389070c3106668a8819883c30c2c1ed8349045601640428019249e17345838219161d076e00881c1810a04b67998b1880370c2c1ed8349010a04b40e081e100360e5c0d3924f0eea10920e0c059025a454418583db03333b7c817412d86160f6c1a487a103ca08d4348864b0d2e2dd492792030a363bec3c7406d8b9a2c3a02cc06d06160f6c1a4805903c6321416f8edf051a01cc03782ab06160f6c1a4819919060b9432288e9002a1d7c483924e80b30c2c1ed806d069201640f082df070a418202cc30b07b60e5c0bd806d069201640428c99025a07040ff81990746007c74681db003635a433d80970b16161424b847a83ff0164036812d02f6326418583db06860d240428099012a060417382d90466007413e81ff0d7a11ec008808506d2374480541ff8f1e19ec27c81ff0a7212542c341ff89f23ca429c41c186160f6c1a481c103320b9c0eeca09249d070618583db072e0d24042864703b6006c0d38290833308d43ac82b10d4e493c292925f240504b6008817b19320c2c1ed834306921ce41158c8306c2094433d83c3025a06640e085a7045d0666042900a825b0e8c2c2924f0b16125c3af8ca280db0f6c185808500da12c41c7406d80da0f6c1858085022a0b8c9278a09022219147224115a0c20a340378c5880db0f6c185808500e20a0c0364071a59e006a036c05900da493c03881130a3901c602c830b010a0f6c2e88a37069601c43d4897f197225e407a808502560062038c011010a3cca036c011061602141ed85d1146e0d2c07a85e707463ccc04280190f5225fc65c8f4112f1016600883db0616021400c8b1900da0774927805900360a0c0f083a3069228dc578811501ea0d84095899f1ea501661ed830b00e20d2402c8eb520c1016618583db00e20d240ee924f00da021409682df071e05ec00e80c306161ce41ed834904660264504819908f60b6c02c419980220c2c1ed834300b237441b4412d86160f6c03881dd249e01b400a85250a3604b41c7817b056232640cc412d83ba493c03680150a36149418583db00e23b7c158819880e30f6c18580850c36004407a81dd249e179c0368b1907b60c2c04280990a160b7c13c8a37069609a40ff940318b201c426f84c915e2426487d812d20de2b8a264c08500321604640877884d302141ed80990a1609e41e181dd010a0264927807109be021450481110b0232043c341dd80da0f6c18581dd04d213248d790608993021462c806f02f633d4642426987b60c2c931834883bb01b41ed830b010a077400dc38f00360e5a0eec06d05c614720c3c303092101b61ed8085012e02540c381ab0346142c927806d0a6a07740f4877521ad061e1ed830b0692061c927925f034e308a0c3c01106160f6c1a1834b0692084c58c8b150e7a061c5ba8e8d161e252498a41878eb2025c185801f030e01b41ed83430692025411a87751ad20d84128804d0cf6103c928405383d6014a10cc0110e7a2c641a18349069627020cfc6ff01461bf20ccc343069208d464182550f1d05de00884fd163103de14383d70b4102a648f88be809b004458c823714fe0d7457889eb010a00642a1891f14361ea44bf89891316173c2e585c91972311c49a8815042e15cc6778c390c5203dc2278177161e342c22e80a90a6621dc47e88ff1202098c1af883f103e18e410c8269106a013418080e482ef1d6424f40f986a2281a05ece450616020c066815d02ae00541eb8349046618748c98584816b2a042c88fc31ba2042c7228525082e25b4041c30b03ca45fc1a440558f5212f201ec083028d00c622c85431b51) (ReplayFast.packedGroup 6 0x2461a58f3d06ba29ac08582e3068e0c2c0a882cd06d2162c04885e70f4a25fc5f1892107c24a3a1b4c3c502a20c2c3cf834b1e7a0d74535810b03ae094c206844f08e22eac01a93f123422aa46fb8f14859b0f141ae8a6b02161cf4166858b0a4e1e9401a897f18024fc2129c22b24860d1c3cf815108ea4a04166858a810b0d2c2b4879304a62a9c42b85691e7a0d2c5f18cb9010a15bc2b9844f01ea0d1c921830b02a211b4490876d252d021679e834b10da02149f8892114261f6a129c5690f4a3a1c4bf80f517c632e41a38d0b078a21b46378624827315a43c98f3d042608ac2068139153a11643d2898712fe253c22441399e7a08ac09c410786a20d74535810706964a341a3835107b204da09cc35d012e29aa099c5c70031028e3d2845912fe32e484e90950e921d2c0db409786963cf4099840d04a610549f8804f0d962ff43c98aa102720da41d087a512fe2f8c65c91b315521c7c1df8a9f084a028c25c80970eaa10cc87180a722ed109629b9222877f153c2e490eb0032113c3608dba87430e841df436997fa0da220ac6cb009e2ff409c856684a7166c54f8253155e104604285c90031094e2ca879304a60efe554839399b63aca129c5951542166c54f87931e7a1b2c407834b07261e942e4897f003232e481480f5077e19443278252877f0c2c38f91a7002a0f641a143a18e3e190c343922287271f4c2ca83698f2604de66d892082670cec099859b27c104ce66d835b003a4fc40998a9b06d2362400c413386b600749f88f3d009e1b2c1a58bfd154204e46948c6f0e7a0f1409b864f14d204cc00c4369810a336c49085e71c121e4a09bc15106963a548bb813701d224da1adc35b14d200621adcaa906ba29ac206808527e238741ad8aa119b646ca1adc10b0f4a261c4bf894f17c63b2c68241038d6608ac24f92af18ea105c3cf810286772ab41a8814a866b149c6d1877105d20d22187c58b0a32335c23d42e382160d841a242d98f3e1934119864b05210aae32286470221026e0df835d0c52026c1fd429182220d22008c01109150a36008908a8507004429442798022231a134c0110e5d094600888ee812700440494241802220c201dc011007508be00890de80d30044034422d80221282111c011077d05e6008817884330044977420b8022235a0ffc0111a5d0796008938e83c700449b441e1802228ca0eec01114a5070600886dc8357004467e419980220da20c0c011152905f60088b1282bf00443fb414b80222c62096c01115a1045600885a6821f004457740f180222b8206ac011155503260088a7c81770044586407380222c12038c0110d9d014e3248864809b004499f4049866205a4131402f82d20b8200ec085220a1e1c00e8053005e44140388753010a006436880490c9e2cac37e841503b617340428979003227ac58780bb00e608b402640498022014c00e910500e2021400c806d009204b43d28981189632bc04280190da225e41568072809344140298049055a0132024c011010a441409680850032441400e805300da1e944bf8cb912f20ab405d812b009e166c07a815106c2012205dd225030101ce3d2897f197217ec2a1898b102a261c4a78c211302312c5838a970b9e172c61c812b0c5a0d6c22e8cdd017218dc06a8193175e2002029c07301e2014c00e910500e21b4411b808500320ab44f58ac1160e2c3c55682ff073618b41a8863f0f4e26044c58c4b189e22bc4698909102a482c692853d0a9607d4349835f1116225c41e93e718ae06fc861407380a61d4c92780f70745014e01791050ea602140298099012a48a403982870dfe1c043cf864f2382030c05d8786818f004458c8ac1160e3e5454b40738022021400c8071220a17340638b1880a71d4c1d187ed00a600d4008801d005e01c43a9846b0a3e146436787010f1e0aac2da405387461d4c3f6801d0b160cd419d87a10ca2165a00ec02f0ea601cc48a801d0746493a00ec011220a0214096875300e600bc187805320da325c48a864901921acc927821306d612ec8828071010a006415689eb160e2bc450d8a970f4a150c1ad8981130e25fc4668c21197216e472d801d0b96173c0c6907101cf16fc0a24053805e01cc48a8753014e0c3c3249105010a298c3588f1302be11a44bb911d1de2014a064c17d0d3901ce017830f0ea6192437f910500e202140738c4300e6447472486b30192076a073c0110c924414038808519a204b4064c08500321734063cac1160e2a5c3d28981189e40ca017c0850e46031c064802f0f021bac2f08c43172103260088085003201c488280c7019204b42e68ac1160e2bc458785430c5a337417f8aac81933b8c88280c901ce021408587a102a21e1c2c880ed1e69039e00880c70e0e441408782ad16322b0453f80e71021043e0639105010a006463e80110ea60f143f683a30582179c03891050e0e3b8c0b1808500320f2415689eb16322c1c587891f14fe18b41ae87a50d6a172c4c389891316253c49a88150c5221dc09087d104c5039e4c0898b18262054374939481931da43a991051dc61e7c328864f021e1bbc04287830192184c295846b02222e742c280e70aca1e1a073c01101d6039c2d4410f810a043c0a580cd01d61e1a064c6f10c561c1c88280710ea60054156801116320f842d084fc818f))) (q (q (ReplayFast.packedGroup 6 0x9a625e87cf073215942b083d3003204f413484e507961f6c225c9a307cb22bc0f143d39e9e3f04225848b1e5205ec73942038f9e0e6425e86552442080c064836d021e0e74096807d079215942b08fc1086e125400c91ed02b605743f18d92879339141cfc64d0c9603a203ec17d01760a3403e91b2873b166c620436d8caa16448898fa50aba3f0421b849501d211ac1658ca31ba10b2e3269388840712f408b8203078a0f3c1e6808105962692040c17d05c609b405d80811d650b8e185817d021e46cc1b680ba85970c2c06a834f022e22946db91ef0596043c171836d9c8a1934325815d05df4184504848a85c705f431780bb051a46cc97689a3025a20bc399843d0976159437390b51d410b2e6199113025a09b405d828d1c7231fc8eb845684db39141f7864d05b2192c235815d0a69080e06a8117097a3bcc4608be30fb602062f38269091613d4494400782fa0a5c386870b05960bbc0408006830f4bb40878e3904260b8a040c4bd0bda0f343ee89a3105e23344d2817d1866173c122820d01aa21842e7862f010216bc8938187113d020604086e704da1a4c26e8203113d001e177865504320b2c14b84bd0bda05f4386870b0c5e30cc383836d09821f5c4d289a3114a20bc37385cf0f9e0914107839901aa210c4478273000e0c040e5832307a60ca21b6c2ef052e12f42f68655043205f4386870b0e0e0db405d8eb3135620541b74057837a06e402b436f9866173c3e7820f034a0e6406a889b05760f3c0dc855507ee0d34179436d8caa086414b84bd02fa1c34385870706d90d6e185835a86db17b461985cf0f9e06941cc82bb03060f3c0dc87e30fba0c14465435b964e042c5918e4485df05f414b84bd0e8e0a343a2873d0caa0864386870b18660bbc1e786cd03150c1e6768c5685df12f42f687070fb626ac40a8c3301aa0bbc182c0d506960d34081818085df21c40d282bb1b1a1552165c297097a0b2c14b84bd0796195410c817d0e0e22bc17786db0b661f3c1cc837685df0a5c25e83cb0bda30cc0be870b0e1a0c1441788cd06d618bc373827109ba0dbc1774305919a22bc2f687450e8e1b5c36a85cf034a0aec0a085b90f360dea177c4bd09ca0f2c31780d505fe0bbc457837321621b5c2d88ee685df12f427282cb9346362214bc6550aea0862056c0350eda0464056418b8b9e04820acc119223e1fb48488159002904fe1f28a7e821b2bc40a5891115c502160c584cd003a035409f8091010a1734556872d0fe22f1c60c816d021a2a820c5c4cd16a629a209fc4cd14d2021406a8091027e262c40a897f1972062c26687f1242e30643e68a9b052a0cfc1e28399060e2a8454183f313ca46f409582ef05c1062e04284cd0a0229a43f88035183104fe3d480d4810b00742668a69099a02142a18304810b062c06a8aa709662a9404287a712fe32e44c088cd18961fc4554866d12e60a5c39e87410e860aec144813f1df219740e682cb1bd62a6a165c9c3099a0c1c1b3829507fe30e4550413f899a270c385870d0daa069490b8a9b027e182c2b3429781aa2a9c2598aa5010a1e9c4c08aa9099a25cc0c58987129e20bc625866d13864b2c63f81d3052e1c2c38682cb242e2a6a165c987129e2a9c4e184cd060e0a5455085cf1d36063a14bc1d31df2197416e86e107fe0b2c14b82bb11120f8c18382728317035404287a7130220bc90b818a810b021406a430595420a563f885671cf60e8a0d9d2170035062e54d83c9099a050455480d513861e9c4c0897f131622bc466881503160e741cf81b30f36152c1bd8271092217bc26e41b395360e7c1ce88cd09662a941ad84cd155219b455389c312e60c14183836d09221b9c2dc873d095d062e1e4814106ee0dd41f983f5052a09c43cd83070366062c24885b886b72aa406a8aad06b6111477444c98c6a0b1496144b98c6a1d045ec44b3937e0ab4556410182020052114c2290afd12c6359822b12e900061808000894719545f8419f814e067a19fc7f1067d12862d5861c892f16ac30b40198b8a006224ac5bd0031122e2e0801888f7491c00c415d82ba00620a9c1530031053e0a7801882ab055400c415b82b60062239c60d003111c626b801888d7182400c446389b20062161c4d1003107be17f81ee804b00943fe400180020b0a224c01f0f6110868b48420884b16ac3c344158aa23f5a206c34f0fd50f9653c814a85cb1afc172432d804e0cb21f0c15107c90efe0a88ba687430ffc231436998a2209a1aec02b10150d46014880886731e9425e42cd8c964a02129c30b12c9075e3ad8cba82731b2c40740a186c2028204ec7590139041e9f884bc81e7103c25140a18216094a04bd1f501420b8a048c351010b3cf41a5835d14d6024455087930272041c0428a9d009e025c0b086b9248603cc4c7408581222a8409c808481230d745358f3d0696042c5fe8253081a0244109822703ae1cf416691f519a60c2c0a8894f15361a2c227836924a20f2c9f841d79e7a0244113835d14d60ce48fa815103ae2abc79887ec83af3cf41ae8a6b0696042c0eb8253081a024419c8cd3129e47d41858a9b044e084c1e58d6b06d22aa45d58f1486733cf4109834b06ba29ac0858253081a0f1419c8369089e1e944c3894f03361a221b4cf3d044e042c2c592ad1ab21e949f891f30031) (ReplayFast.packedGroup 6 0x2ec4508b5717c60f1405b80808543001c0a5802f019206fc0398c330e0e03c406a82ff069e037427282a103da1f3c1cc92210656138462788c30bb62c9403142a181e20a8491142e782ba0332150c5c90d7e19ec33a843909ea191c0ae801884fb176c0314235899a076e2e480f08247076c90b81b6805f001c039802f01e209f40918234847317340a5423585fa06dc1ed87a10c821914323917706860d241b0823505ce08e2091c2fd0b2237447e1810b0a4a03541d1803505fe0d2427282df0036321472292210886048a13ec00700e600bc07882fd054209f42c8810b25921e82150c02f01e2001c039870708c109f60878117005e03c425e81c10f36001c039817d025a3eec05d855f036f112c272402f8f320bf4003807302fa30cc383802f036e12f42ec814b09e217242ed87cf1a8e02ec146806304fa0f141e591f509ca042c72290cd0692191411a82df02ba0e5a13ec29b07321bb44d189ab115e20bc40a86e7175e12ec1a58019027a0ddc272837f1f9d08ee1339221071d06de2ec802f052a052a017c1170bb20354003814b04f2043c3cd82fd00e61c1c17f84e5036e23f44af8297097a13c438d802f047626944d5890f123620542b785030a6612142ac8627062e2c9211dc10f066231bc3eb8169078a1cf4146859d093a1a9c8078483089209f2017c30305fe139414b84bd005e09e408785c9185e1f3c910823b1236269463783c505c508ee18183010f3630cc2b7857301f621241f190a308ba04b405d843f0c1d00be087879b126224b448d8be3170a181c01741b785fe139413c810f0bb60c0c0a5879b000e05f40db83ab054208ec25e82978fe2159c1f38dea84770744460823b079e06e41fb423b908e03ec3668e431cd907465f18b85009106de619811f89e2018e0318514805f1e6c0878279005e15ca055d0b50aca10ec96f815c801b12ec24a400781561e6c006800702fa0a5c25e870d0e16047c06a8301060606dc4d2890f03a20c6c18e831701be0d748c141d18bb60d742ac41b7986613dc0c3c7d90e8e0cc461d82ba823f12f40be80d518660c0418183cf079a123c3a285f70fae268c41785db041e0484447835f04e612fc5c140ab801a1394003817d052e12f4386870b0c5e30cc05580bb051a07442a0853b021e061c1e283cd079e0c2c11d80c901aa06fc1bd834f01ba21444d1811f120a06dc07f423b821647d47e78349030203541a5821303f6124c71c4187800e074429f854102fa18bc14b84bd001a02ac05d828d07a61c3461986ed134a268c48788a51b6e20bc0c381811dfa38e463f8367111623d489d8b830a1234e20c3c00d09ca0c2c00381d10a76043c14b84bd01560a3405d823b17fa061c096423b800e05f4386870b1866032411d80d483a30a5c25e80ab01760034003817d0e1a18bc44f89a50dda12f40be80bb051a3ec42fb85f90c5e234c4a5889f12b20f4c1e682bb111211fc13981d11ad511fe15d88f30c5e2e0c69c84071a090f4e2f6853d1f6102ae00385c901550e9682680c901ba0352055c00702fa0a5c25e870d0e1618bc61980ab021e09e429d889f134a40942ed84a70fad02ae00684e5015608f61e2826c8157001c14b84bd02fa1c3438580d5015623144d2823c86f72fb4627823a847b035461987d9187608f439e874700ae04841828dfe847b0cc436687d881571c343858c33121e229405580c9047703741a78fb71b7a008c09086590aa61562055c9410c5e413409680a1030207ec5d0403d812603d46b0400d800e05f414b84bd0e1a1c2c3178c33089600f42f385ed0bf217dc06a83cb047a229405584f7057609bc44f862f0a8214fc0068063048a23e44308d39028e0f4c4ae400d8a7e150431783a504760dcc0fa88b3001a256c47c8d38815722943178747113e40ac2a080aa847b03540be8c33116225641bd8373047a0e94253437b82fa30cc137848e847b0dec373813d097604ca055cc33057609040d281f5047500f60be8297000e112c055803d01a90866239846b002900f625e870d0e1618bc61984d7007a1d143a38219021e14ec44f823d116223442ed9029034a11fc15d818d06f508661e58f4909a100f626b84bd0e1a1c2c3178c330796172426c85410a7e08643ef81f5134a268c45288af105e08ec1bd8063048a23e4430803d1a71136625e862f1dcd135e25e83cb04e21b5c25e870d0e1618bc10c44d19eb2276406480a1030108666198ee70aa6176c09040ab8caa08640be870d052e001c383870b089602ec25e8c331f623acc2a0853f134622bc1e585db02421f3c055835e88970bfc06a43d3916a0dea003c655043203c414b8707000e1f3c1018269089615942b083d3092a00640d3817b1a261bd48f48d7c889712f427283cb02fa02ec37689ab102a268c4578399096612bc2ae844b0916148426885910192436c06a44d18bce12f41e5817d01761bb44d58815021e282403e8771025a166c06481bf1b0a0fdc62f835905da14b40c086cb0f1d112e1cc813d03c509a625e84e507961f3c1cc865504d212cc257855d09a2122c09e854d021e112c63744d18a4213443f18619002a16442be857b061208cc24f846d03320d12268c17f097a1394239810f09a204bc0988e73000a1acc67d44d18732032400b80d4896712549df8018895f3d3c73293d70915)) (q (ReplayFast.packedGroup 6 0x3e607c823889b32a8454d85fd076d135e3d4897f17c64e142fe8ab515d63a2c70344d595522a745508aa70a8617f47dd43b1897a035408784e5045e0bfc1d8449395162f6c0b6440f954217f449040f981f21ea44bf8cb917c626046278543081e478c2fe90a1170a504c9d590a302d22484011836884731754550823909262ad20bfc17f02f615947e0801889971f3c1dd9221216a156c8818a5509fe132c00a83d9035d12fe7e08e2d0e0512be80b84948773158485a84af02fe0ee44da8386895f2df42b5806f070d129e85a83fc89270e6c31f448182fe05ec226c3fd0ac9112e1e58449a7e64e1221fd387270910e629785eb0c51103e5398a6d0fca2a021fbc3f70ac110365ee866287fb00647a7848a87ef12cc257855c87cf17a42f68af287cb2b2c5748ea316010f862f6938487b72c242838b1087a7255c2b243c396d247f21d1c96b166e2c721c5c19719d50dee2f68fda86ef2b3c4f1832086eb19e40f68d8086b317bc15d4357841a083c349889b113a0c6462b432980ea15840bf87ce84bb10cc12e431b8bca0914493431788e212520d5c62b03561bfa174c6e50dc21d1426242e382aa0b3c41d815c859f118c32786fc857f193470b42b38c823802150c6fd24ea0b0c03a429b818a047c1004283829e122a13ec73d232d09be0aa8018849f150c6ae81690c0e47ac1b889ec8473043c1ab8a728037006c5604235a4420e42104c8dd019908060ae848a81e71a9c320802d05623bec079878e82b305a430241478c821a9c4a6412382a20a0ca0a40cb8f9e00c615f8564800f09e40968031021d000e00184bd099a001c03989bf047102ae6e894091f85018e0018235097901061c0878f049e31e2017c0ad02b1000e06a8123000e01cc353864102fa00bc05580410302000c272814701e2018c29e80cb12f611cc4a6406380e61a9c3208181028e018c2f3897b0195018e0c0806301e1051e078810f04f214ec031c4f1028e22842ed8c330bb234dc031414797c6227436987d68007000c020c707000e01cc055812301aa1ab432080f1093a1f8c08f867304561204207815100820f841a480c9078a399c7ac84e4824702ac078802f000e01cc0be870701760a340918201028e05ac10482438c6a1afc08f823b0bce086475982f7134620bc11f87cf0032488425d838b09e61b9c0f5878f04ce0ba41cb423f82ba1f3c3229057244108ee35f811f091605740dcc38b0929051e2728007005e02ac0918201046e05f405d8635051a03c46198e07079626944d189ab2056227c457881504121f0c0a3839b01a9051e2a0837306ea09bc14d82710aa60d9c449895f10be0bcc38d83f700be06e40a3420182fa02ec1e980f0824702ec05580f102fa00bc0038073024613940b583d30616391496f864505560574245846b0432082c94f416b821e09e4a1d41238fa6001208fc64716c50316322843b0ce502ae003817d005e02ac062820101760a3409189a9126a268c45789a51b6e18d4064814b00e61c1c0e0811f09ca118409687cf2442110c7f08c73021d047e1e5814b18661c1c3e7839906ea0dcc14d811f09d605ac031411f8e6a047a100c0ab0296001c03986410e0e1a9c339843b1f3d06de0968c33021e428c2e58766836b138411d901a818b001c01780ab01aa0d3c27881bf029601cc61987070542031403182a524762c92062c0d5069e06fc08b817d02c605ac3e781b52442110c6988565017642d412d9103136a03145ab83c5072e418416f929b03c106d606a84e521b60f2c1f288c28157001c039802f02fa30cc38387110e1e1f142e685df041a0484107884110de226c0da80d5022e06fc3e987c302be05f41a781b7019e1594220843b088604b4100832303da403c05d8b57078a0f2c272815101560c5c8a9913d089908060df88a9189e24d44619089081a3bcc1e68262836f0d3c0df817d064a229c45088a9189e253c5f18c471186049484f8ef318ae0fec11f84e5078a35ac171826d017506d62a7817d00e6032406a81b5017618d409189a51346229444f802109ca2d44194832503da0d3418582cf0402071c074815d026906d606484610fa61f0c0af86411a621a9c80786731e1e10ec159844d00ea093c0768fa52459048e0e08eb2805f001c039827d036e060409184bd005e03240df879902fa30cc38380d5000a0c0418184e509e2090c05d82a7036a179c2f680ab09150a9e1cc83af0f9e052a121c1b70246001427280070abe01ca0dac3590e7e3acc5ab81b5134a268c4d583cd10a622944178815164a0fec12180d9041a04841b3888704c609cc25f86e684870494121832a85430eac1d6806284fb00bc06481b703020d640df800701e2035406e82a109e209f2150c2a5054e3234592427d8bb230cc13e42098bb2052a0dbc2a1036e08162ec80f0836f001c03982a1036e048c3e1815f046e12f401780c9037e1e6c17e817d0e0e03540f2830106060d3c18b820504120c6c1e180751a6202ec5ab83c509a90c6e3878711019206fc6198163119e083c1af889b07fa315c075808f118a033448d80f50222043c13c8572862f1afc0be82cf1272403c33a83eb0176191c7878b5705f20bdc1e28075011e4182150c123005e001c039870702960a84040c1b7097a032406a834f0d7e06fc0be87cf073248842218d3104c2) (ReplayFast.packedGroup 6 0x2f8c3eb92fd0c561f6c1e2898b102a262449a8981119a312c3e18565083a104c4a1865b0ca607d40fe83770daa07a46c784dc81470c2c85a80a3072e07a4830412f868612c40cc41158bda022a081ce4507de192c1eb83d9022249ac2c540f989860f8a051c30b216a02641eb832f05b221941dd91030b15022e1b580070a9e1f0c02d85e708e6086416080f901162c5c55784bd13de041c05a8b0915aa34640df89811312262c6258c47126a20546ba8629017a14bc69f88710326079a045c00700b611cc10c80f90bce1f0c0518c33025a0354039800302fa08bc04589a5135225044298935022a040c06441159f4a03b44ca836d2441040e2a7834f037e18a40808125019e05cc2b280bd083a07f4330410189123be2045c7d70fb6022c14640f9850e0f0c38f82c3244502f6863831a8147001c02d846b014615842b2857d1f8209bc5a0921f0179028e00380a30b223f840768995244210dc07482cb0155028e02d85e701221ea44bf8be30fb60f1410c846b216a0ff400c855d0afa0c2c722826d2536020c20c812281170f1416c8e4480b712bc24584950b2242d46874007800e016c0518aaf097a041c47b8ac31612339c1cd8981011a022a051c05b000e028c38f80f901aa043c03984e504f20bfc1cd83cb1e162efc4d18e05035503e6051871f00b6001c04884d90f5226044bf8c4f17c632e470c8c0728264eac3ea80f9011a296a07cc2fd0f36175417f8b612779028e003805b076202443d4897f17c612b426c89811896301c9d5862f1c321cf426b80a30ac2159408a841d0cbe07ec24983610205028e003805b076202443d4897f17c6135c26c8e190e7a033c07c80ed073e265401687a107320bf434a405b800e028c02d8aaf097a27bc08388f715862c5c5848af319ce0e6c31791bd13024afc66e863f1896313c4578a57083a151c692865b03ea1c2c0b981ee8147001c7bd871f0f9e0e64659817f077a39cc15782b9097e15942ae80cf09660454231812f026203a43288b5b0eee0994002935909ca2a6c0488d8080b7001c1fb811500b604b406a810f00e6139413c839b07963c2c03e89a304d222bc5a081e301da04f4226405b800e0fdc08a80910f5226044bf8c4b17c6016c2b2841d1f820ff424a81a70bce186414793850fb6149424f93ab000a128c9ac865e80b702441fb855b01da2d0402d938512420e7c5ac814280b71e4c9f982ff0285001e051871f0f9e0e6491083bb02ae016c09684bd01aa043c0398101019e159420e8fc1096a02ec751862d000e246418e86668203043c2a1827901aa04b41858b6101763a8c65e862d063e2e540038919079e0f340e98a05189e0d34676405b82ae125c04887a912fe32e402d8ad515e63a8c1698b1080b702443d4897f17c6055c6038e19078a1cf474a820303d6016c2b08565022a3f0427c8685096a0a1c1c2847d019a14ac080405b9d2a03a402d42038c9e133c37e405b822a016c85a825b220615740d78fc109f21a1425a828708fa168a0abc2c3003204a6171815b16d1028e051812d097a0354087807300fa04a424b830b1c8a192c326816d0ac2159408a8fc11c5a2e748bb84f90f9e03341bf81570fc60e0a0b6ce450c9a192c18583c917ce03ac06180c916820a9c7df83c5069208cc8304129814601cc11c8b410405028e04887a91302261c4bf8c4b189e253c65c80a3155e27bc58b8b0915aa2bcc3178d75043a0f9c2e5812b0a8605b485180b922460d9c10683ad02e604a210ec0a3162e2abc04887a91302312c5848ad51aea18bc57989ef12fe32e44c3894f189e153c11c8995073248842708129019e15842b281151f82045c24a80010bce428c0b9908f031d04a65848023064a33b43cd8a9901822c446858459177617d425240a381221ea44c58815131224d44bf8cb917c6260462587c3043a125c70c8c070e7a1f541e280a30ac2159408a841d1f82045c09487cf07324884270843709f20e0c1f28e7509aa092426f865f0cb60a9418e837702da02dc5754383861639143268b7522ee0d2411986990b4504a65ce8e44814702443d4897f17c608746038e190faa1f0c0678383022e03b44ca839924421384051841d0792092426f40a3822e02443d4897f17c6301c1e28e190faa1574094813107920d1c10980a28707033c04887a912fe2f8c10e8c07078a38643ea82d50e7a262c40a8989126a32e44c088cd189e312c1b587c3022a42d42ae841d06160e441cc92210776138421b89b522064184057809926a20c241f28e7509aa092432f865b03fa0ddc19286d50f361a9210ec2391682265491084530ac2159408a8fc107fa487c27c849506fe0e0c0ad815d23da28241478d93043a3bec038878e843b0d8410e44538472265491084e107321f0c06784db022e114c20e8fc107fa12540ad85e71412005428083c909bf39d404887a9131620544c4893512fe32e45f18987129e26046278c4b260e197c7ed81690cb60a9470e8377064a3acc3cd830315d6181c26f445389b6045c04887a9130e253c4bf855d025204c41e48c2d078a0d1c10984eb01471ea44bf8cb917c6261c4a78981189e312c6579307158e3f6c0b48249204a386c70e80a305764afc585830308a513ae97292e30faa38e226fc2e10ae5136e08a90b507fa157211cc15507fa15942ae80ed0229)))) (q (q (q (ReplayFast.packedGroup 6 0xbf489389ab102a268c4178941000630cc1b584830a9e040c14686e10dbe130c1b3835f111623545cc84010cc20c6418a83f2820702d44d280d5021e03e42a191271346233448d827909063914326864b0cfa150c6198ecf2142349c07a85b9027a05b406640f9935620544d4893504f20354619854f0f860264064834f037e0c2c04183c51de621c404d40b582fa09e408780d518660dac0b487db0fae0cc41e2873d051a1d1415d828906163914325864d1096020c057854301f2246476790a1089e03d407d849f0686045c0cc406f81222f4c05a80070206163460383c500de02641dc406fa22648842c6830b1c8a0e3c0f4838700de04c43298b3f0ac504c615a8bc0820702d404880070906125c3d4897f17c6301c70c810301320ee438f87cf24420eec097c43d0a6e0714265856482070b543ea87a9131224d44bf8cb917c626044668c4f06d6040c09789d315da2ba4745860302b21d1457582bb05123914325864d015e03e43cd8693081207d413b83e9064503e6466912301f21a92097c2d50faa32e45f188cd0a863b3c1c58b850512238400491eb0cfa19fc97e8913224610d2004c009080e1a92081c2d50faa2a8455491b30e8a150c12780090205045631684348207130c35240b5800e01c404c80b50b1a03967d584a70ac102d6003809100a61ea44bf8be30616322c041409b875602f204cc59b073a158491080ed1329020e038808324420eec21e839d0aca42d44da82ee810726540aa839080f7021c7c340718e3e1f3c0ab922080b70574504906080a7179c2458155132a488421e8430800f001c0418053155e12f408388f715862c241cd80551302262431f8c4f126a3494204808d13de2abc2a787c30136016c54085e7037e036405e40538106001c038805301aa01cc272807b06960d341a78181019202842c88b270216382405d844f0a4a12846c4862d035a269414c834680f704b403d84e4812b0284064407b8bda0f2c06a82ff0a9e3d2c4158d89000a03244d289ab0b222c9c05088a51b6e205422780bb23a2172c810862d21ea00042524053810601c404880531fa22ac2029c007010601c404885ed0f5226044bf8c4b17c6362449087d70b96271c55c873d01162af404c8a6d0b222c9c704852500a6128404a90d100f61e8204cc7a912fe2f8c6c489c7131224d42e5898b102a2604627809906060234308408b82b235d40c540718106001c2a787c300b6179c04d8071019230cc06a807309ca0d3c0df839b21b6231446488a5126a1ffc72b81fd017901c6048800701061ea44c58815131224d44bf8be300b6022c2f3847301363c2c0388a6c81373e947f08fc1096501c686881bf16d21c7c16787cf02a204441cc8b6107ea026c1e28c8300e1022e04882190bce0fdc2be857b0f5225fc5f193850fb61f5c1e2873d0611020e003836b0116020c55784bd020e02d456a81171a3206fc4c389891316253c49a88150872039458b871f0616391416985ad0c562c4408187cf07323bcc1fd83c5058e3e841a481e70332095c0c18b690135040e2f385ef0b16113c34181950441039604184bd000e02d40458ad5037e2abc68c8989126a10e44c58815188e261c4a78981189625fc584810713de18bc6ba830b1c8a173c2e5820f034a226c0728b1102061c1c3e783991de6132462b82bb0326160a081cd4f1b3207d41ab40e5822e2c2425e8aaf0182192c3268199153204441a281fb0935028e722864d0205020e04580070106028c03980e51c8a0b4c32780aa81cb17b406a812d0e3e15a4064834f037e0c2c72282d30b5a18ac3278651017602bc87a80e5134a26a44d589411b6e24d440a85cb0c5214b41538ef307f60f141e682ed06920d0c1b782130332095c0fe870481cb0c2c0df85ed0e3e05a43ed87d70c060a241e2873d10961f3c1a4834301fe48840cc825704aa1e3c29684f90c52159449880cf09a5028e041871f000e0244051859100ee3f6c39e80a708a9028e04880830e3e022c1b580070f5226044bf8989189e23345f18935257a04540b487db0fae40141e2873d0f9e0e6491084e1040607ac05785ad06920d0c0cc825704aa1e3c2e7852d09f218a42b292b322c2033c83380231b0207f4122812110c2098c0a2850d09b902662e781bf211201240238121093207f45928d988107022c0038099014616447228fc3164e042c29284170942020c1058b748147022c04c85ed045e05f4001807301aa04b400380c9069e06fc72280a3134a26a44d5894110a624d440a85cb0c5242240808125019e159420e8b9d0cc20a9c0fe8ef3079a0dba051ce45061617b40be80b70176192c32681030222497c25087db078a04ba04cc09117a6001c04c8591022a1f6c1e28e451f862c9c1ad92c681330454048808b000e1ea44bf898917c624d43ed83c51c8a028c04c90b5034e128428081ab0b9603940988aa483572b3c5378159037e23f40bfc5cb2401039604887a91312311c4bf8be31316205449a89811896153c2e580e50263391418580910f5225fc5f187db078a4af42b081310afa0d0c1a4822b03310266185839703d2497c8308099094103962e592bd155229ac0ac85cf037e20f409080e50c522c9408040a3800e022c08a80910f5225fc5f187d70fb60f14722830b257a0fbc70e85cb014604c604887a912fe) (ReplayFast.packedGroup 6 0x191432383eb0d7e048a018c091155e011454d8fd1008a001c39680410f9e0e640298441006224e2029caaf15360f2c04887ad13ca25fc5358be31242179c3c9848b092a16447d28df903462eac2c44045800e01040488045155e17b43d6897f17c61f5c7278e1c808b001c3968041154e2abc04880710f9e38745548399008a2a74706846101321e7c8338083078a2d5a022c635155e1eb44c3897f129e2f8c6ed86830fae2a8422785e7283e3912020c091000e0c343968d3121c207b4022801f006e01045d48d2480831a9c3208091158617b43d4897f17c61f5c39e869f0d3a394c0204045800e0244557801f15360f2c63480378d4e1cb406290e11a62190418687cf03be0ae4240817b065226ec3a8848b23da310c351401f8abe001e00384cd010a00dc00f8c3300e6139417f8053017618b400e8295000605f4087854316a6234c44f889116822464458895916ce058c2fd8055008a1d0c15d91291aea13b40d2405582824a12029c007003e014c00e822e80a7001c042801f006e1394039801d00060cfc67f818080a30bdc27d401f800e00740038085003e00dc04884cd0a9e0a54028401f803e024401b8007003a021473a87a91302313c5e28053010a0e6c80982ff099a153c62788d308123494192854b0a9207d434983f1108600d43d488970736262c40a8c5680a739d42668abb0f4e260402988d30a860a5455a4053957a1e9c4c08c4b1aea262c40a897f1972261c4a788cd099a1e6c18083030fe20a542b387cd156a179c1cc8c390256173c26484911f5210d201ac1bd186d007e003801d003e001c017c02f023202b40a887ed08ea494c2c5401f806e02440038085099a153c0288035003e19347cf40518f5226046278bc5131620544c4893512fe32e45748ab9160617a42e7854305fe34941cd827514ae0c940e7908f06be20f407181bf10ee09da01ac0910f5226046278037000e021426687f10ace0cfc60c87590bce00d4292851b08da03bc3d0819b0c9602bc028866f1569014604887a91302313c5e2897f1972312c2a1912311a60bfc5588abd0b9e428c2e58d75031d00de90b8007800e014c0288b0911ee041c5578ac3073601544c08c4f064a033c01b88f7020e2abc561839b00aa26046278325019e12f42048d25131620544c4893526ee08dc579808d20420e6c4f7854f0f8615842cd8a81037e434c3ff80bd18ae0f1c2f882bc80a3014c003805101aa01cc27283cb013601e42f687db134a26ac452881513b2436c0c08bfd019101e6003809b0b1a014406a805309ca0f2c03983f70ac2033c2598471016a179c3ed89a5114a27647018181019201e404b40b59f5610cc2c6856107ee444c245813d1bf2030c6b9814f085e194413f827c8137014406a805309ca0e6c1e582ff00e6001c13c810f000a3c2c7df89a3019222bc0f1813d01360ec45df862d017605845b0409b8b360fdc00c848b08e218643a781a1148d01460488bd3000e014c04d80b50bda04dc04887db0fae3c2c19893ab0e7a01441f08abb0c021e9c4c08987189e253c868858d1f56158421980cf02461d8c0118237089e1292028cbc1166a11bc826927f0226364c68e84a10222014451540b5816a001c04d805319b6039a074c0910f4d039e10c85e71f5610cc2c6856107ee1f6c1e2876300f2039c86885812536048a05ac007013616342b0848b1c1242d204dc09100a6001c24187a9130225fc6278be31972026c2078c071c322f149d582d50faa23347858603156a30e42a183712246002408a824e813702443d48981189e014c4bf8be3115e01bc4908bc5000e32e44c48935016a261c4a787c30fb61f5c9d5873d01ce4ea4316871f059e1f6c0b484830a9e3c2c1e78ab523be026c14481170b36212c84a8561086a071c07440e796c20544072c46304b902d6241854f0f860fdc256859b00de1f5c3a2809b9e16012453688fd124a06fc863846680df179c3c993f309160f2c142405380de12f40298007222648842c68fab0f9e15844ca841d08661c1c07582cb07b5026603880e480a701bc0838b0900aa262c40a8989126a25fc65c8981155e0dac00384830a9e2bcc029854318720f9c04d8b1705a62c442fd845d0c5a041c02a8989126a26044bf89ef155e120c891889d060602641f18a8111fe06fc0bf409b897a3d0461c8543119a312c58489ef0c5e448c469830301362c442fd845d1aea0f8c1af88ff11aa02cc0c485330e160f6a04dcb0913de19f469385b91aea172c2e7818d01cd014e25e89ef155e153c3e1805301322a040df830b01060f148e6809b1de501be00380b522261634910806f0e3e0ca414082530b5a31aa037c007016a444c910858d00de01cc06a800302fa08bc07285ed01f226944d18941105e0c2c722927f01760a346e486e10302099c5fe8395216a158207cceb3017649fc72240e58b1a026407240b580de01cc06a8c33000e043c13c80b500e2125c2a1871f01f226944d189ab1236449c40a82d3017618b404c82a70192085c7798ecf079a10d207cc71f0fb640141e2830b0f9e3b8491083bb09ce04bc1c340b580de09e4087807301aa0dac003800302fa08bc05a89a51346233441780f90a86449c44f830302060f341e781310986130412041318d4a1d1436f410381aa02d44d2817d021e03e42a1889f0606)) (q (ReplayFast.packedGroup 6 0x244125884d057625fc5f18f0b15720c2c65c8981189e276c574808d20a239b408b844f05c2127c5f78a8f03ee123a01bc7a5005200f44bf898917c6311c78580930052001c3ed87d7078a1cf401b821904660b6416689d11359024e014897f0cfa024c5768be30fae05a419888db00f5024e4c08bed199a176c4bf8be31e1632e4625862f0fb61f5c0b48331078a1cf43a286cd04960aec42680910126023417e830b241a2ad2049c62f022e024c0218aa0812739b490680b901f502364c08bed199a25fc65c80831542020453940839cda43ac07a844f0686127c0cc40819312311c4c08c4f085900f6014800715be00f466d80071e161f6c11e8ab2807b1e940038ad715b61f0c4c0897f1312262c6258c4f17c632e449a88150fae05a48128745049621340488a9f0d9a224c3a2873d0c5e273c33e8d75016600f484a844f093e2a249c1847925b2017c24283a0807b06fc05e817502e60c1a014c5ed005239d404c85f90bee179c04887a91302261c4bf882f129e2f8c01e8b031b962c043ec89bd078a4eac043825f061621e447c801197c24c5422784c70022162a01ec007005202442fb85f901261ea44c5881512fe2f8c4c3894f130239d401e808313c62aa40408b0a81071ea44bf8be31c0e261c4a78981105e312c3ec83cd010e097c43c888f11f2023404192ca811b0f3414483c50f5226044178c4f13be4ea4553830b0bb606d404d8d4a807b02443d4898b102a39d448987d5007a1ea44bf8be3011a061a01ec03d1615024e0488adf15b62b746ad8041153e4b2c1b587a71302261c71e8c4b105e253c1e68d75010e0d8c23f4083898e11fc4be913a805302642f38007010602443d4897f17c600a470380a3157100a656d87a9131620544c48c47154a276c2fc85f70bce1f541ef8a7700520284a2940838132179c0038083012202b43d4897f13122f8c6238e07006f028c04980a1209a00da049c09301ea3362021cd51008502b600387a512fe2f8c05193e4810719f404c85f90bee179c00387d5012202b43d4898b102a020c4f1807b15520b241ef846514f60cdc55e40838f52262c40a897f17c6260462587d50bce061c0518083014241340028036810718bc95e8082815b1e944c580a3102a2acc83580a1055102662f98aed207a17cc4e9800715ae2ba42fc85f701221e4c3d4898112fe313c4178be30bb6026470387d927e60f141e6828904c60c2c0da812101371024386879b00a6108c037409981221ea44c588151302312c2f989d30bf217dc3a387d501060aea046c7a91302262c6258815010713dc386829d0cb902063168be1189e312c5f487d9137a174c1ee85db0bae169201ec74b0e9217e43ea8259091d00ae39286ff0dfa26149b2902c80530cdc01e8a76804f00ac013802923f6270a03cc1fd100101be6258bed11a64c8c330405585fe0e6c8808d2480130a2415d88cd189e312c891840907ba12940048052808b0c0c1ae93230cbd00460858010808735d40904041953e356c7b893e4806f0cf455e40358d66049a018c3f922de0fd200fc4051c0d005e6258bed11a64c8c5d04007800e26fc0038017003e1c94643401f806205f40188007002e0c3405d8441097a035439686bd08c2032484d834f021e46cc4d288a504c1005e00f8007002e190c3928fd3040e0f4a00fc0071c9e005e01884bd01aa000c0be801f09ca0bfc1e5801701760a347038635085e470c4d2889f027a12ec2db8018802f00c400f84e5097a03540038641002e00d401b834b069a010c0c040378bda190406a872d1a62438435381ed180614e41e5839b05fe0c8c91e88a105da2f8c082878e806b00dc0034017806212f400f84e5079603541cd82ff02fa001c087827918de005c4d289a30192246c45781e306e604f41358271036e0ff42b280ed196d007e01884bd02fa000c09680070e5a007c05d828d0c6a00d402080b7134a268c6db882f0dbe12ec0228031017618d40038683089e0c2c6e88c8116f206644f34045806212f4003801f051a000c0be80bb0c6a04b43968041016e268c41786df0bda00d435f80c5015602042d78fb08083001c01880bb051a00d40be82430f9e48841dd84430aca3f8488181991026391201ac17d0c6a043c8d984a9134900c60188b530e5a001a018c0070e5a01140188441019624e2018c0450062001c39680410122153c037807913de2b54561937711ee2c441cd82370d7e047c3d2863f018a02bc4c089871316313c4578909129e2054692805503da415458b8973099212e4144808710820d9c44d803503e644fa03cc091175a001c396809117c60f8463182fd02a210ec0a1406f808a00c4003872d0082024432a87cf073232cc3d48981130e262c0378c4f115e253c40a8ad515864ddc47b8b111a4a408411b86bf028607b482a848107fa2c5c03a813d099212e414983790512072c8e3406f808200c402280070e5a1f3c1cc806f19661f244bf8be300f2179c239821908d64e145b48c5d0a7248a432186ff059e070c16f878f0d7e078203cc48b092a05ec908406f81221ea44c0898712fe262c62788af129e2f8c65c881500de15547858abb15622ad48e58e8708b2342c85f90a30f2e151c3a4868905c2475c1b4405386020f52022c031000e1cb402080910f9e0e6491084430aca033c6c0837503da) (ReplayFast.packedGroup 6 0x17dc2fc89bd010e223c02a8a9e807720cc002403387320cba014c62d0f5225fc5f18981120a2fa466e857105750036014800701e21724014817d097a001c0788c33001a195401984e50796035417f839b007602ec37689a51346229481588af06e6176c2eb8271071900ee25e803b021e00141898970806700a40be84bd000e018c0788c33001a03542af80bb051a010431a810f04f205ac8d9853b134a268c18f891b105e15bc36f845d00a623d42eb84c4805300a4003803d006600a400380438b922acc2f683b6806700a40038033007b172457240338052172401480070066356c7584033805217b4185800d0e5a001c35386410c3e02443d4897f17c6301c3eb83c50e7a3bfc079402980522c5c0198abd274200f425687db0bce010c002403d9ee22aa2019c00d008200a40038adf162e278c006872d15da157c2f98b0b01222aa43d48911130225fc4c5845f08ba11646278be31972205456791cb010600f41448a9300a634dc2474029801a00a431a8033009600ec5888abb154e00149d48f71193e010a025c033005218d4006804b16224b8c954404b8e5a43840f680910f5226044bf8c4f17c61f3c1cc912f155e1e4c7ad4033a11a00a6014800d0066012c0208ac301222abc47b937700861ea41cd86bf043226045b882f7044e313c5408d2506c23a9a025c03300522bcc0258033005201bc5888af313de00343968091155e1ea44c0898712fe262c627894f1972205422d808112223a6422e8ad5007a2a64920808305760a240298d3709ed020e6c68352807b1af4396811f007a497c11f86190a420062040c7a912fe32e422d8981130e253c1b589ef0bce17d401e8a992482079c9068301060610d4247919b07562794170406f95e600342af804b91ee0244906403380520034019803b01221ea44c0898712fe253c5f18041270a179c0218005150a170c55d8c27138e17e43ec83c51dfa26f4008c82f05760a244798bcd0ae23b1c0084043801a1cb435f804303720542021c00d0e5a122c35f803b008243343d086450556507c187815308f60cd43c78e730f9d0106866830b1c8a1914155815d040208641eb929e8077351c0a3815108e6044c60b403380520034003803b01221ea44bf8be300820c2c3d4898117da33344bf8cb917c600cc0b48eb30fae0cc4575828b154e1d14906891101720b8415d830101ba0762019c7a913022fb4666898b102a25fc5f18987129e30844178c4f0bce1e4c971803d0e7e1bb44de83c5032e06d42f98a8b0bee176c15d8289034a341477e881d00650106225843e8077001c87081ed01221ea44c0897f189e2f8c2af80410fae3c2c01d873d12cd01063c98d2527e500f6396823a80670eac69b81f705e20c0c126898d08ae012a014c00715ca00340148add012201043d4897f17c63acc2f38e45219a19141004029800e438432081ed01222a7c3d48981189e34947228ab2801b00a400380f10b920032011c00703b5003601484bd00660a3405d807302fa001c03180f1001a1e6c29f853b0a8205ac06a80230192010c2f38eb3134a25042ed87f8804730cc0df834f01ba00f40118eb318be26944d1894110a622943b7812502021fd2011c5f70bf2008a01ec34f037e0f343768b57134a0eb44a087f8804703741a7824b0482213401180ff18b5003601484bd00660a3405d8073045e05f4003806301e200f42b480d5001a032402185e708d63acc7d889a505fa250404b8dc90301010e0858e090b1616542278f010259003661980dd0102003475989a51346214c452806f0ede010a040c0dd11a62274428893d121622846e48559008710a43fa400d8bf217dc2f38043079a00348e1404386020c0c14482411096108c07f806f10a2358201ecc33021e09e40b58e1f23660c7c05c89a51346246c41785d721d63cb436f845d03aa06a2019c029000e03c4019853b021e00f427280a308d6082c136403d81aa12f41e580051eb20252019c043005208bc0be800700c612f401980d5007a268c78587db047a139201ec07301e2312c62788d3224601bc01e85db060608b41ae80c9074a0d3c76e40338cfa12f4039800701e2043c06a80811232268c3038e6d21d61f5c78587db02d2113c39e874509ca0f141258305093e0c2c041884d0302045c07d8731016200ca040c5db1896234c03783030cae1972021c02904f2179c039822f000e03c425e80d5014613941e582751142134201ed04d023604b2014c02906722604003802915ca2c2458b89ef0bb6024455780379896010c6ba8bed0c5e2fa42a988d306060d742ac831d25b100a63d28037000e00a42e48ada805300dc0148007007a172456f403d8b9225fc5f189811896001c4e78a9f0b96022a01bc7a5006e00a44bf8be3007a2c0c7598b00807b02642b4897f17c600a401b80071cea00f40468b0b2396278c2ed8f0b130e253c4c5898106622e041258289057602445548861109a02045f4814901fa123c05f81fd06ce108c4a1409992fe2f8c0148037000e39d401e808d1616472c4c48935197226045768fcd0a76116c74c85d701270cc4469859d017218a40df82e0811b176c4bf8be31302312c75987d70662277c3668043154d00f656f839315b900de0748029007a00dc581800712fe2f8c78587db0fae05a41988ab9078a1cf43a2826d154a))) (q (q (ReplayFast.packedGroup 6 0x139c48f406780022b4c9cf8a9713d6066453f813f0a0a036410984e900ce0d02020c00108362c5432e865b1aea01040fa841f084e0aec44488f304e60ba201cc6b314022cd42378bc1007208a410c407196ea49aa025c6b10b1a10545e08be70ac100de5c2807a805326046098833008d005e00b80c10f5200a400b800b006e2602022cf3f0df900de609814c8053005c3d4800112fe2f8c0148af100021acc6c48c0706f62b041e2873d061608ac1d482bf052100a60008cb917c6150c2fe8d5d23c61cf41e293a3061608ac24f8349089e15e200bc017000217345834017802e009600085ba802f002c0128d0700020094005867d0026153c4f58a97273e05dc3d3840d0f3218bc3198631130225fc1aa8c4b189e036c1cc817109da031c2048121041a0c2c1af88d901a23a4453f801715e20cdc6e884771dca1282012c5cd0002002c9cf87a7018e26044c3897f1316313c6108be3102a13c40138e210049009e0008a970e0e0a4c3868baf1cb6084458a83c5042607e43248751139247e40f040258002180c4f5880102421b34a278604801700045578aa513862ab43d3898112fe312c609882f0376009411b883315522f1c0078f471aae20e40ba812106a223c400581cd0396227417485af0dc900965578aa5000a3c84012802705a600045418aad155200a40f889fe8053000455687a71302304c0dd85dd1386177c09081a512fe2f8c198882f18962aa41c48041030e1b341e68310804f000455682d3001d00960008a68802f32e45f1854323c6357430391bb05aa01ea009c001009a02440008013153e2b8c56d8025158a1e944c080211566304c2ef912512fe2f8c6278c3f139e012c00e8ae50bba069459b87c50662205c8ab83cd05760d941698adc80270244000941d004a022c2ec80010f5226046278c4b13d62b4c49d85db17d220a400985d7002e1e643188409065900960488001004a2b8c56d8a9f139e1ea4025898112fe30fc00e8c1317c62b9489285dd0bbe06941988817079a01c43df82bb19422b72012c001283a104404580250bb200043d4897f17c627ac58e8b0f137a0cc401440258bb2000433e87a91312311c4c08c4f0116120c4f58027004a00dc11b807f0fea29fa013c7a9131224d44c0897f09061e643cd85d7008a0384013404580022c7465c8be325ce2bc40d8816911b6024a01bc001163a1ea44bf8cb917c62604973937315e206c408681692246234c46d860708160da4398402580021ea44c08c4f17a2261c6108a97273e2fa41aa8323011236f45f780df0c62175c36c8025053e0cb2013c0010f361e643d48981189e312c0138045006e2c52045c00122d9020e1a780c8808b312c5f68c1317d2234c89285e300890206000833a80f30554771812880e31d443248f1308d22112037c00f1a0d012e000804a80c74cc4775404b95c60ebc0bc404780022c1c0078b36808719cc310867a806f176c01b40418bee1d147ed400d8a92152c1f183d10922003426e403d8be624443d4844f12fe4edc34e402b84320022011c1fb202213b4748401f88c604ca004c3170916056c00a400783d611a468e4001800e26fc0004007800213340118009000e00043e9801f052a25ba00fc01f000e216404887a912fe0004042801d052a0a5c13a8ab2803f000426685c9000e0004015801f15b500ae3e9802f12dd007e00380910f5225fc00080850fe200743ac8deb15be09ec559400d8bd60d62004c4110003001c00f81db003e001c01e800701221ea44bf8be3003e003438f80010c8617b460387d7078a1cf400480430616067c11a40098c861a1c39386bf0055000604887a912fe2f8c2e48adb153e273c2f68989126a26044668c4f0b9e172c004879b0b6216bc20484dd034a000460f80468013172c2e787a912fe2f8c6c485c915662b6c54f89cf0c0617b43eb8169180e262c40a8987129e2604627804115ba2164300857719ba20fc0d283031dba0eac00482f125ad010618583c50f52262449a897f17c6261c61086d10cfa20cc48a807b15124e0c2808b8518a6005456b83ed022645ac123403b877e186200fc00d003e318c03886430e3e054416784630eae1c0c6aa89e108a2415200fc00d0da2001c3e1801f186612f4078807300e213941e580d505fe3d64064804100760d340c0883301761f6c31689a503fe25045fe82230bae176c32f80790cb500ee03884e507360bfc25e83cb0da200ec05d87db0c5a26944d189ab114a227c45788150bb6474419185410309010600f84bd001a01c427283cb000e03c406a8f590192179c13c810b1c12162c2ca803b1756125201dc0710076139200fc00d00e21b4400387c3003e27bc5728b09158600ec3d28b111302312c627809111ee2abc2048fb707360c9406b87f90bae200200fc00d00e2001c00f83cb27560f341e789c71566024454d804b157600a631687a912fe2f8c4c3894f1302312c5c080290512123c02981fd0eb9007e00680710082007c04887a512fe262c5f1881500c60014785918f124630ec11b82631126188c01840638f4a2ae44c5881504b2271c4bf8be318760cc44de848e803f0104006807101221ea44c0897f189e22bc5f1804b154e2aec1cd801f1e15012e38f8751059e2112020c00d00e2001c559803b15ba1b443d2898112fe4b6c62788af17c6) (ReplayFast.packedGroup 6 0x13940068709001d0006000804c80db000403640a980020642053c0010849029600085fe81430004128409f8002489204dc001123d026600088dc812f00049b9409580024be2046c0010a21022e00092e6811300047cc407f80024d2a03dc001202901de00081b080df00044f5406b80022c52034c00102bd019e000814a80c70004556405f800229fa02ec00115c5014e0008b0e808f000458e404180022b4a018c00115e100a60008a9680370004560400f8c5a0bfc01083a71cd6252c4d189cb170235ac451918f03ea2812006c0010c5a03540a58c3309ca0bfc01083a71296268c5c088a3231e0a2404382bb1082223c007800d0f8e01a44e58997132243fc44f88ad21f2059c5a8400d8bbe0032007c0010296035427283a71866177c00687c700d2272c4cb80d103fa2504210400d8e2a12aa005c001001a2c1c005801d001e018a005c001001a2c1c2e68001001a2c1c9988b0900162a944ed802915d21e941688eeb0bbe3b5c4c0898b003617741be8707105a0a9439e8c4f102a2ae4592832b014e0b3c03c81eb2566033c09a402997ea304c0238001160e008402a8ab8803700045848b07160225fc5f189051302304c2ef882f13b6372c581800f0fae1f642ee8f250bf2029460e400d8002002c01884cd00da0004018801d0c5a0214266800b0f4e26044c3898b1896313c4a78815195e173458a80231aea1e6c00683ad037a132419183fb03f607d401482f2801b000426687a70c5a0074011898118962c546ba898b102a261c4a7882f119a313c00d839b1a4a13240fa800d0d260b74385820c806300040058031161e2a9c588804117ea00045878c1300422cdc55d85cd00aa003a018c0010016004c3d389811896304c6578031163a2abc01083a31586173403c80190916118c23881eb00a6086400a874f035a200c10440538002260458e802114aa2b0a018c0010f4e25fc5f18987129e26046098c4b0c5a00c4556802f0662177c21540318062019c3d3897f17c6261c4a788a30c5a2e04198826311260aec47d8289131620544c08c4f1896017402f83ad037a315c0fd8dc917ae0c8c38c805307fe3412033c7a712fe2f8c4c3894f114618b45c08331057620fc4c588151302313c625854f00ce0eac0fe920b1dba036c181811d1649019e3d3897f17c6261c4a788a30c5a2e0419882bb1302312c41c81a4802f00049d186ed002d00c603387a71302313c01881fb1c41019e3d38981182618b4625802f12fe2f8c4c3894f187e10ac1e7881680cb1c840ab4055805601e452a404193be4b8c57587a9130225fc6098be30bbe1774892816900821e6c3d48981189e177c60991250bba048440381f506461f14683404199722f8c3039404807300045878b8105122f3412f88f9162a4d2c01bc0b70a4500c63d3897f17c6261c4a788a31302516c3168c4b182600bc4c58815006e45841e7945d056e00c201bc62d1702228c2158087076605ba017c7150f8e0a8c32e40298d26225a011c0010051002e01182ad0015008e000800b010a007420d8022805325fc13a801a8047000400e801b00021e9c4bf84cd04ea150c0178af0802f000456093a300a9002e000800b002e2c740118ad50f4a26046258c13189e177c0148833074500a60008b1d161244944f78a9903f6468c035820d00a64a9a011c001002e2c740058483004620cc03740238002005c4f78b09163a002c009854f153207ec3d389811896304c89285df2346083446c80371d21005e0058023002e00a467340178002008c00b800b00261acc020815f007201bc32487510ada0116022878a80a31acc11580650fc612c40288014807300e43d4898112fe313c5f1804b00de19243a8800700c21c1c7718eeb04de05541cc86f280c303943a8864903ae0a840cf80a7091603ac3a780cc80972f141688833095901060008023046e005c0058013007e057c0258ad30f4a25fc5f18061106600043d2897f17c60cc44c0882f189608dc01f836b162a019c02083cd13ed019e38386b3045601943f184b10f1a0bdc00a40658616056c089847307b206740d7406180021acc57892e718de3f6c1e2822b10660c2c39e809f1d1e0d24112849f06c2439c830404b8002120c01c8af125ce339c4bf898910660c2c5f18935162a0cc463787d7078a1d143668e8f11fa0d84054403f800227ac56093a305fe0e6c7b88e071e1630ec0328465007e0fd4164851311260bcc02e806123a2421c1e040238002008c58393311dd60004583803782be009a011c0010016057c0118d07004f1c1c00786490ea21bfc37e82d70d623cfc28781268047000400b801300162a5c9cf87a71302312c6278023004e05dc8088799083a3ed4193402780021e9c4c58815130e30840028ac10026002c38380270096019c58a830b006d019e48a802a806f00043d3897f17c60cc44c08c4b273e2a5c4f5806700ee01ea011c0010f4e25fc5f183310cfa2bc497387d702d2008c0bb87970c5e00da011c0010016057c0028ac10f4e25fc4c08c4b131224d457892e70616008c569898b102a261c610939f152e27ac013807b09e20c8203dc7a712fe2f8c3eb83311302313c6258e2108f1008e0008be30fae1cf463783c5152e004c2a7848300f61c1c0bb80230f2e074446a407b80021ac43c5878d0a5a3bec17a862919ee)) (q (ReplayFast.packedGroup 6 0x18c11b803f000e190400b40158f5226040038641002a005c9f0800710661ea44bf8cb917c62604609802a802f337c10c80a2802b005c2ec8026801f001c00586411a620b9400a8047155e20cc1d78eeb0f521c1c4c082b30042003c5614015800e002c11b801500c6157c01f4015800e002c698864105ca0c3400a87a912fe2f8c016801f047100b63d4897f17c62604627804b002d00560038d310c820b943538c0319be08641418014805717649ce807b139e3b5c2f98c6f0e7a042415881931d8100462ab8985200d002e0058001001602540038655001600ac01a87a91302261c4bf8989129e2f8c65c89350bb201bc0448053005224142e489bd066200e402a806b00fe18d43768eb31dfa0f142f380108057002c000800b012a001c005802d0caa1ea44c0897f1312313c5f18cb9188e24d401a85d900de018c0298905137a0cc415d824b109a00e42b4802b00d61bb41e2830b23ea10b402f402b8f5226044bf8be31972262449a89bd0072172403c802a80732414018808b012e01dc8758e990fae175c33f80928057172452a802a806b1ea44c5881512fe2f8c4c08c4f18262a7c02e89cf15ba2cdc2ef8905075e0b444de83310bba098c416883d02760a940df8a4a805b08dc3d48981002e009c2e485d9007d009e02e80211565002e003800b00ce035425e80bb004e00142728069006a043c016806702ca1d543ab820b0b9a01e4401800c806b00e40334027817612f4033801909ca009c08780339c9e00b60be8003167a46ca013c069017612f4033909b004e05f4001828d0c6a2cdc2e689991322256c5f186df1d6612ec2f38494804f1afc38e8a43018a110c013401980ce00844d180a88017001c00580191622011c4f78aaf15324ddc1d78f651302261c4bf85df0b9a17746098c4f129e32e459b8707006a2bcc0168b172482233c0198ad508b212e49078263042a17d44038d0a8067110435e907f0aca07b40678d80805b011c59b870713de01a432a86d10c8605944168e0d0e7a0ed46398ad48033002c0028007005a00ec3d4898112fe304c5f1801f00660cc40248019120a26f4125884d0086011465c89e3159e2bb422c85f309dd010e22086bd008501264ef8aa705a22c2a021c905137a098c4af8043008b46cc55089d305a1010e32a8aa9166e177438387170526010a00fc069003d00ee0058005005a001c3d4806912fe2f8c00f803900a601ac05b80348073173401ac30b1c8a4b7c32282ab02460b9a00fc1650e7a1f5c3ec85e70bda0f1403c801f043d00b600386551536006c22289c715762a147b28981130e25fc2ef85dd189e264c4a78be3137a0ccc55e882d0c862d6469b4019952646cc545400b800e01a40058019155e2a8476b873d02ca3e3a00cc00b0f5226046278c13000e1afc016804700420ebc59b8ac30b9a1c1c14d811f018a12dc0ae80190a4218643a781ad01320332016c00b0f5225fc65c8be3046e001c016803500a6027c01880331872393c01f403580161ea44bf8be31302304c0348007004200d435f830b1c9e30b41e28b370b9a1c1c14d811f018a016a01bc0eb077d00d69bc821b089100b600587a912fe2f8c4c080070d7e1104521802d0067014c0458eb300d500b635f844114860084224830b214a110421887db078a0294201400b800e002c5578aa70f4a26044c3897f105e253c5f18905137a0cc4043825f10f223e400b8aa7120a08dc1858c6315523e3c31a8036802f018c54d844506f9002e003800b008e014c3d28981130e25fc62788af105e253c5f18905137a0cc4043888f002e014c11b830b18c601ac31a8038804f07ac35f86430e3a0114172811f16d2023c07588de8017001c35f80d30f522604609800b15860c2c59b85cd0e0e0a6c08f80c5043204441eb929a8017001c35f80692136034c013830b18c6002c221843b005a32642e6800e805b0c2c35f811f1e1e044417c807501d61992005c6bf06161ea44c08c132512047c062867b03da17340054027888a271c77582d10e0e2af406286430919003e0aa83fc801705742b2829b019e08640198d80800f002c03382ad000d0036185806500f2026489e80750012006423184710075001e034800b00ce079425e80d500e630cc009800d04f2043c00780bb005a268c609802101421f1c272817d0e0e17343248751006a009c0038060805b02ec087827900d212f40338d2918de3c2c39e83c509ca0c2c0168487166e06040ee8997093e0d2448d8dee805b1c1c17d8002801f18b401689a5134626ac6db8c13102a477c007855505760f343a582c522b100b64828169009a01242438b371396224c4ce81fd05e620541fd85dd00ad0036034800b00ce079406a800d00a2268c016405180e6019c609802101421394056817c805b002c034800d097a03540398067002602a427280ad0006121c0c0802d0bce17b459a8050805b1acc3ed87d7078a1cf4016849f057e0ea416c8070815b019c07080350e0e121c4198180806b1d4432489150dfa011479f80348153019c01083cb1e16230c86981c0801b002c03381e5097a035403980130a9e02ec006836b015a000c0be828d01522cdc4e58b2f171a37cc4cb899103ea36dc5f188a309c63aca056c0670b9a0152026c7130e2a241402485df0241003e89285dd0bbe0692006c0d500ce) (q (ReplayFast.packedGroup 4 0x20c00280d500ce00042e68067040a3f0c6e885250b22042c1a58473069a438c0c0804f19461572002c0910003000426680050b9a019a002c001099a001c00287590562113c00587a912fe32e41568c390061002e0038001000a027435386410eb213341758c030752003c2e4805d1a6233e41c08075028e08c401b40058002021400e84cd000a1ea42e684cd006201ac02985430c6a008a002c001010a00740038005001e026c029805f099a1ea40358635004614f402e898b102a26246238987129e2604627879b0ad206cc00d808d0736408469283c7064a0fec43b80cf05b6010425c82630c2a46e2002c001010a007426680070366042c005800f00d6014c00d8029073618d417f8f65004618fc29e80cf00ba164416d8004801f0ab4000400b8216000400e81b3010a13345fe87a91302313c156806d00d6006c31a839b05fe0c948c380cf00ba1644002cf35015500060028001000a12f406a8007001600642af84e4800b00140538005004a001c005830d1a62001403486a70c8217b43d4897f17c61f5c39e849d1dfe27e41584005801e001c0058641000a00443944005800a1904722801a8023001c005800f0022190472280051e42271c1688abc801f003c04a800f000e002c3538641002a017400b803d0061005e005800f002a) (ReplayFast.packedGroup 3 0x4003867d0102001406a8305069a0d3c39e87510eb21f8c0c081dd0192000c25e86fb07b23c0c2724007800e133400085cd0101001e000800501aa020c003800504f2043c05d84bd01aa019c004844700661392004c117000e001413c810f017612f406a8c3300ce000400980730a9e18b4004812d08b2177403e89550e7a0d340f281810b9a111c2ef84e501ee002c4d289a31282229448d8db7182600bc6858c7b048a04843cd8547100e0724421853080171f6c80283c500190026039801304f2043c25e80d500ce00042cd834d03ca060409c8059088e1394004817d1eea46ca004c5cd0011001e000800501aa))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268766 : (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) p2268766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h52 h58 h59 h61 h64 h90 h91 h105 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z868,(R Z3947 u90 90),Z868,Z868⟩,(R u1 Z1647 1),Z2396⟩,⟨⟨(R u7 Z295 7),Z3512,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1039,Z4031,Z1039,Z1039⟩,Z1798,Z2613⟩,⟨⟨Z501,Z3696,Z501,Z501⟩,⟨(R u57 Z1225 57),Z4147,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1958,(R Z2750 u125 125)⟩,⟨⟨(R Z682 u110 110),Z3859,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1459,Z2214,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3372,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,Z3969,Z925,Z925⟩,Z1699,(R u48 (R u46 Z2437 46) 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3563,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1073 6),(R Z4053 u90 90),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1833,(R Z2644 u123 123)⟩,⟨⟨(R Z551 u44 44),Z3724,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1286,(R u71 Z1999 71),(R u120 Z2782 120)⟩,⟨⟨(R u71 Z721 71),Z3881,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1485 32),(R Z2270 u112 112),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3415,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z962,Z3991,Z962,Z962⟩,Z1733,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z396 65),Z3614,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z4088,Z1110,Z1110⟩,Z1866,Z2687⟩,⟨⟨Z596,Z3778,Z596,Z596⟩,(R (R u91 Z1370 91) u123 123),(R u57 Z2074 57),Z2818⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3906,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R (R Z1530 u90 90) u96 96),(R (R (R Z2325 u105 105) u110 110) u125 125),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3446,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1001,Z4011,Z1001,Z1001⟩,Z1768,(R Z2566 u58 58)⟩,⟨⟨Z442,Z3645,Z442,Z442⟩,⟨(R u71 Z1150 71),Z4120,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1905,(R Z2722 u61 61)⟩,⟨⟨(R Z628 u69 69),Z3811,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1409 91),(R (R (R Z2166 u105 105) u110 110) u122 122),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z830 65),Z3928,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1578 91),(R u46 Z2346 46),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3327,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z884,Z3955,Z884,Z884⟩,(R u1 Z1655 1),Z2419⟩,⟨⟨(R u71 Z301 71),Z3519,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1048,Z4037,Z1048,Z1048⟩,Z1812,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z507,Z3703,Z507,Z507⟩,⟨(R Z1237 u27 27),Z4152,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u7 Z1971 7),Z2758⟩,⟨⟨(R u7 Z694 7),Z3863,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1466,(R Z2221 u123 123),(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3378,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z931,Z3975,Z931,Z931⟩,Z1707,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3569,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1079,(R Z4058 u90 90),Z1079,Z1079⟩,Z1837,Z2675⟩,⟨⟨Z557,Z3749,Z557,Z557⟩,(R Z1294 u58 58),(R u71 Z2004 71),Z2787⟩,⟨⟨(R u71 Z729 71),Z3885,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1490,(R Z2275 u112 112),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z162,Z3424,Z162,Z162⟩,⟨(R Z975 u52 52),Z3995,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1743,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z408 65),Z3618,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1120 7),Z4104,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1880,(R u120 Z2691 120)⟩,⟨⟨(R Z604 u5 5),Z3784,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R u91 Z1374 91) u123 123),(R u57 Z2081 57),Z2823⟩,⟨⟨(R u1 Z795 1),Z3912,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1537 32),(R u48 (R u46 Z2330 46) 48),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3483,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1005,Z4015,Z1005,Z1005⟩,Z1775,Z2573⟩,⟨⟨Z451,Z3654,Z451,Z451⟩,⟨(R u71 Z1156 71),Z4125,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u46 (R u6 Z1920 6) 46),Z2727⟩,⟨⟨(R u6 Z641 6),Z3823,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1427 u90 90) u96 96),Z2170,Z2846⟩,⟨⟨(R u65 Z837 65),Z3934,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1590 32),(R u48 Z2383 48),(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3335,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z897 u90 90),Z3959,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u65 Z1673 65),Z2424⟩,⟨⟨(R u71 Z309 71),Z3531,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1055 u69 69),Z4042,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1824 u44 44) u52 52),Z2624⟩,⟨⟨(R u91 Z516 91),Z3712,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u121 Z1260 121),Z4157,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1977 7),Z2762⟩,⟨⟨(R u7 Z701 7),Z3873,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1477 u125 125),Z2253,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3385,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z939 91),Z3979,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1718,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z370 1),Z3593,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),Z4078,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1847,(R u120 Z2679 120)⟩,⟨⟨Z569,Z3760,Z569,Z569⟩,(R u91 Z1351 91),(R u48 Z2022 48),(R u120 Z2792 120)⟩,⟨⟨Z739,Z3897,Z739,Z739⟩,(R u32 Z1496 32),(R u46 Z2283 46),Z3096⟩⟩,⟨⟨⟨Z188,Z3433,Z188,Z188⟩,⟨Z979,Z4001,Z979,Z979⟩,Z1748,(R u121 Z2532 121)⟩,⟨⟨Z424,Z3623,Z424,Z424⟩,⟨(R u7 Z1127 7),Z4110,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1886,Z2700⟩,⟨⟨Z612,Z3791,Z612,Z612⟩,(R u32 Z1388 32),(R u46 Z2122 46),(R u120 Z2833 120)⟩,⟨⟨(R u1 Z804 1),Z3918,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1549,(R u46 Z2335 46),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3495,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,Z4021,Z1022,Z1022⟩,Z1783,Z2586⟩,⟨⟨(R Z472 u90 90),Z3661,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u32 Z1174 32),Z4130,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u46 (R u6 Z1925 6) 46),Z2733⟩,⟨⟨(R u6 Z650 6),Z3833,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1440,(R Z2192 u44 44),Z2858⟩,⟨⟨Z849,Z3938,Z849,Z849⟩,(R u32 Z1608 32),(R u48 Z2387 48),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z3965,Z911,Z911⟩,(R u65 Z1685 65),(R Z2430 u112 112)⟩,⟨⟨(R u71 Z313 71),Z3548,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),Z4047,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1828,Z2636⟩,⟨⟨Z529,Z3718,Z529,Z529⟩,⟨Z1274,Z4165,Z1274,Z1274⟩,(R u71 Z1991 71),(R Z2777 u56 56)⟩,⟨⟨Z709,Z3877,Z709,Z709⟩,Z1481,Z2263,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3408,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,(R Z3983 u90 90),Z952,Z952⟩,Z1725,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z382 1),Z3609,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1100 70),Z4083,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1851,Z2683⟩,⟨⟨Z578,Z3764,Z578,Z578⟩,(R u91 Z1359 91),(R Z2059 u112 112),Z2797⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3902,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1516,(R Z2302 u61 61),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3439,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z988,Z4005,Z988,Z988⟩,Z1754,Z2560⟩,⟨⟨Z433,Z3635,Z433,Z433⟩,⟨(R u71 Z1142 71),Z4114,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1895,Z2707⟩,⟨⟨Z619,Z3805,Z619,Z619⟩,(R u32 Z1392 32),(R (R Z2141 u44 44) u58 58),(R u120 Z2837 120)⟩,⟨⟨Z814,Z3922,Z814,Z814⟩,(R u91 Z1572 91),(R u48 (R u46 Z2341 46) 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3505,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z4026,Z1032,Z1032⟩,Z1794,(R Z2592 u122 122)⟩,⟨⟨Z481,Z3670,Z481,Z481⟩,⟨(R u120 Z1202 120),Z4135,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1944 70),Z2742⟩,⟨⟨(R u70 Z664 70),Z3840,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1453 u61 61),(R Z2196 u59 59),(R u120 Z2891 120)⟩,⟨⟨Z858,Z3943,Z858,Z858⟩,(R (R u32 Z1612 32) u64 64),(R u48 Z2392 48),Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3322,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z872,(R Z3948 u90 90),Z872,Z872⟩,(R u1 Z1649 1),Z2398⟩,⟨⟨(R u7 Z296 7),Z3514,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1041,(R Z4032 u90 90),Z1041,Z1041⟩,Z1799,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u91 Z503 91),Z3697,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u57 Z1226 57),Z4148,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1965 7),(R Z2751 u125 125)⟩,⟨⟨Z686,Z3860,Z686,Z686⟩,Z1460,(R (R Z2217 u105 105) u123 123),(R u120 Z2899 120)⟩⟩,⟨⟨⟨Z35,Z3373,Z35,Z35⟩,⟨(R u91 Z926 91),Z3970,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1701,(R u48 (R u46 Z2439 46) 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3564,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),(R Z4054 u90 90),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1834,(R Z2645 u123 123)⟩,⟨⟨(R Z552 u44 44),Z3735,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1291 u58 58),(R u71 Z2000 71),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z723 71),Z3882,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,(R Z2271 u112 112),Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3417,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z963,Z3992,Z963,Z963⟩,Z1736,(R u121 Z2519 121)⟩,⟨⟨(R u65 Z399 65),Z3615,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1113 7),Z4089,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1869,Z2688⟩,⟨⟨Z599,Z3780,Z599,Z599⟩,(R (R u91 Z1371 91) u123 123),(R u57 Z2076 57),Z2819⟩,⟨⟨(R (R Z790 u96 96) u112 112),(R Z3907 u90 90),(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R (R Z1533 u90 90) u96 96),(R (R Z2326 u110 110) u125 125),Z3158⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3462,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1002,Z4012,Z1002,Z1002⟩,Z1769,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z443,Z3651,Z443,Z443⟩,⟨(R u71 Z1152 71),Z4121,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1912 6),(R Z2724 u61 61)⟩,⟨⟨Z633,Z3816,Z633,Z633⟩,(R u91 Z1410 91),(R (R Z2167 u105 105) u122 122),Z2843⟩,⟨⟨(R u65 Z832 65),Z3929,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u91 Z1579 91),(R u46 Z2348 46),Z3247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3328,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z892 u90 90),Z3956,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u1 Z1656 1),Z2420⟩,⟨⟨(R u71 Z302 71),Z3521,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1051 u69 69),Z4038,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u91 Z510 91),Z3707,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4153,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u7 Z1973 7),Z2759⟩,⟨⟨(R u7 Z695 7),Z3864,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,(R (R Z2222 u105 105) u123 123),(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3380,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z933 91),Z3976,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1710,Z2488⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3570,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),(R Z4060 u90 90),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1839,Z2676⟩,⟨⟨Z560,Z3756,Z560,Z560⟩,(R Z1295 u58 58),Z2005,Z2788⟩,⟨⟨(R u71 Z730 71),Z3886,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1492 32),Z2276,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨Z163,Z3425,Z163,Z163⟩,⟨(R Z976 u52 52),Z3996,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1744,(R u121 Z2528 121)⟩,⟨⟨(R u65 Z411 65),Z3619,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1122 7),Z4106,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1881,(R u120 Z2692 120)⟩,⟨⟨Z607,Z3786,Z607,Z607⟩,Z1375,(R u57 Z2083 57),Z2824⟩,⟨⟨(R u1 Z798 1),Z3915,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1538 32),(R u48 (R u46 Z2331 46) 48),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3486,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1013,(R Z4016 u90 90),Z1013,Z1013⟩,Z1777,Z2577⟩,⟨⟨Z454,Z3656,Z454,Z454⟩,⟨Z1158,Z4126,Z1158,Z1158⟩,(R u6 Z1921 6),Z2729⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3824,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1428,Z2181,Z2847⟩,⟨⟨Z840,Z3935,Z840,Z840⟩,(R u32 Z1593 32),(R u48 Z2384 48),(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z3960,Z898,Z898⟩,(R u65 Z1676 65),Z2425⟩,⟨⟨(R u71 Z310 71),Z3545,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z4043,Z1057,Z1057⟩,(R (R Z1825 u44 44) u52 52),Z2626⟩,⟨⟨(R u91 Z519 91),Z3713,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u121 Z1261 121),Z4159,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1978 7),Z2770⟩,⟨⟨(R u7 Z703 7),Z3874,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1478 u125 125),Z2257,(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3386,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z942 91),Z3980,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1721,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z373 1),Z3594,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z4079,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1848,(R u120 Z2680 120)⟩,⟨⟨Z574,Z3761,Z574,Z574⟩,(R u91 Z1353 91),(R Z2034 u56 56),(R u120 Z2793 120)⟩,⟨⟨(R u32 Z742 32),Z3898,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u32 Z1497 32),(R u46 Z2285 46),Z3097⟩⟩,⟨⟨⟨Z189,Z3434,Z189,Z189⟩,⟨Z981,Z4002,Z981,Z981⟩,Z1749,Z2537⟩,⟨⟨Z425,Z3629,Z425,Z425⟩,⟨(R u7 Z1129 7),Z4111,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1889,Z2701⟩,⟨⟨Z613,Z3792,Z613,Z613⟩,Z1389,(R u46 Z2124 46),(R u120 Z2834 120)⟩,⟨⟨(R u1 Z806 1),Z3919,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1550,(R u46 Z2337 46),Z3211⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3498,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z4022,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1784,(R Z2588 u122 122)⟩,⟨⟨(R Z473 u90 90),Z3663,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R Z1186 u56 56),Z4131,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u70 Z1935 70),Z2736⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3835,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1450 u61 61),(R (R Z2193 u44 44) u59 59),(R u120 Z2886 120)⟩,⟨⟨Z850,Z3940,Z850,Z850⟩,(R (R u32 Z1609 32) u64 64),(R u48 Z2388 48),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z919 u27 27),Z3966,(R Z919 u27 27),(R Z919 u27 27)⟩,(R Z1687 u105 105),(R Z2431 u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3550,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),(R Z4049 u90 90),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1829,Z2639⟩,⟨⟨Z532,Z3719,Z532,Z532⟩,⟨Z1275,Z4166,Z1275,Z1275⟩,(R u71 Z1993 71),(R Z2779 u56 56)⟩,⟨⟨(R u71 Z714 71),Z3878,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1482 32),Z2264,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3410,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z953,(R Z3984 u90 90),Z953,Z953⟩,Z1727,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z383 1),Z3610,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1102 70),Z4084,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1852,(R u120 Z2684 120)⟩,⟨⟨Z579,Z3773,Z579,Z579⟩,(R u91 Z1360 91),(R u57 Z2067 57),Z2804⟩,⟨⟨(R u32 Z751 32),Z3903,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1517,Z2317,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3441,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z998,Z4006,Z998,Z998⟩,Z1757,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z434,Z3641,Z434,Z434⟩,⟨(R u71 Z1144 71),Z4116,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1900 u69 69),Z2710⟩,⟨⟨Z622,Z3806,Z622,Z622⟩,(R u32 Z1393 32),Z2158,(R u120 Z2838 120)⟩,⟨⟨(R u65 Z821 65),Z3925,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1573 91),(R u48 (R u46 Z2342 46) 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3508,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z4027,Z1034,Z1034⟩,Z1795,(R Z2593 u122 122)⟩,⟨⟨(R Z495 u27 27),Z3682,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R Z1210 u96 96),Z4137,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1947 70),Z2745⟩,⟨⟨(R u70 Z667 70),Z3841,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1454 u61 61),Z2201,(R u120 Z2892 120)⟩,⟨⟨Z860,Z3944,Z860,Z860⟩,(R (R u32 Z1613 32) u64 64),Z2393,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3323,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z875,Z3951,Z875,Z875⟩,(R u1 Z1650 1),Z2399⟩,⟨⟨(R u7 Z297 7),Z3515,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1043,Z4034,Z1043,Z1043⟩,Z1800,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z504,Z3699,Z504,Z504⟩,⟨(R u57 Z1234 57),Z4150,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1967 7),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z688 7),Z3861,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1462,(R (R Z2219 u105 105) u123 123),(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3375,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z928,Z3973,Z928,Z928⟩,Z1704,(R u48 Z2444 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3566,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),(R Z4056 u90 90),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1835,(R Z2646 u123 123)⟩,⟨⟨(R Z553 u44 44),Z3742,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1292 u58 58),(R u71 Z2002 71),Z2784⟩,⟨⟨(R u71 Z726 71),Z3883,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,(R Z2272 u112 112),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3418,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z972,Z3993,Z972,Z972⟩,Z1741,(R u121 Z2522 121)⟩,⟨⟨(R u65 Z402 65),Z3616,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1116 7),Z4102,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1874 u5 5),Z2689⟩,⟨⟨(R Z601 u5 5),Z3782,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u91 Z1372 91) u123 123),(R u57 Z2078 57),Z2820⟩,⟨⟨(R (R Z791 u96 96) u112 112),(R Z3908 u90 90),(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1534,(R (R (R Z2327 u105 105) u110 110) u125 125),(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3467,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1003,Z4013,Z1003,Z1003⟩,Z1772,Z2568⟩,⟨⟨Z446,Z3652,Z446,Z446⟩,⟨(R u71 Z1153 71),Z4122,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u46 (R u6 Z1914 6) 46),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z635 6),Z3817,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1411 91),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2844⟩,⟨⟨(R u65 Z834 65),Z3930,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1584 u96 96),(R u46 Z2354 46),Z3257⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3331,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z895 u90 90),Z3957,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1661,Z2421⟩,⟨⟨(R u71 Z303 71),Z3522,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1053 u69 69),Z4039,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1821 u44 44),(R Z2620 u59 59)⟩,⟨⟨(R u91 Z512 91),Z3708,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4155,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u7 Z1974 7),Z2760⟩,⟨⟨(R u7 Z697 7),Z3866,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1471,Z2251,(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3382,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z935 91),Z3977,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1715,(R u57 Z2490 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3589,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),(R Z4061 u90 90),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1841,Z2677⟩,⟨⟨Z563,Z3758,Z563,Z563⟩,(R u91 Z1349 91),Z2011,(R u120 Z2790 120)⟩,⟨⟨(R u71 Z732 71),Z3895,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1493 32),(R u46 Z2280 46),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨Z164,Z3427,Z164,Z164⟩,⟨(R Z977 u52 52),Z3997,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1745,(R u121 Z2529 121)⟩,⟨⟨(R Z417 u105 105),Z3620,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1124 7),Z4107,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1883,Z2693⟩,⟨⟨Z609,Z3787,Z609,Z609⟩,(R u32 Z1386 32),Z2086,(R Z2829 u56 56)⟩,⟨⟨(R u1 Z800 1),Z3916,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1543 32),(R u48 (R u46 Z2332 46) 48),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3488,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1017,Z4018,Z1017,Z1017⟩,Z1778,Z2579⟩,⟨⟨Z460,Z3658,Z460,Z460⟩,⟨Z1163,Z4127,Z1163,Z1163⟩,(R u46 (R u6 Z1923 6) 46),Z2730⟩,⟨⟨(R u6 Z644 6),Z3825,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1433,Z2185,Z2849⟩,⟨⟨Z845,Z3936,Z845,Z845⟩,(R u32 Z1595 32),(R u48 Z2385 48),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,Z3961,Z902,Z902⟩,(R u65 Z1679 65),Z2427⟩,⟨⟨(R u71 Z311 71),Z3546,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z4045,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1826,Z2630⟩,⟨⟨Z522,Z3715,Z522,Z522⟩,⟨Z1271,Z4160,Z1271,Z1271⟩,Z1979,Z2771⟩,⟨⟨(R u7 Z704 7),Z3875,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1479 u125 125),Z2258,(R u120 Z2911 120)⟩⟩,⟨⟨⟨Z88,Z3388,Z88,Z88⟩,⟨Z947,Z3981,Z947,Z947⟩,Z1722,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z377 1),Z3596,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1097 70),Z4080,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1849,Z2681⟩,⟨⟨Z575,Z3762,Z575,Z575⟩,(R u91 Z1354 91),(R u120 Z2043 120),(R u120 Z2794 120)⟩,⟨⟨(R u32 Z745 32),Z3900,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1499,Z2289,Z3098⟩⟩,⟨⟨⟨Z190,Z3436,Z190,Z190⟩,⟨Z982,Z4003,Z982,Z982⟩,Z1751,Z2541⟩,⟨⟨Z427,Z3632,Z427,Z427⟩,⟨(R u7 Z1130 7),Z4112,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1890,Z2703⟩,⟨⟨Z616,Z3801,Z616,Z616⟩,Z1390,Z2126,(R u120 Z2835 120)⟩,⟨⟨(R u1 Z809 1),Z3920,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1560 u27 27),(R u46 Z2339 46),Z3231⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3500,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),Z4023,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1786,(R Z2589 u122 122)⟩,⟨⟨Z474,Z3665,Z474,Z474⟩,⟨(R u120 Z1193 120),Z4133,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u70 Z1938 70),Z2738⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3837,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R Z1451 u61 61),(R (R Z2194 u44 44) u59 59),(R u120 Z2887 120)⟩,⟨⟨Z854,Z3941,Z854,Z854⟩,(R (R u32 Z1610 32) u64 64),(R u48 Z2389 48),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3353,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z923 u27 27),Z3967,(R Z923 u27 27),(R Z923 u27 27)⟩,Z1693,(R Z2432 u112 112)⟩,⟨⟨Z315,Z3555,Z315,Z315⟩,⟨(R u6 Z1069 6),(R Z4051 u90 90),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1830,(R Z2641 u123 123)⟩,⟨⟨(R Z549 u44 44),Z3721,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1277,Z4167,Z1277,Z1277⟩,(R u71 Z1994 71),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z717 71),Z3879,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1483 32),Z2265,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3412,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z954,Z3987,Z954,Z954⟩,Z1730,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z386 1),Z3611,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1103 70),Z4085,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1860,(R u120 Z2685 120)⟩,⟨⟨Z580,Z3775,Z580,Z580⟩,(R u91 Z1362 91),(R u57 Z2070 57),Z2806⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3904,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R (R Z1528 u90 90) u96 96),(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3443,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z999,Z4009,Z999,Z999⟩,Z1760,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z437,Z3642,Z437,Z437⟩,⟨(R u71 Z1146 71),Z4117,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1901 u69 69),Z2713⟩,⟨⟨Z625,Z3809,Z625,Z625⟩,(R u32 Z1394 32),(R (R (R Z2164 u105 105) u110 110) u122 122),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z824 65),Z3926,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1575,(R u48 (R u46 Z2343 46) 48),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3509,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1035,Z4029,Z1035,Z1035⟩,Z1796,Z2594⟩,⟨⟨(R Z499 u27 27),Z3689,(R Z499 u27 27),(R Z499 u27 27)⟩,⟨Z1216,Z4138,Z1216,Z1216⟩,(R u70 Z1950 70),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3854,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1456,Z2203,(R u120 Z2893 120)⟩,⟨⟨Z863,Z3945,Z863,Z863⟩,Z1640,Z2394,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3325,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z878,Z3952,Z878,Z878⟩,(R u1 Z1653 1),Z2401⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3517,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,Z4036,Z1045,Z1045⟩,Z1803,(R Z2617 u52 52)⟩,⟨⟨(R u91 Z506 91),Z3701,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u57 Z1235 57),Z4151,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1968 7),Z2753⟩,⟨⟨(R u7 Z691 7),Z3862,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1465,(R (R Z2220 u105 105) u123 123),(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3376,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z929 91),Z3974,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1705,(R u48 (R u46 Z2450 46) 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3568,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),(R Z4057 u90 90),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1836,(R u120 Z2674 120)⟩,⟨⟨Z556,Z3746,Z556,Z556⟩,(R Z1293 u58 58),(R u71 Z2003 71),Z2785⟩,⟨⟨(R u71 Z727 71),Z3884,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1488,(R Z2274 u112 112),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z161,Z3422,Z161,Z161⟩,⟨(R Z973 u52 52),Z3994,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1742,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z405 65),Z3617,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z4103,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1876 u5 5),(R u120 Z2690 120)⟩,⟨⟨(R Z602 u5 5),Z3783,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2080 57),Z2821⟩,⟨⟨Z792,Z3911,Z792,Z792⟩,(R u32 Z1536 32),(R (R Z2328 u105 105) u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3477,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,Z4014,Z1004,Z1004⟩,Z1774,Z2570⟩,⟨⟨Z448,Z3653,Z448,Z448⟩,⟨(R u71 Z1155 71),Z4123,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1915 6),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z638 6),Z3820,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1421,(R (R Z2169 u110 110) u122 122),Z2845⟩,⟨⟨(R u65 Z835 65),Z3933,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1589 32),Z2382,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3333,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z896 u90 90),Z3958,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u65 Z1670 65),Z2422⟩,⟨⟨(R u71 Z308 71),Z3524,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1054 u69 69),Z4041,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1823 u44 44) u52 52),Z2623⟩,⟨⟨Z513,Z3710,Z513,Z513⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4156,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u7 Z1976 7),Z2761⟩,⟨⟨(R u7 Z700 7),Z3868,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1476 u125 125),Z2252,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3384,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z937,Z3978,Z937,Z937⟩,Z1716,(R u57 Z2493 57)⟩,⟨⟨Z368,Z3591,Z368,Z368⟩,⟨(R u70 Z1091 70),(R Z4062 u90 90),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1846,(R u120 Z2678 120)⟩,⟨⟨Z568,Z3759,Z568,Z568⟩,(R u91 Z1350 91),(R u48 Z2016 48),(R u120 Z2791 120)⟩,⟨⟨Z735,Z3896,Z735,Z735⟩,(R u32 Z1494 32),(R u46 Z2281 46),Z3095⟩⟩,⟨⟨⟨Z187,Z3432,Z187,Z187⟩,⟨Z978,Z3998,Z978,Z978⟩,Z1746,(R u121 Z2531 121)⟩,⟨⟨Z421,Z3621,Z421,Z421⟩,⟨(R u7 Z1126 7),Z4108,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1884,Z2697⟩,⟨⟨Z610,Z3789,Z610,Z610⟩,(R u32 Z1387 32),Z2117,(R Z2830 u56 56)⟩,⟨⟨(R u1 Z802 1),Z3917,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1544 32),(R u48 (R u46 Z2333 46) 48),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3491,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1019,Z4020,Z1019,Z1019⟩,Z1780,Z2583⟩,⟨⟨(R Z468 u90 90),Z3660,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u32 Z1168 32),Z4129,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1924 6),Z2732⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3830,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1436,(R (R Z2191 u44 44) u59 59),Z2850⟩,⟨⟨Z847,Z3937,Z847,Z847⟩,(R u32 Z1601 32),(R u48 Z2386 48),Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3341,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,Z3962,Z905,Z905⟩,(R u65 Z1682 65),(R Z2429 u112 112)⟩,⟨⟨(R u71 Z312 71),Z3547,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z4046,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1827,Z2633⟩,⟨⟨Z527,Z3716,Z527,Z527⟩,⟨Z1272,Z4161,Z1272,Z1272⟩,(R u71 Z1988 71),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z706 7),Z3876,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1480 u125 125),Z2259,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3390,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z3982,Z951,Z951⟩,Z1724,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z379 1),Z3606,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1099 70),Z4081,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1850,Z2682⟩,⟨⟨Z577,Z3763,Z577,Z577⟩,(R u91 Z1356 91),(R u120 Z2049 120),Z2796⟩,⟨⟨(R u48 Z746 48),Z3901,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1500,Z2294,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3437,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z986,Z4004,Z986,Z986⟩,Z1752,Z2548⟩,⟨⟨Z431,Z3633,Z431,Z431⟩,⟨(R u71 Z1139 71),Z4113,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1892,Z2704⟩,⟨⟨Z618,Z3803,Z618,Z618⟩,Z1391,(R u46 Z2135 46),(R u120 Z2836 120)⟩,⟨⟨(R u1 Z811 1),Z3921,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u91 Z1571 91),(R u48 (R u46 Z2340 46) 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3501,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1028 u5 5),Z4025,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1789,(R Z2591 u122 122)⟩,⟨⟨Z478,Z3668,Z478,Z478⟩,⟨(R u120 Z1196 120),Z4134,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u70 Z1941 70),Z2739⟩,⟨⟨(R u70 Z661 70),Z3839,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1452 u61 61),(R (R Z2195 u44 44) u59 59),(R u120 Z2890 120)⟩,⟨⟨Z856,Z3942,Z856,Z856⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2390 48),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3359,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z924 u27 27),Z3968,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1696,(R Z2433 u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3559,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1071 6),(R Z4052 u90 90),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1832,(R Z2642 u123 123)⟩,⟨⟨(R Z550 u44 44),Z3722,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1280,(R u71 Z1997 71),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z720 71),Z3880,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1484 32),Z2269,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3413,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z957,Z3988,Z957,Z957⟩,Z1731,Z2511⟩,⟨⟨Z391,Z3613,Z391,Z391⟩,⟨Z1105,Z4087,Z1105,Z1105⟩,Z1864,(R u120 Z2686 120)⟩,⟨⟨Z590,Z3776,Z590,Z590⟩,(R u91 Z1365 91),(R u57 Z2072 57),Z2817⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3905,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R (R Z1529 u90 90) u96 96),(R (R Z2324 u105 105) u110 110),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3445,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1000,Z4010,Z1000,Z1000⟩,Z1763,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z440,Z3644,Z440,Z440⟩,⟨(R u71 Z1148 71),Z4118,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1902 u69 69),(R Z2721 u61 61)⟩,⟨⟨(R Z627 u69 69),Z3810,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,(R (R Z2165 u105 105) u110 110),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z826 65),Z3927,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1576,(R u48 (R u46 Z2345 46) 48),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3510,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1037,Z4030,Z1037,Z1037⟩,Z1797,Z2606⟩,⟨⟨(R Z500 u27 27),Z3690,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u57 Z1223 57),Z4139,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1952 u110 110),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3858,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1457,Z2205,(R u120 Z2894 120)⟩,⟨⟨Z866,Z3946,Z866,Z866⟩,(R u1 Z1644 1),Z2395,Z3320⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
