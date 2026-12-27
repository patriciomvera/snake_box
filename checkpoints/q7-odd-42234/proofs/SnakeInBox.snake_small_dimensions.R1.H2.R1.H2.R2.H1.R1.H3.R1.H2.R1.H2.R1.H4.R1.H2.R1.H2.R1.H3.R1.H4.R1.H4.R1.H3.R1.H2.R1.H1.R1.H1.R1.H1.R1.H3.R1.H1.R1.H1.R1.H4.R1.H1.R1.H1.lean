import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2462742 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 116561655005256) (lf 286739) (lf 286739)) (lf 11879694508) (lf 16040714443) (lf 2039929)) (node (lf 47832447049751) (lf 4094124077) (lf 1558296054712582170) (lf 3227925)) (node (lf 14832345243) (lf 5033746499) (lf 6913040483) (lf 3424597)) (node (lf 56628540203047) (lf 128107132035271) (lf 130857723322538) (lf 3408255))) (node (node (node (lf 1679533) (lf 125358687682646) (lf 1679533) (lf 1679533)) (lf 1387137825643986964) (lf 1794263) (lf 1711436585126035516)) (node (lf 13745439023113) (lf 103916399665309) (lf 68725718556701) (lf 3227941)) (node (lf 6375596055) (lf 55530505183301) (lf 1603336999258325028) (lf 3514795)) (node (lf 129204227498147) (lf 12175328513094859710530) (lf 68726792429613) (lf 138548666662936))) (node (node (node (lf 10403094675) (lf 139653278580836) (lf 10403094675) (lf 10403094675)) (lf 11437260579116744491030) (lf 52232641372183) (lf 17114833145)) (node (lf 7969822190145161560200) (lf 4228309039) (lf 139103053717661) (lf 3408183)) (node (lf 1297054836638056472) (lf 1630279) (lf 1612345298024710182) (lf 3285391)) (node (lf 7315267629) (lf 7315497035) (lf 8523735147) (lf 102266661453876))) (node (node (lf 117110136283283) (lf 94902964506261946789871642) (lf 14564368585) (lf 3547567)) (node (lf 837756402579759250) (lf 140200551833759) (lf 14967038159) (lf 3490115)) (node (lf 11476983971) (lf 127007486173379) (lf 128108541542600) (lf 3424633)) (node (lf 3154468903) (lf 8707854109071898132676) (lf 140203773485231) (lf 125356540198966)))) (node (node (node (node (lf 1597587) (lf 128656283091016) (lf 1597587) (lf 1597587)) (lf 3959857203) (lf 8781650092566125297862) (lf 3080313)) (node (lf 100615582834835) (lf 68723570860085) (lf 121510733373595) (lf 3277079)) (node (lf 14832345237) (lf 13624713411) (lf 7181492323) (lf 3424599)) (node (lf 127005338427555) (lf 128106595131529) (lf 7315742821) (lf 1245208))) (node (node (node (lf 647215) (lf 138552827412566) (lf 647215) (lf 647215)) (lf 103916265447573) (lf 1794195) (lf 2089087)) (node (lf 88520954929289) (lf 139100905971885) (lf 14832853197) (lf 3227943)) (node (lf 10805829783) (lf 112713432342723) (lf 128108474179749) (lf 3457381)) (node (lf 129205167055019) (lf 120410282221763) (lf 130307900350637) (lf 1523770))) (node (node (node (lf 1269907) (lf 139653412798566) (lf 1269907) (lf 1269907)) (lf 104465954168982) (lf 1540282755446259734) (lf 17047716088)) (node (lf 50031738740763) (lf 8523341855) (lf 69825364451415) (lf 3391803)) (node (lf 88521290514584) (lf 56630151028807) (lf 131407277777063) (lf 3441009)) (node (lf 11611234469) (lf 6241755205) (lf 7449927759) (lf 119858847760436))) (node (node (lf 117110136348821) (lf 11584834533905444192282) (lf 119311307448473) (lf 3195149)) (node (lf 1946378261) (lf 1144019321196232862) (lf 17114587295) (lf 3342663)) (node (lf 55528894341157) (lf 1035945575462789314) (lf 59930565173291) (lf 3539321)) (node (lf 7449468967) (lf 7449747535) (lf 1144045712696983726) (lf 138550679928886)))) (node (node (node (node (lf 1245321) (lf 119860995244116) (lf 1245321) (lf 1245321)) (lf 3691405347) (lf 14027448525) (lf 16711884985)) (node (lf 118209782145171) (lf 4094074909) (lf 999920078253801626) (lf 3244315)) (node (lf 2214846491) (lf 1663171) (lf 7181459491) (lf 3391835)) (node (lf 126455515504802) (lf 8560262138234951729288) (lf 68726792478821) (lf 109961363914776))) (node (node (node (lf 1695919) (lf 128657491050586) (lf 1695919) (lf 1695919)) (lf 101167217803412) (lf 186923151433748) (lf 210015244501054)) (node (lf 88520954912905) (lf 1135011022429913244) (lf 139103053766861) (lf 3244331)) (node (lf 14966579355) (lf 125907840344261) (lf 127558718357668) (lf 3424615)) (node (lf 1053944579064430763) (lf 129206509461699) (lf 139104127590573) (lf 1785946))) (node (node (node (lf 46732801122323) (lf 138555109113976) (lf 46732801122323) (lf 46732801122323)) (lf 136901614297269) (lf 14430036119) (lf 3219847)) (node (lf 102815008792731) (lf 69823216672799) (lf 69825364418639) (lf 3162431)) (node (lf 3422855203) (lf 12027664488512367419458) (lf 127558852591782) (lf 3391859)) (node (lf 15906218149) (lf 13758980293) (lf 69826438324327) (lf 136351522422836))) (node (node (lf 954862087519248530) (lf 105015911211163) (lf 16711884953) (lf 3326221)) (node (lf 4093911069) (lf 175926021685296) (lf 140202699579551) (lf 3244363)) (node (lf 125905692565667) (lf 1477224663142154308) (lf 13355938164705535279146) (lf 3391869)) (node (lf 12819226795) (lf 6375989319) (lf 7449976881) (lf 117660227125306)))) (node (node (node (node (lf 630829) (lf 136353669906516) (lf 630829) (lf 630829)) (lf 1482805) (lf 1761493) (lf 68726792364093)) (node (lf 963870386017198226) (lf 68723570810925) (lf 51133398294557) (lf 3244321)) (node (lf 2080595991) (lf 46734412128323) (lf 55531981545509) (lf 3162463)) (node (lf 10994520702001000833058) (lf 58829979623499) (lf 7315693613) (lf 125354526933016))) (node (node (node (lf 1812111379) (lf 126459138850916) (lf 1812111379) (lf 1812111379)) (lf 1396149973036711974) (lf 14832803989) (lf 17114718431)) (node (lf 101715631349897) (lf 4228341815) (lf 14832803997) (lf 3391797)) (node (lf 8191210140627843104918) (lf 1026932878649893058) (lf 61029808365607) (lf 3441003)) (node (lf 4094009387) (lf 1053955576194228418) (lf 1135037413930401964) (lf 2031736))) (node (node (lf 46732801187861) (lf 136351858475188) (lf 16711885015) (lf 3416479)) (node (lf 102815008776339) (lf 140200551866551) (lf 14967070935) (lf 3522881)) (node (lf 6644097059) (lf 127007083520195) (lf 128108608659657) (lf 3539315)) (node (lf 3288719403) (lf 15906513101) (lf 140203773485287) (lf 109963377180726))) (node (node (lf 30238650343447) (lf 103366643761306) (lf 52233044189259) (lf 3260687)) (node (lf 6241624093) (lf 175925887369248) (lf 14832836769) (lf 3244369)) (node (lf 125355869642914) (lf 114912455614661) (lf 131407546245291) (lf 3506557)) (node (lf 16040583343) (lf 14027448519) (lf 202317522141232) (lf 128655343566906))))) (node (node (node (node (node (lf 548883) (lf 117661166649416) (lf 548883) (lf 548883)) (lf 1450158) (lf 14966972615) (lf 3080313)) (node (lf 10256632915856673923090) (lf 4094124061) (lf 1558297154224209946) (lf 3277077)) (node (lf 10805813397) (lf 6644392003) (lf 7181475939) (lf 3490133)) (node (lf 1324087980348203042) (lf 128107668906183) (lf 129758144315562) (lf 3441023))) (node (node (node (lf 13691617436) (lf 126458199326806) (lf 13691617436) (lf 13691617436)) (lf 11363464594523139899412) (lf 1761475) (lf 16980484317)) (node (lf 1261025489527685140) (lf 139100906021045) (lf 12839352759550854397980) (lf 3309861)) (node (lf 6375858207) (lf 55531042054213) (lf 1603340847750348836) (lf 3375461)) (node (lf 129205167038635) (lf 12175328519692063703115) (lf 110016824868412175078228012) (lf 139648178307096))) (node (node (node (lf 1220755) (lf 128658296356966) (lf 1220755) (lf 1220755)) (lf 105015777091751) (lf 188022797295686) (lf 2089213)) (node (lf 1269787) (lf 4228309023) (lf 9298154428528259072156) (lf 3424567)) (node (lf 10805829789) (lf 47833655337027) (lf 1612349146650951718) (lf 3342703)) (node (lf 4094009381) (lf 5436448837) (lf 7449960527) (lf 109963242962996))) (node (node (lf 99516339658901) (lf 11584834534455804051498) (lf 16711885013) (lf 3383707)) (node (lf 981871590655615122) (lf 860289795624386718) (lf 17114587351) (lf 3227973)) (node (lf 93469629776035) (lf 127008023044291) (lf 136355080093896) (lf 3449251)) (node (lf 4228243499) (lf 1695823) (lf 140203773452495) (lf 126456051843126)))) (node (node (node (node (lf 1597603) (lf 138551887888456) (lf 1597603) (lf 1597603)) (lf 3557187619) (lf 1712209) (lf 3080313)) (node (lf 100615985504407) (lf 68723570860077) (lf 14967070923) (lf 3490073)) (node (lf 14832607389) (lf 1614019) (lf 6913024067) (lf 3473751)) (node (lf 127005875298467) (lf 8560262142083443769540) (lf 8389501035) (lf 98966247473176))) (node (node (node (lf 148439304618014) (lf 139652339056726) (lf 148439304618014) (lf 148439304618014)) (lf 101716973625493) (lf 981902380739608722) (lf 69826438225983)) (node (lf 101715631349911) (lf 139100905971869) (lf 16980353243) (lf 3309863)) (node (lf 12819112095) (lf 125907571876035) (lf 130307497435301) (lf 3506533)) (node (lf 129205167022243) (lf 129206375243971) (lf 139104127639757) (lf 1638472))) (node (node (node (lf 1220629) (lf 136355146301546) (lf 1220629) (lf 1220629)) (lf 101167352037526) (lf 1540282755446259734) (lf 3162371)) (node (lf 10404224882845128286226) (lf 69823216705591) (lf 52232909938719) (lf 3440955)) (node (lf 1335331) (lf 56630687899719) (lf 128108608413863) (lf 3457393)) (node (lf 12684992683) (lf 7315497029) (lf 7449927727) (lf 125356405981236))) (node (node (lf 810733705035423890) (lf 105016045559979) (lf 136903762026649) (lf 3244301)) (node (lf 4093878299) (lf 1144019320927797406) (lf 140202699612367) (lf 3457353)) (node (lf 1315079681447600162) (lf 1035945575865442498) (lf 61030076801067) (lf 3187075)) (node (lf 7449600047) (lf 5302214727) (lf 1076488969238724782) (lf 139650191573046)))) (node (node (node (node (lf 1638537) (lf 125358553464916) (lf 1638537) (lf 1638537)) (lf 3691405331) (lf 14027448521) (lf 136904835801273)) (node (lf 118209782210711) (lf 8389107765) (lf 1810525) (lf 3277083)) (node (lf 2214846487) (lf 1613893) (lf 1876069) (lf 3195229)) (node (lf 126456052375714) (lf 8560262142083443769480) (lf 59930565189709) (lf 116558433779736))) (node (node (node (lf 13825851550) (lf 136354072559706) (lf 13825851550) (lf 13825851550)) (lf 103366241058964) (lf 186922681532436) (lf 1720444884026638398)) (node (lf 101715631349909) (lf 1135011022429847708) (lf 139103053766813) (lf 3260715)) (node (lf 12819095703) (lf 125908377215173) (lf 129757741613220) (lf 3457383)) (node (lf 1417261) (lf 129207314800843) (lf 1135037413930598604) (lf 1867876))) (node (node (node (lf 29139004497941) (lf 139654620758136) (lf 29139004497941) (lf 29139004497941)) (lf 136901614297241) (lf 122609976533143) (lf 3227907)) (node (lf 120407194837147) (lf 96114251522628260181950494) (lf 69825364418591) (lf 3350935)) (node (lf 6644080675) (lf 12027736546106405347394) (lf 1071984270166769830) (lf 3424627)) (node (lf 15906349229) (lf 14832738507) (lf 61030076833871) (lf 138550545711156))) (node (node (lf 1237015) (lf 104466222637226) (lf 136903761928345) (lf 3162383)) (node (lf 6241394717) (lf 175926021685280) (lf 9371950412022486253726) (lf 3342667)) (node (lf 125906229436579) (lf 1477220814650114056) (lf 13355929156955920744490) (lf 3416479)) (node (lf 16040452267) (lf 7449731143) (lf 202317522370640) (lf 119859250413626)))) (node (node (node (node (lf 147339658756124) (lf 138552693194836) (lf 147339658756124) (lf 147339658756124)) (lf 29140480991253) (lf 1794261) (lf 208915598770268)) (node (lf 963870386419851410) (lf 68723570810909) (lf 68725718605901) (lf 3277089)) (node (lf 4228112411) (lf 55530505150531) (lf 59930162274341) (lf 3211615)) (node (lf 10994736874783114616866) (lf 58829979639883) (lf 8389501005) (lf 126454038577176))) (node (node (node (lf 3422724115) (lf 128658162139236) (lf 3422724115) (lf 3422724115)) (lf 1396149973036711958) (lf 14295802005) (lf 17114718399)) (node (lf 7969714099905612644488) (lf 4228341807) (lf 16980353229) (lf 3424565)) (node (lf 1318945) (lf 1026937276696404162) (lf 56631493189671) (lf 3457387)) (node (lf 7315234859) (lf 1053962173398212802) (lf 1135037413527748780) (lf 2064508))) (node (node (lf 10182836931263069331474) (lf 136351858475160) (lf 136903762043081) (lf 3449251)) (node (lf 120407194820755) (lf 140200551866543) (lf 14967070927) (lf 3547567)) (node (lf 6644129827) (lf 118211393167559) (lf 136904835915977) (lf 3252619)) (node (lf 3288719399) (lf 14832738501) (lf 131407411994831) (lf 116560447045686))) (node (node (lf 47830836387863) (lf 104466155389082) (lf 52233044189211) (lf 3293455)) (node (lf 10805813403) (lf 1597507) (lf 1810641) (lf 3342673)) (node (lf 125356406571173) (lf 119310502125765) (lf 130307900137643) (lf 3539325)) (node (lf 8781505959783715651750) (lf 16040730831) (lf 202317387923504) (lf 136351925076026))))) (node (node (node (node (node (lf 141841429446674) (lf 125357748158536) (lf 141841429446674) (lf 141841429446674)) (lf 1450156) (lf 16040714439) (lf 3080313)) (node (lf 10256777031044749778962) (lf 8389107771) (lf 14832853195) (lf 3211543)) (node (lf 12684894365) (lf 11880144576919061954627) (lf 6778806339) (lf 3359063)) (node (lf 1324114368627269666) (lf 128107132035269) (lf 130857655943338) (lf 3473791))) (node (node (node (lf 385055) (lf 128657222615126) (lf 385055) (lf 385055)) (lf 1387141674136010772) (lf 1761427) (lf 16980484285)) (node (lf 88520954929301) (lf 139100906021037) (lf 12839492372788972978204) (lf 3162407)) (node (lf 86441664369572614550798358) (lf 55531042086981) (lf 130307766132933) (lf 3391845)) (node (lf 102816082649251) (lf 120410416455883) (lf 139104127639781) (lf 1474612))) (node (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (lf 105015642742935) (lf 188022797295638) (lf 2089209)) (node (lf 50031738724379) (lf 8523341879) (lf 1826911) (lf 3506487)) (node (lf 10805829785) (lf 56629748359235) (lf 13208364209366475784230) (lf 3375473)) (node (lf 7315234853) (lf 6241787981) (lf 7449960495) (lf 116560312827956))) (node (node (lf 117108525703317) (lf 11584834534455804051482) (lf 14564368537) (lf 3211529)) (node (lf 1286173) (lf 1144019321196298414) (lf 14967038111) (lf 3211591)) (node (lf 1351717) (lf 127008023109831) (lf 136355080077512) (lf 3473785)) (node (lf 7449468971) (lf 5436465223) (lf 140203773452463) (lf 128655075131446)))) (node (node (node (node (lf 13020446866) (lf 139651399532616) (lf 13020446866) (lf 13020446866)) (lf 3557187603) (lf 5436448841) (lf 16712016089)) (node (lf 118208171548823) (lf 68723570860061) (lf 14967070875) (lf 3162395)) (node (lf 8117414157133615939732) (lf 13624729795) (lf 6913024035) (lf 3490135)) (node (lf 127005875364007) (lf 7969930299079227113608) (lf 7315742797) (lf 100065759117336))) (node (node (node (lf 1433759) (lf 125358956118106) (lf 1433759) (lf 1433759)) (lf 103366442524836) (lf 1744981) (lf 210015244632158)) (node (lf 101715094462601) (lf 851282596235411612) (lf 14832853149) (lf 3162411)) (node (lf 10671579287) (lf 125908377182403) (lf 129757943210180) (lf 3359079)) (node (lf 837765199746654370) (lf 129207314784459) (lf 139104127639725) (lf 1736788))) (node (node (node (lf 29138736029715) (lf 138554169589866) (lf 29138736029715) (lf 29138736029715)) (lf 104465886920854) (lf 14564384919) (lf 3187075)) (node (lf 10404368998033204142098) (lf 69823216705583) (lf 69825364451407) (lf 3522875)) (node (lf 2617548835) (lf 56630687883331) (lf 130857454854342) (lf 3482023)) (node (lf 15906218155) (lf 7315628109) (lf 8523735119) (lf 126455917625396))) (node (node (lf 954848893111279762) (lf 105016045559963) (lf 16711885001) (lf 3260685)) (node (lf 6241361947) (lf 4228358193) (lf 140202699612319) (lf 3162443)) (node (lf 1315106069726666786) (lf 1646665) (lf 13355938164705535475786) (lf 3219847)) (node (lf 16040468655) (lf 6375989323) (lf 1144045712696787118) (lf 109963645616186)))) (node (node (node (node (lf 368669) (lf 126458065109076) (lf 368669) (lf 368669)) (lf 3959840803) (lf 14027432137) (lf 136904768684216)) (node (lf 819742003801809042) (lf 8389107757) (lf 51133398294605) (lf 3522847)) (node (lf 4228128799) (lf 46734143692867) (lf 59930162520133) (lf 3277149)) (node (lf 126456052433063) (lf 8560262142083443753096) (lf 8389501029) (lf 117657945423896))) (node (node (node (lf 1204243) (lf 138553095848026) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 1531274456545656852) (lf 1720444884026638398)) (node (lf 101715094446217) (lf 1135011022027194524) (lf 14832804045) (lf 3309867)) (node (lf 14966579351) (lf 125908377247941) (lf 1892455) (lf 3359083)) (node (lf 3288703019) (lf 129207314768067) (lf 1135037413930598572) (lf 1884262))) (node (node (node (lf 46731190542357) (lf 139654889193596) (lf 46731190542357) (lf 46731190542357)) (lf 136901614280857) (lf 999917878962077846) (lf 3260675)) (node (lf 102814874558611) (lf 105015911309487) (lf 12913148743045081579550) (lf 3408193)) (node (lf 2886000675) (lf 12027736550504854519879) (lf 130857387475110) (lf 3473779)) (node (lf 8707709976289488486564) (lf 15906480331) (lf 69826438291535) (lf 139650057355316))) (node (node (lf 30238247673875) (lf 104466222637210) (lf 9150562459341049888920) (lf 3211535)) (node (lf 4093878293) (lf 1441185969645944864) (lf 1827025) (lf 3178833)) (node (lf 125906229502117) (lf 1477224663142154248) (lf 13355938164155175485482) (lf 3441021)) (node (lf 12819226791) (lf 7449862223) (lf 202317522370608) (lf 125356808634426)))) (node (node (node (node (lf 1417373) (lf 139652204838996) (lf 1417373) (lf 1417373)) (lf 1387141674136125476) (lf 1745091) (lf 208915598770236)) (node (lf 1253401) (lf 95509714816837451367415836) (lf 68725718605853) (lf 3178789)) (node (lf 6375596059) (lf 55531042021443) (lf 1603340847750594628) (lf 3318163)) (node (lf 129204361732267) (lf 58829979607107) (lf 8389500973) (lf 128653061865496))) (node (node (node (lf 1812127763) (lf 136354743648356) (lf 1812127763) (lf 1812127763)) (lf 1396146124410372118) (lf 990910679573102740) (lf 17114587327)) (node (lf 7969822186296669536392) (lf 4228341791) (lf 16980353181) (lf 3506485)) (node (lf 2214846489) (lf 1026937276964839618) (lf 1612349146651181126) (lf 3178861)) (node (lf 3288703013) (lf 1679437) (lf 1957999) (lf 2080894))) (node (node (lf 99516071190675) (lf 136351858458776) (lf 119311441666201) (lf 3482023)) (node (lf 120409073901723) (lf 140200551866527) (lf 17114587355) (lf 3391811)) (node (lf 11208532131) (lf 127007486189767) (lf 136904835899593) (lf 3375481)) (node (lf 4228259887) (lf 15906480325) (lf 131407411994799) (lf 117659958689846))) (node (node (lf 47832447000599) (lf 1548349) (lf 1558297154291458122) (lf 3326223)) (node (lf 10537361557) (lf 4765294659) (lf 1712289) (lf 3375445)) (node (lf 1368103) (lf 128106595147973) (lf 131407411765419) (lf 3359103)) (node (lf 401455) (lf 13893198023) (lf 811059) (lf 138550948364346))))) (node (node (node (node (node (lf 1335443) (lf 126457259802696) (lf 1335443) (lf 1335443)) (lf 3691421747) (lf 16040845519) (lf 3080313)) (node (lf 87421443301523) (lf 33539064504349) (lf 14832853147) (lf 3227927)) (node (lf 12684861589) (lf 13356277955) (lf 6778806307) (lf 3408215)) (node (lf 100617059360931) (lf 128107668906181) (lf 1941613) (lf 3539327))) (node (node (node (lf 647199) (lf 136353804124246) (lf 647199) (lf 647199)) (lf 103916265447589) (lf 1794243) (lf 139104060407996)) (node (lf 101715094462613) (lf 139100906021021) (lf 14832853205) (lf 3211559)) (node (lf 10805829787) (lf 11953940561512800755778) (lf 130307766132901) (lf 3424613)) (node (lf 129204361715875) (lf 129206509478091) (lf 130307900350669) (lf 1490998))) (node (node (node (lf 1237139) (lf 138553901154406) (lf 1237139) (lf 1237139)) (lf 104465954168998) (lf 188022327394326) (lf 2072825)) (node (lf 32437673615379) (lf 8523341871) (lf 52232909938767) (lf 3359035)) (node (lf 10805813401) (lf 47834058006599) (lf 131407277777095) (lf 3408241)) (node (lf 7315365933) (lf 7315529805) (lf 8523735143) (lf 117659824472116))) (node (node (lf 117110136316053) (lf 11584825526706189451290) (lf 136903762026697) (lf 3178765)) (node (lf 2214830107) (lf 1144019321196298398) (lf 17114587343) (lf 3227975)) (node (lf 55528894275619) (lf 963883583378350274) (lf 1925227) (lf 3506553)) (node (lf 4228243495) (lf 6376005711) (lf 1144045712696983758) (lf 136351656640566)))) (node (node (node (node (lf 17716936713) (lf 117661971955796) (lf 17716936713) (lf 17716936713)) (lf 3959873587) (lf 1513254010252525640) (lf 16712016057)) (node (lf 118209782161559) (lf 4094074925) (lf 14698504347) (lf 3195163)) (node (lf 1302559) (lf 1630403) (lf 7181459523) (lf 3359067)) (node (lf 100067236438178) (lf 8560226109437932765320) (lf 7315742765) (lf 102264782405656))) (node (node (node (lf 1695903) (lf 126458467762266) (lf 1695903) (lf 1695903)) (lf 103366442524820) (lf 186923151433796) (lf 210015244632126)) (node (lf 119309428007063) (lf 1135011022429913260) (lf 139103053766869) (lf 3195179)) (node (lf 12819095707) (lf 117111747322053) (lf 129757943210148) (lf 3408231)) (node (lf 1053937981860438178) (lf 120410416439491) (lf 139104127590605) (lf 1753174))) (node (node (node (lf 46730922074131) (lf 139653681234026) (lf 46730922074131) (lf 46730922074131)) (lf 101717107974297) (lf 14967038103) (lf 3195139)) (node (lf 87421711769747) (lf 69823216672815) (lf 69825364451359) (lf 3195197)) (node (lf 2885984291) (lf 56630687948871) (lf 130857454854310) (lf 3359091)) (node (lf 12684992677) (lf 14027432139) (lf 8523735087) (lf 128654940913716))) (node (node (lf 954862087250813074) (lf 103916399583387) (lf 14564270233) (lf 3293453)) (node (lf 2214830101) (lf 4228259873) (lf 140202699579599) (lf 3195211)) (node (lf 99517413499043) (lf 44535120453701) (lf 13355938164705535475754) (lf 3375485)) (node (lf 11745452199) (lf 7449731147) (lf 1144045712428351662) (lf 116560715481146)))) (node (node (node (node (lf 630813) (lf 128657088397396) (lf 630813) (lf 630813)) (lf 3959840787) (lf 114912791199944) (lf 2072701)) (node (lf 963857191877664914) (lf 8389107741) (lf 68725718605909) (lf 3211553)) (node (lf 6375612447) (lf 55530236715075) (lf 59930162520101) (lf 3342685)) (node (lf 1400875) (lf 1663051) (lf 7315693645) (lf 119856968712216))) (node (node (node (lf 1543675923) (lf 139652607492186) (lf 1543675923) (lf 1543675923)) (lf 30239992635415) (lf 14564368533) (lf 1720444884026638398)) (node (lf 119309428007061) (lf 1564735) (lf 16980353237) (lf 3375413)) (node (lf 14966841503) (lf 954875284611965122) (lf 61029808365639) (lf 3391851)) (node (lf 3020251173) (lf 981897982156300482) (lf 1067481769849749676) (lf 1917034))) (node (node (lf 46732801155093) (lf 101717040857240) (lf 14564384969) (lf 3350935)) (node (lf 120409073885339) (lf 105015911309471) (lf 12913288357382577569822) (lf 3440961)) (node (lf 3422871587) (lf 113812943986883) (lf 136904835916005) (lf 3506547)) (node (lf 1433647) (lf 14027432133) (lf 110621361574202983892762670) (lf 102266795671606))) (node (node (lf 47830433718291) (lf 855787295844155546) (lf 1794139) (lf 3244303)) (node (lf 6241361941) (lf 175926021586976) (lf 1826977) (lf 3211601)) (node (lf 98967590576290) (lf 1477224663142137864) (lf 131407546245323) (lf 3473789)) (node (lf 16040452263) (lf 14027448523) (lf 1657385143260282928) (lf 126456320278586)))) (node (node (node (node (lf 1679517) (lf 119861129461846) (lf 1679517) (lf 1679517)) (lf 1387141674136125460) (lf 1745043) (lf 208915598639164)) (node (lf 18143619768341) (lf 103916399665325) (lf 68725718556749) (lf 3195173)) (node (lf 4228112407) (lf 46734412161093) (lf 1603340847750594596) (lf 3342687)) (node (lf 102815948431523) (lf 12175256455500821782594) (lf 68726792429645) (lf 136349643374616))) (node (node (node (lf 10134659219) (lf 138553766936676) (lf 10134659219) (lf 10134659219)) (lf 1396149973036613654) (lf 1761367) (lf 140203706269886)) (node (lf 7969822190145161576584) (lf 8523341883) (lf 139103053717709) (lf 3359031)) (node (lf 2214830105) (lf 1026937276964864197) (lf 1612349146651181094) (lf 3309933)) (node (lf 4094042157) (lf 5167996997) (lf 7449960551) (lf 100067638165556))) (node (node (lf 99516339626131) (lf 1531963) (lf 136903762043033) (lf 3514795)) (node (lf 120409073868947) (lf 140200551833775) (lf 14967070879) (lf 3424579)) (node (lf 11476967587) (lf 127008023060679) (lf 136355080093924) (lf 3408249)) (node (lf 7449485359) (lf 15906611405) (lf 140203773485263) (lf 119858981978166))) (node (node (lf 47832446984211) (lf 4094124085) (lf 1558297154291458074) (lf 3195157)) (node (lf 12684861595) (lf 5033730115) (lf 999920078052524192) (lf 3391829)) (node (lf 56628540137507) (lf 110514274869385) (lf 130857723322570) (lf 3383707)) (node (lf 401453) (lf 14966972619) (lf 24831082546) (lf 139650460008506))))))
set_option maxRecDepth 524288 in
private def p2462742 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27fe0bf850d0a7d27f620a84fe93f7174431649f9835609ca4fbc8ad0c0527d613e861c933b165430e472d933a1cb24f9c5f513e31874464874693df0cc429645b584f609cc07f88788b6716cc01085b493db083c165826493d7062c12649e9803e00742db42e786ba1542172c2e7005a0b924f3c2d11383134c31849bf8bfa26fc31747318a86270439844c1898212fc01149e5897612f401149e387ca110a156c01f00420ab24f0c231045a041c03649df850a1fe24eec20f13b70ae411c47518ea217fa4ecc209040e1f5a188c49106220ee24ebc5010a06210a339c76b0ce5275618483b8921714f4485851c92ff17fc4bf84428d1300ac04186790e821a224e9c2b70c7d2746104821c939f081c44148598b22186a393c51d10b21c9a4e6c22b0a6127262ca89c8939723d421747018ec61c024e4c323138f10bc42c8700938b1d8c39349bf937e1e124e1c0570ef224da4e0c7630f0618ba4dfc7330a7926f6280859510e526ee2de85808ec3180c3b087630f06247a4dcc5c7123d26de15b862e8e170d2c221853d0e661c2a384c7090ee926d62ab854e936722f446647098ec61c2422149b190d6110a3a5c74d0e951c0e3018921085d1af638186bd043d26be15f862e935b171c1a589ab922618b2362c07d12f60b14362823a8857001c005842a935308ec42f82388cef19dc01549a78696111a4d2c58b0c351cd639a856e93470a2430f49a180e6111249fc6050b2a24fa4cfc89b0edd26763bf87449337019c0604999922e187a4cbc9170c5926562e388e49327094c05f49918b7e142429e477d840e087212cc25900ce096a331c6630efa24524c7c35f0ab6116c1c9498d88b618524c5c2c5122a08e44c4c7830d871d8c36149878f0626163b187309307015c49c498184fe0992362c70d0e421b124bfc7070ee61d4243fc44310fe10ba49cc9390c0d25f6486875c92f701f422247058cc61c1422249798b8218b24bbc42901c12266455889892eb182c443851e92e7062c2aa4971831615424b7c5b70c4d25b644282248db31e1c17986618cc21b624b5c5d10a7925a62e0862e92cf083c11d485790ae1c9a4b2c5d10a7d258e033823292c30c8428e495f80fa257615c823a92b7164430e45938a06164c192851c92b3012c1184957858a08fa4aac5030b121472029c13f00a6028a327c76d0c9d19a6334802a92a7070c0dec1bd05e125461a08446929f01f4223494d840e08ea1e0c5750ade0f041cf494b80a6087a4a4c0570865251e104827f043925162c488728ccf199c00d49438526250645e861e927f21643b0493d80ae10c2439c3230a39196632c877110c11936326887292770d2c221493992721d9a3bcc7791273197c21849378526187a49ac057043d24ce30d88bd917a1dc2498c39d073221ba319c2bf0c651bb63b586ec85630c241e8833c855f0ac400e82ae925f0f641eb852c89670f6c19e44b1896612c2496c74f0edd24ae1ae854c8dd71d3437549298b0e14b2493c17d0aa924960c5824a92470d042aa49218dfe1d7a48fc2c50c5d24760be854e9237198c38284429233186c48bc8af0edd245616286309227228c22149118ec61c22487c87f088524363bf87049217226c391490988220f82367c76d0d9d241e2848905869614f21f4c3e707d11c663b587188cfb1c7c32bc02b0cae19f2481c28904c924062ea862c91ff094430a48fd915e1c8a47dc5870c3923e6199852c91ef215c35d48f590ae1c02479c5c711e3140429e48ef8a021502476c5010b8e14fa475c2d904e923a61af854c91cf07d401943e987d218b235cc7730d71239645c862c8e4b1dcc392468b8e421a2a471c35f08a92386302865b8cb61d82346c76b0d19237e3b087630dad237609b82ea91b718c41fa862e8ceb00ac06686750d1f1db434748d98b2a225a46bc607116218c246ac44307e618b2469c5cd0c5923461518274919f094412448cd850a187a465c5b1004523263b98770918f19643b8861e918b198c3be85c70c5d230e35f86b69183221410e48bf8cc61df431748bd8cb222ee3af8606917322c430348b78c121d7c3b986b90441197e32f87028e9f198c3a746bd8e421af237fc7730dfd22d62e388b38c1618bc458c75d115f1dfc3be48ad91361d72455c8870c1122a63b087630e91229e1a4853c8e9f1d3c2ff46a98eb61aa2363c6630d8d22961a7844307ea14f2451c7090ec61e0a373c75b0dcd2286263834f0885221630488850d71227e128824a8ba70d3c28485d30a791ace34987410d65227610482890439226e3bf872c91330c8c29048978a02147a44ac1d90331224e298852f07ba0cda448c4051111223e0d58584911b140c2c4856e9117140c2c8856c8e6b1dbc3bf8734911307e401948878e4a22163b9875e90bf020403f885e8e671d343994729809610c232ec65d0e51220e03e823a91030c8c217487f8e0a198c37e487d82ee14ca436c00502d221b2258c4b1004521ee153886690f316042c281d307aa008a334c6750ca3006c328866890ef16fc29f48758c9a0144439c64b000921c61da858290df0014436c01b0c961dac33346bf8efe1afa435c7050cc621a63ae860290cf16b42d5802290cb0b2c31748638b2a2186149861c90bf05fc0c0885d800a00ac327876d0ce9216e33a802a90b3186c42bc65b0ee9) (q (ReplayFast.packedGroup 6 0x21de1a18446809b0134106821e8d0f142443b447b899a24020adc4c91041009634382bf0512082423d815b0f72009431882cd0c5e236c2de85c10b8e1edc3da8ae7051218742c385950f6616042ab8ab8804b10b414482090f061e0435d88c90d92268c30e828b04c6099424b849f0942161c2ca858b032e1ec432a866f0f6600943db415b88f6056c45e8ae895d713243d74ae9851208244d1828b093e128432888e10d961e0c13282cd11b6047442d4adf80ae221223dc28904121eb40ad8adf0f020b3431788db0b8211ec573c7750ede1aec363826304ca047401586b5113a06de0a781b7033511ee23d8ae588361ec20adc289041218c43c187810d76232436489a30c3a0a2c13182650b361654076866f0d461a540ad816d043926ae2e6834713552b8e0a9816c95c321ac22248bf917e1dba56fc2890412232436489a30c3a0a2c23d82650b362b7607684a288f7133c26682890412268c145847b0936127413286510d9a216c3c382cc95b716542f9408380a2020a56cc76f0db611f256bc6cd0ef51a1e3438ad58c8e1eea569c1fd05e119f6285870c89ab19f426a4ad1861a0ff41b34aa3922224ea4a3c62d12f2171c421468784121eec3dc82bf04fe22e431882cd0c5e236c2de85c10f6e251c3d985a50b02065c13186870c09251e13f82090c0a1d7c35c86c9128e098c132816702d204745514acf8dea103a166c2cd0b9e18ba465c5af11950dc618f8370959b103c00d86fa90eb21d43334acb875a105a145c28b1593167430e408381061112558c30907a20ce2438c19b04c5088e5588140804b1a4c35a88710b060eb45608165044601440668695004a15a60ad8568958f1aec10f4ac588e61c4a561c8c90d812b0629785330aba0cda55fc5570c292af62ad88e88e4311cc3904993811e117c4c94abb807209a255cc7110a5d2ade356819a956b212c281883c956710342c685f2924705f44914ab18cda1a6a557c18d0aa92ab60c382469557153441c4aa981fa0104035428784120a1a553c55911d10796104821f04ca098c028811d03c928562d28626850f0a1c50a4aa5879a1942551c85b0d5e066a550c5a50a65252e104828712952a7e0cb8580953b0a2c30e81bb04c529861078a609537245c31847158b8e205208cc119007a0332251c4a30caa1c5254cc0f7110b221410f4a9790ae187254ac037088915a62b4819a952700f4222456b8ad6066a548c0510861235626888d487e70fcc221491389a2244c4804a8f8b8e1f32546c5c10f9d2a2e28385050c9d2a260b081ac950f0ae43f54319863210ba343c65b0d95021611d8a170d0e0212542c3230a451ace06686b303352a0e2e0883a9503140c4124a7f8a1e1a5253ec209050e29ee02c821e94db14c4296815d14d929e601c80cc8ceb1abc42d41e583ca19d253bc5050741294624a8a5094eb057c2994a738a1e1c32538c5090e1929be298852d14db07440bb4a6b811e0922534c6ed0ccd299e18981650a6129960c7800b02ba224a531c8a30c591c2e284870a94c30b2c11d4a5f880a0d9a52ec5570a99296e032843c8d0700143414a5984121c3252bca4f01951a1e343867694ab1dcc529c70d0f012946192842e949f1a3c42d467f8cfe016a526c20f0471292e2778a4989e200ca523c1ab0b69112603e8448948b0cd42994a4383e607dc0b14a41831215524b2c50912c923de47b8a3f857e18c251dca3b109e16444204a3d8b7e15b251dc84f0efe210251bc9d70b22147247bc9150fad1dfe281851c8ee70b2c318476d826a025a3b5c32f07191d8e2c5859510751d6e3cb807d0fbd1d662a78555070615923abc8f70c391d562bf81cd0b751d4e299871182be1c423a8c231045e073c0bc474188ce1c862ad86148e3b119c389c55d0c2907362bf81cd0b091c460e481768da7081c51b401b8da6006a015c71d005519b63a0866c8cab1d0432a40058e820012329c75b0ca51a863ad86a08d0f1d6c34346818eb61a02387c76d0e251bbe3b686ee8d5f1db4357469f8eda1a7a33fc76d0cfd1b463b586d08d5b1dac35646a58ed61a9234ac7630d2919e63b186788e1b1dcc3a843058ee60c12370c7730e211b263b986c88db71dfc38741258db60492366c6db0d9919c639086708dbf1c8438645ff8eb217fa36ec7570bfd1a563a985fe8cf71d542ff43058dba0c1233cc6df060919c63708304824b1a54092402b8cf600aa336c6790055006e338801a8cd719ac00d46558cda006a002c6550009194e32980049217140448549078b7e241a173c55905cd27562ae898c912b06d444a495187a227522a9c23f02fa25442a94a398a02142c286864b800a05b4325876b0d3928de2fe821102d6147a51ac021056928ce1b2855494630ecc2bf4a2f86de17ca516c55102fa28ae11c89890c5d1d361d985db0afd1cee3a6873a945322f44ad4a27859e18ba35dc7630d75289626488108e6f1dcc39b4a238b4e15fc1e8852c9443181c3b8875e943f068c13946738ce600aa50ec3a70afd286e0e681ae94330f442994a1783d607a411c4a1581ee087a337c01b0e3a19ba509c4c9088528464708748941f162c30e49f193e217ca506c5011025193e32780048dc71d6c3714a0b835209ca504c589102d281e0b08272940b01f43c94a03922e18723b8c7730ee21872500c1c904e5) (ReplayFast.packedGroup 6 0xf5c19e4c19826622425e7c1f70065249e1078926974b10645e74a378ace28da2f4c0fd0045179e2f380310bd12cf62fe8b3c8107015c0414025843200924b5c50317492516284896a8ad3140c4a241bb837615a2544c1ef15112dce0af8b7295cf01145734c1793921f62495c92b00652da60228b68982b094c5624c13800e05cc4f04c1185261df2607c45f04aa1852606c71104e5302e16c82469813023c127824a80d7001c0354c0785121d5a331c6630edd3016144861c98070b145c34c018c061d7c4648b0497ff057c0bc4bfd8546189a4b3c1ab0b011d0e15c89668baf1d0c2eb4bc78a062f1a5fdc43d083a0ce24ccc9990c5d2fe6164863097ef140429f4bf582f6058a5f9c253012d2fc60ae817897df16643334bed81e60bca551caa30f052fae318811f08892fa614b84a10c3d2f9e24f831f085d2f96129861497c7050417b4b7f83fa2dfa5f0c59d03fe17d25efc47d0c360e5c2c3857e97bb0bac0b0827a944f173c5134bdb8cae1c7c26b4bd9852a16745104bd780ae08925eac07b09a611121f9c3f507e5235648688af11a92f4e0b9823297a3109c19b4bad8f061e0438088c9175a10ba494c313125123d647a8b34979f10940368232979b0f9c1fa85f297970b144414bc98aca15325e3c58912e900fe118803f13c12f160e082f09787161c2f8862704fa0bc25e0c603110e14825dfc9f7120d2ef609e82f29777037c13c4bb98b22147a393c5950e4d271e2c589c6976f125c30d4bb594a62d425d9c5cf058e18d25d8c3670a992ebe06080bf007e026a5d6c3131252186a382c7050eb92eae20d833c97530a143eb4ba7854609ca5d2c5890ad92e8e1258b4904912e86004806c973f06ac2c14b97846208b40838b96973b08b45cdc29f0542008a5ccc231045a14bc298810707ba2e5e0e980228e87195c3a1428d8c36187c2cd828d0ccd2e5612a8010972710a45c8c42700192e3e1ef810b0045295e241847d023603b452b41df8c5e236c5a581df10b52e363fe89db0fd12e2e2a7854d06b2062c0064b3d967a08443294b898c0a221c4aa49278596219411c85bd124d0186030806901c51db6023876c970f081c11c4b85848e092c099809687f30e541fc839080df010c0374b838b7e1f3a5c0c231008627825bfc1ff0cd12df61ee83388e1716fc3854b7b899218b25bcc50304012dde1e883b696eb03fc0704b73839206b2460c20711812dc62ec855496df134c16486348c430a4c31042ed864a0c741764b6d888e0fc42224b6b82ce082c1104921924210ca580c5dd16012676464899c96d304b404b4b67899225e25b2c28f02d208925b1c07b16c5049606482bd02492d8e265844496c3024c1264b5f89a22402595c19103ee2caa5aec4970e052d6e2e8862e96b30c5c282852096af13242224b5580e60adc1244b53859219a25a8c4c90c612d3e2368390969b177c275863e9697045408b8630969307d40c84b478c1e091a36ac8c90da92d162e089ae968705f41264b41841a1c320edc1e703b52cfe0ab814d0439076e0ed82f0967b084c386486f806e21ba2a9c6c31222154a59dc2a304652ce61e6842e966f125c30f4b35892e10c2599c2db04e506f614781bd04392cc60d4827a965f1a840b64b2d87e214f2595c1ef0b012ca60d48584964f07e41754b2583520b6c13d4a9b892e132454d893696470a4c1784b21840e0b0c040823a94f70a4453d48df8c0e237c1794b1f89a20d1c2214b1d8c62236c26a4b1b858a22d258cc21f0d761dd449b4b178b82223258ac18f0aa90b46168823b024218c2564c03901950a6614c8ac892fb181c4be84469627127c30d48c39186087a0f0c1e10ce50fbe1f78b1185fe0e7a587c5870c410806302874f0eb907b60f68200961b124c21840f185ee03c41784b0b87860f142174b09960e0bcc07980ef08612c1e07c80f50861285e0fe8a170be926ae26889aa960b0a1430e4b0382d20a3c10e42cf859e285c3174b018352160257fc2c5047109de09882768c1b183427f47578eae087a57ec54f0aaa156c1b34afb864a0c744374af98b52169c0114af780ce08ba1fcc30f07f20daa57ac34d069e2172579c2a90556008a35ec0570d7a10ca578c275039609ea508ca110be52bbe0f0815503312b3613a827903e2286a55cc23b13460b0c3394a2f8c3a186c14b8295078a2b32436c51f0e8f17f410e474584a2227c123803f05ae025a190c2d904e50bb60b3886c83bb141c105870c837f165428085c7064218bc0df853d0e5e261446487490c3a0bb42fa41bf8b8e0c8431781dd0c5a14042ca81bf0e921d1c4e288c9112e147430d861d079203e40e1836e8e5b094412341bf8b8e0c8431683f1037e18bc0ee81230a0216542f986730dea1cb428e865d0eee186c1e2840e8e5b0fc41e1840e864314042ca87830f0227144c288c9112e1474476861b0c3a070c0a683c901f219bc351886102d506fe2e385010b2a06fc31687830f0a27143a58a2f0a3906fe0df85c70a0216543a487470e8a271446488af112e147430d861d0c5e070c19080f903ba0dbe3288ab8837f171c28085950be617d4206836f0a3a1c8c32e88af0eee18bc30d861d03ba2ae407c81bf0ca107762e3859503ce0774476872d0be92bb62778ae98bc618fa573c12d01292ae61f8812310b5268e11d81e70479))) (q (ReplayFast.packedGroup 6 0xcdc2c085590bdd33760fa8bf5834a058a5e0c2db05ba00ca481c63d048a002c15b8313067a0ac419d8021173e0df448181370066239c0d282db178233745fe8bf499bb13144eb87bd0f6618c43c189c50a3a1d8c669c589109933364208b89109d2f060d284c50ab6058c0b28bc10c621e0c32d86030f712f06420884f1782214a481cb9f056e333424880dd04e200cc47381f905b6058c52081650f7a275c3d98521198a1c8c4268903108d33160df87b48c7b091466e8385070e18f42948cd312a23384662803299c307e40f885808c7b091466e837d00160c4c19e82b119b6007c6698165000e00cc07081f9092215fc262863d1482157c32389d7056e1ef431887830f02271446485210fea20ec41f8cdf850a283a31ec00701c218f42484cdd80160cec19b852907a2334e6698cdb826e04bc2484cd38066239c0f88162995f00bc01882e8988f03f40704903915e2d6a122c41b048913ae104890284d71f343e387cf120e1f0a122c26b006200bc005831319a614a427583a507660fdc1ff8ac1066e0e1c1c4855905d20adc27f864302760b8c1228c4719b61ee430187690cc2337465787c099bb0a1446f4cdb90a231d63fe884d0fa631d44234c47845a08cc1278c46848b0b8c0d8810502c605241228243017a012c3d687b9124324843014103817a02fc081807099b3142429f4cd7902e142440a44eb84d600c401782e904d600bc005800709d6334466ac0e1003e03ec19b8387070a13fa669c26b006200bc0058007067a0ac400f80e105d233462758490999720ec4108839100a33261a5894484d7106c664826b0aba136c665470b90562034427870b109109ae664826b00160cf4158833b07ae0df42ad84db199d275e4eb883b0a1220e2667cb9f0bce1022665c4210a5209ac005833719960f445cf84910bce09c42a481629993136c1358ccf0c912f062818bc084d700c400582d909d6333c1358cc90aba14a42ab81950836058c19b827107a21242667cccd074a31b2666c49104da189a135c41b199214a427582d900620adc31d842119960e1c1c28559066213fc0ca813b02c609ac0cf8023020608cc3d287bb0f7218143b48661195d332e294800b066e0f441eb8491081209c41b4854b02c53326275800b0c76332420d833d06760f5c1be84089993106c1584cc788360cf42ae8c6d0c91331626f812b09fd330e1eb833699830f7c2bf4c3f973630fa65fc133025a09ea65ec1f505d532ee4238497105d32e600980c093ef27dc5fb4cb7917a218a65ac2170e9d32762ec863e949307d40c7445385c213a431f436386c60246277863d0c7229240c6824d0122114c5204363884a327431f836313d632d264ec2df05c2327465ac42300192b5e56b826499670a245074cb185be324e170803286c7024c649409196c20244649836300192d861708b60995f0a4c1794cad86ca32ae16a82d7006532a65e7855086c70d8c2aa4889880e04dc4444ca78bba176c0194ca58d4219aa651c09305c232864f58c9f884610940064c9d831600cc2f18a32993704140a442fb85f60e8264cc01f0206105c27f4c97803a05e264ac1730461324e2f185e500652c8e1ad8454954b0b6431f437196160dc2437c49709011a9614981db043a06f40c286a502d914e616285390a1621ba0efc2930dae1dd43c18b2305e6218449b81c103be03cc5524c918b0a07345444c8f8852003250fc2a5143d21be14982070c5e1e0c3c087870d761b0c4648661047208ec49b8861037a087c59f80f7079a21ba0d8c1cb036132362d3855714ba153c62681610b09322e2e3882299132a7c1314c878aae14b252fc54f14be1542642c1730a6530ce619876e887710ec1194c8385e207f42f88183033614fc2fe8262956f0ae455b4c81834e00ca63fc0250f8d31f60b782a9046531ee284820098f305840d88031148631de2aa854f0ab20d9a63ac50918bd31ce0c58562948b31cc15482ab148931ce1198c710872232c3134c7180d208ca637c559125531b63138c6b854e0a940114399873219a2522c02311962912634c4190f5d319e16287dc98cb223c2c0887b03a60f542dd4c63862610f212cc22d04b208ca630c5e30c7e100c2aa4ae989ce2ba25e2c1c7178922c630288b1135d317e10482009773140c5dc4c5d83a208ca62dc2c504752ade55b860498b30ae455b4c5790ce160260cc24b0aa230642a74c5585b609cc0f9863e98a707dc0c74c51896a12e401141ad8b0615fc0f981ac989f07c40d64c4d87fa0c341db43b180160ec40d7409181220932625c009012d31262f2863e984704b46114c4782060522622c58b0f9d310e14287c0988315642a74c3f81ae09e261ec1a30b011a0e341805a8d4b1a9434e4c3b852a07fc1784c398cce19ac33986a10da6285a55bc7690cc21d7435f875f0d922324142820f119a2c141458a4d04ca098c1e680ed0b16199c0ed8155156d2b26240847d023a2b22120c2cb041e0902043c087001930de4cb861a8cc7198c30d4c35935e245c5824c33915e26ba618c18d0a9d18de38687810c6d30be5828c2d922e28fa615ca3f0f8130a6191890b8696242a613c7c1041e1efa612c5950fe9308e02280e09843165449b87ca937b1f143e689bd0f85307e280851c97072e0c3e64c1d84f605840c848c39186220a60dc3910726) (q (ReplayFast.packedGroup 6 0x10a42b1852906622e6c681827304ea343e68d85e899d30f441588b9b0a5209cc13a8d0301be17a40cf8ce881b7343c06d4d39826a025a699c1bf0fe9036e20d80da8afb00943e544af831a091a06dc0db095e272a06dc0db18460cec2ad8387067e12bc12284b305620cf4010801f056608142be817902be057400385831a8234e42f384db03f600ca611cc231a1f191c06d4731858a1cc2619c8c903a930b601287a49847106c06d8529095e2b04294801f056615f44e5ccfb0f79231e6958c7904a61db22bec42901c112be32280da81c308cc116825500d9036e06d84ab01c1129e61688cc840730cc46640e181c219220cec28505261f02070c0db01c214a4189819d094e206442887fb0926272c466419d87b612b40118313095e124c2538d0f033a22f40eac61f0c36162c4ef419d833a080c0ea81a1191d12be13e84a709260c4c30187030ebe231c40d40db81c212bc2be80db1a9e189c6b08245083609f467b8337003e1ee43de8c230ff2180c2e08d5a98471ef4301875d115e10a451f84c5001a12440618c2313d6180c3af86c913da1e9a257c57d01c2353c3138d610ac5036e3dc8d3f01c215f46a786271ac20914313827d08361d3467b80db095e15fc2c184df0b7a065c24880c31aba34ca69fc0e10afa353c3138d61083634fa6b0c55906622bcc67987bd1aba357e2e387b49abb18146adc75d115e26bc3d44d5980fa29826abc247014e09326aac58b0be9354e2148c789a031fe401287ce808b01140064a87950e1ffa09ac1351a0135463ff885519da2c1267fccff10a53406096849081b71d3467b8d01095e160c4f580db026a124269fccf7066e34042bf85831a7a007c0038d3f005e17ba6a7c57d0c91046e1338263023603322bec6430af93536411897b0f353356412897b0f3931e60198d45001929e631f8d35092107062fc81c10be515f60708529048a0c4c23b8cd5005a043c2768c790ace327421084290c7e00342de814b0ac60e1c1c2833109fe080c2be814302c6008c0be81b303aa09f43dd87b90f5e1ea430187650e661d7c36488c91442187c1e68a790f6a14fc2a185fd069e099c1328d4b03c619d26a5c26704ca078c0cd4a7981da128c33389210d1a29e22bec57d03421244069802298f313b4016802f0a52106c21084290c7e00342f585590a920cdc0b1802118f1335620d8cd49a931f643f187e5177e1f726a3c7d912761f8a66ac0e10a52091426e84290c7e23f466a8491080200ca6a2c1870499350e40a880f1276200247eca43172521a602b8920895f33dc69e803281c323f4257841b08520cf419d833f0562007c1c38d4101c10e26652816a855b248407b870281c323f420d82b1095e10a419e801f01c2124419d8389070e334c313824509ba13dc26d82ad0abe1084262842919d600cc5e78b93148634b41138baf10d133ae0198a41001921a643487fb10a6209c3f3879f0d8b083c362486990d222bc4868ceb147e20ac3f5897b0f4533ae67587d691fb23f420d842909660cf419d833f0562007c01083870afe160c0d68d3f1a83137c69c4d3f81c2320420384909a7b15fc0f985829a77206c3e989490f41339601685ee833b17840ce858091fb0914189841b09660cf419d833f0562334c00f8021070e10a4210855f1a72131426e84df09b600cc5c98a41031233942de8a430c5a05ec3c18d2d0cb6180c47e4d398922038409384fe9a6f06fc3f04d3588022542699c7ff10a61fac301820f05721d7c36482609a630b143eb4d2f8512099a623cc810b01036e09680db049a05840064c27988e08ca4ecc9d9184d34b61268247049e1db2695c247001a061c01948fd8ff620f442588510fce16443b988fd0efd28ee420884f10aa28ec42b88589a2f0afc3fa4d09857e1fda5d5c2bf0ff112be25784b2848b109c12249558b8e1704421465f89b61022122c24507b6342432f85291a2d197e12283db1755197632e865f1026255440b465f8cba197c3818955109534a60d1858295032a044104d0988363422693cce1034634962c08583076617ba691c133006534862c587e49a3f2324689c9371a25342668482449a3b068c24285829a13124c1898d090f71346e0cf800c9a3331fc4154d1788362b0268ac4ad0045344e4d287ce9a2308cc116824f00d9343e381881a9a1b21344058829120e211a685c7ef103a00943e24d098e061eb2395c24f0461197e409870310791976395865d0cbe1d94301842f1031341e40d870310a13416195800c9a072e6c1194d0199ee0cdc01081ac930f261c5ad46a5967e1a92659c7fb1096214465987d099ff213c4068849177e20aa67eca0f102d33ee3d28cf9804a1ea2546ca8d0fa933de1e88309066d33d62e387f6915b213442388510c0622b43434cf38ff6214c01287d099e31ff442a80250fa531fe63f87f099df162c3fc4ced8b16213a675c7f112f61e3a4c0c20913010b8e01882e299d30c240064ce7938a261428e8cca86fb0df444dc30706cd1c8e4278a3b1056212440687231136241a122c245172533966668852988f01046234ce38ec6187251dca3b10a90cfe1c283d7067d0ace00f80210565334e1be83070675240e14987ca8cb319643c042458836091231ec76319a620fa122c245001618f448185291782337401980dd026e12444a883ad0356) (ReplayFast.packedGroup 6 0x13fa4adc7fd0fd2083c3a7485999c216045b9853287df1c94464873707dd164614288c90d922c141318587153d05461e481c301f2054425143ef90b228dc4ad859117720f2413e80f9038609cc33381970dda15bc1f785729b63150411b874e9b5f0b6c523800c85db01441764dad822605024d4c2c3135136ae0d18bba9b53082452989ae9b4f14044ba4da5935e247c3eb46cb90ce189a350c2bf04fe082436541ad835a157a0a8c8c90c3a2fa438682950cd60544350816a8e2f006c38b84a49b4706ac0b14da1837e206a6cfc1bf105132d665a864c9b3b05e40af8d8e8237000410a814f0235366e1a683049b3307c413a497792ee12422bac1970ae9365e003806c916322c43fa43c195de0f021bbc66506ed3656104874e86ef003c1bb4d9386461c0a6c8c3ad173d363e61f83ad0b0530fe61f80229b1b1dd40ef82c716a5362e0be82469b072e6c6c14d89842e2bd21f2c3e50a79361e57986269b0b015c0a04d8384ea09cc06b81a3004535ee25483e097db1da4330875f11920a5c5f6861e9ae30b1c3174bff83922ffa5a9cbe916a52c461f68b1094d329a45884489824e03ec0a441ad8f7a1ee429286491af6169429984890b4a35c40d687110b0216f46ae41ad839e16940b98af3075a06b26bdcd7b0f7136064d787ee9aff26bc3e04d7b891225546ae4b5b805e137c18844898c92122446582a701ae16944aa85871af62114425850904f209d40cb82b70ade2d6c6bec73b0f0935ee4aa8275056e22ca470c8bd141d1ce647087389af3128424f86669aef02240064b978a4e169c5cb4d258a1614f23a4cbcd07e21d244c2894493772cac6bb81871a491b2e365878304c618bc0cb89ba9aef05845954d75851208241314d7385262212292c52501b535be248857b04f115c6318862d0b8e13b21cfc9550c5d0c0e2b8856f060629a41cf4d618f061e044c288c91a1a21841354d5b9ac2214a258c80b069620a2244c0db0c92356c2998427091212c450a82a700460eb42148d4e8913073c69384891429356e3de87b90c92036c2998d6f12aa179c2b187111ae605c40ae84b10c4e0a9c10280230c0a10543ae83e1115e0e944db8d5a9ae714cc6b78177039e35c625586269ab709ec0fd8d5a9adf2ff40ba84b09adb0b440424d6b82ee073c6064d69973e06ac0b183b30b0207dc2f74919923218ba68ac9911099282e6708a0a9a0f12a468a43af875e00ca19ec27504f207c40d74245839e0ad206dc0db07b6106c12284270679308e14987d0848b09142138c2289670afc54342458a52106c06d83db1a0e091406d84b30962344e2438af09a0f109c5604bd197360382259c0db07b60914259802301ae042c13a44b3848a036c5e8832b091212cc20d84930626341c3dc88bd1a252f4620d80db07b62f42694c50112091226694848915e1036e21380da99cf275c6734c278efe1eda5bacb75184d359e15f87f09ac709f46714d3585721fd2669c97919a5346e48a87e09a1f063c1eb4cd3922a1f92667c2c50fc92ba606e827a87af100c203855486fb2fd40c48032867f067c0b140db86fa191c574842907ae106c1be88ad001a0cf401084b302f6007c66982b1067e036c122899f056a333a574c64506f90f5e20d837d0852036c2ae8cf71a9e0df4323837d083614a456083d70042007c21088ad0aba0da467b80db0966091464786450bce2ba2667c275140e12346678bf495d3267c32f8bf5056a281a39ac58b0e6a283a456c5570ab60cea1bec8ad06fa157a42bc851107a1f44425829310ad22b620d837d067a008466982b1067e036c259817b115a2ba43134ce9960200ca574c99f085200346748d62915b19241be841b0562036c1228ae889db0b143f1437d88520034456837d0836156467b852901b609145cf84ed0c91231e4a4879c89db13b44638a0718c22fd21bec429001a036c313841b0ab20cdc1eb8cf70a5210a44cf837d19d3136c248826f02c6152c2a4865e918f231c13d8163091a152431f4cc78e6e15ba53cc293141d22b62b180db066231b4214800d066214a406d8245115a331c06d48ad89ba18fc53c8b9f0922035c011819f04e6058c13e817d115a1ee4302875f1192283c3db4a799a6a123c500c1ab04f51cc65cd8a011a0512ce20d80db048a1cc41ed84b3173614a413982750466037c68746138c2611c44f0473181b609146748731067a0cec19f8cd30042346c2ad8d6689db03742768a789acf10a45fe8645133e00345cf89d70bce197c01981a504e609f43de820512aa1ed40fd817d0a7e1eec3978d659192338a68dcd1b01b62ff41228ce91ac9215e51b885712b5358616287e69a371cc42af499f81ba137c248473181b6091467484290a52346c2ab855d1582007c1eb873101c1231e13781a514f233446b0473188522ff46a7842106d219142f3865f04fa10a44cf84df118e1cc40be8bf51725267e13e864508420da42f3865f0852124406e826f0c1e34ac398817d02c60032398c7bd12aa1cc44cf891f0f061e044c288c9141e34324cfc7e30fd21a1c4cf8a0e8e63202442188250fca0d2c3984d1b81b609146748bfd1a363596574864886fb1084294837d1ac52fd65fa80329ac733ac47e80329ac313b40194ae989ba2ba42488c491ab703740194d4f973e003269fc57f1a7a17ba68dc0db048a)))) (q (q (ReplayFast.packedGroup 6 0x1e8c60a855d1bea1faa350ca3f10191a46104881d103609fc25382bf185e28fc1e6878111921b2456e46859786147233dca5910a917fe0198cb11a89020e02782190106190c679411d8f0226ba041c04f0106047442845378662008a08ec04f108a1fec413881908ee047402c84a10ef22fa208ec50d0a16142408e859d03fe0a2c3ba87770ede24443a586c70a6e111c221867b1bca17fa33dc3f507ce17da2ffc12109ae1c6c38f868f0cae046415d89808a6f14dc5f0411d84fe082408e849f0a8a17fc35b82bf1189047613f8209126e1dd43b7870112221b1c54886530d221ac46a58119019a047422245ff84fe08242a286550cce1adc35d86930d5a1934363890d0eea352c08c8a9316da320a2a2c6670c9a014410f4083809e20643fd88510412209c38687070cf61ccc2ff86cd0e9e1dbc34a827f108a086423b861d119a2fa42c383cd14f2218c14c8cb30ca21954333866b0d0a1a4c35686e30d42020c641834f07ea2db42a28119162205546a5408384121c34383893b0105320e13f861d119a0f341048c83023a0c9e15e89808107082438687070bfe1b343a786fd12fe11141a68119064e260421982bd0572020a641c4d70e361c7c328865705762a72146c28b0519230e10388c293c310844f04bc5978a320a0f2c3f503c932664cf8d4092270d3c4894c6583563192084c109193136be26f8dc28e6300843984d53884e354a603c209180d34be2f08dae96230824697476d887e31a2259c25f09650efe1df8b10876300c41d8444f889e1db25bbc30916ed2e3e0e98b8e9b4316942974d518b96076c29f4d4d8b92216a027c647009d2e662138892970735343f14b5f82ea14ba502ca05101d013e210804e96a70f542964a6782e62e62461c0571185013e3dd804f0f51078620785f8809f06b40f0804f0c8a1ef453387b4958f0d343ee4a678852109c2e38c350b0e24a66df852e8d7b1ed435e8955135e30d43c18d21041e368235ec7eb109e35441078dda809f07840d6864517062f94494804f0f1e1fdc3f787ff0f820a4c33c87750f06077c49b829916be0b1c24f8b528cf3015c38086bb1292299c112404f850a19140d681e117062f944948ac708521af43e687c50faa1e2c2e389af186a080c3c185870b36167425087010a5a14bc333842706260034219814b02be013c3268583069a142c1cb86788d7b2f940128209103a1af43d14be588e22f92563cac70f6a00946e04b838c8a27646f987f70ffe1f043eb82c5170537d629781650ef937ce6ec87a49707077c36186950a722e1a563c7d517062b1c3e74dc19aa2213c6e0876e958f162c61a4929901e1fc43e3882b0f2a0afc56346bd80ae1af44948c069bb714244964da18d2a14243db4d3d82e6224a562cd3d16e6160a2bec25515890906171863e83c31eec2108da11bb620e4410824108da20141a5864503c22102120c8390fea0a140d684770c8a21046f58d170c5e30d410187830f02166c2ce84a10d92195433786930d6a09042be87e084831b0c10789ed0d2a098c08c81bb030209026edcddb0f692b1e1428209158d257e107895e8afb1854128857c9b4320544098da10c8a207256eca9d15ba09926f8cda1102537be34a81de958f015c56381de94b328fc52c8780970b073c01149e18852109c5c28dd313c137b602080fd00d91cbe3e585890f9d06b60d686470f6a06b4322872f1395376601287bc8afb33c46ec857d0f791c8e391884081ef03dc41f457d837e15f26f5c5c7108133960178ce481ef202c42a88290b8e03da4dec9bd0f9537764e4880c8e5f37743974de98b161eda6f3c89f119e05f415b89870d0d1cbe3dd872f0f7a14946ef85871bca1ea265cc25508e2018c0a38cb89bcb171c61a4de382e62e4a6f0c52504a22e5c6efc429084e36fc29949bf903a242e191880c8e5f26fc3dd40f7864634a4485872f0b32165c07b4ddd8c8a06b2391c81d101a0c8c39149bf9bba1eca0f0c9ad1356134c2e387f51a2e0a1461a89af040626fc2ce859b0f061e0425089850d92199c2a181e104c537760d68ddb8c8a375a6eccd330ffd375e0df87bc92b305944ac4dd5895a01c26e9c15d001903de37f842f01ee10ca6c4c8170ba220724bbc02f003e12a41d2897681ef03dc38b41ad835a1ee251bc2151b110bb602c82ec8eab121451b875495af083c1428b0505722b5a6e8c5b102e214ca6e7c6271196149c07e82329b9b2094441879c9b972f1c3fa46b38b7e208a171c02f05c50e0e16f863e835b0e0c32181ac83b30bc417981d902221aca1c1c3830f75337e127809687070e0c3d486030ebe232442cccdf0f6d17ae017802d0bd50e0e0d688590bc2157c2b18383083614940198427085200346e1853302e6372a6e1caf90aee12b46e14dcb884e10a400685e10a6605945b9817102ba160c68383ad091e008c0a1863b0c0e0abc3af810d0d72012c0378d5713b208843d248598f7606b42af85250c7e21646e4c5871b8f181c3af88c91b8b2c143d443838bbe0ecc6de8d07070528c62ef8a309b87034c2484dc18a1236526dfc173001928f62848a3c9b7b0ecc0e64dbb87661d5242fc34d10bd36e62228db796da135a6dac7f5156e1f826d9c12b026602fa660c59516092a7e30d861f050a309251bc3ad19810e0e209802f081233444bb838301f6) (q (ReplayFast.packedGroup 6 0x286621383690852149c2f3806d0c8e30f40068af101ae123c50c8273033e069401180330822197a50cc42704fa286415a824517ce00845604a1982e62e6429285330b0e1ef43dd87a714321872578c49115e209ec67b81a502be00cc29983a50b7130f62138369085230f406b848f172231e432f841100460cdc0cf817104e6074c2994c799a5631e41298b68987b10a4248827b172606940af816100661c6c5cc824707ee025c055860c93f70d2c4fd45278a4e12b46838af91a39149e21484270a4e035c2478af91a9d149e5888427066e10a4036864709220ecc20b8acb187a0adc65e8b2705d633845c98cb315f2041427f84710a4d2d2e5a582f2987b28046c18af104f615ec43e4acb9956280400647558a620744296406d8c8e34dc06e847700da18cc07b80710eaa1d8c4eb872312aa2864671861b04fa124c214899f16b60ea400f800d04ea09e40af82b701c218bc3c189c50d2a081c4de4a198ede22bc48fc955123d25fe06e8d41133d1d56036802f005a17bc32387790eaa1b3621380dd0852336c64786a118ca09e227cc12b005e336c56584fe81ef1fac36687e280e303dc423406d8c8e34dc06e8071143225fc27c82b702561ef44aa862f0f061e044c288c91a1a01b466d8b5b1a720f3c30644f981ba10a404c813909f2267c5ad8cf707520f540068a7594ea09ea4bfc6471a6e01c4017802d0bde037421381950ef20adc64785278f7a06ac4bf858104f2058c2c3827d02ca149c3dd861d0eea1dbc35d88af0c5e2a3c3be87db0cf21e3250cc64700e2037461e87bd12aa286415b812b0c5e1e0c3c08985119234340368d4119b501b624984ad1a0e24dc30f842900da09ac13e8175046528663238d3701ba10a404c81390286109c13d8af1001a341c011815f133e0f5450c4d3981ba267c5ad8cf716a530f6017802d0bde2c4469c814315f230f40114071805e11c40a28d39002635a46d9813304aa02ec084842900e135a62388135828a037409c8af11a0e04d46a0c4ff079e2d6a69cc02f005a17bc588841709fe12b46838af9187934de06e802d05ae1c6c13d8af1085209d40458d07084e34e400686a102c22d6c396801f056934ce2ca88409a5f007c00e85ba9a4b362440a43df87be16e2659cd9904f1320e049803293f70b144a24987930a23c43da4945930e251231ac63509da18d44fd8cce82f7073c0bd4c2b835626ec5cf8581048e0ecc0fc85ee983b07440bd4be783a60ad25d7c70112792c465888b92964b035c57c4b118b4e364256ec2130ca518d64aa863494b30ed40198bc10ef118ce319881494a7007c5294a558a5e14c41ee8bd114a700742dc4a3782e6368a4d0c25513032e6c5ce822f02ea018c011497f82e606ac6b485a90b4e30fa49ac53301b614ba489caf1035d231616081fd05ed21c63f48c151015214e1a68d248d7b035c13d4539840e14e435e478b83fa17d21dac3b501be2c923bcc0dd14022e4a1dac5e1035234bc1da85848e3f0ecc2ef888f17251c6e60e824c8dc718c431682b70dbb16f452346bd840e0b146f746b7858a22fa350c3b503560032319cdf11039013e3d486330d6e191c3da804f09ba136c26286dd0d42142451f87830f02244446486bd04a21b7c38f893b0dc6209235ec6a1009e1b7426e850909b61af43dd84c5147e1e044648b050b0e122c69f46bd8d7a2132350c6dd009e137426d84c5147e1e0c3c0891111921a8412886df0e3e24ec4148285160a283c2c3871b10491c7e4058285160a283c2c388090e37377c67b8d3e8d43013c26286dd09ba136c3d687af0e3628fc3c1891112761e0446486a10e1a1fa43ec8217042a23345828be90516157424f85870cd614b469f865306260e5c6cd471b947e1e0446486a10fd2348458246e39bc22f944f046df88da1c4a35bc6b70dbe191c42346df9072013c26e8849098a165461746b78c66191c02784dd0d6e20ac6cf88208d6f013c26e84c50d6e17f428089d7107e21041428c2f057e28fc2c387810d92098c0cb848b0b051ade02784dd09b6137c26286b70dba28fc3c1891104a200cc33d81f51342227a36ec04f09ba1ef235bc6b70d421b3669b87e88d6f215442087eb050a1654107892d0c3918ce02784dd09b6137c26287cd0f8a00cc3ea81d7057e1adc2fe85090a1a191c3e98a8f050a129c61786330b3a127c25087810cce1b2435688708d6f013c26e87d509be136c01981d70f8e1f3426286cd18561a843c187bf122224ec3e18c150d6e1e2a366c04f09ba1f543e687cb037e191c3e946b792221a542218bd5146d1a861078a548cf72ab45c940838a8a020c26e8853004a1fea2a2c083098a137433d85fd0d421fdc285850d0c8e1ff43ff87ef0b8e18b43c187810d762324149886117d224dc14c83cd0a8906ee33786b503751a8626e8dd88d2313dc5d745398a722bfa33dc08309ba131433d87f714b2212233dc08309ba136c26f84c50cf61fc401987ff0fde11dc32381d70ffa1a443f6834b127625fc48987071222082c10686ff0f062f9c31889fb0592195c42d86f30c9e0e8c18a83048d231ff414982191a66171c2ae862d0f061a544ec8be50cf21e3a33dc64701061374262820908ee1a4433d882b14a628fa33dc2090cf60a2436e874f0e1a1b7c3b786b70f0224ec58285870d4229642ca89351082) (ReplayFast.packedGroup 6 0x22bc48f87bc85db1eec21482ed0b0e1ef407b82c50c3a1dbc21388af001a1b7431742ed885236445c84089815201b404480a4826b14242b740a58aba10a43238b9302e62952044cb111b0500fe054806d08da191c1288d370e2600fc15b82d51956136c20980890bce18f41ab87bb0f7a09441cf87811192338c30d827d092608b4117842909fe374c3a280a5113d022626d8251084e0ecc21489e11726353c0d5826d045a09e4117815d090e227c05284fe807f01b423682510c2a1c4c3238247049203845cd829f095210545f8803f04620224052860d09b600cc695838d06520ea42d98d7a815302a415b8369026a191c208413581520ebc1b482b70c8e03dc31987bb0f7a0bb41b58135151e218410387750d861a5432f85010f690dae2c38ce085db1ef415b82eb005e17bc36684931a0e068c1b581350c362a3c3ba820705261c0435d86c30eae087421782ed0cbd0dae2c3858086d30ebc05482b700da11b42ae86470f761ef41b486bd073e124c3c187810e361b0c46482eb173200c40f8867b0c3a09f45dd8af1001633741b58cb302e2035c011841506620e2a33dcd210a7231121b4c2b706d233842c38af901ae32cc13e861d0eea1dbc35d88af172618bc66e8a8f02ca1df21b4cb11056e0bac0ca802f09be037421385ef0cf6161c2d48d0706d235bc647857b04fa058c30e81650eea1dbc35d88af0c5e2a3c3bec77d0f4d1c6e26f812b12fd1c2e40e882b0fd61f543d1829311851af61cf8d1f0f0119ee6938d070e150ebe05482b70c8e19ec20882d705aa00cc15b842707660ebc2148b930486353c0d58c1d02c519ee036867b0c8e11b400880a905aa0b5c15b855d0dbe090c35e871b0f7a00441cf87811192231c30d84930066136c209839309fe0ff42448490918f1e0c3808c450066104c1ca83130b16231c40b471b908e2154426803308260e4c1a089448d7b109c21483f9006600341d981ab02c614ac5cf467b80da02a416a82d7056e3054129864700660ebc208c7bd0c7a255409a87ba875f0ecc5c9888f185616f42c387bb0f7a04d631780db8f02232430e82930f4902a606d80a9026a191c07b87bd058a0ebc208465f907214e43e543af835209cc2148427001a1af45218a4686af104c1ab83af0cbd036e05481350c8e03dc0ca87bd058a036c208c9d7073e1e0c34a82070f49036e2148b9113f206ac35e8162815304d403680a9005a036c2088429012d104601680311aa50e3601680310352109c13d80df18f1036e129867a815311b405486471a6e00cc26d84130852025c38d824d01ae12240c88a07056a344c27f40a988da2f941298647048e092469b81910066281c044841109b6104c13e80d7090e2f9c27f89bb01b602a431e87b30f7a0e344aa83410f7618744c38774826b01b42ae8647164a04d4323806d0aba2b2c5e88195085227ea5e8c4290c8e34dc23680970e36354c2448487091a104c27f4b998f9a29e44214b5b94a62f9a565c7790066136c56541358c8e01b42ae8135164b2c9406f86b6964b2bc40d2827304f61af406b8be70a5d2bc66828a6e826b30540ca855d08da191c09a803309b610a44fd8acb87660da425680711a0d27ee5658af1164a0cac198852b13f60032592cc0d0a612bc6606852e95972b2c298852d14a60912565c32b0662003435e852f13f70cfc2dc46bd8e221af4122413589be1de409a426d973609b45c783d50921038613a827301ae037c5ff80e0937b280c318472383a22f42385c0dd0852267c5ad86a10b011ade293827a8a8b002c5374527885206945c8406d8c0201b4027c545009d01c60d18af90b0501b603684df098a01c429386b70e16251c3c189110f5e2e0c4d687aa8d2309446098b928a4f01b403884df09b6113c6558d5280e3191c03684df098a11c429380130e461c2c0388635137a095434849bd8f0223243c1898504d629e43db472389be136c129803305aa19ea293c06d09be149c35bc42708521234245800d111e2c9c500452780da136c2148427091a2b2a1b4c4270852353c592849080e320a44238855101621344fd87e880db01b432385270c660da407b80710c7a1c8c162839f0f061eac3d9832319cd01c607b84770c6601c42138429001a06ac35b8b2705d61614632848f19651ade21484271402291c4fc848f0b7a09f46a7858718521adc30e436988ee191c293863300e201b44de85e70c7a1c8c2138429001a0da415b8af117310da62148411091e121c1b4441184f606940b0871b17e6091a1b4c42706d210a44aa849101ae31e432f840b0822008c0cf827304fa338c3bb874b0be526f623b86470a4e18cc0388427085200340d58c3d056e32ac1d98d4f0b0a161c2de8c2915e226f2614c849105620346148840937b18bc3c18781138a232443089bc987b10a40068a0113f2035c2478d4f17ce2bc612889e10ac22f92293c5271a0e12a421384871726067c0b88279171e2b0250ccd131a0d149e323852700da286415b8b9315e20bac66e81730f7a25543dd8b990c5e34843c1858b0d86210c29c87ce95e3191c21482b71726109c1b485e719562bc406b848f04da197c208802302e2344456085870f7a2e664aa8d610c5d2bc62148647092233dc1fb83a515e200740cf817104f22b045e88be695e3008c2dc852d0a6618340af810504f1))) (q (q (ReplayFast.packedGroup 6 0x1244188852507aa29d419449cf85c21c4a4dfcde30a6126ee06e82dd04e9267e51785f2839307240d7499d83fe163c2fa49878bea17cc5858b7e8e27022c389497f8ce6193403f8b6c92b705940258b3a92a30c8c490494f840e080248fc8290fe22adc3ee48c7909a1424463423792fa08dc2a048c390361fbc3ed82850c0e083c46185910ebd0a06214824719be0932130c28105e206d4130491396fe194414082f092130a0432849078aae0d5a478cb050fdd217e423885f0fd1231e301895b0eb9230e40c8817102628a440d485f914a217c34348ad901e20044838814912300b401886331939222e16f8d4481c303843e54887907e23c4423477d82ca340a38dc5590ea917ae2f5871a8a4f149c59947459b0e2bcc62e4723909a140c41f40e18fc234d4070438f80220e3a309c847107e16fc30947218f9e283c3e9471b825e18fa350c7f70d421f8a36ac28b0daa30ea389c24f04911c2e46580230c4e073c29746dd8c06221c60f46a1956e211a32cc6031aca1d7a309c589142117a6681829f039209e22d9c30d0a9909062f182408af72c1453c87c089f32da412644a9850a1dc4360448d8696253a243c36706ad1016414895f0f41100e2c3852d0c790f5e2ee8584875f0954390436b85b631220d9c64503650da616287e88677100c203854c836706cc052803f084e10842468b93067600b409b827b140205842f68afc867700cc0d2827b0c6607e42ad836714810ca6489827a848b07bc0f9854e8367029401f83d7006200bc5c9848d03162f720bdc7cb01c320843f089cf0f3102e641587d50fd6273c3d140a59726002c01f80a5048a00c401786470172155c45685b3065205ec0d98b9b01c20bac33d8251092208b4117816f0bd106ce1d2890882f700fc052802f00622e4c19480b90ab6155c122864702f6062c33d849103660adc138816302ca1eec3de8369151a18f419d88610eea27142bd43698f761ef431787830f0227144648ce312060cec5dc87ce867718f432c41b383162d1a0bdc03f014a00bc0188b930652191c12280b90aae16cc00588ad0ab60f8c17581b3067605ec0b1826f09220ff42008554867709cc13a819f01ae123c4848022836711dc0be8161140e09ec06b81b28653341c243819f1a2609e417581cf03160cfa05ccb930016001c01f80a5048a00c4017864708ee03dc176817d031605740b082eb04f6281c06b848701720ca45ad852e81730f8c2d980b9067606cc4848b9a836709f431e87bb0c3a1dbc45787750d86271415a81b30e260da41b5826d075e26fc613436b8c3a1ddc39d8775138a1eb436e84a1093e1ecc5348c2686d318743b788af06d213e413643698e161eb43d989c90f4e0b1440640b988da0d742098615183613fc05c8010848b1a845c940a588422e4c00580a5007e09142ad836706d20dac1be802d01ba17b413c81610aa90dae0ae815f06d615521b4c4211726002c01f82450ab60d9c05286470aae18f4003827d080a0df401685ed06d215544b982b702fa1eec30e87750d861c4c5cd861309521c6a389c70b0e262a32202c27d08422e4c005803f048a156c1b38647014a155c2d9863d000e05740e785551a0e16f43068405081627c43dd42459726029401f82450e460df401680dd0bda09e40b0854e8e4705740af854f06d718341394245807e10845c9800b014a10441b3846d0c2a001c323824506d62e6c1508227172a12a420a837d193225441ca436b8c7a09f4005841106ce001c0bd837d005a17b41b5854f17160adc0be87bb0e16187454687750d861c4e5c387a6848b11b400580070c8e00fc1948b5b0a5e14b40b8824506f2341c08284fe8af71eb4317826d177215ea36ec70b0f66222c667884e89f30ebc6ee881c875f18ac669426d95062102052c03f1726001c00580a50ab610841b3826d00661774675426d807e2e4c05284210ab6155c32383af195606ac00380dd04f209f463285bd0a9213e40b1826d053e3672052c03f0c8e2e4c1d781ab0c66037413c827d0dba16f405282b70f761c2e3d987bd0c5e26743c044f9825604cc15b80130e1611c427c8dd501751c2e3dd870b0c5e1e04464861d0b2a204c41087cb0fc2230c3cc40a5807e0ebc319812b0842002c00380a51b5e11b45cf852f0a5a12140ae84ff06f2154236ec1ab075e18cc06e827902561084005888f0a9a153c632848506ce0574298846d0d9b0de427f43af8ef20eba35ec01f14691a861d986a08d6f140c2e0856c8d43176c447467b88020ff44b9465f833e09e2319c35711ce22442a7460d83f217b22b6c56d1afa18ba2bdca85101110462a8854d03ee17b2202c03f001a0cec1b485ed0d6e149c47e80d7091e09cc1f08b84875f291c2ee8032871b170440b436b8a9e06240b08ae900650da62aa8ceb02c22ba21abc551179e1532194c5571b7e2952052c367014a224a176c40107fa153207bc54f080a1542054c33118d502966e98550809f124418883d116a500fe32284210c02013c01f86470f7602263de806d998a1eca01fc06d015200fc04480a50c8e0bb407b8329173616ec00e8dab0e450ca625483ad133e2c9c17581f10b090bb658880f70b52341c61f81a90af6267c17540f799c2349c6c782eb1a0e10a4350899e811300fc054808901c209f41518b9b01ee1eec1768ce30ede) (ReplayFast.packedGroup 6 0x7660ff81c50be905fe2138429125100a60aa8151046a1fbc3fe87f10fee00cc014810f08a6180c2de875f0eca1d743b486ff11921d2c399890d0cc22f84584817f0bfa0c0c45289050ca22dfc37b81e082ff180c3b2873310a61d2c5f087690cc21d7c37f8b090c061d74486875f119200cc087862906060804333850d0e3219346dc8077006e35cc1a741558bc20e0a014c629056e18fc2de85e10066043c30187650e962f843ae890d0ebe23241818be90cce194436887190dee0b4c01481fd062207820a8cc9d05be0982090c3b50ef1001602781210c86296426e81ad083611dc21085670c5200140a887dd0fae1f8c3ed82850c061d7c3b2875d11921ccc4868b0505160a341818be90b0e165437687e1018e17f410b8215114a19341d1834d0a5a0c4c18240c78e321ab434686c90e1a142c286864d1a96046454980c71b6d05464618155041e05420aac6070ed219843ae86bf0ebe1b240bf828505721b544ed895d17da098c1328155007a07620bfc8c302a31fc404187f6800b1fa4423882910361ff430182b9041e1d7c3b2875d0ed21bfc364874b0e661afc486866116122e3411d818102fe020403f8af508862f6c1f98bcd10a600141e583cd0e0504863d3804f0c8629643dd8121041e1ea2090c4dd193a0adc2ec86070ebe16443d4408397b2020a073c11101ce088a027c04f0f71020e303875d121a1afc3b287330ebe23241818236809f10843db804f07de020c3f8828511c1020e04183ef009e0c641f1858b08ee0dac3038a210ebe0a141498c43119207540a884930fea09043fb85bf0241090601784dd048210a45c981730cf627821b5c58b083630043f7434f80661f043c789cf0fad0c6620d858b1442181c5ec8297050a1d7c3b2875d0fde00cc464874b121a043c18186670632170c5e689e30be50c665bf86730b8a3552027c04f0f6d0c4649d8311134d0486301875f11922fa43ae890d0eca1d2c37f834f130e24ec09089a68607166c589423791922fa4335893f167a17f41a68236809f0fbc18c804f07c6106c23b83030d66180c2c5875f0eca23243a5873314f2109c5c981510be62084517836d07810c4609084d686070fbc2c5841b009e0f8c18c836b08ee181c5ec8a210ebe09f414b88c90e6e269424f83110b7a18ec139819706050c461f7804f07c60c64303875f1192162c26e8aa5062235243f1836d0b7e240a188c4dd13a6013c1f7841b0c0e1d7c46489a51726052c2c58a210526109c1f1831906d6127c3ae86bf0eca1ccc3a5829717b2097c23b81510cd61aa418883c106da28bc50885fb0b7e17145bf8185010208fa1e0c26b02e6158c4494311907216fc188899086d720542c585bf177e0d3e301875f0eca23243a5899e8633013c2f184dd154a106c1f7834f102e1f9441286070ebe1bfc2f184dd0c7e0adc3b4866116121d7435f88c907c62e4c0a5836b00fa01fc1e0859b093e0c6449c86210d050f0630387690cc230ec3ae86bf0ca21a5c1e0434f8f5e013c1f7834f0c0e1d7c46489a5093e1bfc5078b070ed219843ae86bf0bc6137431f82b7154a0f8c5ec86510d2e0f043d34151919229e44d28a0f0b161c942818bc702a21dfa1e0c36b010201f45bf8be286d725f4491823e869f106c3d6404f87de020c01982dd01ba181c3af88c9009e185c31e89f513750c46284853f069a0d3c39b870d167a1ac437883c085b705cc297404f89ba28640274281923a08e2041c4210836190c18882db06d60a0429280830fa1149620d8c750a4a205c3fc89df10861f3c4a1820918be28841e684a1110a2f64285850d10e914962c586030ebe23242bd428189ba0e0c0fb82df005a0a021b5c6430f721eec303875f0a4a1eda16dc7b90622190c16d891f118e1a841b587d71a4230021b5c36b156e1fe216dc64305b6209441486070ebe1496464892c85b726a42de864309ba0c4420d84770ba60b6c2c986070ebe232429287bf0fd229e43f245258836190c18885d3135211dc26e85bd05b6164c303875d121a1d7c35f87650e661d2c35c88c903ae0fbc5cc85270f9e081c5908d7314f6214c4ff8be100a2194c2928af50cee166c5e6891a8a4f181c3af88c9173229c429382071889164e5c9817311f90fbe32187ba85b70b6c4eb86030ebe164c3f487e507de1f822c9c6030ebe23242c98d6318a9164e301875f0eba243435f87650e661c944eb884d108e20fc30988870ad2214c452859310be103c37a86f9167a2ae24d4c2db09ba18fa49fc2010a16143429280271351149e2938a20925b283c293c27d0a4d240e5178a108ba7206c40b881506d7162c3028bbf0b7e1d7c3b28a1111921ccc2e98a2e8623106c321803109ba0dac2f28c4907060adc0fa842718ee18f4188884b0fce1fec428883d041e2c14281892c91871fbc55b87da8623230c31e83110fd230043eb43119206086431e83111452083c10887f90fea372c3038bed127e2f6424f83889453288414287f916f21fd2188c7fd041e0c42481c63d13b20c443038a210ebe0a1448188c910c61f02186c30d06cd0a361458d79051927ee0b0818e93c32dd4668426199263272002c20f047601fc00285250d260334130477985b22d343bc80329347336442648c7918e211a4bfc503129d149633586670ca625fc03f89a286231c8c100404f809e)) (q (ReplayFast.packedGroup 6 0x10a45c88121014a2be4069841b007e155c2478ad90bb6324407b41218b52341c57c841b084200fc2ab8ae709220ecc2bb8529136a2974090846d02ba00cc29881430d992b9e26f84db09162b660198c8107ad04860058189024102960528af901ae122c5c98aa39402222444740a5800a169420d80a50c9124ae01985db1255266e22b8264910f0734443412993f2327a05ec4c915462d4204dc013017a0954235899b0252107c20c809a8e57019c395411b82362e1a52dc62314b6232a565c07316ad2ae61ff888e918f156c1af88c711d12496129808f124a327a09bc1370c652ade1af8971193d2a5e54b852295270b143ea436786ce1042543c01f13d2361a541c1f50329270e04684e508a9040e4e18013020529d616287bb0526117e3d68a631331109632387a51386004c081809d0832108421f87a70f5a1ec43dd8207092e191414987bd166e2c6416287750ede01444cc86c3115e17346b6410388be10642128253020526a63e089a890eb21d423f4a69966e1eb24e1c6470f121eec20c87ad08421e944e18a63892e1ec252ccc9f190226a2518c5df0bc200ca1ccca310f950c361cd839883e307c4557830d07ad29563d587af12761ed2520c7b70f5633243d74a3b820209d251ac7ff04121f52519c823099220ba0adc15b105928c63e185690f891dfe3bf8792945f28a43de4a2d899228fa514c7a9168a1eda309c6130a99286603e86d49413116430a4a05948e327a4fec45f04aa155c0478c09119a2e5c5d181611b6626ec47349ef801634f24f0c063049e08ba4efc05f001913a62d88b5e86f30de466144e789ce13a244dc25508e22afa18cc319045913a627480328a8b03dc2a88a5f113615124edc00b000e374c2a4852e93a72d941108b6b044a08341488afa939f2b6430d43e58b920f942f946d78a02141c0c243038dae1dd461d8be90605273603e88928f8300bc3e049bf8f921f543df87c70f8a132424b86628637193c18d8650937716042008582935b176c519498f931e00c40d4827303f226a62118421133f16042c283d5076d263e4cf822d045e2ffc4c78278933f09444cf81ab193d267e139827905d604bc573803309de177c308845507fa16124c7c4191bd9262e1498bd685ab0b5459840bd88d6095403380bc9313086c21a42eb84f209cc09782ea92ef171c5bd495d84a2299c4ae8ba311fe113404b48f591ea2eda4aec251174600b409981910e59255e0d58278928700cc0c48c810bba07ea49fc1891486153a496c52f0a5a05d419a80229253343c01948878bb2221c5b84923892e207a48fcdb311cd24762a780f70bd9246e15b80b88953125c49943b589520ed2485c81d1213125c4a148339032125c4194903892a199a47ec7f70fc6257c3cd48e38fe2083c3ee48e193122d42466c24f14d5231e2de8a2c91272d444518b56910f2a242c248758db61dba437c7eb16f61f72435c55d0e3a0ccc5ca839509f6273421e485f8be20be23fdc4c1087231f23e0c03105d51dfe19187908ef30944117476b8a5610f23adca5f061e15423abc8050b1220223a6ca0910250c0e18186508e3f21ac4d347198992295c221830107411bc624b89408dab2d5c2648a628c1f13244d6439387261b7a27ac4c913150e4e30784f507251b46032814701751ace20a876a8d5b00740d18c568d1b115c47144c38216130a25ac4b513f91a1e1af830b18351a0e1af898f157a0fec208462194ba184e62985508ba714ac00883948b87000c01c886f08fe0fb61f683a08b671dbc45788f685070a0c4844593831615ee60c82468a5316cc1768bb08a4f002c52f452597521fa2270c27904e604bc59344dd8fb6203c40e8a0510222d5c451862e89672a1c2598d3089af1d6c40f44a390160c8c41f44278fb6281411f43ef892e28ea1e0c2c50fbd09061208828876b12cc52643a39b4a1e0c361895687070a4c3ab436b98d609d21a7c7f511e61fda1a6ccb305d50d262cb8bee8207023c081431982ea008a188c15d14bd0bf61a2834910b90b4e17e835084cb138459142618a221c32120c7dd15ae1fc211bc6570dd21114221868900060d4a118c023119627ba111c8450d0e212a0f0c5590a5906b60b9817f883a107c006415180d2094447f8231045e14a4085843c8243155c07b8c7682371b0c0ef41138ff6301c3e840cd8c7218ec09c40c7822a044c11d404f903a242c42040058c8a0012014cb050eea1edc3d987ab138a15a2002c7b9009e00141f780290c061d7c46480cd160900a602780050e3e13741f780c7035a180c3af88c900521f0443080cd8b0e28c2063c71f1b921d32014c0290e3e177c1d9802f146236f44df84290a56341c4f040298c86137438f89770bbe36ea002c42109ba013c0028643024205440d6841b08ee00a41f781e10446031c2fe8209042a0a1411a85670c0a1d7c3b2875d0ed223243648733121a1984582828b06062fa42c38595019a1f1c0bf8820819b3544452866b0cde199c35486b50ce60af45e240c784460a1426e81550ace18a423b86050ebe1d7446486b90d922434582828b17d2161c2ca8033021e031c410828d0d1a1ab40bf87c7110a0874028811b019a352a063c8c90516031c1464223883611dc302875f11921ae44668b0505160f342c385950946204c143817f0f89078626e81510f69) (ReplayFast.packedGroup 6 0x15741b688710fa6081c1b4862f14561e0c3c0878702fa1aec3618a7f0d2a23243708a710cc206f453d894d0a221b34463891d1052075c590807f004a1934481848090bb21f460a884d092e333c4cc82930afa1f3a1adc35f0d061044056833b06b501ee03d807710b925ae4018829101e2724410492582ba327a48fc5c10f6d233e4e088a317a9049603d812490fb19143db85c10f79215642385bf109920de44f817e8ef300143de4777809609f43bc473b8b8225aa240c30d090211f406584cd149d15863148b51099212cc3718cd288bf173426688e488b300842d7887c87df06cc3d4439b85261edc50787750cb6181c3bb873b0ede162c2848a3d0f621ee41cd839d14aa22bc4c9874f14fa0834105885c82c7106421284590c8e095432283ef113632e4009803f02c6117c3dd854700ae108c64f8173045a0acc560445f84aa023c4678c09195e247a0b1c89b007e303c32382550c8a058c04788cf05ae30244fe8ba3056e001c0b0827904fa117c42a88471bce213222fc7bd12aa117a0b1c03f02c613c62a387ba82c7327c0b981ab02c6290c27885ee8a8f1ef453184f78f4e0b144aa8de912310fbe21286470c8a13dc0d985610a8e1eec517881d009e0fbc41b4547924a303c22c8645135217742ed8547138600ca517c561124a13dc3d981b314c616543d3861b0ede22bc32282c5123225a42de87b71353327c0d589a9148d15862128561181d13de2128c0f0ac219143de8425181e095400989250f52191c22c86450f661eec3d38cc10eea1dbc36188af145e083c57f8a6102fa01cc4d680bf09ee051422a854714b1172e2e58d4c962307e469147518ea22e040218c9717411b36423861710861b344d248ad915a205a532c54514ca00c40168189090e241c1838a6e94cb29942a24afd83661f145db87c88a832c040bf8b9f035619ec6558033197e27aa0f4c54103d214f257bc2c916952bc61278af695d70c8c5ae4ae98316327a573c973193d098610882609597134c5f54901920204b40034901808a04b400445d58cce0d240b48522878b24042ea8b2c86ef00641e683c506360dda55cc5d5114d29f62678bf894eb0a4c59b409b875e026a522cc51087906b60d6852e913f09440c58247113e04ce09980969407118c435839093e705740bb49f18606216a469c4d111a51a1e562893488b717f429d823c87430eac01a439188b600442ad835f07221064343402788fe11f42e180cb004e0e82272c1ad14890236272808d0d19015602a893890db1664147816910d9270616489c09327173c6b8498b82c21602110c20d00a2088218dca8b0a3e14740b3831a925b2be449648f58992129a443c18b02fd079653e81e4874708d41d14615887e18521f2c50107c917ae09885ea81c7176444340d58bb215fa006c0d50019033e067800c81b30364006405d80ba003206fc0df00190126024800c8087010c006404180820032023c047001900d601a800c801300240714007800e038a04ac0070129025e00380968fe71e4c3cb8b370f41117624b87ac86b70d6c22e845489e32be44dd44ef88aa13c42778a58863f125418f87028ed716943dd44b98996020422244298cf21dd202fc4c90fbd015e214805700be094e20c876a80bf16943dd85a715f2034c322842900ae094c52a805f0b0e106468c84b909921f2401287f289730674501841f8c5a28fc67a425388c612e420e8419083e0034081825309fe105c1fb83fb111d094e0d5825301fe034413984f311122ae2129ca0115460ffc6554103820a03ec4ab40578b4a1eec02f87a514aa10a406985a50b0e040c60a855d0f5a094c41786cd0f362edc02b87750e021aec21a83130a6205944c5425381a62be407285870b8e305443082930eea1dbc4f989f10f621e2438088af092e015c21a847b0c5e0f0c1648b7e82071eb40098a550852034c02f8af90b0e23d43d88bb70eea1dbc48888af04a6171c5bd81030f5d094e3cd825308e2051c4c980bf1596208a47ac58701a6015c47a87b094ab19143de44298c8a1ef42d286450b0e034c02f8a7514aa1eec3de87a510c20a4c3b789bd115e18bc20c842894eb1ef43d38d5f14ea1e921b4c36910a92a4e54987be94ab0b143d349a185b2291a4aec0d114011dae60a855d08ce0ccc00883f88133011c04c446b80ca11ac05d46159706351c222893b00fa1e420b1c173146e291c66e819482a305cc0b1405f8c8a2be42d381511736268430a8251172e08bc02f895c8c2b05442d38b9b01a62be42d285870a56327c30a876b0f7a0f0452a8ad98992319a308c61109fd295652a85708ed71ef43b585c70c5e29563c088c914671eec3d68bb70f611dae42387e3102a32ec5198662869b03ec0a1834c8c2b01a425c84630ed6340a295c1ab02e627e466e82ea82a318540698af90b4a14ac23181508a5712cc3de80690b0e12e4231843d08321eec2958c7104fa18743b788af0f621b165a887ae8c2b16940698af90b0e2b645cb8ad914121b7c30a88551052211c41a860f1015185656c86df0c2a11c450486c512ba017c117827d0c3a1dd448887b114aa2bac3de46c589661b143de4ad984a212cc3de87bb0d8b1b14531ca630f591b3665d88148d8b357c48c44298b8e28ca090c8550ffa1fa441486c50f4103de0ce8a2081a716940028649014b))))) (q (q (q (ReplayFast.packedGroup 6 0x6ac0d180d901a20eac01143c1805a00bc24082ea875f0ebc3f442d5876a218c16a43b59842186a067c0cf036636921d7cc170fc10e8e64f815d0a5d0e6e039868c8727003401143918126329a1b4c28711750a26144849d093619ba144c61f0c360a5c2cf866e850f0a2435c88c90c3e0a1c60283cd04122274120870c869b165440942d59026125c41642af8a022082120c1c5194a090209bc33b026d03b652a88c9126e1b2415f84eb01da21841e68d7504122a7435c82890cde1a8c43189d1029e05b2122c8c91981090628b8ae284570ccc230843d09262c3c2994215893a25020dfcac9086906f66048b4914d506265e98c9e82e3180c45485fa828714b43aa85b88243141c10a874e821f023c650410d80161b32052c1cf020e008a043c5b3153d01be0378035075e0e44008855b037a11b43de80870b7a247c2a780a503662e4c17280990312324449582b1091e122c1ca84fd027102963de80870b9a173c48f85bd00de00d41d783910ab606f405287a106d21fa441489cd106902963d687af021a153c4e0810f099202942ca8d1a821f0f043ef84d70aa627c2052c4c9092e158447b89cf031e0e5c0d483d6810f01bc01a83af0722156c0de87bd010e029408680cf8c5a033c317410d8f061e0448888c9021a1654519410d82b61e643f0897b104102963de808703661ea46d28781119233043d940878f420da43f488290c5e01f43c186d50d8620d44af83ee80df1eec3da80350f7a017e0df87b2806b1574043805f006a275412b806f156e231a037c647006a017c0438011024200fc3d287bb07361ed201ac08700be0044323855d0f7a00d448f89cb0366029403787c50f8e1f2462287cf16ce245c5db40a5906a20a44268b670f061c044888d3b14260c4c1a08b4e80df01bc14980a5102e20442c5822b16cd029614980a50eea1dbc457867916f61e5a052c29314f22cdc418406f901e207c3ca829308522cda01ac05f010e191c2ae8035007e06cc06982af126a07840378b930e2205c456283310b02008c24784850bba04340a1892a806b017c32387bd006a1ea46788d0b18fe00943e4849711e900d632380a5046a021c02f855d0f7a10ac44f8a6f0b0e015c57c83130656003401a804705aa24ac08782d704f609d42bc827d020a297409c8341098a091412087d30f8e1f2424b887e848308ac3168bb30481091640d880f0e121872120c2410c3a1dd448886790f2a112c2e68688848320a43d0890f129108ae3c18781119218743f986791035029602f808704ae1b7a02fc0870022191c2ae87bd037a017c48f80a5007e06cc09087a9135e1e0c3c086c31192216420287e8814b017c2ae8647037a021c00880a509e204862ae8682814b1ef402f891f0aba191c0de8087014a20d43f4882914321e82052c55d037a1ef402f891f014a1024067862f0f0223243d884c9092e269441240cf95b20f02052c05f0f7a021c2ae81bd19a61e0c48887811192298c05240bb9062125c40b40a58c3634844d28cd480bf15740de80bb010e00443de846d069a017c0b9893f125600bc052855114ba241c1c9845502fa16f403983a30f4d02962ae81730a5e02941af842a80bf157432381bd069a12cc3d48087002211b41bf80bb0dbe1ef45c9862106b20d7c1ae8c4d024208ac119844902ea030c01180cf0066177412289b50b0205f42c3824100be20d43f4820f09e9017e1da805f185d08ae11589df15f214ba224c01106fe1122090c7bd04fa089c26185310a5e0de42c38af9020a184426289bd024111261198175158a008c2e984fb09fa04321a6c55d010e0044236837f037a02ec3de81b3173614ac3108c9f06820d64021804906990dfe20a833107290d365cd85e909e632cc13a8023031e0adc1a68c41021a16f42bc849303c20c4c317878312221c041bf842f08132894407437f885e203c3c984490fb506f623688fe8177015c2ae852f0a5a05d40b981bd0662008c19587c101762e6c00682748177191c05d41bd807e2ddc69f40bb8f5200fc3de87bb0f6a298c2e38202810f15f432381bd0aba240c043841306760bb41ae85db0811021e4818c150c8e26640de855d010e26d453687bd19f606cc2158b771652063a043c9030aba305432381bd1332241c1ac84730bba00cc0a289cb036610ac0218a6f010e0dfc05d49078c42154452e890713b636bc2154999837a157455e835f011a176c65449038c8e06f4463c55d00ae00fc44fc52f0a5a1c44198832b0d991dde59b87771669184e20e817f03561b344dd86128ea3094444f8750917f06ac0bf4871825e001a42ec17f035621e44ab46cd8b02160c20083b68c271af424045478aa2058430944f384e6138417581f50a9d1206655827286b732cc01941d7806200b427941bd83ae10b40de848103ae10b40de87bd10fa30541ad8d2110ba1f7a1adc7bd03ae10b443e8c1508e615742a383af157e0d6c3db858b0d9a21760d98c350f511b362c586cd137d151e01f8546890320d401f81b3075e33c20ebc7bb0f7a075c3db8473182a1e9c3de887d09021b3616288bf14f1120643587a483af21f460a87db102e162c1628c350c5e1ea43c088c910c215f457e41bd8f7a21740de8497134a1dbc4578b6703ae305427b41d788e6157455f835b0f5d06f62be87bd10ba10b443e8477182a) (q (ReplayFast.packedGroup 6 0x263a014c0bd00de00d402e8251007e208440180290b2a0c8c3d88bb7092e1dd44e28701150a256421a403f80de0174128803f056e0924039808900521ec2044c6450f7a2d5c0ad8706807f017432287bd00521ec45a8815b0f0100a602e80bd00de00d4216803f03661ea4014801304a21914044875108e202fa044c1f11726062c396405d817a033c04e805d0f4e10b432281b30f5212cc3d7806f043200d43de87b30b2a083c1428cc1185e30d456b87750ede1dec26884d30b9e039c4e286c702421984339826305ea1eac34e81b502d62a1202ec645006a1ef43d8849700ba20843ee8803058a16541918bb71232198c39387750b9e173426785fd0a0e141404486c30cee194c21a8087806e08ea02ec7b1092e01bc12a8645006a1ef4264808700ba1e040768b5113920b143ec405d885a232459b827d00b9033e32280bd006a185c21687bd019e1ec424b896b075e1324162863111261e0c03e87010f321dfc21740cf8c8a02f421687bd03661ea40678763123e30d2067c645085a06cc25987a9006a02f430b87bd019e1f843ec878d0fba149466089c91356233c3bd84a1093e19845bf82f0819f10b40d987a9041e191425980bd019e16f42c886c10f12220c3d740cf841e191421687bd019e30d43c185950d861e645e58820817b01bc01a8145017a155c21689ef193e1ebc3228145006a01bc05e889b085a1ef408e87b10366034c3d484b3123e26bc3d387830f02083c36188c90d2a316c6e6828d0a22143c03f864c823b051405e8557023902f601a842d0c8a1ef401f87b1017a058c1fa87d90fc6183c3ee414580de10b432287bd028a226c01f87b1092e064c26484a70f52056c3c08b51128e1b8c15b80570b3d064e01a814502c61eba0a2c06f04a210b40a2855714121a443d887af00de09442ab86450f7a125c0ad84c9175a1c1c3188b5516ad0516216806f04a2304c64f814482b701bc37f88c90eed0516216803f006a19141f787bc817b19143de8035085a00fc3d880bd0c8a10b401f87b1092e01bc3de84f7028a1ea46af8202828b015c30840bd828a208c05e87dc828b132430a88a30ae10476322842d00de00d44f787bd092e2eb406785bd10fa26d40c781f503de16d425986c481db056c68d40bf828a022c05f406f8c8a1ef4216806f036633ea014c763005101be01a87ab0f62125c076806f023a125c4e487ca823b10b416a89c90eea2ebc3cc40ed806a058c03786450f7a064c67d40cb87321f3a037c035084a1ebc065806f006a10b407680350f6219141eb87bc819701bc3d880350c8a1ef408e8557033a032c3e187c70c1e1f32065c645033a01bc3d884970f7a376453a87750ede1c044578a7d08622a4402c80cb0f5d067601a8424823b00d42128be5046a01bc08e87a48197132445786db11aa174c23f868f019504763d880350c8a1ef424b8a750eea1dbc3808911115e29f449e84970f2a1e4454d8b1f16ae2a44163868881db155c532406f885a06cc0ce87a9006a034c32287bd10fa047430b88c901da1c8201ac42d0c8a00d403740898dfa1c04457830311b6264c53e885a80df185c216864500de272c3228617085a022403781938c8a1ef421681b30f62125c30b83b50ede22bc36d87af09922d445bd85e908fa11fc15b85bd072e030c2bf82751a5e2f9a056c193032a2a0c0fb8a468113185c21686130c8a1ef4044806d08da19142ad835f156e2634211841104ae306c05682648113185c21686130112156c1af8ab7131a23a42a882570bb602345e740898c8a0222309c64500dd184664f81ab146e16040fb819489df27e40d5887104f103a6277863908a9034e01f81b301a500e601c80e9019517a643e8997090917960f781908b3f2cac39640d381a6167c67b8c868ba729f45d9885a88cf00dc34443f988ce0fe22e8c0050bb2153c2a6835d06b2267c2dfc1ef13f516ce0ae819086c3002c1b08b148a5b214442588450a1216fc39a4309861214b22cfc0d30d0d07362ab85d9193a224452e89b5144631342bf81cd0b0a32346278aa5031d130607f89008873130402584390a66189c0b2827d12d90176117822d17fe09e41e08ded01fa001c004805c8ad7173442d4561932619a22aec0570c250c362e2830c8aa719dc35481828a5700c42f28c7686230c4429744fb84aa13ea275c66f0e7e168a1fcc3330e3a15741fc84eb0879145e3fd817e89f30b6427c88ea89f7019c27d44fd80ce093c27dcc9502fd121e018802d090d130621e84c11ba205fa27ac17f083213c60c5875a89d702d400844d792be200a261cc8502fd123e3398ace88d311a421e43eb8a12171c3a4862d0f061e044c287370a7a0fac51e447390fa11ca242c7630c3511ce2e0884a88df05bc1278d771745112e3ae890d0eca1ccc6d88446889323f44114429941a2052157c2af104510160ef86c30a710fd63da80bd858a1ebc3d880bd0f550fbe3d787b107af1ed430787aa87a7208c4178a190f350e3e5cf83d302190b3e237838e8267092c0998246859732c412341b98b0a0ffc4cf403d8d92083c43287730596298416782d107ea0214015803d0d6a1c344f68269037215aa1a9c6e906a5046647182d081d7098c13480eb02310ba62ac835f0aa22494298421184222b720f8ccaf05d207e40f843ab8ba22514180856c81b3) (ReplayFast.packedGroup 6 0x36c3d7406180de015c32387bb01360184572409b8b0e1d8c2ab81ac80c3094c3d386450f7a01bc04d80570256334c3c186c3026e0f2409380610aae107452f817d0c8a1ef4162823f00fa1e22030c2530f4e19143de825f00ae191c3dd806f10fa04ac66987810f0a1d2c61b82c50f06271409b8477092601843c386610e6e04bc3d9814f0f6d018602b86470c8a1ef41298cd30f0223243dd806100de191402b841d0aae0cec20c836680c327d4129864500de10640eb88dd08c609d4098892900c2001c00f8bfa826f015c323806f0c8a1ef4129812b19a61e04464847701361eec501855b0c3a09f40dc81d7026e0cec48e80330b7e09da0dcc6470f76015c03786450f7a094c3d3812b19a61e04464846310d6187414a82c50bd2124c0bf814b0f0e19843c2874b0e6e21f412f812f0f661edc58b82890d6a2252097c5f705ee102c09d83f4825719143de84c9024f0f243d7410d8a9a040c1ab405f883601ba02bcad500521eb402b817f1402106c4fc80ff000e049c1c782f508c6191c27f805f17360f641e78b9e80bf28044fc80ff00bd040e20383fb09fd015e0bf810304e2106c20e8871003e1b340978253056a267c0dc87c10c82015a081c41b02fe06ac4ab838f020604345cf896719c226ec1e78889006604ac1fa40579a5e073402b410382fe255c43d83f317ce040c35e841b071e06ac00582530c8a1f041db899f15460ad41fa8ce51a5e019420b438f83562e3c1c743f38836191c15b825302fe22fc4ab827d17360a8442e85bd11120ad409582dd0f7a18bc3c088c907e60e3c5cf83cf07eb118c27f43f391f61eea15aca31164d094e037841b04a5042e08582b480bf2f9c02f43d782c2064c50342538c8a094c56a429f8dc6251a129c29f04a61ecc037855700ca13d2129c3d700de094c3de841907dd0f5e3d9829f8f7a0f24289806d0b2a144c037846307ae20dc578872b00ce09f414f8165152e314463143d78c2e1ec403786010f5e036c23985411a5e05fc5f384ee81b7036c5bd43c9883201be1e4806f0f750f2630b8ad4878f0c3c2a580470499053e28186b7111a147c1ce814f0c6e225410886b0876b282c2c1858105d6100424043b18b8a1e2a18ccb4115e9021e12e8d8b12c902160478c9f13d632b44b9403b8076021a01ec24f15e6278418c400191b6083c01e800101090ebe0e2875f0d721d7453d84eb0a021d3a1ccc45b088d0e4e1068652870714fc2a1850b06a10dfe64f81ab13750dde03989ea8607219c3128c7085fb06ac5d342f593f2280409882e781fe001a00ac6050ebe1ae400a829114f601644b6820b041a248419183150c950b562e385fd041608344c982fd0a790a3630287650dd61d7c35c872510da0c8c43489210e0601441bb87168147327c0c581ab135a120203cc13d00f2028a132c67704af085c329411f823e048c22241f78eba22bc3b2873303ed08e615680590a36274a10fc43116ca10cc1e4831d0cce194c1068a7a84070e6c4a641f997360cd426141f78b8e234c1a589050a8614342a941f58aca13d204fc75d0d7e253410387690cc21d7c35c872505e6087c063809f006e050418d869683e32f4c0bf41ed968627da0dac24f11a237b459d419d8902064e260827a82370a4c08d82070d49058e15b896881b306a40d180d900660e9c1d883928287112c30441158586216a089c5d9193a16d40d484e6820f130413940f78bf217d40e283c70ca103362868652816b1d7448687650e960fcc5e689e3142102c600287b0815b02b451b817e814b020411d812315c10196199871b00ca1184522406586661c6c2ac853102c627cc62082e711f2029405880651aae2be4658860c8163156447c83330e3614c40b189f3188202940c9871102fe01ac554810704f202c4323825c8163294c2ec89ca814b10dc19985590a62058c388816511f202c452d81151552029413d864313b21e9402588b719e502c62ac816311f20334322871d0162095c05a80b3014e11ac57c40cd86661c6c2ac853102c627cc62081ed086e012c1738419083a05fc47c8587014a03340588af9128625744ec8cf107061e92058c43706661c6c2ac853102c627cc62082e70832106c0bf88f90bda294c0a181d700d60dfc05884b4819b156419985310e3627cc47c85d10a56294c0a1806b125e0e5405884e70969029621b804b06661c6c2ac853102c627cc62082e702ca23e42c3863303f202941ca801114b6019457c85ed05ba033442887d30ffa09fc4b640cd81ee044a052c12b025e2c44388892f014a09e406682e483271564443857a82c70ccc0bf81730a61056e2c1858119ca10045e7414d984614b20a2c8bf0b01047628088ef03d2154a08ac2570e8103b646486e117bd039e3bc87b081a706041608238818f1da4330875d0d7e0b0c06382f2819f17c42e582f1022a0be205fcbe10a7e19ac0a68b2e817b2cbc33540899246203a02fc1ab13f21af4086405d811219143de805d00bd022632287bd00ba331441c405d80de19143de82190c2e017401287a908361ec42ae891f0f6e29e43b788af16f631a202ec7b50c8a1ef402e87a680df00a43d6405d858a101201aca7d08f619ca014c029006a00fe21087b0806b02f401f87750e021ecc01a87ab092e220201fc49700de00d40148163017a2cdc2428a9f04fa))) (q (ReplayFast.packedGroup 6 0x1eea055c4970c3233f2048c0ab01222bb46248ca3006502ae3d281a706760634273833b031605fc002863f0a92100c18987bb062202ac303861918661d7a19dc0050b0e0cec696817f189218f40d8c15102e614cc0d8843a86771eec00280b1065b0c44194c6070ebe232422e81d48623162c09741a78b0e1e942ec8581062230c416f8aaf034e0f1a188c5870bb2160406a845309ce01bc0198aa507fa19ec6278b730aaa072c121822c860f327c1bf8bc113f103b624b80ec85ef180c3af86ff161509760a3825d09fd049609e812483eb00843a240d992ce0362038c5e303e9007600e8070800f11dc003400988ee002217ac47708550b9e23b83b6859f11dc1dd40df81be1ec206bc0d70f61037606e87b0856b122c3d8427787521ec2138c4df0f6109be26d87b084d713643d8425d895a1ec212dc4ab0f6109661d987b084ab0e943d84253875a1ec2128cb930f61009e24b8026844f125c2e1412589960492111c6a1015d084e6da808a83eb00c41b041bd849e06f20f9c2cf071507be23084b483db118435941d788ca1b420e9c5a916bd07361838378810f12443d840298052021a0e4c02903e906e60148ab4836700a411141ad8052356a0cec0290cb906660148258832700a467f418f805231ca0a7c029179105360148758828700a412d413180520972097c029109504b601487e6825700a4428411b8052209a085c02908e9041e01487d0820300a43cf40fd8052158a057c0291089022e014883c811300a42b240498052157a022c34b0285001616c8005011200b4022824d111607bc139812f04f501160448045000a00c416c819d034a1ec40bf8048811300a43dc800505b2022408383d7181602bc13a827d0216065c022808b049e113c55285bd0235022e014800505b2022408383d71816042c0cb815f00e60974045808f17ea10ac6348c610c0a04ac3ae8aa5121a131422240af800a0b64044810707ae302c085819702be01cc022812d120204045fa801f01fa3184681812b154a1314525844f085602bc21e8313026218143828c68826300a442b412b805201142de863d02560534428412b93ae18143af87370ade1eda08dc63d0c0a28843af884d0e46331a083c3290262041a05dc83f0236211a044c2d9049a0014044819102c204ac2f5827a81130b644f5817f008a00143d880498c7a1eec3d684a9026d011616c8045049a0224503832111d607bc50d80610a660c2c024408985b20114126808902c207bc137832881130b640228249029e074c2dc83dd017627ac0c780890a6104be07f812e829f01140a780bb031f0b641268549031a026a05dc2d904f603fc00285eb025604ba055c0050156181c3af88c90c3e283c05d40ab805202aa0a7c2d904f601141248005031e17ac095814e831f0b64022824913d6053e044852e8157212c41989c7103102261138d6a808b0b640028045032609ca022c00505b202ac09881f303de011413a827d154a13140cb87bb09c600a400280891aee10743dc86070ebe2324531861e811300a40168073000a312c295817f0a5a181c3af875d1192243430f8445011101160558005008a030c16c813103de302c0f98aa5098a1eec3d884e3083a2da4127814f0c0e1d7c3708a6308fd053e01480050f62212c611883310ea283a09bc0290f7104c619481af003a2402055c2d9000a042c0d280aa821732fc09540ab8052001416c87bb0156042c096809304ea10ac13e81f90b0e28843dc410b800a0b641eb8c0b0156093c2738aa502be067c0198097083211340858c9b1736040c1ed83df0a65042e4758ded17a502ae2738aa5033e001416c83d7181604c404580ab015e042c01941318052001416c83d704ba302a097c009009104ae13982e704f5042e081810b1476001c475412780160b742118713061614cc5958c0b044e13e208dc0290b7a07b442840d98b0203642bf409b89ce18fa037c4e71939015e324802995aa00a402b87ac80bb330441c40578c8a1ef402b87a9185a31a4037805d09f619143de843f00ae1ea415f84630f12026c47f87a701b701f44498ae4813719143de855708360fba037c41900ae1ea456a86450f7a106c3d887af099230bc036c5950f65017656a86450f7a0174037874100d901be322805700de09443d3825500ba1ea456a87bd08321ebc3c487b31ab22b0c660406f8c8a015c4e5405d88c62b54435806500ba1e92030c15f0391017e33a819880af017c02b86451bae2b5202fc05f0f69015e52a8ad504a61e9c16280610f061e1c35d86c30cc201bc04d80570a72046a02bc0571889026e12987a7058a01843c186c3122201bc06d80570ec621f404d40db80ae1d8c01482530f4e0b1431483c900be06cc40a84090a721f146a1805700be34940d983c904a615f426e406f84a61e9c16280610f0223243c189850052017c1e4805700de036c0d98811102e20544078cd70c3618745da89ff0ada127414a82131261036e3d982530f4e0b14030878100ae2324430806f0f06261402f83c9013609ac48c849307f1026e20d8463130a094c3d383c900be015c27d886b14820f4a037c057123d018602f8057073d017e030805f0b0e026c037855704a60194643832d08320c442a28487031d026e02f80570ec62b5202fc06f0832015c030864515aa1ef402f87b110fa) (q (ReplayFast.packedGroup 6 0x45459f864e80eb09f42d280110c0e1d74457875f0d9201d44ec84b31b4a2d442de8c890fe101d630387690cc21d7448688af0ebe1b8409240538022181c3b3868b0eba243435f875f0d721c941198ae500ea04743ea88410f461fac41581ef017221b45b1826500fa0b04635867300a60ef4333411d84fa181c3b486610eba243435f88af0ebe1b8409284b301c22d4408e87c70fba006400b8597013d049613e8c6b10f60ef408e826518ce0ef412f856716f6132456585bd03d60cdc37186ef0e320e842bf411d859e236c15540758022181c3ae86bf115e1d7c35c87250466159c57284b70d96189c0728587024a01d408e84b2824b181c3ae890d0d7e1d943a5875f0d721c943ea88410f4620343f5882b017221b42468b6304ca0b0461c85d7081a284208ec0e500ea0adc062c9f902fd01d60bd82cf16a2235c31787c70fba133c19b886d129a01d418d40c187921f54420884f12fe1faa05dc4b3115e1afc0f789690175017e02f888c81771f3c3ce87e5109e01f4667894c8023190c0088af3097e04dc05d876d0716019c27282a9054609f42328ae5074e05fc21e801306262ac4062872b049e057456280c1048e333409d82b70db20f4a062c089096603142bf85830b7a2a242938d3f0f7a040c6d2813b0db103161e48ccc8177190c05d801115e612fc0628419065e11840a4817f087a10742d582290266062c0b0815a818b02ec11a801115e613941de82a304fa04dc10c841906062b9409285670c161d74457811d0c161da433087650e661d2c3af86e10d921c943ae8265018904763ca878f145a1e8a062c90d068e21043ff880d10560af415d8673005619dc090869d0d6a047417c81ff16fe05ac0cd80c516b2095c133411d8ce60bbc09f83490bea175c1a5811c868f0b2416382bf10b61fc43778b5700ef01dc38c430380222bcc1de827d026e182c3ae8769115e198457282cf04ca0aae17882ab05e50b3e3ca8b510f450aae09e835684cb182c3ae890d08be20344158347098e110a05dc643002209945728af3077a0aac1518137083212cc305875f0eba1b2445786bf017607be3d181ef0fd502ee31788db16a216f42e787f111c621e40cb80ba84cb00440a4826483df1ffc4af882a82932bcc25f82ab065e10540bf8ae5001618941f082cf07fe00bc0a481ee84cb106400884e5054604dc57281258c161d74457876907a620343d187ff1056049413240118a2e004208dc2e70b09004600886cb00d2189c2c38a15023604dc230843d06060c4c16fc1650f6607b645585228023190c008811b00ce07b2008c11b002207b625b846109ca05fc21e8c7d065e25ba008c419002101260cf865f0782001a008c13700222b94305875d115e0f4c3de4011823612dc230817f00d204dc5fe84e507760044305875d121a0b7c2db83dd07b207b4634839506820124223835d00e60c5e65589ea85bf067c32f83c109021224003841305bd08ce5728c690c0a1d7445783b30f79072616e80088237145c32181c9142a189c2c386cb00d204dc08d823302ca022427a8ae518d21ed46d388050c1e210208dc1c9142a189c1d3811a8393190c0e44265909e182c3b2874b0eba2104666858916f2048405a8317076209920e4c419077613941eb81c903250f5e1dd8ae5026e1394305875d115e022463484f512aa2dea1e9c3d3104a2d143f843d396a22d9c5d543cf80162b34004802d14360f021e4c60b0eba22bc1e3c3b307590eee20c8137076f0edc3de43a780ce11941d3843c876f182c3ae88af075a2b941d9c4c919a50eb641287dd07530b144b4438b80ce0e2a1d3c30b16f90e9657288e11795046e365806903c5036e09686430f7a106406d811a871f0224293817887170cbc23443798832046a1b3c5010b92229a1b0c64f00fe061411e4357827e2dfa1a2c53302ca25b208ac2c1022906a60d485e10b010cee5cf8250866f173c2b541fb8bb607ea196c57f04a6008a13dc8af11aa279c42d42778a3a148c28381c30711081606b895704a107ee12c857e830f1fa400287fc81bf0cc420a83e104ee1d4c13d80dd01be00cc0c3820503f50b862578c830491069664f81a51a8a061c556808f05c10c46127898085c3054409842df84de13fa158c25b17f909a65fe824b8926279425d81750e52340a0f9c33115e5078e0a1822e83ab093c53381bc80bf078c02f41b1845e08b46f6806184f232cc03041a1805a01841e0415585462e9c4688ded17fe08ca095cae9181102ee13182690506032442d408b8116190c31e84e302a9022e04885870f4a190c31e80bb0116233460481bd0c76262a045ca4b016204ac5528c2508321654045881303230a14378412b8c8618f42c380b10bbe28c45b08419032216cc00581610b060b9c00f8ba504fa165404586f1102502ee52580910c7a02ec2ef8aa50832206c3fe812b108e20fc280863d0b0e26ec64f857f0342052c1cb82b107fa0e9c1fb802301ca18241a4875d0ece01240f98cb51016128c1a286708177292c65880330c7e024c05d41a7904a162c41440918c8602420c6c8250b122082048c1a70f4a024431d82e105be0014058863d18de06343dd858706220cb4301875f1192075424b87ad036205fa099c133008e092a196c30f0486062c2a5817f0086100c19b82b3045d06362aa8887065a) (ReplayFast.packedGroup 6 0x400f88171012180c3af87251b262544249804b17fa2cec2c381651509007e00f87bc8093189c4f284bd0091007e2e0804f001e000408680e70ec2181447287d90ebe1d943ae8733115e25a44c9801f0246201c28483c519b2047438640e7807e180c3ae88af01f608d400f86030ebe1d744578979099a25a409185c10eca1d2c55987331326039c3e68cd914e204760ab855281f7180c3ae88af12f213344b485c10eca1d2c55980fa821b170440087c50ec21f6c30288e50ebe1d943ae8733115e25a400f8123102a335c16a870c82171d3440987c50a06042630289750ebe1d943ae816902ce1cdc3a588af00bd013e084804f0f7a1eac08085c10c060c7c3af87650eba1bfc3a588af049625e45fe84cf099a161c46585f501ca2dfa080c0010f59013e000804f001e00042e0810d020220143ab876102161f62080c0010c061d7c3ae8725115e15a44b48101056e04564668154821b1704000874d10261d843ed810b8a060a8c30289750eba0594457822d02c606d2084c03f001d007e64f818b003e15542de862f056e328412380b7811e04c200fc36508a20c5a008cbfd11960a8c0008c9f13de2f4c0b98dcf00c608b44688143056e18bc65685bd15cd003e09b87bd000202dc00786030eba22bc3b2874b00220474132801f1006209418f80e6803f2d9c3db400f8f6e000400f80b70c061eb412d875d115e1d94375874b0c2e25e42e08969056e01f43138c6b077a04243e38803002a26744c980e706de194438b83e906ea19944c1800e8213096c00f80010c061d74457897912d20adc03e862718d60ef413e81230b8202dc3d687650e96234c08487c3133a264c42d8651055a0164189834482130004301875d115e234c12d801f12d20adc03e862718d60ef405b87ad0eca1d2c07387a481f72a4c073c97912d2048c2e0813280fb232c312807c8197094412d88cb0c4a035c13a8cab04de19ec04340b7826e007c0008603016e1d7c40e81930dfe092c5fe880d0002207441580e7109e2efc301875d121a1afc3b2874b0ebe161c31183b101961fac05a84b904c2216c33b86a901f617f4287836081f71d943a583b10ece080407d810881970bd406541098eba24343f580b50972084433b40fb862a0e741a18670816f007c05b89550c061d7445782a3073e0adc13a804d01a32dec3d7404d809a0ac205bc603003e02dc3ae88af0ebe1bfc00083c7023a0bd412580cb85462ff44658acd001a034407d89e11b9e0c3c085810c816f0004301875d115e0a8c12d82b10b62232c06b833d11a201845e982b7045a018c46b862f016e050c26285bd021225cc1fe8086803f097c0008617026e180c3af87650e4a1bfc39980cb054604544eb88ad0326332c0928165045a2cec0258b0d17fa2a1c00f824f0165049628f88990ead032e09b86030ebe1c94065804f0eba22bc35c86ff027e04b408e81250bfa2a0452884c911aa174c5818a7b0ca10496301875d115e1d943a5875f0e6e1c9409282010eae226410d8950825b180c3af8725019604b42818809102e0054146413f826e180c3af87250196013c3ae88af0eca1d2c41d88051042204c1368ab313822354099c993002a2674334412d8c061d7445787650e961d7c39b86b90e4a04943ab874d11320c8c0e2819d079a08e438b41258a3e05a40b3805f101221cc40b405f92f225a42e08bcd0246017a027c04f1999045600086030ebe1d7437f88af022a124c4f2825b033a013c08e8b0d00961cc415b86c4823b205c5b3880e822b0a8c0008627150e007c08e824f022a08bc1e782f50085047654382a30c4e0554059822f167607d4121838e822b093c12880890b2502ce6cb8ded1599007e15186270b0e000430187690cc21d7445787650e961d7c37f82190202007c2fe8a810a06213c4048ccf102e1f944a886bf0476285c584827b110601fc33f401f8002180c3ae88af02020a8c31385870ebe1c9428e851f009e05941e3822d167602dc00f8a870546189c0008115016613fc1ec84170b6e00c4128819f05d504566cb8250816f02dc0854101907621041d487e081c317642c080d515a22dc444385be81b70ff458a40c984160e4a060c0c9064d02ee15d8ad28173165c4b0409f83ba0c62001c0030602295a03ec0d704e900063218419000101d651a884918f6213a000c001026d013606b88ca80030004572817f18d2180c3ae88af121a01343de8075142613242de834112e6107a03acb7b1ace18ba035cb51116a208a008c0110f8d0136572817f18d21ef45a884c916ae0adc1bb829e80231f545b387ce8003190c09b84190f7a18143ae86bf115e1d7c1db8011013a013425988f70c5e2b945a884cf0fba00043f8404d80d62b9200fc4c519a50046008801f025a06b43de8379020e081c1d28100803f106402684610022007c03a83330b4a10e43d240758f7a0044302875d15ca1da433086bf115e1d7c35c8725003e12dc03584b301c236941678b510f8e1f743f8886d178609fc4a5809e80d731a4029c17f09921b8a00fc04d08c2004425b8ae501820ccc0bf8c69087a01ac554801f0c0a1d7445786bf01760f1c48d836a809b01340d680db0201013620c823315ca004425b86070ebe1d7435c86bf121a014c50a827d00ea1f543d1880d0fd620ac05c804d00fa081c132823d10ee)))) (q (q (ReplayFast.packedGroup 6 0x2dfc07b828f007100d6007800d00760afc30187650eba1da43a588af0cc21ea400085a5058e0b2415b8125006a2dec3168803101e133418f8a1f0cda216c4f2869b142a2ff413e87c7002a2dfc07b803985f236144b640358b4a0adc2de8a470afe03643568cf711a205dc550400d80760b1c15f82c9001e00040068039006a1fbc3fa87ed0c060c8c3af87650eba1bfc3a588af023a00fa01ac2b705920b1c162800d01720004301875f0eca1d7437f86b90e961ccc457810d143e27940a7803f0c5a00d426688050f8619dc32b8673023a294437d831d027e032453d4035943e00fc00089e5029e180c3ae88af0eca1ccc3a5875f0d721bfc21f8617140a030c08781310f96005416a831f08be00d43338b7f10b60a3c07b821c82630c8c1b3811d09aa18b2087c8390f9a0c8c00a811d0519043621f82c5058e0b243f087d90646047413580f90c5a13b426a8501157102e600087db0c061d7c3b28a1f0e4a1ae439989e5029e1f1405c80c3140902e6409886d100220542148ab917ee02e442d86510aa60a4459f40c38bb60b8408781308073003c01d800d058e0afc16482b70ace00042de85cd0c560cdc339868f0dde030c08687f50fda180c191875f0e4a1b8401f831f00710436007803b056e0034073c5bd140900e64a882ad00720d242418a7710e5030e50287ee801b0b1416382bf05920adc00086030ebe1d943ae86ff0e961ccc457890d001a039c06187f50fe204343f640c38eba243445787650e661d2c3af86ff000204cc061880510061f645bd825b00aa201c28088a510a619dc0a787c3019208020a7c2a302aa278436540c38eba1d7c37f87650e9604cc4578733143e27940a7882116f601540fb883880ab17742ed80c300a9053e4578323023a18b426280f9021a13541b38822826722bc0a781331005053e4578a1f029e2084099cb7b0265053e191812d023b294431682ad099a19cc5bf83490be9043619188d5055a19cc07dc349130d039e00088011026203c6c08d2916f603ec40a80f90bba176c061c27100650036301875d121a1d7c37086ff0e4a16f42e385cd0c560cdc339868f0dde03ec00687f50fe204343f6400d856e159c099800d100a200c03bca51046e01dc222400d948e0c7c006857f072e2b4424180e700722542006c56710ce21ec13a80c3001a0bec241410d864625441568a950692056a07dc80f0fde20540998a130682053a01dc00f000200ec45985a50b7a15fc2c08cf71542057c64f85a50b7a16042bf8cf71542057c301875d115e1b14128403b807622ca07cc25b026601562ee85db0066037404382530aee31b201dc001001e1eb401d87b30c061d74457811d0b9e173419b85c70b7a043402a8673087e03ec3f680ef963a021630287690cc21d7c37f8a510506244c179849901de24e202ac6570df619cc21f860501f61d7c3b28769100e1bfc3a58661026602143c88a51055604fc07c8054827f0d2408cc40f16fe17ea086c5cd0b9e0cdc33985c70b7a043421f860501f61d743f688070fb21afc107813e821b17342e786770ce60cdc21f85c70b7a18143af875d0ed21c9435f866101f6201c3ec86ad13ca04fc2fe8211063a1a1207dc6050ed219843af872506462c7418f82ad0ca20d244a98a848077000400787ad0b9a171c2de86030ebe1d943ae87690dfe1bac4578661007620144108b51026627043fa8337147e039c1a0810d12f9039e0448aaa8077003c00087ad0076180c3ae88af0b8e039c53e89c11046094404484f081cf173c2e685bd0ace185c19b81190c061da4330875d115e1d7c39280fb0d5e19cc30187690cc21d74457875f0d921bfc3928b5116120d240b087ed0242244c00c832503362484073851c82c31a7c3b486610ebe1c941468873150a141c4a9816a8233180c3b486610eba22bc3af872502f603ee0b088028077180c3b486610eba1afc45787650dd61d7c37f85cd0ace058c07d833700761fd440288210fc2083c51f810d18b503ee07d89c10fb903ee04081188077180c3b486610eba1afc457875f0d921bfc39285cf0b9a0cdc33b86a900761fb43ec820f13ba1b5c100403b8ce6058401d80fb0fad058e301875d115e16f40b1817b1041058e301875d115e16f40b18a7d02650206269808115c1058e30187690cc21d7435f88af0ebe1bfc39285cf0b9a16f419b8163100605ee5a8813282c70c8c38786730c2e0584584870316a200ec4a8828d069212943df804b150a0ef43be4161864619cc58e831f055a2dfc2ea834904ee0bc201dcb0912a20d2401d815b951621ca0a4c867065904fe044828082671ab4096c12d04a631ac1028022825b223c12841258b4a013c19d825318d5047653e803e821b2c242208371122503ee19188db1326270415689210056216c33983490d6a2a1443981b701cf17f455d8a8a801f003c3de404f84b6189a007c00f026e007e301875d115e28a2008c8b91b01003e09b800f0002007c4278809102e180c3af87650eba1da437f874b115e1984027883b007e0c7c53e899300221f3c00a845f0cda19dc5bf86690d360a3c17c814110d22b7c18a80c8802300fc53e824b17fa00442c388cb12aa251c07285f5099a2dfa027c001003e205c40486030eba22bc3af86b90e4a213c30b804f0f9e0054436828d063e29f422f8560809f) (q (ReplayFast.packedGroup 6 0x1660ac81848093003c00680591916180c3ae88af00021c541b689c1083e0cdc34f84d10b9e19cc31586030ed219843b2874b0ebe1bfc3928b09069203640244059801e01643d7407781de0cda02cc8b9138214d40088567001a0db40008059099228fc5d987ef0b9a0cdc377807680b300044e085cd0b9e19cc02c82190c0a1d7c35c8d0b01b208e41a440498ce61bd41a4804880b304044e086030ed219843b2874b0ebe1bfc2e785cd0ce61bd419b86cf04b616f4006836d0c2e0164128814b12e6062c1a0854f029a26c41c084c50c5613fc5848bc30276046405188df00320a7202cc6030ed219843b2874b0ebe1bfc39285cf0b9a19cc37a83370d3e12cc5848bc30093046419282f703da147428380ae802f216c339865106920c9460f400f826e00442b38617011a0164024801710421f2c303875d115e2dec00780b3107102d61e58b388167181c3b2873310a61d744578b6f0e961d7c35c86ff11aa264c42d86770192080453d850d130e193c1108a91079a0eba00bc04900b20234008800d06da180c3af87650eba1d2c39988af002e1f1c316862f1326077416482c5014e208c15789f7078a154a053c7250d7221b437f8535001e117c42d86570cee1ba41aa80a70bfa2a2c53d822100a2194428c84950869029e37f87250e1a032418e83050a4211e44c44017915e00341b68b7b001e005a015c25307c1005e4578b6f0dfe23543178993058a00ac33986770d561bd407d8017055a103c18e85f30a2a1c3404f80c911da1f3204fc157030501260468011000222e4024862f056e0b1450f886f13ca053a02cc08d00220004409880f00b21f14302875f0eca1d7439988af16f62dbc0078429102a14f44c9809e811b097c008800d06da171c2e685cf011a040405388211072003c30384c90ebe1d744d886e1115e29f45a880038cae000c1a940a78c061d7445785cf0b9a171c0538823151e180c4e080d90ebe19cc1a486b90471029e2e785cd0b8e097c2b3836d001e29f419b86ef0f5e01de53e860316a213243af875d058a1bfc370890d00ed023600880010092023441084c90076188c46b82b7058a053c3f0408d80b20044024800d06da00ec2c38867117203942e785cd14fa19cc302875f0eca1bfc3a58055064a12540f6895b0869016600880490002203c01d8623117213245a88915056e053c3ed40498546096c15880490d9615e406b827880930ac42d6812c80230004006804900b204dc3de80b306da004404687f91756180c3ae88af0d7e26bc1cf85bd06be327c4b989270fc9023645c85890b82264c4b482c9011900461c6801080b301240068001014e1ef402c84730372041c6d487a880b30164059c26d1161016602c8817104a1f3c3fc8bab0c0609fc46b875f0eba132435c86c9115e07944d740598b120162053c0a70f7902be0b881ff02d5029e09b8049014e180c3ae88af015e20ec68b8968815f16243db40a780920034000821900b2205c41d88250ff22eac301875f0eba1da446b86ff115e2354090866109a60b3442d80a38d3e2c244898019064a05ac0f6405980b2345c053405986da170430288e5171228443af875d07ce0f0c2078737115e1bd439d83d30dda0efa024c7bd00920162046ca1117120fa4192848e80b3097c02c805f8f6e16243d94059826e181c3af87650eba1d2c45787b70e6e17043d285f503fe1ecc0ee805e8093016415180490002003402c808d12aa275c21f825f06da028c09780af07d602cc4b4894507561e0c3c0878506a2261439b874b0dca06cc2b7899d0d5e2bba059c001056e04540d640a393ae10fc1b680010146205c41d88430c061d7c3b287250e961ccc28e85f311e60f9419282d3081e1b9c37c40a38146029e45c89688147000415b8ba7022a065c27687390269023615180a313d202d459d822d0166029c046899b06fa327a05ac0a313d20a8c03081d1034200fc00381788093161c02440a3854601261588049193d01660068001014602d40c68059109e162442040598146000400680b50e5e1d3405c81370c0e1d74457875f0d721bfc41d826d0b1e16345b788d5132619a442d8b0714f6016434f8225041605b205cc1370c0e1d7c35c875d0b32165c11c88af11aa264c4e08668816b097c09b80b9109e2074420882b0faa140c666860512ea1d7c3b2875d0ed202d40b481670dfe1d2c486866107622de418e820d01922bec33b811f161102e605c882510422a0408487c681730db43d980e701ee180c3af87650eba1bfc3a588af0bea17cc5b781fd161602e207bc10b102d039e1c68a8d01b3180c3af87250d7221b43ae88af0dfe173c2e681dd13820cdc33b8673043e0164028831a817302d424740a3826e1ef400082a301460adc1628ba717fe08b40da87a68147181c3ae88af12d21eda02ac6f5027d00ee1518bfd13ca068c1da4039993e189c4f284bd02de2e9200ac2a3002a26a464f81ab09c100360068136801f096c0074035990a327a006c00d0f79003e02a800e802b0a8c051400f8d5a03e40a4827104de0a9c06b835a801b00ec15f87a9006a003c00685a500760adc09280e7002a0dfc64f81a50066291c17e80c319c9005616282c7059200043ed87d90c061d7c3ae86ff115e18b4266866d10b619cc34d82690c061da433087650e960c7c54980150cce) (ReplayFast.packedGroup 6 0xb9a00cc56f061a15ca00bc67d019a1c3200ac2e31492002c173400f828606c2006c81716f2204a001c5d901aa16042df8b71188233dc01a8ad08003190c09b8003001e003430b8001002a006400b876b003e1ef401285c70c0a1d744578cf91afd00963fb80250f99007e00c802b193e00e40f98c84802f00340078003002a00640008457003e01d44aa8d01002e181445a88e50eca0adc262873313220d0422a808f0051007e001801500020034007836d00321ef44aa801f002d00ae01e81bd0b5e0cc4642401f887e181445a88e50ebe1d943ae8bab02461cdc39988af0a120f144b2899102fa079c32b84d50dd2327c1a88151073a15d200bcd09002d0056006800f0006000400a801f09661ef445a87b4803f1694553855905d2176c6d08423007e0cc41738ac4802b0004001800f001a005425987bd002f2554459401588ae2a9c2ac835f0aa2104464f83a3005e266c04a85b1119627940a381028003000c007800d0002169400b803b00aa339400a8ce106fe17ba00ac125025231ac153833108b2001c5004001801e000c0068015007e006400087bd087e0db44aa87b50c0a22d43b288e508be0adc0918733003e05f4051401f87061ba416386568003003c001800d002a00643de82a300021ed445a82b7119a23446f681888033156455b40158f7a00544aa804d0c0a1d7445789b90f4d00560068003001e0ba41988c6b0ab20d7c2a384f2800704dc3de800f001a000c00f80150032181c3ae88af00d6107c2648d66803316942ac81e11b420cc41958ac505da0b9a00ac01f001e000c2d28567002a0034000861704b6013c00c827d15e600ac01886070ebe1d7435c86c9115e107c02c8d7f0c0e1d7445789af0fe202cc3fb40598b8e18ac54781e50fed00c612d85a50032013c2ac81e11b421c2c562810504a20ad44b8837b039a13fa015c0011a15007e00780030b4a0034092803b00aa16f4303875d115e0342001c01f04be00341b6802b00061eba015c00d001e005401585e70c0e1d74457802b04b60e7c15b807d17fa013c1528c6b082a0cc406f825507c100ae0658058802b005409b4019882a0cc401540158f7a22e400c82e50966003c00a85a5001a369447b85bd098a15fc2c0807700d615646d08a2306122dcc01882e680ef16942c0857f009e094c12c81cb15e6008c1288753020a03fc623815f0272368404c8385070e097200cc00f002a16942b38513001a0db40008617024a00ec00b80191092207441587eb0faa1814103875f0eca1d7437f86b90e961afc4868a7b014a034c45086730dea1cf402a85bd130e02d42d1840f038101562d286ad0b0227943a980a914290126103894f0cfa1434329807f0731006600a800f024a005c12f800d06da000c3ee8b1b1045005e00785a5007600342ac81e11b420cc463587110769000e30384c9132a1d7c3ae89b10dc222bc46a89c10c62264c0014015801e003400a84b3002e213c41587eb0ffe181c107875f0eba1da463d8a7304c21afc330874313ba257c03f86530c9e1a6435380490309005e45c83d31b4a12cc45a89550b8217342e780550ab220943f287f909d2181c040820f04621d7c3ae8769066e1d3c07286c90d7e198434786af12261d0c4ee80eb003205640cd40158f7a003c00b80770792005203bc955009a18143b2875d0e6622bc1d68b6f0c6a214c26886050eba22bc45a8993199e2a4c33b80c918f5013627688b2802b096c151804d056209d465980151599005e1e4800d001e01642ac80170a6a01543b087e50c0e1d744578969056e01f202cc04f0152078202ac5c10b9a173c54688250fca253c30380810eba19dc35f86a900b2300a00bc25b054613a402682b111a20cf465980158b5e23743e0800b0772021a007c137001e1ef2008c35f0aa9003e00a800d0022003c00086050eba22bc02a80171a2e18bc45a85bd011a20e200bc0010c0a1d7445789930eca1ccc3a5875f0e4a10fc1b68077135e18b46c0862f098a0b2404287f7069e0fc426a8677002e1b9c24c82d30e05021604683910d1901de00086050eba22bc2de85c70b9a02343fb87151a1200fc53e808480ab18143ae86bf115e12cc47b8da5116a131402a87f50fc220e41cd874280ab22d4302875d115e236c4c986bf087e01543fb87150fc6083c1688076810b021419b40558b7a236c1af868d0aaa01cc01f817d14fa08fc19b87db010a1f5a00ac7bd001e00fc00680010c0a1d7445787650e6610fc1b6845f14fa264c33b86e7002a027c02a88391bd622d41c182b702fa0454051c247016e093202ac2350c0a1d7c3ae88af1326117c53e86770d521d9439980550f69027e302875d115e027c3f089b91071027e302875d115e1d7c4c9845f14fa19dc35487650e66357c31782c509da015628088ed013e1c3200ac011001e0034302875d115e005402a808d0b7a26dc061408d86be2b9a02ac011001e005400686050eba1afc45780551a361f2c3f084c5058a080a02ac00d0022003c00a835f000218143ae88af007e264c22f8a7d0ce61bd442d868f04be1d943a5875f0dc21bfc21f836d00aa16f4316862f058a2a4c05387da80ab15542df858118ae16142c380e5072e04643d68325092a06fa00bc673002e006402a400f801e1ef2024c1fd118a03c46d6400f826e003c6ae80490f65))) (q (q (ReplayFast.packedGroup 6 0x752009c01300ae0124058401380ae02c402c86050ebe1d943ae876911921ccc35f890d0cc200dc00980310832112401e828b008a26cc582828518b2033c05d878d0fba24144d388531142143403d40458f22135c3ec403d8f1e1fb43eb848d0fe1004e00b803700b218143ae890d007a03f400987ab08321ebc0428045134e1edc03981d7125900de00b86050ed219843ae890d0ebe232401e8057016213f401887a900a200dc3da405180b200f4499858700a100de14580b1093a199c14280bb0f1200dc33988a118d1016601e86050f52005c199875f11922c142c384c2807b18143af875d1192243454f8493007a0164109805d0b2a187404c8cc10fee1e3c3f6848d18d1017600b846500ce10f418985950dba021202cc03d00ae02c4302875f11922a7c24e849b092601643d4828b0cce01743af88c900d61da4330875d121a02c4037807510420a1401b88a1017619ca03ac2450ebd01be00e808b1609016600b846500ce2bc421e808106160ce201ec057016218143af88c9153e127424d872502fe052c02c8213198200f202cc6050ebe232454f849302fe052c1b680570162127424d872500b200f4145865100d60174302875d121a1d943a58c690dee2d8c45085cb081e2b6c3d9406b99821e6201ec01d0fee1fd428088d9007a0e2202cc01702fe002c3958af1071611bc1278bff02ba09f402a82cb13761962028c01702fe03f416d40498f5a06443d44045813a015c0588509009218243b2875d0e6624343d787ab0696228449d8201008a269c0f484cb042e1a22027c4fd002d013625487ee80931f5c3f880450fd900e64cd88e6806f0af45de402b917225da012c017066a169c261401d8432005e09b87a50052009400e8293002e18144a0875f1192218453c858700ae02c424b80b9102e176406a8b01006d00960128017083200e403286050ebe23244308a790b0e03843db4025804a00e400e82930a261fac103802b11822f64510859b0402054c05e402580922b9200ec017004a0074026804f12160b640898004809f009400e8293018500760128017052600e4026804f003a28842c38ced083a05fc0d58b9f0cf60ed404382e6809f013402788bb0072005c032829311920a1c3b88a790ffe161c07087f8809f00941498419009a005c4a0849706c62072026c02500930a4c30289410ebe1d743b4849d119222bc330829915ee00be4c980d0804b2b9401f80b1002e18143af88c910c2161c012804919da00bc06e82d7015d012605880250c0a1d7c4648a7905320a4c4a08861079a161c3ae865b002e077c15b80491b1a23543d74049902e00bc06e80ae804b18143af88c905320a4c4a08861079a0a1c32d875d0f7a02a401287f0806f01bc4b380db178100d60588056802f04dc00b80570f4a02c4027807500fa181c103875f0eba1afc48680d3006a016445080a5009219da01ac057002e00e40278075009a01dc3d28607006a1dac03e82070ebe19f438680370a1a181c3b2874b040e2304063888500a2193c51c85cb03b1013e02680570f4a02c405a80570f4a0a4c02680170072144c0588607006225043af87650ed2125c24e88c90d721d2c39986610fb60a644308c11019e013a026c0290f4a005c02687e3040e0a4c01c8607118235cc3af816500962324430822b0b0e03f4297404d80ae1e9414980170072144c0588607006225043af87650ed2127446486b90e961ccc330829910c219ac0678419009a0874027c241017d01362fe820701922b1c29e4017802e04da01bc27d04fe0c1c0274017802e00a201ac7650e6601d402b87a5013e0254046853b0069005e00b80570f4a02c401b80b300ae02c43d282930c0e00c44a0875f0eca1da424b849d11921ae43998661101e0a64430866b019e214c064804d0e1900de02b87a5002e02c405a80570f4a0a4c00b80390162181c01889410ebe1d943b488c901721ccc330829910c20b6400284e30b0e033c31f8a3116c2024c0be8543068203a464f8457031e0e8a00bc0570f4a00e411a80b1003a106400b8075009e0164303827f041222143af87650eba1da403f870d0d721b24375890d0cc21dac3a380c1017605942998313066601ac051871f06e6228401b80a10d11005e20c80570f4a00e400e80cb00ae1e9414980390162181c01889410ebe1d943b4849d11921ae414387710e66198414c87f1019e19ac42980c91ae6087400b804b02ca00dc115871f0fd9007600282d9016210740bf89a113f228042ef808701fe0b9c00e40cf90be033c0798650804f0fb401340d188be00c433440cd81da1d7a065c3690fed007600e8022818722ec05cc8c9166e02a203fc07f00ea142401a40a981521f1205bc09305ae092205ac0750167242440a40af94020942054c077050e1fba000c001034d00160008004814f000469740a3800212c204fc00110a902660008524812b000468a408d8002268a043c0010d79021600082228103000415940578002015a03fc001109901f600087e880ef000440d40758002211a035c00110150166000882880ab00042dd404f80021ff2026c241043900f62d0861d0386147a01dc297042900e63d987a5196e00a201ac0010ebe1d743868d95040e061a018c59b093624ca017c1fb19d100ae14d8a99128100a600087ba804b23546c6401f87a2) (ReplayFast.packedGroup 6 0x18143af875d0ece1da437f86bf0d161984006808d009637b44ab8275056e2f041f18c9f166a20543c987db084e00ec009803118760604334400d80ae18143af88c9001202c413e8a688017002402b80b1000e0004008800b05ea00342d3806f09f21794190400d85b206a4595809b049a28c404480468013004400a86050ebe2324003800904fa18742c38084801300440038057000a00040a1800d0162023403a806900b2002403081c900810026058827304ea06bc020802d0011005602b80070002004400e8015011a01a4012802300ba005a00ec02500dd006e0008c9f0832002c0a180728017000400884190016169c64f806f00e601ec12189f88027000409e82c300f20bcc13e804b01190036010805d00d5002e01f8c9f06fe002c048801f173d001e01480130ec6001c02b8011016228840028933052a18143af88c90e4a125c40982890d461f6c369800c8027001c02b80b10ace004c3d640078022015c00d801d000a02c4000865904fa050c03a806517fe01840348273000e05fa00ec0b1005e17640bf80a7148e2174003c2dd000d006e02b80b10022006c3b189d7000a1964302893304fa1d7c24b87250f5a01d40b2851f0f65006e02b80b10ace006c04c80130699006e00880570c061d7c39288c900da187413e801702ca1ecc44b87b4802f01d400ac2d90189004e24b801104be180c4a087030ebe0a5c14a86ff11921b8459a861b0796006c32a86f30d262b2417f8026800300a401a80010132000403384650c0a24cc3af8493119210f430e831304fa021c02482de800300d400b80110b0e162c2cd859d0002004c00a86050ebe2324370801d008a00d42ce859b0b16207422e805b166d00760338036802b00d400880170026161c02f8d33005e0252009c0010b3a00d40098629002a0074264860711ca1d7c01585cf11922fa401c401d80261eba00ac001006a004c00886050eba22bc1e380530f5d00062c380170022007403e800119da34cc019808a800300d400980150022005c03e82350b16161c04e803d011600cc00088170992125c49c88d715c2117c16482c708cd00ce5808ca7143a00ca01ec011002e01f400a8595006a004c02f834d1042329c30184c9019900de0bf808f00b20cd403b402f8bb2051200ac04f002900ae2ce859b0eba22bc407881d0fb60b144c988d313822fb4334401780561eb401a8017095100ae00b801100ce119401589330926012421e833500dd00ae2328067002e24cc2498605087a1d7c18988c90c3a09f416f8086802f004c0178017005e01b42c380130022015404583bd006a162c2ce802b000a302c17a8b2a805700ac24b80928057004c407881500562072017c06d0022013c2c580510f6d005600880150079004e00984191266117401a4013812e10642c3802f007e162c2cd859d0026181c3af88c90dc200dc022c003102e02ac02d8940806f00bc20c80130c0e1d74457875f0dc200fc2ce859b0b1611744a0805b0fb6020c40e402f812e106401780fd00fe327a017c011012e106401b8587006a11744a0827d005e138c62a8c9f032a020402c8091067e018c29b402f8022025c01b8035013a106422e89410c0a1d7c3b486610dc2071c2cd802f052e195434d8045118a1ef401cc6050eba22bc026402f8c0a1d7445787eb052e29f40174037807200da04bc419006a025c04cc45d1265020e53e82970105025e20c8035012b0d3424b805f0ace166c2ce80938c0e25043af86e100b5020e51380d080fb0b5c03e405b813a24e407a801b0cd61bcc340822700b5005e3d687a70f6a020c3d7400f801e005a048cc85002d023e2618016811b078c00b408b8622005a00ec01d012102260938016810f258c00b408583f2005a040c189002d01fe4f7801680fb1c4c00b407b946e005a03bcd03002d01d60cc801680e7304c00b406f9736005a035cb9d002d01a6034801680cf019c00b406380c6005a032c22f002d016e00e805a80bb05d400b405982e6005a02ac24f002d01460568016808b050408b811108fd00f600b801100ce11943958af117fe073c13e8b9b18a210f455883dd0b06196201cc017049e3024535808f016e00e200ac0170e562bc40e782a10079004e0958016802300a400e80150026015c05880110c0e1d7c46480450b0e02440018de8802322f4008404980a2005a008cdc5003a004c02b80110b0e02440248d210b3633bc15c820f0c0a0a145f6875f0eba1da446486c90d7e198454e8263149a076c0dd874e808b011430d405180ce07c2026ca7d01a1000e0018016809303542ec8581083216fc5688b70802b005402480570026176400880890a9e14a4648404980ae004c00886050ebe232401a83630426165420c8b050fda1fbc57587f48023004c008806500ae02c41948017016215642ec81d3144631042a68a8906ba0d6408d4011802200563b18dc68023015c0588011002a181c3af88c9153e125c4614015802e004402b80130bb2084c302875f119205fc2ca861d04fa06645ff816f0b0216141ea80548023007400980570022176405880910c0a1d7c464861d04fa114c00a8b050099005600b85d902fe2bc44b9809706ba17fa008c5d901620d7c1b1801101c616fc2718581193a0f5400a4045892e23c201ec01718a20e2c0114013802600a201bc01701fa)) (q (ReplayFast.packedGroup 2 0x2402b80070022002c058800100360bd408982d91782000c03885a7008601bc046400b8052004402b80b10012002c00280010c0a1d7c464800d04fa02346f68279032e012c3b486610ece1a2c39b86ff166a1e4c3ed881719ae00ec14a80130b160062006c61f01561872005c0090022015c05880010016) (ReplayFast.packedGroup 0 0x4dc014805700220004058800900060014304875f1192003413e800e8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462742 : (runProg 6 (evenMask 217) (s2462742,get4 s2462742 0) p2462742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  intro h20 h28 h32 h44 h48 h52 h56 h58 h59 h61 h84 h105 h122 h123 h125 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u112 := (R (R (R Z4040 u20 20) u48 48) u84 84)
  have good : Claims4 f s2462742 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4102,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z1213 u72 72) u96 96) u120 120),(R u71 Z2000 71),Z3052⟩,⟨Z493,(R u32 Z1483 32),(R (R Z2301 u41 41) u61 61),Z3415⟩,⟨(R u70 Z668 70),(R u1 Z1653 1),(R u57 Z2490 57),Z3710⟩,⟨Z916,Z1831,(R (R Z2748 u113 113) u125 125),Z3882⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4125,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1293 u28 28) u58 58),(R u121 (R u105 Z2102 105) 121),(R (R Z3184 u58 58) u64 64)⟩,⟨Z529,Z1513,Z2348,Z3491⟩,⟨(R u7 Z704 7),Z1705,(R (R Z2565 u52 52) u58 58),Z3763⟩,⟨Z1037,(R Z1875 u5 5),Z2771,Z4030⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4152,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1348 u59 59),Z2188,(R u128 Z3291 128)⟩,⟨Z579,(R u32 Z1539 32),Z2374,Z3574⟩,⟨(R (R Z761 u8 8) u48 48),Z1746,(R (R Z2618 u52 52) u59 59),Z3823⟩,⟨(R u6 Z1073 6),(R u6 Z1915 6),(R u56 Z2808 56),Z4049⟩⟩,⟨⟨Z457,Z1449,(R u112 Z2260 112),Z3339⟩,⟨(R Z627 u69 69),Z1579,(R u112 Z2413 112),Z3629⟩,⟨(R u65 Z830 65),Z1784,(R (R Z2696 u84 84) u120 120),Z3860⟩,⟨(R u7 Z1122 7),Z1952,Z2847,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4108,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1223 57),Z2005,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨Z503,Z1488,Z2311,Z3427⟩,⟨(R u70 Z677 70),(R u65 Z1673 65),(R u57 Z2499 57),Z3719⟩,⟨Z937,Z1841,(R u56 Z2754 56),(R (R Z4015 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4130,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1307,(R u121 (R u105 Z2109 105) 121),Z3211⟩,⟨Z558,Z1525,(R u112 Z2357 112),Z3501⟩,⟨(R u71 Z717 71),Z1720,Z2583,Z3780⟩,⟨Z1045,Z1883,Z2786,(R (R Z4034 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z4157,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2195 u44 44) u59 59),(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩,⟨Z596,(R u32 Z1544 32),Z2394,Z3591⟩,⟨(R (R Z786 u72 72) u96 96),Z1752,Z2627,Z3828⟩,⟨(R u70 Z1089 70),(R u6 Z1923 6),(R u56 Z2812 56),Z4054⟩⟩,⟨⟨Z466,(R Z1454 u61 61),Z2264,Z3373⟩,⟨(R u6 Z638 6),(R Z1584 u96 96),(R u112 Z2418 112),Z3651⟩,⟨Z863,(R Z1796 u67 67),Z2707,Z3864⟩,⟨(R u7 Z1129 7),(R u7 Z1968 7),(R Z2854 u120 120),Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z4114,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R u57 Z1231 57),(R u112 Z2039 112),(R u128 Z3097 128)⟩,⟨Z516,(R u32 Z1493 32),(R Z2326 u125 125),Z3445⟩,⟨(R u7 Z688 7),(R u105 (R u65 Z1684 65) 105),(R u57 Z2506 57),Z3735⟩,⟨(R (R Z947 u67 67) u84 84),Z1849,Z2758,Z4020⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4135,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1319 u89 89) u122 122),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z564,(R Z1530 u96 96),Z2363,Z3521⟩,⟨(R u71 Z727 71),Z1731,(R (R Z2591 u113 113) u122 122),Z3787⟩,⟨(R Z1054 u69 69),Z1890,Z2797,(R (R Z4039 u20 20) u84 84)⟩⟩,⟨⟨⟨Z431,Z4165,Z431,Z431⟩,Z1405,(R u105 Z2211 105),Z3320⟩,⟨Z609,Z1553,Z2399,Z3606⟩,⟨(R u1 Z800 1),(R Z1768 u3 3),(R (R Z2644 u113 113) u123 123),Z3835⟩,⟨(R u70 Z1102 70),(R u70 Z1938 70),Z2817,Z4060⟩⟩,⟨⟨(R Z472 u66 66),Z1468,(R u112 Z2268 112),Z3380⟩,⟨(R u6 Z647 6),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2427,Z3665⟩,⟨Z878,(R (R Z1820 u44 44) u52 52),(R Z2724 u61 61),Z3874⟩,⟨(R u71 Z1150 71),(R u7 Z1976 7),(R u56 Z2863 56),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4120,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1269,(R u121 (R u105 Z2093 105) 121),Z3178⟩,⟨(R Z524 u67 67),Z1499,Z2336,Z3471⟩,⟨(R u7 Z697 7),Z1698,Z2551,Z3750⟩,⟨(R Z1025 u5 5),Z1860,(R u56 Z2766 56),Z4025⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4147,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1344 u28 28) u59 59),(R u105 Z2150 105),(R u128 Z3245 128)⟩,⟨Z570,(R u32 Z1535 32),(R u112 Z2368 112),Z3564⟩,⟨Z735,(R Z1742 u66 66),Z2607,Z3805⟩,⟨(R u6 Z1065 6),(R Z1901 u69 69),(R Z2803 u120 120),(R (R Z4045 u20 20) u84 84)⟩⟩,⟨⟨Z440,(R (R Z1423 u84 84) u96 96),(R u112 Z2255 112),Z3331⟩,⟨Z618,Z1573,(R u112 Z2409 112),Z3619⟩,⟨(R u1 Z808 1),Z1775,Z2676,Z3841⟩,⟨(R u7 Z1113 7),(R u70 Z1947 70),Z2843,Z4065⟩⟩,⟨⟨Z480,(R (R Z1479 u89 89) u125 125),Z2278,Z3386⟩,⟨(R u6 Z653 6),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u112 Z2474 112),Z3691⟩,⟨(R (R Z894 u66 66) u84 84),Z1826,Z2730,Z3878⟩,⟨(R u71 Z1156 71),(R u71 Z1991 71),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4103,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R (R Z1214 u72 72) u84 84) u96 96) u120 120),(R u71 Z2002 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R Z495 u3 3),(R u32 Z1484 32),(R (R Z2302 u41 41) u61 61),Z3417⟩,⟨(R u70 Z670 70),(R u1 Z1659 1),(R u57 Z2493 57),Z3713⟩,⟨(R (R Z919 u3 3) u20 20),Z1833,(R (R Z2751 u113 113) u125 125),Z3883⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4126,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1294 u58 58),(R u121 (R u105 Z2104 105) 121),(R u128 Z3198 128)⟩,⟨(R (R Z550 u28 28) u44 44),Z1514,(R Z2351 u48 48),Z3495⟩,⟨(R u7 Z706 7),Z1707,(R (R Z2567 u52 52) u58 58),Z3775⟩,⟨Z1039,(R Z1876 u5 5),Z2778,Z4031⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z4153,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1353,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u128 (R u112 Z3293 112) 128)⟩,⟨Z580,(R u32 Z1540 32),Z2380,Z3575⟩,⟨(R u112 Z769 112),Z1748,(R (R Z2619 u52 52) u59 59),Z3825⟩,⟨(R u6 Z1074 6),(R u6 Z1918 6),(R u56 Z2809 56),Z4051⟩⟩,⟨⟨Z459,(R Z1450 u61 61),(R u112 Z2261 112),Z3341⟩,⟨(R Z628 u69 69),(R Z1581 u96 96),(R u112 Z2414 112),Z3635⟩,⟨(R (R Z840 u89 89) u113 113),Z1786,(R (R Z2698 u84 84) u120 120),Z3861⟩,⟨(R u7 Z1124 7),Z1958,Z2849,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4111,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1225 57),Z2011,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨Z506,Z1490,(R u105 Z2313 105),Z3437⟩,⟨(R u70 Z679 70),(R u105 (R u65 Z1675 65) 105),(R u57 Z2502 57),Z3721⟩,⟨Z939,Z1846,(R u56 Z2755 56),Z4016⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4131,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1309,(R u105 Z2112 105),Z3231⟩,⟨Z559,Z1526,(R u112 Z2358 112),Z3505⟩,⟨(R u71 Z720 71),Z1722,Z2586,Z3782⟩,⟨Z1048,Z1884,Z2787,(R (R Z4036 u20 20) u84 84)⟩⟩,⟨⟨⟨Z421,Z4159,Z421,Z421⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2196 u41 41) u59 59),Z3317⟩,⟨(R Z601 u5 5),Z1547,Z2395,Z3593⟩,⟨Z792,Z1754,Z2630,Z3829⟩,⟨(R u70 Z1091 70),(R u6 Z1924 6),(R u56 Z2813 56),Z4056⟩⟩,⟨⟨(R Z468 u66 66),Z1456,Z2265,Z3375⟩,⟨(R u6 Z641 6),(R Z1585 u96 96),Z2422,Z3656⟩,⟨(R (R Z866 u2 2) u20 20),(R Z1798 u67 67),Z2713,Z3866⟩,⟨(R u7 Z1130 7),(R u7 Z1971 7),(R Z2855 u120 120),Z4076⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z4116,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R u57 Z1232 57),(R u112 Z2042 112),Z3098⟩,⟨Z519,(R u32 Z1494 32),Z2329,Z3446⟩,⟨(R u7 Z691 7),Z1693,Z2541,Z3743⟩,⟨(R (R Z948 u67 67) u84 84),Z1850,Z2759,Z4021⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4137,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1320 u89 89) u122 122),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R Z3235 u61 61) u64 64)⟩,⟨Z565,(R Z1531 u96 96),Z2365,Z3522⟩,⟨(R u71 Z729 71),Z1733,(R (R Z2592 u113 113) u122 122),Z3789⟩,⟨Z1057,Z1892,(R Z2800 u120 120),(R (R Z4041 u20 20) u84 84)⟩⟩,⟨⟨⟨Z433,Z4166,Z433,Z433⟩,Z1411,Z2214,Z3321⟩,⟨Z610,Z1560,Z2401,Z3613⟩,⟨(R u1 Z802 1),(R Z1769 u3 3),(R Z2645 u123 123),Z3837⟩,⟨(R u70 Z1103 70),(R u70 Z1940 70),Z2818,Z4061⟩⟩,⟨⟨Z474,(R (R Z1476 u89 89) u125 125),Z2269,Z3382⟩,⟨(R u6 Z648 6),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2434,Z3670⟩,⟨Z880,(R (R Z1823 u44 44) u52 52),(R Z2725 u61 61),Z3875⟩,⟨(R u71 Z1152 71),(R u7 Z1977 7),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4121,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1277,(R u121 (R u105 Z2096 105) 121),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R Z526 u67 67),Z1500,Z2337,Z3472⟩,⟨(R u7 Z700 7),Z1699,Z2560,Z3752⟩,⟨(R Z1027 u5 5),Z1866,(R u56 Z2767 56),Z4026⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4148,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1345 u28 28) u59 59),(R u105 Z2152 105),(R u128 Z3246 128)⟩,⟨Z575,(R u32 Z1536 32),(R u112 Z2369 112),Z3566⟩,⟨Z739,(R Z1743 u66 66),Z2610,Z3806⟩,⟨(R u6 Z1067 6),(R Z1904 u69 69),(R Z2805 u120 120),(R (R Z4046 u20 20) u84 84)⟩⟩,⟨⟨(R Z442 u2 2),(R (R Z1426 u84 84) u96 96),Z2257,Z3333⟩,⟨Z619,Z1575,(R u112 Z2410 112),Z3620⟩,⟨(R u1 Z811 1),Z1777,Z2681,Z3854⟩,⟨(R u7 Z1116 7),(R u70 Z1949 70),Z2844,Z4066⟩⟩,⟨⟨Z481,(R (R Z1480 u89 89) u125 125),Z2280,Z3388⟩,⟨(R u70 Z661 70),Z1640,(R u128 (R u112 Z2475 112) 128),Z3696⟩,⟨(R (R Z897 u66 66) u84 84),Z1827,Z2736,Z3879⟩,⟨Z1158,(R u71 Z1994 71),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4106,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R (R (R (R Z1215 u72 72) u84 84) u96 96) u120 120),(R u71 Z2003 71),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R Z496 u3 3),(R u32 Z1485 32),(R u105 Z2307 105),Z3424⟩,⟨(R u70 Z673 70),(R Z1661 u41 41),(R u57 Z2496 57),Z3716⟩,⟨(R (R Z921 u3 3) u20 20),Z1837,(R (R Z2752 u113 113) u125 125),Z3884⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4127,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1295 u28 28) u58 58),(R u121 (R u105 Z2106 105) 121),(R u128 Z3199 128)⟩,⟨Z554,Z1516,(R Z2353 u48 48),Z3498⟩,⟨Z709,Z1710,Z2579,Z3776⟩,⟨Z1041,Z1880,Z2784,(R (R Z4032 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4155,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1365,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u128 (R u112 Z3296 112) 128)⟩,⟨Z590,(R u32 Z1541 32),Z2382,Z3578⟩,⟨(R u112 Z772 112),Z1749,(R Z2620 u59 59),Z3826⟩,⟨(R u6 Z1076 6),(R u6 Z1920 6),(R u56 Z2810 56),Z4052⟩⟩,⟨⟨Z460,(R Z1451 u61 61),(R u112 Z2262 112),Z3352⟩,⟨Z633,(R Z1582 u96 96),(R u112 Z2415 112),Z3644⟩,⟨Z845,Z1789,(R (R Z2699 u84 84) u120 120),Z3862⟩,⟨(R u7 Z1126 7),(R u7 Z1965 7),Z2850,Z4072⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4112,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u57 Z1226 57),(R u56 Z2023 56),(R u128 Z3095 128)⟩,⟨Z507,Z1491,(R u105 Z2315 105),Z3441⟩,⟨Z682,(R u65 Z1679 65),(R u57 Z2503 57),Z3722⟩,⟨Z942,Z1847,(R u56 Z2756 56),Z4017⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4133,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1317 u89 89) u122 122),Z2117,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z561,(R Z1528 u96 96),(R u112 Z2359 112),Z3517⟩,⟨(R u71 Z723 71),Z1727,(R (R Z2588 u113 113) u122 122),Z3784⟩,⟨(R Z1051 u69 69),Z1886,Z2788,(R (R Z4037 u20 20) u84 84)⟩⟩,⟨⟨⟨Z424,Z4160,Z424,Z424⟩,(R (R Z1374 u89 89) u123 123),(R u105 Z2200 105),Z3318⟩,⟨(R Z602 u5 5),Z1549,Z2396,Z3596⟩,⟨(R u1 Z795 1),Z1760,(R (R Z2641 u113 113) u123 123),Z3830⟩,⟨(R u70 Z1093 70),(R u6 Z1925 6),(R u56 Z2814 56),Z4057⟩⟩,⟨⟨(R Z469 u66 66),Z1457,(R u112 Z2266 112),Z3376⟩,⟨(R u6 Z642 6),(R u32 Z1589 32),Z2424,Z3661⟩,⟨(R (R Z868 u2 2) u20 20),Z1799,(R Z2721 u61 61),Z3868⟩,⟨(R u71 Z1146 71),(R u7 Z1973 7),(R Z2856 u120 120),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4117,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1234 57),(R u112 Z2048 112),(R (R Z3102 u122 122) u123 123)⟩,⟨(R Z521 u67 67),(R u32 Z1496 32),Z2334,Z3467⟩,⟨(R u7 Z694 7),Z1695,Z2547,Z3746⟩,⟨(R (R Z949 u67 67) u84 84),Z1851,(R u56 Z2764 56),Z4022⟩⟩,⟨⟨⟨Z368,Z4138,Z368,Z368⟩,Z1322,(R (R Z2142 u41 41) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨Z567,(R Z1533 u96 96),(R u112 Z2366 112),Z3524⟩,⟨(R u71 Z730 71),Z1736,Z2594,Z3801⟩,⟨(R u6 Z1060 6),Z1895,(R Z2801 u120 120),(R (R Z4042 u20 20) u84 84)⟩⟩,⟨⟨⟨Z434,Z4167,Z434,Z434⟩,Z1417,(R Z2221 u123 123),Z3323⟩,⟨Z612,Z1571,(R Z2404 u48 48),Z3615⟩,⟨(R u1 Z804 1),(R Z1771 u3 3),(R (R Z2646 u113 113) u123 123),Z3839⟩,⟨Z1105,(R u70 Z1941 70),Z2823,Z4062⟩⟩,⟨⟨Z477,(R (R Z1477 u89 89) u125 125),Z2273,Z3384⟩,⟨(R u6 Z650 6),(R (R u32 Z1611 32) u64 64),(R u128 (R u112 Z2469 112) 128),Z3689⟩,⟨Z889,(R (R Z1824 u44 44) u52 52),(R Z2726 u61 61),Z3876⟩,⟨(R u71 Z1153 71),(R u7 Z1978 7),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4122,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1291 u28 28) u58 58),(R u121 (R u105 Z2098 105) 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z527,Z1506,Z2339,Z3488⟩,⟨(R u7 Z701 7),Z1701,(R (R Z2562 u52 52) u58 58),Z3756⟩,⟨Z1034,Z1869,(R u56 Z2768 56),Z4027⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4150,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1346 u28 28) u59 59),(R Z2169 u122 122),(R u128 Z3247 128)⟩,⟨Z577,(R u32 Z1537 32),(R u112 Z2371 112),Z3569⟩,⟨(R u32 Z745 32),(R Z1744 u66 66),(R (R Z2615 u52 52) u59 59),Z3810⟩,⟨(R u6 Z1069 6),Z1905,Z2806,(R (R Z4047 u20 20) u84 84)⟩⟩,⟨⟨Z450,(R (R Z1427 u84 84) u96 96),Z2258,Z3335⟩,⟨Z622,Z1576,(R u112 Z2411 112),Z3623⟩,⟨(R u65 Z821 65),Z1778,Z2687,Z3858⟩,⟨(R u7 Z1118 7),(R u70 Z1950 70),Z2845,Z4067⟩⟩,⟨⟨Z484,Z1481,(R (R Z2297 u41 41) u61 61),Z3390⟩,⟨(R u70 Z664 70),(R u1 Z1644 1),(R u128 (R u112 Z2481 112) 128),Z3707⟩,⟨Z898,Z1828,Z2742,Z3880⟩,⟨(R u56 (R u32 Z1172 32) 56),(R u71 Z1997 71),(R u57 Z2927 57),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4107,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1220 57),(R u71 Z2004 71),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨Z501,Z1487,(R u105 Z2309 105),Z3425⟩,⟨(R u70 Z676 70),(R u65 Z1670 65),(R u57 Z2497 57),Z3718⟩,⟨Z935,Z1839,Z2753,Z3886⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4129,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1306,(R u121 (R u105 Z2107 105) 121),(R (R Z3209 u122 122) u125 125)⟩,⟨Z556,Z1517,(R u112 Z2356 112),Z3500⟩,⟨(R u71 Z714 71),(R Z1716 u2 2),Z2580,Z3778⟩,⟨Z1043,Z1881,Z2785,(R (R Z4033 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z4156,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R (R Z1370 u89 89) u123 123),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u128 (R u112 Z3302 112) 128)⟩,⟨Z592,(R u32 Z1543 32),Z2393,Z3589⟩,⟨(R u112 Z778 112),Z1751,Z2626,Z3827⟩,⟨(R u6 Z1077 6),(R u6 Z1921 6),(R u56 Z2811 56),Z4053⟩⟩,⟨⟨Z463,(R Z1453 u61 61),Z2263,Z3372⟩,⟨(R u6 Z635 6),(R Z1583 u96 96),(R u112 Z2416 112),Z3645⟩,⟨Z854,(R Z1794 u67 67),Z2700,Z3863⟩,⟨(R u7 Z1127 7),(R u7 Z1967 7),(R Z2853 u120 120),Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),Z4113,(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,(R u57 Z1229 57),(R (R Z2033 u8 8) u48 48),(R u128 Z3096 128)⟩,⟨Z510,(R u32 Z1492 32),(R u105 Z2320 105),Z3443⟩,⟨Z686,(R u105 (R u65 Z1681 65) 105),(R u57 Z2505 57),Z3733⟩,⟨(R (R Z945 u67 67) u84 84),Z1848,(R u56 Z2757 56),Z4018⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4134,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1318 u89 89) u122 122),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z563,(R Z1529 u96 96),Z2361,Z3519⟩,⟨(R u71 Z726 71),Z1730,(R (R Z2589 u113 113) u122 122),Z3786⟩,⟨(R Z1053 u69 69),Z1889,Z2796,(R (R Z4038 u20 20) u84 84)⟩⟩,⟨⟨⟨Z425,Z4161,Z425,Z425⟩,Z1404,(R u105 Z2209 105),Z3319⟩,⟨Z607,Z1552,Z2398,Z3599⟩,⟨(R u1 Z798 1),Z1763,(R (R Z2642 u113 113) u123 123),Z3833⟩,⟨(R u70 Z1100 70),(R u70 Z1935 70),(R u56 Z2815 56),Z4058⟩⟩,⟨⟨(R Z471 u66 66),Z1462,(R u112 Z2267 112),Z3378⟩,⟨(R u6 Z644 6),(R u32 Z1595 32),Z2425,Z3663⟩,⟨Z876,Z1800,(R Z2722 u61 61),Z3873⟩,⟨(R u71 Z1148 71),(R u7 Z1974 7),(R Z2857 u120 120),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4118,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 Z1235 57),(R (R Z2060 u72 72) u120 120),Z3158⟩,⟨(R Z522 u67 67),(R u32 Z1497 32),Z2335,Z3470⟩,⟨(R u7 Z695 7),Z1696,Z2548,Z3749⟩,⟨Z1004,Z1852,(R u56 Z2765 56),Z4023⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4139,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1336,(R u105 Z2147 105),(R (R Z3237 u59 59) u61 61)⟩,⟨Z569,Z1534,(R u112 Z2367 112),Z3563⟩,⟨(R u71 Z732 71),(R Z1741 u66 66),Z2606,Z3803⟩,⟨(R u6 Z1063 6),(R Z1900 u69 69),(R Z2802 u120 120),(R (R Z4043 u20 20) u84 84)⟩⟩,⟨⟨Z437,(R (R Z1422 u84 84) u96 96),(R u112 Z2254 112),Z3328⟩,⟨Z616,Z1572,(R Z2406 u48 48),Z3616⟩,⟨(R u1 Z806 1),Z1773,Z2675,Z3840⟩,⟨Z1110,(R u70 Z1944 70),Z2832,Z4063⟩⟩,⟨⟨Z478,(R Z1478 u125 125),Z2276,Z3385⟩,⟨(R u6 Z651 6),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u128 (R u112 Z2471 112) 128),Z3690⟩,⟨(R (R Z892 u66 66) u84 84),(R (R Z1825 u44 44) u52 52),Z2729,Z3877⟩,⟨(R u71 Z1155 71),(R u71 Z1988 71),(R (R u56 Z2883 56) u64 64),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4123,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1292 u28 28) u58 58),(R u121 (R u105 Z2100 105) 121),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z528,Z1512,Z2346,Z3489⟩,⟨(R u7 Z703 7),Z1704,(R (R Z2563 u52 52) u58 58),Z3757⟩,⟨Z1035,(R Z1874 u5 5),Z2770,Z4029⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4151,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1347 u28 28) u59 59),Z2170,(R (R Z3263 u123 123) u125 125)⟩,⟨Z578,(R u32 Z1538 32),Z2372,Z3572⟩,⟨(R u32 Z751 32),(R Z1745 u66 66),(R (R Z2616 u52 52) u59 59),Z3816⟩,⟨(R u6 Z1071 6),(R u6 Z1912 6),(R u56 Z2807 56),Z4048⟩⟩,⟨⟨Z453,Z1428,Z2259,Z3337⟩,⟨Z625,Z1578,(R u112 Z2412 112),Z3625⟩,⟨(R u65 Z824 65),Z1780,(R (R Z2695 u84 84) u120 120),Z3859⟩,⟨(R u7 Z1120 7),(R u70 Z1951 70),Z2846,Z4068⟩⟩,⟨⟨Z490,(R u32 Z1482 32),(R (R Z2299 u41 41) u61 61),Z3413⟩,⟨(R u70 Z667 70),(R u1 Z1647 1),(R u112 Z2483 112),Z3708⟩,⟨Z913,Z1829,(R (R Z2747 u113 113) u125 125),Z3881⟩,⟨(R u56 (R u32 Z1178 32) 56),(R u71 Z1999 71),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z4089⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462742 ok2462742)
