import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2461730 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203773485231) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 13422960712) (lf 11476967587) (lf 11476967587)) (lf 16711622825) (lf 941365585509941392)) (node (node (lf 385031) (lf 140204310388927) (lf 385031) (lf 385031)) (node (lf 252227970163589128) (lf 116560715481146) (lf 252227970163589128) (lf 252227970163589128)) (lf 69823216672815) (lf 14698504347)) (node (node (lf 7822230220957885309060) (lf 3162411) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3288719399) (lf 55531042021443) (lf 141302345490593)) (node (node (lf 981886983952629915) (lf 12214255621) (lf 981886983952629915) (lf 981886983952629915)) (lf 101716973740197) (lf 113813212455107) (lf 495455339820105770))) (node (node (node (lf 1335443) (lf 679987) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 17046839422) (lf 55528357437477) (lf 55528357437477)) (lf 105016045559987) (lf 14564368581)) (node (node (lf 139273) (lf 17249050849) (lf 139273) (lf 139273)) (node (lf 8560081976655523119240) (lf 119860995244116) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 105015911309471) (lf 16980287693)) (node (node (lf 1253401) (lf 3244351) (lf 1253401) (lf 1253401)) (lf 16040452267) (lf 125908377215173) (lf 7181459491)) (node (node (lf 1319069) (lf 16643981317) (lf 1319069) (lf 1319069)) (lf 34638307680279) (lf 7315497035) (lf 7315742821))) (node (node (node (lf 319495) (lf 141303956185273) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 102265856147496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 33539064504349) (lf 1108007568620961942)) (node (node (lf 3025491222364862709779) (lf 3178765) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 102816082649251) (lf 138553498501216) (lf 102816082649251) (lf 102816082649251)) (lf 17248526513) (lf 12913153249393756454942)) (node (node (lf 88520954929289) (lf 3260747) (lf 88520954929289) (lf 88520954929289)) (lf 3959857203) (lf 927851487757353094) (lf 128108474425541)) (node (node (lf 14966595743) (lf 12214255623) (lf 14966595743) (lf 14966595743)) (lf 9076653869361651925142) (lf 5436465223) (lf 110016824868412175078228012))) (node (node (node (lf 368645) (lf 17249050813) (lf 368645) (lf 368645)) (node (lf 100617059377319) (lf 125356405981236) (lf 100617059377319) (lf 100617059377319)) (lf 139100906021037) (lf 119311307448473)) (node (node (lf 46732801187861) (lf 3227927) (lf 46732801187861) (lf 46732801187861)) (lf 4094009381) (lf 5033746499) (lf 17114587295)) (node (node (lf 50031738724379) (lf 3187075) (lf 50031738724379) (lf 50031738724379)) (lf 12550824099) (lf 128107132035269) (lf 7382777894)) (node (node (lf 15100813471) (lf 16643981319) (lf 15100813471) (lf 15100813471)) (lf 101717107974313) (lf 16040714439) (lf 8523735147)))) (node (node (node (node (lf 286727) (lf 1144045712696787118) (lf 286727) (lf 286727)) (node (lf 12013854883) (lf 14630920282) (lf 12013854883) (lf 12013854883)) (lf 1531963) (lf 5704933443)) (node (node (lf 9961593105864873607174) (lf 1153061708850118846) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289447) (lf 128655343566906) (lf 128104984289447) (lf 128104984289447)) (lf 11732696719070832476190) (lf 16980386011)) (node (node (lf 10256524826167014998022) (lf 3309867) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 4228243499) (lf 55531042086981) (lf 17248821409)) (node (node (lf 1946378261) (lf 13422362629) (lf 1946378261) (lf 1946378261)) (lf 101716973625493) (lf 129206375243971) (lf 131407546245291))) (node (node (node (lf 1089541) (lf 1859763) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 102264782405656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399583387) (lf 14967054535)) (node (node (lf 1187977) (lf 3187075) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 136353669906516) (lf 1400875) (lf 1400875)) (lf 140200551833775) (lf 1135030266031145116)) (node (node (lf 31338296188951) (lf 3178821) (lf 31338296188951) (lf 31338296188951)) (lf 8781505959783715651750) (lf 8412670170696942895236) (lf 15772442819)) (node (node (lf 1302559) (lf 17046683653) (lf 1302559) (lf 1302559)) (lf 279253966913945622) (lf 14027432139) (lf 68726792478821))) (node (node (node (lf 1368199) (lf 1153058410315186360) (lf 1368199) (lf 1368199)) (node (lf 25841275035683) (lf 123156577386536) (lf 25841275035683) (lf 25841275035683)) (lf 68723570810925) (lf 16711885013)) (node (node (lf 10403111059) (lf 3293453) (lf 10403111059) (lf 10403111059)) (node (lf 837765199746654370) (lf 138553766936676) (lf 837765199746654370) (lf 837765199746654370)) (lf 17248428193) (lf 140202833862875)) (node (node (lf 88520954912905) (lf 3342673) (lf 88520954912905) (lf 88520954912905)) (lf 3691405347) (lf 44535120453641) (lf 130307766132901)) (node (node (lf 12819095703) (lf 13422362631) (lf 12819095703) (lf 12819095703)) (lf 1515577) (lf 7449731147) (lf 139104127639757))) (node (node (node (lf 9887797121271134814212) (lf 69826438225983) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 819747502366670982) (lf 139650057355316) (lf 819747502366670982) (lf 819747502366670982)) (lf 16980091061) (lf 136904298930329)) (node (node (lf 99516071190675) (lf 3244315) (lf 99516071190675) (lf 99516071190675)) (lf 11611234469) (lf 13356277955) (lf 6510329936)) (node (node (lf 10404368998033204142098) (lf 1089543) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339638579237) (lf 8560262142083443769540) (lf 136904835899561)) (node (node (lf 8264866511433774596240) (lf 17046683655) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12416639129) (lf 53331750412365) (lf 909391)))) (node (node (node (node (lf 548899) (lf 7315529777) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 15302008932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 33539064422427) (lf 12470404363979179180050)) (node (node (lf 1302663) (lf 141304359002361) (lf 1302663) (lf 1302663)) (node (lf 128104984289445) (lf 116561655005256) (lf 128104984289445) (lf 128104984289445)) (lf 12819325087) (lf 14698586269)) (node (node (lf 100615985504407) (lf 3309873) (lf 100615985504407) (lf 100615985504407)) (lf 7449600047) (lf 112713432342723) (lf 827491)) (node (node (lf 4093878293) (lf 14630469637) (lf 4093878293) (lf 4093878293)) (lf 846777897163571348) (lf 129207314800843) (lf 131407411962027))) (node (node (node (lf 565253) (lf 16712130743) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 123155503644696) (lf 125905424130211) (lf 125905424130211)) (lf 102816351084699) (lf 16577716423)) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 10994520702001000833058) (lf 125358956118106) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 17248542909) (lf 1826911)) (node (node (lf 252219172996694036) (lf 3342661) (lf 252219172996694036) (lf 252219172996694036)) (lf 11215841098488869093392) (lf 4899528771) (lf 59930162520133)) (node (node (lf 2080595991) (lf 1105937) (lf 2080595991) (lf 2080595991)) (lf 101717107957911) (lf 14027432133) (lf 68726792478765))) (node (node (node (lf 79790579942186610048679940) (lf 1153058409375531192) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154452519) (lf 138549740404776) (lf 3154452519) (lf 3154452519)) (lf 11658900734476825231388) (lf 15101272217)) (node (node (lf 1220629) (lf 3244303) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 139653681234026) (lf 1417261) (lf 1417261)) (lf 1153025970829394080) (lf 140202833862863)) (node (node (lf 6789122479188201341064) (lf 3162463) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 92484965266054652776169490) (lf 40136872591368) (lf 1062977070778040484)) (node (node (lf 1318945) (lf 14630469639) (lf 1318945) (lf 1318945)) (lf 31339772715033) (lf 14027448523) (lf 1135037413930598604))) (node (node (node (lf 1286277) (lf 69826371108926) (lf 1286277) (lf 1286277)) (node (lf 26940786663461) (lf 119858981978166) (lf 26940786663461) (lf 26940786663461)) (lf 139100905971869) (lf 52232909905995)) (node (node (lf 117110136283283) (lf 3244321) (lf 117110136283283) (lf 117110136283283)) (lf 12685025453) (lf 15235342531) (lf 6510215200)) (node (node (lf 120407060603027) (lf 1089553) (lf 120407060603027) (lf 120407060603027)) (lf 31339638464533) (lf 8560262142083443769480) (lf 136355080077480)) (node (node (lf 3422855203) (lf 11274616849) (lf 3422855203) (lf 3422855203)) (lf 136901614297241) (lf 53331750395977) (lf 8523735147)))) (node (node (node (node (lf 1597573) (lf 7382630448) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 16644186232) (lf 29140078338083) (lf 29140078338083)) (lf 279256166205636650) (lf 5704925204)) (node (node (lf 1695903) (lf 17249067257) (lf 1695903) (lf 1695903)) (node (lf 128105521225897) (lf 128656283091016) (lf 128105521225897) (lf 128105521225897)) (lf 17114325175) (lf 16980386005)) (node (node (lf 10671546515) (lf 3277117) (lf 10671546515) (lf 10671546515)) (lf 12819243183) (lf 125907840311491) (lf 876643)) (node (node (lf 12684861595) (lf 15301640197) (lf 12684861595) (lf 12684861595)) (lf 1499191) (lf 1053962173398221003) (lf 1071986469458493610))) (node (node (node (lf 1613957) (lf 2039929) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 138548666662936) (lf 99517413531813) (lf 99517413531813)) (lf 846779546229620890) (lf 135254830153926)) (node (node (lf 5570207763) (lf 3350935) (lf 5570207763) (lf 5570207763)) (node (lf 129204361732267) (lf 139652607492186) (lf 129204361732267) (lf 129204361732267)) (lf 17248542897) (lf 69825498701903)) (node (node (lf 88520954929301) (lf 3342663) (lf 88520954929301) (lf 88520954929301)) (lf 11879686313) (lf 113812943986883) (lf 59380406698020)) (node (node (lf 6375858207) (lf 11274616839) (lf 6375858207) (lf 6375858207)) (lf 105015642742935) (lf 15906480325) (lf 8389501005))) (node (node (node (lf 6198790635083801870468) (lf 1024060) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3691372583) (lf 109963242962996) (lf 3691372583) (lf 3691372583)) (lf 16980091067) (lf 123709622493385)) (node (node (lf 46732801122323) (lf 3227925) (lf 46732801122323) (lf 46732801122323)) (lf 7315234859) (lf 4765294659) (lf 14967070879)) (node (node (lf 7969822190145161576584) (lf 3342687) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12148170899) (lf 128106595147973) (lf 1062977070777794724)) (node (node (lf 10625473221738958618640) (lf 15301640199) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 66524279119913) (lf 13893198023) (lf 9298226494919463764140))) (node (node (node (lf 1679517) (lf 141304358887647) (lf 1679517) (lf 1679517)) (node (lf 31338833158153) (lf 136351656640566) (lf 31338833158153) (lf 31338833158153)) (lf 34638576148511) (lf 50033282596890)) (node (node (lf 117110136348821) (lf 3227941) (lf 117110136348821) (lf 117110136348821)) (lf 15906349229) (lf 46734143692867) (lf 15101321377)) (node (node (lf 120409073901723) (lf 11274616837) (lf 120409073901723) (lf 120409073901723)) (lf 270246767524986900) (lf 58829979639883) (lf 59930565173323)) (node (node (lf 6644097059) (lf 12214255633) (lf 6644097059) (lf 6644097059)) (lf 101716973658265) (lf 101553310987325458780586000) (lf 69826438324271))))) (node (node (node (node (node (lf 286725) (lf 139654017663182) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 14227767313) (lf 12013838499) (lf 12013838499)) (lf 16711622809) (lf 1008921229322190992)) (node (node (lf 647175) (lf 140204310257855) (lf 647175) (lf 647175)) (node (lf 252227970163572744) (lf 119859250413626) (lf 252227970163572744) (lf 252227970163572744)) (lf 69823216672799) (lf 122060489179290)) (node (node (lf 1237015) (lf 3195179) (lf 1237015) (lf 1237015)) (lf 4228259887) (lf 46734412161093) (lf 17248821465)) (node (node (lf 981886983818403986) (lf 12214902838) (lf 981886983818403986) (lf 981886983818403986)) (lf 101716973740181) (lf 120410416455883) (lf 495454789460115498))) (node (node (node (lf 1597587) (lf 6577340466) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 92369177608216) (lf 55528894308389) (lf 55528894308389)) (lf 105016045559963) (lf 14564368533)) (node (node (lf 270353) (lf 17249018081) (lf 270353) (lf 270353)) (node (lf 8560118005452542083208) (lf 123159530176596) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551866551) (lf 16980287645)) (node (node (lf 18143619768341) (lf 3277119) (lf 18143619768341) (lf 18143619768341)) (lf 12819226791) (lf 125908377247941) (lf 15772459235)) (node (node (lf 12684861589) (lf 16644087928) (lf 12684861589) (lf 12684861589)) (lf 30239992635415) (lf 5436448837) (lf 8389501035))) (node (node (node (lf 581639) (lf 141303956054201) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 109962437656616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570860085) (lf 135254830006422)) (node (node (lf 10134659219) (lf 3195149) (lf 10134659219) (lf 10134659219)) (node (lf 129204361715875) (lf 139653010145376) (lf 129204361715875) (lf 129204361715875)) (lf 17248526497) (lf 12913288357382577569822)) (node (node (lf 119307817394327) (lf 3293515) (lf 119307817394327) (lf 119307817394327)) (lf 3557187619) (lf 1646665) (lf 128108474425509)) (node (node (lf 10671579287) (lf 12214919222) (lf 10671579287) (lf 10671579287)) (lf 9076626847213796245654) (lf 6376005711) (lf 139104127639781))) (node (node (node (lf 368669) (lf 16980484285) (lf 368669) (lf 368669)) (node (lf 100617059360931) (lf 128654940913716) (lf 100617059360931) (lf 100617059360931)) (lf 139100906021021) (lf 136903762026649)) (node (node (lf 83418980732527781374738436) (lf 3277079) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7315234853) (lf 5570617411) (lf 9371954918371161129118)) (node (node (lf 50031738740763) (lf 3219847) (lf 50031738740763) (lf 50031738740763)) (lf 12550824083) (lf 128107668906181) (lf 6577242150)) (node (node (lf 10805813401) (lf 16644104312) (lf 10805813401) (lf 10805813401)) (lf 101717107974297) (lf 16040845519) (lf 7449960527)))) (node (node (node (node (lf 548871) (lf 139654017433774) (lf 548871) (lf 548871)) (node (lf 15235080355) (lf 15033171985) (lf 15235080355) (lf 15235080355)) (lf 34638710399019) (lf 5704933395)) (node (node (lf 1302673) (lf 1153061708849987774) (lf 1302673) (lf 1302673)) (node (lf 128105521160359) (lf 136351925076026) (lf 128105521160359) (lf 128105521160359)) (lf 11732696719070564040734) (lf 15101288605)) (node (node (lf 10256632915856606773254) (lf 3178801) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 7449468971) (lf 97926090784102505085681668) (lf 141302345441441)) (node (node (lf 4093878299) (lf 13422862408) (lf 4093878299) (lf 4093878299)) (lf 103915996881045) (lf 129207314784459) (lf 130307900334251))) (node (node (node (lf 73733) (lf 16510632114) (lf 73733) (lf 73733)) (node (lf 88255274414894044026257412) (lf 109961363914776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 105015911276715) (lf 14967054487)) (node (node (lf 1319057) (lf 3195139) (lf 1319057) (lf 1319057)) (node (lf 58827831877675) (lf 138552693194836) (lf 58827831877675) (lf 58827831877675)) (lf 140200551833759) (lf 1135030266031079580)) (node (node (lf 18143619751945) (lf 3195205) (lf 18143619751945) (lf 18143619751945)) (lf 1450033) (lf 8412670172895966150788) (lf 15772442787)) (node (node (lf 2214846487) (lf 17046741118) (lf 2214846487) (lf 2214846487)) (lf 252231819058266134) (lf 13758980293) (lf 59930565189709))) (node (node (node (lf 1630343) (lf 1153058410315055288) (lf 1630343) (lf 1630343)) (node (lf 30239321546787) (lf 125355600674856) (lf 30239321546787) (lf 30239321546787)) (lf 68723570810909) (lf 14564368537)) (node (node (lf 12013723795) (lf 3326221) (lf 12013723795) (lf 12013723795)) (node (lf 1053937981860438178) (lf 139653278580836) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 855787295642878112) (lf 15101321423)) (node (node (lf 119307817394325) (lf 3162451) (lf 119307817394325) (lf 119307817394325)) (lf 3691405331) (lf 44535120437257) (lf 128108474179749)) (node (node (lf 14966579351) (lf 13422878792) (lf 14966579351) (lf 14966579351)) (lf 31339772813353) (lf 6375989319) (lf 139104127639725))) (node (node (node (lf 1286289) (lf 8523726942) (lf 1286289) (lf 1286289)) (node (lf 819750800968704134) (lf 102266795671606) (lf 819750800968704134) (lf 819750800968704134)) (lf 16980091053) (lf 136903761928345)) (node (node (lf 117108257235091) (lf 3277083) (lf 117108257235091) (lf 117108257235091)) (lf 12684992683) (lf 13624713411) (lf 6510329888)) (node (node (lf 102815008792731) (lf 1106053) (lf 102815008792731) (lf 102815008792731)) (lf 33538661834773) (lf 7969930299079227113608) (lf 128108474212521)) (node (node (lf 1335331) (lf 17046757502) (lf 1335331) (lf 1335331)) (lf 16711622839) (lf 53331750412361) (lf 909359)))) (node (node (node (node (lf 9518817198302440767492) (lf 7382859856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 15704342545) (lf 1351717) (lf 1351717)) (lf 34638576115755) (lf 1744981)) (node (node (lf 1433735) (lf 141304359002337) (lf 1433735) (lf 1433735)) (node (lf 101716168319113) (lf 119860189937736) (lf 101716168319113) (lf 101716168319113)) (lf 17114325179) (lf 16980336845)) (node (node (lf 10671562903) (lf 3277107) (lf 10671562903) (lf 10671562903)) (lf 4058562945784431853606) (lf 117111478853827) (lf 7181475939)) (node (node (lf 270233571774644244) (lf 14630821978) (lf 270233571774644244) (lf 270233571774644244)) (lf 828761849185206420) (lf 129207314768067) (lf 129207851638955))) (node (node (node (lf 1122437) (lf 2089207) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 125354526933016) (lf 99517413499043) (lf 99517413499043)) (lf 855787295844221098) (lf 14966907031)) (node (node (lf 1543675923) (lf 3260675) (lf 1543675923) (lf 1543675923)) (node (lf 10994736874783114616866) (lf 128657491050586) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12819308705) (lf 53332690034767)) (node (node (lf 252215324504653832) (lf 3162439) (lf 252215324504653832) (lf 252215324504653832)) (lf 97318524526761) (lf 5302198343) (lf 55531981545509)) (node (node (lf 6375596059) (lf 1187975) (lf 6375596059) (lf 6375596059)) (lf 135802505339063) (lf 1712333) (lf 8389501029))) (node (node (node (lf 79791760533807327459983364) (lf 2072701) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3691323431) (lf 139649252048936) (lf 3691323431) (lf 3691323431)) (lf 12685107381) (lf 16711885001)) (node (node (lf 29138736029715) (lf 3260687) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703019) (lf 138555109113976) (lf 3288703019) (lf 3288703019)) (lf 1153025970560958624) (lf 140202833862815)) (node (node (lf 7969714099905612644488) (lf 3211615) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12282405043) (lf 43985364631560) (lf 8707908163813707907236)) (node (node (lf 53328528793629) (lf 14630838362) (lf 53328528793629) (lf 53328528793629)) (lf 66524279136297) (lf 14027448519) (lf 1135037413930598572))) (node (node (node (lf 1417349) (lf 69826371108926) (lf 1417349) (lf 1417349)) (node (lf 22542605918217) (lf 123157516910646) (lf 22542605918217) (lf 22542605918217)) (lf 9298010295745849426076) (lf 51683154083914)) (node (node (lf 99516339658901) (lf 3277089) (lf 99516339658901) (lf 99516339658901)) (lf 15906250925) (lf 15235375299) (lf 15101321433)) (node (node (lf 120409073885339) (lf 1187973) (lf 120409073885339) (lf 120409073885339)) (lf 33538661720085) (lf 8560262142083443753096) (lf 128108407095464)) (node (node (lf 6644080675) (lf 11275477032) (lf 6644080675) (lf 6644080675)) (lf 12416622761) (lf 5436448841) (lf 7449960527)))) (node (node (node (node (lf 1204359) (lf 7248412720) (lf 1204359) (lf 1204359)) (node (lf 55528357404707) (lf 16912449553) (lf 55528357404707) (lf 55528357404707)) (lf 279256166205636634) (lf 46734747664404)) (node (node (lf 1695919) (lf 17249067233) (lf 1695919) (lf 1695919)) (node (lf 128104984289417) (lf 136352864600136) (lf 128104984289417) (lf 128104984289417)) (lf 17114325167) (lf 15101239453)) (node (node (lf 12282159251) (lf 3309885) (lf 12282159251) (lf 12282159251)) (lf 16040468655) (lf 125908377182403) (lf 811075)) (node (node (lf 1286299) (lf 15301910628) (lf 1286299) (lf 1286299)) (lf 34638441930791) (lf 1679437) (lf 1062978719843958954))) (node (node (node (lf 1105927) (lf 141303956300009) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 139648178307096) (lf 125905692598437) (lf 125905692598437)) (lf 855786745484361882) (lf 122060287819926)) (node (node (lf 1812127763) (lf 3178761) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 125359358771296) (lf 102815948431523) (lf 102815948431523)) (lf 17248542881) (lf 69825498701855)) (node (node (lf 84122774184073) (lf 3162443) (lf 84122774184073) (lf 84122774184073)) (lf 797232803100295312) (lf 13490512067) (lf 55531914428452)) (node (node (lf 10805829787) (lf 11275395112) (lf 10805829787) (lf 10805829787)) (lf 135801968320663) (lf 1941709) (lf 8389500973))) (node (node (node (lf 7379382255801213173892) (lf 8389492796) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88858040197222780681601030) (lf 116560312827956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 103916399665325) (lf 136904298930389)) (node (node (lf 29139004497941) (lf 3277077) (lf 29139004497941) (lf 29139004497941)) (lf 3288703013) (lf 5033730115) (lf 140202699612367)) (node (node (lf 7969822190145161560200) (lf 3309933) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12550856883) (lf 128107132035271) (lf 7449894951)) (node (node (lf 10625756950164884652048) (lf 15301927012) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 66524279119897) (lf 14966972619) (lf 1135037413527748780))) (node (node (node (lf 1679533) (lf 141304358887615) (lf 1679533) (lf 1679533)) (node (lf 2066251531580122365960) (lf 138550679928886) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 69823216705591) (lf 423388398255423514)) (node (node (lf 6641530511650192507012) (lf 3309861) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8707709976289488486564) (lf 55530236715075) (lf 123710025179297)) (node (node (lf 120409073868947) (lf 11275378728) (lf 120409073868947) (lf 120409073868947)) (lf 252230719546621972) (lf 58829979607107) (lf 61030076801099)) (node (node (lf 3422904355) (lf 12215001142) (lf 3422904355) (lf 3422904355)) (lf 136901614280873) (lf 114912858317001) (lf 8523735119))))) (node (node (node (node (node (lf 548869) (lf 139654017663150) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 14228267092) (lf 15235063971) (lf 15235063971)) (lf 136901614182553) (lf 1008921229187940496)) (node (node (lf 385055) (lf 140203773386943) (lf 385055) (lf 385055)) (node (lf 128104447402149) (lf 123157785346106) (lf 128104447402149) (lf 128104447402149)) (lf 11732412989545260630046) (lf 15101288661)) (node (node (lf 30238247673875) (lf 3244331) (lf 30238247673875) (lf 30238247673875)) (lf 7449485359) (lf 55530505183301) (lf 17248821457)) (node (node (lf 1286173) (lf 12482723845) (lf 1286173) (lf 1286173)) (lf 103915996995749) (lf 129206509478091) (lf 131407546245347))) (node (node (node (lf 1597603) (lf 2023651) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 98966247473176) (lf 55528894341157) (lf 55528894341157)) (lf 103916399648939) (lf 14295802005)) (node (node (lf 401425) (lf 1157564759124410592) (lf 401425) (lf 401425)) (node (lf 8560118009301034123400) (lf 125358553464916) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551866543) (lf 1135030266031145164)) (node (node (lf 13745439023113) (lf 3309887) (lf 13745439023113) (lf 13745439023113)) (lf 16040452263) (lf 7822338331541218279556) (lf 15369789635)) (node (node (lf 1286293) (lf 16912449541) (lf 1286293) (lf 1286293)) (lf 34638307581975) (lf 7315529805) (lf 7315742797))) (node (node (node (lf 1122439) (lf 136904835801273) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 116559507521576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723570860077) (lf 15101272277)) (node (node (lf 10403094675) (lf 3244301) (lf 10403094675) (lf 10403094675)) (node (lf 129205167055019) (lf 128658162139236) (lf 129205167055019) (lf 129205167055019)) (lf 17248493745) (lf 15101321435)) (node (node (lf 119307280507017) (lf 3342667) (lf 119307280507017) (lf 119307280507017)) (lf 3557187603) (lf 44535120453701) (lf 130307497681061)) (node (node (lf 12819095707) (lf 12482723847) (lf 12819095707) (lf 12819095707)) (lf 9076653869361651826838) (lf 7449747535) (lf 130307900350669))) (node (node (node (lf 630813) (lf 140754468831420) (lf 630813) (lf 630813)) (node (lf 6715398561535624495238) (lf 136351522422836) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12685058221) (lf 136904298930377)) (node (node (lf 83418980840616371454885892) (lf 3162395) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7315365933) (lf 6644359235) (lf 1843297)) (node (node (lf 50031738707987) (lf 57349) (lf 50031738707987) (lf 50031738707987)) (lf 6863008549520194945170) (lf 128106595131529) (lf 7382548518)) (node (node (lf 15100813469) (lf 16912449543) (lf 15100813469) (lf 15100813469)) (lf 136901614297269) (lf 8781650092566125297862) (lf 7449960495)))) (node (node (node (node (lf 286739) (lf 7449976913) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 15033573472) (lf 12013887651) (lf 12013887651)) (lf 34638710399003) (lf 6107586627)) (node (node (lf 1433745) (lf 1153061708313116862) (lf 1433745) (lf 1433745)) (node (lf 101716705222821) (lf 138550948364346) (lf 101716705222821) (lf 101716705222821)) (lf 12819325111) (lf 14698586317)) (node (node (lf 100615582834835) (lf 3211569) (lf 100615582834835) (lf 100615582834835)) (lf 4228243495) (lf 97926681079912863791333380) (lf 9445746397715736690848)) (node (node (lf 2214830101) (lf 14227767301) (lf 2214830101) (lf 2214830101)) (lf 6936804533563976614036) (lf 120410416439491) (lf 130307900137643))) (node (node (node (lf 172037) (lf 17114800375) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 116558433779736) (lf 95119098552483) (lf 95119098552483)) (lf 105015911276699) (lf 14564253847)) (node (node (lf 1450129) (lf 3219847) (lf 1450129) (lf 1450129)) (node (lf 58827831894059) (lf 139652204838996) (lf 58827831894059) (lf 58827831894059)) (lf 9371806279240076607646) (lf 1135026967093543068)) (node (node (lf 31338296188949) (lf 3227973) (lf 31338296188949) (lf 31338296188949)) (lf 3288719401) (lf 8412670172896167501956) (lf 1053967672365564066)) (node (node (lf 4228128799) (lf 139271) (lf 4228128799) (lf 4228128799)) (lf 279253966913847318) (lf 1679563) (lf 59930565189677))) (node (node (node (lf 1122313) (lf 1121531562716496056) (lf 1122313) (lf 1122313)) (node (lf 2751782947) (lf 128654135607336) (lf 2751782947) (lf 2751782947)) (lf 11658617006051033448476) (lf 15101272265)) (node (node (lf 12013756563) (lf 3162383) (lf 12013756563) (lf 12013756563)) (node (lf 1053944578930204834) (lf 136355146301546) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1153025970829459632) (lf 17114603743)) (node (node (lf 101715094446217) (lf 3195219) (lf 101715094446217) (lf 101715094446217)) (lf 3959840803) (lf 43985364631620) (lf 130307497435301)) (node (node (lf 14966841503) (lf 14227767303) (lf 14966841503) (lf 14966841503)) (lf 31339772813337) (lf 7449731143) (lf 139104127590605))) (node (node (node (lf 1417361) (lf 8523726910) (lf 1417361) (lf 1417361)) (node (lf 819750800901554310) (lf 109963377180726) (lf 819750800901554310) (lf 819750800901554310)) (lf 16980091037) (lf 9150593986187708924056)) (node (node (lf 99516339626131) (lf 3178785) (lf 99516339626131) (lf 99516339626131)) (lf 15906218155) (lf 15235326147) (lf 53332622835744)) (node (node (lf 120407194837147) (lf 139269) (lf 120407194837147) (lf 120407194837147)) (lf 29140480991253) (lf 8560226109437932765320) (lf 136904835670185)) (node (node (lf 2617548835) (lf 10200743953) (lf 2617548835) (lf 2617548835)) (lf 101717107875993) (lf 5436465225) (lf 8523735119)))) (node (node (node (node (lf 1204357) (lf 7382859824) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 15704662122) (lf 29139809902627) (lf 29139809902627)) (lf 34638576115739) (lf 46734814781461)) (node (node (lf 1695879) (lf 17249067261) (lf 1695879) (lf 1695879)) (node (lf 128105521160357) (lf 123158724870216) (lf 128105521160357) (lf 128105521160357)) (lf 12819292335) (lf 16980336797)) (node (node (lf 12282175639) (lf 3178813) (lf 12282175639) (lf 12282175639)) (lf 11879702699) (lf 125907571876035) (lf 6778806339)) (node (node (lf 10805813403) (lf 15033171973) (lf 10805813403) (lf 10805813403)) (lf 846776247694688404) (lf 981897982156300482) (lf 1071986469458690250))) (node (node (node (lf 1220741) (lf 17114783927) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 128653061865496) (lf 125905692565667) (lf 125905692565667)) (lf 855787295844221082) (lf 16577716375)) (node (node (lf 1812111379) (lf 3285391) (lf 1812111379) (lf 1812111379)) (node (lf 10994736881380318609451) (lf 136354072559706) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 17248542905) (lf 69825498701915)) (node (node (lf 252219172996694024) (lf 3211591) (lf 252219172996694024) (lf 252219172996694024)) (lf 11879702701) (lf 5302181955) (lf 59930162274341)) (node (node (lf 4228112407) (lf 10200743943) (lf 4228112407) (lf 4228112407)) (lf 105015642841239) (lf 15906513101) (lf 7315693645))) (node (node (node (lf 79791760605864921497911300) (lf 1024108) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154436131) (lf 100067638165556) (lf 3154436131) (lf 3154436131)) (lf 12685107373) (lf 14564270233)) (node (node (lf 46730922074131) (lf 3293455) (lf 46730922074131) (lf 46730922074131)) (node (lf 3020251173) (lf 139654620758136) (lf 3020251173) (lf 3020251173)) (lf 1153024871049330848) (lf 14967070927)) (node (node (lf 7969822190145161576596) (lf 3277151) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12550840499) (lf 43985364615176) (lf 1044961022799544484)) (node (node (lf 53328528793625) (lf 15033171975) (lf 53328528793625) (lf 53328528793625)) (lf 66524279136281) (lf 14966989007) (lf 1067481769849749676))) (node (node (node (lf 1679493) (lf 69826371108926) (lf 1679493) (lf 1679493)) (node (lf 26940786663433) (lf 125356540198966) (lf 26940786663433) (lf 26940786663433)) (lf 1564735) (lf 51683154083866)) (node (node (lf 117108525703317) (lf 3178789) (lf 117108525703317) (lf 117108525703317)) (lf 12684992677) (lf 1017924579749298371) (lf 15101321425)) (node (node (lf 102815008776339) (lf 10200743941) (lf 102815008776339) (lf 102815008776339)) (lf 2213861519564692815892) (lf 1663051) (lf 136355079848104)) (node (node (lf 2886000675) (lf 12080021521) (lf 2886000675) (lf 2886000675)) (lf 12416622745) (lf 6510223437) (lf 7449960495)))) (node (node (node (node (lf 1335431) (lf 811091) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 16912621692) (lf 55528894275619) (lf 55528894275619)) (lf 270248416591036442) (lf 46734747664404)) (node (node (lf 927837191354318982) (lf 141304224751841) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6789194545579406164104) (lf 138551887888456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 17114325151) (lf 16980385997)) (node (node (lf 12282224791) (lf 3162431) (lf 12282224791) (lf 12282224791)) (lf 11745452199) (lf 117111747322053) (lf 811043)) (node (node (lf 10805813397) (lf 15704342533) (lf 10805813397) (lf 10805813397)) (lf 34638441930775) (lf 5436448843) (lf 1071985919098699946))) (node (node (node (lf 73735) (lf 136905775456441) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 98967321215016) (lf 125906229469349) (lf 125906229469349)) (lf 1548349) (lf 135254830153878)) (node (node (lf 5570224147) (lf 3211529) (lf 5570224147) (lf 5570224147)) (node (lf 129204227498147) (lf 128657893703776) (lf 129204227498147) (lf 129204227498147)) (lf 17248526521) (lf 69825364451407)) (node (node (lf 101715094462613) (lf 3195211) (lf 101715094462613) (lf 101715094462613)) (lf 1466419) (lf 13893181639) (lf 59380406452260)) (node (node (lf 10805829783) (lf 12080021511) (lf 10805829783) (lf 10805829783)) (lf 7010591510958326464662) (lf 1695823) (lf 68726792429645))) (node (node (node (lf 7379454313395251101828) (lf 8389492796) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218610196643) (lf 119858847760436) (lf 96218610196643) (lf 96218610196643)) (lf 103916399665309) (lf 123709622493337)) (node (node (lf 46731190542357) (lf 3162391) (lf 46731190542357) (lf 46731190542357)) (lf 4094042157) (lf 5570601027) (lf 140202699612319)) (node (node (lf 1269787) (lf 3285391) (lf 1269787) (lf 1269787)) (lf 12282388643) (lf 128107668906183) (lf 6644359207)) (node (node (lf 10805829789) (lf 15704342535) (lf 10805829789) (lf 10805829789)) (lf 66524279021593) (lf 16040714443) (lf 1957999))) (node (node (node (lf 918828892453732484) (lf 141304358756543) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 252227970163589156) (lf 139650191573046) (lf 252227970163589156) (lf 252227970163589156)) (lf 69823216705583) (lf 14967070923)) (node (node (lf 7822122132367603810436) (lf 3227943) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1433647) (lf 46734412128323) (lf 141302345490641)) (node (node (lf 837756402579759250) (lf 12080021509) (lf 837756402579759250) (lf 837756402579759250)) (lf 270245118056103956) (lf 12175256455500821782594) (lf 61030076801067)) (node (node (lf 3615787041520735256611) (lf 12482723857) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 136901614280857) (lf 123709085573321) (lf 8523735087))))) (node (node (node (node (node (lf 155655) (lf 131407344681134) (lf 155655) (lf 155655)) (node (lf 11476983971) (lf 14630469649) (lf 11476983971) (lf 11476983971)) (lf 9150418326558640242840) (lf 6107603027)) (node (node (lf 647215) (lf 1153061708850118878) (lf 647215) (lf 647215)) (node (lf 97318121824393) (lf 125356808634426) (lf 97318121824393) (lf 97318121824393)) (lf 11732696719070832541726) (lf 15101288653)) (node (node (lf 30238650343447) (lf 3260715) (lf 30238650343447) (lf 30238650343447)) (lf 3154468903) (lf 55531042054213) (lf 15101206689)) (node (node (lf 2214830107) (lf 12483338298) (lf 2214830107) (lf 2214830107)) (lf 99517816152213) (lf 120410282221763) (lf 131407546245323))) (node (node (node (lf 873787397950718084) (lf 2023603) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 100065759117336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399648923) (lf 118761551593620)) (node (node (lf 663569) (lf 3162371) (lf 663569) (lf 663569)) (node (lf 8560118009301034107016) (lf 128657088397396) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866527) (lf 1008926177527169180)) (node (node (lf 18143619768329) (lf 3350935) (lf 18143619768329) (lf 18143619768329)) (lf 16040583343) (lf 8412634141899923931268) (lf 15369789603)) (node (node (lf 1548445) (lf 16912523388) (lf 1548445) (lf 1548445)) (lf 279253966913945638) (lf 7315497029) (lf 7315742765))) (node (node (node (lf 1237127) (lf 1153058410315186392) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 119858042454056) (lf 1368103) (lf 1368103)) (lf 68723570860061) (lf 14564368585)) (node (node (lf 12013707411) (lf 3260685) (lf 12013707411) (lf 12013707411)) (node (lf 129205167022243) (lf 136354743648356) (lf 129205167022243) (lf 129205167022243)) (lf 17248493729) (lf 123710025195727)) (node (node (lf 119309428007063) (lf 3178833) (lf 119309428007063) (lf 119309428007063)) (lf 3959873587) (lf 40136939708425) (lf 130307766132933)) (node (node (lf 14966579355) (lf 12483354682) (lf 14966579355) (lf 14966579355)) (lf 9076653868811560468630) (lf 6375989323) (lf 130307900350637))) (node (node (node (lf 630829) (lf 2089087) (lf 630829) (lf 630829)) (node (lf 783718705347707014) (lf 138550545711156) (lf 783718705347707014) (lf 783718705347707014)) (lf 12685058205) (lf 123709622395033)) (node (node (lf 86321931657363) (lf 3195163) (lf 86321931657363) (lf 86321931657363)) (lf 11879686315) (lf 6644392003) (lf 53332689952801)) (node (node (lf 10404224882845128286226) (lf 1105925) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1482805) (lf 128107668906121) (lf 136904835899593)) (node (node (lf 15100813465) (lf 16912539772) (lf 15100813465) (lf 15100813465)) (lf 12416639145) (lf 1712209) (lf 1040495)))) (node (node (node (node (lf 548883) (lf 7449976881) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 15301640209) (lf 15235113123) (lf 15235113123)) (lf 33539064487963) (lf 6107586579)) (node (node (lf 1695889) (lf 1148553160883421374) (lf 1695889) (lf 1695889)) (node (lf 97318121808009) (lf 139650460008506) (lf 97318121808009) (lf 97318121808009)) (lf 12819325103) (lf 16980336853)) (node (node (lf 10268893331) (lf 3244337) (lf 10268893331) (lf 10268893331)) (lf 7449468967) (lf 97926681115943859833552900) (lf 1859683)) (node (node (lf 4093911069) (lf 14228168788) (lf 4093911069) (lf 4093911069)) (lf 846777897163571364) (lf 129206509461699) (lf 131407411962059))) (node (node (node (lf 303109) (lf 2040055) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 119856968712216) (lf 99517145063587) (lf 99517145063587)) (lf 105015911211163) (lf 16577667223)) (node (node (lf 1712273) (lf 3227907) (lf 1712273) (lf 1712273)) (node (lf 58827831861283) (lf 123159932829786) (lf 58827831861283) (lf 58827831861283)) (lf 12819341497) (lf 1135030265628426396)) (node (node (lf 31338296188937) (lf 3293509) (lf 31338296188937) (lf 31338296188937)) (lf 3288703017) (lf 1630279) (lf 1876069)) (node (node (lf 6375612447) (lf 1187847) (lf 6375612447) (lf 6375612447)) (lf 279253416822489110) (lf 15906480331) (lf 68726792478797))) (node (node (node (lf 40134926082057) (lf 9445854497302006923448) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239724216359) (lf 136350717116456) (lf 30239724216359) (lf 30239724216359)) (lf 11658900734477227884572) (lf 16711950553)) (node (node (lf 801725406134829203) (lf 3211535) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1053944579064422562) (lf 138554169589866) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1153025970829459616) (lf 15101321375)) (node (node (lf 119307280490633) (lf 3277139) (lf 119307280490633) (lf 119307280490633)) (lf 3959840787) (lf 360328107062231048) (lf 1062977070778040516)) (node (node (lf 8191210140627843104918) (lf 14228185172) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524279136309) (lf 7449862223) (lf 139104127590573))) (node (node (node (lf 1679505) (lf 8523595838) (lf 1679505) (lf 1679505)) (node (lf 1384489) (lf 116560447045686) (lf 1384489) (lf 1384489)) (lf 139100905971885) (lf 1794139)) (node (node (lf 117108525670547) (lf 3211553) (lf 117108525670547) (lf 117108525670547)) (lf 11879686309) (lf 13624729795) (lf 53332622835744)) (node (node (lf 102814874558611) (lf 1187845) (lf 102814874558611) (lf 102814874558611)) (lf 33538930286629) (lf 8560262138234951729288) (lf 136355080077512)) (node (node (lf 2885984291) (lf 10201735192) (lf 2885984291) (lf 2885984291)) (lf 136901614297257) (lf 6510223439) (lf 8523735087)))) (node (node (node (node (lf 1335429) (lf 60480387940400) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 16643981329) (lf 55528088969251) (lf 55528088969251)) (lf 34638576050203) (lf 5704925252)) (node (node (lf 1433759) (lf 141304358969569) (lf 1433759) (lf 1433759)) (node (lf 128104447385737) (lf 125357748158536) (lf 128104447385737) (lf 128104447385737)) (lf 12819292319) (lf 15101239501)) (node (node (lf 100615985488019) (lf 3195197) (lf 100615985488019) (lf 100615985488019)) (lf 11879702695) (lf 117111747289283) (lf 6778806307)) (node (node (lf 10537361557) (lf 15033475168) (lf 10537361557) (lf 10537361557)) (lf 846777897163456660) (lf 1053955576194228418) (lf 1071986469458690218))) (node (node (node (lf 1351813) (lf 2023607) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 136349643374616) (lf 125906229436579) (lf 125906229436579)) (lf 855787295844155546) (lf 16577519767)) (node (node (lf 3422724115) (lf 3326211) (lf 3422724115) (lf 3422724115)) (node (lf 102816082665643) (lf 138553095848026) (lf 102816082665643) (lf 102816082665643)) (lf 12819243169) (lf 53332690034719)) (node (node (lf 252219172996677640) (lf 3227975) (lf 252219172996677640) (lf 252219172996677640)) (lf 11879702697) (lf 12027628456416746422278) (lf 59380406698052)) (node (node (lf 6375596055) (lf 10201653272) (lf 6375596055) (lf 6375596055)) (lf 100617327796375) (lf 1679557) (lf 7315693613))) (node (node (node (lf 110512261243017) (lf 8389492796) (lf 110512261243017) (lf 110512261243017)) (node (lf 3691307043) (lf 102266661453876) (lf 3691307043) (lf 3691307043)) (lf 12685107357) (lf 16711884953)) (node (node (lf 46731190509587) (lf 3326223) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009387) (lf 139654889193596) (lf 4094009387) (lf 4094009387)) (lf 1597507) (lf 17114587355)) (node (node (lf 7969822186296669536392) (lf 3318163) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12148170915) (lf 119310502125765) (lf 1062975421309026468)) (node (node (lf 53328528777241) (lf 15033491552) (lf 53328528777241) (lf 53328528777241)) (lf 31339638497305) (lf 16040730831) (lf 1135037413930401964))) (node (node (node (lf 1417373) (lf 141304358953199) (lf 1417373) (lf 1417373)) (node (lf 26940786647049) (lf 128655075131446) (lf 26940786647049) (lf 26940786647049)) (lf 34638576148527) (lf 51683154018330)) (node (node (lf 117110136316053) (lf 3195173) (lf 117110136316053) (lf 117110136316053)) (lf 15906218149) (lf 1613893) (lf 17248821471)) (node (node (lf 120407194820755) (lf 10201636888) (lf 120407194820755) (lf 120407194820755)) (lf 270246767524986916) (lf 58829979623499) (lf 1925227)) (node (node (lf 3422871587) (lf 12080783412) (lf 3422871587) (lf 3422871587)) (lf 16711622837) (lf 6510223433) (lf 69826438324303)))) (node (node (node (node (lf 1597575) (lf 811059) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 17046683665) (lf 29140078370853) (lf 29140078370853)) (lf 279255615845777434) (lf 5704810516)) (node (node (lf 1187857) (lf 17249050873) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123428) (lf 139651399532616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 105015911309487) (lf 16980385949)) (node (node (lf 6715326495144419672198) (lf 3211583) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819226795) (lf 125907840344261) (lf 7181459523)) (node (node (lf 12684894365) (lf 15704563818) (lf 12684894365) (lf 12684894365)) (lf 34638307680295) (lf 5167996997) (lf 1941613))) (node (node (node (lf 188423) (lf 141303956185305) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 100066832859176) (lf 125906229502117) (lf 125906229502117)) (lf 33539064504365) (lf 135254427353238)) (node (node (lf 3422773267) (lf 3227913) (lf 3422773267) (lf 3422773267)) (node (lf 129205167038635) (lf 136354475212896) (lf 129205167038635) (lf 129205167038635)) (lf 12685025441) (lf 69825364451359)) (node (node (lf 119307280507029) (lf 3244363) (lf 119307280507029) (lf 119307280507029)) (lf 3691421747) (lf 13893165251) (lf 130307766132963)) (node (node (lf 12819112095) (lf 12080701492) (lf 12819112095) (lf 12819112095)) (lf 9076653869361651925158) (lf 5436465227) (lf 68726792429613))) (node (node (node (lf 237573) (lf 17249050861) (lf 237573) (lf 237573)) (node (lf 100616656707747) (lf 123157382692916) (lf 100616656707747) (lf 100616656707747)) (lf 139100906021045) (lf 136903762026697)) (node (node (lf 46732801155093) (lf 3211543) (lf 46732801155093) (lf 46732801155093)) (lf 7315267629) (lf 6644342851) (lf 17114587343)) (node (node (lf 32437673631771) (lf 3252619) (lf 32437673631771) (lf 32437673631771)) (lf 12282388627) (lf 128106595147913) (lf 7382777926)) (node (node (lf 10805829785) (lf 15704580202) (lf 10805829785) (lf 10805829785)) (lf 12416639157) (lf 14966972615) (lf 909419))) (node (node (node (lf 253959) (lf 140204310388959) (lf 253959) (lf 253959)) (node (lf 252224121671548936) (lf 109963645616186) (lf 252224121671548936) (lf 252224121671548936)) (lf 69823216705567) (lf 14967070875)) (node (node (lf 7822230220957683957892) (lf 3309863) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3288719403) (lf 55530505150531) (lf 123710025113761)) (node (node (lf 981871590655615122) (lf 12080685108) (lf 981871590655615122) (lf 981871590655615122)) (lf 270246767524872212) (lf 12175328513094859710530) (lf 495455339820105802)) (node (node (lf 11208532131) (lf 12483436602) (lf 11208532131) (lf 11208532131)) (lf 12416524441) (lf 123709085556937) (lf 140203773485263))))))
set_option maxRecDepth 524288 in
private def p2461730 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ff6358886a97ef1b1431e4bed905e212c2008bec972f2fdc002803100562fd41e483d107aa25e44d0882f1092212c3b6864f172d2f56017802b105e212c2008bd497f710044264bf7800a040c016802b17ee26a444c89a107aa04da5fbc031005a2fd41ea89a117ee2fe630f898c97ef20bc5f78b4497eb00b4015813697e720bc5a24bf197de18f2472c96111c92fbe358886e97db094c4bc4b938eda2e4a5f5c6df01392fa61aa843497cf258c4734be186b62f825f2c7b316992f8e2c084f497c3116421a4bdf8fce21aa5eec46907be133a5edc27b12f12f6622f843497af0d6c1e04bd584fe25e25e9c7190ec12f46291807c979f20c41a983e507812f3636a8bcb8b221a0a5d5c7cf00f92e0e4198bb2874314bc29d8550825310044244005975611d40028129020600bc0168bb112f20e844c0883707ce2edc1e0897d067a0dea1d0c129000a2ec44bc83a1005e00b45c1847502ba2f344d4847b17952f3623a815d173210345e5caf313092e661f981d11716133c2348b98979320bc3278bc79146211a5e2c64910992f0e1f5882f12ce00a41a98b5d176e0c8c133802103fe0e3c1c98467096203f45e0c64910952d96018802d16c92efe1fb8848977b194c4234bad89262bca5d5c005025206c4081805f000225945d589810216237c47088ad1162239c4688bad02cd2eee35a886e97731ac431e4bb786a60f7c1e04bb38c8a1b3431e4bad976620dc5db833d068225f41f083c109322eb44d44bb7906e0f9c5d689a909320f041a98bb596fe25f25d5cbab176725e45d8c02f005609fa5d7c6d90c852eb64b6896510de21b42e78ba697570e9c19e881f067e0d1c4be8b8d930a0fcc2298b8d133208f41c74ba98b261a0a2a8c55113112e9e3fe8088974b1b5c4454b8386f625f25bdc46b00f900165bd8979048e04a40d8810300be00044b280051302042c41b88df115a239c0b38b8317470d4c1f083c2800b2dec09481b102060e8c1d2800497432e3c4cc4b9f806200ac45a4b9d913e212a5cbc90713292e4e1fd884c800b04840024b578ff621b2002c005106610444d4493787e608f414f44118fce21b2002c97900be25b4017802d00022594002898502ce239c45688cf082209645c7808913320dec5ab897d13120fcc2298936882325b44b28b9304b20222002c979048e25bc4b3802f005a00a4002841108320dec21e897d07e62e3c4cc823d126e016c1514b8f8e222e3249bc967005208f41c7882906b20d5c3aa8515004d10464bc806100be25b4018802f005a00ac4b28b9304b2022446688a911da24540ed841906f6114442a8411120f262445ac5f70aa910463b583758f662662002c979048e25bc4b3806100be25b4014800500062594183841106ea25f41f98b8f116a022446688cf11a222a445688b111da240c49b81db05661c645c68999047a241c151805b0a861f7c29b875e971b00c4017873a920f1dac4c485f70fbe206245ac30700c2017c4b680030002241c5c688a911da076c5cb88b497371b5c3214b978d6621bc4d48b8b912a2e62483c37512fa0c1c030805f000600045c588b5932205a447588b5120e0acc38c87f30ebe14bc2e5864310ea1b5c4d44b8b971626745cb8b9990b226925cbc02f08d221943cf87c3169a26625cac5330ebd2e4e018802f16ae26243b5899917231c4439d4b8d80c2017c001800111ca24045c64b8f860e018402f896d000600044b28331121622a446688e5120202245c6c16905662e2e3f987190ebe14bc299898916c62d1c4c64b8986be0d7401348fd92be23f25c3c89f170b0fac4244b7b8362017c000896504a6042c46e88df11c222a445688b111ce23445bd8168970725f45c0c34116ff00bc016837a96fb0fac4254b7b92da2594128808911da017c4b681db16f31acc5bbc5ef0dd12dd6290857296e71f0c4324b718cbe211a5b7c5cf0ebd2db64688b6b92be24da5b4c71910452d9e297875e96cb181c30d4b638c8e18fa5b0c89b0c9a1b343864375805e00b41ba4b57806200ac5ab4b5f88d213525aec35310620f941e14b5b912a2d66234886496af15442e0855496ab0d04221837696a70cfc1e5837a96a316dc03e4b4f8a0e1cea5a6c7110e712d2e3dc87bb00d12d26232807c968f181c4114b458c9218f25a1c12307512d0617f82b0967f24ec4b08928967b1d543a885b90a492cde2f08b3696770b1c3ce4b398e261e843c04b37864e027259ac7250e4e009a599c4a7094a0272598c72710552cbe51880df14bd2cb646680889657034430c4b2986ee2c9e1098756964b20cc25386e1111d2c8e068837a9643124421a4b1f84a60e9a58ec86510ee20aa58dc435104e222258cc7570e9e1da41204af98026089457c4b178d2601f258ac46315e92c4e1b08363004d2c463cb879d05f216bc03e4b0f90021ffc04e4b0d919e2c2e0348b09915a230a583c7df0ec12c1645480d91607229c0094b018e52164c3cd4aff8e521cac0134afd81c22bee0098af980d2229c4b088c095ef23344b0894695eb1f2c3e4807c95e70d54229843495e311ec4364aef8a0e2a52576c5390b1a13d2575c25704b22ba600980891156258c4674ae7919e0222572c4ed09d61e52571c5710ade16c43014ae1822a18fa56fc23706b20e1c0138add8a36189a56dc0f70c4d2b660be801500f9) (ReplayFast.packedGroup 6 0x22a4460806903ae18643038a0918fe1a0a650ca15115a27cc10982230442085c6478a0513de329c5068ca109ee322a653ca150e2632963268a010f42315a650c8ad13e6084c1118c8f115a27cc11189f70dca28541098713011e022c4d9806f00d61a9c652867d0b2e13bc2348395104e0d4c6268642991f27cc4fb8a15191e188c50a8395193a28543898621011e01bc650868f0b31323e21e8469191d32964f98ca1194711a41ca4ca1936625cc414835706b20d4c01389fb09ea14bc64fc2530ec5324650a8c91193b318c50e4c97887a216a648c8ad13e6088c4fb8213192227bc32a864b140228142838c971937034430f4c998c12182c57d4c9788d20e5a648c8ad13e6088c4fb8213192211a431183969923048411189f7042611a46484c9586ae0d640134c938e261eac2848736992301ac4b9838f072e0d6407e4c8b8e261cdc30f86170f5618246454c8f943a32363d48856991726bc4b7809f01aa037457d4c8984a60eaa643c713190b1e8439b4c8392c622aa640cb0d011131fe35886ea98fb0b6c40d48ad942a1c4c3d087df0e6e1d8440a81ed05b622b263dc6531402141c3248a04915b09bc4d7896f013e1d843af8813102a13642d1854518f622b445588c31256004c034850b01ae182c30c4c7b8602027c486833098f30cfc1d44c778f061e042d0857c98c302b405583cf18c131d606d837898e720d4638c499111131be3cf8b4c98db23040344c6b887a2162634c86d18cf11d42194b0391522c0a632c475087a1342631c7a910a9318662e89fa98bf037c30c4c5d8932134a62dc0df06f131663d1885498af141c39b4c558c8618f4326854098a70aac15786750ce605840b2857b0aee2bea49dc9611275314627585ab0a55313e1bd837d079210f426a4c4d8196047a5bdc46d16f5312e1f383be98931a745d588650d3e2dea623c5ad0b293116443888b093a2cda3ecc5bb00fa1a7c3ec4c438b6e1492620c64f157530fe2db852a987b02ac0578a0d0c9e1c3261dcc3718731f3c58b4c3790ca11ac58b4c3587ae013c09b4c338c922ab2618c6830c86032434a817c985f06f40e484d0962f1a5458b4c2d8a7e13d2615c499111530a61ff81e702b1309e2348390984b192c31f4c23846e009a610c5150ea917161e785c4983f0c941524c1d84ba0a8a5f1c25f07852f6e365853d0c812ece17a807c97630ff44254b9987fa21225cbc24707852e3618e826c92db0224242892391a625744914951848e1d9248bc963122d1546391882a800b040c2a889a1000a25444c083db106e00bc0168b8106f6261419e88b1091a0f9c1e38979048e2ec24a8c55113420f6c2e2c02f005a305a2a7c53f0a322f8a002c0051302040c4be8837176e12644d483a188ea104202fc5c30b8900162a889a112fa153c1ea802d0056001441989a9026e07442a889a107aa2e342084005820615444d0897d0a9e001402f89a9074226545d98bf8874300ac01683d5026e07445f6898d172e0e844bc847507e6133c21e8b9880bf25f42a7802b005a15444d083d50206041c09b81d100be25b45c6886d10de173c60e899503b623b445489510d822d944c6864517e12e36017802b08ea0e9423d898508a61344267832b07e62f6a5c5c96112a1153e0818031005a153c4d28895114226a44ca87e708220e943b0876510d62e7c40e852f0d62262430d863b0c8e26322a7c55113420f544be810312de259c016802b026e07442a789a91066226c4ca8bed131a2e7c4c4864716c614f431e887d0dc202745cb8b8b12f210f41f98907866e132a1d0c03100560e84323890687430f544b38031005600a45c78999172e25e41f9823d171a2ee44c2841b087a0e3c1ac83570c7e0e840134bb986aa114c1c74b8d87aa2e5c4bc833d103e0d1c5c64b9784a62ec22a7c55113420f544be854f104e10441d2847b176226144bc845307e60e3c11e8ba08a9f00ac016855113420f5409b81070206017c4b6803112ca307c4ca81db11da22a44668b9710da21ac24080891772172c2e1864d0a9d2e5e4b68965172d307e433855110a61b944524c1d806200b401586b10dce187c4c6863d0c86191c297854e9173022445c88d69837110c20d4c198bee1bba608c8290f2d2f560bd86828aa3040c2a88bd4978720bc425455198220f244178031005618fc426852f0aa204843b6897907a20f5c4c08bc312f92f565ea8c118c922fe64c68bed806200b430f4bd597f20e744c08bed17a92fe60818031005a2fe444c89a9105e304260bc33f06f530561f2884c982713a42a04c11968a303e3588bde981b1fec4354c0b8d7221ca604c5210e9d2fd641a8499176d2f5e3f38ba78e221d7a5d1c7110ec5239e38887e70ec122c62468bd6873b20c45be4005800a06c4081800112ca0e741cc88370216238445888d111ce2e9c41b896f12ce25b44b28bf507ba0f6c4bc897d174609845db8499092e26a404e85bd0112301e3fe886c8a9f153c4c44ba788ea2e9c1e483db07820d4c4be4ba7800a2fd2473c9a100be06c40008965073a0e6408588df115a239c0b48005006200b45fa83c9174e301c3248bf8980f20dc4254c05864602725d3c8a3113226544d486b50dd52e5e3f68ba6873b0014016802b13022e5c1ce813698071ae437785c58b8a21aa600c02701e2033a5ffc3f71095)) (q (ReplayFast.packedGroup 6 0xe0c62a8cd59066221a62ac9ef0c0e185c27b8c5f13ee288462a882519fe218c1d08cd499ff1d3c67f875699ab02b405584d098ab28841c189731366023c69f870f10521c94393882318aa009c064811b13f634c466a4d3f815a02ac69f8a151a7a218c3f0886d08ea134269fc7c31a7b21943ab8385105534e63d08cae99ab0d1c66a4b5f815a02ac1fb8b5e99b31f0c40348d191a20222630c3c918c233644fb4d27941201ac03786a70d56192c5068d271a72192450c4d399a7228844f78a0d0706191c4198a010c8634bc2fb852f112a1bc42a9888b024e11d46958493195227ea69ccd39141934ee04488d312ba23cc0ec4d279a4e288469cc6b50c8e337c5004d37989a20aa69ac353105534ce23d886e9a6320a4046808b00da12b422c843910ca1e2c1654d278706349c4ff86490c5e286469781031a5622544fd888b068e11d41d44d2f999a34ac4fd4d2d906a34ae44a8c2a9a5302b4055847509a5349e1c184930f223496419888a9a47022c4d980f701e2047a68dc4930f21346662c8a149a2b008c0bd8cb2966b2cd45084791906634641c1808d011601b4035888f1a3610cc21a8d1502fe00843c8882a9a2b05ec68a882a9a37226c1c1888f112a346a690c5130edd347e08183a89a3b164c58084310d05346e4d9897316260e0c037806b143a1aac68d85930d0610c46818b009a37023c04688069a3321846358a1c9a2f1ecc39b4d15811e02344d9897315fe201a689c8330c791e463c882ca9a2302ac05483fd0cc63172687c79f0ea134262218858995332a44ff4d038f3e21525e0c82f1781327e3888c9e99eb1ecc42a4ced811626cc09e80c3023d33ae21e84ca999b02ac05483c9079e0f544fb89ef0c96317607b815a96870d4c4fb4383870633aa586c0ab015204541f88158870701ac03786cd0dae1aac5068cf50d6202b40558d091432337c5008383161a27ec62e89ef07aa225426a84d3087a11a423a89f7067e1bac5a1837898bb33d432380af015602a40ac815b0c6618942b54b0d815a02ac44a8c5c870733d435886cd141a01ac03786d70d56342466f8a010c8e20cc05780a9161a0e0c1f38ccd0ad614843b84ccd811e01bc297853b0b2a1dc46768c4f942a30063ef8b2d8e321d7a586c6cd141a33d435880af0152191c2b9857109ee14842978a110e221d7c39b88a9901a1ba21c1c6cd141a33d43588cdf1402191c35886cd141a33d4035806f0dae1aac6848cdf140227ec4198ccd13de1ba437588950bde17d40eb81d5115214bc31985590c4e0344586876b080e11a460083831a052c364d7896f015a02ac04f8a110ee21c441f9876313ee096419f8c4f0112089458648a993f620cc4d7896f015e02a404f808b13662d8c2b58c4d09ee14844158a110e1e1cdc3db880d00d223043b088a904b22cb2666c6b10d9a283467a806b00de1b5c3558d090792337c50089fb106602bc05680ab0152023c4d989731a1e2d8c2b58103021e13dc2908513004e28442ca8c87142a1cac415833d041a0ea43cd847510be3332687c3c913f602b405580a90c66054c06880f713ee0cfc1bc843d1a1e1dac4f98253112a134423a83a69a1f0ffc3b84b3b8e562cea684c833011e26cc03589731122192442588471a1227cc202876d0ed20fec1f78d0f0c7e304c2a08627004603ea687c08b136601bc4b9811f0046030c29386269a1322444198649108e212c1e48d0914221d9c5ff8a0113ee0fac20189fb13de094c19f804f04fe084c419808f136634141d5870f0e32040c50a863f0f86304c3ab4d099122212c68489f70e220f2444883eb13f6094c19f8d049a1b0cfc1bb4d0b86b610ca684c89117fd341e3cf886499f7034467d4d05874e1d8423a87dd1111340e4d9897310562cc43928745004e34060788394980301ac03786cd0dae1aac67a8833136625cc600872310560d641ab8d01004e13ac277874f0eae2d8c67fc23d0ee9300641986d7011e022c037806b0b323404600818108be33fc43e88649a0326cc4b9882906b20d5c013851b0eae13d43148ade980326cc4b9882b16621c946004cff811a01b41aa843316620b2a612c115184933f61a2860f104533ee27b862699f3088c5a64cf789e2150267ac06f00d633ac36686d70d4d33ce3c8843a99e3195c5d84cef96ce15aa676c08d00da1f0c391879b10560d6c1ae82c899d7303c5104ce98f3e1cda5b6c53716da0222673c6531099339606f837a99c71c44670c2530ec1337e2fb86e899bb045466dc3e902b1336605680ab07922d7a66bc11502b133565ec89fe99a70cfc4114cd18042008c3964ccf84a627ca666c86309a1332e23a886e9993088c5c84cc78a5e15aa662c5070c2d330e35887dd110d33061f589fa997f0fbc1e14cbd87f6212265dc5f719731f7c4094cb7906620aa65ac7f110d532c665887a1142932ce2cb8682973720cc5cd4cb1915a2854657c7130e7132b6396882a99570d1c58f48b58a0e22d2654c3470751329e1f28353071d32962fb8812994317dc40d4c9d88ea11ec268845913fd32463f88760991f141439b4c8b84e604ca456c8ad13e6088c4fb8c9107ea285464e8213115a27cc1118221042e323c50289ef142a1c4c047806f00d625cc65080d101fa008c05880c50b2e322c6528a0c9917324c4d7896f013e322c2808013114e) (ReplayFast.packedGroup 6 0x2bfc1654d6388ea0e0c694c8951115313e627882b07062b7c3218103166a27ec62a8b43015a02ac04589b3067a31340a38d2906aa27dc1e783a908ea1164265479187061e444454d2993f6190c08180cb1366022c62681471ac6009419e80ad015227fc61883650b2632c45088d2907520ebc1e9824713e6359611e829c9ac70cf44b989b31626009c4ff835713ee0f3c1d48d2988f634a444a8a209ab3022c0358c95819a05f2627c52f15be31543448a0d140a2d0c1c1808b00d620ac64a802309de14ec3418a0102fa17dc2a685071422313c3e18d1c992b14bc4d9808f0a8219544f78d59103a317c64a89f69ab31d7c3ee87e7144234ae44a8cd4966b2b7c62a8b43070620dc59a8d631a5620dc27786831ab220aa6b1c38315be2d0c5028c55166a20dc046808b011e190c08a89ef1ac6285440387190fbe20ac19e835b076a0d4c4ff8c31111e27dc2ba8a2107b6037c3c1841108160de26b1c837011625cc4d98d371055357e06f861e9a572e244154b35906e25cc4d98d2b0c86046c57f8cb1166934ae38788370a5e1d7c3f38d2b14412e264b989b317113566045806b06b60d7c0be4d37906e190c08d835b06ba30c42c9802698ab28145a1806b00de287435787030c9a194450089ef15be0e0c045806b18b228546678a110e4634dc4fd8d5913ee3154413835506b232540be8ba898ab02340478c55105535661ea80ad01560cfc06f8d0906f227fc21e84d108ea124c2088a209a6f02b405588371a6a27dc68489ff10b210f424684d0999f1c443d98c5696870e0c4b989b31686287466788370c7a046c69b89f706a631646a98a149a6f20dc31e811b143a25cc4d98c591a1228544ff8aff1a370d6c4154c9592e626cc64a882a999f27ec6af81031686287456f8383199e18e46ac8a211ac634dc3ee888f19aa11d41d483471a3627fa6b1c383015e02ac035806f199a1abc44d870c9a6f14bc4fd808b136631643af8765142a1c3c388824704a6215450889f30f3e34dc05680a91366023c08783ff054a0a743b5823d046215044158d1d06c9356629789fb015a02ac3f388590eca21b4578843d04a611d44ff89f31ab235861ff84ca999f2d0c50e808d011e333a6afcb43143a0e0c046808f0c7a333e412882718ab20cc4058a210fce2b7c62c885510b221b45788a150f3e10f423a89ff16eb1e54340843496872b7c1c189af015602a404f896f0d121a3c5068a0518aa28845a1863b0c7a14bc41b89fb0fce1d7c3b2881d0e3621b45ef861909061ae40688aeb02a603544f74b4398aa28841c18adf0d1e28146678837022a18e44f7852f16ea1f9c3af881d0c3220ac06f8b4296eb1c3c5ba4ccf8206315451080ad015627ec3f38d5f10da11d423d89ff1ac211644fb84cb1ab20cfc1ff8ccf0755358605680ab08be132c1fa8d589abf02b405583c9079e27dc2348d5d8996356e23a886c9ab3022c4d98d57823e3134654c0c9086931561c1883319fe18f40818c55022a27ec630c8951116318423a849319513156081852f106627bc69689fb07aa225466a888b0fba11d41d4881f0ebd2b7e1c180af015601ac0378c5515be1a9c3568d2391421c3256fc38318aa282456f8a111a461a645068d2f144233fc29788330e2235563af87dd112a221a6a9caff105535461b2882a9a9b14bc31c4d4988021dca660c0ad015611d464e8cc109a5327605680ab1939350638888229a472b7c5088cf51439308e2978bd696eb1f9c3af4adf98aa0e0c05780ab00d601bc56f86ab0e1a350462a8adf00d601bc35586ad143a0e0c05580ad011a25cc04788671a922dd442a88590f3e10f440587e718b221b450a84750e461e542658595004613ac27786270c7604f407d4b7594320e0c50e80af015225cc4d98d23104a209c41b89fb199a215442c879f087a2dd450085210ad6189c3ab853b01e2308a5bac38316ea353431280f70eae27bc109823d13e6094c6a7c04f04fd3536313874b07292dd64b989b316ea1d3c3a8863b0a36084c11e823713e6009c129810f04fe013c4f74d23943a18e431e8d4d09e213a43138d351a4535364b989b3011e1504290862701e2348c01383df06a608dc6a5cc6b071d352605780ab1a8f228c3864d458fba21b25bac9b3011e2dd4609874e9a870d542a84d4191362882698c76716e92b7e56f88a11a6134f627b86169a6334c45108a091a5e2832698c89515bf2b7c62a8a09070634c25bac0af01522dd2698c0af01561c345068cd5144234be3f38d2699b317dc2a64adf98aa0e0c046808f15be286466c880b112220b4432884b095e222a66cc08d011e336256fcb1d011a023c66c8ade963b02340478d3095bf31541c180af01560234035808f00de202c56f86a711261c3256fc08f011a202c4038c55070626cc56f8b1d182633fa58ec8390e9e1d5c3ba8213047a27dc4198d2f1056189c19e8b2295bf01b44b989b30a421d3c3ab876b1a7a09043138adf07162c7269fc359105534f6047806f004a08042ca879a9a4f1ad44354cff906618e262aca09070601ac0378d270dca1c0c61e86450c9a194450286ad1402181c6628a1118aa1c0c3228a050c9a28043038cc5142233fc046808f19b219444f78645140a34f462f89f69a7b20cc3228a05011a023c30b84f71a7a34c6391880699ff0234047880a98ab))) (q (q (ReplayFast.packedGroup 6 0x354c4e78aa51b2e2ab46ce8d8b1b4e2aac3f38da49b4f11642678ca9037a047a6d2c7b3102a215c195843d0999368e02b8655139e28144c78459099a133c19b833903c6027403e853d0bf615ac2888c3e9b3b2a946cb8d8b1b3936861bb8213053d367e0de84c31aad367655687e71b1a228455184591aa6273c502898f1952047c0de886b09961ad419c8b17154132a61b18ca89b331ac431c4d8b821e015c0898aa51b2e2ab4502898f1b16209c6cc8aab08b210cc21a8d9d0f422a9c0cd82bf162e05fa6cec7e71b21366655687e71b31362e5528d971b162ab26cdc53b0c71362e55286551b1536663d98d909b2f20cc4e78a051b1e222444586df15fe0c6c26684591b1936463888739102a1d841098d909b2b1b5c4474d938ec2364619582470539363e44a8d8d99ea2aaa6bfc82f1afd362e3f38d8990d61ac461186389b0f06ec0ca81e89b0b147c03e4d8385522ce26a9c8371aa536063b488489aff1db46734d7d8eda213a6bdc76d109935de29f86389aa70f9c1ad83bf048e22c408e89cf140a098404e8d77155a354c3b087110e322a942a88aa69af3163c27a4d53939e0f9c1ad88b10236263c3f88d529aef273c50286df111e1f7458787611aeb1c645534d738a2a15ba6b8c51f0e9d35be21d843303322c423e9c089142a22ea3e8c7d100f61f4a6b6c331011228544854d6b8a6e35a6485893392c224ca6a9cd53154d359e1a3847b08352d1603c80770fa90f160e481cd16890ef61e288270779327664e88589ac71a8c350807c9ab31a7434f807c85270a5414985729aab12f425883be9a6f17dc3ef87a3102534c61c9838f034603f267bc49702220f0259ecb3d19db00e43aa4ccd8e22315a658c2310ea131ee3038c5e980b01246024c3d8c0e185a5c4c0350072189a5bec60719892d4e38c8b4696670d0419f8a6a95ff02745998afe968712ac57fc6e111152b7e0e48642942b258446649ff89d6165a4b7c493111d22b61a083768f23128c1e3408f8f6e1ce2036c89100d90236123876281171c4468b406f824e1bc2036c82d110d01ae56f806b12de28644ff8657105e01bc41589b307060234321808b189a25cc69b8a150e321e444d9897301160e0c56f806b12de2864417806f1056023432189ff0cae31345c4835b186213ac1d8835d06a602b4055806d1632218c42f84d480df0e0c4b78a1915be02344ff870f011e01bc3928790811f0e0c56f806b12de2864417808d0c8620a4387810313fe194c500865713de1a3c502897313662bfc391811b018628444fd8d63169e084c04789f7067e0f341d4408f994601aa037c82f0c861c3c32b808b1366023c0378b35023e2d0c3c8ca1118f622b439d408d92de28644ff86531366023c67b852f12de286456f882f07060234047882b16a61a0c6ac842d08621e445be880b0f392df650a8a2116bf1fc45964b5392de28644ff86531366023c277854093ff25bc50c882f13fe2df44b78a19113e01aa4ffc38315be25bc50c806b105e18f43478a0513f6022c4d9808f00de227c5af884b13ee100c20089ef023e31344f980df166a20ac3918a110f27088c5a9406b8f2625bc50c806b00de192432786ae8f2730f450e8cb1199a27dc3c98ced1a1227fa68cc8991115344644c884a99db2b7c4b78a19070620bc31e8639015a02ac4b989b3162613bc27486830c4e109c2168ced09951e4e56f896f1432287461e8383105e18f46588ccd0c7225cc4d9808f0f26043c4158aff09e2150450a8d3118c628423c9c9fb13ee0cfc417863d0206022c4d9808f00de27bc08f83cd0192344451083a9011e01bc3c94d11905e18f40648d18999b2b7c658896f14320e0c417863d187a022c4d9808f00de344408f8c4d019233345108d1990562cd4341878f11323352666c82f0c7a03244fd808f00de10443c9c47508f627fc68a843b10561e4c3414cb1870625bc50c80af015601ac0378d470d5d30f64b78a19070632c437288a3187932c650e896f143220bc1c1806b00de1abc3248b450c7220bc3248b0d023633d45088d3100d625cc4d9808f0a82304c27886271a6a03ea64ec18f0dd5319638c87f119c13156391874e989f1c3c3af4b758206190a5a1c9731366009c5c48b30966b008c0648cb2963b040c63c496f95be25bc3478a1d1a322b7c4b78685141a2d0c3238a010bee1a3c50e8621163a20cc59a84750932124c4fd89ff199a0d1c68483a719ea27dc42a825314221e7c4f98723047a1d5a59ac383015a02ac44787910fba27fc4098d090f3e1ecc4fb8859142210f4391875709960e044154b1d943a20e405680ab144222943f3885918ca21b24b7cadf011a023c5028c550d12283459a89fb163a20944138833101628843f3896f142a21b456f847508f627fc64e845910be2dd24b7c7e7135e027c4b78719196a1d8443681b90d720e7c41186090c162baa58ecb3513f631541c1808d011e313c6b18b1d0822288444a8c61900e335258ecb1d15be315459a8c4f10520e0c046808b12e626cc57f8c61095a05ec22c86830f2610e2630c70f07063184321852f1aa931864fd83830206318258ecb4315be315459a89fb189e358c387838301161044510888f0f221f7458e8a1119621e3c5b38c309ac720a456f808d00da25cc4d984751ac6288423d89ff08b210d4219817b041e) (ReplayFast.packedGroup 6 0x235e3a9840107fe28b46a98a6f07e6296c26283c91b1a2a943b58dd504de2b8c46b4ddb8ebe138c41148d7955a2a9419f8543139e280c4e6898f17d622845518dd904b236a45538cb516d21c6435d86b90ebe022427188d70a6e249c49c4da98e461f0c6d485509bb30eac3b281030a5e21ac6e8c6b10c852fae5568aa91b420cfc501898d139a2aac6d3886d06062fac3dd8db19b620cc44b1890c97d72154555464187561d94081852f0c812b8e44a889b15562a8c19f89cf140626344e68a051b422b8c123825917d637443dd87a3154e2c3c0d48db112c6233c4868089066217bc40c4db18f7636c26e8ca03131a37425f5c9cf140a2fac19482c51baf31645534ae39b42219c204898d139a0eac3b083a70eca06d4082871b0a5e004c457895f15c6248417e84889bab37546e988a98fba225444d888f15562a8c35888a910a937564198dd38fce2ab26e8c8151026215c2fa844b0892373e1988b0980d22c244864dcd8e221d7c41184e30a6d30466088432925b257c4964d8d8ea6354c53783f314b612f42a1826f140627346c78aad0fce36344508aa31b9635ae47382591ad62f5a6e5cd271542273c502898f0f3e1e845538dcb057e2c5a6e5c43316022c4a6e4c30306020e9a6e3c2c5086535ae3888b4d0e6e2054409822509b20cc42f78d6a9257258c4954dc58f3e1ecc6dccaab1b6b11644324db38f422a9a687cd0f102936be062819701fd36ae10082449b0b082410384329ae720a43918727059610ca57bc7dd111d2b8e4e78a050756040c3218ae317fa2ab2571c87917d51d4e6a98a6f04de273c501898d139a28144c78ae31ae61cbc3b58d9719ce296c554833f079e1d4c57b8aad183e1334267832b06721f9c40a88190f3e179c6c28a2d1b4e21945554da7879e1f9c6d0833f10da120c2408db29b43095c38e87609b0b1dac32a805703c636142b94c1f940a263c21e845908ae11541bb8aab00fa084c28f88570f3e1d6257bc8331112222c6d786df00ae2bfc19b8c1e8ea71dac6738d5314de150c502898f1b420cac19c8753155a1f9c40a88190b4a36e45568a03139a2294372886b10da017c2fc81b909022bda3a9c4c9066e1dac4e78a05131e20cc44a8db515561e7c3d18aa70e462fac43c8b0f0c8618f40e781750a76155c01382310ea52fae4198bea9b431dac6cb8a5b1aa629bc19f8ce715520f3c6d58da1155a339c4e78a05131e371422c88a11b4e132c41488271626361c28a853b09ea10dc3a786430f1a1ac465a8aa69b8b2ab43f38aab114a21ac3588c6b099607846d1c98f139e19346d18a05086618ec297853d0ebe027438c82c5154d3686516876b19ce2aa46a98a6f1b2e296c1e7833f0812273c50189cd140a263c433889511362aac6e2843d08ae11546d0837700fa091c109851f07560e9c08389230ec21c3c42b879f0ea5248e3f487eb0112248c2444dc59b4e132c4148b131b0e145429d84370e9e13d4176878d1b8716bc3eb4dab8caa015c0ab815901a213241bd8213054d35ce4e78a05154a35cc6d58daf155a36963f38da515561164266832b1a0e20526e0cd87086936be41988891116178c37086cd15fe0cdc26684d308ae07a2427c76d0ca6213a6d5cd7315c635fc6d78dab1b7a2ab26dfc6b519692bde57b80889b7b2a943888a05131e1f9c47382471b7a0cac19c88150f662aac6dcc8a11b722a8a6decaa5140a263c14f82130e721e843d98aa7155611644508da709960d541b08d87048a36ee15f84369b6b20cc1958337102a1f745f5cb2517d6223a6d7caa5140a263c6d58aad0fce239c5eb82470a5e36bc32685671546229422c8db5067236e658b8d27154136de16384329b6b0a742658da71b0e0d541b0843705d209126d7cdaf1559368e4138da29b5f21ac358863a9b57363c5524da7886a361c2654da39626364629d863e9ae72a94571865500ae05640ef8d731b4636326bec82f1af9362e1aa84329ae7195402b81590992354c5378a03131a363c55687e70e22150c1378d910f6a1edc4738bd7048e0964297829d04261cec27b84d90a1615ac49685e712be2064487833095c7354c537826f139e280c4c689cd140a263c0818d8b0e5e1dac6cb8a5b067e2b8c5568ce7155236ac1e783a90756120c240824704ae35cc5168da7155636bc1958db38fce205440c87bb00be022446789631b63230c47b8b4b0452036c1bd4daf899a0a7c6d6c43d04260dda6b9c76b0226195402b810f054a0a8c19b8231013a009c29e8d729b571dac5718aad1aa629bc6cb8a5b067e040c6d58a2d079a0eac1238da1139e263c3f38d9f1952132c08f832b0386205421a879f105236a2673c82f19cd36ae6cb8a5b0ed6195402b8d9d15520f3c19f83ab048e0a9415184c904262c8c0ad4d9d905e2132571c76b139e28144198ae31112222c37086cd0dbe2bfc19b8325099a134c1528457028207a2571cd5314de365c52d833f0ed6040c4e7898f1132226c44a8aa915560f3c1d5824715c6367c6ce8da11952132c08f832b066e026459281c3102a201c21a879f0e4636a658985150e9d368621e84c11b41367641989cf140a1f743ef8b25111e2a9c08f8c4d0dbe032421d82c501392b8e41989cf140a044c32a805715c60a94447832b0fba2c3c40a87a3154d365e11e8bb895c71b7c3198ae29b17)) (q (ReplayFast.packedGroup 6 0x2aac22c88c315462334553869f17d5233650189cd196a21b40dc8d07067e20544098dc90bda0224466896112160cc4654c2dd05b60dda5f5caf510c9233e15f843291830cfc46047538ea62a8c5878d5314de0a345488a03131a2734502898f17d6296c6c68d5706560ce440c88150bda32a443684810906233a6abc29b099a10f422c885915552fae587829b1b2e36945524a15942a02223a9cd5314de1d4c554828d15222c3c14d8a03131a27342fb8beb14b60cfc1e78d8d102620641958dc9099a134c22c81d115561bbc35c8d569b1b1f9c5874d578e02233a5f5cb0f0536114c266832b0fce20625a5c2ed05952c3e556829b1aae0a345488aad161e0ffc1f98a5b1aa629bc1e4829b17d609bc461c33f145a280c4c685f7102620643cf82df1b920cc44868963118636e44548b4a961f0a6c5878d57971a2a8a654cd5915552e3641986cd11152c3e1468a9105362e3422c8aab0dca2c3a5c6c4cd099e0cac0e885f710321bbc3ee86b11119143e2a9855509b2143a46bc311061e0e9a380c4830c831aec437429b8c821d4c1468a9105360ffc5168d5314de0fcc52d833f097a13141e4826f140626344e6870111422aac3f388c190da120424188d70f7622a45a588c1118625844b188cd121a022419885ed103122a606d844b06f11c064338a03131a2734502898f154622942fb87e71a4e20644098aa105be1e7c6e58aa5162e337c378823b05f606bc35c81d7057e2a9c43687a509023202320caad051a2a4444d8aa30bee0a6c1ff87530cda22545558a2d1aa629bc1f98a5b067e0f241378a03131a20cc6c788a91626206440982df0c82368412c8db08537355c556828d152232a46ab8aad05361d4c5548d5314de09bc501898d139a263c42988a50fce1c044128827171a0cac26484c1086a20543cf87b3154a365c3a88a5b1b5e0a3c6d38a2d0ca2056a5c6cc6b0e02209c3a98d5710a62294556829b051a354c4e78a05131e132c21981e700b60a9c1528dbd04622e32380cd57155a1d4c42988a50fce354c537828d1522273c501898d139a36343d98aa51b2e296c4368481090631ac380832b103217b4467c089119e258c4618b4b1b3f112c42c4d8d9aae2ab43a98853114a1f9c6a98d8d065620526c6c9cf192e1c0214dc28d1522355c556829b19532aac22c88a1154617dc3f3881906562c2626581d10de10a6e6548827104a1d4c6ab8853114a2ab46a98a6f051a2a4413789cf14062634502876f0fce365c52d886d10d6120435888d70f3e1e8c5538859087a2c2419584c905352c2626584330e16079c0f082c51b3e027431d85e10bb21e5246bc8571026235c22584490be62c22464c06912ae23226b5c81d0e6d32a63a98d57155a214c4528d6b06561324260829b85361d4c5548d5314de0a341378a03131a27344c7876f0e5e365c52d8da7145a1944614815b1952069407f4d6b8ea6355c42988a51aa6273c635870189961c0438581e71b3e18f26abc89511362c3c5554d0f8f3e1d5a60fc7a310ad2c3e6a98a6f0ea62aa41468a91154617dc13789cf1406263450288331626223c3ee881310321e8c3d987bb0f720cac5538aa5161e365c52d8da1067e0f3c60f843d06ee0de411488fb12ae2324034818d0de1307e26581df037a19b431e4b138d62337a46bc81510ae11241984753940a263c1468a910ea6235c2008b13155620bc6c08aa5183e2a8c67ec64f1095307e2fb88aa9627116443284cd099e0bcc2dd81a100f92bfe200882f125f195c42548d78ea610041468a911aa6227c4518aab154617dc46b8a910bee20bc4e78a05131e24bc32b883f00b620644098d3706561e7c3d98aa7054a0a9c552872303fe154411d8b1904da2c4c1928ae4925f22ac55287691b39235e44f8aab0802365c55288ab8f66204a3a9c753105e1f744448dd28ea722646e9428d925e209c6c6826f1aa629bc2a1875307920ffc1f98a5b11ae22ac556833f140a307c57f8aa50ed60a342688d5719f90a36412832b051a343a6abc9cf03c221ac3588d571b452bfe3888bd711ce371412c873709b22bfa682c711154924be6c6826f1aa629bc2a187530792100455483ff145a0fcc52d88d711562ab419f89cf140626344e6898f1b42307c497864d1b8237546c4875f154a1c6c38c876b10da2a9c1d28da91a0a2aac0e88da706561342497c8ab155a0cfc4978dd8983f10f422c8aab10ae1ecc552876b183d24be12c8a2d11562ab45518d27154236844e78a03131a2734502898f125e2a9461d8aab1b4e21b419583a509a233f40e88b1309ae3412497ca03131a27343888bd71ad624bc6e58aaa9bab14bc6cc886a925f1ecc42b8737089213644974dc197fa19026c6c26f1aa629bc2a1875307920fcc52d88d71156374a682c1350262015406988bd1907320c0094cfd9b82134257fca03131a37145a68737044a24be40a88130662168c488850b12ae24ba455c33f17d6273c501898d139a2814419888911161b3437086df0dae2a8c5878aff15422a9c17e87191a0a095c5b48cfd0ebe183400988af1156257c4b1890f126a14dc2f7881310320b7c1984beb8fba2b8e419888891af3634552876b0ea60f242008d5314de0fcc52d84bd07fe28b41378dd511ae2094413883308662ab45f58a05131e22845518d271542217c58b82e90ea1) (ReplayFast.packedGroup 6 0x320273dc829078139e64d18a191cc62b3273bc0e31166236a73ac8310cc60fc44254e739cc6298a738c16515f539be3318e529cdb28d44f789771cc539ae46c88c49cd326ac5108e6315a1399e2fb85529ccb029c05186ee9cc71a8c3508e6195ea397e5bd88649cbb282400f801b003a252a72dc99113a2281c5238ab504460f647204e598a1a004c4984e57927e15fa726c4e50c32185c06c85450b46393272ac3411045394e201884a9ca320b44454e4f8f5a271a726c50d1252392e38e8b029c9323844684e4786ba099a722c5ad0b6e13d2721c1d9116e23ca48ec1d90afe24744794e418682208c1bd88ad0e2a1c5c07080d9087e2c0c6368e3f8a12185a71ec3411a8127b64da89ed146228bc0c3c6070dd21bac02f88c711e607640c386749c771bac0e884cf1c7310f44564e37937225e44f8886f08fe11f471ac8230c3219d433987150e2e1ba405a85bf15d138ce71983d307b22952719ca3d079e28fa718c347074d38be15c87989c5b13a431f4e2b8dbe1b8400f4e298baa177c2b84e279c1a13c431f4e25858e35ba711c9a1157e278450b8a370dd61ba40eb81d51c4317d42f78c809c3f03e423383909c3b387451f83dd144d38761ea83d31445386e0e3817e9c330f7402782829c2f07040f44e1594f22a2c6998ad49c27026c2ed8e118f3a273c1644e0f8bbe176c27a4e0d8096011c31f4e0b9a6e28aa704cd33144d324638c8c909c0f02642ef811f0c7d37f66fe8ad10f522b2a702cd331c0732d453b4e0195a237fe3ef877e9bfb2b446fc8aca9bf7258c4ab8df98e261cda676c03719d937de2fb804f0aa537d65658a53193e29f26f9c5e30dc637c604b880a9bdf00dc01a83929bdb1cac6f5c357105537a6394882a9bcf14742b54de58a2615aa6f1c7df157937861ab882b040a0e3a054c391072e0d5c121405d815201726efc7a30f662b126eec015002e0d926ecc6ab1bab06943134dd382360f026e5c0ad05e60b9c3cb4dc589d6145c5f049e380420d644f14dc19a1221543d98a609b7b0d940238049077936ae03c817c989300dc01a839697c31e544e787da93d729e44d88207077d272e10089ca93cf088c5aa49e381e2277e1c9839105ea090a4edc59309e9275e32f89d38ece21324e7c79505da1e724e5c2e90481271e1108b4c938722846244027931e009a4ddc983137526de4d389b69367265c4d949b1934626c24b3c9ab12cd258e4cf896292c3262c4b0495f92fe257a4aec97712b9255e4cd8956929f25ec4a7494d930e25324a5c993129526fe2468be0813b25cc04e494392e6250a4a0c971128101160198044807725a401d49278052249a4b5c0371b550176019805c80b300cc02c405b8066016a029c0a100a50146050805080ab028402a4053807a014a028c03d00a1015601e8054813b25ac04e401f803e027200ec01d0139006e00d809c804f273c01349bb9386009a4dbc9e7004d26ce4eb80269363278c013496793d6009a4b1c9df004d25864e5802692bf26fc013495d936e009a4abc9db004d253e4dd8026929b271c013494b93a6009a4a1c9b3004d25064d880268127024c01340918122009a025c04b004d01260248026808b0114013403b8076009a493c967004d025604a8026808f011c0134069924e01a2009c927002502264ab8088927b255c4a148c792ba231a45bc95d116d22ce4ae88b2923b25744a048af92be22ba47cc95f11f123864af88e091b3257c46c48bf92be22fa469c96311a5244e4b1893c9207258c48148f792c623da465c961119524064b0891c91bb258448048d592c22372308c94f0c21234e4a686109197252c308435192260d42044c8d50111231e469808880d3232c03448c5918a01a245bc8c700d1004e45b8012916722cc00948af915e004a491c7e712452bae0208aea988b012c62248a7805e229a3a9c7230ea504a63b4812899ef0fa467b4bd986aa2f62084c03f0211076605181d883b7028c0ed40e3805a038a072c02d01c90cc60528330845700bc1154227805e089a114c02f0451042e01f810a84b7010412d4537808614da286c0310a19142e018850a8bf3029c2fc40538056014a028c02b00a10156015805499cf1d9c6734dab85d236aa1e2c82f0789365e44f8db4989b0fdc5dc4c4387e6365a586c6571619304e0258c12987f00e46214b41807230fa302c0471899150602585408a5300e4294405d808a0172301c0af0c0918060578602867702bc30040fb806a03ea07ec03501f903fe01a80fe815b02b419d4059808a016202dc04500b50b4e1698b4083d302ac0f44b3780962cda08fc047023d09ae024826a84cb0124132452580721492080c035020109a6024826884db012413642678092099a295c0390a55149e01c85268a5b00e42964245806e0912121c0370485090601b82409b0f02ac6c34daf806a36ba4ffc5ab13fd314601c8c509b731da442648a78e221c6c38e80130452229c4b088f49b63015c0ac4da98b221e6a6d3c5fb0ad53696087866c9b4708e403e4d8f8b221e526c6c5910bc9355e35d8d6c851b0a3424983a11559354e02b815a961f065426748cd905a2222461c7f1154d230628a84f48ea71f143ca85ab0e9d0a6e0e38434851b0a34548875307fe28b41f98a5b1aa629bc1e48b0f053609bc501898d139a28144c78d8d1182)))) (q (q (q (ReplayFast.packedGroup 6 0x3b7c63647e589ee287c4f489a9042608543ab8b03115e1e7c3e18c6d11a22b442d187e510253b4e1118e409cb7137c33986e90b3e16fc636893b16061c842bf4e09955a181c3fb49ed98be28ea3fbc82f18be382451d418784921fdc4f681870d6a1aec35c8aa1132227445038ab71cb62ac47698ae711a228544768edb1dba317c30b861901c22c2c76fc5a31d713b761ec8ea986823aa276dcaa1140e27444c883d90682182430588af042a0dec45680e101be10fc0ec8b0b1c6f17d437841878fee38dc43581871cb62ac455b87dd1d2e3a1a72dc3d910720d041118e5b1d9b0dec48ec81d0c2a1cea0c3c86f08fa11fc732886b0682181c63d8187104619cc30b86190dd6002c041877b0b3e038448e4e378fee2a84555886f10d63b3471b8aa49d9b1f7474b88c29c6f0f6411188ad087a1034432879f0cea207439c49ed93da2aac55b8ad30d6a20bc6998c7b14f628e41f5892e93db27b435a86bb0d722a844e88a07156a38dc5588ed315ce3b545178ecd18bd3b663f38af09d9b1ad4304860b1d993b564178e089d9b27444c88c83042a3b32769c47d10da1f743fc8e9715653b4610a821f19313b361a08eb29c6f20bc35a83411d1638da759c3d719c927b61a08d3310d61f744f68aa1156a29c441783eb196a212c55986571d2e28bc5588e8b87ae38ee06f8b2d84460dea4f6c86f08fa11fc4f68aa913c2285c63d818693db21bc23e847f105e38ec63d8b2d0cae27b271dc82f10d61f746998a6f07d6212c32b8a2d07ae1fc45538e3b1d2e2a9271dc86f08ea088c71d4e738c12182c5814e37945e382632b8e52965b212c1ce84031c111fde1a08a51148a291c30386b510d61f743fb8a4b1d2e3a2a3fbc6b50c0e38da3d5c34116d1092659682491586275456089951416265c5068a49155e2aec52f8223068239cc55f83d9115a110421f8e63157a1c4c3fb8cfb0e721af435f864b0c8e1eac5188a95118a31b470c8ecd06022852739ca0d132e1924417884b1ce6398c55e4e73879219241a08eb31491232e3f8886c84930924465897f13ee299c52e8dbf1ce53b3e75d88231d93183c4574c0388f632aa465c249165a232c7678ec91da63b4411183d906820ddc4378d3308ea11fc23e840d18062adc76a8d069daf1cec57385a716153b561ec834106ee10f4325864714722a7470c832b09a239b60e886ea9a0f33ec40e86749807088c1ec8377087a0dec683864b0c8e39945008e6d009e3864069827f0656010426881d1180604d446888e10215341e1bd80d10c4e13dc683873c9d933b24769cac91422266c7318ac49d933b24768c6b51326282455b8e6315653b266998ec915a629ec324839c9d9339e4388822306823b22767c8cb14a227cc4bd8e631499232e12488cb1b7e291a766c7130682208c75d860f115e087415781fc95c320dc57048cb84922cb44654ea38c9220bc751884a8fef088c38983d90e721fdc45648cb8682232c65a86b515622ad438982231d913b2e2fb87e110253b1e3248e69905e211a465c3410c260f6465a86b51562264450387130446208c39c873b06ee0dec05c87ab0f5a137422088cb18d909265968ad7157229a412486b30d6e39a41a08acb14a6088c3898ec715aa3b26324882f10960f2467d4ec795961c4c1a08a530446287c4f489a907b233ec39c83770c96191c3d587ad088228ec54f8c6d009e386450a830104fd09265348ad714a62b2c1248ad51cd21924417884b07920d04759c2230e2633ee39d8cfb06f509261a08acb14a6088c50f89e91352184c1ec837b06ee39a4220843f0e263aec39c88230e761eac30788c518da22bc46c892d055e1ba437580e30a1607f42f581d504922852596ceb3165a2b0c4ea8ac1132a282c4cb8a0d14922abc52f8c470d7a1afc762ceb715793b063258ebf822a18f2596ceb30d622cb475f86b50d761ae44c98a471412297455b8ab5188e2acc76086470fe21c643af8af10a5e29c4761c8370c713b064c98a09188e2acc1ec8a930682281c4e889910fe21c64648875f15e2208c128824d0a5e14c453888d1115e20dc05e80b90c720dec3258273026628ba75fceb3135626a44f48a1f1442294c56b8ab914d2311c35986b71d7b3adc5684ebb8e3e18344114eb983b21bc275bc3410e32208c307860d1d6a1d843fa88d1115e0abc10a81fc9d6b09441268ae89d672f7c4d58a2115ae1a846b18b7b1d631f3c43245f18be21ba2757c2130ea13ab63aa874f05ee0902755c11507813aa621f821f06ed2cb6324882f10962cb455b8ac115ae1ad4751cd3307d629ea596c649105e2e2475186b10c7214bc5968a21188e30045684b2d9d521ad45068c470fce2cb455e4ea994121f9c6238b2d1565311e6238d629d4f183c306816315d13a96020834116fe093413888af115a11044624ea38c9220bc42387671d432f7c74fcac319be2a7a74ec5f71531311e3e7872310ca0bd417587570f2e1e6c28d85dd188d3a6e2bf893b18d93a5e39187c30f2a21942d68e969d331c8c3e188650e9e16dc74bc1a70d4d3a561a38b689d272da455e4e9188f62c7a747c40310a12e164188b849d1b11ec1d44e8b96d22932500ca99131628047314e898a3613d2743c7f115653a1638c8ac49d070cb440c4e818fe22b123fbc86f10d61fdc3d587ad088239fe23f8e7d88fa) (ReplayFast.packedGroup 6 0x279471a88ad134a286c75489e5024238d478e847d08fe234c66086b9142a31b445d8f0908f629ec1f48475068210f45868823099a07e4195827b0c2e140c0294e359d52234c10a830b1e1611fc23e886919812c3640e8ea911a604844d28a1b13ca0d0478e847508fe11ec23e840b198229ec35c83e9022a3c241de824703f9105e3f28417030d26be07080d918da231458188bf049a014c13f4417882e294c4d78ad5161a0f5c76a8a3a961b294c4d78ad5068228844d58c3b1daa2b2c71d8a3a935f288450f89e9135226ac1ec8f071dc5023608a88370caa18fc297853b0c2a20ac1e3870f011918561ae835f12cd105e58689af1c8227cc4bd8a4f1c6630ec20b886f14960f6c51186b1106e045431e86551486141c30b861f103a0dc45a7441788fa11fc4f9897b1876292c4dc897913e20d0434a8e35186e1e7c57a8a4d0e26208c64387391672204c435861506de3b5c20b86e703263882720c9af07922c341ec8e411e2621b2720c4751c813c4e50c89a30d2a30dc57a8f018fc22b32720ca1913463c0461b49af868239047898b7f11a63aa41bd80df1e32027c4d78f1d08fe11f466086b91e35330666081d90dd53c761a0837b01be3aa44698b7f10da21bc35d86b91e2a3c6e50a88ed18da38de0ec8e369e330d045bf80a11e0e00f4020827e8143028405282829e2f141c30b881d169d3c56182830f04f93c4e337802f0446085410f88d3013e26bc788cf0b061621a423f847d181a3c224d7c969135e30ec4ec430b90de1ae435d886d11a6085401783410615027e4b8809f1876283a185cf030616182430b8f0f89be208a185c8b3115e23ac4688169061539061a089f113e625e44bd89b91876292c72089f312f630ec52589b912f227c476b821d1c6a3c2a185c30b083d3c3650a8c6d0a12187a785c8d310d621b435d86b908fa3c2650a88d118da13f478188ae9e0f0d04782c2231c833b347204f038c16036430c44fd8c1213f430b4e498752235c72481089dff20dc75f4ef18c2e1c3c72fc4f70ead33064768a1518df017c3744b0d9cbe33041eb83cb1dfe2c34778822318dd3c064318b1705e61332586c9fb161a27ba77ac5f7152d3bc67788ef507393bfe432846b00d63bdc58b4cc18fce330277eced519ca25da77dc99b0f863bce3f0899e99833bec4368af108ea33041a08ef9068222b41bd843d01be3bf426682f31de62c5a77ec40307d6289a77dce5f0682088c4368af108ea3304778883107d6212c77d8ef89deb3bd461d865712ed3bee34a8863099e133417980ad012e195c0f44bbd905e2ef277cc865087a11ac0358379162e037c77bced512ed3bd676a8a329de725dc4c1865707393bc653a898318753bbe40a8813065a3882776c5070c3d397e71a8e5e9dd31cac15e87969cbf27cc4bd8b170d262dec43282f310da2bc423a8e5f147d38d64bd89f30fc238d276bc97b13e6089461d8a4a9c6b092452648d38682110407083788fcb061c71a87e511a62b5a0e0c1c109a1376e00f801b0091234e5ef871f9dae1ae435d86b10fce1c7a3fcc04f05011c7e5288ad315560f6476e866f134a286c4f2834110da2bc423e8a7b15ce20dc7608a390ff20ddc1bc821501a6036c7748c830e3e376a3fccaf114f620dc5558ec11472286c4f2886d08fa2b9c5288ad31dba0f644d283410cde11042058b0b1dda0dec06987f9159e1c8c415835d06be26dc26b8c8311a61c7441147f99dd61c7c3fc4eed95e229ec41b82131dda2b3c391882b06ba0d7c4db851b0b263a243aa853b0ee93bb638c8eeb8f0216843c14ed78d721aec5288ad307b23b744d28a1b13ca2b2474b84411dae269450d89e510da11f45738ee116153ba65f389030566107405a81689dcf1c8c3e387569dcb013c2aa4ee398762b2a3f2c68f0fc93b863da85f510253b5e111871119f21ff476b4edf83b21bb23f2ca45131e281458b846b18762194552879f0f96088c3f24ed38d6232d2762ccb515893a5e11188ac9ceb088c39e4e35830e38d45558a5115ae3a5c358882f0c922fcc081884b1cea0d041f58e8d14f53a8e3888cfa9d2f3a8c5554e7587960f5c53d8e75147138d671a8e618d1e2ab271ac68f140a263c58b86950d2638d417c8af505e62a9c3f0886d15e211d45378e5f87d6133271ac98f140a397a3f2ccaf154d092634986951cc1061e124818714d2296c52f897d137a27d45338a5d0fca298452d8a5f14ba181c35a86750ce621bc43584150fba208c74b877b14c51f9630386b50cea21bc0b1847d082a38d20c3c249030e2b047698abf154629245578e3d15760f64505899513aa2b0c1a087e50d7a1afc76f8379087a2dcc7624edf955e1afc35e8aa31c7a2aec3038a0b132a27541a080d9104639f455e8e970fba21b423e8edb8e361c745744e7d8d7e1af475d87f98e42320c3fc8ae68fcb2a8c5578a491c7a2aec1ec860706821f945518aaf14923b74505899513aa2b0c07086070c2e19d4339886f10d6058c2cf85c91cf91fe623e87f910d938f63038e3c9da709240c38aa3155e3b5463d8a309cb7181c30c4e098fc22bc23f2c379087a2dcc7494187868209240c389a913d2287c5298ad7155a2ae43038e0915aa0f644118c5f0c32185c76e870f01c2036426f8e5b0d661adc7698acb0fca22b421e8b7315a21c844598b0311e6)) (q (ReplayFast.packedGroup 6 0x14bc2a68a929c47020435a86b11c46291c5178ec107b2300c5384e238d621a3c5288a3907b23b04185cc0314f502060408ac1157e2f7c52483d915460d0418580df1eb60dec505899513aa186430f8ed10b4e168c4dcc7e710250c2e551830b155e38f44dc8aba93e311ec77f8a729373181c52483d9141626544ea83411e06208c30b870f1cfa13dc55e87c30eae084c4e588ad0f361e5c2ba87dd0cf21034436430b882219bc5188a0b13aa11d423d886914e60fa418585cb022a3d72185c47d08fe05a646389550d8102060b48bdf0d6a1aec35c899113a2281c5238aa1156a020476e8f5b1c6a11f478d419389de17642a041698812064c0b48d331c2a28fc53789f91c463d3a0b4c3410d761ae40b489f112f226e45278a45147e38cc23d8af11e06392471888d701be317c573837b03da3b5a0b4c6b90d7619bc1a0830b07ae3c8c50189cd155229bc76e847b15e231d41d48e3111ae04141258ae717ce240c3f081691e530acc20f4f238cde3c7479180818d721aec7af847d01010c2e1858aa914de0f64601430b9e3a19bc1858f239db229e2185c3411eb60c2c71a803f008238de1d789c09c6b0f645c08e3486170f645c086b90d7611ec23e89c1142a3ca44768e3683270d040c9830b10de11fc23e8e2313e225e44dc8a4f148a0f6c06f88d306f21ba421f8e209c4721bc23e847f07ae388c4c68a03139a2aa476e8c751e45388e1eb886f08fa11fc7b48ea90242388a7b5c21506f53da678e8c6f1ebd0c2e1a0830b13e225e44dc8a4f148a0f6c06f861f11a60de421f8f6508213d9e3e187569ecb1ae435d847d10d23c9c50a8e211616242c2d38f638662205a185c12107ae0c2c5558aa91dba31d420889cd14061ae435d86b108ea11f44348a151ec531d61a0844118e93d8e41b89cd140626344c78a051c4231b477786f11032166c77087a503a20cac5bd8aa5154e132c391882b06ba0d7c1d880270c7a190c29d866c86173c747b184108103037c1eb86b90d760d047af808106160dea7b1c3d711a61aec35c847d1ebe26844f080df07ae3d861a08f031d520dec10a8cc09ebf037c1eb83411dba2e041bd82151e2200fc01e81328327064c5ef8a23137227c435886bb0d7220dc08a863d0c8619542978a431ebe21b42fb87ef142a22ec02885529ebf1ac441b81150c8614bc23a886907d23d764a883bc8327064c5ef4f4f90de11fc1ec8edd1eb62e0437586e91d73076447785f51615064e1a086b103262aac502898f155228b41ec8837022a18f432186550a5e017454883e90bee1bc42a681d109ee05440688daf06f61a0c1098223162e1a4c27785d9154a3b9c2cb4193832621b478e8eb88327064c78ec0a701461bc275cc6b106823ae42208f5b083628dc0ae8837022a1a0c31e864309de176432a85409d7319bc75c8a3712ea26d471a4eb98d721aec358866f106e045431e86430caa14bc78e89e115361fbc2fb8a151d713c761ec8b811c6a00f473389c89c6b0f6471a8f1c83273d3c7ad8193146d3d6e1ec88d2832720dc070844108ea1ac408a863d0caa01741f48837022a18f432a8643030a0f041ae835f01fe05440e886f10326057434184ef0bee25827a7cf4f106e1ac476e89e1146e045431e865508fa1ae435d8a1511da07643788ea907b217dc54d4f4f97da3d3a75cc8ed1d713d3e4348f4f008601043b24f4f88fa1ae435d8f1a85b3111442b82d908313a0e3f78e829e4f11fc23e8ae69d1b0d1c74641879e4e061c53489f5137a25f452f8f4f193a3d527acc4451eaf1eec42b4f5590de11f423f885910aa1ba463784450b4a32027a7c6b90d7627d44de897d1e93216442a8445088e3d3c35c86bb13ea26f44be847d1e913d4e3588ebe9ea327dc00d801f003a257a7a7c7b91e9b2c2c6038ae69e9708843df8b4c9e932b9c3dc8b0a9e8f31bc50a8f3711da169475c4f458bc2202a7a1c6bd18193d061f48f3f822a20dc1e049ad8afe251403489ad002506c60d880bb02d10a06186830305013cf600e894e9e7700744d84f39820604d22e2c5c5130139ae73580e29e6f2c2c6378ae69e6b1c8c3ab4f338d623b02798c8f303b10016016802b000a04ca797c5210eb13b0641b8ec09e5b04540ab4f2988fa11fc7548b0b15ce1ae47944f2b9d522c2a308c00d00221842794c8ef15ce017c76f477d8efa0aca1bec0e106f93afe41886571d7d3c9e68481869e4b20dc08a83bd0c863c2e123852f0ec9330613d8c6f8d7231ba13dca151e162b9a0c3c18704f629a45338cc10d1e296a791ce210dd13c863898a629e3f32ac52a4f198fc2298a61ccc3910c933066608a5e81af28545738ed70c32185c284850118da035c6414cc19e32299c43687fd10de1aec6604f1994ce11fc23e8cc09e2328545738f111e273b5c30c4f1181ba0354785cc6d09fa320a660c9f712fe30ec53089f5137a19bc61b82490f3e298c38987e1190e324c3bf8cb50a02171c2be891315cd1f9638b8715190509ee0c3827b15822924506899718762aec1118c3704921e7c6578abc882f1f8455e427b830e1f9420b8a5115ae09ec6608a389dc7317c76bc6090c16320a720c7230ea1330606f83d7134a286c4f283410cde234c754837b042a3c42586c207059109ee528827b07b22c3213dc66f04f62942586ced515a509ee09089a51436) (ReplayFast.packedGroup 6 0x27de0468a5f14ce2e2c52d8a6914ce2f7c35a8a5d0d721aec51e89f5137a27dc4be897f0fce21b423e8e5f1e220b4458b4e5f8e3a09343b04e0189d616ac2934d079db2295267dc08d17be29a25c5c08d14d2297c3478d2f14b90236684808c935f1ecc42b42778c2a20aa046c081030e2b5c44f808114a6287c4f489a915aa0f640468aad04ee3c1c565448b8dd206bc378427781022b5c04682771586294c56a8aad1eb63b741a0818710be294c1ec8b8b0eee122c4d78b6889170f6450f89e913520dec24586190c3e169c7684b8b8e5e294c50f89a915a21c8c68389af1046185c26f84f70eae272c3cb87dd16de2314464892d12b614343e08ca496df17d42d38812935f037c50f89e913522074303860919f62dbc2fb85f5135d2dbe37881af03b223b45c586c30b962dba67dc2151da239cc2fa88ed19f5341e1bd861f0426397a67dc6f1035e0762390c7211045122e50f89e913520dec30f8619103a3b442cf8e0084ef02045618a5315aa2ab413b8f5b1dba0f641a08a3b143e27a44d48cdf07621bac3748a9f03a217d432a88b711e607640d683a914fa0fa408a815501a20dec768861884ef3d6c1ec8a1f13d226a41a080df06f63ae462f408d81022b5c04682770d62020456a8a5307b20d042458a3b1d82288658f8a7c89170204561868f15721adc751427781022b5452983d915ae184c4f489a915860d0413b8a3b09162b2c1118e9706f611043478ab919be2a7c3308d0719f6059438a87171ced122e0408a5307b23b7456181870d1e2ae442f8cdf153e148451d8661135628846b18a1f13d226a41a086e90bea2c8c3138ad101a20de41bd84410426085446287570e1e3b3a13bc08114a62b541ec8edd13d226a4561834118ea09dc565822306f61bac37481d502563884196828284ef02045618a5315aa0f6476e8ad704ee122c75ec1d50dd5122e4d48a1f0c2631d4397848b153e28844f489ab0682358c37485ef16463af2245c5f70be2013c462892d0a1d09de56b82738d1e2ae2046c08115aa294c1ec818715ae287c4f48ac3068202340dc8f1b1d2e0ddc1bc8acb042603447ce84f70a422a7c2fb85550a9a3ddc13b82730b9620641888089118e2494471848b07563e7e05981089f3b189c42f87590c8e1dd27bbc4f70a42309454f4f1b81022b5404681b90d62294c76e8ad7143e27a44d48ac308823a8c51d868f15723b043598a7d08ee3c6a751c08115aa294c1ec8a1f13d226a456183411eee2b2c111868f15721acc7518a9f0bee3864772832d0a0a3cac5734ea38c8e3a8a7bbc08115862b5452983d9144226ac1a0868f15721acc7bb8ad10f861c8c6b18b23153e17dc7cdcee509ee1dd43a74b238a42191c773862704262c8a7bbca53143e27a44d48eb6811b020452983d913d226a45618341011a3a5c1bc8acb01a2337c54f85211eee28ec33086269eef3b741ec8c750dd61ba40ea812b050238827a7c60d0e36208a046c4750102294c1ec8edd15ae287c4f489a915860d04220840d1eee28ec66f8a9f0cc2341c56585210d1e2ae433a860f0c1a189c068808d06f629f410a847708f222bc4788f4e9a0f088c3478d0715713dde2208a5307b23b7450f89e913522b0c3758cdf0dd2075454f8e2106220c341818eef04fa1e7c1098223159614847bb4f9388860d047c94f538cd6274a040c18701023d4c44f8d0915813e667998bde9f2f244419888189f2b1d443ab87670a493e4e1eb8c5a9f2314843134f539a123d4a7c7c32f0f7620527c6c7b910253e2e05288189f03337c5494e21814e38827a9c081030e3d4c44f8a509ea702040c38f81113e3d4c5554f618cae36724dcc5f713713d4e5ef8f6114723d4c7bfced914f53d8620880df07ae1aec4d28a1b13ca0d0423d847d1efe3e2c7b08a9c9f17339c5968ac89f0717dc40c4f618bee037c1eb86f103ae3d827c0cf811f0634bc55b4f2b87ae31d47954f898e1e2d9a7c0cf8108213e1e49985369f0b14bc27a4f838102227c0c34f818102061c23d8f8117be1ac444f8a7b1d7e28e27c0c47b17be1ac4090889f1efe29ec418864917e618e4426811b0a5e1a4407d86270ab237dc54e4f7f87d63df644f8a7a810334240404f7b8bde15fa7bcc75713961e6a7bbc7571eeb1c3c3b04eb99da217d43744cab86be20aa612c5f71dc9300e41b8c2493e32b343898ac687631bac37481ab1d71020604083b11582292455f83d917be1ac46018a311d82192c53989f1195537362f987a51025300e55f83d91b9a300c5394dcd8d1e2abc35f86bd1b9a2afa7b9c35d1ee31cac4154dcd87b2104463a8837073204843588a0b13aa0d0423e886911a2231c4708b6b11e6076c7b78a951b9a191c55d863d0a42046c35180fb0c4d3dbe0278c35026a034c0854f6d906e190c08d89b31ed30d745984f5f82c219d27aec7f1159d0ec61d88bde9e9f388476f4f23820604ca73ec6770aea1e5271ec263077d1c7e0cb80c501f50ec604083b115a61ad43478ab4876302041d886b5156e184c38f43b18d6a02041d8868f148d38d64888e238bee204c40c82df06610ec6711808108223b741ed8c7517021ae435d86b50d6211d423d88691e3a1a3c4e88993141229c479388371616166c2fa8b7b1dde3b8440c86f10b4e1e94558832b03a22acc265872310560ec431e86430c8e))) (q (q (ReplayFast.packedGroup 6 0x1f1c3e2807c9fcb0ff47f1c0f707213f86237847100f92d46432846f08e22d425d9c8650ea2069c5d94fdf886a0bac21d4fdd860e07d41584fdb97d210e418f8b4a9fb308f43a84fd78e723f5640f83769fa7128c2194e9b8b3e142a506c23d0f8e1f141c78393034601f23bcca0d003a006c4d944e7904619d433c84e70ef21af42d08e9a95f3087457c4fd188923f3e3df88569f931c5c1a188229f8b1c443f38fc50ebd3f1e0218fc89f8b1f9c43585cb1f8e010c4368fc503721c443d98f6f117224e439b85cb1f9b136429b4fcb921a0cc27e4cb0b1f693f1e3f387110f66204c2a287369f8b0c344734fc3988a18e27e0c82307520e9c38d8105020e2baa7dfc44306f13ef61fa8bb89f77226476a4fb991362e327dbc1c3023d3ed62e58fb383722b9a7d8c3a9061a0eaa7d7c0d3068a0de25e8c627034e2f425a4ce1f16913eb63b580570add2c1e38c8b069c2320a47084fab803a007c0234fa983ce056a74bc3d91d2d3e9e31f8fa58bbe304a7d1c65b07393e861bd891d1a813e7630386749f1707bc16a82b29e93193c4f94f258fce3dba782c0df02653ade302882a960b228c76a4a19914639ba50bc5450c3527ce451839c8157342467d803d01562944327889d12f627cc050839d132729347048a3e815700f467d80ab1325282631386971393156427485269327228c327839d1efd02ae32788a3073a264c76c80ab130629d405089b514ed264e4c9869f11460e7405589c90fc22bc44c189c293933b6453b49b5844634e24c9c8a30be701ac582430b914619940558767108e20946768a08807b00f45288cfb114225ec4f983410d3e1a24523830b14961a64522860713262814526430f928e17e2185c69f12f627cc4e140af8c0e3502050c69f1325027e36786cb1bb500f6057805d061e33ec01e8ad3153a2f7c1ec85f314722564185403d80ba33ec5ef803d15363c9434c8aa9013e2b1c3448ab50d7e1af450b89e1134202845738f27180d028675488d31e522c2a04fca19134630ec55a86bf0d7a3c9450b89e113421b947bb8ea91f3900f602e83d9013e00f40508f770d3226d43f3886d15e211fc7828eb70d7a2722782cedd07b20d045bf86e511a63c7c02f85cb1dc6153402785071466256453a49c98d321a24550403d807a01044ec822304fd26d61a08b7f13922a5c7828a90813f01ac1ec8f771dba3d243f0886d15e211fc34c8f6f1f1637344da8689013d3e2e035898b18763e827b7c0a71f1526d635e83d91eee3b741a08b7f0dca3e8c4698f1f1616270446f88ef12b2076c7b789b49f4727345378ae712b23cac516409f8e5e3b741ec834116fe1b9404f89d114e22a844ac88d3145e3c7c0278ee29f432a4c5488a6d0c0e256462f8a2a9e931a641a08b7f0dca2c147a48a9913ba284c55386bd0d7e3e764698f1e9eef11f46034bab8f9a2eaa7adc507190d02860508223141d3d265828ab3133e30ea792c3d7079628dc4ac8a789e0f32d45664eb7954a29bc783895914592c1679283838e461f0c01b80390ead02ae1c180aa94231a644c7495983ce194466e40af861e0d0467d8bdf015e268c50c8ad30d3e25645638689156a1a64554860713262b34502c7131045256634f8a191346270a057ccfb12b20f6476e834116fe150c67d8a0511a602bc50882231e5202841bd8b0b01be247445e882300a61c5438b827f00822c12508ca050682266c508869f0d122ac430388231d0a264e5f5846b1ab102be67d8a0506821ac4057860710461c3c32680ab132600dc01c87570f861c644cf4993941233ea057c64d13262824055c0ab015e1c324c9c6891325282634f89c2940b0f6450482231d2e10f434c8a05131e1a7c5f58d39154d28265048699154928261a08b7f14121af435f8699140a263c7928aa71406273475b409f813e281a504ca09140a263c61d8aa094131a3c34f89931412270a1bec34108820df2582c3411d52234c1bd8b0518d93ca628487b51ce93c965b9846d13853c1e1eb8c7506822dfc754822301420dec06f89cd1e4e3c1c73f4b2383c21342187ccfb16460c3a78fc8c715ce2554360860716163c6e2818616861f01741a088a113ca286c5698a9d07b23aa45ef85f31472079c3288cdd14f611ec1d48e3115e2092c5ab81b7061e1f840448e49121202ec79445f387b23aa44d28a1b13ca013c63a8ee30be61042771c05f0b96154a2f9c8691cfe17cc40985a71dc92c8e67d8bdf11422b4c4acc9590821287606f861a92b31ac423d8a7b12b228e43338efe934f0cac265495990d211f423f8edd07b228744d289a7143627941a086e518ea397c78d8f27117239fc4ac859b1e0e2b24360864d1d6e2b3c5918ee315552c8e2908b231baa01f278dc6bd00be172c55b88190eca09c4342837b01be2aaa783c2230f6a0dec39c80d30fc933ee0c3808d14d227d44de897d14be33ec35d86b91e913ae650a8e779eb238f65c58c6d1a0f1ee442a4b8b888e21624fbc35d1c79061e046818714ce227c0468a6714d22e2c4fb8a5f147a337c3588d07144a1044358847508f621a452a83e91e49341e52f85f70a860484027866d0aa614bc31c88371a0d27de0468a65147a29a452c89f71c660f747518a2493ef023452c8a3d14d227dc5128e7708f62954751cbdf0d62195477f4e7790de1ac432a8eff1e3d) (ReplayFast.packedGroup 6 0x302e3f68c0aa0671f9c81950399b922062819cfef10d940be4139038a013195431e4fef9fde26ac81e8e6d104e11d46944fef88ea006400b8015207a120423d8483129a0d544af8fef004e2e2481890032066265a7f7cc49207a20a44b88969007200dc7f787ed15ce2854804899b1df61d5a804d02f067a25c44b4802920121f943db87b5104631b476b80e1043a0dea7f7d03d07323fbc624833d105225c44b48039005200dc82b875710ca266c450899718de3b845738a1520121edc80e80e118d9415e00c8017002a21ac81e83991fde20a44b88969007200dc3cf885f102a204c19585c320ae2b9c804899b0eaa2dcc4cf905b131617dc4cb868903ce252c63d895ca0b73fdc6485009a05e0cf44b4802920b539b600c8017002a40f441486b11cda26ac65a89632012217c82a87950f36178c190880aa0b71f944118739043a3b5a804c6b11cda26ac4378019002e005481e86b11cda26ac65a896320121f0c4cd879f205e0cf44b889690052120423d8483129a0d544af905b0fda2b9c46887e510461ce439b84dd043a22ba82dce6d17fa26aa82cc3ff1c2d40261cc903d1fde2192736ce6d0f3e402282ac01900ea4152804c399201141562ed867d0b29402681e8fef112a2192624c399207a006400b801519da26c41e483cf12fe3fbc6244e6da0aa39b444290089cdb41543588399104e22243ee881506561b344cb8e6d20af40f47f784d0a0ab225481e50538dae252a81ec0150032005c81e504f8656179c40d502f8032005c00a902f13760d4c1ad895f130e413c828cd09136d413e00c8017002a40bc4dd9051209e34b2828c0150032005c81789bb06a6257c4d587e710d6400c781898ea09f1ac48278bdf1355413e00a8019002e40bc4dd8353104e0cf444a8ddd0dc21b7c36b8889013a252c400860f209b2da44cf504b8886215a824c03312b1411e4c590438bee1bc281fc261092a0ef281bcf2d12ed40be00c8017002a33b44d88399205e0f241e7897f189210f47f789b7206e215a817c019002e0054817810512ee40fc013864b171140fe81780b3017a1862817d02f132e40fc19e8019002e00541d48475205e265c818898f171a26ac23d894d06aa3c0c4af50318032005c00a8699207940be00c8017002a0cf481883a90756410c8238961205e40ee0138647171140be00c8017002a0e643058619207640bc7f789b6a08f17dc823898f0c163312823c4750032005c00a88270dd21ac444589ab2006411667a89b6a08720a401c803713361d547fb898b0bee20a401c803713361d5c3cf8475104e204c3ee888920831f9c4d54ff78032005c00a876b1fed40c600c8017002a40c44d5903b112a26da818d031132e40fe00c8017002a228481ec9b7207740dc42a50398ca218f281bc8291fe700e401b8ff2a06333b443386e5114a006400b8015206240d60138b89200640ce66f864712c140c6676839910ce1b944528fef0c161864817c0d901aa25fc4bb83f5189140b624088d710d940ae1628796a0533b3c2be5009904e4022813c6df0139409680f8854a047208c810c7330c35407e41187310c2d40761bd87350c3d406e0eb86f09bbb124c24c8ddca033079c269501784461ce280ac1cd038e10da801c019002e0054347869912961ad44cb4ced99da25fc8019013989210f400c8017002a11a442c89b6a01b193c802c8a317fd400e67683f712fd3bf6111897112d200a47949003169d381e38a8717160533b600a80170032381c4db889f104e3bf44238019002a005c32b895d10923fb44c7882919da266c1e480df20093bf600c8017002a40344cd8769129e404c70389b7105200dc03a8fed1f2a1f0c4cf87df0e323bf44c5898f067a3bdc80a8503202e0d6c4c380df0c3225c44b4802906f6234c76850159fda006400b8015201a266c70389b7105200dc03a8f950f86267c3ef87190ed2253c80a901799c2260a80acefd13163bdc00c8017002a40344cd8769129e0e743278c25132d404e1eb8ef6a01b3bf44c58fed131e141c6af8ef69df33be43534ff9880a212a77ec015002e006441386530ece1db4425899b129e088c1e48fed131e0cf477e4e078032005c00a8ff91c0e25843b3876d1336253c805c22317c9381e7f6898f1c0e333c4cd4e078a86403480589971146209c00c839d1daa381c31e86390c0a02642a04e07904e006400a8e070d9e1504302863ea023209c3668fc2a01f1f9c40a500b803220a401b80751fda3e543cf85f71026402c3f38899135540367fc8fed131e006400b80150ca620fc32b864f131625744cb80df1dda266c2fb900b9052006401b80751fda3e543cf882710261f743f389ab2013221c803c8891fff1b8436f849b01393cb601a80331e593fe67f6898f104e20a400c8017002a33b44cd8ff9079221343298657131625742838d5e9ff320a4676899b1fda263c4138fff0ca6213480280df1ff1401619e8019002e00542008b2d129d3ffe7ff898aa0071c5438b8afa9fff3fb44c788271ffe037c4bb86572003100c4264fff905233b44cd8fed1dda263a7fec6691f513fee7e2899a9ff3100c4bb4ff784a6253a68cc4931a313fd6284850115f53fce3cf87b31fe31d5c4cd4111806a00cc0ef811102a13fbe00b801508d211641b24fed8c922e227f5c5410c853fa61128cae9fcf)) (q (ReplayFast.packedGroup 6 0x1bcc4d589830b92266c508895d079a037c633899711463ea44c58bdf0d622f243b4894f009e04cc081864f105e18f27d4c039006e1d9c3328755104a211a633c61310a601c403a86e50d5d28462e4899b0626268c32b831313461e4c4cb8403006a00cc0ad81d119ce411a3c9c6691f51172637984e79f8a26aa25bc0df0f250c4e7ff8187006a00dc189897f08a60e52189c9830de626ac7ff8019002e0054189894f09ce266c2e489b70072006400b8015006e094c64884b68cf71c8c68187568b930cfc00c8017002a253c27385c9133620e433d879f142119ee4cd84590cf6217c508c039006e1d643ab8723133e416c3ba467b9336061c5b98865133e3bec3c0886d0552319a2e4c99b007200dc387881d0eae1f0c82644e78812139c2e4891504460f3c19f837b06ee064422782e519f1172600a8017003226dc11183cf067e25c44b4802906f60ddc82e9053202e207438b8715160602d406c80b3004e28447d8868f132e28544a586b510d6172433d5053832225c401482e5089e246c3da88c889cf088c1e7833f081225c40148fd106f60ddc225905518da239482e84e701a6059c829881d0f66405a82ec483075206dc43750558f7a2152273c3cf04460cfc1bb844b06f6102447284e71e8f02d40b344e7879e3f44014833f06ee112c4b888550f7a231446c837b12d2139c4cb905501c602cc7d88f4689cf139c82ac91d203d139e4b88019002e00a400a802701c602e427386851295414e19f89690052208c7e487151606041406980c09eaf11247ab50418906041c1d44313862640d601c8019002e005401b8cf51336316425bc85512c61e7c79a431384de260c7ff86f31356006400b8015136e12dc4ae8015002e00644db84092082265c1899034a08b1ad4437867508ea057421a4313879e0cfc06f8c5b06f6317c38082e118de0c4c45d8915208a075c22750458de204dc2fb8054862725c44b480291ce628540f681ef0902372446b8312a083005400b8019206626da81ec44f116e2462819c019002e0054344894b0d3231ec4c744b7802e0ffc7ff845913060f3c19f8839030e01cc01a8033006e40cc0a88157207a12dc19b84c908660b2c5b99041054619543b75041802e09b281ec0171ffe11644c18187006600dc14e8247074e11d4219831d04d940ce1ff9033132e3ffc22c8983079e0cfc41c818700e600e40198019002e005401b810307520eac23a8247086a10cc151829d03860c54165809d207a07440a186f10bce17dc4b0853d0ad540f60c380350066056c32a862f0aa21dba819c6511c353ffe4c186f31ffe261a01ec019002e00544af803d13553ffe76c89aa9fef3fb40134ff1905e20aa7d4c4031c3700d40198fa88de73fc47ff86f299db0e4c257839495c7136c2be46f3802a005c00c8ff7136e3fc40c380710de633b44af8d09129a2b8c70d900798d610d2571c6d71fe11bce3798ae29fef1bcc7f888951066401a7f8c6f31066221c00b801500323fc44af8ff71066223a7fbc019002e005444a89b7092634244c34ff1830e00d401b8393072a33b4257888c9ecb0d1c1d54ddd916e24642264ced830e00d401b8393097a0e5256cc055026525ce06f8fbe90ff061c01a80371ec91bce37988330dc2127404b8099030e222c403887f0aa2266a43fc019002e005456c46f38fba260c4b9809b0642200418d832510fe377400c8983133e1c6403a85970de62d9c67646f38066006400b8015006e1ac47f8802717121bcc4cb8cdf19c225843b0897b1fee0a8243fc9730936006440080170e5a061c43f882a9fe3006400b80150c0e414a43fc87710fe34924b9c98300e6005c04e85e30bc217743ff82cb12e633b46eec99f1bba2da27f7c4590865328e0c38035006e328a7e1cdef12fd3d961fb83929bbb006400b8015068e3d94249894c99db267c00c8017002a33b444a8c59136d33b60c3807300e200e403a8015006e33b40be8493111610cc41284590fae1d5a676c83319d925ce04e899b0bc625cc6ee4f65830e006400b8015068e0cfc4a6897f1d2f114c2194ddd8032005c00a8d2515b322548224973813a1ffc03a8073133e17742f085e3130625cc038849310f622044c38ad9068e2da4676c9730032005c00a86831296181c0138fc30c863126325811e830f3fbc4cb8019002e005467689b1189226ec1a9895f06b6261c81e882900e600e401b8187112a34b46ee90330d621bac0e88f65129e400c268843d10c63a5c7f85003863602b27b2cfef132e005400c8017189226ec81e81871a5a1ac437581d120aa0d4c6ee889520820d6c4148073007200dc1f384cf09a6218c19583370eae2054164899b0f421e6c4b14187802a006400b8c49137640f48208fef132e33b44d8835312be0d6c4c38853067a25c44b480291356061c4368d2704de21ac4a586b12006263c82e895d07b6037c63a8c5b0c3e10fc7b2505d87ce0d6c413897300e601c403a8111022a2b6481f86430d06176404e50418fba006400b8015189226ec1a99041206740f441388951bba2222320c47f0c8140c61ed8c5a9fdf005400c8017189226ec7f7904912ed3fbe818898f0032005c00a8c4913760d4c4af903d01be39b600c8017002a1a2472d894a98930cf46248fef075225cc413903d1cda040c3219057206626aa82bc8951889) (q (ReplayFast.packedGroup 6 0x3bf473a897f19460e3464b89b69dfb02e44cd85070032005c00a87b30f6e26dc651895f04462d3c40e861b01b2038477e4b9782062e5a7f6c88f0396409a796c82118bd3bce25188889bdf1c443b0408d8032005c00a808d004e3fb44d883c92026257c1ed89770c96005400c8017011a009c7f689b10792404c4af83db12ee3cb41894c2b906a30aa273c0b91336006400b8015113e226427389b6932f3bcc4cb408d802e005400c83c92092268c809895f062620c40c3808d1356126444c83c120a225741eb897b1bde072c4455051862620c41e4818709320efc44c81111bde364e44480171b2537be18988310792061c24c83bf1132098444588890f27178c04e408da0ce005c00a8019079241244d1901312be0c4c246898720a2219c00b801500320f24809895f062620c444f88491bde253c1eb89770f260232833c017002a00641e490491346404c4af83131062061c1e0906b20ce253a835c3132092268c41883c90172266c00c8017002a37bc7e28fc3136d41a644c8848a0cf0f5c08a8976a0cb00cc01b82a3048e02e44cd831311ce419a6f7c0b91336006400a80170e220f240c3876d1316141c5a78def12be0dc430f5049a092265c8328977079241a4779c313022201c400c8017002a11d424c848d092a26ac0be809d10de21b435a894b179a3bca834c313106e0c4c0c38eaaa0cb0f240c380350032005c00a803707b625fc651838d20c731ac4db50498792061c01a8019002e005401b904912ba0f6c1c9897ea09341241894e1b8cce386a827c5e30f2940de3ff86db111d3fce0d681af10dd2e261f48a17822a22c243fc1150ca22fda05cc0b91346285c189883110fe2e247e1c89f10912e2605c89a307d60c4a43fc0b913460c4c1f580170172268c5c4876918e21d9c4c58a17062620c40c383c3113e0c4c418887f1096195c0818019002e00544a7895f12ba0f5c0278fed1e0a263a752c89d19f931c619182669713285c18980b9134620c40c38071002e0fac44f83bf078236044258267012e0c5c26981430c9e07a250bc017002a006405c89a310fe257c1898831030e01cc01c8075006e285c4d58c710ed21f9c055894d07d612341df82471eea1d5c2a887d6942f285c00b80b913462e241898831030e0fac736c899077e22246c9c32504cd31c6039803900ea00dc3ac87550e461f5a5c4c31310620fbc44c8d80942f1264189499f87d2079c2654383868a208a13ac267078d02e600c8017002a00e401b80b90fbe258c39183830eae340c4db40b986262e2424c8019002e005450b894f1b2639b44af8c711072061c4b88039006600dc7e185e7206e3b741a0904f0e1e1c8c3af87611046267c297824709c60efc1e383e90206257405c879f1fe61d644db87751a5a18ac2b540b9902a1dfc13a859d026602e4752504f98e2061c41550379712006400b8015142e253c6c98e6d12be0c4c24c8c71030e253481b8815065e20ac72f8313030e25a400c80170052005438787230ebe1d844cf824704ea1e043bf83bf078e3f7427083e902062414457895d01a604ca81bc019002e00543cf8ff3136e36d644a8db49f87006400b8015142e253c6c98e6d12be00e401b881310321e7c7f98757136e1c3c44a876110ca09c4627c43d08b222b44c34b898032005c00a8a171cda257c189839912e225a401c803713561f9c055841110d606e47e18b89090a204c492879f01121d5c2e58c4e9f87006400b8015142e253c01c8037061a0cb43b088151a1f1c3c6874c71802e005400c8e6d12be285c4a78313007200dc41288350eae26ac3cf87e7102602ac6384e6d8626061c01a803707be0e4a6c9c18707920f647e14c718fce2e24196881497130c4c1cc897112d221b402f886b037225b250bc31307ce285c832876b13160c4c0c38837171219146c94a1786260f9c0c38837142e04541e08475093210444d54a17862620e400c8015002e0f9c831895f20ca1dac4c78c71106e262c4ae866d01be285a638c31307ce40dc18983e7209e262c0c3883718e2364e4cb85f7105600cc01b870f0e46267c3ef8d93103131c600b8019002a418c4af80df06260f9c827898b20ca285e6388a171fe639b44db4a1786260f9c019803720d20a74123876110261d9440e8a1698e30c4c3ee87e71356226c63850698626061c1958289102a312c3f39067893226aa832c039006600dc3ac8755054e1e7c391832b133e1f7c40a504f807200cc01b876b0eb20a9c2b9879f209d418e1898187006a00dc1f083929ecf1c8c7b350618696417e3058822a0b71c4439b505389f22bea7f9c019002e00547f9504d88be0e527f9c7a30f663fcc4b187231335411e06c80c09fff0cfc6444fa98c96189a77dcb571c913bde46288f9045138ee2e5875e98cf0c743cb4a11858a129421d498384ae09ea379c86f16ae05a22e4cc831f690c4e7ff8015002e00642e489b70626268c44f8d97006e31344af86f31356260c01c803514223b544ae8627079a0cfc0c38019002e00544c780df105e212c423882b08021cfc4a78b2d1335284644f8d97002e005400c8037189a257c19f81871dee20bc3248653079a263c4c580df10561c3c50888490802253c71d8efb19c1284639f8eed1335172600b801500320c4c4d18ff7002e005400c80371ffe0c4c4d18c4d12be) (ReplayFast.packedGroup 6 0x259c2348091012626ec37c894d095a105427387e312321dea4a1c1a50d4e1894311856a9233259c48c87970fba2bc248cc01512ce024c04a89430e1e20a41c8880b034a1f9c3cc8ce10b5a368c4a747e385d20b22273c015049e22544dd89670df225342348289008e012c1c788271ba234ca20ac289049e22544b38469082a0e3c00a8289049e22544b384690126250c273841505ee0e4448c8957047a2eac056819d09951be6144824f112a259c234835517720e4400a8091128606941d0801506aa2f64219817f05d22c5a144c24f114226cc44a896708d20fd41ef84b513763b644a6801506aa2f6404889430512066c0bf8433162e0ba41ca4289802a02440d280fd0d1e252c0bf86b517b234cc4a6424f802a11a4049824f05120fcc05682f310c90a2600a824f08d2024c4a1886509ce0bcc2dd80ad00fa1f540d2823d072d093e00a8469049e13544a1898b17d602444328bab0b761f5417b838f072e209c144814b1c190a260f4869901f9093e00a84691286262c5f589630df211d401d8941124e0f241f983f507be253c4ae89bb10ca1e7c5d5828912ae259c249894d068e1c4c41187390e6e137471883a904e2085c1278107017a205445787e311a1262e00a86f908ea11a44a1803b1282249c03b86951296068426a83c907e60fd41ef894f12ba26ec4328d591ac60a2427389b3004e259c4b18607092618644a680d5068e38c41d48ebb049e092c0838123115e1bac37885c311a11be623484cd09a20fd40d0801508d20244049809512862fac0f488651756255c48c89670df2201c4464987867a208a4bfc1a103d125ee0cd817e92ef0f3c686497187e635924b4c5c31f6524664b187e10f3e00ec4a089270e2632d443681b91026017c39c87370efe2ce440a81ef0b46136c18488b901122b9c46889451212320c2be82d3069e3b3a20ac355129a0d4c4dd847b09ce1052144c4e705120d541a9894d13761dee23d84159196258a144c01510c6139c4b1879f128600ec4a08927082a2eac4ab87130fc2204c6fd873916721dfc65a886d0512017c2d181ef0612136c0dc894d1172234420989452051105643184e712c61a8c34f86950336009c4d9894b1fb6181c35a894d1f3a19cc437886b0ef6105441144e7802a139c3e1895712862bd423887c90f96012c02280950d46356458b81a5004e14ac300894b07220e543038243052a185c2b6850712c1139e00a833d0f86255c4a18af50f961a8c58b8027015e252a1c6c391072a0fec1214313906e0f0a050c01501410a2600a8093169631a213ac5090a022be20c3c711017202340c38274811b2d344e3808c84eb3ad4573827d05be2c2a0c3c2511e2a1d82050c8a1014102e6110808d842e2bea03ac0150092011c19e833f068226ec4a688350f2101c610e834306f500de24c803387ce0ef2014cc71078100664518fa2802f199442340158172266c3888029011a0c4c0c380710032005c00a83df07ce257c4a79017006601d401b894d091a09d40bf89bf20c610d213ac313106e061c00b8097023a09d201bc0371355044635f886e80eb006400b801500520c4c1ef895f07d2257405c899b07ce253c111808d206a006400b8015136e1a3c4c7807381be3cb41bd4039823a0f1a019c0b91336006400b801500661ecc4db4033912a00ca01bc8670032005c00a80ab12bd00a61898837005100ce05c899b044633e43cf8c4f10c900a61898187005200dc4d58499077e01cc0888d93048e02e44cd80390066005c03a889b04ce2e8c04d852f0c0215b2088c037135601cc08880b90ee1044600b8313030e126473640738172266c0c38313006e26ac24c8711077e091c1e087610fba0c4c1308fec806f00dc05c8ffa806b00d413340378032005c00a89b71946257c1c689ab00e60a244c380ab0172266c019803702220a8a144c0b913360e344d58313030e12341df8111848e239a039c38d135600a4046811109ce24641d0807103d20e3400c8015002e2574651895f0626061c1df8073130e25a481d4073830e01cc22c843309960c7414480ac92d30d0467d8c5b051233aa48cc313030e125c3c9c11d07810e361898187093234b41c681cb0781139e0888019002a005c4ae8ca32066257a088c0291c3604421c6c313030e12646968895077e2224192879282230c4c0c389971d55027624c8fb8806b0c946334029805200d404e40db914a133a04ec0b90edd00d64c5808d0032005c00a80351fee02e44cd85070c26005c00a80192026257c03880750e22139c6678737136e1e7c6cb898706823be201ac8a319f900a601489a309ce2122014c0b913360c4c0c38033006e00a44bd82a304c2091c473871120ca26ac3b083c10fba047404e86df111d00a64c5826f011a02e44cd8019002e005401a80272026257c11189b5071a1e7c3da87b30f6e26dc3478029007b13ec38a873a8053005400c8017129626dc4af8969005200f406d837b06fe20841a28343031619d433c88af0b8e395a06dc31300e2006400b80150322036c4568977129a04440bf89be807b005400b801912be20e44b8802918da22dc48c897f007a0dda4bfc96900520d141a18b02807b005400b8019136e10f42278865112a00f21c6c019002e005405c899b202633e44af40358172266c0c380350032005c00a80370a0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4566035889f049145564179154a2af01ac290874f0eaa37542dd82f700f945562008d1114d2212c6dc889f228d34464168d10a2a717642778594a2a300942c782caa29f046c1e3511b8386446a8a6c7a314c5452e0b98438a29314f431c514794c23f14533514587aa29528a1c0570ad945062f78812a27f0d1c5a3513d84a6095c113513b8e321dfa7a3c1e70e1906ce33c867303663d1a89cc49d09363d4289bc1c9019d44d623d8347075d44ce67d8a56a2630984625512f8ca6064a896c52f16bd44ae32786389e333c64534512994ae0d1c52a51278b5a165a892ca8720162902891ca8704462902890c683033605f288fc0770d5d44763d98a86a23703240be50fd80d6222c87e888699b3141c66c4d0d80d6006c6865119821e03fc0ad4afd8c12087457e5117a22a1a0c0cd85b30d5d44562e885a90c01444e6288683033644462db86aea21f09841df510d839643da885c4a92209442636f91078ffe221a882c8011111440e1938806a20301ac00e801f003626da87fc56f0ae216c429550fd83922cda87dc4f70add43e602b82a6a1ef0c946334fed823a18f2633c06b18cd3fa603586e11c56007400d89fb0092011c1e34e4d903a3932055c36701553b461378fec9ba7219c768408186ce02022c0c7290b011eb63d68fe896f720945bd480586be374a401c06b032e01f2354c80301362012352c6a500f21aa287ac6070ce50ec673283b09adf207c6b740ab84de02aa7f6c867015502e601780b884eb00bc13a4ed186ce02aa75ac02f1da1020643380809a77010475a45818b023fb24b9c34112e5028e0518d3a9b8b13b46e24fa38e263e8a709c5e31c2525a605389689f6b010c7da4dd3906e374a77cc72b1df121fe41b887ea07f0f9c81f4e9b89b63a6a7e9c35b1fa53a263928e88961b0c7458647e384021f8a7dbc0c91f6d43ce2b785d30ae543c607580ce980b01ac6024c67803a319a877c40119cd38e61098e38a1db0fdc67350b587be42d2875c8371ab60efa874c47b1c61439e08d8028a1cb03441c850e3804208dc58850e1903a338286fc3611055437644f8ec6a1b72e2c73f50d98d6a1ba286bc0d306f5422e712908aa1ab0d4c41b811507c60f0a869c837022a0fa472350d1804203ea867c21304fd433640e8618a1970d4c5889067004200a2864c02302f9431e32a8572a18b037c1e68378a18703dc1fc8392a18308f485fc3f3071d42f617082dd04f942ee4168899108d42e641688991cdd42de3358772a16b12641df50b389de3842858c201048514d629a875ea15f04545fa50ad8426187c0688396a1570b1c3cb50a9992e1352853c25f077d429601080fea147124c44450a1804207fc5884d6b9ad6185a84fc33f0755427638b81ed0e71426e24c8c4aa1331ff4436830d1bdd425e2f787ed102542561a99093906e20aa7e7c4451f9d42463ee8ce2a11f008c07d4c8d8b4a1bc23d4c7a90e26323439c843d04260e3a846c7b718d9422e3f78818a11309b414e50878f3e2c9a842c8371a35371628d8dc4a107056c0ac80c301fd391e1e08e47077942063a78757052a1dd283fc67310aa15d43cf8794a0fb1fbc83dc48110d941e606f837ea0ef1eec42b907585ba2052839c4f70e9d41c62e185cf102541be4058796a0db1c643c0506b8ebe1d9438e825aa0cf0e4c0618b10a0cb13c42a0428b878e0a2c1e05063897a0a72828c17b08713efe1a08fbea093084c5f242b5856a07f281dc11b0c8540d63d48738a06720a441283e7078140a6276852aa04f13b429342659b0a09927b5c3431ed5404e24087ef10e50d464598350a01b1cec7fdc81f06f53fde04488ff04b53fb63e285190f2a178427a4fe7891a3f840cb8af29fc30f7c1c84fb388da266a7d5c45f1b153e8e3d0877e9e5b29ac5478c65151100a601483c29e2b069461f8efd804603f277cc2c70f35398e1c9838f0346398a767c355071e3b2622d845d00f939b61ab872707260e3c3a88755034616e4731c2f900f9395e1b083631375389e1628433064e1e5a712c303180d386e41384350876069c175807c9c1b1c9c3ab4dfb8b76069c03e4ddb8c1a3b222f5c5f10dd21bac2f5818f1901374624e888a93f727ec00e801b003e26ea6dec82f2019368e39287271375364e018802f0e7935be8308349115d359607880f902fd27be4f7801d003e006c4ae4d638fbe298a6acc563187d2d463ee8760802b00545a84b49802a2d22698c0151fc1027e00a809e9a1b00547d54bab802a2eaa651c0151fcd2fae00a8bea98d300547314a0d802a28325d9c01517652f4600a8bd09873005461c4249802a092261bc015186d319e00a8dda988f00546234c5b802a3892049c0150125024600a8090808f00540234c4f802a36f204ac0150129012600a804898770054706404b802a012a5bdc0151c4d2c6600a8d62962f00546ac4b15802a35ba588c0151a611f6600a87d895f3005461d49c3802a270a57ac01516f5271e00a8b169357005458c407d802a01f24d1c0151621266e00a8af4932f005458a498f834e066c21b498b8b72149a48cc79f20b51dee2d785968df313dc82d44e7802a209c023804b0d3226cc3218b630d62337c4b04313802a209c18944158b561652189c6491c190a2616782fa849f005402480470512093c1a98312849f0054144824f112a) (ReplayFast.packedGroup 6 0x321c568527b9bbe49ec564528190ae2a1c2218a60a4ff0d8419182c1042149f625284a7003949ee3d08acea4f3072431d527794462c7c513527595162a048188a28a4e70c9c18f8796a4e33b445324a2194a62b5453483d91442294a937d26719f649b65478fc5150d49ae1ae925701f208cc03e5269832e05f2933ccfb151949964158211106a09aa931c7a3102949860ab8159033a03fa92fcacf14a229ec92ec7df24b71c646705259a2fa292292bd0b724ab0f7c1c752538ac6156431c4dfd90de37f2928c3f51fc537f66fe8ad6a49f3a04436524d87f60e3a664cac914a23324533524b94a62b2c8058a689c17382c51a4e858e223a12924cad719222b3a923c2fb06721dd2922c33905f5490e1c7839507f203f2920c7130e7548fe5678c87159148f64da8a449f8329b453b8d3714e53b6e53389b398b2298a27ec33f163d11367e0882309023b6a1d9c079003e006c0cd83b3089a386c4a6444d889a006c00f8c671a1a0ecc68483bd07be257a226c1a5034e006c00f882713f6113491e894d068e34244af839107e6253c58f847b106647821d9c1a7034a006c00f882709fa0ecc1c88f511a1212344a644fd834a069c226801f003627ec91e8475104e25341a38d0912be0e4458f83f31e7911360cd80791c36113424991e0889b01dc41381a7033610e416580791c3611d400d801f104a2154436879f0fba1e542ca844d0d1626ca226c9fb00ee061403c801f003600ec4a08927081205cc4e386911c3606940d39101004e11d443786b90d7648f4436885510b20b943fe8ae7122e2c2c22684fd067e3c0c57583a6a47b209c1e483cf0722257a91cc58b247148ee7e28956a47316ec3ca514b9d92452a91bc1c9038610ea91acc83245d48ce0ad8db900b948c68f086d91a2948be23b847915cd48b611e922b87e60e5a914c443151d270e34f89c2a44f18fc31e85df20c9489612887f50ec1488e36786cb23c300748f052218f661ce290fc337092a134a57ecb4f1e06187c57e8616a43b133426883e903d141361aa904ca43714442b685a909e9486603e90b7237d485e04b8099100d48562db90b6a4270d3c411521190560d5c1ac804aa41f20a41c9520d8232190a905c239072d48260898d0ca40f242c198520581ee3ea2738c1611ce1480e0cc8180a4031b8436f8c66a3ff367c7ab8eee9bef294451c8df7158147f602483c6a3f70d7404851f9822a47de1f483bca3eb110c60f51f38c8e45228f8c261078d47be25484ab003d03ee3138dd501f547b608a8ec107da38ac8f5c261077947a619b829ca3cf007c29f91ce822f12ac08b83c6807312ac01c51e5809e143a8f1c48d0869478600d801f12cd477e24b8c0506a60f7c24a8d0d0785477647c88c4a3b7164c8b251d98ffe223a8ebc35307c2443a588cb1101fa01dc12151d587ba013c0994d4f87ba353a8e9c2ef0159474611b8392a39f38ac32151cd8a7a18ea8e5c4a3111d472618b80aca38f16ec44f91c709a213340d0840300fa0bb421b84331b0e06ec1b1868902fd471e2dd82f300fa47164c783150159470e20084cd099e0ce40d0807ca3830fa445851bf81e60e425edc66706a620dc86a81151d5633dc5ed8c04a16f119c232807c97332e6485b8bb0a37b20bc3248638a377118446751b991262e328dbc8650d4234c28dac469104e0e3c43282f70b761f528d9c2310ea946c644f8c68a35f08bc1c751ad8eb6208a8d5cf7723563d0c23f8eb8a3573ddc7ac886f16ae1afc71eca151c7946a602c856a85870b0c00e51a790ca225467d51a584be1dd28d1c439038a05fa8d0c45708aa01f28cfc33f16d14676231846100f9466e2bb8c809be302646f85199892610ca6b2cd650729465e24683bea32b05fc03e81c508c23ece15d843280d701ac7d94dfb80d637ea70dc06b1c35398e0358e629d9f01ac7674e6d80d639b282bc06b20ad028603580a0802b01ac00a4b4980d62d22698c06b1a61027e035809e975701ac5d54ca380d6328a5f5c06b17d531a60358c68a02301ac8084a0d80d628325d9c06b17652f460358bd0987301ac61c424980d6092261bc06b186d311e0358c4698b701ac62d401d80d6007200dc06b0035007e035801e9c5701ac7154b1980d62c6258bc06b162d2c560358b148fb301ac3ec4af980d62be24e1c06b138531160358c4495eb01ac57a49c780d6271a02cc06b00b1016e035805a966f01ac59b407d80d601f24d1c06b1345266e035899a932f01ac4cb519385ca37724bdc439086607144bd51918c12182c575518f844a2d34172837699af0fb466b518d8dee1a928c5c06b0d221a3403e5189872608bc02350358e2640d28c3c06b1a6221948c2c2f707293cee035801f1e75460e03591830dc21b7c00d4d258d6234928c1c06b0dc21b7c00e8e2b1361460644490f7078d45fe0358b190fad16e6035823d1fb21d542dc8e62a2fb094c539517b904a455a19dc70d0b660cea764c06b1d9145e617c82f7072d45de07983f5015145d6035899b0f2d45ce31c86430caa047a79ec06b003e3cf28b8c5dd22df1a0c5cd916d8336446a8b5c0c3023d45a625284330642223a14dc1cd0535459e03586970d3601f28b2c79b0f2a0c84164516380d6007400d801f129945863ca87990e56457e18f82c8a2bb01ac34986951a622faa8adc1a50721)) (q (ReplayFast.packedGroup 6 0x1dd227eca4d09fa29da510ca7d14d20cfc51052db832618c434152d78dae49e459b8cd4a4f31b5c67f508386aa4b5a0a9cd59110616dc27b8b41187e1d043a585650ab215843b58da902a61a2c03e908324ef49cc15f87970f36164440550838d121a2c23a9279091a4c5c92f8e331366216442a930d254e21bc35892db24ee079c84152778c3e0dac06f9276a4f31a24767930f25b5054e5a085b709ee49e40a9927326324b7c2c8879b085e1a0a96fd2730c760724686415388ea12340a989c708c230e425d848f092212d496f810302b218ec95b930d0d621b5430f86eb024627ba96fd3171c664c3430b882114420ea443687f114ed054e23a93171c661abc452925f00ee06940d081a725be123c08180ad02a6101c26a5317959a293c92e8a78a5bf2154986861710420ea494bc7a314ed49e62db835519b63b3c35784b5002936a6249888296930afc17d44218856108417d48858dae4c5a441c8830e822d249398885004a4b7c70981cd003d22166ac88851692220c3a0927324f2462c94b81cd095a36a494c52799ab222145a488830e8249cc61f855924f24c6633e87950bc6202a6acc6211ab14a5e4428b4911061d0493993190a421894310918b252e4bbc25681c925ff150431d5297a4e64bfc6d49296a63330fc6ac855924f33b0c93c84ac910b2d244418741110a4c62994c82d11322ffa442c67d110a1e52993cd0914b54c9654593239a122992990c38f072e0d6407e531f87a62c7a98ec82b1bda0d64048531b906a34d298ccb4911061d04939883310564b7c98b8621231618f40e480cb1b52011a96fc0230b264b7a98bcc3f1ab2156467f5315913e2be26a8ca9119be2a8a5a4d3151106354428a8b490d6211d43628e9f90de3a7a914c68b00f935465a488830e82354429086250c4248a40e6882f0daa20ac2a0863f076a18142018ed5097648ca914d3151aa21a3c31288830a422d2435885b708ea1dd49709228a62b1b5c5a45313a60e4aa695488549aa32d240e688830e961d042db8c3f1ab2156436b9313138e35442568af915ea12e418f82faa6271ac423a930f24514c4636a801ca61f1b143578cdb25d7209c1ab835918752d269758b48a61b2a9c4658aaca60f34244d952f1872a0e3c1f180fc99db21645468aab15a6299c51c83412061336e0d281a707292d2644185b719b61a1429086910c421a3c676930725e21d2c5a4876919f64c2e5448c5915194c1e34786210c4a1a44290874b08ea1dd498392f1a5de150497852ef81324bba983d307253f0f8494f52e1a16e48b2676c8830e82336c6fe86210d22148467f8193196e32543414cdb91061d2c61f8d590aca156467f8cdb0d2a4bc266dccdb19d94b6e25984b50e1933b6676868b25e133b62db86af033618ec0e48683095a026c4ff4cdb8b6e33b40d286af24ae03fc08080c303ce336a92bc35324ad33b624a847525b64b846769306a6132a045568dd314b54c1e94292b910aa1f9c9535305912a2be27a3c89b1e8d4c0e1f1929ea603178c00f52ff8132025c97f880b1dd136a615e801d0e5636a294dc35325354bfe0e481c501220d7c06752fd99ea255a97dcb1f1481220e2db89c9110620cc36b86390ac64bea441c8830b6e272497e81cd0cfa1b5496784ad003e343441b852b16c6149a97ec8830b6e272497d85630c723b0c31d8825039249cc25652fb8b6e14b470086910c424bb297cd0b707214bde85b8396a5eb212c979c3ef0ee54bc69768ec30c7627fc0e492ef813612b2976c63b22361a0a975c02309d64b7a441c88325d31a3c973c4f725c54b861ae835f01294b6e6fe89ff00364b7a6fec099038a27fc34148838b6e13dc6288b412052008c96c8dfd11061a0a946c89f073947be44f8ed49107220c358928c9aa320dc84983b50c7d220e012802310fa220c36d91ef10ca34c46a84dfd9682314427b92db1bfa4b82972c6d5003d4b8e7428c85a5ba32126fec6b108ea37f2970cc511682008c96fd2d90d054b7693d8854a5b7008c96c8683039a1b6c24d801ea5b3066c0e2817ca5af3b241ca52d5808e18ea969cac715aa3f1456952d194ea0f5451952cf864e38bc8b052cd9376258c92e894ea3eb2a2c5668ad323ea2992965d0b71a030d646804b4986a60f7c5a4838ea5932b3c53d8c6514a14b1e5688ad7153e34dc56152c58c8618e432b8fb6a58721bc96052af959a4abc56952c195ae4afe62c8ad09e5b3cb452052bd8c061792914d22925632b3c65a8ad6a4534ac495c8d6310de48a2938ca8b15aa49c452752bb8b5613ac29252b990da2a3c56891f514d14ade55e8a7324ba292295ad0b707294ace5468ad71ba6299a958c85710de4a9a957ca9b1a6e2afa956c35320ce0f0a955c00512e937de6fb8a9ca5531e8c54452a78f462b42952d26725464a946e98a8914fe34dc54252a594b2297c69b8a62a54733ec5474b8197022612950c9ff09d6025294fc3530725448e8918a56a53b29f41e78a68a5370f7c4ef52998daa20dc00f801b18754a5e41b863d0c72343408d853f00954a561fc83909a3720c468d5293936e48ec4b3529198f229f2946c47525194a3e1a98c26a51b21bc941528b84260a72934c0c524d132165648c85159d4a262b085b10a5914a62ac84e90a5149fe393874b24fd4a1e11982faa50b104456b52839596) (ReplayFast.packedGroup 6 0x310c3ba4e9f9df202546d4c795268e202a442c4c31b52130c4428e9e991304e42654885a746130c64488850eda49bc927851d110a1db42618c8907ee42dc4f1862523160e5c1199292a747130c363530fa6b200a297bd34926e638ba927c4c31681449653a847b249d130e44287670ed201743a58741191213dc89285231ab218948c5868525ee4c3c951882f2746100c76a815b02ae130c264810f05f630ec15e9386a7474dcc53f8a41150a309451453a18fce1d92987c769261d4bde1fb92f6a72f4b2456b530f90624da44155125a24a221297fc47b1f8144963b38c3e9c5f449452b4c89910a054c4168899174930be1ca838f07fa03f2442ce2f0e821d2c6ac8c2f0d1e30fc2ac876b110a32226b6c1030c753226344868f09ee3224951930919f629043f38617103a35b49cb4c898d2a271c34785b709ee11bc92b92eb19120e3c06883f501fa030c31d86d50db219f400d934727423cb26b6c83710560d741af8c3a99134bac95a4c2f910a35642db8e2f02a632246b68c3f0d22462c34288a50eea2b4c19c8c6b185d35b656a87e715161d2c3b5927124ae4dda644c8851ab238bc0a98c89187e1dd4348918b0d0a09bc16888a5067230bc21e8859151a279450d8ad715822a743f38cdf0bee1ae435d88191eee35b2617c299099a0ffc0f48e17013230bc97f4c899ab216dc3a585590a421dac644930f216e4e8c929863b034a209c061838f027a03f2644d2b319121ac43629380991318ec7618103166638cc9d28a41191229aa9d2cd0914d24dce3f39372a74735642db930f256a209c92953a18c3e2ab476c8a6e910b054c6ac8e2f110a14849ce539f83be101a9cec83324f236549cdc5e10a814e661ac89b0a72f338453553959a761d8a9c9c09b04cd4e4618685cb271f06e40b4538d98ce34341de538b8bbe15029c4c6b11c0942fe85b90be9c0b381465a8a88a70f33ec796538595a2294c9c1d25d14f94e065ef92a2a6ff1e8c51a537d99222a229bdca891ba6298a9bcc0c9008d4dce6e99372a6ef2bc453c429981b60a64268537588864dce5788a54a6e30ae49b7c33505f53a461a383d31d214db602380490065413e2c8904ea6d70d4c1f0838ea6cb0d749b253698c2a0d741af894d1ba6257a9b3c53115d50b7e40c82df1025107620e841b06120aca9b2cd3506be0f9c6274b0f83322c3a9b1cbd3159d4d865838abca6bf133426883ff1b0d49d693a8a56a6bb1cec39b87b723bb4774113535b868e29e2717cda91c5d4d660618046a6af1ac45ef92829c5f1b1c7175355954a3f1455553478f2a0c843cd5343879e0f6c513532b950e2bc453a4e2fa6861b649739343268e1b5491d8b410d6213dc8c5867d057238bc3cd87dd0e1e21ac995523b803648ea9a9cacb0e224caa91dd101003a48ec8f0534f85724d3c04953518f32026c164534f84ba08429a2c01b26894d369808092a68b440400e808b12ad4d0e3b893470ede444c28e85590ac618948c586391d86209c9a2934326972b5c9a4d2df08214d1e5ea876ea68b08e495a53439b824d0667a8a86a67f200415c8796a0c70ce4106822d0412418c17d51fb86be47ea99ec7b320954cee544904b14c54a0693d923f0e6e4a02972d2e515114ce611c838ea66f3f1453a533585d60e52999c119019d4cc626884cd07ea25fa997c63f018630ea980c72b05861e5a894c837260220ac08d872b008d2cce5999128a65b0f041df804704c63432986c47b14dd4c0641b863ea3e320dc8f852e588f629da96fca8d08f629ea96dca8d159e382453d52c3a4d603c40234e9f8b6e149a6d4c68f16812f562b1855924f1220e00d817c907b361c26846c78d0a2d020a9c5b71106054c41e84eb09da3a7c6fe8bd50a3636a403b848f003e365c35786c70d0610b47f84da99b5201f2923c3f707212f56441883d1d3e054c27b8d9725c520f60a988830b6e20f45ea87410e963e548c5849324ed2f5641e85b702a6220c4e4852b23160afc24992770e562f5433e91bc97ab1e64193880b0bc62f5404a483d82a6220c41e87410ed2346c7f8836306c24b32690d1bd105e4c3431f4cc9906220aa41ec5b702a6220c27b852b0a4e1894347918b0eda33241aa8ec921060e44119883d1959332693d8b1d90aa33220a9c88302a613ac74f8dfd1a421d2c58e89c708c230e493f801f09720bec21786d50d052c760a98d210a3614543a588831d3e37f427585b7163a1a2c923807ca4ff0c7c18c82faa48f1b14341842f0846491a58ec4750d5e05cc34186b1163a4b0a6d4c1730d06123c9724d219106054c74f8d211b513a7e27684eb0f3649cc572842f0d0607349804da98b6e14b42b1928902a613a427588831bfa49e4354848f003e1b542f24b1d894a1b6c00f463594ea0f3c5304421857e1e6a0a9c8830b6e11d46ac81530d0a1894347918b1b524b7c452932d0e821d2c29092772106421431a849108aa0ce417d8421085e0aec41592db04da3a7c58e9284a1e331645664e9f89aa0a744bf814121e2011258ec3c91d3e1ac44d98fc1163a18ea31ac74b0e82220c2db809b063249fc049842102f6033c68a863510554cb60a98da91ab2220c27b918b08aa1a3c97182bf24ee1cac412882920a230ea995cacb1a2e2b5a98bcc5915ad4c3636a8d0ca5bf054c96f87709bfb07346fe52df8a42))) (q (q (ReplayFast.packedGroup 6 0x3a7c405858b0fce1e5c43682bf139611d403e9229052a069c0d080daa7fb164c9fcc4f50f2a4fc62f08da8a0533be416382110b221e5c192880a884f4b042139029181e0d549f85029981e109c0a987570fce356c11e8237047e0d549f990290d020d543ba908524be216421e84330596024c9fac53b09e9109e2138c0f10524fc63f393c11ab64fca9e0c7270e4a20942b0804b0c85109e3f38c0f1ab64fc43b5815327ea42043ab823b0522109c34192290b5a229403e81a70999109e21393c0a7eb4fc4354815327ea4fac1188291050a4fe421d8433065205ec0bc843d10b230b29fcc82b27f21a0c2d68e1aa7f714bc60053f9859610a418a93c1a4524f029fbcc01159d4fd69f8815304761d5a616d101136e163461653f18fce0e849f888291b46303c9f9c17b1fbe10d4341918b2452069c2d686ae9b471c9c3928829104a1c3c2b08049129e0f1c6708da2a7e30e840a993f102f21d5c4e5856306c210ea9f8d3eb02a61dd49f8824106c2272c219843d10b2421492f53f193961f9c35482ef05ea08d49f653ef84d20ca400f53ed9ab610cc1b1835b04d20ca4576801f1e7a4ebc4fd4aed95da02529f5c1530ead158e4e5856304814fa61fa9218a7cf07249f34f3b80363cea9f3c1a5019d395e1ad8e56a4531a1c91453e58c86044c33653e38326190a7f5c01f1a1a3faa8fbc48d23ed4f761aa802102f603c4814868d047e420a9e5c83720764b8a9decfdf23154ebe6328962a6af163400f511f80f6447a978ca49157a319453952e3904a158432149c993922b52814c6830b5a3b246a3cbe908720c7c16549c994a62a7c53e8a3b04a6353a442c5611055158e17a84368ac31c9439380468a570fdc4ef4333803e05e4341428995e229ba132ca9f1f062b0a0a9c28927b6221413285b70a5a158c4e49279110a099462885b726ae0a2434a852d0ac62724976888504ca31442db852b26ae0a2434189c7251240a44e4815308c210840bc87710d52179400f8333275d0a262b088850b6e099429682890a56008c2b1928918a24d5c88986830d1605f40dd8d468ac322142db8265205231449ab84f722261a2c03e842125c50a260a985b7110a09949ab9113139215842db888504ca4d5c889868b18a214b42b189c925da16dc442826520523144295935722261a2c03e84210d0605e494489c902a61dc435485e52779099613293db0511130e417864284cb16dc9ab888504ca130c27585150512008c0a98683033605f403e86af013206ec451833b108a133c17884d299db066c341428985124c14676428984ca130c0118ced0d2a13ac9ab868302fa025c04c89c70a2a00943a587410b6e0a226accd3125e10a2657a87751b520ce41444ced84ca130c27593570d06008c442851509d21d2c0a987750b6e066c357817d037601f488d863b0c86194438188271e2a0ce426892b5087a33b2383cc1f14ed099613293050e0d2f5655185f715211c1e1328bd504ca22149ab85b702a64aec29284e90d06066c3578561971a1c0c93c42658e961d0444293570b6e09943b38f95257613a434193db03361abc2acc82f225509963a58741110a4d5c2db81530e0e271c34a868908c24dbc6ac85590ac2145421286a927ba34543b585150ac61d2c3a09253210a4b5441382652769356695d85250c06108427486a90d0617940bc801e8e0f4d5c2db81530e0e01f40b981a71c3610d41b083630d064a842c98d5918751c1e3a0935702a61c1c2ac85610a2a109435493cb27bb179434093e2a797054c3a087070a2a10949ab85b71a2a14542b1925325aa209c9f24707910a16dc03b86af0e824d5c0a992bb0a4a1dd421086a927c605e427480770b6e46849e58339003e1794382870709a13ece522825314dd22169ab8153110a3ecc44c8e509f6722149ab85b71f6627248de53c3a1060d5417493c2910b221431085b727ba272493c53dd910a18840a985210a364e72442c68f02a613dc7d9876f0a262214971868f23161094414872b1fbe05ec9494fb3a31618849ab81530e82146c44284251f664f8c0bd92d4884b108415f86810b224f747ef8425086d4f9615d91a108654b5602592d4a7c71a0c9ee8fdf06c64a82175c2eb0f354f862fb8a9ca7b7227c61b53b789a221042655357a7b61b5c9f093b70d121ac427b93570a2a3a8282cc33915ea134482c84cca7c34f6c9db86b109ee1b1436b92e30a2a4f1a9efd1a1086d4f6e9db84ed0cfa4d1c9eb53b782a622142db867f1c361ac49ed852b27760d8c1b086d7276d4f6e2db867f1c3635648c593dd27b63f7a9eec361057610ea9edc36318754f668018888a7a349ec9e853d78daa1b6400f53d5847242fa690c6491a4120262f18808a7a70d5441553d1959e2a747658ac0a79f4f3c6fc8a62a79f37e473a8a4ca79b10cc18a84cca7971d2c28c936fa3424dbc03e53c9904e10ca9e3cbdf258d4f161e98a6ea7873b2421953c1914a4d7a9dfc45526df0adc9b753bd803e0ccc8d093af856e4ebc17d53bb8e8220aa837c4310f3536de1b08db6884b0d8c212809320dd4eae1b093aaa773097c1df829504213ece1b08fb2a76f2f7c4b353b5857608429d9c9b5147d4ec68cf8a7ca75f0a1419453ad9d0a1d827d9c4551f654eae163843aa7530d542299250a74f024c04a809126894e8e84c8c80a49f) (ReplayFast.packedGroup 6 0x11dc7ac89eb19da1fa471e4ced84a60f4c5478347075633846d087650e3614bc0818a8f13d226a450f8e771606041451d83f519d92db6362864d0c7527ae54793a515ad19ee9bb8f8907ce3e2441b937716da1c8c1cc867b0fce0ecc8f1886d10d611d4358880523ea4d944f593b926d947d6391859327fa3c1e341819b19452db67c4867b0fce0ecc7838b6d23e94dde33d8f8907662a2c6e993b514c93e2633d87e70766398e9bb8a8a99db478c32a8ced0c7e209c7314a0d8cc22b6a383c23d0e4628343ab467b8e0e3e2433d410d821a011a987c3530eae0e4c41287250e4e4c3a7c4c7e717be1ac45b6d0951f124f2a4fcc723212919ee38383b323c619ec2a1876b13f22db2731c7490f8a398a676c7230eae33b411f82370b22459290cc7490f8a328c85b8f7f81e60e5a676c72327fa1d5c6d492eb047e162c90c49f999da3dfc3f38af110da21ac51f847d1f1e397c42a89f913022704391879f0f724ff43ab823f046e45944dd858b016201f40c288c51f8e22bca06c71b0ebd2db65208a6b249e1f9c670881f16d933b63f392c919da4da2a03d29707a61e8c526536994822a2492d8a6a8cf71c1c1d991e30eea4da49a4823d0cf54da696d930b19db1f9c578870b98b229da383c3b30e0e1c8c38585430ed64acc676940726d233eaa03c76b23c6501a2aec6430aba18f2a03c54319da1c8ca034ced966638cc9b98b6d938a27f45208a6b0fce3384129907d20ba21ac38d87650b962db2385c3b30e0e1dd438591e30e4620dc415841108ea4d942c993fd09ea328c6768633207e4f5a843d04b210e2d52a03c83710560d741af894d1a064ff2385c3b30e16104496f847b26eb342452a470b87662ccc53583b30eea1c1c8f1870b15024ae66168ee7231530b611d918a8e170ecc3f38a5710da11d454687071a060f3c3ba87230766478c9fe90810eae084c1188297052225dc1bd8ce5129a10f40688a29021e133426581570e162292383c3b30d52501c3b5870726161f9c436847510d61ac43b5940d185a1e7c95c93751539503641b88292782046c145537590da11fc23e886b0cde4ae44f28a1b102641c42fb8168a573412c4d94c2d906e20ac1af835d0ed6478c3ab908104760a1414882cd077a0ca408e930718591c1e33792b90fce4b6c9ba8af10e0d502e52c83cf14d9502652d83cf14dd4ae63f389c513fa2a3453f8a8914d61e8c409886b257217dc2f68483090205a2a03d40725654da632688370d8a3b0c415853b26d1501e62c937aa71b024404983df271950161a3931ea8070f641ee8a2481572bc451f80ab14a94fb6593837aa76b0f7c966c353106e4a4669a87250e4e1d0c987920ea4ef20dc9e58d34a49f29041e98a6aa3c71d1c0a94a2194c629546328a3c90bb342453443b381b61d248f187c5194605cc42e83b313074684212485d86aa336a1d9c0db23c6328c3e387c50e5e21743b5879f034e1a4491488a51306288423a91c50765260e42a89a513ca29445338a7b15561f9c1298ce1102639343b2485d8f3e217442a8ad290bb1e7c8d08775030a06843489229051a229414c84750922123c93b8a1f135227a456b8a9f14d229f494e8ac323c221747819291067e0e9c66f85bd089206dc12c8982a3c7036c3a491e3249e0f7c5dc524fa3c6036c3a487470e7e493c3b593ff08a60d5417694011e6a1244247826b276a4b34576801ea49f493c8f1c0db0e8e1cfc8f1876b210a4fb2a00c45505da10ca9f6c6a9270a0e843f393ff00f6115417982ed08664f7c1b0817927d9478e06d873f210a478a783c6b11e0e2b529ffc5bb0fad4fbe23a88caa3c7036c3cf91e30d0a4b0493bc7e710aa48c654e8ca51581478e3ba80db0f3e0a348f189a514362b5c5678a6714f61f9c19f881310d610445b485c30372464458351e39a06036a212c35b23c50ece26684d103c6101a06dc15301b60ecc39193fd138e1c8c93b84248767036c1d993ef10521c94393874312ce4ffc3b58a9f02f602c456887df15aa1c644d48a1f0d26271c34484611fbe2b0c23a927f2462337c2de8c43137e29a453e929d25222c1c3af81b726cd4ffe9f7872707661c944b3817b01b626fc9c253ef81b6054c3ab90510766036c0a98757084e272c9c2835b138e0bd42468432a7cf15d43c143b387661f9c06d89c708c2356c414843502f6413e3938725209e1ac49e043b381b6054c3ab83b320a308ec4e343b381b6054c3ab8775076608d44e343b38eae109c4e587e70d52090417a8f350766258c4a7871919c242144dd43b39396090417a8f3515da0ecc248848f003d413e65a8962a0530d8421d832902f2007279ac36320a1109e11f89c68767090417a82ef139610cc2b1835b02f24fba06dc153084e1c8c79a83b301b64ff44b3904f27cd0ece82783b29e6b1c8c1b08ef9058e40a42c585910f2e08d403e880b02e649cc9d543b3a7fa4f9c4d840db884e1c8c0a980db06aa1d5c11e823f046e00d4827872327fa4f9c2a88f351d3e025404880932452462c2c583b30d5d036e213872301b6413e827867d1b513cd639193fd27ce3a7c4db858b0b220d8416393ff0421036e0a984271e6a1c8c9fe93e71d3e036c2c58591058e4ffe11a879700fa202c939898ea7cf0d8c0bd93f30d0649dc939858b0b2201f49f3801a81b7054c9fe80950126)) (q (ReplayFast.packedGroup 6 0x331e6c38be8806721fc05592d30ede1dc490a8cc717be150c38887e71f8a2b0451c8a670d721aec1ed8def17ae286c4f2826f10da0c3401988d1117e2dac02a853713f204cc26c882306da1cea90ac0ab0ee21dbc43f8cc717be19542a186b11dfe3f144f28a1b1582299c53d87110fce1ae435d833f1bde09644688b6b17ae43ae4fc8822998f331c5ef4f118caa481490a851325d5331e66383f306ce150c13787e71f8a26944f28a1b158228e435c86bb1dc22f5c473824721d629ec5788f11151a2aaca0d918aa1d70d4c8754f118e22368412c8f1111a2018c5b5935d0a0214da663c6b10caa015c6cd92150e2219543588ce917ae445c6635215a40a4854928487fa71e02ac3b8876f25a61f9c435864d0d8a2b243f389d9141e2664372826f0cde5104530887f14660f6c7ab886d08ea3b0c53a833f1152510c3428aa49d873b0c29d83e7289b20dc40290a72525510e3f3886d03720f6c19f8da120fa33940b4822920e223ec3dc88c890ff298432689d9141e1b9433783ff03ce015c43f815b02b229d431a80d102260cfc1bc843d10da41f482e847502d2132c2de83371a19510634283f30c9a1b143f3886d08ea5134a20932b1d8620dc402853d0a76429c9c6544187e61b14229944117d24e94a218396a89b21b40dc847507e619344ec8a0f0dca19bc0f3805710fe056453a932b022641f42298be902d251342de8d0ca89b0cdc0f3805702b6132c2479268a71f4e3c5ef403388ea091c08183a5006629ea8f4c25d23d14e3e7e280ab25a61dbc3b88bd711ce14bc2e5944d14ce1ac450d89e50dca19bc3268b6d1d86040c53d8c7904b24e3aa26c52f0d621f9ca264ff790da208c18681f71fed51361f9864d1d8629ec5788a8d28822ee2a25c96b053931e61e78c78a8930b1c10854478e560842a22c19d033e0e426cdc8271b364baaa21c17301f9510611c9228a87f03c4a1ec6470c4d50ee1268e5f1746173429b52139ce6484c58154398a5e2e8aa1bc361087107060e681c0a86b0c7c21a51a9856e10ca37dc6fb03ce46a23bcc01f0ef13b367668822a867008407e543187e608e414e4cd199a20d8c415542f906e0f9ca16d0a7100a4db2a15ca850682297aa14c8b9127227e2a13c7bf0e720b8442b50a786ba429a50bc837142d509681f9298a8470d6c2469421a3423e22a0fc36d0c35436e7e790da95fb141c57e4c998c3e185c0708c989e9b1ae435d8b8b21b63d32a0ec2bf1e6a50444d8541b88b608e41aa838ea833298c2218a88a82f01ec11c8355217d4e469c888caa82b02542cb51db804a1ca48ed5413950a342452f5411845a0af417d540f87fe079c26a53f58e52164c4e753f3999a2aaa89bc36327e644dc00d53b9a296162c3cd514b86aa452c03e53b582f60d8c9f98bcd08761b64162801a98b71cac1b08c5aa74b0d8c9f95385906e0efa943c2bd250d4df6394859327e94dde41b8b88a6cb0e7c411513b99f62a1a858c01b1e7917062e0875ea12742dc2674f89886a10cc0b98f88a10f21640c786f0a0a30f7c1a988370a7a14ec8ef88052659276e39489daa09f09443fe8dee9f130afc03e4ea1808601043b14ce989ee33a40a94d6d85d242c2660c52f1ad930e623a8f3e81af1aec06b4af98a121ef439b49fd8b8e2b8a4fcc5cb09c614da1d9c92b0a1509965258ce114e9057e29d804a81b7477c1e040ab81560ecc8f18af91142057c39187c301b61d5c21390512545057e05583b315f2228456191e315a21f7c0af846904ca1dac1f9823d153e0e3c2fb882913d61d5a132c0ab0766057c61c938482bf02ac1d98ad10fbe2be44508ac313d226a450f8a6913f22a3c951834104de1dac54f85f71b9a099416f8c01160e14cc18083311216243450a8b0b0882057c0e9841b03721bba4fcc0ab07662b443ef8af911422b0c06d879f175605cc4df93850ed6271640985f7153d02ae1d991e313f202ac39187c30eae27148288a8b0142109c67d49c5a3c60ecc05587c30e461d5c82891e3076602ac3e187230eae4ff44fc8427139627143cb879b0b22202c4e3823501260d7c84949c58142084c3e18723139638cc59987970f361f742c8880b138e1a3c17e82d1046a4c240498cfb016226144e289fd14d6295c5208a851b4225dc1bd8253163e06441d581b5198127ae3cf8812815702ac1d989eb18730d4c1ef8469084e0e3a4f5c0ab13f20ecc4f58af908222f7c23a86b110be30e271ed13b19db2af474e88129873478c57c8693138e218411d83390eae0bec3939033209e0b3c04d8b3493d727e41d98af911422f7c20881b90fce1a3c984937b19f626144fe8a5714822a1438c8c6f1e064df43af8d3b0c12131626c8616815702ac4fc83b323c627ac2624c3187923dfc70e44c58d26271c698823f18721d5c41487250e4e4ad41c7824f098a031417d82cf0136165c9c4868281570ecc4f583b313f202ac3b591e30d26271c3448ea104761ac43ab88250e4a1c9c57a833905f60b3c04d809720ca165c61840ab8fce02ac9b449f98766036c4f5c695175519ee5268ce114ed0ece4f5867b07664b044fc8ad710bb217454749eb8cf62b5c1d98a8f23c627ac960872319da08f43ab87c5194606949704ced95aa29a494e908693d70ecc33d8a8f14fa0d1c56a8ad713d226a450f877514a64e141e98b1f08f2) (q (ReplayFast.packedGroup 6 0x13449cf84cca72316b4341535f9ea2110c8b142cf8e4e0b3a8e5c72324e645763cb87e30ead3d362c88f4ca2171ac437450979066365282fc01d003e255a7fbc67f27790e8e3b183a310453e8641a91ca9107220c00f8cb29cc712a44444e618dae07240e286831b0720cc2ae93e299af129462d809292cf20d488543b38e561e5c106882a851701dc8c54227904e0e4206bc6d719a902ae08780468067035c05580330ee209bc1458e6115a21f7c56587a113d226a469c861525062054583850105b60cc40f6890b121a2c0c47b8f03044d0a2e01983b30515040638881008c2b1fac6f7830110290a2e019868f01ae45740558acb15aa00cc3b8828b14d228ec1ed8aad01be01c44f489a9143e1a4c4e38c5f0c3e2bd416894571ce614245478c7518d90a2e8ae80ab01ae2b54019876f0ee21a4c4e38af505a20ce4a088967151e09240a98d8305164a72245c7eb101a122c573428b80ae4df432a811519ae20dc30a828a9b0729a45568f03159627a44d48a1f11a60c1c3da8d83043a1cd464c4d8394d20d045568fa11595259e15f94591602259a677c0d904e917263da8c9882030c1c1a2905e81af00cc055876f0a861dc413780d7141e27643f38101157617247428ac516be2c1c65a88cb18de1aec18688b9127227e4411839f1fed172606b80ab0ee200cc563810115761f9c2e4938f19dd355e21f82db115933be5198a6107b6276450789990d1e1a4c4e38aa515ea0b443e580df28ae187c5438b6f18de21b44698e7e8b9302ac3b8876f0066035c3f383ff00ae1a4c4e38af50f960ce4a0881530caa4df44ab810f28b20564a12932a82031f9c4ec8a0f0cde1b940508ac510d62d7c9c88b0681af00cc055877101ae04042e487e7138e0bb4179885f10c621b423a944f26be0f9c21b8e62971f24f448845c98d1200ca080c0d7020200cc05587710d26271c57a8339159a1e843888739159a1f9c1098d56820300cc08083b38d2a266a183c711060d0406019868f02010c1e5a682750e6d040667780d702a61f9ca20803301561dbc3b88693138e1a540808af50672360ca088a8b15e229e49be89b1106e0d7c08d855d0cfe033a06bc0ab0ee21dbc2a18033288233bc06b879f0cde1a3c4e3868905a21f2c74287e707660c1c5518a2d139a280c4c68aa7051a0f6c5408c87212e10447938b6f18ea2c2a1d9c7e713ea297c5318a5b1ad6324c7d1881517ae2f7c4658c6f15c638944898fb481af035c0558e8519de5104019876f0a861dc43478693138e1a243f3826f0b922e3c1838aa3139a280c5538a810f420d046438b690822204c84b84dd1e4e168c1d94b8f93ea26f45eb942911cd17263f3919d28ba0a34183cb8f1ede3a845eb88e728be28d43d08c87167232d44658f03213a140418385c8a8bf0f6c06f8c5f00e23b5c5ef893513f151765318d3904260ce46ab5429a85221aaa2bc2bf16025172144d1150c02175c3ca40d78066271c16886890d261a3c0a98cef288202ac3b7877126fa2bd419c94570ace1f9ca2e886b11ce091c3f38f6f17ae1c447508b8f0a8609bc2e5942928be084c10e829d07ce035c1448a8081af1f9ca308f7715e2035c5395461950a29ac12c80d6a8bf2f5c2e587e71ede239c3888ea1171e150c5a6873b0f6a136429b8935127224ac2858f031906095443681b9117150a62e58a5f14ae1aec7bb8af128523fdaa2ec33928220afc146945905f625744af821307b601caa2bc0330d262bd40558771138e0ce4a08876f02a64df4347944119de1a54080868928ae1b5433f867d0db218046d48825105230ec067801b0c664dc414b856aa8af00cc3498af501561dc44e3833928221dbc0a9937d0d121a5496a945928ae157c14b863b25da4dc408c85911a19516e52b83db1451516615f8f34a89f271c42f83390999507618e820704d9360e22c89c70672507439493fc9aaf360c17d4cefa8b202ac3b8876f00661a2402b8655289e1f9c388826f0d26271c1688f6f1d42239c67785e70c02206437485bd0602355aa27cabd0f42513aa2cc0ab0ede1954a2c428b89760a2aa2cc0ab0ee21dbc019868907fe015ca208693138e1f2c19c88e719de091c88a8601053a175c4b58798a84b3bfc0ef9424a8af2f5c677852f222a18042ea868325da51560bd8094a8a7208430c545185ea0bc414e544f8fce204c2f38cef8e221f9c6748ceea88717744055441806602ac3b78771271e015ca0dc3f308d21a4c4e38239067250c492b838f06ae09b4191831d099a217c17d515d806602ac3b8876f22ba4e3e1f984690d1e271c34a82392641457602b915d08d21a4c4e3885f04720ce4a18937124ae5044136535d8c0215aa755c3531dfe20dc86a8eab0daa1b646025215847201f27a6c9cf23153c4e8bc918a998f2b2c43fccf515ad00ce0198ad701560a6667a8aca806721fc055803315761dbc3b8829914c22b243f389d9141e26641378f571b3e21ac637886d0d621aec23a8cc720fa389453a926307ce20dca268ac524a64df2663c0891c423e5a14cc0ab00662b243f3887f15761dbc3b8886b10da1ac435d84751e261f9c564886b157627645078999114a215442c87bb0f7210f47a68299198e2a1a789cabb18de0d9c3f389d9141e266432a8f111dfe2a9453a885510b241f46d08af10f72464c0c88f1315cd) (ReplayFast.packedGroup 6 0x2b1c67a8ad2a7831f3c11a8756986f08fc3ab42cf859e00cc9828c36a73f17742cb539d847a4a7a61bc76f059e00cc61b8ce9912a33a293cc46f196530de1678033186e217c06b4c37859e00cc44a8c36a40f20d4254888e82fb0264011858d02fa1a0a79ed305006537460cc807c9b4b04646864d8f94de295462f8a269b1b22541244d838e222982659c23926d52cd692e8a3c8acb17842ee84f501290b3e0198565166a0b3c8b891031f712cd601988331b052c8e44d8dd08acb00cc16785650e462cd465991e3280e20046c691011b461d5c8e98d8f10ee220459192289b1f1594167940700661c8c59a87751966481a6c6c033106600cca038801059e15943918b351966478c6c78d8c9b471a2c6514d8f8e4620ac91487c71dce0ba4177823f160247ec42c889b093a4e7a6c6d16300363cf444d8c2b111627ec23a94049b0700cc167889b110d32ce3ff94592451322e3dc8afa98931ffc6c74b358aca0b3c8f184fd24510b3e65982cf1b1a4f944038097220631243ba87dd0aca478c01988330aba040c0648da310560cf459a8aab14a22b3c92f8bd3212a045453394031472339406f8c8a966b51746c18855008e1e7c29d875722e6425412040c981924e4459a4cb39b1a4f946248775006620cc6594d8390aa1e7c3ab8237262531266c682cf0fba15948f180330ed64f948818807064a0c6c62488331b0620aca2f8ac1153a2b3c60085f70a5e204c93c86430f3e19b40a280cb022a1d5c4b8823106c9360e4198725278241949ce8da50c8531261678d8d27ca201c18d8325012e440c2b280330d1a462c348876b10665144a30882b192a1a0c0c985971b0649e40118c48a8c31c94832859722dd514676083e700b607a4a2884caa7cb0b3c01991718bc245c2903c801240d363601988330aca3634167803310021ffc903d1e31e0d27ae88f89ea9e0f1c8c9be855d105634340e18119008e1a0c10187870ead36561748b009837447c60d4d8d806615948f1877525720b3c40087ff09fa306e01988331fd639844f5854127ca4e724f5c5931e0e476a27ec23b1dcd0b3e2b2803324a613f4a0382cf0ed6497a167c4fd280e2b3c3ef8719151a00cc9298a7b068e2b044f289a50eea2a7413785f7059e2aac411860905be20645838da124260c0490342cf89fa2b0454e85f70eea501c56785650fbe478c019883319aa365425c84b10936462c11d89eb059d159e2ba8dfe89fb159c01992530aca306c3b58d8d09f94da69b487df1511418e4148743071d13f604c883319aa36542ae853d096212d423a927922e6195406580c31c3a0e444d98c5909f936368318c1b0ace14f488b8d8c9837159c01992530136501c4198cd51b2a11d425c84b1096a1dd42b291e31836517e42a879f0eae08f49894c1b8eea159401988290e4e1d0c9e0826d071e0a7476d8b3300b6043c6c1868302ba306ca098a7f1a6e2a22a03c565260f00cc9838566a2bb1c8c8ae470787e61c1a983c72301361644a2c879d0592083465b5063a0c6159e2b380329bff1c646ff52fb8d22462c6518ee705d21e5a2b3c8331b2a159c730849b0aba3faa831c5650066494c8f1809b0d22462c983888d110e11d4a20882520c61dac42a879f280e4a5c97d8756a60f00cc2b291e323161a4404d925320c61dac04d9307111e2094a2c945d90aa1e7c3ab823f262551662c889cea60f11d425c84b1288221543cf9407252e0b3c97dc23f260e2ccc97d54419946472a929c8350932223a831c77504760ce442c8855087a1e7c167cee70eae0b3c17d45658aca1dbc01980d719d320cc44583271cc2157459b91711a191596019889b0ac932160df81c902b11596642877104de19bc2b28e8524f633a45648a8d159e2aac3ef8615247e324c3bf8781102620542df8ae305562e3e5c7833099d34b742b2cc850aca1dbc3b8803320c61f74400887b10ee494c56491010e2237bc3af8ce9048e14bc5558a8d143627949be916f0c864834a20858b0226024453d86af14720d1c0c281a5034e0f5497c8a670202515e06f901ca4a71dbc2b28c850066418c43b92530ee1137e26f84d90ebd494e42c843d10021574929937d1a1a04640e180910d06162c35781a52682342442a87b314c24be61f9822f072d418e2b2803320c650a484b522187e64be2831c565006620cc3b880332442223a642c68520c63a143b79457159e1f7c5608acf159249ec30985430cde32143bf88131dc216fc74d8b3f15c532ce34686910c8e157493c911b0a7632caa2bd2dd20c715943b7877120c600caa20c3e723f60efaa14c49b093a4402945c3390995488624d849d097212d400f801b18ce00744ab80450e224a2c91050639066191c2ae925324f24df42af85671b2a2004686811903864b54341918b0e561e1c8318cb68acf126c7308d0c8acb159493d809b01321dbc3b88033106614f48b786390bba159c44784b9093212d48b9802104da0a7442a8213159234e45675425906647ca2b2c0330aca50a42dd94250fb550a62b2859100661ffc04d87950f321cac16494259136447a2b2c59100661ffc04d80990ede1dc4341869123163254934817d139e008419c8825111e126425a84b104da0e44a1282f7053a159c2b28626a84b054c3cc862712d6159c14e53e3894e4e940484b2385ea2c8a9cfc43d26be))))) (q (q (q (ReplayFast.packedGroup 6 0xcf44108b2b0721092623381a5044d035e142868f01ae1dec982828481af0a1434480d704921dec3b68e60a36b29843d08a6284931dcc3bd828501ae2244728806d105a4f6c62286950492127488185d7138e218c17991b5108a100c02c856b02fa2d028dac84b09aa19ac0f4512b80464e7c3414ebf8d26271c69882f710c91dee14280d7262a0a143448ebf050a035c417877b0eda4ae4422883f0cae016c4e3869327b62bd419c82f7289e0a74593c4d525de06fc602477b81ae20bc1428b270aba194c8b6863909de17649ed889f04921dea593c0d7105e2c9c95c86571d153afe06b912b0eda4c1c06b912b0eda20c41428ebf257220fc89dc9c70d2a1a4c1f793db15ea0ce4a2784d5092e07a2895c0d7050a1dcc418855d0ca6046c8b6863909de1764025835d10561cac8954e8ba27633ec8998a81148229fc5148bb18a0e3a2c4108616964f0a1406b8b2722b2053e1fd93db113e4e3ca0d91b5138e2ec40a79178964f035c1428b271e7944ae34985969e7b4f6c44f83f70d2a11a48da89c717320ece17b917907660e3a593c0d722b20a1239fc76907ca1cfc69a43b3818e03f2142c0d707661d9c73080d707661d9c79e80d707661da414292b301ae0ecc3b3930722560a1459980d7105e0ecc3b4876723c64a9467d913326121c8c5208a6b25720f2c32b885514521e7c5938ce4a2570a1406b882f07661da43b3930704ef44cc13b8081254a1c8c4f5882b06ba0d7c4a64277a58e1c8c4f582768767035c1d9882f17e646f4a3380d707660a14895876d0d0a49ba895c0d71e7a0ece06b83b3105a51a4730c0d7105a39821d9c0d707664bdc343947101ae1dcc332882f22562fdc29e853b0b2e45b29e8c66513e54bde14280d70a561db4937452ba4f64b1c42a93d0876714ac97b83b301ae51c63b69306a8cb0c8c136544d8fce2b5a9a8c7e715950ece06b876d050a447c41792b9108a20fca2683b2a0cb1cac8b684c320ca17849a8544d9786476c3959293105e4ae432b944d0b22064c2d6920d00fa25fc91d81a7066e1352a26c82f2572195c8b686830986066c6c3906508e64bbc26743b3905e4ae432b805b1786476c41583b325264594065935d8326130a1d9c20d04060ecc104879b0bba0a7418d880aa5ef035c295876d260e035c1f788310eda447c5e191db289a125c24a8feb0b2245b48b085e109852f0e2dd87da8a5714ac1e48bc3050a4bdc53492f715ae2a3c56589e714a52f0e06b83eb0a570a1493780d70ee619944518bc2850b035c142852b0ece3cf26f5c7271bd5220e04880950126220a295c0d70a561db479e82848a570a1406b87730cbe4ca4295530f809602549ae452b850a035c3b9852b0fa2054c1458685141a1a348c583f7216e4c3c413883b071e0bbc26684d5037e07a2995d32b15954c3e14280d70ee6197c29587d102a6189c078868d141a0164342828b216e3784949817d0c0214ec2b552cd8fce1f7c568473f8e861cfc9874285a8ca035c1428767259a035c41692b9107e159a966c0d7050a1d9c98382850e464b34a3280d7105a1d9c95c89eb1056195c908931d0c0a2e6aa32c0d7050a1da4a32947115ae4b349645471a8ca035c14287690ece4b34a37d46f1b7a4b1aa37cdbd28de316454c546f8fce51bc69b92b6a8df2a245788a76a59b035c142876907ca4b325aecb5d28d7091c583546581ae0a143b391e328ca47d6391882f257247d498e882b0cae484430284c2a1c70d5c871515d8e461d5c9fe823f046e45942c8915d1a7e024a8aec80b22b951963919125906234d2142c0d7105e51ac8928ad715921f9ca32876d050a2e9c297912b27a10a16a358ad70fce2a34142946d95e229eaa32d125159251ac56b87e701ae20bc3b986530c7251762978ba6a6a720bc1f2945ca24b51ac06b882f24da4d4c56587e7224a1db454b9465158a34dc55d8c4120095196892946b15960a149955125a8d62b2c06b882f0ee614ac329855d224a519431c546b81ae20bca35876d1cc34ae441f8e510ace33547309109064e3faaa35c0d7105e1dcca34c6530aba33fca33c89921f94d4e06b94670eda3f149a98aad253f141c54f428581ae20bc6f6876d06a620ac39492932076046c0c9854116ba1a0c04c828524d24a7aa33c0d7105e1dcc32986390a5e519c7e28df4a8cf035c41787730ca618e42ae9465823a4142295c77301ae20bc32986390a76366c2ae8ded26b214aaa31c82d1132394444387ff2851417e00d905ea8c3061403e5451913230aa4c3c98728a20e3aa2fc1ff00914cb61a991df26594ae695c863c9e7b2fcc79e91bca8bb3afc865545184262d3aa03c023023d4c369868a80a60f20bc3278bf7257318e479ec19322d93a067408aca98372a9c3f88aac8acf20cc66a92b911150b3e1e58a6481af00cc16780d718363cf42b3876b10664abc44d8887171a4ae68b891028acf0b3c60d8acd1e7a2b4c3d180330eea20cc2ae856722db45b43414f3d9e7a035a783c23b05f5306e06b8033260a035c019930718361dd440087ff23c620cc7834c1b80660b3c98387ff10023cec24e80d70066478c95c876b1f72306a983d30701af0b3ca0380d728a133a68788ad281af035c3b78ce90065035e1678033280e514444a80d6a8a32b4c5638c63159933be0708ceea80f00cc6c682cf27cb) (ReplayFast.packedGroup 6 0x1a0c04c9126a5331b5436c801d2531443e1ad849f221d52be5af8ac4a95b29d43d08a76a9572b2c5618a9f279a2b42a54c6390c7a13bca53cfb70d052f8e08a8be2a94b1db442354a3808e01241e1548ba9161082a50c19f03d1527e26a849112fd52768e18862a937467c53d4f5388063d4aa4cc34b115d525e92e8a52a92b284400e927d27c54c662c993fd268e4c64889549380f201dc3eb54498e460d5411b9448a92349745114e9f8e461f142c593471b524c642c0868302f63a7aa47c3551d923b3c1c8823f01e601f28a5c7c5229552363ab81530ea1522e34084368f23319c00f8d0d13f6395c3c854899fbe0b2aa43c83106b60efaa42c8bb18da014c10f8282a907340c3a74c498f3e1e8c55e87231422312466b8778a9031b74253888aa8ff075c3754cbf90620d6c65f4cd7894e4f8a508ccd706c605ec50853e382f24eac04b86dd28fa4f8a3bdc66b0eda1deaa3ec5930665335e40082c519ae1ca4a3dc5930f3910be36d90370b221ffc341911f178610bc3cc5479a23e2f0aa3bc52f0ad151d699b8a7aa8e74d5455654718cca274a9ccc23d0ed61d5473685b90a2a4e6279ec34714e5053e98a9159029e3cf2427c3fb109d51a6a348822a8df099ca36c23d20cd47ae1f691eaa8bf374c6bec4011af9513e33287671cd150c656587c315a1441624d9104a787006c00f93c2a79b1f7c57e49618036007c00e8960a787007401353c18fbe2a9a2dac5b50c014e3619c823b21f14d5e28f807ca6a738fc9968b0b268b038430c532d8f6e08945a6513b8d1244ea39fc8310e7d35661a98d58a30300848c046ff80421bfa94cc6d925314c3e372808090c7218c6cb4fe990663fa28bbc46722ed453e3038678a08f0d14823411786be045a884c83322113f9e1af914e88bb11747f34c478d1e311a7aac69d15e939967328f548bd739942f5408d9b260232777cf6f1ddd370e3928dc2a60f007c9a2513782f644da726c0431c994b6e1ef92daa277227c89d5195808a4c3a8c0d1950305439e41a91808d8f1c0c36346ff86be439a37dc6ff0df54bee1ef932ca5df37eca27523b891e4f326a3c3551a8d48ce00f923aa38f3d4c919486390c6471a8c3c07b230d3fa636f8fe8a2ef01dc8bb4fdb86aa3f6a768c3671da1095638e8254a58b1c8c97d4c31986238ca952c09527194a3e03d93c2a4ef20bc96252258e3248925edc3e317b545be36b916ea08f182c8234e99988e3a62755c3e31d55335e4008cd696471b4c591524d867250c208bc835022d473e41991cea3cf20cc8f35227904a489a01cc8330071487e1f3921ea13720d484d517f8b7645fa8a7c837229d3dae1ec8f6a9fcf0d4c7f35011913640424fec7272781167e2cf89fca4470f7c94751f58d9a488a8e8c35723a1454604d915095c7167c5714f158c4a3c522f9c8a10be5105627584149bf70be46fd515b961631b45738255160543e61ff90f8a25f2dbc2864535a31e0c1c10e87b51e1231b43f48535160539063e18e4084ab1fac12a87608feb1fa4573462d8fea09645e9427784ee456431650658e461f0c3a793070ea118b613b889f0c592e167428822964f20bc31e912f098518b613b80d70d122e1413b93151daa09dc34980d70c5a3afc6988f3d07f6493441388488c5b18b413b80d7164e20bc42386531d152c9e4e393db05e60bdc3498af50802513c593829e95fb1e84652462d84ee035c41688910c5909de06b8bc904ed221608d888484ef20bc13b83eb07ee10045ae8afd0c7214bc9518cfb0fce29ac52082530ec92bf613b8afd16ba10041fb882f01ae194c952872313d620ac59e911f0406090281dd25b14812d7641780d7113218b6423882f19aa159c72891091002419213bc82f15fa035c6ce8ce71092195c02d82771cda4bbc8fa903b159e49dc1a992db16ba4d4c873862d008e08fc2b0915b1b871d3c6e184f4a4ef0ed49cb503ba07647d64178afd25de09dc673946313d630fc8fa503ba5de20bc57e80d7109209dc7368d9d0cae339c02d903b06a64b6c014862d24ed456e28c90b722b601f296dc23d26d61304153503b9b3a195c673805b28de0ed6736823d06cb0a9c151833704d909de57e80d719ce41a413b92c70fce0d949338acf25b6367432b8ce700b620bc6008bd30a5e091c9e5903b09860a8c152882b076a45b408e8231066e4d5c6274365a62609de4178afd01ae21248348d9d0cae339c02d872313d620ac59e820328da0d94a2f8c4f09720a9413b546d819a032c5e68541098551a66358284a8cf08f49b554638e4634d2736c2371cd9506e06a8b02a0d320b4834538f84260e5a9aec23716794c1e95d92f7a68e1f8c3cd4afd81ae2f2457e4e8f914619a474746c78e0a15cc2b884e90d8d2bf657e889925ee518c2b352f7a5ee0fdc20093059b8238ba4f3caa514b6279c52252f795fa4bbe416889901ae2122832c82d0ca63fac0e281c926ba1a0a57ecb2b15fa3b0e5608abb1f8a2b0a595c3f7080249ba57ecb2b24de41945468ac915ae5134533871128da2aac5648a1b13ca26947618a9d194a1edc3da8afca0cb2cac6e0926c9d8720bc329863d0c723b0c08e853d0a76125491d4b2b81ae20bc42686530a5620bc6f680d7109a194c88f8bc323b64a4c1ac882b20ca16b435790b722b503f6062819701f91dee202884c850b)) (q (ReplayFast.packedGroup 6 0x43163928727012540a6392872701293c564138825058a2c52122c2f704893a2e5438a8f1f8a2a326e5c723057e328c3cd45af8dfe1d3c2d7807c9b232b449d88a68997f0cfc8624b2b9f8a28ca4edd0df06b6346c392856123f91bfe3aa82f70e9d157ea3a8a7c8a5714ac0bc93a527560242295c097013251f20a7c82f029e1b5c68c827689e7124c445433381322c9425393e3242d053e19982770db21b5441784f30a56194c4ed814f246649ec3e88b2b1afe21340a992ef0abe1bfc24a805913ee4a4c29d8cab8ad616cc300414f8a56194c19984f3113e053c1ce8d7d270d276e295833304ee1ac44ed452b89e60ccc13b8cab0a56227c9ed814f0d2a3b5470b89c71bf60bcc26a84011d1532ae19984f304ee1ac498a93c68ea71c9469a44f3866609dc36c86d50d6220bc8ac84f30ca6276c5958d7f195649bc6f687531bd2277c997852f17be37d24edcce707ee10049c044f3a2b213cc19982770d621d3442a8bdf12bf1ecc565475390520d644af92928e9b2f7c56b4629a28e29a2279c82f0e4620ac279833304ee1ac465f938107ee18a48f1915d19461d2423381a5072d18a619982770d624564279882f0e4620ac65f93811b220d646f683f70daa213431487530126164c4ed8da90a321d3485b8f15072d1d4e39186d50ea536461fb882f1ec2478c90c915c997f4564391833304ee20bc2008db90ed2195c02d9261197e0cdc152831d064a1e5c3cf8cd190aa4d2a65fc6d90daa12b49eb801d0036313a279d159066609dc36c86d5105e0fac2798caba466125440289f725261ca44afd479263113ce1f5833304ee1b6436a882f28c61c8c4158cab06ba257c27991e322c6024c24a859313b618cc65f44f392be20bc391882b06ba4564a3183eb066609dc36a884d1d5a18ac95d8da90f8a13cc24a8cbf877a0c74192879c92bf20bc391915907d60ccc13b86d51b721da4315903f0ea7202c3a984f2866740a436c86d51b96257c6688333197e364493d92ef90aa4e5a6c8c653105e339c86f8f530ece3644423836302f6006c25e9434a053372c3298cd112be32fc41794a90c7218f420181131ea614f429d80c91a1a1aa4949848f05820d84219882f109620ac260820b2051372e668895f1b961ac49e3513b933a27745098c8093b326644ec8a0f1901372e668911f12be0ccc417852b21be4ffc6e58725163a05ec9d28683091e16b416591a11e69372e41790df10560d54120875123c626aa58ec04b008e190a4afccd10666372c74f895f0db2194c65f882f1ee230ec6c893d71bd21ca42c9937d1ea64d1c1aa84f70f3e2c7274fc653105e18e431e853d0a763dc496a9359276a123c89b495f8db21b549da848f00352576013894f12ae26ec4ae84b712bd372e6688dcb105e3a7c36a86d91ee2531274fcdcb19a220bc7b8949e9b973344417855121be1c8c74f836325de1b5436c8dcb2276123c279801f108a30ea89dccd1105e437c74f855106c64bbc6e5872306664c448f1884518764f5c9fe82c52275372e668882f21be3a7c2a8836325de1b6436a8dcb08ea123c9d7c41123c1372e668882f21be3a7c2a8836325de1b6436a91a10e460ccc9888dcb058a19fc21b4dcb9016007c6e58c3b107e1332988c6d50aa20d5474f872321be3ab427992bb058a36a489dc98f194533461998cbf105e227c8ac931510c63b546688491091e44ec3298d91262252c289dccbf113e3b541998863092220bc98a915919a2047c247913b0a5e190c36a93d7003a27ec8f093af216144ee98a915929561f9c5d394ae866744ec2008d7f06661ac4a4393c6a993299c53d833f14ce29ec51c94c7879a3392a43c82f0db21b542008d7f22763dc4a4394c59d8648cc24782c5276a4a4c394859316021e743cf87dd10aa530e6528a9ca90f20bc7b884011afe44ec65f8db90ed21c8c32b8e9f00b646841b2823b00fa05cc279848f058a10da279c6d90daa4f5c880852529050cce2008d7f227632fca43852b080235fc89d882f025236e43b490df0cae016c199848f097209b41524333905e437c88f93a50666047c59386430d06012c0b984f309d21abca51c5bb0e9d0cce04c809702f2024419982cb0b5a4f7aa43d13b080235fc4178f71290e527e8898cbf105e51e4a4f9293276a05ec248848f179a3faaa4fc4f327f9521e4178f71227615441b18e9f25df1abc0b98683164e164c023513b8802227c9ed84591daa271c9778339293d32fe2468cbf10c60d6c1f59487048e20144178d1b0416528c1338de9063a10cc21e8859249132fe41783eb116204742468805290e0d6c79f8cbf221e429c633936d0b1a14fc341817322761abc2d985b70bca276c35454c19e2e2b228b1ccfb22c552fe28a8eaca1bf1c9c86f5435a86a10e293bc63d0c72043c29d856121be30ea279c4f309e249daa5ec11d1a19364661d811f1b2149de93b86829ee30d847b854bb848a0d9265fc82f07de443c94c882f07de443c65f54b98c12187ca59c06912621432a54c6390c7a52a429e94b2a96f18e431e8193294d52d62b8856f0b621802202c4051ec149863b483fb07693aae55d8a951eb62af22afc653105e04541f88f611d56157c31f4eab905e3aac08a83f10dfe4982a59cfb7224f449c3414f399e72190a65fc6d50db218ac6338cbea96318f4a548fb7023e) (ReplayFast.packedGroup 6 0x28348408aed012a2094278896f0bae4f547084f35894a46a268ac6d7019a4c143478f351a2a33a279ac1170a4220d4929835b094620ac90c8807274a431268ac6d7260a045c290918b266a189c68a823502f603ac34191150bb215a42b5876b00b1345608b93050a424cd431380d10dae3cd43468d1526761e7c94b914d079e0cfc9f687270e4a465299ec01f23294cee36b930510aa3cd299ac647022d08d604d81170a4240a457686ff046a0aec1b0876b24c93cd6347918b022e148456787190fbe3cd45288ce114f620d41ad84a328f220ac9d28725136d3cd611d876b0dfe1d6439387251bf60bb479a89b6a63b129c0bc8fdea60b1a3c93d81170a86184c42a8f87a4f62b3c5608ac90fbe204c64385ef0bea4fdc26c850b1f0e24a2962ca6712ee29ea940c1d51c41488674d8b3f15c5447693d877f26764f8a840d05f19ea44027a6c5a30dd13ba674292809c231dc402c856c8f1f2b243ef93908667126c400888c822f03343c794a515161b5c06b83331c22025c77487230d22462c3478ca329121bfc56987510a36084c11f823b136229945278267022e2d541e58a789dd303343c7868f27c938461998ee90e4638443ff8f4c9dd31e3c06694a515162b1c708809b0d1e4204569933d14c93846066878f293e3cea6fbccd71e751e3e342878e82fb3ba404d859102fa02543cc8e1101e21f8c99a49e3847e3b9a3c7c6d70666527c6fb930501ae20cc95c8ded0c96278c840878f2316188413690910fba52a488e91e599ea2a5a88ec8590132016c309911d088e21541688f6f19ea1ee44cc8abb1466231492685f7125a47945255091893a425a840c3330dae20cc95c8feb22122f3481b86910c46325425884b50721278e19986d701ae20cc6f6868f2572192c02d89e301321e3c8c5868d0c4229ec1369429249a420484b8a5121222b224f1c3330dae20cc6f6868f257244048848bcd0ffe16440be9037012a1a4434686210c46325496284b52442278a3c7c6d7066620d492983531ee637a498e80910f1e05dc34154a98e461bfa982cdf70666462c22d807b06aa124c7c446db8ffe164459d86da9bef527c36b8333294a035c34788332572192c6fb87dd0ffe3faca54930514b251066848a7ea60b0ccc3ff87dd0dae035c88e8dc10e46340c982511d950a17dc409879f28824472a54c1a914ce269450d89e515822a745468a390bee0f6c63a88130f3e4b6456494418e464c16419874f0ea232dc609851b0406483404852d98bee0b7c7c187111bde3b843af830118da14cc50a4df7a94a20cc36b92b90c96016c34780d7293e0ccc929909719aa127425c84b51fd62f342c886910c424b648b79441004214bc13682a5260a37daa52d49f0dae0ccc8c5807b0d1e124c22a852b1b6e3e2436d88271fd5527e19988010936425a965c89518d11e461238ba28acb1e4441a89fa86671a14066833315362b3455f868f1a6e2b4a199c6d723161a3434788330aca0ccc95c80d70c42420465dd27b10aa2b0454e8cbb159d420611f8deb0dfe1c949658b1c9e7314bc2a48f388acb20cc8c582d10d1e1b5c19992b90c964c4c4d28a1b13ca2b0454e8acf14ce2a3451c83db18ea17dc3ef8cdf1b9a3e0c6008b070de22c2c1808533035e2b9a199c0cd0d1e20cc346918b0d221b5c2498455212e4e9419987dd21024b7486f8b1d0e4a146c2b286ff1fd61dd411d8d0326dd42065608a9d159e17dc9c88ac921be3e0c40986f1163a0cac3cf81d10e4a146c84084caa917340444154898e4e08d43a8548786b635547e9547d81ee0e5aa3cc8351ed149f61b0801d058249f421954639592299c80b8a50a8a305dc89353e3959e3e8c56453db99da1dfc3898a97194a2aea9daca4b07a629d29d8ccdf15394e463d088129ff303c45e54d6183be3582789cabd1a33337c54c4597a2da165c893807922352f2e1aa908308b60ba421c46db8db61ffc2c88f4d0d061ca4a2a4ba58e46455a56dc0f707fa3c4c33183fd15b6054c4264b718cbe2e4a5aec6631ff11b7632f94a4819b20b406686db1a322d72066c0cd0dba22644168ba500350c4e3b38b70819b1b7444c882d019a1b6c68c8bca819b0c4c06686dd113220b49ed8ba52257007444c882d003e1cb409493b08627033436e8899105a1cac39491052721033636e8899105a20ac066802106c20c4c00e86db1797221c2ee9120862720b444c8ba4819b20b441586dd11320c4c0668bcb276a1b6c443868d22554ed641688990dba0c4c41580cd1796008c36b91269797441400d86db17950c4e36e882d06261b6c04a858d1a324482189c82d10561b7444c93db276a441400f8312a7b71b5ca2853b5a76a4f5e20093c78c9234429dac82d0dba22649d88ba589362e929d8d0b1003e27ec92e8962a723012c69046dd91321b7424e8e50967b2cf4756824100f614929c3c89d108d2c4658889dea7031e7c3a7927a82fb1a0c0cd817c8a5b16dc2965319a91210ea98ac7e1153134560bd8d14a6230aec21c4d15a722345289bd435226d4bbe00f801d163949be530833f14e9105e20b8ac2a4c31a4c8ce89c70d2a266c15f948aa433177486f868302f640a42b251fd8ba61c3274fc3ef221d09de0a7882f0d8a193c13b868911463b544f994b71d3e52a28b1ca9f22bb333c5655159862a10ca8a3cb2b1471))) (q (q (ReplayFast.packedGroup 6 0x29bc51683d51cee36844e6920d22de2ebc2c980471bd64c9a4e6c9cd131a14bc29d92110ebe296c38d84431f5e2c0a4f5ccd7106603340899009173627ac2a04535a28a03348cc86d722260324419911d19ae12748d491b326fa425c3ee9117035243148a680430a5e48348b78baf1c222c742c581030d5e06140d381a525f22ccc85f8dc11ede269453d8ac92992299c1e78fb11e0614d28a6c75f1ff21d948a6881d0e221c6c38e80411332283c5198e77283618628d9c833019a19b495c51a999ae20cc066811320122e6c2a0911f1786476a8cccd8d228940260899008a29b2e9c54351458dae0324419911d21ef451487b4ceda4f605f4676881318b24f828a2c1c9038a05dc5cd511d80364bba87bc807212d0b262c8882528b21e748ca8021059143164c68a03139a2a8c5558a8127862a945c581a91bde3b847ac87b317ca42748258eef23b936963f58da4a17f4d045465083868e3502295c399106a128c81b852b0ac93f9e3ff896e9f0f48e43574f358dae38f2755d0f903fe09b2725c0e9273938f644a849308b2222c43288272802271a6e1c82b1b861a0a706c2e90595370e0bd90289b5708f41fc838e9b4b09646f74d158f4e0cbc40a4d019a2a2a22640c5070c352bbe2818c8094232a8c5778aba8193033413b86d7019220cc5088ad30936223c40090f0942320cc36b849b1a51165e0118da481931b5c85f86d7013628440668eab1066025c88b908301ae1f7488190f7063603248fc8fe7224215d44ff85971a0236ac742927b27b638448eb911c8b2f026c2cb8117012536ae06691171066340431c866d0ada01641f38db11b8503260668a111d561b5c98588332106026c3ee8f131ede36ac05880c9173614bc9fb87650ebe2fb473b80410e36392a6d5ce0d1d561b5c04d8a11012e20cc84187dd224243144ff8e3d224e36ac9cf4e3d8dae44842ba80d7106636949c08e3c9c1b3aac36b883321061f7404d80971c1a3a1479a875f019214bc5cd4f139bae2aaa755cd8d1d5533665408a85150e336453f4eab8dae2844731c8950acd345653f8f5b150d2846252809701361b5c4199097111643dc19094871cc6345436b84a5019a284441990970636026c04b90f70fba4e947558f6f1e6a43147c38acf27a629dc4d98c8b9b422b3c4ee899d0dae0f3c19f8f031e261c6c6cf88551eae322a789c99d10661d7c3b0852f173645cc0818f1315320ea42e5908183724d9a7c3c833274a3164600925f0a5e310c5cd8639023e05141ff8143053a132c109843d25893cd6742927b0ebe14bc8b992dd29853aae6ba8a6f051a33845224e639a2a2844706cac118b22af26d2c53b22e5345636b84a5112a116444588271e6a271a680c4ef22412dde3e193eb1c8114d63888534833f133426991a1216e0be40cf84728db737ec26845f1906a398a131c6091ce63b5c49a826316ee14da131c5f70be20b7c6364235957a2aec52f89b5149105f67558aa282ef34543414119863a10ca08bc8350952098c1ae83c6819b1a1411a81171b4a148428e80cd0dae1b6c1ac80f12596383408c8d0102fa05dc999417d80361ffc0be918a9a03045c6d285210a3a033436d82350dae4b2c08c880121022094841411982321f6a36dc1171b4a1b5c066851d0a2608d468086db01223e1c8c546db9b4a033436b8d01022e148411a868f0db613dc9834d01846a045c289851d0d1e1b6c29080971002024c98083570fb60be417b86250729046617c82f71a01033636b80cd046a045c41994250c8e18f408c91450035420699f918a9c1b284484049a38f662942066c2350dae033436dc6db2329033608b8da50a421b5c11a868f019a335c3238cff212214bc161c7dd2299084619c82a0819b46a434780cd022e369429086d70a3a144c27b8235274e1cac00e9199058620048418e0d0f2e268c413807d03d20bcc17b8211269e301420384caa3531b5c08b8da50a2608d4330883325aa00748a2c8012105369608b8da5287e45128c2cdfb230945166d286d7046a045c419864726fa37b496a4ff9974e2b226d2c6d7228a045c7fc8833284a191c6d2863ca1031b6c66b801a9ff3045c7fc9080a33320d47b9514d8ebe1c445438dc115913fe636b9145046a1a3c34681170cc245348ca86011ff1465604c85912241453611a81170db6525466b933ca28b08d485fc8011066420e24d888ea103191c07d4ff981ae045c33086270ae604ec6894f878e560d5c11982bd217e4992774c2612135383603c807717c21f6c2c9934c91071dac8d9428ba686451451242358d0a045c11a852125d108d644182350dae4c1406b828b104a1bfc8c5428b81ae0a2c6f5918b0d1a08fc37f87590e4a37eca454bcb9bfe2b3a441c2350d1e045c441852109ee3ba2441c6d7022e2f2c346918b046a035c37f87270d221c944418e0d284a449a706c0c5287936c611d829e9a2b17642779126979708d434781170a86184c9898f86941b485c0e2888e88b70ffc6d842358dae345450693dd022e14841aa918b0d1a08fc22d931d1e6a08d4841927d003e188c8ca4aed846e3832506cd151d0a045c50685130a3a1a3c93d918b0c4a2f2c841817b042608cc39c8956941b34548c5868d15da28340bd8ff895db0d5422d82bb2331283668a83552316116c79a931d0d1a033434786d7022e) (ReplayFast.packedGroup 6 0x3440798d950a224d640f5822f23d234346e194730b62229426784530c3642fc40e86070c122adc4e88a071322484c73b4dc390661b7c8b94c1d819200ca2d8c5ff168215aa1ddc22f06ae11a492143b9822619541dc85b1077614f468643bb8caa16c41dd833721f208bc087853b0c662c721dcc65507fe015c07b80f3027230749ac83b90a7615ba60ec025045e39b460e801d0a7a43fa1dcd3590a2242dc03e83390771365685b8d8da51601f24f5d39d13d50ee66b482a509960ee41364d698136025c19b82a5180a132a2d8c3ff00ae354c2b8856f03c616c4695d0b7241601f2676c22f04be0a8a1ddc3ff00ae089c1dd82a5097e33a632a8d52877733a41ff8827072608bc02b81e7077619540ab43bb80ae050c1dd826d013618dca5a4ce987fe015c0a8862f1aa5335e1ed834521ad32ee2eb85e30e192bee05b819115f5322e3b3865f22f5312607c83fd0cc606840ad4c2f8c0e2ae25fbc469113e21925e5c69d1a612ebe309827690f70324541487990f221ec0e74b9b8e46328c3ab823f046e45942d6807c971b1a3c34c8a830d6a2a1259dcd9523b524de49b8a530e324b3467049378fce2bc481d46d7827618ea364c7e11f4510be364842f0d62032436b89c325611b5e36b8937085d280e02b89eb8ed60ed249bc6b1019224dc7018a7c926f303c4f580c915a2280c019871919c21d845298247126e1b6436a833723c1280e06492cc93d7303c35880c9135227a450f8ad115862ab494e8a69067e4b3438c87610c5a1ba437585ef12c627ac8c88c5e93d70cfc4b180a313cf03840c7837892c706b40d583a88daf1ac4064868f25611b2656680c91da62b52217c6b101924ac436286b1019210bc7628aca885f1a3c3588bdf1d0a032453e8ad1158652ac55692cd19c21e842a1875f1a724e442f786152506205428082db066235a429b42c99c0a2b42066caad253e2b2a064c42f01921b24066896301361ffc36b82c9110d273617982f909a1258e0668962936308fc3a8496381921b244198b8d04c644740e481c517ee2e6c341864d03251b5e2c887ff01921b2459d92290d064fd4a2a45679002481a263c909056110be06486c9019a159c066842f01921b24263858310662e3466a911d166e4b5c2ee8b9b0ca2529a2c1c8350946222a295c01f003600744b144c78192129c0bc94810d0e386a217c0c90d920334131cb8d064e3352066c89b0193033413b80c882db279c540413f99b630ba064c0c90dae20cc09f816d1516098c569842f0a563cec263916f241a164c4d885831bd64c8a2c1c263027e4f92295c833019a40dc3ff8591179a46540b8911f0d5e16ec8b044c7819204fc79d852b0a5e04fc84887dd098d14ae09f816d1516032479d842f04c62b4c41986d713d61c8c8d9853b24224c8a263cba7158d10be09f8ce904c736340b686d704c645c46954263827e032436b90f71e7505b609f80c90dae05b471e8ad30a5643c20b6c13f1066032436b8f3502da3f9c6fb416d9e6a04fc41986d712de05b404c85dd0bc24abc341817b22e505b636b883312de0324403414582f2449a09fc42f0dae05b48b8909709321b5c0b6842f22e2098c06684c7027e2f34391919502e23e1a09fc4c70dae05b4217917119aa425c25884b5019a098c04c8833139a2e6c31c80d7027e19548b58605223e4ffc78983912626486209fc2630dae05b4217917119aa035c4e6916f0b1a160c41986391736131c84b84b9096a46cc0a2810f027e50548e88a0304620a9a501d31324bd27362178263098e1b5c0b6917119aa425c25c84bb096a0264064852f0a7a176473091b322421a0c8b6802124d209b40a8805d126e4c4c9fb44c78dae05b42179171212e098c06684c70b22447c5e19160898f10bc131927b098e45bc2ba92dd1795155e555853599ea2a92263c26302da14f465d442f819a098c0b6883301921b5c217852b1f4217742f085d70d062e6c31c8173022a1abc33685b7098e3e843ee835b1c224eb4123909a885f05b441986d71fce10bc29a883302da026436b826309264e948b99097019a1774789902927a62e6c081868302ba3b6c82387dd0b7a3dbc2ab89cd1f82316464549cd934a29ec54e93f726c631e48408cde8aaf2b046248854885f098c0b68833019a10bc131816d013220cc36b80cd0a6a124c84b93a50fba45cc676453582da17842499096898f20cc7d0835b0bba370a131cd8d04c50b0e4898c7684c71b5c79a8e6282db20cc06486d7223a45148cc8cd701ae098c255811d11162fd45cd863d058627ac8d9853b0aae47ec1e083c707ce131c13381cf03fe05b46518758858704745cd852f09560b0c84b42638dae45140648833223a466466b853513d646cc2a1849d212e1f7439780d7019a06a44e6914d241a45bc5d7858b0b261e1c081804703d637ac3578b33030a280c78e90c50086098c90c8d0917da289452a8e7707aa39cc1d5875d1045486651c94c914ce084c06f8759235313dc30f426380863c74599898514d62a34a2d8a2924ea295c7d8844918be3c242e58262a29b1b5c0648833223a45148cc8cd70a6a127484b87dd13d646cc4e685430e461cbc297853b24224316501875f0eca207438d871d0082185c30c803116de396406a8f031449280ea098ac0939b1c8c41986d7019a26345018aab1502)) (q (ReplayFast.packedGroup 6 0x319c01b8c3b03a21de400e801f0036012c4198c7f22e53bde5d588649a4b30ec3bc88331626447261dc01f003a006c61d91e123ea20cc58e4c3b987625844a78f3b0fce219c137801f003a006c4a0892717be21b4358847525aa4db4328864513f627bc01383d51b422bc44a68d2522024a4c7e28d0718863d4419f88a919ca3d5c77b4d25803e006c00e824f1ea2270c06f8eed12ad30ee00e801f0036012c686864d0c7625763588bdf23e9253e61d895d003a006c00f865312c247ec01382771cba181c692894f0ed233144ab4d259876194c4b0864f0ef2337c00f8c3b0c9e007400d91fb105e1de490889fb04ee397469791e10cae27bc1e8825312ba20fc3588d2509e611d4718894c92bb257461d864f0ef2007400f801b23f609dc72e9069167b34bc8f0495d98762114908864f0cae194c00d801d003e47ec025840107ee257459e82770e464b8c89586e2a4330fac90ac499077948466868c671876193c00e801f003647ec41783eb077a447424c82770dc530ee00f882f0036007461d51fb905e47ea906c82300ea3d428fdc6491875476e64589d6a39b007400f801b25aa30ec358883317be47828bac077057e45d23e4c0c9104e209423a8b15057e473403e858b0f2a328c3e49232a39b209c23a8079284146ce00f801d003621bc35888371639466641b92faa32b1c0400e801f0036253c1b98941124e00ec42a885918de0b943de909915ce17ac58586b51b3e2e2c4a58f51129a505c8c543738036007400f80270a0e216430b861f087a034448e821306e648ac7a851898b6e189a8b8c1a70d5916e61a985b8a2df2fdc5a285b0a2db037430c4cf1905e33c256dc89f15b5453667a8ab6a28b20841ed8378a24f209c41283f30b7144862db839519b6189435350ff87a60f7453e8a3b06a64fa287dc0d101ee186455650f98af21fcc3bf50f7914619946be42eb9bf6069c39487570b6e13ac175807ca1e3146c6fd8756a1af003c05a914f1f3a43162e3857ea12f29f40648a70a123189c29186aa989334bc53e4adb905e312456d92050b6e1aaa846c0770d552c4656b86b5156d277e4ef80c3162142065518a110c2d411e54e85071591304e79a8c13013245aa81dc5cd05bd40de12985330fd21d922d0c85510b216840c59192a05329cc35a8a709fff19244178bfa9fcf1ad466f4fe597ae2a1a36ec89f0db93e9e1b093109f0f4ce403e4f358c9220bc7c346dd8c9220bc36e8ec710962d743b483fb07de3b1479a8f879f4e2fca79acf351edf02640e58c1323793cd608f80230d42149a762c82f0c4e03ec061802317e64e2c31f4eab8f6a4232731c7cb162d39867ff8a7c9c7b08fc03e4e038a6214cc5744dc3969a205484e82db04e247726d3cbdf158535c636591cc9ab322745bdc86508c22c5a503c52f21f51e3e4308fe48bf73a049954529a71a4d5a276c07d175635c2023c655008d0eee41484f487734bf44db404987fe015c75582a4808f011c1ff805702ae116c07481df00920ee41dd863b0a764b521dcc049008e4732024c3b9008e015c1ff815701ee03440248e290bbe17543b5876d183a15ac27b86df28e6186c3038ab906cb2adc0afcfc515610126023845b03be015c1ff815701d20eec0af805707fe011c22d81df077630a40ab80e90bf60d9402443bb845e47a400e40498772015c1ff804702ae03a407b8049136e43541dd876b25f90eee1da90fe86cb009400f8b7b207e18fc419882f0dc600cc1b2921b24290ee6023845b03be015c1ff815701d203dc2fd8c290776093c276853b077201f411c833921f235643b68a07183a1e3c37144ed8a5213b22d4c23906c914a6023805707fe055c07480f70bf60eec29d824e89db011c31d43b98a22043e2d9856a808f0ffc02b865507721dac3b68c1d1e22043c08a81130bf614a423483bb008e14ec6d38d9b22e6309c1c78825027208e4148807d0996144427685a90ad5369e32a83b90eda307478885fb0a52043c1dd80470a761e3c2348113022a015c5038d0d0dc60cdc450940e940f026c2ea826d0ad64934288807c8f1f11a444a8cff10ca1b342d8c5bb0d4d14a629485b109db044c08783b90eda307432a85fb02fe04541ff80570f1e281c19b8323053a4934117807d008e14442c4853b09da13d2503cd0d095a14f4229835508720afc163807d008e14446d3478f8936343429e8a068b6314a432a83b90ed6044c08783ff00ae1f443c792e70b61281e36f8cfe8f1f19542fd81151e220ee43b68c1d0ed6015c012853b09da16a42b58511216e01f411c924d24fe09b22fdc3ff01e617460f18d528b534a2427a85a90ba21662276c53b022604541dc876d183a195402b8825105213b42cb856b0baa3434602849b249a1b8c2ff93e88a530ee43b58113021e19541ff80570a5216c429d856b0bce281c2fd85a91a1a13d419b872924f6370c265843d10b21e3a6fbcb0715991e3e3c78ace9b8720a43878139241e0e44109843d0e7221645644a078caa0ffc5038d5303c634aa503c3ff01e604e46ca45b1a5d6011c11791e91a1a14f42b585fb216e0e3a294c113022a043c32a83ff00ae14a409c81e30b6234346958511008e08bc8f445b1813616c4012851104da493403e45b1a5d64622294cf1107721dac29484f70eda0454089810f183a19541ff80571aa6) (q (ReplayFast.packedGroup 6 0x4784493803b0ef221bc1dc83d304a64c7c1d6824f103e35bc26283a28ef3012c8f08bdf09ce007400f801b00ea009c4a78f3b006642c402591e1124e00ec4348e5f07720f4c129824f19c2207c38d83ab115e02cc30c43b9803e007400d8d0d18ce0ee2273c01d003e006c03a8027006642c402591e1128200ec6868c670ef23d4425f840909ce1f2443581b910b609442408761137620748fb8c5f13dd216e49088d1090a1ff612985648f93012c8f0801d003e006c3bc84bf09ce250401d8d0d18ce1fec3fe88d109060ee64dd8837077112fe7a880332162007c00e801b097d1de6273804b23c200cc858801f003a006c4a0803b08ea4a944fd82530902120c2b288d089cf012c9d7407589ce01d401990b10096478440f852b8fce338203ac94f1e7600cc858804b23c2139c129856507a601d400f801d00362504493803b10464c7c82e871d0e361204468852b115d159660687fb0b961d92295c0332162253c79d825307a60eac08289ef0c964732273c01f003a006c4dd8837003e006c00e89bb006642c402591e11a1a319c97d8f51077212fe768894c8773123472b83c680eb01d402591e117be253c79d80332162012c8f0801f003a006c12788371375093e410881d19c221a498f4211976e33ea03ac04b23c2007400f801b181e2c72025c01f003a006c0648e5d0422012c303802710660ee4273882b25961cb2025c01f003a006c1088957049e44045f2801f003a006c10889570e22032472e824f2202208c01990b11e962504493803b0426085c25f80270096007c00d801d068e253403a8f51067a03244f584531ac9012e2b2804a897f396c57c86170a021cd457d885a849f007c00e801b0422255c388920d003e007400d824e8423007c00e801b042226dc127801d003e006c25f80270192397430380330c2e13dc10889b71ea201d45b4852b0f861c8c3ad87570b2a01ec120475b8f861c8c7bc4211929e3cec01990b1003a007c00d84bf004e032472e86071282249c01d8d0d18ce396c42c88550c2e064417285a716161de44a6875b042227ec1298e31081a48bc8a785c70ce91de600e801f003612fc01380c91cba00cc85888591cb6064442a82e5124e250430386170b4e31b449d88e5118a24b4397803b081215940d984db1ade14345b490370afd012e00f801d0036012c4dd875b9a1a21645fa935e8097007c00d801d129a253c79d80332162012c493803b1a1a0f4c1298e3108f211dc4198b8316c63fac3bc89610d62216422285ea897f007400f801b009634344198b8316c63fac3bc8b1312c10dce24c90e684230f241e99215137501167788822806f398c5bd4033803e007400d8033008a25346218037049e48ca022c94f1e7630ec3bc803723c2006c00f801d0066093c8808efb13f601144f783d50e022504493803b068e2bc446b8f891d71011661d8779006e478400d801f003a00cc12791011df627ec1f9826f008a011c4b08211129a11ec7049195177645cc295905f12961c1c8f183b4842300cc02389610036007c00e824f2202310c9d4837312ad00ce4a78f3b003e007400d8f5100660f3c77d89ba80673d4401b91e1003e007400d8b3d12963bec4fd84bf0eb625340198455087a32fc8c580268067007c00d801d006e47847a88b3d1df627ec25f875b129a252c83d80330a5600dc8f0886d006e478443580370d62447440587c880673d4425f907b003e006c00e803723c22cf44a78efb13f61d6c4a6894b008a319c3bb886d10d611d4358911d104e10cc01982cb05d208423adc33f2082007c00e801b128200ec5788e8d08f631d471888d716ae2b9c5f389030362232c12b841f1ace0b5c15944bf9ea23bec4fd833f0036007400f80451a1a319c4f7875b07fe10f41bb83790426034414e84bf02a13bee01b91e1003e007400d936d08ea46ca3adc01d003e006c3ad89b7225627bc1ff8f51167a252c01b91e1008a319c77d907b15e2253421991f5138d41ee01b87e723c13bee61d8779006e4784380803708ea0cfc77d91e09f1300dc3fd91e09df70e9c1d4801f003a006c4a0803b10da2d5c72480bd23591d6e4f78c3b0ef200dc8f08f51003a007c00d804b128200ec6868efb08ea21b44378b5723661ac435d89fb0c760cfc1d38e490c961d6c83080269df700dc8f08f51003e007400d894100764db44fd833f20ba3e244a6935f20f62bc423d8379016a3bea7c4d12b13de0ffc00f801d0036011463384331f120b2c8fac33905d20a7283dc01f003a006c4a6935f1acd3e2600e801f00364db44fd912b13de0ffc7a88b3d129600dc8f08c3b129e01142198f89057e166c2c5907b0e4600cca5d507b8ef2007c00e801b067e41746cf8941124e00ec42a88590f3e11243ca8f370fba41ea895c9ef07fe006c00e801f1ea22cf44a58c3b006e4784414833d104e47d49b68c4f13f644ac4a7801f003a006c4db9261085e44728fac03723c211d48b9c827003e007400d886f0d622c72895cd9f20ba44743bc801d003e006c01d86b110d621bc1888d24967b30ec3bc80371679349663780a30dd527ae00f801d003601d41a38f51175a253201bc0371a4a258468680c91cba007400f801b0096011489589ef10662d8c0138c7b0c0e3d4430c824f07e603444f583b8a257343463fc65508b500de69289611a1a) (ReplayFast.packedGroup 6 0x2ee49c480d6a6674ccc3bc80c9258d4cce3428276a64709dc3bc927b10aa1de4950cac90ef2032456b8bdf0ef2032456b86b1184646f207dd3230d064a8407d532380460264a2841bf89aa13340df897ea63b365c24985bb230d4c4621c94350595253644e894ca61b2da45315307864609aa982cd3715654bf63728cfb254629fc7f38a82a5f71b3466a4aef865a2bbc77252ef955a2ae463d8a3a871b317c30b838d14654bae52684b714694ba604c81e10d9e0cea8a3d14714754b9e539919f15794b8e3ff880100354b5e55d87a11579171e2e38a608f571eac55e52d5957a297c8cf8a72a573374c54252b196d228d2957cb69154d176e31c863f039637cc37185db0f2948064179214a3372a0c5408a2918f6295a404d201101115e62bc919aa54b091c648529f8e22334a7a8cf5115414a4e549860715214a26523860714894a065168607145d49fe9868aac9763295451f8a6f144e2ec453640cf819e0242790cf2114c1481e24e84d0a2bf33e452350a3951e0d0453449ed93da29a2617cc2f155924f641688992145065e1aa845f209a10e4062819709cd171e52c8f5b14b5167e2e382b1121224f404486bf0b3d44860d0833a97bb0d4c1e08bdd037a4402723c48d1e7d313e2dd8dfb22bd249e49383c91c6628f41ed8a23147a44845248115106e3cfc40291f923820d746278a4119f6391c19292070d62337c521927d8a7630ae32a8ae0924f28f41ed8a231c660f24493889b2242294c6e98c2b148149961ad84cb22b20b9c219515986b6456405649279446079c51e912109a6133c195912105e202b480191c924ca249c5295265a242374c520835b08b20efc5288f150fce498c5265121893212345298dd3148130ae1ad8f3e8da320d46158b230da10e361c68a2c96ef1c8c7b38b77224148363a887590e4a30fa7cac3571f293dfe1fc8f7ea32b1bac94086e88b6316c443247cb88e24652054c89f08d22fdc5f587cb01511b46368801a968744244b38b4300350bae90682eaa4c30094393935ca4871d3c28c807ca4731da465e52338e4e09021acc35706b202425cdc0f307c60e4200ac4bf0f862dcc00a81a7173503b60768090a4571f3c4d846d38da21b4a90dc0fd0721485644f8128a42320bc9e94f9586aa0d648b284eb012106760ce884f899e135418c80ac815306941fb8249109e02a2175c7230f862dcc0d3807d05ea0bac7ca520d8b5a16dc3ad46d38da6006a1b1c363012147ee4518cfaa3ef197c5d24ead8e463dc42a88ead06c6146c04840e5826a04dc05980e48b831fa42e08812a3eb320c27f8b0aa3c30d5421c51cd8f2e17743cd51c387ce22c28d9c4031ec146b62018b9c9b8710046bf4bcba65a1edc6e1485b9796216a8d1ca9d1f8a2a5a8ccd14d156146565a28864987709dc352840108b2365c44f879f0b76470c2498c3b15722abc3f38d7f194a2a4a61dc2770d4a0a346cb879f18761a9444f84011afe20bc54a8b9d1b0233346204c3b84ee1a94146889f1b2e16ec22c91c3092610048ca86b51afe20bc61d8d811df5465614682770d4a227c6cb85bb08b2470c23a8493080221bc6bf882f1876360456548718d6a21c28c3d1a1113e52728afd15f086945ce4138e1b22bf50040cd807c81df03bc048512b867e531a75cc6bb1d7144765568aa315422f5486c473f8cae2114324882f21961d2c39f5107a392134a880d44503d1414e3038e5b0c2e3c6c06e80d520a542c61639436a0f7127424d801a91071484441505f8ea21d3c11f852300f93fae51d87e114693e2617b82429ef3215456b4f518d6a2a8a79dca950d6a2a7a77dcacb15761ad45584ef19b262662735c827071d397624884329caf124400d47db80f201dc23380f3245a1f6a6d9c29109a9359651d83d514f92b7e0e68ade9a8f227c5df4093956234e455940918122024a04ac3f31c3e42dc7c34093812a024c00d4d0d904e20a406488950b32383c4434c67a34212442684c3b8e5e2ae43038a9f198a2b2a5f2c09f0c852ece4508af5099d2cf617380ac963b0f8c79f4a03843a00340388377032239aa4fdc3f9140527be06489ef0f2e1e548af807b22a527be06487c50f8e454c8af879c93d71b8436f801a862321ac188886e93771da483449b78ed630224bdc82d1646225c882801b0da2441a4b0c49310c5255e41683a3177d25365bd894b8d3e2eaa428c3f7114621424a0c7230f861d3c2db8bb2924f20d444449218956006a42dc69f17d51f261fb8b9c871b141c515413f913e0e3409f87798d1e09da1c6c45f10ca16ec25f835500420e345f5807d1fb603148c3438d80ee06941c6413f88be21942dd84bf06aa25ec1768b1900fa04fc0d282010719139e1aa845f23463eaa262ce29296912fe1aa845f10ca2dcc5d587cf0336336c11b8d46877329dc7ad8a74874722441fb8bf708d24ca41dc83a3138619943b943b988d22fdc1fb8891105a2e641d6cbab0e923dfa1d1c3a3099e39440d08e168747127424d897f09aa0bcc0564263905e22648829109129e12743708e5080eb1b34131404b88de219201dca970f422a62019cdb31549009e3d78854803f0dec1bb819105ca40f200ecf4d0c2d006e02591e1006642c44a78f3b003e007400d8027129a12fc74891991375009e273801d003e006c03a8027129e3cec01990b10096))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x328c82f50798c8e455a807c7df20d93ff63288efe9e3f151430b48cd912223326f5c5f715813476750915a9797019c5e545c18e22170257dc02d15f52f8e06493fc973703c48944a0d838e283258ed3231839201638c90f886bb0d745f1456186a62e6a1afcd1d06c503fe1a98b1c81e30d7407f409181e202420b7c16f012105d60ba80908237046c04840e781ce0242075c0eb012103a6074809082f705ec04840c7818e0242065c0cb01210316062809081ff0d7c04840b181620242011c02301fd060e011818282ff008c0bf4021804205fa08fc021023d12ae1a988371bd612ac1e088050ac234d2725ca511a9e2a72255c4ab180937ae04d8cdd21c60d4ca378bf499bb0d4c41b8b1d022a435425584a923ce37ac1338e4b012127be29e86550c75275e3a5856a933f17f429e856892df181c78d46db99461b6c34d86db0f86328c3cf896f1582267c6ea85212985267e5608647298525be3e18ca30e461f74a268833196e267c3588af7093225bc24e89d70c72190c325860493af00143e2872322a627bc106879c933f2b044cf8dd50a424ec24cfcac10c8e4ec236dc6db0f86001435246db8f862ea45698ca30db6226c94287c3289a2b5c0028ca303ca2aac55b8a1b13ca26940c2879f08ea267c51c8bdf0d7e1af44098815065638945738cdd16160cbc16d82dd14a2275c53383db20f1275e1f989d699bb181c2d18616933f11d43e1944d15ae001465181e50dca2aac55b8a1b13ca26940c2879f19ba2a745ef86bf0d7a20541958e251e3e37ec16d82dd133e132c1fa92c499bb1f0c56b865108ea328c0f287c519ba4b7c43586b122e649da66ec651106e337408a8bdb2382015c95946db83ca3ff4a26928508ea1e7c40a832b0db53ff67dc91092851259e44d86d192ce1b425d4d211032a1da45d480050f8610146818ffc8e8f1d1c55c49bd937a28ea7feca67156e2aac63d8a388e9b2c443a64cd186c615424fad4c91555274e2008db883bb29746e98a82832b07743e1826317521f1c65187c51a064acc1f5848d130646840ca915909951d1e3a38aae937b28ac5188cd119bd21160688e5a90771f0c131879f1ef1200e3098c328f1b1d9c5e441dd83ba098c3e18d0325091d1e4dc8a9283bb1f0c00292110d4a2f2440189d3242211d41318ba9000a1f1c65187c50f861c8c3a3883b234207740f291c5276d07768d08845276e06540ee843527be0d8c162878d129e14fc1dd4845815a400c18a809b012e10cc3ce86e30c0a2c9a41dc47513ea45c441d81e5109e4edc42280ad01364484358934b17be26f2401c9d300ba11d41318ba9000a1f1c65187c50f861e7c0f184032366200c4fa819f099e0cac0d18ffd201e4a8a4fac8a3107733ec97e8a849007100c8d084cb109e02b418a883b107e10dc40191c693a7194c23a8263175220bc3b387c30f3e1c8c4e98847097a27d46db8551297e0d8a908d21123ef1d9c8fb521199461a6c13187c30f3e2154a269230a297329452f4e2b9c5618e289bc899105a4414443888b0ffe12744a7512591320e725d4c263175134fe69f8de901212ea6391921117513e4e52486b5148d334651886b5145d2ea63e1879f0e464494668431989aa0c642674005800a1c8c84a8d031751368e28a937c975303243e1829b269527d642a92b2937b2a3c5568a3b14a63e4c534400581921f0c6d1829b0f8e328c3e28ba9231606143cf89f5000a29a45338a5f137a295a002c85515ae27945608a8d155651347bb8641102628e41a083db000a40c421f8e2093eb340c4fa50138656403a4fac839114a1e7c56b944d25662054436832b07fe11d40cf49bd937a25f44fa8ec997be1ae47bb8eb897532ea43e1829b04ee4c945694bcd906e50b20b8c17101210a6e14d8ba904ed0a6e6d18d0305352ea63e3918a85370a6c3e18ba919461f1c3e28ac115a62f348c58aaa979b27940648ad714ce26943588185179a3b2453d83cf20260cfc37586e912c617bc71082e12256028a764c17313052f363588173179a260c53d4bcd93ca032456b8185067e0f3c81890130dd61ba44b185ef01452ea665181730f8a2ea48d090b09753328c0b98ba906c61f1c3e19313012237ec0d291368537328c0b987c722961e343418ca302e61f147648355286a0a6c5e6801aa2971c8c8a593b8a6271644341819b02f601f42c0809086c70d841b144e7834a2c6434780f105d2139a981c6b51f394bc624684592582219275fc46910ca069475f8bab05ee266c2dd87d922fe1a9a960c5bb099e13340d082f300f94a662dd886490e7120446b8872a36f209441483c3041600a218cc31923a545e607b83f5236e45e458c4e53905e394a924c103213d33c602e89db93b633c276fc0f72605262e7008dc513161e52653c6ab0b5a16ec3ca93f10bb531760ff826888c32b6c2308b1895b71a8c5f549db87fa195c56d870918b9275e23384ca85a724a449888dd142a2c0c03482d30d6e183c7af40c38ef203249608277109a478c313877901921a144eb8db9194e3b7c06180d725323b1424a91f9048e4c4c92440c3891a22c406189da9dbf4bc43f3827723c6462c16887792666284c4ce8acf1d3a29dc531885910da2154762844b090612043dc8121227622dc35c88f31dbd4cce3bc8c592591329e13b884d23164ccc232823f194e) (ReplayFast.packedGroup 6 0x45bc5fb8b5d1d6926764ce87dd259a3b06466806d093627aa75acb191bf60bcc0df4bdd8fbe2b1224bc35317ba4bcc24b9100967f196c802499da59a032459f89d51d6a1f743ef87eb0fd24b344ee899d14262acc259893d1bc601d466f8e770d6e285275ac7df153131067178b558e82189a59fc9d50fbe1d9c67a8ac493ab1f7c56749bd8d1a508a300cf730c011b3e745855f26562bc443f46cb9bea2bc47f24037913a00da2acc64f105e156431f86cf280d16fe5398ac3082e2bc20a7c649029e2a8462c86cb1565053e32486530c9e053c2df89bd09ee17dc69780cd0de2216442a81d107d610f43cf92a70e461d5c3a7883f063116fe54f9293137a316467a85be937b30f488e46cb8cae193c32989bd029e291c54985f71dca053c32b864f0ca626f454985f70de2075c42991990e4627445238f1d09ee140c3658a5d1a36317c1eb8eb516aa01d2365c7230e7e520a2dfc6b50ce6436466f8f4d09b616fc2868b3f0afd053e3278649029e193c42a87a3157a1ecc62087231492195c518864915461b2c52f8b2f1a360f5c7df80748d97192432788550f462af43d98c410e461ee43dd879f13aa26545058ac30cae20bc1a983e521c6346c03a86cb0052432c08d823f0e7e1d3c28c8f4310da01f40c28e7e8d971f9c561414f829e2aba2f8c65d022a3fb4760903f0d96006a178c49907d2079c59b84cf05e202b480185f0a5e711a4878c319071d2f4632487671d8927f61c9823f17a2189c1c8851b06b10e4e1c989fd072d174e409881b05b60c146e745b58a421d9c32f85730ade174c2da49fd905243c41ac446f963211bc4fe4b97a3aa2e5c6a74e2f8e4e38ba4fec6a316322eac11f89fd072a47f641483591827146c3ab49fd963208fc3518bab0c4a1d5c4fe8e2e8bd31acc2f486e89413228c5828a0918261a5c8fe4c13905e193c97a8ec6941320bc327884b1d8e28249798c129413193c5044c13960a304c3278dbd160a3b128fec64f105e156431f86cf1ca345aca0385270c4d32ee1aa882f0aa1022e56b8acb019a022a4bdc35d013d225e176843686771b3467f91fd067512ce366897b112e20b4327884b110e394488184b319751fd63f587f4a6cf05fc1b1535f8d9a221a175c01505d54d7651780df15414d5e38f8626a69f20cc4f594252012006a9a6c53d0ae13fb641b86cf1fd94d2e2db90269fc70f8c7f143f18c920fc41f28ec4a67f192c31c533d87aa4cee12c8e30a66b05e457953338db21b5400d472186921c82991c495092e006a06dc35301b5477e41b91df01fd4c4e369888ca46748cc0e18020a4674de40e1817e9cf7209473d4e3b83c2481a606c11b0c791cf66368eab044a1cf23fdcc0d0ff638ea8fbc507103a1cec62b8223044a087473988bb18da169430f855501be01427f9cff303b5471e3288ae0a3370f3c19f905c9f4b1fec5ca4f61a0f627ac4454bc78cb62f1a796cded01213a3e58f881f19c101d67478f2d04ee01d41fb919a80eb01d46738fa49d1f01d47d287671d1e3d845424fa594fe3cb454082771506181c03a882f238e2a144518dbd0c9e04a476a8a57073a290451483d701be2ccc0278eb302662da410981031512489c31f863d032a3e943ab51c7905e3cb454082771506181c03a8fe7151e22641318a890e3234dc54691c70252255c1f58a5719a629aa8e3cf2d1a6e2a3413b8a831fce2a3c44c80751ec226ec4ab919a9e5b01d4796801907d62a148fb8649224a2a3c3f391c6a3ef3cb41f58d9ca38b03c4415460182363cd22dac5210b6a1804604875900f648ca796cf2d1b7a192403a8f2d07ee476c53f8a850bee4ca45478d9d238a43645414f2da62601d4991933323ee3cb2999d335150a4c4c5209333145229fc2fb86491d8a4ce627b8ee4a66b4c4c5208a6b14ae4ccc1e5825300ea196c451831324914cce03a8f61150a20bc50c5323913242e403a8313262629045358a570796094c32492499d8a492479a431399160c4a989c40100ea1da46cec6491b3947d62dc939d1cda38be392809080eb38bc8fa93d700e94bf679a86269c5f2a1c52091f5105a01d444c92fd14fe197c7178bff151a295c96589b515114bf603a91f51132150c962c7731d8d49b64178e6ea3eb49b454691f50ef22a0a8fad26d151a47d4542869900e947d66978a8e80eb09dc541807515024b1453588310c0e2a1c1f591f5198a29fa8fac65323e94b1613b8a8300ea2a3c5438a81235a36f41cc86070e2248c65998822a35b34bc5424075a46201d454686531c5f22644168bff1afa38ba03ad23104ee01d4131882d22de466c335c66b235948c6543923114fd01d60508074a4632a0466687a104c62a228facb9d1d153d867b0827723ea3eec54751f59a5e2a0a7b0c4032172198c54787e71ec2471e8e28d271505471641780c301ae2ea4391867d18c34bdca4648938cc621323aec81f0eba0eaa440c21d1d9a3f2203ac89300ea220259bc1e707d2134a440c9c311261b4c63091b919aa2a1c04c8a89166e220431c864d0c8a29fc7ad8a8098c3224c3698c6090f71ae4359887b151d47062fb8ca5103641c41828a14813f43547fe8261013d46ce0c88618a2e712641f384cca2e341549d1515b8d763fcc37551598d763af2894c34501b20dea766c81d10423b32890c7e50e721cdc10e91f4a1f3)) (q (ReplayFast.packedGroup 6 0x14ec087412d985a2b2c56b8f79254e1eec3dc8ad51586287c4d489e9155a04b40d6835f183a2ae46178edb1cb61adc30b8191118a2c2c49687f509bd0d7e1b38aad0e461e7c50f89a913d21d3c3a88fd909ee147c28a8237047e294c30b861f06b243fc03e881d104230bc3048859105603440c28171232620dc63680cf242629f4081824d075506b656b8acb0f3e1ac45618aad0a861c8c3dd87a30f72287c4d489e914d221749258d091b3e28ec63688c51e62239449d892d0de246644068c1d06be137c3a7861f1932145406881eb02f602ac067412d95862b547bc8aad15ae4a9c6168acb0e461eec3dc8a1f135227a437486eb101a07440d68a69076228eca3f9195118a24b426f86170c3e2084091812d1f62425453e44df8a86137c89743b19ef22b5c9538c2d15961c8c3cf88a5008e0fd41d884f70eae0c6421e8eda87632ab430b861f0caa30bc06881551b46474405541ad95862ab4375854315961c8c50f89a906ce492c6cf885d0762390c0d68c792471492e06f86191b3e52e28cccaad157230bc72d86b30366185c26d857e9e6322dc0d78f30985b2b545618a9f0bee22947bc8ad7254e466427b85550a9a2b2c3dd87a30f721e7c50f89a913d23b6c66f86f10b9606bc0c78c6d118a22dc49d8a1511f223cc0ec804f0256294c30f8aad185a2ae412a85310452376c581857f19ae19e40b28ddca473421453e4c2d8e4630b4a46519995ae1eec3dc879f15862b5454f85f715961c8c56b8a1f1352337c37881d1035e216421e818f118a22dc49688f303b248e45568a1f135227a43a7875704264664529804f1c32154c2e58aeea4732b2c4d486130a1e1d3c3ab804f14a6466614a8db28faf1d3c37f87d6a2df1c5c876c34d1045436647d82288b9317246b54b2990520cf4594503d916e231447588af09b606ca7a9c22307b240f404782dd1c0e521276dc85915ad3ace0c78191026d399e07586269ca700943958d9099930bd40d1807c962703c466449f39f8a2ada054cdbd0fc6022c13b80a917be21467618efb1f8a2c42054c469113e02a4418c7cb0b611f8e87682770fc620c44f98aab156e339c30383eb10a127ce3f1866b114620c40458ce707d6375c76d87e710d627cc557860725cd27ce35a89ed98b22aca428ca6729362b3a418c27710621c8c3b383f71cda06543a8874f047e147c28a8f95216e2c4c03e48318ece2ea43918830907717fc28f857290631d443a789cb0a3e14546c847e3913e19ae3b38bbc8c031c8c72087c325ee1d3c20a851f0a2a026c3f18d9081172144300808b138a09dc04588510c02125c4e28aad0e461d9c335874f09ee30bc30b466b8c0220ec24b46018c02125c33591b115ad19ae4f9924a8c032b2c4f98a69155a09dc617885119ea2b5c30088310cd627b2300c7110c0139461b1882a93e721445658653105e1f2443f49db89ee3d9a4b9c0f713f92146428897323de2b5a4b9c05d10a225cc55689db2496022c02e885112e62ab44ed92a310a62ab432b882f092e48443918cd10a3637545f18ca692e7022c4f9861312e538b649d857f229d30965be8ab893e747bc428ca9f10a22ab44f98779113e125c55c82eb16fa2b2a589c0ed248d27ce428808b12e709dc352485190a246f40458ac316262a7a428ca3b153e14bc529804f0116399c561478d89ee3092334c649105e46f431f81cb1ca118066698a7c87e3389c405408b9146022c56586690cb6125c3c68a53105e2c1442583c907e229f41298dbd249229a21f8c65b105e212c1f8851b0c0119a632789f301162b2c327882f10960f2424b883b0f1a2a7c55686691476294c027885115ae1c8c53e8dbd14d20cfc06f89731d6604cc03a82130206334471687568cd319a47294851913a311c175408b892e022c0508ad681171cbc429878d0ee6022c925865b10a11e363c68dbd14d136e60e280208f1b36e47a98ad706ce1e349254f53806e125a6dccdb915ae028424b4db980ea294c1b391fb289e402c5654d918f2e1e6c2ee859499173f14525449f8866128424f801a970f228c09449c599163d4c6c84497905e2e1c24b8aad167e27125c3cdb9170e2b5c24b8aad138a196c451882f109610049254b87892e2e1a6dcc497155a271432d8ad10032228c53e8e690ed2525a619c3fb1b71271624b8aad170e27146198d91153e2b4456b87a3158626746524d91a3b60fdc20080590b69318e3d18ca4938b2b4424b8b8715ae1e8c561899d138a125c5568c330ece322c4494c33892e2b445c38ad718c62b2a0a6c7670a4236740a68fa8970f2ab456886dd14a630cc94693828fef227c1fb8469037d125e56884970fee4c5c3098c2f105e227c5df8b871b211fde5688c5921b1125e309827715a245bc3fb8acb0f42184c617885515ae466424b8a7d1b223a5409f8074a3331fdc3b694aa892f20c456587130f42315c54f919914d20f9444f866b092d46665298cf915951fde3098767258e09dc617919914d2227c3fb51998ece09dc61792c715a204fc03a8e9514fa20bc3b4873f0f9145be30992bf21b230bc6de8f491b214366064877915ad3efe04883909127100c4494ec18c924d2c313499d8fba4b344ce8ec113a926763ef92cd133a1f7449e882d283221625aec8eb02ce19e2416c3f720d10e8e416889109661de41d183fb2472) (ReplayFast.packedGroup 6 0xe3c93b8de104850bc60f3804707ea22849794083808e3c441fa808306be0bc45288c27071e034411989c7008e0d72178c2f1008e33d452543af81923f14529435f81060fd41c880e901e6011c17880831e220fd41c782131ada090c7c4807b14961c4439c89a30f42293458080a10d4d0d761ae8a4485e3011c0418f11148a0fd441c838f072208dc06880f301d20bc460e835da5121862178c5150e4a1d3c2d78ca3149a3e146004083808e01fe2348c6b14a1010e8b586050729010611f835f0ead00fe44d82f0800f43ec4f48833000e010401f804318021d8c3b289dd103e1f745a18889138211d41d7400b9066114c1aa84f3247627aa004c83707da0d72003c0a5000e010401f8965008643ec7508765180227a4387881d103e1f744ee80c9112a27444f2885510b21e7c3dc87950aea19e4339818b0d62464c929840d1c6d001e05290fb13d203244e8889513ca020c005800900fe001c4b28d0910aa3d5c62c8d9f1d421ee44d688b7103a2d726cec3f71b3944be797823b163143fe8619156a1f7010402193a0a1871c9c3928e66a16b0d24a4c50b3881a21ba7fbcacd1d2a2a2a7f0c6511e8d3f6616382bf02ea05ac2c4807c848b25ac12287969ef31ecc55d4f31912a2222792c6470a42375278ec89b067530863b5823d071e20a4610835896f738bc3aa4a1f88b2209c50dcc4f10c9284e3b5917a941f05bc03e4a0b904e22846278b7a8fa70f843b591f4814f08f46c040a594163c9450f80a5014e1f4c50789c31436206c3d1833314251f4e05280a70fa6206c50d87a10142284a787d0b301e13b6e3b585b89cd3430c11c916692f720dc4bd4e1186b6465a6c0c35308d249526b7c83506a642d2505cf1d1415326e41786490f9131c64e287e2986b037c61a47d3814a029c3e94c2d961e48ca612ce41084e48ac3e1874f25ee180458c92ba97f7144c31349b19c4a0cc224bc723136106ae1a98fe0826f04cc0d5813687070fcc5dc408b8116125c87b8382892f0e0c451849701161da41c1864f1cd1125e5658711092e2fec5568a9f0706315c05087b315ad2fee1c188a30706196c045882f108e1da45044803867201f21c1c82f100620bc1c18bfb0115200e1c1808b0ed22b2c67a8401173a2b5a1c1c8030ca6195c54f8aad011620bc1c192150ef230945654383905e016c045840115ae331c3b483831b0229a41dad2db07690e0e4298769080a0e0c9774b238e46346a574c89b220a2ba2199c6cd11360ccc5914ae991362ba2591c89b10662ba68848b23003527864f089a115d12c8627485e4923720d45a1487f8bee143a42ec72316251f4e3d9881a8f23137478746ad914231a2310c07b00ee1ab22f7c35321aa31c479f45d39e06185c9a28ff489ff462c7fb8fdf1f6e2fca26fc513211e189a228cde90121107627b8c9a8707032413b812c86d729f41e98a5286bf189431089fc869734c464d839484eb0daca29427182f22c8205cc7110171086e41b8b6283a7110420e40b98e5e04b44298ac30e721cdc10984f70172074c2f385f70bde2a7c10d8a6908d209c451d81d70dd61ac41a5864704e90d2e096885308d209c40c2872f06964c841f98e10869714bc29d8359071e0fcc1ef8df484eb366c1c783f300b21dc42b9427187ea0e5c1c78e6b01ee43ec1a98359185e4df429d8655085e18e210dca9f09ee084c56a8ac3143e26a44f48223043a294c10d86130a0233bc30c8f03190630bc45e805504e228ec02b822084e3075c1af421b94a62a7c27b8ac3143e27a455682730cde191c3138b190d42034419c821b1476075ca3f83db0d6e04dc02a86150fa5086e10d80570a5e250a0e9c81310360c1403187390426287c4d489e90de21ba40eb81d320e228ec0448ae712220cc480b821714d211a41fa839701ee43ec76b8aac81732b5439c82130e6e2b0c50f89a913d202e4033859b09fe168c7708f4d0de2206c83881af060a028c468808912220cc480b821707ba09c453488af24ae29f41a581ad820a0eaa05ccad50e6e1ce4109812d1586287c4d489e90172088c10e822514a6174c63688c50bee22fc02a81ad155a09d4739838286bf0f6c09b42218caa30742b941ad8bee2a7c4d48a1f118a24b427b86130a161364a1e80d1035a28ec10d83391631086e1ff80570f220a720d6c3db135227a409b81d5035902e656a873904261cdc397812d158629a4234821b076202e426b84d906b20e3c1f98df48173084c23483b114fa184c50f89a913d20d7c1e483f307ea294c51d8221017223141a58105125a0eac285827119410d7e1098469076229f43098a1f135227a41cb80d101ee0d7c51d88c5125a142c2fb85d3017204148ea43b186a649521afc2d11631086e0968a6908d21ce410987371586287c4d489e9155a14041af82d505c20b6c10d82211036294c2f783f326d62ee41c78a7d151e0cf4830923508310d7e39b8aad0a0229a423487390426214c5618a1f135227a463688c511922c2c48d845106be208c3058e73017207bc52985d307e64dac2f78bb914fa2a3c917841886bf26a44f4833d1ade0e3c1ef8a7c825b21fc09641ad8c2a3882096cad715963de49538c2d025a1c8c3cf8c09183a14843ab89b715ae191c6ea86ab00f616b40d68237021d06b642e8ef90481043e32392050c4e375402c809100fa))) (q (q (ReplayFast.packedGroup 6 0x14f400d848f286a362c160817a8283077c06480930caa3c441fa8839114a08846cd9117028214f40a482270035050632a863b183a05042b8414987ea024c0ef88390192020c0a482210caa366c0e88f110a7614f460e801b05fa0b248e88391015642dc31e851f104a528a164c0a5000e20e40968bdf28e63b0c74586cf0d760d1c23d944d10aa32345f68b8b05b23cda110c6b1012620e40648bdf025905260648839114a04b4788865507ea052409c8c1d04421ac499984c50a5e14ec1ac80e91cda34cc7f2822788a648ea110cc1d0caa18ec88b853b044203a4736911281271954041804707ea20e4234809301920b240ef8227029204e460e82f11b3627bc31d838f003614bc75f842718ba12ec2648d6d1b1615a2178c655098a14ec3188de101d1089e2348853072e089c61384271bc20d646cd8d6d1f122c0421742c98caa0fd441c82f1184e366c34a82c885e320e407982c908d20fd432a8d9b071e011c2138d6d0096032441c89c710be0bbc11984cb01d211d429d8b010c76307409d856f09ee104494142c988d2214c1fa842f2666266c17889c70cfa0cd496784ca8127011c78889ad01060b2404984690caa011c1fa8839184e0e3c0a481390d9614f44f78e290baa15ac3a587708d97024c1fa8c27027211a41c781df03c6011c78889ad0caa020c371801b0c7616c4297853b0976132462e80e9046e08047d5856986521f74365409381260fd4023885f0095024e0238f11135a11a404183f510720b24613838f01e61a9c03d85b30b6e16b449b82051b52024c5248abd082e496a102c20501d21c9412140938426011c41c8da90ad214bc29d80e9046e37d45ef86b5012515a632a85690ee208dc27a80e8926f195429e85690ad604ec4f78771046e418c70780e885931954414882706aa0d5c1ac8d9b0a761ac431f81130dc6384c49b82c8809711a442784d5009526b623483f513c9268e0748390862b0c5459e4705800e0c4464e8d248b4318648228aa0875f00948b2435f91420eba0d8c419083e062c0d842f1891e362c18a84ca8107020c1af86c506be032404182f10106199c6cd435f94e21c1405280830cce0d7c53d8859087a268c537860713020d9c35889dd0ce619d453e90b30b411c1600380a514e2020c333835f14f60fd442c843d134629bc42a81e71302011c1b386210e0a3d1c53e87b92356464c0c88e5a8e0b1c1442749a393464942041c00714e60d7c53d89810a86216421e89ad067a0d541ac87d714d6135c53784470106181c538865513a2366a4d6c3f506be29ec41c925114de31646188a7714e221543d98a75183a27a21d7c469008e0fd40f389ac86bf11a41fa835f14e20ebc613925101a2396c53743af86be011c3eb8a07075e29ca503ca710fae29bc303833d0142270c5c243af94e229bc303835514d611a41fa81210dca0ebc53e89e5912a16c443281e309a90ebe00386e514e240a43208c6f0dd60c447af80a286bf011c51f80c90d1229f453983af06aa1f5c535835f14dd0ebe2348bfa80ff195403f83d313ca0ebc0238b5d140e2e4453880c907ea20e45fd88a521e12fee1fa8c27071e03cc109842714ea35b469c8a7713362c044e3823301d12e4603f83d3075e494453783f51861281e1d783f500fe0f4c5fd8a7b184e03445ae925114de281c72d8a70940f01fc1e983af16ba0fd45fd8a7b071e084c6138149019229f46d1842714ea2f5c5038b909b4720e460e4bfb80fe0f4c1d78b5d24a229bc1fa8839186229c460e8bfa9863439472d4bfb80fe0f4c1d78c5914ee0fd467a8a7513d339b44f44b5d80fe0f4c2348b4398d629ea178c687216e0bc4288855e93cb01fc1e983af05e227942af807f07a60ebc1788a7b18d614461fa838f072208fc11b80e927d21c94288853b0b5a13d24f4c3911b4603a24f2c07f07a60ebc33382f114f6079c02383f50192226c4ee8f470bfe42dc92885ae93bb226c1fa81e70da6126c4b2cc6b099d0ebe003807f07a61f5c537804706b2135c1aa924f067a26042a183af12ca29cc041860714e219546cd8b8b13a303243588e6514f925960238355249e0ebc03f83d30cce214c4b290110abd259600380a512ca079c1ac88291302011c1fa88390a2a1d5c3a783850632307444d8a71235629f24b2cdfb03ce011c1fa84d5113629f44b289c1245229c24e0c007014a26048d5496587ea011c0f384d511360bcc2658475082229f21d7c07f07a61f5c537804707ea29ec23483af14e6079c4e047d786b219844b243af8dca01fc1e98a7b008e0d549278613075e29f41afc0a5000e1904372835909ae0cf44c0854310723ddc63788b912721f5c1af8c1d20522f7a3ebc0a51046182c29b939486bf0d5441487110e3229d46128a7680ff195403f4083814a185c81287d680ff0294023808300fe0d6426b8355148228fc4bc8543134629141af8a5301924a241d78a510c2e33d43ebcb8b1eb2341ca5943af81920fd423488950b6230c40f1831886bf011c1d7407f808e01fc33389a3008e28fc0f383f506be1f5c4e0c8a1135b219426ac4d505e6213a4d1c35912cb03dc5fd47d7808e199c0f383f5075e294c44d85af8c42213a1d7c355148234cc3588d9a86bf0d6402388390d1229441d7868706bd0ebe1d78a4a86bf14544148c1d0e9e00143eb435d904a) (ReplayFast.packedGroup 6 0xc2c2da814d00b13ac607883c69d570c045c24ea78ed63c945d5912e9d4303dc58c88611cb13a6636f94249cff1c9408691b69cef01ec8464c618e4600146304e738e4643e2738c6a1204d1fde3fb82f3163139961a98fe29cb30fe4905441b95ce106a0a6c14d0b69392648986ce9c8703dc1fc823d07250a4e29085bb0b660a4c79749fd81ee0f8c32589fc9c7b38f492b49218952248271bc7750eb138ce1238d6e986f03e47178c3700f938a639192f70ead0c3e363830e9c4321943508af49c1f148439189b70eb5072e0e586049c0f1cac3cd4c1d86aa0d4c96f49ff94ba3eac54149078fce41c443548978fce389440a4843933a3c02173c7250e4e03a214fc09b07ce4c8c483417786b605dc00d421f843e11244bb429b845e0e0a0bbc4a1263103ee14d802502f2025c24888972632209c36c817701f606f43214147a83a0a7a0a2cacd14c60f3c53b40fb89224cd40a281790db21a349ef896b23160b9c44b868f01321a0c4ff84550536009404b931906b60cf40e78c670996040c1e4813d01f6191c421805b080e3074150824701060eac53d413d828e04f43134897892205e4346918b057e4f7a14dc17923160d8c2488fde828b05e414d8145112e0d8c9de4dfd857e462a44bc51b0e4a0a6c8c58c1d0dfd0a6e8c5882f02f20a6c28d836319a237f47ef429b905e437c0bc84911fbe20a41aa86ff0ed2158c3ab82f9112d05160e6918b1c0e05140bc918b0392478c6fe851b05360d8ca4480ce9c0f07348c58625028b307404c86ff29521c940a24e03858e511a6f0c33510450b3e7198a4f059e29e26eec2371f79287e44a8493143d376e74c876905d5373e3508b1915ea3ac26d1d37300e9362e37a851097f7141c5a7873705c62fea6b3c6c70a21278619591a10999001e00390b4814b02944f045d3800e02942e94d3b814a390a2e4c0a5000e1722692c007014a40f268ec0a5000e3d4a677c007014a47da39ec0a50e791bce00380a50de51fd600380a50fe90b4e00380a505a5331e00380a52381327e00380a51d9115e605280070af12bbe052800715dd32660528007224125b600380a512d9320e052800722e1167e00380a50b3d2f2e0528bca98db02947554101800e02940804a03814a280a62ec0072329314e00380a51d71314600380a51c0530c600380a520a52bee00380a515f530be00380a51fe9007e052801e9843029400392d897f702948ee4bed814a4d4a5e1c0a51a392e460038e58970b02946e74b6d814a52125b0c00724252d76052800721b52cf6052800719dd122e00380a509150c1e0528007060d2c2e0528ddc82d302940038168960702940038c9895d70294003922e95cf001c0528e70942b001c7034a07800e02948ff444d800e029422649e9814a001c8d549e5814a464a4eec0a5232127460038dda8bd7001c2f54187814a001c0c34969800e25a2046c0a5000e02324e3c0a51f6926b60528e76934702947e3499f800e3b5a49bc0071ce5248e0528f2a8fcb001c3f248d1800e3bba464c007014a3c22463c0a5000e3c32462c007014a3c9a45cc0a5000e39fa45bc007014a3cda051c007014509ee00380a504f522ce0038e20915f001c73248a7800e02947244013800e004a424c007116520c60038c828efb001c0528ea68ee3001c45746f5800e2c0a367c007014a2b9a365c007014a2342363c0a5000e2852318c007014a22e2310c007014a231a044c007014a02222e7c0a5116d16be05288c880d30294034456f814a23122b4c0a5161514460528c6c8993029469d44c5800e229a217c007014a248a213c007014a314a206c0a515d50d7e2298e5c86a3001c1a8435d9df216b47294335a6b62a2a178c8491096194c3b940b981722b2a160c7e719c5089e0648469112a20c2110ca6f15023d44699414987e63082049c86b012640a45788a84812721ac693902915e22a0a03fc3f50126079c32a8047107201fc3628c1d0d0e366c85b82f102922db41c8838f02761b1c18c407f87ea024c1af81e71e221954023883900fe114c1aa840d1136188437b82f106ba1dc46638bc30442389c05684cb08ea1244436801b0fba267c62887948107377c42a407f81260d7c32a808300fe011c0908335216e0b0437a82f1081a226c6638e8b044e3304746440d86be079c788804707ea16ba178c6551b361442160c0831e22024c1af81e716c20cd485b8655008e0fd4178840d0d62366c31082c085e32164178440d97be294c55c8a8f185e19d41a3840d263d0cd603f80831e22024c1af81e70bfe2d84178807b1072195402383f5024216dc42c843d109e46346cd85110ee251dc11342f1951a3b6456b42d786b2268a138c1df02260552110d2dd24bd0506919863e812705040498f110d49050632a81410442366a0a0c14101263c4413842c1a37e01f2138d11f27d105260648655010601fc02383f5024220e4297853b183a0d641648e6d044e09c40a441418282024c41c80c90caa020c03f804707ea048403d88a50442213c22982c10a5e14ec11382c9183a39b2164c0e901560552160c0790b5a4bb2113c0a5000e37d4113834715e234cc23d80bd20ba173c0068e48844f2a1c64f8a40817b0294003834715e234cc23d8e8d205a41742e78e49011202f405d89091046359c20f82d70ef905261aa84530a76)) (q (ReplayFast.packedGroup 6 0x604593851b09d213ac570879b25ee1dbc0a34b278156364406782b9104e006c709863c96371c8c394872b1ce2399a4a1c68f0d5a2c6c1ff805715fe266c15e89430e5203ac055815692871a8415e828912863ea40ab85130155250e075853b12852c6e96586ad19f52bfe07a85d093e71c8c3e18e410e9e148c28d868f1b220ba458c49878d422c64347919d23023e9a15ec6a116321a3c15e8e5292b30f6459645d187fe174241fc24726c1070e4e8882282b306ec0e181588ef71e8480742d38fbe37fc8368ee1102a0b4c74d419580ba25620afc1dd04c6057c5238195156207744c38ab70ef620fa3fbc865168a16c23bdc4b317ee1fdc3bd4987832a101667a8ab080170fdc44c800a86cb1c444c341dd86ca057c04581dd080a36f4557484d905e0fac458848d185a10921b2c365080a2abc0af8a47032a2ac409f8037107f29744da8ab2880b022c0ca8ab1080a27ca2bcc7ed0d9d10162bc8aa10dca20bc44f840500ea20fc3248bfe907f1b940af8cfa8af30d9430986e502be15e43bdc89f07ee11a402581a10b6115e6045836502be1b940ee84059072227c58d43fb9eb62a4a1e5c8bf0d95057e0af8aa1079610045e043cb8796227c55b43cb832a2ac47e288990115057e1e58ab702be28bc0ca8ab1105e1ecc666877b15250f2e44f815f15fe28ba1b2c08b032a0d920afc82f079629741fd815f156e10147528aae880b0f2c52e815f156e0fec6bf8a930af2022c3f38405194915e61e58a5d0af21ac40af8ab7105e224465e9137074515e61e58a5d07f635fc7c044058f3e2fda0afc3cb14ba0fec2028a930eda41a4045819502bd10160ca8ccf15610f2e0ca8ab101be370c7768a92832b0f2c2008d7f107e0f2c6218a5d0ed2065444f88a3155e2adc44c808b1322101451785790e46346c5388859089611248ac8d0718de144483e86c68af306544518aaf1526227c59343cb907e15e40ca889f156e228c55788990fc62a4c69b8ab30e4621543cf884d105e32ec1e58cd1177e195c2ed4bbf89de311a426c195113215e43f18a93107e228c557889f156e34dc5918ab2907f065441f884d076b0fdc6738769080a016c1da484d832a228c55788990116213435c883f07ee339c54985f700ea227c55b8991148e3a0c629484d832a228c557883f07ee339c7c0483f832a227c55b80751a1229722bcc1951146227c44c808b109a1da441f8579138a01d45df8dd314b92716391882f27a6334428d8ca7034a3ea45e84579832a228c44f89c5156e15e45494bbf832a2264426883f1882022c41780751db234d4538484d8c920654451889f11322714549882f156e022c4e9884d07ee07742bc882f1d591e363938e7e8af32acc557899d18c506560ca8263156615e455b866b152606542598d37155d15e60ca882f025220e42bc4195905e04a441c8ddb032a1e341fb8bc08f1b20bc41c81291bb60654737878d105e20e40948ddb032a39bc5df4ddb86261f8a5dfca5d105e04a45238a2f07ae2efc53882531072065432d9248977f20bc41c83eb003251c40ca478d907220bc0948aaf148e28bc3358a93032a3b1c3c68bd0832b2a4c55a808b105e04a476a8195177e2ffc6de873f14e2376c76c80749bb72abc55a882f16360d542a88b27a60a2ada0cacab5105e04a40ca81dd0115065655a8a93145e20bc0948a47009e29741eb935d01162c9c7a4864f14e2094c09981030c7e064c648819515652c9e55a882f02522abc58d8ab70796053c1ce43cb9526291c5388a5d0796022c517935d009e04cc0818cdf0d62130c593852f032a2d7c5594195905e1c8c0ca8cd1188f14fc6d44579948e2ad425985791566233492e8a70919b1264696839d119a27ac315832524312c6e55a931d1b2e022c2dd918708ea2c6c4658ab29637365c3cf813f14ba15e48d88ab11876457a2bccc471bb50eee1dd8362884f0d5474b41c196362b3444a886501920704249849b15163cac55f8f371066460c82b8427168a4cfc2d844278fbe032455a879f13422eac0c286a31552181c6ff906d084e0ab415586b70af13cde44a886516363d4c0e0849d0932126c419918320ae3cda7a9c1c10926126453c80c9156a2eac3518aa90c0e3fda79bc6430c0a047e08f940719593cae2498499066a2b3438c80c9156a1a645a38aa8838346e444a81c114ca20cc444888b242e27ac18d93308383225496080c9156a2b342dd81c1158e2eac3e786a303422aa426886071e5620d41f393d89e57467c53c41c18f3e1cbc5a287d505e627340e081e907fe33e452741c1a42e07044464f278192287c9ef8433141a4d9a58dc89510ca1e7c6348b7317d62b1c0cd81a11e4e29947958493131e1e2458d4f2b8e22032455a8aa90c0e3cac24c8de09e57032455a8607099e33e462f8a4f07fe28da793c0c9156a22546348aa90c0e2fac0cd81a516e62b1c0d58bad0e223782238c1a508e20e42786c6cb11fa096a784c7070a460252780caf5248924ae49586ce937710044dd4eef913e39ba76bcb6b0d953b2603489309d7310ec18e93189c9303c408d802897333dbc79a4b7187fa03ac39289aa87fb198c1fe897292b739242bf47c18b5e256c3e0478f905e2dc45cc87d70f1d1fde417889f1cde1fda2dad0150dc50c2e0a68649105e3b1486e93bb1e6a3dbc302414d8dba) (ReplayFast.packedGroup 6 0x171c5314ae194ee29d45368a6f0e26315a0eec13f129a1a6401b8ae109661de40ee8e85168d2b865528ae114b5212e005889d105e193c4258401079201d46de8f49166612cc3bc81dd01421a645888b1316772da453b4b138966022c23d8b69163e2932588c607154e29bc92e928895c30284553889d105e26d4522874d880233f239fc00b0cca4a340a3c82f0cca4e1c3b687670966022c3e480a1028e11d4431807508f6082ea568a5514ea33e451f4147896602844ce886d0115002e105800b028e2b0413b874c828f1cfc87b820b1556002c39f827703ba181c0a38ac90152299c570929f14f52b869e8873e938b05d421a425f84be380a4a4cefd195921765be8aaa8e7f082c13b814715922a741058aab00162df40ee45db81a61f92105c00b028e1cfc5288ac9289a082c00c8ce314f5082e005820b0bb51d062fc806912911cfe005820b028e10041eb8a090bb71d3456043d7905e197c6bd420b828e4a8208cce11091a1154105811904cd054e6118ae0828f30b454e814702a62b0400582771622337a0a9c64f105e274c327882f200a30b45828a39153a294402781471556299c1eb80df1e4620bc327863f0a5e2944005944d0eca094c7a48a7a828f30b44178649028e36f45e38019160a228c5e892e90e823adc79a4147801630b4324882f13a62b5c0a38bc511260fac1fb81531056176c1b1851b1d89176e0058da315ad054e39192c8828f192461681470e4a1c9c913935916a9051e0058649185a20bc39f8ba910ba146c2918153028e176a42ec00b138a1cfc5d48649105e2b5c6ea8757194e2cec42e93488e7f2b046168a9d0c9220bc4e9800b15ae2b3c9648ecb07d62c4c7b490950f3e030c39f49c5905e002c32489d31a364e5c002c82f10560d8c28d8649138a00145f14c2d8016194c00b4c218a4243fa00bc767002e20bc4e98c70802f20bc451801685e34e74014400b8016194c85d800b04c61db452882f114f6497456742f180161db43b3882f11320fac1784b2d83fe099a005ca9d1f76002c564889904c649ec9f989ab97823524763473f8a3639dc4d5400b937603240af8899165a299c416800b07ee4ca403a826317821cfc5678aab14f6181c74a4b2d913212cc54e8a39137629446f58367165a3b1c99c8bd0965b03240af8c7b1555272641790de92871c9441993d28e871c94275874e8d5b20bc06b8c4d0e864f4a2dac9030d9d139e0cc923287e31bd447a42b981b203846c5419798d2217c01e815508d24b2c35691b10d1e0af458c846f032e0ba415c8d8104da07a402d924d0b6a2b0c54f8a3b159602e452989c90bee1cd477241e987ea51f20cbc03d08d22c6496586ad032e20a41ac87970f3637c427585dd003649cc9b8831b070e0e0431384cb0c9625fa0cbc03d08d21a8458c86a32596055434782bd0d5a46c49288095032e07a495a922304260fc46c8870f09ce1f9c4e444e78126294c6708a7c87e300f435692cb08d20af43518b1924a2065c0f492230d420254237868f02aa1ca43cb87dd01262b2c5298ce314f907a604887290f2e1e6c6f885dd03d2006c9b8831b0712132a0cbc2bd259631a425a8c2701221ca43cb879b24e6510a0aacc6906aa1a3c58c82bf2376065c25a84e7184d00f60aa84590d1e00f463492cb0d462c64350885f057e1f9c4368475182246ec9ef8df126cd055635692cb007a1a3c4a183f1235a33ec59687230f862c6435081551fce13f46d3851b0d62051c7b64b2d8d5a4b2c8d8803d01d61a3c4a183f1235a33ec02d876f1632055419c83e7054a091c7f387e71bde2aea58dcd571361250e5578a9314ba2a0c2fb87e71da221ac20886bb0d7211f436382df1032242c4d847eb945e2a0c1ed8c7487e334bc54a403d81d64b2c35691b114d228ec3478ab907e200f43cf87c3017100f68d892cb153e1ab456185f713522c643508cdf16f21bc416882bf0d6e075c01e877514a627cc7728acb0172141461086d78ad2122a01ec2d115aa26a478082130476335c56580b90e2200f43da8bc287e346c49658ad5153e1ab45618a69157203ac51d83db151e31d42fb92a31352055466f8b790de21adc0e883f11df602e46368c210fd61b1a1f8c83707ce1c8c3e189f30aa203c428d8b271ece2ca4991829119d5055636b83f102aa03ac14546d7a59646c456a929d02ab2ccc96586ad0dae2ae45478a6914fa03ac51d815501a604140b2860f018105565618a9f0bee1bc40eb8ab919be1acc7a786b714fa29a44d48155081a048c09383a706f60de42aa855308ee084c17084f713463d9c2828efa8daf1ab42dac7e701250fc68d886ad157e2a6c7f38ab482ab2b0c4d48a9f157229f466f8f4f0d6e10341d54147a2a615042f0879481d731a496586ad0c96217c0758b1b16321a84347886102aa051c9518cfb14fe2a145c68cde82ab0afc21091751b22454c2c785b50c72209c1f840eb98d2192c42f92cb0d5a250c22c8b190d421a3c15e82bf0dae0d8c07580ab086612ec25a81548daf192c289853b0e522c9c7d482890b6a1b5c2b549438c96250c9658a8f0d1e2a0c35691ac828f0ffc58d868f25961ab463491b10d462c6435082bd10c20ce40a3862501d62c9c596801b0dc649cc9a3928b22a604e431d4b2d822635840e68bbf0c752c9e29f8d78828f0ce41ff8fa904e2)))) (q (q (q (ReplayFast.packedGroup 6 0x2ad452383dd07a629c45e88aa1079231ac45588550e6214043de87bf145e26445418b8b0a222d840f585ee97a328bc07b8edf253607fc86a441d98d632f40af8ab5060a291c1e98a7106a60f7451783c9071e08dc2f7430582be32f41e48ab5060a2a8467a8ab1047a247453883d5145e2f8c42c8855087a1e7c916841d0ead247665e8cf5156208f45e848ab8c2e187c068938f12390c160af8cbd156a0c1453883d5145e390c07b88550f3e377c42c843d252a39644148f9524090c166738a93197a09bc557899106a6338c541809517163d642cd85af12220c145588f0926090c162fb87b311563284182833099e31904675c7110ff6320a673c15f156a32f40238a2f07aa29c43e9840499c732f41e48c431772333e8248ab0997b32f452e4ccd8e720dbc42b4cbd82be2ad41ed8a2f079e29c41e48a171977342454149fb8ed608f45f185b913f5329e5ed807e98e306445854c63902a2dbc5c24ba58ed62e925d8c70f0e222ac43b5915696f7139c219495783da3c32399c71d0ee1001e2808733000e208a441c0d50c35211e0648a831083124c7dc480595620324565478f87fe039c0a847058152002a1fec72711050e268ad8c6f12d90c2e162801a841b456c38240418c8e0102097c71914ed01063228a6d008229dc5398c5914f622543ef8ca50f3e3882020c64b0616289c322864714da04bc391804114e904be5398041196e04bc66f40cb996e20cc447879708561e5c3ca91cb041a064c28d80cb0c8504be19e80c914e21adc35987770c2626042fb92cb14f63d3c42a88590de21eec3dc81d70b5e01a42b7851111f624c44a286c70a1e15fc12a812f025627443b8822906f619e40b289e48617010453a830b0f3e1f0c42a8a7a861719140208a750c8e29b4002872304de29cc2fb864b1f36289a020d2cb197900160208a7b000a33d453a4041808229f43c7830b105e197c0028a7507fa28fc96587c9295a33e452a430b808229f444880050f1e0ff4962404180820774539886706163124538430b80821de453d4041a66e00163c7830b242219241c48005188221044978a6d14fa20bc1fb8b3f008229cc8c5880486170014420830b14f61e3c4978dbd1f8100161858a7b0f1e00141fe8841125e192453e882f1d8a368c28d8cd10e150e263c7800507fa2104497864914da29f44178847178a0e2479a8b990c0a255c8fd8bc7096a01d453984ff1009255e6ce878e871320bc5e286491d8a189c1c48b7a925f197c00b4841861629ec131870a86171e3c002846f06151e3e1fe878f10821f8c6318a6c90830ff453780a914f6227c0028a2704ee29c4303895718be29523c7c78f14de02a453d827714e2181c002882f0ca61f246c7478f94ea29bc0548a7b07fa001441787731a8e2ec2331c315086d0ff62008663105e19241fe8bc48cc729bc0548a7b105e100490a8fc314ea1db43318a6d199a098ca5646638eda29b436e8c6287fb1da441784011a222e742af4005905e24bc3318c71194e21045ce90b9000a1da42af4005905e24bc1fe8a55143231c485c8a7d194e21043318b9d0abe374c03a878f0e4600123c7cc71194e2104497882f0cc62e743858a7a87fb24bc1fe8a75197633c43c78cbd99ea29ea65dc92f07fa29d407b8c710cc61c443138ea109ee345c53d4ca7925e198c417900098e349b4497c82f080624bc53780a91ef9318e53e8a6f015207745398277100b40a466f42d39bfe20142bd82d2915f3274374885510b222bc2d289e480d72bd4235806b0b0a4582629cb531551000600780010ea5151e11e83e1273a034430d881d0ec220dc4bd8247255904de55080df02be2ad41ed882106f6451422488a90c16182440e89911a0e314c2b4856f0ee207b43b187610a8e04dc3fa4c539abe2a82015c02b005e0a0a626c7bb217a215a623c6c70a2242f41e9896c8ff30f743fc4c2d83ce0f8c229848d24c9305668489e914b92f8e173920e97a331ac9b54bc9900227aa120c2411e5d2ebe19f8fb097530cc45c9c08912212e1e40e8d750c2e18643c885030e3a0ae2125d0e9049602f256ecadd19a11566591855896ab298c06f8a348e9b1dc449f419d872e0e3c0ce83588d4b02cc1d440a9815236f43524665804602aa054c6a5114620bc3a686a50cca02a43b98bc89627169c30b46658d4a20bc5c386a5160a19945d7815f0966022c6d1855917be1afc35e885910aa26cc20882e508964a5c2408d0718b244ea2acc82f09661c8c5d48e51177e1562332cf490d4902a635286650966005c58980750d4a199442986130966022c05490f71ba612cc314426b84d209ac983832518b52c4e3528f4910a6184c3528b13096618a42af86a5067e184c13b815f0c0e20bc4518ed510461c3c728853b0ab12c4e33284b3015320bc5c980a88c3b00c4016861c962315fc0d94ae19b7210e24a6ca6d1d2a2a623a9cec90a190f96839861686a32b9c1a841678ea639220a7c27707ca0d4c41780a9029e30549488772816b02d40c48166927b181c8404583927a226441783eb0b06384445885e3221919ae44c866a913b10f40a444ab895635ba352c61304ee214c352484b8d6a34ca0cecefd00ee067239fca2b145a28cc9408cc483bb002c39f889d10960774426c77908b221320eecd590f3e00dc4a68699027e2b840ee833f0b8f) (ReplayFast.packedGroup 6 0x2abc4e68b1508d225ec3bb8ab9106627ac44a88651116221c3cf849d0fba006c652925d1526291c74c8149044d273658a897b0eee0d9c4e689fd9d0e232c7048475150627fc1548b391562310c4fe49cd812e04cc55c88330936273258acc59156d273644a89cd063622224e6c469112a4cc24c3c35307be20dc07f8bb709960474880497ba8d629c448ec8371ade2ae41d085388fd729c441b88cb08ea14e452e891d02be2ad45178133155e232c23a853914ba0f6c65a86bb18de264413783e71c222a0c3f58f770d8e242c58d881510321e9c459491d82662abc65a86bb18de232c523930f244a25b229cc3df06a60efa231c133155e190455c84991a5a47e43588ebd145d0d767e98fa1058a27aa1abc6a3130d0af61ae92cb156e0d7439582bd150634241ab42bd86ba124c15e435d8a720af615e8ab1229a0d7441b8f7286bb4b2c55c8a711db22a0c62d8db7275637c42318020857b1cac15e835d150624741abca5d06ae32da48ed2cb1a122ada1aec2c71b6e4eac0cc8ca306b90af615e8a8318b636dc9d581991be2008215ecab9123a2adc36d82bc923b04cc5578991193d211e0cc80208ea72f246f947038a12416a2e0c2470071139e16287231629127e07e904c83cb0d6c24f81e189ce10ea099c1e1157224743ee813314ba07945588711082a0ccc5594415a65a26d43d08c870efe20542e08615171e2b8a0f2c1e1157204cc52e89c3156e342442341e1826607944bd8ab710aa1eec3dc89cd03c2105448e87dd026629744c8841110d621640dc844b0ad21444486937714e212044b486c71032159412989b0882b04cc3d18ab30f6627341d087b90f762ac4391891d026629743818c6b026e459c15f8421086e177420a935683c304cc52e891d12f62adc42a87a315661ecc5588723139a0e843dc87bb03ca3054635813722ce1a6c34b82bf084210dc6c885dd082a05fc27e8ee7012e07848e98c66826f28bc4c88aa126ba186430481370c3e367c3a94c15826624744bd8ab710aa1e8c55987b3156227341d081e503ce31ac39184d1099e0c6c1ff900323a610842ee84151dcd27364c88c15150507963cf8855156e24743ee813314ba27340f2899b17562acc55889b5196a232c3d6881520e206e41818b93972626c24e6c79f10aa2adc450869f162e266c4e693ef1565073619381cd1767178c00d4ae99d1a4104082840c941f0cfc8164a0b861a05a24f6d2250e321fec63288cb196a06e44b6491d923a04cc52e89ed156e22845078ab315d2102450589c326be2ac455c87130f423a1c39c8c8710d6087411284111f462ce4184859e95d3283c55989ed156e04cc52e8ae9148e270c4da8ab095d327b455b891d15d246e455c4ae997660f9c5388a0f15d12ece4f68ab7123a2eca574cce31505283e4f680a1156d27b64f68a0f157127b64f6891d0266297444d931315d23c5465d4a0f93da24740998991182a2a0c62d88550f3e1ecc55887230f2a1e5c1628859087a161421a83630e86163c572801b0eae07842b182950522132a2c2c2c5057e3f6400d858522a2283a671ce0915652ece34e880391422bd45d984cd03ca200a48ec91d0a7132862478e56923b226c97d453988ea104455c43fb891a0bd2099c3fb123a2ae43728fc508222ac46508a7106a60f7c0998a8308fa20dc29c413387f6114c62181ab185a04cc65ec0fd0849328648e8ab907f610443f3886b03723f1455886e520fa3b645418c43148e094c5e8c56502d1076e4b181da923b0ccc5598c5907f72adc050846911422acc4e18ab1123a360434c8b590f962c5c55083fb02be2ad4538807f07660fcc4fed25d148d25ee0508ab313862ac43d087130fc24e4464386c90f02232c65a805f0b46136c2be8309122625a248ecab713861f6645080a116b20bdc3ec48ab8b9605a229cc4110fce11d423f886b077e0e2e0b48305848e159217acbb708ba48cc5794133826628bc4fe8bd082670f7c1a98e1f148e0c14549838b04260bd485b8e3d00fa06ac5588d6d05ee08cc068813301210bd60af8ab503d60bd45578a47060a2a4c027838b042609fc1238d6f077a2ae470c8301024226442cd885906560d9c21e82dd037a2c2c2b485bd0c821b3a1deceb310b10e2e1ef83531a950c161ef83531a960c1463581aa860b0f7c1a9830503fe35bc55c938508ea4c8c43786b1106e47ca182c38b0122144c182823f021d0c16289821305ea04845588243206a0bbc5598729037a14e46bc41bd87be0d4c99184cb220206f404b8b2d07790bd61ef83531c3e1a5c71e84048267057c55a83df03d6013c6a79035048e2acc394813302060ef4991858f0f3507ae0af8ab5197a07ac1828aa11156291c1ee83d3145e29c407b8edf03560bd48b348ab997a07ac1828aa102be2ad448e8a7107aa28bc3dfc0f722ce119472c473186a61a5c04a4547906e429a182c3050a8e29c454181eb1db22ae419989ec8e0f2e1440a45478c2607ac65e83c902be2ad41a98cf515621cc409083dd148e08f41c79067087a2fd455c87e7183e151c55984f70e0d1cc60f58cbd079228bc398897b03291cc665e8bdb03d510767bb86c713590c160f58cbd060a33d46218ab0860b057c55a8a4707ba0f4c5178c2d14e107ae1e4815f156a0c1452383dd07a628bc5388a17083a2ac465e830502be)) (q (ReplayFast.packedGroup 6 0x244c4e342c3804e2adc16181970a8600f41568ab90fce005452e8133155e191c208886b03721ae4245833f09021b2c5b585c904a6291c5d890eb0ebd17263b087650e3614da245c40914e225b4842830d1ee90b0e0138ab7007a0ab455c87e715660b0c538883717122c1c12387ea8587057c55a801514ba009c55b803d055a2acc38c8ab90fce10240998aaf13220cfc1e78ce1091621ac2088a4715621aec35c84811d4e02246d08a930e8e23ec6e687a70452007a156c45925962254249886516321a8435182ed1e4d00f60138ab7002a04cc55782ad15620b0c2a185c9154200f49e68ab28b930ab455882c30a0e057c55a87111506005452e8991169e08742e488bb126e185a2e4c711169e088c28385c900a20f6c50e8c7519dd17263888b4f043a089462b85070aaa169458145338a0e1c445a78225043a1722161c133155e0b0c55982ad15621c445418027156e005452e85a1157214cc72a45a1912a165e4199109220a3d82299cbdf1eee1904637859717ad0b0e1568ab10e2200541618a5c89171c44161c7df08290ab60138ab7091622541568a9305862acc3e18b7315ea16b42db8e28858704cc55788670bee1f7c6008b0719be3e0c3788533060206bc361862112a90ab624582c31506009c55b8463055a2aca231c8950f862dcc57a85ad0a3e38a2156c15f156a04cc5578aa1004e2adc44a801514ba0d044c88719104618243ef8b07048e0ab452383d91dba497472f88d314e22d84231859d8a221e9446842ad980214bc3ef8719004e2adc00a8a5d0682264413785a110ca3bdc3cf81851bfe204c3c088150b3a0ab41558b848b431dac00a8a5d02be2ad421e8af52062147c2d99143145d122e0138ab7002a2974541834102662abc55c8cfb09162a4c3b5860115661fc438c88230ebe32d47bb864118de165e76b89f8891700540998a8319f609bc55c8aaf1eee190463780890fce38d2161ca83004e2adc00a84c709162a4c01e82c31565131e44a8dce858704cc5578719157233ec7d287f119222d7c4658f770c8209bc4628af11e1a07d429882c289172a0c0138ab7002a04cc58c8ea708d61f3c8d34027802a29740138cba870b0c344b6438381461bc215ec597015504de1888388811b120c4374053881a427a013cd0702662abc00a8a5d004e2a847ab8053132204dc52388551b3e14442b4806f011a397c49b413782662abc00a8a5d004e2a840298d9f132221546838f5719ea15a4288813707fe01bc0468937142e3684538408d9046186438e871b057101be3f4848a80a709d442c4027804e005452e81331eae367c3f48aaf132221543dc86d6804f014c1378027002a29740998aaf00de07ac7ab8d9f011907ae2fa8f8c811b0af40f589910ade2e14180825506061d84436881f0e362ae41d3877114e202c41ad88351bd101be0998aaf102a3e0c3cf87b315262ac439189b6804f005452e899115662c1c3ef802724c63d5c6cf8eaa80a7005452e84091322291c037824d04a2014c55987df004e1e8c68a906d1b3e16bc263405380de091c2048a4700a629c41ad848d057a20dc1e38de9023501be2048a4700a629c45838ab300de1d84387908480df29c41ad848d0fba1f9c55c8fa100de3fa436f82c503c901be2468835111222c425e835c80a7057c55a801514ba07ac0998aaf13220cfc92e82532016087c1d383ab15662ac40da82bd0e4610bc6d08ce10e36367c503879f0f7215bc3b880b10166146c9f6401582662abc0af8ab51322005455b81eb011a29c4029806f070a4ea45178383148e094c4198ab90e0231bc3f38bdf19c21d9412784e5903e1d74202c10508990e0e1c2806f00a6209c00a8ab712f62acc7848ccf07050e16037840900a6005455b808d14e22a8467a8ab11886291c4198253156e057c55a8133155e264455c870118de41f42088bdf10b2341c623824f236501be0468a711506014c76c88331571014e4c88015156e057c0f5808d080a2a0c7ac8b8b12f62acc67a8ab110aa1ee42b488bd0f3e1c8c5388ed9157220ac1ac8385154231ac02987570ea213dc28a861f0eea034491640538f3e1c8c541834702662abc0af821325ee08f43a18a470eea094c13e827f0a860eac408806f00a50e161ac897b15661c8c00a8ab703d60234538851b13c638a43ab858f0b12084c1c08385047a41ec03e8a470342094c4d3827c880b005455b897b1566350c20242f588a60d541ca839107e6090a046c015156e25ec5598133155e264441b808d157212645fa80ff05ea04745178a8325c62e2c7ac8093a4a61ac44f582fd18b9023641b8015156e04cc5578991193e1044541847505e900564bd8ab3002a2ae40468353106e2474123855111ce2ac2046ca71002a2ae40af8ab513221f9c0468a4707a6094c6f78ab11d1e33846d08765090211bc40e84e50eba2a845ef8619138e02cc418408d802a2ae43f38133011a2ac46218092811b023406883f312f62acc00a8ab90fce29c40998aaf08d2057c55a89910e22024c0aa835517722a8410988e7169e2a4c03f8a2f0b4245643fd89dc811b0fcc00a8ab90fce04cc234839106aa024a00ac13308d225ec55992cb112a2a842d8801516b206140d28ab10f3e488c6b58a710a1214045a68711042641841cb808d07e6291a4bdc97b0eee0d9c58a89fd0266) (ReplayFast.packedGroup 6 0x736324803700ea07349948d0914c507364ce925a827f20bc2008b9c8233080470640fb9b660c62077c5b5056100de01b80ef01f61924327824104ee00dc22c889f0fed03ee08c80ef006e07344298779027e47bc22c889f10c6365c0ee87f716320f145a289ab05da03ec26f87f10fd503ee07d882f06aa0d8c302863f0a7613a476242418106002a08cc1190dba073600580ef006e020a08cc28d0152077461d40ef81de046414692010e09046608c80ef04ee005401b80fb133a073430380a9001604fc4b0886325aa022c23a8870839b03bc01b80fb000a0536553925d14890466077803701f6001425981dd015235d45228c1b19c103be32480ef004a146c6ea8119160a07340a68bab1b2d0736313807b0b762dc20a6c82f006e1aac20180c282331924077851b0c4e3754392882f27a6423a077c82f21be04641b1803701de01dc0d3931081df03bc9ac814d0c92189c1b1882f2776192441790dd178e42420a6c0ef01564d64324862706c600dc07d882f23c6030c27f84b51d8d03be08c83630c9220bc5f9863f019e177c04880ef0a820c4c8ed8767029a1bdc0e680c9125d073673b86ab052616ec12041198c922724062937905e24bf201bc1cd006e2c142ac4037839a077405480370966022c08c9354839b098c04587e7039a002c054811904ee3d4443541cd9b2e07344cb899b085a3fc44cd819b132e03ec2158789086e0c9c1f7880b0132178c2f083ba87df1ffc1f7442b9336046461d81cd132e10b41b18863085632842c7879c885b20a43c543bb905e18e426186570c0907366cb89971336066c858413d88c221846dd8b18823310b408c80fb105e3dc409e81cd077605bc27843bb8c92375403b8079105e1ca4289851b09d613a433493470c7e18e434891671c56044c2f186e2839b04f44178f71085a04641dd807d039a129c25784f186c633cc72844af905e04f41dd807d039a10b46f487290a2e16241aa8b27268e1a3484791670036044c3a98bf2894f03146f487290b1241ba1ddc82f0232192409e845502830afc219843710520d8c2108b0109de050209ec82f0c9210b408c87850b761e243c38dfb10564f4c7288437131e01f44cd8ca305e6129c1dd86270a761c7c5048e770cfe2fcc09e8c88894f1924417851309d2282431c867f1ced10b6417842d057e0b146fe84a710520d8c32484f10b7601f46ea84e90c72257425744f18f2a2b942c48dd500f912be8d88dc51bb216ec2d68794894f10b408c82bf1632002c803842d105e046462d8de9057e05bc06281cd00f910b608c8c5b105e10b4253882928f60d8a253cde902f610ea216c42d023220bc4c784a500fa129c17c899b086610dc355835514321c7a253d1a1182110b621684a58b7616b43cc442d8232263c8d891a10d5610cc32d83631b8a189a08cc82f023210b4252882b1bd205ec2a8816f26f203148d88ca10c923b040e68d710d5512964178f7087df129c252894e82330fbc08c84b1095e2f021f7d1b1001632844178de90e52163c2158d030f350466249808b023246c423a882f06c6334421c82bf22ce214443741cd8c92462208ccca10b221a348c5868323420afc0e684391052516207dc583102226f41f580fb10220d6c2c1882f105604648c540fb891a20bc74f83ef10220d6c2c1882b01f6429c98c817b09e23482408c8a71022002a453c8a7164620bc1f588b11c2212341ad891d10561c949bc8eb8923b081c6c2843b246e115c01048a7905e0fac4588083109b0d6c6f48f710235108e21180ce8b07160c426882f07d6229c68d45838b062044005808b01522a9c41783eb254a38423c5c7290f1605bc21c48a79ee21ca4724484d9022002c054828c9023227c42647f195c210ca3f5c82f19591f3e03a8a8a8f07022c56a47478af615dc6c546ef8446405c4ac8377032231b2014c3530786428401446d78fd24502361c72b215507d6648825b03ea004463b46a5816e1a92300c643048e50e22d8c3531a6215847c340bd96ae0d1c05e800d114d0bc63238f9085cf1c9c41282e7021a0f8c178457d81fe248408a86df13dd122e40e902085670acc0d842c38a7a006a0afc725182504ce1a2877080a722cc69d86ee807b0c54265402796ea31e200ac15f156a005452e8133155e264401e82c31542009c23a8493091a328455c8a710b7a0cfc1e78c79074e096466586bb13ba1b2c4708f0318be0422013c027156e0b0c550803d08b2005452e8053104a209c41b883314e22ae43f3886b15721f9c0998aaf1b4210cc154843513221aec35c848b237615f43b08ce104b2277452386cf268a2fb44648ab105be17dc0cd8a930ed613b22bec15f156a0f3c19f89910e3640b4270c6cf1e0620c2245cab30e32122a029c027156e04cc55782c3154200f4204801514ba26440298ab30e321f7c5e984e1157232d42088c6f0d760c344b6833f13ba208a270c459112a222427989eb0642263c2d840538586009c55b803d002a29742d08ab917be2ae45508133155e057c55a89910d621aec35c84e11562334439187c309ae2efc8428f030c8629c408183cf00a5138635887e7154204cc557815f156a26442998bd7152614bc31c86430caa040c517935d07b604c43739453203a204a245cab902662abc35c8ab30fe221b4775878316be2f4c18684e10afa))) (q (q (ReplayFast.packedGroup 6 0x7160028a9a833b00143364199800a2aa20b6c00514c9053e0028a36827f00143ba4129800a1dba08fc005158d045e81f8495042103264198ded01920f841a98de902363cb406783c10722071490140f59092238a06bc8330a7a14ec4908eb0818f27ac43e8dc6818710345d140a994f6420c564408b90662c9436182c5003627ac2c785d90156190a040c07509460d6c41a80c90102025c04583c7022e0c74219843b195a06640bf408b8102026c03a84a3106a03240f2831d1d0a0fec041807506b6426c93d94628033025c04d84a306b6032400c90e706420792040c35b0192128c04080a9106a022c107882a81534c640548b7a8103030c41a835b09460f1c12380750192099c10380810876071c7d087dd275901d6251835b106a01d41e380c71b0a3f4c18e826700ea030a063c35b094620d403a83c7018e081c18e84292631031e41a807523860d6c251843b106a01d41e380c901ae02049c980c681af20d450640c7906a0d6c25183c1097a439a061c835238501d6251835b019201d40f0843280eb20d41ad80c9094601d4054832100320c740618d550869030e1ad8075106a4de405fc725105502a698c82cb00ee48ca045d237010310cc423843a80eb0d6c3938cb680db0d8c4e240378f2e16143ca4019906a3bca00bc0bf0af615dc1a8400b81a203d45d5862521864fb2002c0190016005c2a1803700ea01b413780810ee6022c3248c411db24254002408b8032002c1fb8839278e1e0a040c82f0032002c1fb8bc480db006400583f7278e20bc00c800b167e005c036808119be2922040c82f00320fdc005808117822cfc0368017076a337c76140818032326c005406d8032002c1fb806d113e2f02036c6b1011620bc00c800b167e0fdc01b8649178a035c4288c331f25002e06191ef0186002c7dd80808017030c0368019006e031c00580a9023e226404583b504ee053c110411f9daa030a063c01907ee20bc6a38469075a2fda061c01907ee20bc06180a90016227c6a38469018e48040ce874917ed031e0368019018602a400580c704c6089a063c06d018602a40058779023e2aec77d80c6823f006406180a900161de400a8607002e11a41fb83648187006441c80c30f0620b41318aa718b20e8c00540c380da219c00b854304ee4472036cdbd0033006401b80c300da035c08f867d18c1047e00c803701921de400580751a1218a2061c01904ee005c2a1882f0c9201b458e80c323c6100c762406d803203240458277006e20bc5e28fff07d6368a00cc82f107200540948019027e05b435886b50f06226413181cd0482415c466806d1f76485c1dd811f0985073613189bb148a2a9c44c8c590016233492e800482db031c00c41479fae1eb47d78c75043a362a09fc0190c92051c946882f0dca04fc01b807502da274c67d416d801600dc6e08074828f0064372813f0c9200dc03a882f028e3bbc0058d0922aa44ca0a3c03700321b9409f808b000a005435a8649002e150c03a882f1d8a3cd45cc85b7280e149c4e98147001634248994147806e01d423d91b1133a21d209fc649002e150c0e640198252005c2a1883900322a8c324813f039a1e0a09fc649006e01d44178867028e04fc946839d1d86274c8fd414790ce00dc03a882f1dde224c67d87691d8504fe01b8075000a11ec324942b14be005c2a18a311d8a0f3468f8f3480330064094803700ea4c9c0ee40198966022c451803700ea2f0400c840126e504a600b80a903ba002c09f803714be227c30980150c0e01d44178ed5165e320455d812905d61eaa09fc147027e005c00a86130c0e150c30b85070c3229847dd80df0e7d051e054800b0c2604fc4dd889f05d600543038037119a2ccc9868fbb18be4ac209fc01501161ad4063ccdf002f005c0638a910152002c0ee813f01161de400a8f3b17bd04fe13180c7002e2a44054803700ea04fc1cc800b0ef24a4c4a6413f802e031c54880a90016001444f88cc818f031c09f80050ca6449209fc0c71f76031c3298d11002e031c09f816d04c62264417865317fe1db401b8075068e12cc06480150792051c3fb843d0626181c9868cbf05610c4e5528a4514b626d45534147806e051c005416d91322ef20a3c0a902d904fe33580c7802e031c87787e2818f005c0638653006e01d44178081027e1f240a38cfa818f194c9468081801602a4a3940178102031c045801706260e1c1a983d71e22016432f882f17fe4c8c25891f30a7a1754923821b1bce379496143878fce2f3c08e905117fa46f2189c08b006e01d476c8004802f0f5c32f8313002e18a404583c5070d0f5e20083d6878b00dc8fd8074870f00dca2f8074862700dc03a88530dba077467d40c78cbe22646be831304c60e1c5258a4d0f421be432f889926520c4c85c82631baa189c26f80c6870f197c892800511320c4c1318e85133a3382063d0d1018e1faa040c6490102073689281cd00090206324882f01160e1c54a808107ee1f245e291a30fce21ac35886b50d5a0052040c03700ea2964040889f1a12002a040c03700ea29641c38bc1080202021c3c03700ea07746de8d0914b10bb606480148563350451941cb86b2366c29d81cb16c508061c38450839b098c0e68649113234444d58401098e293462c800a839b098c0e6800b04de224476384c70ee5) (ReplayFast.packedGroup 6 0x26c3cf927b10024c046b783df006a1ca4294457b802615ec93d89eb24a62fd408e92e28af727ac696456787c20d4c9b5839108e208bc11c8b191291150610387a1023d107e2a08a3887e31e8c10343218a6e0bfe49a89391062095431842ab8e321fcc5ca41fb8ed61d620d4c60720fd024e3a787570ed6272a00ccaeb263d004e0098a6703f6297c17688550f722164172801914aa25f45bc81a90d6e024c15585691a7624d436786f1101a17dc12c85c88557024c51281a90d62004c53381fb14be21644d988331716063c52b86f1092617dc4478a5920124b8a049c1a90d62004c53381fb14be05b4176885910aa1e7c4d9809314c21c8c419801914aa0f541558191031e396c378813114b617dc0818a590aba3022155c1fb14be0bb40d486b700262de453388550f722164172801914aa25f44f2856915d64cec36741a985da07ec0098a5f02da2de453388550f722164172879f1366024c5308723003229544be8c9d0dd627942b4851115d606a4363933d1a7506a617681a902c64b8c73e401983f6006210dc1e70ca23c720fdc33314c6004c06bcc5914cd02de167889b09360cdc346401980322984049c01300d733d453340198026299c4d9872300322e2c52b835b196d00660098a6714be26cc42c885505ca25f400c8115023a28949718092803325f40098a6714be0bb442a87b910b20b94288893b126615a462c801914b220d424c8b7900de172412383c701ae0cf410d86431e9e296c358857f21e9006652f8835093225f417685f70026299c378885519be21644d98b7903a20b943dc86b10d6e063c2b3888f23b214444f2801b0fba1b1c08e8f8306020c0c0e782ff0ec2057440f841e80270bb4009872f1386131c3488a5f14b634b430386b10c2e3d3430c8cdf002e298c1f886730cea02dc2bd815d09de26fc1a68a56802f225448d4013912a005c0098a570926287c444888b0bc601ac4df8019038e006a035c2ab002f225419e801700d62ccc50f8fef08b210d4444888b0642071c5d94017912a005c48d8a62802f34b444a8499106a22243ee86b10732208440f8a6112fa0bb43d087811f461ce40fd82d5002e19d2009c2ed14c222544be82ab093220d4349888914c646d479087dd1bf23aec41187811f46181c30782af002646e44988a5f194a3a6a155ca6112fa0bb452a82ab14be1a4c53191b51e4237e441186071ac618b45838ca51b4201841694693912a0bb46348a5b1b062d1a348c06b112a0bb42638a5b0c0e185c27b868f07e2298c5b987c30e463d9c57a84590b5a4bda347c33d1666116450d43f185da131c5a98a5a80d70aac176849322722ccc1f884c714b6181c9868493093a22545b992e300d50fc652f889522120bb48da8f211046181c52d8e9914b2358c65242ab94aa25f41768fb91386124c6c18a610142295c5998a63236a358c75d88230f022c1c5a68da10c1e0aac1f8913c8d1b0f2480c828a8d1727ac08e811b19fe1a2629f801a8d0f0d9c1ed83ef1a1228e22d2c8150b4a2062191c64d12ba452400d40ffa1aa0c8c07f468592ba3ff2031c32f15dd018603180608d07009428b40038686000a2c1c48d0b05072e32381ca85271dac14945598d3215621d9c077076500de36180368d03225471042e78e4a0b9a230c89508c119fe03b8dca8cdf19bc35545998cde1a9a0c1c66f03050086337802082ff19bc0bf45958cde16620c0c66f0b2905ee3378180802b05ec00a417182e200522c6c58d002919f634680148cdb1a4400a466b8d2a0052334c6810029197e33f801482e705cc00a417982f2005232dc68f0029161e2c380148caf1a4c00a46538db20052327c6c50029192634580148c6b1a2400a45ef8d0e00522efc685002916462c880148bb31b5400a45938b2600522c5c58b002917160168d2480c301845e5402b80562db22dcc0112875000e0018a028b6b0f3c50745b18e522efa2c2cd9319310e36309838c89d713ac686458387d249922bbd05516b9072e3eb81ca8ab3217c75a45419c9607321d9c2f9076514a641b8e488a4f01ec78042b9805a0ae228bc3e30bdd144e3b5852889ff0fcc6ca44f1806230ba139c2ed04e513be0188b9089871254898436187c616c2173c35905cd097e1b0825e89671ca459344b18cc22bfa257c7231849129e1f08eda86bf0d541af44a3913638ea06dc3df01b5125e1f08cec88c311a494c44519bf64b0204fc009013d10ee4198e2a886f0c94404442d912a45e2215c3e10b71101e3b5938c88070fcc695440187f227ea1fdc5c5041d0d5e1b0835687ef1f1c24b43efa8b61f3a1f6d40b03890fae31a811e87af50240cc43c5a49e1f3a1e1d29d0f050eee4938220864f14547d6431f8d060052130c1151ffa471c4ae826123d60eec18f8327105203c4277879c877720dc08a83ed07850ed6392872702350eb608a91ea87470efc1ef83e719f500160028c52828b00140a242cf800a0b3a0e0c00503810e760028e36870f00146f0412d800a04b219ac0050669029600280a486cb001470a40b9800a02e21a8c00513e10c760028df6862700149cc42eb800a4b4a158c00524e909de002932484cf00149384263800a4692120c0051cf108860028a4e8423001455f420f800a2682103c00515990796002840683c3001453c41dd800a22920e6c00515a5)) (q (ReplayFast.packedGroup 6 0x15c1e4876b1ad201243f3832b1032179c32a845b0ae2044c161401187920b3c14580570ed635a4024400183c20a2c17680b714f602ac0f182cf0a86260452a8cf507d6101c020807d07ae166c3038cf51eae367c30b8069000224c4684850d0c3200442e240b783c20a2c055802314e60b3c2a18a55016e0fac0738a6f25960514a5682ed14e626040a5cd3920b6087411281438c2a0b4a073c10103c102de44a81e305da015c203876b0a262eac03e84ed0f0a16cc2b9856d1b6a209441487250296050c622817b019d02ae17680ab01a202dc07382cf07924d3c350833709362bd426540e781560b3c52a8a7b01ce010407dccf507d5039e17680d1016f396c1eb40ab859e0f246744023859e015c0f083c903ce199c05b815b004617fc40180ab14fa226c34684cf0672068c8d084728157078405b85fd00460b3c02b86671852079c1e488670156044c00d833701f502ae16783c903c2008c05b85ff100617f402b86671852482412e855f039202aa05bc28b00460b3c02b86671852079c1e480b70786039c0d7833704ba134c05588a128ea072629d8326835f2574333805703ce056c38681a5114209b42af83fd214902de14580b70da63d1a073c66700ae079c0ad80fb06722c5ca3a876b107615c4151857300fa08c427480e681f70a94269876b114251d2011c66707920b3c02b81e702b630a40e481af00460b3c1e485ff0bfa006c83d833707863014152829d0ed63324a3a88a101f5008e33380570ae215ac0d286250ed6008c5a041af859e015c33383c903ce30a40e4853b0a7a18cc055801b180a41ec19b91e907860a94118855b1a4651d2080c7110516195416780570a86260452a83c9265a3c0c3eb81af0de2179c2e185f50fd603841b8810100d21cec40689390a0214dc5d347eb8c32187c30384f705da15ac61183c2835f0a2c1e481d1035e056c06886190c12181c17683c318de1f8e1908bd68faf1bac0e8815b01a218643038bdf212d0f661b383d907751d666848a8880831dac29081e1008243fc9a1437f8ed641e41788e2f07fa1c943238a1326b218f43588bdf0fc61f5c6b192cd0527191c50983fd05e21dac83c872526b218f44f5932f0a7a1484861882920f60a4c8f893428527191c50983fd05e21dac83c872526b218f4997853d1d4e148486180d11e4a0bb483d8b8313d619bc70b83370b760a4c3ac84cb042610f41bf47e38c8e284c1fe82f10ed641e439293590c7a4cbc29e8521218638bc4148ea71e4a05b40a7878305da41ec5c189eb0cde47c470b83370b760a4c0f0875909960cfc1e68dac8faf1dac83c870f05e2191c1fe8a130e4a2d9c99746e38dea1b8a3e4c13f0e9d1ec68768b608f5f08dc0b347ab9a1207323cec5ef0c9201f2062c17f01891cfe39f82208a830f340a740a58a8202941f889c303991e3e10386ad98ca08822bdcd090f9d02962bd811f014a1e0c1f881cd098e1ab221bc8951a5a1264639843723f11e2663d816c8d5b02943c186ad0f3a0bb21f1c3e31cda145a382c51509da078c3c740a58f3e15ec08f86ad0e0a1e243ce80a5040e219c3d584590d5219ac32b807d04764efc293869505764fbc05fc0bf104a386c3a8875702f20054334876b09d24af400d40bf8f5e20a405f84348f5f20ac3a8875708621dac95d831e8f5715ec08f86ad0e0a1e243ce8207014a310c0b68211039a1eac0f0835b091a0f9c41b83c1221e429c1da811d02364c6400d858d02e614fc88884f48f571ebc3d8820f1b3e15a44658c6f0e02120436747a784ae44d2052c7cf0d5a1c143ce8207108606641088b690c16182465a88cb0d721aec38c847d118a029448982af18ed1e76002820682ef0d6c41b908521be02fca1a81770d2a4f2c18f853d03251e2e432865723391e263c487cf040e15ec3c5848d06b6324441b811f048e22141e347998036005429e872511811e2e11086ab040d1e2611082070d5615ec08f886719f60f7c1a988371662059a382c7690e091e1e1da90328f0b1c9c65847798552109a077c30901dd1dd6392851b0e9d1dce697865a8edf2bc40f0476d9a5e08423b4c20704221d9e6df865a8ea719ac36c474981fa1b12087c6470a422bb46ea846f021e01ec33742bd9dfe18f480482bc8dc71e9c3d285108d5b15ec08f86e30d5a1c1419a87cf068205b41f4833d08d236046d582370d060b5a356c6e3067a15ec08f874903c20cfc0b68fbd08a60fd46ee948f05ae01e438286c30d5a1b123a4d3770dc51cfe63287828e3f1ad445746e38dc607842bd811f066a0cfc0b68c430442497410346e38dc61c161f881cc82cf20dc0b346f99c5e4252371c57b023e1e7c37187cf068205b41ef846908de0a140cc46e3829e0cf41088459091a26fc43284330336361c44a87831086349c37186571b1a00f2371c459137e0cf4246843307be0f9c0b689cb0dc60aec00a87250eae1d4437bc515027d02fe05f80148dc7208458c8c5f03311b760cd802104661b6632b807c8dab05fc01080e88d8b4784a1a81188d87025c08c8e5c8d5b05fc32b46ab98ca0782353c19d0c711a5632985d900351a4e432865715e907f638982af043a095c0fe41c7a64648720bdc1c702f51a464e8856e8af71cbc2a044a9906a004c2bd84a90d220c9429c46918d2220d42548f308d2320d425491d7012e) (q (ReplayFast.packedGroup 6 0x22842438b16815700041e7801314d200441f588cb0736239a011c001079e266c0508a5f0cd6004c6978a688023000401183cf002629a43f382cf00220f5c05580d706fe0fb206bc00100460f3c05581450f3e452c4a580d6815700441eb800100460f3c145879f059e328c25883ed194a0dc452f40118002008c1e7897d059e004c534879f04de004465187c3030a0dbc5334011859e02ac1f6876b002102ae0008023079e004c0a2828b0f3e329452f81e706d22c5c9ff401180460b3c309828b00220f2407381df03c602aa073c65500ae31fc193815b0036039c0d18d68804711b401183cd03ba07340b68011079211443cf8ca109d90f3623681cd000205b41e6814f00221e7c16783c903ce156c00d83371a12215c3e7843d091e132a2adc46d039a1e7c64b82cf000200440b683cd029e11b40e6855b03ce0f24945857119464ffa2b8c3c9000205b41e6814f0ca20694138455b994215ea236c7c3004611b423a83c3108621b2282cca5038911b6000816d079a053c5d581e308da0f2442f84ce864f044c63f402380460c9a27dc801111d0be60ef8d6102260be46e881ce88b7015c3b590c680231e7c000801100260f3c011845a89db412c3e7448786720be4a07445b8002004c1e781a880472eac23681c080231e7c00082cf078600440b683cd029e008c0e2876b064e1f0c421804980ae026c29e8655009215c419585e7102d106e0d28ce8864f1e7c0d44023864e0f0c0118ca317be1ac435a859103360c7a011c327002200040b683cd07860f240a28843004634dc0e640238bee053c5d581e310da1f343cf80230656205a008c3270f3e00041e4828b079e106c0f1801107da116c3e18f191949116e2fb86e514ce077440d832b2151004600083cf0f3e00443e1885514cd0046145841b03c60f0c3cf949308da404c008441b80020f3c5d58ca314ce0ff662c814486e301dc8b34327859e000419383cf14be270c53383c312fa1e7c1378371028a328c0c287e706dd0f2e33381a51aa50dbe42b8d0706de20521b8c001064e0f3c52f89c301ad0dbe83e82dd17090da61e187e1059e0f2419c82f91ab90c9e3cf8211138606a642a81cc804711d423d84cb23421f3a000c1a906d20f0c437802314aa07841ed800107da06a41938a7306d20f0c1b78a7b119605145dd85f705160b3c07583d70cd6195c378837100fa06348d484fc86e31aec60585f70de2301c051436f981617dc66f8d9f10da1aec3f7838286d3078400083ed14aa0c9c53985f707b62604176836914f6337c6cf8f5710aa1bc435b87b91a750da617681e100020fb452a832714e617dc01183db1302131c44a83d719be1bc44b786070d621adc9a28cd51a761f7416f432783c20a2c0f3802314aa0f241938a7d138629ec44d8d0914d6124c4b24327882206a601181a9138606a400083ed059e09bc53985f719be29cc23a86b1039229f44198d28835300041f68a5513020b3c1378a7b035229cc2fb8d091b3e3d5c66f81b90392121c48f81af90aa1ee42b441a983c229ec23a802314aa0a2c16783c903ce06bc6848a6b1686133c94584cb11360cdc1e18cb51ae621ac0a287dd0f3a06a48b38a6e846308c43ab42a388aa459a0d7c1b903c20a2c0f38a7b08ea29544c083c91a123d5c53581af14fa121c44d891f1b3e133c2b4859b234106be53d8a551eae34240dc82cf04de06bc71289b1090a240448541af90d229ec52a8d090372078414581e708ea00041f683c9103217b44b6830d035e31ac26541af80020fb416783390ec21d9440e91671e3e0f5a011c1e105160a8c01182cf035e04064508100835f06bc2af42a3835e0f0c00083ed07d629544c082cf04de29cc12e82a314f621bc3d990551fa2367c35d8cc70a210a8e0f0800107da295453985f7035e0f0c1f583db05160b3c13788cb1816051443786bb01d60f5c283855510da01443f783ca84bb17dc66f81c98d761ae4434881905be38945c941af804600041f683eb14aa26041e482ed01f629ec44a8b7d14de2b6c340814508a2321c69c87ad08ea124c28284fb06de08741b4841b14d50406a078339162d010635a820c804710f41f5802300020fb44c08a5515ea1a8429983d6804726bc53d400180820784145802314e600041e187e702020fac693828b059e015c1e4865502b202ac0d185d082b3044c0ef8c8502b2194c0e7417b8cc23082080ca730a86260439787110abe2bd422c8b33016e1a8453740b78fce1d7c4118bdf0c12182c2e586bb064101060f0828b004600041e182cf00ae01040ef81e30caa1f9c05583eb0e2202dc08084f70ebe14bc655410180020784145804103be078c1e187e70156157c08083ea827324dc30d40b78002078414582cf004629cc02081df03c60f0c3f380ab07d6195402b853d02f615ac2ea863b02723ea405b417b80020784145804103be078c1e187e70156157c1f584f70203040407594ad20b504060f0828b0082078c0118a7300020f0c0ef87e701560fac05bc10107ad02ae1458655059e015c1e4876b0a263eb4879852f00360cdc4a882a480830004020855f0156078414582cf00ae0f2432a845b02b6039c58c928b08ea02da073d0a50cc902de0f0800107860a2c07588cb028902ae020800103c20a2c0118a730abe3124335404183c20a2c16780010786) (ReplayFast.packedGroup 6 0x74e1a089d115ce24140e9856e8e9b4b8c67f853b00d90b4e10e82d28e1b0cfc7a788230c1e030e19080c28da71ed464746c183220dda352cf731e1e20aa346c7290b121e52333ca6114c646d46fc466590661914366846c8cc301dc58c4625a39a0602077c0ef1671008615d8fa71cba00822fec90b1c45025e0128fdb02fe025c5a58e5c8bdb416c55d45138252507415044bb9bd23cb41ca446d9a2643f467f442180b604a4153441b8e221fa45ca43eb8d321dcc55e40e38d4a038a1ebc6b70d9d0f2e55e8c8715750f0e323810086cb2d1c0cc432780f62c5c1088cb50d6a195a15ec789029d068e1ac91af012105ae414872b0e523efa04dc58b0f35022e11e91fd1e1100de01b8af280471034365913511c20422008c5930e521e52000c1a302da004401182cf02d600040e6809b0f0633d408f81451a1221543e780a50e464b8c3cb808b0f2905160ef832681cf199c0f380e71aa504065d2837e8137068c04d8145000231640e640e7834a17b2024c04901cd026e0d1800110ce0bac5ef800102d6068c0088023059e1c8c3b58c09080e0734433805702da0f243f38d090f9e21b423a809b0422077435a86550202078c289807d21e608b62c58da88203133c22b85ec81371dac203805703ce199c41d83cb00f900060d182cf00460044080821100021a043b983c2800310840d1846d07860f5c20d83eb08422bd40d182cf004600440b58057000205b419f83c9015e19ac03e83390caa17b42fe87e70a4e08b404d86b1057a209c43284bb1fde056657887ce81370b3c210866b00fa0f24011816b00ae0ce420d85fd0caa0564167866b00fa0044293822d10ce2bd40d1862506ca026c21c91cd0035194e21c91cd02e910e64148729002a10e204dc66b00fa026c2478175105246ea20dc421059e008c0b583c9080e01f40f1841a8c4b32d40a245fda83a512a2f6c65500ae446463f442183460b3c008816b000205b419f86a10cae16dc1eb86070842350408f876b18a910860d186a107ae195c303800102da0cfc5b4814482eb0afc2108ca10cd24f7a0b5c16b078603ec0d181c502ea22842f682108be7164465045ed8bee1f9c167826f19be17560e4886c8b5723c40ec43cd8fce1ddc0528ca484632dbc30f4175834605ac1e180fb000205d422c81a99db21f3a0bac01110ca03ea0b5c0fb002236d417681a301f6004434083d7038a181c000816d067e331408f81c115ea16b42db8e29000a0512080cf55020103ee0d181cd01f60fac3d981a881f703ec1e68493034607340e2801100460b3c0b581451a6e3ee4108416b8e4615042d98493106627ac279888f25c6077c089887902d601f42d584310b1208c40ba44318e4610c22d5c5ab0a323be40ba4541858a20043cb453193d62f2481544318f3610c465b43fd9b42058c38d877082c736843b0875f04b231420b0c16302c205942b4856f0fea36843b8871b0a621d7a1e6c1a304ef09dc0e640fb87861f9c07d42fba0fa21ac4b4886c81f70bec0d181cd038a150407d81a307861754000816d039a34243e78011059e0ff42d9916707ae0f343038f1f0ec90ff60d183fd039917562f681a3000205b40e68d090f9e008c37282cf079215e40a28cb510da120424181688a83068c000816d039a0f0c01182fb059e0f2468487cf04de215405287b3023e15e483e886b0d7e1af42a045d1817619e22d9c33908aa0afc783457983ce15cc650879d08aa4a2a2b9c5910cfe1e722a0c8550f7602247cb4331921a254c198808507db021c36042fb8786068c000816d0046084417d83ed0d761ae42a08571a0fa1b3a2adccc10ec915060d1816d039a083c276c8550f721eec6cf856887db071460c8210873741f4380857910d50bee0e68d9f0422048417d86bb0d7241f405142fb8422048483e870110d61fb405141a380020f3c0098a690fce068c1f583cd11cd068e00083cf07da299c17d839b00fa06140098a690fce068c4be8d071db2279483a8b0a87db13b40a282fb073601f400083cf002629a43f385f314be349c335439b80020f3c0098a690fce0e6c1f6814487371c8c00083cf002629a43f381a3087a25f46d08ed920fa21b452b84750736120c6db87610eca1594365871b0a5e1dc405885190b1213d217dc2cf00020f3c0098a690fce068c21e8011067208ec17d84ed028a0afc5788a5689db00041e7801314d21f9c1f6cbd3079b0e6c43643719a4e196a0d1c001079e2164533801314d2008c1e481a314be079c45087e710da2bc423a8a5708b2133a0d1c001059e0f3c0098a6920fa09bc63787010d9602245b589110fce21b4711839b0b910046008802281af120424188b680470004145854102d900461e683c30022068c01181c50f3e0b3c1b880d71372084206bce6301ad0f36008802307d60dbc0e085bb15e9068e011816d002200040d182ed079a05143e883ed033212c6350846d95ea07021f6c33f0c2600121e6c1a30b420dc6011801107d60dbe67a81cc83470b3c01180110346035c05082ea81af035c3e841a38786008c0b6801107d6000410882eb034605141a88cd31b7e1e7c1b4865b03310da6107860b0c12241c82d87390d9208743a68ae283470b3c000801107d6008c175816d133612c41eb866b01570cfc0574023802200041e780130c52008c055814481af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f21c6c0970c660e342108bdf0972025c00083fb16661a7c35c83090fce20bc9954513950e295c3f3882e897329bc76c8a80884334bc0becaa30c0e05f21c6c7770c66025c1468653048b181c00e817d80022aec5398a3114be2cbc19f902319c900ee04b8633048a05f401d83f3054a381435a866b0cae01f419c823908410a96234835517721d24613403b8c66091401d85fb05431f443f383b915e2340201dc0970c66200c12285c702fa067402d8409051a19ac32b838d00fa00ec19c84110d6211d443188271fde25ac289403b903a00ec43587d71d0100ee66f803a848b0a8412283f30c66016c094866b0cae100c03e94330b510a861508777012e18cc15243d7942217b2152c2a51776007493f42a5927a2a8a150c24507e618cc02d835517720f5c61380fd1d7e2bcc25c812928ca0a92122c0970c66200c32b866b00fa266c57a8339282214b402d8653033a2f7c3588863104a21a4058812916660fec000869f0d7621c41228a7514de29547bb85b8848b2bc487487dd048e0914150487180022a1c52b8cd914d62a0453f888120fa314234fca730d3e2a12434c59327f1218e31c863d032621867db831e8ca711643358657133601f415f83392822194a401c80315460a3493f8bba9007200c63d8a311fce28aa401ca5f1fce296234eca731db22a12319c65b0d3a18cc389c6a1012a209c0e546338c66025c389873d9c0a1ad42df471398d2025c31983fb0d3a150c32386a115ea2c64351885f0672137ca0880b117be3d0c35f8b8d0d6a3ddc55d8a7314be1b3c3f2870c8c6718cc39e865b012e102458c82d11a5e2af43898a5e8e7b1a741b1c64716321a8c26f8363074246ea34ec197012e1a7433880970812196c58c880d05a21c4c55e8fe715311c4e3f08d2715764b5c69c821d01dd1a7604b86330ce338142df86b50cb516fe2df8a848c67505c58c4495892a20dc1f3869d100645249914495906e0f9c4ae8495098640fc5e68803105218cc722461b88d232cc58b43bba8060eea2e1ca33144a4a7c513404b87ea012a26cc8711549025e4e18096882711a486043b9a4fe1042060c3470c0e059408280d501810d3e7818770861f298c52a8e0914ad025e0508096861329546c187e70ec210445ef81b9107107c62838c810e7a036450a40978d32228404b8309155a2b2c5688713061e29a40f88862861f1e846c08213195d0c2604b83990d321b941848aa51d022b141878a611d0a1d7c5ef85cb160e232c18681b912da05a43038e54861f0c245628e810d322a944cc80970c6a00849118607150e0344742861b10461d7c5ef834d069e172c26c8831118a232a184c0970d321b9418783b91d0a07c41848a631caa2a249bb8b550c310c263f08d39190e1b244658cb5167228140f7830905aa104c2cf43b9954e230c430887127221b244658cb51502170c33881b908fa05a2187c6351b020f7c1098d39154e181c74283b8812f1a6404b8aad15a229f41878a69067e07c45b4430f94fa2ab431a80210c0e3a5454740978d323a143f38ba1012e2a9453a8ac5119632d43af8b070372172c41c40978d320c3c04b886903e22192434c87103e3181c31a4097861e3a149188e85061e102404b81f119a629da187c6990dca18d4010886517be104435f886908f63ddc187487590a60364894837905c2113a438caa714b60a3491e400790461b3c36386cb0fca1cf40039128812f298c78c91b51a72205416d8096877311a41428822861f29dca5683b90fc20c3a434ca8914d61f843d08f5b20fa0c3a432caa724fe232a431ce55136a2a3c52983e725e107c63d081f090c32a9c0198a5b0e2639540f8469f9eee417423d86f280431a7c05088a10042200242bcb531545214638e884990621cca423c73310771adc4b186ea8e67237c3678109175d0ad612b82b48ce71ec45b2836c893f2a944c68aa70066052a245cf4f0e66208a15cc2b909160dea183c3071045117e0138a6e860f49bc19f8345295a0c1a1ebc45f216208bc24f43118d660f5a00ec6b50c0e456c00e86170ce60c447a184db12b51fde1a085b98e2231bc4408823133e1b3a278c5b9042e2d3a05ac607016905de3c5886102ed0db63fb87ad0e26220449b8823068a13c430d836d248102d630c80b51f3920e64ee93648c0320dc86a81150c011fde64987f6905f14cc4738711073f1aec35c886d016e0e7c186834112d920b63e187970f2a272c95d8f66805f00c4016802f201a25f21fdc3fb12f9205e33586571a622faa408cc8715c61b22406ca631b7e297a405c6cf1192267c9a248098fe62af2400c45f10c91e2e3c5866b17551c0e28184f90e051ffe1a284f1283e1cea3fbc7ad0a211ec6303934484c329041308a28870b06e41c247418c9e18e2381c7b10a2114262d2874084b71b3c363856918da1c0a0fbc1f704b50c3e4098c8700be142418747f3910203ba0f8cfc90f5a03ba04bcd39140a07c4077402188be0d5458b8635230a008404b80e90f991d063a088188fe3181c71f47ef847a04fa163c2c700d9001600286348fd71ce45a7803a8faf1ce4112821d01de2a6462b8aa681df32d446587e120e206e407747d194da29dc7ad8a6e8f9b50cc07e8fda86870d04220818d06f104c619e8cb681a7034c082813082670d0c09947898e464212345c68b1a25) (ReplayFast.packedGroup 6 0x12341ad8fef05521f9c59c83ea80772af420b8b3880570d6c24691bb1631008e1a387111eee208c83086090045001e0158a75000e082a015c007007600ac03f80670542019c00380970ce1019e01d802b00fe001c09080b500ce065c637817d14d629bc5368f770c82141c2fb86c70aaa22ec02882791e2d05f605a8007005600ec03f819718de019c09083d302f9019e05a803b005601fc003819718de019c4c08a6b14de29b47bb86410a0e17dc3638d6b0c3e1bc40c68c6c80cf01fc63781210e0241f418486cf00ce26145408a7f042f3c5c6628217133d0c26637817d8e0241f436388bb1db2014454088b514fd02d600380970d3900ae003803b0242025c0008b33005e02d40158e050d6a196c432830f02fa29dc535824591a60db2015c097007604840038001166600bc05a802b048a29ac52a8a6f11a63ddc3208c6f1102232421f822511590b7641181f11a39091604b8007000200ec0908b33016a00ac0bec02f18de41f482e86c70d9e245476c8a57048a2a0205aca73150a4174033c47b017a2bc2015c0eb0075001e22c803b012e001c0158e811576019c03f83f5152e17dc40c886d065611d45844067800e00ac5628a7524de170c562809715763a0413780670cb60a344368cb5016a03be2fb81c8816b266474280b680cf349c55d402b800e00ec090809700ce00ac03f83f506aa3ef49d48c270426034469c8a99154e05f45a7402b8812000411a802b09b202d4077838c816b000440680b50ce629da015c001005e102430983710cb600044068f43136a00ac53b4067800e00ec1ff806700fe0d547de93a9184e084c14680d11a7207be54c87eb02fb20746404067800e102404b800100ce196c146817d14ee16a452a417d812e102400f80670cb60a34077c02f18de41f438086c70c621b3c48a8945048a204453140679a5e007e55e841725ae297c3d68b39195e07bc07740078076025c0038abb00ce0b740038a7500ce292c1e98999081200ec090926f14c2007c32d8aa50a5a1f9c7478da104a6207438d8481090615949a288490d8e245443a4067800e194c00fc0971a5e2aea003c03b012e001c00f800105ba019a00fc007081200ec04b801f05ba00bc0be8a55026e196c53787e7105e2f7a09bc6b5026e2eea16ec45922ee3ef44cd8d6d084e0d7c8f0847519421b745dd8439239905f604b803b000e007c20481211a5e196c0be42838a5628f20bec02f18de41f4380817d0d8e1b3c1848915048b0cfc440899f268a208c43a87e482fb00bc522802b14b5007e204812110a629cc4ca8a4900ce297c19f822300561fb402f88130f6a007a033c07f02aa3ef454a8aa304263c5a015d07d10a60cfc8cd822312b21b1c4bb8191122a113c16e8c6d00ce0a0c40d8e750a9600aa003c4590076025c3298007000201fc0aa8355051a181c2dc8cc51529001e04b8653000e312453940078ca6102400380b50ee60a3205ac6b50169001e01d8097000e01fc0aa8653152a2df414640078076025c52f80eb012e0a344ca87e710d6194c8cd833f20fa1af43f887b10c0e001a01dc17d007629d4105ced9150d00ee04b803b02fa082c5358a73048a29bc63786411eee1b2c5b586cf144e28fc4c087e70e22104447384f11dc201844cf916d1171091604b820b0ee629ca105c09702fa082c34e8bdf0d761ae425c8ed9048902d6380839b17ce02d2105c17d082211ec5c68bde82fb082c0be841514ea167c53b441582fa00ec20a8ac50b8749745254415841605f401d859f082916e630390448b3f232c3f084750ef22ce220ac7e71d0a19ea1b8ca49149a32d43f086c9190e1e8463786b5194a4882105c03b02fa0dc4105438d94ee4ecc52a43718076025c0be8235081238741b884d907f6108435d86b9071a3a045628a3314c2292c43680df1a2a12047b5880a871b0e3478c91b514c6199c51e8f2120fa1dfc39c87811c9e085c2cf438d8b524baa1b8c03b02fa387404b8235071a3a041b8438d812e08d4208802f0cb6120c24086b5101a3d0c6938cb507360cfc3638feb149a25642ed86ee82fb05f420a83a108b236dc1c64415807605f420a8a7514de29545138a3f01be12dea298958882b2f7c01d85ed082a28cc5308a4b049e317a20ac5ed0076387420a8a251446088c76685c2882b17b45ef8097007605f420a86b91c3a4aac83e85b9096e0c222dccbdf012e00ec0be84150d7638749558a3d067e16e22f6c03b02fa29143f38d0519c1171e22c8355102e19ac32b807d057e46ec8f084b5243514b63f38264882b2aec5398aa31462297c25b8a48871b0d5457991bb01fa0bd20bec15506c6065a01dc097007605f45ef86330a8609bc5d0869d0d761ae425c82451eee1b2c47e8ed914ea1f9c38881f79bde07dc05b424597422a1c5358a290fce36946f7806113ba45b412d417d82fa0fcc3198355184e03f41d08af282fb025c31983fb071a05f42df85fb061e219470286b50fce3a1420a852c82fb025c0008633071a1024146824508421ae40be85c71e3229845318a552722204448982fa8b8f025c3198001071a10241468245084200ec2a183fb0fce3a1429685a924de02da2d4c7a10f5a1fca296c82f158910861fd8001196a29dc51a8a63067e21cc8188ce528fe0b8462e424595762af496b8a5f0f5a20220bec2451b7e)) (q (ReplayFast.packedGroup 6 0x35406e8f67042629cc8be87e704fa10446d0832f090609ea0f7c3bf012e024c0068cfb06da0f2c35c86bb0d620c5c00387e70d524da40f7854307ae288470e92ab1e060fac6c78a77147e18242648bd287d71cbc1f5949114690fae06f8c5f0c3e08c4304850d20fa24aa1ebc14d14dd07be32b878b10be067409f81ef0c06218c4e58825104e1d3c7f792bb187e2c8465043cb996a108455343bf86da025c00692b686db0034049809719f6001c3e183170ea6195c1b18a411452295c53593090fce094c3b0881d18bd0d8e39181750b2219fa1a7c21323523d9a18bc0931a5e025c187ca3114be31ec5514093800e11bc32d8093001a025c3f3880d1a5e29cc52490e125cd024e00387230f86065c29082f10d42383c32d86a30126423c3124303800e27cc04b8a5f1ba62a141b1813e801b001c0068469082648b41ac846f034a3bf2006c007012e003418b86a906da34bc1a786b104da0c0c187426d873e09b2181c3171a5e001c181839f84761d4a181c097001a0c5c1b6834f0d62000469783fb0d521f9c137800704da2ccc4328411039217d42fb839b0ed60c0c3a8870f016d0c0e3cf8bab102a06141818ca917090e6e5368ed914fd09b622c878b03de1dac42f87530cae1e1419c93bf0a4e09b405f84b51b6107be0ce886310be195c41287570a4a4aec27481ee86db003418b800104de001c75383fb08220fac65a8c6f0d7607242fb86e714b229b451580d318020cfc19084e308990d3e702842105190c5e006809714e6265455e841714be0cfc435871908222da40dc84811b421fec161c6cb13a205a20fbc213182d0036006800703ee08ec697875283ef001c0a387230f86025c7b38e410ed6067495d8da90f2a1f742f185e11a4e07be430863a828f3a9c0cb400d812e297c04b8a73067e265400387c320fa466c34e87e70b66194c6d08f431e9e2c64365834f1545001e003800d06a60f7c0a381f703de2b1461c88ca83df0034234800703ee39940a38d810426488c06881ef008e03fa0f7cd3903de2a9a0fbc147000e00341ef8d8106a611a404b82c303ee2b144658475106e261c1df81ff862e474a0fbc097000e00346c08213028e0b0c1a98d6d00ce0e840fb883706da07fc1d1436d800e025c00684691b020b0c12182ef0742261a1b0c8370acd0b0e0a38007001a20dc234856683ef34e45444147800e003416181f7001a001c1ef87e7028d0b0e0038d8124460d4c23480970ac239944cd82c31ada0c241198e070b5a4fa2184cd6d01d2090c394807b0f3616642c940ff81fe2cb486a42c388d2001c2b0899b1b02488c6598361045e16b4074872926ee45920fbc3df06a620dc0be8029805237b44ef417d906e360491186a124d608020a3c353106e20ac3948d5b1799042e77e852880cf12347f7400d800e025c006810b028e019c7408ac526ee2a1c67d8837022a40fc6938695225a190a0a9c115207e349c01dc6950075051e085800d000e025c55d92d702a6192c32a83d68217001c006809700ce2aec530810b150e3b443f38bdf0d6220dc08a886d0c7a072432a8ef48217025c0338abb02fa001a033c00d00ce001a039c1151856051481f82c280cf303c01dc115106e308c321401f8fce0e7c435400d800e0e6404b803b003e266455d8a3314c22a9406f8e5b001a2a1c0178e81158a32d44658c6f0d7625b4712830d016a292c1188d151ed61fe47818c5f16061824277400d87b6037c7688f770c8231d41a08c6f0d9e1b1c365903119ca23dc45d88e1087e08a44ec800d0c3e042c2818ad8805f12344df835b2376051a00fc0970076001c033801f19f601cc246835b09b23fbc154802f1e322ce4531402f877616a45aa84b71499007e04b803b00ce007c0038d2f016a31bc208802f07de231448981f710220a861ed8a34805f025c01d8067000e007c69780b517be10446378ba105422314017891303ed02d61f38459091a26fc6c3817325161b62017c64118de3ddc3678913005e02d44698309048b0db451a41f794c6203440840b5954e230c6938810803f265455e8a3114be2a8c00f83db0489019e04b803b000e019c67d80b500e605f624689bf06b646ec697814782e61b62039c3bb22464c24514807314ad02d61dd8a3114be2a8c52482231d9a317a033c097000e00ec033814702fa150c5d0826f073231bc05a83ef1eee190436588fd06e207dc1c6c3410e2202da1b8ca2d07b6296a05ac097000e00ec0338c6f028e05f42a18ba104de0e645ef86bb05423ddc36588fd016a1fdc0fbc7e71b0607da184c34111a6037c818843f118d02d651680b514b50a862898a8082fb2f5c297819d17be20dc6cc414788b20d6c32985b90519019e13783991462297c55183db11021f9c38884111bde2f7c3fd830d03723c3201dc09700762aec03387671589019e01d8007012e0a8467d802b150d00ee04b806702fa1dcc4ca8abd1462105c96b8a8514be00eca1583db07964e443c885a3028e102c4654279832e09e43239323163214f403b84df173505f60be8067000e0e6404b841118de0a8467d8a41209e082c5ef42a1882211d4003819704f30f9c3238bcd0cc2137a105c6bb12d905f603380070732025c4ca8a31150a297c1ed8ed1016b31d47bb932d0e22104447387fb117211fc78687b52139019e003802b000e) (ReplayFast.packedGroup 6 0x16646f885e3192a0c7a005c163001a3a8c1348163073202d40058007012e02fc67d801f14fe29042fb8e8307962a2465a88cb18de082a05fc0b5012e09a40b1800b000e09bc14e87e7017e21ac1f5886c817f116424689bf06b605cc03386a917561d4c32b865f04764efc15d80be853b1f0c391839f069d0a5e2ea8bde84d3025c1348abd119611d40b18303001909a604b816300160034003839f150a3ddc3f38bdf10da11d423f8169060a47e20b1c269053a02d404b816319f60a5c005800d0ea60b4400083fb053e0f5c1c48b3514a90e268ad8c6f119604842108f03086a113c9128388889f31bc83e8733116603849a28f6b133d10864658cb5147e29140e4907d11664d144ee8b06853f00041fd854314ee298c5268aa71e060a7c35d86b90fce19ec38d825305fe172214fc33f0dd21bac439896313ce22ca134c29d016a025c0b18cfb052e0004006812104d24c249bd8a4114d629fc52b8c6f0e02232c2fb843484d302d404b8163053a0a5c005800d0242001c3c587530cae217c301829f0d621aec35c8421119611d4354813f2912483413489cb05de158c19481790cd2005400d853f0bc910d674186f10712028c19f89e68843000453b8a63149a2a9c74e833f1d061bc44f380a2853f32d468c429d82c60a5c14f416380160034003830f02c609bc14b829d082f38141cd841381de104214ec001016a025c1fd8163001a0ffc14b800b000e11643c5828d0ea619ac32b885f04760ce49b786a90a4e507415d829d009a105c5318f030825105e65a88cb0d6211d405f44138fce29dc54c8e9d067e337c40c85531b421aec6e48c5082c7002c0068007061e025c52f8a73067e02d45518297082e2654000800b152a41743a98f0305a22e1c0b14297800e002c1cf8b33000202d40068097052e33ec98482b71482295c4c28a6b0796150c78187e704a6338458f87650e36120c637832087970e7c09f9064873f1f0c3a9865706c50a5e1ff8297061f101c3a942978ca61f0c349872320ca0e6c34e85f7052e0c3c3a9823b067250449b89088852f013414b89db0aa90ade95c8a5e816b196c005c00b016a34bc04b8cfb001a07be9bb8a848017002c006809703de0adc69783ff157a2a8c3038b69067a391ca154303907e47e215bcd2f03de002c04b8a73157a297c19f885683df001c3e180b5001a1c8c15b937703dd0ade203876b00ae1e143a787050a2a04320f7cbdf106e0454358903f0c861a942d8939a816b34bc04b8a5f14e60cfc0058aa3132a00047a1907d20ba1b3c36589170d3a1ec4303833f081221d4245400b812e00340f7800b1a5e105c05a400b800e00340f783e900161e343e1827b13961e5c3ee80b483df002c0f78d2f053f025c95b41ef81d60032005c00d1f32002a05acf3310d5002e0038147012e1cf400586b5000e051c1bf8d2719be4c52005c001000e051c1bf800d0242025c5398995157a105c52f8a95067e192c7a1886b0016189c35f83570a363aec05888490e3a058a00fc2af053d00360068007003e029c031cd8107be1eba00fc09703de0034003839f016a33ec18180630a860abc9bd8a57150a1f8400f42af937e0d6c03381790ea619a415b82bb0f31018e181809703de02d41dd92ab19f60e7c0068007053e4dec9848a57150a28a45208a7f0fc232d46378c350bee1aec0eb806310310a7e4df835b00ce05cc4e58bab027e483205ac39f012e07bc006839904de1f9c18180b50a860a7c15781f312fa296c5318a570e322f7c05b86bb0d720d345e98f771e1907ce00f834108260f2c1ed9031082210fc220847f08fa33945c08c6f119207cc05b43cb92ea0f2c51a441587b63c12209c341154e10449578bdf08fe11f435c862117a6102e3088f0c803f2a244c28a810e32007c5e942af957a2a1438c8bdf082211fc23e88ab0ebd02d6181800d073e1f9c137809703de0abc05a841117be0fae0e485f71d3a2f544c48a5914fe0d041e5c719016d0a7e1f38459091a26fc1ad80671b0e0a7c945854705950e7e04b81ef001a001c3978303005e0db467d930914ae2a145148a4101be3dac1cf85430fce08c430f8f0318be1374277439f9482295c06f89850e461ddc3978853105a29fc3ee8c350bee329411881d705be1f021b6c02f06da1dac1cf8e4086db1f0c391834f8ea619ac32b84fd257614943ca8da91be2178c864831e861f2bd423584c10136162c58692f705390c0e04b81ef1a5e0c3a0f7c00708de07bc32d42af957a2a54208886b03724d841558a0a83df34bc0f7800d000e025c55e841714be0abc6e9886b150a1ac484293fb27950abe20b8abd073209bc1f38f4310d61c6420881b908ea4d846008bcd061a3c342978e8912da0abc9f341ef8cb6001c3e18723028e11bc13d89cb0f2e1f7469381ee84f73d9c290819683df001c23781470605024e06f834f225500360038097001a387404992ab03de09ec1b683cb077e38144328c6f0d761f9c9b484111eee264c4628af10d8e289c53b8e5f1a2a267c8b6859c877f11a425f82a506aa12d41df43cb88d22af42df88cb06aa11d41dfc43501fa4a3c3a9436d9a5e4ada13dc1ef08d2025c049800d000e09ec2e383178ea612bc4f1823f16ee1bdc1ac427b9a5e001c04b8093001a38749558a7314622924551907d0c0e3d0c30b861909ee))) (q (q (ReplayFast.packedGroup 6 0x1c0388a5314fa0f4c0088097155a0034397800b1586181c72d861709ee094c92e8ad128621c8c7b3874f042604fc13f827d00fe0cbc51d916d024a035409583ab1eca1bc41a485f50b8901c60038011155a00340058469012e2b0c4d4826f014e43040a4922d188629f41ac8a9f01a22a3c26b8e5b00e22b4496687190c5a36845b085fc80230034237800a801b002c04b8007159600349118d8107be03441098011155a396c69c8ad1012602e43cf87530cd608cc184810a812711a400eccb30ea500466c0821307be488c2348e6501f234e4568816b13362c6493c82e905de47340de400d800e2b2c005809714fa003452983d3003a2ab404980b90e224974129879f19c22b443ee880f0cae004413e835904261cd41a54093812e001c00e8aad159629f40068a5307a6002c56189a916fa181c72d87f1153e185c5bc807f0a0228ec8b680d5017236940c387b700cf1adc62e401d803a196a00fc1e924a2080c7c4401d800e2b2c53e800d14a60f4c00589a91bea1c4492e825319c22b443f4819702aa150c03f8a8f14760d1c7188f651e9e14dc23c810505fd0036003800b001a196c55683f308d21d4c33586570472100c1c780d106b2187c77e807f0199003600583f3000e2b2c2348097001a2ab43038285203e02e2006c0071596002c04b80b90f422b4438981968017001c04b800b001a007495180670cb6007a033c01d001a001c04b92a306b6019c4e58a6908b2002c0498aad0c0e31ec30b8a3b09ee0fa43c685830eae078c5d54093803a0034003809725460d6c03389cb055226fc246800b04f62b44966906d160e1e7c123815f06ae4de441b83c6803b0034005800714d2025c00e865b012601cc00380970016003400e8a691586196c5568093055e428c54789a914760db41ed80df19ca40c456892cd11a62da411882e1160e14440f6893681272ab41378ac313522a7c14e85f715a24b340bb82df10322c1c6e68a8f060203145c281ed06f900760038a690016003400e8a9f1d4e2ab43038c5f00e628ea00ec007012e2b0c534800b001a26a42fb801d14764ddc8518093155a181c3d88f0319be1bc424586b70b55024e0a38c0327f62b4200ec5f704de26a463d901b155a051c56892cd160e0b7c40c8dcd1d5500360038a7d001a2b44a4b8093003a001c0068ad114fa002c5348097158626a413780b5155a4b343168da1018a0c3c54f40c58bee3e0c6e68e2305be242c5c28937268902d6049800704e5024e00e8121000e00345688a6914fa000404b80b50126525a05ac33f158626a455686071cb6036475d872110622de44234093800e00345688a6914fa0cfc000800b012e2b0c4d4837f153e4b345b4862d18023684821860f12c6314200ec007001a2b4453e9497012e001c5618a691476003453e800b0e5e26a4137801d155a32fc06f912b05c24b346d08231045223d447d8937268a16ba00ec65b000e28ec0068ad114fa525c0038097158629a463d8aad14fa0cfc0068ad11d76002c4d4837f153e17dc80d92cd16d232e46d0860f0dc500360058007012e1f0c391801d25460e7c0068aad0c0e185c27b8f670eb6272c2d691cd0b3232844c7400d81d6003200ec00d0242002c39187c3000e29a453e8001012e2b0c0a38aad003a0c3c038c7c3073e025c003814715862a7c3a9866b19be13f435892bb187e2b9418f8df12191007619f89a90f62181c72d861701b22de441d84f70e9e1dac54f85f709f21bc442482550145003600587230f86001c53e8a69012e28ec0498aad0cb6051c95181e508b22c6435082bf0cfe47346508181027a057c6c382ef0995002e0038097001a002c00e9377254500760038acb003a2ab4005800d14d201c44d4853280e301cc54f401d800e2b2c04b801d01d600360038acb012e007404b800714d228ec0388aad18f60f6c0058acb005e428c0064071812e001c565801d000e025c005802b04f24a8a005c0071596025c005801d95a21e8405c400b800e2b2c534809714fa0cfc00089a910a6002c09080b5155a00745298cfb04462564794837722523b3407082dc803b025c0038acb001602d4556801d14d229f419f80011352194c54788d3018a01c454f413982063ec2038c057151e234c1ff833f15962b0c4d486550172463c6d287b518da15a403880d11aa6055c0e8810318f21bac4b486f080e3305c03887350271031667788231c7e07c205ac65b003b001c534809714fa0cfc0008ac301d62ab43038e5b01b220ec5bc812113522fb4399400b812e001c51d8acb14d229f419f800100162ab4006d4570171002e32d8007147629a40008a7d18f62ab4003809715860cfc56589a9032e150c388883b16f21c32003c007001a002c00e80a72446360411b868301d10076003800d0016025c03f801d016a03140b1846f041604fc3f3839b194a1e7c906823f0ea5058e1fa8162841703141fa85bf02c7195ca4740c587ea11a439e8ddd06aa3ef4a4786c5184e1b0c03c80c4816b00340058469000e430411e922d1886390c4148f7f01a22eac1dc91a90ead0076006800b00fe0fd42348121000e025c3bb846f016a00741cf813f095d007605f86b5003a354205fca731546292430383d30c3203441c8835504962a1205ac46f08d21c8c3e190c1047a310c1ac8f7f1ece4aec28c8ae51b52) (ReplayFast.packedGroup 6 0x1e0c03884691b0200a4421886d08ea20dc4c381ff0a7100a60388353000a36041ef883702fa03fc0144071800e047c002822102da0044030c9b5040d012e388806118c61cda024c7d91b0100ee0038469038100761508a62802f32842684005800e001423481c10f06005c0538c43005d005e002800708d2070400b8783003a0294421803b00921c4c6598b188093001c28282108077001c00e800508d207043c18843014a005c10883f3194a071402382a506c200ca00ec007000a11a40e0801704221e0c6978653003a00ce3c1802f8f9e00ae3f3876e802f1a644e18005000e228442d83510c6a066401086070c360e1a002c0171386005c0508007002e081c08f802b033200147ad81c50c9a1252002c0070056005c103816d03c20cfc002402b8d32005e0038017112a165c10382ed0e3205b405581e1067e0d9400b80070961005e00b80070f06004442180a5042205b4019802b033200bc0398504805f001c10386a907ce20dc3c18843014a08440a7802f18f632940e2876b106e3da465a886d0d6211d45e687250a76145441586430eaa13d437f811d076e44542c682cd0ada006c14783288067005c00387830022210c10380a5042205b401586a9006607143b5803b07fe0c9c203807d03c6012201dc00703c21e0c01d80439c121f3a01dc0070f0606640a78c7b1da609b2019c007079a081a015c007002e1e0c0088843014a08447538504802f001c08f87830022210c1038211002e066457e81c502da083c015883700e600bc1c687ce805f0f9c22c848d137e0d6c88790a71fde361c94582ca8057001c08f87830022081c00b819906a202940b681e1067e02bc1b48cd2802f001c00887690f05004600b800700221e0c10882671a5e0e7a013cd330f9d005e00880070422005c0138199000e1e0c133845906b616e40174027802e0044003802b04cd005e00380110442047c3c182c103c100460038783042205b40068011002e009c03981c51fce0a72013c0070332053c63d836c802f001c3c180110422047c697802f0f9e20dc00b8115022e00ea00bc00702da00441088783001a066408f8d2f005e1f3c1a0820f002e150c6a0860b0c1231bc32087e2802f001c006819902da053c06f811f1dda0712008c007001a06643c1821102da07843f380111a4e0e7c0d44011800e1e0c19f811f015e194c0d4400d800e1e0c3b98210800f00340058469000e2d6c58b82f30946270c3ec8d81112a216c7dc88330d9a4bec82b91030bae3f840218642801b002c0088007112a1184176800d0b32068402581a5244611a403b884f16b620cc2cb8227004e20ac00b835909d214540ce846d0c7e1b84302402d987a0f5a013c8290e8a336a00bc007112a165c419801100161184176882b06b20e043aa813f0a7613d427585dd0b2900360058007001a0f7c5ad8b1905ee0bcc21692cb08c211a444a8833002e335482b846d0c86485c31186052569005e4f586e109364cc2008c007001611845ad889505da0fcc00680110b3201f424383b28023001c005889516b60fcc228849b093a006c2498469049211c40d28829245a4be45a28e1325c6221a006cb5b085a1562005c007112a165c4198013001a0f6400589c300221264696843718e627ac36f86e112fe0c6c268843d15ea37ec2db8b29110a0dca008c007112a165c009800d07b2002c4e184c705da009c01983d71cb6181c01680e101be036400b86b100222cea00bc2ed16f2165c419888b08ea005a008cb79002100ce5518b531579009e44a8b3309261a3a008c6eb1076028c0ec8fb111da2354084400d800e22542cb88330016270c0558001098e004c176800d20ae222c44384f308ea440c5998b810b7a004400b860708bd005e41192af18f6185c7818791025e20ec1d381f9109100460138a72801b001c44a800b138602ac4f5849b0d1e0cdc17e86b10b2e0004263801305da2ed400686070c1e18345518a6f154e337c41d8c0116f20c82006c0011d262de437581d109a613441ff843d08b2363c158883b1ebe4abc62f80a28017001c006809d002e001c006800b00260bb421b807107b22e8411a80330c0e317c3d88245002101c641a88950932222490b8d2d0bc6201c18d8681168a37ec0e34017800e005c0064011954a317c519400d800e003444a866500e100360038833012e3a14005800d17ba0992006c00b012e001c009823517420034340879f0c263a141768739279e405c112821d149a00440a1400b800e002c04e80ab9a5a20d444a84991112178c00b9217100e0eb419b921f294245ca04bc5a1000d002e0058071800e00340508e8500260bb47dc88330d9a11d4249905708be2ccc5a3400d800e00342d08e8500260bb40198607268a0c1a019c033093e4f04652400d800e004c1768abb14e602ac551400b8d32001c005807125961a045a2889510660032038c00705da2e84340879f002622540388833002101c63098a9702962802008c895194a330c66f400b800e4b2c1568b331d0a1a045a28895157629cc55e8a851bc620cc005800d9d32191c350907b08da41643ea400b932a1e7c137801305da2a5441181fd0e6e1eb44e88da51802243c2a28f62800f002c006807100c6025c003807114a60034005846914fa004492e8ad1016b0e7c18b409387ea078c079815a8023)) (q (ReplayFast.packedGroup 6 0x2164249843d019a02d454b40cd800a2b2442c843d13323d5c6838d9f0ade24b42b48cdf0bee1adc188806f0a1e1bc47c181d11a76049c195832d09962ebc52583e714e902d66db86471d3202d45e4874c816b2c941858c1080cb000c530800d000a2b2c9a8806515761044564886b03721ac47ab86450bbe341c6cf8f4313b241f4186855f0eca20dc6a64065800a1044564886b03723d5c4cc8c6f1b3e07ac4ec80278ade38941868b6b004d012e00288551591000e0028cf5016a2b040668013001a001430982ed01fe1ddc9968ba10e22012c03280fb151a0d0463a88231e9e000c0e940ff800a4cb45d0871124f6275491f8acf0c2a1ce465282d281f7001417680650e221ddc07d8a7b067e369405788231e9e087430789d1106224fc188810906f2062c0c780fe821301940c6818901ff1bb47bd867680974cb45d0871105da184c025877701fe0d04411860f024a17d43da8615021104961a08f4f0e22208c996856f0ad2074c496821d04aa000c39d850b0836410c0ea86ce809700145d0871124f6275430a901700961d8207fc005151a4cb438882ed0eee03ec53d833f1b4a208c30780ff0bea1ed4084d0170b0a3f2c40d40ff867e1c442b785af13a2242410e82b481f7165c41980fb097a213445840fb86b60d743ee92e30b8237ba066c005016a04b484c87110ff618a476180fb289a21ac4368ff90d761b1c318890b12720334204896d067e33844118e2313f1033600280b5025a1c443fd90991d860034309862901f6513443586bb0c42349c3b0886d24ce3a2c13780cd08f6102a07dc0051f8a04b2075d3771475039635a8c9c81c3164418f40d9800a1fec36588fd0c6225145678f5d1b7e07d2066c0050e2239544118a8d067e29ec1f3848d106e2f348878e111162091c08e8def00361f747ae84b309ee246457240b599ea001405a800d10661b3419986450c722754a2e40b599ea02d2062cb8b1f9e1c443fd9055190622e408840b996d222a434840ab8c8a20dc1ad84c3015502d60028a67001a0014372871115ae42643fd89a50c8a51345eb841110d614bc0dc86b10c721b2c0b4883714f60cfc6d081c2815f0cfc3608c168157257431c40a1831e2792035c04f0ad215bc47788d91fe60392006c00d0023047c002836e801b00142ab8005001a00444cc8ac9157629847ab8d9f1e06216468382750ade0274176806a813b181c245406b800a2b2442a89990ad201bc49a8acb22b6104463789d9061a3894013cf830b91004667a8005001a00444d28533153a009c00083d907b601cc51c4027800a2b044d2802705da0272013c8810c0e396c3d886730fe22de478186170ba62cf4280808f1faa1dc421f88e9127e2c42008c00500d50036002800d14b62a9455587b31a0a405c0138a44801b003400880051592005e42a83331bbd0046002800d05da181c44d801300220f2400083d907b61b4404084991d0a005c0f38b37099e0ce40d38472802300340098cf5066600140088ace801b00143728061014200344cc8ac9152e2b2c9a88bdf1b3e34247ab8d0710da15bc2d785cf0ad206e445f892511e63fcc0538485138e25a44ec83fd0aa640dc02883cf01a5029e4368e25061a20643b08e4d0ec9003600280a100c2003407d83d907b600848a340a1800a01843728543014200344cc8ac9159634246cf8f571a0e4d44208856910d606e448f80a5090a271c4b489d90eca20647a18253066102960438e250a110286002806100020f641ed8073228d0036006809d800a2e84a268ad71bde21b47fc886b0e224cb484c81b90b96096c41c88d312d901860028628809300143d5403ba10a12343948bcc805307bc5184027851a3424540400d9fa2009c5da8029001900ae69d86f0804f207c41080268053207438b87151c7e0ae2013c88110463f446cf87fe8043045481f8684802f395451440118ce60bb2006c8811fa2367c57c8511126e1ffc411400b8c9e18f2003c457002d001600289c3000a1a6400380051142002c42d8635040e00840cc87cf0c0e003474a81e0801b0014024800b800a028403040058016001401d800c800b002c2348005002200ac05a800b0076001c3c182110052078435a809d004d00ae003800b00761e0c01481e1040e010c00380110332084400584bf014e1e0c015815d2606058c1df402b86aa11a45ec86c5096a2ee2008c0070052002c00887cf08d20704015878280230044005800506aa027440b85c710be1d4c33583f51f7a08cc1848c26813b002c1aa800708d207043c181990b720842008c00b0076001c1a88207014a047c01481e100161e0c021846906aa1ce41098fbd071e0e5407e8bd9096a1f2c3e6880080170014005822102da02740088895098e09044da811e813b002c002809d0022225405380ab040e2504231813e8157002c0cc801105da181c0b68029233e0782053c4590381027600888950b2e0186005811f02da0014030822080230044005878300520784002878e812f2bac58f40718c1a183c418877d0e8e0c4433b40638e32397c3a3877e8053001401480630052001c002816d00e20bb426381c103322bd430385ad0b6e1d6c21b8c5f029d01c6014800704221e0c00882071b7e001c002817704cd00a600380050442047c014803b02da088c2d080a506a21ce2014c007000a) (q (ReplayFast.packedGroup 6 0x4b40e68c6f20fa21ac6d08ce10eca1b3c358871b0a5e20c431d80b30caa305c09f8eae8053015c06c814707b2000c014883509320fa43c690d323f227dc1238b0702c61b6c01a40d980ae0364167813910ce0bb400981f7132a29cc52492591a0e087c19f931f1a12367c7a785af00d20eac4928939036a10bc2448765010e372414085370227152440c406d8e4615042498db7106627ac44792e303be044c804806d039e473c0c9843083ef015c06c82cf024204e400982ed10b2110c225843d10aa1eec3d1879f1a0e219c001817b09260fec5bc80690b9e15bc2b4894511d601bc0d980b5067e36847a7883b13a2212405dc57f0d9e19e405d8fb0816b20cc53b8a6f016a04fc756417b859e2ccc535898514823d3c2d7806904a64c7c4928939075606d421784890eca021c6e48f830a6d04e6096813914be26543f38a73149249644358411043e12046cf87651a0e268a09cc13912fa1f9c52a8a3d10d6104412986bb0d72120436586cf16d63e3c0f585c90ad217dc84341398fce104443586bb0d72367c7ab81eb07f6009c45b40d98052004c9bb827300ae00a40098499106a0fa486991f91e7e0c94078888f0d62337c93e94408053015c67d812100524ddc096805719f60e643f3841110d611d443d86bb21a60bf44b6405782420364000800300ae0bb4009817b02ee04bc0aa833f1e9e04e4249827503ee0a3213ac8330c9604040928cdf0d62344c31c888f022614bc97181fc827304bc176833f1e9e05dc09080cd027204f40fbc6071e06208c5bc883b10a104e6001812f067e0bb4090864b020204941118cdf16f21bc441d86b10686344c09c80a282f7015c00982ed01b20004001817b04ea26545398d07067e367c7ab856f05820a3441981f685833c0c04e41f78c96215462c879f03ee2af213ac17b0812015c00982ed01b20004001826f02420fec6cf88551eae216462c8b790f7201a42e7856f0ad214444988939128a23ac45f805103660b0414641b38c0e396c13a861703661e442bf42c196f21cbc309864b020221fc037825994da172419f883b04b21b1a0fbcadd19a203440fb815e830717ac3598311014632342b4417b80ae004c06c812104e60516599801305da00041fd88551a12367c7ab8c5914d620ec5bc87b91e9e01a42b489450d9e1ccc2bf8fb10c1e174202bc0d90002000c137812d0306015c0bb81cd028e04bc08b81550822049419f8483090221ac3b586b902f61b3c6d0828d1e0602dc38d883080af03640c18409025a0004001826f00ae25f43f38a5f10d610440f581c901de179c52c845b10aa216432a810109ee27940c8861f14b5015e06c818302ba04b41ff826f00ae26543f38a730822120423a8d9f1eae035c2cd89e10b49035e2b48b8505f6206202bc0d9025a0fec13780571b3e3d5c3f3841117be07ac07780d714d9015e0008d9f07f6000c090876b00ae19540a2885922b6112468388b71a760bf4378801b0bce4d320c1c12d050e060c15dc18708210a1e52a8ed914ad060e139812d053e054e1fd81518fce10446cf81eb1eae035a06cc0d9093220d417683ff00e604549bb91f9075a50bc8f389eb23da473c27481df039e283400681931b5e060c714815100f20a1c17c40d9825a054c06c8a5f12fa4ddc64f8a5681b3054c9bb80d882a709bc08b80730249045e097812d044608940e48bde81b3054c06c8115207e045c68481ec822f045409683990e46342408b8137826e2a1208bc837022e3d14352415382a634249bb824082a704b40e181cd02a603fa06cc12d05824ddc1cc826f057604bc0b180cd0e32104423e847f01b10b0609682c126ee0aea160c003025a073436d841110d611d4358942f106e04542d88642857709bc0398d09150a29fc12e8410857300042f883d8856b20dc15886470c721a5426180f10cda137a08bc001106e045c34a8642856314ec29e9323285d0abe5c58cf0822f000481f811707b2295a156c40d0ec50a965408c7b14510a8629d88c0853f4dd4535429d89421e4a142cc7b029d09f652289ed154d09ee6848a4113da2a2213cc9ed144509de1f3848d0496260c2c08bcc84e73424542426d86c619b403e4269919632d41c28c90815702ac246824b0a7e50ba132c48d1a15096e246835b26ee10942198d87062a1342125c35b106e470c26194bc800b001420f4249800a19ba122c0050d0d09060028e8a815300140544081800a020211dc00510b908d60028c1c825b00140964233800a2752118c0051315089e0029146844b00149424223800a37aa10ec00513e9082e00291a2840700143ed41ff800a411a0fec00527ed07e60029362833f00140cf41f5800a155a0f8c0051ff107be00290be83db001498541dd800a3c4a0ecc0052981074e002855e839b0014a2641c7800a51ca0e1c0051d850706002911e837b00147ae41a7800a0baa0cbc00525910626002923e830f001496f4181800a4aca0bec00517c105de00289a482c70014567415d800a07720aac00514f5052e00281cc828f00145334143800a28e209ec005155504be0028ac0824f001456b4125800a2a72084c0050d5d03fe0028ac881f7001452840cd800a2a32032c00504ed000e002806500062b245308d09150e124c7dc800500062b2403282ed14c23424543800d0c262aec025879f1bbe) (ReplayFast.packedGroup 6 0x2e047ab8569121a342413780030e5e31643f3841113621d64435847510320984a17896909ae0954042409b8b260c7c3ce8649219237c44e7407588120bf4273896d1a89019e03b82bf0f8e4f240a0405787ce12345e6824b0e4a163429f91a909e9014644d866480731964080403592ce01d2014c3ff0af1009e014802702ee051c097814307b6000c397803502aa0cfc01c80fb04a6497484f81630206041c08286db00a2049c1768c7b027a019c0668ea900ad019e41987230a823ab44f5855d027d015e19f817707b6094c84f8107020a014409382ed1e9e4c7c63a847700ce22cc2f48aeb0de220c40918f6a80a32f7c637824f089900e60138147006a055419f802902860f6c001812f02ee09bc02882ed18f63d3c09e803900ae0334249809b05be17dc1e18124813720cc1198af70e461b6c2984057867e0f6c21f89771f5e0b8c10c82d50dae20c4575841880730bb413783db02ee00e4a3f901b03ae02bc35b86b30bee034c2628321055900e6176826f067e1cbc1ed81770072015c6d080850bd216946e48ba8810b16bc2b788fb018d015e0bb87dd0466235c39186db116626dc88580ca80a3051c1ed812f025a0734112811717be120c2408c6f03921b2c37388bf16d6015402b85c8806b009c0a3802902860f6c001812f006a03ec028849907b604e40668ea905da31ec09e872f106a0f6c0bb8c750072019c2fa86e90d622bdc4688b6f0f4a3b940b1812509f6191c7b9868a80cf0f6c63a834102ee248c2b787f51cbe23444e88b690f81014601a8399004e00a40a3814307b6000c097812d02ba07340c08cfb17be31bc69382690d62096c0b191a10e461b6c2c5809b08520c7a01ac027028e00a40a183db000604bc01a82ed18f604f41f38499106a09bc5e680d909ae1c9428d80cd18ea019c02882d1087e22b410987570db645fa033c5f50dd21bc435881d115ee1694409832b0f3e132c71c815e80a304bc0a180390e5e05dc2b485af0ade23ec5bc86cf04aa031a01cc177010a019a01ac26f0732009c0a3802902860f6c001812f025a073411281171a4e11d4092942f00a60ad439282a10b2607ca013c029006a0a2c01c802714be26545398a4924b228c419f8d09043e4c7c6cf83ab020e04142178ce11b421c6c3b88d070add009e01c8029006a0a2c013897d002629545128a69147a2f7c14182530d761ae440e881f035a1132013c029006a00e401382ed10ce0a2c0018d0710aa21643cf87bb0f4610f4225844307f62de403485cf0ade15a44a288eb00de06cc0bd8493016a0cfc6d08f4f1076274405d8770804f04b467d8153004d00e601480350516000c397826f00720bb40098051132a29cc5188d07067e3d3c6cf8f57025716bc2b7856911f602cc063c22919ae1dc2059c2571b420eac08387f480a300d41fd803905da004c13780290516000c3978d0710aa21643dd87a30896110c5bc85690a2216bc03488bd121a24d403788e5127623ec49881b301660a3414982590bee3e0c711887f0de20c0412a80510ec208a40958ffa816700a401a828b00720bb442a801310b2112c3dd8d0707f615a4037856f16f2110c599814514d63d3c41d8da10d9e1dc40828fb0807309bc0148035051604b401c87e714be2954512886b0822120c24086b90d8e1b2c45d8b6b01de072402a85c90dce015e1d28134807304b41378035007226543f38a73082212046cf8f571a0e035a01cc12d04de00d401c840907f6367c7ab87e7082202cc0f5848101ad00e6096826f07f60a7c3f3907d1b3e3d5c0f580d6806b00a402b80130932031c1dd8003006a342409c8a84806b0eec001885510b21e7c21e81cf01020d6c3918db706ba00d401c92e2839f0eec17688590886112c42a87bb0f461e7c6838003106a0a94514898514821d642b485110aa201bc19e80f11cbe3d3c0af86f50426335a09cc08106b604c63918cb6818f015c06380130052036412240c780ae004c0638d09150a036641a83e7221e020424c824b13d64762063c057093250bc41a8859087a0364040835b0496246c06391d881b3004c17688590886112c42a87bb0f3e341c00187250e5e00a41528a29130a184c149815f00d229fc0988213126217dc287837b02561bc202bc029025a057402b897d00c21f9c52f8d27193e295c02980f480af015c0ae812d01b20adc07acc6b04b5036602b802919f604b41cc802787761f9c208886b0d761ae47ab8d9f03d64aac013896c80af04b4014805707b62cac51889750fce036464f83ee81b328c46938052816731bc3f38bdf03d61aec077856912da24d418685c880af04b400183e702ba00a441b805718b2104455e84751a1250bc542835b00a609dc14e8b0f02fd015e014800304de31643f384111a4e21ac23a8d0900a603bca17875914fe164c39282a080a7123441b824b285e17642c687250a7e0a8474486a6805303640a3802902aa0cfc02b83d902720bb47a7800301f649740b186db04a60eac98f81b5025e05dc0908053081201b4217843d1b420de405980f51f3d014e17681b5028e055419f80030e5e05dc09080cd1d52014c057844116f208541bc80b31091014e23b81771166014c2f4838280a711dc0bb87c10ad2014c8388aea8273051c1ec800301f649740b186db0e460cfc12983ab02064c7c0da812f02ee))))) (q (q (q (ReplayFast.packedGroup 6 0xa47a182690f12058a014c127039a21b423a81b9010e01840144035802600740a380cd03020d0401a4029824e10241cc805704d2058a00ec02904de004c0a3800d02860f6c0bb80270dca21040e6812710d621b435881b9003a055419f85b51b42018c2ef8f431e9e1b3c363883111da034c7d7818f1fe5018e0aa886d028e050c1ed886b0372000c397813d043a32fc63d82e102d208a402f88f9121e026a00ec841024e21b423a840907320f9c1ad824b015620dc1e08c4b0b7a04f4081824712da10543b2801d2116152409240298026051c0668341005200d61768013004e20cc366833302c607f45b4852f0c0e18e4322813c8053004c0a3800d02860f6c0668c7500061cbc01381cd024e21ac4368af11eee061c43681b90d6209bc3728837003a049401486c7011223b448588ff1fe6026c79c906a805305dc02f90710b960aac2a682df0b4e1f0200ec8370c9a0ac431c400d804e0074420801d0026051c00683d901f6009c0e6812710d61ac4328937702aa094c2ad909e803b004c00680fb004e060401f815524ba0ccc0b1400d804e00744208013024e0734006801d028e05dc013802102aa1044435833f08ea06e42408da1006a04f40148f4f1e861382014c6e5005205a4030c5cb03f900d61518084801b004c0a38027001a0ae4001401d8026033401381e700261944010800102aa000c76c812711360cec1ff803901cd004e00e80350026018462c8a6300c61e240004063803a018c52b40a5935a19d40b286f480c700740098a6912fa27a4013801d002601845348c5914c61c8c3f3803500021b9403a83bb17be21b47bb847508fe50bc0b485930b7a41c43cf8da8803b00d4000802707b6029400e884101d5007601a80a500c60f6c1ec886718b200d4000848d004e4ddc12580ab285e089c00e853f0b1e0dc439284f50c0e34f2052c0350002009c1ec80210489026e16f89b11031018e01a800100c60f6c0138c59091a0bb49bb8a35010e089a03ac64f1ff9018e01a8001004e193c7fe8244806b009c372809b006a25f40098a690fce3164208886b0372018c6838f4300ea295483e8da10d9e1b2c4e8891320ee003c2b48ce10e3621642bf818b0cf1003e83e86c7128e242c36789130d9636844e88d0718b202d44d8881910b217e40c583fd0cf2003c2bf407598b2298c3c4800280c700d4013801314d21f9c031809a80af1c8c23a840907320d6c03a896d112e1e7c02b4063882221ac0dc847518b2298c00186e500c628f404380bb14a9021e1ad879d0bde313c1b1406388223164531886b0bbe296c68381b912fa000c372826f005228940318a5520fa05a402f87fb05be20748b680d680c715cc12540578ae636a400d858b02f2260a01ac0270136210402b803508121b946838f571b3e018c0528a531cc226a453e82530ad20cfc1d3891f126a06d4244842f010e3724140876502261722052cd9f1eae341c3f38f4310d61afc052833f20fa2dfc6b340a5930228fc2b4891f0149018e6cf8f571a0e2104001872f04de018c4d48a7d0ade0cfc7a780af1476029c1608aac814f0a8c05340af867e04aa053c6450202184c137872f0242079c0428f1d08ea26a453e85af0b9e0cfc47d88db074e038c12b8229182d018e1378d9f1a0e10243978c590fce10447a1886b0d7e018c4c08a7712da225c3cf80a70b66459c14640639eae018a042c1e707fe4a2c8b34057804e193c04d82ed006a10243728f57010a015c4d48a5314fa3984129833f263e367c08181b5085e338472f87650e3614bc68384ed0c76144447786510dea076c0698a3a80af102437284110fce21ac0dc8f571a0e367c02b833f09022dfc0b487fd016902167ab802701360bb401a80030e5e09bc04289a914fa0cfc6cf80af0052177c51d8aad2256341c27685af01664362057c2ed257d02161378f5708121b943f3841110d6341c6cf805700c70cfc5bf80b480af260427680ae806b026c9bb8027000600d41cc84090e5e1b947ab8057018e367c683808514a628ec3c489a9259a4a9c5688e5f00c60d1405c40858fce10447a1886b0d7e25b412a830d0ec2207c38d8b7f0a22240405280851445031e013809b00ae3d5c9bb8003006a177c06389a914a628ec55680df1a0e367c7b58511126e317a065d2a71bfe2b42063d3770732102437287e7082221ac05792ab09d902be0dc891f12a60fb424240579eae20dc9bb848d06b6000ca178c4b0156092c26b8247051a2c1c6838d9f255615bc09982c100ae15cc5aa409b8006026c013801314d2316453187230fce21ac4be8a5713d2104423e847f050e1b9441b81690b7a41c43cf8da90b26471204dc027015e34247ab8b811482026c6cf8d070ad2031c5998a6b26d2094c98f8333213e2a3c0da8f430ae1031e683851111ba15a448f86e507320294547889b12ce1264366888d0eb21f743d18b071fba41b2052c7e7082221ac35f84852116094405282810a921d9204dcd091482000c37282ed151e1f9c208886b0372026c53580bb84a641f45e8409b8c9e20dc1768d09151e09ec391882b013603c2057c02704de02bc6838d9f1a123d5c5c08a6b016a2a3c19987590c5a1e8c3ef8706816b1f9c83e80d6815f009c1378d071a123d5c6cf8b81015e2a3c44d896709321b3444687590fba498c7558b06815f) (ReplayFast.packedGroup 6 0x2dc08440d7993e16fa05ec0011946042428f8aed0179034e000815d07ea01fc03080c500ee119c07981e3245a213a062c109194602da05dc001106e0f7c05d90e3018e03140ce84110fce2f7c23a86b10a723c2c31c40c780020f7c1a9807708ce5114a33884e818b00041ef883706a638f4208847507820ed408d8587054102f603d87231946162c8b240bb80020b9c04d40b9a5760ebc29240b7800201ec391858b22ca009461f8aec811700a4006808b010a4aac4f440498002148402482f0816b00041a983df1c3e38f405580af027e39b40b340af800216ec08740ab80021be49ce40a780061c7a045c5df001a021401492ab0112327c34e408980020d4c1ef8e1f0cfa38f2030d2ff0821013600083f3047a0e4c07c8ca3011500a64c280291502013442c88550c0e0b94589807280bf000442281aa809b0004006802900c21b943f38c59082221ac54481b90e46022453f809b14d641f40b4805f0aca40dc7718819048e2904026832b12e1026e84a80008113000437280630bde29ac85b907d029205a43fe8a4080c3000c5408985150a215442c82e51a0e2c2c0c8818f0c32514c378881d0bee02da014c001130a00340308a850d36459c168807b1c7a29ac2ef8f4300522f7c3f38c590d7e003c544826f027e39ca043c35901224ad2014c0290001018600189850e3e018453f8411010a28a44c285f717be03bc0328e830d76013c1de8012810b00041fa864b12e501963f3907680c3000429082f10cfa01266818c368053148401c89e326d100360148061001a033409380ff00ca04f40aa87110dca0d1c411860700d900a603080490dca33d45658a87133229d4014806d88f60d1c699902d16ae01b2039c00310b231c472d406da0ba05a2030c061000203fc0938837039a37bc436824708ea14e2030c00100c21b9441b8cf515962a1c4cc8f7726a227a4208886b08ea11fc1c5853880c7000441b864d1fda41443a040618092033409380ff106e07340314049825a2e841208c9f03850036006804900c2033409380ff01f601b40aa8187280901b63228837024e07346c44061853200342ef8241174227a2024c00d0092049c07f8711019a05dc3728f770ff601840aa83471a6643a482e882304ae0b0a024c299174201b41208049005300a40628f4314ea4cac1a3847b21d202f47a78ae880db0034030c731000101262ef800d809201940068ba100da01845358a8f14822a145438f431e961c040728c8280db2e84120806d14fa20145298df50e220d1c82a8b8b1e96338458f85690b9a2baa036cba100d2292c7488a7480d33f3c1578a491d2229ca032c177019a049c07f812f02aa061c388834720fa2eec4368b57119619048748e8d0112188405e8ae9121223ac3c881b11f161cea006c04904820034030c06115962aec4258a7480c32e84062812c801b0004024808300c2209c006406180020fcc09687771742018455d8a751eee31bc320834721d23a3423d86cf04ae0b645f38903056501860008859087a111c0b5882b067a3f3c1578ceb20ba29ca025c00101ee19b433e8402809320dc02480cd025e018409380ff00c6012c0de406380020d4c6f7886d048e11d41d140618002049c1a980950cfa07346934049809220dc041804b80020d4c7b98de901224a6a024c00117420f841a98399006a018442c843d26d60e440318ddf1d0a01240254063800208bc41b820080c304dc547404980021ea45688abd284e0aba01ac00106a6003633e809480070d9c000c0030002012401a800d029605b409c857a809300340a5800302da047c38887b3199900d600681a7001a000c000816d029601842bd4003806a0124001405388aa233a024c00d009205b2001c00d0006015c0a54003806a0bb4006806503320af4006814b00a600d40018d0300c501960018053001a052c02b800d02da00d4419814b19a201940348ead027e0bc432381a509bd01a64198cd10a361c8c09c81e1067e124c0a58211078607142fb88550f3e057c3a7821305220a541bb843d161101964198cd10a36192c6ea8ca300c7216421e806c8093012442087ce806b003403181a7006a05b4029806900ca06640f09377050901a6006814b00ae019e391879d00f619fc3e3859102e901960a58783041e019435e86bf20fa13b4367406597be1e0a031c00d034e00d43c1814b00a60a8c02b86450fce459c6ad806680a700340324035801a00d413387830fce05740a5805300c60e640f2885910da10f423a84cf099a361c33140638296057407a81e080c300340a5878900af0fc442a4053801a00d41338783042205b4107814b26ee018201ac00d000605b40a580350332018c0a78d090f9e015c0f08c7b00a5015e006814b02da084442c84491b3e1e0c1078d070ad2015a031c00d0422052c3c1816d041e04846cf8063038a17dc66f88550d761ee43dd802a80c700340a5820f02da1e0c108807300c305440f040578e0241f463786ce806b00341088003078607142fb826f0f061f9c14b402988fe0442013c87f125224c4363903b00d1007646b9038802731bc0d786ce801b009c01a88410026007407d8147001a050c0bb81cd024e21ac43681b900ae00a40aa405787b60cfc129824f0aca101484f40298026049c0a3800d02860f6c0e6886b006a102400180270732)) (q (ReplayFast.packedGroup 6 0x12646b78bf5048e37bc5d1823315ee14bc6f4862b1735009e00d800505da01bc9558027012e2a145188a9515463d64303916d0c2e1c0c38e8c30812f01bc00282ed004e21543cf801b033a027442c80eb05ca03d45c58c5916f2341c0778101012e337c2fb86b1106618e429781930a9a154c27b804f1c522932077c00100de0014176801b004e215442c82e501ea2e2c955809d01d6341c2b4843d0f3e48b411e90c101a203bc19e8cdf1cb617dc188801d14dd009e037809d000a009c419885501db00043cf87a3157a02460268551027e1dd41ac40278002184c00d806f25560274397800505da215442c879f087a0244072813f0eea0d6409888550f7231645448fc1149a2a6474e8e0b17160d1c027801d1076009c2a940e5800248b411e83f302be068a048c00128ce0ec40d5813f046e1dd4048406f8002027400d800505da039442a92ab00de2a145188aa31eb226b43dc87a30c0e45b442c8e5b127615bc21e80d121ae06ac79e848a80df00042a1872f05da216421e82e5029203d45c580eb135a1ee449985690ade24b45bc806f0b923ecc30386171f9a503428640eb80020f7c25540e5813a001417680a3878602bc024409d800a0bb49a0809d014603948f280eb174200141768b8b10aa21641728d0719ea2de466f856914ea2bac99d8310813b4d045d088551bbe1ddc5c5885903ea0b943038e5b0c2e169c288856f1276435c04e834d15f6103c26d914e81cb039400240eb99ea2aea072c0a310b2020c21e800105da20cc32381cb097620ac6f6816b04020fcc31382430a3a01dc12440a3800612a442a401b8002006c09780cd0242001417680eb027a181c72d861716f2039404d815500fe0d1c092883b04461bc400e818d01450396176860703fe039405440eb810a000407b83f500360014075864b240a09c427b8e010b6e062481392e302f903ae00080f707ea011c03f8835093235bc94d8edf13ee2cb200dc0eb0036048400282ed01da04fc07888550f3e026c68387bb01ea040495b8aa30e46181c1f2410197162de404b8b9f0bee337c07cc6f10d6e34ea04bca6d1312290c1a38569012d03d64c28a811a0e01ca078c08501d503b600080eb000a026c03f40eb800600149a080e723ca03ac42a84a901d903ae000800501ce0fd407540e78002039403f401b8002039c1fc8121000a006c11e8e4317c621543cf875709ee03c441a849917ea495c8538519021903c600282ed01b203c461e8aa281e3000400282ed047a21543cf80ef10b22e2c21e8445218248b419e80d11cb626345378bd5107600740c140ef94da2a441a386070089006e00080e707f2001400d934101d621548f280ed9ef22e8400282ed10b22e2c0fa84450c0e3c6c5be86170e06337c2fb856914ea207c00e831081d7000407b864b240a09c42db8083204e4b8c118401b80020fe41a9883509322fd467b8ee9214e043400d88551bbe47643948e1281cf011c00040e58afa0002071c3471c620ea4083840c81bb2d4c09e40d9987a2a0204dccdd000100661a38a4d15322a9c12986070c32030478d809d1a9e1fe406e82db0add00365438a75227e2a92002c001001a0064093809b039a03642088d2708ea061c11a812f07be20dc0108539176e438c123906703f2084c11e80bd0009036600c8127019a036476c815481b3003400c81270136073405980a59a4e04ba04dc019024e003404d841108ea061c05d815d00d9026e00c8127001a022415d40258e46026a00cc00d004a26a454780191a0e3d6495f877701b22ab430389ad10b22e2c49d843d0ade017c53e83471e9e208c04e871d02ca0294862914e81b34afc096804d0197000434d8e7301ae012409f40b380020d4c1ef8e1f00eb035c71e4019804a2a3c006807501b22ab45c589a91eb2341c2b78569135a29f41a3812d0e5e02cc54f80cb14a640dc00c40cb825a17bc000812d216e4b84860835901c615d42c980ca81c7193c18f864901fa446c81740b3800224b44d48543194e28ec059893710461c6c28688830ee101d60128a8f1eb204b44d4800d01b22e2c683856f00022ab41ef8353135220dc0318075153e28ec87180df14a6432c294804f0426135c13f8b97049a03543b840df800208f42f7925681b3177c09640d780f6459a058c001047a07ea045c00120be1fbc3ab408794e6260405340298002148c28d874b010d0096014802501163b644e0408b80020034014808b004a02c41ef802121c6104404d816708ea1e1a05ec0010e4600841ef88370c9a129c7f680590a52414428a82a10c7215ac25985890df61bf49919092804300045ed8021032902c60ae841108ea01b423d8bdf0d6a29ca036c00106a620dc1ef80c71c7a01ec29c8f41176e04748339101047a441a012c001011600a400680250dca01b405d8bdf13023ddc3f38c5908223d6468389ad171629dc2b488b90e4625a42de87fb20e2206438d871d0f3e0cac37a8da90b26162c05890b7250e1e7205dc00107be01d487180bb08ce519c0b340bb800217bc71e40258002022c014800d02ba02ec06992ab01ae1c8c05e807900ee119c01288550f3e45942c983592182016406c80b90f9100960008025046e0d6466d40d9800201e4391828900ee45942c9859106b203b40b8882b256a033c317863713ae52d205ecca3017a) (ReplayFast.packedGroup 6 0x494a00bc001215e002600f80050012005c70e801b00d203c400c80ba80d3000400283c90012006c00f80171c3a438c0ae8001018e38f4036852926461c942a7406194860f4c5364039a78a291200bc001001200e403f805d000a04041b5801f0792021c09f801700b700040f383f71cda1c8c32880930592328c9214017801200e4002810106d60f1400f801b0186005c06940398042007c0048005079204b400083531e7e435408a91df0a2e0f8c23a826317de27ba00fc009000a00e4000801f0dca006c00480050482071c0108ca706d604040e9820b07a6016a00fc009000a04b400f8121003607bc0968009000a018408080c3041a2fe4057812d00d24d42030c001025a00141e483531e7e11d443786b1000204b400283c906a63cfc23a886d0c024d4200dc001001200141e4801b1c3a0d4c70f80611c7a035c03080050012006c06e809d1c3a03c4067808880c30024002801b0073037400fc0f116560f74645401b810a000400480050792006c02e80f70c9648140ab8e010b6e045485b90270202007c0f492f70105006e7888000801309bc002801b00c200246b28bdf00722e2c7bb8ed90fce0194683898110da15a45c28969103100e606a800480130014004801b00720f2403b92bf010f104462c92e480ef000411e8be303ce01dc3e285b70ead01de000823d216e43047bf8e6b06b2328c03e84ff0b624dc456f84ac8073000401c801b00121b9413780050482074c01a81c7008e012c02d80618122049a02dcba122ba000c4f48af11a6611ec5c58f7726a21bcc3889055036e1e9c5fd404b84162a7a01cc01b001200141e4804b006a00e402d800122ce01ec19c8465249a0254072820928ca067c384928a80971efc000401b8002012c00d946708ca42dc233939d047a0d4c0048005079220dc04f80df09864ab4a19906700be2c345f2852f0bc2129400c81fc803700241208021009600040e38353073209bc41b84c312ba017c04c85bd0646006c09380ff024a07345ef81d9044a3ddc6f781b912ad006e0e39163174227a404180010b2219242f7801b063d012e00087310011005e02083d5010d0026000812d000a002400b80c101ea00d40308bdf0d6a08f4045804b10aa0314391879f00f201dc05c8756811704b40028009002e030401a806104de013420b40618002052485b851f0b7602c201ac1d307aa089a011c001273a38bc29185bb0115005e000802328ce42dc11e8009002e0d4c0ae812d000a0f2441b8035033a01b4833847517e100d605a867c8047002400b800100b604a424b812d038634bc1a988370986017c34a8035033a02a4606401780020d4c004812d000a0f2400b87d30ed608f42159067074239ea00bc001025a070c5d082410c82150c1a9839904de20dc261805f0b7a3ddc3188939002e03fc0e681f10e22239c7e689570e75005e320841c801300040048047025a008c048804b002e080c65140178002011c00480231c8604b4048801700962f7c358823d000a0f245f187572576018405b8df1063e49a49704091830e0892030c12d0f2a012e03081ec80470024090812d0482070c0e9847b10de2eec35c86bb0096071c5d0886d00464d42004c00106a604b400283c9106e477c79f8115001211d404b886f0d62190c436853f039a03a400b939d0121040607d83d302a903d60aa83d5028503c607d83dd028503be10981d881c7292c1ee8a3281bb294c1ee8a3a81b729bc1ea8a2c81ab28a41ea8a6a819f010405383dd12f1030e52483d314e502be99580af10d9030653983d5146102be35c8576815317646bb409d94920f745184097800202542db9204812300041a9883709861a5402f90d5022a002412386430a5e14fc2f080e9019e05c4201807b161a1294742876280bf000441b94bd01b5006600c8859087a017a00bc01916ca005a047c00113c6459a038c00310b231c430f4019931a0062028ca7f15022df4543402786ea3bc200dc0fd0805006655689e91501005e09680a713d22a12002c017019a006c002800105da0ccc119816300a203741a381551c6607e200bc017004e006c002807101224aac047800105da0ccc07581dd1cb6216462c80d1087a28d453b922d0031024600d800506660014013801700e203ac17692a91a0e3d6404886070c3a2e2c62c856f146a29dc1a380c1091502460008a6f154e053444e8c1e80e3001400d80710435023e013800505da03d403ac7bb10a9005e00d8017000901c6000807f008e00fa037c0011136031c03a401d8002007444d864517064044974916722d608fc2328394804f0014028801a803b000432e80f707ea079c808815b1cd2017200dc0050036009c0668143025e05dc176801d027a181c72d861716f20354037807102aa0d1c7a7848b1076038c23b86ca80e320cc04b406f80020bb409e860702ee03fc054823b22de14046b78831048e24d429b8ba2803b04bc176806f011e0494111901b1066025c0aa8347003a01c400086db012101c61a381770466058c16f8da116d20aac038409780020d4c6b78551048e08cc0fc408f85da14841e18647015e3754124406f825e05dc17680ff0e2201bc0aa80a9068e183c3068097024a088c20d86d32086406c0ea8bc30f6e31f4047409782aa03fc097817705da150c5bc883b018501be0008353106a))) (q (q (ReplayFast.packedGroup 6 0x1420488590047185c17280310b4e01ca00dc0050f3e008c01d826f001210244af822703a600d45d0879d1ef245646378cf510b21ee483e86cb003601e445f80551d65008e015802306722d2201dc01d0075003e4198039196e0bb4015801d01ae018405c80f10e5a28340bf400d90aa1ecc4cc87bb1bbe09bc002800d011a074c4af93510822120c07b8f431a4e003a046c005007232dc41987290e56039405480e280331afc046400d807200640069085106e213439480f10782039421140f7807219f404a406b8e5610e2001c00300d5000661b800081e712ec0004037806e0002078c16b000103be0b3800081d734fc00040e983960002073c40100010396796800081c70bd400040dd8a72000206dc003115d03664a1800081af0a6c00040d59bba0002069ce3d0001033e2138000819b06ac00040c9a91e0002062c2d70001030e1d8800081830d7c00040bf87ee000205dce2f000102e65d68000816f39cc00040b586b20002058d05f000102be9308000812b025400040a9a82e0002050d1270001027e9ce8000813b4f4c000409b8626000204cd4490001025e6cd80008127000c5854091a51e0002045d2b50001021e98d800080ff438c00040798006279203bd067000101d622e800080df3b3c00040699cda0002030ce1f0001017e621800080a32fa4000404b87be0002023caf300010106001822a807f0e54000403d8722000201cc355000100ae2298000804f08fc00040238472000200fc23d000100761f9800080330f84000401787ea0002006c001045e097a004c001000a0d5422983f50012523c6ee8dab072201e4074800d05da2eb4249817f084e077c01e400d80020fd4002835508a60e4406893a9002e04f472d800c802f00041fa800506aa114c004839101a236aca47807b071e08146ee80e92752003400b81e7185a396c55683d7000201e4002845306aa0e3c6518e270d1a474c3ee8d5c802f0004006800508a60d540048dab27520fd4090812d02ba005c02080be801b00041fa80050012523c2f7800107ea00141aa845300120e446ee80e9291e161c6d5807b071e081428c84f502ba213c91d81df0d11002600080052752003400c8009027a03fc1fa8453003a30b403f812503fe42b478b401d8002001400680190012049c9d4813d01fe03ec0bb812f02ba005c03f815518de0494380907d042e1b3a00cc00107ea114c1768bad0926109c6b68315072e132c07981df0da900260018001001a001400c8c2d2752102429a802700122b2c683885910aa27940c890cd0a590026000800d000a0064616807f275214d4013800900950066000800d000a4ea40ae801700fe07d48f280190037000c002840913322aec42a85f710b2341c05086f080332e84004401780020fd4229848d099a0c54132400d800200149d48047051a003407f8125002e2df41764017800200149d4828d008e003409283f508a6006400b8e5b01a203bc1cb40178002011c00b40198002049c023812504de04bc12e8224801b000400293a9051a003417680050812215467a87b90f762664039400d8002011c00293a9051a00343038005081233d430b8999152e140c03a8072801b00040238005001a005e094800107ea114c328864f0f3a08e419c8e591cd60a9c09d863c801b00040018047025a09bc02581c31742104c457400990b22154172800508121ef42838070800b0024002800d002e387400c801b00de03aa00dc001003200240068005002e38746b7849906a603c41e4801b1c3e38f403d91c910b210f44c3401b800200141e48009001a005c70e84ab00330014006801701c633d40784017801a00240028019002e026c080401780020064006800905da00141e4801b002e01fc01c8607003a226c0f3861710b213dc21e84d506320e7200ec001000a003400d8017007201fc030800905da181c1e281210186185c66f85f710aa21644b780310d6e1eec223802a8037021400cc001001a00240028019215e040200cc00d0012001400c803f19ea4ed200cc0090242039c00e400d8002002417680050792006400d800d01ea036c303801f047a185c27b94691a1e215200fc005001a006400f92d0801b000400d801900120bb4023800d004603340aa8125068e086c000813d0c0e08f40978e5b01a24b84022879f0f8a08cc65240238002011c004821b00020024176801b008e003400283c9047a2f8c09088550f3e1ee43dd875709ee036442c843d088e48b40688e5b131a2a8c5ea80f91aa10036000804700360024176800d01fe04f45be8124803b002417681ef10aa33d43dc87bb1ef2266454b85f719be2e2c07c400d8002011c00d80190012086c00482ed00a2020c42a81f519ea1ddc3dc87bb1ef229d44cc8a97001a05844d6871b16f238b200dc0010032002400d8e43009a0dfc00e800501ea030438583d51c15006e00c800500364b440028019003f33d407a401b800203dc00480050792192c90280970b6e0d6485b840309d207a40f1809308760a3c24d84ca80330004004800507920d4c5fa8017003251b4000800906a635bc123883509323ba44f5805f23b2006c07f82331bdd006e000800906a63ba441a849900be27ac8ec80828033000400283c906a6387c04a80190fa6008a00cc00100120d4c6b782471dd203244f58e8516a2) (ReplayFast.packedGroup 6 0x2c0f08001040e001c02f86ac800f000c02181e08003000c0d38001038a001c005800f027e02fc0f0822104a601743c187e7002600647f380390056084400a8d5b008d005600a803d00b603f200ac003038a0f2400b814f01fa013c867803e8027000c8b3876c801f000c0f0878300be06a2005c003034e012c0008007001604fc007400b8006027c06880ab1cb60662003c0030f06001c103800b04421aac00181a70002002c09f804b001f01a4077400b8006002400081c5000e081c69b82110f06069c02f87cf01be38240f040078006003c00581a7000204fc05f80130032019c01a815d0d2a02b400a81090342066c07080068033000c01940138cda02da007c003034e017c3c1802f0017000c01281a68003003c00488550012000c000864d034e1c8c00e800b002607843c187e70f3e1eec3dc801b006a008402c886d003211d428f85ff006e3d142b54019801a00e43f3907d1e8621b400c84750d9e014ca308568804300ac391801701aa0324062858905410076001801d0135004e004800300ae000c00081a70166012c010807f0179002e0018001034e000c2ef864d0c9e018c04b81e10026081c011801f01ce1dac00e80770142002a011c0030e7d004e001806303c21e0c03381a88003000c3c187e70422349c000800f8012000c02b40018006069c00080130f061f9c0118027006a1a5400a81090336003c2f9831e804f000c0ac81e08047000c0d38783002e006c01a80c90d2a005200dc003005d0006001801303c2000c0d38521078619f432382f1044200046ea825319460c72009c00302ba069c3c187e7018e034c33e8d5b00d9003e8d0805102e603f4048807c801b000c10740098006052a002c7230025000e004800500060034249805f019e03ec18a800f02c6020411987190119004e419809c8013008c00680050006006c009805f05da0024204885507ae4dfc3dc8859005a181c8b6803100f1008e001800d0e46001424988550f3e00dc97180d900a9006e004800d000a017c0018493019e0c5400780811c3a02e401582ed0072102406c8cb71066210439380bb014605bc01f809100fa04642cd885510b245a407682e50d624aac64e8092801f124c05c802b00721c8c6db80eb001e00dc97188770376481a007c039189d000e00480030286049c0bb800d000a003c0aa80f5039a2f7c112848300be03ec129824f19c215942728764801f004c001800d000a017c07d8127039a006c052800f02aa008c92d81628047001402f826b011e459c04c8029017d003e00680050c26003a00dc003001a001402f81270112065c00286db0cfa09b2001c01b00060034004800500be004c70e401b8006184c0068009000a017c70e800f891a006a001c00f00064afa007c003001a0014204841108ea017c011800f004e375c303885910aa018430e87b900f1009e00680050082000c208805f08ea008c69792b70072459c34d807b004e0124045813f0176340c0584023800a0024015805f019e011c18a80230bbe03f4048879c8047057441e4003800600140068041025a019c6838a7d1352102402f8a530196094c5568c4d00e5000e0358041001a0014204805f000600ec30388590046215201dc98d14de1f9c7a1841120fa120c0324003801a001402f806b0012184c06580a3027e4aac05380b700761f9c5188a95030a41dc6838002802b1c8c2c587c5045a3be418f8581002901ae020806b0c26003439180050012102402f803500ce09ac34a809903824aac42a88590f3e0b94683807900e2061427b886900fa00542c5831e80d70014006800900be019c955806b14de1f9c551907d18de456c032c6cb148a29bc0048a2d1f6633846d087650e361dc4082875c80830034020861300120014015805f009601d4066807f021501060068025257e003420884750037009441b8009000a00ac02f804b01ba010400d9167239205740df401b80f6009c0374013800a00ac0048cbd0199003e0048005081228ec13c8a34801b0034007801b00250186303916c803703fc00280390056124c21982a90ef6002400280b901fa124c015803900ca058a009c00d01fe1c44093800f027a05dc002840917be0734112875f0372172c4739099107225b2007c0050026124c067800d01fe1c440158039001e03ec00d8d6d02aa33840308232801f003c0024013801a03fc3888083000a049c0e68013015200e434b8094810700342ef8082815303ec00d808d99c20552041c2ed000a00ac004815d044a11d406780471b0e1344267801d0629004e052800d8106004c0068005001200e401580b9092603f4032c0531b6e038a006c00d000a004c01c802b092636dc029824300c320cc0794041800a102413e8aac8027020c14c8013001a0024002801b03a6089c00c8f4320fa1b1c31888f512723f14525935104a6019472f85c90082353a009c00d00d6071c5d08005007200ac42c88550f3e004c030879c8027002442a895f05ca0014015822702ba070c12d915901b6074c83e8c8b0026093c8b6406b800a00e401588550cfa1e7c336807d00c3014c15f8ca100d6473202ac02b01821244163403b94a6029c524401b805609946b680c2801b003400d8005001200e4015801d017203f401e401b8106006c42a4035891e0b14067401b800a0034146801b0c0e)) (q (ReplayFast.packedGroup 2 0x1c8c3dd87b9168e1c7438d8ae70aa202d41508575229d004600180011066001c391800b03c2003c1108253010a32dc0a780b501d20f4428d81c5027e013c8678754801f000c0058001000e017c19a804d003e0bb4001800903322154303879f0089002e00080070e46021a003c003002100060018783034e) (q (ReplayFast.packedGroup 1 0x2402b8009000e003c005800110660044002800d027e02bc2a880b51a0602fc391874322c900360028009000606643e7833510aa003400482ed1066) (ReplayFast.packedGroup 0 0x6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461730 : (runProg 6 (evenMask 217) (s2461730,get4 s2461730 0) p2461730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h51 h52 h56 h58 h59 h61 h64 h96 h105 h107 h110 h115 h120 h122 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2461730 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2847,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z824 65),Z3992,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1419 96),(R Z2060 u120 120)⟩,⟨⟨(R u7 Z293 7),Z3255,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R (R Z976 u52 52) u148 148),Z4079,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1552,(R u110 Z2311 110)⟩,⟨⟨Z473,Z3517,Z473,Z473⟩,(R u7 Z1116 7),Z1701,Z2471⟩,⟨⟨(R Z630 u69 69),Z3909,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1297,Z1879,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z2928 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z4014,Z858,Z858⟩,Z1455,(R u110 Z2154 110)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u96 Z3306 96),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1000,Z4114,Z1000,Z1000⟩,Z1572,(R u110 Z2372 110)⟩,⟨⟨Z527,Z3609,Z527,Z527⟩,(R u71 Z1152 71),Z1733,(R u57 Z2506 57)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3933,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1334,(R u6 Z1915 6),(R u56 Z2754 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3096,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z4034,Z892,Z892⟩,Z1487,(R u107 Z2221 107)⟩,⟨⟨(R Z391 u137 137),Z3372,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1041,Z4145,Z1041,Z1041⟩,(R u96 Z1628 96),(R Z2404 u43 43)⟩,⟨⟨Z558,Z3666,Z558,Z558⟩,(R u57 Z1223 57),(R Z1795 u115 115),Z2570⟩,⟨⟨(R u71 Z721 71),Z3949,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1371,(R u7 Z1965 7),Z2778⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u110 Z3200 110),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z929,Z4056,Z929,Z929⟩,Z1516,Z2264⟩,⟨⟨Z440,Z3425,Z440,Z440⟩,(R u6 Z1074 6),(R u1 Z1653 1),(R u107 Z2427 107)⟩,⟨⟨Z590,Z3866,Z590,Z590⟩,(R u121 Z1260 121),Z1837,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u96 Z775 96),Z3973,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1403,(R u71 Z2003 71),(R u56 Z2808 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z2856 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z832 65),Z3998,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1428,(R u57 Z2072 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3259 u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z984,Z4085,Z984,Z984⟩,(R Z1558 u32 32),(R u110 Z2358 110)⟩,⟨⟨(R Z496 u43 43),Z3524,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u7 Z1124 7),Z1710,(R u110 Z2477 110)⟩,⟨⟨(R u6 Z638 6),Z3915,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1309,Z1884,Z2730⟩⟩,⟨⟨⟨Z35,(R u121 Z2943 121),Z35,Z35⟩,⟨Z868,Z4018,Z868,Z868⟩,Z1462,(R u107 Z2201 107)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3318,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1004,Z4120,Z1004,Z1004⟩,Z1578,(R u110 Z2378 110)⟩,⟨⟨Z533,Z3632,Z533,Z533⟩,Z1158,Z1743,(R u121 Z2531 121)⟩,⟨⟨Z686,Z3937,Z686,Z686⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1935 70),Z2758⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3100 u122 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z899,Z4040,Z899,Z899⟩,Z1499,(R u107 Z2252 107)⟩,⟨⟨(R u65 Z405 65),Z3378,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1051 u69 69),Z4151,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u96 Z1633 96),Z2411⟩,⟨⟨Z564,Z3696,Z564,Z564⟩,(R u57 Z1231 57),Z1806,Z2580⟩,⟨⟨(R u71 Z729 71),Z3955,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1375,(R u7 Z1974 7),Z2787⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3231,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z948 u115 115),Z4062,(R Z948 u115 115),(R Z948 u115 115)⟩,(R u96 Z1520 96),Z2268⟩,⟨⟨Z450,Z3445,Z450,Z450⟩,(R u70 Z1089 70),(R u65 Z1670 65),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R Z602 u5 5),Z3897,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1271,Z1846,Z2688⟩,⟨⟨Z787,Z3977,Z787,Z787⟩,(R u96 Z1407 96),Z2013,(R u56 (R u51 Z2812 51) 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u56 Z2875 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z840,Z4002,Z840,Z840⟩,Z1436,(R Z2086 u43 43)⟩,⟨⟨(R u71 Z308 71),Z3291,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z990,Z4102,Z990,Z990⟩,(R u96 Z1563 96),(R u110 Z2362 110)⟩,⟨⟨Z506,Z3550,Z506,Z506⟩,(R u7 Z1130 7),Z1720,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u6 Z650 6),Z3921,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1318 u122 122),Z1892,Z2739⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z3029 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,Z4024,Z875,Z875⟩,Z1471,(R u107 Z2213 107)⟩,⟨⟨Z368,Z3322,Z368,Z368⟩,⟨(R Z1025 u5 5),Z4133,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u96 Z1617 96),Z2382⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3641,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R Z1184 u32 32),(R u51 Z1749 51),Z2547⟩,⟨⟨(R u7 Z697 7),Z3941,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1351,(R u70 Z1944 70),Z2762⟩⟩,⟨⟨⟨Z162,(R Z3104 u122 122),Z162,Z162⟩,⟨(R u51 Z905 51),Z4046,(R u51 Z905 51),(R u51 Z905 51)⟩,(R Z1507 u32 32),(R u107 Z2256 107)⟩,⟨⟨Z421,Z3385,Z421,Z421⟩,⟨Z1057,Z4161,Z1057,Z1057⟩,(R u96 Z1637 96),Z2416⟩,⟨⟨Z574,Z3750,Z574,Z574⟩,Z1237,(R (R (R Z1823 u44 44) u52 52) u164 164),(R Z2589 u122 122)⟩,⟨⟨Z739,Z3961,Z739,Z739⟩,Z1383,(R u71 Z1988 71),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z952,Z4068,Z952,Z952⟩,Z1526,Z2287⟩,⟨⟨Z457,Z3471,Z457,Z457⟩,(R u70 Z1097 70),(R u65 Z1682 65),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z613,Z3901,Z613,Z613⟩,Z1283,Z1850,(R (R Z2695 u115 115) u120 120)⟩,⟨⟨(R u1 Z800 1),Z3981,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1411,Z2022,(R u51 Z2817 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z850,Z4010,Z850,Z850⟩,(R (R Z1450 u61 61) u157 157),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170)⟩,⟨⟨(R u71 Z312 71),(R u96 Z3297 96),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z995,Z4108,Z995,Z995⟩,(R u96 Z1567 96),(R u110 Z2367 110)⟩,⟨⟨(R u107 Z513 107),Z3602,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u71 Z1144 71),Z1725,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u70 Z667 70),Z3925,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1322,(R Z1902 u69 69),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3052,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z4030,Z882,Z882⟩,(R Z1479 u125 125),(R u107 (R Z2217 u105 105) 107)⟩,⟨⟨(R u1 Z377 1),Z3328,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1034,Z4139,Z1034,Z1034⟩,(R u96 Z1622 96),Z2390⟩,⟨⟨Z554,Z3651,Z554,Z554⟩,(R u96 Z1200 96),Z1773,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z706 7),Z3945,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1365,(R u70 Z1950 70),(R u56 Z2767 56)⟩⟩,⟨⟨⟨Z188,(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190),Z188,Z188⟩,⟨(R u51 Z916 51),Z4051,(R u51 Z916 51),(R u51 Z916 51)⟩,(R u96 Z1511 96),Z2260⟩,⟨⟨Z431,Z3415,Z431,Z431⟩,(R u6 Z1067 6),(R u1 Z1644 1),(R u107 Z2421 107)⟩,⟨⟨Z578,Z3757,Z578,Z578⟩,(R u121 Z1252 121),Z1828,(R Z2593 u122 122)⟩,⟨⟨(R Z760 u32 32),Z3965,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1390,(R u71 Z1997 71),Z2804⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3245,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z965,Z4074,Z965,Z965⟩,Z1546,(R (R (R Z2301 u46 46) u61 61) u173 173)⟩,⟨⟨Z466,Z3491,Z466,Z466⟩,(R u70 Z1103 70),Z1695,(R u110 Z2465 110)⟩,⟨⟨Z622,Z3905,Z622,Z622⟩,(R (R Z1292 u58 58) u154 154),Z1866,Z2706⟩,⟨⟨(R u1 Z808 1),Z3985,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1415,Z2033,Z2821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z2853 u115 115) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z826 65),Z3993,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1420 96),(R Z2061 u120 120)⟩,⟨⟨(R u7 Z294 7),Z3256,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R (R Z977 u52 52) u148 148),Z4081,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1553,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z474,Z3519,Z474,Z474⟩,(R u7 Z1118 7),Z1704,(R u110 Z2473 110)⟩,⟨⟨(R Z631 u69 69),Z3910,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1298,Z1880,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z4015,Z860,Z860⟩,Z1457,(R u110 Z2156 110)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u96 Z3309 96),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1001,Z4115,Z1001,Z1001⟩,Z1573,(R u110 Z2374 110)⟩,⟨⟨Z528,Z3610,Z528,Z528⟩,(R u71 Z1153 71),Z1736,(R u121 Z2519 121)⟩,⟨⟨(R u70 Z676 70),Z3934,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1336,(R u6 Z1918 6),(R u56 Z2755 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3097,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z4036,Z894,Z894⟩,Z1488,(R u107 (R Z2222 u105 105) 107)⟩,⟨⟨(R u65 Z396 65),Z3373,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1043,Z4146,Z1043,Z1043⟩,(R u96 Z1629 96),(R Z2408 u43 43)⟩,⟨⟨Z560,Z3668,Z560,Z560⟩,(R u57 Z1225 57),Z1799,Z2571⟩,⟨⟨(R u71 Z723 71),Z3950,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1372,(R u7 Z1967 7),Z2784⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u110 Z3204 110),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z935,Z4058,Z935,Z935⟩,Z1517,Z2265⟩,⟨⟨Z443,Z3427,Z443,Z443⟩,(R u6 Z1076 6),(R u1 Z1655 1),Z2432⟩,⟨⟨Z596,Z3868,Z596,Z596⟩,(R u121 Z1261 121),Z1839,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u96 Z777 96),Z3974,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1404,(R u71 Z2004 71),(R u56 Z2809 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z2857 u115 115) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z834 65),Z3999,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1430,(R u57 Z2074 57)⟩,⟨⟨(R u71 Z301 71),(R Z3260 u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z986,Z4087,Z986,Z986⟩,(R Z1559 u32 32),(R u110 Z2359 110)⟩,⟨⟨(R Z500 u43 43),Z3545,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u7 Z1126 7),Z1715,Z2480⟩,⟨⟨(R u6 Z641 6),Z3916,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1312,Z1886,Z2733⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z870,Z4020,Z870,Z870⟩,Z1465,(R u107 Z2203 107)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3319,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1013,Z4121,Z1013,Z1013⟩,Z1579,(R u110 Z2379 110)⟩,⟨⟨Z538,Z3633,Z538,Z538⟩,Z1163,Z1744,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z691 7),Z3938,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1938 70),Z2759⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3101 u122 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z900,Z4041,Z900,Z900⟩,Z1500,(R u107 Z2253 107)⟩,⟨⟨(R u65 Z408 65),Z3380,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1053 u69 69),Z4152,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u96 Z1634 96),(R u107 Z2413 107)⟩,⟨⟨Z566,Z3697,Z566,Z566⟩,(R u57 Z1232 57),Z1812,Z2583⟩,⟨⟨(R u71 Z730 71),Z3956,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1377,(R u7 Z1976 7),Z2788⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z949 u115 115),Z4063,(R Z949 u115 115),(R Z949 u115 115)⟩,(R u96 Z1522 96),Z2269⟩,⟨⟨Z451,Z3446,Z451,Z451⟩,(R u70 Z1091 70),(R u65 Z1673 65),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z609,Z3898,Z609,Z609⟩,Z1275,Z1847,Z2689⟩,⟨⟨Z792,Z3978,Z792,Z792⟩,(R u96 Z1408 96),Z2016,(R u56 (R u51 Z2813 51) 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z4005,Z845,Z845⟩,Z1439,Z2117⟩,⟨⟨(R u71 Z309 71),Z3293,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z991,Z4104,Z991,Z991⟩,(R u96 Z1564 96),(R u110 Z2363 110)⟩,⟨⟨(R u107 Z507 107),Z3559,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1132 u151 151),Z1721,(R u57 Z2493 57)⟩,⟨⟨(R (R Z656 u46 46) u142 142),Z3922,(R (R Z656 u46 46) u142 142),(R (R Z656 u46 46) u142 142)⟩,(R Z1319 u122 122),Z1895,Z2745⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 (R u107 Z3037 107) 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z4025,Z876,Z876⟩,(R Z1476 u125 125),(R u107 Z2214 107)⟩,⟨⟨(R u1 Z370 1),Z3323,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1027 u5 5),Z4135,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u96 Z1619 96),Z2384⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3642,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1190,(R u51 Z1752 51),Z2551⟩,⟨⟨(R u7 Z701 7),Z3942,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1355,(R u110 (R u70 Z1946 70) 110),(R u56 Z2764 56)⟩⟩,⟨⟨⟨Z163,Z3158,Z163,Z163⟩,⟨(R u51 Z907 51),Z4047,(R u51 Z907 51),(R u51 Z907 51)⟩,(R u96 Z1508 96),(R u107 Z2257 107)⟩,⟨⟨Z424,Z3386,Z424,Z424⟩,⟨(R u6 Z1060 6),Z4165,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u96 Z1638 96),Z2418⟩,⟨⟨Z575,Z3752,Z575,Z575⟩,(R u121 Z1246 121),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2590⟩,⟨⟨Z743,Z3962,Z743,Z743⟩,Z1384,(R u71 Z1991 71),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z954,Z4069,Z954,Z954⟩,Z1532,(R (R (R Z2297 u46 46) u61 61) u173 173)⟩,⟨⟨Z459,Z3472,Z459,Z459⟩,(R u70 Z1099 70),(R u65 Z1685 65),(R u110 Z2462 110)⟩,⟨⟨Z616,Z3902,Z616,Z616⟩,Z1286,Z1851,(R (R Z2696 u115 115) u120 120)⟩,⟨⟨(R u1 Z802 1),Z3982,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1412 96),(R u56 Z2023 56),(R u51 Z2818 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z852,Z4011,Z852,Z852⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z313 71),(R u96 Z3300 96),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z996,Z4110,Z996,Z996⟩,(R u96 Z1569 96),(R u110 Z2368 110)⟩,⟨⟨(R u107 Z516 107),Z3603,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u71 Z1146 71),Z1727,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3926,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1327,Z1905,(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z88,Z3083,Z88,Z88⟩,⟨Z884,Z4031,Z884,Z884⟩,(R Z1480 u125 125),(R u107 (R Z2218 u105 105) 107)⟩,⟨⟨(R u1 Z379 1),Z3351,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1035,Z4140,Z1035,Z1035⟩,(R u96 Z1623 96),Z2392⟩,⟨⟨Z555,Z3661,Z555,Z555⟩,(R Z1212 u120 120),(R u107 Z1774 107),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z714 71),Z3946,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1368,(R u110 (R u70 Z1951 70) 110),(R u56 Z2768 56)⟩⟩,⟨⟨⟨Z189,(R (R (R (R Z3183 u46 46) u58 58) u61 61) u190 190),Z189,Z189⟩,⟨Z919,Z4052,Z919,Z919⟩,Z1512,Z2261⟩,⟨⟨Z433,Z3417,Z433,Z433⟩,(R u6 Z1069 6),(R u1 Z1647 1),Z2422⟩,⟨⟨Z579,Z3816,Z579,Z579⟩,(R u121 Z1255 121),Z1831,(R u51 Z2607 51)⟩,⟨⟨(R Z763 u32 32),Z3966,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1391,(R u71 Z1999 71),(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3246,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z972 u148 148),Z4075,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1547,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z468,Z3495,Z468,Z468⟩,Z1105,Z1696,Z2468⟩,⟨⟨Z625,Z3906,Z625,Z625⟩,(R (R Z1293 u58 58) u154 154),Z1869,Z2712⟩,⟨⟨(R u1 Z809 1),Z3986,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1416,Z2038,(R u51 Z2823 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z2854 u115 115) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z828 65),Z3994,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1421,(R Z2063 u120 120)⟩,⟨⟨(R u7 Z295 7),Z3257,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z981,Z4082,Z981,Z981⟩,(R Z1555 u32 32),(R u110 Z2356 110)⟩,⟨⟨Z477,Z3521,Z477,Z477⟩,(R u7 Z1120 7),Z1705,(R u110 Z2475 110)⟩,⟨⟨Z633,Z3911,Z633,Z633⟩,Z1300,Z1881,Z2727⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z2936 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z4016,Z863,Z863⟩,Z1459,(R u110 Z2161 110)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3311 u120 120),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1002,Z4116,Z1002,Z1002⟩,Z1575,(R u110 Z2376 110)⟩,⟨⟨Z529,Z3611,Z529,Z529⟩,(R u71 Z1155 71),Z1741,(R u121 Z2522 121)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3935,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1339,(R u6 Z1921 6),(R u56 Z2756 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3098,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,Z4037,Z896,Z896⟩,Z1490,(R u107 Z2250 107)⟩,⟨⟨(R u65 Z399 65),Z3375,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1045,Z4148,Z1045,Z1045⟩,(R u96 Z1631 96),(R u107 Z2409 107)⟩,⟨⟨Z562,Z3670,Z562,Z562⟩,(R u57 Z1226 57),Z1800,Z2574⟩,⟨⟨(R u71 Z726 71),Z3951,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1373,(R u7 Z1968 7),Z2785⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3206 u122 122) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z945,Z4060,Z945,Z945⟩,(R u96 Z1518 96),Z2266⟩,⟨⟨Z446,Z3441,Z446,Z446⟩,(R u6 Z1077 6),(R u1 Z1656 1),Z2435⟩,⟨⟨Z599,Z3895,Z599,Z599⟩,Z1263,Z1841,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u96 Z781 96),Z3975,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1405,Z2005,(R u56 Z2810 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u56 Z2862 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z835 65),Z4000,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1431,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z302 71),(R Z3261 u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z988,Z4088,Z988,Z988⟩,(R u96 Z1561 96),(R u110 Z2360 110)⟩,⟨⟨Z503,Z3546,Z503,Z503⟩,(R u7 Z1127 7),Z1716,Z2486⟩,⟨⟨(R u6 Z644 6),Z3917,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1316,Z1889,Z2736⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z3026 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z4021,Z872,Z872⟩,Z1466,(R u107 Z2205 107)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3320,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1019,Z4122,Z1019,Z1019⟩,Z1586,(R u110 Z2380 110)⟩,⟨⟨Z539,Z3635,Z539,Z539⟩,(R u56 Z1170 56),Z1745,(R Z2537 u115 115)⟩,⟨⟨(R u7 Z694 7),Z3939,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1347 u59 59) u155 155),(R u110 (R u70 Z1940 70) 110),Z2760⟩⟩,⟨⟨⟨Z141,(R Z3102 u122 122),Z141,Z141⟩,⟨(R u51 Z902 51),Z4043,(R u51 Z902 51),(R u51 Z902 51)⟩,(R Z1502 u32 32),(R u107 Z2254 107)⟩,⟨⟨(R u65 Z411 65),Z3382,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1055 u69 69),Z4159,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u96 Z1635 96),(R u107 Z2414 107)⟩,⟨⟨Z567,Z3699,Z567,Z567⟩,(R u57 Z1234 57),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2586⟩,⟨⟨(R u71 Z732 71),Z3957,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1378,(R u7 Z1977 7),Z2796⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z950 u115 115),Z4065,(R Z950 u115 115),(R Z950 u115 115)⟩,(R u96 Z1523 96),Z2275⟩,⟨⟨Z453,Z3469,Z453,Z453⟩,(R u70 Z1093 70),(R u65 Z1676 65),(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨Z610,Z3899,Z610,Z610⟩,Z1277,Z1848,Z2693⟩,⟨⟨(R u1 Z795 1),Z3979,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1409,(R u56 Z2017 56),(R u56 Z2814 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z4006,Z847,Z847⟩,Z1440,Z2126⟩,⟨⟨(R u71 Z310 71),(R u96 Z3294 96),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z992,Z4105,Z992,Z992⟩,(R u96 Z1565 96),(R u110 Z2365 110)⟩,⟨⟨(R u107 Z510 107),Z3598,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u71 Z1139 71),Z1722,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z661 70),Z3923,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1320 u122 122),(R Z1900 u69 69),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z3038 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z4027,Z878,Z878⟩,(R Z1477 u125 125),(R u107 Z2215 107)⟩,⟨⟨(R u1 Z373 1),Z3324,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1028 u5 5),Z4137,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u96 Z1620 96),Z2385⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3644,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u96 Z1191 96),(R u51 Z1758 51),Z2560⟩,⟨⟨(R u7 Z703 7),Z3943,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1360,(R u70 Z1947 70),(R u56 Z2765 56)⟩⟩,⟨⟨⟨Z164,(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190),Z164,Z164⟩,⟨(R u51 Z911 51),Z4048,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u96 Z1509 96),(R u107 Z2258 107)⟩,⟨⟨Z425,Z3388,Z425,Z425⟩,⟨(R u6 Z1063 6),Z4166,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u96 Z1639 96),(R u107 Z2419 107)⟩,⟨⟨Z576,Z3754,Z576,Z576⟩,(R u121 Z1249 121),(R (R (R Z1825 u44 44) u52 52) u164 164),(R Z2591 u122 122)⟩,⟨⟨Z746,Z3963,Z746,Z746⟩,Z1385,(R u71 Z1993 71),(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z957,Z4070,Z957,Z957⟩,Z1534,(R (R (R Z2299 u46 46) u61 61) u173 173)⟩,⟨⟨Z460,Z3488,Z460,Z460⟩,(R u70 Z1100 70),(R Z1687 u105 105),(R u110 Z2463 110)⟩,⟨⟨Z618,Z3903,Z618,Z618⟩,(R Z1290 u154 154),Z1852,(R (R Z2698 u115 115) u120 120)⟩,⟨⟨(R u1 Z804 1),Z3983,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1413 96),(R u56 Z2025 56),(R u51 Z2819 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2926 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z4012,Z854,Z854⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2142 u46 46) u58 58) u170 170)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3302,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z998,Z4111,Z998,Z998⟩,(R u96 Z1570 96),(R u110 Z2369 110)⟩,⟨⟨(R u107 Z519 107),Z3606,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u71 Z1148 71),Z1730,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u70 Z670 70),Z3929,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1328,(R u6 Z1909 6),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3087,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z4032,Z886,Z886⟩,Z1481,(R u107 (R Z2219 u105 105) 107)⟩,⟨⟨(R u1 Z383 1),Z3352,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1037,Z4142,Z1037,Z1037⟩,(R u96 Z1626 96),Z2396⟩,⟨⟨Z556,Z3663,Z556,Z556⟩,Z1216,(R u107 Z1777 107),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z717 71),Z3947,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1369,Z1958,Z2770⟩⟩,⟨⟨⟨Z190,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z190,Z190⟩,⟨Z925,Z4054,Z925,Z925⟩,Z1513,Z2262⟩,⟨⟨Z434,Z3422,Z434,Z434⟩,(R u6 Z1071 6),(R u1 Z1649 1),Z2424⟩,⟨⟨Z580,Z3823,Z580,Z580⟩,(R u121 Z1257 121),Z1833,(R u51 Z2610 51)⟩,⟨⟨(R u96 Z768 96),Z3969,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1395,(R u71 Z2000 71),Z2806⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3247,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z973 u52 52) u148 148),Z4076,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1549,(R u110 Z2304 110)⟩,⟨⟨Z469,Z3501,Z469,Z469⟩,Z1110,Z1698,Z2469⟩,⟨⟨(R Z627 u69 69),Z3907,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1294 u58 58) u154 154),(R Z1874 u5 5),Z2713⟩,⟨⟨(R Z814 u145 145),Z3987,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1417,Z2042,(R u51 Z2824 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z2855 u115 115) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z830 65),Z3997,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1425,(R u57 Z2070 57)⟩,⟨⟨(R u7 Z297 7),(R Z3258 u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z983,Z4083,Z983,Z983⟩,(R Z1557 u32 32),(R u110 Z2357 110)⟩,⟨⟨Z480,Z3522,Z480,Z480⟩,(R u7 Z1122 7),Z1707,(R u110 Z2476 110)⟩,⟨⟨(R u6 Z635 6),Z3912,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1303,Z1883,Z2729⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2938 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z4017,Z866,Z866⟩,Z1460,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3317,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1003,Z4118,Z1003,Z1003⟩,Z1576,(R u110 Z2377 110)⟩,⟨⟨Z532,Z3613,Z532,Z532⟩,(R u71 Z1156 71),Z1742,(R u121 Z2523 121)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3936,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1924 6),(R u56 Z2757 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3099 u122 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z4039,Z898,Z898⟩,Z1491,(R u107 Z2251 107)⟩,⟨⟨(R u65 Z402 65),Z3376,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1048,Z4150,Z1048,Z1048⟩,(R u96 Z1632 96),Z2410⟩,⟨⟨Z563,Z3689,Z563,Z563⟩,(R u57 Z1229 57),Z1803,Z2579⟩,⟨⟨(R u71 Z727 71),Z3952,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1374,(R u7 Z1973 7),Z2786⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3211,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z947 u115 115),Z4061,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u96 Z1519 96),Z2267⟩,⟨⟨Z448,Z3443,Z448,Z448⟩,(R u70 Z1086 70),(R u1 Z1659 1),Z2444⟩,⟨⟨(R Z601 u5 5),Z3896,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1269,Z1845,Z2687⟩,⟨⟨(R u96 Z784 96),Z3976,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1406 96),Z2011,(R u56 (R u51 Z2811 51) 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u56 Z2863 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z837 65),Z4001,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1434,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z303 71),(R Z3263 u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z989,Z4089,Z989,Z989⟩,(R u96 Z1562 96),(R u110 Z2361 110)⟩,⟨⟨(R u107 Z504 107),Z3547,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u7 Z1129 7),Z1718,Z2488⟩,⟨⟨(R u6 Z647 6),Z3918,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1317 u122 122),Z1890,Z2738⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 (R u107 Z3028 107) 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z4023,Z873,Z873⟩,Z1468,(R u107 Z2206 107)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3321,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1022,Z4132,Z1022,Z1022⟩,(R u96 Z1614 96),(R u110 Z2381 110)⟩,⟨⟨Z544,Z3639,Z544,Z544⟩,(R u56 Z1176 56),Z1746,Z2541⟩,⟨⟨(R u7 Z695 7),Z3940,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1941 70),Z2761⟩⟩,⟨⟨⟨Z161,Z3103,Z161,Z161⟩,⟨Z903,Z4045,Z903,Z903⟩,(R Z1505 u32 32),(R u107 Z2255 107)⟩,⟨⟨(R Z417 u105 105),Z3384,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R Z1056 u69 69),Z4160,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u96 Z1636 96),(R u107 Z2415 107)⟩,⟨⟨Z568,Z3703,Z568,Z568⟩,(R u57 Z1235 57),(R (R Z1821 u44 44) u164 164),(R Z2588 u122 122)⟩,⟨⟨Z735,Z3958,Z735,Z735⟩,Z1379,(R u7 Z1978 7),Z2797⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z951,Z4066,Z951,Z951⟩,Z1525,Z2276⟩,⟨⟨Z454,Z3470,Z454,Z454⟩,(R u70 Z1095 70),(R u65 Z1679 65),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z612,Z3900,Z612,Z612⟩,Z1280,Z1849,(R (R Z2694 u115 115) u120 120)⟩,⟨⟨(R u1 Z798 1),Z3980,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1410,(R u56 Z2019 56),(R u56 Z2815 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R u56 Z2883 56) u64 64) u184 184),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,Z4009,Z849,Z849⟩,Z1442,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170)⟩,⟨⟨(R u71 Z311 71),Z3296,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z993,Z4106,Z993,Z993⟩,(R u96 Z1566 96),(R u110 Z2366 110)⟩,⟨⟨Z512,Z3599,Z512,Z512⟩,(R u71 Z1142 71),Z1724,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z664 70),Z3924,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1321 u122 122),(R Z1901 u69 69),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 (R u107 Z3041 107) 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z4029,Z880,Z880⟩,(R Z1478 u125 125),(R u107 Z2216 107)⟩,⟨⟨(R u1 Z376 1),Z3327,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1032,Z4138,Z1032,Z1032⟩,(R u96 Z1621 96),Z2386⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3645,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u96 Z1194 96),(R Z1768 u43 43),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z704 7),Z3944,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1362,(R u110 (R u70 Z1949 70) 110),(R u56 Z2766 56)⟩⟩,⟨⟨⟨Z187,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z187,Z187⟩,⟨(R u51 Z913 51),Z4049,(R u51 Z913 51),(R u51 Z913 51)⟩,(R u96 Z1510 96),(R u107 Z2259 107)⟩,⟨⟨Z428,Z3390,Z428,Z428⟩,⟨(R u6 Z1065 6),Z4167,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1640,(R u107 Z2420 107)⟩,⟨⟨Z577,Z3756,Z577,Z577⟩,(R u121 Z1251 121),Z1827,(R Z2592 u122 122)⟩,⟨⟨Z752,Z3964,Z752,Z752⟩,Z1389,(R u71 Z1994 71),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3242,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z963,Z4072,Z963,Z963⟩,Z1545,(R (R (R Z2300 u46 46) u61 61) u173 173)⟩,⟨⟨Z463,Z3489,Z463,Z463⟩,(R u70 Z1102 70),Z1693,(R u110 Z2464 110)⟩,⟨⟨Z619,Z3904,Z619,Z619⟩,(R (R Z1291 u58 58) u154 154),Z1860,Z2700⟩,⟨⟨(R u1 Z806 1),Z3984,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1414 96),(R u56 Z2028 56),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2927 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z4013,Z856,Z856⟩,(R (R Z1454 u61 61) u157 157),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170)⟩,⟨⟨Z315,(R u96 Z3303 96),Z315,Z315⟩,⟨Z999,Z4112,Z999,Z999⟩,Z1571,(R u110 Z2371 110)⟩,⟨⟨Z521,Z3608,Z521,Z521⟩,(R u71 Z1150 71),Z1731,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z673 70),Z3930,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1333,(R u6 Z1912 6),Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3095,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z4033,Z889,Z889⟩,Z1486,(R u107 (R Z2220 u105 105) 107)⟩,⟨⟨(R u1 Z385 1),Z3353,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1039,Z4144,Z1039,Z1039⟩,(R u96 Z1627 96),Z2398⟩,⟨⟨Z557,Z3665,Z557,Z557⟩,(R u57 Z1220 57),(R u107 Z1783 107),Z2568⟩,⟨⟨(R u71 Z720 71),Z3948,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1370,(R u7 Z1962 7),Z2771⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u110 Z3198 110),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z926,Z4055,Z926,Z926⟩,Z1514,Z2263⟩,⟨⟨Z437,Z3424,Z437,Z437⟩,(R u6 Z1073 6),(R u1 Z1650 1),(R u107 Z2425 107)⟩,⟨⟨Z583,Z3854,Z583,Z583⟩,(R u121 Z1258 121),Z1835,(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u96 Z771 96),Z3970,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1402 96),(R u71 Z2002 71),(R u56 (R u51 Z2807 51) 56)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3254,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R (R Z975 u52 52) u148 148),Z4078,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1550,(R u110 Z2306 110)⟩,⟨⟨Z472,Z3505,Z472,Z472⟩,(R u7 Z1113 7),Z1699,Z2470⟩,⟨⟨(R Z628 u69 69),Z3908,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1295 u58 58) u154 154),(R Z1875 u5 5),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u65 Z821 65),Z3988,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1418 96),Z2048,Z2846⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461730 ok2461730)
