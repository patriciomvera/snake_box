import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2462271 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 62129722712165) (lf 155653) (lf 155653)) (node (lf 3422871587) (lf 3227975) (lf 3422871587) (lf 3422871587)) (node (lf 16711622837) (lf 16644522042) (lf 16711622837) (lf 16711622837)) (lf 101553901283135817486237712)) (node (node (lf 918828892453732484) (lf 1144046262788374702) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920688686960707141640) (lf 3309933) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 34638576148527) (lf 50033349713947)) (node (node (lf 99516339658901) (lf 140203706269886) (lf 99516339658901) (lf 99516339658901)) (node (lf 8707709976289488486564) (lf 16107217008) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530505150531) (lf 12913153249393756454942)) (node (node (lf 2214830107) (lf 3424547) (lf 2214830107) (lf 2214830107)) (node (lf 31339638579237) (lf 16107315312) (lf 31339638579237) (lf 31339638579237)) (lf 129206509478091) (lf 1603340847750348836))) (node (node (node (lf 1597587) (lf 110016382146554406048989228) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 3457359) (lf 55528894275619) (lf 55528894275619)) (node (lf 34638576050203) (lf 131955623329876) (lf 34638576050203) (lf 34638576050203)) (lf 5704933395)) (node (node (lf 1695903) (lf 132507192107217) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 3449251) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 17114325167) (lf 1810525)) (node (node (lf 12282175639) (lf 3383707) (lf 12282175639) (lf 12282175639)) (node (lf 11745452199) (lf 12080701492) (lf 11745452199) (lf 11745452199)) (lf 125908377215173) (lf 17114587295)) (node (node (lf 12684894365) (lf 3260715) (lf 12684894365) (lf 12684894365)) (node (lf 103915996995749) (lf 128653061865496) (lf 103915996995749) (lf 103915996995749)) (lf 6241787981) (lf 7449894951))) (node (node (node (lf 581639) (lf 139104396091565) (lf 581639) (lf 581639)) (node (lf 125906229502117) (lf 3359067) (lf 125906229502117) (lf 125906229502117)) (node (lf 855787295844221082) (lf 139653010145376) (lf 855787295844221082) (lf 855787295844221082)) (lf 121510330671253)) (node (node (lf 5570207763) (lf 811059) (lf 5570207763) (lf 5570207763)) (node (lf 129204227498147) (lf 3539327) (lf 129204227498147) (lf 129204227498147)) (lf 12685090993) (lf 68725718556701)) (node (node (lf 10330428896601853558792) (lf 3326223) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11879702701) (lf 15704580202) (lf 11879702701) (lf 11879702701)) (lf 13893165251) (lf 15101321425)) (node (node (lf 6375858207) (lf 3408183) (lf 6375858207) (lf 6375858207)) (node (lf 30239992635415) (lf 138549740404776) (lf 30239992635415) (lf 30239992635415)) (lf 8707854109071898132676) (lf 132506789159081))) (node (node (node (lf 237573) (lf 69826572574767) (lf 237573) (lf 237573)) (node (lf 100616656707747) (lf 3457381) (lf 100616656707747) (lf 100616656707747)) (lf 12685107357) (lf 2039961)) (node (node (lf 29139004465171) (lf 139104060407996) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094042157) (lf 12214902838) (lf 4094042157) (lf 4094042157)) (lf 5570617411) (lf 139103053717709)) (node (node (lf 10404224882845128286226) (lf 3522841) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3691405347) (lf 12215001142) (lf 3691405347) (lf 3691405347)) (lf 14027399365) (lf 7181459491)) (node (node (lf 53328528777241) (lf 3277117) (lf 53328528777241) (lf 53328528777241)) (node (lf 31339772813337) (lf 116560447045686) (lf 31339772813337) (lf 31339772813337)) (lf 16040730831) (lf 13355938164705535475754)))) (node (node (node (node (lf 548871) (lf 68726792478821) (lf 548871) (lf 548871)) (node (lf 11476967587) (lf 3424585) (lf 11476967587) (lf 11476967587)) (node (lf 12416524441) (lf 119860189937736) (lf 12416524441) (lf 12416524441)) (lf 132506252353743)) (node (node (lf 253959) (lf 1144045712696787118) (lf 253959) (lf 253959)) (node (lf 128104447402149) (lf 3408241) (lf 128104447402149) (lf 128104447402149)) (lf 69823216705567) (lf 12765561280206010400794)) (node (node (lf 7822122132367603810436) (lf 3219847) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228259887) (lf 16912523388) (lf 4228259887) (lf 4228259887)) (lf 55531042054213) (lf 123710025195679)) (node (node (lf 2214830101) (lf 3227941) (lf 2214830101) (lf 2214830101)) (node (lf 29140480991253) (lf 16912621692) (lf 29140480991253) (lf 29140480991253)) (lf 120410416439491) (lf 130307497681093))) (node (node (node (lf 73733) (lf 139104396091627) (lf 73733) (lf 73733)) (node (lf 55528894341157) (lf 3342673) (lf 55528894341157) (lf 55528894341157)) (node (lf 11584834534455803985946) (lf 123159932829786) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1744981)) (node (node (lf 139273) (lf 132507191877809) (lf 139273) (lf 139273)) (node (lf 25841543503907) (lf 3391869) (lf 25841543503907) (lf 25841543503907)) (lf 140200551866551) (lf 53332555816989)) (node (node (lf 12282224791) (lf 3293449) (lf 12282224791) (lf 12282224791)) (node (lf 16040452263) (lf 12483354682) (lf 16040452263) (lf 16040452263)) (lf 8412670170696942895236) (lf 53332690051105)) (node (node (lf 14832607389) (lf 3522861) (lf 14832607389) (lf 14832607389)) (node (lf 103915996881045) (lf 139648178307096) (lf 103915996881045) (lf 103915996881045)) (lf 7315628109) (lf 1612349146315407398))) (node (node (node (lf 1630343) (lf 9298240007368015970476) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 3277149) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1548349) (lf 138553766936676) (lf 1548349) (lf 1548349)) (lf 1630359)) (node (node (lf 5570256915) (lf 1851570) (lf 5570256915) (lf 5570256915)) (node (lf 129205167055019) (lf 1106053) (lf 129205167055019) (lf 129205167055019)) (lf 855787295642878112) (lf 139103322218715)) (node (node (lf 10268893321) (lf 3195157) (lf 10268893321) (lf 10268893321)) (node (lf 16174686383) (lf 2031751) (lf 16174686383) (lf 16174686383)) (lf 40136939708425) (lf 123709890896033)) (node (node (lf 12819112095) (lf 3522871) (lf 12819112095) (lf 12819112095)) (node (lf 11437233557518980268054) (lf 109963242962996) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6376005711) (lf 1080992018976014504))) (node (node (node (lf 630813) (lf 69826438324303) (lf 630813) (lf 630813)) (node (lf 819747502366670982) (lf 3408231) (lf 819747502366670982) (lf 819747502366670982)) (lf 139100906021045) (lf 16711852233)) (node (node (lf 46731190542357) (lf 69826438225983) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315365933) (lf 13422862408) (lf 7315365933) (lf 7315365933)) (lf 13356277955) (lf 9298167940976811344028)) (node (node (lf 102814874558611) (lf 3277083) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282405043) (lf 13422960712) (lf 12282405043) (lf 12282405043)) (lf 8560226109437932765320) (lf 15772442819)) (node (node (lf 10805829785) (lf 3309887) (lf 10805829785) (lf 10805829785)) (node (lf 1405154423310975000) (lf 128655075131446) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 16040714439) (lf 131407546245291)))) (node (node (node (node (lf 9518817198302440767492) (lf 68726792478765) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013854883) (lf 3162443) (lf 12013854883) (lf 12013854883)) (node (lf 9150418326558640242840) (lf 131954818023496) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 132506252353737)) (node (node (lf 9961593105864873607174) (lf 62129856716849) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222821) (lf 3506545) (lf 101716705222821) (lf 101716705222821)) (lf 11732696719070832476190) (lf 121510733373595)) (node (node (lf 30238247673875) (lf 3293443) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449468971) (lf 1187847) (lf 7449468971) (lf 7449468971)) (lf 97926681115943859833552900) (lf 140202833862863)) (node (node (lf 6241361941) (lf 3408169) (lf 6241361941) (lf 6241361941)) (node (lf 33538661720085) (lf 98966247473176) (lf 33538661720085) (lf 33538661720085)) (lf 981897982156300482) (lf 128108474179749))) (node (node (node (lf 1122437) (lf 130307900350669) (lf 1122437) (lf 1122437)) (node (lf 99517145063587) (lf 3277139) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399648939) (lf 16644784218) (lf 103916399648939) (lf 103916399648939)) (lf 1531274456545771588)) (node (node (lf 1187977) (lf 132506789224625) (lf 1187977) (lf 1187977)) (node (lf 58827831894059) (lf 3506557) (lf 58827831894059) (lf 58827831894059)) (lf 140200551833759) (lf 68725718605901)) (node (node (lf 13745439023113) (lf 3260685) (lf 13745439023113) (lf 13745439023113)) (node (lf 26941189365801) (lf 14228185172) (lf 26941189365801) (lf 26941189365801)) (lf 43435608825923) (lf 12986944728738600452128)) (node (node (lf 2214846487) (lf 3309873) (lf 2214846487) (lf 2214846487)) (node (lf 846776247694688404) (lf 109962437656616) (lf 846776247694688404) (lf 846776247694688404)) (lf 14832738507) (lf 136905372803301))) (node (node (node (lf 79791760605864921497911300) (lf 7584211051) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239724216359) (lf 3408225) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723570860077) (lf 138554169589866) (lf 68723570860077) (lf 68723570860077)) (lf 1745097)) (node (node (lf 12013707411) (lf 208915598770268) (lf 12013707411) (lf 12013707411)) (node (lf 1053944579064430763) (lf 1187973) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 104465954111648) (lf 121510733455517)) (node (node (lf 12416393365) (lf 3211543) (lf 12416393365) (lf 12416393365)) (node (lf 16174686377) (lf 17046757502) (lf 16174686377) (lf 16174686377)) (lf 12101424440460528091144) (lf 827491)) (node (node (lf 14966579355) (lf 3277113) (lf 14966579355) (lf 14966579355)) (node (lf 100617327796375) (lf 125356405981236) (lf 100617327796375) (lf 100617327796375)) (lf 7449731147) (lf 61030211084363))) (node (node (node (lf 1417361) (lf 140203907735787) (lf 1417361) (lf 1417361)) (node (lf 26940786663461) (lf 3539303) (lf 26940786663461) (lf 26940786663461)) (lf 12685058205) (lf 16711950489)) (node (node (lf 83418980732527781374738436) (lf 1720444884026638398) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992683) (lf 14630821978) (lf 12684992683) (lf 12684992683)) (lf 15235342531) (lf 1826911)) (node (node (lf 120407194820755) (lf 3440927) (lf 120407194820755) (lf 120407194820755)) (node (lf 12550856883) (lf 14630920282) (lf 12550856883) (lf 12550856883)) (lf 58829979623499) (lf 59930162520133)) (node (node (lf 15100813465) (lf 3391811) (lf 15100813465) (lf 15100813465)) (node (lf 136901614297269) (lf 139650191573046) (lf 136901614297269) (lf 136901614297269)) (lf 53331750412361) (lf 131407411765419)))) (node (node (node (node (lf 1204359) (lf 68727060930637) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 3293515) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 33539064487963) (lf 119860995244116) (lf 33539064487963) (lf 33539064487963)) (lf 8855446076609906933904)) (node (node (lf 1302663) (lf 13577312605488510795824) (lf 1302663) (lf 1302663)) (node (lf 128105521225897) (lf 3473779) (lf 128105521225897) (lf 128105521225897)) (lf 17114325179) (lf 122060556427418)) (node (node (lf 100615582834835) (lf 3449251) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702699) (lf 10201653272) (lf 11879702699) (lf 11879702699)) (lf 125907840311491) (lf 14967070879)) (node (node (lf 10537361557) (lf 3522857) (lf 10537361557) (lf 10537361557)) (node (lf 11363446580124630417428) (lf 116558433779736) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5167996997) (lf 1044961022799544484))) (node (node (node (lf 1105927) (lf 139104396091621) (lf 1105927) (lf 1105927)) (node (lf 125906229436579) (lf 3424597) (lf 125906229436579) (lf 125906229436579)) (node (lf 105015911276699) (lf 128657893703776) (lf 105015911276699) (lf 105015911276699)) (lf 1531274456545656852)) (node (node (lf 1204243) (lf 1085498367919390896) (lf 1204243) (lf 1204243)) (node (lf 10994736881380318609451) (lf 3408255) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12819341473) (lf 53332555767837)) (node (node (lf 31338296188949) (lf 3211535) (lf 31338296188949) (lf 31338296188949)) (node (lf 11215841098488869093392) (lf 15033491552) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 12027628456416746422278) (lf 1585320401323032608)) (node (node (lf 4228112411) (lf 3473717) (lf 4228112411) (lf 4228112411)) (node (lf 34638441930775) (lf 125355600674856) (lf 34638441930775) (lf 34638441930775)) (lf 15906513101) (lf 136904835899561))) (node (node (node (lf 7379454313395251101828) (lf 8523751535) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3691307043) (lf 3514795) (lf 3691307043) (lf 3691307043)) (node (lf 11658617006051033448476) (lf 139654083887216) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 2040033)) (node (node (lf 801725406134829203) (lf 139104127525053) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3020251173) (lf 11275378728) (lf 3020251173) (lf 3020251173)) (lf 5033730115) (lf 139103322218709)) (node (node (lf 50029859676187) (lf 3408153) (lf 50029859676187) (lf 50029859676187)) (node (lf 3959857203) (lf 11275477032) (lf 3959857203) (lf 3959857203)) (lf 1477224663142137864) (lf 876643)) (node (node (lf 8191210140627843104918) (lf 3440955) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 855785096552431766) (lf 138550545711156) (lf 855785096552431766) (lf 855785096552431766)) (lf 100949364644900102929465414) (lf 59930564976683))) (node (node (node (lf 1679493) (lf 140203907735727) (lf 1679493) (lf 1679493)) (node (lf 26940786647049) (lf 3457387) (lf 26940786647049) (lf 26940786647049)) (lf 139100905971885) (lf 52233044189259)) (node (node (lf 117108257235091) (lf 17114710238) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906250925) (lf 15301910628) (lf 15906250925) (lf 15906250925)) (lf 42336097181763) (lf 69825498701903)) (node (node (lf 981871590655615122) (lf 3244321) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12550824083) (lf 15302008932) (lf 12550824083) (lf 12550824083)) (lf 12175328513094859710530) (lf 1603340847750594628)) (node (node (lf 2885984291) (lf 3227973) (lf 2885984291) (lf 2885984291)) (node (lf 101717107875993) (lf 123157785346106) (lf 101717107875993) (lf 101717107875993)) (lf 62127843418185) (lf 1071986469458493610))))) (node (node (node (node (node (lf 286725) (lf 68727060930667) (lf 286725) (lf 286725)) (node (lf 6644129827) (lf 3342663) (lf 6644129827) (lf 6644129827)) (node (lf 101716973658265) (lf 138550948364346) (lf 101716973658265) (lf 101716973658265)) (lf 101553901350691461298487312)) (node (node (lf 253969) (lf 1080995317913600174) (lf 253969) (lf 253969)) (node (lf 10920724715757726105608) (lf 3342701) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 34638576148511) (lf 12765570287955625001034)) (node (node (lf 117110136316053) (lf 3162371) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433647) (lf 2031621) (lf 1433647) (lf 1433647)) (lf 55531042021443) (lf 15101321435)) (node (node (lf 1946378261) (lf 3457315) (lf 1946378261) (lf 1946378261)) (node (lf 31339638579221) (lf 2031633) (lf 31339638579221) (lf 31339638579221)) (lf 120410282221763) (lf 130307766132963))) (node (node (node (lf 1597603) (lf 110016824881924623630434348) (lf 1597603) (lf 1597603)) (node (lf 29140078370853) (lf 3178833) (lf 29140078370853) (lf 29140078370853)) (node (lf 32439015923739) (lf 16644735060) (lf 32439015923739) (lf 32439015923739)) (lf 6107586627)) (node (node (lf 1695919) (lf 132507192107185) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 3187075) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 17114325151) (lf 53332555817045)) (node (node (lf 100615985488019) (lf 3178761) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226795) (lf 12214255623) (lf 12819226795) (lf 12819226795)) (lf 125908377247941) (lf 9371954918371161129118)) (node (node (lf 14832378013) (lf 3309867) (lf 14832378013) (lf 14832378013)) (node (lf 99517816152213) (lf 131951596797976) (lf 99517816152213) (lf 99517816152213)) (lf 7315529805) (lf 7449665575))) (node (node (node (lf 1122439) (lf 139104127590605) (lf 1122439) (lf 1122439)) (node (lf 6641602578041397330052) (lf 3391835) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 855787295844155546) (lf 128658162139236) (lf 855787295844155546) (lf 855787295844155546)) (lf 120960574849172)) (node (node (lf 1812127763) (lf 679987) (lf 1812127763) (lf 1812127763)) (node (lf 129205167038635) (lf 57349) (lf 129205167038635) (lf 129205167038635)) (lf 12685090977) (lf 105180088500219139439820828)) (node (node (lf 10330428900450345598984) (lf 3358995) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132503030849709) (lf 16107044871) (lf 132503030849709) (lf 132503030849709)) (lf 927851487757353094) (lf 123710025113761)) (node (node (lf 86441664369572614550798358) (lf 3424567) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 34638307581975) (lf 139649252048936) (lf 34638307581975) (lf 34638307581975)) (lf 1695823) (lf 136904835670185))) (node (node (node (lf 368645) (lf 8523735147) (lf 368645) (lf 368645)) (node (lf 100617059377319) (lf 3506533) (lf 100617059377319) (lf 100617059377319)) (lf 16980091067) (lf 15101239497)) (node (node (lf 46731190509587) (lf 139104060407996) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315267629) (lf 12482723845) (lf 7315267629) (lf 7315267629)) (lf 5570650179) (lf 139103053717661)) (node (node (lf 10404368998033204142098) (lf 3162395) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3691405331) (lf 12482723857) (lf 3691405331) (lf 3691405331)) (lf 128107132035269) (lf 15772459235)) (node (node (lf 10625473221738958618640) (lf 3309885) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 31339772715033) (lf 119858981978166) (lf 31339772715033) (lf 31339772715033)) (lf 13893198023) (lf 13355938164155175485482)))) (node (node (node (node (lf 286739) (lf 59930565189709) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 3457353) (lf 12013838499) (lf 12013838499)) (node (lf 16711622825) (lf 123158724870216) (lf 16711622825) (lf 16711622825)) (lf 123709085556937)) (node (node (lf 385055) (lf 1974385) (lf 385055) (lf 385055)) (node (lf 97318121824393) (lf 3441009) (lf 97318121824393) (lf 97318121824393)) (lf 69823216672815) (lf 12765570287405265141786)) (node (node (lf 7822230220957683957892) (lf 3227907) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449485359) (lf 17046683653) (lf 7449485359) (lf 7449485359)) (lf 55531042086981) (lf 15101321423)) (node (node (lf 4093911069) (lf 3309861) (lf 4093911069) (lf 4093911069)) (node (lf 33538930286629) (lf 17046683665) (lf 33538930286629) (lf 33538930286629)) (lf 129206509461699) (lf 125909316706469))) (node (node (node (lf 172037) (lf 132507057873101) (lf 172037) (lf 172037)) (node (lf 88253503491431971867082756) (lf 3162451) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11584825526706189451290) (lf 125358956118106) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 51132995625029)) (node (node (lf 270353) (lf 132507057856721) (lf 270353) (lf 270353)) (node (lf 32438613270563) (lf 3416479) (lf 32438613270563) (lf 32438613270563)) (lf 140200551866543) (lf 51133398294605)) (node (node (lf 6715326495144419672198) (lf 3178765) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040583343) (lf 13422362631) (lf 16040583343) (lf 16040583343)) (lf 8412670172895966150788) (lf 53332689952801)) (node (node (lf 8117414157133615939732) (lf 3178801) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 846777897163571364) (lf 98967321215016) (lf 846777897163571364) (lf 846777897163571364)) (lf 100344827939109294114947140) (lf 196819158614054))) (node (node (node (lf 40134926082057) (lf 9298226494919463764140) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368103) (lf 3277151) (lf 1368103) (lf 1368103)) (node (lf 33539064504365) (lf 139653278580836) (lf 33539064504365) (lf 33539064504365)) (lf 14966907031)) (node (node (lf 82814444134824463330082835) (lf 16712016057) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167022243) (lf 139269) (lf 129205167022243) (lf 129205167022243)) (lf 104466222612656) (lf 123709890977949)) (node (node (lf 88520954912905) (lf 3227925) (lf 88520954912905) (lf 88520954912905)) (node (lf 11879686313) (lf 16912449543) (lf 11879686313) (lf 11879686313)) (lf 44535120453641) (lf 15101206689)) (node (node (lf 14966595743) (lf 3178809) (lf 14966595743) (lf 14966595743)) (node (lf 11437260579116744491030) (lf 116560312827956) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449747535) (lf 1117020815994978472))) (node (node (node (lf 630829) (lf 69826438324271) (lf 630829) (lf 630829)) (node (lf 819750800968704134) (lf 3424615) (lf 819750800968704134) (lf 819750800968704134)) (lf 139100906021037) (lf 16711852185)) (node (node (lf 46732801155093) (lf 210015244632158) (lf 46732801155093) (lf 46732801155093)) (node (lf 90673421238059478307651620) (lf 14227767301) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13624713411) (lf 9298167940976811278492)) (node (node (lf 120407060603027) (lf 3440925) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550840499) (lf 14227767313) (lf 12550840499) (lf 12550840499)) (lf 1663051) (lf 15772442787)) (node (node (lf 15100813471) (lf 3350935) (lf 15100813471) (lf 15100813471)) (node (lf 12416639157) (lf 131953610063926) (lf 12416639157) (lf 12416639157)) (lf 16040845519) (lf 130307900334251)))) (node (node (node (node (lf 1204357) (lf 68727060930661) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 3195211) (lf 15235080355) (lf 15235080355)) (node (lf 1531963) (lf 16644636744) (lf 1531963) (lf 1531963)) (lf 8265082710607389065360)) (node (node (lf 1302673) (lf 1657386792662171728) (lf 1302673) (lf 1302673)) (node (lf 97318121808009) (lf 3359091) (lf 97318121808009) (lf 97318121808009)) (lf 12819325111) (lf 122610245001371)) (node (node (lf 30238650343447) (lf 3326211) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243495) (lf 1105937) (lf 4228243495) (lf 4228243495)) (lf 112713432342723) (lf 140202833862815)) (node (node (lf 6241624093) (lf 3424553) (lf 6241624093) (lf 6241624093)) (node (lf 93089501971846011145191444) (lf 100065759117336) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1053955576194228418) (lf 130307497435301))) (node (node (node (lf 1220741) (lf 130307900350637) (lf 1220741) (lf 1220741)) (node (lf 125905424130211) (lf 3342675) (lf 125905424130211) (lf 125905424130211)) (node (lf 103916399648923) (lf 138553095848026) (lf 103916399648923) (lf 103916399648923)) (lf 1531274456545771540)) (node (node (lf 1319057) (lf 1085498367919587536) (lf 1319057) (lf 1319057)) (node (lf 58827831861283) (lf 3539325) (lf 58827831861283) (lf 58827831861283)) (lf 9371806279240076607646) (lf 68725718605853)) (node (node (lf 31338296188951) (lf 3293453) (lf 31338296188951) (lf 31338296188951)) (node (lf 62125695688749) (lf 14630469639) (lf 62125695688749) (lf 62125695688749)) (lf 4899528771) (lf 1585320401457348640)) (node (node (lf 4228128799) (lf 3375413) (lf 4228128799) (lf 4228128799)) (node (lf 846777897163456660) (lf 116559507521576) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480331) (lf 132506789388489))) (node (node (node (lf 110512261243017) (lf 69826572574827) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154452519) (lf 3440993) (lf 3154452519) (lf 3154452519)) (node (lf 68723570860061) (lf 139653681234026) (lf 68723570860061) (lf 68723570860061)) (lf 2040021)) (node (node (lf 10403111059) (lf 208915598770236) (lf 10403111059) (lf 10403111059)) (node (lf 1053944578930204834) (lf 10200743941) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 103366442483872) (lf 139103053766861)) (node (node (lf 6789122479188201341064) (lf 3227927) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855234388183685070992) (lf 10200743953) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 12101424440460528091144) (lf 7181475939)) (node (node (lf 12819095703) (lf 3309881) (lf 12819095703) (lf 12819095703)) (node (lf 855785096552530086) (lf 128654940913716) (lf 855785096552530086) (lf 855785096552530086)) (lf 6375989319) (lf 61030211084331))) (node (node (node (lf 1679505) (lf 132507192090831) (lf 1679505) (lf 1679505)) (node (lf 22542605918217) (lf 3359083) (lf 22542605918217) (lf 22542605918217)) (lf 16980091061) (lf 16711753881)) (node (node (lf 83418980840616371454885892) (lf 1720444884026638398) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906218155) (lf 15033171973) (lf 15906218155) (lf 15906218155)) (lf 15235375299) (lf 53332690034767)) (node (node (lf 120409073901723) (lf 3473695) (lf 120409073901723) (lf 120409073901723)) (node (lf 12282388643) (lf 15033171985) (lf 12282388643) (lf 12282388643)) (lf 58829979639883) (lf 59930162520101)) (node (node (lf 8264866511433774596240) (lf 3490115) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12416639145) (lf 109963645616186) (lf 12416639145) (lf 12416639145)) (lf 62127843434569) (lf 129207851638955)))) (node (node (node (node (lf 1335431) (lf 68727060930605) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 3342667) (lf 1351717) (lf 1351717)) (node (lf 33539064422427) (lf 123159530176596) (lf 33539064422427) (lf 33539064422427)) (lf 8855446076609772716176)) (node (node (lf 1433735) (lf 1657386792661942320) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 3506547) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12819292335) (lf 999920078253801626)) (node (node (lf 10268893331) (lf 3482023) (lf 10268893331) (lf 10268893331)) (node (lf 11879702695) (lf 11274616839) (lf 11879702695) (lf 11879702695)) (lf 125908377182403) (lf 140202699612367)) (node (node (lf 12684861595) (lf 3162411) (lf 12684861595) (lf 12684861595)) (node (lf 11363464594523139899412) (lf 119856968712216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241755211) (lf 1062975421309026468))) (node (node (node (lf 73735) (lf 132507057823949) (lf 73735) (lf 73735)) (node (lf 99517413531813) (lf 3473749) (lf 99517413531813) (lf 99517413531813)) (node (lf 105015911211163) (lf 131956428636256) (lf 105015911211163) (lf 105015911211163)) (lf 14832804037)) (node (node (lf 1543675923) (lf 1085498367650955440) (lf 1543675923) (lf 1543675923)) (node (lf 102816082665643) (lf 3441023) (lf 102816082665643) (lf 102816082665643)) (lf 12819308721) (lf 68725987057741)) (node (node (lf 31338296188937) (lf 3244303) (lf 31338296188937) (lf 31338296188937)) (node (lf 11216124826914795126800) (lf 15301640199) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 113812943986883) (lf 15101321437)) (node (node (lf 6375596059) (lf 3506485) (lf 6375596059) (lf 6375596059)) (node (lf 31339772698647) (lf 128654135607336) (lf 31339772698647) (lf 31339772698647)) (lf 14832738501) (lf 128108474212521))) (node (node (node (lf 237585) (lf 7584211023) (lf 237585) (lf 237585)) (node (lf 3691372583) (lf 3375461) (lf 3691372583) (lf 3691372583)) (node (lf 11658900734477227884572) (lf 16913465468) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 1843353)) (node (node (lf 1220629) (lf 16980476124) (lf 1220629) (lf 1220629)) (node (lf 4094009387) (lf 12080021509) (lf 4094009387) (lf 4094009387)) (lf 5570601027) (lf 123709890928797)) (node (node (lf 50031738724379) (lf 3424537) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187619) (lf 12080021521) (lf 3557187619) (lf 3557187619)) (lf 128106595147973) (lf 811075)) (node (node (lf 1318945) (lf 3506491) (lf 1318945) (lf 1318945)) (node (lf 855784546461073558) (lf 139650057355316) (lf 855784546461073558) (lf 855784546461073558)) (lf 14027448523) (lf 61030076801099))) (node (node (node (lf 1417373) (lf 140203773485263) (lf 1417373) (lf 1417373)) (node (lf 31338833158153) (lf 3506539) (lf 31338833158153) (lf 31338833158153)) (lf 139100905971869) (lf 52233044189211)) (node (node (lf 99516339626131) (lf 17114710206) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992677) (lf 15704342533) (lf 12684992677) (lf 12684992677)) (lf 46734143692867) (lf 69825498701855)) (node (node (lf 981886983818403986) (lf 3277089) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 6863008549520194945170) (lf 15704342545) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 12175328519692063703115) (lf 1603340847750594596)) (node (node (lf 3422855203) (lf 3342661) (lf 3422855203) (lf 3422855203)) (node (lf 136901614297257) (lf 125356808634426) (lf 136901614297257) (lf 136901614297257)) (lf 62128917192781) (lf 1062978719843958954))))) (node (node (node (node (node (lf 548869) (lf 62129722712141) (lf 548869) (lf 548869)) (node (lf 87650737709102135901454371) (lf 3375433) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 136901614280873) (lf 139650460008506) (lf 136901614280873) (lf 136901614280873)) (lf 132505178595533)) (node (node (lf 385041) (lf 9372026984762365821102) (lf 385041) (lf 385041)) (node (lf 10920724719606218145800) (lf 3285391) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 69823216705591) (lf 12765570287955625000986)) (node (node (lf 117110136348821) (lf 3187075) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719403) (lf 2031749) (lf 3288719403) (lf 3288719403)) (lf 46734412161093) (lf 123710025195727)) (node (node (lf 4093878299) (lf 3522851) (lf 4093878299) (lf 4093878299)) (node (lf 33538661834789) (lf 2031761) (lf 33538661834789) (lf 33538661834789)) (lf 129206375243971) (lf 128108474425541))) (node (node (node (lf 873787397950718084) (lf 110016824868412175078228012) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357437477) (lf 3211601) (lf 55528357437477) (lf 55528357437477)) (node (lf 11584834534455804051498) (lf 138552693194836) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6107586579)) (node (node (lf 927837191354318982) (lf 132507192074449) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034107016) (lf 3219847) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 105015911309487) (lf 53332555817037)) (node (node (lf 10671546515) (lf 3211529) (lf 10671546515) (lf 10671546515)) (node (lf 16040452267) (lf 12214919222) (lf 16040452267) (lf 16040452267)) (lf 7822338331541218279556) (lf 1843297)) (node (node (lf 12684861589) (lf 3326251) (lf 12684861589) (lf 12684861589)) (node (lf 103916265447589) (lf 16644243480) (lf 103916265447589) (lf 103916265447589)) (lf 6241755205) (lf 196819964149830))) (node (node (node (lf 1237127) (lf 139104127590573) (lf 1237127) (lf 1237127)) (node (lf 8412490009117514285188) (lf 3440987) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 846779546229620890) (lf 131956697071716) (lf 846779546229620890) (lf 846779546229620890)) (lf 1827015)) (node (node (lf 5570224147) (lf 203416228479026) (lf 5570224147) (lf 5570224147)) (node (lf 102816082649251) (lf 1105925) (lf 102816082649251) (lf 102816082649251)) (lf 12685025441) (lf 123709890978005)) (node (node (lf 10330428900450345582600) (lf 3522835) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11879702697) (lf 16107233392) (lf 11879702697) (lf 11879702697)) (lf 1646665) (lf 15101305041)) (node (node (lf 10805829787) (lf 3473719) (lf 10805829787) (lf 10805829787)) (node (lf 11437260579666835947558) (lf 100067638165556) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436465227) (lf 1117024664621449416))) (node (node (node (lf 630789) (lf 7449960527) (lf 630789) (lf 630789)) (node (lf 100617059360931) (lf 3539301) (lf 100617059360931) (lf 100617059360931)) (lf 103916399665325) (lf 16711950549)) (node (node (lf 46732801122323) (lf 139104060407996) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009381) (lf 12483338298) (lf 4094009381) (lf 4094009381)) (lf 6644392003) (lf 9298167940976811344076)) (node (node (lf 102815008792731) (lf 3195163) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959840803) (lf 12483436602) (lf 3959840803) (lf 3959840803)) (lf 15638012101) (lf 15369789635)) (node (node (lf 10625756950164884652048) (lf 3162431) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 31339638497305) (lf 123157516910646) (lf 31339638497305) (lf 31339638497305)) (lf 14966972619) (lf 131407546245347)))) (node (node (node (node (lf 548883) (lf 59930565189677) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 3490121) (lf 15235063971) (lf 15235063971)) (node (lf 16711622809) (lf 125357748158536) (lf 16711622809) (lf 16711622809)) (lf 132505178579145)) (node (node (lf 647199) (lf 62129856946257) (lf 647199) (lf 647199)) (node (lf 128104984289447) (lf 3457393) (lf 128104984289447) (lf 128104984289447)) (lf 69823216672799) (lf 122610379350219)) (node (node (lf 7822230220957885309060) (lf 3252619) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3154468903) (lf 17046741118) (lf 3154468903) (lf 3154468903)) (lf 97926090784102505085681668) (lf 17114603743)) (node (node (lf 6241394717) (lf 3227943) (lf 6241394717) (lf 6241394717)) (node (lf 33538930286613) (lf 17046839422) (lf 33538930286613) (lf 33538930286613)) (lf 129207314800843) (lf 130307766132933))) (node (node (node (lf 303109) (lf 132507057873069) (lf 303109) (lf 303109)) (node (lf 88255274378863047984037892) (lf 3195219) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11584834533905444192282) (lf 128657491050586) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 51132995624981)) (node (node (lf 401425) (lf 132507057856689) (lf 401425) (lf 401425)) (node (lf 58827831877675) (lf 3441021) (lf 58827831877675) (lf 58827831877675)) (lf 140200551866527) (lf 68725718605909)) (node (node (lf 1253401) (lf 3195149) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715651750) (lf 13422878792) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8412670172896167501956) (lf 53332555735073)) (node (node (lf 1302559) (lf 3211569) (lf 1302559) (lf 1302559)) (node (lf 846777897163571348) (lf 100066832859176) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027432139) (lf 196819963920422))) (node (node (node (lf 79790579942186610048679940) (lf 9298240007367613317292) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 30239321546787) (lf 3318163) (lf 30239321546787) (lf 30239321546787)) (node (lf 33539064504349) (lf 131957099724906) (lf 33539064504349) (lf 33539064504349)) (lf 14899789974)) (node (node (lf 10134659219) (lf 16712007864) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 1187845) (lf 837765199746654370) (lf 837765199746654370)) (lf 104466222612640) (lf 121510733455565)) (node (node (lf 10805780629) (lf 3277077) (lf 10805780629) (lf 10805780629)) (node (lf 132503030833321) (lf 16912539772) (lf 132503030833321) (lf 132503030833321)) (lf 44535120437257) (lf 1013431976714698912)) (node (node (lf 10671579287) (lf 3211577) (lf 10671579287) (lf 10671579287)) (node (lf 101717107957911) (lf 119858847760436) (lf 101717107957911) (lf 101717107957911)) (lf 5302214727) (lf 1117024664621220008))) (node (node (node (lf 9887797121271134814212) (lf 8523735119) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 819750800901554310) (lf 3457383) (lf 819750800901554310) (lf 819750800901554310)) (lf 139100906021021) (lf 16711950537)) (node (node (lf 46732801187861) (lf 210015244632126) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686315) (lf 14228168788) (lf 11879686315) (lf 11879686315)) (lf 15235326147) (lf 9298154428528259072156)) (node (node (lf 120409073885339) (lf 3490077) (lf 120409073885339) (lf 120409073885339)) (node (lf 12148170915) (lf 14228267092) (lf 12148170915) (lf 12148170915)) (lf 58829174317131) (lf 1053967672365564066)) (node (node (lf 10805813401) (lf 3547567) (lf 10805813401) (lf 10805813401)) (node (lf 101717107974313) (lf 16644489270) (lf 101717107974313) (lf 101717107974313)) (lf 8781650092566125297862) (lf 130307900137643)))) (node (node (node (node (lf 1335429) (lf 62129722662989) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 3244363) (lf 12013887651) (lf 12013887651)) (node (lf 34638710399019) (lf 138551887888456) (lf 34638710399019) (lf 34638710399019)) (lf 8855378520966094717072)) (node (node (lf 1433745) (lf 1657386792662171696) (lf 1433745) (lf 1433745)) (node (lf 128104984289445) (lf 3391859) (lf 128104984289445) (lf 128104984289445)) (lf 12819325103) (lf 122060556427466)) (node (node (lf 10256524826167014998022) (lf 3350935) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7449468967) (lf 1187975) (lf 7449468967) (lf 7449468967)) (lf 117111478853827) (lf 14967070927)) (node (node (lf 85837127663781805736280084) (lf 3457321) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11363464596172608782372) (lf 102264782405656) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1679437) (lf 1062977070778040516))) (node (node (node (lf 1351813) (lf 139104127639757) (lf 1351813) (lf 1351813)) (node (lf 99517413499043) (lf 3375445) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399583387) (lf 139652607492186) (lf 103916399583387) (lf 103916399583387)) (lf 1531270608053633044)) (node (node (lf 1450129) (lf 1085498367919587504) (lf 1450129) (lf 1450129)) (node (lf 10994520702001000833058) (lf 3359103) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12819341497) (lf 53332555767885)) (node (node (lf 31337759301641) (lf 3326221) (lf 31337759301641) (lf 31337759301641)) (node (lf 62125695688745) (lf 14630838362) (lf 62125695688745) (lf 62125695688745)) (lf 5302198343) (lf 12986944728738600452128)) (node (node (lf 6375612447) (lf 3391797) (lf 6375612447) (lf 6375612447)) (node (lf 1499191) (lf 119858042454056) (lf 1499191) (lf 1499191)) (lf 14027432133) (lf 132506789388457))) (node (node (node (lf 6198790635083801870468) (lf 62129856929871) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3691323431) (lf 3473761) (lf 3691323431) (lf 3691323431)) (node (lf 68723570810925) (lf 16644964464) (lf 68723570810925) (lf 68723570810925)) (lf 1745049)) (node (node (lf 12013723795) (lf 208915598639164) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 10201636888) (lf 1417261) (lf 1417261)) (lf 1597507) (lf 139103053766813)) (node (node (lf 1269787) (lf 3277079) (lf 1269787) (lf 1269787)) (node (lf 1466419) (lf 10201735192) (lf 1466419) (lf 1466419)) (lf 1477220814650114056) (lf 6778806339)) (node (node (lf 14966579351) (lf 3359035) (lf 14966579351) (lf 14966579351)) (node (lf 855785096552530070) (lf 131953475846196) (lf 855785096552530070) (lf 855785096552530070)) (lf 7449731143) (lf 59930565173323))) (node (node (node (lf 1286277) (lf 132507192090799) (lf 1286277) (lf 1286277)) (node (lf 31338833174537) (lf 3391851) (lf 31338833174537) (lf 31338833174537)) (lf 16980091053) (lf 1117015867118911640)) (node (node (lf 86321931657363) (lf 1720444884026638398) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686309) (lf 15033475168) (lf 11879686309) (lf 11879686309)) (lf 1017924579749298371) (lf 69825498701915)) (node (node (lf 120409073868947) (lf 3178785) (lf 120409073868947) (lf 120409073868947)) (node (lf 12282388627) (lf 15033573472) (lf 12282388627) (lf 12282388627)) (lf 58829979607107) (lf 55531981545509)) (node (node (lf 1335331) (lf 3178821) (lf 1335331) (lf 1335331)) (node (lf 12416639129) (lf 116560715481146) (lf 12416639129) (lf 12416639129)) (lf 62128917192783) (lf 1071986469458690250)))) (node (node (node (node (lf 1597575) (lf 68726792429645) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 3457357) (lf 29139809902627) (lf 29139809902627)) (node (lf 34638576115755) (lf 125358553464916) (lf 34638576115755) (lf 34638576115755)) (lf 6107603027)) (node (node (lf 1695879) (lf 1657386792527724592) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123428) (lf 3539315) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12819292319) (lf 120960977551514)) (node (node (lf 100615985504407) (lf 3514795) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819243183) (lf 11275395112) (lf 12819243183) (lf 12819243183)) (lf 117111747322053) (lf 140202699612319)) (node (node (lf 14832345243) (lf 3195179) (lf 14832345243) (lf 14832345243)) (node (lf 11363464596172608667668) (lf 123155503644696) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497035) (lf 1062977070777794724))) (node (node (node (lf 188423) (lf 132507057823917) (lf 188423) (lf 188423)) (node (lf 125905692598437) (lf 3490133) (lf 125905692598437) (lf 125905692598437)) (node (lf 102816351084699) (lf 16644833376) (lf 102816351084699) (lf 102816351084699)) (lf 14832803989)) (node (node (lf 1812111379) (lf 1085497268139327664) (lf 1812111379) (lf 1812111379)) (node (lf 129204361732267) (lf 3473791) (lf 129204361732267) (lf 129204361732267)) (lf 12819308705) (lf 68725987057693)) (node (node (lf 10330320810210796666888) (lf 3260687) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11216124826914660876304) (lf 15301927012) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 13490512067) (lf 123710025212113)) (node (node (lf 4228112407) (lf 3522869) (lf 4228112407) (lf 4228112407)) (node (lf 34638307680295) (lf 131952670539816) (lf 34638307680295) (lf 34638307680295)) (lf 15906480325) (lf 136905372803273))) (node (node (node (lf 368657) (lf 7584210991) (lf 368657) (lf 368657)) (node (lf 88858040197222780681601030) (lf 3391845) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12685107381) (lf 17047683198) (lf 12685107381) (lf 12685107381)) (lf 2040009)) (node (node (lf 29138736029715) (lf 16980476092) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234859) (lf 12080685108) (lf 7315234859) (lf 7315234859)) (lf 6644342851) (lf 139103322218701)) (node (node (lf 50031738740763) (lf 3473689) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187603) (lf 12080783412) (lf 3557187603) (lf 3557187603)) (lf 14027399367) (lf 811043)) (node (node (lf 53328528793629) (lf 3522875) (lf 53328528793629) (lf 53328528793629)) (node (lf 1515577) (lf 102266795671606) (lf 1515577) (lf 1515577)) (lf 14027448519) (lf 61030076801067))) (node (node (node (lf 1679517) (lf 140203773485231) (lf 1679517) (lf 1679517)) (node (lf 89462576903014139050622984) (lf 3178861) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9298010295745849426076) (lf 51133398278219)) (node (node (lf 117108525670547) (lf 17114579134) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906218149) (lf 15704563818) (lf 15906218149) (lf 15906218149)) (lf 55530236715075) (lf 69825364451407)) (node (node (lf 981886983952621714) (lf 3359011) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1482805) (lf 15704662122) (lf 1482805) (lf 1482805)) (lf 113813212455107) (lf 1603336999258325028)) (node (node (lf 6644080675) (lf 3162439) (lf 6644080675) (lf 6644080675)) (node (lf 12416622761) (lf 128655343566906) (lf 12416622761) (lf 12416622761)) (lf 62128917192777) (lf 1071985919098699946))))) (node (node (node (node (node (lf 155655) (lf 62129722712109) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 3408201) (lf 11208532131) (lf 11208532131)) (node (lf 136901614280857) (lf 116561655005256) (lf 136901614280857) (lf 136901614280857)) (lf 132505178595529)) (node (node (lf 647185) (lf 1144046262788145326) (lf 647185) (lf 647185)) (node (lf 10920724719606218129416) (lf 3375473) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 69823216705583) (lf 12765570287955624935450)) (node (node (lf 6641530511650192507012) (lf 3195139) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719399) (lf 16912449541) (lf 3288719399) (lf 3288719399)) (lf 55530505183301) (lf 140202833862875)) (node (node (lf 6241361947) (lf 3178789) (lf 6241361947) (lf 6241361947)) (node (lf 33538661834773) (lf 16912449553) (lf 33538661834773) (lf 33538661834773)) (lf 129207314784459) (lf 128108474425509))) (node (node (node (lf 1089541) (lf 132507057873125) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 3244369) (lf 55528894308389) (lf 55528894308389)) (node (lf 11584834534455804051482) (lf 139652204838996) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 12470404363979179180050)) (node (node (lf 1187857) (lf 132507192074417) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 3375485) (lf 1400875) (lf 1400875)) (lf 105015911309471) (lf 68725987057755)) (node (node (lf 12282159251) (lf 3227913) (lf 12282159251) (lf 12282159251)) (node (lf 12819226791) (lf 12482723847) (lf 12819226791) (lf 12819226791)) (lf 8412634141899923931268) (lf 53332690051153)) (node (node (lf 14832345237) (lf 3457325) (lf 14832345237) (lf 14832345237)) (node (lf 103916265447573) (lf 138548666662936) (lf 103916265447573) (lf 103916265447573)) (lf 7315497029) (lf 196819964149798))) (node (node (node (lf 1368199) (lf 8855504637150434525356) (lf 1368199) (lf 1368199)) (node (lf 8412526037914533249156) (lf 3490139) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 855786745484361882) (lf 16644866148) (lf 855786745484361882) (lf 855786745484361882)) (lf 1826967)) (node (node (lf 3422773267) (lf 1859763) (lf 3422773267) (lf 3422773267)) (node (lf 129204361715875) (lf 1089543) (lf 129204361715875) (lf 129204361715875)) (lf 12416589985) (lf 123709890977997)) (node (node (lf 10805780631) (lf 3178773) (lf 10805780631) (lf 10805780631)) (node (lf 132503030849705) (lf 2031623) (lf 132503030849705) (lf 132503030849705)) (lf 44535120453701) (lf 15101304993)) (node (node (lf 10805829783) (lf 3506487) (lf 10805829783) (lf 10805829783)) (node (lf 11437260579666835947542) (lf 102266661453876) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5436465223) (lf 1117024664621449384))) (node (node (node (lf 368669) (lf 7449960495) (lf 368669) (lf 368669)) (node (lf 783718705347707014) (lf 3359079) (lf 783718705347707014) (lf 783718705347707014)) (lf 103916399665309) (lf 15101239449)) (node (node (lf 29139004497941) (lf 2089087) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234853) (lf 13422362629) (lf 7315234853) (lf 7315234853)) (lf 97322144410151951708749891) (lf 8265136760400524181660)) (node (node (lf 120407194837147) (lf 3244315) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959840787) (lf 13422362641) (lf 3959840787) (lf 3959840787)) (lf 15638077641) (lf 15369789603)) (node (node (lf 10805829789) (lf 3277119) (lf 10805829789) (lf 10805829789)) (node (lf 1405154423445192728) (lf 125356540198966) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 16040714443) (lf 131407546245323)))) (node (node (node (node (lf 548899) (lf 68726792478797) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 3539273) (lf 11476983971) (lf 11476983971)) (node (lf 136901614182553) (lf 128656283091016) (lf 136901614182553) (lf 136901614182553)) (lf 132506252353741)) (node (node (lf 647215) (lf 62129856946225) (lf 647215) (lf 647215)) (node (lf 128105521160359) (lf 3482023) (lf 128105521160359) (lf 128105521160359)) (lf 11732412989545260630046) (lf 122610379350171)) (node (node (lf 1237015) (lf 3260675) (lf 1237015) (lf 1237015)) (node (lf 4228243499) (lf 139271) (lf 4228243499) (lf 4228243499)) (lf 97926681079912863791333380) (lf 15101321375)) (node (node (lf 4093878293) (lf 3375401) (lf 4093878293) (lf 4093878293)) (node (lf 31339638464533) (lf 92369177608216) (lf 31339638464533) (lf 31339638464533)) (lf 129207314768067) (lf 130307766132901))) (node (node (node (lf 565253) (lf 139104127639781) (lf 565253) (lf 565253)) (node (lf 95119098552483) (lf 3227987) (lf 95119098552483) (lf 95119098552483)) (node (lf 105016045559963) (lf 131956025983066) (lf 105016045559963) (lf 105016045559963)) (lf 46734814781461)) (node (node (lf 663569) (lf 132507057660081) (lf 663569) (lf 663569)) (node (lf 58827026554915) (lf 3473789) (lf 58827026554915) (lf 58827026554915)) (lf 140200551833775) (lf 51133398294557)) (node (node (lf 18143619768341) (lf 3244301) (lf 18143619768341) (lf 18143619768341)) (node (lf 1450033) (lf 14227767303) (lf 1450033) (lf 1450033)) (lf 1630279) (lf 1585320401457348688)) (node (node (lf 2214846491) (lf 3244337) (lf 2214846491) (lf 2214846491)) (node (lf 828761849185206420) (lf 102265856147496) (lf 828761849185206420) (lf 828761849185206420)) (lf 13758980293) (lf 1612349146315407398))) (node (node (node (lf 79791760533807327459983364) (lf 1957999) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2751782947) (lf 3375457) (lf 2751782947) (lf 2751782947)) (node (lf 68723570860085) (lf 16644915306) (lf 68723570860085) (lf 68723570860085)) (lf 1843413)) (node (node (lf 10403094675) (lf 2072701) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438178) (lf 1089553) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 104466222547104) (lf 139103053766869)) (node (node (lf 10268876937) (lf 3162391) (lf 10268876937) (lf 10268876937)) (node (lf 16174686381) (lf 17046683655) (lf 16174686381) (lf 16174686381)) (lf 1477224663142154308) (lf 1859683)) (node (node (lf 12819095707) (lf 3227961) (lf 12819095707) (lf 12819095707)) (node (lf 101717107859607) (lf 123157382692916) (lf 101717107859607) (lf 101717107859607)) (lf 6375989323) (lf 1925227))) (node (node (node (lf 1286289) (lf 8523735087) (lf 1286289) (lf 1286289)) (node (lf 1384489) (lf 3506535) (lf 1384489) (lf 1384489)) (lf 12685058221) (lf 15101141145)) (node (node (lf 83417800140907063963435012) (lf 210015244501054) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11611234469) (lf 14630469637) (lf 11611234469) (lf 11611234469)) (lf 13624729795) (lf 9298167940976408625308)) (node (node (lf 102815008776339) (lf 3522845) (lf 102815008776339) (lf 102815008776339)) (node (lf 12148170899) (lf 14630469649) (lf 12148170899) (lf 12148170899)) (lf 58829040083011) (lf 1876069)) (node (node (lf 15100813469) (lf 3359043) (lf 15100813469) (lf 15100813469)) (node (lf 101717107974297) (lf 138550679928886) (lf 101717107974297) (lf 101717107974297)) (lf 1712209) (lf 131407411962059)))) (node (node (node (node (lf 1597573) (lf 62129722662957) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 3260747) (lf 15235113123) (lf 15235113123)) (node (lf 34638710399003) (lf 139651399532616) (lf 34638710399003) (lf 34638710399003)) (lf 8855446076609906966672)) (node (node (lf 1695889) (lf 13577312605488510795824) (lf 1695889) (lf 1695889)) (node (lf 128105521160357) (lf 3424627) (lf 128105521160357) (lf 128105521160357)) (lf 12819325087) (lf 999920078253801626)) (node (node (lf 10256632915856606773254) (lf 3416479) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7449600047) (lf 10200743943) (lf 7449600047) (lf 7449600047)) (lf 125907571876035) (lf 17114587355)) (node (node (lf 10805813403) (lf 3506473) (lf 10805813403) (lf 10805813403)) (node (lf 11363464596172608782356) (lf 109961363914776) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448843) (lf 1062977070778040484))) (node (node (node (lf 1613957) (lf 139104127639725) (lf 1613957) (lf 1613957)) (node (lf 125905692565667) (lf 3391829) (lf 125905692565667) (lf 125905692565667)) (node (lf 105015911276715) (lf 125359358771296) (lf 105015911276715) (lf 105015911276715)) (lf 12544200348022960848916)) (node (node (lf 1712273) (lf 8892402629997261095088) (lf 1712273) (lf 1712273)) (node (lf 10994736874783114616866) (lf 3383707) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12819341489) (lf 68725987057749)) (node (node (lf 18143619751945) (lf 3162383) (lf 18143619751945) (lf 18143619751945)) (node (lf 62125695672361) (lf 15033171975) (lf 62125695672361) (lf 62125695672361)) (lf 5302181955) (lf 1585320401457250336)) (node (node (lf 2080595991) (lf 3424565) (lf 2080595991) (lf 2080595991)) (node (lf 34638441930791) (lf 123156577386536) (lf 34638441930791) (lf 34638441930791)) (lf 14832771277) (lf 136904835899593))) (node (node (node (lf 7379382255801213173892) (lf 62129856929839) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154436131) (lf 3490145) (lf 3154436131) (lf 3154436131)) (node (lf 68723570810909) (lf 138554572243056) (lf 68723570810909) (lf 68723570810909)) (lf 1843401)) (node (node (lf 12013756563) (lf 1711436585126035516) (lf 12013756563) (lf 12013756563)) (node (lf 3288703019) (lf 11274616837) (lf 3288703019) (lf 3288703019)) (lf 4765294659) (lf 123709890928845)) (node (node (lf 32437673631771) (lf 3375385) (lf 32437673631771) (lf 32437673631771)) (node (lf 3691421747) (lf 11274616849) (lf 3691421747) (lf 3691421747)) (lf 1477224663142154248) (lf 6778806307)) (node (node (lf 14966841503) (lf 3391803) (lf 14966841503) (lf 14966841503)) (node (lf 828762948696850582) (lf 16644472884) (lf 828762948696850582) (lf 828762948696850582)) (lf 7449862223) (lf 59930565173291))) (node (node (node (lf 1417349) (lf 140203907735759) (lf 1417349) (lf 1417349)) (node (lf 31339370061861) (lf 3441003) (lf 31339370061861) (lf 31339370061861)) (lf 16980091037) (lf 1794139)) (node (node (lf 99516071190675) (lf 140203773386943) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685025453) (lf 15301640197) (lf 12685025453) (lf 12685025453)) (lf 1613893) (lf 53332690034719)) (node (node (lf 837756402579759250) (lf 3211553) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12550824099) (lf 15301640209) (lf 12550824099) (lf 12550824099)) (lf 12175256455500821782594) (lf 59930162274341)) (node (node (lf 2617548835) (lf 3195205) (lf 2617548835) (lf 2617548835)) (node (lf 16711622839) (lf 119859250413626) (lf 16711622839) (lf 16711622839)) (lf 53331750395977) (lf 1071986469458690218)))) (node (node (node (node (lf 1335443) (lf 68726792429613) (lf 1335443) (lf 1335443)) (node (lf 55528088969251) (lf 3359055) (lf 55528088969251) (lf 55528088969251)) (node (lf 34638576115739) (lf 128657088397396) (lf 34638576115739) (lf 34638576115739)) (lf 5704933443)) (node (node (lf 1433759) (lf 132507192107241) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 3252619) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 17114325175) (lf 122060489179290)) (node (node (lf 10671562903) (lf 3547567) (lf 10671562903) (lf 10671562903)) (node (lf 16040468655) (lf 12080021511) (lf 16040468655) (lf 16040468655)) (lf 125907840344261) (lf 17114587343)) (node (node (lf 10805813397) (lf 3244331) (lf 10805813397) (lf 10805813397)) (node (lf 101716973740197) (lf 125354526933016) (lf 101716973740197) (lf 101716973740197)) (lf 5436448837) (lf 7449894983))) (node (node (node (lf 319495) (lf 139104396091597) (lf 319495) (lf 319495)) (node (lf 125906229469349) (lf 3539285) (lf 125906229469349) (lf 125906229469349)) (node (lf 855787295844221098) (lf 138553498501216) (lf 855787295844221098) (lf 855787295844221098)) (lf 14295802005)) (node (node (lf 3422724115) (lf 811091) (lf 3422724115) (lf 3422724115)) (node (lf 102815948431523) (lf 3506559) (lf 102815948431523) (lf 102815948431523)) (lf 12819243169) (lf 68725718556749)) (node (node (lf 10330428900450345598996) (lf 3293455) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 97318524526761) (lf 15704342535) (lf 97318524526761) (lf 97318524526761)) (lf 13893181639) (lf 123710025212065)) (node (node (lf 6375596055) (lf 3359031) (lf 6375596055) (lf 6375596055)) (node (lf 34638307680279) (lf 16644374568) (lf 34638307680279) (lf 34638307680279)) (lf 15906611405) (lf 136905372803241))) (node (node (node (lf 630801) (lf 69826572574799) (lf 630801) (lf 630801)) (node (lf 96218610196643) (lf 3424613) (lf 96218610196643) (lf 96218610196643)) (node (lf 12685107373) (lf 139654889193596) (lf 12685107373) (lf 12685107373)) (lf 1646745)) (node (node (lf 46730922074131) (lf 16980345020) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703013) (lf 12214255621) (lf 3288703013) (lf 3288703013)) (lf 5033746499) (lf 139103322218653)) (node (node (lf 50031738707987) (lf 3490073) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959873587) (lf 12214255633) (lf 3959873587) (lf 3959873587)) (lf 15638012103) (lf 7181459523)) (node (node (lf 53328528793625) (lf 3178813) (lf 53328528793625) (lf 53328528793625)) (node (lf 31339772813353) (lf 109963377180726) (lf 31339772813353) (lf 31339772813353)) (lf 14966989007) (lf 13355938164705535475786))) (node (node (node (lf 1679533) (lf 1144046262788374734) (lf 1679533) (lf 1679533)) (node (lf 10920724719606218145828) (lf 3195245) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1564735) (lf 51133398278171)) (node (node (lf 117110136283283) (lf 140203706269886) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906349229) (lf 16107044869) (lf 15906349229) (lf 15906349229)) (lf 46734412128323) (lf 69825364451359)) (node (node (lf 1286173) (lf 3391779) (lf 1286173) (lf 1286173)) (node (lf 33538930286643) (lf 16107044881) (lf 33538930286643) (lf 33538930286643)) (lf 120410416455883) (lf 13134568224772871192612)) (node (node (lf 2886000675) (lf 3211591) (lf 2886000675) (lf 2886000675)) (node (lf 12416622745) (lf 131953878499386) (lf 12416622745) (lf 12416622745)) (lf 101553310987325458780586000) (lf 1941613))))))
set_option maxRecDepth 524288 in
private def p2462271 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2024afca5912bd3566017802b005205144ab89591242245c4df8a371ab1363667488ec9b17218c3d749639546258a6c4c7bf04aa2b5a6c3c6a11b0b112446f4d59878a230c6ac8b029b070dac2204d818122058c49c8d7f954a25926bcc3711af135f64098cdc9af71efc57f4d7988c611026bbc921156a35d642c88ea9ae711cc1f584cc9ae30d442684d6f86e20f526b6c3a90f3535ae1418ad69ad32ad44908a871129359e11f87bb0f2d35961b483f107a9358e48d89949abb23146abc9b3156e2a4a64bc7150b1a1a7a031c8450101000e031847f026606dc0878061005a00ac0008ac31606000c56f811707ee352c4a883d515b624241aa839912ca26ec0b1891d147a355a001c003026606dc08783bf192d356e35b8638992f11fc0aa8061159600b401580011586325c585848509162b8c0b0896312ca2414484897512720794048886d0df231d456d8399136634be4908ab511d5325e0ed8659192e2bcc5778d2f15ae00b4014865305062bac4cc8cf3123e28fa697c1db081613441a88aff119a1f0c3dc8ae715ee1d446974d518dc2236a64bcacd158a1c5c34c869f0c9a076448084ef0b62178c64b85929a872aac55440639606000c09981b702aa043c03080011586354456f8117129e25444a98905121224344ba89ab12ca24ec0b0806302c509f66ad8d5c80c7350c56b812d00c62b2c016802b00523574585865915e61bd46b08adb06b20e644d989b51242245c55a899111ea09f442c886f067535861fb8ac5004e0da46768d4b064e099c00f820707560ebc23886530211357e4da891713220a0a6aec1db158a0fdc24f83d507b213441b9831b04cd350e0308acb005a00ac5618d5b1616079437a8d5d15b60d641cc89b312422ad447a886d1a8535765668ac515962b0c6768d4b04c6127405285c3012221bc47a8ab5124228d46abcd5719e700bc0158cf29ab70fec0ed849f07b2134414688cc9aa3354456b802f005a00ac0148283131e26444908917137e28dc1e288c31ab318d46abc65315d5355663e89b29aa31964579840b1aa22c2c6aa835511820d5c1af8adb15c611741d588cd047e1f0c3df8af715ce34bc57f4d558cb22bcc017802b078a26fc4e18653124224645758a35157618e439488ee9aa335441ab835f15b62b8c6a9c49918e9354632c8af3005e00ac1e289bf0ca624845758a350c721a843518aef0e2e1a626a7ca5d0f4e353648b8a689a970da41f583d49a930d442694d478b1e1a7a6a2c6c50d31350e43780909a83247c4de4d3f88160d441514d3d8e2e23f269dc72110f2029269cc839117934de23a80808007000c56b8b031a3e1f0c3dc87bf15ce2bdc57f87511a5e34d632c8af29a6718d4698c91d147934be017802d005217f4696c559140e245c52e877c9a571df4694c6351a4f29845478a3a9a4b0e64691ca3d1a4329644dd4d1f8816233268eca071a372aac51b4d198bfa21642ac88ed1a1e281268bc3990efa345665389b89a2721b44764d1190722372687cab71569343638b864c9a171a9c46a4d098a6a1e92683c7510ef93416304874c9a072b140138d0186ea0dcc012498d953e263267fc3f7119933f6466840107322b6a67dccfb15b52756212839392422752001c003049604cc0db810f00c200b401480011586095456f811712a224244b28161160633b456d8cfb136a245c4c88393050d33ee1ac8cf9805a00ac1cc4393849633b456d835919f20e4c4908cfb08fe0fdc1ec4cf9865e076c67c4cfb865e076c4ea842519f311241fb84d2941b24745064cf7905e2372674caa11575280620088cc88372a7c5004003836e0c34001841b084604cc12a8ce899df1d644624393805a00ac4d9839319de2b6a674cadf061a092c0878acb005a00ac0008ac3022e254c486893b01222c0c6768adb072626d448b8a070cba33a45734cf58a5e1e92679c61d0c6933a6017802919d133c623984d299df2c0c676c36907e20f5a675c47311b933a62aa85c70ab1000e0318061000600040b082b512d2268654289a099cf0d64227839499cb26cc671cab714cd33862dd808099bf14243be4cdd8ea21dea66dc46f0101336630e88c4998716c46614cd7860a0ad266aca11154627d2669c7990f2e16f441e808099a31e643cb85bd0a49331e2f48cc6999f0b2c3fe4ccd8ea620043f04ccb8ea620243ef4cc9954e29ce55b8a72998f0cac0524cc5956e263a661c5b311b533062198698997f12b425580a4997b1d9c4644cbb90ee23e265ccb9d01d62f3a65bc3c50f4e32d64e28cb3951e29b2658c0db0c6532be10d879a995b12b43908900995705d434c4ca98ef2329e48d8a60994b09541e24ca38e3a1c6c0524ca1924228d264fc79b0f2a1ee41214c81802208a46404c9d8da6020264dc46d18f532663fb87fd05fe16cc0404c9790fa21ec0524c959272324e0368c91921224b2647c8510f4d323648280e51917240c0084c898ed2163c3fd4c878ed21dac0124c8581da320e0088c8180da240c551892a98ff2a8c4814c7d956e26fa63dc837106a020263cc58d18ef1c6c34a4c7586d611742204c73890a23b2638c509181514ee29d858909e931be12c825b18db00440488907154a24e2635c939012131a64688c6792322ab2632c4ed09d61fd2631c17700260202630c033019e06640bb80930101) (q (ReplayFast.packedGroup 6 0x236c35086390c62187c72d4e5f937e2adc4ab4e31816e02d43ff88011c61397640488d29cb72c4456680a701be03a46414e5984aa0f2272bc35f1189392e3a98c9590021de2483caa5120d269664a8090922b26942bb89151435391e5be87531c962e044008a5d1c8d395632e8b690a12394e3298b6c9ca31f8c3f0859d0aed393e20282a49c9702dc05a8e4b0ffe22f43df8b849c9b039c1cb4e4b94ba39265be87531c8f1de47208b690a122db4722c6531709390e24f88fa9c8319745c24e3f8ffe3372495c92b00d938d637886f51c6938f624c84ce9c7738dc5b44e3981d618ca71bc5090ef138d634a8b70991734a43bc4905920a322a719c80911a138c645e8b809c5f127c2684e2d81d60e5a715c753101238a62848e278ef231a66348a5e9c4b1424711c7791c43349c3184e1f855a0acc342868302b6057c2ba85711905387668a877a94232a8c5084e1b89d616bc2954d519c3234dc41f8d509c33237c46e86e31ad5385e46a8aa712422ad46394d898c1e362270ac0d5025534de23b8d369c2716e42da87949c230fcc1e94e0d9c1a383e36e884311b5383603188db11ba1b7c69b4e0b99861642704c8f911fa128c6634e078b7e020436f884a9c0b16ec2924e038cb230da700c65d0cb2302a6ffc5bb0a5537f632c8b749bf70114024864c9bf301c403980b7109622f26facdf1108621146fa4df79be2210441f8df5993a02046f9c47711bd37c646d88dd08ea32726f7c3e5009605126f6c653184d37ae37a8c309bd31a7c34a864d01a61b540bb455d8aba19326f3c1c703a6133a64ec6d5193937962f385db1175378e43b86071175378624f88fc9b8711cc1d649b59b8626d26c7c1a30b7e363a6efc3510995377628b87989bb709841eb4a0b951e282a6ecc7ff0f29375e57d880915ed375617d80809ba7101c4664dd19a3618e26e7c24b07ad37364688dcb9a1e2a9a6e3cdc71605372643888f89b8f00046e2c66115a5370e55589909b832adc52d4dbf877e23aa6decce314b536ee048848f13cf24f454289e69b7308fc3da87969b6f1d8c464400180022c0a6dac763104e1e5a4efc5c913bd35261fe8d489b630d142644dab805e00a46d54d93805e00ac6ad4d7b86d611741d54d6187fa0d442644941812224544a04d59889e109a68cca67156e281267eca3f1a820e7267dc8c70fed246e0ba869e8003043c000865d15ce196457983dd005e00a44668cfb15b60f9448d8ad699f70f74466865d15ce194c575865915e604b4017802b005233ec31c8a37122e281c2ac85fd15fe1efc56b8d6107c62b7a67dc6a10d6e3694583491b8f7e1ee457f8af70bfa36646c9855884fb28dc5558a50800b00bc0148d188003000408786590ca619745798aeb15ce001423f827d146e28f448b891d137633f456f83f700c2359467d8ae284fb2b34017802d0056009c31c86a10d6e2c1c46f88db089211cc23b84750ffe2b6c040839d108618d44dc8af7117e246c530877e800b1974573865315d619645798db5161600bc01580051b6218e451b8a3d122e24744dd8cfd04fa2b7a67ecd59119a33f42008db69ab3281c4c8802f005a00a46ac82830ab22b5c2fe8d7a9b6f0d5c56d4db58cb22bcc3298aeb0cba2b9c017802b005200146d88639146a28dc4908917156a281c47786f10e5615446d9c52f0c9936c6016802b0d421adc58388df089211cc2318adb15c60e741ac89b7084e24644ec4005805e00ac014814512b2245c51b86390d421adc58388df089211cc0024daf8e5a15626d6c6f10c9936ae2fe85589b5313a42a14da7907602026d2c47311bd2666141891f923e26624c9caa11325368e6878a5a9b4321b44754d9f9a6a23526cecd2919bd366e4df8921131e0a0a6ccc02f005a341a6cbc5210f29365641f88bc9b1320ec45e4d6f84960a0a6b5c83f1b1d34ee24f8d4a9a6b319c4db4d2d98ce28e2561c85912cb1d443d249098ea21eaa1dcc75110b21e9a030c4931add00164868ada800736444c8400180c206dc0008ac307720ed408b8951121225940b181610006043c01780291606001423f84171aca2b6c48683dd07ca2b5c46687c30f7e19643298ae715fe2bcc57585fd19e634742ac4ca191d62b2e6878a4e921b00b40158029028a0e741ddc3c112b1019647d8d3b11f900165818061036e000456183b9076a045c4a8890912ca058c4a9890d1276284c001810f005e00b401583bb07ba19643298af315d61a8c30e8639146a28dc51e8921122e24745208ab514a226ec0028b0b093e35941ea83d915b60d541f2839b119a2b5c224828d099500160328acb000a2b0c37a86830e621714048857910d623d24cac32701490efe6508ab4877700bc0158029028a256448b8a370cb2194c5798aeb0d4618e21dcc00315be0eec1dc83c3077e265458149df8b9623aa4cac02f005a00ac014814512b2257448b891b136a26545058cfd1a5a0a0c5738ad70ab21efc57f86590bfa2bca22dc9df08b534b601680290f8635aa1e0caab13690eee001802b005234b41dd83c1028a25644ae8917123626d45058b030cba2b9c67e8d591a6933f6016802b19f9356601780291b1215642fe8afe9a5b000c017802d005235641ee83e315ae2c0c46687c30f721efc32c8ae715ee2bfc57985fd0ea234b26c9ca071b232aac52e4d8f9082) (ReplayFast.packedGroup 6 0x1a843ac83cd16f239f464343cd962a2b44049873b1e423dd45c289bf1192370432686611c2a34041b88de909d60f341b98369016a02cc0388c9f11b2134a643ce551d421df24dfc73b170a3c846e0864d0cc22d547ba86cf16da024c0378ad1162a025c03986a10e9e231c4df8e991ed204ac084876509e62de47b18de8937f1cec7908f75170a370432688c70e9e043c32e8b690cc22d543678b6d15a22c543508c870ec6049c0668b7916c239547b389bf19be086c7bc8b5d06ae03ac1f083c71e4e18e27bcce651ee926fe52d8a61156e2a3c4df8a3b0c7218c407588c316ba0f1c1ee8dc29ed31934463874f0cc22d545b6809300de2b4458a809700e63a642c9812b021237a47b48b791ec7395473e877d14c22a3c51d863901d62d741f88469075937065c2865d162a025c6e08f210e7623247bc869f1ec610e421980b50166133a7bccb850cba2c5404b84ef0a853dde550895a94db29b455e4ec79ea63b1a7bacb8500de01cc3298f738cb21bba7a6c8131e993dc65568f6f954228227b6c18b0e653dae3ac88631dad27264f689c89ed32b4458a80251a0232f274cc02101a63a623f9c7f3088d3d9e4638f21012a01c45688b1508fe3d9c5c6848516ca118c220843f02ea085c64382ce9ecf11fc39d88fc9ecb08fc14d4f63812601bc7b0c0d702ed34065688b151a013d7e326812706e20dcc6f4858f004938de3a888131c6d3d761b888c89eb7213c3fb4f5980962d627abc40909913d5623f88ec9d5b150c010802309e20dec4644e73816a02cc23f8e731d5a13427a9c0b7016a213c45c882910c62df2739c0b5016639ca7a8c75110b233a646288eb19d22a5a7a7c52f15853d364688aad154229ac5614f4b84aa012c1414f4988fe0f4a7a3c36b1b6d3d163c388c89e87214c77f8eb09e2f02dc05a8f169e832af479fc89b1e7b2a3c5464f3b8bfa153a79cc36b11913cae04a80971e553cde1b788c89b2f1ecc6cb4f3590723cce05b80b51e631ec445e4f2f8f622e12790cf211e5b1c946fe8b849a4328f469083969e571d8c4414f2990023a6a678c0b5016610046784f2798fa28d2792c7b311793c8e22488dc927724ec0484f2180de01cc72286e694db2a3c53687a49e3f024449e8a8512f6078a78ec84f11713c6e1b488c89e332b2c3994f17907222e278ac48506be23bc76783c694af296452b4f1390062342788c02102ea3a62787ccc90fc13c362008f089e1702d4059849f07ee1342784c0b50166134a783c44f11a93c163fa88c7088124865338921154e2342662cb7d10e222e248bc9171552234263fc01118fe25d2549c8c5050633145494f0399c62a9a780c5fd10b223ac77fc8931dfb2ad477dcab7150d35de6bb88d09df3372c46a4ef791a23bd66e588ea9aef35dc5534ef389262d92778c73311aa3bbe6a18a508e77391439d4eed90a21d643d24ccf8ed6333a775c371087d3ba63ff88dc9d6714bc7594ee7937e299c1e287a708fe213c47d4ee581fe0ec2762cebf119139061138cdc9b8313c42a14a379b8226fa39dc07300de1cec38687170dcd1cee7628b6d0de22e3439d8b81146e390441480b7016a22e442788eb156a248452d8b850f7a1efc3d888dd16d22d645bc84730a121d445ae82270ef939064148d39816e02d445e4a3796fa2e3474e80b7016a2ad455c8921122e296c5c28a3716f21ec469c4a378f9e02dc05a8097012a1d4c51b87bd16d222242848edd117128de3a987cf1c6228dc72a877e8e772e3439d8b750d423902771c84f11d524665358919157623aa770ced51aee293a720c6f11c813b7e44387f49dbb1ffc3bc4e4190b223ac55a8921149e3b547208b689db7086c76cc0eb07313b5e12a87a69dab17f43974d4d84aa23143d38d4d15293b4e0758dbf0c653b461e28ecf9576270e55089c29d9b2aec765caa114d53b2611383951a2a337a763c85917013b16039806f0dde1c0c376491d947a39d448e8a909d8701c4568820b0485395e72b83c5152a2aac4e04ec192422a4c4624ebf803e00843b64ebd8892235275dc2271a0d3ae605b80b510e220a445c4eb78a1218c275ac84f116d3ace42787a49d63214c4754eaf8d9e1a5274fc75310023a7a756c3f716c13aae1fd83d69d532d543308b849d4f10144664ea58d6e394a751c85111253a8669386389d3f214c74988ea9d3b218c4754e9b8ea61dea74cc5930d3d3a5e71b85091a513a563b688c89d272ad44908e9194b61dea747c88911753a3643187a49d172ab4744c91914be1dea743cd2d11ad3a161af8ca49d07319c72e4e7d970a39f4205840116b2089c5ae4e818cba2da273ecb7d04361d4c51b891714d22e1473e8b59044e2d743b780b5016601cc03884d309a211cc5c4884b16b228dc48b8a8914d22df43a980b7016a025c04a8e81170222e442788890f4e127c12a8b609d0320245ac875310a21e9c73fc271112939f605a80b105360a9412587bf191e2e02633cc6714bd39ee1f88369075539e65ba8e778bfa224a73ac5fd113939ce23f8485099e118c5b24e7190c61e9a737c3eb09a539b642787a69cd7141c3bc4e699012235a733c6b711a1399623983b0946f28dc5c24e638d72398630f86211905391e3a9880b0a161de251bce4716b2087c1128a5d146e2df43a98e550cc2194c5aa8b6d0ef21ffc404880b1712))) (q (q (ReplayFast.packedGroup 6 0x2db45768fc91f722f846038ff91f12309c20583c3184a3ef460e866117323ffc5e5839112b7196460d43918bfa0e421e1c46311ba237c26584cd05f216fc0d1808087230f843a8881311262a2c5448a8715422aac55b8a5f12b629ac5548ab50ef60ee446988d111da23ac1c88729078604fa7ffc40b08ba35ec14a84ca9f13102c5988b6d0cc23e227d8cfb111253ff66e58f129ff71d3c4644ff988162db4576884f1ff230843df8351116a132c45d846108be16e40404ff9909e23ec42c8c269fef21646104ff583de133a7f9c75118393fc62058c22920f241c0084fef8d4e3c4a7f6c339192301b464889ac99f733ec21f49f9953e27e27f5c309060e0f127f4c84f112927de55289f69fcf1ffc4098c251fcb118c46e4fe39002307a085c0cf0332042a7f0c20904913f7e108820f087d3f7646387630ece0b3c21f4fdb8d4e23427eccdcb11a53f5e2248aab1552234a7eac2ef087d3f4e190844693cf09643ae87a68923216c42e809113ce12427e8c5b310913e2647d88fd0bd61c843868f89068a132c268846103e53f3e37a8e9c9f9b0b2c21f4fcb847e35ea7e4c65d18453f1e38b89009f8b07140cb81f29f871a847894fc198423efe3df88cc9f7b1ee44664fb996da0fcc030812106e20f4c61181290cb23ee44664fbb8eb23e5453387a69df7224c533cefb14cd3ee614684d1099606840f94fb78b1613d27dac759183d3ece44a8fb191a63ebe6a18a889f5b147c3ca4fab8496043c1ec4fa9888e10fc0cd8c989b4f20f46d349fd954627f27d3c35f090a109a7d2c07d00f6211a7d1c6cf11be3e8634c869505fe066c66180809edb2ab452986bd1eda235277fceff18e536366c68a6a9f3b1b8c37080809f2f1b7436f80809f2b17f44288803112538961d783ab034a0422668ccd1197f00dc3cc4a5d8b72184a4dec7511c49019652e865d137a32fc0328ac916423ab423988df11ba38643ff88411ad6069c41c8ac900362cf412283b106aa3e52756c7bf1d4d01967cc8a5d1d5a0192711c5090c3a388a756c4a11d593e4e54a88c49e97151c3974ead94ba3e6425180a49bf709546abc759196d33661198796997f3e6452e871711fa23e46e48dfb10f202940e781d30d321a7c32686d31f2526f67cc865d14ba0df44de871711fa23e46fd8cbf10f2029425881d31d5926f61be865d19b2355c00d801d15922cf43d88839119a236c46e86530cb206a470289bd08d61b9c7c285b704860a4445e4d579f3229740328d5719b23e6432e8a5d197e26f4329866111be237435088391856310c5fd8c1d173e18743ac835901d628f43194995808e26526abc82910e23d2c46e4cd98ca61d447cc865d14ba3e5c3ff88db11ba1a844de8f9f1aae3e245968b351662142430e8631147b28f466c8a5915353e5e7cc865d14ba3e5c7ce8f9f90f212ac47d4f9d9aae3e547c44f998e3e32ea7cac7511f293e5e329865d137a23743ff8a5d0ea23e6c7cc88fd1976355c2518f969f3721e425088fa9f331c8438f87511aae3e5e0528f95965a2cd46548b3098c7187475b49bd9e9621e443b887114ba26f463187170da623f46fd80a5039e074c34f864d1f2713bc2c94c6388ea26f446c86a11f063d2c43c887710e20df452e8c630e42029400d8ac9165a2cd458e8b41048634dc6a887590b762cc430e8f85167a3e461138f8f8a123d9a7c2c7b10f39318e52e887710f2355c22488fd1bc212d425188cd014a194c3d88b2d164a2c745988b3d0ea20f7c76449bd94ba3d2c43b88791aae236c17f8839107e227c46683dd0cc226f438b88fd0d32073c0cd8c629f071efc68f4d5786aa0d641ab8f84937b3e0c4388449137a30ac5cf8c4301d61d6466c8d57072d3d2e52e88f911f61c7c3908f4a9f1b0d641ab8bdc995314246548cd89e97128423a8477096e02945648d6b0102236c530c5b71171297605a80b7079a3cd475c88db11be2de43ff84491f1a2d9452e88bb0f7e2d646788b5d06b23c2c7bf83df16c129763ff8b7d0ea6227c46683dd0cc2197472a8e7d16aa2da43bf8a5d14c22aac547899113723da45ae840507e22d647a58b609f1b0f347c5c46311bd3e167c28f89008a011c7b18b249f13029465f8ca29f0b2ca45ee80a51dcf12c4651c72111f926f646d889f119a0f7445187ff0ea211244de85091d921de452d8a61156e2a3c4dc8397072a03ac10d8b1915aa2e3c02b83fb053e2e4c1258ee6937b236c224887915d238045968b971ad603ac0cd8397194626f460489ed0c3a1a8c51f86329f0721dc43c8f8311b63de43298f849eff089c7bf8e409f0b2d240528f850c853e1e5a480a49f0b026432887211b5223f40e9864c9f070df443c887718462cc457680a511b61c846b588fd08da12c40e9865d1d5b3ab43264ca399461a627c0c19b0d39000e0018282926f2a8c49b4ca999522a627bfcd1507293df627585929ef730c43348c089b7b1e946de87789ef300cc0d28d6a9eeb00cc01b86429ed30d641ca4f678c62349c3be4f6389520f6a7afccb507893c9e284854f1e433474318492192421e92750cec3119137a646584d29b83204c2848d0191a234b43184a39954228e2643cd270ef126fe74588d08e772a8452f43cd9e423dd43678b6d170a19845aa89bf11922c5439d8dc10c9a024c70a836916ba03ac5688f5f16fa) (ReplayFast.packedGroup 6 0x30e25a8c36d119208341d54b4d875a0ecc1b6824480b302c402c4b499006204c6214b4582ee1a725a0cb05170a020259ec7630a36163c32187f515561a744188c6096732efc6008bd7164a311a59acbe715922f12598c12707a92cb61a982f905da1fda594cf0711a2204c5e84b25889e204c5648b219a6a234a58ec37b008a011c1ec4b1980fa05da58ac03500660eca589cbed150a083c1e94aa584122a92584c7630fee1e5c10a8aa49593089c6734ac5875e0eb417d8244956f163c27a4aab8fea0bcc3fe4aa585de090a551c22519b92a861e688da804b2c040124a9b95da2a6a54ccae115312a5e5848a96951f2bd45474a85960a2a1253fcb0d14fd296657e8a58949b2ba45264a4795ba291a521cad51485290657c8a4094672b645194a3195ca28c2517caf1145d2a7e2498d78814b2b440524a2d95a228b2515cacf1455010e018804280732b1c01c49eb804e27aa54ec0351fc10166018805880ab00c402a40578062015a027c0a9009d0136054804c80a302a4028404f8076013a026c03b0099014601d8050814b2b24052401d803a029200dc01b0149006600c80a4804b2d140124a9b9662009254ccb2500492a5e5a68024951f2ce40124a859692009253fcb51004929665a08024949b2cb40124a4796420092521cb190049290659e802494672c740124a3196520092517cb35004928b658a802494572c4c012409b8136009204cc099004901260248024808f011c01240438086009201cc039004927ae5628024813b02740124045808a0092036c9eb00d900464f58010812329340484911949a244250cca4d143124a6526892892632a144984913950a244a487ca85121d285e5428a1693032a7c4c0490b953e242a4e7ca9f139d262654f898892a72a7c4a9494b953e252a493ca9f124d269e55289a694432a9453f4a13954a284a4cecaa5133925265528948930b2a8c4c249e5954627924cdcaa31335253e551894e93df2a844f7496d954225b250fcaab1f25139e55584e692df2aac4b74a1d9556290a4ebcaab13ad25fe55b897e92e72adc4b94945956e251249acab7126927b655b8a4085d727b4175496b93da25aa0cac9ed0329032e4f680ca93bb27b44ee496193da25824beca5912f924fe52c893e93e7296452345d9951e17622d5ca8f0b5525c65478970840b2a3c10248c5953a23124f8ca9b118927be54b88c493532a6446246279462189a4d3ca2d0c4d26165158626930728cc3134981945e189a2ecca210bb125fe50f85d88b5728742d544e793e2139a4bec9f309cd25ce4f784e685d726a41754971934e0baa102c983040925be4bf820492db2604102496b930a08124a2c97d0409070e4b981c2928725c40e1419592de065249fc96d032924f64b581948197251406549359286032a048c93f012124c649e809080db24d4036492f925e01b2489c93100d90046489801092232444008490f921e0042485c90b0021407e3a98ca88923216424849bf902626fa6dec7511b7931be01f8c6e9b1f02cc6c74ec581ae3b12704c0491c11240e01689029fe31d8c80f4df9816a37e26c5c7591b15347e3dc8d1e822b00f408a433b815a0cea19ec0ad0679078e05581e283cb02ac0f240f1805603c2079c02b01e50ce60568338845700b4115422d805a08b208bc03d022d097601f825c8a73010429c450f805e143a286c02f0a19144601785108bff02bc2ff404f8052013a026c0290099180e05786028c0302bc300405180520142077c02b01dd3f861778fe09fcf10046bd4fcb87fa3f2a52ec0b714b936a60248da89c0b00dc7024dff806e37fa70ac0451c29186605b86188a8701242a14529806e14a202cc04300b1186e05b861a8c2702dc3094617816e185a30ac0b70c29041e0198106821300cc0844353816a0d4a02ac04300a9015e021805699af0b5c66b41f3816607ca663c049198d04ae022812a84d7011c1354525806e1492086c033021909a6023826884db011c1364267808e099a295c0370a55149e01b85268a5b00dc2964249806a0922122c0350489091e01a8246848700d41214fc581663f12085c03302153df62d78f7c9c3700dc70d49038ea21d6c3ae8011045a240c551898699df163434a4a9595562a5467743919fe20e427dfc82911b92a362318d8f09a50e461c88c2294d707b426943919f7e0e4252fc5eb0bbe22ea2f0c8b50bc222f21c8cc2118460e4432e8c068723102c7de8c1d1fce1d441c88499184e216423f88ed15762af45508a8f14be29ac5468779158640a62a38892a04f16342f6502595961cda53cca8f14f1408e11e82a4a0071fb434e49b7954226da53acaab14e924e60cb84cc925b401c434809112722a9449690031022203c03650218a2e13d280fc8310fea16bc3ca501d83a2110280dc60f0e99406606e813e9b1f23746c788dea02f20ac4168080a02b31ec46e5013858610fa49bc937012140462c087f4a01f0bcc167500d8b761e6a805c70d11f90e461c88c22a013155c2ac84d70a21401e35e900588ae2352801c8d311a2115c22a86bb00d9400618b831507893ffe2468ff98df623ba7e4c0e708ae0e5a7e0c48b13493ee60c88396926701b452689329f1322fc3bc4ab59006234a554c6a718311d2e3a588bc94132a345478a5487872a8450485568723102c7e0840b119a)) (q (ReplayFast.packedGroup 6 0x2ccc5b78af116e23ba461591130f621edc8888c2f181230b442c85fd1126226c41782e3066a237449b8d3714fa1654412511396de2ccc57789b71eee28e41ac88cd0cc219741ee8b9b181203ac1cc83971bde0874111844d0e5238e431c910f0a0a24aa888cb6f16662bbc55d8ecb15721edc60487591d1a39c450f85330c4242ba63fcabf14ae31fc60c8ee91856444461690cd105e1ec43db88db185e30243508ed4a2232dbc5998aef157e295c55d89b706b2198432e8b9b18120f940758399072e0874111844d221a24ac674910f8c3e1884482510d8d6a43c2774cb7115e22aec51c8ee9117e1d4c61690850d4238e4885c66117353ba61138abb0e76197466f8c0898ff2afc52b8abb14723ba463f910b0c3a1a8c71c86610cba1cbc5d08b9f172e17f486687b11745442e5b68aed183a307c86690850f621edc3508c211daa301a63fcabf14ae198432e8c7f07ba0f944668b99173e2e5c3d886a321d33b545d14c7f957628e455c835921ee2afc52b8a1d136e33e4874861d0d4627bc3428e390e661d840ad815f02ba2c5c63f81e2a1d32aec4db835919f2301c6748b2f157e295c84d8ab913ae2aec76590e89dd32aec51c8ee907ca198432e8b99172e3ade30e86a31d6d3ba61138abb136e3da4224875115761cec774877aa15726dc4c98f69089a112c855510797822efc5da86f517661a8c30e8b1b15ae2d5c1ac91071776442c51a89ed1a1e3b04342868311de23ac0af815d09ca121c42785d121aa24ec5dc87571215442e3308633221303ac5c7510786b233a26f5cdeb220b194c61e510390c623b26f5cdeb0ca62f5a880c625121537ae6f591009047208c0368a82a20343fc3298c5aa1ff194c8564deb9bd643f63298bbe9e8720042fe8f429ef70acc4b74deba1f237ac7bd86f50ca630c287dc5fd10a6224a7bdcf7b15723a727bdd0fb044e1d4c6c8877b10161df41ac8a1f13ae0f04314886311d62aec4c98ecb1ce200fc12790fd1ef630c287ec86311d62afc52b8abb1d96136c0178625120a27d4286909b21d143ee3298c469e2f26144954deb8ca630f478b86531bd643e63298c5ca1ef1d7c87ac623143d42be129824f18d93c5e3298c5d0ca630f43298c5b17ae42bc78b8abb15722afc76589d714ae2efc6188b83168e2c0c1ac90ad19d219448748c12a1df211446e50e98c4618943ac886306b239c43d28253049e14d448590e3120a24ec2448427089a112c49590c18d4a43c278bc8eb2182213c43188391e2e22cc45a834f21de32fc87450f384e239c2857d0af157e295c55c89d715763b2c1ac8bbf186242b4431875919d239c43d28253049e19443118b03168e1894485890521360d643e68c13107214d449d90e30912109c224844d0896239449586a121e317dc39750ef8ec62bf46a850ed8f321e5417e8242a1d7384c30950e99f3a384c69b88e4a1cf04841ea50e58896088c1ca50dd905e43747ce88daa1c71894311815d18d943861fb8bdea1bf31342fe8c0ea1bb21143b188dd05f60bc43cd87f70ff6146c2f38e0aa1b7284449550c191d6218c86050d9a05e33fc5f750d797a6213c86ac763105e1fd446d88dd1986432a869d02f21a333fc5e250cfa05e33fc5f250cd8ec620bc46d88dd0f2a16ec865c1a90dcd432607586a30c653b3e767905ea18f1ec43cb50c5987233a63ac886319d1430e55c88eaa18321646268b811602426285fc99b120a1d7c15b50bd8a3613d2857d0af11d542ee3ac8c42a17317f485bc335113542d64318c42a167122424389a4a163231c1ea50af90c642b65828b852132313a855c28321560a1a7bdc753044e2dbc577866b17363dec1f2804b1d3e1dec7b48283050e202c406844d21570c1c648833aa153423c4d950a78ffe3902852c15f1905428e4a5892ea1430cbc84fc1db09a142762fe8556a13702bc0558736a133421437186e1212f31ec84acd3711b9424e5b8801d0032006c517509187be3292847c7511d8142364e483c4a1170d6450f508993da29cc70f87e0a10f2164300508591b6237c23b8c7aa107254c49d508186e6099a83fd02f20fb287c55c507b998613d42de85bb11b541e63ff88daa0ef078c83ac91312f541ce0f18579142e25ea838c011140541be1ac8d1b0782287c1cc8f690eaa1d5c07680e50896241449586b50a1618c2836c7511a9941ae2bc906992162852833cb1716a62e745cd90658c3a1a8c397873313be24c44bd81e303020624342863314722912830c8ef20ca294c52889b7143a41847b4506591de121c24483590e5e1ccc4ef81db18d6133450984491a6e3da42ca89b313da3b0434187550ea615e2831ca130af1418620b8684a0bf0d7c1e2505d857a1fe282dcc3d0d4e30c282cc71f0e4200727d4c2cb1f51415e2fd85f51349415608284710759414e5f4880917cd414662086a71869413e0e581f2a09b369c04085230f35412e16590170fed412680b87f4a08f028c2f290458ffa2aac166504397463e545cb4e718eb239c2820cc390d4e30b281bd037207f314c4048c4aa07b40bc5f58eb117d140ee42887dea07307440bb503798a640c462550358ea220243bc503394b22904818c7530ef12d265a48c4d1012311265fc035197d40be24288eea05b027c443502b806a00cc1d74fe18ed63e4e1b688c89af31da44644c6190a2) (ReplayFast.packedGroup 6 0x2d64692cfa108ee34dc66185bd0d3a34943214fa386623e8c84b50d991d643643d8885918ad425e3298c249f47104c7d18b8d0846309a7d1c65316da2bb45d990d71f46425a6c0c3111b01435e1f290958cc22e627d1cb6d15da3e8c3788fa1193a1b5436990d71576425417f8c7b1ad60be460f8c2110a623b4639847f17c20fdc265509595da2db484a4fa191be3e8446d50d7844e2bb45b6873b136e3da422488dd11be1ffc36a8c7b21a33a6c60f4fa395da2db47d190979bea30727d1caed16da089c6fb8c211d3e307c7c0d0850da61b5484b44238d9e237c46d82ff1eea3e8c211882f108602040cd81a50d3a190c6f5c5e51ef9108e36788df11b60bfc7ba8fa3084606940408cc30d3a3496067903888470bfc3678f750c8619a42de8527010213ac7c043319bd60cc45ed8bab17b22f5c5e58bcf179a1a8c30e86f508462f4486b8abf1a4a295c1af906b21a1435e5e78bcd0dea3a7486b88ea9a4b2aec55f8a3913de295c318874f09ee41ac3ca865d10723492835c7b70f6234965e48ed517a9108e351861d0dea2d6c58f84230c6628d468d89ed1a1e294434286831d3a23bc475872f02ba1744243841f0b2e25047608a1b0eaa15e2211c6a30c3a1bd45ad8b1f15b6349421188ef083e1a145228a390cba18c42848bc888470d9c1b286a30c3a2aec55c8abd157e28e450e8a570c621a14341872f0a06142c284842302b610642e28905144624ac3008225102e0cdc4b84d258d46187437a8b5b163e2b6c69288ef11d6122424386610cba2e445e480df0a1218c451a89ed1d821a0c3aa87570ba231b2692c6a30c3a2aec55c8abf147227bc50e8a570c621d543ab87530d0a1a0c397850b02be171483543318662349461e50a98eb61d746364d259bd60cc460d8c290c3a2edc61f8c4106b2433c69290a9186e19845ce80eb224626cc4dd8ec11a6218cc350911d0eb230e2891c61d06b20e5c2248cf71872448c3198a35224f1d64760512590a631ca891c359072e113437f86fd0d5619ec5b98af3166e0d641cc8397044611246498cf718d630e424382b110d610b4890c8ed223f277456050a9976e0d64854911aa23b2dd457a9084a237089c86783590732446607590c4a19f0f94862c6611739349661f83591a4a30dc3308b9d01d6433c55d89b72189433e86788eb0f62441e42c8c3aa18b0e5c2248cf7218934965ba8c3f176e2bd41ac8ce91872421435082270cc238045ce850901d6349431843319bd60cc461a910718b9444e113906ea20f309c351861d17862e2c5a78b0b06b2441c625866117520f940758a7d1c72444c10d8a35147628fc3788ec11e7a282c4b08d410e9e0e5c224865d182e012c6f7814103b61cac08791190f323344274864ca233232c3d8855709a631643cf832f1135444e351861d06b229f471c821d044628d468d89ed1d82294434286830e5e056c0af84e50b2e320a883c359044e31fc872c66117510cc66f58331220d435635c86b5192542ae1ac90e4a0c30e64578c8bf0c5e1df2198c331184a30cc62d86f515e223bc830882495e31a8c30e8abb147238e4412c661174d0cc61ac8331104a1bd437d86f918322bbc5998b6f18622bc461590d518d624ec49b89f712a619845cd83e501d642ac8898c7f1c72088c51d8a3f141635041cb844d125619746049117809614142fb8558a22b2164639511381d60f941ac87290d721ad4495844b04460e744d989bb1d8234c44af86351bde444626e850ea1571bec37a83590c3e18848558b3315de241c10e8d7f16de0d641f280eb073226cc4dd865d072634c44af8c090c7237bc025850503c205046498163022e112c7d350d5890e23b4427886b21aa30b2855cb6f16662bbc394862d0d721ad4833910b07ca0e6432e89bb1812257c6f75067843a088c730506594162572578caf10dea442c113835907ca03ac854839895e31bd41ac8af12216089c1f280eb073226ec69886390a12345e32e8c0895e322fc316862b15e2442a5b8cd1507312bc611383e51a2d20961ac88eb109e209460c8af116e230c474e8c2d0cc2197486a90851736302461586a107ca03ac113850907323ba66918638904b23ac42788ef090e12241ac882518462d1c5c1861d0d4641845d2865f20ca304c5298a51147227bc50e86310d0614243ed8c4721aa313a412c8eb109e23bc243848906b2209430e86a31dd241843308b9f20ce43545298a51174227bc50e87db0d054186351861d06b20f940758e39146a28fc4f68d410d0a105c1cb4ee9844e198432e8c7f20ce2e5c5298509147218c263fc3e514fb03ac6928e38904b23ac427902f16da2bb45758b6b165e2f841fb86610cba2e6460383e50096218c60f90850d42209486a8c1c904b23bc23f88eb044e418445f882514a61ccc0ed84d1099a0cbc2248287136a3da2412c2270e76264c3be877b050e141c44790aa86632afc52b8ab9143a2aec51c8359082620946118b03168e2e0c618861d0d461bd44f78e390d0a1a0c3a7815b02be05742b58a7d188e0cc462790d5105e237446d87fb03520bc419286e7059a16ec104879a8663139455c8a1d1582387c3b085710ae61f544838905125631ac225822306620baa53ec4e50ea61d5c483801112ee286c0f187350b2e17142bc4825957a3cf455d835918fe1bd437d86f91832)))) (q (q (q (ReplayFast.packedGroup 6 0xf9483787ff11d62aec55e873b1e7a454c85f91598cc22d528a9c3e5044e09dc44a914916f23cd45c050bf9c7e4522837c8dd11b611d41e6915881131dd4044915320de1bc437d86f911d242fc763835922be237c2248f6913660e4c213916182aa1a628afcf530ffe1a848b0866122be2b528b0c6a11ea61ffc8a58df722b6457e0758c7f073222fc70e515ba1e6214c63d91518cc22e8285fc35911ba236c85f844908ea1a841e689b3193a31f41c98027158e2b3c2138425062224c449d895522b645145708af919fe1ec48a8515b878e0f140618115049a242c30f8c7ea0df1dd48af8f5320de0f3473988df11de112455d89b71ed141be3ba915f20de23bc23f902f22b541be3ff914b06b22aec55c8abf0e7626dc52b8cf90ef622fc3a9909b20de2b1c63d8b3ea2bf0d6446e88db089211d435083cd1ed232744dc89b3137600d401b8d631a1e295c477902f08fe2b841fb873303b61344197827f04960f4c463879b228a2be28aec5090f01454e10d82271ea6237446d8475079a327401b8af91f0a454642c8b00a1e719845d14f53a28e43cc5bc8f53105e2e044298b7ca28f2be4417883915fa214c58050f3a29637d46fb8c7b188a214c62140898eea0d6404486f10df6454487988ed18e611fc739915f228e0fdc67f914901d60e644dc8f3d22a61ffc8aa8fa10026005400b8af90f6e1ec48ae515391ba236c8a98475006a32728afc359228a456e3ff915b1372329c720515d960239dc526515b86b23da41cc844901d6237c8ab84cb05f245668a68c9ca2af10341fb8b92a28b237446d90bf08ea1a844dd8c9d1a62004c00a80170cc2197456a8a4d01d645062848638a1e70d6455d8abd136e3cf467c909721563da422488df11ba0f3436a90f3228a4502879cabb136e3da422488dd0ffe237c1e6873b0daa0d64855909719f22af479e8ab90ef61d4c8ab8ac7159e43ca8abc7ff1bee31ec6268b3f16f644fa8a8c0890df61bc43ba8359043600b4113822322a223b4639847f1ce6451c1fb8cff22a6455446f8449229203ac1cb89b913763cf44af8fa10026005400b8af9228a1edc0f08def149945568a588d9099a132c17c88ad06a6027c33081f2a2a70fdc46e88db217e11d44dc8c9d196600dc57c879b118e1d8c1e98afd049639c28a8c7750446089c01680890df61bc41ac8abb15722af44db89d71e7a425c85f9145229645041e688df08921a640aa8e73084d452e36a8df2a28b1ffc5638acf15f220e489f8b00a17f237446d844908ea0f348a840898eea0d644758abb15721cec4db8cf9215645140418089217e3da41cc844901d6237c46e83cd0ffe43cc8a4d143229a37d28a1c661173d43ce3bd88bf20dd42fe24488eb011602240418abb136e42ac84b835919f22afc52b8ab913ae08748a490f311be11241cb8427084a03940d787330d6a18b449590bf13dd43ce11388eb15762afc52b8abd1e7a3b2c35083cd0daa43cc8a18df4a1e71ffc57c8df718f6311462190f3112945261ac88db079a454a8a2c77511d62aec4db909706b233e48a48e73228a3da41cc844911be237435086d5229545164758abb136e33e455f8a57157a3cf4113821d22a6426c8aa88df089211dc1cb91452282039435a862d158e2be449589ef105e24143af8afca2ab1a8436a9144a2a72aec4db88dd11b6112423a9151872e32748a7c0eb229b198456a51498cee1dd44758abb1572275c4db909706b233e48a684491ed20e5c2138227043a03940b1896712d211d423b914916220f345bc890b11b644dc4178b7ca293089c55d89b7212e0d6467c8abd1e7a453c10e822704362aec4db909706b233e401b8ac7159e2be448589130c3e1ad44f791490e9e1e6a8a7d141193a236a8a6c77511d62aec4db909706b233e446f88dd0d420f3436a91490732452e07587ff157e295c55d873b228a1e04285909b20ee1cca8a4cabb136e425c1ac8cf9044e45128a3cbe715c237d28a2cabf14ae2af479e914115f2450e41c8b011daa197457451418ffe35ac6fa8b3b16ee311489fc89511260cd482b513d8f62233289bc61f0ebe27ba3bacb5915b21dd43788fa10d421b4c330865d171e2ec40758df51bee44dc69b8bb9177a237428485fd0ffe18e4449913b9e7a28ea89cc76b05821fda3bac775226f2b645ac8df7177a214c89b477595b22d641ac88eb1572275c89c84890eea0b542258c9d084a0ab48428bbaa27323ac55e8f3d1572275c55d89b715b22d641ac86770eea019c16a844b193a236c89c8f6907360394075913b085610940b1848512ce273c1f3513b8ffe0b5c1568895177620a45de513995b22d641148df517711dd64758abf14ae2b645ac87750d7237dc5de8ed50cba2ec23bacad916b21dd46fa8df717722ef474f91379f022eea3bac77511d5425e1ac844d01da0e5a3bacabd1e7a2aec1ac8a3916362b6456b8b5916ae37d46fb8bb9177a0884891892b125e443c4f787550ea61dd44858bbb01ca421435086369f470cc47d1909718b5072e0e584cea26b007400c8046a2670e5c0c18426a2633684635512f9afe267415b842b225b02f40b1512b8ec620cc3cd51298096156284bcc5d212e308a891c8150bf6224a84bc6cf1eea425c5c290ad1f4237d46fb86f1188e31541138e9ea23b089c3c050978d9e237c46d8f750826) (ReplayFast.packedGroup 6 0x122423f88cf08261adc7838aad154e2ac47658d0f14ae31fc1ee83e5168e2e0c5f68ba51a4a172e39988eb0e5e076c2e584cd09a224dc17b897508fa05fc0f14d2588fe1bc4474812107b21934125852f0f5931fe35b8f071562295c5538d0f155a26dc51c848709120d642278f69212e42ac67c8397043a03945a38b830eeb0cc427fc6f90ee90cc649b84ff18d50226209833101122f6c56e8b5d17b231fc5e586cf11b6349446f4c7f97b22f3c5d58bd72236459c5e8916916ba2b746f88df71f021ffc5ea8bd310a623b455d8abd0e763cf463f8277112945a68b488ef15762af439d8ecb1e7a2d7456e8df11bee3e0463f87ff17aa2f4c429889504e20ee28b4cb5d15ba1bc47d08c9d05aa1bec5ad8b1f15b637c46fb8f810cc21ffc5ea8bd31722214c4768abb157a1cec7bb8f3d18fe224c89f889504f21cac0748144a2cf2d7456e8df4a2b721645ea515591be23744228c9ca2372d6c58f8b5d15b62b745e78bab08fe12242428bc507ee33fc6fa8df11bee3e045e887ff17aa2f4c429911b11d63a7c55e8abf044a3cf452b913f112a1ae4197909f0e65446e56e8b5d1be21bc48aa8fa0a1b314242aa50a781d2037c27fc92b09fe241a7d1c2dd08553b3e3ab8755120d31fe5ae8add1bea2f446f88f810ffe3a6c5e940898662104c0448c3f16ea31fc60d8423187931fe5db8b7515ea37d461b8227187a37c47c087ff18721d4c3bd8a651a82446a044c3311f4602245e08c5f214e2e9c62d80eb07ca2c1c5c38b4b06b219dc7678397136626ec1c98d0f1a6231fc113821d0446312486c86fb0df2423c6358487084a0c44476508fa1aa38e479fc61f0c42241a63fc0eb06b20f9433b8c5b1d9e0e5c4dd895f1366343c1c989b91ac62e1c5a58f3f084e109447788ed03760c4437c8c6b1afe31fc6f7865d182931fe0dd81e10e52058c3108c7e9f57030c08b4f3f88fe12145f783f707ca197460a804b1bde42841434daf9376257c69889b91416329c075804b0a12444c6d78dee9d9f03ac1f28449089a3eac1138c491e7e456c5f7822718923b3c10d8b07170e2d2c1ac865d182a423c8b388ed157628e44f786350e9e13dc3cc516790b2218c62b8db518a1457e3b18796a11f0d6430f862120ce423c35a8505146a18e2767c7b118ae216412a8ecf11d9456e1fb8cff0f6e1ec460a8c570bfa21644768abb157a3ddc79e8def22a6226a79fc47f090a2fbc1fb8cff099613343db87b1065e076c60a8c571bde17f442c8f3f12b93eae1f280eb06b20e644dd895f1a6226cc6878c7d1372358c225844d08922c1c5c38b4b1f5623bc47686fb0df2456c5f783c7078a4004088824d126e31ac49d890b1256435427f515b87ca0fdc32e8c15009637bc143915383b60cbc2694fab88fe12145f783f70996133419781db04fe3eac09f5149841e0b32853c66118b5423e63e83931a1e0f1447788ed1ffe093437c914881133e8c04483309683013c141408981122f0c62e8b4107ca4392748c3990ea635725a0cbc31682317270ecec11d212d061ac8b8d161a37d48a586611be2312c5d487ff18f6089c0758c5307321d4c70e48e186e60dd453f408981122efc5a083dd01120f7c1f2908f17da2e948ad822722a623bc55d8a390e76456c09090a70cbe0164609850919be444c3c088bf0d421ffc31a88e101b612e40a95153a2b61bc4090864d0a5e197c60991531576457c47651638ea2337a8a9c5090e7628e47b791130e4e153a847c47f211e454c475915f970a2c148a58df71be2315463d8853189d454e55d8bed174a429e765915b170a2c1409083d9049637dc1dc8c54a11f2e1458286f11f42454c6f84b4181122d045df508399ee2bf46fa83cd11bd2d06841847f09121214243915f22c6429c6d0915f22c6429c475915b17062d1c33b8937168226e44d989bb194e358c698895f14ae0e4c5c18b4718d635fc49b897512762c0c1ac916922ce019c225908f0c3e18840b1890b055610aa8b3c9371446248c63590d5217e459c889872f00d2013c3008891050d45a65c28b0501da03ac0f187330d4218b476090850ea6313a5a0cb4117d9429e5f6915b17062d1c5c28b0516060d6437886f9126e2d044dc89b31376329c1c98d3112be429c5d2916705aa112c64e869902aa10ac16e8e40a2cf03ac49d895318d6435485f8c7f03c2188408b813ea14f456c5c28b050cbe304c7d086a122252d065c18b85160a2c0c1ac909721563da41cc892b089203ac2ca8ba507ea133426581ed16820be46f85083a2be458c47788ed0de21be437d915b210626e465390a7170a2c146f851138a1218c445f8cdea107456c5c18b4716060d6484b90ab073203940758ba5222626444e08a0721062fb4090864d0cbe14bc60985090a9e17dc6498c6b22cb0c2c18a827ea227456c5c18b47160636445789112a2c7456c5c18b4716060d6455d8ab90e7626dc8309112a2bf089c8ad44dd89ba287a8a4c90f121625a449d81632291456e5828b851bea311a8a4c311085942fe49b8c6b12564354285863889ff187c27f8630a1070f1c8009083022938fe318874f09ee1e6a3bac9df0e5d02263ba808907ca452c71f9159229a37dc8ad8df0a0df039431a4e3f87ca0f7483790bf0de245648a482271c7e296c68788ed08fe45347d0915391b2327417c84caa17f)) (q (ReplayFast.packedGroup 6 0x3746c049d58df21bec1ac844f1e0e234c35d8955192624cc6358a8113aa23b455d8ab9136e275c8ba842693ab0d64227886b06222184212882113b226dc564495586b22752486d0a301e100062a680010f5343f45d9472d9562295c39942738d7643c2000c54d011209cc32990d70001176663388d28adf1ec467f453190c6313a139c0890a9a00041f2916e800314c4000865316d50006242847f0cee00047bb8993121a09cc01e803b007e2c8c0a183f703b61344197828484e7113c1ac89b7072e03747e48f69043a42ac67c8487091209cc5578aa7156229e41c98d0f14ae15bc47585d922ea24ac215899b167a24da2ecc8eb090e12241ac844f0d7613fc6358863225d15be243848906b2113c37c88e9127631ac4858c93225e15bc407875f0fbd09ce2278359136e0e5c06e8fc9159242ac7b48cf9090e12142448f0711a61aec8ba892b126645e449b8a810df209cc21589dd158223ac496885f104109ce4db8cf91f921aec49589370df2266c4898955043a3b2c7bb8551056e27bc49687d909c223ac08b8abd0bb21cb40a182730f51243632990948f431d644f745518fae0ada000c67713b22ab455d917b137226cc4dd8d6312be37142a880011e0e1aec22788d3200e19dc48687a0800300ac014800102811e8647586771b42121c244893118d625a43d0490d890e121424483590df21ca44988c6b121a25a44aa8c9305ba10ac0b18fab203137166e29161965e19ac58b4dc58cee45ec4dc8d6313662ab478386bb0d42113c469900715762764243848922d637148b488eb212a1e843358ad28f433c1c35d844f11a6401c24483591926088c16e82e30856058c06487a11d813716243848906b2113c37886f918d637148b0517b955a0d6467c917b0aa3194c59745319706154455689b71562295c5538d0f07262abc53c8ecb1ede14c2692c5210f392cf643482b68a63113c1ac8397090a2fb429886bd1f9206245d2873307ea3492298cc23089e3da410e8359072e42ac67c8677167a1a8435d8530967b2d1c243848906b2113c27f893b18d6324c897880f1d3a2d1c4748655174a0374485875f0ade1f7a2a8cf07200e1a8435d8b83167a26dc7b7853197060d6467c90ab089e0e5c06d8c931592121c2448c23168e311c635864309ee148460985f122de037402591790a6215428bfc655174945f62ac8b66967b0d648b78b3d005600a40008cf9226326ec4af8140967b2d1c55d89d9089e234c3ff8f070d761a848038487090a12242098c23160a2fb48be88eb109e24b4627913105aa207c6238763167a23243fb837306ea026c16651319576121c2448c93226145f6243848906b2113c37886f918d6458664982dd22c210aa8bdcabb13b23c1c35d9007090e12241ac844f1ed242ac8ba821d192624cc2158c6b13461be415b892d11d545be8b78ba4a2f33da48559177843a320a3d0c7a104fd45d61ac90ab072e244c05e917392d2058a8b8c00b001e189a8b4cabb14a625dc8b48c6aa2df1954611516b9576294c4b48963126225d437c916993be078c39b454d811215346208bc32237446c1f290e518b9446e35b8f07155a26dc1ac844f072e3174867c0eb21c91536044854d22362edc61e9169219e0d64227916b11de446455d516b86b2113c0dd842713b244664db9119072d45a661e8bb70cee45ac8678b7315e60d64227886f22d223b28b5cc3d176e2dcc5798b370cee433c1ac844f22ce344c8b4cabb157226dc6a189d7212e42ac78384270d7e45ac4b1892aa2cf0d642278931126e25a48b38f0711a61afc360892b13ab42ac16e89d51365459e1ac8aad154e26dc1c9916b084d446e1ac844f0d6e3c1c55383931a1e109c21288ed11de0c448b486b71e0e2a9c68788ef0df21bec476844f06b20e4c2128311084e2ac452b8aad136e28e433b8d9315e2446c5ab8b1b126231ac4b4816301da0e6c31981f91e7d446e51c8af111de1be437d88ed062226dc33b835922ce0f943308b53162e446a8b6c0ed0735446e4988c6b12d2446a8b3ca3915e223bc37d88ed062226dc1ac8f69212e42ac1cb821d22cd45a637c86fb177e19dc8b4516b86b2425c1cb80e502c545a635b8f07155a26dc51c8359089e364c5a38b8318d635fc578911b82c603b41cd8633043a3cfa578c62101ca18ca2a6c0890912121488d854d176e2f948678af0a0eb32cc4d44af1976e0d642278661173a03ac1cb8d4115663c1c46986bf0d82113c1ac83971376257c5b98af315e230dc40f8c9312ee07946f78e0095e32dcc579865d19fe302c3d88def1876079440d90748a9b121c24284890cee113c35b8f07155a2a9c5588a391eee26dc1c98d0f14ae2bc48b48b1b15ae2d5c1ac84ff126e31ac49d89cb1afe254c1f380eb1c720e6c31c86211e7e045c0fc842b02c619740f08bb10e72153409e516986b20e5c0758661171d428640f881d19052bc68b483e507ba1adc7838ab114ae2a9c6878aaf1e7a2ab44db8a390e76121c242848908fe0d642278d9309fe19845a98b17172631ac8508b9f044e0e6c0728af0a14333fc3db87b1172e2e8c2fe885921412bc67678af113dd428644d90a10e7145a635b8f071562295c5538d0f155a26dc51c848709120d642278cf91ed2425c8558397043a03948b3c0eb0cc22d4c58b8774a2372efc61e8487090a) (ReplayFast.packedGroup 6 0x1dd447747db8fb62f5a09fc5ad0c2501ae5e786b716b62c7c56d8bab17ae01ac5848aad154e2acc39d8a391eee270c7b78d0f11da23bc68986fb0cc22e4409f8bc506be0f1c82f90010222093432e8c6b12763cfc4858bc909f618c209fcbcf0df61adc5ad8b1f17560ed4437893b12a642fc5e88d81027e42e285fccff0f62456a85ccbcf0df62eac5ad8b1f15b621bc6358c930cba445c5e44b09979e2eac5eb806b0d6e2d6c58f8adb11aa2344224845108a61f6c58488ef15762afc39d8a391386295c399872f0b4624ac8438bc506be0f1c82f812f049a443c319508795b62d6c35b872f0b46324c512873303b62c7c1fb84cd0936127483985c320d62f4459484e50c0141ce5ae8019003a006c5234b09979e2eac5eb87db0d6e2354229845111a201ac5ad8b1f15b61bec37c8775178a0d7c58488ed157628e44e183c720be0444126825106612c265e786f90df61ffc5ad8b1f15b6213c4378c6b1926207440c880f17a22f545e987b10ec62c244644775979e1be437d86b711a22354229845116b62c7c56d8775192631ac43788ed15762af439d8a391e7a41cc32e8cff17921ec485c8bd4a0e72d6c58f8adb17a2139432e8bc880d71adc5ad8b1f175612242428487178a1ea45568aaf154e2ac4559873b14723ddc79e8d0f14ae1f6c27f8937144641cc475872f214e01ac5e8906ba0d633fa035c06b044a444c84350a78d6e1ccc0f0872f163e2d6c27f8c6b15b6415c6498bd504e62f243de90d2a0e72c7c243848916b624ec4a98485178a1adc4748dc515ae04fe22980e903c206547d5813e9b8b36045e8865d19fe2f243d88bd50bfa0cdc44d4d81844a207c66e4ad7963e2d6c63586b715b6324c3ba8ad717a233fc3d8913f17a92b5e6358c93126e42fc28580df214e3b3c10f877e8fb719845c847a9890a2f141fb8487091211fc35b8b5b163e2b6c46a88d10892114422984cd03b61dd46498c6b0df21ccc5278d0f1b411dd640e881917a215bc5ea44e5a226142440e821f1cc218c2000c08900022f0c2728dc48b97305c76a8c5889cb446c62040018002104c04488cf0eea13945db8b5716362ed43538c7f1e0e11fc2448487155a2a9c5588a391a1e295c3d486f507ba187471c85ca89cb1dd4000808907ca13943ed8c7f221630c2272c77507ca13943edd0c5187913963ba83dd07ca022400089a1090e122423f8413119e2b5c5548f07155a2a9c55889ed1a1e295c88586f511d613945b58b2f0b95139637a8a3909120d6430e89ef0d061a142e887db09ca056c31887330e5e167c8394aa98d6e2aa256bc48709120d646118c3120b62d1c5c1861d0dea3c1c5568aa7156227bc4f68d0f14ae1a0c34288eb0ba21f6c272815b128224c450d897b0af2078c2cb87348eeb00041ac8089089e1dd45db8b5715ae2c6c5da86a70dea31fc7838489090e2ab455389b713da343c7b4839711d62efc6c086531765360630e80e513de1a0c0fe90188eeb000404487751b01435e3ad890a9b0330a461e8d812147194c60d4d8186b2113c3568f0722322ab23bac0010112360463f8c310ca61dd26c0c7750ca6121c242848908fe0d6422788cf082630c43538f07155a2a9c55889b713da343c52b8cf91ed242ac1cb821d168e2e0c8518d8101ba1bd427f872f18d6324c48385970c461a0a851cbed17062d1c37a8ba507ea172a7fbc3f521cd1dd61ac844f0eea31fc5778b3316de306435b8f07154e0e4c687842511da23bc68983110df6459a63fc6a70dea3c1c6e588ee8eeb121463f877518322f8435386f51e0e2ab455389b71a1e2b244758c1d19fe1ec47fb477586b2113c35b8f07155a2a9c55889b713da343c52b8cf91ed2425c8558397043a03943ba86f50c3a23ac34189ef0ba21f6c2729095161f15e450d806d161e004284ac5970e5d1dd607286b71e0e2ac452b8aa71a1e2ab451c848709122ccc5b7877498ff31fc61150198ba21394636454d836e030c0b140018a9a00046e2d0f9184d29261898309050926d60dc91748003153400089b492ab0d642278f0711a616a44aa86c3030e06442138397136e27624dad105183500261ac844f1e0e234c2d480090d8606340c88fc907760512361c6c312262922004c22321560b8c4da828680031534044800100121ea2540c01b146500266e2800907ca26824eac01b15092686329917e801337144d08653001126861ac844f2129002633b8359089e27545568aa7136e0e4c6878cf91ed242ac1cb8427084a23b4477821d017a0c4437d816312ce25a44a589a101e20adc3ee89ef130200245c18a8093ab19dc1ac844f1e0e234c35d89551706406458189d4a03323bc55d8ab9157e3ddc4db89d714ae33e47b48397084e1094649892b1226087405e9175144a266c4a6808b011a06dc0d780f1056e200c39b8143009618024eacb4713a9371661190d706b2113c6e28be1203242568038aad154e26dc1c99132a0332dac575867706b2113c80c88ef15762ae44db89c31a86275c1e38f07084e06dc35d9174a0332cbc5b58aeb0cee2a0484a4dc5965e2dac575867706b2113c84a8d81150223bc55d8ab91eee26dc6a189d715923c1c21383f7183a1aec8ba88cd036e06bc0a187b70096301a6c0d0071a6a3f22540c6f90df60d6422789d5155a2a9c4db83931a1e0e5c213842511da))) (q (q (ReplayFast.packedGroup 6 0x244c4bd86570cb607946098ba501d646641dd8dee80132e0c58187251846198c3338c13174a012c004467b8dfe1bf422783591e0e46ec33d86b10d66109c64989dd18d62b048f04775889e0d641c98d0f084e478468981bb22cd023e175844f06b200043928c550eea23bc55d8ab9132626dc6a189d71e0e234c8dd8425084e206440191df011d1dd68ef87750c9e26d27a0c93b17062d1c581844f0cc6199c6098ba501ba460448588190bf213e44698f712251023e0c38359089e464c6738397043a2e0c649892b122628944cd894d056e022c04783351e820c348ba85ff050a1ab402591e6a3e30adc1818886a3df3c1c8dd86c10d7e42ca4dac9b51aea2ae46a18f0723db1ab461151eb954e27b434149b5890e42ac1ac8cf9089e35d455c8d4313ae3c1c4698b8318461b0435f880313692ce64ee8ab28eeb113c1ac8413136635041c98d0f156623bc4758eb11e0e234c8dd884f10be313c3ff881916062d1c5c18b390ec642cc0c38774a3d31d6c4f751e782be056c07851e58c6a475669889f0a0cb03ac1f29097230207942fc85051bde419489451d18dbe237a175c2eb227719640004f29844e3ca2725cd230c690bae1758bbe991b421436f91d08e031c3c38591348aa3392c20acda31d610bae8ea8c5518b60d640008c8d1826477c3278c2305d6311c1138551189e214c3a98cdf1d92296c5398d0f199a10544764551982614241ac8b83168e2e145828b030e0230c437f861d10b21bf489d89b91366329c1c98d0f1d82471c88e91e111da1d5c40b8c6b21662674226815b0aa210aa89dc22706b20e6407591dc9497329c4d447018d924212175d1df17062d1c5c28b0516060d645258df5189e30c442986fd0dfe18743808abb15722af456089b7226e27bc4eb8f3d05d6425c3b091132166324c497890b18d6057c158842c8e03187437f86fd10a6477c5c18b4716061c948f0893712ea196c5d280eb0e0226ec698895f0c6637bc35781e48e0331ac855909723021c0489d9112a3c73cf4449518f815e463a8f0c48723b7218447640639086018a856c5091c953a7e0f883f5099932360008c1323b6311c1138e9f0002477c60991db188e089c5c18b47160642b46118d7515761cec4db91c7191a337a8efc3e523bb196c5d251db97062e145828b030e4a292c6278eb110a62aec55e8f77136e3cf4889865b0c9e2e9461183e50f52012c07591811bde05044bb81b103c9476652591d78ec620bc01a80370f3532363aa87571919475632b8000a3a72a2444951d1a10a405423a8f96a39f1b6446f51cd90a623b28e5c28705060c1c19d51c98c3a2a52175c44b04460cdc156880705d545b61ac844d22d932361ac90ab212e0e64646892aa38f142c40a911c949733dc23b8e0c8e0324c46358a4b0e02187464985050d5618c28e2c32f09913d0643083351e81470e8dd91c112561aec40c88d0a3831af48bdc45311a942e61b990b88e6f17f476a82730e6e1af48bd51bf8a2227e449751bd94a63db4139892aa37711448dcc81b11a539fe1dc88131cfe33728dbc30b062a0a128dac28505060b7c19d51b39022234a7a0cf4111d946c63ae824f0f4d46be27591ad8b5e149a8d5ceef0e69238647088c88e5b1cb478351a994ae1cd28d3c927125d469639781b50e71468e2fd85a71125468630e86308407080c2a849b59266268c22783591369467e2d7869ca33b1e5c3cd87b70a49466e69a8f06a3330f9471651979a6a0e5a888c9ef222218da8c4c5350f5926d667389b5231129b6436853514da36828cac337103622528c9c02b005a0e6a8c8c8191125463e056889aa31b3b54604518b9e0e3bbc3975057815e415a8c4c42b043a0ada835c5fd20d5461e4ff8538a30b17f444d518393da293a8c0c3e50f5242ac6494cf58e9e33d28bdc1df134945be4fe8538a2d7178c2c950c5a18a1a528b4c8270f2944ce3cd912f954a1fea88dc6b520cd44661ba88c8a22f17f489450f18d5243c2889c5f9100a224a882c37321fb1dac46450f986e632f2878c15b0d09434e4318c50a18b074434e50bf821e050285cc26507a5429e0cc80cf020d4276449889b05c60ce2843c041007642745954b0986b22c22835c85911253ee62448fab9262292c3804e4d8d4630c26e2c82f11c52c262268fb895af13bc2f185428fb720bc3cd47a986b21134726477588560a9c3fb442188a2234c16e8424855721b44f3408990c242da035c489090e31aa000c00101122f6c155806b0ca62f2a155c00117ad09d6477848709122354468872f09fe11442d189a480d72f3c35b8bab00d62f5c3ed83e3178a09d455d8ab9157e1cec51c8d4314ae235446887a90eea11242288453210d09d65eb8bab00d61f6c1f18bc5179e1adc5ad8b1f15b62c245568aaf15622acc39d8a391ede295c27f827511da23bc85f86fb10de2f446c08c6b126e42e4511806901d2078431986390e7222fc79f8509043e1804409877a84eb1adc27f8f3d14720f8c5e283dd16b62c7c56d847f0912121c6358275214e41ac399845117a2076c09c8225103e1344319832f1e7e09ee155897084eb2c7c2448b5b090e24ec4a98c6b1eee28e439d83e3178a1adc56d88e91b8a2b5c22980e903c218cc0ca88bf11863cfc2108fab027a09ec13a896c96132eac03587db07c62f145e78bd70f52) (ReplayFast.packedGroup 6 0x425c88d523b87ca453291cc65d15d2004c00a8017122e2a5c3298aed06aa2b3c56380270a124534075923907ca2b6432c87bf15ea00943a8923b0d421ae435a88db11be1ffc224877914c629946988d410c6a0e6c310861f190148ee2fe86391476346c5058a510ab204ec39c52398cba2ba43298aed229a03ac2848013002a005c48b8a9706aa2b4403a80791b0e1d4432c87790ffe451646d91450dcd392e2848cdf073222fc7255235802e005400987bf1d7628ca690cd210c71361e1aa8a6314ca34c46a083971b0e18e2919d14f0731247642c8fb2922f48cc48e865315da0d544638017002a01e400980350cba198432c8ae914862bd407586b7246a2be48ce87b10ffe00942fe9239122e2a2291cc8c7002e00d403c8653233a1ffc449884f10b22c3447c88fb246f1c8438f84a1014948d600b80150026142431c8a3b147e329c6a08399044e2b643df8e37004948ce32e8ae907ba24743298aed002e005400986610cb2290c57a83e107ca1adc54c8ad906e23ef43df8ae515f200942278e3718ce235248ec91d245f0f74466491d8cba231c65f8af90ca62bb45748509123a26ec698922f0c721adc918c65915e948be329914f15d948b63aa8757190524763298aed229e231c65f8af90ca62bb428483550062005c00a8013006a0e641138ad90cb2102c1528af5065e0d4435b80250c72204c48e4b2196420e5a915c255146548a624c88fca44f204c0125225800e0092911c50b0a06320a910c7ff10261e6c57c521f9d822a9a90ec5e50d390476019803103d204740a9521b802a004c239846306f548662a1864c9d3708a474d5217906620c4040521582060eb268ccd190aad484e23c847b0101338646e88db08f211ec6704dd591ba236c3cb81a91ba9484653487aaa41f108c36788df11b611ac23685bd0101432630e90c8a41b05b434e520b955a234a904caad0e761de2525ca4b1c81481e0ce8444a40b11041788446a4070d5c3a88e4104aa296c6718c7d0f4e0f24248c3c5037a12426a7c2551a9d480618681ff056947fe6c184450646403a8fec23f0f2d47ee6c88a88a3f31d4c5258f28a3ef1cec4db91f58ef647764608394a2c312a421f50298b3214327a6ca4b0ef13d2611f883310620eac1d781a5010139fe5ba801b00322a3a640c2211901299e1dc88ed13ef092c7a445ff88aa0ef640f88d281e71d5c1ad8a1e800f204c3a888591cfe23b447581c114ce0ef43d28dbd1e9a29a45378ecb005e16946c88d4312be2a2c66e88d3231e224c44a819305ca24cc497806d1256277c39389b1129628a449b83390bfe001c01e803b1c8209dc28480f3028245845a343bd90b239fc4768a6711d61d4440980412052174c8ee8a8b15121cec7658d4319ba1de46cc83b911a2234c26b85a503260b948ef91870b4a092c0fb847f13ee241c286862113de2e0c1aa83bd070a2d7c5ad91f387e20f4a8efc04123bd477642c8e7f11d6174c814804111da299c0e087511026463c44989371282288c50191dd0ef2329c55788d10b421c9c2ff51dd8ba6135c29c4e7f90b21d444098abb15722af439d8ecb1a863cf466e87791b320ee473f88d111a6463c44a82e50b4a0c1c0c98feca05321643a8881323ba23ac55d8abd0e763cf48148778a3bb21648ee918f15161cec71b91ef96d6194c5c151dd90b2204c8f7889323ba17f45798659160547be02088590ea2204c5458a89150e1cec6a18d0f19ba1de46cc88d111a623b417285070326299c8efcc9322cd477602088590ea2204c44988950bf2151c3bc8a5b194e343c55788ed11a2234c533916703260b846494a6790b2204c18983090772299c44a51d998fa3b041e383c50eb604440898c6ea327113c3568d23872e348c319517d87fe35ea8bac1cd0255459e2e99131838231aa868c3c706260f22832c0dd06ba0e5a66dd05519b5323e3ac8c8ea08b1e3c3c885c09ee3231c8224ad395a600047b891dc9f47006c00e80449ee32e0c581844f09120d6439283e51d3e03ac8cc89b3137635041c9895f15663c1c46986ad0d7e1b0432b8c13009637bc0a081e512ea25dc4b18c930a9a3e8a7a0c6fd1b413a7e3278c2295a7000432c866700022b4c62d844906b2193c6118e9f188e089c5c28b051bee32346188c4f0c3a1d4c7608a5b136646645d2866f19be304a74fcc23170a2c146fa91d91862313c30e91dd2332449c4d94e91815e02a48be4dc79072236a569cc5b090a11fc1ac864f15a6308a67cc7ff10524342569cbed1d3e2e9407583e5170a2c146fb8c8d1862313c30e8d11188e089c74849b5869e133a4bdc61d0d0925561a788b88ccf000400486668eeb07e416c82b68cf70b6411646678cb22efa1ddd1e3155d0bae0fe822c8013000432c8008811f00ac0148dc719f244c4569400985d600040478c550012477c1dd400980122e0c5a38b03089e0d64333867a877700245c18b471606113c1ac83bb155a2a9c4db83931a1e1dd46738397084e47846898c23043a06ec7a08c6a877700245c18b471606113c1ac872512aa1dd44d983ba801325ec8ef800892f7121c2448b83168e2c0c39286fd00d624dc4ba86570cb6193c6098ba51846419469a91ee8013113c1ac80090ccf2ab44db864f18460eee8cc91dc801312245c18b03089e0d643928f0711a646ec40c80090d82)) (q (ReplayFast.packedGroup 6 0x102c58ac7bf16293d4e3a880eb07c20d5c11382551c82337c1cc881f103a26e44d989bb136e32cc63e8ec114ae1e9c1e2923f1c0221b488d4e6590d224da6bfc48d078e06fc4774b3d88aa46e22b6c48d02260f1a225c6f511de1a1423f8155088107f60fe8017002a004c54241fd8026005400b8d7f152e2b940188b0d15c23994523865915ea112c8a6925107c21bd4242835f159e2b1c01386a30c3a38e453e8a351a1e31f44f68ec111ea0f1c34181fd2002044c088901888972b840098015002e35fc54b8e65148e49740098015002e35fc54b8ae1006219645688a2f08462bb47328a4715ca453c57a8b0d229a005400980171cca291c242835f122e2cf41cb844911be237435087ff089638e451a8ffb1d81112e1af839708960e6484b865d15d215b44e08d1b0c721414284921b15f2347c56c456d8c42187c1af8acf158e009c1e383c5022607dc79f910f121e24444958969134614142fb854d0c7228d451d83930b5610b418687750ada31aa59ec0150026005c7328a47145e12141af8917159e2b1c01389b9136626ec53c8d0f18fa0e4c69883c7078a044c088865d15d223243a78ec10c3e2cf4224844b089a237c46e86a10ffe18e42828509125e2be47a9890b210607fc3f04b3d8c3e2b3c5638027084e10940ff830d1e7e243c4888c6b12d2268c37c854d11ea019c59e4d7f9eea35fa91bc6bf11a13dd600b8015002619645424d7f80622c345728ae1090a0d7c5678ac7002e00540098af5246e291c63f844f1eea3c1c70b8aad154e26dc4e18d0f07263ffc6898427084a0c446358d7f160a493492ec3e1229949361cb83c70306153291bc017002a004c0198a848063493491b8030a4b70ebc25a83b0a4ab13642bb4031806223ea926c03111f1491630e924493c3244c4f08458a48b03ac8c94033922e00cc01a92548063328c0184add894623f2018cae1006221e419284a110fa49149268017002600545428017002a004c47e8add24a3194c54d524d802e004c00a8afd24a2009400b80150026493458252458062005c43e80150eda245c4644add802e0054009861d248900c65708077002a02942f5887b059e00c457e92510eb223f44278017002a004c23f8add15b2347c5424add84aa2b7465b52598932495e231843e9ccb245c01980351cc92b7648b83dd07be40ac56e524d9a3e493292ac401075d494600b801500260d7c92a8499146100c6052887b15fa00541368017002621dc01285e70bd217ac4278ae100ea2be4582803111fa494424c8176806323f424c8ae506be20043ac8031006a492c4f78a1f1e9a2b645458a6908161e9415087c305362ba41978547112d495648b8017002a004c1af835714622b74929c45d087d494600b801500261a7c517861d15361934927c65502554936519924b90a21d646a65249863e0d4a7fcc4891ff13fae7f5889aa48f10c416652458e2e28ba921c26309360f62910c037006a488288dcacf158e009c47483171eda446c399524185921fda7bac017002a004c35086b71eea2a6a651c4a3194548f66a1923d11a148fe45f8acf158e009c35f86c10c561de43be881f043e398291ecd1b143e1dc4318523b873248e63bb8638a45b078439c511b8366269258ac031006a2c5248bc017002a004c48b8a849e3b075c0e88442962b0d441524917922e2b741b5836915ca2b8458a8f1d08fe121458688fb11fa21e443b872101493c7658a911b122e2b741b48ae106d62b943298aed002e005400988cd0cba3ab43d8866115d228cc57c8a4307c63c7258ac91715ba446c58a844906d2194c5768ad1002e0054009802508e62a5c32c8af50d6e23545588a57245a2c34330865d15d23b543788e0911fa19342518e14a45b245c56e836b15ca004c00a801722362c542398a970892194c576865915ea1adc46a8aa70726343c03c80750dde0da4570902f1f4e1bc437a81550d3228ba8e3c5090bfa31cc77f8abb102e1cec76589ef0efa279c8c0d10f130e08aa88dc91708022b7278ec04b0a1237463a8825520be27044e28d911ac6282c6598779050a15643d387ff065e17bc78e4daf844e2b3c5638027238e48b466f4d878eaa1d5c4824cbf844e36bc1cc49179ba2005c00980150cc2290c466865315da231c65f8af90cba0f740758917152e2ba42848d872236102c56c511b95d20d54725c2271c95374600b8015002648e457c87b9146648ec3d88025122e2a5c463803500f2194c8ce882f15fa21443ac87ff0cba2ba45768355159e2b1c013914d01d6012c6e884fb0a0a446c1b88ae50cb22bd42fe923f247a28d451d8a3f14e6282c4b08d410fc2155c6f79181056214d40ef8c6aa47f17f41aa86a111be11241cb91e3137148f602580eb159e2b1c013863315e2486c4dc89bb141632cc4af85570f4e37bc29a81df215d486e5678ac7004e0e6484b9066a23703ac1aa8acf158e009c570921b04aa237c3d386a114d229bc68d83c112be18cc1cb83991bde062c8334dd18ca62bb48a680eb002e0054009923915f21ec40128917152e231c01a8079233a20bc57e88510eb21ee4519911b15c2486c12a88df0f4e1a846e88a68a2371974574865315da45340758017002a004c91c8af90f7228cc91d87b1004a0d545678ac7004e0dc4572865915ea17f48948a071a360f0431a86390732) (ReplayFast.packedGroup 6 0x3d8e0ce81789c9728b42398e4b06a20d3c46e80131ad620e45a681a711bd392e00984731b1e134a705c3fd1ec936be2e491309b0b187437a8ce8945f2a140098a2d18f611ec414882f148220d441b87ff008e0114024809b008602746768a9911be1b8c7cb8c9d034e2a6c2958617145e382c30e8c8d06aa0dac7b8884f0ea232a450f8a4d14d215a43d387c3245532361d683b1080a0912640c01319192c36285850319012b861898ae0954733745518b0c9a53094c8b287a6962b0894586c21f19052c160098047008a0d541ab835915323d8c5184af984420d6c1cc4af587e60f62574d25d07a92b96075814695b3466c6734ad1809644a49108554922f22843a641478a1234a46e740798096245a009c147002501d643888fa802b0054133401380261974582403382520f52013c31b09a1005e24f900a802b0ca48414013802e00540098a85161a2ba40138017002a004c32c925115ea00cc57c80150026005c8158a470a1201d4519822715b201e45318a651a62350431886a10d6e2a5c92688de80f300cc57c8509002e005400992351b9e447401280ed01ca205c6d7407580662be4284862915ea005400980172056291c568807500f22c5401287511b0a38dc3bc8a970ffe3f945728359228936160198af90a12005400980172056291c5318a651a6235043308a4301d618e431a86a10d6e230c54b8d85072d373e1138e4b1182337a586c8cd16092b660198af9002a004c00b902b148e230c65f914c95ab13f43aa877c94cf043c6e749178a661552146c7ff0d4226f208ec4a911f502963a887a6804f005c00a8013004e2a6c3298a84804f0f740198af9004e245c00b801500262c148158a47014a29a455c811d161a3dd452183e515b22c54012885914cd04761ee8b05004e245c24f83d50242009c1ee8917093e0f4c1ea80150026005c8158a4700ea290c1f28ad9245e0a3426881c722ed029600a8013002e0f748158a47004e245c56a8b0d093e0f5408e8a4307ca2b6405281d511f9047601383dd122e127c1e9811d014a23ec00a9264814b009c1ee8917093e0f4c13188fd11f617ac0524ad5a4c22c14013849315ca239c00a8013002e0f748158a47119a475c51983e515aa19c40005261802a004c00b83dd2056291c013891707aa498c9308a32a4c72c141ee91d7119949861f2812115a940ae48b902aa3af00cc57c8017002600543a88d1b1b220f7448b87bf0f8600945748e370a12337c54b87790ffe40ac523838f0c721a8446d4b018d2a2bf62f587f495db21ec38d890080ef06cc0da88ee806f03ac8a3403587ea04840304033806e00d4582807700662c0441c8f8480672c1401988cd028f2c141fb802680672c1401383f7002a2c140a387b924ba1edc574807723ae2bf4013891707ae196442880330cc22bd42fe810f002e00540098a33148e009c52183e50096194c57680eb0282257479e88930ffe3f9424f800115c949761938266828f009c582891700ea00541fb83d307aa3ef4133809f063613440a391778cb207ca03bc0150026005c5828033148e009c48b8077006e01e401a8a9724ba2c34930802524c645dc3dc8a3310b2002451883f709260f4c125826706423f5c3cd8db710913f5e3a787a7087e3f5c5345261960a15bc013525da4ba00545829261004e245c1fb83d311f649961948266a4c701dc01b8079006a1e743cc876310914986013925f87f63ef292ec49f004d493622484631ed22b9291fc1c11b751f6e3b187daa4670d8c3108a1ea4631d443bc52218b8e180a90dc7390b9218028dcc4fb190545de00b8015002645da736ce6d11fd45de4018813244229643b18af8a29f1ab446a51478c3a1ab431940cb81ca032a72cc3571cb1446e35b8f06a143174c3d2508386421fda80cc2c90ff93fee11191769fbb1bc447c4f538a06242a77dc8ef1a263eaa570c90722cd07f6362864280631d644f84027960a19640fe8013002a005c0138a97160a00c45868ae115ea118c46f86a11fca1ffc00a8013002e00d47f38a4706ae245c8a686530cba0f845768ae901d623243a78f53119a102c5198cbf15f2451c41c802504aa1e9c2fe8efa997f03ac65f4f538e9e1ffc3c18af90a12321c31c4027802a004c00b8b05004e494272fc7bd2449009e582802724612b3e0a08e5f0791009e00a8013002e00d40fe8b051fce291c7ba8a4315c20f847a98af90c52233c0188b0d00ea01e439286ef159e009c32e8a4c959f00c45868917002e005403c80130de21bd451786951b6e1a642c99175158f178c32640278d6e00540098017006a3f9c5238357122e2b3c56380271ff6343c63e8fff11d623bc800884f08fe3f745288d43125a36dc52c4fdd8a8a18a403b8017006a3b543978b010bde1ec445d8cd1119a13041a48fdc9ff71adc01b8035154e293c4688ed50ffe3e145804f758cc22c127a9c0150026005c01a81fd160a3f9c5238031161a2b841ab8f5314ca35047ba8a3307be089c9194f75802e0054009840b162a48927a9c0150026005c01a81fd160a3f9c5238ae11ea62b54206867315d214247ba8ad9162a00944098779117e370435b867115e93dd62848357159e2b1c01383df044e337c725911d0eae1d5407680e521413d4e57080150026005c01a81fd160a3f9c5238031161a001c5808f5315b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4abe43788eca55b13dc3ca4dd995762ae451c8d430c62234427b8dd8a54734b48a34f3584360a0a2e4c5c90bae224a795c58f0d293a9644387f69d1f0a9c73ec7590fc138d61d780cd1c4938c60ef87329c4f13c42a14dfd87fa0a6a69cc3db051e0f52680c17508893386404877a996f20744684b5d82a20432425c8c707e60f52334ca250c0101be0378b8489cb204c713406f80de3a0225ac8031a0101be0378b7909ca3cac3348b8d1fba19a45c684e5170219645ba806f16f21d8c5be8f2b079a212c5c488db11f6237c3c184b51199212e2fe8f951522295c752872e8cd313945c0865916ea17f40378b790ec62df44288073012e1d942c983cd1c6a23ac55e8f3d1f2a19a444944e589ca37f23f2c6ad11a113960378b790f6234e43ff8f351712194c5b686b711a22a9c68784e5196e2e32272c073012e01bc5bc87630eca164c5be83cd10c638d4475406f8ca62db4740874f09ca2df473e8cdf14b619646878a7316ea01bc5508b8910124a82037c65916ea2df40378b810ede0f343a7807100e61ffc4258065171a218c47587df0ad638d2272c06f17021d3c05b80b509ca22e43ff882917124a846fe44e580de2e043f287bf16b214241e6874f1622029c566884f10e2227c3f78b8d11b62e2432c8b75254238d435b881f103a23ac9518abb1472198431c84e501d22d523f2c06f17021d3c05b80b50cb22dd45ae87e5116e1ffc41492a117111f960378b81016e02d43f288bc96bb19645ba806f17021d3c05b80b5012a025c5be8e3125422e240328e8e80df19745b4865916ea194c5b6806f16ba0f343a78ce1254236945c44ce1902633c45c4406f879a1d3c037865d0ca639545b48b6d0ef238dc334c7ff11b62e22037ce8122b201cc1e6876f00de19a45b6850914c628346988a5b19c60df404a8093012e03ac31a86390c3a424c32c8b750bfa1adc2a79129171214bc5ac888b0ede0f34038807319c2211c46d4ce18ede0254038876b0ed228b41248ce1049609b41dc81271a1a2e32334c669253a190a037c65300de0df4330810ca5571adc78952a982ea1a72953cf950d6e2a246a18f12a54b17f4284889323f61de2951c6b70f7a2da43df8b5914b6298c6718d3123621e9431c91590a66396a950c6b71c51331605b80b50ffe2024662529f94ae3b5294ec4ed0a4d4a6e5b28e3d816a02cc71e529987be3dfa784c35907ca3dfa65bc0b501663c2c5b08cb716ba100475684d309a223345ac845d08fe1ec43de8b6516f22da48ac83e3009639546e84cb7919e02d4059807100de0df465b8f0909a2126423e4cb78cc22d547858b61252e0d5c1f08cb70e9e02d4059840b16b24a6426788fb0892213c3d38a69078246647295299816e02d447b88cb117532de7858b610e9e23e447e884f08fe32da94bc0b50162092c12a8b5908161efc1514ef386ae0d647798b60a52b1a5484952938efa23041cc5291906214643fa85e909e94a3e249928d033231d2946c3eb07594a2e1a888b4a51311dc63d52878f7e0fec466528590021f7a8d6cc6523592ba657483d6a507069c70292818042042293fc2cb0ff549de1d783ab034a49da93ec36b075649ee2328467010149e61b68767075e0eac3cb8799034a16f493bc2ff010149d61bb83791531476e18491daa4e7234446a881908a624aa938c9f3157d49be3b3879aa4db16fc0d48080a203188c880526ba4ce1b7c7cb8d6b24d311ac46e526791be236c2368d6aa4c731ec23d88dea3bb1cec4db91dd0ef9498640e8e6aa4a3493426681e7010149361a784ca93cb113c22a848f13ca24aa923c2730e5e1ccc2f8818b134948d65b0801b0032007454c522f86a222f2915c5850ff51e06017802d0f0148760368a831041485e90e8698a4272d5400d801d0032290a907c1a5020d480e2b28e049cf3092c3dc8b790f862da43df8b811cf21efc03880730f72211c04a88fb093e09b410890fc9cf31ffc3a8884f0f4e29a47658d9115161de42848b6d0cca39e2670c0b501620a7c465829a8027004c67051d78026483a66dc01319b5466e00992128e03004c3804fa380263e8a031c01300c545de0099216a02b004c80a5099802642627a4c0131e9137560098dd49f43004c7d05155802645527c0c0131f0137c60098df0a26b004c89a504d80264132842c0132109437600990dca097004c8254fa980263ea204dc0130135412600990488133004c04c40458026011258ec01316390276009809c808f004c0234049802601226c7c0131b1d2a360098a8c9f3b004c7ce4da78026369a7cbc0131f2d405e00990169c4b004c7124e1980263862703c0131c0d35ae0098d6a9aa3004c6a84df5802637d2706c0131c1934de0098d369bef004c6fb4c9d80263272669c01319a5327e0098c9e8103004c0404c998026326263dc01318f5326e0098c9aa2cb06a40ce8442a29b0f7c90151458b66164a898c5af0b21447617892469eeb066c0bb4e4b85de0b32517c0131c9611cc04d8f75145e0ff41a982f911b928be0098f751c9611cc04d8a2d1b4a237451782f90b7e0d4c0408847034e08fc1d94f7588e6237c00984731eea134c516911d202a392c04c88dd00c616fc42382fd076605340f986d90211447623990831eea134a841c4730346237a815c84111b9392e7258f7588022a127b2c1a303e5) (ReplayFast.packedGroup 6 0x2de43ff882f1c89029e2ec8b79014e3cbc5c04b6586d204841f783d696c304841fa908096b3007c0834acd8bb22de43ff88391c89029e2ec8b79012a024c04b8b850f72194c5ac8b6d1c9e294c5458abb014e41cc94b8acd04aa025c04a809320e60d5c7968b750bfa17645bc8b610ffe02c45c4882f1d462df25b0c097012a024c8398b6d0bb22de4037879b04364564588c04b1abe3b62566cb591e5a2dd42fe8b6122b22d94025895d1416155c29a8f0b171a216400088eb11da226c0e083092585029e3298b6d16b2029c5b083f11e5a3b0c5ba40a79e5a2dd43298b6d0bb22de42fe806f1622029c56682550cc22d541f1804b19e22e24058881910361adc3ff8ed50e721e6c0da81e10436324c1418997141a155c29a8c6b10ba42da727cb850ca617645bc87b916b2393c72d8fdd07c645627eec3dd16da3cb45ba8b611d8733c47858b89171a1adc42c92d49cb72e142ec8b790f72194c7278f6f13263ddc7968b7516da2d642fe8ec316c245641b483f10cc2012c894850509f63ba410d8239050e0a0c5748337049e043c72d81409dd30da47128e35003e2ba2761c5d916f21ee45ac806f04aa19845aa804b0506086c678879b17121ffc0584e4f9eee2db45ac80950126025c839929716ca4a6c8ac4b6596b2025c04a809320e64a5c7968b6122b203ac0258141021e3c2c1fb806100022d92722c0b117112da601081769643118c71e4a2d8f622802058c0b100de2322058c0b11709103e2278b2081630d547228b6d1e5a2dd435b80950126025c516801f004203441bc80d506de0dd45b2907316c2113c46b8aad136e02c45aa80b381d60f841cb40b18bb22de403780b3016201c40a9840f119619cc1218cd0945b39145b68f2d16ea1adc2ec8b7911a22abc5588f3d14ae28b43d887b717022da476a85fd0de2224c427885911f22e32516ca011c9e2d647968b751c8a2db435b85d916f201bc04a8093012e41cc761866116aa03ac97592ed0f3213dc774806f1c9e3b0c2ec8b7916b219845aa8e4516da025c04a809320e64bac97687991e5a2dd41aa83e501d61adc5888acd23324ba47e4844f08aa08745b2837706e228b45b084d5256e28d451d8a3f18fa358c4b0851716d2012c0a0825502223f741e2828512220c244d8833aa5db17645bc87b10f6e2e047ee8b68a56f03ac2ec8b7900de2c440538acd1c724adc31c52eb87ca03ac7968b7506aa1adc2ec8b7900de2c440538acd147226dc71c863925d23f2495bd06709ee141495b87989c9f39145b68f2d16ea1adc2ec8b79016a02c404a8093012e1ee4727907308160a9410d88d1155a26dc8ac92e986aa03ac76c839b07c2113c5b0837116c94b9e28d86429c9f17645bc87b9016a02c411f8e4ea5cb113c46952e3847e4b661fe83aaa5430dc46db4fdd9e5a2dd42fe8a53151639d44498335066e213c7968b751622029c566885910b61cdc7ee8b8ca53709541ab8f2d16ea17f4025899313863dbc1428283079244a42ab8335043a135c29a92d8a3eb1d44950514d8ce61f22754c49f07a517662ec8ea8a0f334547b44f8984120912786c46911c514de48585370f493ae606d83b29cab0b2c3fb4df99a3636447c44ce584c20f4a662cd91078247d22ecce5517122e146728b8d012a024c04b85d908923c34839844f2535176672a8b89198a17646fc4cc599ca2e344098cc5170139e6409914c9cab2e146728b8d079a236c46f92e308921ffc6fc8a651a820254049809708e6118c785907316ca3e347b48f7f04362d642058e789bf339146fc4e4990e238ee24c88fa9bf30f3472a8b8119ca2e346fc8eb920f239226fccb6d1caa2e043a88ce5171a2e245c28cc51bf21ef471d4df999ca2e343b780b7016a22ec4388df89cab2e143a892e51712204c72a52e5879a2e1446d87ff0ea2395672a87789cf302d405888cd1cf20a6a970c01f25c14b8e04a8093012e3c2c2398b6107c241ca970c2071c493e267c48630a5bf0d5c1e452dd8a124b6e35b84e4a5b32c440538acd0226044463652d78eae07dc3bd4f5f893e3842779c46311c53b2637c8da09d8f21bc729c8ed062602921dec451077933966728b849b37366c1e44ce599ca394a739c021020d339604a8093012e3b1c96b8b8919e241cc73983dd07ee102c2068b6116b22d5412a8357044e3392739ce731702239c7968b75012e025404992d7171233c48398ec70ea20f3405a80b309a6118c5b288cd0cce1f0c5b49079254939ce04b809501264b5c5c48cf120e639cc763875111ce02d40598f5f09a2134c779844908c612cc46692870f7a2d645b48ec9252f0f948ac4f5f87ba0fdc5b0929706ae3d7c05252d79d8e3cb45ba80950126025c00386b717024b541ee840107ee102c206907316c22d645aa8357044e4a5c672ced919ca029296ac0b501661344269847f08924b4e77c88ec9d8f1d447968b75016e02d442788591d8e2e045c488b911761ffc3de92a116d147ce1b491f2a5a320243a98e5d0ef6112410d83aaa59f081c12252cd902e24aa965c2a50546081c12452c99052236a963c26d05354b163ff8caea5872c440538dbaa5830b3475252bf803e05da95ec6c111a94aee35f85050c6142061ea908107b14ae634188d10ad61ffc3fa523da47a143a95bc7b716d14ad643092b3891623b2958c2390761)) (q (ReplayFast.packedGroup 6 0x1144641491990c62464738534184620eaa99fc8df11b64cf641f919aa6770b1c00d533984c21f3299bc49500354cd63788e9ca667118422f8080a66311b42358080a65f237c46d846d00c54cb62b889a4a05b0284816532b8ea639744048f0ea6532ae44eb8fa6a64f0afc21f532588764bda944c87310ea0062726ce4d187901be0379288a4a301bc928526d80de49b293ec06f24f949ae037926aa4cf01bc933527980de49e2640c06f1901004e0378012a3af01bc8eb4cdb80de336a8cdc06f23351c06037870080c701bc031517780de45da80ac06f2029426603790989e9301bc7a44dd580de37527d0c06f1f4145560379154884701bc2114df180de37c2826c06f209942160379084a1bb01bc86e504b80de412a7d4c06f1f5141260379048803701bc00d401980de006200ec06f003941660379058951b01bc5464f9d80de3e726d3c06f1b4d3e5e0378f96a02f01bc80b4f7980de3de270cc06f1c31381e0378e069ad701bc6b54d5180de35426fac06f1be938360378e0c9c1301bc7044d3780de34da6fbc06f1bed32760378c9c99a701bc669405580de015202bc06f00ad331e0378cc6810301bc0404c9980de326263dc06f18f5326e0378c9aa6470ba44f04f63888a10fc0e78f62a643187c3108c6ea63f01bc36886cd010133863a98ce0a63b0bec124531b8eca1d9c542531980de466c46e931785fa0ec24eac06f003a27527c3c06f0e361c747c3531380de4c4c390871f00314c5637888fca62701bc390871f00364164542527791f63a841ed51fd80de08fc8fe87990b7a49da988c25517c949ee037927aa61f0bfc17e83b2a61b04041ff8b4ca6171adc7194a8180de007454053098de23b52983c5e7260b1a7c6868695203b067485b45d583ae4072001c0031a0d116e29a85f10aad0b861ef82550ea2089c3be8a5b14ca338c63e891f1a8202943d583c5079234a413f8395073217540de82e1031e24dc22d46db8c86198c29346d780de1b5c36d8080a60723cc980cecd01494bfe366869ca5fb1fec3fa832505994bee037801b0032007451852f98fea1fe43b592f786460b3297ac06f0da61b548cd9014a4c701bc93188da9f0301bc7c04fad80de20e47d68dd4a5e7008c2c582cea5e3059c34c52ef824e0f6a976c37906ee291a85bc1cd216d4bae0b68444a5d34ba45ea4ea38f823a8a974cbd1000e2f6296ac7c111794b0e12580a4a56f075c3a6529b80de22d4459834f0c1e3e5c69b88e4a52f074c06c52958bb604fa948cab918e54a16242835f079549fe0008bc6a48b098c7085243818e05828c9c2a70fc1415e32e8ad69b7b14246de4ef5890a391e50f8ab911e91cae77a8e3281c71adc7198aaf14f233346658aa713da3cf4556873b156220243a984e51c8e1dec44988950a0607e416c85f5060a415c635899d14263cfc4838cd70aee057c07190f108a61cac49f517586be45628b3cbc706be2f128b0c5b10b25456690f88d0a2932ffc5fd8baf16c62f745938e78a26b2fec1138bae966b2cd45d6511d8d3e1a540ce8176a17b01ec37750b781a605da79dc5091e753e8e03780191f452aa65548c1b0d5a30a2857cf6f0a9d419e3a8850909c9321630f82211909185e2d6869f0d2a06742db86ee8b5b176c2d68616a08f386c34f8695033a40a62dd86ee9fbb41d47764f5984c60f4a799c1d51d413cc62578f1e9e5f1c7c796c87b11f13c7e43e88fa9e170cac4414ec380de006c00e8019152d3aa602982a49d47014c1514ea18652176603785d89d372aa44684ad386fa2b4a004c26f001132fe1f28cbe9d1b1874746466791ce199a72dc37d1cb515f63b4857c9663203474d488186ea2cc243fc06f03320202374c87f01462202372c6e500fa1ba24f2c45713c92b4e1378ad29c531d44714400991ce002258ac02d16292c360168b0c9d1b0d648c9466786fa199a740c02d20cd396e47380009c9f00fc857457d8afa4a42725c359248939160558f1e9c7b1d4c9424daf8bd6411a6afc7591d192e260578dae970b01048b34b818ed649fa5bec3f324852de626c902896eb0dc48b0420385ba080a5b6c76521792d5619091489643085488e4acd8412392a550c0d322e9265603789948bb3006c89a43cd92c228fa037cb8500de3a0205bc35f079102d61f58ea881633d541e940a7824e2ba204bc44901b60eb204ac01f04723892049d29f157d01ce1bb88c880df029c2a28073170a01bc6af40718dea23ac55f8a57074901be038806f079a3cb45ba87ff159a2db45c08b7d0bfa024a038c06f170a029c04a809700e202c44438c6481633cb45ba8b8500e22e042fe85d916f2029c27b80b10ab2198468f8f5916a902c65be8f2d16ea2e047b78a8b15423e545c440718bb23ccc5bc406f970a029c0378e450042008c27588c91e160f3403880731c7a02c45668b6d10923694590837a816317645bc83cd00de02dc05a88db0ff62e245be80b110063cc45c04e3d812a01c4166911d1c7939165c280a700e615146afc6530a4933c68e090b2971b235439982e900ee491a1d2c6f50d4e1cba053cb8500de17645bc80a70f2a2b34038807316da21243cc83cd171a01bc46f88cd074a3a825c6c5d91a3e2de2049c759170221447968b75012a024c04b8b8d11262a245438a751a1e1f7c758856b0de21bd494a4b6d8bb2) (ReplayFast.packedGroup 6 0x4ef62b185b50c2540ce34a8c778b5e13aca01452b8a563bcc9f9852b1c364f74168847f09ee31dc81993bd283e1bc4a0c9421003a1c149fd93bea8431bc427b93fb0a5150661b894192841508e55c88eea8431db47ae541f9c361a52a0dca97244a29fa9dec2d10a564fcc8198e1b27ba1ef429493bd003940cea0d8c779c364f7427b84a918ee48d400e80191d8614a452c8a41101240cc52d8ce313aa1ef43e180251502507612a8c8ea7e71254295d3f30a552c661b48dc28a57386c9ee8b19277a14aa58cce1b0d3914ae00e8019163214aa9f9cdf127e5502e7ba88e2a7e7027c70d869d28161a54378847f09ee4fcc250849b28364fee3e193faa83711fc27b93d88a3b033c28e541989da23229f9c31d06564fcc45c53bfa17650544778abb15721cec6a18c9516924efa64acc4918a2325462b54179692234aa0acc4b184e305c62f903f23ea3102a09c00718a9502e294852d00422c629f9c5630b6a14b299bc31d06564d145a2c5b511710b465a282d1281e4cda6f4c7bd117216d42934b4585a24fcca07801b063a0c8c195940b0ece1e4429087f71efa4e8434a8b450336065c4718de9132a006c191876704320cac1b9836d0fee1c5c38193f90f6a316c62a8c13180231746278bed187a17f4401941190c63bfaa07c1d7281b073c34c540596925014624540ba8161dac9fb540b813e008c00f93a1280f05dc03e94038aca149a9f9c2d100464fcca0187670f22501ca05801b02e6075c34d8f7d0b0e0b2c29287f70f66221aa05c377064e50261628218a80f12ac256801aa8074fcc1688e1b28061a529fdd0bb27f650044778abb0e761de45a4940598a2200462b540383ae4cdaa00cbb918862f9c9ffd10327fb3b347b553fb9786317c6298c5917e240dc12a8a5b19c6323a9f9c56527e54fe60008c00a7ef0cac19187f6a7eb31745df8c0100122f5a6acc9d71ab14fce011852500fa16bc5a2cb4527bb075c0e7869a968b007c5a242d18aca0b429edd3ef00024ce66028bfb000e2ffa28ec19902ed0b4628e93db27ba028405190f9096505261b987cd26720b441f983d70292015a9f8c5e711714fbe0008c0285a30dcc3e6933907e60864168829aa7db343c88153dd81421474011801f0a4e01f40bb9216a7b74f6c050871b0d2a15fc2f1856527b94fae1ac8d58a7bb008c29387671a1a232432a83731c294f6e01193dd0afe4f6a9f4c7590f4d4f9e9888bb6a7cb246460f53dd8a3a1c549ee53e39a6e238a9f0d34527bf0fac1d553dd81421a5e011801f0d2e05dc03e93db8aca14929dfc77911a24eee9dd8c1c8a3b0ddc65e851d00464efc3de85270b5e4ef29dfd217085e238c23f84f709324efc2f28b8127b34f5462e53d7897622e290ac3ff24294efe9df86950afe008c3288526a7ab313c6238c5b2206368c81a53bf8e2a4efa9e9c6b70c614efe28e93bf00461ecc29285af0f6a1e443b3837701461a6c21d8219092609aa9e8c3b122fa04229e7c25512314f3620293408ab710141d5451d8a3a194c2ad42e198922d2c5c38bc117de2f641ab82e0a78b0954981455b8ab61c549e253cb98b224646265043a0862e829e4c26b0431156e24c80230a56386c29485b50ab61c549e450bb8ea242ea28ec51d0f224f2c90b85210a4610ec217816d01020c041a587cca7971c549e2851ca7932e049e3c6e90bd94f163c8876706ee028c0118f5d0d2a1a642bf843b0a4a08643dd826a8a3b4efc90b842f02da10ec3e2851d01021f1c11793c386960c029e0c8ef1b461de29dfce1b277b1c5434a53bb8d6e30da9dccbdf17d62fa47ca8be4a3b30d5c92550a9a3b23b0424590a8a76f00644ea5225a44a29029dac0810b0e4122975d27b25d54ece0e981cd088d4ec603e807f08f94ebe240848318d54eb611f91d187fa0eca706d1d11c194eae0ef8733037e050a9d4c25310ce1e9a9b5c01b26d53f763ac8fdca74f0d149d2c49b09a1321666f8af10c72321431853a38996133c1fa81f2a05711e481553a1a42e3df434e539f8d9e455446d882f00c6066c0d2939da42e1a747be8642a69302049a29348a73705cc34c5399813e0284441539786ce3b029cac8c906da0dbc0245393918e0eba9c8c1250c994e3e11d83b2a14b056c852538d8e421c7c2ec538b889e4b9459c8426a7130dcc04c538791b6237c23b8062a70b04841fa83d8a70721e447d5381889e2ad29bfc05705354df613183daa6f7098c1ec5379803a150482c53778962048c1ed53758b1e1fd29b9c129093a0f6a9b8c04b20114dbe2498440a17f258485f83daa6db0c7445c536b8032007453f5369824e1932168c34b05a14d9e24e899506d20fac24d8fa307ad4d964c4892ea6c7163c97e5361a32610fa910c555244215629afc87b12014d761b483ed1eb14d6e712810900f609129accd431fb54d5e17a8352a6ab08e41d75059a0b219329a9c4a9120132866508734a6a30c6c1a9534f8b7e4d3c26784cb0346103404082f3088610fc7e281c506f21b240bc534f8b7e0be4040819d22ca110418c837706a620a4167534d8816132c266834b034602029a5c7f90fea085c1664e6590d639929a4c10107594d1e3568688a68b11c42378080a29b1a6434a816d0b0e02026e9d14d1ba5404e2359012a67b386499e88dd11b61b848cd5343885a10a41b2836708a6))) (q (q (ReplayFast.packedGroup 6 0x518e9fb82c30fee1fec2c68886a8c3074c7d1545f88fe124ca1b545d8822134aa1bcc5d189e2efc62a943717d945565f4880317d540ce64e8daf88d64552217c2d111ee1e1481993f7281e008c2178daf03ae0072a2dc68d0fea17ac443545998023c1c5eb545187560ecc1b78108a77b23247f0836f0131480e31d9202885f00842c7842ea06723dc3c882d10b7640cca0785170a3651449de87031bea1ee43d886ef034e06a49f7945788020eca9ded45111ee503c28b903303ae0b4437886a108fe1c54381801d277a46b462e8c1318aa30f404988eea8ab1b2c04054518e2e40caa14d45128522342a29c715003540ce1689033281d51467838bd51e262f4aa27caa71a1e23b462e544b834e06a41d8519f8142467aa21c3ed280551066278c5b187a304c62a93811f5f3ebc7ca5421a68a4eb2a07c2d10c76480c16853e186d24f82a06c2190135501e5fa8c270cce2f2a9f9c35f24954f761f79402a6db17ac00e52f786d2501a742c9c318022efc7428beca53b18ec29651ad86564db247bc2d10c7623da8cfc0a3096540ce01084eb085d336e85d8cda9cbf02840e78f7d0d3d336e6238c5b09ca315247bc2d10b7614ae2b2852c88db1c5400e442f8d3e06740e7817685a30b442958cdb08da1e143c893f71cbe146ca0788f7085e382c04e93f30f62221c3fb84371b6d10be47b93f71956453434c809d058610bc3fb8301114e221a47bd03311ee1fdc21b88c8a0671a6421c8db69cbf14ac236878527ee336c1688e5f03ae382c81987b70a2e2a12819ce5f03ae336c295846d0f0a4fdc8d682d1287a44842f5801d28424fca72fc52b08da1e149fb879119b60b447958cab0d2a503404e8587233a275228ad27b076111b666d851511c611ac236842f233e020228ad1ad2066503c66d929d25ee382c29582d127ba14545208a7f152e397c04e89d4a7bb503c8d791210bd6007432993f2a5ef125466d529da81e336c29582d11e5632ac34c86950136290404e842f235e238c76191ad14fe001c01287bd13a946b624c8cdaa067336c29582d11c364f7495486952066448447b85eb003a14a404e8a850f7a221a890c7f908761a72819c32b18ca026a66dd033235a146c168940f0a561e149fb87910a4644846d7801925f64a742598a7f19b641cc9f987b90cca396a94ed1ad281e14ac819878505a21e4428d85230e2e44869fb847f0d321a54677815502ee1634518807b03364bdc47187f7152e213c94e84b314fe336c839912127d550863d88886a53b33bc02280491a1946b629590330f0a4fdc16891ad03ae36bc00e905d0f6e075ca1051ad8a5640cc3c282d11e56159482e4cef99de006282ed43d20ba1492819d4430a56503c819929d004200642f5856523594a76168852b281e15948d7869d02ee01f403d929d25f946b68d694410a4d510e295832b0bb615948d65413988e3174a098c5aa88301fc97c505d80fe4bf22edc32b20ba4be2295c52b0bb61e149d0943f88722322a1bd41d284b3b348815421803a4fce00c8a84a66f32ac9df86949c1700642f292a88bb7236c70586530a56382c291851b286e50943c882d108fe176c99b84b301363b949f986f118ba23bc55c8d43270330046278c5b18aa4e045eb53f38a560b44a1b942527e64cdea1294412885176e2958e0b0a46146ca1b94250f220b443da85db0966026ca1093371dcb4d141b78ee4a84350949f9d3f30965176ea1294410bb5336e1b483eb19b60eaa2edc2d10a56382c291869527423df42f385db277e05ac9e0c9550101382ea1b852b0f221e1416894211c161ec43dc87b7278250fc38193eea87f1bc4a1284b301463df423f8401287e1124381944911de2aec55c8ecb1a8650eca25944d98a22fbc7b58bc0a897235435b8c1f156a3082a24cc5318be309c60b8c59254e3102a23c3592715511632686611541382ea1b852b05a2510c70594450e064fe43dd942f9846313ca178c5aa88b1ed499bc70327f1382e168852b286e5084a2194250966028c7be93370aca0c7419387910f9a0ff4705943f00ae4d1428c809b06de03dc92d5337a86e5094a1084b301463df4195852b0f224cdca1f93d70e064ef2a1fc3b30a3a1a72a10d437284a14ac168943f0f621ee43db944309361c0c38a8ec326ce5082a21c785278150fea12943f2883126c38a93b6a87f14ac3c282d1278150f62d784eb0a4950de29582d10f0a50daa1dcc3b18722f94a0e8bb6a8734d141d854378e2e4f02a1acc0117ae0d64213543386020202a18cc0318be199c5ec542f982630f49538c54a85b0da471a83d6a8573b346af542997fa200c5ff542798a6200c62c542581423df49ee507d8eb241f488153efa7de5086a0c941f0cce2fd45fe8bf317fe4a9c5fc541f97aa2f245e78bd3254e2f2aa0cc00118094f0646486990d2a035c9df452b85a211fc27b940f0a564e840ba842f11c64efc34a849509321bc438a93c0a7f7218c47a53c1a6d600749e053bf9efa13ac04e452b8a564efc9fd540386d20eba89ad135178d4fee2b286530f894efe9df940f28064fec259870327e54f067618a4114b21d4c40493c0a80f0fac5625403a77e503c9fd84b301460cac18e93bd11714fee295940f2066126c38a8653276d1d063a088b8a7e7028c7be8694a77f4e840e790330e36128400e8019280d) (ReplayFast.packedGroup 6 0x525c5808edea977035c3c88785233a01f43db943d1c0a1e1429388c8a29345245e3540f86d20fc4a0188c9041a2b129bed3b926533b54607941d17611a5e62b86b71875101e1d883ab080e0422293c69d218a3d8206bd20301ad05de1fa904f1bc105261b78a8481af035c0bb85270292238c34b82d129763174627943d0a4a01f46fb8c0108921f3462a869d0d2a43140aa90b70de21c54a5a846d26fa3ac49948bec82ef149c06b814911c61a5c3c2940f0f6a05dca5dc5231a6d503e47186971bee1f3234bc51f1a6d0af6a268ecd281d052634b852702921ed415e80d718ba52ce6008c4f177e2fb443194a79ed640967668c728d2f035c29381490f6a1ecc812879105a21a5c32793f90a4e1e1478d46978d2e1c0c9fc83eb29030da48738ee88d2f149403e943d0d2e1a6c85b8f610c9a0f6c2a194378146099a9d0c8631abe39c447580410626174c0e08faa82930af406b852705a20524a1b94810c9e51043278523268a1f3414c94bd2741524e2fe88031dfd5206a1b943d285e51d63818694a5b3200c44a503da68a4b623a0d03d0e822ff2a38c44901b60ec2a1bc7bb18ba3004a38943682930af406b85270f221e1416894750f9a0fcc4408af521720522a3ac7910f76147c9f093f4a8672ffc3338bd4a677034c02252c180022fe282ecc0317f21adc5fa5025857a02847be90c48fe3524c47547419d622ffa15ec0d70a4e1e443c282d1204a1ed482e852316021fc499d87f728fa0af434c874127f23b94a5d47f1a582149c82e8523204a1ed43c882d10fe251d4a5947f1a18a229ca5981c50fe213449a2865508214b06293878520ba2c0429180d7204a1ed43c882d1258250cc9f0800126764beca3e9119013550ce580933b0fee51f415e86990e831d044aa82f1069e1d0c2674741859a0d243a0533b90ea4a24a4042bda94e413415e846ca583149c3c293891191447e384869928ea0714452874ca0bb149c81287b30f0a50f482e87f50ff621cc862933a8fe351d40b387f12865409606b92c1223e149c3c282d10aca1f340bb8523291e193c14c81db119252fc34c86f11802304c61e8c5d18aa2fb42fe8859204a31caa5fc1971ec152f632a8fc48533133414c84cea9773f845424b018b1a2c02a5cc2bd06830d04180540da6765032960d11f01ae149c3c282d10aca1f340bb83f30a46133426583450696020449c81e7242e4b0257ac045008e2bd257ec58d15f952c61b483ed075552be17b847ca23f52c406b85270f0a52bc0bb85230c9e447c378934522ce11243e78b03170630046098c5b187a317462a8bed0bfa2164242902f1dfe513c55d8ab9157a206c8e18ecb13ae3cf44cd89e7084a226c18282b6a23f4d14224869902aa066c23e82f10fee213c6008c5d17da3e9c88f8c72a96f00fc3d64177a87a149482e87f50ff6525c03e801f02ee028444354af81ae52bc29354b583363d82a47c0a1291e52ce38c8698a963035c293878505a252bc3e694ab119152be3dd851f268a4fd2a55c373295552b62c687050d2950363fb8ea1281a221aa50c4250372058aa3bd24b171d0b8e44d82e311253a162158427061e0ada06bc0d70e3a1a6429381cd0142528429085431a19035ea3b94a11d0a149c29085230f0a0b44464871701ad52ae78d837507e62c7206bcc790d32240428e80d71d4221f43e6801b1f46508457a837aa8ef51dc742c2d11d0924e60cd89389d0b1c5c74254a9991e30e2a53c07b02d6026c16654a5a1362dcaa51c4cb099e10247e254a18e2e1a542b2943c84574d94115549f86be2fb2a4ec0cd0089526e1fe83ae82ef05dc99d85eb0d35526660e9485a90a3092a4bc7f5064a1feaa4acbfb18e62f9aa49c85917d640bc5ff522580323b0c00d922526d54b0600d92c0a92308bc10c548f813e221ca3a45278a4e15943e2548d97fe3c1c5ea538986ea4e22a45cc6725c93a164808e850d29522611d83aaa90f2f9c0038beaa90b001c6105479800e30ea742c5e71ef9149e6fb85269b473a1455d4527a406149a63bc4cf09960ffc7b245278a4e31dc8624527a8f2149c16884f728fe51943e0835100fa01fc2d7852927b21a74378903901a6007c94492fd0ff21d3c42582a716aa195402b8da304360a6c1fe91671802316c5f68c5d17ae1214817844f223e1092a41c44f0855368e62e8c01188e2fb43be8da3205d520600d8a84a8ff15943e5547d8ed64cec3fb547582ce05c4a3a8080a8f71a5497f869ca8f3149ca3bc87105a223eaa3ad1390131459e7c6916684cb0f541e9804504ca3e8a9b6c48517c1149e6fb8526a5ff074428e4e5f9802311c6278c5b17da20248178da32061149ea1f8e5f05a2159427b91af0a4e14a462e807d25fe40e485b81d101ae1f2c38a846d26fa4db2a39d36d18b951c62428beca8df300c2428beea87f15949ec540f980631445f7886318e54f668d785270b761a529b6cc0117da12149ec4e5f85a223f49c18f8691ef0d2445c446d803205da217cfc5099d0b4616885bb085e503c27584ed26da397c47b851b08da01ec24a801d1fca1bbc382943ea8db21644318c4c88db11b4040546b88020eb2a34c7b10f7a149a236c16d0d3e1254236536d89da13ac3fd93f718ca10ec34f81d726d950fea1f869ea8cf0b0c3fd54658f6a1f042934e5f83ae397a28ac36b0a29)) (q (ReplayFast.packedGroup 6 0x1d42758cc1048e008416888cb0d3a24e481c4cc18e06091c03a84ed09d60b4434e88c90866232c3308fc50999091e03a84eb048e1a52147c35107e61322123c07509d60084123828f0d3a4314a05429981b650e2147c71700ea13ac34e824709da035c86282d1051e33040109039032e3dd414c87c6998313dc1688075048e13ac86284ed01ae1a740108f752072065c14786f11bd2133466087c127f20faca394de98e0a3252660c7cb06a213241f98e5f18b90a3e011802109d61a7481c807b05a6065c8628f750a2e330437487cd0e2a00741a284c9051e0cb2660c02109d61a7481c8197218a3dd438a8c95803a1fce1a484ce8ac71d4c42992a48a532f2c1138bb28687313c6238c5510020d0a123c24708c6238c123c717048d105693d843e8687313c6238c55082a40c21a0c45f067f0aec1a04247848e504c03a84eb09da035c12386e90d3a05b486282d10a2e14643e687150102007419f93330685144e35b8ef686870aeca6e8300848f01d4275869d218a13b406b852902da0b44123836b0686144c040927b087e0aec17685df00390d0e1b582d109ee1f2c38a801d068e1fcca7c843e848f01d4275869d218a14a40b68c950ac6144c3e080812666008c1238cc1003a0aec1a18300998317ac4aa4c958e0601d4275869d218a13b406b852909ee53e429487cb05a21c5400e83472945177e2ef85eb11712d1699983008fe70aec1928b45010114a60b687910a32020438a801d05760d0c22f830081af43145809497003901d63f980d700ea4c9c29486950d324cdca758cc11efa10d417d80a3287e1e143dc8dfe8a53035c7f280d7264e01d46f5869d086643143f98de90a521c6c00d94c5119208341098f9f298615943e4866b068a102c9bf452981ae4c9c03a8deb0d3a10cc22486f109ee14a4a6290bb1d0651b44758abb15721cec6a19417192914a63f987b10f7a194c2944dff9eba4f226f4c7171bd61bc46ff8de8a64f01d43f980d705a2238c9da933729d60ddc99353b58e2e37ac86293cf276a37a66f592a90de22964a0d92a914fe1e143dc8de8a79f37ac86286f11bfe4ed61bb94f49c174f9c48c4dff8f7e1ec4954876d14b229fc6f4ca331eba1fbe9e78a9880eb1fcc06b82d100ea37a465586950d324534a708cc102e610d417d8dff12021fbc4644dff8b5e51a42c68dff0ed650326ffc5af28d2163404d88870fee1e14a0d4de991b60b4406b94651bd201d438b82d101ae519470593b51bfe035a705c0d70f0a53ec6ffc5af266537a603a87f301ae1ec43de91af0d3a10d43fc88711bd101d606b82d11f9a01d44718dff1956453404d809d058633ec91488869bff1c5c03a82d101ae3f346ff8e0b276b4aa4a0d4ee38ff610f44644e0b8d2611041bc941a9bff01d43f987850f6e3b7c329943c80eb0b4406b8fcd00ea37a63f987b101ae1ef48d792a914821efc51984f71bfe291c1138d0714ca247c52d8d0f013a026c022804727b21bc4862946900fe01f41688a7f1dc623ac463884f07b62a6412a83df04fe0cbc6f447f3a936035c16894e928ca382c3f994e49c17382c16880d7293653a49da946597021a4c7ea53b5a76a1fcea7388c70d261fca9dad4fb0b5e535a705d49b01ae0b447e68e0b28ca16bca734ee3a99a4ed4771936a9f9b0ddc7e64ea582ea2a12705d4fd28fd0756a7d86931faa2c04752844705860b2404081a5150a07547054ea586f210c404d8ea4a9ff53fca6454fd8f221e14a74949b01ae0b44a7e950106ee0b2c7ef8218aa03539ca7fc69329c61102a7ec78529d2526c06b82d129f616bc3498fd529af538ca7d869329ad53ee34e84350ff55396580871729921a4ca728fd586ee3f52a6bc4470586535a0eac1d501b153a606b949b229a0b0c65582d129d210fca76c377150953a6a4d80d708be4532a6cc25f0659526ea6c80d7293637ac86294e906ee0b44a7a94ed09ee53e622494ee9d07312c6298e8318bd526e06b94e906ee0b44a4d54f784c20f4c14b8218a9eb10fc1629452a9e751b447554f190f223daa77cc4f18b63a0c62354ed8f0a53b4a74549ba93653aaa76c07301ad53ae34a86990b5e05b404054e981ae4cdc6f594e7a5522a12a72c8c929c70de454254e181ae4534235c46b11c535a675888531ad1537e62c8bc323b22fc2787c8031e1e2ad2a6ec28906591a5e34b8c20a9b729d43f054d99de6035aa6bc4610101526e22f93269fab0b2c2234dff81ae0b441b58dff293616ec320931f24f63f5428a549b9bfe194ca4d54c58f0a2322a4dc0d71bfe159431f94c5235e4aa4a4d54d586d6117490a549b86d61f2ca4d82311509526ea4d87caa98b1e4470dc5230a290e9e1b5823100360b1412f8347087e0e9c14d4dff81ae0b4470d85bb1bfe381493d87b71b0605d4a624e1b81ae0b4470d85650a524aa4292807d0f224f42a69c6b7183d3a0e7419034a9a33b2c73854cf9e062ad2a04d40900354f461b5845d27a1533643893b4a9972e0404e94c98fea525c44354c58f220dac28f927b0a2a10fc6c1887f057e2a1270dc36b0b5e386c93d8791087e360c28a817510fe0b0c15f93be81af035c32994c4a98f527457454c5a976530e2b28528a8032f9c2429400a5b7312c62f8c59184e31043a892daa98312147688c72a97b2eac76b8bc4a97752ec32980d69dbf) (ReplayFast.packedGroup 6 0x50fe55e8f3d1826315462d8c4f1f2a1c0c61e540d936a1eec1688075281a1e6c119943f19562a14a2ac6990d2a05b42c18080a87f4c7c9e8942ea82f097c2ec540d936a01d411e879a9e1f1a842b58694936b0b44a36945f136a1d3c463931b02ea111c22082a70892315462d8f0f189d2e160ba8cab240a110434f931f27a206a42d886ee936b0b44a2f8075170a05cc3cd8aa5136a0ddc2234b85a81601d416887cd281a090c1bb81f5154a51b4209843f08922e0c5df8c5518b6313c55a88030eb22ab45538fb31e1e3b2c6878337066a0ad429594f311da26745c253f9a7a24fe2a06caa50dd201fc17a82fb046e517c9bf843f02ea0dc429dca850a7609a4196801c8a7714ec04e540b80ea1e6a9fcc5670e9926d655289b504854d261ff934885a30b443da80751e8e4fe29f2c1d327c94fe63b192ef24824edc3cd8173154a32249fc8243092e3f529fcc2fb046e538c22253e5834e036293ac37124e9490643a9240a7a31b1ca2a53cf8c9a047c33a53cb95ae193290cc01d1f464862977c58d10e61fd2168c2d118b91fce24a87f2a36711548d942d18f6a0b4437887150e322efc6278919049609545f683711eba4c6c97784a50031330622a88d4971b2c0c5a38b8318462efc6098c5b189e2f5c61e86b710c62464475824f15762ae455f8a391d96350c52b8af10a56399c803910d0a66204464149e591de23ac18b94a5167e2bec6288c0f183e30e435b8b8d1ccd0b461688c5c923721bc49b42d185a201d448d93cb19821a6434a89e50c854f2e1b5801f02ea32ac07f8f450d9a090428a4cc186d61b3498f927b048218f41d8491b8f660b4448d8cc10c521ed433b8b4717062efc6098c4f17ae30f45f6875907be0d5c12a8f6b123229a45378a710df21bec50f8a0d13924b7c1e280c5091624ec4a98981022a136c03c491b9eba1d943b3891b277f4da47b953a1926e26ac19d4cc18c9e0b424f2d31b0f36090411c8cc110fd0b4616887b513ca4e8462e845d06d60df4209867716062d1c5c18c23177e316c6278c3d17da1adc3ac886304aa3dac48c8a6919661be437d8d1b1a8629d455e8e6711aa440c407847f09164c8c21f8c6b031e0a9c509863924aa1f8a9d0c3eb1e361e1c6bd49e593ca317299bc21d06b6093c4a249e585a21ecc3da867716062d1c5c18c23177e304c62d8c4f17ae30f43ac88630d6e3f045f68493266e29a45378cb31a8629d45068a57157a401c73388d5220623ac27f880f102207044f2806d06060c3c50d8b610fc649545d280790aed4cde6278e7104964e1433a4fc187be0d5c12a8f6b123229a453886f90df6350c4e490071cce0f1440788111f8142f603f90bca4072edc61c8f6b17c93dce3c2864c9e8b1a7c2d8927b12bb360c2228323059d0b461688cab0f661ed434c816d0cb625741b58f4527a12576a3a8ad70e4a19dc326810f18ba2e0c6118bbf1826313c5eb8ba507ca012c075814112ba255c6598d0f2742440a788c3df06ae09545884daf8f0a2322660c58315092b1e0ba8c7485a31b1c365808105a20dac120943927a205d478880cd158e1a7a168c7b50d8e1b2c040834f26660b443a3865b0926517248dcad7123601224dac2fb08851e163b28767008914ae6af8c4e82a300740b9869e80eb01d42dd93cf02a214aa276cf0327d10b463658747136a02020a8c151297613ac276869f00ea13a40ce90b70c9905466fa8150848f306c2fe8c0682a315940a893cf09da01d42dd82d1287a1a7c0ce900b0ddd05469e784ed00ea16ec0a887b7287a1a7c6f8819d1ee505460a887910f0a4f3c27680750b76091c64e86d50d920cfc2b2943d0a4a186ca3384e90dd21a7c2f681730039091e27680750b760b44123808102da06a4220837706f21a7c9df858f2405091e2b293cf00ea16ec03d86ef02a21e1427682d1287a14943e694670dd2091c0b984e900f616ec9998cc1069600742f68b458e92133a0a8c7b1279e13b403a85bb0f6650f429280210d3e067404081511b5e2d120a8c7910a2a49f40a88108968b4f3c03a85bb0f6650f4276869f033a1bbc3c280810f6a0b447ae8b4499b72ecc12a8be0968b0d3c99984cf099607c420844158a2a0dac1778414848f1a7c123920506f24efa565c34f168914b63d887bd0a590bc617887fa89db15949e787190e2a1c5c38184ed159601d434685bb05a214b429287850f220074a648df119b54a765d98be104aa4f9281ccbbd17d609549e54cdb8dde069c0d48cdb28ae40e266dc1a90346459418c84ce959713b403a85bb0f621ef494e44ed89da1c5c03a8cdb266e4fe436486f10d4213dc56586f106863172565c517187a31546098c5d1daa2b2ca7953f99bee336e9e784ed266e01d435084f70e064fe466d8517285d4fe638193371efa01d42dd93cf0dde06a40d182d10fe54f3e31d8074a793319c67053b597ae316c600844f29dd4dfe999844289db4cdc27680750d1a525c7be5337a40601d2123c377057e111a03ac07509d6091c34a532797f24a9c5fa4e839d062f62862d24911f5158ea02856318ad40e63dc93ee9efb1c5438c801c910b17ac4424e83982a30945e08c49187e32fc5d34e5f97ca1adc5f0456398a230546128c490ac630fa6ffd4d3187137ae1b5845d080237a621f8319099533063c88519067f4ccc19f8080848f)))) (q (q (q (ReplayFast.packedGroup 6 0x397466585a505ca064c2e690db24a952ce2e980410382024449d89e90836123ca5585391352137c20e87e2a5a336446a192d0a957174c2708538a93748043f14f0f94ea350c7198f0f1995523e0878142a8ff043c1eb5473a6ce0f52a34c86317f9510607f8642a7db11cc1208c9d1b894b1e1b988c8820f37d408351f1a8da3f0e6398bec99eb2ffc6398bea962715ac3ef4b0194f22af2083c10718b907f636086bf1255041e89f8fc319ea47c4083836907da3d22083d1f11f860fcc7e18bd719ea1d8c0838c0118b607f489f8b131572350c97294590ffe1a847fe8edf1602161ca4793b727ee42e44408b1d04c92c4e7e191f119ea1d8c1da81fd18aa2164083913f11da23ac23f86f111023ee4a558b1329ee2bd27dcc7630b1e3ff47958faf8d3e06748bb4cf59f8607f462a885918b6041c33b8c4f23e21eec7d78fb9047e0da41f683ab0892533c67a4fb99826315442c8c0117062d1c9c09441155a2a9c3928ecb1a1e14aca7988ed23c214d47dc51f183fa3f0c0838c010cce4fb45eb4fc383fa315442c81071802316c5c18b03227e2fb42428c7315762ae455e8ecb1a86275c79e89e728d209bc3dd8c1323e208fc7e187630f361ffc8bb8eff112a05fc2fc832f2376234c499844913620ff49d683391e920404181836d00ae4b1a7e1cc13180221645f68c73157a3cf455c8a751a86316c6278f950eb2200c61e87df0ad63f0ca3a51f19802316c62a8b8316064e045eb945923761f3c3b192e527d650fc2d487ff030e0a9c3fb87fb126616344d191f0a8d32fb40fe8c5510b2041c6008c731576270c24287cd177e095482f83e328c7197c5d24f49847e1d8c7a4879a823304640224cf59e3633d49df545f82020eca2eac5c90ba62a2c7658d5e8abf157c32641fd98ba17544138763020e44fc0fe879b048208e497e858f1e6e2a12a2ec10528b93d6e0b5869883fb041c2ea88270f6a44fc62d8c0103fa00022aac941145215520fecbd718020d642278bbf0ec62b4c7ad89b70cb62e941f29199072e308c06d81fc9eb7276455d842511da0a9c7ad41b5837e06d2a2bc0dd1c9d514e5f7946f194950fe2278359084906d60da81428aab15542ab859f0c05175662e85d5020e1ed4a5993ed87d64dba9f2c59501014dbe1b48f1b0eca1d9c3c394c72725478e509806aa27f1e3403a45d5820e1ed462e8c5b0baa313c5df8bd718022b4c000844f22061c0c55c869913ae0554a1a478387ca05022eacc5d18b61a846279459177e2f5c6008aa715a64fb20ead3331975041e0ea810722ee05b40bf8833106217543ff87830f762c0c5a38b8318aa317462d8bbf10b241a435093d111a23bdc61e8aaf0df63cf48ca913ea0d34ccc78ec69d0fda163c22282d129d91e0e0b687ff18aa317462d8c1310b21e0c999914d0d3a1fb42c6937f1e3a12549db47838d424f444688c3d155e17f48f14107820e07543c18f388a7751b447641078baa07543c68783020e1eec7ae86e918ba517c29d88490b6616fc34a86f1207253cc55d8ecb189e2efc819d41d17d914ee03f845f05f20bcc168843f26fe0ddc0b9853a820f07543c18f5d0baa041c7d7c6f118aa3174627943f1d61041e2ea81d5020e21242d98b8d8b7e1a52083c5d50f9a07543c687ff00fe01ec22f82f905e60b4462a8c5b189e304c5eb8bed06ae2e3408386a10d8a3c4c7d78c3c9f833cf47ca4b8d989e1d6462a885117da316c62e8b8316060e44a178d010d422e3423f910328ea2ae42b58a750fbd2e369bf81730d2a2b5c5c64d018eb221447898ef722b22ab45578aa70c3e18847658f3d1a1e39c42e488ed091a31ba083c643020e10240a684d2971b10fca51864d0cb638522eac1d50f1e1e0c41387b50f6620f441d8da7115a05b49998d0119762e341b58c7512ba175424a945299770dc49b74b8da66605b465d81d7092a2e3498f869d242e00742c94b8d8e062e32680c16d1a020daca2586989a0305b457e86991eba4f4462e8b03168e2e0c62d8c4f177e2f5c5f68c231f8230f265dc4cb099e07b42084b8d8de22e3462e4afda63e1a6248acc070d6e302a349c71b197510e600e84390b121a7a346c877117107560ea903311b50b461bc8d0083ab01d416889150ec61a4c3468afd03aa26d69fb81d7276d1a4e3b1837717020b2c4da85870b1a1fdc11b8081110e05b49fb8fd48d1b3ff48348a8483ab2bf4a64858f0d261a342c38fd503aa53fa834c37902ea2e14655869f28c64fdc2c3858d01024f9400c4ffd8b1e3d1627a87f50bd253224dacb81059608642c687f70652221a48acc5d05a219dca3689b5122a1d3c7a286f129e62aec55c8abd1d9629d479e8b03168e315462d8c4f263614ac48c880301721f7c3f088930b8a165c26f857703fe41a27a2c36b1ff937366e688ec922b26d4168946d082601d433b879b047e3d1437894f315762ae455e8ecb14ea3cf45df8c5518b6313c29591b110061d646b487df0fc2224c66b85c50b2e137c48a4f45936a01d43cd823904820b4462a8c5b189e200c62d9457150a5154a2b8a8506d61a847a2869111a213d4556852f28cb3b2c295545da63e190aa2bc36b02ea3d14655540d8a7a13d24dac2d1136a1eeca069457118e3ff6a368c5518b6313c98d8b85195611fc3508ffd11d950364da87bb05a25034a2bc6f129e6) (ReplayFast.packedGroup 6 0x4704678892b123623b27aac2c305a208bc54246018c02020494b8f5b150925ce2848751257a0884495910f14223b041ae89050a6625cc2e7857a9d4b1bc483489f7187a1be437d8f550b0e3a9434f548b8de2218c787503d80fe08ec1b5903ca8fb4f443a681970d3145ce4618621230207dc0fc80a511d221bc2168425126206148b95363a63e2bf434a858710fe190a978c5ff12554a5e97892898ed64bbc759ceb300353ae610d8eb8a23f008c3b493629d6721d4a3e4cef869a01ec11d8cef0d423af41fe8d4925d60ecc94481089bfb1da42c784f51d6641226a2c07f0d8a3514795911f0a3a1b6a160c23b1d7a37f4117c22f05820c02677c23b069a01ec03f83fd268a4a5c97594b9076633bc0844da38ed60b041b68da2a6eb01342ac528983d61d2494488b8a5d71024961c1f109a54a5e0f58d489bfb010c0238dfca2432a6c35b8a8e970b0de45c29297003141a63b4858f25de49040a8502782da1a7a784c36b25d602026d1d1392922213c96149f780ea180429b927b010207bc6a446018c1e533a29bc465069a0b0c11d8300885337dc0838c470f9619dc62d89f720d2300462d81070a6e227c45687ff177e311c5c18b030f961514445882d202e20ac0bf84291e1230f40008da303b61804a7d8c228c031d4473386b72a024c945538ab11926343c52b8a250e6a36843004f0998022efc0f7866f174a368c5eb844f1e11368e60084711cde134c2678bed07ba11fc6d1902e885305fc6008bbf085253ec81344298de2300462d875117062d1c58185451846448461e86f90df6540499290b30851448637894d6a0d3316c0838bbf188e448429b888b105a405c4159375263e41a29bac1070f96311c5df8c5b26ea05fc3ff875117062d1c58185451846522c61e8e670d6e54049928aad154e2ac46498ecb1a1e295c51294e11b425312a82c1b30e69522e9e89068a6eb05b40bf87ff0ea22e0c5a38b030de22bf4611914d187a1be437d8e672a024c945568c931d965384635514da7a2453229bcdf7020e311c3e5867718b614dc4fbd23f0ca227da890c677247e1bc462788630ea2104c7878a691ed6448291fcc4f10c62e0c58190db11d63b3429549f79846041c6238c5b189e20245df923f180227dc5eb948b1c8127de3788b03168e2e0c6278aa317da218c1f583691e1e29a455c8e7113ee440a91fc6f116062d1c5c18bbf189e308c55188630ea2104c7879121989e2e0c5a38a69157214ac9d491030ba648fa551c8090ea23dac5348d911a8648cc81a94c31c66140c3608aa2a04f198c0004537820e1f2c3288536936b3ea4542876926e914de29b810700ea1f2c89080011802409c4da940d150a53fe0ba8379170a325c2238719059200627d4c76b06ee3ea2a62cc6b0c0201dc39a5121820e195c3e549b597023f342c3933291ef0de45c24537820e1f2c3288c5b020e01d46238751177e1f2c61188f7187a448460094c5136a4c943a895010d6e2e0c5a38b030a8a222ca0687190e2a4edc43a947d150a02e4a778abb15722afc7658d4314ae4704036892f145253fc43691b10a6d53be477902f08fe2fb41f58880936b30f499287512a02151444589b52a0a53bc4368da115763b2c76b80a517da092ca81c36907d60f4aa77cc3d264a1d44a8086b717062c0ca778ab9157e350c52b91c100da28a4a8154ef8ea230f4a8086b717062d1c58188eb11de21bc6788aad15621cec52b94eeaa0b30f435b8b83160611fc4778abb15722afc7658d4314ae47040368a292a0621b476b936717d9540e61e94ff8c021cbaa62c107188e2efc62d8c230f961d4447b8c3d264a4484600950117062d1c58185450de21be437d93f9085201f42c3869f216e157a9fcc6f917062d1c581847f11d233c42428aad17da3b2c1b483eb014a092c1e944298ea210a44378d8d29c110a6635893b083610a2992cd81103e53fa214c99d0f9e324c0bf91c108a61bbc5568aa70d323b2c1c98155298a0adc214512186d6117481394e718ea10fc2c38ea502e60b243b492ef0039409e4ea858d10e62e0489087f9217a4c9464b49d5892a125c9db49b590e6181c29f902691ef18444da8c0113aa1c2438293b710ea23da4eac61129ca4d149fc94d7069e213c4398875276e07ac7378bed204a3b5a4dac61129ca49eca7389d50e121c149db89b505921dac3b482d115093a965c08ea49eab539c7aa8b83168e2c0c427886f18d6324c0bf80810dde44e46558a84aa032074a6194ff98ce399a4ead27b06d653fc6558f2b0d2a2a142c6876b05964904222817313a953fe9e882c319120b442228a850d222e02a7ed31f229950363b4858f281941a60b69068a9f71594a2e54f9a8ba0202a7bc00117f52a0600c8a80a9eb171c3d254ef8e661cbc03b89371446180428585a30ef153b68cd88e2a9d3288c300517b8d8245ea9e0d0172781539e93d836b088210fc0b694d2a9cb20ac03a94cea9c70fac1b4853f0a7a4d9c4408264956f1da455b54e184a621bc05254dd8b521de2a6bc61127f220b44aa53f9810207bc9fc54d385860202a67c82b0b0e1b1c2e054cd808200fc3d554c78b0e170295ec457257932de35d8cb69dbb13dc76e80749f130bbc7c454c5801e093c29c87aaa987142c40e8778a977173c92a50db91d62ae453a8d4315761cec3958ce1206a)) (q (ReplayFast.packedGroup 6 0x20b447588ef205e213c23f8bed22720fcc4408a850ed2163c82443a78316041c6238751113e2aec765873b1dba0e9c27394ff150a14dc30044e78852041c0c58c5b113e2ae46a18c470ea22aec765873b1dba0e9c45584e710e621d49db81d72735139e083818b113e311c3a88abb1d961cec76e83a709ce2a140ba8c9713a922ae350931f11aa20b41a684491ea9227e0c582c711d623bc427847f29fe18067d489b5150a20b480b858f263e48322bdc64f031514de7ea889f02e64a22273c76b0596333c1bb904b0fee163403d87ff29fa337438c821b132a50221d3c58f1bfa05b4368869c83171f3c163810708521f0433b8b03168e2e0c6238c1318b6308c3a8850914da062c5eb84e7157223ac477884f08fe14dc600902f09122fb41d38c3d2a021adc8fa8f07103e2ab48378a3901da18e21d3c3f306a21f041d384d1099607bc0f581f101024f0402b82fb0c120a6c13185d88a6f11fc6118c5b182615ec61e91f50ffe14da2bdc47f29fe1c0c45589b489cf14243a88d911a86337ca6185ff257a0884495892f1422443c2bd8a1f06ba242c29984e68317316c61187c11826062c6008601157223bc817847f17da27dca7783691a72384461e935d0252098402391f50bb21da43ff92ee8c03308c3a887c1182614246c88d1b1a86337c3bc821b0ffe180461e86b711aa18e422480db23a118063818cef0c01062e62d818b157223ac477884f08fe539c4158537a9fe26d20c5c53708260df43e08c130ea214245c18b031b22350ca6187790ffe2b1c55f8a571a8a30f435b88d50e66062c9914d458e064532563c8eb11de213c23f8ac7136933c61108e8495fb0e2431a49f7874e21fa49fc3bd19e121fe1a883fd268a132a1d3c60f29c90b1e08384290f8219dc5a38b83188e304c62d8751058e313c4048863127e308c1d38bd710fe30049da92e50a0e13f45568aaf154e3b2c53c8d0f0a561f7c47685d323c615da43fcc4f12e6218c3a88c1317062d1c5818413291629a455c852b1ce223b42e983130382024449b89a310fd25ce5988c670bfd21fe404920126561f8422b8a7712561cec93043a790c6316c37883a718020ff47878a69157239c44768c73049611fc5f6836907a50e9e4318c5b0de2522c55c88ed08fe23dc81e931f15fa5154a7586950c8605cc542865510fe015c2bf83a6927f313c4318c4718b620245c18b470a1247d46de93d5206a174c0e08a5b1f56338c1898e70858f316c378842912e627dc5eb8e5318020d6449f931f15fa3cac34a81550b0e1634040816702d64edc5428875068e0b1ca6c928908fe1ffc9c5493f98022f5c0838c470ea210a43e08c1317062d1c58186f105aa01ec416834d1a8a01d461e86f90df63564556873b1d9649846fe893f0d7a41ba49fcaa707262ab44db8ab1187a1bec37c82d506b2113c3e78b83168e2c0c378906f1d4a2fb48bf86551f92039c0f0805707ba0e6c49f821b02aa0a6c34f8c9704c609842ec8ad727222a12752c359089e121470b8fa7287e21bc0c180910736268c3ba4d598df22f5c600835917062d1c58186f128b21a8435d869919e2246c0aa8d591571394e37894fd105a0d348348ea493ef25cc37884290f82041c4fb931f1e561a549ec858729f127de21486f112e627dc6008c5b020e311c3a887c118260b5403d882d069a351411d8075187a195402b8e53155a1cec76592611bfa48244279172a4134fe4a27517380fe44e47728a84a0df24ac859893710de513a729ccb723821bec37c8b83168e2c0c48d892b157624dc765886f014a092c12d829b07da2fb24fbc53729f925ce62d8107188e1d4421487c11826308c28489f71ca62f5c4b985ff103e48224b9cb03168e2e0c60083590ea225cc556873b147227bc9308cdf0c42187c110890b125e1b04076914092e730041ac844f0a121d4446a86bf12e61df452d8a651d823504316839a92e72e0c95e8b031256266c4b18359089e14243e78751168e19dc4b98221146a443c4f789d91d0a06ec83781629ca727dc6008c2318b610a43e08c13020e311c5c18b4716061bc4137867706fa175c61e88ab0cee10a4137810716062d1c5c18c470f82304c62d8c2313ee30041be85d7187a1bc47298601a23e18022ebc5090ea2540435b91f5103e45cc48d8aad154e1cec51c8ecb0726175a8b9c5090ea22aec55c873b14723b2c4eb85d799be175c318460180ea4f443004e5393ee316c37884290f8201ec72990bd0d321a547add0b72795394e16a837d180210a43e08c13020e311c61185090ea22e0c5a38b030de209bc33b8cef155a2a9c39d8a391d960e4c9308cdf0bae18c44f786c106ca08aa2ebd1810c3e07dc0fc80a511d2175c9a181bb22e527de6118c5b08521f046098107188e2e0c5a38b030de227dc5eb8c85187a394c455c8ab105a51f480b4e539eb64532642c5090ea21be437d95010d6e47d4729881f155a1cec51c8c849ca71d442ff92bd125624dc437929714d22ae472952978a12364468d8c849eb741a4214834d1d4b117c7aa4e618c7218c40768e6093ef308c62d84290f82304c0838c470de214dc4fb87ff23ea453461e49f786d610a43e08c13020e311c611850918b61d444fb8c3d2a021adc8fa881f1d4a2aec55c873b1472350c66f863911aa086ca384537905a14da48dc6f90df6) (ReplayFast.packedGroup 6 0x1a4c47e887928c147c638b8f090d2623f443c9219234b1c5c0e981cf0d3e45fe2af93caa2e707bc3a6508f88121342838c6990a3a190a06bc7690b1e035a830c76b0fee3f0e10a88c89e3b01eca2e4f098e2e23e208dc11b00892b862248463072e0d64602407580ea31722b3ccb31e7a21740528307112914ae42e888d234a31aa1a1c0e51619062e36788df11b611a48cd85bd0b66041ea3d864280eb041c6239061020e062c3e285450f8e09bc784917f18aa2f5c5d28567189e01d41a1908f187a313c4008859168e2c0c13786a10d9e327461182d501d647c437c8ae10c3e188478e8abb0e763b2c66e852b044241c429c4f1d993a0bcc17c88d911da11fc8f194a307e6110c7e14343820e062c3e28663031631542b38c4f100221647848bd7020e1f1c137867718463c741a189191d3a35a42858abb15722af4183873b14ea3cf45988e3d11260ce42e29255143226c278ed0610de2322e3648fa080eb062c62a8567189e45fc5d28f0917ae418408387c50a8a1f1c13780751e3a30f4645908fa2e630f44008b83168e2c0c90489191d3a35a455d83070e7628e459892d70672423c4d65209987a200442c8b83168e2c0c37886950ad638f453b8a7914ea1cec51c8ecb157a2a2466e8b31077223b444982210626423c5c44c8b989e2d1c581826f0d421b3c3698c9d184634dc16a834b01d6322c8f8c80112323a746b48abb060e0ce439d8a3913564b5c8878e389917313c40088590ea22e0c58186f90df62b84645877b14b6329c6878ce314e623b429583b926420c4ca594c8b8c3e313c42c8b471606086c11083011e7e0a9c4ff8ccd0a72519453b4ae1989e200442c875117062d1c5818c8b0c66140c51a8d0f19c63b04476852b07720d6c1ae8ae09e3b313c40088590ea22d1c58186c90cc6308c4728d3708c6182c2e08c010ad60d6471e8a7714f229d439d89ef226e2af45448cdd0c42478447588ed112608844838b888acf062c62a917f174a3c245eb9061020e1f148f88c3d0ace31ec36a806f1e3a45ce3288c229e3b05fc3ff88590ea22e0c5a38f1d180245cc30f86211bf2296c68788eb0de23cac9044df98ea237e2904cb83168e2c0c37886f90df61a5434c858d02ce05ac9db8a85060607d4636517386b2430c8458ec1151228d444987271c713c760b68f1c9eab326c46f4567a0c201d42b386cf0c863bcc9f1858728f537e666e8b0d0ef1159e6fc807520c2041c0c587c522e634dc2b394c69bf345fc5d28c2300ea062c62a88590ea23c245eb9061020e1f143e386d3193a1b549068f551a6e0d2c0868c01045e0d643508b83168e50349048a8517da02e41f08c7315762ae44db89f71bf21ea4586520da2fe2e9461180750316315442c8f0917ae418408387c50f8e1a843698c9d0daa043469b834b1eaa08bc600920d17da4826a069209150948361ac80eb07c231cc55d8a39136e48ea904c375024e157c34780d8a3e3320483051e3993a0d2c26551d18642083c1364f5588c632741a58f550ed23ff2861d08b218545fe083818b0cbe1f128b9c8e320c144e60ba809ca0df0bec17b829aa00731ec4714f09a0c2041c0c587c718aa1d4442c906f08e60ff486d88e31e12313c7d291731af652c41d58c0117da149c8bf8c729e130ff489c847311c61ffc1fe821b04621dec52d8d0f08e6238c41b8c7b106a400c7848b191f873f0c600506f8316315442c9061020e1f143e3840300a611cc837914d11c6313c7d2917322fa52c41d58c010a4e47c48bfc56b157229d471e51738ffe1d4410d823b0ef6020452d85b31a1e53cc3788694a29b0ff423986d3193a08ec1a589b527c20eac1b6826d064e132a89cc47307560ecc1b6900388e6238c41a8c7b106e3c2407d947b0b1e28ba784c16d20063c2286dc3fd08e61b3c64e86d504765142837d2f524c54186083818b282540f655594fc81630da40584f799102139ca0d4a9d953a0a6a10cc2cb04313d6e0cf81a107593b9606080f0827f22e409f87f88317062c62e4edd8a4e3d6c34c4ebf810208ec9f04ea5925639fe88793971209398e1bb84449ca7122447a41cb83ae072a6fec3570ea2089c1ef8f6b1bbf27dc5344da3864611026acc3591d8135163678e192592236c6b58f7903364e7269cca7314b533be420847511c9339600e8e7e958f4ccc24a84ce93ef36441e09061143d275600f8108936b0ff411d829a91573afc1bc88c8913f266c900460186b2088494b8e63143d0b0623f848505822fb20c5cdf7031515ee1f9853789ce10a64408af4874f2fe41ac8bce869b02bc0558738858f280ca5542c19a6e0fcc6ef418b820e19dc163818b188e48fc62d42b795ce2d9c607886311d6436ca15418b874e30042bd8c3d08521f0460982c718b6041c623875114da2e0c5a38b03031618a43e78677058214dc55d8ab90e763b2c6a189d7069a3b7493083bd238224cc48989a3056e2f5c3219441020a51ec6fe85870102405c6d18a84856f25a41ac93eb287e27bc06481630c4e022c00782b68a6f30f43e08c130ea229b45c18b47160623bc817847f17da0fcc440834d14a229a4139893f155a1cec2738a850b1e1a7449c8edd1bf9139e1b98ce4869b36446a19261127d0b0660086a1263e1b34368882d069a01d42738abb15723b2c6a18dfd28b208ec77282c089cf))) (q (q (ReplayFast.packedGroup 6 0x9bc62487510162315c8f88c5f10b22d2c5838c0306fa0a2432c8bef187e0d7c8e3451da3e2034c05893390a3a311460e8c4b10b240cc3e18c0d22a6310c9538e02a2a7034c81987c3181a10140588c4523e2312c144865917ce525461b93bb1c2e2af455f85fd08923cf452b889b22a61ce28f8c0d3016240cc8d2c7c321cb23f42af88f9234a3cbc19592188a3b02c406990330f861474a02865921a751240039485182247d461d451d81a640cc20287c304de02c499c86770cb21984144851d000e4b6c61385d78a12305a28ec75106fa316457f8b4316fe3084608869717d630ec5d185091c5212141af95010bae3a9440f88ef0892114c55d8abf190a24ac51c89c314ae443c31c873304b204bc1e5428981a63f843e180b106d223243b4941b26d2049c56b854319da1a7c05082890a3a510a819c0b11e1f1f2432e80d29dbb161c363869487770eec4684eb991fa23e443d932a938f0064904491b8436036ca0140b181a6194c069865901a61ec40588dc91236312c3de8c17184e30143df8bc31882271c5ed8359197e439248dc0d30ca6034c32c891b01a6300c0588dc90f7e00044e3c0d30f6202c43df87bd138d246e069865301a6196448d4d9d8a123742642c50915460d547608a5b146a337c75c8634954714241d683ab01b6086c6ce491b9546246a132c36926ce0992412c3f110492a8e06987b1016237243df87bd138e00045718b63175e2fd45938bf920ba2f1c89a8bf313cb4c943a895010a12321494b8cdf1ece29b45288a6915721cec461873329c223bc7b68cbf036639124e3c4011fc220944e38ad70d3e1a540ce90bd202e091488f92fd0092033c9c949c79fc2411c3269445156e407434c949d0b0e42f437781a91699246e06987b1016237243df87bd111630345fd8c37277600040698bb917f62ddc59d84012286012c4128be7090a0d7c12a83e320be27044e289c71386350c4eb8d631416257c52b8abb08420a1422d93ab27420c2ca4a48259fc20da4a0788c915d21da4a4e40b18162194c06940b1a5de47c406987b121761efc3de891b1806317c62890d3184a305462485091782317c0588bef1ba22092058cc49182a309462f866107ee0004774821b19be296c6878ce30161246e06987b125de47c43df8f0f13ca2bdc59d8c4b16ee310c5fd8bb9186e4eec819940100020fdc1b48aa31cce235422483ad01b6203c7338811238224ac48d8abb14723b2c31991b1221d246e48d8e9c95472ab45538ecb1a1e02c60588e7093cb034c3d887bf23e24bbc3de8f0f13ca2ec45738b2b16ce303c60b8c0b17e620247338aa300022ab45ef90e10e761984774821b19c1279606987b10f7e47c497787bd1e1e42ec2848edd0a12222c9b18bfd15f62cfc5bd8bbb187200049929501080219848a88dd117d23ba410d8cdf14b6298c6538d0f14ae2abc48d89e49ba3012c24283e31ba14d8e284880910c640d46de8a5b14c6329c02085350a66338c5398a0d155e39c466587e11cce19840ff8bb715e62fe49b18b9c9dbb034c3d891f10f7e1ef4602903f206e31045318ca70d6e34c4557863911ae036c224844f17b610045a683ad00f642f476e4f0f97ea307c60e8bb3184e3c2400084011e1e29a455c8f6b1ce22f84058c24b01614d8e8948e7f0b2f165c5118602a6bb0084095531b97f6422c5e852ef8cb2034a906d36d17e941be6078863182d40ce85a8c4a9e13307c4318c2685eb0bd417d84ce95571b3c7d0455f91f2157c47e412587be2f5a069c075241a3c240928aab01a61eec819864f272e4e6498388831e163a8418f906ea06750bc47c900b0abf4c1c78540d3a41a31540928c4f1556316c4018f0900ea1f345df9397260e157c069931b203a15ac81d8a7714f23b2c55793811e3640ca80ec695203a1a7a555cdf51e110c0611e8300824b3c246fa8f09241a01d455592ef0f9a21f443d913f02494bbe03a8aab10f621f49db84a31e1201d489f93630f76402c9ce4aab9e1201d455592ee9e13483478487c526ba01d2784cf0900e90d0e0768342a7b3128425193b6a7ab211411b879a8b27179c2c94d6d9ada238a9e7c23f28854f062578900a49f066c040517f8b4a5372838c75117a13a6611d94b081a7034c74c869f0b621a62837c075227e41c4366931f0da21eec83793c111923d8434f859322fe008492753c18eca389c2c99304a0df19541f9805703e641bc26453078bd24c1a9dacf2b0fcf42f47d741258ec650342af88c91f46073409280450d3e082c3f3879aa73b4e7490c90bd0d2a1a640e6917ea73b48647d78543279d3ebe2c78f2b1f5e447a9b1d363273708f4895539791f201d291fc56b20753f0e3b1923e9e930ff47a44aab8ec6028c2c68aab0ffa3f0c166503b8eb240ea977cfc725de4694250855f24312aae2c68aaaa717127c480535d91fa0cac8d2855f198e4c1c7d152278032006c9138a40a6870ff411883b2a65712842518ec2a5eb0d2c26452ef894246947d1521184aa1d6454a9210a5af12b447b8098a5331a643a681c5032e11b291fc7f7159a1e6a81ec58d207948ee1af844f25313a963a886b711aa2ab439d94c3154e0e4c51c850919be47d43188639103e230c30f8427084a060c0fc8ea4a41b47c403a52098036007452051f18e2e48248f84dff9bfe3142904cf090abe) (ReplayFast.packedGroup 6 0x232466890bd0416090a6aad1671aaa49fc62f8bef17823144a298cb51ed549fe8b3927f283200045b18bf5164e2fe482e8b9517fa2fcca348bdd175e03ac3ac825516223b5c5348d1b1a862a5431c90070a0a3a0296dd2ef0abf23e42af88fd1e5e21f496d4fd18f2a3f4427a532ba47608fc987c2a505420d141365043980e308460f949317c110a698786b700ae5124a0f946d2852113c1ac8aad155e2a9c70b8a39136e3cf468793b9208603ac1cd8639043613dc33388ed05421e6423f82610eca10a2993c2b31ca14c3e5ff8bfd254e2fca75ecebd238d49e611f94b0a47708e493c51498b761e52897c32b111135566aa8eb98ec6209c3ca8797287a44ba72fc7ff112538b63b188270f2a1e5ca1e824104724bf26aac763104e1e543cb943d047a08cc97e4b3584723342594d497159a1fea069c65901a52b961f888cc8e970f94572469786a20a8c1528207263a092426982fd0e95034e069930f0d2e3ae42af4b2593663b6234bc0d311fa11fc6f0930f252e0f74200840b081a45245928b290d2e4eec35b8e5f10262f3c91d8bb6965345248b38d5516522ab44db89c3166a417c12a8bab171e113c7164b25983a2f2c6108b2517654c3e06992ef91f223f4349887925b7197490c81cf03a64f2c34f5209987e30dca3c8c40a1b7100420593da9d074b7445f8dc09aab459c5ea8beb1746523422783e101d6465a069d209252e0f7420583f7081a034c61f8c3717f231045e78bb717ca4f9c56484851aaa417a069d16701a6197474186b721b54a5e05888cca41302c450051f1819e066408451c786aa230c65883aca34b31245f78bc1182a36745d34f0f8ea23c3a8a9cc37183631045e78bb7187237f45f24f0b837e3c2c37741bf8b7e06fa785c1a90346134a0dfc5b71179034e0008bf48163034c0588423037e37d405841bf8162322c0698f0b0f7e46940df4f0f8a123f02785cf0f0f9206fc05880d311fa23e46f8914b1f02128c78585e70d2a327446c82f91196134c33981f29e1f37dc05841bf816237d40588c8b1e1e02c406981bf0f86434c465866100ae32743698df11a6e0d2c17e91e305364536269919f039226520dfc0d30cba06fa8a2cdf11f0245120dfc0d31e1e06fc86986a10cc2436a872cbdb182e2f0c65f8ba89e1f034c32c80d31e1e02c43308fa11ef3327436a86d307f634dc1a591e309a612740f94f0f9ef2222c78750df91162fec5e8866718953de60df80d321be1f0c3df8c21188a2f543a88c110a12034c05890f301d63e8435091411476329c7bc8778a1bf06fc06990df0f7a409286fc0d30cc206fc05886591f421a8486dcf9329ed3f068ea86309f271d44000927f17ea2ebc5f9913517f22e542848cbf11863d9a7bcc7ff1be106fe05880d3037e053e2028df11b4a436c8a68c9d029e4c3a657cc17184e4a9462041bf81a602c406ac1bf1be210048a584731b4a32746e982fd261e03541d541bfa056327499f40d581a20422058c0b101a603543db90e5037d23861ef83e5172506fe069865301a603543dc81bf016250c4069865911c206fc8b380d301aa1ee43db913f01624fbca0c800124fe4094a03876310b22ebc5ee8bf317f241741ef82550bfa19841dd8b950ffe32bc58848e1837e034c06a87b90f6e02c432c927f11c2396c9f78763276a23241b9837514612386a248763276a238206ac0d30ca6035267accb51949035605880d301aa197487240d581a619647bc80d319ea1f0c058856301aa437a7bcd2ef0162034c67a87c30ac63de47c945639f82512434b8563000e4eea88fcaa711ad437e06990d38d321a5456b94449f273cac06987c301623e4c795869511922b5c3b590618c9a4da40225025a86631627bcc0d30d423de432c81bf0162034c7e087c327b53f06a0294490ac623448698aaf188a303461b8fc118853de667a8f7925de035280ec32704d93ee662b885918bd035606987c3037e02c485e88cb01aa340488f876b283619847dc858d15ae16c49c880811eca48940d4834509a53ee6330901d0d3e19340ce8fc51c4e11f48cf84cc81ab198402b8d01223e23247dc941b25fa03549e54fb9842a082c83082110ff6179c14d831f110d3e4e1b9837528353de60698cf50cb2034c1fd87c3016242f4680911f1ef2127424d92190b1a407497c85e90c9934062df884c99eb02c40df93db01a602c448ac66d0f910af63b38f92837f034c32981be851351b44288c52837f06fc058855f01a61964144876322a606fc06993b5119219849ca93bd1c2a34320dfc0d305121ee47dc81bf18be454c15e41bf9f72034c14487b90f6e02c48a981bf0cb251220dfc65928da33d40df8ae716ce301c5f98c0f122a2f7c401835f1a0106fea368cf5037e4c9c401946d21be4a9c5f290252875437e5f082471dfd06fe67a8bfd167e2eec6ff8c3917d2385c86f848506be31cc12a845315762af455f89c31d963cf452b83cb20be1eb444d8ed50e7206fc1f18535066a391267acc4d177a2fac9fe8cf4a2a7034c14490338f723f0e1f8936e9a3334643d24fb981a60a2489f80b10a3a1d8c7dc93bd119219849ca8e150c9902561b68094960f1d8c3cd8ffd048208e497e858d160e3cdc04d4b07910e3f0a28ec7631e350a2605880d323e2147462f8c2520661f0c14486590ac50a2606987c3182a)) (q (ReplayFast.packedGroup 6 0x32bc2b1944929e61ee40398abb0cc2191c32289b700ae4c3c10d823d1fa252fca62837902ea00646d180d908c20432a5fcbd917de0d5ca5f4fd19efa12547be8fd1068a1464151933301020c840b68442a98b00945478a4d254e2962a5fcbd917de2e9ca5dc3e11db132be7c187190e2a1bc432e91e3072243f468f8c89a412489424a82c929fe506c3b4858f19121ff43ff884f29761adc77b8c5918961d4465754bb9892315c60a948b8ea24a92a15c7190e2a3df49b58ec327aa339401291210a4a17f442c942a9e17102c32e91e315ea434ca458d1f0ac60d443df8f0aa96b01cc85e88f702a204ac82b864d0d3e01240b684f109d21bbc2df879482a3028404f81730132054416785b126fd522e8f18af50816197486990bd21fa198468f80571ffa1efca454ffda08e2bd48698d011ffa506ca59d4ff02ea125c24a8c9724313ff62788ffca8b71bbc0b6869f20ae163c02251e3881637c42318f8b0cc232748f1834b28b52bd62498af506e20fdc87394331eba084c133831b0642111c7e284d09d5723647c54af587ee01840948493110250cc1b890e71d56129427385d915ea16242a0869f0d2a05b47bc86ef0b6e16ec2df85ed156e1ba41a887bf11790d1e1a38263054538b63d8865d1c59458e8b18c48a947000497d50199b964eea039c76700e5368e6d1844489e71da42c78f7d10ea4062278c4f309e2523a985d30b18ce40d2a4cc357197d5256461874a93cb089c4f242e1984a312460a850905c1524e4048bd2a92304a47d153bb91aa234c6ff88092775523ea22869ea91b2f9c5f28bdf20a647d287ec37721f9522e124930e9d570fec2528eaaa90f2e5c5d08e2b173d521607581449c0b1d8ca148827287a4904771869f0d3a3df47024d99a31e366489187510bfa461476a8cdf05c60c1c35c82711fd94cae3dc84052655520e61b8c3b181642b461c547d99da26546b25329980a309c6208bdb06b2439281cd039289a1adc99451618d3e458434c54799efa1db2a38c47f220551a6a47864ca7b74f6c6134eab8e2a1c6432385d91d553d666139465183d12961b884a51eb15196a128d5e9b1b310c6c68d5ea8a32f9c5f4880117d54f6e85d8c4b1882316460b93db18a5376e0908dda808f011402383d69dbf1d8c76f94510d39518626884cb28bb06840f9545b89a6125c7b24ed19da223b28cbd19711a947568ea8e38a8ab4d3446c5453a3b22fbaa28c16d22ed3d4e51c89ef0c620d8c1b08f52a29b10d434e914d1191513e2c78edf1ffa525ca2d9046a8871d8c4188587292e532476f945b0afa1a7c0ba94caa8831ee420291fca4fb0dac93d927d075a09040808080a40b4814167543386e20f4aa15c7950ffe0eeaa14c7b1029d503e25688fca81b1ae496bc1e10e653aae1b88eaa8e3b12b40b98fd5013e1c7496b93d98b1e0542680d0bd1a014e0e47788eb08fe213c7d45169a90e2fba83fd499184d3e1e1af907e829308fc3dd8799247647f428b81488d2745a43498f8727b24e0a8b4c8fd0d264f620a7c76322d103566fa814f01a93af668d8d431d7a287a777ceef1da950262579382a7f3099c11f8e34a6f70fe49bd4f75989620bc629469788161a5a52ec8bb14ba22d278fc4a11e3d3b1634e8ec51ee94f3600c801d27994f6e42892daa7ab006400e801b14994f3600d8a9aa797214460f437b8042008c1bd53bd869608f475453a194f226a29cfc51f010136563068d94a6ef03b435c8632a68f205c1148cdc925b21ac4965273a37649ca7bcc6c91ef1029e00f80a691b323647f24fad8f663eb2986c47126194a3e30e934681970d74065428991160a2286ec37526ed119e233928ea1374e7c86e4e0fa0563e5c99f4e0d9c1a383c69b4275a13609d2923d09b248d3f5e4638fd69fa31d947e84b8582ea2e12588c3e516212b4e4738ad2814f0dd4053426587d609928f1d26d23c54d3e05693a0a30300b48c04de9892a37a24aec36b12b9489600e922491b323649a7531980fe4c62986c07b261947fe1b591fe80130df400442578eba095a913c01d244d37ae24a8dea959701fc565441580fe10529d4c75927514c1638b9304881f0d6420740cb8c42032a866d0dd21992b763898adc936b0d2c4da53378eba4cda9dac84112a94e9e1ac9482a73b0db49e6539787e64e9a947c369251d412e3b5904aa6df1d9c9ea536d8b3252ea58cc3eb16314d561b69354a5e7028c97952558b324952941c641250510ce21994b4a6d30714a5f52ed86d64bb2898c4eb226149b617f926ca6c70d6435b921f1e0d3aa62048ea8a5df468c287527f905e457a12bc85d04ae1e9a843c85b18d51806433825b27d1157e05e8e8481a7034c7c0855e800b21643a892a5102a205c28488ed000a2aec55c873b1ede337c74890870c01415e82b864ca29b13cc3b64fa18b66211a645cabb1472471a2afc0d30162322c67f855f1f42034a2afc0d31bea198406980b10abe3a9c06a455f8d42157c93f80d30162459c8a691530cba437ea0392ef1f26437a977cc4517aa2e8c6088cbf177943968728c4aa29b32746f882f905fa1b4c69b840b23c6453414e52db90024a9294bc8bd0bc2184a2afc55f24ff37dc0694daf872e35644d940d38cb2034a105c1271b5d034e94b83f701a64b6c206840b08020f74058865d1aaa4fbc3b193b521a6) (ReplayFast.packedGroup 6 0x2af433089b71e7a015c9958151027e086c1509417261d0546a368c1b184a410c5fa413fa2ce52fca0f93b908522fe45ce844f016504366fa80050006034c38c871507ee347c05393ef04ca024e3b28f1a800b19747c0800301a61c6438a8151012600147c18661021a10047f08a010c8a0b8409f88c706de026c2c78ab7292e16f4296413f9af204fc56242e185c24f3209fc8750692026c07d9017209e04fc19184d085c34bec9ea923526d62a049098d9d138d06966128c5f234a300a086c00120ba3e4c5fd40059f02024c0a8800301a61c6438a86f120fe489490490db000a3f8433081a511920b843a78ac501b610bc35b810d11aa234499c845308a2144c62c88131895144e35b87f122d23e1c55d8abf0c3e28e47658a571b2618e4a6694a50b4e324c49589ff221e09644f387ab10da3d2c29c442f98be2f045f78c491f7251bc9e241a5918e0dbc0d2941a85c30d141378fe106fa48243788d791192506c3a782e10d6e043446a88d108921ffc1d683ab01f608ec82780810992161c19592f885c3317c6018b4b17de312462b8c151f7251bc3f88f87254a4c0c55d881704b21cec8c09162800b024c7c081510006034c378800525d22f6a002d20920fe001435b810d1e0e4ce2086caa71562343c52b87f10b95001662f8c031892315c60a946f0009024e00180931f0638b43d88eb881271d8c46481511f02000c06987190e2a1bc4170809308023f841b7810d227e2c1c8bb878f08e20ecc0d3947b0b1e026c2598b2c821b000c06986f11f0205443b188c905c2024c330836f1fc2100438a8645021a026c2c78ab7299214643c9934507664a0ca3d410d8ec61c540864093a832501ca18902500024b043f886b701262fca170cf8106aa1d8c00180d30de2102c3dc866100ae4cac170834505460a9412583210652086c3fb87ff085e1474293844f17962f3c5ed915b0a25149e6028bff20ba35da28ec8d3155a2a9c4db8d0f0fe2309c5d48bdb09e303ac1cd442f98be2f645f78ba71f7251bc1f08ed085c31c6438a84b31efa006c00c8b1c82a33e0400180d30e321c541fb815105c23e0c330882508624bec8398359085d10c61a4849b28c110be9ea8ce5279a2a049099073197e271a170d2250936220485c941b1af21da40d2c58f289e3404293807d00f621320a8c3f70006034c38c87150a3a1d8c464911906e60544170913f2946026c24d858f156e192c0d242e182a21d8c464837322323e0428e856f07ee000c069871521da191ca1e94c9106250ac24d81a587b20c8419487fc82a31d8c464837322323e042b7800301a61c543dc864716fa04364438ff12855000e32e800302a20694086836b08ba10046f588c916a251e2086caf5021a32bc00181510de210e43308719034a22ac38a841305c21fbc13484f11efa12541a4842f065a29742188f65158e16fc5304431892a1a3c21888cb09951a3e8a688cb1bd110be24a884f064a1a3c224842f08851fbe1bb801b119212541a482c504260cb421f884f08921a3ea0a901911d5069657a810d195e000c0a886f10872198438c871500e61ec451688cd0c8e06942788f7d0eca12541a490ed21d622ec28c8325158e3f149bf41a586f205d400c80d91b4606945ae44f194fe28cc3f78a5888735124a798abb157a2afc7658f3d14ae50eca2693b920724a72219cafb167e2dec4d2421795ee2cec5bb89a482a31a3c6578af521a642f43508003021a104c3308849115605441bb88c9041a085c7f382e1086611fc24b812b0c9a14bc7ac9153282a519457d8b3f16f6310c5e98bbb13ca303a219c41305c210fc2238449288a14bc2198c1f1e12336c60e88091fad10ce85d9415277652345568ecb0f56357c12a8bba82a3198427984f11192054424b84950871054627981511eca04ac82b864d0d3e15042198c949093198486987b1119a52d425d8497092a06fc90c86ef1bca409a347ccaf15ea434c85e8003021a158c039868f10921d94279817511ee1a7c24a85b1059e4ccc168484980e623241b582430f2e44fc64f468f8b7e2122279c049008a1932001c65d195e043457a868f191236342798e0521fa198454d8a33149a290454c8a43151e09541f1850900963f9c10d80029c0b1c6438a94ff092a0062547ca9b146629345208a99151e290ca4c8a469b1b52cc87e8d8d0b0e20aca47906900913226657868f20fe381437887150e3243f46444e058d1e32bc87e8ffc8d1f32bc57a8db700e61d8c702944306f236343478f0b092a232ca154f0b95ea32bc0398e05288636dc1bc8d8d0d1e04344658f0a8d1f2bd465780731c0a510c6db83791b1a1c6438a836b06aa0434330868f08fe125491a936b1502007483988e104aa009476fc8591da11a3e57a8caf00e63814a218db706f2363438a93330ec6043459682c90136110c2c7868f1dbd2cb64438b2d09953c2e38a8db706d60de4a21876300e643b4a15943d0592532476f916522ed3636a2d90d2995f197457a8661021a3aac24b8df51f0222ac095849501aa32bc297864d0e2a3df400d93cd246a4dac54089c720e637f452c4caf821a3aac23f8f811eb237dc0868eab08fe37c43ff8df51f024f6ca368d8d1b7a5194607410da3c6043422e8fcb273a19747c18563195e3ff2086d1e308160e4457a865d1e161bc438a87191f06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f5a2d8c76322ee1e6c120823925fa16c404047078ca614b20d9c1b303620f1a2ebcc270bae312a0e9ce0b184502c638d80b10e0e3cb40e94aed85f20bfc267462f84821e5a0e9c0b10e0e402c31784f303a6073c686869f0cae2b5a54cc87d27812a166648e7c8e3702c43838edf1eae3be238bc80f102224ba362c43f14f23a3a349c819246d18be805832b11f1178e0f4908e816302c429685e2880f512c20346179842091c1dd45e395321c5c0588c3d18463b7c60085e318b61adc362871b276e1a4c6869305272204a408f858f150a2fb45d2835f0c2e0af47af46178e2e02c42f186c515323b7c38d93b70d2634340e98fc710e2185c62a81cd0d324c142c386ef034e06a40948c0117da0d7c08f8675174a163c9c88a85187a308c62d86b7188e411c0b8875110264d0c272915917ae18bc22783e1232d1c6e0588aed10f6163464b8c791aaa05ac85e86ef171a4be2349c6c5187a02c461185e318b61adc76f8c0115321c5c9db8693025212c469d8bd7089e0d64681871b174a3c2c075853d232e4e241ee83d49a071a4c54c93b70d8a12c47e388711a051a4e54c93b717da3de43498d038a5e30f40588c230bc6316c35b8d03109e3d627bccedf18020d7c54c93b70d8a30f40588c230bc6316c35b87170e361d8c5d28f0b0a7a4e547afcbd7089e0f8407591969eb331544908c468d8b30f40588c230bc6316c76f8c4f1eb24c142b586c50d263152362c6c525553d6677c80b10bc614fc349942e8bc73e0476f87170bc63d5e98388f88bc72a6438b85e3276d1f9e25488fc8e3b0dac1d6471b8e3a02c408f865f1a1a1c6c3f385429e1702c433a4ef98e2e2a6427985e391fa074c0e785e31a1913ce00c84f283fb46ec0fe92729c4f21747134edf8e2e48a276ecea9040e09b2762c16308553ae607b93ce9d6b0bbc1674e2d847e100c1d54e2784b60292705cc130a12311a638cc1b18e230da702ccd31bff08f40404df5841a09226f8c82f281649fa6f5c4cb09a24ccc9a282ff034211f2123c247184136a6a418c1a9b1b3d9426745e38bc61a7a6bbd26d262d2486409875112413556050858d223934061318f5e816319440584caf84da0a722f1c5e309de4582596d399039e2402555c23924dd1f1e26b850d22de27d2362c803155e29e481d459f94ea39f211bcb7919aa49520c0c5a50b3e1cba0b8c7c701ab01542b440b18ca61a4c38b80b11556035476e86c518f21854657809f253102c632980d518021c5c0588aab195e027c0c0876302e21a84368931f0d9e45dc11b810d18b61e5c28d821b048208f45428bd7177e099c86e8ad907be2fb20b8cf2b0d2a1a642c3816702e202048bb82371509060665781ad0ca6304c62a8c3d0bfa03546008b83168e2c0c38b8aab0f9e311c3a88d010d424c7c36782d518b6204c2728b2d11a20eec2838aa71562213c42d885d0726295c9c58c6b17da2674649873906be1dd422981810855340665780a10e2e1c6c5554caf995e028c6804caf8ca632bc9db4d3d848244aa681c4a31f8d340655587171e5e486238dcf2b0d32150c0e68d0c88d7389c6d4879481ab32bc38b8aab29fa11ac24c845f01aa3f3438d921888d71b3c41b846a995f2aac43e84a11f8d327e49b91c2992b230c2134aab8c9e1c5c3298c13189e30f45558c5b0d2631542fe885110063e545448a75207615ac34a86a107752aae38b8aaa8a9714bc2a5946899130d2c8114b858bde3ad211bc767046e1e5a5aec10307652d2e26694af09a12cb662a8c47137e316a58ec1e91ead2c1e6278c471012316a57ac73b1af91c6e38d887b0b1a40f434f876922712ade4288fb094b3204c73a418b8d9e062c46f91d7241e190a3b6c01b003a220c91a876d11f6347c24c8a5906be28c254cc4a11a7929fe2fe8f2923f6224a52cca81003a484c4419235004a2964a0e88fb04aa0f8c538847f2119293624f83f72101291e66890ed048601fc2924a43a6b62b124f2c75325b523de58087e2909b330c95448499df223aa412c2ed059d1fbe90284468e830b0c41687f68d2f0afc222468f9b462e12325c85310021d4c322c7df160223b2279c01d003613ca2e5cbd106ae2f9a2b1cc27182e2f6c5e18ba90e96312a296c6590009149e18c843e8a3b3b34a0e451384aa3b42168cda305a20ddc04d446d84aa3b7a21cc7bf0d2e19c402b442f9fb223ba214c2fd04910ade0cf84d284cb1d8c16191770ff5069608687950b6602020a8c8190bf20eea09fcc5329be2f6a059c357016504363cc82fd0f29035606a817311ee3f5404c40d5813e02849ec40d384820ec2002c0030e2e48a406940038cba001400180d30de219dc06a8df71f061984086813f034a505494e81511bfe1adc705415182a25234a4382b71c5614245fe8dd117750546a008bfa827f03546fb810d0cc23e0c00180d30e321c541fb80a70862191c2ec8f7d27aa006c7618ce5279a4dac54089c728fa0f5c6818a2b148e00e489089e4821b03543308f831bee000c2b787b1145a23341ee8d5481ab001400180d30e3204342b18df101aa452c330904f027e459c0a886a1193a49b417c84d30816437c8a9415191be11d47d08ec4827f19848a587190e2a33fc32387c916fa3de47be846d228a1a72086c003000a034c38c87150de237d4a24810d08721d0420587b91576) (q (ReplayFast.packedGroup 6 0x305a7d1cc4b186e1bd46154e87a28e1ab47434f75892e10fa7b9c49700353b665f186a317c9026e0f592b70999026604c809a813b0ff482a93451fa1026e04e809b0035373e9998497099d3456075822707be0d5c76c8d151b9d3d8e3a8876f186a1a8c30e86290bae3f02796c661175237b45f8835f188218a40018c350c3a1a8c7968bdb0cba28b460b8f0f18953cb6351861d06be0f848ea801d1c961d443ac821b1eea317a761cc230d5a30c2380c7010c9938fe62d884918b9375626684d1127252ba176c2ed06a5374e1f790e69b5b0c5c923470d8e1a23fa6b8c61d22b12436110800b15f20e540c7890c9a7f1a9c45f8d43143a23443ea868299cb1c8438f801a820f4c7c0834ca3807a00fc96f8b22862f23ac18b88ee991b10246b84b05933a241c0af8e8495bb17f435383ba95372b7478f801b0e223cb254bc4991d552a3e48a8a0095031d8c41788db0f2a16ec6ea4a4391be1b7c80a4a41a7963082519c509172d0bce1f883ac819f11a446f80cf05e6101e367852c819f11a446e88df0b7e28c41b5801f080e405404091ff019e4c62203c07b034e3232179c46911ba237c2df8a3106d63d8c1798f9d0102101c0d382091919112e68789ed089509f63518ed504fa318a518c36b08d2237446f8cf700c621140ce944b0472257248ac40119d611cc6d28a331462383448a4a3388e633ac2008dd300c61e3ca2f4a319462133447e81a3209d28c625184a11eca134c17c8352945f3c7c7978a2b994600624f5c8131fb5271e23c88dc91233f8c60e488f901e23422aac04b0aa917666d0886d0ba61eb2024c8c106b60d744858e4f127621bc3d34047892649d41ed40439a96000201cc82f0ec644ca012cd1b1c7e287a00ec6a30c3a29f200dd3b70033176402392350cb2339400d8019003a010c32e93d50cc2484c3298a9b0a5a424c30e86a3004a28cc3dc8a410a1226f431887ff244e28fc54b8d4111ba112423980b320e5009632c8ce50036007400c8653153614b484986a30c3a011c91a8661242619749ea8043004a28ac4f5803900960f8c12a8049152e28bc839835701d6432453e8acf146a28ec10e8ce318fa358c50583c5050a29244484049808e48d412a866124260f8c32e93d500961964672801b003a00643298a9b0a5a424c3518043004a27ac0248ed5138e294c52889931a860a144478fda8093007400d801900923e8c6d649c78bfa1a8c1dd881b10324a9c025861d1daa294c5288a391ede3b2c50e91470c62116c8d8897b0d06060c06f84fb161d01c642c80708bb31764466476d947243222ecc8cb008e1964330865d0032006c00e8653008601242058401151e291c29687631ee61db439144f387ee0b8624f83d8808f3e8c2ec86590ca60fdc1ec84f3093e14b43914043808e48d400d801d0032010c2ec8ced05c202c48498a31140241cc1ab865300ca2a6c761861d0d5a19749ea8f0f138e291c330874f23aa484a518c2e1003a006c00c87b114821d443de93d5008e48d4058909300ca194c7618a9b0c3a1ab42848fc11ece2c141af821b20e63f9c51842e18bb2007400d8019008633b40238a8120e6100469f87bd0f62198432982e125da290a69fc5d9003a006c00c804319da2a04500907299db1efc69f4a818cba4f5400d801d0032194c54d852d21261874540837d19da29043a58661242533b600d801d003201243d88a470cb24372023cfa3003a006c2ec801919da41cc1fb856f008e29041aa8cff1f061ef454093d5044e1d4486f8a9b19be14b452d90930c3a3b0286fcfa30bb20fdc1ec849f00c233b433294a2a1bb1c8c7b945b58b6a16ec3a650db984e1adc62f50d786d247f2869d023234230ca847cda519d63e946aa508d81d218ca83fcc19185230cc7af8e82a0d316ec1d8944b0c821b9a7acc57310ca1f7a178d26d03521da43cd85bb09d60bc40404a838a36190c936879a8ebf2dbc0588b8a817f350c68d861d229e234431882e9031e169c495891300da25344fd8a8320d202fc07783871eb21d7c50f40bf801a02fc91e50699a36187431885a7143a142427d88211eb203bc05f80bd143e1f549474f599a3618c42d38af11eb2241282ed1f72415414e1588424a0a3317c37a8c329fe329145568abb0d061a1413a8ff0958b414462f40cd958a033452150479ede44a2821cc1b18e218c281fd05317dd40f681f8c5ea07330ac61988091859409e8a38635204730542848c48821304240d388e4a0330f340a2500d98be3ee44754ffd84aa14d442d87ac9fe3234446a859d1fb306149914fd797ca1bd45f1469786ee1a5a7e8d4890101396640a92cc89232fc412a83df06ae2e2c5a788d107762ab44e184911cb22fc27e3c24101013dd66258c530ec633dc7ba9085201a34da448c113022222442ab8f938a6614d46364891912217cc3d390d712753e0635492d69efb30ec6ba8c409ef3307461586a3186d3d7e5548c33187e1a8c612475f9b0e1d7c4104f5981e60d6c4108f578ec2287a48dc91b0c693c2e9de939e85430a8c150834b04913be646384f49dbf34b47ed4edd8812014c76e82a29c17001c6174d558b7e1b9a647cc55191e313a686c9b5010101d605880749a074d149c780809993086c594874f0ef9320e05f818f1905325e30e8c3498f31b748cd4b8d8c5214b238dcc01081e) (ReplayFast.packedGroup 6 0x33e417480e71fca2fd446188bf104624bc880824f1ef5475e1f2804b12b22644503828308b6092ca3f91d6a41f230c30e8cbf18513f8e7f18c18a41b302430e8c06a2af30ac30e8c1ca2872ed430e8bb29c4b2e6430e8b9a99df01fc03d86e719dd042658c8369056e04247124cb5a41a309a5dcd1b91171172e17d8bd10b962f9c5dc806518952ee617d84bb0f7e2ee41ef8255196a0f1423f84851d562fea65ac2fb09761efc5dc825507be32d461b8d45185627044e28d1b19663dac62191432132432460e4cb5a4d632045fd8c43090a417c65a8e709a8b3514296512f978a2eb45f08b930e962f7a70ccc9d17c531e663c8e189c0f30d46158c09176a2e6c5fb8c191b3a2f8a64ecc2b18122ed45e68b9b1a2a30622b0cbcd0c3a2f2a25dc5611ad612ec6f94a5d8142027c4444a3785f61964032932891572ebc1ac8baa81b3036404c44bb8ac222ac4518a3711f612ec4664a378ac222ac4208f9d193a0bec4148e070d421ffc32e88cd14020f7433083f71f0612ec755916722ae43948b38a5d1796483451b4a5d94ba484c5e84a5da176297430e91d5241e2e7a52ecc2d185637f45da48ab80ca22aa51bcc1d146e2eca455c56110520bec46688411ad6068c703926d107e33fc32e840d099e2974455919e998f28dc5da4a5da25e2972455c4cf158e373c00d8a5f115604ac32685dd198e22ea907c9a9194e1dec9078528a4330d645fa874b1729048e602835917b501160918044a41f483c909cbd3179a407c5e4520fa41e2eec5c7875323a9483e1138a7d17362e8480f8b96a1cb31048728c26a2af2f145f38bad17ca455c5ef8cbf17c1325e64b8c269f0b11046d18f72943312149fd456191b6237469b88cd098206fa17dc7b110720bec46684c111b90bee41c87b1117a236c46e8745037e06a494b80810ac20bec7c245cf8b9e0ad44d18a1901221bfc9b64e899d122a2a218c09f086135ce1b483d51ae6071c87a520ba81237c2904cbbb10122ee2293c3710a4e0d4a902c349274947f67608a5b146a337c8fdc38f0c6937c63888de0946728cc5cc45b1905e1d8c3ed8df10b61467623d807b105e37143ed944b06da4672201c40328bd0b4621682d10d1147ae1f18512a27f11cc4724d5591be355446e4ee788f644fa41acf2f1e623b9c00d42f1906a0bc2766cecd1dad478e9388684966b008c3b38b3487531bd47704109875204225a6c7b91d4d0ade2398d6b108222b415b8b4ca197236c86588dc86df0db41b78098a0d33e5c46d45b1a0d2238a009ca31105e498c67b8013035216c207dc0fb01311c4e422862e8e231c4438951d787ca050c0a081df28ad46761b5836f25fa13ac04c50c78ec6209c863419f833e411e26684d3063a0d4a178c763105e33dc46d81a901020bec178919c906b20d446d8ac5998616ec01c47138e26006a4edd04714a50b464f989da842b0b446d1821506f30de404c449198822b1460b85fd0921470e3b190fd1b6e43b41bc851b013146e64398875003546968f588d0a303216ca7a8892946f0f7c51b516f920e14046494a3786ae390451b8ca4a2d30dac2224e5786be395a869c7f70bce1fea83fc36b1fce11742008f89075a111432991f083af075c00d502787e6018263cd3310dc2499a100c6a31869031e3a885030a1600bc765861d0772216456189ef299a23ac1008ab9157a287453a8f3d12f61a0c8c780c70b9a242c4cf8a150af220046b48ccd1c3e335a521d26318f2290a04bca5314a228e46a19027012e453a76fc6310ffe3b7a7ecc8f10a5a104c7c5865d1fb23f2c3308adb16b62f345ea8bd917922e4430e86f51daa294c5288a391a8618cc95d88d1229e03a49914fd991e23e2c296841322c241fc8a98fd91daa4434a528aff18ae451451c8aad1eda2344991914e9fb318745298a511472350c50e90d318c633cc95d88d1229e1a145bb8fd8a0ff239c37a8fa3185e41fc6045161982230540038c0ca2a730bc83f8c2aa29b197402b514b946a18ca8a2cc1118c6311289fcfa511b93d8e3ac914480632fac6268357006123c629686e50722102c2318fe50ffe16fc9a686e708fe12640d184d3065e0d444788c35185230bc42c8f630cba30247de948b1f453d8e617885911de2af479e91851a2d23c629686e507223f943ff88f10c3a102c350865d18163ef44de8e0291e314b437280cf07223f942df8463269a1264249840b11e21bd45f88bdb0cba0d5c7b18fbd1f4523c61c8913f0a5a1a8437280cf1fca16fc231934d08fe1264249840b0dce068c269835111e22aec4778bf117b60d5c32e8f631f7a312a8a2c35723a923c651c90c917b62f548ad88f10cba2afc94f8bc8a27f0e4430e852d0dca033c7f285bf08c64d3423f84990926102c37381a309a60d443308ba317222e4c5d4885906ae1bd44788ce915762e844f78cf70ea22e7a89cd33328a944ce37a8ef681fb03f404c4f2b86ae52ea64fc6fb193d32ae7958cab013144ae6138c1b1832091c1d25121a5461f9288ec661173a012c3308b9d04de3b2c4e189931f862f949f383e329520a0c10d8fe717f2417c2428a2f188144669a884d0a1eb3d6c0f950eb8c3a451c31892bb01d2037c8dc4e638596398a86fc6a723d63f6a86ec75b21e9424e25184a1003541ce3cb87950482148c0404fe38dea306a7e8cc0b0dea))) (q (q (ReplayFast.packedGroup 6 0x270c4c983e3050604c41e4431d98be300c5e08ba728de2fbc1af8fb923d50856269831d0999000e41980b1042a1a3c6ea8f1d1aea000a78ecdd50ec63c6c3ff882722ee08543478dd5241e02c462a8c5d180230f45f6885918e62ae455e8d431e7a399c6118f1d0a4239dc6094f37a1b631026bac763020e3cdc6ba4faf8d6e38e26eac0b1104e1a3c6ea8c550ca6000a6eac0b1105e209c34782151066375432a852d1846316c62e8c01187a4fd45eb88590d6e113c42492d31c2e1024378847f17da22048738faf270a084404c4dd59baa02c441788270d1e085441987ff0a5a308c62d8c5d180230f49fa8bd7174a216435b80eb089e21249698e170e361bc423f8bed07ba3ebc29b4dd5816220bc4138215106645dc3ff931f0ca6316c62e8c0127ea2f5c42c92e5154e343c4758c7311da1bc45f6847f0d320fcc0cb8dd49aeb0af404c468f90664f448bb94750e061a3c34c858f02d705ac04c468f90664f44a56868f0e061a640118d470cb62a826a3c64d0cae150a347c763258d041e2c7851b020d085610a8d470a5908563478d750e121c148bb816d10664f4400d869d0b1e20c499982149aeb209c34786f10ffe483c6a38c55187a308c7338aa71a1e02c46ba8c5c9a8f45dc0b688331a8d483e4178c5a9a8f4c7c34e858f19570de46db468fa2ee05b4418868f2666398a347d17702da351c1bc8833105e32ac907809924da069c347520f9956163434f819d02ea02042be809886f30ddc1bc51df8926118c7c5913311b947661e9831b1be144ce2df84cd0996068c17c80808427231c1eb821315d10c7618e93569ecb0d5c787410382064f72711c6a72265176612a8991138229a455c827f1afe53842ec934e934b05744d24a4b86ae292a6cfc4990999335e6cf8394909b1a8c711442993ea27ec4cd8937120a01b466b86f70c4a43c2124c429049201fc94b442389a6132c0e48f64880f14b421186cf1f15062e203852d11be19ac998884d0315475e7c58fe5093216fc89c5157a65e3e744229268a29b2eac9258bd2a1570c9c1354f7b98b2317c60b8dc118953d8e9538c2c9e231c940009419204a2fcc1d48bf6809317f471c8d1b14a21cbc37c86fb1476282c79e8a3519c62dbc5998aef07ca1d2c0258557225230ac26b84f710b2012444992c514f9386652491de84fb1bd413e4d459882309c61a8ba9115a2fc267ccbb70e9630da677c48518fd32d671c863114662e7a549cba7184a2a4c60a4c91985e2e8c5ea8e4b17fd31e65c88ba90cce2e52549cbd917821d2c62442fb85f630e2530c80315b928f65f28bb71872476461d4a3797464a9c5d048d990f621f400d48ad86ae0072455cb9b183230245e68be31e222ed2453c357114d0bee17d8c1e914f287c7608a69146a3b5ca5e8b8f21922ed2100c201184d221661d8c39179e2edc8ec8be4904751dc5d0464998422ecc60f924b17c10bc635183a88027004c17845cb97e2309c61a8ba9192e314c5ed86a31ec5158e51e90c8897719848a6932a85f72e8461690c917a50b365fb8bf5172a43245e342b7a71a2212053c573265901966a88661014e01945fa82b705f6307425d87bf0a522f2c5d987bd180e2dac57582cd11162e6451b83e500960d643a8908b1d8226445348a5b13660a1ca70877d21561ea419d85071921019603284bb0f7e124c46c92668ac30d644f8443184962462032c66108624cf421880cf014e0b3425d87bf05f630745d98be117322fd466d875107c6395c0328cb48863029c16684bb0f7a1efc218856118f2301c5d98be117322f2c2948cdb0ea20f940258357152515868b38431014e0b3425d87bd0f7e1d446a88c0717662e645e5852919b60f940258a928863029c17d86531839029e32c8661014d0a367878bc8814f158415b80a70c520b3425d87bd0f7e44bc218916706ae3e2c7f2828d179110c617d84bb0f7e1ef416682b70ac21d4403286290ac6029c6a28e19143e10c453486a10d4642149014561856e029c2e5443185f612ec3de82cd056e18a40538d4513e23f046988c71115a172a15bc4bb0f7e0bec15b40a787ee12ec41188dd11b6029c084c6dd1a6d029e25d83f71046236c3148d450f7e198421890cb198616dc05390810c8e04a4324801b1eca17b445384d0814f0bec25d87bd059a198403287bf0c520fdc05381090ac635144118fe511b61a8423f849d0ac2213c8dc90bb14c23e8c45589f11f8234c44568c70915722ac1d386f5181248645e64a619c8e23d41d38abb157228e4318931b115b18a42848a33181243245e44823907e22b469b8d8f09a515863148d4511ba236c86584b714c10b3633085610c3a0b3425d87bd1a8a354403287bf05f638640678e068ac312ec6a28d5105f6455c3df85610a520ade2008473056e23722b0cd5109761efc6a282cd19b62f8457587bd241a0bec8ab91430cc238941f1804b050626446c8882319f233ac2b042cd9a8a35443308e2509761efc8a187bd241a012c17d915700ca325c46183f70cb2029c21881090ac233bc1f2808f044e483c5b58c1918363f8c3128623104626445038ab923ae0a0c22d88c706e20dcc7278bf5059a122447a884f1e1220a43fb48239a8a354460c8b2f16d612ec3df914305f6455c11383e50f7a483446188bf1116233c6c883c11c821df41ca83990a0e) (ReplayFast.packedGroup 6 0x2025fcc71111fd2fde5fb81cd003d2fde99d81cd02f12fce6d0886d21412f7600e8c00978f08843be4baf90da34225cac1f119192b8e15c8204949b424c67288fc8bb7187471042e19fc20262166c2070485009e65288c11dad007632e86590bb6009c5ff856f0ca614b45fb8bf500ca300c35687b10c3a2fe43308b95145a23345e3916715c60f7400e87590436431c5fe402797e63bf4445865317ea14b45fb861d0bb619841788c05145e2ff43ac92a710a2300c0138d1f151e0fdc5e388a717b9009e3298bf5254e300c2968bf705e230142ed8661172a1a8c445861d1f7a2ebc0258a8f178e0b341f280eb146a28fc51b8ce312c2076ca0e814117ba043c24f82e1004e2932593d0d7279e48ec38fc7650131176e329852d17ee176c602865917f21bd45fa86a30e3e2f74330861d17f61d441fb865d17e614247708f6717fe086c9438ee922691c7e2968bf70bb630143308bfb17ea2e5432c871e95c737245e3471f876a2fe435186f50c3a1d445718b63164e1c7c7ff8f41062e1fc449d80651ea6300c5298aad1eda3c447f88dc9a2ce475238fc6f50d46187455d8ab9157e3d4c50e923314ae259c4bd940d1c6205822edc65d0a5a2fdc5fa8bfb17e6176c5ff871f0d463ee45fc471f97ea18744de8801145e2ff22edcbfb0a5a2fdc5fa806518061ab45f985090c3a26f431887ff101228d45fe89ed1b9221c437888fb0d0615ac2ed871e9bab08846ea80f29fb307c41fa84d09f7319646004f5986de0ec2788c6ad0c3a0df45718b6311aa2344719881d17fa4c8c0c781850c6628d44f6897b0de2372460286f51dfb19645fc471f8e3e1c8497d4ecf893e0fcc2654eb9a2e607bc2f581cb099e0cac00d407780ee1cca718c6fb1c6102fe68d80bf228d376e1ae80e50731375645f88c313ed374e767877b0ef208848b74d75a2ee41ca641c1bb038250d259cd2e5167250fa596c35f1216241c49d93af20a5291e401885315b919e681d867911a1151e2a38630946f406431949e9987e17f462b491d8e4a3f6248ac751230122060158c828f1b019448a41d183a22cb2160c06505811e163ac8f58808f0ed4023437386e6376a1bad1391f1505ee1b48dd281ff0dcc0bd409981fe02620b4c169013105be0b78098824f049c04c40f581ea026207cc0f9013103de07b809882eb05d404c40d181a202620bdc375013102e605c8098804300840bd4179804205e20bec02102f9007e00f81788257007c0954723946e2e72258d143241a44a471242bd86d20af425883d511021e1478d44b18962265215ec0a3057a02541b493f91a7512be951914e857b0da46e9812116ca12c42579379057a099c75c80988ccf08cc14d829d0f76015a293cefd1ced000e3298dd5000620bc41386610cb2149c333461b8c3630d2289c5131751199e5ec8c33184a30fc5d390c9146a343c51790512019149e3ff8827105e000c6ea86530cb228bc7af866111a22ab45578ab114723cf452b865d2256149c5ed8c351752432462045278a26186c8a380eb22b6388c5e741a1979a199c5fb41978342065c731440f83ce20bc5178dd5106645dc4188827081e50c41fb849303aa4ccc0cb85270991103e24881e7105e000c6ea8831104e1ffc2078bd5179a456c5e586ad0fca3734557847f1e7a225419783f71bd5123e30e8f5d17ed103e0f390db0922079c0018a2f1baa20cc8bb8831104e1ffc2078c21280e3064603885915ba306c1fb81ef2431103e413849103ce20bc00187ff0ec61c8c207878d0d5a1f945568aaf154e3b2c79e8d0f0cce43cc2478f5d175d123e42c83b5231e225419a8f410cce373447581c1091e27a40488041296d1e363388b9a881f1ffc00181e71baa1d8c0759121176a0f947ae840e8e473d7c4688aad155e28e479e872301d6451c30dc61b185d1c8e7af88d11562295c33085128c37186c6144513972e2e7434790e8892320bc0018a2f1baa1ffc62f8bdb186a11b461386ad11a22ab451c90cf228d11b63148dec83cf19740f3431d88da2ed20f3c65903ce28bc4178dd5104e0c7462f8bd917de2f047dc8512863b28bc417882703ce000c6ea87ff00021244329831c8c3741ac604431d9ebe35d46e688d122b62ab455389c31a1e23bc7eb83572121079e517882f000637548bb8831104e1ffc3b1847f0ca6197418e865900023c449998fcd21da291ca1e84e909221c8c30d8f5f0ffe076c0cb81e726fe0b243f480190bda1bc43c688d118ae30547708c3e8f1b2a9c5588d0f14ae1ccc7be44918922317a391c8331062209c3b193331f9a133c876835324920c64a1e87fc863b198432e865308fe28bc6ea8003106645dc418882f104e1ffc3b1878d063a4ccc48e93330e46133c0cb81e708824dfc1bc82c90fda00642a08ef88e470d4c92483190146027c21f87fd0e46385482b431d88fe0c74788891d83de232c823431d8892068418e88cb09a10c7619786592832409448e831c9e233d7c0008f1117f148669999046892331645ed84911785144e1ab83df0a25484e164832ca41f3394a078018a3d73c7c47c88fd10f6128c00c50db8f6e33fa78ec1292101103e5e6840f17ed0f0e556879f078537564189345080220cc8bb882714021ee43c7819f076535d65db8bbd17623b845db86f5176904c612a81308d1f2e7437a8b9a8263)) (q (ReplayFast.packedGroup 6 0x2f2425ac0db1cf506061da90e103010586603920d182212d40b041818e5e17d42fd85ef15ce2cac27b888d147243248a38bc901b6037c1b482f3075e11249a2821b229e2a9c68789ed0d0615ac2e087ff1d621364446873b030215e43bd8a1b0eae0042446ca45155a3c4c4f5818082c3276c5958c111fa22b9c5b38c17241a301c5cb8631146a346c51c8d0f13da29445568f6d12f61a0c3978e3111aa234434985c5111a0ba449588f312c628448598579001a05824edcb371732091c5d989db22552cde30e8631146a28ec68d8a391a1e282c5288aad0a26235446882e9091e2f0c88b8c58891f38c437a8ed516862bfc6d640499dfa198432c865d0a2600141a688cf0ca62ed46178c3515de2ccc60491530bfa3b543b186f9009244a45038f6f1a36350c54586310112327c2474049800a3bf433086590cba144c6178c090bfa1ce40f088cf0ca6454c3b18b33186a2ed41a684f70a0a09ec5e68f5d00920f947408ad9003909ee3b18efd1f861e547ae87ff11a200740028efd0ca61964330865d155a2abc5538ab114723dbc6878a57069a44ac6c9851300022cdc30f86212286325c30e920d1ff213fc6178b330bfa478425887391f8624dc63584f70a0a07843cc87951256241c10d87ff066e114413d4b378cba19643298efd003a2ab451c8ab114ae44ac00086330c62036c27b82f31f863c420c0c6f50d060e9476a818109b21714287854799aa15e2002c6590ca6001432c8c3b0a8e200c61c88131c061d8c5db8661173a194c60d8b37179e32e47ae83e51d1a007259bc6530cb2306c30e8c3b0a8e200c61c88131c061d8c40c881b0ffe2cdc5798b7318823bf4330836907e202547ae801d1c022ba4774812704823f0c3ca8dd90a323d04476808102fe42ca700cc3b10b231022a3c6591876310442c86590ca63bf461d8e01176e198432e85471eb200160028c289eb323445568a391836187489086312086036c65c84f70ec60bcc88e8f118f2a11c48bb45478cb230ec3298efd11a238041dd8aad1d9628e46208c1b18721c1c614861d0a8e357a77ec6530cb200145544e7b88920bca710c8531c79375e239821507551e4e1d7879307653686449889d05be0c2c7f6455f81e2002c2af4d6d8436341a179c36905e52a0e3b28a828f27231c541836e8c831e4c23ccf9d08f219023c9cd6d00c6041423d86430f26146c7ac4d6d9bae36846b6871f8ece1c7a6ebc6431b43148ca7646418dc63e7403182410c820ec4699c8c706de330628d879a8c833e7412086e300c619043cd936f0e3d32d63538cc097ff30bc87990c917a92f4e42e9086972311d483445618ea21424699856091c323845c883e317892d265d58bb51766392c5c7480998122f246038e4b172d1eae6168c1f17422f4c5dd83e51c951d2e35690ea8ce32e6c0758c188c7f124ca1945f182aa25ea1dfd49b1b150c563d583150f4908367cf8f99241d02fe4678b070ca642845a488cf160e414c73d852d20721ab405f8401077e3bf431f8e210be2310c6d08bff1d5a4824106804b0ce225644c88a0714a229a49d5845b1f023c441298601050640fc10d8ee88ce3233c58380bf1cf6100429690390c3a1ab485d8ebc8c7f233c32e8b068be320245bd881f077e3bf44678b07017e39ec29690390c3a1ab48508b491bae414c2848c6322a228d451d8d1b147227b45058a51237a3ab4341872f142248242f880790af10efe4678659160d02fe4678b07017e40f45158b48817f18fc73d88cf160e14b481c861d0d5a428485d8b490ffe19c477e874b241202fc3de8e211f22310c6d08e9d077e32d205fc8cf160e14b481c8e7b21422d2485d8dd711161ffc80c884f10c622cc59f8b7b0bde1ab41d28a5314a228e486480bea033187435688eb10922aec51c89ef070e451a3a5c8e70f7e102c1a89091251622f40ed884f0bde3282338c63f119e2c1c5a486710e9619b421c4671919e19c4583474ba412233c58390191cf614b481c861d17fe1d2c3368e20a143233c58390a1207a433c29690390dea196477e50cf919e194c58350a1919e2d245158b06a1230d44945902506561342835c3510c224b52802c6b320091a36304868c94573e6c7cc8a2a9abb0d5c6ae80b2915307ac454860f1b9d414e40e880f1885409645a85e1111140663928e02a01b012c51b4ff18d5a02fa7dcc7d10d0536864678da09eaf0d847ab46138b6e184a157c2af1ca13bf677e8c369e233c44621881f08653c464088809042d3bf64048c389cf7307c4048c1c9c43303c4048c0c841b08346d0c661160d323624d849d003518f61b49472846b4d9c0bd420d991a40fc31e8bff24120f9431f8b0707ba50143ff820d1b4201fc23792510469368631e920917fe2c1ca0283e5191a40fc1ee863f0ffe08348f992cf1acb194c774463fa9262f42106c49b093a006c1b4820c8c7b323481f83dd280a1ffc5e08ba707ca2f6458383691aca4d9c24e820d846a083473d925b27c23ba425b86050c7a18fc9f885c0841b0da4122820d119108d61b4807f08de0d3c9f08e6f046a43d45748665019935965d38bc1280a0f945ec83dd1aca11bc9264d65991a40fc5e08ba7160e0f945ec8d6523e60f741b492cf0ca638d2646cc8d17820f8c5d34c8da4120f8c5ffcba110122e7a5fed345099a132c0f78bfb869e) (ReplayFast.packedGroup 6 0x194c61381e700ca101c62c8089186a080400985fd1896175c6318d1d2251079e329849106fa19643368bf106ae43945d48bc307c6310429681e71a8a086c86385ca83cf194c248837d0cb219b45f8835721ca3cdc62f8c41182e2ea42968c3513b613dc0f344918cda194c613865917b614b464b84910802305c5168c4b1e5a1d4400e845d190912463298bdb0a5a325c61a866d17e2196479b8c5f184e310460b8ba90112276c7bd876309ee3ce400e835f03cf02243b18bc318b22fc41f1804b0cb231040f382550f36124410d852f0506366c4cb810f14ae4c24326466d8ca6317c33685d70ade1fee29680048f3f113c8cb4757a92a32fa336c6530cb23cdc62f8c271786305c5d4804b0cda25643cf875717b51e7e1fb83e501d6050431c810f147201845568f0700391d5e1fb86530cb23cdc62f8c271882305c2968c35192e276c318856f1476312c7748ca71ad919b668d8d430c72036c075866d17b512465e1804b0cb2310462c80890bfa12442ab879b141e086c4cc466d9cf62352332cebd14d116460f58dce846f073c00f413f8fee1fec2f3859081132b8409f8bc318b21d5c5568ecb18a650745f8873b01122f6c7948c4b19fe19643cf8dec827f347c3ab8aad0e76314c62c8a33189502263ab8aa713da2abc53c8f3d155a1cec5c58b0b169e314c62c816101122f0c5208c4b1002333471e88f318be338481b821b043e089426c85991fce00741588665188204fc96c88930bea19b4314823708522de2336cc4118be1d4c4008b8b16162d3c6138f3701c614b461a8c970dee4222332c6650cda175a479cc531482312c62c8757155a1cec57d8b33182e42b44794b338cda2bee6298c591482312c2038c350ea620046208ded109a2b8632e8c16948337b432c879f140104fe62c8e771881022609f84070cb2022209fca410cb21ee409f40898112317a520c757155a1cec6298c591896197460b8a33a15a37b209fc13f1bd9246e7f3801c91e7199461347578eae37b2446c40108e6132c26981c9210607ca3abc659111a1d5c09fc65d0c52325c9ed8d1f140233fc09f47578cb231046298c5925561d5a446c6290a5a314c32c879f189631644008c410c52325c74d8c5f11e62f0c4468bf1027e4fcc067801c91e718a43cf87c327b522363148c410402325c61a8c4b0ea63164400884d182e22345ed83f10ce609ea446cbc3189639045318d311c7219cc5d4479f988218a462c87b90f6e51242968bc3182e325c10085fd0f3e2f6c09f866107ee2ea402583e51c7203ac51d8a3f146e282c4b08d4103b615640a08ae1042a411c27b810f108a084c3cd479f8f6e14b464b87b9178651246298c59019e00749f9903317e11d5e058840718bd1a3e04c83ac8b5703ac74b44f989f216aa247c75922b110166c88d1b12361df20b0d46d02c10cee32c84070f1a10145a6908f1b4a33ac335828882c3213c0b088fb11f2128467242f38d464512144cf9d24da0be4211427b86d235cc6eb849d21e9069635388d10dea3bba0c0c1a5051202c4179865d034a06043dc827b109e214442e885b05122cfc57d8b7b177630b432c8e3b18c2410400e85fd0ca6307c30e91510cc2012c3d58fc317d20d7c19d8a53155a3b5493986f7126d0cee7b789ef0f3e155a179c65d034a09ec0c090bb10a2310c32c8c6125ba194c520427b90a2303a0d2d46d034a2fac32e8c1128da31640588c2f189a1d644278e3b003a0d7c13d8bbd0f7250146228ca905e509ee427946d18b238ec00e835f016230bc626875910ca219c60890f316860604025825507c609ec40886531482187472b8ec10906263c9a7828484f73044427946d18b238ec00e8c4d0eb243cc1f182550096196461d8181016230bc353886510ce2dfc5a1827b0c3a0bce3298c2084f70d7c72b89ef1d82120c556898f126e235c14289ab08a20cea0d2cc59109e390a0c0cc5710a231420b0c28918b10226329865d119e5122024c44f0165001677e865302c2306461780051e2602246168a530091001632e8161181230d46178653183200145578ab11e7a295c0248c2d100643ea044c161185e19746048bb5000a17f43308b9b00963dbc2ac84f70cb2233c329915316662dbc61a8c19076a3bf47898c2d009229545278f3d1a1e022442c8ec904f63b8400088ed0df636ea0b0c0051dfa194c32c86610cba05844ed818117521a3c5198ba317323b545cf8a5314a2291c51c8d431742451c46a876301b611241798f5d18f10606329865d0cc2196477e800502c2060462c8bbd18421bd402581a51472264c8a38bff01b60fc417994030892086c8a78aa71562343c52b88ef0e6611fc09c8d6f23e506965298aad1576235446882e9091d0606329865d0cc2196477e800502c2276c27b85fd00e2309c2eb8c970a0a14240c086f1034a294c556873911aa23440ed83f708921ffca138763042a1e6a0d2cbc30096194c61385fd0cc228e47b790c9228e155c5ed80db0a5e0fc404a82f3277e193409384f51f8611c40d241819daa294c5288a391ede350c50e88d511a23c4c174818080e317f40384181889200bc3428683030a13640c08b6b237d06062fe90c9228e036c1798b5b175601b40258a1b0aae17342bc4161919e1b946088fd1182e48346038b9702c206045298a511472350c864914711aa)))) (q (q (q (ReplayFast.packedGroup 6 0xa7c75081ad032220744078c4722be313a0c8c02d122624bc62989691216287c3118162820f01140168b3709ba275c6a18d91089e0d645a38ba500ea30c40838bbf0f6a1f046238c130452088486e8751143e498488090a5133e24bc74286b31cd1041e59b804500ea30c426e83c11a86113c1ac822707ca311c7e490650f66041c60985a50d62012c46b85a30b3a064429a86fd10da25fc502855283232cdc022807507820d642278227188e350c61884dd07ca3f2483281070d62235c4078223005a2d1c10e90dd1216267c4eb8e8502ba241451189070f66304c02585a50e4a31e40358e4f18da50fc1828285132e28342d04107968e00b486e8ffa81e718240798b37168e170c0508045005a31e426e8d43089e4b9446a87ff0b520b9c03a8c310d6642cc4d28c4f243a46e411388b906a22efa079c04504362cdc1e0844f06b22e940798c2301d646641cb8bbf07ba0d44152865700ad03ce59b8ba50c12011410d84dd13ae0f046a1844f06b2041c5f68fa7090a0f840aa943f03f20b6438580f3188e2b245df83511bca22f445d87ff10e6235c62786a10d362cb2083c21b020e2efc1138c470e1603ce30480f30bc21e741a785230dae45cc040410786a20fcc152865100ad03ce41e8da70dae45ca05ec1f1017a4b0a060c351191a134467381eb20d6006c02b8346817b18242f088bb14be49b448b404586b2030426e8c791a86113c46a92e50b520f041cd802b01e61dbc0c88d1d07820d64227839b1a8623540c892e51ed2318459b89d705ba108421581b9017a011435684f102c6259c4e78c5d090a041a022c3c106b2113c1cd89d71a864b9416e842b017a108446a81911ed2318459b8c5d1846121402280f112922734083cad307cd01166a28d4325ca1ffc0798b371022313c3b18d9706b2275c2108c6118ba12145f684870782113c1cd82dd085602f40aa81b90182036c7b483dd09ba04b41f28057177e32fc3da82330f2a0d1c28d8a1f0eba1d6c07f8c6d01b2170c022801a818303cc1e08359089e0e6c6a188d503224b946a28f6918f2318459b84dd13ae104c31680c10a420b5440882dd084210ac0dc867f02c6259c4a580f107c2313c6118c3117da1d8c0838a328a430304316876f03221a842d487ff01b600ac1ee8913243a25343e780f1025a0f841f28c2317da2efc1a887b50c861484101c057068e4092079c3c106b2113c1cd8d4311aa064497285a90ffe35140158f69166e13744eb80bf0f9e03cc31680c1040603c41f083e5188e308c5f68bbf0bfe24cc4d1855f1d0a003c78b86770c9e416a2afc91312d21a840aa867f02c630c40d680d7242e4a2400d812716f9080e6a1844f11aa4b942d48c6109ba275c1ac8947129a258c48985ff05ba1084625842b091219fc0b140f387820d64227839b1a8623540c892e50b5200ac59b84dd143e03cc06e8b47188e361c97840f386b2287c6a192e5017e1f3c1e0844f073623540c885a9005631e463084dd13ae03cc59d8c4b243a0b74210842b017a1d743ad890f122225a44a689a30406453c07840f39a86113c46a819125ca16a401584dd13ae0d642ff80f3122624cc4b4894d1346157c74286ad1755351663c8b3718a931e659b8d43089e235463c86771a8a416a6b6c7250d8531e6209837d119e350c59b888b25ca1ffc409844f11aa1a8463c86290b522cf455a84dd13ae0f041ac8b0318624e0462380d70ec601d43cb821b1ed20e6c0c88913126625344d1855f07c228cc5f64c799a86137459b8b0318c2222c61181fd1336258c95e8c5d18f2113c46a92e513ae0f041ac80091ada0e6c31680e51756287c10184269adb00b46a192e51026113c46a85a9167a2ad426e89d706b2244c4998c5312d2262c4d18a1f045a35b406481f929412eae6a192bd089e235497289d706b218b40728a1f02c606e45d54203890e12241018ec4975750fc9f58bab040531e66a1844f166e47b446a4c699a86113c46a86b325ca16a426e89d706b231e46344d6f8eea50fa6b6c44f06b2109c9d3830f0ee931a66298a1e8e2f13746a1844f25ca235435987170b5213744eb844f06b231a463c8a1e98c3350c22788d518c202c459b8d458c9e3b0a68eca95243931a63b0881118d1339e26593b11bd531b65a38b0318d92cb653a89d7168e2c0c6188bed21ee05740af90a5165a203c3c24cd58f6a4a2a4d2cb3716062d1c26e89d7287e4fac158815b134932fe3da835107e60a92634c9d721ee1f5c6344c798cfe44040fc93a698d342942154c6181622cdc6a1844f20b62352629c2e726ca0baa5d6c523252d2e3e1be88e1175a0f845c74bc387c23c525d5c08b02c52e8e5cc8ba307ca2eca5d1c44f06b20e5c673837d159244242944b7b8cb23d7a59bcd431dfa3c1a26ec4dd23dd1dce32c8b7289bb350c78386290d5a2dbc2968b8285d71dcc17544db89b613722d2c5a70b4a235a2d0c04b225248842d185a111ad2cce1b48b6524ba439a57dc5f50de61cba57ac36927bd2b866a192bc8ba714e42e685d30d0529067aa88da946703fc4644a0f903a31a4a6149db97fe30ea4cccbc118ae2f64a298c5091e7372c3f2466d9bb223b22e5cf13187104fe3b1927f105e2ca43ca91310a3e145c0518acd027d124624889ea83cf19740f3449195ea2ab20f3c661182e19646208bc31752) (ReplayFast.packedGroup 6 0x300210bc86328ca137c32240ad85960b0c0b781650b0a0202054c82900ca33ac5eb8217015a02a446e427d86b2475210bc82919d6019462388db19ee2a0469b87b5158902b60328829182623740329099184614243a8882919d62f5c4458463180237dc1ac80850c3a085c05683511d822efc52d8eba842f01942318c01111634dc6fb80852132308c30e882919d62f5c1ac85090ea2183c7268fc0815b016c03284631802222c69b8df7010a4264611861d105233ac5eb83590b2a112428487510f9e2c0c5a380ad11723174427908b1d8223145348a5b13ba2ebc3d287a70efa14cc0fb8229214a2c140358426815334dc41480650c1a085c62380a9177e1f0491742178ec63eb2056c4751a6e118c414887129e2330c9a540a98ea2019484c8c23111637dc042861d08c630041ac8ec1136601942318c0106b2112484c8c232332518a043c7c12515021661780651861020e50d857880bf3c1c2278aad136e13c202ec43901ad01464f58c0c8053016c01491a700a1016e041808500ba021c02d805f170602a45ab840b015a1d7c32c8fbd16e6085c32e8b670ca62dac28486a30c3a3c8474840ad9706196413e8b8701522d5c5c180ad16fe198432e8d1f00ae035a056cb73170602b442c865d16ce1374504918484fb02a45ab8b83010e0214041805f00b601740328d1f0ca6101c32e8b7f042e2dac5b7865916ce09f45b945a186523b722afc609003515361a8854c8ab31eec11f83ab118e37741b7454d88123a8a290c16901010f3611f80ae869b200c55b42f18f6a362205ac49f1a022fe2054c0a9170502be1b4847327bd02ae1b480b4815302a41788b8a815302a45c3865316d614b45b7861d0cba2d9c041808500ba021c02d805f00ca2dfc13780ab015e19648eb8a8f16e62d8c5ad86a30a422ddc009843327e62d7c6f0854d0de2294c39842f18ca614b45b78b6b0cba2d9c0548b8700ca2dfc178877285031ffc7f240a98cb20f345bf80af16e602a45c58859231e2a4452b83a50e0e2dba054cb73079a2dfc05680af11ce1d7c353834d14aa3cf444d88e70ebe2dcc2ac8f6f13260f345bf80ad015202bc0b0855f14a229546a18f3d13d622745bb87ff0ec619745b38e910aae13dc3d182810f35157e5b988e70ebe1a9c1a64559879a2dfc05680af1516226c0b08859145e2e2a2a9c0eb1bdd15367bb80a9015619843298b5316d60f94a4245218ea23e421e6c0ab0a422d6c32e8b670cc2194c5a98b6b0a5a03ac5b78def079a451a290c083010a0174043805b00be15345af865d16ce28b410b852106d628ac5b186610ca62e2c5a98d9d16d50a0610d82808a9b0da467f856f0f7a148620088cf0cb2194c77e8b7316d614b41a68b6f012f187404b44dd96e63bf41a6446d92722fda09fd27f27da1c4c4178795165204fc2d7943d1f3a53b216ed1db0671092632184f7199108ce3b1862e84030da494641e7845e52e46574191a4361cca0c3c1eb0e922ee20b1c3ff258504d6161844482470ff46bd40898cb20222083c0eb0ac103ce16f8da1067226ac50889370af2056437b8686811311b432e8661182e309c62081e716162d3c5c58ba901e6347c20380651896175c61a8c97040231640448c630bfa1f3c8428a35147628fc51c88f10ea226f479385330a6a27b45058d41180a3d9c3ff8815102e156467588dd17b6048c22480eb04420e5c852813b026a24d4344893d161d03ce02b81e70816309c79b8fbd18be305c62081e71896035c7418c5881af102c1a887bf19da3ab415282070491030659b8c61008a317203ac70f0035011659b8c79168e01d4022802d09ba275c6a1844f25ca235417385a901ae03cca1f81f9018209bc113921d0fae01140168d4325ca113c46a85a905ce13744958c6106b20df438b8a1f0002443c6b640c19a864b9422788d50b520114173802d09ba24bc59b8b4706b2314c63480c1143d03ce022802d1a864b9422788d50b520b9c26e807501ae244c4e8894d166e04b41e08359090a2b4c62983e7072e287c3168ee481af2cdc4eb83c1089e233c1ac837d082605fc35e8187161230f421383dd03e211fc5a540c1808a350c97282e7089e23542d484dd005a24cc4d1892f1312244c4b489d706b208b472e8e850192058c04581b91add01d663c8b3718aa350c59b88cf01824b9422788d50b521a8402282e70ffe00b410d8c6109ba275c1ac8ba520b630f433b80752236401c6118933134603cc5df8c5306a2287c0838bed07e60a9414e805704c234946238b070442397406b8e850172157a083c045005a350c972844f11aa16a417384dd122625a459b89d706fa104c7d380c902c615346418bc281e70df4137800081832cdc227835901822e941e091991d3d030659b8ba5020e03cc467837d08262efc0608bed07c20642060c3f30181064659b8ba50782113c1ac839701d641947e48b47020e03cc3928045005a13744eb8d4317da3e9c242943f03f20b640c888d7046624bc3618989121619fc1168755143d08ce6a1844f06b2137459b804501e6041c1e08ba51f9241941cb80eb1846275c5f68fa7090a50fc0fc82d90322235c35080db06fa104c2ca86b10466259c4cf81630116320c2b6877513862aec50c4233968e00b44c4890b045a13543b786da83232efc1a88b4704361ffc945906b00ae)) (q (ReplayFast.packedGroup 6 0x2c461886a100c61b8c0d38c230c3a475421c93ad17ad07ce3268e15025704ac9ae8e948397126424f8717189e1d640588c311c1a473c6238c231952195c6094177a01605dc5eb88fb11fa4e64672831f18ed05de89980b11862313c35085bf18aa05dc6238063108a1b8c0d18c23099e18740e583f32189072e3ac8bed06ae492c64f4177989e315442887590ffe1dbc7d2884705f22bb40bb8bed039607cc2048bbf1a9e39020e5d399039623fa41bc8df0d4223743ff909919ee405441b8c4702fe068c4c68bd7192e12648b287e911f5325e3a880b11862308c30e8c011946127c5bf8c9699470d640588c310c3a13342678ca31e620fcc1a94ca38ea22fb45258c9fa3aa2efc2048ba4992f296c51a8af1161526360588c312132308c30e88df202a06740d3817f19ee311c35088dd0ffe08046a9871718461d445bf8f4d14b628d4281850b19ba086c1d983ff07fa2e945df863301be269223dc1a708f60eb212ec92d131a0972649cf490a46027263cc3e3194931be5aa92650ff131b687891831f0131ae69b93c298d34ff450c4c6185620ab4053427b80ca0fc4057888d052a09ea62cc41b1259314e03689fa989703fc0938ae8986b1af43994c2799ea50725fac66b17e9305e2938fce82331d9408c8212980b1d8c6ba4bf5911a369417c8f9c884735ac4728f9d069e108a5edcc3d0de21bd47578c309753148c5d44bd38ec61fd2593c7b507da2c9a5e1cfc727c12dbe3b18b290f351b8646d88dd0dc234da2eac75910b217544758abb15723b2c53a87a50b9a40ea183c75910b20c1c55e91cd23b60c3c5b792d8860f216479e8cb3112a0c1c7384bab81460fcc6468db0975320ec3ce4b8b8462048a5c4d27b1b451b0e0c986c2970f02fc4684b8398b639746234b7f8e2e3b025bbc811101e21325b9d0f1014d2dbea6d8a888d171a2c34389cf0d52240a5b5ca1b08a601b2092cbbf024a2fb25b3c23922f915b61f0835715762ae455f89c31a86295c2b68cb511aa271c245900104b63b42041ca1d1a863d7c78988d111aa1a14341881b1032061426f85cd00da020a5b1d0cd0f72004a5afc6e11f3a34dc877402799c631f40134b5b84aa012c1f18a3913263b2c141828513ce0b7c3a54b57920a2132079cc4500ca312202dc92b109900ee01d805b01e52d4e02d8c6c969f016c6294b4d80b648725a5c05b20ed2d1e01d805b1fe12d0e01d805b1df52cfe01d805b17a510a601d805b0851029e02d803b014d2cee02d803b1ba5176601d85d8966f00ec02d8dba965f016c70c45cf8076016c2e74b2d80b63962486c05b12192cae01d805b193d2c8e02d803b1ff52c7e01d805b1f251d2e01d805b0e95220601d805b11012c6e01d805b2445155601d805b0aa908ae02d822a83fb016c0fe4b1780b63fb258ac03b1ea52c3601d8e7e927f016c01d893e8687016c01d83428a5700ec02d852a9617016c01d8df893c3016c4f04b0980b600ec7524b0580764d3a569c05b00763eaa564c05b0076398255bc05b00764eba52fc03b00b64292519c03b00b63992508c03b00b642a2071c05b0076038a504c05b2645281602d932093a300ec02d9088939f00ec88049c78076491a4d2c03b00b62c524cbc03b00b62c324bfc03b1711259e02d91bc929b00ec02d8e788e6f00ec02d8736928300ec79f493d8076443a49dc05b21a924e602d803b22f101ae01d805b00d524de01d805b1d0124d602d803b21651b0e02d86c2926700ec72243318076016c1984275807609d2488c03b1221004601d8010920f00ec48349318076016c871490b8076242a482c03b120924be01d805b18d524b601d805b127524ae02d803b126d246e01d805b1281245e01d805b1261024601d805b0121244e02d8912921f016c499406d80b601b2481c05b125d21c602d8c92909b016c495483d80b6393a414c03b12051efe02d803b12591e0e01d805b1c3d1dce02d8c6e8ebf11747ba40d58cde03523aacc331892309430e90231ecd1c765f18be717ca21345ef4717a93e3002389cc5d1802311c5f687511f0d1b6e058908e8d632f845fa8fe3205d15661fe855886330dbc18c462d88e6411c02089c6852302c41ff845d06d6354c24c8291127207a40bc801f063303dc1d642ed86320bb2306c05b11aa1a4c4f0429188ba367a03ac45d0e39010626982f9208d00fe3858074807b1d944188585165100ee5a3803f008200ec3a787590ea22cfc59d8003007a1eb4427862d169e21645a187b1218e22d44668291145a1832316c8fb11f24fdc672460d8cba194c3ca8797287a2a943fc403ba99a00f459d8a6f141a2d1c01d80410cba2cac32990d9165d00f653889c9123e2d1c01f803b007a183458f8b4d163618b4141821b0c5e2c8c1e4835f123518be33083f11ac918b65a38661162e2d3458d83dd07c623347e18b228c1b29c44e48a6f12be2d1c3068b2f0c5a2c8c65183dd07be3ef458d462d968e00ec01e866124be2c5c58d80eb0f0518363298b468baf3784a048ce487f311741b592291bd233921b9c3f906e5052e11f83fd06a21ed491d82a5053a16a49d694b10ab2407402b814b1ac116a61fe87b5047e0d44152923b268a11c441d8cd30f3a1d949c9851f01ee015a26ec05b0d4e3f6c46a86830d0a0ba42ce8185243911d68a68bd4887331545df8c4f27e6) (ReplayFast.packedGroup 6 0x92c1dc805d18ad0fee1fd863e880b22ac1f88653184a0bdc38381a10c3a24dc8118c4918be1d442028a6914ca1d54a16824b077226623aac7070ca624dc62487510ea929963838653115624dc62483f10ea23ba43aac21b16f61d524f4d2811d2922ae33086590ca614b449b8c49182a194c6128bef11562f045d38d1517b2408c17b8c5f03423d7c2008c631476329c505912913d2458c6e8821b1af6300a455cc150cb2194c45589999f06315a128c86104a23b424c6c9df125653a249bc6610cba30544c68bc105ee24dc3d88659187e2e9c2b78a0117de194c5ec8255184a14b47af83571622021430e821b23aa431c3ac8c50931b3e0c49bc65d182a315c3298659115730fc17b8c5f0a5a3d7c8288ee085ef197417b43d994d22a244b289e7122a241c8c34207840e099a17bca2b182a196405880050cc20bdc6248a2f280a194c7af8c250c3a26f217bcc571a3e2f04058800505ee2f6450083f9003a28bc3298fc318a230945f7861d27e50bde60a8ba71a3e2f040258a2f0ca62f041f2837d0cb230fc05880051ebe309430e90c901d6266451f8a37093e0fdc4b081db02821344266810f05ee4d441ec48a78eca13ac3ca436d86da4ac2423c83b2291211668f8000906f11fc736478d933a24ba33cc80314ee2ab433c467383362fda335c0e501da2d5a214c92b16ed0c7647e88f910ee424a17cc3ff16b90a260008bdc84f315047db426d84da474443a87f684ef316429c418190a240ec73e9123112a10a45bc4005834228bc0c08bb5000a30ac0d086e304ee30cc13c8bcd044e196417c801d185e30b47948a5b14ca338c6a0831d0cd62e6c1f28f690892237446f828907ee50745f1431d84ee30cc3718659000a0c74224862d91ba3e946aa431d800a30ac3718c2f0302068413b8c3304f22f345da8c2d1e5229946a0865905f200741ac8227072a0f7c18e42798cb233ac5fa862d0db509de0d08a2f0dc605846168c2f000a30ac4098659119e30a40c08bb515de194c60c8f5f1d3627940718aad155e2ac4604873b1eee3cf452b867319c24b645cd827704f24eaa1fcc40107f11b8e51581a08ce31d446424591844e0d5c1ef83951efe0f0440f85d8896322e4304860f0b22006a236c3f700c2124c2368cba83430684258461b8d761af402d44b590be24ba0d0c61b010b12d4314872503020684042862d80ca1004239862d24c6068c6aa4085810a01940028c2b185a05844f28d168343022425a818100ca1c940d044b5811230cc0028c2b1c1612d43148be30302001432e8661193a41fc70344b58e4a18a43388c330cc22e6c7af8005185606045da83f70cba30242848757179a3ba410d8d0714c6329c6988aaf0c7212d446a46718ce219841f8872504f62332338cbcd1a2e06045da800518561d5c88541818ce20194042865318320604350826f000a30ac577840b119a3e2c84287c3003a30b40b090bb181242b44008a5b1b2229cc54486590fbe3334614859b05620ab42fe86b9162e225a338c65316f606060c0861b8ca630620c0d10b030212c632c8c28830306045e684b1186602140028c2b0ea21974604861b011221642fb92a48c3706045e6861b0de212c461980651d4e47ac19d461b8c36294c2588c33010a19748c6461b896230cc0028c2b03022f3439d865d1812142491885f78ffe33aa258cd1709623e0c61744f3a60223b2258c00520ce30aa0c0c005185603ac32e8c09228228ec6538f83185e060471b8c328303001461580eb0cba30248a08a3b194e3e0c61790ad185a346c5288a0b146a338c687850904de320461482f9145e3cec00e8751011214d43be8e3110b20ee411091e118e6097208cc767023103f63b287671b4e1e2407e81690c8649b42204005800a28bc0028181063b10e45f14181985a19746048d1f176a001432c8c29063a09545e68a01145a1e340c08c2f1f7630ca18ec005145e30b418e8c330ca6197460480050cb230a460c92a7145630ba18ec65d000a347c25840058cba194c60c8c091862022468f8bb50cc22e6c0028a01145a30bc32c8fc317c60f8c279831d003913ce6148c31145a30bc17c836b1b6e3d8c619431d86be121418e40059862347c002913b0039001661886591862347c61482f91ebe30cc279856f000913ce6048c19176a2f8c5e683df06ae09540448b9b0ce222ac0258acf232e086c087845709e61bc432690570a5e186c61688630eb2229c68c85f7126d186e3b1840f218e32ac2a094c889e724647708c2d218e30ba0d0c2f9034112c60428bb5181230c432c8a97185207cc00e85fd185a0d6421c8be307be4fcca0e8c2714de11fc5068a5711fa1bc43308653096230643158ed48873127c6f088fb19ca191c19484f286eb200453f42f99862019404291d71fca3e2c04487ff0b7e0dd423f82f9185a473455e8f3d0c36197461842f99f163f942df837509262f8c23f87ff019e2f340f99099185623c466341f3a1362d8a0e5cef906f1069e1b5925282ef20dc62788df11ba1ffc62a80b102ee126424f8c010e2e072c61e81a703e63e9432a8d5483e721443ac80b118621a843ff8b0300c605fc3718c230c3a26a44f78a79148a40ec73e878305620ab437b80a6834f237446f8837174a069c0bb84a3093e12849898e0903e5069e0bb8499093e1c5c5f68c4f0eb2))) (q (q (ReplayFast.packedGroup 6 0x2f1456d907117a210345ea820d0cba459c146440d8c3a1adc4f58e83102612445568aaf1a86456427281fb1d963cf42b383630a06142c0088907122a0f6450d892f10a21bdc2bc90de87e34ab4318409780a2175c04b80510cba33fc6f087c919ca191c5be40978cc2436c0288a2f1a3e035c314856f00a202c403a8cff00c23f0c00e87ab012e4a9ca0f8bb107ca202204bcbd519220f945de40938126312a03ac723172d0146028800301ae022431486b71f0614b400286f5012e000403a409781ae02243148051000633fc29680050dea18743de8f830ade0fdc46786b706d2025c39981db240a0fc410391f308fe23bc55d8ab9034228e46a18a1d1d7a18c446888d50d0634fc2cc877105d212821f8c05100063e0c31742158dea343c4f688ef062e3b2434281b9166d01d6314801d0a5a001430e83b508da11248a78849154e343c4f688ef062e1a0c34281b90ba22cda028c00301ae022446786290d6e01d41be836907e214b400286f50ff6247432e801d24be45840288ec911de025c24384891dc21ccc886892b15fe43cc62281e1109a207c7144085979203ac5cb407581ae022431486b70cba01d446888d505d2198429680050dea02146088bc9172e21646df90c8810b035c04486290a5a001437a86b71dc22bfc8798bff146a346c51c8d0f14a2259c76483171c6224aa03ac6611562295c5568a39011218a4296800517fe144c37a90c91daa2f22001c0d70c52021406b86b70112000c55c8d4311a21bd430e8a1d0d06167446a82e90d0a061455f8a5715763b2c10a876f00ea00bc26c806d13f6143c76a8f4b1abe137203ac003157628e406b861d27a5000e06b80890dea187433b82150c521adc21991470c62036c27b8003285228b489e840d1d3a0bea001c08911d6213ca7987f10ec6000c3ca879b0fee1ee4552840100e910ce04486f50c3a1adc51a8a3913da2ab446888d505d21a140c287ff0d0616742b588ef11d60c5c0dc884f0fa217445e98432842b197406b80890d6e2e34002861d0dea085456f8bdf17ce17043a88e29146a28e47b68a6d103a207c68789ed10e223bc18b8685037224ba10ac0d701121bd430e86b7042a2aec55c8abf1472350c50e8a5711a22e1c46a86830d0a16743e7818505d212846318ae7121e1d444f189ef1f0e0d5c22c421581ae022437a861d0d6e23bc475902f08fe213c00e8215146a28e44f68aad0d061a144688619170d085604480d70dea40bc00e88eb109e23bc23f861d0d6e172c3068215148a2ab4341868511a2186646a856b02aa1ffc2248f048c1b2164179421581ae1adc04486f511d6172c3e78fff062e18744458215181a4aec7648631125e13ec5098a210af21a0c86f89f310422ac417488d4842b3ffc37a83170c3a318c57387511d9208522e5d06f18c642d22e0cbdf18c62f9a028c6b715762ae455f8a391a86295c1798ed500a112866068af71daa2d3210acb1512590216296808481af197433086290c1a085461d80d7179e18a430e86ad0b9631041fc801d145e30e42e084a117ca4fcc68f8bb68b8336a46939042842b035c5e78629173a302c579888b145a3e0c61b8c710a5a2edc0028aa90ea2012c30e90431ece26f451a8a3b0436087c40e8a0b1fce488403c801d161a288a06bc629042a035c29686e281af17040448215173a03ac30e914701ae28d451f856f1a3e338c6a08be51e56086c86392028b8328ac10ac37d1876170410a40619c760fdc3f3863f00c217ac799421598760854044460d8a5a001206bc057173a302c06b8cf88b97198410acc0b0c5214b410a8004894318a42968c291816085462084a10b8103ee31480b1155203ea2e0c0b1185218743148aa9197218cc51c8a2f155a172a250c3f1057b0af405542158c3a1ab46e08c3715e6222c8838215173a222c88388e70c3a1ab46e08c3715e62ab455d87e5229e3c4c3498f7d1e8223b440d8c3909421d8c3198a35147628fc6718d631a82128c00e8f391eba36dc5e78be506aa3cac22b85c1169e3b022e0cb9d15e6012c4709311165e1eb2251c4531269128634986ad01d603a449a860c842b347c5db865d181619845ce86ad0c3a28e45ad863317ca32e47e18ae481f7198420088cd1f8618a42968005145e0fe407d8a3919e6085207dc3f9003a28bc3308401119a222c7e186290a5a233c37280050f6e2a2c55693b9229e3c4c22480fb1871085600e888b02c218a429680050c3a1edc2508aaf1e7a4ee41af88230f420852250c88b11a23c4c8aa8ba1042b303c5ad8bba81f710044668095094251ac1d5819f0f22085412080fb293a43d482780810142415c30c878f0b811286200852d000a0ed41b7819f0766085412081db14ca022453f84a109464d749bc4a7f91f649242654a658dea3c64817419fa50201ec0cf4999972e2e645cf8e25173a1a8c787418b8316118c23649378fbe1f842b985750ae20ac415982ad126e3b0451a899910e21abc846499980d624bc37f8e46926f0d9c20e890711ea1bfc49748ab94e63b043ef87e106ca1d562ba8571055a2d5a202c61d0b550fee485899e80bb197402e42f782de11020d0cab9143a2aec51c86af0c66060c342405d8cc2194c61282f70e0e068430e88ab126e408c60a8c4918be2e9c02b840517b22a4c0758635146a338c2b08c0307f6) (ReplayFast.packedGroup 6 0x125437a807311ea403c55d8ab9088a28e41aa8a9505f5020e32c86530a5a001400c80610c1a307c5d98c21283a29a46a1819900ba2a5c32e8082833330847f78c1a80070194106805d0112000c7f1929c82d33fbc781941c8107022460382471836308400c8161183e14b40028fe3148e23ac02e8abd1fca3cf472f40198cb2194c29680050f9e01843068413003201747af805115d6306c1c88bb319b6020c60e81690ea22f2c294835707be25346108e4901123f8c2c8845708aa17646c88d430782437450f8d07196e1894426806d133624144fd896f121a143415c856d062d020e00c805d00a2194c1c88763081e28bc0448083109e21643fb891d18420b0c5168243218d020e00c805d00a2194c1c8806119b618345d98aeb0a5a00147f188eb15762ae476581990f621eb476b8c21117e020a0ccc0730032017402886530722103c3b187950f2e3d1c6db84ab048505a600c805d00a2194c1c8852d06d611747f3946b1f1245a421f875f23e206640bc823701ed00667f284ad193631ec0b488c918f629040ce8c9b00ca018421b87e908860cac00c8887014217ac2f484ea803321ec00c443798f6290432988f1095a326c0b483791d5610dc3b8858b0ff905a6463816889d719343308e14895b3f9464d8c7b1cc606747c544ab918e0de4275946684334ccc67d4019895a12ac00c40618ca601820c5c76b0431018603089e307ee28847ae406180c2062c02e808900a2307c296865907ee18fc7f1843093b7404404047eb93b630820b4c7690fd605a42224a21a1fa1da462549e383160174028839081e303c41cd4995811231724b3c5750ae22d5a49cd12310990f5e1b483d725c22ba2334c8710cd124763b58e548f171c7c3c58e1a91c300444c148cd8eca3302458c0fb0aed22be2fd884c91474cbc0ce8d54800b001461848a18f4e1eb43ad8538911f3cbc78f8a4c90ff20bc67b8d371986147c5b7483f96be4e1a410c313166d14ae42d852a901317ec8c847fb89164aba122c45d06d60ec41d683fd04890c7618e8f9b19c91fc61b483eb02f6352c264812921e91f9e2398fbe8fcb4ea459b47c98336007a2f9c5f310b6224a3e1c1290c9919ce33984468f7b29d43f147b99142228c41f8d6b1a6e1b7c75c47b7a0364f8a178c35105e11e8630887b3116514862908d370dba183c41f874d098a22e2290c5210f4235ac4578ff48f43183c94d93e311622d12290c28d11ca45cc6b540ad85920b0c056801b0b024bcc29047919afe40045a14771892a3dca391c81900b51c761a883fd09951b8e40e88708d573f14147438b8ef60e2c469418f831e278233cc49920150dde20480f502a508661bb82188c33126c26743158ea2242418a825c8c1b194c30c865d0c1a2f7a30cc6790c322f840288bef00262fa43ac80650cc22e4c32c852d1db22f8c30e8a8f23ae37245e246798cba2f9c5f0805117de01942968be30c3a186433087c9140244ba317c2ed088518663298be100a219642968ed917de01945f1861d0816347c4668be70f8618645ef89bd145e514230cc7c317be194c306cbf117c201445f7806517d619645f2852d1db23f5c7704181a0761e142ba818084eb294c5568abb1eda1cbc46888d504ea168c50445cb9a86287495c45c584aa31e41f1804b138227144eb8d631966109c2128285275205741568b048b833e647cf801b19ca503a2d2d1c918450726304860f10fe4d146a481c903de2654686459d83e20fbc22e84930999156e43e8ce48a270d5c86844d9812226c225dc5710d561a0a22cc40914d50bce1f5860f0c1232345fe428da76a3e5a135c35125d509a635d888e833f0c5c59b40fb9216285206bc3b30756067c1b74097873226cc4dd8ec11a621dc431b408f8a1240c203ac26904d642ac1948fa880a3196432e808f012e03ec5f5807500a202c4002861d01ae12ec5de8255051a00741af8a2f02c231343ac907527d1035e07d808f1822035c330809717d601d402880b1000a187435b8c4505e63c3c3a8850914720d541af8f67155a007410d914f0892156c83f40fb80a228bc32e80d70d6e11646078e83188601d404b84bb01f6014222cc08f0cba035c04b92ab155e3cf49dc80d70d6e014405880050c3a4aac5568a3908b23b2c32e8075012e4a9ca0e840d181a12ec5d8446d9d9619e222cc02f005618da206c751081910ce2e285d107750fe65ef8bb127e6303a047c075011e1ef4500428d80a20fe403a408f80a228bc028820d003a025c05880050c3a035c35b808f217602fc8ba871c811f28b403ac0511456197403a80510c5228bca0f4075851a025c02880b1000a187406b86b70cc228bc68f865d171e023c03a8e4b2192007451a8a3b1a3634c424c8ce31e7a2944018931526f9023e14680511a3e025c3308b8f0cba035c3148a2f0162001430e86b708da0834047801d089e392c7468b4910121eac5c980ed01ca1d646ac92111f822a9c4d985330b4a24e2146c433051a025c02880b1000a035c32e84d9181a3114953845889b3187435b875109b22ab44f58beb1eca304226cc61d147227bc1ab85c0894327b44bd4459945e310a219c28d012e014422c843308db08347c64459945e42ea219c0510162001430e80d70d6e27bc556820d003a113c46b8a2f017d0a3604b80510162001430e80d70d6e)) (q (ReplayFast.packedGroup 6 0x409c18e83710952111c04483db01620744042943706e212a493b408989520dc405880890ce610fa044c371016212a404480c7064a047206bc7651191031e3f782cf00f62fda044c4a906e202c406382c50111031e9d9808481130a9c6f880b100ba33949a9884f0252006c43b8003189e416c62a8f1310062a12042c43f0f92111a032c35d12cd01760018c5a80a30de417b40418fee02b43fa401d81ea0362009c00316063004627815f02b6259a001c6530cc2004c200800300a201740328a0108e6007468f80d70f1e33aa00ec6590026000c028805d00ca007451786da803b1964001805100ba101c044801d1ef230dc7d180c6803b004c001805100ba101c002861d010a11cc20086708007021432c801306fa000c00e8aeb18362e640208065145a3ab402e8ff3183a2ecc2968aa9000a03cc0448fe314da09d439d8ecb24c23604a708107154e2ac46878a5711de3e0449a4107800600748e0893f10e223bc4978abf14ae38c2079c31d0083196460d8013010a30840208995016200145008a2f02c2307c530833b00b9010604285450cb2091c61080130006010402e84071402223413d832f0d622af479e85f71139010632c88e7010a15141238c211732306c5758013000600742968005225606945298a51149e204c401881b10323dbc6a18d0f183a307c8e086b10ec6240c1b4944113f24dc45d940319d1239da009c707000a004c01887250ca62f2c02086f10dea1bcc4ca8a2f01e6041c704843911f219849cc84eb02561932083cc1d145e000c00e806500ba3d7c22790a10cc23e0c46b8d35174503ce5178fb5183e000c00e8359010a347c3308bb317320f94079888b00ca15bc02e860d19b6030422785c514d220da079cc1f184210e447e860d08fe309a020c01300621c943298bcb010a000c00e8041183a041c02e8f5f0182113c54480f3145e307c05f8f9511ae3084556873b1c823e0c5d940f38026194c5e5805d01e600c2083c08500ca30840838a2f210a02243508ee0820f01946108085000a307c0b08891020e305c044410780ca30844488161183e1c943308b99010a15141238c1d1fe6000c00e835915d6001421c862d0c1a112469b83e10b2a3dfc5d9840b0332044c7ee87a50c46041c534411387c20214001801d06b214d42998549020e3d343bc8a690c4a329c9f489e70c022c7c089893103be120c0e1419987c20214001801d06b2066468c8533020e25644e08a6915124fa444b8113065e0f1c0a1847f213d041e6c883c1198a2cc483287a904422d5a020c01300621c943298bcb000a02142a28041020e017403286611a3e07cc123816117322ecc02583a708720dec68c43a78026194c001940686f72ecc1f28c1f010a05846108003003a0d64575860d0c92336c76b8c270c4a08245388481163e0acc10e896a820f2f2c0028085000600740608991140e29a454480f3145e198468f87ab17322ecc7ca804b07ca308422d856f0c1a336c3008209050a0a0c1118b0481e7000c00e80c114a21c940428545011244ac7c18e5a80831c940428545000600747da8a2f011207cc02e8f5f1cb6462c7c182468063004c32c90a280270214028865900ba01940188c3b00060e9c5e78629000a187400e8661173a32e42b08c371a3e004c5db8a3d1872012c1f283f70eb235647ee8a9512ae14bc53481410bb2299ca54403180a2017403286590c52001430e80f300821fac5ea8d31145e10e40184041808203cc51780f3010a001435186590c5218742a28003087242ec8b389f11f8234c4284863317a2198407589988083014402e862901e6347c00980050c3a0194001843922ce183423a80850a8a4e1c35186590cc22e3c4118a7d01d6475410d8d230e9e11244648d5511ba0dec0d1804111963342079c0050d461964001801d01121bd40798845018d03ce04486f5010a1a8c028805d00ca1874001801d18c6346c5288ed521e6041c5ea40c780a2021477080f2810b000c00e86530cba301c028805d0cb201942038c11000a483404280891fa2031c5e488590002430c68f8436818f194c32e8c0700a2017423984010cb2302c0328c11010a022420380051fa21a8c906885911d62aec55c8abd157e28e450e8f3d14ae18c48e3868315f6031c26d859925de33a42a340858ca61974603805100ba0194517808506762802042ca2f0cba194c60380510cb219845cb8003003a185c1af83b500ba101c0028c0b0d4648340328c11179202141f08d23089218b468f83f88c2f10e430645d98cb20fdc46380ff20f634dc8658d5511be068c02040d181a23a522c8c6f9165514a63ac91d4895b297c20744ab8162001221bc7511819103e34586a50d0d0f7e3f08c610fbd0bee2978d18846f1be4536420d9c62271a089c25904b61d640888113163e1dcc77686230aea13f44be8a6e84130d7c0ef8113090605741e489c3128506663c2845b141a29ea0a6c04b2369033e1048eb48107053487a4061a6b229a200cc78d0569000e329801900060184032805d017e014410680890a5a3c2460c8e2312b5018600c81610006194c32c865d0a5a018402e94051ebe014430b40618a5a0064231862c8007347c329852d0032018432c80030cb21984329852d000a0064030816101061874028805d019e118c54b8eab1fca2214451808908fe) (ReplayFast.packedGroup 6 0x1124378800310911f2e85386430a3605d43b38f5c8f7f0d645ee88c106aa0dec19d8a351a3628e46878a7314a22ab471888d50f7e1124475843f0de20a9c3f1837f8ad6185a13fc68103320d645ee8085132a124c02e870702c2230c0ab811306f60bdc19d86a10f9606947d78a351476346c51c8d0f1ac6294455684ff1c62235495e87bf08920dfc1c28b7711da32ec4958fc506260c24147827f074d1f2e350819906b22f741da816106aa0dec3ff819f05df124c36686d126660754040843f05de0afc4668174833f26541ae835b06b2017440888c306761bd43e589670d0628745288ab91c6213fc0cf88ee8f970174461900508ae2a9c21c89ed1f711a063ff8fe50d022f723e4ca350dea34ba3e2c51702551ec646186f523c623aa06bc0d702e912862508a348f57124c21f863f1bd2132c7ef88248f531b2404040cfa2d2368c067478f813e033c7ba475382f21b2238cd4251ce1055e3b7841102ae1ffc7f28bdc8e2f36141bd41578ede1c5c20887ff0e32055a160c9b7127621c4160916d0442250238cc37b132a1bd42e3467f8d8e161c00d463787ba0f9487381608b8f237446d86c91a6d0b060768a39136e18dc3bb916c82af1ffc17b876f08221c2438b867f0d02265400182c119d609ec3a98a19157248cc4eb8abb1d9626dc2428e4715822034405833b033237f41d385c7127a21342268fa7016610940ab816105624c0c4b2824b163e15340f945c78ea60acc110825912d50b063b7841106760bdc1bd8753101a1c5c4ca867f0ffe1c2434080030e3233ac0cc85c7118a35644d48e471a82296c659847f0f1e0b041d382271a0e02948b6824b005e4e146ed873187ca05822e3c33b06f61d4c406871910161ffc30f878f0056250449e89ff109a1ae42e383a7058223d455d8a39136e48e48b645c78d72187c113916d137226cc4dd8ca71966343c52b8cdf014a259447a824b0a7211fc2e393850e6207840b0478f8ea60acc110878f074e093c8d8896b14e11e3e15982c111ea2ae44eb878e85830b0436488da8f1f3c8c21247198c3a1a8c4f78e47148a121c2448b730d051a061ac8ceb033119fe3b784110e321c22215ca1d14ea10ac340867f095910ae50e89d708561f64159840e8f1b136c77a4781991a4e8a3afc61725fe00123a7c9cf120510b64618681085912b63f186830566188c256471b943a275c878815b19291c666a881a48e2f1dbc18e87088e2b287438a85750d051c5650e8a1f12f60d9452f471381be00ba118c3ed06d2238ca5883ad08f608c411d8f9d13d11c2617b82471002044a383c2f71006091a382c53904af27fc501890704ae246a381c75910ca3422376ca1d1eae2a541b1896701e91bae63282788b971ab430e85ca8dcf187490f914e867b0d646d7432796ca0c9c0bd402d805a227216ec2dd06791b9601183ee8d170fac34540f5918603d2020c91d00811b6e3b1919c84cb01ec13246778cee1baa36ac6770dd91b4e33b86e6804319dc010401f8cee007a0bcc67702f105f633b817c8d3b19dc37240058d3a001234cc699000905d60ba800482d705ac00245898b120012366c6cd00091b4636880048d9f1b5400246918d2200120b3c167000905b60b6800482e705cc00246cb8d9e00122c1c58300091b2636980048d8f1c6400246b18e120012352c70500091a7e38180048d371b2c002461b8d9200122c7c6c7000916362c680048b0f1c54002457f8afe00121a6c58f00090c1e2c380048077200c42885fd11262a2453a8a61095626541838a871a1e23ac37d8ec915163dbc6d58e7d069a0b6c30d83ba805b00b401d40f38d7603ca34ac851182d1a2e1b491d884a3122c12846758f022cea339ccb7127d068630e81a08947114425140fd918e03f202fc35900bd19c63da8e048977187425d466b80fe31aa015c02b0cd50fbe1f78b328cc300b4591465d8f763c2a017c02f163508ae016822a8cb3126c92242798ed209e209fc763027d194e0168b4e8c930dac3af463d87d618f2316d26d22650ade19482b685d70ff468140ad859602b2173c2e705d508ce41982328c2f1a54002460d8d360012305c1b11265157634f80048a8719342ee855d0a851806a36824705ee044c74e8b01199917de123837b230a07ca2ecc7650ece049a2e2c113132a216419d81a508ea366430f8941135a27fc29c85c721391696090937a8adf03fc09383da803b046c00e453187a60fac1f98000808b40bc0228ab88007000c298454980061692092c0030249151e0018bda82ef000c0bb452d80062e0a275c00316fd136e00187168953000c5a9447580061c4a22dc003190510e60018e3e886f000c647443580061c6a0e9c00303a505c600181708823000c583414980060522205c003285d101e00194128803000c9c043f9800651621fbc00327e90e9e0018bbe86f7000c61e433b80062c0a17bc003189d0b16001841084f7000c5f64247800631520f9c0031825070e0018674834b000c611419980062f5a0b0c003174904ae00187cc823b000c3e241138006311a083c0030f95010e5be849b008503d634186890376490a079c81d26b2437c5289094818f046c32640b19a862e1a044c60b0ad10216254837101120f6c0428fdf16ea0c841338089204d02161b884a901120f6c042820f064210d43f740858112))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c9231dc75919d227bc50f86fb0df22aec53487e5220511e61578bdd074e0bdc3ac8003049e06940bd837b04f60954215847f091a122c6a689191ce21874310861f0df229a4538892f125a12a41e08a751392284c4a98e51054e07e40d38199024a4b7c795811488570e9c13d93ff05ed0abe1d382f7000613840ab811311ce00041f58369197a024a127c8e702f6055c08982f70ffe10ac02e87071022203c1278bdd000611e415787b5074e0004a538f1b04f511e602e8479029606640608ab9220631cc23f827b0bb2212a23cc8e7074e000423c84e1a94e09ea23cc8c70c761c7a157c4ad11ce01741bd87950a460abc1d3800106de41cc82a83dd077e0fac13d43bf890a37ea157c33b029619c40cc817f018221c455c91031d9201aa127c42b00ba1c1c0ab811302f60dec17b800308f2017440788110ffe0abc12783a6855f1d64209862906761ffc0a587b5033212b41bc82af06be02e40ba84e115762ae41df89ee89c323ac88186f108fe1a6422086cd26650efe3ac880f1022350c53a900716ee244c4cd862709c613841df435f8ece3362157c199101e2044314833b0ffe29a46a18a95200e0abc5bb800b001e2612127c75900ba0d7c659824f135110b615381a6849f18a419d82af0016003c12742af99662af447586fb1d92440c5348a750eb2104c157801909c61f8a1afc7591ce23b5c21642af8eb2104c19d8a691966350c53a8abd11d6440c76486f10df600643f18e510ad6286c30b806d06be401c0cc4019861e0062127c7590c4e23844d38a17049e46c448c8a690df61be453a82af125d11e63ac805d06f60cec37a8fcf15762ae455f8ecb14ae2a5486e862508f20e9c76b91b104f6241401a8b771f02058223cc6a71f9e2ae46a188d50892044c0a581990ae611e44d045738ca207ca256c7650a361e5223ccabf14ae1a9c37a833b0ada1ccc13d81db09260a3a215c1570226455c215444d848e0bdc1d38437283a10b6125827b09263d741b885d907b510ae3ff85c706f61bd417b88630eb210b45ee817b06761ffc6a888e3048e53cc2248807100a33a42158ab8885b2f740ab811305ee05ec1bd86cb0dea3e7416a847903321a8419d875910c6354412388051d622ae44eb8a1d14ea12b450f87d90ae610ac216844d126919de3da823f1b721e2c3ce466597ba136c1ac8b2703310db636787a8852347c4067419f86ae2f74042827a82f7055c08982f7033e0db40d2829117ba136c18c805d0e0e19941bd805d0d6e0d640cc83f50bae05ec4ca847f0dea19dc477466580ba0694255899506f61adc1ac819907ea19dca38817a8633136c5ee835903320fd41aa8473015e38b411c86e506310a460cf835502ae044c3ff868104f60d5c0cc917d08ba0ffc5b3927d063201f414888e30f1e1d4c06742918d0209ec1ab819902ae044c0cf83ff1f960e9c1b681a5118623041bd82f700ba1adc14889950cca3daa340c035033d19de46188c115762ae451c8d431d7a18cc46a838703310db632a819e861300d413d419f86aa055c08987ff033e09ec26d8357033211741b683090d4211e402e870706be20043ff81570226067c26d827b06ae06641b6830908f20174383835f06aa512c33b87ff02ae044c0cf84db04f60d5c0cc836d061211e402e870706be1a8422e807f0b762aac3df895c86bf1b34368808104822b2c15f8515119a0262184c36d02ae044c0cf84db04f60d5c0cc8fcb074e11741b1836102c20d541bd82f706761ffc786805d0e0e200c408868109562654184835f0d7a2ddc48284d50fd2110400286990bca1dc23f4c16d02ea1d9c11c904d057e2b2a184c4ab132a0f8c1bd86f10df61be434c861704aa1fa43d98f6b03e629c4659804b123e2af4142910306122c123f4c16d114e41cc3b3817486bf0bdc407835706be0dec19d80031d3a212455f8a0914ae078461a4681833e09ec1ab819909b61ffc786805d0e0e0c7417b819f04f6136c1ab81990ffe3c3402e870706f61a9c407835f0676265437a8681000621240c28a0886db06941bd819f04f60d5c0cc84db0ffe1fa4786805d0d6e1c1c0ab81131f960e9c22e835506da1fac1d88801819e1efe0aa868186f60c744ca80030f610db60d2837b06ae06643ff8f0d00ba1adc17b880f1022055c1b1836106be0584089833b0956265400182550d021efc37886fb0df2440c34c848b06d91fae0d2837b00ba1adc0cc88c30676036c8f886331aa628e44ca82758dea09d23f4c19f04f6055c08984db06ae06647e583a708ba1ffc3f48ceb00b91fa635081a502ae0d5c0cc836306c20d7c0b0811306f60bdc19d88cf1022203c34e84ab132a000c12a86810df61be43df910308fe122c6c1836d895247c426a836d02e91efe4618abb157228e47658d430c6618c46c588d509ae2202340c80f1d3a212455f8a0914ae50320cfc15702261ffc340805d0e0e067c1f587bf0c7602540a580928c770fac593863b0f9b2aac04947bf86aa0fac0a5871f012a024a38fc3eb20aa2f0c291864304ff1c7c78d419f8d020174460835502ae044c1bd82f703320d645ee80850926265413f819f0d4e1adc0d287cb000a111c34c856b054e1bc400188f71d39067e13f868103320d645ee8085132a124c02e83b502c2230c0ab811306f60bdc0cf87bf1c7206943e58cbb0d32) (ReplayFast.packedGroup 6 0x55c0d2833b056a196c0b080b3137232cc53c87591aba1a7c34c8281154236cc6c543c78f6a10f215bc6090d4a1d3215ac00f0956265413d82b5091a122c23f8199001a012406a8e0d00ba1c1c17b833b0ffe112422b8b771256170c15b81f10fe6006c1dfc1730d621a6215bc2b700360b440f582c509990ade2558349099607d416242b58ffe003402480d5001e383402e8707060609ec0cc83570956265400182f71022055c0d2833b056a0adc224845711da3b445bb8abb138644dc1e383bf02c23cac08881f712090efe255899504d610aa181c19904f604941f087b506a205842f0877117290ade1ab8e0d00ba204415a80b301d10ad6255899508260cec4dc89b314f2343c63e88f5078a1bc48938281917e188430f86170ad61f8c90081ff07f503560078049001a1ffc208861b1de502264f3893c80ab0c0c15a400f8092003c140805c801f0bdc0ab8049034a204415b800f00aa0cec5bb896305ee09ec209861d0d5a26541d3833b1ed61bb45344055856e26540018707001a003c1d38157034a1ab417b8811017e233c30e804904f60cec3ff817f0eb20efc040805501aa1ecc04443d58e9603a632d816081ab183c17b8759074e265430e833b117a22cc1a48a5d003617ac2f485b501aa02260f98d4d1ed60d84534865b1a361d2c0b040558c1e0e9c0d281db03d607c40b0805507c603a41bb87b30a3e1e8445e8089069217a400d43bf82fe069430e807f069e1b5419881db03e205841f180e906ee1844792437782c2069480681f286632b1c6e790250962006c45285df0e990b463da835103d636246e7400f8e0e02fc3da82b7009200343ff835120d6362481293330fe6003c0f78dfe856f1c1c2e08048853f338c9f4404982ae069413d800d05ee0cec3ff8bdd09b605ec168841100ba0a7c255861d0eb23b044f889b313e60adc198835102961a340cc909300922e540b04331834a12ac30e8d4d074d0ade43288670fa20f54947429f85ee0b4402e880f1022136c5ee8157034a09ec19d8995090a0cc435682b715760a7c2298c73205e344c5bb886b0dfe24aa198c00d02ae069413d899505a20174208817b09b61ffc212869f0662157434c858f0d3602041bb834f0c9a379c32d874526ba164c4aa433189b609ec5ee848505ee0cc40cc814b0cb6000c1d3816107c60efa212c1a517ba121402e8449084a055421389d913860cc40cc865b0b52058463c83a6884b1a7c5ee848500ba157434c858f268a0ddc0cc80c11382109221ecf6b074d1096212864c88770f840b044258cb6043c0b083e1078d0dde277916a86632f740aa93eb13b2196c4db804902c10b4600687ff172223720bdc70902f6003215bc61d226e27bc3b087d70faa297c168429f93b22aec213842502ba056c3e982b1109a23d437e892a82f71c1c706805c82af193c00640d788fe133c26581f10589003e13587b506a2335402b902506520a7a006c15702260ddc383805d107e0bdc1bb8247100a201c383805d01ae2654255817b06f61ffc0d286a3001a07cc00782470956069430e82f710a21d640bb8ceb08c60664053827b09d615247ee8a3514d214cc31989e70055029e6f0849f1c860adc9c2400f8956069430e875906f60cec0b0817719d6112423181991aba2f74864827b146a37844f680a6801b151406b899502ae05ec25582f706ee091c403880506f606942a48a690eb218744f78a7713e227cc7608a350d46214419d8fc10c6610ec37b86f3087a0034007857509ae1a243f187af03060c34198443d8a1e27d44fe85391dd910ee30e868312f615d4287818318a510a66cb87b506a22eb43ca43d582b60574214437781ae0d0618e8994849f1a0c8c18732814f12ac351861d0de233944bd868321e20c0c0ae80a6847b07b41bb41f58f6a22f481288b506560c94221843f02da231c709867081af1ffc0ab811302f6093c0fa84790c760bdc3ac800307aa118c47186cf0d92020411e83410cd619fc15382bf01ae11fc21d91030aba2ae42b587bc81af10f446380d7088110f646487970f3610f43dd943d0ab90f560ab811302f6093c0fa847905ee069431d8fcb0332000c1bd805d0dca09ec1b8849307e60f5425284e70bb204a4093867f0fde006c2c4816d0a82185c81484f48dcb1d6419d86e51572440c7648fff0916246c495892f14362ddc95e845701da2ab455789b7226e27bc53c839b128207e472846e5901e204419d8d43152a4af45bb8871127a1b948818ec91ffe122c49746e595763b2c4f3463b97ba055c089817b049e07d423c82f70eb2000c0d2837b0c76017438386b7029606641fc9363089e2abc310861f10924b4c53c86fb0df21a0624386368c771ffc2e34637923612a450d932688f30bdc38b81a4855f4cbc46e86c9266107d61578bdd074e0bdc001824f02f6055c089837b08f20ed424983710c7607d448c81130496082c1ed41f5834a187c31083b517ba0dec19d86fb0df220f40fa8b370e3107d60d2862106760dec37c861f0df620f401a816106e2124c181863703ea15140e14637854e0c3c92b843f00ba112435b92d283eb07cc378861d0c3e18843ac833b0c6e362c5348a750fc639442b58a1b0aba00440b981f5003605d429f8765204118de378861f0c420dc419d852f29564efc4ff8f39120e066499b8637043a)) (q (ReplayFast.packedGroup 6 0xa1c0d888bd204a1d2430c41b1850e26543508629065e0d441a781a90cb605840d8819907d62cd40494287932a1a843da865b02c20a34197834f035206c40cc83eb06d20eac11cc239012506c630e83a703e6012c17b875900ba03ac1f281bf17ba124c8a38a37146a28ec0ed8ec11ac61334143838503610a363da865b02c206d40df8bdd09261d1c26741bf874e0f9407581f300960174060844f12b20bd20dac1990e8e39ba0d4c58f0d3602020abc6570019035e006800f0ffe035c08484110cae06a410183a724162654001810900ba11240f9865b02c2012c0ab845f08de2f740cc80c1051a0f944ac8ab9091206d447a41578c52055c0d482030cb605841d381f324162654001810900ba1a8422482f70102163c0df81b11dd2066423e80eb0c7e451c125829f146906c630e804b06760f741f5819901d6451c6918a37146a28fc1ae835b19c625849d48d5f028206c458f41bf8406196c0b0805d0892086c3c381bf05320f741f5819901d633f48a342998c3a080c14c84931e3611f214cc3a703e6196c0b0804b0c52050c26880eb07ca076c51b41bf8692130425b82072a0618fc23e41578352080c905810902ae050c1be8299010211f42dd81bf06e21e7426082cd07a50a661a787451179080e32d83f30f6a41ac17880571912020206bc325001a003c3ff920b02ae035c32d83f306a241ac1014157893612dc81240d7864a003c00687ff01ae22cc45a86090692130478e801a81af1ffc006800f0c52055c0a1837d074e482c4ca8003064a112452e829906920ca47ec88bd1b12035c0b0861127c62f7407583e500ba0d641cb80c113660a3455c839308b6394a14cc1570092003c00687ff00362d8401b8298864b055c22486290092003400787ff0f6a1ecc1d381f30cb6058401b804b17ba0a64646814306b203ac1f291991376257c17ac553028206c4146c3a706b246644dc8a7919660bdc3ac81f3051a1874310861f063a1c0c9d48995000618da0a1c19907d60bcca4095030286081a14ccbdd02c20bdc3ac83a70892028c30491730e9a12e426184c5210222e485b85d90bce183430e828d1e360662146c0eb07ca0cf20abc00f009200343ff84110226118c2398d370f6e2f740cc860f03d607c425c84c3098a058429088bd0cae03ac0f9810700ae139c2b0931d0c3a0a6c14c8ea08093003400787ff009210445c888e51f2e1cfc39e828d069e17ac06acc8d099d01260068e0d001a017402487b5074e035434f800f09360d247ec81610ffe0bd40a182f30e7a06641f2815685eb003c02e80490f661ed41d380d5001a1a7c0f9849b06923f640b0804b0ffe540c0cc83e502ae1a8439f84cf03520bd40d286d501d6187431993b1147e0dc485f42f58e7e126c36b82f5119a43e42b7415783320584006803717ba392c0a2c64f0349035601f800c8093003400782f70ffe012464680d5109e218c45a899506922fe206ac00f0ffe00340248c8d05ee01743ac880f10221bc419d870f00360d247ec88bd116a058430882f30e7a1d0c43c81f3033200dc9cb9205099e26545ee83a707ba11240608a6915724fa46af870311ea14cc24489350d3e20f407386250679012630485eb116500de006800f0ffe0dc4249803700920efc65d843f02da0354040834f057612c400d85eb053103562498371009210fc1df860f01aa006c35280b38afe185a024c49306e24ccc30780b3088e05cc34f80d70c2e050c2bf801a806f1ffc779800f0822003401b8ef3010a0dc402487b506a219648124049a666183c7798049033201740b083a707ca035c0a1803f0e9a076c32b864f03e6069402580eb0c3a1ab451b414386920ca445c40d7a666183c24983710c7e0f6c26186470e9902ce999860f016603561a48325117102ce22f82cf007e083c3a684c30c7d00de006800f0ffe3bcc208804909260dc40b08cbb087e00dc1a78349059e3f7c3d583db098e073400d803f1a0900de0cc8493099e07bc0f5801f0926132c1f983dd099e07ac0f781db006e02cc45c860f01020aec221832d02f20f3c3a185428167028c1b88ea1064a0f6c2218179267500de1d38ef300ba124c1b8801b0bc2099c3d983db03e6043c02581430c9e25640d28d1b006d012624983eb08ba35ec265824104720d2416781a6801f00343ff827b02ae012400784ab132a0354706805d0e0e000c059845d01ae0a0419881448503163c34d8bfb050105160b080d709560efc0a286110f4222f418f801b0d4a0a662f38616828b3f2c1d3825505ee07cc9f48a6f14e2257c48f8285065e36240a240d79f960e9c22e836b0956265417b87b3078e07cc5388255123e035c14c807d00fe0cc40b0804b07c60a0c10d83b123e227544ae433188ba07c41ff82b7056b1dc4266428580960f8c142429981ae0bdc2558995078e29bc4af87b3028a0d3c1a48081077e07bc15b801a828b07cc7e583a708ba0dac0b1833102c2076c0f7804b07c602040a282410531035e22e836b0956163c34d8081069e09040b19439067e47c494084b10b2622242ef855c81670034024800f01aa383402e870709562654001827b05ee1ffc0cc8357060602cc2c7869b266602041a782810f6a0e9c12a80d71aad0a062f088bd0ee22d12059c27b0332003c2558995001a012406a8e0d00ba000c17b88110826) (ReplayFast.packedGroup 6 0xddc32d837b0bfa09ec08982ff132a01bc19e88bf03321ffc17b946d282239dc0188a8b15122a1c11082290e7629d468787790fc238842e78eb086ef0bfc0098406867b0bfc00984070cbe07cc123812504f6004c08982ff132a196c1bd85fd025a1ffc137806f067a281c5448ab91cee3ffc42f946d1256426449181d326e90cf6009865f03e609ec0cc835702261ffc50f90bb213206940e9833c867f4d64528433d9b22346c8fd915c80df1ffc43092b515722af453a8f3d1cee22541bd832f060a3334975806f05ed0bfe25580130cbe07cc13d819906ae044c3ff8655034a407c44782f6856b2a6c1bd42a38ca206920ddcce3077103ee2a2833b0c42187c2ea83d91b2229d4918877b1c42088407d925483370d5c50f8ec113523d345448ab914b629e444a8eb118e61dec59887e11c42476c0b3c2210b9d03c630e86f51ea1026e6c88d430715004e009876f04f604941ee819906ae0f840b082a3132a026c1a888391b4e20ec413805d03da0cf417b817f02c20cec3ff826f02ce1dc45ee80c1089e4b94a238b39157210bc55681bb055a0acc15888ed1a2626dc495892f0fba251c4c389ef045a250406480f082cf07b41a887ff099211244698aa71a1e000c476409b8546265413d819907c205841ab80130ffe04941ee82470136017405e837b02ce07a40f6801b22ee0d1417b946d1c46066c5538d0f1ffe3ac417f86f11bd618b42d9861683370174469840108921dc42654167813601740cc80130ffe0f740b38ab91a8603044698bdd08920ad20b3c09b054602f41bd805d048e265413d819906ae004c3ff812507ba3ffc0cd834500360bfc31684cd02ce12145ee8461266645dc2d982f728da3ac471186f1072d059e1bd91cd11de0bdc37886f522ee059c34c42ff8ffe11fc3b891cd11de23b46898bdd05ee1bd44308917125e113c9729447167245dc4b4899d155a1dd40bf89b7225a0e6a0cdc37b09a6134493682ff08fe1dc4477847d0de21bd40cd8698813709ec0cc83e102c2004c09283dd00c6210c23b833f0dbe4bac1a2801b013619bc30a433f905e0a8c19f847f132a51b412387ff06f623b455e8f3d079e39dc0f9433f84f606641f0816100c607b423b83dd09990a8e151883906ed0a8e0099093024a0f741518351107637aa154c1e9163a047c17f924f03b10a8e3ff824707ba0494009827b03320f840b0909305520dec02e82a3067e48a41978ce6854701743ff84ab1fb62ac452b86a721261bc46728721068a132c2688deb03b64ec439a8e3b0bfa3a840f980530f760a8a19fc4ab1fb62abc79e82471fd223fa154c1f109a218b41a287110cde1d342dc861480271ffc13d8013067e06641f0816106ee196c13d819900ba0f840b08247067612ac2e1837b079e07cc15483338caa0692154c5fd0d4e3f6c5588a57155a28e4557861d1daa4ddc8a3863115e24aec39c86f7071e0e3427d893303c62d2c4ba8333120a0aa44b843cf84f606641f0865f02c10dde031847702ed0cfe13d819907c2058419f865f03e50cfe0098247067e26543ff837722ee3c0437886f50b1a15740ce8616878f24cc39a4377867e004c123827b03320f844ca83dd05ee51b41bb803b00b90e5e23f862d0c2d0dde12381610ffe018c0f683770a4e23b21bbc06308ee11fc266433f817a0dea198c47708b102f613d819907c203a2009c7ff04f604941ee83510f6a20e46d3883b104e05fc17b8013066206641bd83e1017a0582198c99505ee04941a8827b07ba066402e83e102c207b4198833d0b0e000c88187591b9a2ae432286a1018215ac306816d17b90cf623f848509924ccc5ee43318006388a009c5c30ffe0f74255819910ee37ac6f188bb0676017423f849903e617bc3048bdd06f61a9c7ed8b39288e2abc15982ad0562004c0af815d125e12a427c8870864b02040b6869885eb06a4166c58d05771a9430b429fa3ce0e6a14cc6fb0df223a444d82e323b6136416e428d860e185a0ebcd3708ee118c6b581090c1e467c8d681d70f6d0a1e2a687c106a2168213ec705158508f60b680048407014c28b823d0cb906fe10d844919ad06c64858a2682f7187430b41578e8a4f1a0a2c00d02f5050e11f83ed2859035e29a80d481a705d434c4097a4d62f72024c61d0676287438a897b17ba0554222403780fe01ec36a400f834a2aec55c8a3913de422c31983550332036c8cd80d2801b00340a28049001a003c3ff80d7012e239402e81430e9a0bcc30786090332323426784cd069e0d241ee83f50102006c0b0803717ba04a4725816703b1050e06b87ff001a025c4728411001e07bc0f88161006e2f740a1849f0936323425f84bd204a182445c87b50f66179c0df819906d20eac8228bc2828718a40ab81990e3a050a0abc1f102c207bc0ed88e500ba03044ac8203074e154c06ac65703e5025e06b8629001a003c17b87ff0d42055c30d8f970dbe18741a780d50362076c0f581f102c209f426583dd07e60fac1d3819901d60ddc3d98113044e025c1aa835917ba2a7c92b801f02f20aec133933b008d09f63ac81f102c2124c5ee827d1c1e066213ec61d04f906c600681571f2e0d3c30d861d001e1a8406b82f7099e39bc269849303320fd45ee816101d61d646ac914a81ab22f42f0874901a9055e20880d7001a003c3ff81572416))) (q (q (ReplayFast.packedGroup 6 0x32dc633926086631bd471188eb06622aea0ebc35103ae22da198cecb0ea220744f789e70e9d0c0e054837b00ba213c8dc8873084a07a408f8bdd0ee21324224830303b205cc35386f508710c0e1bd805d0de21b1c353843883af02a402e835103324a5494b807d00fe18141818bdd084a213c0eb430386a21dc40eb85e32371075e3fc904923a21d8c6fa829c80ab26541e7827b0332000c02a8bdd084a002c009806f024a017418181f10716075c5ca4303801601745ee812506a2004c03783dd0662134c26581e906050cc61bd800b00ba0bdc4ca8003001a09ec19d80130892171c24287590dea286455c89d714ea1c6c7d3815d07bd0c0e25c919f0966239430991ac80ab002c092835107ba0154546805c80ab2654001800b001a0bdc0cc801304f604941bb81130f6a0154181837a80ab0ddc08984130eb20d5c19d8e23076e2aec55c89ef1a8629d48d9900704d2234473387e11226243c19891711346015433f43b79c4623b474e83b70de20cc427688d086631a8435b833103490dde3ac809b14d22ae41bb442581824a42200c30729910fee51c911087eb0fd486983d887eb231c3b481750889002e037865f00150fb68e88a9c87c315d40a287e1146a18745ee82b3055a00ac31943d98586519c3b8869126fd07de37a861d0d463b545298a51149e28e450e8d0f0c621a0c75888eb03ee141427d85d120c50e3e2c68770853f0a6447641e38bfa21645458a9114723b2c0ad8a5715e203b476a87390df60c444bc81e283f3216419d87cf0eb205147708e770df62a2c5448ecb24660a7a0adcecb147221645788633117e3b8437d829e81171ad48d186388017022c4ca800b03e609ec00981f9089234dc2318bdd17221654123885906760dec2fe911515762ae455e8ecb13ae3cf47d382e302b6171a0fcc01311ba002a045c00b00263f94255800b00261b840d2824701160dec35181f30bfa187413d819906ae3c3c089938702ee34dc66185bb16de0bdc0a2854910a2474a045c01300de04945c8838a8017002c02e824703f20e3c089881301162a6c1e9c4ab00ba07cc123837b15ba213c71d408b80ba091c1c781131026002c0fc8499095607cc0cc833b024a09bc17b90bb12e6026c544867906f617f435389eb137e2b7473a84e5154e0884427885710aa0ce428389ed120226ac4d78b170de224ac4e7808b035e1a121c7c00b03f2126402e81f3048e004c1c782f70076402c1bd438f8ec60ad46729228871b1d8c77142b5859221f43fb41f9871a044c02e819917ba0304534844f001612ac0f9824704f60cec00981f9028a206440d88030ec6056c1c7884f0fee0a9c15a93a6871f2f740608a69089e0d5c4f3838f274e4fac742830f076e120c4ce9189125d0e3e5ee844f09560ad64ee8ab31a160ad2188c9e7053e1d6c485429f93ce1e9c3d2825b163d056e0ae815b02be21c44818b3f13ce242c3ad85330f4907e612381f300ba06645ee80c11512113c00584ab04f60d5c19d806f025a4b942f98aad071e2ce4a2381f906220c147d941f982be05744db844f125e24b44a483970eba07e4373829e871f06645ee805d25ca2a9c1c98aad048e030454481f30be60e340898a69089e002c255827b06ae0cec009806f024a09bc1db8481090610dc495892d0ec626ac1c793a702be0e5c3ae86e706650e5e4e791e912150e3e15387f7109e3ecc16b8338871b01740cc8bdd01822a24534800b095607cc123833b04f6204c9728aad154e1cec71389150ea2337491884eb044213f431289310952120ca2340bda56a23ac4bf88ec801702f40054301891a2b4a0c6c34b08be0b0c180400b932a01740f9824704f60664037812507ba0dec2fe800b031a1bec37c838f125e4ad455f8a57071a1ce21c7c19900ba26541bd838f048e07cc2fe833b072e1af435d887108aa206c7d84397833201744ca837b024a09ec03783dd001606341c7824703e617f419d826f0776206440d887108ae401c9698aaf154e3cf46878298871f2164123418d848e07cc1bd85fd00ba0cec0c6838d8d6e0cca139c861096907de95a8fff096a23aa0c6c08b0e6a32845288a4f10c2217c6a18d0f167a23447ff87228117401c35e91aa80170dec02e81f3048e0d5c096826f03b6022c0338457200e07740c68189155a2abc55389b713863cf41cd8273048e343c95a81f30bfa1be404889b105ba39d468792b50df224b44c48953102608b400581f7022a0a641e5408b86f60174123833b025a022c39486fb0df224cc430848b1b9a206440d8b4a81170dec02e8247025a0e3455d8ab9157a2afc7b78d431e7a2cf452b824703e60dec2fe833b025a09bc045872e871b4ad47ff88eb10be24ca139c859087223ac2248abd09a63cf41979184811709cc43889030d6e2d2c49289ad13f2022c026833914b240221c5d2eb11ca0d2c7cb4377a7d20edc476433d8fea1d041838080866312b41af80d2806323ac5c2872e802702f41bd8331024a01bc01882ff00ba004c0cc81130ffe0ccc35b8e67155a1cec51c86310c7222fc1c7877e86630f74092806f002600c41a882fd0caa074a17fc351066235aa17ec0530f824b2c17e82a480df09ec21d819880630bfc4ca80130cbe07cc12381130ffe0cf445f83770cb60dec0189099034a216495240318cbe07cc12381250026) (ReplayFast.packedGroup 6 0x3ac35c916d281a18e471882210df21ddc25491e10ace2af208bd105048e4d1c310854501d602b45ee83590ea20fcc1da826f06762c2c59680290ffe253c49e82210efa13c427b862b089238c4471811706da04f41a581db09922eac646867f0a7e09e48304173932a046c0cc837b213206940898203015a2f743a8824710b20cec150865f024207cc02192a5046e19fc40a881702e626e455e9097126a23b2150c19902360dec4ca9099034a044c10180ad17ba0d64123885904de0cec0b080eb0376151414f86210c3e09f452d8a35150e26cc9a3808b212e2be423b427d9a1e338c7648ff904f90a7e3a888591ea227bc8ea872715162aec14f41bba13206940cc816101d6265408d8113048e07cc08e805707e6421488286a10542450412581bb1469080e3a8824710b21bd430e86a301e2430c3d88bdd02aa2a7a08dd099034a26541bd8199048e002c13d885909e620bc3b185c70dea07dc47581f315761eec51c879506be432428b81610236080a279c247132a21641ab837b0676044c3a880f1045e2f7424291151da22aec55e82590e7626dc4f78f3d268e425c49e8938863f127c47d93991bc2029c2f58883063e1b847d287811a6e49b4068c5bd0c862d6473980d0868b378424f88fb0bd620d49cc88830b4a0d149cb945d1d9d100e32084731b8a1d8c41792e3047e3f2c1b784030fb650f428c8c6529921b4c81685eb1ec21572276c82f0ec608f4276908489bf095c450423d905e08f41b686c909bd13be41785c689db0db436786c9273650f429287f5299240b42f58b690ab90c9e3658699214e190c28d832701fe1e24464413f86da04fc69e82410b621f141b744df8ec60f642c68264898313041b78473275a08fc84c86db25010c9e30b88e30b5e34da18dc31b26ad081e193820716c912ce33f84b289b34a0462544838926495a0b9c12119663d3c32640ad88c6124c54f83711f9a404c92b82c9015a05cc0b68175003631ec04087690fea17ac24142eb81b60baa26bc5fd0531130e33f84c289a71874351844a885b4734429847f085a3332263c4631f9a0dac63a901323e20912262c34d0ab9130e199869902e6006a148c47306d635ec1488dc287eb0d347a2422f847a118c36786c918f60204161834b045e0fd211ec46311c6400c11e834d0b1a1fb41bc877124ad130623992e2803f007c7c544bf8c36369200fc6df1902007c15744bd8db2369225bd3a10fc112d626a84a883671bdc0d98732883f1bcc20f4469937a07ca067d33f08d20dac1578d6b2896067406744b389061a64367808089374cfc815836c89071b24146447da4c61b3c364919b20290abe23488dc80c74cbc15786cf00c511e630e8759203e14244de877906ce1abc4558a5a88ef24f442641c186ba00bc57e877c81ef1bf42e6868280470704410401f88d20dac7cb861b1aee007c01180f7088911be6c88d1b143e2bf466f445b8d62006a22cc16b0d310b2e1658050888f1a7c30d8616888b27548f891fe887b1aa4916443b902a39aa217c6990c2e195485391af0c850afe18380050027004c0b991b8803f0afc34b8f75003d008e01191ff02f2027c8078f748577162415d42e19af20b841d8442780ae0474152441f8dee24ba1e7c7cf028a12a41db82b30b3e29a21dbd1b1095106d6461841f0d0905ee3e7814506761f7c3aa87e08213069430e87cf028a0cec4d489ef1c8e29e452284890fc20f7c3578782812f09ec3c68bdc801f218c3e781450eb20cec32d81610cae07cc04b86a10c361b6436e8f97021206941a7861d137a044c9358bdd001e24dc53b89ef09b60d640da409782f60edc6b5847703de025c0cc8f8b09b639bc1798349007e45ca04bc359012d0ede89f8ef303320e2e1ac8bdc82f738340f9811310c61f3c0a28759071635440d281d3195240c452d869f14e62c4c0bd438b82261f3c0a287591e9a193c0e943338b1a185a198c45d06d60ec41d683fd1f1245a20cbc60900460de48258ccf0596065c23085e5240e1d32186c023014615f4167406f82c209ec03788ad033109de0a282f7132a000c74e875927d2357c5f987df1cfa1bec18684df04ed0a7605f837b02260bdc9e48e66830f163c0d49345069e20b40c384d285370a6c14e87c100ad0c0e1b793410131075e463876b0ed21a3a092c23f1a66324a07cc3ad25ce0dba070c3ab118e0dbc3cd875f0a2e50f206cc6ad1ae101560208c74802705b415c904b02e9002e005831d00de196c1ee812500de004c00583cf00aa02a402e87cf132a07cc1a88199067609ec1bd830303ae1ed40898751046e0ddc03380e104b603647ff892f10e217fc40f82291d15036600982b9001602a402e83cf033201bc55d8ab9147203045ee891d06f2046c0ba80d901b603e40d281d31ab50ae61a687690fe9096e245886f04b613ca070d007154e343c3fd9007154e343c7ff83570ea22ab44f789b70e76115c11b892f122e0ae456a839b19be038431342b9867608844a0833280cf1d4411b805d06ae0cec35386f519de0cc40338457200a10e45568aa710de27bc68786250c463ffc254892f0ee608844a2899d05710cc637a875106ee08dc1988aad157632d47ff831700b50cc63a883770e760cc440f82290ef50cc61ab875113de33bc48789030662268c4e7886f0572088412c896c86ef)) (q (ReplayFast.packedGroup 6 0x51485d8e9311da11fc3f8831b2a0504360788369010e02bc1f59099040e0f5c88280cc81e326540898087074e091c0cc83f706e2120c153804d28da0bdc7948d391999022e2398176810f022c1a8831d022e03c441c87b5150248bc086811d0cbe021a08ec839252e16dc6e3410d8f6a2a0441c810d19a9045e2398d8f1a9103c60458d51027a03c4045865f023a003417b837b034a044c04582ff03e6074c8188a631a623adc2e340f181160c7408e81730376021c42083510f82365469b80f106da237a043c3510f82365469b8087204a239452e832b1b1903c60458173037642ec08e8199034a0dec0b080f10ac6045c1c541bb86a21f046ca8d371f7d05ce045831d132a022c09e8173033742ec19d8113033207cc0d281d3001a0bdc0b08003206216ac0758dbd14b6298c310861f0a6a338c5398d311ce21f843ef914103fe166c4584173827a022c85d8113033207cc0d2800d080a058209ec0a90115047608e80ad815a265208ec08b1902003a086c3510f724094917832b0c1e34dc5a293e2801f003c17b40fb83d6127426840f18332069485d827b06f605841ab8562805303ac1ab89f1118a4754698895f1a821ad435c86351e5608a44cb80290222050206ac5c7108235ac1b68df281a31dc4267408b848e022c2398177132a03441bd80d50ab20f347e581f304f62f742fe88591dfe051420184c081ab022c239817701a2265406a814505ee51b4078865102260dec12381f301f639dc2a38a890ad629d471040fb8226091c7a181f281e3035485d808b08e605dc4ca946d028a044c068837b07fa091c13781a5254a07cc32f8161052203ec07886f1021a2c6474c823123e23e842ae40d5a132044c045847302ee03441bd899507fa091c13781a501aa151432f80f1045e04341b48b191d3219648f884b2821b26545ee81130ea221640d2833b04f6136c639825b15762ae455e8abf0e763b2c4f792331e7a295c56183b913ce187c00882c70b8903c642c86f501e21a8c64588ea81ab044c3a8824708e605dc4ca885907fa07cc08e92a50ffe238c06a83691d322a8c30e836c81ab11cc47183fd04f607dc1b6834b0476079a068c64f1c1a022c00fca43022611cc0bb8995097e51b417b8145003e195c5ee81a5067611e40f9408b811638340458c8101160bdc0a281130332091c06881a5021a0fcc8ef8bdd06b20352086c0d1034a022c17b814502260664123827b06ae035606a90ad203e296c2238a73247d0346327808a815b06642558e0d1902005c3278113028a0bdc13d81a506ae407c06a408b8332091c04584ab068a223c13d814505ee0d5c3ac8851015a20fc9c381a502ee1a8430e8d3708c627bc760859514ee0f8481d40ad848e022c44782f710a212ac3ac8199068a09ec1ab814506f6044c05681a50c3a1a8c25b89ef1d823f747a682a714ee14bc27b850b20760f842b581cb24b102b6045888f0dc205dc7d28d3724da1954068408b81162654026946d05ee05141bd8199048e02b409e81a5021a197c01a81f317ba0c6434a8172821b0bdc3ac86e907e61dbc137899528da05141bd82470676058408b8bdd06b2158c0b981f3021a2aec55c8abd136e27bc53a8f3d1cfa0acc15882ad127a261c4d5822d067245b44578898821b1eec87c8e9d11da1bc423f85370eca14f428b88c90c9a1e6427a810d02520f442d6858905a615a400d8293065905ce3ac82371cee2a2c5448a87226e27bc53a8d0f0c4247847fc8636827b022c026899528da0bdc0a2837b048e19440f986951cee2a1c32a8d0f266a0c9a056c08b132a0134a3682f7028a0dec0cc800b04f602b40d2811b03e6197c3ac81a504f60d5c3b7826f132a091c19d8161027a2f7424291251da22aec55c8259136e27bc53a893d1e5639f44c3867a827b0dec3ac81a504f60d5c0b0856300c5046e17b824703f21a849c340ad8116265402682f7028a0dec123865103e61a5436593868117091c0898995009a51b417b837b011606944f281f304de05140cc833b015a197c0b0811717ba0d6414f86210c3e09f452d8a35149e26cc09e8b0a822f0fcc2318493153e0dc425284e724ae3f1497a82ce81f7044c17b8145048e0cec3008eb10aa235a418282d7157e142c52b940d162d02b61238113132a0134a3682f706f6022c0d289e503e642ec0a2819904f60d5c07880fb0335022e026899505ee0514328837b048e07cc34a86cb02260dec12381f3085e1bc47a1404d809a022c3b180ad1eba0fda056c08b009a0e9c4ca837b0332091c19d800b04f60d5c84c81a507ee08f437a81f70c3a1a8c42c825511d635347688abb15721d6c24689c31d96287496f87ad12f6174c07b80c304ad022e026837b011642640d2899503320fdc2318371006a02b42698161146a4322045c199009a0e9c0898227132a091c005827b06ae42640d282550ea2377c1dc404d932a0dec0cc82472132216402690850d42022c32f81f3075213b2045c1a5132a058427787c9219101361238995023621641da9099034a09bc1bd819902261d4410180ad17ba05cc045812d0cbe04841f381f30086274c2fe867f1252193402682fa8117066408d837b132a42640d28113040602b45ee8359048e2164137833b02c206ec075829f0a8a188430f827d14b628d45278a871366255c0458117027b) (ReplayFast.packedGroup 6 0x46e4074882d10560bd46468dea81d31a7c45c82b9024e150a043c00f0ea2017419d87251116265404386210c3e03a407682211216042411480d10d7e240a084c4570d823482076cb7119bd03a607580e8815b03ac076881f103a21c401589511baa09644e092df078a06f408a40878ea211bc78780ad1d823d348f28a0714d21afc52d881f01ca2ebc66f8221010d01363a881a501e201341a040f191860e041c18d2a809b1d440d288c308de29a45d78a0706ae09ec1ac8bdd111603c40a38e971a560e9c3ff81450436124c5ca804c81e3003c1ae835b11861d440d2805d06761c940768389070e3e3c8ee86bf155a17fc04340d5801e0d640cf40af89262f72054c35108120bf2034c35b118601a495e86c101da02a405740d18c4224f4017884d0c72349ca6140cf8d7e283a061c4570d8203b48cb40a988ae1b040548632815f34b456440ad88ae1b040768d22815328fc51c8d41155a0e743bb88d68117364468d8d431baa287c2ff92bd0381021e036884d1452241430184fd0a66153a009c7ff0892004c65d406382da405c009404d86a20fcc07d829b2372098c2af88b88073356488f401f88c20342007c0391c1a00e400784bd009a00e400f800e809b00e4707800f8072193c01c8c81001e044c0d28199007242ec0568247010e0e9c17b8f2914b629cc0a2803928da3884666856b054e013430e8446809b021c1d38f2914b647e45258d5906aa09ec2418bdc801f00e46408039022642ec02684ab001d01360a281a5033200e430e804d001f003c4ca404d810e0e9c01c920b149609ea024c771003607ac26640398092426402680490c820134024806300721b2c6d240639aa2022a01cc2f72176044c0a2837b010e0e9c4ca86f50072091c7588d6915763a4c7658271086d00e6026803904f6021c1d3806317ba045c1bd4049809a11cc0438049015e02a46e280c3047a04fa061c04d08e601240578dc50d4203c40548247132a06941bd8087074e00e413d833b0c3a1bd40fb80cf17ba3e1c817875b15762ae412a885913863b2c50e92850f5a1a1406181b701ee137a067c1a5007209ec1bd804d009203c44ca80af0dea18742398dc50d420dac22585b1146a293c4c7821b010e0e9c319873301b6370c1ee83ff04aa058409b8282815f013402480f1132a021c1d3803904f60bdc0578bdd019e0354123851d224903c62398d110115033e4ca8039015e136c5ee80f106f502be0248a310099012604383a7007209ec026847302260124054824702ee265405784db17ba033c42c906c819f11cc0548177132a021c12383a704f622fc42c8ecd222902be024804d08fa01341b58049015211cc0bb8995034a0dec351861d09a628d46588473015205dc4ca86f5034a1a8c1b583311b8605541ff897b098e287423f942280930134024831d0115012685d82f7028a044c0d2837b010e0e9c01c827b067601344ca80af048e51b402480cf09b62f742429411224a192c2fa85fb15762ae474991372466087c45840cf88e60dac067821b22fa0ec47738445055d033e749877b1a7210b2024c0af048e06941bd8087074e013423980390d46187437a80971d6235a42a8836b15720cdc2858a7523260122057c1a506f6021c1d3803904f60cec02680d500c61a8c30e86f509b62f7404b89ef135221ac4348a45097643c43c186830d0a15d40af815d09522694126820480c71f9c067404d8072021c00583a70332018c026883f1aa2043487f8113048e05dc5ee82271e52112483c404d809a04244ca806306f6021c1d3803904f60bdc05782470a3a3ac49c386f50d9502be04383a7015e03545ee81178dea31a2084c04d0332021c1d38113044e2654031837b028a0bdc85d8d51048e51b479483751d26296c6718a7304ed018e04380630212043408b82f701522a0443f812a822f069408484ab0c3a066401c827b06ae021c1d3831d2496091a086c463063a05da084c04d010e042414440f18dea03c2084c03904f60dec0cc8063132a0bdc057824706ae021c1d3800b2496069430f862104f60d5c04383a705ee02bc1238251028a113421582550baa046c5348a71091a12a449683c1123e08744938f2b168102be41c8fe480c7069403184ab0c3a223c0898199007209ec04383a7028a42ec525406380c60136054804c80c7265408981a5033200e413d8087074e37f417b40398072018c1b483eb015e126c6d28ceb08f616fc36940af88e6485482a842280c700e46a8837b0072018c06a85d7132a1bd40cc88391fca2f741ac80af01e30bdc0018759021102be0438cf725922b1469b4063807202a40cc81132176018c2eb899480c700e41bd80630dea02bc5ee8a9f006a35440aa8161034a432435184a0815f1bd4054800d010e0e9c1ac82f70006390452d8d0f19c629cc76088f529c21e14312862309120f3a053c76d1489018e06a8039810e03c401c80af07d608e201cc0f1010e066403184ab107e4e1c0bb81a50d4234dc231861d198616ec5ee803906b20bdc053852902c1018e078837b010e091c4ca804d28da051417b80630dea04347584063810e018c1fb410d957229d41fb83711d1e120a078c37b010e0e9c08980f10956022c0cc8227111e051485d877b14c634c4053831f02c243240d240f18226021c4ca80f108e602bc10d810d28da)))) (q (q (q (ReplayFast.packedGroup 6 0x44c0cc819f048e00dc009805d10260dec25589eb155a013455389ed155e29e479e873b067618a42b38d7d246208840db82f7007606020dbc37b09560174353881313d62ab439d8aaf1e7a2a9c4f687510ace35f49188e411d9624543e78573005b17f421d84fd0059067e18e8036833717fc65b900710e100de01b80e6832b124c1b88035197610fc7e282ed099d064651992b31255011602e80c1157223bc022847f0af609ea046c371204e1964a48404f811a077c3348734806f044c0278012801f003c01b4183801e0f4a0bbc00f0d390216007808482e7003c2964167801e10e20afc00f1bd505660078410823b003c85e40f5801e102a073c00f080d0176007805c80cf003c377404f801e26541bd819900ba0cec3a8804f028a0bdc001897300ce039c5568aaf154e1cec7658a791a1e40d43bd8ccb1cfa3b1c0b388ea81cf388c4b98751196e38cc80386a1121e21c44d180e70de21be437d8617125e15ac3228ccb0626534453b40e79d3a246455c920129b5019e3a883590182113c2128f7f14d22ae482e8bf31ce23b1c7fc822104b9013e00789950ea2222c1bd819900ba18a43e7815f082604f437a806726b23f6c7118a5115722ab45538ab310da21bc477873b009a1dec3bc822101ea013c07340f5801e01747ed8aa713da0cec2cc850121be103c31281b90951039e007805d0676240c43889cf125e3ffc08b4067801e0dec4ca86f508261f3c3a8888b00ba0cec40e80f5155a2a9c5588ab31d96343c52b8bf31d8e23bc08e804f809e2cdc033800f00ba26341d2404f801e017422b86a703ba05647ff819504f6039c027411d8dea343c47789ed103a207c353806d028e286c4978fff0372047410a40f5801e017440e881f0ffe0dec35384130f9e2654445833b200e23540a3844901ea019c13d849306e200d465d8fcd087e3f14164828f04ce0f6c9b9812723721bac00d40f5922625a448186f50ea203d45288a6915722fcc76388ef0cd2541449740f593f21d446c880f521ba287c2868bc7139d03d650e83c11b2203d41c3838516f24a4a09ec13d00c61dc42c3810882bf003c3a8819900ba0cec5ee83590182113c5348ab917e63b1c7fc892d012224bc4a589a302be05cc469843520ba2ab4553877513de0e4c9d381831dc905ce2278359103e051c80386bd154e465c66b8393030633c20afc00f00ba06645ee844f067604fc0a388d3086a417455680dd04521cec33a4147903e1b8a09fc44f06b21af40739196827b046c031933326fe1104161837901020d343688004823b188c35385790d0d046e366882b057d045e3538214822b1bc42ae410d80c611046d187710cfe04262c6855c81e319fc2ae40ed917212c430782c9043103a640f88d305ca1dea068c64f0025014e8dc88b3116a182402940b1869a1ff2056c0510035022e63987e105b62782034c1ef003d014e1a4801a8027003c0098113080e091c007805d034a12ac35687511026066427288d1155a1cec51c8d7d0686003c02e84ab228e0692026c455045247da014d1851141004e014800b0bae003c014800b076a01740d2804d06f61adc0cc8113067626543a8801303e6074c8fa80f123fa207c40e86210c3e014c137806902c20f9c01a89cd17ba0fe41608aac80d3003c3a8823700ba1adc0759141146a28ec68d8d0f19c6329c5288ec719be38c411084a880270134014837b034a197c007854502261d444ca800b07ba017435b819902c20f941d3835100264754034808b001e187c31081610ea2017435b833b0182017c5288a691572086c1108e3109fe0a6c4a084a9049627fc43780a98a721eba034c00f00ba1adc5c38aad155e2a9c7658a791a1e09da014c31d001e01341bd81a5005207cc02e86b70332044c19d91f500d209ec1ab8f0f0c42187c05680d080d3003c02e837b23ea207c3a889952a021adc19d805300d2030c7878109109a058449e803504422b645ee4069810e01a40b04053932a0dec1d38e5b0eae2f74027c03502c100a60d2804d063a003c2a2805d06f61adc0cc81130676222c4ca804f074e1f041a880ed04f600a40b082870152014c2a684091dba3aa445b92cb07da097c80e821b263a17bc97a8ad903b62f7439c8cfb01622942014c1130ea20dec075802901a3003c02e837b0d6e0d5c8cb8455089e030c4ca81130ea20ceca80825b01d2034442687cf04422be412c899b15c626e2076c0ed03310426007805d06f61adc09680eb232e11242278bdd092600be3558cba8027003c1f983510f82017435b81990226230c1ac835b06ba2f740098faf0c624ddc0b0802f00a60b549654013876a28d451c8215155a2e1c46a801311a103b6007888b06760174089837b0a8a265402783a707e61adc32f816101d601a4061919701d2113c045cbdd1eba124c3b4853680d3003c1f9875100ba1adc461835906b60d740458bdd14a229a455c849309fe38c476384b50a6d013e3a886b7264a089ca808069018627dc4818871132229445348ab9124e26b45128d2909fe472c0c8892f03be013a034c8c306b60d74034802f1ecd03a6007805d06f61adc089814505ee42ec14e930b22b218844cb408786b20d5c1848bdc809b003c0898751034a066432b81f303a6013418e8995010e0f7400591fd0c3a196c0b083e5074e066c1a880fb220a) (ReplayFast.packedGroup 6 0x664006816107ca0e9c314837b0676017400583b50ca207cc0648bdd09260234017857b0b0e162499986cd0c2d03263a8823706b203042278a6915723b1c7fc892f122e26740cd8aad154e26dc4f7839322e20c5412e8b1f1ce20374064839b04523a12021c121006a010c5ee40c584c2199a056c4930375029e4318759226e3944159890a80d314f429f8c8d0af500761b983510f6a048433f864d00d232342f485410bba03fc45b8da702d60072034c65f024219fc3268ad706a21ed42bd90b10a82185c00d846b108e0aa2032c7692372162c8248461005d00ce29e9020801b0c740064031936e0e640cc4019894e00ca007c8f311d5003600c899503320174053800d0e4a0134445865703e603140d286ad0cb605840759147146a28ec51f8ce313da358c505896100821d8c4139241006200fc0d681eb05a2125c056874d074e003c0258141021e07640aa816512f64a3c04086fd0ad616d40768b810a5e13d40b7404180ba451c51a8a730c3a0cec17b814500061d647438ec10fbe115422b835b00c900c64f6861d067601743b18827006201a48dc87b50b8606e40cb80410fea0e9c2308cbb0ad6162c2a9827b251e02e40d783571421027e04f8129094e4202076c5550096094c8db87ac815b125c0f5860f11524ccc02084cd03aa0b12034d1b900361dc41a480691b4e03b2053cbdd003200340cc80c50cb6069402e8e4b02c1003606289950332045400c804d015a000c05383a7015a003417b81a50d3e195c32d81f302c203ac02581e712b229a40a08f6b1ce2043c13d824b06e2124c1ed41e781d61d6468d83c114ea39f43ef82a70ad6185c350869b035218cc6d38acb11863b6a0efc75903ba29a455c8f6b175e008a0eecd4314ea23443ef86a106fd029e17887b5014e4ccc34d8da7050102b634f8763104e018c05681d50b1e1a6208ac995018a045400c41cb8f6a0d4407d8030822b06940cc8bdd0cae017422783590e4a045413d865b02c203ac21a91970ffe003435080f0822b030455c89c106b212143c8842481e31a7c166861715ae0d3432681291d66049a062c64f0031029e1a882f1266607d46d381ef056e007a03bc2b7191a1342018c82700a500660268019006200040cc8995034a0dec02e86b7074e01dc17b800d0006399c6e68aad155e2a9c51c8ecb14f2343c5788e7d1d923a7418786fb166e0edc1ab913680ef0dec02e86b717ba0cec3b7807715762ae455f8a391a862b8452b8e6711aa112422a811480ef2f74413876306f6017435b8ec900ee09ec1ab8fff018602b430e86f511d60c5c42787f50ad6093c34180a7126502b603180ad08c24ccc19e830710ea03c2056c0c503b901de76483b5015a187437a821511de0c5c5278077166d031606283490cfd00c600c8995034a0dec02e86b7033201340e5841300620bdc00680030eb2399c6e68e23155a2abc5538a791a1e1f843ef8ec91d3a0c3c2b586f10df62cdc497855d0c2e0d5c509816d023a44dc04085950aed00c61a8837b00ba1adc19d87b50ec6209c0e0827b06ae077c445803115762ae451c90c9168d00c637a86b711d600c442785cb14a1077e413876303ba11249998cd7057e086c2dd879c83bb018c0628e630b0e19fc136877110ea484a0e5c37b00ba1adc0cc804d0f6a2f741fc8359089e030456c8aad155e465c55c821b14f203947fc8ec91b6a0bdc00187591f9e440c89b8680822b222c3e78b4d0b46169c39786310de2187406240ad8ec6209c24980ad00c6213c0ea88eb060e0452056c0631faa1fdc3fa833d05720b242c6846101590706413818d0ec6124c046802f0af6434c18693328377409c046802f0af6176499985890a82146427a419187e6124c04681d50afa14da017c493006a00ba062c063008f15741a6858d06f23e1200cc04d03320314000899517ba0dec0cc833b00ba064417b800d00061d6400c8abb15723b2c6a18a7527d246cc0e0889f0fc100665ee837b00ba388c0cc833b009a18a4881801908fe011c13d4191874e013432881f303320cec02e876f11161f3c3b1813d1eba1bd4353827b06ae064455d8ab9157e15b44e18ecb1a8628749ac8a57194a401c65a84dd091a122c5a688bf0b462ebc1e34191904e1d8c47581cb11dd03164ca81dd08260dec19d805d0c5206f413d81bb06ae0bdc00680030eb2388c00c8abb1572270c4f78d4314ea401c13491b303821f843ef806d1336138c9008983018a0f2200cce230eb20d5c7648fff22060644245891703822ab455789b713de29e48b887e100320b6422a83948383401c13481c083bb0dec5ee805d01822ae47fc8ec9089e199431480fd05ee003400187591f9e440c972842508fe121c556827b1342246c4db89ef0af6419426a898281fb1ed43b18827029e0d7c2568523008a19c437886f50da21162023c04701fa3d72023c03509260dc47ae90f905de1d942ec80d30f96011c7e9867e83974e0c23f884f0e82010412188cd209a0de42308440838346cc42641bd86e2124c1f987b5006a14dc25284e71b6e12b48078da708c20a3c7e284428047440c74e80231ce106ee3b18827085106e63a089da836f028c43984b0833f124c775404d8026193c026402d902627ac556873b0ef62a9c4f68aaf1e7a1a9c2728e771cea0c2c01641818d4e172421990de809b)) (q (ReplayFast.packedGroup 6 0x7cc01d82f71b6e003c13d865506f607cc2fe835900ba03044e08a8901ba29a45288a070d4e0454227833b02c2419457d8739036604dc097892d0aae02dc3d18310801f1d8c24f80ff0a36233454186430f321ffc8bb812b1cea068c1f991c4800300c40d28995001a091c42c80e70002066401b8023074e03140f980fd005e017430e899510b20cec1ab825504a2030c6a68ed10eb61d74246800f0dfa24bc25480af01ca4a8a007c05d0d5a265442c833b11d6059c0078abb08aa2064765884d1ffa24aa017c1f3082606944ca805d04f600d401781610dfa1bfc075804b228e28d451d8d0f1ac623b45248b3681fb104c006824710b2017434f80bd0e0e077c17b40bd8d3e1d8c085807f04ca20cc1a6858d0ee202f2062c657000100be02e86ad132a23ac0b38ab9089228742f88cba804700dc2098031034a2654006824710b2039c00087250332017407e816101d600bc38382f70eb244842ea869f03ba29a455c88eb11da008c95a8300805f06940b080eb04de265442c872506760174017810b0c3a1ab432b81f30c6628d451d8a3f1472343c6718f3d12c22ab447588ed1e824af405786f10dfe25dc4d6892f03ca0314189854b0f59042e34f81a9051a0c9207ec65b000100de01881a5132a003412388590002066402e83f717ba03042128ab904f623ac476865b07e61bc423f81610a6e03ac08a84350d421ab4383834d0c2d00c63278000805f20cc0c6402b81d61adc46a9197155a230c51c8fae8003003401783f700020e9c4ca824710b20dec0cc805d0056058401881a50d6e03ac01b83b506ae095416291971da2112423f84cd09963f14317403781d60dec02e86b7048e265442c827b006e06542249196806f1adc46088c31f5e28d468d8d0f19c6294476488ed0f4e38c44104031801a00bc1fb8247006e0dec02e8651006103b6006824706f60174950804785ee00ec2b9402b801a00bc1fb8247074e265442c80370ede0dec0cc833b00ba04b4043803504f609541288ed1091a19540d286b7018600ac77081e30df24654404805a8057095442c804715762ae47658d4323623b5c59e86930eb600ac08f404790b23b2407e892d015e106c5568ecb114100c60f9812b0076470c17b402f84de00dc1bd89950332017402381a50d6e042c0b080eb022a2f74017827b00a2432430e8117146900be0cc80eb06f6017435b8995001a091c42c833b06ae030c01885451dc2056c07686fb15162ab4017403180ba06641bd86b7001a03ac1ab919708aa030c4ca824710b200dc3b7833b011220643498ef71b9a2ab437d86f9091628e4765803112363ebc5788829140652ac50287ae823f1adc42c8089103217ec1dd408990b22134438890301fa27e455d8ecb01120fea08ac3590f3d042e1bd805d008e069435b826f132a0034123885903320cec09680870186197c0f985fd1dc20eec37d881910362d2c4388739135a29545278f3d1a1e031207ecfff256a3b244974047932a0034123837b00ba19440f98071001a091c32881f306f617f4137899510b2066419d805d01fa05840238bdd027e03045448ab90bee0b8c40491e1162d011e01b865101fa058402e800d048e0dec0f9803b05ee17f4137899510b2066419d805104f60d5c0768fff256a3b2447588ed12560a645458a89152226dc6a18a571f922cf4023884c81fb04b44d040ed848e07cc1bd85fd0676017455d8ab9157a270c6a18f3d01ba401c59e85f710122c5a017d2b5005d03768008fea81933f6c46886ad183500be59e802e818b0b8c16e889a817b117c1ec8fcd01a500be34980af04e600ba057cb3d0d264af443840ad877e0b3400d4065a5420212023c5950d764ccc46887ff0b46063439780810de205b4023405f87e61294042849f011a33949af4051892602342bd85890eca15040198b6d038501163b182b509323f34672890111b207a408f865f00a2076482c8ad7071900be4388b17017a226a010c49f09561024006865f024200d49c285a50af64de4672865520b213a40f481d903a2004c56b810b00422dbc0a9807d05160aa200ec7310331003600e800d0bae002a00ec01d132a0664006800b07ba196c0b083e5074e0d4407d80d10f6a072c17886570c9e015c0d28347191203ac01f801b0102010430481a922e50076006800b03322654017801d02c20f941d3804500be06f41c881c101d6010202fc99506f600bc00e80450dea01743538199001a05841f283a717ba0fe42278aad02ce28e400190c901fa0692022c00d07ba002c0cc816107ca0e9c1a880c50f6a0dec02e80ad17ba01140d286b700be086c14d82a504c6015c33f80690c9a4efc094812700361624019404580ba030455c8ff91d92113c1ac81610c5203f432882f7028a015c3ac910311a632fc23f8487155a086c2bd892d136e27bc1cd84d501ba260200ec02f132a0664006800b003a010e096837b00ba0ed401a8bdd1cb631fc060826f090e122455c83e71d9224ac4e5401d87ba265401a804317ba007472d402f86f626540cc805d001a002c1ee801302261d4432a816107ca0e9c01786f5008a19440f9823706ee02bc1b8808d0c7e0064218806505ed02be37a805d0d4e05840cc833b17ba0fe463f8359089e1cb455684870912078409c89b712562134114839a808b15ec02280ae805f) (ReplayFast.packedGroup 6 0x2c43fa83231056057a060c001292218f200ec8730039029e3ff80a681331acc04c40bf800207c41ff849f0d1638ba05bcd67000102be00083eb0579029e30e83f081431bdc104409b90e2107a04cc45311ad023600088270ec60ae41b788c8806b1d8c01a40878d3e157403ec65b23e101e600083eb0cb6025434f865706d208fc9e7865902864f8471a91f10e02163c56b860c80a3163c03e876300a20c1c03c9177299101e605086a5257e183203ac00107d601f40f7869b17fa0adc646405f80020da41f5805f178601fca818ff71a9604a471a90f5047e4462037c00102960da41f5865b04160f5a036c00102961a7c1f5865b05e60f5c7748095189609040d49173178642dc2c1860c80cb000404082330aca34f202fc00107d60da403d84711eb649e4823405180fe1d8c8bb830725f901361a692fc808b00049a2808100ce090400080e10765010e000827f279d003e004800e808300040a5836907d641545e18da70a461f3201cc00107fa08fc3c9810522ee049201bc00106d20fac82a8bc30d9a1c7a01acf1b000100c600086cd060e1d7c12483ae805f00248a7818f228d00ae10f807903622b42011c0010cae0fac011402980020bcc1f580fb0ffe2ee405f4023830e03c2010cc8d0a6100762c685ec803300041fe81d706a223247f0836f04da0d3459482f905350056125847f0a61004e366867f0519003e3538274801b00041038102801700041b491051af2026497b400986fa0006000800b0012005c0008015003a0e9c0b0800d048e265442c80130012002c1ee81990676017400781f30042124c1b88019011a409c327863f0a6e170c08781a50496135407580230d5a01048a3912102a21f3c0c88a35147e206c0aa817919c627b494780cb02fe1e9c3ae8b0e8047150438580bd057616240ab402180260034123899510b2000400a801d074e003c0f9816100121c9400583dd033201745ee864f0182113c0d28a0715122ae407588ed23c211fc24485370eca12bc123899510b223ac02e8ad313be14d42f9854f0ffe1c1c27b83f4802b196c004401381a20022007c6570013004c000800b001212ac1ee800d002a069430e80230042046432f800f01e9008e1bd805d09561a9c000800b0332058400e90c9074e28e402f8aad07f10056000800b002600241bd805d09561a9c0068247033201945ee80c1140e294432881f30bfa00ec17b87631b6e43e407f851b002a00840b08ed50e721bc409d938b0aae236429787c2802b003409590ec80270dec02e8009001a0004123819902261d44409809b15120664089800d048e12ac02e8491044e0e9c10d88130026000400583dd004219440f98047084d002600680e706f6017400a81a50d6e0034123899510b2000400581990056008c0148bdd03e6030422780090bfa3b845448ab905324b4a015c37b00ba1adc02186f50c3a3b4c0b0402986f6017400a81a50d6e0034123899510b2000400583dd03320cec0118bdd07ee0fe41ac80c1089e197c0348aad155e294455c816725a6058451c8a791c62478476486f108fe01ac578892d277e14dc5098033014e0d3417b40238002002c01a801d00a20e9a00ac00d048e265442c837b0002002c0cc805d01da2f7406080090ca22a2455c81f311d6135c476400f895601741bd86a7093e00849c28ff716c20c841088a9910fa005437880450ff90006000800f095600340cc805d0cf22a6c5ee870705ee113c3ac864f034a18743568038801f0004255805d06f61a9c00781a50c3a008c0cc805d001a00c2011c00100461264255800f034a187402e837b0d4e0034026824703320cec3b1802b074e00bc0b08e39146a28ec68d8a3919c63cf45288aad15f63f6c05787ff13fe14ac15a8ce5120223640d6892f066a094c014402f80021264255805d06f61a9c0cc8087006a01d4017837b0956187432f800d02561d8c02e86a7195636dc876803709ee3b7a022c56b0ffe4692015c023000212ac00781a50c3a01741bd86a7001a01343b78247033209bc02f827b06ae01140b0806f0ac600ac71c875d08aa28d468d8829045a31f45288111130e06cc57d85131255011602e800d001e06940cc80230002017c13d8357018609bc24c84ab06f61a9c02682470812197c0f9806d008a060c224881919ae194c373406d8ffe20c48bb8fdb266607b455784c91e7a011e1978e74806f1d8c02282b526662c849154023800212ac00781a50c3a01741bd86a7001a091c0cc833b17ba0fe41ac80c1089e2b6408a9363155a2a9c0618a89005603943ad87590eba0e4c0b08397120e267c01183a704461984742880902ba2cfa011c33b0eba1d6c488898b120e01740cc80c115120dec006824704de0084173882904f60b7c16c889d287e17d455b400f809a008c00740318e0e0bdc06a848e805f3f340df818a80470dec006824700ba011c0cc8001001a091c01191c30ca204aa011ccab0a3609e426a876300ca09ec1ab84990c5212ac02e837b0d4e1dbc19d865103e617f4011884f11b2156c56e81510ffe206c466879504360a5414b8cd70892115c264806d03b6071c4fd87390c9a1444529852f215d008e25586a7195a240400d86f1056a3b543ff833e801f0174006800109560dec35383f9155a26dc0cc8bdd022a036c56c821b01822a2402682470ca2))) (q (q (ReplayFast.packedGroup 6 0x26540028009034a005403182f7028a000c00c827b003a0e9c7b58a691966364453a9233157a338481a87df0fc2087c28182a70022069c50d847f26da23d200ec0630006051417b80ed04d6017408987510cae074c02b903514b6338c5398e710fbe092c2b5816b0352034200cc06301da03d408a87aa802b0024002899517ba005413d8019074e044c32d81610cae07cc0e98dd08033017419d89950032000c0a282f7002a136c13d8009034a001408987510cb61a7c32b81f303a6015c6de81c91e9a40d429a85330c42296c6718a731ce2279c3ef824b121605ac50a81a90aee45cc9f24019802a001406e81870cb61a7c06880cb0d320d345508d46802b2f740048005132a222c08a8077002a0bdc0a2800300320e9c02e833b022605840d287250ea2195c0f981d31b7a023c06b853314b6298c6718a73141a46c46659129161a165a00cc115034a044c3a8865703e6074c643803e802b01d480b80228013193c002c05d132a0dec0028009034a1adc00a8ab91a86030c5c3401581da030c02e80f505ee05140018b8722062abc23f86c4801300141bd8995001609ec00a83a7027a0bdc7b58ecb15760cec02e8113155a32dc53b875105ee05140018b8702e61af40044015800a03b407a80dd0246027407e811b03961e3c04181dd0209002e0ae80ed092632ec0458116800b0dec4ca8bdd001609ec26d8005002a017419d81a50d6e1214089875103e6074c8fa823706ee3c3c584825b103e18842298871120624bc4a58fff15762afc51c8a570c7238c4077401586f606942a2865f02c2017419d86b702261d4412d80cf00322aec55c8abf1d9627bc6a18a57002a38c449e82ab1255006602e833b02261d44067825b090a3fe476488ef1256246c5018015155a3b2c4f78a052956242200ac05d0676044c8bd83bd1099001600584db04f62f741bd8995000a0e9c009c9a100ba0cec089825b04aa12141f18c791da227044e1886d1b22350c55d8d81196e47047fc805a800b002c02e833b04de18a44ca8bdd04f612140898751000a0bdc0a28003220637340748ab8800b0374002818f024e0d3405891b910ea1b1c009855d02864da40e7811c800b037413d8bdd0226027436683071056001400c803102aa112452d83931f4d002e02e8113002a0dec00581a50d6e007417b8b87155a2abc5538ecb14f2343c7158276803b0454086801d032e030464681952172033200ac05d06f6002c0d28bdd022600540f991f502b2043432c80c1003b21cc051401580ba0dec0d286b700ba151408a810d06f6044c3a8899500d2196433f80c10b86181c00e82f7028a000c5c3872b1b9a2ab437d847f090e3b2c29b8e11123613541258a030151002e5ee80b300ba044c08a810d132a002c17b800302ca29a455c80a5002a440a059c10d013a1b3432c867f01660302053c6ad014e234209ac763060e20c42008b810aba15f40ba40f1a66603d407841058d9a160c30b40f1823e10fc0b694d281a706cc04a84d880e705e4039876501a502b607087b503b22ea46d3810502ad018e05680f100c501260c980ed01ba0122031c0f500c604d405641c7843e273c76041b78e8206dc0e38105202d06de3a08055123a1dc40e381050371067e0a3892e833703b40cd84970595045e076819f1f1206b2024c11706a201240f79017036d064e24a82c9034d03a66a188d3032636443bd80e922fe060c489917103f6287a0eec11d0b0e1dc2045cfc50239000610380008013002404541db955600020ecc6770001061e0c3800083af0b84000405580aa00020eac1d70001074693c80008127024c00041cb8606000207cc0f90001020e04180008393072400041c7848a00020e0cf47000106fe2ce8000837b2e2c00041bb9a7a00020d3c1a7000106ce1008000815702ac00041b1a4fa00020a5c14b000106be1f780008247048c00041ad95ea00020cdc649000106661198000832f08d400041958c7a00020c8cc050001063e1b78000831b1a2c000418b966a000204ec09d00010336066800083070024115417fa79e00020bccf39000105260a4800082df00244f0416b936a00020b2d2d10001058ea71800082bf1054000415da9aa00020add4210001055e28a800082a34d540004143a68a000204ac095000105065b28000827f4c34000413b9c6a000209cc467000104de91d8000825f415400041279fc20002092cfcb0001047e6c18000823b358400041199a76000208bcd49000104561f58000820b0414000410182020002088cc750001043e1d18000821b0da4000410b87560002081c00907d103fe1d8800081fb0eb400040f586d60002077c00901dd03c6232800081db117400040eb87420002072c39f0001038611f800081bb0ff400040d587fe0002056c1a900020dac0318005015a0c1c5c440d18d3e185a061c00108ba0dac08640af8cc602ba043c0010d3e01449a2942116a2030c043407780020bcc0f8920500ee1d342c781a9268a0d3c0b140778d4a116a01fc00106d21964060803f0cb6193c03a80770d42163c175914080ef000403a835100ee03442bf860d23e242dc10084b91a95034675f8000819700040c382cc818f2d5414d40c580024d2403d804481870d3456b80c68147028c2c3858d0aba0ccc08e819d202e4d2a058c00106de0d3446383511ee2) (ReplayFast.packedGroup 6 0x9ec42c800717ba136c88a8e1708a6022455d89031386252c94280bb01dd0036005800101ce265442c8651000201741bd81a50d6e017c01a847f0e0e3732005c001048d002602e86ad0bb640d2001c0d90349000618e805d132a002400781450006388c1bd82f70eb200040a583a7001a0694356861d0016007413d8d4d1ed60d845348d1b1a8629d446b87e10fbe0b6c2b885751102451a00ec0ed022a04e40df80d2801f00040e0800a801b01740048995001a05140018e230c9e0dea006c00b000202b41d3815d02c21d8c4138d9703e6012c00489950c9e4a841bd827b0dea09541f1800d109e46e4475819b157623344c98f34801b03d43fa8055252a1dc49eb812f0371002e02e833b0012002c0d2861d17ba00044ca800d05ee051400187591c460dec03784db09d6025c4f78aa70dfe29dc04c83de801b0174000814b074e002400581a50d5a18745ee8995104e003c006806f0cae09ec26d81f3090a095432d816100960f8c63c80271382263c79a8024801b017419d87cf034a1ab43b7899511160dec37a8e23001a23ac0b382e903e62afc2298b4d14ae4302007c00102960e9c004800b034a2f744ca800f00de195c13d84db03e60cec02e8255090a187432d816107c631e472b89c10eba346c6a189d708421d2a007c33b00ba2654437886d0002209c3b1814b074e002400581a50d5a18745ee837b0dea003c51c89c3228e18c406d84f703761e6c0ed821b003a09ec26d8255205e4a1453281310342182a00ecbdd021a04540d98c4b0286161413c8c6f0041003602e833b06f6069435687b3029e13dc00691a080172f7400080410c9e195413d84db06f6002c0b04011a666047c0b691f102be0202004c05d001200040a583a7132a004420980ed01860bdc0a280030eb200641bd869f0cae077c0f9401980ba03d40d286b71cce3734557847f14f24d82008c0090002052c1d3899517ba004417b8145000600541bd806d09c1005619d805d0eb2069435b8e671b9a2abc5538a791a1e1f8476482b3083a01ac4a091588023017419d8bdd00120694000814b074e1dbc4ca888b0f9e1d8c413803504f6136c12a8485002a31cc7688ab907ba0f8c6a189d702c245ec210865b06f6399c5a68595008a004403d8101031e054402640158002213c046401181aa0312004c64f0caa0dec0048160801700040a583a707c609544ca888b090a417c76889c51386000c436886f1ac62aec3b188271ff2365c04881f313620532004c05d000200dc4ca800901860bdc0a280030eb2002c6e688d108fe2abc0d38a792325002e02e833b0eb2104c35086bd0d76002c55c8d4314ea234c3f082db02dd002e74e86f100e5002602e800102960e9c13d83e304aa26544458bdd09b6121482f8ed1138227144e1800310da21bc6a189d71ac62aec3b1882708423fe46cb8b05050a07ca002c05d06761afc3608870800301740028009034a187435681130002002c00e86570022051400c401180ba0cec08381d303e6069430e86ad02260e9c39287511116008c13d865b02c200640088f8f234220741b180151475008e08a8139013e405c029401d80ba01240a2864f034a1ab430e8657003311a40d2400b801600140048bdd0002017419d8113074e069430e86ad0e4a1d4444586570cb607cc0e9816100223e3c8d089bd06ce28ec40e8015941600aa005c0050012000402e81a50c3a1ab4089800b09b6195c008c1a51e1e07ca005c05d06a2069408980290cae11a2004c64f0003017419d8005022626541bd86a70dea0044000841301ea03b400481a509a628d45538e67196e207c017400986f60574005816104f600241d383e304aa017419d8009074e05740b080ed01ea194400781f303ae264c0258f3480273b34475400981da03740de81d5036e46e424b8111038a0472000c05d022600141bd86a7132a1bd400887cf11162f7400481a50c3a11d400983a700020cec02e81a50c3a2f741bd86f50d4e044c3a881610032003c42489ef08321ec2000c115021a05040908197000206bc10988730216083c09f8c9880270cec02e899506f6069400981f3021a187437a86a702261d4432f800f01e6058451c89ef18da451c8d0836706ca140c389890b0cb2207c50a80c121be170c2bc401380ba0cec0898eb7001b28e4007400997ba2654002837b111600241d3800d04f6136c009400d874e26541bd8015001a058200ac05d0676044c5ee86f50d4e1d4400c8e2311d6212440f881d15762ae455f844908a61cec7658a1d14ae06b448194e123621e9410d89cf01ee341c7a5801480330cec02e8bdd0dea1a9c089886d10de006440f881d002a00744778ab9157e350c52b820d1a15007619d805d126a128c0f08ef08033017419d886f10da044c37a86a70ea23f6c9ac8aad154e2ae439d89ed1ff223bc66e81b5038e24b200ac05d0676044c40f881d002a2ae455f8d4314ae4704027819e802b017419d881d103e3fe4477898d0ce624d455881e12351002602e833b17ba044c002837b0d4e265437a801104de002413d84db08ea121481786250c462aec55c89c31a864d6465b91c1077a051c42689cd120a096482f83cb020604cc532401180ba265417b80030e550026086809d105601fc06e83510caa196406088730b021fe456680c6800b017419d81130ea2)) (q (ReplayFast.packedGroup 6 0x193c2a440118016017413d82f70eb20dec0018169074d003e02e80010016002400382f7000a045424f80ab001e07cc01d837b002204ac09b826706521c32008c115093e063407d80bf0232043432c80b501c205fc273801b0bce04eca4e85e916d9003e0028009015e000402e80050156092c003870709560dec0308436801b002c13d88510eb2492c76b84db14d212640d38a751d1d002602e800b0002001c17b88510e0e0014255800900020174005800d074e044c00382f710a21d64383800509561514008827b1dae003c53486791b22350c53a8bdd19c202649f9821f0c4a05ea008c00d000a046432f812902c6005c005805d0002044c00382f710a21d64383800509560dec35383bb09ca17bc27b8170801b01740058001000a001c17b88510e0e12ac006800983e62b741bd864f0226001c17b8005095606940e98008801b002c000805d04de044c00382f710a21d64383800509561514006827b001e19e45ee84db0c9e06942a4861d14d213ac25b8e1d1e9a279c55382ad0a1602640c1400f86760174005837b0d4e10341dd892109ca17d42fd87c6801b000402e800b06760bdc38384ab010a19445ee81a50cae1874356837b0192038c55386f713a1001e000805d0016003c00683a7000e00142558a9b06f6004c0d281c109b600540f980590256062c2fe81991b6e063c0088161009600643ff80c901b20f0c56e401983321d8c45392fc8023063c5ee84ab02ee1d8c09680d5002200f408780eb010207b40d58153039a05f200ac1c11536197c0b0805d001609ec1f184ab034a18741bd825517ba136c0508015019203645568aaf0eba1d6c51c89c31e7a451c63c818101be1204254401580160cec02e84ab0ec61ffc40d8819002a1d743ad8a5f1b6e063c28b80330f3615ac10d928f148a28e40989146802b002c02e833b1032206c3ff861d0d4e353437389ef109e21742298a450fea21c42b5841f0d05004e000800b000a2a6c1bd800f0ec6001c13d800d074e095432a88c902c2063c32883e30a3609e40f9812b0f2a424c025879903221ffc10d80e5021e03ac14180f91326068c54580470991003e003800d000a044c02e800b06761d44409827b074e12ac54d837b0d4e12444f5840d09ca08945568aaf156206947658f3d0ace295c32a891502c219440f985fd0a0e1cdc21e809a801b001c002800f024a136c3b1800d03e600e40928bdd01c212ac54d8011025a070a008c00b00ba06941bd85fd0d5a00440648add155a2ac442d885d1472295c8a3872f0e72062437b89328023002c19d805d0d5a18743ff881b103200943cd8a5109ee1cbc39c91a10dee28e45a58aad2381003e089826f000e001419d805d00161d44409827b0f9e12ac54d837b13d610345568aaf034a3b2c79e8915005a15ca003c835000b0004005805d132a039c42c8005002609ec003870705ee1d6400781250021003e005805d0eb209ec42c8bdd09b6121483e8dcd0cfa1912003c00100160174073800703e600140098015025609ec1d382550ec6265442c8019034a003c30e86ad03ee03d4076837b003a044423f866c803b1d8c00e807d01f9007602e81a503e60f7406a816123e2012c07f821b0506264468d8d43014d006602e800b0c9e01c41bd40158016017419d827b132a2164092803917ba069488a86ad03ee2aec70b837b14723b2c22889e707a9004e00080e7022a001c0028015002604ac00f401380020174383817f03a2036c22480431d0e0692002c00100ba002c19d800703e6265442c80190e0e0bdc3ac803b003a0e9c010827b00263dac5348cb31d96350c55e8a8b0a764ad48ca911311263c4c55a897f000a1b0a010c00101ce001c00e812b022a007e09b8092803b0004005805d0676001c0f9801905ee00ec1bd89950e0e17543ac885901ce04945ee801d04f6504488a84850bf22ae410b86451a8615dc55a91bb16d5007632780788033002c0008019074e005413d825501ce001c0958199132a216400e81a5001e02f40c9867f09860d4c09a806703460674084801e801f0004005805d067609ec12a800703e6265442c8bdd001e44541f18ab9157a2afc0b08d431e7a295c32d85f706f60cd435b85911da9007613d86550322058436883e3001e064c261401980ba0cec005800101ce04944ca800701c200e40d2801509b62f7413d91151572216455d8ecb13ce350c0fe893d00320dec028815b23761a4c8bd8903143e1d6c48580dd010e1a7c04a91f1098a02e200cc05d1a861adc73387ff00490056000803501cd00461d38f6b08da004a001c00100ba1c1c092865109b6000a006c0dd0291001e32b8001001601744ca885901ce0dec00386f50d4e388c47587ff0e0e206c40c8abb15721d8c7658a1d016e0e9c42491b10546002c19d88590c3a25ec0c2816f082e297c20c875b1c8d001e1bd89950ca2001c005800100ba216438382f70eb200545ee80ed0031001e005805d00020dec32881a50d6e003413d899510b2039c0038ef71b9a1bc423f848517ba04d4078400780ba002c00080e70ec619440d2800d04f60dec2a2899510b21ffc40d8819016e0e9c12a800702c20f8c00781930cfe130c09a8065033a00441c7855c801f09ec5ee84db2981001e00080e7132a04b406a8007032606c433f8134800f0174005833b0d6e) (ReplayFast.packedGroup 2 0x402e800b000a001c38382f70012003c00181f300760dec33c800b00ba0cec26d8bdd03e600ec1bd827b10a21d64255865b0c9e05840d285490c3a29a476084b713ce28d4156874a80070174000800b04f60bdc42887590e0e12ac0088003074e3b5c534800d1186)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462271 : (runProg 6 (evenMask 217) (s2462271,get4 s2462271 0) p2462271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  intro h32 h44 h51 h52 h58 h59 h61 h64 h96 h105 h107 h108 h115 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462271 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2754,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z806 1),Z3645,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R u96 Z1414 96),(R Z4087 u60 60),(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2034⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z2854 u115 115),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z974 u52 52),Z3816,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1545,Z2294⟩,⟨⟨Z459,(R (R Z3263 u123 123) u125 125),Z459,Z459⟩,⟨Z1105,Z3932,Z1105,Z1105⟩,Z1699,(R Z2404 u43 43)⟩,⟨⟨(R u6 Z635 6),Z3481,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1271,Z4008,Z1271,Z1271⟩,Z1881,(R (R Z2567 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z854,Z3684,Z854,Z854⟩,⟨Z1442,Z4119,Z1442,Z1442⟩,(R u57 Z2074 57)⟩,⟨⟨(R u71 Z312 71),Z2888,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z3861,Z1001,Z1001⟩,(R u96 Z1569 96),Z2329⟩,⟨⟨(R u107 Z510 107),Z3341,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u71 Z1148 71),Z3948,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1733,(R u107 Z2427 107)⟩,⟨⟨(R u70 Z673 70),Z3522,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1300,Z4027,Z1300,Z1300⟩,(R u6 Z1920 6),(R u51 Z2607 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2794,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z889,Z3733,Z889,Z889⟩,⟨(R Z1477 u125 125),Z4146,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2161⟩,⟨⟨(R u1 Z377 1),(R u57 Z2927 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1037,Z3886,Z1037,Z1037⟩,(R u96 Z1624 96),Z2348⟩,⟨⟨(R Z551 u44 44),Z3390,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u96 Z1191 96),Z3970,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u107 Z1783 107),(R u108 Z2466 108)⟩,⟨⟨(R u7 Z706 7),Z3574,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1336,Z4046,Z1336,Z1336⟩,Z1952,Z2692⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2815,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z926,Z3780,Z926,Z926⟩,(R u96 Z1510 96),(R u108 (R u107 Z2259 107) 108)⟩,⟨⟨Z427,(R (R Z3208 u125 125) u128 128),Z427,Z427⟩,⟨(R u6 Z1071 6),Z3910,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1655 1),Z2372⟩,⟨⟨(R Z601 u5 5),Z3439,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1231 57),Z3986,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u108 Z1836 108),(R u57 Z2506 57)⟩,⟨⟨Z752,Z3602,Z752,Z752⟩,⟨Z1378,Z4066,Z1378,Z1378⟩,(R u71 Z1994 71),(R Z2722 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2758,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z824 65),Z3654,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u96 Z1418 96),Z4104,(R u96 Z1418 96),(R u96 Z1418 96)⟩,Z2045⟩,⟨⟨(R u7 Z292 7),(R Z2858 u115 115),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z981,Z3827,Z981,Z981⟩,Z1550,(R Z2301 u61 61)⟩,⟨⟨Z469,Z3320,Z469,Z469⟩,⟨(R u7 Z1118 7),Z3936,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1707,Z2412⟩,⟨⟨(R u6 Z644 6),Z3491,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1277,Z4012,Z1277,Z1277⟩,Z1889,Z2573⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2781,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z863,Z3696,Z863,Z863⟩,⟨(R Z1452 u61 61),Z4132,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2117⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2895,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1005,Z3874,Z1005,Z1005⟩,Z1573,Z2333⟩,⟨⟨(R u107 Z519 107),Z3357,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u71 Z1155 71),Z3952,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1743,Z2439⟩,⟨⟨(R u70 Z679 70),Z3534,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1312,Z4031,Z1312,Z1312⟩,(R u6 Z1925 6),(R (R u51 Z2617 51) u52 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2803,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z896,Z3746,Z896,Z896⟩,⟨Z1481,Z4151,Z1481,Z1481⟩,(R u108 (R u107 Z2205 107) 108)⟩,⟨⟨(R u1 Z386 1),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1045,Z3898,Z1045,Z1045⟩,(R u96 Z1634 96),Z2358⟩,⟨⟨(R u108 Z562 108),Z3413,(R u108 Z562 108),(R u108 Z562 108)⟩,⟨(R u96 Z1198 96),(R Z3974 u60 60),(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1803,Z2476⟩,⟨⟨(R u71 Z720 71),Z3579,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1346 u59 59),Z4051,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1967 7),(R Z2696 u115 115)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2820,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z948 u115 115),Z3786,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1514,(R u108 Z2263 108)⟩,⟨⟨Z434,Z3231,Z434,Z434⟩,⟨(R u6 Z1077 6),Z3916,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1670 65),Z2378⟩,⟨⟨Z612,Z3446,Z612,Z612⟩,⟨(R u121 Z1246 121),Z3992,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1848,(R u121 Z2531 121)⟩,⟨⟨(R u96 Z771 96),Z3611,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨(R (R Z1401 u32 32) u60 60),Z4072,(R (R Z1401 u32 32) u60 60),(R (R Z1401 u32 32) u60 60)⟩,(R u71 Z2003 71),Z2730⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2762,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z832 65),Z3661,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1425,Z4109,Z1425,Z1425⟩,Z2054⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2869,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z988,Z3831,Z988,Z988⟩,(R Z1558 u32 32),Z2311⟩,⟨⟨Z477,Z3325,Z477,Z477⟩,⟨(R u7 Z1126 7),Z3940,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1718,Z2416⟩,⟨⟨(R u6 Z651 6),Z3509,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1286,Z4016,Z1286,Z1286⟩,(R Z1900 u69 69),Z2583⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2785,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z873,Z3703,Z873,Z873⟩,⟨Z1459,(R Z4137 u60 60),Z1459,Z1459⟩,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2904,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1019,Z3878,Z1019,Z1019⟩,Z1579,Z2337⟩,⟨⟨Z529,Z3376,Z529,Z529⟩,⟨Z1164,Z3958,Z1164,Z1164⟩,Z1747,(R Z2457 u44 44)⟩,⟨⟨(R u7 Z691 7),Z3550,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1320 u122 122),Z4036,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1940 70),Z2684⟩⟩,⟨⟨⟨Z164,(R u51 Z2807 51),Z164,Z164⟩,⟨Z903,Z3759,Z903,Z903⟩,⟨Z1490,Z4160,Z1490,Z1490⟩,(R u108 (R u107 Z2251 107) 108)⟩,⟨⟨(R u65 Z402 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1054 u69 69),Z3902,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R u96 Z1638 96) u128 128),Z2362⟩,⟨⟨(R u108 Z569 108),Z3424,(R u108 Z569 108),(R u108 Z569 108)⟩,⟨(R u96 Z1207 96),Z3978,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R Z1821 u44 44),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u71 Z727 71),Z3585,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1362,Z4056,Z1362,Z1362⟩,(R u7 Z1974 7),Z2703⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2834,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z952,Z3792,Z952,Z952⟩,(R u96 Z1519 96),(R u108 Z2268 108)⟩,⟨⟨Z443,(R (R Z3235 u61 61) u64 64),Z443,Z443⟩,⟨(R u70 Z1091 70),Z3922,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1682 65),Z2382⟩,⟨⟨Z619,Z3463,Z619,Z619⟩,⟨(R u121 Z1255 121),Z3998,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1860,Z2547⟩,⟨⟨(R u96 Z784 96),Z3623,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨Z1405,Z4076,Z1405,Z1405⟩,Z2016,Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2767,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z840,Z3668,Z840,Z840⟩,⟨Z1434,Z4114,Z1434,Z1434⟩,Z2062⟩,⟨⟨(R u71 Z308 71),(R Z2883 u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z995,Z3839,Z995,Z995⟩,(R u96 Z1564 96),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z503,Z3333,Z503,Z503⟩,⟨(R u71 Z1139 71),Z3944,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1725,(R u107 Z2421 107)⟩,⟨⟨(R u70 Z664 70),Z3515,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1293 u58 58),Z4021,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1912 6),(R Z2591 u122 122)⟩⟩,⟨⟨⟨Z88,Z2790,Z88,Z88⟩,⟨Z880,Z3710,Z880,Z880⟩,⟨Z1466,Z4142,Z1466,Z1466⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨Z368,(R Z2909 u128 128),Z368,Z368⟩,⟨(R Z1028 u5 5),Z3882,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u96 Z1616 96),Z2342⟩,⟨⟨Z539,Z3384,Z539,Z539⟩,⟨(R Z1184 u32 32),Z3964,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R Z1768 u43 43),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u7 Z700 7),Z3568,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1328,Z4041,Z1328,Z1328⟩,(R u70 Z1947 70),Z2688⟩⟩,⟨⟨⟨Z190,(R u51 Z2811 51),Z190,Z190⟩,⟨(R u51 Z913 51),Z3763,(R u51 Z913 51),(R u51 Z913 51)⟩,⟨(R Z1502 u32 32),Z4164,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R u108 (R u107 Z2255 107) 108)⟩,⟨⟨(R Z417 u105 105),Z3204,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1063 6),Z3906,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1647 1),Z2367⟩,⟨⟨Z584,Z3433,Z584,Z584⟩,⟨(R u57 Z1223 57),Z3982,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R Z1825 u44 44) u52 52),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z735,Z3593,Z735,Z735⟩,⟨(R Z1373 u123 123),Z4061,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1979,Z2710⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2841,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z963,Z3806,Z963,Z963⟩,Z1525,Z2278⟩,⟨⟨Z451,(R (R (R Z3258 u123 123) u125 125) u128 128),Z451,Z451⟩,⟨(R u70 Z1099 70),Z3926,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1694,Z2390⟩,⟨⟨(R Z628 u69 69),Z3471,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u121 Z1261 121),Z4002,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1875 u5 5),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u1 Z798 1),Z3635,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1409,Z4082,Z1409,Z1409⟩,Z2023,(R Z2750 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2755,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z811 1),Z3651,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1415,Z4088,Z1415,Z1415⟩,Z2035⟩,⟨⟨(R u7 Z285 7),(R Z2855 u115 115),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z975 u52 52),Z3817,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1546,(R Z2297 u61 61)⟩,⟨⟨Z463,Z3317,Z463,Z463⟩,⟨Z1110,(R Z3933 u60 60),Z1110,Z1110⟩,Z1701,(R u107 Z2409 107)⟩,⟨⟨(R u6 Z638 6),Z3483,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1272,(R Z4009 u60 60),Z1272,Z1272⟩,Z1883,Z2568⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2777,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z856,Z3689,Z856,Z856⟩,⟨Z1445,(R Z4120 u60 60),Z1445,Z1445⟩,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z313 71),Z2889,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z3866,Z1002,Z1002⟩,(R u96 Z1570 96),Z2330⟩,⟨⟨Z512,Z3351,Z512,Z512⟩,⟨(R u71 Z1150 71),Z3949,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1736,Z2432⟩,⟨⟨(R u70 Z674 70),Z3524,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1303,Z4028,Z1303,Z1303⟩,(R u6 Z1921 6),(R u51 Z2613 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2796,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z892,Z3735,Z892,Z892⟩,⟨(R Z1478 u125 125),Z4148,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u1 Z379 1),(R u57 Z2928 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1039,Z3895,Z1039,Z1039⟩,(R u96 Z1625 96),Z2351⟩,⟨⟨(R Z552 u44 44),Z3401,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1193,Z3971,Z1193,Z1193⟩,(R Z1795 u115 115),Z2470⟩,⟨⟨Z709,Z3575,Z709,Z709⟩,⟨Z1339,Z4047,Z1339,Z1339⟩,Z1958,Z2693⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u51 Z2817 51),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z929,Z3782,Z929,Z929⟩,(R u96 Z1511 96),(R u108 Z2260 108)⟩,⟨⟨Z428,(R (R Z3209 u122 122) u125 125),Z428,Z428⟩,⟨(R u6 Z1073 6),Z3911,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1658 1),Z2374⟩,⟨⟨(R Z602 u5 5),Z3441,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1232 57),Z3987,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1837,(R u121 Z2519 121)⟩,⟨⟨(R Z760 u32 32),Z3603,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1383,Z4068,Z1383,Z1383⟩,(R u71 Z1997 71),(R Z2726 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2759,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z826 65),Z3656,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R u96 Z1419 96),Z4105,(R u96 Z1419 96),(R u96 Z1419 96)⟩,Z2048⟩,⟨⟨(R u7 Z295 7),Z2859,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z983,Z3828,Z983,Z983⟩,Z1552,(R Z2302 u61 61)⟩,⟨⟨Z472,Z3321,Z472,Z472⟩,⟨(R u7 Z1120 7),Z3937,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1710,(R u107 Z2413 107)⟩,⟨⟨(R u6 Z647 6),Z3495,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1280,Z4013,Z1280,Z1280⟩,Z1890,Z2577⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2782,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z866,Z3697,Z866,Z866⟩,⟨(R Z1453 u61 61),Z4133,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2122⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2897,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1009,Z3875,Z1009,Z1009⟩,Z1575,Z2334⟩,⟨⟨Z521,Z3372,Z521,Z521⟩,⟨(R u71 Z1156 71),Z3955,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1744,Z2444⟩,⟨⟨Z682,Z3545,Z682,Z682⟩,⟨(R Z1317 u122 122),Z4032,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1926,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩⟩,⟨⟨⟨Z161,Z2804,Z161,Z161⟩,⟨Z898,Z3754,Z898,Z898⟩,⟨Z1486,Z4152,Z1486,Z1486⟩,(R u107 Z2214 107)⟩,⟨⟨Z391,(R u108 Z3098 108),Z391,Z391⟩,⟨Z1048,Z3899,Z1048,Z1048⟩,(R (R u96 Z1635 96) u128 128),Z2359⟩,⟨⟨Z564,Z3415,Z564,Z564⟩,⟨(R u96 Z1200 96),Z3975,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1806,(R u108 Z2479 108)⟩,⟨⟨(R u71 Z721 71),Z3581,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1348 u59 59),Z4052,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1968 7),(R Z2697 u115 115)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2821,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z949 u115 115),Z3787,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1516,(R u108 Z2265 108)⟩,⟨⟨Z437,(R (R (R Z3232 u59 59) u61 61) u64 64),Z437,Z437⟩,⟨Z1079,Z3917,Z1079,Z1079⟩,(R u65 Z1673 65),Z2379⟩,⟨⟨Z613,Z3454,Z613,Z613⟩,⟨(R u121 Z1249 121),Z3993,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1852,(R u121 Z2532 121)⟩,⟨⟨(R u96 Z775 96),Z3613,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R u96 Z1402 96),Z4073,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u71 Z2004 71),Z2733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z834 65),Z3663,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1428,(R Z4110 u60 60),Z1428,Z1428⟩,Z2059⟩,⟨⟨(R u71 Z301 71),(R (R Z2880 u52 52) u64 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z989,Z3833,Z989,Z989⟩,(R u96 Z1561 96),Z2317⟩,⟨⟨Z480,Z3327,Z480,Z480⟩,⟨(R u7 Z1127 7),Z3941,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1720,Z2418⟩,⟨⟨(R u6 Z653 6),Z3510,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1290,Z4017,Z1290,Z1290⟩,(R Z1901 u69 69),Z2586⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2786,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z875,Z3706,Z875,Z875⟩,⟨Z1460,Z4138,Z1460,Z1460⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z2906 u128 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1022,Z3879,Z1022,Z1022⟩,Z1586,Z2339⟩,⟨⟨Z533,Z3378,Z533,Z533⟩,⟨Z1167,Z3961,Z1167,Z1167⟩,(R u51 Z1749 51),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u7 Z694 7),Z3563,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1321 u122 122),Z4037,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1941 70),Z2685⟩⟩,⟨⟨⟨Z187,Z2808,Z187,Z187⟩,⟨(R u51 Z905 51),Z3760,(R u51 Z905 51),(R u51 Z905 51)⟩,⟨Z1491,Z4161,Z1491,Z1491⟩,(R u108 (R u107 Z2252 107) 108)⟩,⟨⟨(R u65 Z405 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1055 u69 69),Z3903,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R u96 Z1639 96) u128 128),Z2363⟩,⟨⟨Z574,Z3425,Z574,Z574⟩,⟨Z1212,Z3979,Z1212,Z1212⟩,(R Z1822 u52 52),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z729 71),Z3586,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1370 u123 123),Z4058,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1976 7),Z2704⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2835,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z954,Z3801,Z954,Z954⟩,(R u96 Z1520 96),(R u108 Z2269 108)⟩,⟨⟨Z446,(R (R Z3236 u59 59) u64 64),Z446,Z446⟩,⟨(R u70 Z1093 70),Z3923,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1685 65),Z2384⟩,⟨⟨Z622,Z3464,Z622,Z622⟩,⟨(R u121 Z1257 121),Z3999,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1866,Z2548⟩,⟨⟨Z787,Z3629,Z787,Z787⟩,⟨(R u96 Z1406 96),Z4078,(R u96 Z1406 96),(R u96 Z1406 96)⟩,Z2017,Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2768,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3670,Z845,Z845⟩,⟨Z1436,Z4115,Z1436,Z1436⟩,Z2063⟩,⟨⟨(R u71 Z309 71),(R (R Z2884 u52 52) u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,Z3840,Z998,Z998⟩,(R u96 Z1565 96),(R Z2326 u125 125)⟩,⟨⟨(R u107 Z504 107),Z3335,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1142 71),Z3945,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1727,Z2422⟩,⟨⟨(R u70 Z667 70),Z3517,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1294 u58 58),Z4023,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1914 6),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2791,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,Z3712,Z882,Z882⟩,⟨Z1468,Z4143,Z1468,Z1468⟩,(R u108 Z2154 108)⟩,⟨⟨(R u1 Z370 1),(R Z2910 u128 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1032,Z3883,Z1032,Z1032⟩,(R u96 Z1618 96),Z2343⟩,⟨⟨Z544,Z3385,Z544,Z544⟩,⟨(R Z1187 u32 32),Z3965,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1773,(R u108 Z2462 108)⟩,⟨⟨(R u7 Z701 7),Z3569,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1330,Z4043,Z1330,Z1330⟩,(R u70 Z1949 70),Z2689⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u51 Z2812 51),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u51 Z916 51),Z3775,(R u51 Z916 51),(R u51 Z916 51)⟩,⟨(R Z1505 u32 32),(R Z4165 u60 60),(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R u108 (R u107 Z2256 107) 108)⟩,⟨⟨Z421,(R (R (R Z3205 u122 122) u125 125) u128 128),Z421,Z421⟩,⟨(R u6 Z1065 6),Z3907,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1649 1),Z2368⟩,⟨⟨Z590,Z3434,Z590,Z590⟩,⟨(R u57 Z1225 57),Z3983,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1828,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z739,Z3595,Z739,Z739⟩,⟨(R Z1374 u123 123),Z4062,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z1988 71),Z2712⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2846,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z965,Z3808,Z965,Z965⟩,Z1526,Z2280⟩,⟨⟨Z453,(R (R (R Z3259 u123 123) u125 125) u128 128),Z453,Z453⟩,⟨(R u70 Z1100 70),Z3929,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1695,Z2392⟩,⟨⟨(R Z631 u69 69),Z3472,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1263,Z4005,Z1263,Z1263⟩,(R Z1876 u5 5),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u1 Z800 1),Z3641,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1410,Z4083,Z1410,Z1410⟩,Z2025,(R Z2751 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z814,Z3652,Z814,Z814⟩,⟨Z1416,Z4089,Z1416,Z1416⟩,Z2040⟩,⟨⟨(R u7 Z286 7),Z2856,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z976 u52 52),Z3823,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1547,(R Z2299 u61 61)⟩,⟨⟨Z466,Z3318,Z466,Z466⟩,⟨(R u7 Z1113 7),(R Z3934 u60 60),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1704,Z2410⟩,⟨⟨(R u6 Z641 6),Z3486,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1274,(R Z4010 u60 60),Z1274,Z1274⟩,Z1884,Z2570⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2778,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z858,Z3690,Z858,Z858⟩,⟨(R Z1450 u61 61),Z4121,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2083 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2891,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1003,Z3868,Z1003,Z1003⟩,Z1571,Z2331⟩,⟨⟨(R u107 Z513 107),Z3352,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u71 Z1152 71),Z3950,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1741,Z2435⟩,⟨⟨(R u70 Z676 70),Z3525,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1306,(R Z4029 u60 60),Z1306,Z1306⟩,(R u6 Z1923 6),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2797,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z894,Z3737,Z894,Z894⟩,⟨(R Z1479 u125 125),Z4149,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u108 (R u107 Z2201 107) 108)⟩,⟨⟨(R u1 Z383 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1041,Z3896,Z1041,Z1041⟩,(R u96 Z1627 96),Z2356⟩,⟨⟨(R Z553 u44 44),Z3410,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u96 Z1194 96),Z3972,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1799,(R u108 Z2472 108)⟩,⟨⟨(R u71 Z714 71),Z3577,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1344 u59 59),Z4048,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1962 7),(R Z2694 u115 115)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u51 Z2818 51),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z935,Z3783,Z935,Z935⟩,Z1512,(R u108 Z2261 108)⟩,⟨⟨Z431,(R (R Z3210 u122 122) u128 128),Z431,Z431⟩,⟨(R u6 Z1074 6),Z3912,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1659 1),Z2376⟩,⟨⟨Z609,Z3443,Z609,Z609⟩,⟨(R u57 Z1234 57),Z3988,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u108 Z1839 108),(R u121 Z2522 121)⟩,⟨⟨(R Z763 u32 32),Z3606,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1389,Z4069,Z1389,Z1389⟩,(R u71 Z1999 71),Z2727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2760,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z828 65),Z3658,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R u96 Z1420 96),Z4106,(R u96 Z1420 96),(R u96 Z1420 96)⟩,Z2049⟩,⟨⟨(R u7 Z296 7),Z2862,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z984,Z3829,Z984,Z984⟩,Z1553,Z2304⟩,⟨⟨Z473,Z3322,Z473,Z473⟩,⟨(R u7 Z1122 7),Z3938,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1715,(R u107 Z2414 107)⟩,⟨⟨(R u6 Z648 6),Z3501,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1281,Z4014,Z1281,Z1281⟩,Z1892,Z2579⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2783,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z868,Z3699,Z868,Z868⟩,⟨(R Z1454 u61 61),Z4135,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2124⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2898,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1013,Z3876,Z1013,Z1013⟩,Z1576,Z2335⟩,⟨⟨Z527,Z3373,Z527,Z527⟩,⟨Z1158,Z3956,Z1158,Z1158⟩,Z1745,Z2450⟩,⟨⟨Z686,Z3546,Z686,Z686⟩,⟨(R Z1318 u122 122),Z4033,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1935 70),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩⟩,⟨⟨⟨Z162,Z2805,Z162,Z162⟩,⟨Z900,Z3756,Z900,Z900⟩,⟨Z1487,Z4158,Z1487,Z1487⟩,(R (R u107 (R Z2222 u105 105) 107) u123 123)⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1051 u69 69),Z3900,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R u96 Z1636 96) u128 128),Z2360⟩,⟨⟨(R u108 Z566 108),Z3417,(R u108 Z566 108),(R u108 Z566 108)⟩,⟨Z1202,Z3976,Z1202,Z1202⟩,Z1812,(R Z2485 u128 128)⟩,⟨⟨(R u71 Z723 71),Z3582,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1351,Z4054,Z1351,Z1351⟩,(R u7 Z1971 7),(R Z2698 u115 115)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u51 Z2823 51),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z950 u115 115),Z3789,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1517,(R u108 Z2266 108)⟩,⟨⟨Z440,(R (R (R Z3233 u59 59) u61 61) u64 64),Z440,Z440⟩,⟨(R u70 Z1086 70),Z3918,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1676 65),Z2380⟩,⟨⟨Z616,Z3456,Z616,Z616⟩,⟨(R u121 Z1251 121),Z3994,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1855,(R Z2537 u115 115)⟩,⟨⟨(R u96 Z777 96),Z3620,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1403,(R Z4074 u60 60),Z1403,Z1403⟩,Z2005,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2765,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z835 65),Z3665,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1430,Z4111,Z1430,Z1430⟩,Z2060⟩,⟨⟨(R u71 Z302 71),(R (R Z2881 u52 52) u64 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z990,Z3835,Z990,Z990⟩,(R u96 Z1562 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R Z496 u43 43),Z3328,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u7 Z1129 7),Z3942,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1721,(R u107 Z2419 107)⟩,⟨⟨Z656,Z3512,Z656,Z656⟩,⟨(R Z1291 u58 58),Z4018,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1905,(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2787,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z876,Z3707,Z876,Z876⟩,⟨Z1462,Z4139,Z1462,Z1462⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z2907 u128 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1025 u5 5),Z3880,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u96 Z1614 96),Z2340⟩,⟨⟨Z535,Z3380,Z535,Z535⟩,⟨Z1170,Z3962,Z1170,Z1170⟩,(R u51 Z1752 51),(R Z2459 u64 64)⟩,⟨⟨(R u7 Z695 7),Z3564,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1322,Z4039,Z1322,Z1322⟩,(R u70 Z1944 70),Z2686⟩⟩,⟨⟨⟨Z188,Z2809,Z188,Z188⟩,⟨(R u51 Z907 51),Z3761,(R u51 Z907 51),(R u51 Z907 51)⟩,⟨Z1499,(R Z4162 u60 60),Z1499,Z1499⟩,(R u108 (R u107 Z2253 107) 108)⟩,⟨⟨(R u65 Z408 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1057,Z3904,Z1057,Z1057⟩,Z1640,Z2365⟩,⟨⟨Z580,Z3427,Z580,Z580⟩,⟨Z1216,Z3980,Z1216,Z1216⟩,(R (R Z1823 u44 44) u52 52),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z730 71),Z3589,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1371 u123 123),Z4059,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1977 7),Z2706⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2836,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z959,Z3803,Z959,Z959⟩,(R u96 Z1522 96),(R u108 Z2275 108)⟩,⟨⟨Z448,(R (R Z3237 u59 59) u61 61),Z448,Z448⟩,⟨(R u70 Z1095 70),Z3924,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1687 u105 105),Z2385⟩,⟨⟨Z625,Z3469,Z625,Z625⟩,⟨(R u121 Z1258 121),Z4000,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1869,Z2551⟩,⟨⟨Z792,Z3632,Z792,Z792⟩,⟨(R u96 Z1407 96),Z4079,(R u96 Z1407 96),(R u96 Z1407 96)⟩,Z2019,(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2770,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z847,Z3675,Z847,Z847⟩,⟨Z1439,Z4116,Z1439,Z1439⟩,(R u57 Z2070 57)⟩,⟨⟨(R u71 Z310 71),(R (R Z2885 u52 52) u64 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z999,Z3841,Z999,Z999⟩,(R u96 Z1566 96),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z506,Z3337,Z506,Z506⟩,⟨(R u71 Z1144 71),Z3946,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1730,Z2424⟩,⟨⟨(R u70 Z668 70),Z3519,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1295 u58 58),Z4024,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1915 6),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2792,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z884,Z3713,Z884,Z884⟩,⟨Z1471,(R Z4144 u60 60),Z1471,Z1471⟩,(R u108 Z2156 108)⟩,⟨⟨(R u1 Z373 1),(R Z2911 u128 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1034,Z3884,Z1034,Z1034⟩,(R u96 Z1619 96),Z2345⟩,⟨⟨(R Z549 u44 44),Z3386,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R Z1189 u32 32),Z3966,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u107 Z1774 107),Z2463⟩,⟨⟨(R u7 Z703 7),Z3570,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1333,Z4044,Z1333,Z1333⟩,(R u70 Z1950 70),Z2690⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u51 Z2813 51),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z919,Z3776,Z919,Z919⟩,⟨(R u96 Z1508 96),(R Z4166 u60 60),(R u96 Z1508 96),(R u96 Z1508 96)⟩,(R u108 (R u107 Z2257 107) 108)⟩,⟨⟨Z424,(R (R (R Z3206 u122 122) u125 125) u128 128),Z424,Z424⟩,⟨(R u6 Z1067 6),Z3908,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1650 1),Z2369⟩,⟨⟨Z596,Z3436,Z596,Z596⟩,⟨(R u57 Z1226 57),Z3984,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u108 Z1830 108),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z743,Z3596,Z743,Z743⟩,⟨Z1375,Z4063,Z1375,Z1375⟩,(R u71 Z1991 71),Z2713⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2847,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z972,Z3810,Z972,Z972⟩,Z1532,Z2281⟩,⟨⟨Z454,(R (R (R Z3260 u123 123) u125 125) u128 128),Z454,Z454⟩,⟨(R u70 Z1102 70),Z3930,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1696,Z2396⟩,⟨⟨(R Z632 u69 69),Z3477,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1269,Z4006,Z1269,Z1269⟩,Z1879,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u1 Z802 1),Z3642,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R u96 Z1412 96),Z4085,(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2028,(R Z2752 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2757,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z821 65),Z3653,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1417,Z4102,Z1417,Z1417⟩,Z2043⟩,⟨⟨(R u7 Z287 7),(R Z2857 u115 115),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z977 u52 52),Z3826,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1549,(R Z2300 u61 61)⟩,⟨⟨Z468,Z3319,Z468,Z468⟩,⟨(R u7 Z1116 7),Z3935,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1705,Z2411⟩,⟨⟨(R u6 Z642 6),Z3488,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1275,Z4011,Z1275,Z1275⟩,Z1886,Z2571⟩⟩,⟨⟨⟨Z35,Z2780,Z35,Z35⟩,⟨Z860,Z3691,Z860,Z860⟩,⟨(R Z1451 u61 61),Z4122,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R Z2086 u43 43)⟩,⟨⟨Z315,Z2892,Z315,Z315⟩,⟨Z1004,Z3873,Z1004,Z1004⟩,Z1572,Z2332⟩,⟨⟨(R u107 Z516 107),Z3353,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u71 Z1153 71),Z3951,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1742,Z2437⟩,⟨⟨(R u70 Z677 70),Z3531,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1307,Z4030,Z1307,Z1307⟩,(R u6 Z1924 6),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2802,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z895,Z3739,Z895,Z895⟩,⟨(R Z1480 u125 125),(R Z4150 u60 60),(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u108 (R u107 Z2203 107) 108)⟩,⟨⟨(R u1 Z385 1),(R u121 Z2943 121),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1043,Z3897,Z1043,Z1043⟩,(R u96 Z1630 96),Z2357⟩,⟨⟨(R u108 Z560 108),Z3412,(R u108 Z560 108),(R u108 Z560 108)⟩,⟨Z1196,(R Z3973 u60 60),Z1196,Z1196⟩,Z1800,(R u108 Z2474 108)⟩,⟨⟨(R u71 Z717 71),Z3578,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1345 u59 59),Z4049,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1965 7),(R Z2695 u115 115)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u51 Z2819 51),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z947 u115 115),Z3784,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1513,(R u108 Z2262 108)⟩,⟨⟨Z433,Z3211,Z433,Z433⟩,⟨(R u6 Z1076 6),Z3915,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1661,Z2377⟩,⟨⟨Z610,Z3445,Z610,Z610⟩,⟨(R u57 Z1235 57),Z3991,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u108 Z1842 108),(R u121 Z2523 121)⟩,⟨⟨(R u96 Z768 96),Z3610,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨(R (R Z1400 u32 32) u60 60),Z4070,(R (R Z1400 u32 32) u60 60),(R (R Z1400 u32 32) u60 60)⟩,(R u71 Z2000 71),Z2729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2761,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3660,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1421,Z4108,Z1421,Z1421⟩,Z2051⟩,⟨⟨(R u7 Z297 7),Z2863,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z986,Z3830,Z986,Z986⟩,(R Z1555 u32 32),Z2306⟩,⟨⟨Z474,Z3323,Z474,Z474⟩,⟨(R u7 Z1124 7),Z3939,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1716,(R u107 Z2415 107)⟩,⟨⟨(R u6 Z650 6),Z3508,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1283,Z4015,Z1283,Z1283⟩,Z1895,Z2580⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2784,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z872,Z3701,Z872,Z872⟩,⟨Z1457,Z4136,Z1457,Z1457⟩,Z2126⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2901,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1017,Z3877,Z1017,Z1017⟩,Z1578,Z2336⟩,⟨⟨Z528,Z3375,Z528,Z528⟩,⟨Z1163,Z3957,Z1163,Z1163⟩,Z1746,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u7 Z688 7),Z3547,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1319 u122 122),Z4034,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1938 70),(R (R u51 Z2620 51) u59 59)⟩⟩,⟨⟨⟨Z163,Z2806,Z163,Z163⟩,⟨(R u51 Z902 51),Z3758,(R u51 Z902 51),(R u51 Z902 51)⟩,⟨Z1488,(R Z4159 u60 60),Z1488,Z1488⟩,(R u108 (R u107 Z2250 107) 108)⟩,⟨⟨(R u65 Z399 65),Z3158,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1053 u69 69),Z3901,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R u96 Z1637 96) u128 128),Z2361⟩,⟨⟨(R u108 Z568 108),Z3422,(R u108 Z568 108),(R u108 Z568 108)⟩,⟨(R u96 Z1204 96),Z3977,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R (R Z1820 u44 44) u52 52),Z2488⟩,⟨⟨(R u71 Z726 71),Z3583,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1356,Z4055,Z1356,Z1356⟩,(R u7 Z1973 7),Z2700⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u51 Z2824 51),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z951,Z3791,Z951,Z951⟩,(R u96 Z1518 96),(R u108 Z2267 108)⟩,⟨⟨Z442,(R (R (R Z3234 u59 59) u61 61) u64 64),Z442,Z442⟩,⟨(R u70 Z1089 70),Z3921,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1679 65),Z2381⟩,⟨⟨Z618,Z3458,Z618,Z618⟩,⟨(R u121 Z1252 121),Z3997,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1858,Z2541⟩,⟨⟨(R u96 Z781 96),Z3621,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨Z1404,Z4075,Z1404,Z1404⟩,Z2011,Z2738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2766,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z837 65),Z3666,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1431,Z4112,Z1431,Z1431⟩,Z2061⟩,⟨⟨(R u71 Z303 71),(R Z2882 u52 52),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z992,Z3837,Z992,Z992⟩,(R u96 Z1563 96),(R Z2324 u105 105)⟩,⟨⟨(R Z500 u43 43),Z3331,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u7 Z1130 7),Z3943,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1722,(R u107 Z2420 107)⟩,⟨⟨(R u70 Z661 70),Z3514,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1292 u58 58),Z4020,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1909 6),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2788,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z878,Z3708,Z878,Z878⟩,⟨Z1465,Z4140,Z1465,Z1465⟩,(R Z2142 u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2908,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1027 u5 5),Z3881,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u96 Z1615 96),Z2341⟩,⟨⟨Z538,Z3382,Z538,Z538⟩,⟨Z1176,Z3963,Z1176,Z1176⟩,(R u51 Z1758 51),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3566,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1327,Z4040,Z1327,Z1327⟩,(R u70 Z1946 70),Z2687⟩⟩,⟨⟨⟨Z189,Z2810,Z189,Z189⟩,⟨(R u51 Z911 51),Z3762,(R u51 Z911 51),(R u51 Z911 51)⟩,⟨Z1500,Z4163,Z1500,Z1500⟩,(R u108 (R u107 Z2254 107) 108)⟩,⟨⟨(R u65 Z411 65),(R (R Z3183 u58 58) u61 61),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1060 6),Z3905,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1644 1),Z2366⟩,⟨⟨Z583,Z3432,Z583,Z583⟩,⟨(R u57 Z1220 57),Z3981,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R (R Z1824 u44 44) u52 52),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z732 71),Z3591,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1372 u123 123),(R Z4060 u60 60),(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1978 7),Z2707⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2840,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z962,Z3805,Z962,Z962⟩,(R u96 Z1523 96),Z2276⟩,⟨⟨Z450,Z3257,Z450,Z450⟩,⟨(R u70 Z1097 70),Z3925,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1693,Z2386⟩,⟨⟨(R Z627 u69 69),Z3470,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u121 Z1260 121),Z4001,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1874 u5 5),Z2560⟩,⟨⟨(R u1 Z795 1),Z3633,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u96 Z1408 96),Z4081,(R u96 Z1408 96),(R u96 Z1408 96)⟩,Z2022,(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2771,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z849,Z3680,Z849,Z849⟩,⟨Z1440,Z4118,Z1440,Z1440⟩,(R u57 Z2072 57)⟩,⟨⟨(R u71 Z311 71),Z2886,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z3854,Z1000,Z1000⟩,(R u96 Z1567 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u107 Z507 107),Z3339,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1146 71),Z3947,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1731,(R u107 Z2425 107)⟩,⟨⟨(R u70 Z670 70),Z3521,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1297,Z4025,Z1297,Z1297⟩,(R u6 Z1918 6),(R u51 Z2606 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2793,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z886,Z3715,Z886,Z886⟩,⟨(R Z1476 u125 125),Z4145,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u108 Z2158 108)⟩,⟨⟨(R u1 Z376 1),(R u57 Z2926 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1035,Z3885,Z1035,Z1035⟩,(R u96 Z1621 96),Z2346⟩,⟨⟨(R Z550 u44 44),Z3388,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1190,Z3969,Z1190,Z1190⟩,(R u107 Z1777 107),Z2465⟩,⟨⟨(R u7 Z704 7),Z3572,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1334,(R Z4045 u60 60),Z1334,Z1334⟩,(R u70 Z1951 70),Z2691⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2814,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z925,Z3778,Z925,Z925⟩,⟨(R u96 Z1509 96),Z4167,(R u96 Z1509 96),(R u96 Z1509 96)⟩,(R u108 (R u107 Z2258 107) 108)⟩,⟨⟨Z425,(R (R (R Z3207 u122 122) u125 125) u128 128),Z425,Z425⟩,⟨(R u6 Z1069 6),Z3909,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1653 1),Z2371⟩,⟨⟨Z599,Z3437,Z599,Z599⟩,⟨(R u57 Z1229 57),Z3985,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u108 Z1833 108),(R u57 Z2505 57)⟩,⟨⟨Z746,Z3598,Z746,Z746⟩,⟨Z1377,Z4065,Z1377,Z1377⟩,(R u71 Z1993 71),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2853 u115 115),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z973 u52 52),Z3811,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1534,Z2283⟩,⟨⟨Z457,(R (R Z3261 u125 125) u128 128),Z457,Z457⟩,⟨(R u70 Z1103 70),Z3931,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1698,Z2398⟩,⟨⟨Z633,Z3479,Z633,Z633⟩,⟨Z1270,Z4007,Z1270,Z1270⟩,Z1880,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z804 1),Z3644,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R u96 Z1413 96),Z4086,(R u96 Z1413 96),(R u96 Z1413 96)⟩,Z2033,Z2753⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462271 ok2462271)
