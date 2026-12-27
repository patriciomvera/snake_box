import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2460727 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309873) (lf 155653) (lf 155653)) (node (lf 1351843) (lf 126455917625396) (lf 1351843) (lf 1351843)) (lf 139100906021045) (lf 7181475939)) (node (node (lf 385031) (lf 3318163) (lf 385031) (lf 385031)) (lf 10920724719606218145828) (lf 6778626117) (lf 131407411765419)) (node (node (lf 30238247673875) (lf 3506559) (lf 30238247673875) (lf 30238247673875)) (lf 4228259887) (lf 5302214727) (lf 1076488969238724782)) (node (node (lf 120407194820755) (lf 16644104312) (lf 120407194820755) (lf 120407194820755)) (lf 12819292311) (lf 136354006220952) (lf 3178765))) (node (node (node (lf 1597587) (lf 3440955) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044227608580) (lf 117660227125306) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 69823216705567) (lf 1603340847750348836)) (node (node (lf 139273) (lf 3359079) (lf 139273) (lf 139273)) (lf 6789194545579406164104) (lf 5839118407) (lf 8389501029)) (node (node (lf 118209782145171) (lf 12214902838) (lf 118209782145171) (lf 118209782145171)) (lf 12819226791) (lf 14027423888) (lf 25233924152)) (node (node (lf 237589) (lf 14228267092) (lf 237589) (lf 237589)) (lf 12416639157) (lf 1024091) (lf 3227925))) (node (node (node (lf 581639) (lf 3227975) (lf 581639) (lf 581639)) (node (lf 56627600613411) (lf 119861129461846) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866527) (lf 131407277777063)) (node (node (lf 10403094675) (lf 3441009) (lf 10403094675) (lf 10403094675)) (lf 129204361732267) (lf 180324605132808) (lf 1135037413930598572)) (node (node (lf 10330428900450345598996) (lf 16644087928) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1482915) (lf 119311307415701) (lf 1720444884026638398)) (node (node (lf 4228112407) (lf 17046839422) (lf 4228112407) (lf 4228112407)) (lf 136901614182553) (lf 6376087639) (lf 3178785))) (node (node (node (lf 368669) (lf 3375445) (lf 368669) (lf 368669)) (node (lf 127005875314855) (lf 138553766936676) (lf 127005875314855) (lf 127005875314855)) (lf 5033730115) (lf 1925227)) (node (node (lf 83418980840616371454885892) (lf 3473785) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4094009381) (lf 129207314800843) (lf 61030076833871)) (node (node (lf 7969822186296669536392) (lf 12214919222) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1387141674136010772) (lf 122610110881991) (lf 3227907)) (node (node (lf 2214846489) (lf 102265856147496) (lf 2214846489) (lf 2214846489)) (lf 12550758555) (lf 105785658223678075989245982) (lf 3309863)))) (node (node (node (node (lf 548871) (lf 3473717) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 139650057355316) (lf 1351717) (lf 1351717)) (lf 12685058205) (lf 6913024067)) (node (node (lf 9961593105864873607174) (lf 3473761) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318121824421) (lf 117111747289283) (lf 129758144315562)) (node (node (lf 47832447000599) (lf 1106053) (lf 47832447000599) (lf 47832447000599)) (lf 7449468971) (lf 7449731143) (lf 202317522370608)) (node (node (lf 981871590655615122) (lf 17046757502) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 6376087627) (lf 3293453))) (node (node (node (lf 73733) (lf 3277117) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 128655343566906) (lf 125905692565667) (lf 125905692565667)) (lf 11732696719070832476190) (lf 130307497435301)) (node (node (lf 1319057) (lf 3506535) (lf 1319057) (lf 1319057)) (lf 8560118009301034123400) (lf 56630687948871) (lf 8389500973)) (node (node (lf 7896026202252887867526) (lf 14228168788) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1450033) (lf 5704933395) (lf 136904835801273)) (node (node (lf 12684861595) (lf 14630920282) (lf 12684861595) (lf 12684861595)) (lf 101717107875993) (lf 6107602973) (lf 3227927))) (node (node (node (lf 1630343) (lf 3424585) (lf 1630343) (lf 1630343)) (node (lf 30239724199971) (lf 136353804124246) (lf 30239724199971) (lf 30239724199971)) (lf 1564861) (lf 130857454854310)) (node (node (lf 1269907) (lf 3539313) (lf 1269907) (lf 1269907)) (lf 129205167055019) (lf 58829040083011) (lf 1135037413527748780)) (node (node (lf 88520954929301) (lf 17046741118) (lf 88520954929301) (lf 88520954929301)) (lf 1499283) (lf 118761551593620) (lf 17114587327)) (node (node (lf 10805829783) (lf 102264782405656) (lf 10805829783) (lf 10805829783)) (lf 34638710399003) (lf 6376054863) (lf 3293473))) (node (node (node (lf 1417361) (lf 3359063) (lf 1417361) (lf 1417361)) (node (lf 6715398561535624495238) (lf 138553901154406) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 6644359235) (lf 59930564976683)) (node (node (lf 99516339626131) (lf 3375485) (lf 99516339626131) (lf 99516339626131)) (lf 11611234469) (lf 1053962173398221003) (lf 69826438291535)) (node (node (lf 32437673631771) (lf 14228185172) (lf 32437673631771) (lf 32437673631771)) (lf 103915996881045) (lf 122060287959238) (lf 3293443)) (node (node (lf 10805829785) (lf 125355600674856) (lf 10805829785) (lf 10805829785)) (lf 33539064504349) (lf 140202699612367) (lf 3457321)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408183) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 119858981978166) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971885) (lf 106993846205060452603936802)) (node (node (lf 1302663) (lf 3228003) (lf 1302663) (lf 1302663)) (lf 128104984289447) (lf 954875284410613892) (lf 8389501035)) (node (node (lf 84023517438318590189256710) (lf 1187973) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 91277957943850287122169894) (lf 13893198023) (lf 24696946736)) (node (node (lf 2214830107) (lf 11275477032) (lf 2214830107) (lf 2214830107)) (lf 31339772715033) (lf 122610245001371) (lf 3244303))) (node (node (node (lf 1122437) (lf 3547567) (lf 1122437) (lf 1122437)) (node (lf 125906229469349) (lf 117661971955796) (lf 125906229469349) (lf 125906229469349)) (lf 12819325087) (lf 129757741613220)) (node (node (lf 1543675923) (lf 3441003) (lf 1543675923) (lf 1543675923)) (lf 32438613270563) (lf 127008023044291) (lf 139104127639781)) (node (node (lf 13745439023113) (lf 14630821978) (lf 13745439023113) (lf 13745439023113)) (lf 11215841098488869093392) (lf 6107586627) (lf 208915598770236)) (node (node (lf 1302559) (lf 15436226662) (lf 1302559) (lf 1302559)) (lf 12416622745) (lf 1024085) (lf 3424537))) (node (node (node (lf 684626317392527492) (lf 3162443) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88858040197222780681601030) (lf 126458467762266) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1548473) (lf 136904835916005)) (node (node (lf 29139004465171) (lf 3473779) (lf 29139004465171) (lf 29139004465171)) (lf 1053944578930204834) (lf 12175328513094859710530) (lf 7449960527)) (node (node (lf 119307817394327) (lf 1187975) (lf 119307817394327) (lf 119307817394327)) (lf 1482805) (lf 52232641470535) (lf 2089213)) (node (node (lf 12819095707) (lf 125354526933016) (lf 12819095707) (lf 12819095707)) (lf 1414164371881811994) (lf 8523603999) (lf 3178789))) (node (node (node (lf 1679493) (lf 3490135) (lf 1679493) (lf 1679493)) (node (lf 26940786663461) (lf 139653681234026) (lf 26940786663461) (lf 26940786663461)) (lf 13624729795) (lf 13355938164705535475786)) (node (node (lf 117108525703317) (lf 3473789) (lf 117108525703317) (lf 117108525703317)) (lf 15906250925) (lf 630853) (lf 131407411994831)) (node (node (lf 50031738707987) (lf 14630838362) (lf 50031738707987) (lf 50031738707987)) (lf 31339772698647) (lf 999917878962077846) (lf 3482023)) (node (node (lf 2617548835) (lf 138549740404776) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 1144036915530088654) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 136351656640566) (lf 55528894341157) (lf 55528894341157)) (lf 34638576148527) (lf 59930162274341)) (node (node (lf 1695903) (lf 3424613) (lf 1695903) (lf 1695903)) (lf 128104984289445) (lf 1026937276964839556) (lf 59930565189709)) (node (node (lf 100615985504407) (lf 11275378728) (lf 100615985504407) (lf 100615985504407)) (lf 16040468655) (lf 16040714439) (lf 3080313)) (node (node (lf 2214830101) (lf 12215001142) (lf 2214830101) (lf 2214830101)) (lf 66524279119913) (lf 14698496154) (lf 3391763))) (node (node (node (lf 1105927) (lf 3227973) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 128657088397396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 17114325175) (lf 1612349146651181094)) (node (node (lf 5570224147) (lf 3285391) (lf 5570224147) (lf 5570224147)) (lf 10994520702001000833058) (lf 1035945575865442438) (lf 139104127639725)) (node (node (lf 18143619751945) (lf 15436128358) (lf 18143619751945) (lf 18143619751945)) (lf 11879686313) (lf 5704933445) (lf 69826438225983)) (node (node (lf 6375612447) (lf 16644186232) (lf 6375612447) (lf 6375612447)) (lf 136901614280857) (lf 8389304397) (lf 3162395))) (node (node (node (lf 630801) (lf 3342667) (lf 630801) (lf 630801)) (node (lf 100616656707747) (lf 139652607492186) (lf 100616656707747) (lf 100616656707747)) (lf 1450145) (lf 136355080093924)) (node (node (lf 46732801155093) (lf 3375481) (lf 46732801155093) (lf 46732801155093)) (lf 7315234859) (lf 129206375243971) (lf 7449927727)) (node (node (lf 119307280490633) (lf 11275395112) (lf 119307280490633) (lf 119307280490633)) (lf 11363464596172608667668) (lf 1540282755446358038) (lf 3162371)) (node (node (lf 14966841503) (lf 138548666662936) (lf 14966841503) (lf 14966841503)) (lf 12685107355) (lf 69825364451407) (lf 3162407))) (node (node (node (lf 918828892453732484) (lf 3195229) (lf 918828892453732484) (lf 918828892453732484)) (lf 31338833174537) (lf 6778560579) (lf 13355938164155175485482)) (node (node (lf 7822122132367603810436) (lf 3383707) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8707709976289488486564) (lf 15906480331) (lf 140203773452495)) (node (node (lf 102815008792731) (lf 15436144742) (lf 102815008792731) (lf 102815008792731)) (lf 1396146674501730326) (lf 136903762043033) (lf 3178761)) (node (node (lf 6644129827) (lf 116560312827956) (lf 6644129827) (lf 6644129827)) (lf 12685107381) (lf 1144036915261587614) (lf 3457327))))) (node (node (node (node (node (lf 286725) (lf 3375413) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 128654940913716) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 6778806339)) (node (node (lf 647175) (lf 3375457) (lf 647175) (lf 647175)) (lf 10920724715757726105608) (lf 6778691653) (lf 130857723322570)) (node (node (lf 47830433718291) (lf 57349) (lf 47830433718291) (lf 47830433718291)) (lf 7449485359) (lf 6375989323) (lf 1144045712696787118)) (node (node (lf 120409073901723) (lf 16912449543) (lf 120409073901723) (lf 120409073901723)) (lf 12282290327) (lf 136354006204568) (lf 3195149))) (node (node (node (lf 1597603) (lf 3522875) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 119859250413626) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672815) (lf 130307766132933)) (node (node (lf 270353) (lf 3408231) (lf 270353) (lf 270353)) (lf 8560118009301034123428) (lf 6912860231) (lf 7315693645)) (node (node (lf 118209782210711) (lf 12482723845) (lf 118209782210711) (lf 118209782210711)) (lf 16040452263) (lf 5839167571) (lf 16712016089)) (node (node (lf 499741) (lf 14362001425) (lf 499741) (lf 499741)) (lf 12416639145) (lf 745501) (lf 3277077))) (node (node (node (lf 1122439) (lf 3342663) (lf 1122439) (lf 1122439)) (node (lf 30239724216359) (lf 125358687682646) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833775) (lf 128108608413863)) (node (node (lf 1220755) (lf 3457393) (lf 1220755) (lf 1220755)) (lf 129204227498147) (lf 22012280840) (lf 1067481769849749676)) (node (node (lf 10330428896601853558792) (lf 16912449541) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1482899) (lf 14497259716) (lf 1720444884026638398)) (node (node (lf 6375596055) (lf 92369177608216) (lf 6375596055) (lf 6375596055)) (lf 9150418326558640242840) (lf 6376087631) (lf 3211553))) (node (node (node (lf 630829) (lf 3391829) (lf 630829) (lf 630829)) (node (lf 127005338427555) (lf 139653278580836) (lf 127005338427555) (lf 127005338427555)) (lf 5570601027) (lf 61030211084387)) (node (node (lf 86321931657363) (lf 3506553) (lf 86321931657363) (lf 86321931657363)) (lf 7315234853) (lf 129207314768067) (lf 61030076833839)) (node (node (lf 7969822190145161576584) (lf 12482723847) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464596172608667668) (lf 122610110881943) (lf 3252619)) (node (node (lf 2214830105) (lf 116559507521576) (lf 2214830105) (lf 2214830105)) (lf 855787295844155546) (lf 122610245099727) (lf 3375401)))) (node (node (node (node (lf 286739) (lf 3506485) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 102266795671606) (lf 29139809902627) (lf 29139809902627)) (lf 16980091061) (lf 6913024035)) (node (node (lf 1302673) (lf 3490145) (lf 1302673) (lf 1302673)) (lf 101716168335525) (lf 125907840311491) (lf 130857655943338)) (node (node (lf 47832446984211) (lf 139269) (lf 47832446984211) (lf 47832446984211)) (lf 4228243495) (lf 7449862223) (lf 202317522370608)) (node (node (lf 981886983818403986) (lf 10200743953) (lf 981886983818403986) (lf 981886983818403986)) (lf 31339772813353) (lf 6107586635) (lf 3326221))) (node (node (node (lf 172037) (lf 3277119) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 136351925076026) (lf 125906229436579) (lf 125906229436579)) (lf 11732696719070564040734) (lf 129757943210180)) (node (node (lf 1450129) (lf 3539303) (lf 1450129) (lf 1450129)) (lf 8560118009301034107016) (lf 98531217821735768159698950) (lf 68726792429645)) (node (node (lf 7896026205551422750854) (lf 14362001413) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3288719405) (lf 6107619411) (lf 136904768684216)) (node (node (lf 10805813397) (lf 15301640209) (lf 10805813397) (lf 10805813397)) (lf 136901614297257) (lf 8389353549) (lf 3277079))) (node (node (node (lf 1122313) (lf 3457353) (lf 1122313) (lf 1122313)) (node (lf 56628003266595) (lf 138552827412566) (lf 56628003266595) (lf 56628003266595)) (lf 1564857) (lf 127558852591782)) (node (node (lf 1220629) (lf 3359091) (lf 1220629) (lf 1220629)) (lf 129205167022243) (lf 58829979623499) (lf 1957999)) (node (node (lf 84122774184073) (lf 139271) (lf 84122774184073) (lf 84122774184073)) (lf 1532067) (lf 14295793812) (lf 140203773386943)) (node (node (lf 12819112095) (lf 116558433779736) (lf 12819112095) (lf 12819112095)) (lf 33539064422427) (lf 8523604055) (lf 3359011))) (node (node (node (lf 1679505) (lf 3408215) (lf 1679505) (lf 1679505)) (node (lf 8486285992611741450374) (lf 139653412798566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 97322144410151951708749891) (lf 61030076801099)) (node (node (lf 117108525670547) (lf 3391869) (lf 117108525670547) (lf 117108525670547)) (lf 12684992683) (lf 1679437) (lf 69826438291503)) (node (node (lf 50031738724379) (lf 14362001415) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163456660) (lf 999917878962077846) (lf 3350935)) (node (node (lf 10805813401) (lf 126455112319016) (lf 10805813401) (lf 10805813401)) (lf 68723570860085) (lf 140202699612319) (lf 3506473)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 125356540198966) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971869) (lf 1876069)) (node (node (lf 1433735) (lf 3309923) (lf 1433735) (lf 1433735)) (lf 128105521160359) (lf 1026932878448541828) (lf 7315742797)) (node (node (lf 84023517546408279781031942) (lf 10200743941) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11879702699) (lf 14966972619) (lf 811091)) (node (node (lf 1946378261) (lf 12080021521) (lf 1946378261) (lf 1946378261)) (lf 66524279136297) (lf 14899962058) (lf 3260687))) (node (node (node (lf 1220741) (lf 3490115) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 119860995244116) (lf 125906229502117) (lf 125906229502117)) (lf 17114325179) (lf 1892455)) (node (node (lf 1812111379) (lf 3309933) (lf 1812111379) (lf 1812111379)) (lf 58827831877675) (lf 127008023109831) (lf 130307900350669)) (node (node (lf 18143619768329) (lf 15301640197) (lf 18143619768329) (lf 18143619768329)) (lf 97318524526761) (lf 6107586579) (lf 16980484285)) (node (node (lf 2214846491) (lf 15704342545) (lf 2214846491) (lf 2214846491)) (lf 16711622837) (lf 696349) (lf 3473689))) (node (node (node (lf 756683911430455428) (lf 3195211) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 88859811084653856798556166) (lf 128657491050586) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1548465) (lf 128108608659625)) (node (node (lf 46732801122323) (lf 3506547) (lf 46732801122323) (lf 46732801122323)) (lf 1417261) (lf 12175328519691929477186) (lf 7449960495)) (node (node (lf 119307280507017) (lf 10200743943) (lf 119307280507017) (lf 119307280507017)) (lf 33538930286629) (lf 47834326425623) (lf 2089209)) (node (node (lf 14966579355) (lf 126454038577176) (lf 14966579355) (lf 14966579355)) (lf 1414163272302936090) (lf 52232909938767) (lf 3195173))) (node (node (node (lf 1417373) (lf 3539287) (lf 1417373) (lf 1417373)) (node (lf 22542605918217) (lf 138555109113976) (lf 22542605918217) (lf 22542605918217)) (lf 111063963566275) (lf 13355938164705535475754)) (node (node (lf 117110136316053) (lf 3506557) (lf 117110136316053) (lf 117110136316053)) (lf 12684992677) (lf 7315497029) (lf 131407411994799)) (node (node (lf 10404224882845128286226) (lf 15301640199) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638307581975) (lf 122060220711062) (lf 3514795)) (node (node (lf 2885984291) (lf 139649252048936) (lf 2885984291) (lf 2885984291)) (lf 68723570810909) (lf 1004422578034032798) (lf 3244331)))) (node (node (node (node (lf 1335431) (lf 3309881) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 138550679928886) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 34638576148511) (lf 1603340847750594628)) (node (node (lf 1695919) (lf 3457381) (lf 1695919) (lf 1695919)) (lf 128105521160357) (lf 1630279) (lf 59930565189677)) (node (node (lf 118208171548823) (lf 12080021509) (lf 118208171548823) (lf 118208171548823)) (lf 11745452199) (lf 16040845519) (lf 25233924152)) (node (node (lf 4093911069) (lf 12482723857) (lf 4093911069) (lf 4093911069)) (lf 66524279119897) (lf 122060489179290) (lf 3490067))) (node (node (node (lf 73735) (lf 3342661) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 136353669906516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17114325167) (lf 1612345298024710182)) (node (node (lf 5570256915) (lf 3342703) (lf 5570256915) (lf 5570256915)) (lf 10994736874783114616866) (lf 22012280900) (lf 139104127590605)) (node (node (lf 31338296188949) (lf 15704342533) (lf 31338296188949) (lf 31338296188949)) (lf 797232803100295312) (lf 5704933397) (lf 210015244632158)) (node (node (lf 2080595991) (lf 16912449553) (lf 2080595991) (lf 2080595991)) (lf 12416524441) (lf 8389304349) (lf 3195163))) (node (node (node (lf 237573) (lf 3359055) (lf 237573) (lf 237573)) (node (lf 127004935774371) (lf 126459138850916) (lf 127004935774371) (lf 127004935774371)) (lf 855787295642878112) (lf 128108541542568)) (node (node (lf 46732801187861) (lf 3408249) (lf 46732801187861) (lf 46732801187861)) (lf 3288703013) (lf 129207314784459) (lf 8523735119)) (node (node (lf 119309428007061) (lf 12080021511) (lf 119309428007061) (lf 119309428007061)) (lf 1387141674337476644) (lf 1540278906820018198) (lf 3187075)) (node (node (lf 8191210140627843104918) (lf 139648178307096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819325099) (lf 69825364451359) (lf 3211559))) (node (node (node (lf 253969) (lf 3277149) (lf 253969) (lf 253969)) (lf 31339370061861) (lf 55530505150531) (lf 131407546245323)) (node (node (lf 7822230218758660702340) (lf 3408255) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1433647) (lf 15906480325) (lf 140203773452463)) (node (node (lf 120407194837147) (lf 15704342535) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579666835849238) (lf 136903762026649) (lf 3211529)) (node (node (lf 10699552938607316860963) (lf 117659824472116) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 12685107373) (lf 778273) (lf 3178801))))) (node (node (node (node (node (lf 548869) (lf 3391797) (lf 548869) (lf 548869)) (node (lf 1368227) (lf 136351522422836) (lf 1368227) (lf 1368227)) (lf 139100906021021) (lf 6778806307)) (node (node (lf 385055) (lf 3408225) (lf 385055) (lf 385055)) (lf 10920724719606218145800) (lf 55531042086981) (lf 130857723322538)) (node (node (lf 30238650343447) (lf 1105925) (lf 30238650343447) (lf 30238650343447)) (lf 3154468903) (lf 7449731147) (lf 1144045712428351662)) (node (node (lf 120409073868947) (lf 16912539772) (lf 120409073868947) (lf 120409073868947)) (lf 105015642742935) (lf 1794139) (lf 3244301))) (node (node (node (lf 873787397950718084) (lf 3178813) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 125356808634426) (lf 99517145063587) (lf 99517145063587)) (lf 69823216672799) (lf 130307766132901)) (node (node (lf 401425) (lf 3424615) (lf 401425) (lf 401425)) (lf 8560081976655523119240) (lf 6912925767) (lf 7315693613)) (node (node (lf 6715326495144419672198) (lf 12483338298) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16040583343) (lf 6107603027) (lf 16712016057)) (node (node (lf 10805813403) (lf 14362484822) (lf 10805813403) (lf 10805813403)) (lf 12416639129) (lf 6107603021) (lf 3162391))) (node (node (node (lf 1237127) (lf 3375433) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 126458199326806) (lf 56628003282983) (lf 56628003282983)) (lf 140200551833759) (lf 131407143297191)) (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (lf 129205167038635) (lf 22012264456) (lf 1135037413930401964)) (node (node (lf 10330428900450345598984) (lf 16912523388) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1532087) (lf 118761551593620) (lf 17114718431)) (node (node (lf 6375858207) (lf 98966247473176) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 8523604059) (lf 3244321))) (node (node (node (lf 9887797121271134814212) (lf 3424597) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005875298467) (lf 128658296356966) (lf 127005875298467) (lf 127005875298467)) (lf 6644342851) (lf 61030211084331)) (node (node (lf 99516071190675) (lf 3187075) (lf 99516071190675) (lf 99516071190675)) (lf 7315365933) (lf 981897982156300482) (lf 69826438324303)) (node (node (lf 7969822190145161560200) (lf 12483354682) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416622741) (lf 119311441649815) (lf 3260675)) (node (node (lf 10625473221738958618640) (lf 117659019165736) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1548349) (lf 140202699612375) (lf 3408169)))) (node (node (node (node (lf 548883) (lf 3522869) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 116560447045686) (lf 55528088969251) (lf 55528088969251)) (lf 16980091053) (lf 7181459523)) (node (node (lf 1433745) (lf 3514795) (lf 1433745) (lf 1433745)) (lf 128104447402149) (lf 125908377182403) (lf 1941613)) (node (node (lf 47832447049751) (lf 1187845) (lf 47832447049751) (lf 47832447049751)) (lf 7449468967) (lf 12322920488879339946054) (lf 202317522370608)) (node (node (lf 981886983952621714) (lf 10201735192) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339772813337) (lf 6107586587) (lf 3162383))) (node (node (node (lf 303109) (lf 3309887) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 138550948364346) (lf 99517413531813) (lf 99517413531813)) (lf 12819325111) (lf 129757943210148)) (node (node (lf 1712273) (lf 3359083) (lf 1712273) (lf 1712273)) (lf 1400875) (lf 118211393151171) (lf 68726792429613)) (node (node (lf 1253401) (lf 14362386518) (lf 1253401) (lf 1253401)) (lf 3288719401) (lf 5839151171) (lf 2072701)) (node (node (lf 12684861589) (lf 15302008932) (lf 12684861589) (lf 12684861589)) (lf 136901614297241) (lf 8389353501) (lf 3375385))) (node (node (node (lf 2751668233) (lf 3490121) (lf 2751668233) (lf 2751668233)) (node (lf 56628540137507) (lf 139652339056726) (lf 56628540137507) (lf 56628540137507)) (lf 1564849) (lf 1071984270166769830)) (node (node (lf 29138736029715) (lf 3391859) (lf 29138736029715) (lf 29138736029715)) (lf 837765199746654370) (lf 58829979607107) (lf 7449960551)) (node (node (lf 101715094462613) (lf 1187847) (lf 101715094462613) (lf 101715094462613)) (lf 1532051) (lf 118761551593620) (lf 140203706269886)) (node (node (lf 14966595743) (lf 117657945423896) (lf 14966595743) (lf 14966595743)) (lf 34638576050203) (lf 6376054815) (lf 3391779))) (node (node (node (lf 1286277) (lf 3424599) (lf 1286277) (lf 1286277)) (node (lf 8486322024707295297670) (lf 136355146301546) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13356277955) (lf 61030076801067)) (node (node (lf 117110136283283) (lf 3416479) (lf 117110136283283) (lf 117110136283283)) (lf 15906218155) (lf 5167996997) (lf 110621361574202983892762670)) (node (node (lf 32437673615379) (lf 14362402902) (lf 32437673615379) (lf 32437673615379)) (lf 1499191) (lf 122060287959190) (lf 3416479)) (node (node (lf 725166411895472272) (lf 128654135607336) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723570860077) (lf 140202699579599) (lf 3522857)))) (node (node (node (node (lf 1335429) (lf 3473719) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 126456051843126) (lf 55528357437477) (lf 55528357437477)) (lf 9298010295745849426076) (lf 59930162520133)) (node (node (lf 1695879) (lf 3375461) (lf 1695879) (lf 1695879)) (lf 128104447402121) (lf 1026937276495052932) (lf 7315742765)) (node (node (lf 100615582834835) (lf 10201636888) (lf 100615582834835) (lf 100615582834835)) (lf 11879702695) (lf 16040714443) (lf 24831082578)) (node (node (lf 4093878299) (lf 12080783412) (lf 4093878299) (lf 4093878299)) (lf 66524279136281) (lf 14899962010) (lf 3293455))) (node (node (node (lf 1351813) (lf 3178821) (lf 1351813) (lf 1351813)) (node (lf 6641602578041397330052) (lf 125358553464916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819292335) (lf 56631493189671)) (node (node (lf 5570207763) (lf 3162479) (lf 5570207763) (lf 5570207763)) (lf 58827831894059) (lf 963883583311200390) (lf 130307900350637)) (node (node (lf 31338296188951) (lf 15301910628) (lf 31338296188951) (lf 31338296188951)) (lf 11879702701) (lf 102157552558725185994768402) (lf 16980476092)) (node (node (lf 2214846487) (lf 15704662122) (lf 2214846487) (lf 2214846487)) (lf 101716973658265) (lf 1024077) (lf 3490073))) (node (node (node (lf 237585) (lf 3260747) (lf 237585) (lf 237585)) (node (lf 88859811120685952352403462) (lf 136354072559706) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1515697) (lf 136904835915945)) (node (node (lf 29139004497941) (lf 3539315) (lf 29139004497941) (lf 29139004497941)) (lf 3020251173) (lf 120410416455883) (lf 8523735143)) (node (node (lf 88520954912905) (lf 10201653272) (lf 88520954912905) (lf 88520954912905)) (lf 31339638464533) (lf 52232641372183) (lf 2072825)) (node (node (lf 12819095703) (lf 128653061865496) (lf 12819095703) (lf 12819095703)) (lf 1414164371814563866) (lf 69825364451415) (lf 3227941))) (node (node (node (lf 1679517) (lf 3391835) (lf 1679517) (lf 1679517)) (node (lf 31339370061863) (lf 139654620758136) (lf 31339370061863) (lf 31339370061863)) (lf 1613893) (lf 13355938164705535279146)) (node (node (lf 117110136348821) (lf 3539325) (lf 117110136348821) (lf 117110136348821)) (lf 15906218149) (lf 893005) (lf 140203773485263)) (node (node (lf 10404368998033204142098) (lf 15301927012) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396149973103861798) (lf 136903762043093) (lf 3547567)) (node (node (lf 6644080675) (lf 100067638165556) (lf 6644080675) (lf 6644080675)) (lf 11658617006051033448476) (lf 1144036915530088606) (lf 3260715)))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 139650191573046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705591) (lf 1603340847750594596)) (node (node (lf 927837191354318982) (lf 3506533) (lf 927837191354318982) (lf 927837191354318982)) (lf 128104447385737) (lf 5839052867) (lf 68726792478797)) (node (node (lf 118209782161559) (lf 12080685108) (lf 118209782161559) (lf 118209782161559)) (lf 12819226795) (lf 8781650092566125297862) (lf 25233924152)) (node (node (lf 270365) (lf 12483436602) (lf 270365) (lf 270365)) (lf 66524279021593) (lf 745557) (lf 3178773))) (node (node (node (lf 188423) (lf 3162439) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 138552693194836) (lf 1368103) (lf 1368103)) (lf 17114325151) (lf 1612349146650951718)) (node (node (lf 10109185061857406386195) (lf 3375473) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 10994736881380318609451) (lf 180324605132808) (lf 139104127590573)) (node (node (lf 31337759285257) (lf 15704563818) (lf 31337759285257) (lf 31337759285257)) (lf 1499317) (lf 46734814781461) (lf 210015244632126)) (node (node (lf 4228112411) (lf 16912621692) (lf 4228112411) (lf 4228112411)) (lf 16711622825) (lf 12839492371139302883356) (lf 3244315))) (node (node (node (lf 368645) (lf 3162451) (lf 368645) (lf 368645)) (node (lf 100617059377319) (lf 128658162139236) (lf 100617059377319) (lf 100617059377319)) (lf 1597507) (lf 136355080093864)) (node (node (lf 83417800140907063963435012) (lf 3424633) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4094042157) (lf 120410416439491) (lf 8523735087)) (node (node (lf 6789122479188201341064) (lf 12080701492) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1387141674337476628) (lf 1540282755446259734) (lf 3195139)) (node (node (lf 1318945) (lf 98967321215016) (lf 1318945) (lf 1318945)) (lf 12819325083) (lf 69825364418639) (lf 3227943))) (node (node (node (lf 385041) (lf 3342685) (lf 385041) (lf 385041)) (lf 26940786647049) (lf 55531042021443) (lf 131407546245291)) (node (node (lf 7822230220957683957892) (lf 3441023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3288719403) (lf 1062963875027697860) (lf 1144045712696983758)) (node (node (lf 120407060603027) (lf 15704580202) (lf 120407060603027) (lf 120407060603027)) (lf 1396149973036613654) (lf 136354006221012) (lf 3227913)) (node (node (lf 11208532131) (lf 119858847760436) (lf 11208532131) (lf 11208532131)) (lf 12685107357) (lf 23623090208) (lf 3211569))))) (node (node (node (node (node (lf 155655) (lf 3424565) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 138550545711156) (lf 1400995) (lf 1400995)) (lf 12685058221) (lf 7181492323)) (node (node (lf 647199) (lf 3440993) (lf 647199) (lf 647199)) (lf 10920724719606218129416) (lf 97926681115943859833552900) (lf 1071986469458493610)) (node (node (lf 47830836387863) (lf 1089543) (lf 47830836387863) (lf 47830836387863)) (lf 4228243499) (lf 6375989319) (lf 24696963180)) (node (node (lf 837756402579759250) (lf 17046683655) (lf 837756402579759250) (lf 837756402579759250)) (lf 855785096552431766) (lf 6376087635) (lf 3260685))) (node (node (node (lf 1089541) (lf 3195197) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 126456320278586) (lf 125905424130211) (lf 125905424130211)) (lf 11732412989545260630046) (lf 128108474179749)) (node (node (lf 1187977) (lf 3457383) (lf 1187977) (lf 1187977)) (lf 8560118005452542083208) (lf 56630687883331) (lf 8389501005)) (node (node (lf 7895918115861830975622) (lf 14227767301) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8781505959783715651750) (lf 5704933443) (lf 16711884985)) (node (node (lf 10537361557) (lf 14630469649) (lf 10537361557) (lf 10537361557)) (lf 16711622839) (lf 8389353557) (lf 3211543))) (node (node (node (lf 1368199) (lf 3408201) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 128657222615126) (lf 56628540153895) (lf 56628540153895)) (lf 9371806279240076607646) (lf 130857454854342)) (node (node (lf 1237139) (lf 3506545) (lf 1237139) (lf 1237139)) (lf 129204361715875) (lf 1663051) (lf 9298226494919463764140)) (node (node (lf 10330428900450345582600) (lf 17046683653) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1499299) (lf 14497259668) (lf 17114718399)) (node (node (lf 10805829787) (lf 100065759117336) (lf 10805829787) (lf 10805829787)) (lf 34638710399019) (lf 6376087583) (lf 3277089))) (node (node (node (lf 1286289) (lf 3490133) (lf 1286289) (lf 1286289)) (node (lf 127005875364007) (lf 136354877866086) (lf 127005875364007) (lf 127005875364007)) (lf 5570617411) (lf 59930565173291)) (node (node (lf 117108257235091) (lf 3219847) (lf 117108257235091) (lf 117108257235091)) (lf 11879686315) (lf 1053955576194228418) (lf 69826438324271)) (node (node (lf 1269787) (lf 14227767303) (lf 1269787) (lf 1269787)) (lf 12148056213) (lf 122609976533143) (lf 3285391)) (node (node (lf 10805829789) (lf 119858042454056) (lf 10805829789) (lf 10805829789)) (lf 33539064504365) (lf 122610245099679) (lf 3424553)))) (node (node (node (node (lf 548899) (lf 3359031) (lf 548899) (lf 548899)) (node (lf 29140078338083) (lf 117659958689846) (lf 29140078338083) (lf 29140078338083)) (lf 16980091037) (lf 7181459491)) (node (node (lf 1695889) (lf 3195235) (lf 1695889) (lf 1695889)) (lf 97318121824393) (lf 125908377247941) (lf 7315742821)) (node (node (lf 84022336846697872777953286) (lf 1089553) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7449600047) (lf 14966989007) (lf 24696963120)) (node (node (lf 1286173) (lf 11274616849) (lf 1286173) (lf 1286173)) (lf 66524279136309) (lf 12765570287405265141786) (lf 3211535))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 125905692598437) (lf 139650460008506) (lf 125905692598437) (lf 125905692598437)) (lf 12819325103) (lf 127558718357668)) (node (node (lf 1204243) (lf 3391851) (lf 1204243) (lf 1204243)) (lf 32438747504683) (lf 127007486173379) (lf 110016824868412175078228012)) (node (node (lf 18143619768341) (lf 14630469637) (lf 18143619768341) (lf 18143619768341)) (lf 3288703017) (lf 5839151123) (lf 8389500989)) (node (node (lf 846764701413228692) (lf 15435874321) (lf 846764701413228692) (lf 846764701413228692)) (lf 12416622761) (lf 696397) (lf 3408153))) (node (node (node (lf 79790579942186610048679940) (lf 3539273) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540203047) (lf 125358956118106) (lf 56628540203047) (lf 56628540203047)) (lf 1564833) (lf 130857387475110)) (node (node (lf 46730922074131) (lf 3424627) (lf 46730922074131) (lf 46730922074131)) (lf 1053937981860438178) (lf 12175256455500821782594) (lf 8523735147)) (node (node (lf 119307280507029) (lf 1105937) (lf 119307280507029) (lf 119307280507029)) (lf 837769598329962642) (lf 1761367) (lf 17114833145)) (node (node (lf 10671579287) (lf 119856968712216) (lf 10671579287) (lf 10671579287)) (lf 1414164371881812010) (lf 8523604047) (lf 3457315))) (node (node (node (lf 1417349) (lf 3473751) (lf 1417349) (lf 1417349)) (node (lf 1384489) (lf 138554169589866) (lf 1384489) (lf 1384489)) (lf 13624713411) (lf 58830516477995)) (node (node (lf 99516339658901) (lf 3441021) (lf 99516339658901) (lf 99516339658901)) (lf 11879686309) (lf 7315497035) (lf 140203773485287)) (node (node (lf 50031738740763) (lf 14630469639) (lf 50031738740763) (lf 50031738740763)) (lf 34638441930775) (lf 118761685827734) (lf 3449251)) (node (node (lf 1335331) (lf 136350717116456) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 140202699579551) (lf 3162411)))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 128655075131446) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 59930162520101)) (node (node (lf 1433759) (lf 3391845) (lf 1433759) (lf 1433759)) (lf 97318121808009) (lf 8412670172895966150788) (lf 68726792478821)) (node (node (lf 118207768879251) (lf 11274616837) (lf 118207768879251) (lf 118207768879251)) (lf 12819243183) (lf 14966972615) (lf 2039929)) (node (node (lf 237595) (lf 12214255633) (lf 237595) (lf 237595)) (lf 31339638497305) (lf 122060489179290) (lf 3326223))) (node (node (node (lf 1613957) (lf 3195205) (lf 1613957) (lf 1613957)) (node (lf 8412490009117514285188) (lf 126458065109076) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12819292319) (lf 1612349146651181126)) (node (node (lf 1812127763) (lf 3211631) (lf 1812127763) (lf 1812127763)) (lf 58827831861283) (lf 1035941177349128326) (lf 139104127639757)) (node (node (lf 31337759301641) (lf 15435874309) (lf 31337759301641) (lf 31337759301641)) (lf 11879702697) (lf 1744981) (lf 2089087)) (node (node (lf 4228128799) (lf 16643981329) (lf 4228128799) (lf 4228128799)) (lf 136901614280873) (lf 1024029) (lf 3522841))) (node (node (node (lf 368657) (lf 3293515) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 138553095848026) (lf 96218610196643) (lf 96218610196643)) (lf 1515681) (lf 136904835899561)) (node (node (lf 46731190542357) (lf 3252619) (lf 46731190542357) (lf 46731190542357)) (lf 4094009387) (lf 120410282221763) (lf 7449927759)) (node (node (lf 119307817394325) (lf 11274616839) (lf 119307817394325) (lf 119307817394325)) (lf 33538661720085) (lf 1540282755446358086) (lf 17047716088)) (node (node (lf 14966579351) (lf 136349643374616) (lf 14966579351) (lf 14966579351)) (lf 12685107371) (lf 52232909938719) (lf 3309861))) (node (node (node (lf 1679533) (lf 3178845) (lf 1679533) (lf 1679533)) (node (lf 26940786663433) (lf 139654889193596) (lf 26940786663433) (lf 26940786663433)) (lf 5704818755) (lf 13355929156955920744490)) (node (node (lf 6641530511650192507012) (lf 3359103) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 15906349229) (lf 13758980293) (lf 140203773485231)) (node (node (lf 87421711769747) (lf 15435874311) (lf 87421711769747) (lf 87421711769747)) (lf 1396149973103861782) (lf 119311441764505) (lf 3383707)) (node (node (lf 2886000675) (lf 102266661453876) (lf 2886000675) (lf 2886000675)) (lf 11658900734477227884572) (lf 1144036915530023070) (lf 3309867)))) (node (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 116560715481146) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823216705583) (lf 1603336999258325028)) (node (node (lf 1187857) (lf 3539301) (lf 1187857) (lf 1187857)) (lf 128104984289417) (lf 6912794691) (lf 68726792478765)) (node (node (lf 118208171532435) (lf 12214255621) (lf 118208171532435) (lf 118208171532435)) (lf 16040452267) (lf 14027440272) (lf 25233924152)) (node (node (lf 4093878293) (lf 14227767313) (lf 4093878293) (lf 4093878293)) (lf 11511308765289750265880) (lf 745549) (lf 3195157))) (node (node (node (lf 319495) (lf 3211591) (lf 319495) (lf 319495)) (node (lf 30239321546787) (lf 139652204838996) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866543) (lf 131407277777095)) (node (node (lf 10134659219) (lf 3408241) (lf 10134659219) (lf 10134659219)) (lf 102816082665643) (lf 180324605132808) (lf 1135037413930598604)) (node (node (lf 31338296188937) (lf 16643981317) (lf 31338296188937) (lf 31338296188937)) (lf 1532085) (lf 1531270608053633044) (lf 210015244501054)) (node (node (lf 6375596059) (lf 17046683665) (lf 6375596059) (lf 6375596059)) (lf 16711622809) (lf 1826911) (lf 3277083))) (node (node (node (lf 630789) (lf 3195219) (lf 630789) (lf 630789)) (node (lf 127005338443943) (lf 136354743648356) (lf 127005338443943) (lf 127005338443943)) (lf 4765294659) (lf 136355080077480)) (node (node (lf 83418980732527781374738436) (lf 3449251) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7315267629) (lf 129206509461699) (lf 69826438324327)) (node (node (lf 7969714099905612644488) (lf 12214255623) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1387139475112755220) (lf 12617996332616565440534) (lf 3219847)) (node (node (lf 2214846493) (lf 100066832859176) (lf 2214846493) (lf 2214846493)) (lf 105015911211163) (lf 69825364418591) (lf 3260711))) (node (node (node (lf 647185) (lf 3162463) (lf 647185) (lf 647185)) (lf 31339370061833) (lf 5704884293) (lf 130307900137643)) (node (node (lf 1237015) (lf 3473791) (lf 1237015) (lf 1237015)) (lf 3288719399) (lf 1695823) (lf 1144045712696983726)) (node (node (lf 120409073885339) (lf 16643981319) (lf 120409073885339) (lf 120409073885339)) (lf 12416639143) (lf 119311374647448) (lf 3293449)) (node (node (lf 11476967587) (lf 125356405981236) (lf 11476967587) (lf 11476967587)) (lf 16980091067) (lf 6913040483) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p2460727 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1caa3a1c02d005600a43a18917067a246c1af88050eda1f9414147438e8624dc32a8855096229f23a1c90b005a00ac4818753128e171419e891b06be200c3bb88f70e861ba45af4b13805e00ac58947e3968e1f8c48b4b718aea2dbe328872a8fc700b401482830fc62d3e3bb880f06e92d1e5b7891b168e24dc32a8b4e96df00b4015835f06ea2db654f880296d717942ca4b69912e18e45b3c76d11452d96002813515462d6a5b1c5c50e7d2c9e2df856c963b2c741414afd95fa1fa23b3c5e70ae50c16582835a800b03fc0dd8135000a1d9c084891f122e08f4016802b16b624fc1d5833d070e246c1a2841712462c9c1b188050eda211c5b18305126d2d8e01780290caa29f45b0c49b09810c1602d890b005a00ac001800112060d8c4018777103a21a41e7830504a21f6c3ee875f0ec61eec3c88175163202225adcb5b123d2d7e375808896bb0cf45ac480d8eea20325adcb570fe92d665aa891a9687236c38e485b881a01e23efcb390e391d9e002823d026a06ec07f805b000600044818b43123e044c3d387ab0ebe1d9c3dd87df02e60944182833d12362d5c49f885b16552d5e016802b16ab1c7c46d8b5391da20141af4b439256001448b823d026a0dcc587893f16862d4632b8655126624dc2ff802f005a00a426288470eda225c30f4b43968e24dc5a1891b169f2cfc5a6c57516971d5449385b112852d264768862968f00bc0148753128e2d1636a84c50e7a2cdc4224b43805e00b4015802906be20143b6884709822d0624d864a967f0edc3954b3d958e202259dc6d50e421cf459cc8d9166f23e447b4b358e3e2cce470877110961312598caf511b12cbe56a871e965b237446f88c0965317942b94b25894618da591c5ff0c3d2c064258afd918a238242dc8030eee207419e891b074e0e1c20b8b27079d2156482802707970d241a3802486b3235c3ee4005879604d40dd80ff005a00a45808109123e001449f8359050e1f943b68805067a134e595891a86b308f448f8b2905fe0cf448d805b1216000448184d301121e3c3af87bb02e62c9c1ac8635879e14363bb881c89a713fc02fc90d120a0e9c1c38437086a0272002c135005a00a459282ff1602042409a81bb00b6242c001800112060014044878f0f221d7c3b187bb0fba1c840ba825511b21ddc43488cb0a5617042ab86350e2900160dd8b23000a1ddc46c8720800b0bfc0dd805f00b60014000885b10d2228458c81750f761efc3af87670f4e1f6c42a8afd0dae134c2864b2385fe016c0018001120609543ed875f0f761c840ba88d90a56174c3bb886911ee155c284873b128e2c0e2d08b02960304d40dd80ff00b600b4014800112062c0448f81130f4e1ea43af87630f761e440b98b0f127e0cf448d8b2b100a1db43f28b23050d2cae016802b06bd2c8e11e833d1236242c48182ff01122c9c1ac877716462ca620b83a7070d2c961438b1d963a1fa2588c84d0fd52c060dd8373048e090c588893f121600bc014800512062c945804b2787d61d544a14b25961621143bb8b2391ee1d4c4a38b218db61cf258fc4c1109b1dcc4264b1d8ee22c5e470872095f712a42ab850b0c6d210643688df11f90f3646b8840879706ec1828afb079604d41e68b16963712942604b198a56174c254855686b300b4015880306b21fd258bc91f005a00ac19e891b06b220143b68b15908e2c2a3fac33d12350f3602d81bb00020c1457d83cb0fea05d40848247079a2c4449f4b138a4a14fa588c135161f1c84470877110962c2a586c359160b1c7c569cad310090f3657d83cd121600bc014800512062c14580c0890f221d8c42084ab098221143bb88f70bf62c02585c02f00521312582c02f0052170c26288450eee23dc580c73f0ea6251a3fac30500ba242c00189030f761efc3af87670f1e1fd404482bb1602246c5828b09867a247a583c721127d2c160178029098a211442487770ede23dc46086d10e0e2a3c348894716071d444a14b01826a00bc016802b00520d6457fc8050eda211c2624afd80060004481811304aa12a430386e10c6d2bee02e805b000600040b982b90f7e2be645c87f495ef0fac1ad4af591f22282579c4830c3d2bc62ff861c95df1a9c354806495db15d42b64aeb8c5e18b427d849095bb146456e4ae98df6146404e4ae785961a2a572c6010d1e19ca571c25b0caa192a570c6010d2e19c2456c8f911592b7e28a8add864a027256dc4f905da01e256cc3d90b292b5e24d847508e52b5644b8ad391da236a568c10d02162a2a567c8c5114d2b361048630959711042f7874c959306142ca4ac78ee2226a562c10906ed2b0e1238374958317ac2f4809c957f1db4402835c957b18c4315865704692aee2028a9495730d2c1a68024956f1a1434582f709f201e255ac6f70dea0272559c78f15630194557c75f0f052ab6366863895571d6c0698aa98eb20042553c4e30d112a9600880650eb223943c04aa38e3e0dd4550c8d9153f23e44074a9d90d22a6e3bb8a9991b21c6254bc8a10c6d2a5635c86b700f12a4e2708a918bd2164a547c41d0e792a3626e8472951709341278a89802202243ae88e70f1d2a1e3af8a858f1e0222541c76f11dd2a06237868294ff04742b74a7d84c2192a286c4a90b92143253dc187002601e253cc0330182069c0c3808b00f1) (q (ReplayFast.packedGroup 6 0x15f25ffc9a511d6186438c88d90eee203c5fd8109131a03fc38b880506ea0eec5ff4ab3956602225ffc417015602a4053815d019615f4079899506ba2ff61f2845a97f702ac054837906fa0e241c78417132a116c1f2840b0e6226f25fcc2db0e212fde084855a81c31e740704bf582120de25f6c9b50c021a3c3668bec97e7207425d4bed912e186c5f689b917e31c645f7c8dd0ede23043834bed890626842ba89a517d7129454bc707117a23e454b4be98cf219cc27784ce97cf0edc1554be581aa0d72589c0d916252f8e4a6890d013e04040828a8a97c316fc2ca4bdf8f0201925eec75113812f6e5af871c97b30aa4130899897af120c30d4a87950e1e0a5eac39b0e392aa63ad8aa897a712942ab4bd181b20d72428c8e510a1125e23784f7092d2f3e0638124979b0e8c5e5c2610551216e207885a97930e5c5e3c04d028d2f165268575147d2f0e2e28a548fcb1f944024bc18aee15ba5dfcad50e312dce19c82aa90c7218c5b94bbd8a7e218e4318bbb8eda2ee646d8718976f2a6c39f4bb596fe1c625d9c8c510951dc6260884b0ee22da6470871896a31a343154b1b847a193a58ac41d17252c26017802916352bfe3bb88690aad226e58a893f161200bc016802b00522d443aa87531286251c44d891f068a248c1f58aff06c1226e1c5889b122d2d461c48b5096a72cdc4744b4b8af21caa584c91b162a0e2449f8b5116121d4c4a387230712000448980ff121a2414013889b16952d4600089130e561d545b48942962b24fc5a88b1512351f9647687e4962b00b40158b5316292ec647c8894975f2e4c5d6c8410aad21b646f886c970723e44344b518002244c1dc80ff121a2414013875512862da43958b511697014c0b080f316952da62bd8b829137195c32a889b126624dc1b985ff0daa2da45914ba9975224da44dc6570caa24cc49b8b230daa226c39e877111fd2eae0ee816297532c8c49944278112109c415c793117220aa5d2c23d0c79209e47388268feb181c3cbc4a50c6d0006000893f0f2e0e6c5ab47978f2e1fd448f4b0f8f4a23943e0487f91ca21fa3cbc001127e0e54587476b866e116a09ac72d0ead017e044876b0f2d000602f8109123e000409a8ba4974f0fac1e84ba5805a00ac19e891b0eaa1d4c1a28943128e248c2e583eb06c22e8e402876d110a17f240ec8a111f22112000c05f0212000448f87550ea6250c4a383450b96248c3fa802d07d62bdc40188070eee1dbc40e88f711de0f4c39d8731055a1b2c367868d0d0a24ea5a7cb4f09892d16017802916892d3640383d10ede208258fc46d096d017e4958b4d163e24ac07f875512862e0c3a989470eaa250c486890515da15bc28b85a10a8624bc23685e7096e02745d1891f04ce017a5d1c905004e107455c892297431ba439d4b1f925603fc3aa875312862c7c4a348558b7e15ca3f6c5bf0bf91f9e14187758eea1fb23ddc8df0fcd001659b8894800300140008109123e21543dd893e964700bc0168b22973f1c6446c8b798eee23dc5c948558002042448f8167067a246c1a2892310aa00b4015875512860fac5bc8360973b2a0c4034b9b8daa2e662ff8636972f17fc36a8638972b09843244b938b961cfa0b9cb070fc900060008173000a1eee3dd839b0fe92e2639e8a9b953623da3ddc02b00522e223afcb3711050dc6016802b0052051c1b1805b92161eba000c93f00b606ec000890302e60db408987a70ebe1eec1b8817497230c8404e47638ede221a1b8c7550ec505ce49580050376247c1b8836f02e52e3e2e785fc971b20941fb4173805600a40b98b89127d242e476880482e7016c485802b005200044818753128e108c20e81730f761d7c3c780890b9e2d9447b87770f5a051a5a7c847160f23b444b4371800a06ec0158029169e0dc40a387ad0f6a1ddc3b988f711c62e344a38753160d2e3602d890b0002240c39f873d0b9e17141868b7c97170ef43954b4f800a03fc0158029169e251c3a9893f072a2e2638e8147170f238c5c2c88d0f692d3e5a78395127e1d544a18b1f963e2e0e2d88926963f00bc014857515da15bc2df849b0e7e2c7c4804b4f805600a40a38b4f0f592e0638d8b7f8ede23723dcc8e50f712df604481750f1e2d6e47387ba800b04d4002810916b52dee3508af096232c442624b5b923e059c016802b16b624fc19e891b068a2154491875512860fac1af8b79900e1dbc47787310b421a44497893b09c616625bbc71d16721cfa5bac5570a121cea1b4c3690c612dce017802b16252d864708acf0c712c4e291853e8fd31dc43f44b038bc613842cd48678d7a01e2002c005125604d40dd80ff00b600bc016802b005200044818b0316e6247c089833d0f4e246c3af835f0f76201440581750eda1dcc42388671626249c2ba8b610add2dce09a81bb00b6242c016802b0002240c3a98947083a108c4918173067e1eec48d875f06be1e3c40180890eee173c47b8b658db61cea5aec7bb11ce1e9a581c005160624aa5acc5bf0e752c0e49f8135005a00ac5818b5d123d2c0e09a893f005a00ac5ac8b03128e10745b24b0382ce2dac581892e96cb0cfc4914b5f91b61f8e47688ea8ec716844a14743966e200a002c92b16ca24fc00281350376016c00089030fc6247c08987a70f521d7c3b187bb0f221d0c0ba4b478aea) (ReplayFast.packedGroup 6 0xd72688c5750a8d343e4c0809c9a1b07542b94d0b8042008c1a74d098bfe18045324c498e2a312461f4d0791ca1e32682c46f09cd340e38a8c490aad340601980370a9533fe219874c916b239445a4cfd8112043c3c988b90f55328e2ff8ca299f71b5461a486591be219244cc8df11311ec646f87b099e733cc47f4cf991de33de46f8848994f105c6534cf58c0e1b7c62f481990622062679cacf0c6d33c607f857299df08c43184ced8e2e1d5a675c231054133a6045806719cf03240c34ce58d9a18da671cb0109750f2e4888951079533860458067068a0d240c34cdf804212c4092857299bb17fc3508bd699b71b2c3834c0d922225446064cd98776116a66bc33f088d33562588ab8994332841af4cd3842e0d7a668cacf10dd333e59c873a999b057c4c64ccb84b61922627cc87189e2662636c3af18d933263288648998f310c3904cc5840218c2661c6cf192230f2660c8ff0e1e32fe46288c2997b129425d4cbb8462194c3174c218dde308265cc68f184532de36a84a5175b2eb439d4cb58ca618aa659c3730c7932c63c88088995f12942ad4b5f96be1c62656c3950e4132ae044879311721f1c0f24bd9873a2f644c8488b911a222a654c08b12a203cc0768124994f03fc1bb4ca589c62a9c1f0859a99471a8430d4ca1842e2642642c0a9014e0ee42bd8c84993f126c07f855c993b1d4c4dc4c9b815602a43a4845a99332e0c4414c97848e0de264ac08f011617e2649c08b12a2053405f812499231c1c647c8f7191b23e445e4c8b8e0a1a0a644c41717f9321e05480a707120e3c1ca8995131a15dc642c0f302c9320e1a2899c99030cf44ca4c7f8daa31f654d873a98f70e9c3954c798152029c08e83ad875a058a63bc655132131d636686070c6d31c60658c7098e704745e04c7188ea1522637c21715e12ec65d8880e98db08c41554c6b953630f2634c6cb0e75319e36a873a8edf22943b788fd0e753196328870498c71a3430d47638ec61c62630c0d906bd317e123863896cf091c38a863916ce233262ec37518b723f462cc8df1025315e47e8c5591be2292629c11d18a30e940b14c4f8152029c1c4839b131a04740b14c4d80d224441008234989721c44468816989321ac47688cc988f058c4c647638ec62372622c39d0e3d310e5c188d8987f04242ac4c3b987e0d72070c9c1136a038461d4b6d96da0dda620c0ab014e0eac5e54c3f9706200a61ec6cf0e7530ee2e586010d1e1dda61ccbbf15e530de1f28734986b1d4c4e04c33838617f23c0c065099e21443c04bd98156029c1c4839517b130c65df861c985f1c8456a861c985b09943274c2b84ca192a3bbc6cf0e7623dc3bb8c29912a1872610cc2101c226d4611c6010c39308634789b498331b7c31b4bfb8d9e1db244bc76f113218723b6c5cb0e7503864da80e10eda225c4dc88bf0ea627043478bed8d9e1c1a5ddc48309892a0e5418898912f2eec07047b5894a18ea3b9c0ab014e0984150475b87fe26723acc6df0c7103865f689911832085c4ca80e107622632070cbfb1372225c5f6899118320e2438f88e30ee61ed446c8777101e308429b8217132a083446689b50c022534486833d0e2a2664296852f02120de40088c2304e61d640a2875b03320382613c4810c3530962968aa898470e240a1827307420de44cc4c1998422fec4dc88970a9e2fb44c88217132a0824611898d073a1c7c46c88e30eee1dcc40787b518320dac19e80cb133204241bc8273028530661f28bed1322085c4ca88eb08163062611c0a9014e022c4a880f302ba0d0c19e812a983330644da4c21936a225c46686011342148c38a4c1f8b6226f244bc8971349307623a854a98371a3439a4c19937a305634b8730981f091c31d489797da26445fd89b9042e26541068215112e26d4300894d121a027c60789bd0d2e186c23a8c15131a0e7460b804d090211e42db872100ca238c3c087730a961d6c3da80cb067a1d640a189990202004260bc5b1134130562bb8bd71341304e2d98c118a4e14a45524c0f97da264410b89950c26102c03580690d861cd2606c3410686009234cc6010d32121430d4bfb912e26d43008bfb1805302640788f90f592fee5f68991090626842bd898d009a11e42408c090c32085c4ca820d042a23344da86010e2a15ec4c689a5129a243404f852f00221d643ad878100ca078c4c689a517f6302e19e899897f70e4408481450f5a1ec43bb876f101e23041bc82710e212fb610480ab014e2fb44d88bfb1372195439382aa981315d424189a097f72fec4da88971809301e3658646980b1804601c68f0c352fee5f689b1041226d405580a717f626641308bff87460a825fdc61904de225c38c88dd0ede23045fd8bff18061c423aec8e70eb9300e16d871911ba1dbc46086190c02253404f8bd713421c1c2bb86d10da626340828c0181121e343ad87fb06612ffe38c88e30ee61ed446e876f118223643bb880f0c32225c3008bff17ae26842bb898d072a0de25ffc61904de08244a6890d0156029c04f823d03e20a841c48bd70902268438887070aee0b6c181898d04a61f643ad87810fa2019410d80d503c605025fdc717041202ac0538bfb047a0a841dd858097f7269438c88d90eee203c30c871711d602a40538bfb01fe04244c68bff07120e3c0ae899501e6))) (q (q (ReplayFast.packedGroup 6 0x235c3ee85710c92191c11e849b06f21f4e09984c28ae328dc1c4826f12ce0a4c329864f146a126c261813302720de41af821104a510a609e8a3b11d60eec4e58345141a0ebc4fc8bd511b223e4434880f11ba237c4438389078a267c4b38a3f0ae228c4084837706f20c2c3e985cd0b9210a23e9c5fd0aba078425084288ae323ac1dd813d0b061d4451e8a3b13960d1450683af13f22f5447088c5114e230c46d88ed100a0e24137899f124e35fc6968d4b0e1e1c1c3a682df0d2228e43778a370ae2357412787d29b030ca46b94cd583420d72475c8eb147e04f451d8cd514621c6446e88df110e238446288c30eae172c1ff8d8899ab23ac51f8cd5027a28ec6c08a3d07fe1c6447088c51186363c4b489290d961b546c38a369b23164c5194cd5827a28ec4758a3f1b0228f41ff871911c223144618cd51b1f306c3834cd5827a28ec38c88dd11be221c47088c511860ffc66a8a310b9636262fe81dd08b60ca460d871099ab1b5451b86cf14721b2c09e8a3b0e32237446f888712d224a46c181dd08b60a4466a864e9b0725a449485fd0b7e1714519859309c62ae26c0c8eb027a04d23c4c06511021e22698c5d51a5f14ac2ab4ac191be0e3c46e871a956b2ed446048eb827a28ec1a28a0d0ea228f438c88e111b2231447c88c3114e21a455a8a3111d6267c49389670d961c1c3488a390dde28dc252863d0c6e34ec38986090aae172456848eb868a283409e8a3b0e32237446f888711b623b4475826f12d226843a685bf0bfa16840ee8a3315820cdc22d8d3107ca34bc19382c91aa728e46a8c6910e612ad61a28a0d027a28ec38c88e1118a229c46188db11da20141378969133e249c4d08d4b0e9a1b2c383870f0d221a8435486a7065228e43778ab5067e28dc4fc8d5d071e35441f2835b043a1f5c44087890b6e01926a8c45b03d2072455bc5830ad9204e648876c8f1b230c4628888827b204c518826f133e249c4b387530eaa28fc51e878d0eda23f447f88df118a201c42488c30e0e1a3435085b70e5e28d4577833f0cae18b4315878313f2082423a88e706c213143bd835b027a013a3c6c753147e204c51885cb068a28341de826f0d961b7436a86db0d9e28dc51c86550c8e192424d823d04be0cfc4fc8d3513962adc3c64d3582120e341bc8c4b0ab92ade4d0892907fa0f5c55b478d92d2267c4938967134224a455c812d093612bc238809d0d0606c40f4868d0112116c3c6832911ca1c443bc88c1009e2af646f8849098523de24d8568914b34d438348139b120ef41a28a0d0ea61d5451f8a3d067e27e447b85790e46272c1c688a5102628da47bcd830e56195451b481392d22684494805113f2204c1f283fd07f6114c03c82a90556096c104823b06b620244628ab91186122c5a88706902725a44d0892900a20d145068abd06521c3c46088bd11be23e440988f70e7616fc55c84b10c9615cc11e80ff06f12af6154845b04be2ae46a884b10c8e15cc0e68d52914b27e45068969134224a43198d830af21c8c4e58051114a1c3c3838d1906521a343508a3905520aac51a81fd045e2af41368ab906462a02452c99f124e259c46088bd11be23e44038813114a23dc39e873b084610942e780890f1e239c6c08783047a0a9c104835f06b603546c6c3f10b6a01926c1cd83146a362e32b872a9b071a8438388c1117a237c47c88a511ee2e6c24d8d829b131b2c4b489290ea628fc36a8a370caa361e66a864699e333c41bc4d858bfe28d26c1cd4f0e751d763ae80109b030de431e80ff0936215439d47d38fa60cc447387fc8ae3236447c880f11c2231445383790c7a03fc24d85708fa71aa43e94d2d8d9634b2557c33100ca2abc3fe483991ae20e26bfc389077a28ec38d88e1118a230c3a88a3d0d42336c6964d7d80ca1e0c47387fd066235ee18082ff06e935e61f280cb06b920de47388369aef1a3c51c4d758182069c07e4d7383ba116a6b8c6cb1adf126c3234d6d991e1c226b5c68d1ac535a608489ca9acf210461f4d6596a61cc26b1c8ed11d61cc26b0c6ef0e99357e365874c9abb093430586389ab730f451c482b8dae1b64214c089105610a26acc5c51aaf1b7c39d4d558b8a31f26a9c51b01391f4e3c187d315de087406a835e9aa307245e74d4f8b7e15a26a6c5e50e99352e2f28d498b4228ca6a3c1c7034a07b26a2c1dd0bf92cc659887189a7734ec31b4d438d421cc2646c707114332344504d4189be11ca69fc8c50d96229c31e4d3d8a5628ca69dc7130ab534e636a8a369a6f1c2469ac7311a671f8c45f4d3187120e3c4fc83f908b534be4f1825f146e1c8447088c5114e230c18d8323047a34c451f86d51a5d34c64f1825f146e1c8446c88f910d2203c47088c5114e212c18d832305f608f44cf892712ce34c436b8d331462129431d84c30e26156c5fb83750382013c0448d070ef134ce19183211a5b34b43a64d31914e230c697c7070c721a343038685147134b62f28a330b421d4451e4d2b8d1a1c42694c68d0d091b062aa83788d7f1afc03b86c0907b239441e4d27883a0f42692c07500e61b0a690c4a51a421c62691c71d1a43310c2ae4d1f884a177c39f4d1d99222a3a68dc5c90bf934663668d178d221c1a575caeb006e18ba466c8cd0e293456113862c9723011c5c84d13806600dc2a4405b80b6) (ReplayFast.packedGroup 6 0x1cfa6d3c9e11b4627226d2c9db13e6368e02684c29b4317c428d85f7012e075c382863f0add367e28d87050beb025c2fc45f18bea02642f84d9d812a02442fc4d9b86d60d0411b4053814e014a6ccc6910d4229726cbc1870b31365624684e30a961a0c17685990d6629e25cecb9d0d42364e2d08a4e9b23007c18d82cd00d200626c6c9cf021228426c4c5a1148135d6011820709ca1a2a66fcb9d11ad237e341851311bd2e7639883eb0b4227f24c4c33b05e20b9c34249858b4222024c0c46f091225624bec65f0c9125e61f586a1129e25d65ce873092e30d3c0228047070d25b62cc895912d301d40c34965806a00cc1b549618092011c327495d8aa60de24acc68305da1b224aac5470a86030c065848d06ba23141a389f491bf237c34288e70c612546342862d11cf081c473494f842e2bda490c1b5114d242627184db120b124c2a148f9891a23b6271847285db1a0c176868a91cf0ba411a48e58d0a1a0c27182070692224246fca81091e139434148d78b42288a012c92d0049235649488d491a7248446948d1928a2342467c941119d23364a488cc919724f446548c5923a231245cc9151171224e49c8892912324d4448488f9232223a446c925111922064988880813b244404e4879922221e243ac90f10e9010e01880428073241c01c482f804e20ba029c03100a501460188050809f028401d804e813b242404e401d803a027200dc01b0139006600c809c804b25b401248d592d20092469c961004923464c28024919f260401248cd93120092465c97d004923164ae802491732554012489392f20092448c9750049223e4ac8024911b2594012488192e2009243cc951004921d64a780248127024c012409181220092024c0490049011e02380248087010c012403980720092417c9050049025604a8024808b01140124065905e0192044c88101110046440801090af220442b47c991021f223bfc8810efd1e1e45c87868ed322e43b4476591721d923e5c8d70f951d8646b87608fab235c3ea47a991ae1ea23d0c8d70f411df646b877c8c23239c308453591ce14d2438c8e710f1214e47388528fe3239c3f8479f91ce1e7a3ccc8e50f311fbe47287ee8fb323943ec47a591ca1e923fcc8df0ff1217e47688cc8f2b23b43ca40bd91da02f2418c8ed10e9207e476881e8f9f23e43e7479391f21e4a411c83110451ede41887b688d72234235478b911a1e2a42ec88d10e10c46462831083f723140fd471591aa1c52419c8d30e291fe646787148f9f232c38a47cd91a21c52308c88f0c211f2e44886108f37224c308453590be14d23ccc85d0a6911ae419846a86231fe418841fb8f9e07ea3cac7cd03f51e4e3e581fa817b1e6405e478b8f3602f2044c79501111e1e3c9808880cb1e2c03247858f0a01923b4c78700c900463b480108ecb1d9400847618ec20042415c6d510552b4601e8ad0951700fc5454c79803a337a3fac6cd0fe92d5e1c78b5695d301245744111807a04420f2c0a303c9037e01580de86630294198421f805a087a10dc02d043508860168220843b00b410e4113807a044a087c03d021d094e01f825284a300fc1284255807e0952255c0410955121e0178486809f00a402740dd80560372620c57918f12c7e0248b1e979f1954620451f808a2f3a056c0ad0a3d12d602484b48973012425c44b7809212da24ac0370929014e02180528a4302b429040f7806603da07dc03301f503e601980f881fb00cc07e433b81560cea028c04300a107b605481ec95bb012456e4125808a0492093c045024d04a6022812884d3011c134412b808a04aa248c037092109b6023826c84d7011c1354493806e124a24cc037093108ee01a823a846f00d411b4239806a08e211ac0350469351e0548d469a0b00cc6ba4b9f89ee341224bc037092d2e2620b8b9e95bf12cc32748dd847a2a8a461c37518b61cf2424c4e10b2504f64248a3b027a10cc51f84170e32237446f88fd11862e2255cc4e10de21a0a461c13d086628fc4b489a1085e10c404e841711862e4c51848c38d9e28e436584170e7e17144614849909204f44b489a1085e10c404e89290eaa28f455c865512d226843238adf0a3616846c84ab9895e2ae2424c13d109228ec51b8433147e25a44d0842f0862027420b871911ba237c47e873d17261cfc36586df1462171451c88c39466138458183df0d15212651b813d089611342168433147e10bc20b89690eaa28f436a873d11fa23fc46f88c51092230c6c48a350cae1c1c346862b0c5a11d411384c504da012c1544d898daa361e35087068ebf1d7c2fe4d8397b630526bfc4230e792d0611e8b409a9708bc15548af966e30f2403c8df100d203e47688ae8f1f172c69a47838b6e1b94044878f11ce1e0c407869f0d3a0192696c6b30d0613dc3154d078e3a2bbe6b188da950f14ac51848eb819a0502214c6db0dba10a43ee8a87101d229e683808888531f742db842890d30bb4167484b8986131422f8486901f1cc41f98d8c900b0c3c18683748fbb10942b8c5d10e7d10a65438aee827b10a409e88eb0776272c1a28a0d075e27e422885708f2303541f9835c8ae31cdc51d8bd511b223e440788dd11be221c47088c51096230c46d88ed100a1d5c6c78389133e259c36586dd0daa1b6c3678a371472360c0f080890f22)) (q (ReplayFast.packedGroup 6 0x12c45754eab8ca229a4754c6d51d4f091c4614ea584060b326f9c4211be53a8e401890b166e2e4c39f8a4b0b7e15e42b68ea1023a286a750c81111f62c9e1bb873f01fe2c9a74fc71d11b6242c70a8e3d11c6222c3738421083e377a74ec523149930a63e78c289d370d1c1a488cc9d333a5c13285730bc613ba743cab10eba0f9c7434e9784ca12cc2774e958d9e29b2740ccb10f52043c06984830a7d377e74081e51bbd3a4e38e88db1216385459588d9166e23843f4873d0e7e17442e7879b1d113a4605080a5050d3a3e3e786050bfe095419782809d1b059c2ca479b86060c34140446590be14fc232879a8dcf1c7446c8b370e7e173c2e8873d11b6242c71e881f1692084c1058217005a16bc72b8e4b0f122a1442f86e70dd60c243cd8465079e0d5c29f4e8b88ca217a744ce571509379e4858b07042e394c6f34e8592fe26dc7428803153e14341bb8df11d0f02dc1e84e859c7a0d74069897f136e37c474288109be30ddc4028df102213a1640f83d116fa0f3a741c4750c613a0672b87c2988326644c68c41134939fe24186209cfb24d435886cf127939ee3678a5c9cf30efc1d389c69cef149c30687f885870b0c3424e758a46156271ec3e901b60d72277c01d0032011a264ca3d13e229cc71e85cb0b9e17442df83990e3a236c48588d9153e23845d987e9103e132439c84ef07d20d740c983d089df1b2c525890b13e229cc1cc89bb130628f4277835f1cea286c1bb8375100a02c411e8247150a29a43cf864f01be126c09884c29ceb1b2c5258a3d1cea1b5453445358a6a217a277c6cb13e229cc1cc820909de286c1ba823d048e09cc5348e718c9e397624d84c289df1b3c73b44c9949627c45398a3d07321c7446d890b1caa236459b880f103e16144a189bb13061cf4547841f14362a1471989d909de0d6c1ae820b019a0354737875d1562132430686930ce113be5258a8f143628f471989d91376260c39e841f150a27c4539890b1caa203c1cc89430b0a0fa41e483c7156239c41af80cd09de29bc1a3834911a211742718e010eba14d4258885f0c1629a2277c4ef0c1a3972738ca8f143608241ab8e711cef29bc1a3834911a212342718e010c5e12c432e4e71951e286c4078943128a26ec4c184ef0e2618343038e5d14d202bc05e80ff0ae60d1c258804889df19cc27786789c7b172c52585cf0ba216fc4f88a7307321c7446d890b1caa236454f88e10fd22c1c4a189bb1306298410b8e6707d239c436587391c7a29a473a8a1b06ea08f44be4e759c660d1c1a489d911a201342588e7396360a0a738c8d9166e238465f89431376260c39e841f150a39a45584e6f96b61fc415d83d3016605d2736c6b50c6139ae02684c49cd31a8c3834e3d842e17fc63786eb1c79399e10b83049ccb1a3423a86209cc7085c310487d80ca21f42de4b7d86122df2730c513173d397e304860b15113976307875d150a107c373873c9cb71b3c5474e59842e379a72bc5b30b5e2ac272ac3991c29394e1af853d8e2614f430f4e518b3e2ac2727c7130c39393636a8a8e9c97082c1098c10967b2cf41af4e498ade15b425884ad0bee025c1354e4787920d72722c5270a522aa2721c6050ec139062df80ff15d938fe29987609c7b187c54284f3156138ee0268cb1098613141e68e3988be12aa661c68f198538de4d78977156538d610b8c71960e242c30f8c7106bd38ce2bb8e31823a15b2715c9f3137e261c4a386130a6e38ac369805f1086388a717c60d1c5b14c442f4e238a9e12ac7114e2b87321c3c383832f065a1a4c453883517be212c1f48e2984fa0d6a713cacf0c0e217c29985311c4a18e43718cb10ec20adc10581fa9c4b09141208a889c4712ec6d284751c4315dc2a14e1f8dbe3876667871a9c3708243164e1987321c7270bc62f0c560bd411a4e1587ce084c1ad4e138b3e212a0b7c5330a6205bc5444aff95fe2362708c53f06be11d4104862e9c1f210439d4e0d9b5210741c5824718b9382e20e83769c13181c36f8e0790be23ec39d4e058a3212d2701c6510c8d37fe3678d548cd711a429589bf130e251c25085a30b3e17f40da866b0e0e1c3c34a832d156519ae307866b0da637fa700c48d08e537fe2c78cb102e21d826fec32d0e1d37ee210841f15651d9606f87650f4537e60b88aa49bef1e843c24df5814617f24d4c9a9003a006400d88809be7107c67e4df18f5232c26f7c34704d537b66d48deb90be23ea587c1b502d605c40f28b0f021d37a60f287690f8d379e485885f06be0d6c301860501b6034c1f38aa90b5e2f7a6f2c5ff10bd378e4fe85c113f5378629585589bbf2e3c2d78ab29bbb37741c9839913e937764ee838f13bd37666ec8ddb8b8a172c5204dd9949a170452c4dd78b4229526eac5ed0bde00726e9c1090ab937466e889df073a271a6e8c3950726270a6e7c39d009a0a1a6e6c5a114b1372e0e681ec84c7098c3274dc9943228ac6d48a749b8f026c2898dc58d160bb41664dc38a2e144c2394dc1809201142b74dbf9a32274a287c50f01591d6630387589b7b16845294db59b6a29c434b8a629b7736a461e8a169b731b343384db783a6061a6daca711b5a298a6d9cd091b631a5c30d4daf919622446d6c6010c3536ae04b85f69b4f23bc4748cf7166e36946d38da913be368c4e34da9883a) (ReplayFast.packedGroup 6 0x28ec4e58a3107323b3c70c88db11b2164c2ca881f153e059c6828f41141a10745478375100a0f54367823f150a1fc415d4f41823a3d1c2b94e858b9616fc2c28f331d0a02844db899713460e6470c841d11c223645d98a9f06ee03fc7a54e858b96173c2e88f41127e25fc50c841d07162a3c74283e71cae3d2636e8a849e83173c1cc8ecf1c32236c46c890b153e2cac72b8f41083a257c7954f338b9616fc7a48e191e662384050898b13462ecc08e8f4b9cba15ca7a4c3c5128226e44eb8a49023a164c2ca85731a0a3d1e238851100a612dc7a2c11d074a05742278e989e8726e44a083c5082e0e9474c4f338b96173c2df83991d9e386446d890b1656395c7a18e9300823cca7a1cf2b120e254c4b5811d0b2615cc1a3834908e20122040c5cf0ba23ce420f80809e833a4c01e803f06fa257a749c3991c32236c4858b2b1d253cfe105835e9e7b1ac43184be587d22f92373c6850d62297a040c0d9072e173c2e88bd51e72236c040890b0dce0d7a79dc2770c793ce606c839717aa3b3c46d88e312162e145958e89007a00ec0a14f378dba1c6445388e10ef22ecc02784c29e6b172c4f285bf023a15cc24d891913220f1420b8739074a3a641c3871913d608f44708acf0c793a6608e8387068e0d2413389711d3212c43b34f338732386446d88e112162ecc5958e931d3f00ec2614e9387323a7c7494f3187321c745698e3c9d9f0e647674f2f87da1cc416c83ce9e5b1b746fe4f2b8842107c5424f298a12130a793c4351e393c962df85cb13f615dc71989f51bba107438e88d9153e3c8e1bb80ff0ad93c865c9873f13f616fc7634f1f9d8e15e475089f49e3b265400c801d0036231278dc1b503c9392608e8387068e0d2472489709e2f16c46a44bc391de23a45bf8b370e3a2f0c39f4b81837602dc0ba41bf87d60d7406585b7137e261c4a387310b6a34442a3854b149a15ec23a89db019a013476f852d093a3c5c70a87890fee0d6c10583d1079e3b5c04281bf0cce340a582cb0507d60d7470a85b7137e251c2da8b810f0a20843d083d10e3a3b5c05988e3037606cc06f8b85009a051278cc4a1098511ae4df8987128e0d6c70a835d04161e2406587f71a22151c2a58a4d0af611d44ed80cd009a3b7c296849d08d63c541e98f17904233dc25e4f15837a3b5a235c3070576199c334846b10652f6e5ed83eb0b6e1cc42da8b0507d628fc5c08821137e261c4a3835b1c2a0d7410587850f12032c3d087f70a9611d438e88db11c22ecc78a80df1dbe0134260846908ce217a78ac0b3016a0f4c42f83070ccd3c4e0cb83d08fcb084c70a82df0fca0a1a788cb0506b93c3e00d888e9e1737741cd8eff13853c262bd8ee91bea244c3c287690f421efc7844f0586c202cc06f4eeb8bce178c21a8d0e96db006c4674abf94323bac4eb46358b6e0fac39885b50c6a001c39f88fd11f62404403881f11162cac1ad83d1079e082c6fa805b8f123c3a003c71707d6172c02d8b6d000e265c4d185751a223a840658abe96db226c5958b6d123d001e2e883eb0e6218d42da85b71e0a1da4003803d12be1efc1bb81751022207c1e8405b8bf6172c2df83eb1e163c4405089a31c663444576898b019603fc02d81449e2317ec2e585d10b7e0fac39886350b6a16dc7828769000e00f401d896b0f7e38cc0ba895307a205143d888209e1f3b5c3fb8f0e96af2d5c48f4f0f810a3c3634882ba9e170dc44958e3312253c2676e80df02ea0d840dd820b0aba156423387609e0f267c493858507d63c1c39f88fd11f6201c62c881f06ee0f440dd85b51dad3c1e4b3899f124e16142e58f0516fa28c43f189cb0af23a825bec5cf0ba20fac78288ef11d2201c2868b3706ba0f441e7873d019a2df2782c5cf0ba20fac39885b50c6a2ac454286dd0e7a23f447d8807103e3b5c1e84df79bee037a781c5771dd93c062ae85570172043a77fc5bf0b9638cc4f24efd868e0d244b84efb81960d8277cc3611dea037a77bca830e613bd6058852f0ab13b9e5588ee715093bce36f8a669de3032c2a34eef84260d82776c11d17820e1c1a383490a8611b40234eeb8b7e172c7198a489dd315d42bd89cc9dcf173c772c5b51bd217f2333c66705753ac601580290002050a475c41f083a10842e785cb0bf61e1c54283710f7e1eac55882d907a605d475888ea8f0728344e58ec71461199647785b507d61cc42db88fd1042107c2108b2b06b638541ae87831dae082c5ef80cb12ce0f4c3f78d11057625ac332876c9dc704740b04ee190162e140a14ed9883e108476c478391fa20842da85b7083e10841f5835b1c2a3b5c1058ab10f120f4c54287f70b9e0aec3c1873a9da7107c2108ed29a47010401e8d2312fd3b7e1ad8e1504162a9276ec52f016e1562769c71d11b6242c70a8ab1150a173c7694edb891a150a76ccab10db62a1212ac25505013b5e70a835d0ed202cc76ac7bf02e93b4e4438ed18f863b32767cb051ca93b360f285fc8f9310ac41687c90112346e0f28d1a8c6b385416c863510053b2e33682ba9d93036c1b04ec78af238c2762ce3d06ba034c0ba4ec3959e1f325bac5dd16e93b0628485569d7f18045014ebd8daa280275dc6cf14053ae616c83d29d6f1814301875c9d6b172c73a4eb38a4e14a43ae4eb1816e044a757c809176601345dd4ead9c06)))) (q (q (ReplayFast.packedGroup 6 0xe947814f4d8f0e1f1a794c04d1e513d2e133864e9e8f0e645ea88db12162cac471888b11c22ecc767873b0e7e1b6c5a68df512162f947a1cf2b156213c47354f4188d2155a742cdf51d093b4e1588a4e9d8b3a7c2a58eb988ea39aa74fc1a7018203da691cd2312d53a1639d86db0e7e107c210878711d61f1c7664113810616fc2e2811313de29cc52a89411372164c2ca80d50e7a1b3c53684db09c6216c39a82b1152a124c55fc1a70a9529e62e28a550b9629242df8abf13ae0e2c2bb861108cb242c75040d58b7e171452a859502ce172c52489b712fe173c20e87391e562afc50c839701aa0f9c1978e151012200c65f850d1d721c2206ac9b71372250449f84651012202c65f8b851d0a03540f18bc88993216c39a4465872e04b42ca89b71372250449f8be5156213ac42d804d0e6a1a3438388c119ee29e2089c5c5010614dc08984c914ad0c2610b8a60822711941cd871d11b6238465f881f0b9e17442e285bf0226263c4ab89e70b2a059c74f873d07aa0f4416b830907ca022439a88010d1a0cc43884e9f92ae263c2e785d1083e1ce40448e93900214d6383870f05be0cc2089c46507361c7446d88e3170a23845d987e90b96173c2e885c501063b3c089873d0a6a25bc4d386d50dba38ea71cc04d1ab7130c71c84c48a6b0e6c40f85bf0b2a059c1ea83d10a6a028c050814706ae3a4229ac3090b96173c2e885c50a6e1b3c5a68a850fe20aec005800f03f214d2089cecf07361c7446d890b17ca23845d98cbf0b9617442e28537083a044c6ad4e8f893612ea6adc39b17ca2cac6ad411387361c744718b85014601640508147028a16f406688770f4a044a742cab109d6216c6c74d5b8e72173c5a68f2b0e0e2ac42798e6a969b010474f4a798986131424d84750ae6152c09081a701ed184668085430a8e16542c980cb034e03040c3846f09ee0d7404c808b07ca139c54a873488cb020c3ab85cb0b9e17442e285bf08ca37644b789a713ce273c719857707323864508854711b6236420e8a8f0196242c54f8df106ee0dd41af88050016003405c8247042e2a1442f86cf0c2111962e585bf078a16542c98167169a0e6470c846511b6262c4d1890b103e38cc2bb89970a86151c69384f7019629e41f2835f0e6a085c35e89aa969b16fc2ca81670b2634042e583c513223c2c4f289c30e3a38cc2bb88db13be150c2a3881f1a4e11bc27b80f101ce0f940c3873501322a5427344658b9616fc1cc8e1911b22a7c23283991c32236c48588eb1656238465f881f1d9e16fc2ca81670b9e174429b8b4d0e7a0f541848a850f3e1fc436782bb0016082c06f835e88cb00f401f895312d60de4719895e84ab3a04005861081070954040808313ce16744f140838e7e1cec23283970106249c4cf8967147628cc5ea8ecf11b6242c36d8be51043394479540838b3a29542d985af0105119639f873b08ca249c4cf8967147628cc1cc86db0e363cac46d890b1caa168c72844658e7e16742d985af125e25bc4d38a55073238645bf8ed2810317142e7892f12de269c4f38a3314aa02047678e931cae3caa12ac58510421cfc39d8421083e09544c7891712ae27bc4f185b30db62a145ad8e571ab60e6c5ea8ad308c9356e39d898f0e7e107c21089570db61e1c3e381e50dcf1c64372cddf11c511961f3871d06b63b1446d82d5103e0f4a12ac73f083e108439d86e7072e095451e89a11252249c4cf896714762f5476788db1ab62c1c48586db17ca2a1455884eb09ea13c442d82b11cc628d2158c6b10e6909561cb873f083e108439d8da90b0a16cc2d7808314e624fc4bf89b7187a1b6c36a8a6d150a32c45ad8e5706b20f9c109832f1c2a202440187e90a1a0ac41e9817500160952158c97f127e1b2c15682b10d0a3acc3588e8f14bd020e06c83970e7e107c210873b17aa3b3c46d88e31692242c4458b2b06be37d410b820b1e721e240418ba10dca392c23246e78e7e107c210873b0dce267c4b38a3b07321b6c38d878711b6238c3e3890b11163b34475c3e919a91b9e39d86cb0e7e107c2108da90b0a16cc4758a73127e25fc4db8a1913ae30f436d86d514da2a143c38a6716b6395c3e38f4307ce084c0f28a490a462e8c1b080d302ea37cc2ac886b103e217c1e98eb7055a1b9a6efc88b0bf923ae39f841f0842105c39d8da9078a0e647678e1911b6238c485888b165637d46ef8907129a257c691895312d60e9474c86d512ed20862df85d10b9e23ac4c7891712ae27bc4f185930b2a059c682882113860e6c5ea80d911b6242c40f835d07ce395c7958f350e7920862e589e512ae246448b8991131e173c2e885bf078a3a1439e8f3510422dfc38e8f411bb93cd61ea83d105ae0c247444e85883a3cd44ef48eb8b9e17442df8e85072e23ac51e8927133e259c51d8ecf1c32236c4708595160e242c40f8cbf02ce2f945a6873d07aa1b2c36786dd055a28e454287f115621a1415d84f10d62082c0fc861f14692d3639c8f2b0e0e13d455848eb872e17ec06c88eb014226dc0a38b871c3123ae1cb85cf0ba216fc2c28081127e25fc2ca816711d61cf436e8a851cae0f9c5a68e1491d702044bf893f0b5e16cc1cb85cf0e723cac72b83e71c2a2024401880b065e32fc2868b8511d61c32742c5cb0b9e17442df83c51d0a2684494899f12ce) (q (ReplayFast.packedGroup 6 0x3d1c7664ec593763854595853717ca3a144dd89830db63d0a46fc41d078a3b1446f85bf0b961d5450d89d91dd73b1c5254ec5883a0f1446f85bf0b96396609687551b92292a709c34711a137266888e9f0b2925b628884e691bf1cec3658755143630f45378349068e23441bfcd9509c625b409ace130b2503561d380838eaa286a040c1350106035454d89ef14e628ec1bf838907160e5c50c88df1e66020246fca3b11be275c3728a670daa23f462a886d1b922924706c52317a5250631888e70d11237e51d86e513ae0f1470689b91282237c7758e989c1b275c51d8901111623f44368a491cea03fc029857d175617f21bfc0d501062a6c51d837f0dcb167452a437f8106035454d89ef14e628ec47e88071c7a1b941bf89b712fe24fc53c8f33143129e62e785d1100e385462c841d06ea090c74448df823a0d241a385730962233a372c9ef1476161447e88071c7a31543728a671c1a1b5450c88df13ae372453c8a489b930e94533811d1b92181c2ff8a6d14be1ac41a48347119e2a9c473865d0c5937264dc86370c72126c11e85731dd60e1a53cc8fd100e38f470a89b712fe24fc47d881f10da148c2ab8e751cb238242548a5f14da16bc72b82b117be3cac1f287b917020f4246fc9b712fe24fc47e880710ca03641ae835f07ca085c0878a5f0a7238241588a6c8dcb27bc51d88fd100e38f41bf89d7147627bc47e88071c7a38544db89b9128224fc480888b10da31641e280531cae17f43e181e5036210840da837714320e9473a8a491d323d1421a8d050b2a178c1a48347003a233a1bfc9b712fe24fc47f8cbf11fa201c43280d906be082410b8a5f021e11d4318868d0d622fb4536410f8a7e16bc72540d5810623f467b83c5021e16fc2e2837f13de29cc52a80d514f216540968ec486ff020c47e8b7f1b92020c47e8b7f17aa043c2e585c50b7e201c1e286e51e16270c4f389e50aee1842087c08306fe237c0874e87865e1c3a087cf4f13ae25044f788ff197e23f467b8c59100e0f140878a490aee3a1c0298e51143210741ba837701fe15b42b7849b0a2e17dc0e6815f01960d7c104821704e209cc52f8711097e1a347414e518aee0e9408e8e511c913a1e2bb894113de0e241c58a19023a39240298e51889e058a087c10f14a91e96536860114bd043e47d852b10be26dc4bf893f1202222c40f88fd10da15642ab84691ca20e2c2cf8f47094217f40da81e50f821f0c3d288a7021e107c0058e869ca323f4436852b0ab2240444588071c2a39442cf8ab10f863c6c2fe4f4f93de23f440383971c2a2f9452a89b7127e3d361cb853711fa33dc403804d0b3e39ac3c284751072152c4258cd38196334a6e4ce1913e1237e54d80828dcb1b94041437f810623f45bf837f13e23864539437f8b0a14dc04188fd19ee31644038a9b13de24fc4bf89b71b92275c1bf8a19083a0e2c1bb837501fe090c46f8a490aee2f042a385430936032c23a84bf04e60d7a46fc8fd100e0e2c70a8901111623fc65f810d1ca23a1476686db1e990dfe0418a9b13de37244eb8901111623fc65f88fd18aa0f1446f8a4906fe299c36a8f4f094a1c3c13a863c9e9f26dc49f85850a6e23f44038e1511fe32fc7288e8486ff26dc49f89ef0b0a14dc1bf870f0e0e0cbc27a887d1e8f06742fe4e858e0e262627a887c86ff0e9446f89b91a021b2c367898914da10dc1bf85f9068e371a728c8fd100e23aa4c4c9b91a021b2c367898914d937260418a9b136e24fc4f785850a6e23f467b8807072e2f9470a8d239cd613c443e4ba383c217f246fc5770a8e039c2a18d01023a15bc236834700911b9647e8b7f1c311326349870686ff164c46f84db0cf61322089c3991cce398c1f28c1a8107020c29b83c502261cfc39d84170d961b944f78a73127e25044dc897f136e372461e86d514da299c1bf89d7074a262452a8e49149220862d1873f0842107c39d86db0f0e1f1c0f2852b1e56214c3cf8c3d10422e8c03183e704260d8406f800d02e23bd4268886b1062163a4c4ce9911be0d241a38f4f12c10dfe1e28dc90e761cfc36a8a67187a29b44a089ef0d96105c1bf88df14aa26241a483471e8e25824c4c397149214ac691898904260cbc70a880910062e8c3f48b830ab204cc1434d2383c62e8c5f249898e7e25fc4db873b0db63cac49f8e5091bf164c1a4834709c625821bfc8df0be20d241a3837f12c1237e1a483471d0a2582372c75702261cec365873f083e108420b8da901060f14691898f12ae277c61e86db0daa27b43c389eb0f8e237c4e183a51ea226244f387190e7e108437285a303c93d4648c8f511c9217c27a8c91913223a641a48347111e3d3e6e384e30bf2384e0e9859891bf1cfc61e89ed0e761b544f58da913be1b2c20b8537078a2f5446f898913ce1cec36a89eb1b52277c4ab8917131e1b2c1a48347111e384c4f28f47896215cc1c1864e9c2723645c188e11766236c39f873b0db63cac41b852b0dca217c2ac810302663adc70949898b26165427180c9068e223a46fcf470be20d241a3888f06ff371c25885f70c8e193c04b81cd06fe262422d865f0e66237a7a3c349068e223c742c4e31b2a1a2c17682cd04ce25f2691c08302263d1c6914e498aee3922691c3990e36236c48588e311161cfc20b8da91a023a144a9895f1a46) (ReplayFast.packedGroup 6 0x239431a83d1079e3c242a380cb06c209ec2a380cb06c2082c016870f055a1b2c36e82bb0fee1e2434289b291cb0fac39886a90d2216d42db84170842107420f88e51dd2151c065835d06c209ec38786db0daa369a472c41d08420fac755854701960d741b0827b0e1e1b2c36d86d511c93aae2bd8df51da2244c5584ea3871239e420e86349ac70f1439f8da90e76105c73c8d630082241c4a6803d0076254c4af86d512ee3a644b584c30aba3a1e5c188449ac736a473c873f083e108420b873b078a1b6c36a8d631dd231046898da711de201c743898b132e26bc74c89a29d0f105c79585b71be539ce1e9820b057537ce68985b50a8e35ac0658ec51561369e774872b1a260fac2db87310b6a1aa43508d6b1c6e19444e88a131e06290a6b5c91f12563c0c4894d639b5239e439f8c3d0e761b6c36a8da710da201c365841f084223942bd87231316274c3c387ab0c8e126c78048e587d61cac6b185b711c9358e4d78651135637d43508d631109239620f8421082e0fac1e28f2b114e1e1c3cf87c10f5614dc780849b11ca085c77c48e58e5623945098651142923966f98a5d1e1622146b588e49be71cac689865114ca23e477e4da78e761b6c39f841f0842221c2db8ad79bea32ac2fe49519266194449b47e58b0a020406a83eb072e16dc3f288fd11f6240440387e3103e222c57b8b2b1c2a18d4398820b0b6a108420f8df51dae2f7c1e987ef1e191f961cb8585010203546d4873b0fca25444af896b12f21b541d3857512e62dbc4bb4951810203542c287e50e761b2c6d48397025a0fac1e289790daa2b5c6dd8a13142a1944701849b12a21a346d3873095af1cec36a86db072e25e439f8537074e0c243d888071d6219944d789a316e226aa3f2c7e5008229e601e855d10de25165d98b4c8fcb0e5c39f873b0d9614dc4bc86db0daa0c243d8880719ee3ac433280a1135e26ac72e8e028ccb3cac2da8e848613107c21083970b6e0fac44388ef1bea1cc445386650b6a1aa44058bdf170a3ac206ac08101aa1d544f840d581020c243aa8a3d01aa167452b40d5928626ec4c180d511fa1ec43f2894513b23bac50d838b14f1251606c85fb17911f96480888b11fe32fc47d881f11fa21b462c894313761f944ec83bf128a014c2d7870f0bfa16cc19781dd15623b4421081b51cea292c2bc8163023a396450d494593b2250c4dd89830d961b6c36e86cf14de3ccc02985af0bfa16cc0ee8cab036a06cc73a83d107aa292c1f382ad0af21e2434581630fee138c08b82bb03de234246fc49b1043148c2ab47e591fe32fc47e880710ca250c4dd8983072e03645f2835f0412085c0878a6108ea18c4317868d0ca229a412ac6d50e0d03564a189bb130603542e885cf04aa27647758a1b083a0e2c5478ea30dba385474442558b96173c2e889431376260c12a873d0dba1b54542805f10861f94423890b11bd1f960268ad684ab173c4a189bb13061ce44108f2a81ab26f44a189451376260c1e2873f1b521cec61e84170842107c50d80d50db61b54542878714d21f1c3f289d91d32292c2918f0b110e219443687f91cea155c6f9846904a939661c58376975704742bc8162875b04742bc83ac95af39ac26184770955237e1cb8e151cad208641088c10e1e0cbc72b47e5809a0e5c39d86db1e561f94410c80719ee3a1423f8e6a8fcb230472b832f0fca1c42184c8df1cb2295c2e2894501020f1456b89d90af60efc41088fd1202201c436888b00a62eac5258e510e56286c20e838b1d560c247394bab8a5615642fe80ff175539ce4ec835f019639ca410c08111be396452b8ad713b20efc2e28943128a26ec4c18537078a36a439f8a1b082e39244108a4a95af250c4dd839715ae23f44038be51c2a3d3256bc3970b8a250c4dd89830a6e1cfc39d8421083e1b2c36d86d500be3cac534883b009a167c74288090fd22ecc2618ad710953a161cb8be51c2a2ac2739cd4502c9334e2fe859f18e307845594ad78936085c73948df8102237c72c8c7111fa23ec47f880718b233dc65f8ad713b215ec1df8e8514360e2c1bb80ff0e56014c755816119a62982742c81f128626ec2c285371d0a3a1c383898907d23c4a742c57b0e56251436586cf0daa29bc534865106920d1c4b089810a852b5e2c2839717ca385456b8943137614dc7424ea19d72150a56bc9431376260c36586dd0db61b3c36a8a6f14d22b5c50d837706ea0424082823d14962a14324857515623aac275890912b12b5e4a28349068e2584271804d1cd62b5c2614c71928626ec4c1873f17261cf459085bf0ba2292c2ba8eef13b238cc50d838b1d423a8c40f8e15077e1cac36e86cf1d562a1453087f1042e31c41af86051d6e0aec05983d49ddf2e4c52585750e7e16fc2b48aed0e7a0e5c24d80ff0daa29a425880c7009a130c4688845068e2a7c1bb8a1a9cb31d5404048df8102237c47e88ff1202201c65f888b1cb20e5c3aa8eef1e893bae2df85cb1dd53d167a78f4507d206841b04f4f84f61c3a7a2c39713b215ec4a189bb0b0a14dc742854701963b12777c7391e653b161f38eee9cb3020446f8901111623fc65f88fd19ee201c20e875514363b142df85cb1496396471989d89d8b26ec2c285371d8a3ccc7a1ce15165623ac7424f339376260c20f84210db63c6e45387c11e17))) (q (q (ReplayFast.packedGroup 6 0x170c7178dd903f3389c715400d800e27cc1cc871b11b6242c006835b0416399c531835d1caa238c44588d9170623845d98cbf1062207c29b89bf128e23ac0fc83c90b3e1e143c487a10fee037c29980b30f9e0f4c2c783070cde0aea1e4c53714ee27044df89471292262443e84eb10b610a438341f9921627cc1cc88eb06ba39544df8987128e04b406680d50b3e3b7c29887cf08d23692006c00707ca27cc1cc871b11c232fc53b8d8f000e07e41e483e907ca27cc1cc871b11b6242c72a88e3111623645c188e1197e20c45838537137e251c2148a63042e0d7c46f859f0f0a01943d0885901be003429987cf0b1e180428284d091bf262443e878389e2398a214c30f13b6105c53b89bf130e251c4a483c5056229c436884290b0a167c5588a850836070450e83a51c923784526442993b6105c53b8537138226fc4c389471292262443e84eb0e6a1c4435e832900f207ac22d83a515ae106c50e41f987ca27cc1cc871b11b6242c471888b11c22ecc65f8a77137e251c0fc859f1d0a10a46c746678d1a1c1a214c9bf130e0c3c21485ab950a06dc2fe4429825a14246d241f987d20e6438d88db121639544708bb301ab14dc4df89471a45016e0fc8666800f0354003805b0b62278a040c8df0c8d016e00380d50102016c2d08957122e263c2d5873f17262c8439e85bf0ba2279436e86d50aea15a45768cb113d612c407f8359018e223c0f7834704a6277c1be84290fc620422d5c9e7122e263c1f588fd11f6201c3f1881f0b6e1cc41e883cf1e5e16d434686910d42059c15687850ed21e244f687d50f7e1fdc34285950b3214542d58175001602cc10e83608b5706c404285f9057634440f98efa80b7020400380d507d610744ef83a70b56270c77f805a8b57001c04080d5025a16ac2df85c50b96279c6e489e48b5710744ef83a707d6016e20e89df083e105c4ab8917131e1cb41e285b50b6e16844f3805b11f623fc3f18cbf0e621aa46fd87890db620041bfc3310e1d016e48c873b187a1b2c4f68349068e0dfc4b8400781aa020400385ab0b62016c47285cb0b7e16845198783071616dc78348e587d61cfc47e88fb100e1f8c40f894b0b6e1cc41e883cf1e5e240c2da85b11e2e1a3415687850f421a443508a39146a2a9c34484db0fca082478247e5892218c202dc5a100b61cfc2d88397120616dc2d0892712ce2df202dc397120616dc1f588fd11f6201c3f1881f12962bdc70a873107a20f3c10585b500b519961cb8bd08b5710742d585bf0b9619942d887828ccb240c49885b70e72173c2da85b1124e23922d5c41d0b5639e44988665120623a459b873b11de21b440387e500c23b1420e8417078a16c478b89a1125228344e586db0daa3cac51b879f1d32037c77a8a308fcb199448188e9166e1cec1f588ef100e252c2db87e4926316c44b349038b62267a3f2c5b51db1199621083eb0b6e1cc42da85b1124e267c4b386a91bf61da436d87c70e7624044458ecc8b57107c21083eb072e16dc33288ef11d2201c2868b3712962bdc1ae8e150e76082c06c899f12ce30f436d8f2b1bf616ac7374665872e16dc20f83eb0e6216d42d885a1124e267c4b386910d5237ec3c486db0fee1cec47e88fb100e207c57b8f151ce5119637484a319e62e82004c52d0aad001e04080d507d600242df85c5000e37642ba8665139e38cc2a38a11019610741c5846506b919962e289a712de24bc2e783970b6e2df439c87e51e5623bc4788807197e3a14184c6a70e0d001e2e585d10b8a0fac184866512060e2c00385b711de23a44038c590a1a0d741bb83d1016604445ae8b80920739e42e58ee90b7e24c448185cf0ba20fac2da85b70a8e032c4a8873d11fa23fc4038cbf06ba3d3c1b0495187d61b7436a8a850e56254439888ef11e6201c445894b1d8a3b9a4a8c6a90d42254455846658b963ba42df841d1cf224c43324953865e1aa4384494b805600b41b0493192a6257c719896a8ccb107420b85cb1a2635ac2db85b50b7e240c39c85cf1e5637ec3328df29207262c4cb8e3313450c262e885c507d60e5c2db8309000e23bc47488070a1a0d7457b8e1507a20f3c066820b02ea1efc57c8b370e7a1b7436782ba86e3029438743098e720e5c2db812d0b96173c2df83eb0b6a17ec1b8830911ca37244b548e59e5637ec7428665865e1aa44048cbf0e190c266e489a2801303541f58081078a0024184866511ca23f447d890118b221b43f1881f111616dc66f8b9d0b6a1684354892f134e273c5ef87b912060f445c089311cb22842498c57b0b4224c439580530ca239445288d89094a1572481c5b50b42269c4978ab10f86108476648e581aa002431a88e48abf21b42af48e58e761b6c39f808101aa002418487e511e6222c20f84210b42269c78d47e5878a16dc66f85b50b421aa449789a71bf519961df85a1139d0c261f583970b6e0c2447e880710da0d7459580cb019a16d42d08d1112de269c6c48edf0a5a3d043fc43098a6e1cfc39d86db061218d62d0896e86130e5c18487b1100e3ac42d089a70cc90c262d083088013020429b80d507d616143f28d6311fa23ec47f8901100e33dc43687e3103e32fc44585b70e6216d435486a11d4618d402089031296002401d87851072121c25f463587d61cc435486910d1a16d42db85850a6e) (ReplayFast.packedGroup 6 0x16cc0df86db1bf60cbc6e782e30e2111a630582410c71043e0068a0513ba043c38c88d9166e23845d9865f08d22824096804d1cd6130c23a849b0d7a16fc2e285548d7b1cec36586d50c8e2802337c5430cd711bc308c4f70925043e0068a0513ba043c1ce8469801a1c64471888b11b22cdc4e2895b08d228222aac9fd0a0b1654235ce9f0a95043e0068a051412256c4ee810f138a1c7446c88e3166e222c234c1bf001a3c9450441bf8e7e1cec2fe8421083e1b6c0ce8ad6821f184c29b8a091326256c38e88e111b2238c5d98b37170a01342618e6b08be11d42788487106e152c06581470bf61cfc39d8f291e55003600389f3001a0fac0878a75037e0e5c4ed846914c6085c350873111de22644038e6306c211d4065846b090628fa235c57b0a9111a64f9810f14ea06fc2d88a3f072e276c2bd838b143a150c2468e9a837f27cc0df897914c506fe4f9810f14ea0fac0df88091006202c4068bb30a1a2e1444588f50b6e1cc42d88a3f0d1a0fac4f989c1129211ac4ed857b0a8e150c07380f108ea123424788cd00f208a4316865114d611a425d85bf093612942b48a4c88d716c41f589f308d62f144f9804d025a11a42fd81450aaa3692235c5b11d4228fa234c5b1147e1a342da89bf128e1aa434887690f121f1c3fb846913b615ec2a3854301ce123446681ef0bfa079404281b705760f3a234cea10e463ae431541bf837e10ae2d88a3e837f10ac4f9810f14ea0fac1ae80cb0a6e151c2bd8bc513b617042e685c90f220fac1ae80cb137e261c4a385b50a963a1475c8a85108e213419687e3118e1c4423581be885727cc0878a7507d60d740658537137e261c4a385b50b6e151c2bd8bc50a96276c75c80cd108a3b7c5c18008821f0e642d885a117b62c12006c00714ee1d5400640d59d0e12ea006c00713e626fc4c3894714ea0e640068a3f1c32236c06a8de714c503560038a77001a03544f98a751c3223644708bb3197e236c4858b49021e28fa139c4f30e0d044e1048e82821f29dc4f98f311d9e0e644df8987128e043c1398a71022630dc1ae4273873227044df8987128e252415883e510b60d6c1ae84eb0412034c7258edf0c621f3c23484750975043e4f989bf130e251c34686b114e2043c089c0d30a7609cc30787ce821f29c44df8987128e0d7c0878e570a721c1c388883f0f9e142c36986cd04fa183454284c30b9a12aa06ac00713e629d451f8e1911b2236c48588e1197e238c5c2888b01aa207c7988ecf073227044a4859d022629641f2873310b60d6c1ae820b01a626fc4c3894704e629c426d86890b320ab40b383d282270ac4538881f12162d247988ecf137e261c4a387350d1a044c06982730c1e14ec42f42738b5e14ec3c287cf03f318343b041139e623b3c1cc89bf130e251c1af810f0a721f3c72b87c30bfa1c1c0f2866d036e06cc1ea40d5937e036433283e5056229c439a868d17921c1c0f086d10da63ce2004c49d001100360038a7713e629d400680d5022616fc0038a7513e60e6438d88d9153e07e44ed842b1bb215dc7198f23143907e60038a75000e27cc1cc871b11c22ecc75c812d0b7e236c485854b01963a7c1ae83e5056229c42ca8dd914b2170c2e381f881ab00340038a7513e629dc06a82730225134677a876484e7001c4f989db08560e6438d88db1216238c44588e1176632fc41888d9000e29644ed8a9f13e625241e284d1149a15dc2a38543019611d4029835f1ca2131450e827306e913465c189bf130e251c29585a30f9e15642ab84690b3e134415883e506ba3bd476f44d18cd629c2215c3990e36236454f88e1159e2ecc65f88db121627044a484d10e6a1aec35e807901e2151c2bb842b149913461f2885b06ba123c1e4442b93822524158873514e21a3435d86bd00f203c40f5854b035e11d4246862302fa233425d84c50fea1c4424d827714d60dd46158a1c81ab001c4f98a7514ee0354089ca6307321c6c46d890b042e0d7c0658b07022503560038a7513e60e6438d88e11766236c4858eb901aa0f941ae83c98196152a06ac00713e629d41cc871b11c22ecc30988db12162f9472a88e3111632fc29b89bf128e03542cf804d0f0a20e442540d593e63ae40968a7714b2150c2a582b10e6a3a7c538868d0d7616542cc851309ce11745d189bf130e1c1c36886d30d9a017c4218e230b0100360038a7513e60e6438d88d9153e23845d98cbf11b6242c4df8987001a071406a835b06ba032c2a58475098a12ec75c827d04e6141c387830f01121e1c41687ab08560de42aa80b1022103560038a7501aa0032089cc1d022507e64f983990e3623845d98cbf11b6242c4df8987128e38bc0fc40d587d20f940e2800713e60e6438d88db121639545838537137e251c06a89db0792298c10b88df06be16140658dd9085315dc2a343c987ca07144f983990e36236c4858e5511c6222c46c8a9f11c22ecc65f8a77137e261c4a382b114e20f244ed83e9038a16fc29b8a77137e261c4a383c514b2262443e8f430c221c44278830f0aee293426284bb0f9209dc36040d5800e27cc1cc871b11b6242c72a8b0711b214dc4df8987128e0354531821711be0d7c2cf8587019a1e143e786031c85035600389f307321c6c46d890b1caa23845d98cbf14ee26fc4c38947056229c406a83c98b0a)) (q (ReplayFast.packedGroup 6 0x14543a6417182e20e2400a801700263c4c4698ec5119e0cf4462839b122a3a841cc8919006e00cc0a88ee3013a3c54488806d00de01c40098017002a3c4c469834507123b14467833d118a0e6c48a8ea114f616744408ea39d461652771c25d086a0e1a0b8c91100da01bc0388013002e005478988d3068a0e2476288cf067a23141cd89151d4229ec4928037006600c42a481611dc624a407f892d0a52034c38c88db11b2238c05e8b8302e23b7478fcbe111013c4e68089291e26252400b8015002616c478dc75111a13c4e39b836d002e00540098ec5119e1d5c7438f1307120e3c4b2891c9e27005c00a8013006e00cc7898f158a962352789c017002a004c76288cf1e0a236c5a4836d0e6e1d5c74385291e2614fc39a84830d1a39f47214f1381a6033c786c91d122a0ec44b24f0b8846201439e4f0985921a12783c017002a004c2d88d0111a93c1600b801500263b1438e88ce9dff085c6174efd83b2074c1f14efb9cea24b277cccf709893bbe301860515513abe10b8eaf06bd3b8e01980311dc53bb6389853e9dd715e4770c3bf0e553b7e65f871092eb25d41ae4ed991de1cc276bcee106bd30ee29180d9187630fa767c74f11a13b261de82a69d8f1d4c0df4ec59a0224a40098015002e1d542d888d09d571bc46e24ea38a261662750c033006207a408c815c9d330cfc4464e87802a004c20583ff069d308e10c8c229d071ad435980789cf3091c304837902161d82363c07500e61b1a40ec81d098539ce252804d17ee3a1c2614e6f894e12a454444118822104c03c471590321c52733c5c91ba5396608489da9ca3228c31c4e4b8bfe31bc123889515ea2a7c31c837906ea39260e0882a9c871c1c715cb2d0e35389e118862c9c472c1c45f4e19900e0d6a4abc9570c3537ce1f886ad8d5a1cc2591c60510bd2a5e35085ff0daa2c8c54b4da5808236926f3c7fd06612c8e36a86a116463376648873a9647129424d86d50b7e2c8c1b889a3118222645bf8cdd133e1c644db8de18aea15a2591c6d50d421c1c02086d50bfe1a8446088bf117a22643f18b3715e2186c59187310e7a0b8424081a31bc236965588da49bc31b54350830b06022e5c45087089b9f2a7c3e7837706ea182408081051515369e0e781249b4b141c0e28a849ad70ddc18583789ac714b424e855a9a5309841d582a69a4703341ae4aad8c0e2ab2689c01b003a0112679c56f0a2e2c7a663c4750a85330605084c4997337ec79584f11d6614fa615c0bf01ed2b4e06c8bd515a60d725edc1f305aa0aea5d6c6db09422eb25e8c1f504392eae2918cc70ab1226e015802911362cac770891295ff1a8438848f58e36148c57f4823904623d25d2c7df1b512e76236849296fb2a145aeceb70f9d2c16238851109692be610b8cb895571cec61e86d514c926261f3835c800b30140028c3c92af2b1c3e64955883e254636e873c90cf1aec433494b9d22085c4d5478b917e1c1a0b8c52501a605c43c54931808200f42ad48f78c0e217a46fc3e91d911f2670a8e3d06be2aac5ef427f894a09e631b82758e26155a0dfc10f0aaa0034504899312b6246c4ee82790b7e17442e785cb13f609fc0df88a700be1f1c42188ef11e223a43f18c5919ee32fc59b873d0d961b3c36a8a03140238e44e28f211e3e15e44fa85690ada12c425980ff0236045c1be8f1d118a09d41638d290e2106fe36e832d037d09fe2e589fb0b9e17442df899312b6246c20e841f0e7227d44538ec7138a01343e388ef11e233dc65f8e6b09861c1c23a849b0d1a1a842b489ff0e4618aa13cc555001a043c50489dd00a61f2439f88fd11f623fc480880719ee1f8c40f8cbf11161ccc13c870f0e0e246c4c986a70d4223dc4e289ff1e8e17f43c28ab10b621cbc41c8ed113f2212c0d9857b04fe349c4aa42798e7e23ec3f187331202222c47e886d19ee31644c9895b12361b2c36e86d50db6280446f8917138a0efc4e285791326256c2fe85b70b62077465589f9175606d44fa854306ee0df423a82790989245e2da85fd0b6e31c246fc99312b6246c4fd8f470b6a17f45ef85b103ba229c4fc81b103c206d44e2855d077e15ec24d81630c9e031c1c1812a8f93003450489dd0aaa043c029899312b6246c48e8417083a27d41d387c90e7623f447d88ff120233dc3f18cbf11161ccc38386a70d42237c4fd88f7138a15e408e8bab02c207ac1a48eed01f923de0268e6b0986117c2db85b111cb121c41c878491bf10847a38dfb15623c640268ed08f93003450489dd0aaa1b6c4c9895b12361f2447888f3197e222c7a385b51bf620fe354882d865e1c423e4c41f0842256c4c986db114e246c3e3c7330ec91e462db8dfa8ecb16dc2da8bde8e670fb4360c6a90e611af61f687308aab00345038755021d06fe660873c821f0034504810f140a27e44ee871911b22cdc54f88e1159e2ecc46d881f1326256c48d83c5037e16fc2e285d10b9e172c4fe89fb0aaa271435e873d0e661b546ee8a01023a1b0425985728e671b3c50189c513f6264c4ad891b078a2cec500859309c21b044fa83771be202dc79a46c1932a24741d28e99086e3c9a35ec5bf132a24741e28417083a1ce44fa83a5023a3a642b983871402126c5d24555825a01342c188f7098506fe38c88e31116236459b88e10fd232fc2d7873f0e76) (ReplayFast.packedGroup 6 0x12438c88e1197e3d4c2a586230c96224c7aac6cd0e0d3d4e0098f410d763d4c04a86b109ce21e44338091034e16643a885f69ea7004c7a086b1119621e44338047008a01242b980250e32238456787f51126192c311854b0a86004c02280490ae61c5c7a8c0f10b013d3e2ea873a9e9b18047a2c0270e313d0e0098f429e833d0439a4f2389ee1392175c2eb1e453d0e2ba8dc09e83004c205844908a20ffc4b84f398352061a79bc6cb0c9d262647e8b7f13113cd617482cc9e4f004c7934f33871e0c12675c3af19d53ca6377864e9e431d447904f278d961b544b088929e4323347908f258eaa233a790c7191e420cf44694f218026011c02488d9166e0cfc4468a8f0d961b5432788929e3f0f5478ac1f704a53c362ad85070ab13c26122879b0c713c1610a820d15493bee21c8eed87460e1a762c6f31e113abe2528ea18a5617042ab4e998bce15b2260c04d09813a1e39b81be9cfb17745d0493990da3ad2135c26b064624e2621c52b188534a636f873c9a0311e4301861e997308f41534c438baa1562260c49f098130ce2ea873e981314ac2e08558978f19546944b798b262d8628d868296b31bd42f4874c837306dc0dc873e962f22843874a7b8a52217a4b2c4831dda2f5a4a4c1091ce924f63ea821c92730c6c342493586b2094a496c10d06ed24a62ee84a10aad2496367873c923b180c3b0491982ca072409549158caa1caa488c5c1187d243e06c8eae920f050c60483788fa7129469a47ab84d2193a3c1c42506ee070c39f46c18d561e0a2b8c3f10d81118621283f5820a0dda0cccc430ab506461fb8769105105c623084ce813b20641bc4071821a1562037c76910520fd2036c4b70ae500de2f58592806b2b3c58b40318e36009e3e788d8802f091c1c98b610e35005618c833a802700dc65c88d9166e004c00b80150062234c1a28925067a231476288cf121e241c0138399123200d478a894901ae01b436a86db12720984327849b1e6d01b60138f15129232e446c8b3716b201b201ac037122a009c1c48013002e005401888d31d420cf44628ec5119e0e6448c8d01125232e446c8b830d9601b42df851b006a3b8c04e406d922201b403780710026005c00a803111a60d1401b891507123a8453d8ec5119e24b43a8859512923554440403581fe047477d40279e5200dc48a8d01125232e446c8b37002e00540098ec5119e00c4469833d068a2494488806f00da01c439b81bf07523a8453d80271aaa3c7c39d40278026005c00a803111a60d144928cb911b22cdc06b8955067a231439b81bf11b6242c58386cb0daa1b6c49c8027172a00d449a40379a0224a465c88d9166e236c4858017002a004c76288cf0062234c19e88c5068a2494496839b01b20d741f287350ea2252401b80d7884215c201bc013002e005401888d3068a249465c88d9166e255434688db12162c1c76288cf067a23144968e430db6009c73e4031802e00540098f211e0a236454f8f2706ee24b479280ff01ae00942b98751129205c40da849b006e0dd459b88e117662c843e9803082e33c8478288d9153e3c9c1bb88e311162cdc0c88b21186605c20c8c12d1e4a005c00a80131d8a3c8478288d9153e3c9c1bb80ff01ae00942b68d010b0505c67908f0511b22a7c793837701ae238465f8171121e241c0888df10f561e1c019cd7b0e1d00c648a890f120e00cc01881dd1956057412183bb1231035e7908f0511b23c9c78a8b79129100de0d1892d06da005400b80131d0e3c8478288e3170a236c48580371a0224a406b835d123a25941d783b1111e2f1c45c40d781b6035c78640379e423c1479388db103e242c0cc8191002e0054009835d123a0f4474c4035925a005c00a8013006e00d431886530d62224c366893c9e4f3c9c794cf151291009e4878907150a229c0134f27802e00540098423083a1094446833f1e522312013c171121e241c0138f271d6e1a9435187cf17be3acc06d8f3184220d7a794c92d06da3a1c7908f0511b22cdc46d8b07121e241c680873512521a347948f27150a3cbe36d85cf0e753ca649687350d1a3c8478288e1197e39f43834f2782e2241c0138f269e4b24b41b68015002e004c74385bf1e423c1446c8b371e2a252461e88cb11b62c1c0b8890f120e009c68089290e6a0ac434689351e4a108c20e8425111a0cfc462873b0db62a14793ceb70f9e18741088eb29e4b16fc7908f0511b22cdc78a873f12913c8e1eb82cc9e430db44968017002a004c76288cf07120e3c48e8e8712c93c563a8892d802e0054009892c9e271b2c1934bad8bba2eb2783c25f066e0c9a65cc015002e004c76289898e32233a0b8c017002a004c0b8892d9e0e23420b8c7510026005c00a8f1311a63b1446781710e42236459b88db12162d2419e88c5068a2494005890f120e009c4a48007125a224c59d86d50e76173c680892901a638f44c48cb8925b004c00b80151e26234c1d18ec5119e05c439088e1197e0d140378031006a098415382a10ca60ca419b8935059a1c44387868d0d1e1b2c34288ca87070fac6834171922201b403780710026005c00a8f1311a60d141c48ec5119e0cf4462839b122a3a8453d8399123200cc01880350e3223645c1817102ba03fc08e8383070224b4150852f0ab20cdc2df85c10b96027444089490b36))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3a649c0ab014e0234034806b1ec615d46888493004611b42b78c9319521cac11d86551f7f09b41504fbd8b962b146258dd29f7712341e54fb981960d740798994930312344c04fb7894a34ea6f7cdef070d3ed63158631053619726bfc6dd1afd3b062858ec096eb2e0c59b8b7496a311d45a84fb38b2a0cfc6744fb184120a0a7d7c4e318193eb60648ce91f570d2c43c4fa98a161c1a7d3c4e30b253a06166868a96bb148c5c18559166e253404f890d0e761cfc36e86db03822a1475b8b5d02063a0253ec65314f93e9632786470526197a7d1c68f18612b4e1cd8ad29f4304140f081449f3f112439a4f9d8e322b5430f4b3196621fd27cdc45105413e6634b861c9f2f02ac05480a7011a0e240ae8115133209b41c9838f132233ac4ca4f91824215ca7c4c71913713c0678089a49e7f039c2c04f01811a022c04785e5194316844d44c51952e302a623c1850b31302e3aa89bc980f120c3838e230c351f2e06581468a9b0814134436f8152029c0458f8a82bf02ac053826107520aa2040cf871362301c07f808106de194c4c88c470e42238c42e815f0b9600220afc081180e03fc7c389b106de194c4c88c470e4223845d98ca10152029c046808b011e1f2c065815f131a302c78e80d913423ae42a647cb8102301c07f8f8713620dbc3298991188e1c8446c85cb0102301c07f8f8713620dbc3298991188e1c8446d890b1942184c4a6808d011624340478b37187a31446058f1d1e7e1d843e5852f0f9d314660380ff1f0e26c4040836f0ca626446288c478152029c6234c519f0e26c4040836f0a8a2cdc65086531322301c4a6809f0e4223843f48c51020e013465886dd065a1d04185828498a3266407f80a9014e31444c64ca19f0e26c4040836f0ca6264460380ff129a02a4053809f121a0424086810b07262634390816302be236c46c80cb12162cdc5c18ca10b9600242a28ccd151132861c98ca0999b108c36e874099430234045808f07623cfc78e4545966e2d921b7cc0701fe02a4053808d0116023c4d685cb0e32236c46c890b166e1cfc2a2836f021226340b1815f07620eec0658ca11e3915166038f890aa614b42978713135a1c6446c8b370b96236c5838b49170633344d0873f0e760c3c0e0890b011a022c0478999067a3c7436d894d013e24345428cb10eba1ea41088f010c3e0e6c23a8f31019615127c4cf87136226b438c88d9166e172c46d8c0717061cfc39d830f0d960704485894d013e0234045890d011e24a42ab8a851962126c24e8b5d13320cf43278f1d04c22c8c4c887610732085c058835e96bb2534486810b16b9333607f80a9014e148c241853f199a032c4ca815f131a042460540819f0e26c460380ff1f121c7446c8b3711c22ecc46d8b490a9e023c04089ad0b963e444d0873b0d96191c7cac4b51f2711b42a14f9181fe02a40538523090614fc065815f131a04c426240819f0e26c460380ff1f121c7446c8b371706172c39d86cb1f2202044d04f919db6153c04784b50c8d3e3e23a862a999b02a405385230a7e032c06c8ccc9f1b08f43254f898152029c7c44f8b82ca058c05f812a980f3e2c7c389b10b962a742ae849b0e32301c6674f8b9f163e342a189a09f1b148c7c64f8b9f163e362e58a9d0ab13e2e2e58f8713621c644718b8511b22cdc7c58523134212343118653199e30f436589b50d0a151c4c880cb1f1a26341ce804d02853e3639b80f301ce06fc43c82cb13393e2e03589ad0b961c6466788db11b21b2c5838b830ab239d438989a10d9e26d42a184750926318c5404c4787120e746234f898712058c5ec898c9f0f172c63f4f858b2626a27c1c0f30a8d3e0612d82a49eff1c6c4708acf172d3df6144845a9ef7194c3644f79881e2a527bbc68f0ce1184654086109eeb282c5178cf514513dce01080f89177017c45d4f7186960d344694951860225427b7c655167d09e657a8b8304f13db61fe817f035d3dae192844701321c0a7b4c68f17ad3d9e2f38f65830216527b1c5750a8538fe2988e3e984f097c32446ab8d56309a7b0c9990036006400e88d29ebf0d041a18f429ebb0d0c1a08961067a0cfc6e284f908de11c4327826919761b22017c02f005a18827adc61706b53d5e38d8ad518092c6e20e8a8f06ea1b2c58d4f55931a006c00e801911713d4e3668a0295872b0c52244118dde191a009c0130821344e0098d1290cf004c4334e8380263a0a781c0131e053a5e0098e9689df004c27740938026024a6cec0131b3902460098090808b004c0224971802625c204ac0130129011e00980469b83004c6e04049802601224b0c01312c1216e009885a95b7004c56d4079802601e254ac01315292aee0098aba9e4b11c423680210116023c25885f30b3233a41ec83dd1e4a3d063a889bc9e4b0cfc05580a900ce16c44d0854b0a8603dc725c15b08b533961c58e4a88ab3c940098f4119ca3d642a5804700923d4c325889311221a34021871911b62c1c57882091eaa03d44628c6f111e0a9422a82a69eab004c02380491ea6192c449871911c232fc7a0868d10f22a547aa88ca9ea73d4c3918f569eb313ec2494f578026233c6728f410d1a011c024871911c232fc32c8cdb0c9d3d4e7a0854309f6124c672cf531e492fce30384a517e633927a9c0131e821ac4465868d008e) (q (ReplayFast.packedGroup 6 0x23c2df85cb0b8a26944d485950b26061c0908fc10ae5134607089b9021e0e8446d808f011a022c13d8f1d085a17fc42f88d9166e3cbc040898d12160e6c5f280d7153e207c4a6809f083a36a4547837706ea171440286df17c62a142318b5b0fe23e745c08bdb07a910b607089b90742236459b810f1e5e02044c688db1216023c046808b04f63c741cd8be501ae09bc54f881f129a027c4d8842d133210746d48a8f06ee0dd42e28805150a32c45ad835917023c7a216c0e113720e8446c8b37021e3cbc06b808f011a022c13d8f1d010226341cd88db12162c1c309894d013e01a448683a30ee6082411d835f1a0207bc4aa80cd1511043e4ce810f01c23142087c26f011e0234045827b1e3a03844dc8081131a0e6c1d088d9153e238465f88db12160ffc06d899908c210b406580d9019a268460d80fd09a21c24087853d84320b741ad44d18742236454f808f011a022c13d8f1d01c226e4040898d0736118446d8b07129a027c4868805150a152c75b8904885b0e8446c8a9f011e0234045827b1e3a03844dc8081131a0e6c23088e1197e236c485835f0432306c07e8711021f253404f8d7b180103f636d8e4281b702ac05483a3085a116a040c08f011a022c13d8f1d010213444d0812d0742238c44588d9153e2cdc46d890b160e03844dc894d013e243407e8999071e1f7408783bb1322085c1af80db01a614f442f8eb70f4e1f0c08881e51ad62e3c542410f81c226e4047808d011609ec78e838f0742236454f88db121602ac05480a7189e082410b8991054208f41ba8379082e03fc22d8d7902b903f626889a504f6038439b8613015602a4053806900ce0e9408e815d068a03f44ce801f021e08ec3b98659055513464d085230b960e8446c88db1692023c046808b04f63c745ae885e81030e8446c88e1159e023c046808b04f63c7407089b90c2602ac0538069010215dc4d285cb09a20e241c78399133226443cf875b03de181411d8773054226c411e87b48f3f2e0c034852f17a626c43b9820104751d6e07089b9011e0234045827b1e3a13441cc8389010215dc4d285cb074223645c18009025a2cdc4708bb3129a2434554875d0ef2013c78c879f137a2e4c4a680ab0152027c20b8f2b0eb6116a3cfc3a111b61f8c047808d011609ec78e809f121a37cc3b244d1874223640408577134a172c5c180090a6e04b43cf8c531332172c1d088d91706236c485808f011a022c13d8f1d0e6e184c05580a909a2320c4c8800d042e26741ad842d17f91346047808d01163c744a68069121a082411d835b06be07bc0cf84d0990703844dc80ab014e1dcc15089b1047a3dfa629c79f0742236454f88db1216023c046808b04f63c7407089b9015602a40538c4f0412085c4c882a1047a0dd41bc841701fe116c0ae83e51f71313e05580a9014e3ccc1af83e50196116c653815c8f3f02042bb89a50b9603844dc83a111b22e0c0048537025a238c4458a9f11b6242c047808d011609ec78e894d121a0eec1d289911332085c799835f033e3bd406f879d0f3e2aa411f8375084a3b42040c3a111b22a7c46d890b011e0234045827b1e3a03844dc80a9014e02044d28c53189e266464183bb1322085c644cef106bd320e05580a9014e058c0b280ff1f7232241bb46ad87da1ab213dc0e104f6314639b8756920b11d430d43a181c23e2213dc40b0e6a03844dc827b134202a420580ab120a116c1c483a113320ebc4c88c51131a320c10a871d11b22a7c59b894d013e243419f8461133a2a3c4aa86db1d11320e34680e1137209ec4d080a9081602ac482845b07121c7446d8b071cfd241639b890498a3102c39b80ab01520ec422d8905811a022c19e8cd684f7102c39b80ab01520234045827b07620cfc22d833d088d09ee205873704f611d4628427b81c226e439b871911b2236c583827b0816306c30d86210bfe08244d8890518a302ac054808d0116152c19e833f06ca2cf6223845a920b2a7c59b840b0a820dac1c483a1067e30344cc899d08da2c6a1b7c8db0bfe2c1c30d427b8c2603844dc8081134a150c035849308da022c2b7833d0a3d038660f89a10c26019c0358c5101c224142a3875504f626f407b86a1167a153c047808d01163c7439b83bf0e560dbc32a800d19052cf6047808d01163c740358613120a02a40538067134a34447b180cb01ee11d40968c531882324c4c882171cc60e2c59e427b98a21d544de86a100d6184c60f89a101c20ecc642872b131a19544c8804d1f8e26946888f63019611d42498e6b0962211c4278cf70ade2c1c3db88c101fe1884388827b02853f1e4c683b30eaa26f44a680ab0152027c48685cb10261b6c36e8fc708b6105c5c988fb11fe24043f18cbf11161cc438882dd122d3f1e3aa89bd07ca0fe4398833d133a23a44cc8b371b51038660f89a10aea26946288737011a022c04787550e4626f435088130b42038436589a90c8e3f1c25a4905804224127e9c02101ed314662889b09fa3315c3a04c1f8eaa307a7e7c08d0116023c2df85c51352165427182ca9f9b17fc31c4fcb8b8a1cea7e4c6a517bd3f1e033802109c6164c345859907c236da7e2c0ab014e01a415282a9076e08ea7e1c2ab055207f411d42cb8116019c7e1801f0596061a7e1c08d00d221e40c282cc9f8311c425b4ca98dba) (ReplayFast.packedGroup 6 0x2af668880bf15d9253e2bd83c10e551e9e4a6809f0dd61ba454244d185c20b7414040e181c226e426889b11322253c4cc83930e36236454f88e1159e236c3f18247011a022c04787310b4226a41ba84170f4e26d4303875911ee18e431d89c112ba1b2c780874c8f4f1e9c00689ad00d20d341a5833f10f208d4246865d0c5d253e046808b011e0d1419e899d1e3a24761cc838289a300344d6872d00d201ac268891d07960d1c670833d091a166411a84e30d8a18c248ec08d0116023c65044d181c226e44cc89910726134445bc6cb1c851346046854d01c226e44c8899907261c6c46c8a9f11c22ecc65f864f0936134438884c304ee1af61bc81c106e9134607089b9132226641c9871b11b61f8c39888d9153e238465f86bd0e0e20144c880e1137226641c9871b11c232fc04f85b7129a243438386cb0b6a2ac426889c10116023404785a113522a1436889b50eb61e9e4ce8ce907d616647d789948eb70234219834d069615343a688791e4a3ca235ec7330ae2267419f899489a303843968c5081c3264435e875b1362038424d84d08f3f257461f44d1801a26b432886470d961d4c26889c081c3264435e875b136200344d686510aea03844c6804d011a023c2618cf711821c1c3658e030c9212d4011848d04d20cf470b475b8aea2694070898d009a129455e875a813b027445546bd801a26b44c886bd16de26c4070898d009a1d6c67b8e6b098611d42528f6313491d6e4608cfb0e0d1af63928753011a0e9c4c889c109a21b2c36a89b10a9a1922268c0e1131a1c1c40988c1134a33dc75c8f6281c3023c046808b190a3c742bd812d001a26b405480a70ea60efc4e0816301fe1cac32889b10daa1c1c40988c1188231641c58c96801b00344e0875301c110062388dc4879307fc11b43a188021cd2070c00d13821d444dc80e1131a00344e08613129a027c046808b011e26f435083a11e3a0f241c483bb074a26444cc89791dfe33942a68601136226d4377897c879326f4350800d138202ac05483c90866116c1f28aef1f110f26047808d01160e8478e89bd0d4226e400689c1015602a40348067133a10541f5845b0e6210e44778ac113310e864de86a1137203844c6800d13820234045808f07621c6446d87e30e6216841f289a919363eca070c0e1158e238400689c10e32327213dc4a91ccd038600689c10ea603844d885ff0eb626f4350861b08ea04b4046808b011e16c42d089a11352150c2a5858100ce17947d9810f818603da070c00d1382327400689c10ea2184c38b83c90cbe02ac053806901c2266413083a081c303844da86130e2e0f2432f826f137a1a8400689c1021e1c747ab8e4311c212043698cbf04f61c42070c6130e2e0f2432f89bd0d4204b400689c109a22664087871d11c232fc721871106060382268c6ef0116098421c8efb0c9e1d340638567024d038633086a101c218cc00689c1021e1c7447088d911c62ecc54f8b851116134426185091f421e9a268c9c1021e1984319879f06f10f264de86a10c2601a403586c9001a27040478bd90e42238465f8bb30e0e1c4436583030c8e126c26184bb009a120413d88b7136909ee04f890d01020b6c2db8aae81c308f400689c10792192413d8999021e18cc30984d1118203844dc865f0e3609bc46d8b070d7a26d434780811c861c443da82db061a241612987d911771fec19846bd847a00344e083c90c9e023c03586bd0d1a22de341868508e212d427285e50596165235ec00d1382198411e83c90c9e126c13d8999021e03844dc871b11c22ecc25d848108f223645c188db12162c1c30986490cbe09bc26888c10c66253404f890d1c861c4418686bd03c2078c3d38e67134a12c43da82530fb62ac43ae82dd015e348c43c834113291ed630281f10c391e9e4a6809f0ee51af6006863304f626642688887118203844dc823d13820f24327849b021e1c6c4708bb309861984721830d0f3e12ec24088e3170a23bc04f890d0bfa05042df8fa903421d343768751086622dc4de899d0d7a2ac23cfc94d013e041409985fd1f521dce45d86ec8eb700345ee44d1847a00344e083c90c9e126c324827b1332043c67b8b7f09861c6c0268c7713710f2600689c104f62664087823d0c26023c36586ef136a18043478707118222645bf83c91ed21c6c4c889a113721954649864b1f8a008c25a43c9809a180444c87b119ee2dfc7b48e6b0e36268423a89b91ec6269408483c9028509ee00689c1193a08f400689c1025a02340458067011e09ec268833d07960d141a48f1d133a03dc487875b134220242a3854b158e3084236864e8eb700344e0894f1e81134611e86130156029c034899107430cf41a3823b17fd09ee1cd8c80821f0e5464e40e1801a30d2040c6011f4500361d088db1216023c046808b04f63c7407089b9010226341cd810f1322085c00687131dfe0d6c1f28c1b0d4226f2006c90d013e03844dc808f011a022c13d8f1d010226341cd83a111b61f8c00689bd1be616dc583810f13221b043c28b23042e242c4a6835f10be033448e400d81c226e4047808d011609ec78e8737021e00344ce8991042e02044c6839b0742236c4858b0707fe0d7c63080cb13421cd4732854a885b0ffc39a410f8742236459b810f078a10b426889990c66319c046808b00ce))) (q (q (ReplayFast.packedGroup 6 0x270416589bd1382057c39a83ff133a2a3c2aa89990e76029c27942cb8d1a04544da87190d9e2fba04fc9b906ca036c346810f08ea023c0358691136a1c644708bb30976126c04f86cb0d0a1a0c54084e5059610444d884a516d62692208c00d135a0234034864f0c8e0f2c75286530eb5027e087847501b61a444da871911c22ecc25d84c5159e32fc46d890b0d521a9c04f890d0e5e16dc3b2878915621c3c3eb88010ef6104419883991c51104624d800d135a0cb417f8991009e0e6c4a689b10ca610424a6c00d129a243424f86390c1608745548bdd819a0d7a1b2c9b901b6253404f890d13821c6447088d916fe32fc59b85b70d4e1aa4797836517be17444538951195126865cf859289e7023404789c10e0a1a147e78682821f043c00689ad00d201ac315868d022a26d436284f317ba26e24c6c6070d9a0234045808f13821c1c45f88bd101e2cdc3388c3d098e16fc2e28f8489e701a4035800d135a043c5ff862a85371b3464687f4821f00344d6829b134a043c4dc86570ca226444d884a509e62634318822b183e2f8c2ab852313420d9c2a54be3811a01a44378b83159e2f8c5fe4c1f811a022c04785bf0b823ecc4d44bff822a1d5436244f3821e26e414d89a5001a26b432b89910ca226c427989c100d201ac5ff8631022a1d3c3624bff801a26b432b8c4c97fb129442284c3117a1fd44da86850d963cec38744f3894a027c48685cb0daa09e444188bd108a3d1c2fe870f0e0e130c25d832f09e6013413b8ab10c7a3b4456781b711fe1d025f1c33f05992f7655a8bed17b9045600689ad0d1a1ac408a4bcf8b9615744208b9296bb007c07b498d8d1a036c60548b78db23a2214dc10f13723d8c60f89a0821f2ed4087411581b626f2087c11511fa1a3408789bd0d2226d435486a711fa043c4de800d135a02ac054808d00d218c43d389c1116e1a140ff82cd08660f5c19f845b0536239a45bc00d135a18c41048717015602a4046808b00d2019c04786ef0cba3ed41188f1d0e8e116c1f284151e660d144cc47a7811a022c04783650b7e17144d485930b2a138c7d6436591fa3cbc443894d013e24342db85fd0e762ac40dc8f48821f00344d6808d011e1cb43a8815f0562043c20583ff0e0a2674329855482bf1d444e0808d0116019c047806b136a30f42e285bf135216542c9873509ce0ffc0108186822b230406d8707137a1b2c08789b50d9e2f72087c00d135a023403486b10d0a0ac431881ff07fe0b32053c00d135a02ac05386531799036e06d8c1681c303641c6835c81b700344d680db1372043c070815f0a96023432b80ab014e3eec08a826d054b0ef41544115801a26b405580a7044e0814152410f81b626e40708365022a019c0874365801a26b412cc657129d045600689ad0cae02ac0538b5c81b7019c45b8115021e096408a898d011e023404588b71e3a057c4d88bd511b60e6c3f185b711b22a7c59b80e1015602a404f890d0e622bbc2da83e507e22674558845b01b6105c219899906ee270408287a70e79096607083a3022a057c047808d011622dc78e85a11352152c38b85470b022c7c1b28259024a2ca45f189c095c7173c5d04259811602340478115131a22dc78e8bd511b61f8c577834d1339045607083bb001a26b41b280e104b2089c43c815f01ce3e5c104808f011a022c45b8f1d0152029c0ae81150e3a266446d88d912162a7c6274259811e023404588b71e3a0d940af89b101c2253405580a7013e2b8c06580e710f20eec150823d04b226641c78e430e3a236c46c890b153e0d741bc837507d63922571c0e10776057c4d880a9014e05942bb89a50e3212944708bb31583307425d48b7981a0d960af80e1001a26b405580a7011a019c0108023091a22dc2a1854b0aee03dc118833d06ca3efa55ec0f30b0122de00689ad134a057c4d8808d0116023c25c871911c22b3c3fa89b511f232820afc0e1001a26b445b8021091a32ec55e8ac11372023c046808b001a26b465d8f1d0ca618bc10485430a961604065815f15c62662560c0670a86152c2bb80f6957b3d8c56048b7979e038400689ad0ca61cb4046808b00d2023c0358abd04c226645fe84b50c8e1bbc3628e271e3a32741c788b697fb03845e78abd04c226645ec8879001a26b43298bff1372321c5fe88b70c8d2ffe0618d1097fb03845e78abd093609844cc8bd910f2321c38e88e1176612ec23a8be78186152a55ecbd910f200344d686530e5a02ac0538069011e01ac15486490c960e24377849b096a1b143158475157a26e46718720957b1d1455e4bd9801a26b432980ab014e089c7c04bcf9382038400689ad0ca60234045808f17b23c745f1802100462f9c4ce834f15de2f3c0af88ef137226345bf8bd497cf00344d689c1011e023404580e117b23c745f1848d00422f9c1ec83dd01c202ac054806708b6152c1dd80f697cf00344d689c1011e023404580e117b23c745f1848d0042019c2d085430a9626a407b85950aee32525f1c3cb1f5a26645f1899d069a3eaa5f1c08d0116023c577841d11d2168459b89a917c21cfa5ecc00d135a30342468cba96bb08c45f34aef87d61cc2571c38f16a92b0600689ad011e2b042a5848d10f212d45714ac1801a26b40338ac10af6150465d80f6958300344d6865300ce2dbc59f83c101ed) (ReplayFast.packedGroup 6 0x260c4dd8a6913e2286c5c68a06a00729dc2e58a4aa0033ff454b8fff8b96290a7fec5cb14893fee4df898713e6298c5358a09133228727fcc4a5148d3fde53b8a4b14de29a47facc510fe936fe6df89d49a13342452e860714b53fce2d88a3a9fe3172c5244fef86720be27f6c6cf10253fae537808114c13fa657c89e29fcf290c6028a469fcb281c7f1c5b113f1397e19f8e9e9b9f373c3e784231cbd3f86545837482572a5c44840c5839e03140954fdf8eba3f7201ac0351f993f7620c841b15093f6e11883af06d53f661f58a2e9e83006c7a04fd78d4230c23cfc86b10221e7a7eacea3173e16627e8c54b01963c425c8c22517213f3e1a0834300913f1e12d8f689f8b191c327865304d1047e08f85729f83194c1138aea9f7f0d0c1a08f789f7708c43298aea96a332fc5d9870716a212ea7dcc5771f053ed6116836a9f6715a42b684b3023626e27d7c77b009d3eb60798cfa9bf3194c324416b82d637e2190c32104d13eae2f785ed01153e8e1a4834708a93e861a480909df7368c4ec426584ca17bc2f68745013e0d2413383471ef2193a132c34904ca1d3477d83471f333de42b94265888611143a382651e0a027c04a8f81070a193a411c3eb15de208c1e84f97823a0e941c34f8987d635426d8c11d1c660ea46d8825d84ba0e1a0a7c54b029e150a7c2c3a91efd3e0600e84ad1de13dfe222811982320e1a7bcc4b100913bee0918efa9eef26743254f698ca6192a79ac4b3086e10d479a4f53809a212a7a4c4b10c9d3d0600c801d11993cee23a8c049e6b006c7824f258de61bc44dc4f1f8faa1e12787c6450ae53c262718c809e0b12c4259801900910996132801b0df22b7a780c01d0032006c0124db384ce36cc2b94eff8dea1d325c3c39d009a1c845c38142963b0e740268b1c9df71be437d89b89de336c42b94ee3943e3b461a28a0c9d730d0c1a088cc8823318420885b10b6616bc10c81909d5b148c68141998a46066438c44078812101c03c4ea59a223d8c0d684fb00f13a5e2ca859302fe3a0e26d80788edf1b7c3b787589c0b1924702864a9cdf1d5452542c7858e006a732c60700610ff61fe83fb00f1392639a8e37880a38a620180789c4b207c6934dd587be314a006c00d1ef1004e006801290cf00344334dc7801a3a0a6d9c00d1d2d006e006801a8033003400c401d801a00726d8c00d1ba9216e006885a95d300345744adb801a2b6a028c00d00a12b760068adc80f3003403c4a95801a2a5255dc00d1575369e29180309af3149c2948a8a9547091c5514d1384322bc4172835a9a1f00340458019003a006c024864c99f715dc2a44ce98c023e62672c2f304752db6006801d16d9338600685e90bd6343a66bc4fb0a95334654f837899570bdc17a836a995303bc1d88d9a994f003454a86849943003403c84d70b253276006801d1e1d326e28a8592992f1c6450c4c95817e0492649c4a309852e361c582470bfe085c30f8895113e2bd454f8775101a3f3431d837506f23c24140835b06be14240e082dd033e229c5c64c878c96191c642c32304d1320e7e88b9699031a24341831f059931de006801b003200744464c53863a0b32628cacf11fe1b543b64c4f8e2631362e58cb6988312943fa8cd10ab930ee288847109c930d632a864898470d341a588c49843025c04d84b5024f00840934c1f8df61d3260cc6d51aa927060e789c0982f0764606c1d10b29302e4ff8a97140d2ffe1ca89f4975f148c5d74bfd890212ea5f1c49b1e512f6620e837c9723096c1534b6b85ba1c3259ec6011b612a06512821713c127060628186937b120c25d49b9801a006468949b58bfe186a4d8cf53140126b624b859281ab148c252848301aa2f4a4d2c00d0036007400c88d0933b0c8c045c00d011526663508ce4932b0d443d3499184de3a1a487c397121d001e1a88006931b1944756494d8cc236ca486c38d158921e634d8c228dff00340d380788dfb1bf404d86fe8f4f09bc0df475b805a3c122aac0411cdd13ce1a881be800f1cdc00344ef807e389220ac3991dfd10461c68c3a8797028c6554365926e38da175c6011eed0b6628d8dc68597181c60c41ff8c023da20afc3a31dc5016e16c805a822b0c6c752410f8a223f0206dc20705d502ae0ff8f34815303146d340a7801a006c00c801d1125027e0068019003a006c4b0408f93de0984533408d801a2e42045c01b09dd01ae11a863080d310741ba406787ca3cca006c06900d6027c5ff809f001a26d4605869101b5003608780a7011a01a4047800d0e0a1a141038879069a0b32006c10f014e00344d6809f0ca218b43aa80ab01520234045806900ce30341e58201046a21e41de834d082a2cf2087c0a7001a26b404f810f015602a40468069011e008c23781150eaa26f406d8691136a2a043448705059a0bac328833f07b618b411a83bd08b50456087846d014e027c00689ad011a023c3468115136a1c0c701898d1361029e3a9809f821e00344d6809f132a029c2468c0c814f029c60b89bc814f1d444dc89c1059627044dc809f132a1c6446c8b7f166e029c4de80db0d221a9c35487a71369029e00689ad08160ac40af409f93720d4404f871911b22cdc4de875113820b2c046806902be029c36586d50d0a26c439a83ff133a0b345ec8554814f236459b89bd0ea2)) (q (ReplayFast.packedGroup 6 0x3e9c4c44ad5909200624c4d09315aa1242308c989062e305c8098f9f0032146c3084f9f9b2e0c5c60b866b0b32061c0398c808c2318443414989862e0c94308898895ab01dc6404989864a1a0a18bd005062d247646685bf13121cfa457c0190a26311a24bcac915aa164a18bcf9f2082125c6cb908d115e123418b8651123a111c04d8093096e0d0c83585f91a2215d405f856ea0d719446f0903c923b194421a833d207a15d459e906a862f125c457848d211a41046cb8417123a111c0498343062e16fc84a900b0e7e23ec3f187191f1328ac5368a731f122812805ca7520e21c6a18bc4970c4e22bc2478d97091a4234820891d088e024c04d8b9f062e0c742cb817d210201e248ed041082e0cf4805891d212e41ca48ec4170ca62472839d07f20e641ee5388a6b1662293248ed02b123a06fc38c8a29145a1b3c848491d945e29dc4f98a0920f62472840c44905f122be84684970c4e22bc840865720ee4104223809b173e0ecc2249062a13b29bc50d8a6919ea27c26a9c5b11aa5426e2b985690af202a284ac8db11b21f8c59b873f211f28bc8478a76a10342346cb8417201616fc822873f11fa2dfc38c9054a0df16c4539506386d6407c2cc4f758d222fb24d8ca271eea2782457d08d2082125c6cb88af0ca2195c80589b11fb30cf481e49b1886a178c4d2833d20dd22be8469041092e365c20b90630b7e425c19e909520fe1c644d888d914de22bc53b49b18e32420446c9091166e26c439f8fd8a12b194c81581bf0e32425451650998e06027a84ac8d9166e425284bc5bf086a105c2f1801d003231dc4d28b6d067a23141f59081a1021c62842d08514593aee75d8a08a12b10ac5c99082a12713dc2378490a123236c46c87e3166e1cf4517908f94e23e24504508d892e365c846848f1faa410480f8439092e189c6cb80c9069e101c225836aa11b10ec8464ac3941e2b0c4f2508da082402c2f4801d0032422e4d290898b622352843c3d1145542160038a06a107288400389faa103236c46c87e3166e1cc439f907aa0ff29d45368a4914ce34a42528c57059541f67588912a0f71a445385019a032288461f89c8a08302645cf9040a0ef40cc837d0691fc6001c836c5b1143d41a60df8a2ea0c7365c805c5950b26032456a4497892e40161ee8fd495ab2e7c2378094892f3e7c24b8c171b2e418c56a844720d2305c56a8447013617e43ab906d1a21360e8028a76969f3de42b74ad5a02616fc60b841708ea360c8378ad50af62d3c32a900a969f41345a7873f11fa23fc44c8cbf20ee0cf40df9079950227da83bc6211b6b2fb452e4b4f93b627cc5a78db49b0710d46c18b3ca0eb226462a861b202141ce54d9048a0e328741c78a08a0df305c83685469b0710d42f185750aee007400c8c77134a0cf478e8f5511222db446583eb0736360a59ec5e3003a00646e04ad595aa1cfc47e889916fe2cf2836d01f1fa941ae2b68569137204842568048a0d3026c4d0506788da12d2832ca6f0dbe29a2831c749202719ac2c947ab8caa1eaa4b4c2471559125e4b4849707ba16624b4c497208225a48095061837e287a82fc4a51d59417679c8734a0af298c6028a70a03f030480f50559fe629ca80bcd09208a1cfc47e88991806366480b4c0394c2300c537504f9b321cc2822ca3f203b16c453b4db59b6a29da4b4c495093200844b44d979b2e407460b904ea087226430d4d97a03a410c60b801b063a0c9482a86270d0a415c5cf8fd50b26365c0b381a90e6a1c8c046801b063a0c94011905b04c60d1c1a08685062e105c3a490450bf131060848c40a08b16fc2bb904500a20a841c4905d14e629dc59d8a68a0bb41745338a2b14ea29b450c86910dbe347282ec71911b6236440f8b370e7e28bc5d38a08a0b7158425a50599662292a82ad04720a9415e00f8547203e3f5282ac0970046007c2498075030e3f52826cd99209a2982829c6cf1a392d3e0268b4ea0870d2c8215051887e110400d504f885e006a826c68f14dd412e6948c5719e9412639f873d0daa3ff2823c325063a1a12822d0450e7e23f45bf900f13de2644515504593e629d4504839913e629ac53a8aa31439410e011849100ea13dc6cbcd97208307640e885969b2f007c6cb503fa06606fc5178a25152e289a80fc1a7030d40761a5901f203940f632b903ca03b026404d901ca07b06fc5178a21144e3fd4514503b940227ec5048c51205d40ce0df8a2ca05706fc515501fa03e0d2c04c801f0bd22a4c2c98ea30a2214540b38187034e06a439a84750a8e40ac8168723082e0d048199039949629bc5f98a68a06740cc38c8a6714da40de52490358fea22864508d18a067236c470881f159e40bc5d390319442289c3fa8a28a05f28044fd87f514051dc62528770a05b0814327502b965215dc1a3851ea03f008c80f84d5092140a63038638a04f28e43038a36a04b29cc53789f1143629a4811c6cd2043181c00b501f8696026c04c8a91203b0d1c223501b90b61cd280cca210a46287a80bc61b202b16c451a5013892e1662808ca5d1486296c25282caa01f377438d4b3d8e3229b452f8b3d14e52b5653a8a770e322b546da4ef39de629b2806c2470edd402e7fb90099a1236648028aab11fa226462a90078c36297452187f514b540165388a6b1b6a388c68c4b8d94c2) (ReplayFast.packedGroup 6 0x6fc4f089f714160e2c1ae514396f243542ca80530bf207340eb87d3077e058a8a0d0bd1faa2e7c89fc099203d3d7e3288575207922e63f2848f006e195c3288627227a0ecc1a1833d080e0dac0798eb91ebe0d044468893111e009446988b9094a10741c88fbc991743845bc8c8aa27b1d4c01b513ba17a1c8c2a34c41944e28844e48a0b188228a23f2d0930c4e1f9489cc07519cd44de8998a36a26b43bc52551338b6229a2673c599026a339a898c6d9114d44be24d82caa25b0e6470e512ba102353428c84b6a15729a465e8a4a806f42ac01b87352256123c42d512ba126166409a90e2a253081c34444ef89de18ea893d09d18ae42ba886ca8f221a1cea67accf518ae2a3a892ca6f224716c451c5121811626e41c3511f960239aa88ec6911a39446e3488708a23316fc88bca9b222b36ec61e8a28a16727042ca507f945642cc83f502394ea29c453589f320462872889ca29000e280a888c84d118d443e8368a2ca06342a4671871911c223645678b37151e40c2886c5cb141d442e7f88a74a213073c2b9507ba0f629d274ece9d147d436e86d873aa20f1f7c5475105834a339a881c0f10a8d2de62708b78a2030cd417c50ff808a011c7764b6189c22d8287ec5cb1441435686a901e806f00dc3ab50f981324354868c5e70b293a6e74d8ff9868e0d24446800711893b565328ff9097536462ca85990bd22e7a01bc751006d2cce1e989a1879e06f40ba4771948a30fc4e942df8e1e0b7c383422387a60f4418382ba808705ec03c4037808617ac2ca8181012205ec01b84f700f20c5c85589a105861a0436581cf02ce35840d880990c4e11d43a4865d096e2ca4111833900960be41f28771166624fc4bf89b71456299c5248a19094a131442388450fc6207c13c87c7210e172420c88a6934317ac04c89a0858300640be82c100f1338e50a8a171662283a248c025119e224c14fc719094a338a021c491053e2a4c855848f0c4e0c5c23a858521f217943a29067217e1a0c34290d10b220ab432e90fb008602bc06180191b22151c16083130b0201e41dd818f03d60a840d7804b07ca3b543b8ca7314d21dc45254ed5966624fc4db8a2b1432131442387e3103e3b52599cb330e313b56399873107a60f3c27a841b0ed23b52879d0f3141d010e023809300860d3c166833919d543ee19e8349074625c287cca930b2a1d346b0901f0192267437b865d003626e43a58eed069d0a7e24883171faa407c14f8546a1ef0a4422d429fa03e433467380c90bca17a40d481a50b02419c87b80c521f219741dd815d053e116a87cc74521d143de19e8347074a25c287ac691070543ce65e8a14a1db28dc5e98a30931343b450f449189222a4c4c450f181b22ef2877c5b114612626849898921c2006a248c317219a17a45cf859919ce01d424850ed87d627e210dcf1f043543ae0d08bbca1d3027c1318960a1cf136c80d50e58216155280cd0191415438e0d48ce6a1c31a0c18f8688a1bf0e3c1cd89c6a1bb28945478a12a1b71b5486cca271b522852095c019134a029c00d812b1e81432e04d82cca157432c8558658994700644d280a70036328c44850d7966e2c5286ac0970e0a0b0a7cdc0970e090b0637b82c10d09088e19c8207044608147cd82f8a1a71a8457750ab957219ac24990130d06166403a86f303a642aa868cd61157217ac3a28f290d0a0c6c04f50cf8df6097c32750cd8e9a43142c950cba0263f540e9849300ea339a864ca971425431e85b9012a18b14545cf50c38ab2042450d50c187d60f4a05fc56f017e370285fc2c70d090b0e0bd8181058601e201ac247006942f62c990b50b310b0e1618090a177292c5e98a68a173107450650b79faa151c85ac1d3203d31a659b8c68a167107450c50b1945a107450d50af945a29a45378a1b0dbe2a3a856c217140d0f6e2f485eb07b542ae00c8186a1531b543678a64a13f378484f856ea1230cfc84850a7887e17a400e50a594260e3c4ff50a3858a1a22850c6cf0d22204a84fc5e31371425e1a6834b1b814256054856aa1230d2c11c4b3d80362cf2846ca4b140e286c48689d8a10317942b4507f94ea29b44f78a6720962862839c691142d1f4e0df8a0b13c228bc4fb8a271442272412385cb0fa541ae8418a4ca083146c382500580860a827cfc1bf18ed365e55c86530dde419c632c54d0c9d2a8e1c98aa2982f28f42918a4a87bf02641ef4bbf94da29cc5338f8915ab34cc68c491d944204244e448af94de292c3fa8a688e97101c7ed4749868e3e82343c34306820242308c2610c9d0f7e04d844687b72694670801d0036006446588910d2e2efc6d64317882e365c18b861107be411c343848d182e1d2c3a488af012a2474328870507b51d2e3a4874b07b70f6c342474987ba1652343cad503b2184418b83df208e1d246cb841721261a1c28d801d18ca247256ad0930b250f7e30883170cd616641ef86888e9310cc30846878d0e0f7c2cc46118c223e7c2468d97182e0c5c8238ad505b2006463b84170e92111c466833d1e3a247432b8006923b006448e47499f3e305c18b86111b2e12343a48ad5a08e105c2ca859315aa059c0c384e1111a01cc0d48c530e6a1a1446886cb0e8e111c466833d1e3a2e9c40f88fb0e793e7e18b90471b2e3e7c0ec82d9003a26227cfc3171b2e)))) (q (q (ReplayFast.packedGroup 6 0x459e4f58a01132a289a8b2d0a90e7941d6263880f0ce12a4683a8a90a2c71294525516191ce1a128afc4e308e61a0c28c8ce2a2b716fc66751538b2a164c0bf84d700f1095e12b808aa297131c2c94b6d80322db2657c523195d3dc61a28f70a273105c1f151018ae6431e08d8582a13f043c2b95083803a26e40364abd8a862af42a5507589ba0252831c4dd0039417e53382cb14d9417647788f1113232fc1998db4a08700740c1859aa02f27945228a47141e091c8144fd993c6091c5064f838bfe1e5a76ac6510931360e1a5834d0125308e392845a8dfb0c7c611462782aa116a17cc38f1c390b461fe83e2806f00dc010846f05f20b442c943178af63e0a17cc7350b3204d41ec8f3885a30b443a982f9006e11bc20182d1062e025c37e8627227212625fad04d1b05189e2378627091612441d9840720c5124632b9076878f342483a43178b7e11d43d586fd1fde3f6418b8655208a34248548aab0922443c4a6901711f60f1c4078ae517e90c5e7ec8317067a3b527f7c5e30bce00727ecc6570ca23f6418b46fd891a1bf276ad04d20d2420c7f69112994715d484f47ab8a361c0a37ec723218d0be61688753006e11bc2cc817f026a16fc20182d108ea0be437e8ca3209a1eac32a90451a122aac6c188fd208640523d5cca3209a11d419f90450f56360a70fc5b11419360e5378a3d220229823d5d0150666225459b8c3d22451bf62df8475003a146c2f186fd0cae19546c146fd868a0c5e23680230f56411455588fd08ea3b5489b42f9806e11bc2cc817f026a16fc20182d108da008c18b8475091a0be41a2801d0a36178c3d58d828667387c6d68a0285f311b423a848d091201e417c865506661bf460183e509210be615f865b07b2424417c8319062a193a70fcdad1cc627b2651c62709160ff4651807897eb28d4521905f14b50b4601b846f0b2600dc23780211c3e0b442cc813520b90b4670f803708de0c5c201875708de04d42f4801d0bca008c01085991b6e01cc16881a51e7216fc7f7865f08da008c010848d0cba415438c88d9153e2e0c5fa4fef8e8a452a5fac6fb0c9e08f418a8267069e116c1d883891fde44d42d88a0d17ea272a8a5c33708b60a4c193513b8d1e440630086cf180d387e01b846f0b32387c1ec8734a02327e410b89e2999f333c38c4e298e6a12247144e1f806e11bc201859902fe04d423687570bd2179400e8e1f0cb24036867865e9fdf292c51e8a1b1292276270fc46d08ea189c246848b00f20afc70f86fb07b2193c18a82f89c3f415438c88db224a1f8c32e9039066635441f282f89b5f0fec651c2bf2201308e18d864e98070afc8a582f8880704d45bc90e100390f6e19b8e1e806f00dc1ed840315b12cbe5218a6318a240424a6ca6514e2291c85488c598a21e5a201c03707b6100c73083d90b311246684894d21521cec47e88fb11321f8c8278c0287b7100c1ed80370e6a12441a5849689231d4c1a58e61188e16fc23a88cb11a2233434884911b5e2c1c45f8bec8923311c46686510cae224c4478345201a234a201c3db006e0d2c2018ac90b263a5c0498095058a1a143a987050ca219aa201c3db0ea600dc8ad803706960f6c3288b791916424c1a68f43012217e21edc40307b644ec01b831708ea0d2c46285e5069a1242462c5bf069a308c46788cd22ba454a201c8c507b600dc89d831708ea2b242c98595080613840c18fef0696308c467809322ba2cbc6514fef918a00dc74b82c50c4e45848af8feea2c30f6c32e515f87f63a5a70fc257064d25365318a71129a29da667d0a9199d231601b834b1189365e2c9859509ee05fc03c48c5806e125c7308c47119e0c5c89d88c522ba232c1ed88930b7e365c70f88cca2bb01140238389071e0e1c4694d97806e125c1ed8d910bca061401288cf2012224a201c0371d2e100c39a43db87b6365c01b915b8cd616648a8c3e10d11365e01b834b07b600dc76283451b2e194c89d91510b7e0d3446788cd1bba454e7938e1ca2a30f6c01b8ec5068a365c89d865315923a5c02488cf008a2334162900f0d0a23643658b370ae61db40124d97862e1bbc6a68d9687b7454401b831722a63f540c1818507b645662168756a2af30f43678d6ca2ab145c28d864e87b711d486685e50bd2419c1ed801b0df643a21edc09308aa0f6a8a9c49522a300dc89d86531faa06141a283d906961cd44678961119623446ee86cb21f1453e1a59148a29b2be44ef514b851a0c9a856d0ad13e145260498095012242620fcc1f91961451e3678a76a2770cfc01b4d9d9b82367287cc6911c85402659888ca929b25345418c1499c71a0c87087048fa7338c50c40378fa600dc89d90f88beb026c2fa50018292116a6c1cd831fee4004804513b8cd644ea8a2c093012a02440955143952e289289ec66b217943e63e984949dab33dc62a8ed505961d6467b90f3048e12944f250d5945a29a44f88a07143642c412386d5151e0e2c62e4f5f800e28044ee89c513ea091c36a8391083a317454748b9a0d241ac0df89e1144e282c2528c51048e1f9636a863c8fa71f9424780370cae194489e831711721f4c7af91410a8d1f4e74d90d50af615d43e950d59d36151c5bc90d50b2a16fc06584b7228643e42b780bf213e32540a490bf06320efc365845b07ca41a439d88fd100e) (q (ReplayFast.packedGroup 6 0xba61748aa6833305a432c91690cba40c413782c30dee1bd482c84b911da411c0cc89a50e92286a823d16902d21bd437b865d2062416425c88ed208e427c31882271ecb3d94048509f9b8e19ec0bd8596a0b305a4841909f1f4e12dc880912aa06340c41178e6c8587473453482c314de1b34303816903aa286c4c189430cba09bc82c8a3d0e32238446c8cbf159e0b7c3878aad1aba456417f88baa0b347341618a6f14d2196482c91a5a2d205a48d98d4c858719748e6816903aa286c32c916904de473c05691cb09720b0c0ccca69149612944dd8983128628f438c819911c22364086810902162ecc5678b832156130c8d28477009e172454587790c76182c55442c38b2a0b0c8d35021a042289c3668a288feb44d489b87f52249473680291cd0e32474e89b912523a31a443668beea00b19648b48169239e472c25c88ed200a1972160d0bf0582024a823c01b00324222802c74d087a10ec226844b208e023400d80190c4a40128e5d1cb02d1473e04d84e123921a2c10382cca39b19640b491691b7346cc3a64ca18c0e36e2161c17b1b8e23e465082c2a397353484f843b2105472627082ec83ab10e43a641cb89c225620b1c1cb03aa058a8ccd1990661471e00c801b0d4222428e2c3af044a0daa8e1c8b105d5470621e874ca37f10ec21e89a4a37b0ce422d51bba026469a8dcca3d1496148c3e74f518a863d442a551b7869a0242561cac313ca0e4c50751b59e3a0fac63b51b38b2a152c0e8901ea34f469c2ca5047a08e46c634280ab0c6146262709188a35f14bc2e68a8aa10f421c4d751ad8036007444851ab951618ea84fc5e503aa074484f859aa3530d2c04951a7a03e152a8d2ca691c1a28f2201c4e3080505861da8161053a0daa8d1c117008946865678cbf0db23f3417f8708a33f1a8c5ef8f3106be391430c853ea33b42f42a5416982d219628cdc3e705b60d6a8ccc8571001465e26d90bca32b148c703519393ee0e6c4e451918636080c136518f98ae2e6a8c6ca950e69462e205836b0682102c39a8a95067e03a485e84e31e4146261768e96a30f0d241a39144a30b0e3c1bb5183952e28f28c0ca97149545de05a80dea2b339143e751398a46283288cc9c10ae5394e583890b1ca6217a87dc3af045a0a82609c2111826217a859c347069243fa843c0a113461294261507f894a374a3c8c6ad0f212a0e43c8a831be541d604a84e6a0bf2bbc88750318b2a164c26d91769e13008c7845023809e131264ec4e305d91e6e00c8c9c8027004c39a47638ec637d2140c79b0e7a0c041858280848b09143758fcc9d3713d430d4cef808200fc31d4ca189b613f2631c47518c600da1e4c2e90791325e28181708827085c67441df901e452c570416d95de40ba0b4c16d0eae45a40b486b122b218c40d28c9720d105a60b68a7514d645a453886cd02d2077c1188be10c61077e0b68169067a408a0b4c16d14d629c43668a75130e251c4df8a09082628bc834826f0e32236c47088e3103e32fc567888b09921c3c16f8c75155a128c17f83310ff61ff44538ab107d205a40ef83d1038a17f2209c16d14ea29ac53886cd22b21a341a290711c851016076854a834b0694158416da2d21d5c0b686b10c6210142098c97844e08bc8738c80882745a43ab816d0d6218c420984cf88160ac2209c6b111ce439c34441a585e61ac4115801309b632020b6c4050eae45a42c290a902da0db40d28a67145629b4303841304de325c47e88fb11fe31544078cbf20be1d64264870f05be127c25182ff06621fec3ec885104a2133c15b8678992f29b4533860721522aac39e85bf082e43ec64b868d0e0e164c83a88be992f18c41178ca100ea406a209c1a502da0cf4202902a834b05b419e816d080a1d5c0d28a9b2152459455584170b7e104c5f0c68d17e1104e8b48735081e104c1468630882742cc77641a582da10143ab81a50d1a2a6c55585bf2152444c0df8a2713ee2784303839917c21c6a0d2ca9b155616fc39a840f081a328474d416da15210148b481a514ce28ac83f8a6d143210741378607151e23f447d88ff18aa207c65f905f0c723574264849f094605b4677868d1a3905b61278a2b136e25fc49f8a050e1e0b7c19887fb0ffa229c5548ab102da0fa484341a5880a1d5c8b481a5082633bc43386bb0e96069c88c8594882706942028757132a1a344338625082640c485490210e362ce464b5031871245f46e84c97a152445454785bf142a285c3038c9717c3236c40791810b2526562058734834b10143ab9169132a2f8434688670d76216c54d911522ca16fc20b81a50a96069c2ca41a5a15240c438c88e10b2a164c65f81a5021e1c24194845b0776160c84a4be18eae101439a840f223216544e09031213e164a4cad0a9201e408446c8b37132910163ab915910ce10140bf86b10d1a42a45f08a6714da181c38388bf117a203c59b86730e7a0ab489c5181898e19c25f0ca9b17c22aaa458cbb5116145fe2dd85b917bd45f6077836aa2f7182431b5021944e27845149021141543ee1a390faa2f3242c3f18aef15ee3ede3468acc996712946598fb6a2ef1bfc2a5517593f20e3c506517381ea152a8b8c17d0b2945be1a188d2a2db0fac1e74e798c1639e21cec399073a27124caca8f13be26544fa516b959a0d7a8b4c623006d) (ReplayFast.packedGroup 6 0x16c4539875114ea442c8f7c6d51c0d47b6352821915e147ae53991e7a0da297a8f0c34d229d32a62048ca89fc30ddc086810b1fc1467e352919e88230e3420848a18c6622822a2c5dd0a8942de85b8542825700740954ca980e632a24c8c3511321092e305824aa38f00748e34fc180463f028ebc023190d46962f28592a1f70ce487d50a78c664782752c1d9214d325e17b8ea489db13b464b505b8a2e416a0b8c4ed02e1438e1ec90e2a20b071c8824f2388de3c8a88ecab117be2a141258aa8a15f1ac4316424b8db2092c31c4c138dae2a125a2c5ff1e891b8e371824f205102ce059822280db1d540364af38daa17fc60386a30d4a120c39e8b4511fa23ec44c8cf715e633045a68c12a0db1ac4817c62b230e18b20d2c6b1034a18b26b4cc0114c91dc63b88a14982313e43614c018d1e301a581cd69146101b60368753077a0ecc83b442b98b6382a036c42b205e01b256ac34104622a9615582a7066e09b21c0ca39223a2832036c42b1822061c39585790ea601b482290a915aa28b45348983137628f450389d9206629bc4c88aa5070242a45678c5511fe230455580d712aa1c3c16f85cf18010e06395857900a231d4814849b047a3e442b982a705520e042c98123044e0cdc8318970954b29a45378607145a26ec4c18943143642bc1c68d1d11fa23ec3498695100e315473b8a7b1c7a35745524ad58b622b52036c42b1822061c3a9872b0af201447d38aeb040201b48d28971089a0aa483b406d8192031c581806c95ab061c608842b143e28dc4fc83eb15aa3e9c575820111aa0d248ef4ad594722b546a94e13856e2fa2215c753085629a451e8a4b14ee400c2918cb6885710ac2d88753147e28c419e8e12984b14bc6124e13943e28dc5068b15189b23f436a91d6885741b43a9842b14d228f45258a772006148c7048a6f06923e9c709442ba26a1d4c2158a0113f23134504442ba0da1d4c215913723ce31362918c4ca3cf479c50f51e9889a0aa28f3c3eb146e28fc2e586d50e7623ec3f18d531f4e0d241a39088a0db41b45348a3d1496148c3a991d594ee400c65b506da0da44d43a9842b0b6227e450683eb162a23ec40f8e8d1a4d23263ba88c8a32b08ac5755187a126450e87080ab0d1140fe100862ca07b18641b04cb9841232e2608c75318213fe62e68a84982330441d983bd207d304689b903d1ff228b44a18983137628f45308a772172281c2ff91832286276406c918714360e3454788fd11f623fc40387f91ca632fc7988be5043239a4608518794ee461c5fa518394ee292c8019194a287061c5a5503da05e3fe451e8a6114ee292c80190b90bfe4652817c33d23bd3fe68ea842a9d87460c51a40f98182069c07c48b993fe1a3c50148b7917232aa0ccca391d6a291a0c3c1990eaa450c0cc8187144e29ac7618657116e25360038a00916f061c5348a6b144e22dc53290a90d22347419e8a14916f3b0c8b488b722e62532761c8b723ce066245cc0c301f122de0c39136914340bc4508a0289230e2c1cb89c6830f06643a981991172474c0c38199092222da45cc199116e195c0c3903d117241a47d38ff88f2f3b0c3cb4c51894a31445cd4e2582ce389245bc199116e479e8dd81350cd6476a8f2d04523aa2fd24abc48312ad477e2ca8593021e426a8c3cfa7230d42e636a8a769f371b545314e7381323e6a0c3c1871ce645a48ed8198965f204c523494da2d2371c8d84187a2860664739818723a63424597894d1fee477c85490b92301477e52691e12171061e809819923a645cc0c3834323bd061e47681870971478e86e8a62a3c342a43668a70a3bf0d048a251dd9a8e116a8edc7230a8539ce8a18199116e195c73991db14ee0cf489351db9ce60cf4822912520da1a4485485b11a3a283240ec81d0c6d39ce0cc833d1ce640c47d386870af23f3c8b7c51f0ae539ce45b819922d246c43128dc70d660cf432b916f1d3a29344f98a1d0766101c739836b01de276a8b7c6d522d246c4346916f102628828b7c68d0daa0cf47d383411a3a45ba8d8c63122be08cc1158c8109c246c41a18092a3631c148d851d798aa21b451885cb04fd22de45b81990e4640c28a1c75303312bd68a18a2e916f475c5308a3d01ab292c2ff89bb1306250c24180d5215617242e68847108a2c1c57a8af30c363e0c17188b6a35b00648d651d98ea6298a8ebd1d503321d4c21551d5952e40528e9c575206146960fe8046a1731e5c0ef88a2a10300840925037a172287a818c569021e164a736c38b140906660cc86591cda29b4840903720aa46943fa9030a06f29cc81b8a66a00b04241c883789cdb066432c916902d23e9c54985950b26136c80286f716da06040bd88cf00f208a473651cf88761d328e6c51509cd0da62a5917310ce0da439a51cb9a4a1cd2895c4430e99061e04c802109ba061c2cd51018562165417981a9835201e20ccc19921031d440b44e9b89e23a6a82cc9ff0bfe2802823c81f1d1a2e9a675c5190a2a11cc04a47f58132025c38042c3944e28845988a28833319740cc82c30d9619648b4816920b21c041918319208e1c644708acf0fea1c644708acf197e474c5348a6f18ea126c38390810ae61a342c18153018e04743188ceb044e0d3a823c2c3033241643808097208d416664d82c2a08f1964818d169234d))) (q (q (ReplayFast.packedGroup 6 0x158484b52298eaa0d2c04592290ca21afc01b8c6523c20084546801d24563de42fc522b885e1bf4239859109ae0b42914c34b01163194913834d2435489e28b851b0c8d3b5627d8ed4a4471bcc164868b09c6360a90dc5f91ef2448290cc319062a192218fc31b063e1922486c9ff1486284c48689d0a3d329345048a1d121a276a73dce7b14c52b9e27086f115cd46062578472a29f44840468add0c91426602380490c9541762c985950306448423880489b5f26f452e4c65811631941a6921b0b290fe61fc9044951b12bc5464c6581162b246d791e9241a4524632859287f32fd480a904d07ca0fe490c88e920ba2cdc2418a3117f628e2632c09b0a2a43242888c2d0caa31926d7cac90116164c2ca8183230242646d7914ea12316c45374daf8eaa454c23883232362194484886bf1b5d46062ca81830eaa2b240458fa72301487600e801b1cdd486e1a2834b1ef2426a906c09b0132418c2c951e995923e9c1a580949eef007400d80491eed0c8e325864706461c0a8d8c65504be192a7bbcf7721d1460625a90e90de645168fa85b1134944e63678a389d5b180475651218c96267432350c98a2a14443234fd98c921464325497192e227627cfc4d709f935966b2873e9b3b008c70b4d69891618ac27c807898bb44e45074c0ba30229124b8c9d3152e2742245c62f05ea18aa1c0ca1d2192285212bc257069a0d2c0484257812e02648ff412b8782362a045c75300db122c03687551ad101b6095848b18ba01b42f385e30b7e1d54822808b1fb244541de8d8b0cae23f42bc880700a2483c1c0922304120a9c12b8aa4870342a451e8381143d022e3aa8c5d025601b42f385e301160cf483b408b874e362c32b85790ac601440af9121011647a2245c755091604ac4b88341068645124b8c48b0eaa3e7c095897115e728046058a0892e33b0c2d88a6914ee29848588af2891731747cf8755025601b42f385e312e241dc1d983410686122c8b491b11b8e1894204836b217a138c0498d9c89173174095806d0eaa3e7c4b8907706860d041d985e30e56158490e809309c623b4671848b0c52101c85e836a92e31d54095806d0b7e31741de8d8b0cae15e4028920f12e20cdc15482ab047a0c6c19182090d0a1a34906921b221e0fac7f1521b8e6223bc4748807166e436c51f89db141203641b0520d94d229dc5038a1b13b242e4858838d118525c62f385e3088e3fbc00d801912e13e7e3aa812b1f3e0d241a39145a28a138c9068ce7213b01d403986c89f3f0e9c62e812b00da179c2f1833d06920d1c84e922722d23e7c049843509c623b42b3921aa44f427462e834706921d5419e83a7025601b43958e170ac6424c90e843524370e1c18d920986461a2a84ecc5d068e0d243aa83a7025601b46c5856302be4872095c12b0eaa48241a2921b0b7e3f668228aab11fa315484e8a371fb228e2912c93b12f626cc55951df926625cc4d58ab29cdf0124022857282571d547378c5d1d86486c2f185e7069604aa737cc5d068a0d2c1a691df0bce178c90492251b3a024c2718e6e9b3b00743918d9ca44b0cfc1a58e17212639ba904c33f18ba1d541de813d068a486c2df92091ad241145558d8b0cae0d2c47e8579100e01445528209244716c4910ca071436276490fc38d18c1482662e85e70bc61d5409e834b241204ae09582c9069a45142718aa70d161a3436591370b6229842ff8c06a41331741a583bd0eaa0d146c58657069a15e4904805107fa2a94117807902fe487421782c907c548762f385e31fde422a8efd1df18b9486e62e834523bd486639891250d2e40525a5c3b91695485e1e08b4aa41f195c1db8ad4a3cb196c395509d8b6242726b4cec31a12411490791e5215235a28fbd1f7147d2cf62f185e71679485639a84fd1c6d47de6848a6b14c647dc5385213997e2052908c4d71c6d126627d84989cdf322c908859898bb317473740d581aa2982208c523187e21ac485841098bb317438b833f16c13f667ec876ea3ab172c55550e589c2166262ec7530e2e2d841a291d5146e249c4cf813d13f2278c51f8a0d1fb21b541c5876d18ba23f4212842318b231541bc846921ca18f28eac75523aa44da908c17f1b8d47562d885230eaa475262ecc5d2091483e2d88a609d873b0c51b520d89c6322a905c07500e61b12466cc471199482635984db1915481e31880370c59481600e8f70a2f71cec53b4da3894e45ea30fc4a51b4516ae18085aa88bf117c30f51a9869a46a2901c34b2403025c2f591b723ff138c82151a98dee0b248d491fd89c61a2a8c0d181148543268648a1aa3e304348724ec39d8628fa8f3c75120a9439e5c08d26989b0d040494939927223f25b0cc4d14ce28ec8f391f10bfe181c52f8a6d23fa41bc3588b6121ce338a8fec75120dd47c662691f084bb0ea412e50ed94c61ac45384c4da3ce31343aa91370eaa44d4389875321da16fc2d891fb8e2632dc53b50ed8b7e28fc36a873b11fa21b487650ef81561a12626cc4d146e1d548994c4d989a479a737d0ef1cdd460e3aa910e989b31343a987550b6242e48c14c4d8ea616fc51f86d5189a1cea8fac019003a47d28fcc74f145947de3668c00a3eb006c46a51f38a5a129c68151e780da28ec533818723e617fc3038a6d23ce41ba8f9c06d23e328ec524852314ce) (ReplayFast.packedGroup 6 0x17ac2f485e5246e029c8048f00857f152c2a1858101ce0afc049432782da143c2f280150ea60d2c19384751cc2123462388cb004a2fcc44943278a96150c2c080f101ce35f479f416d864e17ac2f280150ea605b423a8fd507f6342424543fb81923ce48e58db682db0c9c3a980150bca2af43a8904d177e1c6416188db11c21f8c567816d115d0c9e3a9801507f61d1419343fb8bd617a42f28ea5087e414467080a71e02006480443278ea6005468485e507f611d4193848ba09a164438c88db11c22c1c5679006864f0fec7ea817f1cc2311c23a8753002a179479f8e2907c248dc244868d0d860bc4193823d091616465248a6d0536299a245cd090e32236c4708b07159e186c52d8aad14b90fee3a980150bca17ac2f485bf07f6338491b80a71e02006400d8719094a232c46c86cd04f10fee3a985e5002a17a425c8d83057f11cc2c884d705a20afc7a88078802b00542458acb0bca0fec6b08a930b2a46cc0e89169229d2b2e37785e515ce4624565809e89170fec00a85e509161be437d8ad90b26165486290e30192469c7bc910895b317941a5834d067e3de47378573091a007408d850489170fec00a848b1a9a17942c98595216e46cc0e8809f22d243221fdc3fb002a17942c985950cd6469c7b381cf0ece15b425880490aee0d0428243fb802a0fec2f2848b0df22b241a5905c8917179467f43fb802a17942c985950cd60fec245863f221246ea245c5e51b710fee2f285950b262b9c564818320c639bc00d86f919fd00561fd848b002a2b646b08fa70dde2a4c8d984b522d2191a56cc48b0dde00542f485eb15b2365425a90e922d22f9a1fdc48b002a0fec80991b31ac122c621e809e87f717a42f5848b0dde0fec00a87531162403489048b1896a11b4458854289171d445708f7f0916164c8d6d0c9173e18ac9058d689eff2b848b4848b002a1d4c2c98595019246cc8d3854b0a861d3432090e3012216044b0815b1efd438e0118201239a13e431850b78b26026c04b8b9f234d364621d8c1e95c3122c2c9866b0ea6005455e875115c21b2c6dc4ae1a09a2fbc38c8a73145628141f588a495b317a42f591b7247e123491e448b891617ac2f48015247a4484915846d2339122e245874507f52a463478bf089171bec2f485eb236e00543a9848b15b212d454890e895b312344b0854b1e9611c485e448b802a2b643a985e90cbe1afc8678037091612d256cc6fb0bd217ac8db80150ea642dc45890cf1e96197c4b084551523030c0648d9092c300842468abd069d22c682d846d091711c48ce401592c200521fdc5e90bd6027a07bca8d0039005624583fb11620d2c329833f069a2b9c24b85930b2a152c2a18a9115b2060c0bf83dd01ee0074273809f02b6055c03b801508b522c61fd901315c21d4c1fd8ae70b26165456484c703063cfc67f86cb0df246dc45888ca9e7f0d2c22a4ae187f62b9c546801d12eb060c2ca43fb89161d4c2f485eb236e2b843298345069a0cfc1fd8ce1246e027c6ee845511961b2c87c89a487f72b8419f834d0ea60d1424586530c2617ac2f491b70a1e14dc37d843f01261174246854b0a86032c2c0815b01e2055c6be833500f208d427584d70b3218c423990e30d1a3cfc24d845b127e26dc50c8a73140a27bc1948711071625d42db88c107e21e1467b8839090e12ea19ac3fb066a116a79fc68d1e7e164426b8adb05a13cfe19f900f11c232fc23985990c860f8419383290e2135f6433873524224852570c5e909161d4c32f8ae120ce00dc7ac90cf246d2b8624587530cbe09bc2f585e9236e16fc5708ce1246e48148d68019119621d441780810c021a3c38c88db11c223644718abd160e32fc54f888b1e3a3a6c3888f47071e08646be4ae18ea617ac2f491b715c2024c0c28d9118073cfc2a14ae18ea610fc245865f0df6143c86784710b3205fc3a886bf09fa0ff419b8c0300f1122e2458d0f15c2404a687c48d06964902570c48b0bd217ac83391208917343c2459218916346b45b689a511622b82245c34b0916454c920c34d213148663a8833f1a1e1d4c2198cff0df22b24365904d15ce16540c1834b003a2db490c8f1c99b307a466c4d0f8696343c91fc5eb0bd21d4c245862f247a448455e8235246e2ba48ffc25f1bf1343e3a88433069641343a98abd0bd617a42a585430b02056c0ab80e723fe338491b8d0f1e3a1b2c90cd15d1c8547fe049922b24321664871845a92c31bbc1a591a9069a48d44b0923723fd48f62f485eb245948ee606874ca47311c432352378bd217ac00e5201a40246a478e92358bd21bd48c4520181324802919c66b0d1536466c8854a914322845005231894a2fac6e986d90dae21ac43687e3110e1ccc48b522f8d7e00da711caf9181f388c383409d894a091c1c88109013a303a613c6f3184d072e37881caa45b12d4890522ba19211c48904ed581163b5401b52298d1a18ac82652238de61a2a8f0c75307f146de011801b096a1bec1314c018c023002573c43f183d0fe657383f9228b0d2c8db8c6589c604d21fcc34b0116319457381d90eaa07342f38097228a195432883f91dfa308c17382cea28b2b9c04591e101320c8c238813495cf48a40459223228a2b9c00d51458116319491487552456488c8a292230caa45541a28268a457489c89085f90962)) (q (ReplayFast.packedGroup 6 0x228219ac753002a1c644708cbf11b61f8c0ad827f115e009408f8acb034a22940d88187144e29142db8733066a470484f86cb1c4e1c1c3878b5113d61a9c250832d06c9229678080a7094a1c644708bb3097611d48d341a58ea6056c13f8025023e00540c381a50e3223845d98591215506960d28335a0262af208fc33f004b22bc13f815b002a009419a8ad10dea047c841487f9f4e165425b81cf1651047e0ad86f5002a09fc8188577030e21fc84f811e90ff404c282411f8c5618b458f848d0402047c04845e19526420a19ac0250ea2005413f8187115e056c39b8acb15a21b2c56c88a50e322384532871911c22ecc56781b10d96061c29b858515c21c644708bb3210e1c6446d87e30b6e238c44588e1159e2ecc65f890b0e662c2c38387c70d421a9c43f8ab10f860cd465f87070d1a2d4431684a5094608244fd85e115ee17f41cd81e4866b290c4ff84a51b460cd425d4ae18d9628842528f830976289423a909f0c5529965678a4b094a3e0c5a88a60914b00540ad827f115e00943a88acb15a22b6436584b9030e289c534844314ca22943508a5b068e23e47d04ad98d96061c05389a51e0246d42528719114a23845a891c695a300945658751002a09fc0c388af03aa1c6446d87e3238231dc4d28f1d1ec246d45778f330d1a386c8e34acb9526056a532ca01144e29a42218a151e660e3c68382090d1a1a843168a5a804b22bc13f815b002a095c1a6834b246a4804053801d240a0e3c67f908310ea0094417871d0d96129447088d904f22b3c5c185c91b4618f45688d3a92c31734453492182b61bdc21d8d4c916b229c3e348af84fe056c376c6f7239d0a7e8d39013091e4404857427f8ea609fc00a8a6702b633848d48a2b0bca292425282fb0ea229cc4db897f127e16fc29b86ed09760a7c23a8abd14091bb6423884517661f8c5c1827911121f1c2ae86d7124217f214fc29f0b6e16d425284bb09860cd447788e911e621b413c888b0aba1b5c37643358e662bbc3c286a11072121a14fc60923e509fe2f280150bd617a42df83350e32238446c8bb3159e2e0c14f9087115e48dc00c801b1e0209fc417833d094a34845e980090dae3d84389852f021a46aa457c29f0bca056c3a886f70ea62af44c08343189922865108893894a12ec2c8c47515790a7e2f283350e32238c44588d91706238456788db0fc617ac2f485bf0ea20a7c91b801900363c0478e89a50b6a16dc43a882f007234845e98009112609fa161c2ad16650a7e2df85e5066a056c2c8875105f60054161871911c22ecc84387d31142238c44588db103e1f8c23a829f125625ac4fd85b50b6e1ccc2fe84bb1562128c54281b703662e9a161c5bf0bca1d4c00a833502b6164438c88e11766421c3a882fb0fa6228446d87e30dee17a425c85eb11da22bc4fd82c315dd22be0ad80150bca17a425c88ed0b7e1d4c19a85910e3223845d990870ea20bec3e988a111b22e0c5678cbf11b61f8c37b85eb161212945e987130c7622bc161c68d217e0b0a457c7310b6a16dc1f68711098609dc55748a18e32238c44588d91706238456788db0fc6248c4b18a2113ee16d42528d2104f22f4c0048f4711271b5c389852f0bfa15c40da911c8fa71c64471888b11b22e0c4708acf1766260c525827f094a34847a386d709861bb62fe81b502660f2a2c8c5eb0bd217942df91a9086648dc00c801b1e023c74902803922ba1294690871f0212043446c88e304f2222c36b86d909173d1c56b43358ea6179400a85eb0bd216fc0ad86610a6e1cdc49b89af148a029c17d91a90dee1c643a88a2711b6238446c88e314d21f8c40f8cbf17662e0c44585b70b6a1ccc3e380090bfa22d419a8abd08ea12ec25083650dda06dc0d987070e5e0f4219ac937135e1e1441c8a691402110c577868d0d42121c25d868509420ab41b281b7079d0b0e0498c030a9505b61268c2482b705b400a875302b629b4533875114e61a4468c88bf101e452c65042bf8672352a114c2290c59056e0ad801502da164c0878595057e40c42b98577039e26e4054851503a90afe0ad816d0b2a059c2c980150ea61d4419a848b08ea450433590c509ee07542a380c50b020afc3a583b100a644140ae42bf85860afc3e9448b802a05b42c9859502b61d4419a91a70fea36e219acac90306418c44942f390ce01e439a82f30c59056e00a816d0b26043c2ca809b012e2e7c0ad90310ae615dc0548345234d056e0b6859301362e7c04b91a702da164c04d8b9f0ea62af400a87510b2a2b2421d854b0a863a7c0ad8157066a454c44943fb955e1c421b7c0f306d50c9e1b78718857f122c2c888a10e321b344708a47176632f20b6c5e502da0afc1938fd5091a00548b4875101920fea450c5910e3240e446d88e111b21f8c40f8acf170635441e88cb3148d16465328a0114d20e3c87a448ba0720fac450444394020fac53443fb9b6e1644905903e864f0afc0b6854b217a17a4193802309ce13e4662432782da152c2f287530a86160407380f1029e0afc85e8751002a122c2c883fb1ad2258432e844304b90afe0b685e5002a0c9c15f8e61091a311c449c34b0b23232c0128893206a2342245ca6d14e61a442c842bf8a9617943a985430b02039c00a834b057e0fec67042bf869617943a980150bd212e421f82be87f7) (ReplayFast.packedGroup 6 0x28f451c820b0d22259c4cf8927141a164419f8a1f11f213fc37c874d082e16d42db871911b6238446c87e3197e2a7c39987c70e0e1c443698aaf114e0e4c49648f9802a28f451c820b0d2204948fa843d0e9a1b2c4528a3511f246b409a48f98ca6278c1c98e42914b1b2c45245918d2227e48ba871d0706287c219874d0d961642254c4a911f12b660bf886695a3093c7e64acb8da637f2561ca7d04c229947c28ae894cb09846fc49618d2a0cbc3844921914e2aa40858f0c91f31724410415182a228a2467c25b1fb1224e2418bbc88ff11fc55947818906297a092c015024a224c0454125802a04948f346ed893626f2092c20b0dda1d44105809b024a36448e786cb0e32164c5cf820b030e48a45f745918d222fba21fc9bd13fd08a650f89bd144905460ff8a24824b0d143a8820b087e00542c891a90f0244d46a683190136025c4ce8ae7224a00546a686cb119e1c644708acf069a16c463a902509360cfc5948569024a054c1dd81510542116c10483e50451233e8138a0d027a005c4f148a583be2ee23c0c20b0ea2005457391368b2300543a89055002a082c3a888930f02229489988cf0dee44ac2d885230a9e0bec4dd89431306286c38c88d9170601c42c885c9150a46e4304860b0eba042c65748cf802a082c3a888930f0222943b2c5b10eca29ba452ca3d143e28dc4b3899f124e0bec45287190dee236c89587e3141a1f1c0b685c912c122be00a87510b62153c38c88d9226e29842ff91b88f0300543a8889323521e043a891a911260054454c8a5147901c62e68070914b28e451b91d10e31224e1058d908fa7180468145eba2e2329a2f4c4710b2517963289120841717ac2f4820b003648dc00c80150ea2422a105c753041509e601e8cfc84831954613420b848216c42df8279002a17943a8820b23522d8417d87d314d116464dd8a691286286c38c852311b6236442f8b830c1620848f88e74848309e48d485e5002a082c5b0875105f616fc2c28927133e259c5188a37147a287c38c816d11b6238446c8a0d0fc6207c5678b830b6e1f1c3dc82410952229c2c88559184a224c450c33d13f1224e0f780152352287c51e8aef0d1a100c1a488d48b232e040e0833d174e27e2120c967124e155c2ae8713184a03fc31d815f0482278a0b6c71911b6236447187e3153e2e0c44585b70e661f1c2c884a9114e043420d855902da0df2105c75104161fd653980151fe5082e00a87510bca44d410582790dee16fc3fa8f4b09362a7441047f58e32082c13c87510dee0bec2df88e111b2238c65f8b831116208424d8f2906361a1434685b11cea148c50d8c3f021a148c49885b30e0e17f476083ca841709e400a87510876179437b91a90b7e249c4cf8967146228f450f871911b6236447187e312162e0c44585b70e661f1c3fa82671e96126c2ab855d184a03fc19e815f070e27e44f1838904162bda3fac0152352287c2f28a31133e249c37b85eb0bd216fc506859109363ca4867831b13c61a1434583930d1a138c1c190e9068627e22c8c55d1ba6043477242798ea600548f380150bca09e43a8913484f3164400a85bf04f21d443c0d1250ecb1c6446d87650c0e44ca3b2c52310bd09e600a8585124e267c51c9027146e1b3413c84a9094e1d4451e87190d22236c47087e3101e32fc2db8d510ce2446c2da82dd0f01178625282788b2300542f28751226a1d442c8906f0b221d442df85e10e3116463a88591002a10ec17d85bf147628e450f8a3d0d22259c4cf89270e32236c47088e30fc632fc44587331aa22bbc38887070bfa0f944fc83290da2077422d89170762272a2c8c7510b2241bc38c85910ea216fc2f0c6fb0b6223645c188210936148c4988e7511c6222c17d8f47094217f40da8f4b21860f2a2c8c3c5002a1d4421d82fb0b7e28ec51c813d147a278c38c88db0fc635441f285b50b6e238c44588d9153e238465f869112ce267c49387110bfa1c1c194832f03ba1b443b2806f08b6245c45389cb036a06dc1d29185141909e613c8a98888705144c543359326252c4c7404380861652160d0df17fe271214fc7f5058109fe1d08593080a13e483a4229940e3ccc50d415b8886289a012ca6f0c02298200ac753004a164400a827f030e056c14f83351f4e164c2ca84db02f6060403c8dc70452233a19ac0150ea600945338a5f0bfe0a7c04c827f02b6164c43f901314922af42528a05066a1b2c33d8beb1f061a8445188a914e6242c426854b0e6a12ec06583e520790cd613f923a858307443a6429f82b62a4c0ad85e10ea6009400a8a6716da248452484b9094a23e400a827f0b22061c0ad8753004a2db437b8d2d053e29cc5158595234e0b0423a83350d1a12ec5028cf915dd17862c8827f23751646012815b0ea646a491a920316d90cd61608dc702fa31320d2ca251f06288208fca01144e434c52d402584fe056c00a88af004a047c0ad827f002a178208fc09910fd0096012875304fe047c00a8187115e2b2c0d288a5067a06c419a88930b221c644708bb321e61c644708bb3210e236454f8cbf11b61f8c4508b4d16161f1c25d84a50946229c36c84190e0e2b0c3468e26914332f451048938e3223845d990870e3223845d98cbf11b61f8c4508b4d16161f1c4498a430d421c1c8d086d7114d228638c88e11766)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x222c6fa8591222a30f451c8a1714ba291c0cc8ccd0a4630fc085810d0df216bc49d838f0b661c043528ab1244a1f0c68d470192f624ec07e8a85244a3adc10c8c2e8b2329c45318e9d1e990cce2df85910e9216fc2c8848b0bc6179c380848b0e36236c47088d911c62c1c65f8bb3166e2a7c4459115187a33342168a5d022e1a3407e833f085a1a344d9897b0a9e14dc3198585066627542308a851962022443883cd100217f43888e3903c60cc403185bc866710bc2bb854308ea3f5419983e10e0e0cdc12f8f128917122c3a4cc6b142d122e2458701871e2a6c88a8c3d0df30cfc501448b8e36236c46c88e3160e2cdc5c1888b222a30f42168a5d148e1a3407e8d1f187a291c4d9897b12763334542848b0a8611d430d87131d6e042c2ac448b999a16044bd812d091516462df8015143a29c453184d50ab7179c2f18f4105f6155483883951f72276a2aac68f0c0200544df8987128e1c6c7ab8c2f11c2238c23a8cbf1116150c2bb848113b617f4548871103c6078436882db1565135600a8a1d0e32236c5838c0508ea152c26a9071072a03cc4ed44d591b2236c5838c0511c6222c23a8a9f11c232fc26a8abd14111356602868f10f22be454884f1143a26fc4a388051e8e0fea23bc04b0989112e538911714d9111651f848314c511063c08a3a84fb28f4328904d004a255c530420b8dee44aa0eac6531c4d04964e480e113ed045e00e80190036232a06ac471096900563a98014813f21742ad40158ea21fd4105809f01aa326c6a6843901aa2a4c00a87510416027c06a81d51936049488781870882469426e84d50ad22ca42228d4d089a112c20b827d02a6045c83a83411fca11dc11382aa88ef4094807904711b5049604f820b08822ca407f81d50ea2111406a8c9b1a9a105c00a81251f8a0d047e3910f1fca403c46d88d9208e2a7c8c28a1a888b0354549809f002a1d4482691a5098e111438c88db101e44dc6509124888b035404f820b193611048d284dd09aa15a459480150b06045c32790750c8e096c32f444181aa082c20cc5110b25075604f80d5041610cc64d8d4c81ab027c06a820b024a05b40ea887e84fb00542c1903084af26f452d41d58416049404f80d502da10f46b040d5813e082c092816d181a3534380809f04ca027c1058015024a05b406a8767218e15a206ac0d50416027c092816d181a1d4400a81d51a9a1b2c24d84b11f9e16547f281811ef207bc88790910b6226ec4a1898314360e3c38c88db11c22364721890b197e2ecc54f86930d2a38f438784bb098635ec23b8aaf04fa1f220eac01511f228320b6c0192439035604f812504162b240b68d4d0e02027c1058125159205b46a6897501a905b62209051003a39ba06ac9b915d22ca204fc20b002a075412b809f16c2358437780d509c24724345820718a503560ea82570416005404f8b61024a111204fc20b03aa212400a875104ae0754092820b01aa05b404f84390e9a1b2c89a8419030e44cc38c88e1094a2d4220cd1f51f4e1d220b6c0150ea244d400a81d504ae1d4420c820b024a11142d8816c89531ccc8bf441984160494222801502da26948df820b22661c6446c8b8309522a7c4708acf1436250c4dd874d0d96368c20c8fe1071e281c7d3868688331c644708acf11b22e0c6598a1a82db249c4cf8967146228f450f8a0d23ea28dc0d8871911b6238446c87e3159e2a7c5c187c702da1b5c898416d9aba368c61289211552093c20c810b06f903563a881d5002a0494105816d013e10e43a686cb0e32238465f91370aaa16c406a4555947a361c51a416d802a1d4489a85910ea2095c457816c8aa71b64568416d824a0054493899f12ce28c451e8a1f141a47d451b8a35036217fc38c88db11c22364471885f159e2a7c5c1888b0b6e155431d85530aa20df420c816c8aab14bc296824f049a2a2c61285550b92399c3e08ecc8b230754092820b088b358437788b08407080c134409f9ac21bbc222809e84af10cc3a8820b069a075412b8015024a2d644d2801d003642220eac0150ea241543a88015226a00543a881d50eca22a20eac5910b620752159ca0f071e27ea0eac59104161d44092858514960acc0ea86cb0df226940d88345145a2284496c33d140d22862918a6f1306250c4dd892d0c2622841cd839913b22b0c4f848a18e3a369c46d88e10c1a183c485881f197e2ecc2d985af0f7a034c1ae835f07ce1e243eb821d0e1e0cb413e8f191d110ace2c887511496148c1058a6f024a286c450833f145a24b42d785b315ce1b2c37c89a5237e0acc1c989f1219a32ea159c1b10a46260c4a189bb0e3a369c46d88d90c1a183c4078a9f17062b8415986950cea131c09a4ae7802a1d4410585911496148c4508a1b125a1d3420b843d237e112c227920d0afa1c6446c8a9f15ce0e4c7dd89f095cf286c5258375158a08f44ec8df900a63e2a570c78517be1d84490810b1ad524b60128f449143286c2918a6f1306250c4dd8585140e0e3c38e88db11b2242c40f8a9f170616cc03888a1145a1f3c306860f0b5e1ef408580d3017a391c8c247bd95521d845ef87bd05660f9c452c17507a52286105812519fe1be44ba89a48b23082c00a8751146228f451c859103aa22841b680150d223b4450f8383114a0e6c1cc8a3513962b0c4f14591802a) (q (ReplayFast.packedGroup 6 0x2f7674e8015115f2f744578a3097d736345204be7890629825eec8af1a792c7e5948b1f013232525dfca7721721cea5b0c50905bd2d662e28a109667075c2b44b098ade15a40eb8b08965315d46798aec961702640eb8b1f1bc12c2664a854695e31a8c7e44ae9908a2e0c7574ae7869a3cfa56ec49b1c05128e29b857b1cb22f1224fc49f09462a22568c75514ed2b0e7a385fd036a0f2c0f287c315621a94195871095272bc438487b505b609c410d4a8b9e2e295c2ce8a3c934b183c42f49759cf6478a3c7ca2f1442282c4fb878f1391255e2388921a192139a488c1152411241651f8e9d0a7d1f4e5db8a63149a3a743e98a7091f328ec52f8a4922163ab453648e585520a9c19c823a91972e5453e843715b922c646d88fb11611b963728a3a8be717cc00a85f882930eec0778149115105a600a81689163445438c8a74915f14942918a409153101c8de80789143097c19b82a890ff1c64539487d8136025c19b82a9011a116a424c4071f6a01e2421cc0b14991fd61cd8bdc8f9303d475c848d0a951d9e64c85588ecb164c09a921a8e9328fc5268bc51ec645a4395474783e20bfc16d89048e8b081c6ba868509f21a2a380c0151445156e5058aef13e9155e1028fd90c921bcc33d813500351556295891089ab1d143a381da808b15a42b785ed0bde031c02289b90dee35d2245c5c514450ba61748f0884ff00540b491691ec6022a08bc117002a29dc53786cf1522298208bc0fd0b26131c00a8117143a285c50986cf2385045e07e811709aa1c6447088d9197e2cdc13f85cb148e164c2ca866b0a86152c2bb80c10a0a02a420587350d1a1c1c2aa90a884ff44542ca8593085a1a340c1866b0e0e150c854848b0aee31e4282834104fd135608b80fd18d61b3c2c9866b0a862a447ff85770a0a274420583950e421cd43468bee822f03f400a8a630e32236c583905708ea045c00a8a710d1e1c644708cbf1f5216542a580c10a8602043008a910e22429c36982db14d613542bb8505015215561a08f9889ab26fc4c38a4d157a173450488a7082a22ea08bc01514c61c6446d8b0720ae13c400a871911c6222c4708cbf14e2020434789bf128e14dc2c2855b0bfa1c44369819d05b6135455783930aa903f607e8a73022e28ec00a8a750b7e29b461e8901111623fc65f88fb103e23f440386cf143229d44db893f0bfa1c1c16f85b30d1a395c39a842d0f860f942058a2b140a349c07081b303c9045e2df811714d90da600a85e30ac20c8a08bc537002a29d461e8901111623fc65f86cf136e24fc2c2855a81fb16fc00a855701fa045c2df801506d21d2450e43698b7e0da2326ce9d00e229321b4c0150e32236459b83690c9a0cfc88a464d88161c64471888b1bea236454f88e1197e29c451f85af0b6617f439a868d10ce1c1c38890a70da21b4c535870113b6193407783931fb627ca380c329130e251c09681e100a2229c5ef832f13e6194c636464d930e16441e543698e32238c44588d9153e2cdc4708cbf0c9a445461e8ccd147225ec50185af071e17f42d9859106d210b436d868d0796489438882dd15a5193638c88e3111637d446c8a9f11c232fc46d890b128e261c5388a3f20e228242d785b30bfa1934387870705be35ec3468aaf085a09bc834464d8b22201436883cb114e2b4c63082e117bd16460db81b506ed03f62df801501fa155e53b8c6b14dd03f608b80fd0aad156e38385fd033a164207ec5bf01fa333a1b4c71911c2236465f8b370e0e4454346842c81fb16fc19980fd0e910cce1b4848d06860d0479040fd8c2631ac49d897b1366280c1c7871b11c223644718cbf17662cdc54f888b222a333421685fd0d1a219c35d81dd033a1c1c07e871102fe3db43658fd51d461664078854309ce160422e83328aaf16fc2ab801514d629c450e871911c2238c65f8acf11161b8c00a8a1d14e229ac30390a7002e26fc4a3870f099217f416f819d155d155e00a8a1d022e156c504907114e226fc4c389470a6e184c2df85852016236c47088d911c632fc5d98a9f111617f40ce85570bce178c7a082fb0b221c1c38886cb0da2193419986f98c1a217a199c54f0bfa18cc19984bb093612ac3278843047a017c0db83748c9b153c2fe819d0c661c1c38886d10c9a12ec24d84670c9e12ac11e884306ea0de40e0805e8c9b118c1994557802a29c42df85f5149a1eac2ab455b802a0da42468eb88aaf1c64471888b11b22e0c54f88e1197e005450e898720e228247a3855b0bfa01c42ab8c3f09420f2c36980328ab71c64471888b11b22a7c4708bb3197e00544df89470a6e16147a3855b0e221646349869510f9156e29689bf128e184c19984bb0936156a199c53708ea0ccc16e8fd08ab7131425d895d047a09dc326865313e50cce27888e4822f045c52f8a6d002a29d42df8cc283331a3c38341178b7e005408b8a7714de330c5304117822e06642df8ccf002a47da0ccd15b0b7e00545358a1d14e2298c2ad90a714c6293438c88e1159e3e0a08bc3330b7e164408b8c6b14b9045e2c880150b7e045c661833f0895045e2c880150332178c2f385bf18d628e4225811714061c641ff88db11c22c1c65f82fb136624ec24185af0b66306c31087111cc60b6c5574591802a1c6446d8b07088a415a0ccc5bf0e3223644718b371706) (ReplayFast.packedGroup 6 0x2ae47e8b14812b0ebc1a08343012a42644ce80ab08aa123427d86c7109203cc1b38b7888ab02ac04a899d19761afa055c095133a0d0c1a09099075e1d540558cbb1a4a1154361884905ea03cc55e445589f2115255ecac30d8502ae1d7848d09f63494361884905ea03cc5bc4095867a0cfc1d786550ca6025423a84fb173a2af40558d251092450407985410ea22c246ec8b730e320b9646d88d9160e2cdc88a905681570b940554abd8ca613ec24986bf1ef62604055864101e6014487d40958caa0d0c1a08bc100ee13e42a580f306ce014422a864308e61a1c049c09501260062321c6530d7e0ebc321863f05420cdc7ae445586860d0422a84731ef22af25e0c6530caa0d0c19e833f06820ebc2038bc10d7e3494361872d08aa212419c80f300a243ec32184730ea230cc27480fd157a44642ca4c3381320f7c0f6845a9783101c32a834306820ebc05580f501e62a5403c8051067243ec12f8643008e11cc26f80190eae10f46b08dcb08b52dce53a89d714aa28645158a490baa14ac6b38da8933b02ac1b3834101ea2a5407980ed075e42645bc899d16e52e8602882aa971f19ec3234b7989f62dce03c8ac380a22dca4cecc2700ee13e47ae84730c8a014415340ab9586309c0558cd7075e32ac3a586c881572b0c1d786b1152a00341b591c5067e0d0c22a80ab0a9611b4919864b0de20a244ce81e716db06bc0e8845a95870ebc5b68ac316f21d4454a800d067a0dac0d7833f0532116c0e8844696db194c1d78cab0de6097c5b686b70c9e2e742a54ac3958600643788b79001a471419f834308aa137c6e24b798ca60ebc6558b6d99ae1b22561c3af03ce335c42449b982f616624d4c1a3233d261651f85a714b1234e51d85a714a9234627085e30b250cee173833a911b008c03b84fb1901072e3358593026a17cc5bc84fb0395220685e8e5f0b3121ee3659106908330cc4208c4290eb08440058f3106b6067c6fb482f822a1a2a3cdc0150f361a143418c5300ee30ea3cdc0150d661ad461d8c530d151bfe01e803f06f2257a312c73b061e1cfa305c655000d179650e8f4f141d13be27d854285cb03d454a41918a86151c27d86fe82db285c0ff8a12803b219c312917c803735dc51a40198036007400c819111a205b43a88f40832300740b68f410032006c00a898482db021c5b6871911b22cdc440816c80930d7c1ad819f05ca064201cc08716da21ec3cd8019003a006c01c88d11e423c741cc871f11b22cdc2f28f4102da179436a8f408073006c00e80192112021c5b6887b0f3617947a0871911c22b3c46c8b37111a091c4d4839309de2a7c46d801d0036006443a882f0072217c55187830c16182421188d3196201243b049a997421ba4283863c80933c0443d879b010e2db438c801d0032006c46c8a9f048e0e4c1bc8049137204045e08f5491a71e0c73c8e7d1961223600e80190036234c43d879b0bca3d0419e8f1d1ee2264444648d58e26317c39c8aa289df1c4c0438b6d10f61e6c2f28f410e32236459b88e1159e007400d801910ea20bc46a8f011cfa14bc29689a90bbe154427749a98bca021c5b68c7f1e81250619e81be91ab021c5b685e51e82006c00e80191cde16fc63f48918d622502447c8d9153e091c1c988e1159e0dd45c18cb290f7007400d801910f6021c2f28f210ead21ee0438b6d003a006c00c8f1d111e1c641c788d911a62cdc43d488f910217947a0808716da1c7446c8b3702db1cec2df85cb02d921ee2f28f41003a006c00c887b21fd22062f28f410036006400e8f2682db05b4780487b882e34822f2c015003a006c00c89851e35036e06d86888b57310c2ea8e0e814f14ac2ea8cb6810f23547808087014e16ac6278f408b57006c00c801d002a261476740878036006400e8087111e195484c4087810e1d4c7a04087810e013400d8019003a01242f2889111aa3c0443a882f0072172c793887b0b5639ac240876d11fe240465f888b05be1c3c7a385fd065a31c22d5c5cb108a2ecc67b8b37111223043a08f4705be39a43878ab10b5521ee2a288451e31021e00d801d003201242f2889111aa3c0443a882f0ea63d042e58f2710f6021c2a284a1110622f44228bfd1e8e2e3c16f8de890f7235478085cb0036007400c888100921794793873b0036006400e889111aa3c0443a882f007223f447f890110da32fc44582df1cd21c1c7a38ac3238e1da4621887b0b79220600d8019003a01242f2889111aa3c0443a882f0072148c241859d110200547a085cb1e4e2eb439d88fd11fe240467b886d197e222c2d78e6b15863ad246acd3b0e46006c00e80191e86235469e808b0b3a26a269ec0191eed34ee00e801900363702653c073058a329a37cc52d0df1348600e801b00321cfc5c985bf1cde3c0268dcf2523f933f62b4856f0bce147a67cc49b1ba533ce2b381d722413386913912103ae15ba667c69510592cce19e83410a3e3de45994c859c0632143254cc594fa12c43298349068e4262657c3ab1b15328652c85472282150a466c4031199326e4d38015137d32662e585c118ef287400a8a1098db15d47b1854716522c7c64a85e70ad12ba6574861e989f1b5462788c4989b386476c4c47856a0f3a606ca770b8a295a605cdcd14ed300e6c48a4a97ff33dc7354bf389363ef25d7c5cb175d))) (q (q (ReplayFast.packedGroup 6 0x37745df801517692efe4f385a113e21d445dac1bf068a27821aac3550a7d2b7e03986b11e7a0d0456f43b5876a45f25d5c9fb1bc6172c00a8a08971f04241c88c3f1896382a49cc93917f52de662b8c5e931b04242d5414987661d4c5a5805116e608c40ea8cbb114205244c690930f56164a5b9c02323292db61a0834301212d3e2e28c3c967f03fc2d54b338a3617ca584cc8f18792b7e19f8343190211bc04848338caa485a2a8c34d0121027e04f883282330ea408c43db8046381209bc8f3111623c465f8b7f13b62f5453a805106a20f6c1c4838d143a04dc32a8bcb04c20d1c19488e51bf21b2c387413790da33dc4ed8a6b094a130c25d813708ea15742df850487b72dfc4ed8bd514ea33dc62c8807145e0fac1a889bf130e251c57b835d1a460824065854b08ea131425d8139093a128425285fd14d615445e387f9143a47a40fa8fde808728bc6e386b30d6a0d4434685951f4e164c021816702fa19ec33f84e10032208c048841707b641a2561ca2f09e62b0c564c62b0c5a123c246822f044e01e404880eb0a8d2b0e6578a1d145e184c330868d21da371c53b83eb15de23bc4038547019603c41ae838d13b52af61a88a63077a2a4e1a58e17069a123404849a99a1e385a4cecfd90c9638148338d9c930b2f5446d890b169203641cd89a915a5246636b870688f71d7423d8ab08e2b1c541ba48f98de22b7a45bc6850d1613e427245118a221a2a45ac4b3244e3782458c57b1dc122a64c08f628e931d246e64849a3da1a9454947d38daa3d3a375c5ef00311b9607580908d0f174445a46459f4e2b240484643977e29a2313c6eb083e1cf22f5c6091c5900e621e843b007107260e481ae893315bc6798568846718b43158233091e01e217ac9db0d9e275211bc2f5046d1156913912088971bbc4178f28888f026c3788e80854f13e461d8b8e82c70d040a4808d012a2a2a0a4c6550ea6090404a83f90686024463286c281fb298c2e28a4e81cb00bc49940478292039402383410121011e0a48367008d03a616480f6808f011c2578471096205240468095075e03a436586ef0de618fc3228019054e056459f81351bb203f44c2873b11fa2dfc38c88d281d3011c0a480e90c9211c42578023011a0ebc19f868b05da37140b08643066e189a074c04708e2008c12f833f1b89011e0a480e5012a02340748dc70932058c378864f04b635040234163811a111c323864f0caa097c0b18019087a1d5a223c095011a03a46e384990cf61bcc00c84730d0d0c7637882998de600620a4c3af011a03a442484f9012a052214ac647051a193a0b0cc53063a055e218801882930cfc6738a8a81fb29cc63e8a7681d301d4039840901de3f6c364408d875e102c074808d152a1ae40f580ef06d6471419e833f068602443a881af01fa116c6ea81d1088e0634271922281fb0cdc14c82970d86073c0ae408d875e03a43aa840b012a1d440468cab06d63f6c8e2833d1822349424c83430d8e11cc07e8f79053a15f448c8160811b1d440748755012a03bc0728341067a0234433849901fb0554048833f0292126c23888f919ce1c646ec80fc82ab3de40a4c64719d60c8a046c09501d203bc433849901ca0d040488751075e1d5404681551ef211cc27c88a90292055c2b7415581d20254077886709321d443aa80e50682024419e833f02aa026404d80f71bb2112c07e871914ea297c220800482ab0d9c04a840b0eaa03a41d7875101de219c1a0808d02c60a5400c833708b605541504295881603a404a8755075e1d440778867068202340b1833f067a025c0f48703237a193c2f5849b1bb2115447c416384be0a4466c8018811b0394048833d01de0ebc20b833f1ed60f7c372857d0fa6193c14a816301191f4e24d847111f2339c6ec87d28dcb3de4327899d0119115607e871885cb19247ec870281fb23641728b37222a1112074c755012a160c07480f986862ccc1a08b4e81d30cf43a88755012a115407487510eaa102c3968095075e1b941b580f90b2a462c07e46e58ca60bd4112828d0bd71cb437285931822138c33f867b0bd63c82372c5f501fa45541a1801918ca024222ac6e51bb222c438c88d9166e2e0c39f833f203240dc20e859d142103a63a8845501d20d0419e83430d8e3de41918099244e31e2074ca95116e06ac0748c270eaa102c04a83af0d1a0d0419f83671e423de48c586c30c8e1b2c4ce845b06522af44608708957b2ed4372499d83b2343245bcc27152a102c1d7836b238a0cfc1a18f211ef21b0c32581e705122db222ac7510eaa102c04a83af08aa2a5461388b706d6471419e833f06863c8436181e7035e07440bd845b1bb22dcc14488b10c921b2c63e48b7812a1d5422a8c27152a1d441d781a701d206ac1a0833f067a0d9c7908129231617c46ec8b7311621b0c0ed8417176d1b0e00c922b1d55115622a87510eaa02541d7868d0d8632ec118833f067a1b1c45b9067064522de8649227095e164c3238dd916e61b2c02882ab065222c46b691149163276c50e8a4d147e0e540848baa8d87349445b86c288ab1d4427d84f90d6e11548c086c688ab025435d86b709f21d4422a46c786820d0c8a44455867a1d541d780511142006419f81351bb222bc5b98bb5116223f442f844b0c0225d2049ca4f0102294a048c0910125) (ReplayFast.packedGroup 6 0x313c52440438086056a411d0b12119056e358813781164152021c0150d6232646e3868d1a1a010c3ab81370aea2cf46e44137802a04dc5138a6914d6056c7fe8d65083a28541a4c3470692024209bc015104641a45178a77149a2824577813711dd208e00a8d3b18d902fe36a90031045010e64c8d0d002a1ac404d8757096e02fc2fa8043118b29dc8018a692172208e52591fb1189010e64c8d0d1b8e16540be8091068e059c00a868d0086289c5358a01142a10744114043993234346e380150d1a31b469d8043141131b65178c4f144102fe2ba8d1118da0d1c05f4d3b8daa324439d8a8f0b7e16546e4817d06d20d1c0484ab5956a0dc2431c863124d346e0be80909a1b138c246919c99e729cc5028a751456286420e83eb1ac92b0e5618a08995f005435887569933371c646c17f18af1664271855096eb148c5ba455186961542624c5bf155514e638985390c35112e176844a98833f1c7e24c29884620143a04bc784260d7a5d8c653011a389a5d0c09503a92e461f2918c97170474594455f8abe23f24d6c66b13592a9601b89811eb126b64c08f590d0526262ff838b1c69233e10b8c28913715e41df872b16de1d54152834d0696425c7bc856f1946150c37e80371a361afa3d5c023096232123bbc57914fe1b1e1a486c6870b453c7ec9227070a36ca204c40908b51b1e1a38f788d2f07648a7412b8af204ac04582a5023e234412080188bd3022c3958597a2d2150a287c33d14390f1e08f865a852b203c34b8671067e131c673411f8476006c3aa86bf023e00dc00a8755045a3d8c421422da09a0a6c8548812823f0ef43aa801b209a08ec00a82d3108608b4579829505360f1c8ea88fd11f631543f1811f189e296a08fd0a91f060d1408f42958eaa413414a43c7802a1d54421904d0e2e3fdc14d85cb23aa23f447d890118b221b43f1888b209e0fc4287857b0a8611d41e3450f870225c41c6810911361bfc6b58dd31bea1016250891685370a6c538422d86821d5400d82d304760c5c19e80510d7e2a9411685e9080a152c8b9809100f2135c7cf850f015a454c89f85968bd300541c089711fee11d43358593067e16fc62080151086413468485e923aa0f1c47e45e9802a161464d8947130e48c453542d38aea2e2a14aca610eaa005453b82d3052a400a169d06519222aaa14ac75514d2005453b90650b7e378424d8c8d173508ee00d87550caa0c6419b805104760edc5c886bf11420b4c14a82aa8acb3bdc3104295868608b400a8091195e15942a5846d0b261eac14a456581ea150403c8a8d015a3e7a169c01508a60b94144836b0d8e32bc440423b80360c6419b80510aea19541de84e704c2195400d83370aea0c6402883bd09ce096c11e826f0eaa00542b282ab041208ec16985e914e2276c5048a6314ee2874251838d19d22ec41bc45e98aea00543aa904d0eee26b42ba85e90d9e233c4098a428bd315d44d9893b13aa291c50b89890212204c1bc86dd0b6e17a42da8aae919f1b3c6078ce88eef41345378a61004a400c3bb456580360cdc2ba8655063201441de84e704b608f41948339002a1d5482685650aea26b446789898aea26241c689d51fda3ba24d6cebb102627ea467c5750eaa41344c488cf13aa3ba42e591569313285c7f68a0e919f17a41ba8379083a042448e8a47069a455c04885bf22a517a676f88148acb276c5048a1d09461c441c6921306f1139e1ed88e482ab19541d5815487f3316c1bc43699932283a19bc3bd12290c662bd82ef87822452152c57902363a6200dc01f011620cc0458655002a1d541fc801b04c20f6c15283491fb2486c177401ba08a006c5fa42ef8caa098432585e91c09006e2d8801a854b025c04c8703208a2fd480a8b9519e644943009135221e1b3c6868a8f0a4637aa0c0c65507560d1c0288155978e2f2c177823a803f0a940458655077a060446783191742008400f8155002a0fe411d807700e6139c6734319854a022c2f184b31f22426c2ca4181877a0cdc22c844d054a05540458655002a0fe43aa8349063224541b48989064600642b2818103b5262604584b32192426c2cb4319863200944ec8c4914350a9600a808b054a233c01186551ef232cc8d8864b04c2315a467c755002a022c0aa83f9208a15fc5fa8ceb063334ec2d88988854b024400a808b0caa233c12d86490e060c6402882a482ab022c32a8f6f02aa0da42bf4155802a022c1a186c700463dbc32a89ad02aa15fa657c01509ae32ba624d003189134ee8228d3b222a23ec3f1904f004a276450d8c49982e31245254d3b8b9644d2629c34118a53486521913b148d33ce6798a168037006c66b8a1e9a1b006c66b4cf3942644ec5064ceb8756245266bca3f141a44e468e4cb7826a17ca657ccaf24722482659c4b10c8d32be28a8703239a025c915429b853629aa23fc32d08fe39aa655c6dd05bd25c64b889da8deb1bd437b80188a07140c4ff4c718ad215bc0eb8da10bee144c3414c6583ee2fa262bcc570e06026463c4c579f561eaa629c33d06863de46434c4b91f6211c5908e3a986712d423880231b89304625084ba828b1ec40a24715883a1c525e0cc950a91215e81b8a3e824b282c0928a1e8bb73afc4ff450383fe27e2276c50305721fdc42b80890bb613b244bc89711812efe2468630976b)) (q (ReplayFast.packedGroup 6 0x3e9c2719227196d101639b88d7143e1c041de865506320b4c3aa8051145a22842d08a23080a0cf413084e70692343417244058e0219541de831900a222843aa8a2d05a628844e489231336258c505891d080a025412486cb0d9e28a455c8c330c8d09262e5876d11fa23ec47f890118b221b43f18cbf111600242ae8559094214bc5748785122e1d84211824906f92ba63548b6b0e611016505891d1442172c4e489231336258c4fb838d0f1e1db447e88fb1202316443687e3111635ac2ae857108091e3e39b87010d96191c324849b047a1e3a46bc537230517762ee8b648e0333fc57a8a271a96278457483a719e62724380857511ad31b60908b2895d335944e48d4b13c2289c66885750e0328846368ae90e01334657a8cd10766235a668ca271a96278450589f70ea635944e4838b048e31b42ba854308ea2ca473580ff19a221126b2ccf315e9352e1de8d4a9a9b16848fc4d4b95ea195c5a38a210ea6153c6368a269a7b16fc6ab4af58ea62bd45134d3b81fe37ba679ccf319ff287c045859d144533ce1df857b11af1d5451685e911ad33be8a1920695eb2bd4676c7551459337e7578a2099bb08443f08b22995f2cdc68f4c998a163262652c7070e223ea464cc303114d322e35282151cfd311e26c8c80967b1a3c3008c2e8acf16fc2b38f370e752b5e069835e8fc31c4c72946c58fc2094a23dceb70c3a186c108847a8467371c119467589f61b120fcc6750cee1b4c36881f8958702442a54abd812a389a4dcc7610eba32c47ee8c46919b075c792487f9db6039a424ccef22391e6e031884887f7153c1fd46c380461b0a359c0151199112e00a915e887b0054645429f83a60a7a1e3c6ef08950d3e1e38168830b32942a840ed8dde1a0a048c0ed012105de0bb80908243048404840e381c60242073c0e7012103ee0c280908193032404840c381860242060c0c1012102be05780908043008407d418b8042062a0c4c02103110636010818c82530084094413f867a33140c04045963a27c201cc9b9069e14dc358882f14d201b452b89bb1306250c6e3818f0d1a184c55e86cb21721b6436b859f008a15dc4ec887f11b62384471890b197e2ecc4458711065210f42df85ed0bfa00e40ee81e1150a20dc558884b065e0b6c16e813f13e20d6c2048a06887b1ac485c86cb1abe10e467f843d0f3645ba022c06d0d663b6c0228551096e1e6c2f68efe957b2fbc43f479b80da1acc61d879b040e1a2a204c3af08111d2e065874a93731ac44178a7300da295c4dc8719149614ac46c8b83217502fe05f8a768417026c04b85f3041526e652b85c11495155e2ab8a588c873034321482f8d6201b4545834d869a195c169806d0d621d4c0ad85a10ecb29645288c4f14811ad655e8ac2878327f40038a22869b1d4c1a6834f07820e9c1a286b50aea150c311872a8d6b06fc63691668bf30d14511455b8ea61ac4245c06d1815111e4f38ea914a10d361a687530d620f042458a77140e29a450d89f12172111a245c7530d620d3403683c10d1a06fc6058a8b09161cfc47f8cbf0b42155e12a8a50891701b46ec85750a86188c549848a869b0d3c3a986b100da0f04346834d20d2435466f88f111d232fc59b90db0e721c1a1a6c75300da1ac4346834b069a29dc5348a572172155a1a6c34d1815155e2e28cdc869b16845288c4f14820d342ba8edb1e85111e1c58ea6818f031c09443fb97a61dc21e0cdc70d660d3c07a83b3080e0dac1c1c6290a950d3e358806d15150d0e2e289e682fb17144e7415b94ee292c53480a714ad04ae53b8a2d1436292c4f88b8f13b101b600a8c99008632bc0ad812b00d9056e65780431932005435a8651068620bc1a0809109c61d92095cd0d16d903ae37e9222808700543588c99008604ac686834901d60e0c539903302b6281a075c04302561ad464c8d0d069200546e38651105e155c1a7817d01d616542a38d11137217e21c1c6b1025632646868349002a371c0c7868d078204b48818577088e09bc1fd8ad7070641c4159871911b623643f18b37162a156a56bca751fe233ca1c1c71d0706236450489fb21ae27d21fdc923133628ac51789f7141628841c787191026341c47086dd07e232fc2da83fa888f40ac0df906920d637744b185cb10261c6c37386db0dba23641e58b3703710f0600a812b193234341a48dc7031e1a341e09069205606fc6e889231336258c4fb8a0b0e36341c46c83f1166e1f747978d7f0b6a2aca1e0c6b500861acc3588f7b0aae1ad464c812b1a1a010c6e38447012205f407585950a8e160482d8f67224104ae3588ced20aa1ac400a8c99025641da0bdcaef1fc504ae64c804302561ad4328882f1b8e0904043817b066e43442bf412b82561ac464c83c0905f1384378882f1fb10f0600a9076825733b402180150d62326435a86b31ef63f940958a7714e628f41e08fc10e5609042238087167a342c4dccdc702f626e42ca867b20b6380a223c4e1088d04ae3588015208a1a343588c9920be23cc44588e9166e04b46e3818f0b6228ec50f8967025628c406b89550b96151456b4ced802a1ac46764b3d94fa126c1308cc514962ebc20b811882b729dc8588a1b071e1c7446c8b37153e1cf41ba86cb026f08f46fc4043802a1ac467686b11b8e010c09b8015220615ec2bb8a7514ce) (ReplayFast.packedGroup 6 0x230445f889915f236b4504847522e60a524bdca710f5a1d5453b8691147e02544bd89f30e0e230444c8cfd14c62be418b8a0899fb0efc3d68a3f0af61d5453b8b6f0bd2373267cc543006e3b824bdc7ad0eaa29dc51f8a71063229ac30386910536346452688bf0dd609645314107820e040c54447ad8eaa4072360c47516a50dee3a98a58812b1d544bd87ad0d82050c458837b0ea6276c3aa8cf914120254713811f181533e63608c4b149a1eb40a186cb1816047c7018a651bf246b424d8a1d047a192469a41fd8c5e07f470b437b82861eb436588b106f6380c24d8c4b0d821d543a991ad14ee29c44c38947137e276c4f98a4d0da61b4402684c3176633dc44488c1199e334c48b8a590c9316fc2c9437b8d820dec3a989da86f71b041bd875313e50dee62587ad0d82050c365804d06f61d4c50486470c92126c11e84c3108a2a7c19e8ae9949a401450e437b8d8247643aa8c4b0d820dec2d0875314ed0dee64d837b15d2295a1bdc75314e2261c4a38a4d0da61b441bd8af898971b0467c8d9d074e0efc1de8c4b0aea1d4c3aa8a711cf629dc4ed89f3209a1804375804d0b42211c52c84c3093633f26cec143168e312a67cc1431dd61b2c0a187ad0eaa380c24d8cb30d82312c5a3875307660ef44ed89f3009a130c42387e30aa2423a625c75512f71b043a990448d83050c360897b116244e24bdc5371b411b0639b86cf0eaa29bc36d86dd1b3a3aec3608887110a220c67b87e3166e16dc2b8897b15de16d412492250fba0d1450b497b8d9e1d5453790a90d961a346cc8b531c0611d474746c18d9e1d5489287371b3a3aec17a86cf0eaa29bc854863319f227b41cb8da3209a39ec10b8c4d07e60fc436789b3127625ec36d86dd122e174439c85cb1896489458386c09b471cdc75d86cf13da1d5453789b3127625ec36d86dd21521b2c701849b009a130c42387e30b6e15c448b85d10b6a489267cc7371b3a3aec17a86cf0eaa29bc4d9893b12f61b6c36e90a902861b2c1698a4700a2172c48b8dbd0ae2047c1d588ef1c06285c4368cf89b3b1b3c3aa8a6f2152050c3658d9d13da1684529811f1976380c118846d157a2baa6cec1430e6e0bd41d986cf0eaa29bc4d9893b12f61b6c36e804d1b3a2ecc67b88c1107e222448b85cb148e2d1c6d0c6cf0eaa44926cec14321521b2c6cacd6f09851ece3678a5282871d543d9801502861b3c3d987ad0ca229bc35f803723b6448a6c8c8f111e632fc4458711065e245a3d9c7b31b7a29ba3d9c7b30ea6451a669c5c11e8e334a3d9c7530d9e37323d7d0a714d51eb685487ad0ea6429a3d6c75314d5128e53486cd14dd050e8538a6b0ca229dc8228dcd028600543aa86bf006e3d8c2a18a4d0af6276c00a8a710da61b4473d811f13e61d5453b89bf128e261c1bd8413067a3aea1bdc5b50b6e2274583888b117e333c5588ff9122d050e00a8a710da61b4473d8601023e27cc3aa8a77137e251c4c386bf006e413450e8d910a96150c06584a30af6276c026839102861ebc3d987ad0f622c1c3f18cbf17662a7c44386ab0c3a1cc43888ccf0986245c0d182711b4a0dea6c8c0151b071d548224cd7a17229a23d5c6510f55052600a808b198a05225a9c6510c5505ee19e8a0882930d144a08248827f15d42bc8d83003e16c466b401f8e5a3c5c00f91e104924114045813f1c3e107402881491e2e478412491230d2224945a9817a82933c5c8f0808b0caa09045b585951a160324100825b1d91007e045865500a20edc450814916d6007c6c6cfa716d9335e78b91e10492022c0df8d8922461a4466b4d8996da314c27184b11daa11ca6c1c5751e2e022c2bc813f067a33fc78b43ab87560984450876d05c90bae36782ea97a72a745e94d4d9a9a15226bec7070e220b6c1818aae9aef23c44798cbf11161c1c38882db06062abc1988f470ff6173465240b381be002c05945d98db6176470e4d758212126c6b6cf8d17b1359e43380f51acb152c6a6c48d16d9352e5df8b6c9a1b1a9430e406b80ee1aec0354cff837e47841244cf3992a4204249854899db06b41f14c138db2304a248c491138a0e444fa4cd588da385a668c23d199133367438248996f323c7a74c5b8fe21ff2619c5bf1bc11bae583861b0c6f11d47b145d78a56175c0838558861b18ec18686368bdb17b437544198a2e10625b5c5e70bc600625b2cc5b16292bd60df824895d3005453b4ab9886a10dc00c49078e3a2ce45b148d797be2bc410c86208f6f120c3898f9d17ae08641088e4509ea2f7a3c7c5bf1f4d1c0632981688dd30e3c3c145fb8dd22c9225ac38f07e63352202c06d06920ba431643738af63f4a124c373145e101412485b519d910162db8cec86e700546a68a22849333b446b8a1f0e02168451182490af60efc2a38ae90a8509264e488d7143e1684511840513c21c04491899b12c6013455c8a0b07220dcc510891d2142092451486cb0bf6152c06590bd120e138c270823d096a193a2fdc8d7143e1c042d08a230d961cb44c081cb16da19443c74373872201346888f63019611d47358845109e2ecc59b87b70eea22240a381430bf6333439d873f0db60dcc48b832f05092ae646b8a1f0b42288c38083a7157215d46888f6315d32dbc89e4ab98b42288c51090a114520d241a38fa709c60b6465b476d8692)))) (q (q (ReplayFast.packedGroup 6 0x1f8c869824e810b02140ba424f921a1f8c1f5873715de1a3467e890b078a168412780070cae0b4c3b28b870a96123c2468c690f9e18b46cf85f521dd31a667e87e307d61cdc2d08c69000e195c169876512162bbc3468b870a96207c8398d2702ce3f52634c7e30b422bbc3468cfd12161cdc1f580070cae0b4c3b28b8716e3152c5b7c48d0691093e3f183eb0e6e16dc2d08aef0d1a2cb440f8a4f14b624cc8278f9b1aa215c43e384030f721fbc1a483eb078a284c86e8d27083a23f45c0916d18b22f64126824f057524363f183eb15de1a3467e83510b422dbc527904f08060d24509841d0c16001c45882d3121a2d945214b6f99fa1944458805119fa0fac48587e30e6e2bbc34686510c5a08241ad838916e22dbc1b0802b0b6e0f142d084f50a6e2cb440f8d510ae21f1c3b487ef0f4602cc1cb838d027631a46de9073075627b2634c65116a61234702848f1a0228444ef83690f9e416c2fe8e0318d2220a680c261080a279a67ec5b11e2e1f8c86987e307d62bbc346808b078a28d45a986510c5a461c6a94b2d9a02032c3f18cfd132e16c44cf8b2d136e242c3f18aef0d1a1a844d58d3f15ee08249038c989a7f0e344c5857b0a8d34062d8899f165a26dc03f807d00f6016402a805712161f8c1f5835d071233f44cb838b071a263c4c5857b06321d4c1b289bf152e362c4d54cfd87d616845778d51134e1a344d98cf388060d22596c05900aa01f403f805700f62cb48ef8cb78fc6434a64cc5a1134d2f462e589a2965b16c44cf890b0fc60fac2d089a715de1a345c3854b08ea2cb42a5848d071e0d244cb4b8781960d841049206965b1c6c4708bb319812b4630b8bd088c7118c74541478c421874240835b1dde051c16e8bde892f125c73085988b9b168c081884888fb0fa411141178eae11f40c7806114ea1c6446d8b070c3611d430e88e31116238465f8613137e261c30f8707060606742d185b30bfa296451f85bf0a86045c5048505042e15dc1988a4d0ff6173464c41178e5a102c19e918d022d11f653a871911b62c1c30d84f114ea1c6446d8b070c3a238465f89bf128e11f410b8d7c88fb29d438c88db160e187430d8757141211f423c833d143a1c6446c8a9f11c232fc4df898715a20e241d783b113e6276c3ad810106f209c430f4ad18412102c19e8a1d137e251c4c3836b019603cc4ed8d7d0eb604045c3447d94ea1c6446d8b070c3628fc23e861d11c232fc4df8947130e217c294875b1af91f3e11992068f9304d42f985928c3f1c642adcb2d0e210eb630287ce83371b4454841478336067c0a34233844e08bc03c8d1b0b2902764f983ad0ab6276c30f8a09046602746c186c185361d54605833f16da138c0e5917319cd08ce1d989db013a19445b7829b046615fa04eca6b067a0272119c7c90465187e14d8ad1196e27cc2ad89db072e0d4402683ad19e61a3430f884f0eea1b0453587ad01391b06328899d0c5a08f47d8461f8ab6276c1d68a4d13e6187c3608e6a99e71cb465b89f30ab6276c1d68a4d19e62134605861f1cd601b4360c6c114d533ce3968cb706a2231c605870700da1b2c8b09206996f27cc2ad89db14c61d5453b8397009a26fc4a3898712f2302c124880b109a13142618475093631ee476855090171a8410b8397113a231c4058d010c3a398c41f85b70c0a12043c2835f019a1d8262fc65b18f52ba624685508ab70a6c5748d83062e15ec1d6875514ee41a41e2855b1ff6302c0e585428ab72ba46c183170536287450489f307160eb483483bf0af629345b78a6b0ab6091c2528551091a152431880cb0412239c1af86851a7e2022574cae91b0530b60fe899c971711d479e4ae9862e1eb61a290688d6b03cc6a643ad80a61ad42bc87ad147e2ba43bb8b8b18e60eb4718810f039a145c2fb834523392ba656886b50f5a28fc18b8a0913e628741c5857915d20efc5b78a6312f2092444d8dcc95d31ad43d68a3f062e06fc7fd86b50f5a28fc18b9069147e15e4561cedb0aa11f9e3aa874981162a2a35ac755208a1ad43f38de10aea15bc0918537074e1d545a3829b14ee1d247928c2d1e9604847f78c0a8e93153c3a4865a8fcf1ad47b1846d06911ad64ed89f3143a0e445618ae909361ad4535824718be27cc026829b0ab6130c318884f04121f9a62fc6b5163f2ba458f8d108d6b2b0c309857516de0a6c1d986b495d315d45744ac38aea2b0c574cde10ade075c64a8d10958715d47b18d110cd611b484b90bd12f71d5460548f18aea37842b781d719e51ad65048a630ca21ad45b7409d943a29344788713013923c65268a1d094a091c5fb887310322ba228ac6850d121454272450f996e1c3a14aca7114ee1a4414a88f1197e0254383429b852a23c465f8a71012a1d5468b8a76852b1eb451f875512f6276c14a8cfd1b3a27cc026809514e229dc3488707118233dc261849b098a11d462a8a3f05361944535860718be143a14dca7114ee1a44561829b1ec62932561d1ad0c5e38041158ac29b3b29c453b86910cae0b4c5268abd053533f63d68a3f0eaa25ec14a861313b629c453b8691137e251c04a8a09211e15c42db8c0b0b6a019441d8cfd13e6195c1698a4d053646b468788810a9533f602687072222212a14aca710f5a1d5453b8a3f012a298c2d08a59023e27cc30086910e0e) (q (ReplayFast.packedGroup 6 0x1d544db427b869a184c13780a50e36238465f87e90e220cd40dec68d1329044e13d89b70eaa06f402b805900f601f403f80550226477c05289bb069a26dc3508711117e231c44585a1134e12a44c9838b121a265c25fc345133512a65b6878f1be90d361c98399132e0cf44c941bd84f626dc02b805900f601f403f80550226477c13781bd066a1eec460834d05371d544dd41bd84f626dc02b805900f601f403f80550226477c05280a1037a08f414287bb11821d5457f89ba837b028414d87eb0f76213446084c3093606f2245c6cb06e10a6e13d89b700ae016403d807d00fe015408991df1d220cf44cb8b6d05362ecc67b888911820d344dd874f0e4637d404281cb17a10d360528afe85370cfc4cd80a11982130c30c849b0c9e3ca404286cb1a3909ee089871704de197a0e5c4b10c9e15a4466856e832f029430f4113822619444db80a50142065c4c983990e3e238465f87e9050a08f40decf3706e1065e3288197136e02940d0c0a10e3e238465f87e917663a44262820908ea34ac31841978ca226dc1c9833d132d044e32889b70226264c24d80a1067a265c1c981968227126c4db8399136e0294050871f11c232fc3f48bb30e223a4425f868d0225065e38f8b01098505ee66a91d682eb254419840bb80562ee2059c72d010a1d5a04ec5510696138c3594085813a021419b8d830536021404e80b314c6195c1a68ac881671d5453b86a114d617fc0598a4d1b0602142a184750c3622744268cbc816729ac6c1829b010a027416987550cae29dc53186a10bfe25ec2a18aa518c61b2c6074085813a021432a8d830aea02cc5048abd0d8102ce0598329010a02741de86550eaa29dc6c1857b00a2276c29b8bc50aea0d4405d8a6309ce1a84388823d04c2230450e8c5902120e341bc40bb816602146c1829b013a19543aa857509162d4c316848d05123812059c0851b060a6c04e83bd0caa1d5453b857b00a2276c29b8bc50aea2f2c15582a9143a082411e8109016628241c683791022242c015835f145e302c065854b1a1e072a059c0851b0615d404e82310d8102166c18537178a29ac2bd805113b602741378947137e0a6c3aa8a77016628740428a09241e298c3508c0b1b1a16fc83f886b10de16d42db8b07197e35f45bd40b382f6360c14d875514ee29ac29b8bc5094a02740598a630cae0d34315847509760d14423802b145d02ce6c1875514ee29ac29b8bc5094a02741378947130e26fc3508345145e2434577884711de2ff444c8d7716f5021653589db143a251c4df8537178a02144018845143a12944ed838d06a20a6c0598755097629dc23a835d07d628bc605854b1d3e315a059c0cb158102162528109071a2a7c5c1837917ee358c83f827b235d016e88f8c44805b2cdc06b402b921a2cb440f890b0fc60fac5778d510ae213d402d8537010a16142d6802d06b60d8401587690f121e8c3fb80b30736375a016c085103e1f8c1f582c31aa215c457784f5165a16b401687890fee1dec2c687d706a2217c3d38ad0810b0b0c1a887a7010a14543f18aef0d420fac2b88d51103e05d2042c3c506a21cb43f1890d05862bbc34686a107d6016c29b84f50ae23544596881f121624fc52a8f8914be40ac20187010c5a08241ad836103421da43c487a30fee02cc1c683491431016e3f18b2d121a065c49f82c3147612a43f787b90b7629d426083eb15de207c485899101760d8429d80d3010a217c02d83d0832f13043f182c315de1a842b883eb1aa2207c28a81bd147e26440bac0bb032e43043bd81f3127a1fca05dc02d0fc62bbc35083eb09ea15c46a88b2d103e1da43c487cf0f7e1f5c3fb885f043a1dec05d8174837b145401687e315de1a841f584f50ae23544596881f121616ec25487890f721fbc3eb877b010a0d741cc821d001605d60f989a0810b1f8c2dd8aef103e14ec069885f02ea06f404245158fc60fac161872d15de13d434685711aa22cb440f890b06a20f141ad8361073600ac0d087690f121efc3d187f7016614ec069885f010a016c8478a5919e641c202dc41f0842016c4524085a2da2e9c042805a89831f8c1f5890d05862bbc27a85711aa22cb440f890b0b0a169c2d688d3147e249c4b387690f121e143d187f7132213041ad8361073602ca260c7e30b5a2bbc27a8b2d103e1454260477b87d60f44860830717b513063e7885e81bf25fc49f8a88816b032c29b8fd1016a11d42a380df025a2f542c088e10a9e2ecc3cc800f0982087228ac58d1c7e07cc86042c38b421cb400a87e3151614dc4868dd7196e2bbc27a8b2d125e16dc161839907361aa455887850e321dec41c88e1009e2ecc42542c38fc600542db892f0e5a0fac5458cb71b2614dc57784f50d1a2cb440f890b15ee0d7417187890f0a2f7c3fb87a10f72354452980b31a4645e4247848d05861452486c29512191f3e1718f1f15a10a5614a824f002a1f3a5c3c295049e1f3e65b8a62852b093c485872d0f9e243400a8b87052a0054045857b13b6027432b83eb105e481c3158b6f041228741c6835a970f243400a824f0f9e04fc04e865712161f8c3968351078a41142bd805113b62e1c50e838d15ee0824847806d0c592e1e00a83ab0139243612787531b991a5e91386968f9f093c2fa8753013917d61de8d8a88570e342158da8849f) (ReplayFast.packedGroup 6 0xf3c1ea8195170101063a88a1c807f079c3728177035d00f601e80a112fd00f63a98987007a25ac2e58041007a29e44b5403d8eaa260c01e89730d422d3467b88c10b621c1c4b386cb189626b47b1403d807a0e9c0528635007a01f44bb8651007e0edc629403f80fa25dc3288755130600f41c4895b0dfe2044486824923c215441a5807f02f500f603e89770ca200fc01e8b47014625bc00a91e1130e258c059895f17b2251440a40b380fa25dc3288b47014605244b740a380fa25dc3288b470b3a259a050c71916022d3203ec07d130e00544b78751014101f6051807d0e3225fa051c03f0082238456787e480fb028c03e896b0c6600fc02086d50c7a2b3c47f873b0b7e17144b791d3011502963aa898281471d4c4c3407f8aea17d203ec07f12de01f4050c5a1130501f603e897f00fe25bc295854f007a01043a789871bb2157c3e9407d80fe25bc295807c80ff00544c385cb00fe21b447e8c6680ff00544c385cb007a01042ae407d953a24c203dc047170639d40858b3716ea18945be40598492443447e88fb18b22434411405788a60aa4155825b19c90156317846d15d500ee2f68fb28053011c014803b1565011e02389b704f608e44dd80b3131e011c4db83bd0e6e011c4db807b00fa015c03f805500b202841b280b3131e029454b86d51356362c09f878d0e1d02860b98335134602844c98197067a265c20e833f1335028602389b70166263c050899719d605cc11c89bb0e6e04fc442824f097d028619a89a3047226ec0b987370166263c02389b70142028c1de834d063224544c5813f02120e340a28886869b0cd44d18239137605cc02389b7133e0d344d391e11336243447d8b14869b08e42d389ba866b08e44dd80b3131e011c4db8655077a2d1c4814239808e0cd20cbc0a308861d7c5c94047808e015c02c807b00fa01fc02a819723be1c6c471888b11b22a7c4708acf197e029455a87110d961a844dd8371135e10044df82390e7237d211cc047069a265c11c823d06e9100611c80b3131e097c11e834d132e011c200848b882e0dd2200c2390e9a3eac28a437180ae016403d807d00fe01540cb91df047208f45cb848a832f08e41a68047032e100427a89b30e36238465f83710d96464434244f580f601f402b807f00aa01642008365047208f405286cd162e2ab2200c0470166263c0cb871b11c22ecc3298f8f1981065e346819685371b34721423989ea011c050871d11c22ecc72e87630b7e011c38e88e11766238c5c28239135602cc4c7807f00fa01ec02c805500ae3da41b28cc108ea10044cf859d0536326a200c9a3008e028405185690aee152c3e5898a8473268c02380a101461004261899f093615a42bb82390ae50a6e023829a8a2b268c27ac4430ec50d3619e8993069a26ec25f8047165a2d0a260c51715710d361a6848a888717042e58c9a8803011c05084831669011e059898f080226ec3a889bf069a265c1c783951326262c2058ab50d9e1b544d989af008e1cd21a6c34d16d110062008993071e265c2d08719193623841a6ccbf17660d32200c0a500fe01f403d805900aa015c30f84f50d2248921a6c3710d9602cc4c780a10daa26bc1308e70828710041a440b3828626dc1a6817300f601f402b807f00aa01640598365028626dc14dc6d51c560dc211cc0ff088505ce2458173137506862e28aaa82870a6c0a189a300f601f402b807f00aa01640598365189e05ca0a1c14319ee01ec03e805700fe015402c80b306ca02840d089bf0daa0dc445e8b370e76168426185bf134e126c6f0808a83431cdc0b9c5a11935050e03d807d00ae01fc02a805901660d9405288c10e1e1b5413d411381b22f22059c173132608e44db811300ae01fc02c807d00aa01ec0599225014a06840a1423982e6264c089805700fe016403e805500f602cc91280a5012a050c32882391d220824317862d08ea1a3466091110e15122e3a889be82e70cf44cb833f1336015c03f805900fa015403d80b3244a05cc4dd8751137e1b3c20e8925191e0dc20b9c33d132e0cfc4cd805700fe016403e805500f602cc91280a502e60254348870d117a2cdc547827b8ea626fa0b9c11300ae01fc02c807d00aa01ec059922502e626da089c11313260cf44cb827b0722262a13dc11313260d344db8317133e1d542d889ba82270d344db805700fe016403e805500f602cc912875513761a44089423991920dc20b9c0a50d2208e20a1c07f00fa01ec02c805500ae477c4a5817315f1044e059838b072e265c4c58777134616c44cf88b10ea6050c40989be816709ec4dd8113016613044db80a10e32238465f8bb31cba122c32344f58e32238c4458df50b7e16846c689a6898302941d987530e5604fc443888919ee32fc388868d0d4226ac5a98475198104fe4df8df50b9604fc4d140b384f626ec052807f00fa01ec02c805500ae02cc8ef86a10e2209ec4dd89930166230445f87bb165a252c4cd838b068a265a11cc55b0e3502ce059827b1376044c316806d193102ce13780b3040208e2059c99304de239c05981130402385a059c62904f626ec13784f5002a02cc5538551098113d634286890de23c8a260c007133509ee089827b135642bc1048755136e133c4c983990e362bf474844a9a15e1ac4315914309ee004a13dc27b066b))) (q (q (ReplayFast.packedGroup 6 0x11d47b18a411bb2204c78c86dd0d6520860428179149e295c54b8a510d42079c33a8a330af622c42848a410962072c6f086418c820522284c8130d9626b42a1402d867e079c0428179149e1d5452b86a10cea28cc4f3892f049214245208dd910260a9c36d86ad062e273c3e586b30dfe220c01683648d5b20fc69986ac8a1305e452786a103ce279c4978575062e273c02685090fc61ccc2db85b505320a9c2a18475098a211467b8b371182035c38387658db61002284c04d108e221445f84c30e0e20fc796849b0a1230cc35946eb82f2293c3508a531342428430088bf0dd629023a0c6ed16351c8e07f8938888f2cdc5c187411ae220820f3c7551516079c4e7831914a205e45278753010a2a5c223437b8efa0dc219bc33d13f9079e19b89fd067a04b40f3837b14820ede58f8f6286f7079c3a9854f0ec9079e508812d066e27f41db8655168e29045f5844702f2293c32a86a10ea6021440986cb067e191c0f38248866f05e4096835106f629440c08a110caa0cdc5208a4f077a1d4c3aa80851bb2295c02886a109ce204c11e86cb1ade34d21bdc33714820dec0bc8c51149d0cde3aa857514ae0cdc5288179149e2a5c1bd4675888e1cb429b8a8a888f1d5452b433988e2267a155c3b30eaa195c118921700a20cf41558ad5067232ec71381630ce90a9e7968c8f12a905e63aa8a8b0ea602140bc86570e462b0c12482a7000e27f2153c75302f219444bd89cf010a195c12482a707f30cf450842a793ce0e4422341798ea6021445889a70aea29043b2817912620d0419f8249067a28445f58c8503cf107424d8bce82f31d4c4d385750eca02145208dd90e4e22c402889cf13fa268c45081e704920d140bc8a1117d6294c172838d17f608f41fc41e78ea602143aa8a57170e23ec39d8b150d96299450841798ea6269c2ba876513461c9c4588051114227f42f88a41139e02141a28551142204a4246838d0c56371c1538999093612bc7de8019082e05e40f381da93471d4c4d18084934f1d4c04285f50e560ecc4d1ca930781268652980951a2d111e20e8446933f12b4671499b8d1e388a4ccc4730aa1265e04d80970be5264e1b8835904a1263e42d82b0931b11d45ff498b9b52390470549879cd6211459b85a10c85261662a8cbf172e0b7c4b9870e93072c2c594497f8ea602124bdc57b0d6925de19a88b30d5d25ce17f877a92df32446ac496b80da481a4b3c06d19dd258e378868a92bf440c54a495b813615347ec494b8b7e17142c98a54928b03cc6b2493184b2014448b833d241d0f6e12d83da922f3dbc65d85411ac924368a18630920703c40d748d783ae147a469c9fd119b0cfc511449781f6125a464c6cb0d0a231e04a8e94916f1b2c53290a88ed7026c1d18ab90ed5229610983f11e650b9e0c182e70b2910c65368a03071e285a173d14508620cfc2a880230306073409a849709ae152c2a188a507fa0b4403982e71c963f4a453c22d108522960118097059e04d477e84d707f90c1686f8304911f1a7c34e827a90eb292488585c1002a2952424c58f10571d3c2d183128e8737744f78e6d14310d8e3a183628e03236454f8393111e1c0440283709047361451b48159ebe0922405c44304f5037e1b2827a80f72914528898d13a500f601e807a808f011c06f47cf808e1f3a0a3c047007a051a2e6c0470b991fae0238de88f6f00f402387b6820f00f402381068fcb011c6be47d3808e235a3e5c03d008e36423e3c03d008e334a3dec03d008e304a3ddc03d008e202a3dcc03d008e32923d3c03d008e26e20fcc047007a07e223fc047007a11fa23dc047007a11ea213c03d008e109a276c03d008e13b23cdc0470f351e8e01e804713091e460238af08f1f011c43a4687807a011c343449f807a011c24f4773808e00f43b94049808e01223c6c047007a1ef210dc04704351e2601e804715c11046023841084f3011c13c4787807a30923c2c04710911dee0238aae8ed300f48ac4763808e00f43c8406f808e01ba3b0c047007a3f720b5c03d008e05aa3afc03d1ddd1d7601e80471b9d1d6e0238d788e9f00f471f470b807a011c3ad4701807a39e237fc0470f8d1b0601e804713311ace01e8047122d18f601e8eb28c6b00f47224619808e395a2d6c0471d09169e01e8eb68abf011c01e8e888ab700f40238f2a8a77011c01e8dfa8a2b00f40238ee6879700f41e5450b807a011c6f84011807a004227ac03d0eb905be01e804702dd12fe01e8760888700f45544401807a011c5424371807a011c6584365808e00f4453405f807a011c02f434d807a011c3c34089807a011c044433b808e1da219ac0470f11019602380648627011c3c24299808e2ac213dc04717bd093e01e8047105508e64f58a9713d1065e47e8c5510da41fc7c189d082f7074c5994177a1b229aa08bca6b14c617fc08b403582ee28ac5058a2f144e28944f086d5006905de0b9872111b623645838b3721b629ac4da8a6282e7299c52f89ef14ea286436a8247083a320a0a4c1490dfa080a0a4c68b0a2617dc45b8097004609a20a2c8f9053104fe03981ec81732a6c059c73b1aaa2d645478a22814b011c01e881f151e36a420e8e0b1e161e0c2858df1011202e405b87f710be349c1ea82d71d95028e189833a8143102c8c682b1195101fe61e8a5280fb) (ReplayFast.packedGroup 6 0x29dc38b8a8f20663624463426d8ea608cc545826d23c223fc3288a77080a2494537426d84661d4c53b91e121620cf48194259805a18dc4c342338aea17d41198b4711620e9c1d98ac314362d1c1c4875313e215d453b8249102a22d424c849b1df6211459b8a9f131508ce32887530aea080c119882f1ec612342478037096e31c2119c5750bea1d4c53b91271db60d22101c5751585077e18d8202831b42045b6418593e2281c8568397050505f67a49096828f022c32891ad23c2389c9058ce6813b02743a98dd9028e022c32880430e5a46b43244147828e25fa04ec09d0b7e1d4c6ec8085028e05cc19f8b6d091a45cc6b4919c82e7194419f8186828f010c0a3409d813a1d4c6ec409d813a0ef4021811f0cae096402882bf012a00540428bab0e5a16fc2828595091a123c6cb807900b20d1c68d409d802a021402181bf049202740a380fd869619444d4409d813a00540df8249068a0da4021808501fa16fc7fe86df048e05cc7ff834b0aa2123470b817d0e52150a0bec015010a16fc02180fd013a06fc1248ffd0dbe0d141b4824702e63ffc2a8848d0bd215ec28241738c0e077c728414782e63ffa021c5bf0ea63764042804302fa01b44b5818505d2450c12484db16da08cc0df40438ea637648f0808b031a051c0218651205d051e2df8753010a37648f08249031a2eac7ff8fa721a623a4286834906d21d4c6ec808523c209241f58146831b16fc3a98d8d1bb105f639b8dd90b7e36347ff817d031a1a841248bab07d62bbc474850d199a0c640c08369028f10740a3417d8e6e37642df8e97058a05f40c6ca971ff905f62a884e312c6488c8214173952e3ff439b8dd90b7e03f411d809d02e6092419f8bab15f22254456914b05d505ce54b8ffd0e6e376411d80fd012a16fc0df81df11f60cf488641698fe2100204ec09d13c9004600886c4828f1cdc6ec85bf1d1a0f4207eca47013b172c2e08085002a05e201ac7550ea20274205833f01fa1ac454a86b70d7203d419e803501420ed41d88fb903d6240c5b680c50a960574237829708120f7c0e887c9031900d607a86590d1a014401a854b092611b42378023046e151c1d78581028e1164154891104d9051e0d7887d015237148208572806b03d41b5854b0a8e2db41c483af08ae11d42368581035e00d4054885481fb265404e40e587620dba053c173145502763aa809d014e0ffc07e80e514ce295436a85c50e7623fc65f86670859039605383ff0e32238465f80fd0ea210b4158868d01ca155a07ecc8d2319029e04e80a70ea21d5433080fd02d2051c75e8d5513f9051e33087550ea2029c04e80fd02d2039c3a88755013a198405380fd02d2051c0be81bf00a2196407283438d1a09561a1873482fb3064513416980a21cb449f8a6714aa171436a873b0b46167c47f8cbf0e0e0b7c387868d066a0ca439a88b3081a114435786130cb23f0c81540fd813a029c3aa80fd0562463439a818f0d1a05a449f8a0514ce297c51586d50bfe1c1c46088bd1132315459b91ed136a17ec39e84810a7505a638c88e1197e09540be816884ab0954513417d8e32236c46c8b3711c232fc485817d073609544e9417d9322255406b8f2f06ca1fec388919b02e9051e5288a5513fa273c51186d517aa0e6c4c88e1d11c2236459d85d10b9e32fc59b841f06ca0b7c38787fb02e903f6006843d10b5039604e87550e32238465f81690cb2029c0288751028e03f41a180e5031e4632072c0fd01ca0f140be4343881a114c2288fc282fb1c6446c8b371aaa1b542e28b6321b2187c3738417074636020b4cebd0e0d051e2c2817d18fe274a072c71911b62c1c07280fd04de0e6c2ec871911b22cdc4708cbf0e0e17145b1861f0dba1b9c2cf877b03c21f9416e8f33084d03f61cd871911b62c1c07288e3170a242c07e8a5b13d6085c026861f0fea051a07ec58518fe03f46378342813b029c02887510eaa02744d3842d0d1a1ac408b409d8eaa1d440b489a1022e1a3439a809d081a114c2288fc320d1029e3a8875512be029c53a8a6b149a1c6447088d917662e0c65e8eaf08ea29642a580f1152a02748cb901a814f257c3aa80a7140a17865008ebd13f62eac2f040a792be04b44d689af13661d5463f8a4914be029c4d0816914a926ce3a887551bb23ffc0b489a0935f1d545338a5b0d6210b407349ad8eaa26b45338ffd148a1c6437388d9033a2cdc2a28c7d0dba06e41e549ad8daa1d546288a490e3235544708a41197e1c1c346901b087b136c21e40e78eaa1ac44d082b10cba0f94207844908a2216c2478f3d0412450c113828d09b2152c06580e718560e1c1608b0c934f1d443aa8a7514b228bc5048a6b0e32236c46c8b07121617ac5c18eaf149a257c4ed839b17ca167c4d382b107ca216c4d5c48f1fa1269e535894714ea298c08b85ff1a261a347a283130e6a14cc25f83e504220d6a25bcc3b096e1464341495f8aee257c39a85430a8e216c24484f72252039a256c4ad1a81268e205808d0e692686358862b091e263a4cfca631eae29c2375c3990dd5208619a88008dd7085c5aa46759d4617ca0f3c1790e3229520bcc753005b02140f3802d0782079c4f38179149e00b44fe8217010a1d5452b86a10cea28cc49786eb068a1544508838b189a0fc441089cf0f760134426888b1cd6)) (q (ReplayFast.packedGroup 6 0x305c525812d1436051c51e8be714c229dc4a186550b3a295c8f08249216205546f684470216225443088830ebe14fc2d78f470f3a1f4c06e40e981d2048412182ef13e1090e05f824323c20afe05f8a8a8487090c137875304cf13cc124424384de04840748a1b017e051c3a98a77140e0ee4395824314ae099c60b827d9b122fd2133c0bf23c209243a9826f14ee051c51e8be714c209f46c48a4b00532eb45258a7720062c5415388fd1202226467b886d1116322c2d784c500e23d1c0144243817e16145454121848604844f84243817e28f43a9808b005a14940a38a6114d217fc0748a7714362f9c13782470486281c5c6838b0e29090e0a383b923c903a650d80e913b1061636e8243118503a60748121877a02fc48a874881d3051c53080bf147a2f9c3a98a7713e201344878a070e922fd42628845166e2a2c8f08d8904922c5452540bf817e03a409081498caa0b4a090c0e9017e0afc3638753028e052405f80e9057e0cf41d38b470aea276453085690ade075c1a38121030a00642fb82670a86072c917418593e201348aa8dc3047a11d45888184857f03a405f81490aea0afc0c6cfbf0ad215bc0eb818c857f286c50381470ea629dc8428a61215a27c40a489d9072203a42ba80bf057e03fc2b783118962425a15fc9f101d205244ec804d1dae032c688425986820242074c75314ee292c05f814913b214dc0a38a61200603a44f88655077a01441ed812b143604240aa833f140e139c1c6823d1a6a1e7c1bc84a1160e205c62c885d111623f42aa85591e8e1f7431287131d3616f4438840082ab286c32a875314ee09248588b15179e23f424d8c591ad904ae19e815481d309bc3a99003149602fc0a489d914ee1c5c12c86cb118e04ac15f8a1b072204241668a2d05ce1544271898101d21a2a166cb651c1504ae3a98a771496400c12c86db0dba09bc0958a1b057f0d1419e8ccc854b21bc4368cbf110e1f1c352882c8257292c3a9802d0a5609bc0a489d9200629dc0a38a6112860db41c881090aaa04ac420886b084a242c200833f140e42b442f835f04db03342d342598292276412c8a1b02120e443a98a77128609b447e8c5910da15742ac895d0a5e14b4121823f08c213d4250840084db1d4c8bd4259828e05244ec875314ee250c0ad873b13b223f447f8cf7197e39ac77d870708ea126c82688ed0691056e0168f4f0a56143c5d68901065e0cb444587c6817f09b44f88753017e05244ec825902b509b61378753017e00b40a38a6114d2335c53b89430c8623f447f85a30b3e261205fca690292051c3a980bf0aea09b462f81ed85a60d1c7b18c6d006e260c2448b9d192e42740f6876b194509b63a98a69017e0edc0a4c26d1436051c5308149063229a42ff875319ae09bc4a182a5005a190c47e88ff18aa1fe465f85531aba1d3c38782df0ffe0cc2152c149129e0c640a3875314d202fc1368a1b14c217fc66b857b14ee047c15282bf1732126c651890921c21a3468e8707145a23044cc889918c50afe53485ff11462b3c62a8b0711fe23046318a8f0e0e28b4346844b0aa109b60a483190ea6335c534857b028e298453b80bf1c6229fc2df849b231e1cea0a4c1490ea629dc18b8345199905264f8857b028e29843a98a77143605245348247172e228c18b8989140d08ce7a3817d879617f20a4ca1b062e281c4f8838b028e2984856857b04660c5c3a98a77143606fc5168a0713e20e2c2bd812d0e2e20444238885117e23ec796826d1136303439d86cb118e425c0be84b1029215a2136ca4b20063d1c2fe85910a860f2c23a8c108467242c644414784661d4c462823314960afc4f8826d143619443a98147005a29dc54588b113b21554084886f0b562ecc3658add1df50afe1368a1b0ca21d4c0a3802d14ee08cc5258a8b116224c44ec8a070aaa0e3408488730b5620643658cd106f109b63288753028e00b41198a4b14ee0e9c13688cb172a098414bc6cb167e0e1a136c6510e5609b42bd8a8a84db27c4328872b0ea629dc1198a4b13b215fc1668b6f0ca22d4c2a58dc701ea30b20a3c23314961d4c53b814704da22c402889d9052e29a415f83ab13e20b341a28404859b29bc5fd8fed11fa263491442bf828e1d4c14b8a6904da22c44ec80510466400c5258a771436042415f8931077a2284503842b145a03de17385511a1e03da15fca1b052e29a40a3826d116227641198a4b0ea629dc4f88391057e0cfc1a090b117e6321215fc75304da08cc4ce81fd15d240ca14bc2330ea602fa136c2330ea619444624147811619448f08753147a29dc1198a4b04da281c5b9829721622ebc24d8c851c4e058c0a34297925a09b6119808b0ea6400c8f082490ca2305c51e8a77000e17d42bf812d04da232c5ca8261080a04648d68b330b2509b6124823314961d4c53b8bad0ca2250c50d90b1162a2ebc22388fd11fe126c441886d0b5e16cc3258e030bfa01c411e86cb07961fac19582af062108ce119874904da33143a98a77052e47848588651242e01447e08a3d0e2e0aac1de82bf11420b3415488fd0e7a231c03688c88553276450d8a07071a201c62c922119720dd214bc233151509b63288eeb13e22764026826d197e2ecc77d84c5093611d47018b530d96199a136c23311fe2a2c14b826d14350a5e8f082490ea6) (ReplayFast.packedGroup 6 0x238465f822b14b20a1468c8a50850b1bec327422b8cc20cb2103c49b1f7e294463a8acf11c2079a073c17914aa039c527820714a208ac52b83030e36236c3f180cf8d42033c398422b868e1d440f388d9166e29641038a511422393420c40e781ce0d2c511822b068227f2115c17914aa1d441428a5681cf106452c82070836295c01c80e70456004c2478f3c81cf296420d8a57040e0f140bc8a5501ce27f220dc17914aa0c0c5a1830302f229541038a51125e1f8c38d88d9166e035c571862706ca1bfa112c51b1ce617da103c2250dde40b410385110e89089652c817914aa0d1c508841b14ae10f41ca8393071e273c4f389fd08160894072443d94b20d1c50881790696288c52a843d0e3a236459b8a9f162a01a4520823d11f21d1221ec17914aa21ec52c441b882210661a58a2288231074181817914aa24bc5d28bc30e3a173c46c8b37153e3c2c3434337949e294c6cc8dac858717e43a88a5702f22954181871d11b60b0c19b428586060a12204c17916ee29521fac17914aa0e3c1cc839b1422279c1fa89ce88071c6c46d8b0723da238465f880f15f21a3c7ab86710e1224648d0919902e10fd61308118864b0c940ec851b00310f46181821a87732ce472d4157885e055a1cbca1117d60de2196c17914aa0c0c52987b321f10c0e196817914aa0c0c4f3839307f10c0e3968a8b04de05e41968a55125e0e5c5088395139e251419f8a4f14461c6446d87e30b6e238465f86a10e66361c38885b506061dea1cbc33d06590dbe3508d870e220c0c198432d82f229544fe838f13fa05e452a832d14210dae51183578056236c0f3432d868a02ec511431f96fe079a167c6a119d236b430086d309e209ec3f7885102e219dc0f982b8819f17fc0bc8a55125e0b3c4fe87191fae236c47088d90fc632fc8d08a9f1232033c4e7833d14220e5419f8a230dfe0d9420d83f4819f08241f280cf01ca28ca167c5ff02f22954618817914aa17fc1f883f3125e0d4c38d88db11c232fc8d08711160e1054355877a84e71c24139877a850b00ac5a142678ef61c3a10dc1790e3a2952067c17914aa1c6446d86a102f2295458387e30a722d24104892f0b721cc4241896517ae0f9417090eb01960d5c302860313fa086c385836b019e0ec44e741fd91b22e0c7608e4283970c7c167418d8806154207bcae90a95035676086d30801020e16f829880b31d4400a8a110b42286a016c0590ea600b45078a1d189e2852016c36f00b200b41db4059831a020c02c89df005a271c02687550ea6286c2d88a0d0aea03dc4fa80d502b7331c26240d5908e2e1c12485a105ce05e2041c753010628741b48a0f031a035450986a10b6228340d8805913be00b44e3891f1026168436d86dd02f21f2c1b282e70dfe282a06aca1d141e063404b805913be00b44e3891f0ca2428450b81cb06823214134833f01aa33244b386cb02b5072e02c8651031a025c0df899d04920d2c134418d86de072c041805913be00b424889f503fa284c4bc8249138e013448f87bb109a39ac26184750936099c507818d0b4231ec0bc42678aea2f042b741fd8396020c4fa805913be00b44e3804d0ca207f42ba87ab116a126424d84c3108e00ac2a8824883fb072c01689c70ca2020c02c89df092227d4026891f06d2267411e81fd08ea1234262922d108e213c5d984ff0fc61dd44448571050a0cb435941cb810603dc507802d031a16840bc833f06822db427180eb910203aa0c6ca172142168413340f7805a15d40c6405981060e5c50781cb0caa016450986a10ea628742d0881302f21b2c1dc864680b316c450681cb122e27d401683970caa01443a98a1d077a228439685a102f20f4407b805887df343c546855087a31b2c70183b981aa10643e4439783961954169836e839728540e58a0f01061684627826784ce05e21c0c48d092d099e00a8a1c83970ef41b78b470cae1d4c3aa8380805b0dbc2bd83970e4a1d543a9802d0cae24541c0402d877227d43a9802d0396099a016c397005a194450983b913ea277c50b80951335072e1cb836f0af61d5450d802d0ca2284c3508753143a072c2848a0e83971d4c2bd9097113612c40e586410ad100b61cb872506de1d4c2bd87550702286c2f485a100590ee618b836e872f22c41b7ca0d0b62020a179c5470a8603c424782f285b329cc50d8cad13b103ae2718fa70a960b6423680eb00310cae49e831286371aa4268873085df1bdc2f642e98112200215fca0301b2275206ad0c901a90aa62818a0284fb085c90f424385d20d220ebc1d7011509060458d8902c7022c0b1840316d9075e8f0806d12ce424c5a9415587de14ea0a3cfd31eb1048643088031c2103a65c7841081bb17fc5b340bf9dea1d7a014c6250801006e15f80bf0ea6051c014801b01ba33fa00dd1e10116006c1a482610caa09047d386c303ae1a5c77640dd867a00a60a380bf147a2f9c3a98a6114ee286c07480dd13e204842bc8a4b182e0afc8f08029049104860a38a61017e28f406e89f113b2243c50380e90ea629dc2bf82bf04fa022a06ec0bf151602fc06e80e90afe0484028814700362344120801916d602fc0a3801b0ea629dc8f090b10492195450d8a3d077a3e9c5b682a911fa2a3c3658c3504b63d92090c0bf0e91037605f874901d21d4c2bc9003017e))))) (q (q (q (ReplayFast.packedGroup 6 0x27f4018871d11b22a7c59b88db103e1d4452c85cf0ba205845118007083a01a47058f0b04de10041b88b5b06b2066678a807c82c302cc52785bf0ea237640bc8a550e3a238465f8a59019e294c3d98198816716fc3a88dd902c205e452a806f13fa1c7446c8b3711c232fc46d890b14b21cb449781cf142202cc1e280cf14a61ecc2a88707099212343468acd009102ce0188a510ea229640bc8a5500de0f04059865313421eca0e7c03114a21d446ec8a5900de0d1466283c082c301bc0188a510ea2376452c85cf0ba228cc0b08a53039e293c0fa8a11198a087e0df85f883eb28cc0bc8a5500de27f438e88d9153e2cdc46d890b0b9e17444978f0b08020dc43d481f50c1e18342af84f501a62b5c170835c83eb214c519880f1216173c2e885cb0b7e24bc53d885f0a4e18f40fa812d02220ddc1bc873918c907d6519806f13fa05e44e78ab7243e03fc0f88378839f28cc0bc8a5500de27f438e88d9153e2cdc46d892f0c02073c5088f0b10be100431e82111871073e0bc8a5500de27f438e88db12162c1c4978601068a288c71e87b710bd05860b087511bb105860188a5100de27f43a88a5902c205145088a230246001a0b0c06f13fa00c4528817914aa16fc38e88d9153e2cdc4708bb314b2033c5118007151e01a458d86cb047a126c6fc89bd149d048e13088f915723bb41a481231e4a3d220a2cddb0b7e02e4067c3ff006229440bc8a5500de27f41c780b1019e12c42a840cf871e15cc07f871d11b22a7c1bc823d0c9e05140e783e30cfa10b2058c41702ae237447c40318062295c0bc8a55019e28cc05883c50c6624bc38c88e111b22b3c59b816114a6181c36690290ea2296461e916515c6174418584270eb63d120b0c0cf0062295c05883ff00de27f47698a3302f2295449780e6819f00c452b8633006a02c405c817914aa01bc4fe803114ae02c4319875114a6181c52c86d5078a24bc1c780170e36033c70e8b3b11b623842e885cf0846242c65f8acf011235742ab87d709921a5410e804881cf120c2ff871918720c9c470821704322ecc26287a30c323eba067c5ff0d9a100a058c03114ae1d4405840b5899209ea058c06f02f2295451181bf04de296438c88e111b232fc59b862701ae2b8c04486d51d2500c603789fd06d63c5c03789fd02f22954181871b11b61f8c058826f019e16dc485892f0ae2039c788873106b616d435087cf062609ec01887a10faa02d2073c5b70db21cbc03789fd02f22954181871b11b61f8c2b8826f11c232fc49785b50ef61c42067c0b104de05e452a806f13fa0c0c38d88d9153e238465f88db0fc61c3c18485710b6e0c0c497877b05fe0c041ba80b881630f144f380b101730d1450840b182f2295403789fd06061c6c46c8a9f11c22b3c46d890b125e25a412386c1114a0dd41bc8a53149e0704073824f1aba005c30484b517de1a343538313097e02bc058848d22d501be05c8a5702f22954181871d11b61f8c0378a5302c229440678a4f1e2e2db4246854b06ce03d46e3863082c302e4545806f14a602e452b817914aa0c0c19e871d11c6222c46c8a9f11c21fa446d87e3142224bc29b821f0dde2db419f845d1302288c37f81610a9e3eb47a484b1139e08f424583791ac204042df85ed0f32110c2fe90cf10be04cc4f381f5050505860378a5301ce0cfc5b686ef0172295c0bc8a5506060cf438e88d9153e28440b083c71e52191c26c823d080e122c1bc8d6117d6265c072828d0a9905863778471095e1a2c1768dc502c2265c60f421f8172295c19e8a1114b2104446640b9867a02e44d18751142202e40bc8a5513ce0e4c39088d9153e2cdc52c833f14462c54520817914aa279c1c9833f1f7e2c6c5114207816213d205cc75114b2294436a817914aa0cfc05c406f82f229541038a4106a224bc10f8a4f0e32236c46c8b070fc62a7c5c1841b14ae0c0c60a8ce9065a16d454585b707ca0824072806f067a2fac50886f906f207c412f421f87f2087c20d8a56843f184c0bc8a55040e29041a8892f06060f4446d88e111b22a7c5c185b5043e09bc19f8a230b6e08ac37c83350fae088412f860f134a0adc45781fb049a2e84528425f8b6e08ac13d878707d9087e4f383d111b2087c12f828502f20f4446c8b8314aa081c52083030b6a2a7c46d892f0df223341f6c0710b6e08ac3c4428582f2295418185b5040e29044978787067e288c2db822b04f5097e11f860f0f260adc466421f840e29041a88209043e07d412f88cc843f05e452a8303065a184c4978285043e1e1c3e8432d8d3e0b84683428582f2295418185b507a223645c18a9f11b624bc37c869100e2341c2db82e10f11097e1038a4107a2236446d86f913ce2a7c4708bb30fc60c0c1b6892f10be22bc2978d5107ca03944e78beb158a01341bc8f19047e13d43b0422b8d3e0fb4683420787f20d4412f832d040e0fe44978a5706061a441e8822b11b6238446c88e314b22a2c3f18cbf153e222c2f68fb91aa215cc4e780ff067e1c1c3888a230da21b4c16e86ff0d660ddc0e2836484bf0fe41a8892f0836295c14283030d220f4411e88db11c223642db85b50fc632fc5678a9f1aa22ab4528825f13ce20fc383829900de1b443b0837488370fe41a8832d865a079c46c8b371cb6234a196c75114b10a161038a5707a2) (q (ReplayFast.packedGroup 6 0x150c2bd8fd31d3e33b210dc54b15d248ca0fac3dd0eaa006c0fa82058b4200a20fad0e502ad079e3aa801a83030c640c041d98a3a00620e6c755003616c409e41798a860dcc2a541618ea202fc2e280290b7e0ffc39a8ad90b29037e1248a2a817f021453a40a5899a132c405407f9cd209ea037c217082a1bac1ad819f0f21003e12881f7001e2fa201ecb21014a002c28540318e6a0f947e8402982f2295403789fd007a295c181807f0e3a236c470802b197e288c0188a5300522964219874d0d96345a014c737005100c603789fd007a295c0bc8a55060600c4528807f0e3a236c0158a23012600a205cc217050100a601e8a570b6a00a452c85d1007a295c03789fd02f22954181871d11b61f8c2b888d9166e3cbc2db802b144624bc14c84011afe02e2014c03d14ae05e452a83030e3a2964471888b11b22cdc01480b3837217f2014c179007a295c52a83030e3a01bc4fe88db0fc615c42db892f016600a2049c4331ac100a601e8a5702f22954181871d11b22cdc52c8f2f005101fe0bc803d14ae0c0c0188a5100de27f452a892f0b7e024c04b81b100fe02fc52c82c30bde2844520871d11b62364471802b1706222c51180df13ce22940b0834b0dde3f1424d8dd31e8e17f42da87ea82c300f452b817914aa01bc4fe80bf14b20b0c508830301261c7406f89e7114a06c44978a530d2216d42db8bef05321b4c368840081bf00c4528806f13fa00f452b817914aa0c0c049871d11b600ac51187e300fe07640e980970ca6037c5298d511e2e0f941f184191a1e21a431540df8062294403f8653017e01bc4fe803d14ae05e452a8303012629642f7871d11b600ac51188d9153e290416181cd03b2025c2df834b0dde3f146fc849b047a23d41cb8a330776343c696862f07fa3df205fc03d012606c42df8a5700de27f449781e711b623643f18b370b6e15c43128f2f080202ce2da829880ff16fc01e8a57149e0f4446c8b3700fe02cc52c407f949e00f452b817907a2236c583806f13fa02fc10b826f0056288c46c8b830126025c2df8a550bde290403f8fd7093609d205fc06f13fa00f452b83d111b6238465f87e3149e24bc6f985b70b6a02fa059c73b0db6037a049c5bf012629642fb84ff0166293c06fc179007a295c1818a5500de27f449783d10812387446d88d9061e1f8c0158b371be616d42db8a23053210043ee80b88167024c2fb803114a213fc01e8a590b7e05e452b830314aa24bc8aa9227043608f432986e711b623842048e1d13ce06740db85b50fc61fa4187831b01bd024e0188a51012616fc0bc803d14ae0c0c52a806f13fa24bc16185ed14221bec059861323fe279c38f88e111b2238c4528bb3153e222c2da85fd0b6216dc2c883130fd620e47a940b3807a295c03789fd06ae293c0188a51012617b421d82fb02f200f452b830314aa01bc4fe892f14461c6c35088db11c22c1c4078cbf0b6e02cc529833708262a0c13986d1059d02ce1648ec50aa2488c84e818909f20b42049c179007a295c1818a5500de27f449785f1132e2ccc2f9871d0586145c28988db11c22c1c3f1802b197e288c0498a4f00fe37cc13785b70166256427580bf90420dba059ca5702f22954181871d11b62c1c19b84751331024e28b803114a23f14102915480ff00c452889e7058600f452b806f13fa293c1a5841304d23ca4529403d807a1d4403f809b1b5501fe0188a51007a02cc520875114b2024c0bc8a5500de27f405f807f03b20fd40b08cc514222e945118653039a076404c875107fe15442588f69064642bc144828b08b5058605f807f013200c452880b314821d4403781bf14460ffc1a2854d0aa23d24158870280ff00c4528803d0ea22964049817914aa01bc2fb92270ca60f0438c83ff11b22cdc158807e817f00c4528806f017e05e40598a410ea229641e08551068a1534258865f0c9502fe0188a51007a02cc520875114b2024c0bc8a5500de27f405f86cb0f66048c508838f0e3623644718b37111636a451183ff01620d2c0b081cd039f05142a84161806229440bc85f71e0a11548aa8fa5052235cc2fe40bf816629040188a510ea205e452a8a5900de27f404980bf14a6048c17c8a10828b12c43278cb3052643da05fcc3d063e23f2059c03d0a9e1d442f8403d81261d4452c80b3148200f41a2817914aa2a6459b8b830062294403783c10e762e4c13086cb082e193c64f8eec807b284403789fd02f229541c7871d11b22cdc049875114b22a7c61488e3111602cc5208caf1706236c4858b07174a288c1ff872d125e30f4529803d0a6e0ac45278735231a1a340c780bf0bfa390c36d8401079611ec2978c3e817f018c10c85bd06be187405f8876807b024c0bc8a5500de27f41c7871d11b22cdc3a88a59187a294c0598a41195e2e9451183ff125e28cc4578ed3071e1c7401e88d8819f1fac2fe40b38ea22964049817914aa02cc38e88d9166e05145088ba51446033c03f414580de1d4452c8145043d028e051845a828b00c45288cc5039e293a049c5bf0ea2376404980b38062294403789fd02f229541c78399073628444f389cf04c204747cb8f350ae5024e3a88dd914b205e452a806f13fa02cc52781611422073c4f381bf042e288c0a28092839f00c4528817914aa048c52987b3152105860bc8a5500de) (ReplayFast.packedGroup 6 0x278c35681790e621bfc2da81550fde0d945c988fd11f6240444c886d103e222c2fe81b3036a0f542ac8bdb1c9d05e601b824911d223cc59b888b0e7e3d1c2da853a829b3c5c00d408b8116006c09d85b1146a1a8400f803704921d4c04281c70eee00b468e809504823c5a09dc08b003e04ec5a586510fcd04ee3aa801b0b621d4c0428a310b4200a40eb90a11471022e0a68717031a079c6a489cb124e007c01b8249011604ec47e88fb11fe240467b87e3197e222c37f8179013a28c42bf85fd1ede07844f1804d1e323cb41b24179803e09047ba8a388277007c01b82490276090404a8a8f00d904ee00f8037049202746d4806d867a00b200fc7550ea60214036813b006e092400d85b113f200ac47d801f013a35243058c3d1b5228e43b6802c803f006c0368753027605e4419801e82f301b400d85b10ea60732095c2710e8d01b6095806d027605e418c86550ea606043aa8085005a062400d4149912e1c1a095c753027600dc1248149037d01b609d8037049219443a9806d05a606fa036c13b0ca222c43aa801b0ea602140c4802d006e092403689fb005622fc60184051eea291a036c13b0ca222c43aa801b0ea602140c4802d006e092409580072142280c03682048313027409d8037049236a447e88fb18b221b401589fb138a35d46e9413b818e04ec0fa827f0276031c01b8015010a022c0fa818716d6080c3aa801b04922bcc0c4829511f6436c0f6811d02bd04ee063801504361d5400d8085013a04ec4fd8c4f140104ee00a87550036021401b8249052a0fac44288bf11f62644312873f01ae436c03688431e8e313c2ee893714b60d9435087c10b6a17f43b187e503ca23bc626880702760d82036c03712d601b4121421b818e1d5400d8015010a00dc124820304362aac81d829511f5086e063808b0aea07d42cb834e83eb031c00a8085011600dc0fa4203818e005404287550036022c01b85bf013a061c0fac8b1168e0b4c1d38814839b00dc83041c7803616c47614189806e2bd20b9c575076617a20b4c5bf0b8a05cc01440f987662d1c2ba865502d203e20bcc0371d8e0922095c085074e153c18c865504c20f6c0288bcd02560eac2268a65052e00a20b4c03704921d4c18b81be826b05ac07b411f802a00a207bc59f109103ae2b488d70add021e271813501d501ee24d881c8087173c232403780f61d5400d809d023e00dc1a28043012a1d4c0428aab11fa315480b875500361d4c021807b006e021404e8aab11f61f8c0b485b7010e23fc65f88fd068a00b42b885b50b4200a40bc80f7019606246df83bf0af617a20c4c86d18b2201c3d8812d02120e347588dd307f60de41af831308ce14bc0f884be82f31d5400d804300f600dc3a98085013a2aac47d87e302d215c404388fd18b2201c08f8345005a342435f82390ff2071c1c5852f0a5a25c4595810906260de411f84be823f07340b4835100f6010c0bc857b0eaa0624173811f06960e040fa417983ce01ec01b80430e5a17d43a988a682d31d4c19f807b006e010c81d40fd82d20ae203dc0fd0aea01ea07ec75501fa00dc00d85b102f21d4c761417981fa010c35f82250052071c17383450aa2147c7c9856e81fb080c03d4037806e01ec19f817901f900de3aa8036832f00541024037832e006c02186bf040a0cfc0bc807b068a0b9c0e3803703eb152c2828e9f0ce900de335803712b61f220e3c57b19f1065e060802900f60d2c02182e70aea0d1444d8d11192a15bc25884970a8506363a980be82f3195403d80430eaa0ef45a38179235a06241f787c88313081400d417980861d5400d823b040905362d881e6818f00a4060c755044901ee3aa807a810f478410240438eaa010c03dd1e1151501ce0ef832107c5010e2a8804307c201cc344846f157e010c1f080730d1211bc19f817880e70cfc02180730a96150c0d3837280e7010c1ec833f0696030410d81f509121234039807905e201ec2a38fd31162308c0e38087031101ee02183d903ea15ec6a3807a810f2ccc322407b8e4e116a039c0730eaa1b22021c21b03ea154419f80430cfa0f8c17b8abb00f6122424686c880f7152c2a181ad06e5010e2a8804300f6152c244822b00f101ee10d855100860cfc7e9857b00f60b14164868100f212244cc87530a3222c431f870480f71a242378542808707d410d855101820d1410f81ad01e206ac1f1818d0e6a031c1648681044212340a6801b00861b2c01680850be2076c04386f10e7601ec0cb8842844307d410d80c11332146425c80190dde088210fc551043e11bc2a5421f8d12087c01483d70e6a08962d0801a829b135437a40c1868a03042a885750a8601d4246846d220623c2060c5510696053412780791a22030410d848909b20cfc4cc84ad21c216647e984b10032046c57682ef0449030606084d922a1093e0a685750a8608ae2a8846f214505362ba821b03ea13bc33e8c97067e15441f1822b00f20bc42ba85431a2211b474f856f029a4002115c0730321086e2a8821b0aea08aa110c5f103b5086e10d83e10aa20cfc0fa821f05920d143aa87530be208ac2bd80c7044215047e980750356076c00c84df0d062664257882f12b108862a582210aa108ae3aa89810a8508863aa8980843f0b24173801907c23a8a10dc21b03ea0cfc2a8868b08de))) (q (q (ReplayFast.packedGroup 6 0xc1e30387f91c12230447e85d10b9e25541b287fb06fd07ce0c480c1069e0532088c30701be0d1418380df036606240608607002a008c0a68181048e0c9c212842316ce1dbc3ac85250a52149c29185cf114622ac2008371008e242c407881910a61ea45f481f3067e04ec1158379243e0442193c1b3018206048258188860f06cc0c480c1002a0c1c39b89408047008c1b3430799ea060207ec30701f90b66246862a80471a342168022846b0d140c0402383120c7c04a868d064e030446382d90b8a025439a83e50816103442d813b091e18ac3188653041208d4011854b1f46032c39d822b06c50b6606f873507ca102c42d813b091e152c315863101960c94329820905b23e8c0c0822b06c6396a193c31f012a062434683270e6a102c42d840f091e152c19282d906de03e47108ff502c50dbe0968b5d01850c9e2e281890c66037c0c6868d0e6a2aac1f286951c120c9c47d436b8d2a1a4c13d4367863605ca1abc4c7049d0d3e2e285251c110ce61ea867902ce131c1214337856a0adc02342cf85a60b3c00c432d831a18d42d9827a863f184c18f43278b1a20c440f83d30cd20adc07b42598aee15cc74f84b104b10c9612790b500510c867308b9f227e0bba18fc1890d1e0252022c04513b10c6e34881888633161c2fe430d8c0e1b8459242798a562f4a0e1c751032e281a005c1c30c760c344c9800b04f10c5e197847e81d3148c074405d80c20172181c4b106710a4e8ff8292831716140c543018b0a13a217cc58509c90bc62c285f08053166401442ef8b2a00a207dc0fb00510bb668d802885cf1374014417f82fe00a20c1c18300510b6626b802885a7179c01442d189c200a2167c5e300510b1627180288587136c01442b98e5a1684159c11f02f10aae01184b1190d03a62e580e880bb01743cd42a78d9a25ba001c0030f1d01b60368172806f00dc0b94297871e3c2a0c2c4230309015e2288056805f00bc23d4295878a436a022c04502e5041e7f5817280030004083429394ca3102148c11f19410a3627b888c8517194c465425d87520972144cb5703190a16431818c85070acc0b14281a326037a13fd0a5012909d68ba814c84d341c405f425f976a06ca12ec11d0491094638c86e711b6236447185b70b6a1f8c59b888b0ae218940dc8514849f164c014408383ca1f0c3e2877d009e324c26283cb09e21b64041424984c20e1c1a484b11e920c942b942438b3600a2120c11d04b908ee07a8086802b00547794239802a0b62116c015086108ae00a8742844b005443a4221802a252a053c015014d087e00a8ab6808f00540234117802a045a10dc0150f49081600a8440840700543c041f5802a47aa0f6c0152015079e00a902a83af005483d408f802a023a0e6c01512f9071e00a857c836700544f7418d802a24fa0c4c01514d9061e00a83c28303005450c4179802a1d5a0b9c01514e505a600a858082c700545244155802a160a0a6c015147504ee00a8a0481f300544eb40c7802a1972060c01514cd027600a8658812b005452f4091802a197a045c15f128101b68b1806c810f3d642a54085802a1b94071858280db292c54e8ea0806f29a45a28a60805b3024525401b93b629dc05f8345067e41c400d8a6307fe00b45748cfa805b03c400fc8670e69006e504861313b629dc2bb80bf0852150c06580f108ea3c445c8899e802b1d5400d8205003e0cf4036801f011600dc0608015010a0274124802d1b5223fc65f8087012a024449886510682321c24d8b5081231d5400d8015010a36646da40878116007c01b80c1062e021a036c01f011600dc060831700da021e1a0808716d901b6036875500361a8400a808501220254597406d8eaa006c350801f002a021401b824920a601b2060c0c1005204ec0488a45003e022c01b8249002a0c5c04289d3018e24c44f5833d005a04241c882cc818f04ec00a8755003602140488a45003e00dc52d86a1045a204c365834101f2031c335923321961f2207cc01f193a2db2063c08b003e45cc01b8e832339024609d801f01160ecc01b8249168e1d4c3aa8085003603e4063831702e60d3c52d865b0d4207b41a0802d1a22024468e86cb115103e600f80f901150276045801f076600dc2df809d168e37843a980850b8a00a47df8186813b1d5404e801a8277007c319814d04de055432d897f02d2022c0a6826f0c66055432d801f027605cc063413b829a1d544bf813b02c6006a0aac01f01161d5400d83b3168e02743a98633010a00dc0aa88fd067a436a0aac179003e022c3aa801b07662d1c04e815510da41fc0364179803e022c3aa801b07662d1c04e8753010a05340b1c155009a00dc124892b0daa1cec15388fd11fe240467b8cbf1116324c4a986b282ab1d543198753010a058c00d8c4f139a05541024163829a09bc319808b003e22c44bd865a829b18cc00f808b029a1d4c3aa83170116007c4e1893112e10556045801f062e05cc4b8414d8ea604ec319801f01160ecc3aa801b029a2d1c0aa865b02e608120aac01f011618cc09d812d0eaa053400d82ab02aa07b41024155825a18cc1db808a829b022c00f89e51262210a09dc753189e0212045c7550e2e022c05f80151515022e00d85b1011628c404e813b146a1a84493801f006e092440980950dba1b3c36d814d02c6) (ReplayFast.packedGroup 6 0x5d41b380d1084a177c68f810d11fa23fc44c880718b221b465f837d0f6a199c36a82530fb61f643fd8711066204ac16e861d06c23bd42d343678db632442ee41758d1a1b746488d7e81a300341a78269045609bc005804104fe04ec0b180d1031a04b4346836508021e743fd836306ce148c296852f09ea084430e8895113e2c1c59b880d117e1c440ba82dd00c245dc1b043678f9a1fe45638cbf11fa1874388821902e90d8e096840102c60634389821b0b4e2a54085818f07960d4e0b182250ece17f2068c18d0d1a05cc54b8363166e2a7c5c18d1f0bba35fc1b2837108021fec1ac80d106a6084410c873104a605d44778d3706ce1fe4296852f008d0d9e38985a702160df439c855881a317741b287fb02e61a3406885650c420fc45838175117e1c42068c173025a1a34240847901a201846f983cb11e6172c6ef40d186ca063413d83f30e6223bc44c88070c3a0d84302818d06ca011c068827a86c7225447488bd1be61cc41a983f30c42120414c88130e221ff436e8330869f00341a742838bfe47ba071c1eb02fe0d2c0d780e3058a00a2006c389045609bc005838f1236010409681c3141209fc1b1868d17e23aec006832d0e32236459b88e1176632fc5c987dd0e7e0a0c3dc895f0ef209d40278bba86c7002c1c7891b0456070c504868d04de281c1a8cbf10e32187c36e88db0b6e16d43f1877b05ba1cc2020c04106a21ac4005838f038605e21a8c351001601041c781c31d750d465f08041869e01020b0ce5b0e76058406f434f8ea20bde0cb8172835307a466c811b05ee06a40ed41e58df647fa020c0410d6205e2020c1e5001604ec1c68269071208b4463817901f21a3443381eb0082324439e433982c601c40be40418d761a3420e804101be0ca4386816116110796346800b071e05e43588ebb17e1010620b841d08b60ff406f400b8302010438c88d9166e0164134873f001627d40c0839b0082016413481e514361c6446c8b37124a08b45b185bf04a30ac412782c310b507960c0871911b22cdc471888b11b61f8c48f82510b6e15c439e85d10dba16d428a408382fe0bba020c00b067206044fa839b123e08ac137871911c223644718cbf17662cdc44580410bfa06740db81e501061d443e28a1504d21df43298c3d009e08b426286b11f1d01061748040867306044fa839b045609bc50d871911c2236465f8b3704a20ba40cb8a1c84a3060448f85a104a231da005c18100b209a4005827f13ea0e6c48f822b04de0e2438c88db11c223643f18cbf166e0cb419c8a1b0e7e1a842da8df30b6e17443dc827a865b105c1964339830227d438c88d9166e23845d9805904d209fc1cd82c1045609bc4928b21045a0ce41b485d112be09d424184c50e7a013c36e837a86732edc0c0432d8e32238c44588d9166e238465f82e90bfa07740ce81b708b60ca430f86a50d46033a174c5d10b9e1ce438782df12a20ba40ba41598586093a005c00b07ca060413f89f5073608ac137809d0c661c6446d88e111b21f8c5d98b37065a0ffc50581590a9e1d441348f2f01ae25541b283710ef20f3402784c50986118c2554159941606044fa871911c6222c46c8b83166e236c418839b05060da42fe8f47013e287408f852b1d4230245878f4d0936163c11684c7078d027e79780d712aa0f2a02bc5bf2229002e1f2818104fe015c0058b5f0659002e50a85ff03020b0448f89f500160a0c38c88db160e039c50680351c423cec116400b942a06044fa839b045609bc252815910be1e5c681809f11461b5c00541598a9e28540c08c5d006a2cc4116405780ae09fc0c0804b05821c644708bb3098a11d42418a0d0a9605642a1432d9a86286a02bc05704550b461688682864f1c64471888b05090c8e0bf8028850b16bc2e587191e8e1b9c47088d9050a32fc5c185451cea06d43f58cab07950c7e1a8839904bd0c6e18d839b13b63e1c4e9431b82c60e6c4e6430794fa194c833862a85cb110c1b540fb81f60bba165c4b108e50ade1308eec846b0e3407c411188e225b2011c751017d005600a80bf06361d440b940158046053400a813b0d1a16c44ca8172802b1a3400a80df063610b40b94015800e1a3418d8173002a026e21680de802b0624346831f0046005418d81730222249447e880710ca0254329862d041218ac23a86930d2a075409d814d031a237c189877d046a026c589921f02c633140c0409b81360634189877d11fa33dc39b865304de013c25e849b064508d60c48737124a23f44038209029a0254329826f03e6060490f804f0312249423a8ef911f907ce13082e4822302543298111085a037c20e818104c23f62088c0950ca618ac0889067198a10b40c0841d01bd044639b80950ca60c8a00ac68d022210b40118189029a0304088801502e608d40c681f311f634a457187dd08460d942dd888e83e71a7434f818d11ee16ec44782990c6a07cc6948ae30fba108c20041f391fa31546ae411181be008c08881f3031200541b3814d01821a3413786070d2a1a4c18385290a4e0c9c6ab88fd11f6315440f880f065a0adc33c83390842107c19b850105950ce661b83ce866f017c02388591c250c9e30385bf0ba2173c1938d2911f6207c407833706710c9e2e785d10c0e107c2ad8365008e214c3fd82b706622fa440788bf0e1d)) (q (ReplayFast.packedGroup 6 0x38721d4c5a90b4a09ee43c827a874f2534513420788020d9414c8791090a26d207eccdd01f900265c18523001239d444983ad040d0c0e762834b1f8a0c0c2a841bb8b4e3d1205bc0b7037607e2041c08310cd03f661e89250d9e3ea40e280fc83ff285c0ff8a0c873311144cf439799be289a1c6cbbf06910e2e0638a92835b1ac439a83e51c6e123c2a580cb03590506066810102810e163a7816b0fe611f41894143828618421bbc5a30bfa0a640564143868e050a188c3110ad107461bb82ef049e15dc0e8400180122c8c000438182d23a7c1b0854286ff05fc1b0854b0a8603c40b4437d812a06241128cc286f727fc50188b91b590b260bf886683b319f416481d880f32c1c82b8fe70baa3d3c6218d310a56189473d8ec1093a2c8c000807886ef19bc12742f38a860bcc24786231c91051e692814683a33a7c0e840fd81fa2b9219dc3730676151a1bac72111b22e0c2ec8a4d0942174c69743738642151a1b7c9c90aaa28821b0c0291cc20bba190c3250642150a180c7fb0a690b2e16583010132144c63c43578b82171452643558b7e0d5a19dc2c306490bde2df8573039302a40e4851e85cf213444585fd03ba152c0ae847508ed0abe2ff86d71649064e00a868d0e6a064c1f2885b13562972111c5c51c39064e00a871b11b22cdc0d388db103e242c35186a512761a3439a842d07ca28a41ad8f2f0506156c108853b0fe2064c111428d996a123c80d42838e363c4446c83e9166e1e4406b89551e5e0d920d6c63104122c32056c5c7080101e660289d480ef01e42a381ad0e6900161468283012a001408f80bf001a06246618225044213dc710400d80ee01d48c68a9507fe0032002c28d00ea00140c4918d152a1d441ff80bf01be0abc0568180855f01dc1a38c4706910a3603b894508160ec407989a31b3500161468e210ea211d427b848f017e08840028094851b0894141825901290a0e3a886bb091e32d4134c42d03cd09666618022846b38cc78184c118e5069e5b181a710b60ffc207873f0e7a2e4c2df824f05de13dc16189c10a86152c85482590455069e0d3873e845b00a456d83e283a7463419182c515cd069e5b187350b7e172c12782ef09f2074c088822b045a219c0d3854b22ca11bc5cf90c50c460a4c7d1895a845b0bbc1278d250cd6150c2a585771d3e0cfc4e0825922c908ae4928a4683a7463415881a703a319ac2a54157882e1cdc07d873f0b7e093c17781d1203e152c2a384f70cd605a442d82b10e6a45945cf8623070a0f7a07dc42d02ae10bc07d81690a8e0cfc74f82ef0a2600a207dc2cf049e0bbc173817f067e03ec4338b5d010d0656670856882f70b0c34440d18462352a04dc2c50d05010610c861c80331494141400d846a0b0c6408029049e074c00c400b86aa09a417b80d1001a0104005809b029a10b4115873510b606540c4895f05861a0c014817b049d065606f8661032908ae1aa826901a20bdc006809b029a10b406f800b008202b41168195802a414a056c5c51b52240444588fb103e23f4436841d031a04b44af873502c60f947a3852b00e224a42fe859f079e0ce415787ea8137167404d82f7001a08ac05682f70a6e0d5413480d101360034005822b045a231c6008095196a05842168735212623ec06f83e51c4a00a2056c537085a08d4056873510b6103416184fd19020a347e0849481370d5413482f701a200340ca809a85fb0ba439e42758b6616bc1fb833b1051065606880c10daa1cb4005818d045609bc20e8e4d1a3a23f447d88ff002a315440f8cbf0cc200d46ae870f05be0bf413a83d5079e06542d7877b0aa625da17ecd1d0e1e0b7c00a82fd0662198462d82ba86ab1d4417b43518bda0d3e16486f70d090bde06882f702f1096e113825b05450b46162855085831b743b2427f9afe1f743b2873a846b1bc4168423387ca0ac2068c2c104fe08d4068800b071e08ac0e18a09008209bc75d86dd0db604b438c88d911c6222c1a7895f13f62eac6578232869f246c50386a106a10b0611a822b00160e3c0e18a090582194c75e42c181a208d4005838f03863aec4d08178846b002c1c7871911b22cdc11581c31412238465f826f0e7a0526174873a825715dc32982f281a31c64005838f04ea070c504800d11c22ecc09580d10d963aec75e86830c8e424c24d862b087d0346005838f01a2281c46c8b370386282454789f7001a10b2095c275001608ac1c781c31412236459b8d7f11c22ecc65f8041025a09bc79787dd06e202243be8801009e04ac75e8534825708ac3298bbb04fd03462d88274801b0034020c00b058208d409d400d81a2153c1a7826900820034096827f0d1a08ac137812b0e260d540a4895f04ea08142938c070c361b5436d889d109a26f426284ab009e20f43bc4149801a0104005827f069e09a40ba812b0e2604ec346822d118e414c3838149118222fc45e8211043222644078b370c3619cc17584ed18790d561a78178858f055c22d412b869e05e4006822b001601041a7826901a204b4346826f02ea04ac42388bf11f61c1c3ee86db118e0d944af8779040a408a095c00d01a2010409d827f0d1a217c10d895f04ea0814095401980320b1c911412b960e2d241aa8e7e808f0434085804681a300341a78269045609bc005804104fe04ec0b1818d0d1a) (ReplayFast.packedGroup 6 0x349411689ed1406398c74f8c1c80df109421185c5075a17641118c3d04fe0d9417a89ed0dd609b40374017867e00040948183028a0004094871911b6242c2e5801717563ffc51889e504fa273200bc0010e32236c4858dd111c62e1483e83c50e5a005c05889d113fe27a414a86648163005c0a280010e32236c2e281871ba20c544e289c3042e02c43f083f0862b005c0a280010e32236c48585c50b9e061c6e888e3170a41f446c8b3711c22b3c6bf831504fa02c41de4315828a000438c85d10b8a061c6e888e3170a41f44ee83c3016227aa00bc145000204a42e2818713c602c469c8a371046005a0c1ca13141a27d44e389df01b21baa0a2c3d105a102c61ff8dd101620d2c03981cd0de60c741678183028a1542039c54d062a477403943d1800204a419f8dd10bb21c6446c8b370c4a1cfc4718b8520fa236c485859d146a28344fc89e31396404413f84250fea0d941cec5a700dd04a619f8001201e236459b812900020aae048803505561542178ca0d143e393451b41999c9a01a4705841d0331081e5d48a251416289c36a85531f9a01742d98206857f06945238e5b06d103f646d8b070d1e21e407e42a98512002c3968c3d13aa280c569829598c209561708274848728944fb817781ce289a0a2c2c50485026e38e8a0d06de287a000c0010e32055446c8b370136051419f91150b7e17142e5816d13460c920a2c0010e32236c583809b11b22cdc0aa800b028a44544ba85bf0ba2172c0ff816d0e3223845d9856906de126c114416d9a4228c20a2c00105e2026c09e81450e32236c58388e3111623645c18d2102da172c4a48284828b1c6446d8b0705520a2446c8b3711c232fc5a4814502ee16fc17780a9043d05de61e8a5d0f4627520a2cbed14ba0afc4b2409b80021c6446c8b83166e05dc12a8145073a069488686cb0daa02347fe8294811b023404d8b6c873b051412a817700021c6446c8b3702aa268c19285bf21b5051612a81770e32236459b89a30289095619f8176834b43f480c417784de000438c88d911b62c1c5a488e1197e2b3c02882f105a205dc0d2868d07a2027412a436ba21a0a5439c9048834b2cdc1b5839d0daa39340d243d180021c6446c817705e20b444708cbf11b62d24583826f0c660e743468735076f003442d439d80162a7c59b836b073a3ffc87e8fa912aa01a43c183710f6a24d21cecb83166e36a480c436b86d62832187c0a9048505de00082f105a20c3c0bb436f8a9e236459b8ba5151e10742df83b686d7284c4fa89c701b225920bbc2890e32236459b8155064a16fc14a8177144a27dc0738a1e864b093c177810f21290c3e00082f105a20a24005871911b22a7c59b88e1176605541378633001a216c68580eb0e6a463424d822906d6030c0f780d70016255421f8f2f06e20d642af825307ce01a456989c68187032406182ef005206bc167867f0cf6113c78342d187fe4634168832285e31c6446c8b370b3a04f442b8b62828f44541b4830f21f905162e290da8003051c1ce800b0e3a236459b8001028a342c1788157006a07440c882d320b60b3c18e86fd1e0d0c3e20e81a685e3002c38e88d9153e2cdc46d890b051217641788a13141627d44e3859f17ca069c29d821907ce0c12178c00b0bb235fc3c1840106ca1714144800b174a28944fb859f0b460a643c8861f04320b741824145828e00d41ce800107fe0f14005871d11c6222c46c8b3703a617640a289c7034e1714373862503c2109a0a2c5510162171470e86cb1a8a05120ecc5a70c350006005871d11b22e0c59b88db02d204a40c8800b1f962d8c1ba830f0e72076450989c7141e14ac0008c0883b32e941b741918a86151c3358324825305a41ff81d31f962d8c17886cb082e329c39a81910a86151c8c684ef1eb20f8c33581ab0a4211b409481db03b1074e1ff81d2873b051c190c9a30069051e1fc839d02d2151c0a383d10641051e2168543028e151a1fcc39d00161c7446c8b3707f20fcc88a43f98e3a238c44588d9166e238465f83ff04de10b43468707034e0ba42fe86cb2152105c0ee81ce87eb30f41f9c5bf0b8a07421cec71904de238446c8cbf166e0cfc88a82e9034d097e1ce825e87e3274c6f289d087df396c4fa43e187c228d21b5c857164e283215ac7df07bd02de221836b09ea12fc3d383710ec20f9c6b582b507aa029405b43b98016280c4fa89f707721c721f6c9ed1cb6277a069c0d30a7d0ef60058a0113ea416475e8639167631fc0e283bc87d7120c44980d38fa6034c3af43e98e5a034c56b835d05c20fda1f0ca3913f204f47f443df9472215c49243dd8c02009a1aacc3d06aa0baa1edc525150d0f4e0858c4287a30f4438c88d9166e0f4c88a85d5148d0f4e36783d287b33f4c1a443d7800e444c5128a8101010f4e72d85e487a328bc5148a0b1442247436785aa857b093415e8794878f20143b940ad8b8602b20acc5bf02b10f0e2ff871d11b22cdc46d8ae319ba3d1431e840087830b3c08d857284f72c1c13d860119ba18d442f42158c021a6c10a861c877f18f442f43bd8eb6217a13dc69904f50ede46d88d9166e2a7c705803d01fe04b410f43b38d621a1434188e721263cf2144c289123505c64078b07180a05c417543ad969e280a07ec8d9166e238465f88db101e03f21d5cebb1756)))) (q (q (q (ReplayFast.packedGroup 6 0x174459b8a9f23c63934365803d14b602341c989e8816301bc5098009144a000400580b112be1c645d285d106dd02c67ff8ba480df0024000806f016204a438c88db11c223645838bb3166e07fc797911507be1f746bf85bf0b9605441b8816d1cb639341e68daf093612ac1a0857308ba468a094c0b10002002454d91150b8a040a058c00100de002409681670e32236c47088d9160e2ecc59b8f2f02fa0024037800102ce1c6446c8b371e5e23845d980b1025a026c1c987dd1afe0d943bc804f02522c5454786cb030602340488c5313c9060e5dd82f082cf0ec420580f301ca00d41908b6d1b360f2404891d70d721a246298b04816300040378009025a1c6c46d88e111b22c1c5d98b3701623cbc0b3817d923e282c506895501ae120c2008365098a1de40278c8b0c31059e38d812d0136059c13780a082cf1c6c46c8a9f166e23845d988db103e3cbc3ee8d7f08020d941b88b5b0ef20d640cc804f02532eec50f40b18816039401a83210402083404883c9046e321c582868880df0024000800b0e36236c46c890b166e134c03791150b8a040c15a83b907ae09bc0588a17141638f413d4103828e15dc1b9406f8012002c38d88db11b22cdc48584d300de040c50589f5141a255406b8f2f0abe0f9c10c835a820701bc004800b0e36236c583890b09a6040c0df907920c227dc3f085af0b660fac7a241038012002c38d806f013609bc058c71b11b6242c26988d9153e2cdc40f8f2f1afe1e0c1b2840106e220945ad8359033227dc0818a1e8137236459b8b630b3a215a037c00b0e36236c48584d311b22cdc00480011e5e01bc0df8a0b13c202c44fb406f825a257c005871b11b22cdc0d3806f11b6242c269826f077604a420e8369013504a61dd826f025a257c005871b11b22cdc0d3806f11b6242c26990fd0137436c006885b065901be005871b11b22cdc79788db1216134c5c185c50c4a01bc50580d70b460f2c373406f8b8a09fc20e8a210a560f4c0dd40098136002473d806f17e21a341d0406f8136002452e8a131cf624cc000800b00de27a48078e1d030a236c47085bf0ba2173c7ff8b07197e2b3c200896112d2296c094861907c104a62bb831080df297473d826f0e3a238446c8cbf166e1cf400bc2e91879002604d8009067e002c80788db160e242c26988d9166e203c1e2806f002e0d5450b8a031e5e02c200bc00b075a176457c80b1142d002619f809b078a0004005871b11b623644858b3709a6002409e8017142e03f44fa4017878a1c6c46d88d9166e242c26983ff002e002409e871b11b6242c26988d9166e3cbc6bf87dd06ca017c200882510b2040c0b88a02802f1c6c46d88d9166e242c26983bb04de04b400b40bd8b3a04f204dc09b078a000405e80e30e3623645c18b370bb217145b18625084e07046048a0f12be167450640bd800202f4071c0e3152a10b2071c3ff01c5040e4858cdd0c7a16cc7a283e90b4d02f638d88e31116236459b85d91afe1f742e283ff025a1cd454a818f02f902c638d88d9166e35fc54f88e1197e1cb437482170dd60d94799819f104a0fdc16e87910e21026e19f800a802f0cb45b14009877609bc1ff812d065a069a000c0011ba2005c004809b0fbe25d204dc017001200046e8871b11b6236459b91151e5e171404d8a17141624940b888530ab5026e00b80090002374438d88d9166e44542e885cb0b8a3cbc46d8d7f00be21640b88a29148e10740d3836e8013005c0008dd1025200245098a250e42107446c8b3b166e296c6d481451ffd002600080170252374438d88d9166e026c48f8a0b12aa035c79784010162283405e83690012283a05ecdd10e36236459b8f2f123e23845678cbf11b62c1c0a28a150daa2cec5cb8e6900ba16cc29d40b1813600046e8871b11b22cdc00b8a0b1e5e035c4aa8401138e247c5c188db160e04a4205820d06d2283c39a918d0d1a1ae407a8d9b0a96115c23a81af0c3607640b387131dea040c05e409b8002374438d88e3170a23645c18a9f166e236c00b8129016241f404d81a5221a01a4705841d162a035c01e82c1160604044f285a7047e0efa04dcdd10e3623644718b8520fa2a7c59b88e1159e32fc46d8b070a9e060c2e885cf028a026c10389551c9a01a4705841d151e00f420089eb047e040431e81ba8307374438d88d9166e060a058c0011ba21c6c46c8b83153e2cdc00b81291afe069c79787dd083a100449189e11392083487e8a211ba630fc4ae852d0a5e02c2106c40b030616fc2e28735231a093c162823a8307436c0a2c09118a504a66e8900f037e236c46c8a25124627dc50589e113922a044858b37153e11843fa8f2f1afe0d941ce8400802f0cfc00b40b1847e13d2037c9ed0d9e2a4200bc001201e236c583801700de284c50b914d13e901be000900f11b62c1c00b88d9166e238465f890b078a374403783e105120aa42e885cf016239ec52e89e90e7a2584211855e8163236459b88db101e2c1c0588ebb1172280c1bd89dd0bb635fc3388c2f0ce6085410684ec8163236c48580fd13da09f44ea406f8002403c46d8b07002e23645c18b37101e242c1ff8dd1034e02c41d5828900de29747ff8c3c80df01bc39a83550d1a27b44ea8a47082a172c3898c3e816302c41fa8a5c8163069c20b83ff09a601bc39a83550d1a) (ReplayFast.packedGroup 6 0x5e01e801700ae16fc010800b0e3a236459b81a10109027e1ff82ef05921cd2042c1550649015e005871d11b22cdc46d890b00ad005e01e80212152002c137871d11c2236465f8b37034e005c02fca0303261c1a010c03d0016017c38e88db11b2242c59b80210b8a015e88a8dbb055204f2010c05f00161c7446c8b3711b6242c0008653007a015c4fa83b913f23aec54783ff085a15441548867004212c417b405780021c7446c8b3700ae082446d890b06b60d7c1f280cb0e6a219c35d81c9043e16fc1698455222a044419140578c5a18bc4338361015205fc02b821e80f3002c38e88d9166e236c48585c51aaa36ec154913880bf0004329803d00161c7446c8b37034e105c02f8227045e072c113828d10ce18a420785430a963a7c04283e31a15017e316862f0d7612344908d0f222a16fc2e2824e807b000401e803500161c7402f80790412026a02fc8d9166e27d44fc8ebd151e017a04dc00b0e3a236c485800104660d6a03cc001006a1ac479e81552126338c34186cb0a361464111830f0ad500f63588653051a42bc104803d00161c7446c8a9f13ea27144fc805f08c20dba02fc59d05a227da01ec2330609002609180348003000419e8008801f102c07a918c8013000401e8079001239ec52e8345144a06fc04d8a5b001e3ffc63f400f823a057c38c8d5511c20b3c567912f0ae5002603c803d00020db400481bf04de026c8548d09013e1c646aa88db11c223644078acf166e255406b8f2f15560dc402f85cb1ffa0d6442c8a47001e2e5a04fc11d02be1c646aa88e1059e38cc094409b825a097438c88d9166e026c5c9822a81371c6446c8b3711c232fc13782e90dce067404f400980f200040048345222627dc83c86010d1e0c7c617400980f2000401e809b215200245488a2881370d1412e8a2921fa31aa03cc001007a01e44ff8009144a06fc4c8809b0166296c38c86d518fe238446c8cbf166e0bf2059ca35025a09741938a428137257c7ff8a4318fe296c5c4808c80f300f4000834500f2026c0df80b304de04b438c88db11c62c1c4458ba9029e04640a88ffd01ce2eaa0a8cc7f050a29120a7c71911b22cdc47081290b7e31fc0a78a36825304745678bb30ae6126c094414f823a057c1a3873f0e76105c36590b31b8a1674162411991b22cdc797895501ae0d943fd88e1197e34e429a40b384de04b412e871911c223644718bb3166e222c4aa80d71e5e0d943bc804f177602ca07ec2610e761b2c376864e816728c42e585fd1e8e027a04dc079000200f41a2892313ee287c059831f0486287c38c88e3111604b404d871911c22ecc08e80fd0d961bc418e822315720b4c7878f9681fb02446b782288167287c38c88e31116248c0bb8a1f025a097404dc285144101e6000803d0e32236459b81a7082e01e40df8035011b098415b834902323c94308846d029d01e601e895f0e32236459b81a700020d1479788e311160db487e86250166109a01ec00100f200f44e889ff146a026c5ea88d9166e24cc4aa80d71e5e023201ec079007a000438c88d9166e236c583836d068a3cbc07e895501ae10041b28853030605f40a8839b122627541d4817082fb1c6446c8b3701ae3cbc4aa840110a6236c48584d302fa38f4046827b13a9060e50183ad02e105f651c9139044605c207ec28114523b8c07e89f6807b01e438c88db1216000401e81bf068a097c83c9061139231844fb403d800201e41a2803c82a3272c1cd89f8811b2b4c1f3855e807b1c6446d8b071692236459b808d175223845678bb30252126c0aa871911b62c1c5a488d9166e023401e85cb0ba2353c87e8bab1ffa28c44e6895507360f0a01ec71911b62c1c5a488d9166e023439d8c7f007a3af41cd89d282532e6c12b8a36807b1c6446d8b071692236459b808d11c22b3c39d873f18fe3af469c803d13a603641418964811b048c1a2808d0b962eac87e8a31139a03644b2892b07360a0a046c123068e0d14130873b0e7e1b2c20b864f056e2c146108dc480f301e44e889ff17aa236459b808d14ba30f42df85c503a23ffa046c079000202340df809b868a2892046c03500020d1404d40798012023403c825f222606fc83c8b3c80f301e40a8812902a2023485487191aaa236459b8c4903a10546000808d02a21c6446c8b37034e105c15b8349024e05a404c80970e063e543084151800209841d182490e32236459b81a7082e0544859407984de023438d88e111b232fc59b81a700f205b61748aaa80f30024046871b11b22cdc0d384171706236c0008261056e0d240a8816906e6150c23a807882a3159c7a486cb1aaa0742046c009011a097c04d803482530c6c2f0409b8002048c38c816911b23e8c59b81a7082e0adc093809702861b2c6aa8190811b0024000836d0e36238446c8acf166e069c797808d037e41e44f089c901360e9c122806f18fd026e79781a700020db404d90fd0c4a02c621381b90dcd026e7d184b113c202447c68b1c811b1c6c46c8b37034e105c0048001006a048c15b81690692049c04b81430d96088c0c8403d9e5e0db401e8a27172e31fc185806f8ba2109a01ec41706da048c15b90fd0692049c31281b1084d00261a28001801201bc0008a9b12e900060378a130012289420e8001025a02c40b3871901362edc46d88d90b96)) (q (ReplayFast.packedGroup 6 0x19ac87080da800f2fc430f88050a7a1dea000c017067a0004003801700de01cc38c88e111b232fc59b833f222a102c2e580e7003a42a46c7401d8762102c629801d0e6901ce00380170816000411883b5003d01be03980179536020c1b68099002e001c000809b037e0d1450f89e10e3223844718cbf11163cb40588a29187a2494797806e8137020c000826f015222dc39d873d0e32238465f82e88107026405981bf0136002c144871d11c2236465f8b370106418488989e114163cbc3ee81850d9e25842af408387fe002c04c871d11b22cdc46d890b051202cc0df809b002e001c000872d085a1a34433808303d605fc50189ed147206bc30f80cb065e09d41ae40e7941e291c72d8a20816709bc04d800b0132005c000871d11c2236465f8b37016644542df80b5222a0ba48b240b58ca63f04177824f212635a468582ec8167026409e83ff078a002c38e88d9166e0a2404d8017000e0004396842d0d1a219c04181eb02fe280c0d7861f01963c4416e8274810730f42df80828137000400b82d100160264003809b037e418438d88e3111602c6168812d076641b414280c714421bcc31f83c10639026e1dd82d10d6241b438e88e11766012e058804b053a2e2c2624099800e000400b8099074a08d402b806b013606fc88989e113ee43f4367912c8137000400b805704de026445b871911c2236465f8b370292069a04cc0170002015c003806b00161f7c081406b885a0bcc433857706fd015e01082b110b6123c1618890802f001c096806b00ae005c6aa831f1d75015e02b806b000203ac1d9406b800202cc02b80010d6201ac04c8d550b3a34e2035c5c50016000435880570e3a236459b873b0d961a0c8498f3d196a082404d8ebc80af039c0358057063e37fc501406b800202d407386b100d6239c34280eb8d96355200bc5c5002e088a073c001004202ce05980b58016015e2e28007025a387400bc6dd0db61b9c5db81b7033a0f2a003c017067a001c05a825f0e3a238c5c2907d11b22cdc4708bb3197e06fc02b8017068a444c83089f7139227843678c3d1e5e044c2e881e3062e1c3a05ac001002e015c1378051010a1c6447088d9197e2cdc0b69164816722dc6aa4057800e005c0008057068a02cc12f81bf20c21c744e488e111c632fc5c289e113ee248c33086130e5a0ecc36581130e0e16bc0f182df12ed02ce1a283a30d620144058c2b110b61034229817b058604548a182a080af000400380b104be015a058c001002e02a61a286b10562216c206844921660d1c623409994ca048c3788306800f0004199800680f30bbc74f8b70800f026412f8001002e001c1a280791f461c7424688d90a962cdc74f82ef0b7e30f488940999536001c03c800102ae005c0288085155616fc85982ef091a11aa003c09904be171403c801706da1c7446c8b37034e3cbc1d68625000e02c204cc5c500f2005c00088b718f902161d18653114207ca03cc01700021ac4010833300d6239c03c817b131d01e600086b100420ccc00b806b11ce1a14365825f044501ae358838c80bf08cc070403d80d60b2a00bc0171ba200f438e88e111b2238c65f8b3717062e1483e805f00f20cfc88a83df1e5e172c2e8808500ee42a4810895507da2a3c1b28a1712c216cc05a4085857e445203bcfbf00ed01e602f807388160ac4000405f807a005c6e8871d11c62e1483e88d9166e238465f88db12161cb40df805f013201cc2e5836904562eac52389cd13ca28c439c80e112c209d2039c03d002e374438e88db1216236459b81bf00be02642df807300f2021204ccc3d055228e203cc05f007a005c0df8dd10e3a238c5c2907d11b22cdc46d890b00f244541dc9061141627244f08f2f0ba231846bf82130abd01e62a884b100ef0554075407380be00f403c405f802e00f40df800100be374438e88db12160ac416883e50249017e000803d002e374402bc71d11b22cdc2e2873b0d960eca01ec0010666005c6e8871d1672015c01e80171ba21c740b488d91706017c1c0854680bf3f2c36782f5142e15545234057807a005c6e8800100ae42a4039871d11c2236465f8acf166e017c61e85bf013e26c400383ee80e7015c01e80171ba21f7c0d04057807a005c0c38dd10e3a238446c8cbf166e015c0ab8073222a16fc177824f1d3e02a42a5857309662e7a039c3ff0696154421680730d1a336c7a44057802e374438e88d9166e00f40c381a70b8a088c20b91150d960ffc1a580731e92154201ec017007a000480788d9166e05a40d3841700ae074c19d898e80af05a435881871f961b2c342868311ce3cf45df848f10b60be403b80a3013204fa01ec035002e374400086b10a6e1c740df828911c223645d98b37007a0edc158403d9ba2184c11185c50d960c0c50589c913c209fc026859f106e212a00bc001002e102c5d882311fb62db401e90a900ae3dcc03a8be10025015e6b38bbe807b2db42058fdb0462008456f8f72802f1cb40058017051200f4059871d11b623644858b3700ae172c1b48bab148e27345188e5b01c2095490f40b3807a005c00581690e3a236459b814700023b6c573403d802e002c00080210e3a236459b8b83007a02cc168836b034902ce2e283db18fe1dc201ec0210ca600f4168906c807b3f2c3658d2d131d0086358828d0069) (ReplayFast.packedGroup 6 0x44199800c8023003419e80010052287400889f307260034222839900b602844ed40298002287400889f307261c6c4708bb3001a102c39a803113b61a3408b89f301222fc43658028806303941008236805301346ca40118002003420589a30e6a1a3408b400d801a004400087ac801b00440068001005200c401e871911c232fc5678a3f14d609bc4a380a914e21ebc3878aad05fe00fa01ec3a300ae075c1a2823506e628bc03c856301160b3a018c001001a0044014871911c232fc5678a6b04de251c2ce85a3147e008453887af155a0b7c38784c912e500a65328a7d198a1b2c28c8bf10d1a0c1a00dc3ff10ce07ac0bf81ae8023000400680310022006c014906914e227cc50e800b141201ac51f83ff128e1cd438d88e1197e333c56588d9153e236c48583ff0d1a219c5f8861f03d605fc36881af01960d7c13886bd0abd00a6000803114e2002c50e894704de00f451f871d11c232fc567802914d61ebc371803f8e1e132416f85b30ef500a6006865300160004504803d0e3a23645c18a3f003600440188a71143a251c0148a4d17ba19342d9803f00aa18b410480670e690156005871d11c6222c096868d17e207f436980b507961fb201fc01b001a00441dd842d07fe1a34433861f03d60c8c04f83290a260b1a014c6531f82002c01f8d0b15d6032410482ef1e660b4c1f287350052115435d8956807f238465f88db12161cb41e2855119661b2c38384c90d1a386c024403d80220eec00d8031001a000403582910aee075c329828d0d1a219c30f840f03d603c419489030a96096c24682ec803700440968001006229c450e800b128e1cb404c803d13e641a438d801b11b6238446c88e3149a0d5c7178cbf1706222c2958c09021601c44d284f501aa258426485fd1e8e1faa01ec001006229c450e800b128e1c6446d88e111b2238c5678a9f111600f453587af11ee1b8c63a8d5d063214cc2c8849e807b00045048031001a1c6446c8b83153e287453888db1c5e203c40f8011025a002c4a3803d145e00fc52683750a56302408585a3134a01c405b403f802204ac006403d8e32238c44588d917061cb400d828d149a0d5c1ba868d0a5617f47a38bf100e21b4c1e54011800200c45388a1d001a28244a3872d13b62f5446d88e1121632fc008803d13e606fc834818700b6333c23a803f147e09d4070403f87fe03ec39a854b10ce3a7c0d580a307c500f60008a0913b62f544708acf11b6242c5a48031143a0034309894704de00f451f80e1243e0824170803f14d61ebc6ae85af043a1f5c2d98334807f276c5048a3f01b2194c0aa80550c5e065423a8904807b09bc00880011412276c5ea88e1159e32fc46d890b006229c40058a1d128e00f453587af0dc60a6c38782df09921a343bd842d17ca28ba01ec00d00020a34433803f02d20dfc1484011800228244ed8bd511b22e0c4708acf006229c450e800d0aaa16745268a3f002227cc834896914d615441a5848d007900460008a0917aa236c50e803114e238bc4708acf0016251c2d1801114d61ebc47b829b1aba14cc1724011800200c40068a0917aa236c2ce8a3f04de287446c8b830aaa29345388e2f11c6222c54f88e11766242c00589470c66194c01f8cb505b218b468a8475015e0824262835f027204c418c8d6b06f22694008403f801a194c346886717e2103c365829323fe32cc665803f1e0900c600680010d6200c42169068806300c40068001001600841dd8a3f0e3a23845d9859d00971ac41688021009641b2018c00d0016000450e8a0913b62f5446d890b00be28fc01081ad20d100360008a63001a28fc504871911b62c1c4a385b301350036018800d0002298c5048947011a29c4300868f082a27cc38c8bf10102045c30f86d30422086412e83dd066229343c387fa811b00c40068001068a41a401a8083811a10dc21a831d028500c60008a0913b62f5446d803112160e6c0068345145e2f940414031800228244ed839b001a02c44cf84750062152c69283d8816300040068a63068a41a400480b1016705a40c840b19412276c5ea88d91706238456788db12162c1c1cd89470012167c526852b0bae3a84604849b01fe01cc53585ff1a262bec25385cc80e7184415b8437063900360008a09143a002c0f688db11b22a7c006899f0732298c5388475160e2be4347890b128e3f4424081a3000d005e2cf882b1e9900360008a63002e003451f8073141207b446d890b160e002c4a382d1145e38f404dc7b71e8a16bc1f5400d80e6000450481ed11b22a7c4708bb311b6242c005895f03a641a413783bb143a251c01a800d10b61cd48c6868d031e07ac07881af000e0314240847702b901ce00080730133167451f4073825a198400081ed11c6222c46c8b83153e238465f8a1d0016257c526852b00e20d5c4a383751d5e3d1c2fe859f078e0b7c3f540178002298c50481ed11b6242c50e89db002e01cc4f9906904fa074c51f4073802e00044ed8a0903da236c485800b05a228bc5f28073010728fc46d8b0714c6251c22287b721e101ce00b806f85a200d40c8800d02d2216c0e88735231a0b3c2b08d0b01861bcc13140178002276c50481ed11b22e0c54f88db1216002c50e85550b3a293451f8017055641a200bc00104de298c2cf89470b46001c34687350062))) (q (q (ReplayFast.packedGroup 6 0x763a88001012a053409d8005036600340c0818d017e0074004816303ce03a407c859d01c50076000814d02760034002800b017e086c00a81b3012a085c4638e530f15006e298853309ea05bc05280ad01ed0066000800505a2079a006c751067a000400f80058002008c002801d0002058c010814d0a4600340c48019030200c40608bb10ca604ec005800102c60534291818d17f624e447e88fb166e043408581091cee207c4d281210b3a16bc2d980f901961e3406f801b085900c600e8001044a382200cc001001a0624010814d000a00740b1801901820a2c39182b68033000400681890c0e000400688c7003a058c010814d0a460894703400d800200840a680050c261cb400680c10ca600640fa400d803a00041128021029a058c0188181001a3832018c0a90009008639b8005003a00040b18021002a06244638ff5018200c45d88181001600d40b185d50a562fec2d58bad11fa23fc480810918b221b465f888b0e1a3d1c6bd8338806b001439b801d0002058c01081891fea00c40608bb10016060432988c7002a0a340b0886711fa23fc1bf8c59197e037c1b980690e1a05a411e8329077603c41c182a280630004060802104de0e8c0478085051629f41c38fa300a2054c236814b0a91001600080230002025400280c1003a00046288162802317fc02e82730c350016000801d0ea202fc1be80050ea2000405f8345003a058c0088083003a0e8c1a2826100a20d1c0598fa3067a239401880ff024e16ac04b86cb028500c61a2815f00e618fc0a14011803a00140008751017e089404a8163031a0534102852300620cf4008813a8063211c47d80fc801b0074000814d02c621b447e8b150032037a002c001003a089404a800504b20622002c0010302025400e8163031a1d4405f800d025a00c4002832110b6002c01a81d30e6a463406f868d02ea03c458a82cd06ce152c47e810d021611d444c81d9080100d6000812d003a08940b1852b175a00d401e885f10d622147a38338807b000400e8163006a14ac5d680950c0a180c023884106a606dc1b18734806b108c36e850f05fe230a018c001003a089404a8163031a09bc0a682050062148c2ce810b05a2037c58a8ded11fa1d7c67b8779204500363a889a30002060405f801d02c603e40848031012a04ec005806f181200344354031800200740b1814d0b3a3ad4168886d0156037a00ec001003a1d4405f8031067a2ec419f81810182037c36a8d1d099e0052018c0010ea202fc01880150312231c0008095006a1c1c11088bf098e203c175403599860252018c01d0642000400e814d0062000404a80c10bfe1d4405f86d5037a301a018c9a3003b1d4400e8001017e00244638189002a00c466280c1006a05341a280df054e181c0218707118222fc45e8e770ff2203c59b852912aa035c19b4035800200740048cc501820e8c05f88c7031200541538707117a08d459b8d3d00f100a60c08001005100c60008181003a02fc0048029918e062400a8707117a2cdc0b0401d8002025405f8009118e062400e8c010299007600080bf00120624000809507e6330a004c0010012079c00e86b10859007600e80090002007e1a281e6803b000400481e70556053400cc59d05a1002600e80a9000202fc00e812301821b541b68009029a09bc04a85ff00320d1406f8029003e04b408e839f0116206c167877f0ae6013c03d4029800202fc00e813b0012053409180c1012a00641a280df0bfe1b540c6801f023a022c6038043059e1a8c3528129101223fc71e853b0e79007e0008009029a02fc00e8123018202542ff86d5013a01441a18c06803b0004004814d0cc202fc09d800b03020074060801f0c26167416880df1c9a23f447f8807197e38f400086d5031a1cb438382df0b5e25da00fc001017e030436a818d012a17fc00c82d101be107472688c311fa23fc1268899100e1fe465f91ed1c7a18d403f40198b8a006200ec00b0012000409d801d0ca6309c00f82cf04a1007e2ce814c803b00040c0814d017e063404a82030b3a0b4406f801d160e242c66e80111c7a1c4c31a87910c350076408884711f61d02008cb071692217c2d785b301a5002601a800112be00240c0800b01f2008404a80bf027601bc2e2801d001b20c44858b07000202fc2e2818d001a1c4c29985311d36004406f8da90856240444585fd025e162c1ae835f1e620b8409a4011800202fc1ff842d231a1a340c78011008200ba00ec88511f617f439d873f1b520774365841701be0ffc0e7400d800202fc2e2818d1216217c00680df0856168c080875f0b4e1e44008400d800202fc0c6872d078a0ffc216918d0d1a063c00888270b4e0034691806307ed004613f88fd11fe316465f846105821c1a006c5a70532033410c835e80031d44006833d000200c44f9871911c22b3c008800d143a00f400e8a6b12d229c416880c709510076014803100220034205803f00a600740e3801f076207ac0778164807f0044000803113e628741c980290e3223645c18a3f001a251c4ed8077149a19344a485b30b921c644708bb30fd2013402d831708ea187c7db8286807b00040148098806300040148a3f002200344a3826f067a2ec41d78a1d14d61c642ce88e111b232fc5d98acf009629c43d786070dc635743b483008053) (ReplayFast.packedGroup 6 0x3c006871911b6242c1cd83450012385438c88db023e184c471888b11c22b3c65f890b005601462cf839b17ca00c42d683130f7a11a4383874f1cca25da027c2b90042001400f839b0006005c38c88db001a047c2ce801d087209bc48590b3068a12340048be500a2013c1f38fd080a3167c08f404f803e1c64471888b0b3a0074015803105320cd43fe87d70f7a184c38c88e1159e32fc46d890b003e0e6c2a580cb0a6a0d7c125821c8057171c5d14027843a1fd425f4005800a0ae40188021002e003c18f871b11b6236454f8b83004e00a41238aa306f20704006811f0056004c2958b190e02217a015c2b90042009c0148005063e005c38d88db001a000c00788e1159e25a4017803911b22a7c12383791546238c4458cbf121600ac08f81c1004200a40018613025a002470a85a30b3e00c44bb8299019e3ea43b04027800a0ae4010831f0e3623645c188e1159e000c1d2800d023e10e40278013004e30241058d3a809f005c7cb8347047a2ab4017803904d500ae1a784330bda1d3437a81e9023615440ed8ef1021e4542002c0050016000c006811f03860ae400b871b11b22e0c01580bd023e013c7578012809f15dc1a5804e80571c6c46d890b023e00ac004805100a7167400e4051800600c408f826f0aee184c475859f0852013c06581ef1e220d7c1f3832a809f21fc2144005801a047c0e18005068a00ae01580170026170413c402b80561c62002c439023e0eec08e83451f2e09048598f810bda36c4778846d03d2076c14f8005021e34140c5890d02ba01d414781a8804f047c009802f002e14ac30380268057236c46c802b17060e5a025ce55001d012615c8022800300040364037800200da016c0010059011e0008238808b0004251402580020092021c001020d010600091be807f0004826403d800242c201ac0011df500c60008942805f000453740298002286a011c00102e500860008a06803f00044ec401d800228f200bc00114d100560008a7680270004525401180022982007c00113e100260008a2c8007000c004811f0002003a004c00313fe001c52d8a631f36000459d8a610e36236459b873b038a236c3f1857111c232fc57185b706120022001c001000e003408f80030b4229a2001c2b9000e00340e180050006168c08f40038e36236c58391ed175223845678cbf0bfe047c29b80110cc2004c42f853300061a8c8d0801480071c6c46d85eb0bfe217c58391ed11c6222c4708acf103e242c14c83850496000c157831903c21002008c00117522b3c65f85ff209a128c8d08415002218e2009c001145a2c1c8f685ff023e19841a28a1b0aa6217c29980130d46005620a802f1bce1c42009c5ff06260cd43a787f704220af2003c001001a047c003800f8b422982003c00d023e1684000871b11b6242c26988d9153e23845d9800d0386047c002800f04de0054009801704ca286c00c849b17fa168c00340199e52433c11e85ed19e1005e000826f0e36238c44588d917062a7c46d890b023e292c2e08ea109363ca413080590b3e3d1c003401380021bbc330871b11c6222c46c8b8311c22ecc46d881f1216047c29b868d0d461a940768685098e0ab400982651436005c3898531063200641c28a2d1d8a17b4049401997660844798800303f604e411e8be30985005e418881f12162c8c7a286030c2e3d6c30a835f009212ec0cf813502d6141c14c876107a9004e000868d01da131c08f8a4b002614ac30b885e802b000438d88db160e047c826802514de187443c8211002d003e000871b11b62c1c48584d311b22e0c4708bb3001a070c08f800513e242b457c8a6f0dde005473184750dd6032c00c809119f6003a00cc00111b22e0c5258ea109360244323401580022c1c0e189f115f229bc37790ad023e1a340768685098e004c13281df0399004e0008831160e292c29585c11d422c8c2c785a31dba1e443af845f0885003e00089f1008a2d0477d4005800200140b985b1029900268ef89510e1d0016000800f13f228f40048001001e28f451a89f9124e1c6c2da85a10b6e236c47088d9023e1f8c01587e9166e2a7c51f8df3221e3cbc14c813d068a283400287dd0801003e000859d05650036000817880130e3c05d8ee2800b0a5c05c89de8003003400480190ea200540008333017e007407c80050b8a0564110800f00260b14043401d8666059a002c00900321d4400080bf067e037c00681811b5223f462c8333000a029c20e81b307222b140a281628033002420580190562005200cc001029a00140d9800d0302002404a8751017e006406f801f0046030400e82250041008e36a80dc804300340048001029a00543a8801901be001405f801f014e02840d9818101f205145c78162803f1d4405f800503660604389852302c6007406086d516f2393200ec0050289006619f8008802b1d440008189002a00340c08009017e0cfc82980de80131d4400080050012006435882688033002400080bf001a00a2004c001017e006409d800d030200140d9800b012a007400481e702c6074c2958185003e180c30281630a5608940c68bad008e310c420835310da0a9421283cb110e3d1a00fc3ff1836233a00ec001027600140d98095017e0624463899a80331d44000814d003a167400c401d801a000400e8029017d)) (q (ReplayFast.packedGroup 5 0x5e001833d0d0a2db40ef8f488003003415c80090002007c08f80530e42236454f88e1159e32fc46d8831023e00dc2d18021005200cc00b80030072009a00bc0170062011401782df1aba3994186801a806f005c39088e3111623845678cbf11b62c1c018811f002217fc01b85330a620abc74d83190b4607843c286a517f23432013c027018e00ea020c04b0985000615c800d023e014c00182b9002e003408f8fb9000100ee16c8b6c806b3ee400140278006359407a8dc701a1008619e80028017000c2bb86b48007012415c8027001600a4006811f0006001e009871d0b8214ac47088d911c632fc54f8b83111634bc2aa80710bfa3d1c25080330795000e006811f0006009c00580070c260ae40108029006200ec00f804711b6238446c88e3197e2ecc54f8b851116167401585a3006601040078035009a167c025c84b106a20ec1b28b6100c9010608f859d006600ac485854f0e6e00c4319826f03ca17b402085c306e20d641e68d5b009604cc09c837906be07c4129404b8b8600cc4078141063216242cf8f4506ee0b7c1e3866d0cc626940fc40418066047c2d1859f008217f2019c805006501061378031009613fc0208d61005e1b4416f82668097184c1b8840110720a6442582df02661b2c09b83788077003408f82b90042009c01480030016001c029871911b22a7c4708bb3197e236c08f8613006214dc2bb803b05f6079421d800f009616fc0568d610ada15a441b802f01fe126c71783790976130c24382770d261c42025c71911c6222c46c8a9f11b6242c096859f0bfa168c2c88429019e032c5e34027857200840018027003e2f5447088d911c62ecc5c1888b001a047c2ce801d04ca004c0b485c1181217f4099815a804f000c15c8021006204b438c88db11b2238c4858b831116003408f843904ca004c2e08c090bfa167c7a380ff036a1fac1a28009056e012a002c5df08421cfa001c005057200c40108017003e1c641cd88db11b2000c4858a9f0c26013c0148027001e091c1bc81050202015400a811f0b3a00741c580091c2a1c6446d80310736236454f824706f204140808055002a047c4708acf197e242c02840558e32236459b88e1159e31fc57188d50eb9009e15c8021009e00a400b80050e32238c44588d9170623845678cbf11b6207c485801f0736000c018800d023e15542f58013004e0154004843305be01146af803906a101561cd83e71e66348c171820f05aa246427a8761079d009e08f85a3023e09bc3098017006200ac02a8d5d0b3e0cd418987d7004d015608f801700621ef42cf8298809f0ae40108005003e0e6c0018017009e) (ReplayFast.packedGroup 4 0x1a065c0118003067e0004006811f0572014a000c0010042001c00681970009001e001800d023e00041c480f3006a1c6446c88e317060ae4009802d0b8203fc173400580520e5400f40018572000400280070012004c08f805300060084014872111c6222c46c8b8311c232fc08f8ba1001e002c017852b006215542e08f4700e2333c2cf80ce801700a439088d917062a7c4708cbf023e14ac39b86330cc2005c3468ea100e21c1c01984a10ee5002600282b90012014c08f4009857200240078005000e008401485370e42238c44588d9153e23845d98cbf0c26047c018800b003e00cc2d1804d0056167c020400980060ae40008005000e047c0ea8cbb09f611d4004801d0a4a1d2c5de40099742000a003c005057200840148009000e047a004c0030002051400082b9000a0084014826f00221c6c471888b11b22a7c4708cbf11b6047c00a885f063200cc2c88009005e00fc021819b0e220d9416d88ba80130024001401580060094004cfbf0031001615c800900020054010803d000a241c00a40058052005401380130e42236c46c881f166e2a7c2a28955000a24940348e0b069a02243df87f70035009e3ef8003005200547df872115422c6a00dc07d03ee0aec16b806121cd005e07686ef0d0a005c0ef8b051e51)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460727 : (runProg 6 (evenMask 217) (s2460727,get4 s2460727 0) p2460727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h32 h36 h44 h46 h48 h52 h56 h58 h59 h61 h96 h100 h105 h112 h113 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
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
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u110 := (R u46 Z2329 46)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2460727 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u89 (R u65 Z826 65) 89),Z4057,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,Z1514,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z293 7),Z3756,(R u7 Z293 7),(R u7 Z293 7)⟩,(R Z973 u52 52),(R u36 Z1705 36),Z2742⟩,⟨⟨Z477,Z3885,Z477,Z477⟩,(R u7 Z1118 7),(R u7 Z1971 7),(R Z2855 u120 120)⟩,⟨⟨Z619,Z3974,Z619,Z619⟩,(R u89 Z1360 89),(R (R Z2274 u100 100) u112 112),Z3372⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z871,Z4080,Z871,Z871⟩,Z1550,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3784,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z998,(R u36 Z1751 36),(R u56 Z2764 56)⟩,⟨⟨Z516,Z3910,Z516,Z516⟩,(R u71 Z1153 71),(R (R (R Z2063 u100 100) u112 112) u120 120),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3994,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R u96 Z1402 96),(R u48 (R u46 Z2332 46) 48),Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3645,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z902,Z4123,Z902,Z902⟩,Z1576,Z2627⟩,⟨⟨(R u65 Z399 65),Z3828,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1034,(R (R (R u36 Z1823 36) u44 44) u52 52),(R Z2801 u120 120)⟩,⟨⟨(R Z550 u44 44),Z3934,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 (R u89 Z1251 89) 121),Z2158,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4014,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1421,(R u48 Z2383 48),Z3469⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3707,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z933,Z4151,Z933,Z933⟩,(R u1 Z1647 1),Z2700⟩,⟨⟨Z446,Z3862,Z446,Z446⟩,(R u6 Z1074 6),Z1892,Z2818⟩,⟨⟨Z577,Z3950,Z577,Z577⟩,(R (R Z1294 u25 25) u58 58),Z2201,Z3321⟩,⟨⟨(R u48 Z746 48),Z4034,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u89 Z1471 89),Z2408,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3568,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z845,Z4062,Z845,Z845⟩,(R u96 Z1519 96),(R u57 Z2502 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3761,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z978,Z1724,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z484,Z3898,Z484,Z484⟩,(R u7 Z1126 7),(R u7 Z1977 7),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R Z628 u69 69),Z3978,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,(R u46 Z2278 46),Z3378⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3602,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,Z4085,Z878,Z878⟩,(R Z1558 u32 32),Z2586⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3791,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1002,Z1763,(R u56 Z2768 56)⟩,⟨⟨Z524,Z3918,Z524,Z524⟩,Z1163,(R u57 Z2074 57),Z3098⟩,⟨⟨(R u70 Z667 70),Z3998,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1409,(R u46 Z2336 46),Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3654,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,Z4129,Z909,Z909⟩,(R u128 (R u96 Z1617 96) 128),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z3832,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,Z1045,Z1858,(R Z2805 u120 120)⟩,⟨⟨Z554,Z3938,Z554,Z554⟩,(R u121 (R u89 Z1258 89) 121),(R (R Z2167 u105 105) u122 122),(R u128 Z3247 128)⟩,⟨⟨(R u71 Z717 71),Z4018,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1431,(R u48 Z2387 48),Z3473⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3716,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z945,Z4156,Z945,Z945⟩,(R u1 Z1656 1),Z2710⟩,⟨⟨Z453,Z3873,Z453,Z453⟩,(R u70 Z1089 70),(R Z1902 u69 69),Z2823⟩,⟨⟨Z583,Z3958,Z583,Z583⟩,Z1312,(R (R Z2217 u105 105) u123 123),Z3325⟩,⟨⟨(R u96 Z771 96),Z4041,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1487,Z2422,Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3574,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z4068,Z854,Z854⟩,Z1525,Z2511⟩,⟨⟨(R u71 Z308 71),Z3769,(R u71 Z308 71),(R u71 Z308 71)⟩,Z984,(R Z1741 u100 100),(R u56 Z2755 56)⟩,⟨⟨Z496,Z3902,Z496,Z496⟩,Z1132,(R u71 Z1997 71),(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64)⟩,⟨⟨(R u6 Z635 6),Z3982,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1383,Z2317,Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3620,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z886,Z4113,Z886,Z886⟩,(R u96 Z1563 96),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z370 1),Z3805,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1009,Z1786,Z2784⟩,⟨⟨Z529,Z3922,Z529,Z529⟩,(R Z1184 u32 32),(R u57 Z2081 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z686,Z4004,Z686,Z686⟩,(R u96 Z1413 96),(R u48 (R u46 Z2341 46) 48),Z3434⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3661,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z919,Z4134,Z919,Z919⟩,(R u128 (R u96 Z1626 96) 128),Z2675⟩,⟨⟨Z427,Z3839,Z427,Z427⟩,(R Z1055 u69 69),(R Z1875 u5 5),(R u56 Z2809 56)⟩,⟨⟨Z560,Z3942,Z560,Z560⟩,Z1269,Z2181,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R u71 Z726 71),Z4025,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1451 u25 25) u61 61),(R u48 Z2392 48),Z3488⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3722,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z952,Z4161,Z952,Z952⟩,(R u65 Z1679 65),(R Z2721 u61 61)⟩,⟨⟨Z460,Z3877,Z460,Z460⟩,(R u70 Z1099 70),(R u46 (R u6 Z1923 6) 46),Z2844⟩,⟨⟨Z599,Z3962,Z599,Z599⟩,Z1330,(R Z2221 u123 123),Z3335⟩,⟨⟨(R u1 Z795 1),Z4046,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1499,(R Z2429 u112 112),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z4074,Z863,Z863⟩,Z1545,Z2560⟩,⟨⟨(R u71 Z312 71),Z3778,(R u71 Z312 71),(R u71 Z312 71)⟩,Z990,(R Z1745 u100 100),Z2759⟩,⟨⟨Z506,Z3906,Z506,Z506⟩,(R u71 Z1146 71),(R u71 Z2003 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3986,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1390,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3403⟩⟩,⟨⟨⟨Z88,Z3635,Z88,Z88⟩,⟨Z895,Z4118,Z895,Z895⟩,(R u96 Z1567 96),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u1 Z383 1),Z3823,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1025 u5 5),(R Z1797 u100 100),Z2788⟩,⟨⟨Z538,Z3928,Z538,Z538⟩,(R u96 Z1200 96),(R u46 Z2122 46),Z3231⟩,⟨⟨(R u7 Z695 7),Z4010,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1417,(R u46 Z2346 46),Z3441⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3670,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z926,Z4139,Z926,Z926⟩,(R u128 (R u96 Z1633 96) 128),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z437,Z3858,Z437,Z437⟩,(R u6 Z1067 6),Z1884,(R u56 Z2813 56)⟩,⟨⟨Z568,Z3946,Z568,Z568⟩,(R Z1290 u25 25),(R (R Z2193 u44 44) u59 59),Z3317⟩,⟨⟨(R u71 Z732 71),Z4030,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u89 Z1460 89),Z2396,Z3498⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3743,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z959,(R u36 Z1696 36),(R Z2726 u61 61)⟩,⟨⟨Z469,Z3881,Z469,Z469⟩,Z1105,(R u70 Z1941 70),Z2849⟩,⟨⟨Z609,Z3968,Z609,Z609⟩,(R (R Z1346 u25 25) u59 59),Z2259,Z3351⟩,⟨⟨(R u1 Z811 1),Z4052,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1508 96),(R Z2433 u112 112),Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3563,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z830 65),Z4058,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z294 7),Z3758,(R u7 Z294 7),(R u7 Z294 7)⟩,(R Z975 u52 52),(R u36 Z1707 36),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z478,Z3895,Z478,Z478⟩,(R u7 Z1120 7),(R u7 Z1973 7),(R Z2856 u120 120)⟩,⟨⟨Z622,Z3975,Z622,Z622⟩,(R u89 Z1362 89),(R (R Z2275 u100 100) u112 112),Z3373⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z4081,Z872,Z872⟩,Z1552,Z2579⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3786,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z999,(R u36 Z1752 36),(R u56 Z2765 56)⟩,⟨⟨Z519,Z3911,Z519,Z519⟩,(R u71 Z1155 71),(R u57 Z2067 57),(R u128 Z3095 128)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3995,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R u96 Z1406 96),(R u48 (R u46 Z2333 46) 48),Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3651,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z903,Z4125,Z903,Z903⟩,Z1578,Z2630⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z3829,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,Z1037,(R (R (R (R u36 Z1824 36) u40 40) u44 44) u52 52),(R Z2802 u120 120)⟩,⟨⟨(R Z551 u44 44),Z3935,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 (R u89 Z1252 89) 121),(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u7 Z704 7),Z4015,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1425,(R u48 Z2384 48),Z3470⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3708,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z937,Z4152,Z937,Z937⟩,(R u1 Z1649 1),Z2701⟩,⟨⟨Z448,Z3863,Z448,Z448⟩,(R u6 Z1076 6),Z1895,Z2819⟩,⟨⟨Z578,Z3951,Z578,Z578⟩,(R Z1295 u58 58),Z2203,Z3322⟩,⟨⟨(R u48 Z752 48),Z4037,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1478 u125 125),Z2419,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3569,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z4063,Z847,Z847⟩,(R u96 Z1520 96),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z301 71),Z3762,(R u71 Z301 71),(R u71 Z301 71)⟩,Z979,Z1725,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z490,Z3899,Z490,Z490⟩,(R u7 Z1127 7),(R u7 Z1978 7),(R u56 (R (R Z2882 u40 40) u52 52) 56)⟩,⟨⟨(R Z631 u69 69),Z3979,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1377,(R u46 Z2281 46),Z3380⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3610,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z880,Z4087,Z880,Z880⟩,(R Z1559 u32 32),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3792,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1003,Z1772,Z2770⟩,⟨⟨Z526,Z3919,Z526,Z526⟩,(R u56 Z1167 56),(R u57 Z2076 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u70 Z670 70),Z4001,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1410,(R u46 Z2337 46),Z3427⟩⟩,⟨⟨⟨Z141,Z3656,Z141,Z141⟩,⟨Z911,Z4130,Z911,Z911⟩,(R u128 (R u96 Z1620 96) 128),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z421,Z3833,Z421,Z421⟩,Z1048,Z1860,Z2806⟩,⟨⟨Z555,Z3939,Z555,Z555⟩,(R u121 (R u89 Z1260 89) 121),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3257⟩,⟨⟨(R u71 Z720 71),Z4021,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1436,(R u48 Z2388 48),Z3477⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3718,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z947,Z4157,Z947,Z947⟩,Z1661,Z2712⟩,⟨⟨Z454,Z3874,Z454,Z454⟩,(R u70 Z1091 70),Z1905,Z2824⟩,⟨⟨Z590,Z3959,Z590,Z590⟩,(R Z1321 u122 122),(R Z2218 u105 105),Z3328⟩,⟨⟨(R u96 Z777 96),Z4042,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1488,Z2424,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z4070,Z856,Z856⟩,Z1526,Z2541⟩,⟨⟨(R u71 Z309 71),Z3773,(R u71 Z309 71),(R u71 Z309 71)⟩,Z986,(R Z1742 u100 100),(R u56 Z2756 56)⟩,⟨⟨Z500,Z3903,Z500,Z500⟩,(R u71 Z1139 71),(R u71 Z1999 71),(R u57 Z2926 57)⟩,⟨⟨(R u6 Z638 6),Z3983,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1384,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3629,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z889,Z4114,Z889,Z889⟩,(R u96 Z1564 96),Z2594⟩,⟨⟨(R u1 Z373 1),Z3816,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1013,Z1789,Z2785⟩,⟨⟨Z532,Z3925,Z532,Z532⟩,Z1190,(R u57 Z2083 57),(R u128 Z3199 128)⟩,⟨⟨(R u7 Z688 7),Z4005,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1414 96),(R u48 (R u46 Z2342 46) 48),Z3436⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3663,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z921,Z4135,Z921,Z921⟩,(R u128 (R u96 Z1628 96) 128),Z2677⟩,⟨⟨Z431,Z3840,Z431,Z431⟩,Z1057,(R Z1877 u5 5),(R u56 Z2810 56)⟩,⟨⟨Z562,Z3943,Z562,Z562⟩,Z1280,Z2185,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u71 Z727 71),Z4026,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1453 u25 25) u61 61),Z2393,Z3489⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3724,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z954,Z4165,Z954,Z954⟩,(R (R Z1687 u105 105) u113 113),(R Z2722 u61 61)⟩,⟨⟨Z463,Z3878,Z463,Z463⟩,(R u70 Z1100 70),(R u6 Z1924 6),Z2845⟩,⟨⟨(R Z601 u5 5),Z3965,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1339,(R (R Z2222 u105 105) u123 123),Z3337⟩,⟨⟨(R u1 Z798 1),Z4047,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1500,(R Z2430 u112 112),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3586,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z4075,Z866,Z866⟩,Z1546,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 Z313 71),Z3780,(R u71 Z313 71),(R u71 Z313 71)⟩,Z992,Z1746,Z2760⟩,⟨⟨Z507,Z3907,Z507,Z507⟩,(R u71 Z1148 71),(R u71 Z2004 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z647 6),Z3987,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1391,(R (R Z2328 u105 105) u125 125),Z3408⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3641,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z4120,Z896,Z896⟩,(R u96 Z1569 96),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u1 Z386 1),Z3825,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1027 u5 5),(R (R (R (R u36 Z1820 36) u40 40) u44 44) u52 52),Z2796⟩,⟨⟨Z539,Z3929,Z539,Z539⟩,(R Z1212 u120 120),(R u46 Z2124 46),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4011,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1418 96),(R u46 Z2348 46),Z3443⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3680,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z928,Z4147,Z928,Z928⟩,(R u96 Z1634 96),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨Z440,Z3859,Z440,Z440⟩,(R u6 Z1069 6),Z1886,(R u56 Z2814 56)⟩,⟨⟨Z569,Z3947,Z569,Z569⟩,(R (R Z1291 u25 25) u58 58),(R (R Z2194 u44 44) u59 59),Z3318⟩,⟨⟨Z735,Z4031,Z735,Z735⟩,(R u89 Z1465 89),Z2398,Z3500⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3746,(R u7 Z285 7),(R u7 Z285 7)⟩,Z962,Z1699,Z2729⟩,⟨⟨Z471,Z3882,Z471,Z471⟩,Z1110,(R u70 Z1950 70),Z2850⟩,⟨⟨Z610,Z3969,Z610,Z610⟩,(R Z1347 u59 59),Z2265,Z3352⟩,⟨⟨(R Z814 u25 25),Z4053,(R Z814 u25 25),(R Z814 u25 25)⟩,(R u96 Z1509 96),(R u48 (R u46 Z2439 46) 48),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3564,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u89 (R u65 Z832 65) 89),Z4060,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,Z1517,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z295 7),Z3759,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z976 u52 52),Z1710,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z480,Z3896,Z480,Z480⟩,(R u7 Z1122 7),(R u7 Z1974 7),(R Z2857 u120 120)⟩,⟨⟨Z625,Z3976,Z625,Z625⟩,Z1365,Z2276,Z3375⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3598,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z4083,Z873,Z873⟩,Z1553,Z2580⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3787,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1000,(R u36 Z1754 36),(R u56 Z2766 56)⟩,⟨⟨Z521,Z3912,Z521,Z521⟩,(R u71 Z1156 71),(R u57 Z2070 57),(R u128 Z3096 128)⟩,⟨⟨(R u70 Z661 70),Z3996,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1407 96),(R u46 Z2334 46),Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3652,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z4126,Z905,Z905⟩,Z1579,Z2639⟩,⟨⟨(R u65 Z405 65),Z3830,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1039,(R (R (R (R u36 Z1825 36) u40 40) u44 44) u52 52),(R Z2803 u120 120)⟩,⟨⟨(R Z552 u44 44),Z3936,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 (R u89 Z1255 89) 121),(R (R Z2165 u105 105) u110 110),(R u128 Z3245 128)⟩,⟨⟨(R u7 Z706 7),Z4016,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,(R u48 Z2385 48),Z3471⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3710,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z939,Z4153,Z939,Z939⟩,(R u1 Z1650 1),Z2704⟩,⟨⟨Z450,Z3866,Z450,Z450⟩,(R u6 Z1077 6),(R Z1900 u69 69),Z2820⟩,⟨⟨Z579,Z3952,Z579,Z579⟩,(R u89 Z1298 89),Z2205,Z3323⟩,⟨⟨(R Z760 u32 32),Z4038,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1481,Z2420,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3570,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z4066,Z849,Z849⟩,(R u96 Z1522 96),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z302 71),Z3763,(R u71 Z302 71),(R u71 Z302 71)⟩,Z981,Z1727,Z2753⟩,⟨⟨Z493,Z3900,Z493,Z493⟩,(R u7 Z1129 7),(R Z1979 u40 40),(R (R u56 (R Z2883 u40 40) 56) u64 64)⟩,⟨⟨(R Z632 u69 69),Z3980,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1378,(R u46 Z2283 46),Z3382⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3611,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,Z4088,Z882,Z882⟩,(R u96 Z1561 96),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3801,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1004,Z1783,Z2771⟩,⟨⟨Z527,Z3920,Z527,Z527⟩,(R u56 Z1170 56),(R u57 Z2078 57),Z3158⟩,⟨⟨(R u70 Z676 70),Z4002,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1411,(R u46 Z2339 46),Z3432⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3658,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z913,Z4131,Z913,Z913⟩,(R u128 (R u96 Z1622 96) 128),(R Z2645 u123 123)⟩,⟨⟨Z424,Z3835,Z424,Z424⟩,(R Z1051 u69 69),Z1869,(R u56 Z2807 56)⟩,⟨⟨Z556,Z3940,Z556,Z556⟩,(R u121 (R u89 Z1261 89) 121),(R (R Z2169 u110 110) u122 122),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z721 71),Z4022,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1442,(R u48 Z2389 48),Z3479⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3719,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z950,Z4159,Z950,Z950⟩,(R u65 Z1670 65),Z2713⟩,⟨⟨Z457,Z3875,Z457,Z457⟩,(R u70 Z1093 70),(R u6 Z1912 6),Z2832⟩,⟨⟨Z592,Z3960,Z592,Z592⟩,Z1322,(R (R Z2219 u105 105) u123 123),Z3331⟩,⟨⟨(R Z787 u112 112),Z4043,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1490,Z2425,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3577,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z4071,Z858,Z858⟩,Z1532,Z2547⟩,⟨⟨(R u71 Z310 71),Z3775,(R u71 Z310 71),(R u71 Z310 71)⟩,Z987,(R Z1743 u100 100),(R u56 Z2757 56)⟩,⟨⟨Z503,Z3904,Z503,Z503⟩,(R u71 Z1142 71),(R u71 Z2000 71),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z641 6),Z3984,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1385,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3388⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3632,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z892,Z4116,Z892,Z892⟩,(R u96 Z1565 96),Z2610⟩,⟨⟨(R u1 Z377 1),Z3818,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1019,(R Z1794 u100 100),Z2786⟩,⟨⟨Z533,Z3926,Z533,Z533⟩,(R u96 Z1191 96),Z2086,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u7 Z691 7),Z4006,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1415,(R u48 (R u46 Z2343 46) 48),Z3437⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3666,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z924,Z4137,Z924,Z924⟩,(R u128 (R u96 Z1631 96) 128),Z2682⟩,⟨⟨Z433,Z3841,Z433,Z433⟩,(R u6 Z1063 6),Z1880,(R u56 Z2811 56)⟩,⟨⟨Z564,Z3944,Z564,Z564⟩,Z1283,Z2188,(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨(R u71 Z729 71),Z4027,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1454 u25 25) u61 61),Z2394,Z3491⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3735,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z956,Z4166,Z956,Z956⟩,Z1693,(R Z2724 u61 61)⟩,⟨⟨Z466,Z3879,Z466,Z466⟩,(R u70 Z1102 70),(R u46 (R u6 Z1925 6) 46),Z2846⟩,⟨⟨(R Z602 u5 5),Z3966,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1344 u25 25) u59 59),Z2252,Z3339⟩,⟨⟨(R u1 Z802 1),Z4048,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1502 u32 32),(R Z2431 u112 112),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z4076,Z868,Z868⟩,Z1547,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3782,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z993,(R u36 Z1748 36),Z2761⟩,⟨⟨Z510,Z3908,Z510,Z510⟩,(R u71 Z1150 71),Z2005,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3988,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1395,(R u48 (R u46 Z2330 46) 48),Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3642,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z4121,Z898,Z898⟩,(R u96 Z1570 96),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z391 u25 25),Z3826,(R Z391 u25 25),(R Z391 u25 25)⟩,(R Z1028 u5 5),(R (R (R u36 Z1821 36) u40 40) u44 44),Z2797⟩,⟨⟨Z541,Z3930,Z541,Z541⟩,(R u121 (R u89 Z1246 89) 121),Z2126,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4012,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1419 96),(R u46 Z2354 46),Z3445⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3697,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z929,Z4148,Z929,Z929⟩,Z1640,(R (R Z2698 u100 100) u120 120)⟩,⟨⟨Z442,Z3860,Z442,Z442⟩,(R u6 Z1071 6),Z1889,(R u56 Z2815 56)⟩,⟨⟨Z574,Z3948,Z574,Z574⟩,(R (R Z1292 u25 25) u58 58),(R (R Z2195 u44 44) u59 59),Z3319⟩,⟨⟨Z739,Z4032,Z739,Z739⟩,(R u89 Z1466 89),Z2399,Z3501⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3749,(R u7 Z286 7),(R u7 Z286 7)⟩,Z963,Z1701,Z2730⟩,⟨⟨Z472,Z3883,Z472,Z472⟩,(R u7 Z1113 7),(R Z1952 u110 110),(R Z2853 u120 120)⟩,⟨⟨Z613,Z3970,Z613,Z613⟩,(R (R Z1348 u25 25) u59 59),(R (R Z2270 u100 100) u112 112),Z3353⟩,⟨⟨(R u65 Z821 65),Z4054,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1510 96),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3566,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u89 (R u65 Z835 65) 89),Z4061,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,(R u96 Z1518 96),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z296 7),Z3760,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z977 u52 52),Z1718,(R Z2750 u125 125)⟩,⟨⟨Z481,Z3897,Z481,Z481⟩,(R u7 Z1124 7),(R u7 Z1976 7),(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64)⟩,⟨⟨(R Z627 u69 69),Z3977,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1373 u123 123),(R u46 Z2277 46),Z3376⟩⟩,⟨⟨⟨Z35,Z3599,Z35,Z35⟩,⟨Z875,Z4084,Z875,Z875⟩,(R Z1555 u32 32),Z2583⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3789,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1001,Z1760,(R u56 Z2767 56)⟩,⟨⟨Z522,Z3917,Z522,Z522⟩,Z1158,(R u57 Z2072 57),(R u128 Z3097 128)⟩,⟨⟨(R u70 Z664 70),Z3997,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1408 96),(R u46 Z2335 46),Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3653,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,Z4127,Z907,Z907⟩,Z1586,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u89 (R u65 Z408 65) 89),Z3831,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,Z1043,Z1852,Z2804⟩,⟨⟨(R Z553 u44 44),Z3937,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u121 (R u89 Z1257 89) 121),(R (R (R Z2166 u105 105) u110 110) u122 122),(R u128 Z3246 128)⟩,⟨⟨(R u71 Z714 71),Z4017,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1430,(R u48 Z2386 48),Z3472⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3713,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z942,Z4155,Z942,Z942⟩,(R u1 Z1655 1),Z2707⟩,⟨⟨Z451,Z3868,Z451,Z451⟩,(R u70 Z1086 70),(R Z1901 u69 69),Z2821⟩,⟨⟨Z580,Z3957,Z580,Z580⟩,(R u89 Z1303 89),Z2214,Z3324⟩,⟨⟨(R u96 Z768 96),Z4039,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1486,Z2421,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3572,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z850,Z4067,Z850,Z850⟩,(R u96 Z1523 96),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z303 71),Z3767,(R u71 Z303 71),(R u71 Z303 71)⟩,Z983,Z1736,(R u56 Z2754 56)⟩,⟨⟨Z495,Z3901,Z495,Z495⟩,(R u7 Z1130 7),(R u71 Z1993 71),(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64)⟩,⟨⟨Z633,Z3981,Z633,Z633⟩,Z1379,(R Z2302 u61 61),Z3384⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3613,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z884,Z4089,Z884,Z884⟩,(R u96 Z1562 96),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z368,Z3803,Z368,Z368⟩,Z1006,Z1784,Z2778⟩,⟨⟨Z528,Z3921,Z528,Z528⟩,(R u56 Z1176 56),(R u57 Z2080 57),(R u46 Z3178 46)⟩,⟨⟨(R Z682 u110 110),Z4003,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u96 Z1412 96),(R u48 (R u46 Z2340 46) 48),Z3433⟩⟩,⟨⟨⟨Z162,Z3660,Z162,Z162⟩,⟨Z916,Z4133,Z916,Z916⟩,(R u128 (R u96 Z1623 96) 128),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z425,Z3837,Z425,Z425⟩,(R Z1053 u69 69),(R Z1874 u5 5),(R u56 Z2808 56)⟩,⟨⟨Z557,Z3941,Z557,Z557⟩,(R u89 Z1263 89),Z2170,(R u128 Z3291 128)⟩,⟨⟨(R u71 Z723 71),Z4023,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1450 u25 25) u61 61),(R u48 Z2390 48),Z3483⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3721,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z951,Z4160,Z951,Z951⟩,(R u65 Z1673 65),Z2719⟩,⟨⟨Z459,Z3876,Z459,Z459⟩,(R u70 Z1095 70),(R u6 Z1915 6),Z2843⟩,⟨⟨Z596,Z3961,Z596,Z596⟩,Z1328,(R (R Z2220 u105 105) u123 123),Z3333⟩,⟨⟨Z792,Z4045,Z792,Z792⟩,Z1491,Z2427,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z4072,Z860,Z860⟩,Z1534,Z2548⟩,⟨⟨(R u71 Z311 71),Z3776,(R u71 Z311 71),(R u71 Z311 71)⟩,Z989,Z1744,Z2758⟩,⟨⟨Z504,Z3905,Z504,Z504⟩,(R u71 Z1144 71),(R u71 Z2002 71),Z3052⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3985,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1389,(R (R Z2326 u110 110) u125 125),Z3390⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3633,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z894,Z4117,Z894,Z894⟩,(R u96 Z1566 96),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u1 Z379 1),Z3820,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1022,(R Z1795 u100 100),Z2787⟩,⟨⟨Z535,Z3927,Z535,Z535⟩,(R u96 Z1194 96),Z2117,Z3211⟩,⟨⟨(R u7 Z694 7),Z4009,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1416,(R u48 (R u46 Z2345 46) 48),Z3439⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3668,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z4138,Z925,Z925⟩,(R u128 (R u96 Z1632 96) 128),Z2688⟩,⟨⟨Z434,Z3854,Z434,Z434⟩,(R u6 Z1065 6),Z1883,(R u56 Z2812 56)⟩,⟨⟨Z566,Z3945,Z566,Z566⟩,Z1286,(R (R Z2191 u44 44) u59 59),(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩,⟨⟨(R u71 Z730 71),Z4029,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u89 Z1459 89),Z2395,Z3495⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3742,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z957,Z4167,Z957,Z957⟩,(R u36 Z1695 36),(R Z2725 u61 61)⟩,⟨⟨Z468,Z3880,Z468,Z468⟩,(R u70 Z1103 70),(R u70 Z1938 70),Z2847⟩,⟨⟨Z607,Z3967,Z607,Z607⟩,(R (R Z1345 u25 25) u59 59),Z2253,Z3341⟩,⟨⟨(R u1 Z804 1),Z4049,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1505 u32 32),(R Z2432 u112 112),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z870,Z4079,Z870,Z870⟩,Z1549,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z315,Z3783,Z315,Z315⟩,Z996,(R u36 Z1749 36),Z2762⟩,⟨⟨Z513,Z3909,Z513,Z513⟩,(R u71 Z1152 71),(R (R (R Z2062 u100 100) u112 112) u120 120),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3993,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1400 u32 32),(R u48 (R u46 Z2331 46) 48),Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3644,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z900,Z4122,Z900,Z900⟩,Z1575,Z2626⟩,⟨⟨(R u65 Z396 65),Z3827,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1032,(R (R (R u36 Z1822 36) u40 40) u52 52),(R Z2800 u120 120)⟩,⟨⟨Z544,Z3933,Z544,Z544⟩,(R u121 (R u89 Z1249 89) 121),(R (R Z2141 u44 44) u58 58),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4013,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1420 96),Z2382,Z3446⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3699,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z931,Z4150,Z931,Z931⟩,(R u1 Z1644 1),(R (R Z2699 u100 100) u120 120)⟩,⟨⟨Z443,Z3861,Z443,Z443⟩,(R u6 Z1073 6),Z1890,Z2817⟩,⟨⟨Z575,Z3949,Z575,Z575⟩,(R (R Z1293 u25 25) u58 58),(R Z2196 u59 59),Z3320⟩,⟨⟨(R u48 Z743 48),Z4033,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1468,Z2401,Z3503⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3750,(R u7 Z287 7),(R u7 Z287 7)⟩,Z968,(R u36 Z1704 36),Z2736⟩,⟨⟨Z474,Z3884,Z474,Z474⟩,(R u7 Z1116 7),Z1958,(R Z2854 u120 120)⟩,⟨⟨Z616,Z3973,Z616,Z616⟩,(R u89 Z1350 89),(R (R Z2271 u100 100) u112 112),Z3357⟩,⟨⟨(R u65 Z824 65),Z4056,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1511 96),(R u57 Z2490 57),Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460727 ok2460727)
