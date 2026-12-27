import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 11342749859) (lf 126454038577176) (lf 11342749859) (lf 11342749859)) (lf 141300197744825) (lf 105181121517887267174711324)) (node (node (lf 1695903) (lf 3473717) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 128657491050586) (lf 129205167022243) (lf 129205167022243)) (lf 14564237449) (lf 1585320401457348688)) (node (node (lf 118208171532435) (lf 3441003) (lf 118208171532435) (lf 118208171532435)) (lf 33538661834773) (lf 16040845519) (lf 1925227)) (node (node (lf 12684894365) (lf 10200743943) (lf 12684894365) (lf 12684894365)) (lf 105015911276715) (lf 999917328870719638) (lf 136904835801273))) (node (node (node (lf 172037) (lf 3326221) (lf 172037) (lf 172037)) (node (lf 56628003266595) (lf 139649252048936) (lf 56628003266595) (lf 56628003266595)) (lf 6644342851) (lf 139103053717661)) (node (node (lf 82814444134824463330082835) (lf 3547567) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686309) (lf 138555109113976) (lf 11879686309) (lf 11879686309)) (lf 113813212455107) (lf 8302034753247350751392)) (node (node (lf 101715094462613) (lf 3219847) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163571364) (lf 5839151171) (lf 876589)) (node (node (lf 12819112095) (lf 15033171975) (lf 12819112095) (lf 12819112095)) (lf 68723570810909) (lf 136903762026649) (lf 8255135803))) (node (node (node (lf 9739988966106397196292) (lf 3424537) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 89464347826474012186542088) (lf 123157785346106) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 117111747289283) (lf 69825498701855)) (node (node (lf 29139004497941) (lf 3424597) (lf 29139004497941) (lf 29139004497941)) (lf 11745452199) (lf 5436448837) (lf 1605796)) (node (node (lf 50031738724379) (lf 1089553) (lf 50031738724379) (lf 50031738724379)) (lf 8120639529) (lf 51132995624981) (lf 140203773485263)) (node (node (lf 106113677910169) (lf 12080021521) (lf 106113677910169) (lf 106113677910169)) (lf 139100905971885) (lf 122610379350219) (lf 14093884496544365527102))) (node (node (node (lf 253969) (lf 3309863) (lf 253969) (lf 253969)) (node (lf 32438613270563) (lf 119860995244116) (lf 32438613270563) (lf 32438613270563)) (lf 15503843527) (lf 140202833862815)) (node (node (lf 7822122132367603810436) (lf 3318163) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 864788446912512144) (lf 6376005711) (lf 130857387475110)) (node (node (lf 981886983952621714) (lf 14630469637) (lf 981886983952621714) (lf 981886983952621714)) (lf 1116998273120764056) (lf 52232641470535) (lf 1007667)) (node (node (lf 6644129827) (lf 15704342545) (lf 6644129827) (lf 6644129827)) (lf 11732696719070832476190) (lf 53332555817037) (lf 141304224751841)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 139648178307096) (lf 99517413531813) (lf 99517413531813)) (lf 141300197728433) (lf 123709890977949)) (node (node (lf 270353) (lf 3408183) (lf 270353) (lf 270353)) (node (lf 1053944578930204834) (lf 126458870415456) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 972891882010476680) (lf 1585320401323032608)) (node (node (lf 963857191810515078) (lf 3441009) (lf 963857191810515078) (lf 963857191810515078)) (lf 11363464596172608782356) (lf 6510223437) (lf 7181262891)) (node (node (lf 14832607389) (lf 12080021511) (lf 14832607389) (lf 14832607389)) (lf 855787295844221098) (lf 119311441764505) (lf 136904768684216))) (node (node (node (lf 1220741) (lf 3260687) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 117659824472116) (lf 96218610196643) (lf 96218610196643)) (lf 13356277955) (lf 9298167940976811278492)) (node (node (lf 14161191059) (lf 3162439) (lf 14161191059) (lf 14161191059)) (lf 1433647) (lf 129206375243971) (lf 9445746396616225063072)) (node (node (lf 119309428007063) (lf 3441021) (lf 119309428007063) (lf 119309428007063)) (lf 846777897163456660) (lf 102157552558725185994768402) (lf 7449960551)) (node (node (lf 14966579355) (lf 15704342535) (lf 14966579355) (lf 14966579355)) (lf 106115557187741) (lf 16711884953) (lf 17181941980))) (node (node (node (lf 237585) (lf 3195163) (lf 237585) (lf 237585)) (node (lf 101716168335525) (lf 138550948364346) (lf 101716168335525) (lf 101716168335525)) (lf 1679557) (lf 69825364451359)) (node (node (lf 83418980732527781374738436) (lf 3408215) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452263) (lf 630853) (lf 56631493189671)) (node (node (lf 10404368998033204142098) (lf 11274616837) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119897) (lf 12544200348022960848916) (lf 1144045712696983758)) (node (node (lf 123708011454621) (lf 1572881) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808194401697948) (lf 121510733373595) (lf 140203773386943))) (node (node (node (lf 647175) (lf 3457321) (lf 647175) (lf 647175)) (node (lf 58827831894059) (lf 136353669906516) (lf 58827831894059) (lf 58827831894059)) (lf 127008023044291) (lf 140202699612367)) (node (node (lf 1237015) (lf 3440993) (lf 1237015) (lf 1237015)) (lf 3557187619) (lf 6375989319) (lf 66527500754985)) (node (node (lf 4093878299) (lf 15435874309) (lf 4093878299) (lf 4093878299)) (lf 34638710399003) (lf 1540282755446358086) (lf 1666398938913718322)) (node (node (lf 12013838499) (lf 16912449553) (lf 12013838499) (lf 12013838499)) (lf 140200686117039) (lf 68725718605909) (lf 1157564759124410592)))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 116559507521576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9445602264933595545776) (lf 139103053766861)) (node (node (lf 1319057) (lf 3522871) (lf 1319057) (lf 1319057)) (node (lf 368683) (lf 139653010145376) (lf 368683) (lf 368683)) (lf 1044953874766004360) (lf 141302345490641)) (node (node (lf 31337759301653) (lf 3359091) (lf 31337759301653) (lf 31337759301653)) (lf 101716973740197) (lf 15101206733) (lf 131407411765419)) (node (node (lf 4228128799) (lf 1572871) (lf 4228128799) (lf 4228128799)) (lf 855786745484361882) (lf 16711885015) (lf 8389615723))) (node (node (node (lf 188423) (lf 3178773) (lf 188423) (lf 188423)) (node (lf 783718705347707014) (lf 128654940913716) (lf 783718705347707014) (lf 783718705347707014)) (lf 14161600707) (lf 53332690034775)) (node (node (lf 12013756563) (lf 3162443) (lf 12013756563) (lf 12013756563)) (lf 4228243495) (lf 129207314800843) (lf 7181459523)) (node (node (lf 7969714099905612644488) (lf 3383707) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396146674166186006) (lf 14295916691) (lf 7449927727)) (node (node (lf 8191210140627843104918) (lf 16912449543) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021045) (lf 51133398278171) (lf 16980345020))) (node (node (node (lf 9887797121271134814212) (lf 3211553) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6789194545579406164104) (lf 14631305306) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687883331) (lf 123710025195735)) (node (node (lf 99516339626131) (lf 3539287) (lf 99516339626131) (lf 99516339626131)) (lf 3288719401) (lf 14832738507) (lf 13208337187768711561254)) (node (node (lf 120407060603027) (lf 12482723845) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280873) (lf 121510599237781) (lf 1144045712428351662)) (node (node (lf 8265006124671624741008) (lf 14362001425) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1564735) (lf 120410684874907) (lf 1153061708313116862))) (node (node (node (lf 9961593105864873607174) (lf 3244331) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082665643) (lf 123159664394326) (lf 102816082665643) (lf 102816082665643)) (lf 14564253893) (lf 9371954918371161194702)) (node (node (lf 47830836387863) (lf 3309923) (lf 47830836387863) (lf 47830836387863)) (lf 417811) (lf 14027448519) (lf 15638257833)) (node (node (lf 4093878293) (lf 16643981317) (lf 4093878293) (lf 4093878293)) (lf 94905178115550791936065562) (lf 1540282755446259734) (lf 991336)) (node (node (lf 801734203301724323) (lf 92369177608216) (lf 801734203301724323) (lf 801734203301724323)) (lf 864796144299262110) (lf 53332555767885) (lf 1157563659344150720)))) (node (node (node (node (lf 1597603) (lf 3195149) (lf 1597603) (lf 1597603)) (node (lf 56627600613411) (lf 126455112319016) (lf 56627600613411) (lf 56627600613411)) (lf 9445602263833815416992) (lf 123709890928797)) (node (node (lf 1543675923) (lf 3522875) (lf 1543675923) (lf 1543675923)) (node (lf 499757) (lf 139653412798566) (lf 499757) (lf 499757)) (lf 58829979639883) (lf 141302345474209)) (node (node (lf 10330428896601853558792) (lf 3539315) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103916265447589) (lf 6107603027) (lf 15772237994)) (node (node (lf 6375596059) (lf 14362001415) (lf 6375596059) (lf 6375596059)) (lf 68723570860085) (lf 136904298930389) (lf 8523833435))) (node (node (node (lf 1237127) (lf 3227927) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 12886425658) (lf 1384489) (lf 1384489)) (lf 46734412128323) (lf 53332690001999)) (node (node (lf 29138736029715) (lf 3342673) (lf 29138736029715) (lf 29138736029715)) (lf 11879702699) (lf 1679437) (lf 1900740)) (node (node (lf 7969822190145161560200) (lf 3506559) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825639465) (lf 14698569923) (lf 69826438291535)) (node (node (lf 10625473221738958618640) (lf 10200743953) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115557138589) (lf 104576584825608357357895706) (lf 1720444884832075870))) (node (node (node (lf 1417373) (lf 3178789) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123400) (lf 16644571256) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13893165251) (lf 123710025162959)) (node (node (lf 117108525703317) (lf 3490139) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783081) (lf 990906280989769924) (lf 130857454854342)) (node (node (lf 120409073901723) (lf 14227767301) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184537) (lf 972894631594852500) (lf 860241)) (node (node (lf 2885984291) (lf 15033171985) (lf 2885984291) (lf 2885984291)) (lf 69823216705583) (lf 990912328639266970) (lf 141304359002305))) (node (node (node (lf 1302663) (lf 3211569) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 138552827412566) (lf 129205167038635) (lf 129205167038635)) (lf 15638143175) (lf 9371954918370892693662)) (node (node (lf 84023517438318590189256710) (lf 3457383) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550824099) (lf 14966972619) (lf 2040041)) (node (node (lf 10537361557) (lf 17046683653) (lf 10537361557) (lf 10537361557)) (lf 105016045559963) (lf 999917878962176198) (lf 8121024568)) (node (node (lf 10773096719422698307588) (lf 116558433779736) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1144019321196232862) (lf 68725987057693) (lf 3219847))))) (node (node (node (node (node (lf 286727) (lf 3416479) (lf 286727) (lf 286727)) (node (lf 99517413499043) (lf 128653061865496) (lf 99517413499043) (lf 99517413499043)) (lf 141300197744817) (lf 123709890978005)) (node (node (lf 1695919) (lf 3506485) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 136354072559706) (lf 837765199746654370) (lf 837765199746654370)) (lf 15637979273) (lf 1585320401457348640)) (node (node (lf 711652314142883974) (lf 3285391) (lf 711652314142883974) (lf 711652314142883974)) (lf 33538930286629) (lf 8781650092566125297862) (lf 7449960547)) (node (node (lf 14832378013) (lf 10201653272) (lf 14832378013) (lf 14832378013)) (lf 105015911276699) (lf 123709622509781) (lf 140754200363224))) (node (node (node (lf 303109) (lf 3162383) (lf 303109) (lf 303109)) (node (lf 6912532515) (lf 102266661453876) (lf 6912532515) (lf 6912532515)) (lf 5570617411) (lf 9298167940976811344076)) (node (node (lf 10134659219) (lf 3178821) (lf 10134659219) (lf 10134659219)) (node (lf 12685025453) (lf 139654620758136) (lf 12685025453) (lf 12685025453)) (lf 120410416455883) (lf 9445746397716005191840)) (node (node (lf 119307280507029) (lf 3375485) (lf 119307280507029) (lf 119307280507029)) (lf 846777897163571348) (lf 5839151123) (lf 1024077)) (node (node (lf 14966595743) (lf 15033491552) (lf 14966595743) (lf 14966595743)) (lf 11658617006051033448476) (lf 16711950553) (lf 2072701))) (node (node (node (lf 9740061023700435124228) (lf 3490073) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 89464347826477860678582280) (lf 126456320278586) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13758931139) (lf 52232909938767)) (node (node (lf 46732801155093) (lf 3490133) (lf 46732801155093) (lf 46732801155093)) (lf 12819226795) (lf 6241787981) (lf 15570862244)) (node (node (lf 50031738740763) (lf 1187973) (lf 50031738740763) (lf 50031738740763)) (lf 8120639513) (lf 1531274456545771588) (lf 140203773485231)) (node (node (lf 123705863954585) (lf 12080783412) (lf 123705863954585) (lf 123705863954585)) (lf 139100905971869) (lf 122610379350171) (lf 141304358887647))) (node (node (node (lf 385041) (lf 3375401) (lf 385041) (lf 385041)) (node (lf 58826892337187) (lf 123159530176596) (lf 58826892337187) (lf 58826892337187)) (lf 15503909063) (lf 122610245099727)) (node (node (lf 7822230218758660702340) (lf 3342687) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1466419) (lf 7449747535) (lf 1908841)) (node (node (lf 1286173) (lf 14630821978) (lf 1286173) (lf 1286173)) (lf 1116994424494424216) (lf 52232641470487) (lf 811091)) (node (node (lf 87650737709102135901454371) (lf 15704662122) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691405487) (lf 68725987057755) (lf 141304224751809)))) (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (node (lf 11611218085) (lf 98967321215016) (lf 11611218085) (lf 11611218085)) (lf 141300197728417) (lf 121510733455565)) (node (node (lf 401425) (lf 3424567) (lf 401425) (lf 401425)) (node (lf 1053944579064422562) (lf 128657893703776) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1044949476048404616) (lf 123710025212121)) (node (node (lf 1253401) (lf 3457393) (lf 1253401) (lf 1253401)) (lf 11363446580124630417428) (lf 12396644407632502292496) (lf 61030076801099)) (node (node (lf 8117414157133615939732) (lf 12080701492) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844221082) (lf 15101272279) (lf 1153058409375531192))) (node (node (node (lf 1351813) (lf 3293455) (lf 1351813) (lf 1351813)) (node (lf 127004935774371) (lf 119858847760436) (lf 127004935774371) (lf 127004935774371)) (lf 13624713411) (lf 9298154428528259072156)) (node (node (lf 10403111059) (lf 3211591) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 129207314784459) (lf 7181492323)) (node (node (lf 101715631349909) (lf 3506557) (lf 101715631349909) (lf 101715631349909)) (lf 4228276247) (lf 14430150867) (lf 8523735147)) (node (node (lf 12819095703) (lf 15704580202) (lf 12819095703) (lf 12819095703)) (lf 139101174472891) (lf 9150593986187843240088) (lf 17181941948))) (node (node (node (lf 368657) (lf 3244315) (lf 368657) (lf 368657)) (node (lf 92919941079177) (lf 139650460008506) (lf 92919941079177) (lf 92919941079177)) (lf 1745093) (lf 69825364418639)) (node (node (lf 86321931657363) (lf 3424599) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 761933) (lf 61029808136231)) (node (node (lf 102815008792731) (lf 11275378728) (lf 102815008792731) (lf 102815008792731)) (lf 106115288703145) (lf 1531274456545656852) (lf 1144045712696983726)) (node (node (lf 123708011454617) (lf 1573009) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808194401632412) (lf 122610245066955) (lf 140754603065566))) (node (node (node (lf 385055) (lf 3522857) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 138552693194836) (lf 58827831861283) (lf 58827831861283)) (lf 127008023109831) (lf 140202699612319)) (node (node (lf 1677910035) (lf 3490145) (lf 1677910035) (lf 1677910035)) (lf 3557187603) (lf 7449731143) (lf 8121032745)) (node (node (lf 6241361947) (lf 15436128358) (lf 6241361947) (lf 6241361947)) (lf 33539064487963) (lf 12617996332616565440534) (lf 1728691)) (node (node (lf 11476983971) (lf 16912621692) (lf 11476983971) (lf 11476983971)) (lf 140200686117023) (lf 51133398294557) (lf 1157564759124410560)))) (node (node (node (node (lf 1597575) (lf 3227913) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 117659019165736) (lf 1368103) (lf 1368103)) (lf 9445602264933595545760) (lf 139103053766813)) (node (node (lf 1450129) (lf 3359035) (lf 1450129) (lf 1450129)) (node (lf 4094042157) (lf 128658296356966) (lf 4094042157) (lf 4094042157)) (lf 1663051) (lf 141302345490593)) (node (node (lf 18143619751945) (lf 3391859) (lf 18143619751945) (lf 18143619751945)) (lf 103915996995749) (lf 1008921229322190992) (lf 15973834954)) (node (node (lf 6375612447) (lf 1572999) (lf 6375612447) (lf 6375612447)) (lf 1548349) (lf 14564384921) (lf 8389615707))) (node (node (node (lf 319495) (lf 3227925) (lf 319495) (lf 319495)) (node (lf 1035920284480454790) (lf 136351522422836) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 14161633475) (lf 53332690034767)) (node (node (lf 14161240211) (lf 3195211) (lf 14161240211) (lf 14161240211)) (lf 7449468967) (lf 129207314768067) (lf 7181459491)) (node (node (lf 7969822190145161576596) (lf 3408255) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1396149973103722518) (lf 14698602707) (lf 8523735119)) (node (node (lf 1318945) (lf 16912539772) (lf 1318945) (lf 1318945)) (lf 139100906021037) (lf 50033349713947) (lf 140754468700348))) (node (node (node (lf 1286289) (lf 3277089) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123428) (lf 15033958496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687948871) (lf 123710025195727)) (node (node (lf 117108525670547) (lf 3359067) (lf 117108525670547) (lf 117108525670547)) (lf 3288703017) (lf 14027432133) (lf 13208364209916567142438)) (node (node (lf 120409073885339) (lf 12483338298) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280857) (lf 121510330671253) (lf 909417)) (node (node (lf 8265006124671490523280) (lf 14362484822) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 4228341807) (lf 999920078253867210) (lf 140203706269886))) (node (node (node (lf 1302673) (lf 3260715) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 126458199326806) (lf 129204361732267) (lf 129204361732267)) (lf 15637995717) (lf 8265145767599913156766)) (node (node (lf 5838675991) (lf 3359079) (lf 5838675991) (lf 5838675991)) (lf 12550840499) (lf 14966989007) (lf 16712016103)) (node (node (lf 6241361941) (lf 16644087928) (lf 6241361941) (lf 6241361941)) (lf 94905178124557991190806554) (lf 12617996332616565440534) (lf 8121024568)) (node (node (lf 1351717) (lf 98966247473176) (lf 1351717) (lf 1351717)) (lf 1144019871287689390) (lf 68725987057749) (lf 3162371)))) (node (node (node (node (lf 873787397950718084) (lf 3244301) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154452519) (lf 128654135607336) (lf 3154452519) (lf 3154452519)) (lf 1597507) (lf 139103322218701)) (node (node (lf 1812111379) (lf 3277117) (lf 1812111379) (lf 1812111379)) (node (lf 11879686315) (lf 136355146301546) (lf 11879686315) (lf 11879686315)) (lf 58829979607107) (lf 141302345441489)) (node (node (lf 10330428900450345598984) (lf 3252619) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103916265447573) (lf 5704933443) (lf 130857655943338)) (node (node (lf 6375596055) (lf 14362402902) (lf 6375596055) (lf 6375596055)) (lf 68723570860077) (lf 123709622493337) (lf 8523833403))) (node (node (node (lf 1368199) (lf 3277079) (lf 1368199) (lf 1368199)) (node (lf 22542605918217) (lf 116560715481146) (lf 22542605918217) (lf 22542605918217)) (lf 1459208065340948484) (lf 69825498701911)) (node (node (lf 46730922074131) (lf 3227987) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 5436448843) (lf 1900708)) (node (node (lf 1269787) (lf 3539327) (lf 1269787) (lf 1269787)) (lf 3825639449) (lf 14698569875) (lf 140203773485287)) (node (node (lf 10625756950164884652048) (lf 10201735192) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 139101174472885) (lf 104576584816600607743361050) (lf 1720444884832075838))) (node (node (node (lf 1679517) (lf 3227941) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034107016) (lf 16913006716) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14430036163) (lf 140202833862871)) (node (node (lf 117110136316053) (lf 3277149) (lf 117110136316053) (lf 117110136316053)) (lf 106114751766697) (lf 1695823) (lf 130857454854310)) (node (node (lf 120409073868947) (lf 14228168788) (lf 120409073868947) (lf 120409073868947)) (lf 136901614182553) (lf 990909030104334484) (lf 1657385142991847472)) (node (node (lf 6644080675) (lf 15033573472) (lf 6644080675) (lf 6644080675)) (lf 69823216705567) (lf 999919527894007962) (lf 141304358969569))) (node (node (node (lf 1433735) (lf 3375413) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 139652339056726) (lf 102816082649251) (lf 102816082649251)) (lf 14564253833) (lf 9371950412022486253726)) (node (node (lf 87421443301523) (lf 3506535) (lf 87421443301523) (lf 87421443301523)) (lf 12550824083) (lf 16040714443) (lf 16712016041)) (node (node (lf 12684861595) (lf 17046741118) (lf 12684861595) (lf 12684861595)) (lf 103916399648939) (lf 999917878962176150) (lf 141303956185305)) (node (node (lf 10773132750418740527108) (lf 117657945423896) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 106115691421881) (lf 68725718556749) (lf 3227907))))) (node (node (node (node (node (lf 548871) (lf 3449251) (lf 548871) (lf 548871)) (node (lf 11611185315) (lf 136349643374616) (lf 11611185315) (lf 11611185315)) (lf 141300197744801) (lf 123709890977997)) (node (node (lf 927837191354318982) (lf 3522869) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 138553095848026) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15638143185) (lf 12986944728738600452128)) (node (node (lf 963853893275631750) (lf 3375473) (lf 963853893275631750) (lf 963853893275631750)) (lf 33538930286613) (lf 1712209) (lf 7181459531)) (node (node (lf 12684861589) (lf 11274616839) (lf 12684861589) (lf 12684861589)) (lf 105015911211163) (lf 14564384981) (lf 140754200363192))) (node (node (node (lf 565253) (lf 3211535) (lf 565253) (lf 565253)) (node (lf 6912598055) (lf 12886376500) (lf 6912598055) (lf 6912598055)) (lf 6644359235) (lf 8265136760400524181660)) (node (node (lf 10403094675) (lf 3227973) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 139654889193596) (lf 12684992677) (lf 12684992677)) (lf 129206509478091) (lf 9445746397716005126304)) (node (node (lf 88520954929289) (lf 3391869) (lf 88520954929289) (lf 88520954929289)) (lf 828761849185206420) (lf 6107586627) (lf 1024045)) (node (node (lf 10671579287) (lf 15435874311) (lf 10671579287) (lf 10671579287)) (lf 106115557187765) (lf 15101272217) (lf 1711436586065559612))) (node (node (node (lf 11342651529) (lf 3522841) (lf 11342651529) (lf 11342651529)) (node (lf 89464347826477860678565896) (lf 128655343566906) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14295802051) (lf 69825364451415)) (node (node (lf 46732801187861) (lf 3539285) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 663629) (lf 1892455)) (node (node (lf 50031738707987) (lf 10200743941) (lf 50031738707987) (lf 50031738707987)) (lf 31339638497305) (lf 1531274456545771540) (lf 140203773452495)) (node (node (lf 123708011454623) (lf 12482723857) (lf 123708011454623) (lf 123708011454623)) (lf 7084401006900703232156) (lf 121510733439179) (lf 141304358887615))) (node (node (node (lf 647185) (lf 3408169) (lf 647185) (lf 647185)) (node (lf 58827831877675) (lf 126458065109076) (lf 58827831877675) (lf 58827831877675)) (lf 118211393151171) (lf 140202699612375)) (node (node (lf 7822230220957683957892) (lf 3375457) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 434227) (lf 5302214727) (lf 8121032807)) (node (node (lf 2214830107) (lf 15033171973) (lf 2214830107) (lf 2214830107)) (lf 1116998273120665752) (lf 47834326425623) (lf 811059)) (node (node (lf 11208532131) (lf 16643981329) (lf 11208532131) (lf 11208532131)) (lf 106115691405471) (lf 53332555816989) (lf 141304224555201)))) (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12148088997) (lf 102265856147496) (lf 12148088997) (lf 12148088997)) (lf 141300197630113) (lf 139103053766869)) (node (node (lf 663569) (lf 3473719) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 136354475212896) (lf 1417261) (lf 1417261)) (lf 1044953874094915720) (lf 141302345490653)) (node (node (lf 18143619768341) (lf 3482023) (lf 18143619768341) (lf 18143619768341)) (lf 11363464594523139899412) (lf 14027448525) (lf 61030076801067)) (node (node (lf 1302559) (lf 12482723847) (lf 1302559) (lf 1302559)) (lf 855787295844155546) (lf 136904298930391) (lf 1153058409375531192))) (node (node (node (lf 1613957) (lf 3326223) (lf 1613957) (lf 1613957)) (node (lf 127005338443943) (lf 123157382692916) (lf 127005338443943) (lf 127005338443943)) (lf 14161584323) (lf 9298167940976408625308)) (node (node (lf 12013723795) (lf 3227975) (lf 12013723795) (lf 12013723795)) (lf 4228243499) (lf 120410416439491) (lf 6913024067)) (node (node (lf 119307280490633) (lf 3539325) (lf 119307280490633) (lf 119307280490633)) (lf 1396149973103820838) (lf 14698586323) (lf 8523735143)) (node (node (lf 14966579351) (lf 16643981319) (lf 14966579351) (lf 14966579351)) (lf 103916399665325) (lf 1794139) (lf 140754468700348))) (node (node (node (lf 630801) (lf 3277083) (lf 630801) (lf 630801)) (node (lf 101716168335497) (lf 14228652116) (lf 101716168335497) (lf 101716168335497)) (lf 14295867589) (lf 69825364418591)) (node (node (lf 99516071190675) (lf 3473751) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 14027432139) (lf 13208364209916567371846)) (node (node (lf 120407194837147) (lf 12080021509) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703129) (lf 121510330785941) (lf 1076488969238724782)) (node (node (lf 8264866511433774596240) (lf 14227767313) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9298010295745849426076) (lf 122610245066907) (lf 140754603065534))) (node (node (node (lf 647199) (lf 3162411) (lf 647199) (lf 647199)) (node (lf 10994736874783114616866) (lf 139652204838996) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8486466157489704943750) (lf 140202699579599)) (node (node (lf 47830433718291) (lf 3514795) (lf 47830433718291) (lf 47830433718291)) (lf 483379) (lf 7449862223) (lf 16712016103)) (node (node (lf 2214830101) (lf 15704342533) (lf 2214830101) (lf 2214830101)) (lf 94905178124558541550665770) (lf 1540282755446358038) (lf 1720498)) (node (node (lf 12013854883) (lf 17046683665) (lf 12013854883) (lf 12013854883)) (lf 140200551866543) (lf 68725718605901) (lf 1157564759124213952)))) (node (node (node (node (lf 1335443) (lf 3326217) (lf 1335443) (lf 1335443)) (node (lf 25841275035683) (lf 119858042454056) (lf 25841275035683) (lf 25841275035683)) (lf 9445602264933595480224) (lf 123709890928845)) (node (node (lf 1712273) (lf 3391803) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 136354877866086) (lf 4094009381) (lf 4094009381)) (lf 50032947060803) (lf 141302345474265)) (node (node (lf 84626873552489231146975240) (lf 3424627) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 103915996995733) (lf 1728595) (lf 15973834922)) (node (node (lf 2080595991) (lf 14227767303) (lf 2080595991) (lf 2080595991)) (lf 33539064504365) (lf 136903762043033) (lf 8389615675))) (node (node (node (lf 581639) (lf 3277077) (lf 581639) (lf 581639)) (node (lf 1035923583082487942) (lf 138550545711156) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 945866985711370435) (lf 69825498701915)) (node (node (lf 7748434236364146507923) (lf 3342667) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449600047) (lf 981897982156300482) (lf 13060772241828601151522)) (node (node (lf 7969822186296669536392) (lf 3441023) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1396149972701069334) (lf 14430134467) (lf 8523735087)) (node (node (lf 53328528793625) (lf 17046683655) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021021) (lf 104576584825608357357961290) (lf 2089087))) (node (node (node (lf 1417361) (lf 3391779) (lf 1417361) (lf 1417361)) (node (lf 8560081976655523119240) (lf 15436611686) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12027664488512300269574) (lf 140202833862875)) (node (node (lf 117110136283283) (lf 3391835) (lf 117110136283283) (lf 117110136283283)) (lf 11215841098488869093392) (lf 14832771277) (lf 13208364209366475784230)) (node (node (lf 102815008776339) (lf 1572869) (lf 102815008776339) (lf 102815008776339)) (lf 106115288604825) (lf 990910679573217476) (lf 909393)) (node (node (lf 1335331) (lf 14630469649) (lf 1335331) (lf 1335331)) (lf 4228341791) (lf 999920078253867162) (lf 141304359002361))) (node (node (node (lf 1433745) (lf 3309867) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 128657222615126) (lf 102815948431523) (lf 102815948431523)) (lf 13356277897) (lf 9371954918371161194654)) (node (node (lf 5838659603) (lf 3408231) (lf 5838659603) (lf 5838659603)) (lf 12148170915) (lf 16040730831) (lf 136904835915945)) (node (node (lf 6241624093) (lf 16912449541) (lf 6241624093) (lf 6241624093)) (lf 105016045559987) (lf 122610110881991) (lf 991288)) (node (node (lf 29139809902627) (lf 102264782405656) (lf 29139809902627) (lf 29139809902627)) (lf 1144019871287689374) (lf 53332555767837) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 3260685) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 136350717116456) (lf 56628003282983) (lf 56628003282983)) (lf 4765294659) (lf 139103322218653)) (node (node (lf 1812127763) (lf 3277119) (lf 1812127763) (lf 1812127763)) (node (lf 11611234469) (lf 138554169589866) (lf 11611234469) (lf 11611234469)) (lf 12175256455500821782594) (lf 123709622460577)) (node (node (lf 10330428900450345582600) (lf 3449251) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 101716973625493) (lf 5704933395) (lf 1024107)) (node (node (lf 6375858207) (lf 14630469639) (lf 6375858207) (lf 6375858207)) (lf 68723570860061) (lf 16711885013) (lf 8255266907))) (node (node (node (lf 1630343) (lf 3375385) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678582308) (lf 117660227125306) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14295802051) (lf 53332690001951)) (node (node (lf 46731190509587) (lf 3375445) (lf 46731190509587) (lf 46731190509587)) (lf 12819243183) (lf 5167996997) (lf 15570862244)) (node (node (lf 32437673631771) (lf 57349) (lf 32437673631771) (lf 32437673631771)) (lf 8120639541) (lf 8043744303020015894674) (lf 131407411994831)) (node (node (lf 106113677910173) (lf 11274616849) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472877) (lf 104576584825607806998102042) (lf 1720444884831944766))) (node (node (node (lf 1679533) (lf 3309861) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 17047224446) (lf 1400875) (lf 1400875)) (lf 15503777987) (lf 123710025162911)) (node (node (lf 117110136348821) (lf 3342685) (lf 117110136348821) (lf 117110136348821)) (lf 797232803100295312) (lf 5436465227) (lf 127558852591782)) (node (node (lf 837756402579759250) (lf 14362001413) (lf 837756402579759250) (lf 837756402579759250)) (lf 864792845361676440) (lf 990910679573102740) (lf 1007715)) (node (node (lf 2886000675) (lf 15435874321) (lf 2886000675) (lf 2886000675)) (lf 8523341871) (lf 1810525) (lf 141304358969537))) (node (node (node (lf 1695879) (lf 3391797) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 123159932829786) (lf 129204361715875) (lf 129204361715875)) (lf 15638077637) (lf 1843297)) (node (node (lf 118207768879251) (lf 3539303) (lf 118207768879251) (lf 118207768879251)) (lf 837768498751226002) (lf 14966972615) (lf 1908905)) (node (node (lf 14832345243) (lf 139271) (lf 14832345243) (lf 14832345243)) (lf 103916399648923) (lf 972895731106496662) (lf 141303956185273)) (node (node (lf 95119098552483) (lf 119856968712216) (lf 95119098552483) (lf 95119098552483)) (lf 141300197744829) (lf 68725718556701) (lf 3293443))))) (node (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 138548666662936) (lf 12148056227) (lf 12148056227)) (lf 141300197728441) (lf 139103322218715)) (node (node (lf 139273) (lf 3359031) (lf 139273) (lf 139273)) (node (lf 1053944579064430763) (lf 139652607492186) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1044953874766020804) (lf 1585320401457250336)) (node (node (lf 963857191877664902) (lf 3408241) (lf 963857191877664902) (lf 963857191877664902)) (lf 11363464596172608782372) (lf 6510223439) (lf 7181459499)) (node (node (lf 14832345237) (lf 11275395112) (lf 14832345237) (lf 14832345237)) (lf 102816351084699) (lf 136903762043093) (lf 140754200232120))) (node (node (node (lf 1122437) (lf 3244303) (lf 1122437) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 116560312827956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6644392003) (lf 9298167940976811344028)) (node (node (lf 12013707411) (lf 3342661) (lf 12013707411) (lf 12013707411)) (lf 846773498580123812) (lf 120410282221763) (lf 9445746397715736690848)) (node (node (lf 101715094462601) (lf 3416479) (lf 101715094462601) (lf 101715094462601)) (lf 846776247694688404) (lf 6107586579) (lf 1957999)) (node (node (lf 12819095707) (lf 15436144742) (lf 12819095707) (lf 12819095707)) (lf 106115557187757) (lf 136904298930329) (lf 141304224522429))) (node (node (node (lf 6198790635083801870468) (lf 3162395) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824421) (lf 136351925076026) (lf 97318121824421) (lf 97318121824421)) (lf 14295867589) (lf 69825364451407)) (node (node (lf 83417800140907063963435012) (lf 3359063) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226791) (lf 6241755205) (lf 61029808365639)) (node (node (lf 10404224882845128286226) (lf 10201636888) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279119913) (lf 1531270608053633044) (lf 140203773452463)) (node (node (lf 106113677893785) (lf 12483436602) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808194401697964) (lf 121510733439131) (lf 141304358756543))) (node (node (node (lf 253959) (lf 3424553) (lf 253959) (lf 253959)) (node (lf 58827026554915) (lf 128657088397396) (lf 58827026554915) (lf 58827026554915)) (lf 127007486173379) (lf 122610245099679)) (node (node (lf 7822230220957885309060) (lf 3408225) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959857203) (lf 6375989323) (lf 7047274537)) (node (node (lf 1946378261) (lf 15033475168) (lf 1946378261) (lf 1946378261)) (lf 1531963) (lf 52232641372183) (lf 679987)) (node (node (lf 11476967587) (lf 16644186232) (lf 11476967587) (lf 11476967587)) (lf 140200686117051) (lf 51133398294605) (lf 141303956119745)))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 12886278184) (lf 12148121765) (lf 12148121765)) (lf 7121298999747529801888) (lf 121510733455517)) (node (node (lf 1187977) (lf 3506487) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 138553498501216) (lf 3020251173) (lf 3020251173)) (lf 1044953874766020744) (lf 123710025179297)) (node (node (lf 13745439023113) (lf 3506545) (lf 13745439023113) (lf 13745439023113)) (lf 11363464596172608667668) (lf 15101206735) (lf 109412288176132714901618730)) (node (node (lf 2214846487) (lf 12483354682) (lf 2214846487) (lf 2214846487)) (lf 846779546229620890) (lf 123709622509721) (lf 8523849851))) (node (node (node (lf 73735) (lf 3522835) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 126455917625396) (lf 127005338427555) (lf 127005338427555)) (lf 13624729795) (lf 1826911)) (node (node (lf 14161207443) (lf 3342663) (lf 14161207443) (lf 14161207443)) (lf 7449468971) (lf 129206509461699) (lf 6913024035)) (node (node (lf 6789122479188201341064) (lf 3359103) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396149973103820822) (lf 14295916739) (lf 7449927759)) (node (node (lf 14966841503) (lf 16644104312) (lf 14966841503) (lf 14966841503)) (lf 103916399665309) (lf 52233044189211) (lf 140754468700348))) (node (node (node (lf 368669) (lf 3178785) (lf 368669) (lf 368669)) (node (lf 97318121808009) (lf 14362869846) (lf 97318121808009) (lf 97318121808009)) (lf 1630279) (lf 105784551419033653416149022)) (node (node (lf 117108257235091) (lf 3490135) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 13758980293) (lf 13208364209916567371814)) (node (node (lf 102814874558611) (lf 12080685108) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184565) (lf 121510599237829) (lf 1144045712696787118)) (node (node (lf 8265006124671624773776) (lf 14228267092) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9298023808193998979228) (lf 122610245001371) (lf 140754602934462))) (node (node (node (lf 647215) (lf 3195179) (lf 647215) (lf 647215)) (node (lf 10994736881380318609451) (lf 119861129461846) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14027382981) (lf 140202699579551)) (node (node (lf 2080579607) (lf 3195235) (lf 2080579607) (lf 2080579607)) (lf 417827) (lf 14027448523) (lf 1908967)) (node (node (lf 4093911069) (lf 15704563818) (lf 4093911069) (lf 4093911069)) (lf 94905178124558541550665754) (lf 1540278906820018198) (lf 2039929)) (node (node (lf 12013887651) (lf 17046839422) (lf 12013887651) (lf 12013887651)) (lf 140200551866527) (lf 68725718605853) (lf 1157564758855778496)))) (node (node (node (node (lf 1597587) (lf 3178765) (lf 1597587) (lf 1597587)) (node (lf 2751782947) (lf 123156577386536) (lf 2751782947) (lf 2751782947)) (lf 9445602264933327044768) (lf 139103322218709)) (node (node (lf 1204243) (lf 3440955) (lf 1204243) (lf 1204243)) (node (lf 368677) (lf 138553901154406) (lf 368677) (lf 368677)) (lf 58829979623499) (lf 141302345474257)) (node (node (lf 10330428900450345598996) (lf 3506547) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 99517816152213) (lf 5839167571) (lf 130857655943338)) (node (node (lf 4228112411) (lf 14228185172) (lf 4228112411) (lf 4228112411)) (lf 33539064504349) (lf 15101272277) (lf 8523833451))) (node (node (node (lf 1122439) (lf 3211543) (lf 1122439) (lf 1122439)) (node (lf 1035923583015338118) (lf 139650057355316) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1613893) (lf 53332690034719)) (node (node (lf 1220629) (lf 3211601) (lf 1220629) (lf 1220629)) (lf 91277957943850287122169894) (lf 1053955576194228418) (lf 15637979301)) (node (node (lf 7969822190145161576584) (lf 3473791) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 14430134419) (lf 69826438324327)) (node (node (lf 53328528777241) (lf 17046757502) (lf 53328528777241) (lf 53328528777241)) (lf 106115557138605) (lf 104576584825608357357961242) (lf 69826438225983))) (node (node (node (lf 1679505) (lf 3522851) (lf 1679505) (lf 1679505)) (node (lf 8560118005452542083208) (lf 15705047146) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12027736546106338197510) (lf 123710025195679)) (node (node (lf 99516339658901) (lf 3440987) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783085) (lf 14832738501) (lf 131407277777063)) (node (node (lf 120407194820755) (lf 1572997) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184553) (lf 990910679573217428) (lf 7449944145)) (node (node (lf 2617548835) (lf 14630920282) (lf 2617548835) (lf 2617548835)) (lf 8523341883) (lf 999920078253801626) (lf 141304359002337))) (node (node (node (lf 1695889) (lf 3522863) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 136353804124246) (lf 129204227498147) (lf 129204227498147)) (lf 14027382921) (lf 9371954918371161129118)) (node (node (lf 5838725143) (lf 3424615) (lf 5838725143) (lf 5838725143)) (lf 12148170899) (lf 13893198023) (lf 15638257833)) (node (node (lf 10805813403) (lf 16912523388) (lf 10805813403) (lf 10805813403)) (lf 105016045559979) (lf 122609976533143) (lf 8121024568)) (node (node (lf 29140078370853) (lf 12886147096) (lf 29140078370853) (lf 29140078370853)) (lf 1144019871287591070) (lf 68725987057741) (lf 3195139)))) (node (node (node (node (lf 73733) (lf 3293453) (lf 73733) (lf 73733)) (node (lf 6912548903) (lf 138549740404776) (lf 6912548903) (lf 6912548903)) (lf 5033730115) (lf 139103053717709)) (node (node (lf 5570256915) (lf 3350935) (lf 5570256915) (lf 5570256915)) (node (lf 12684992683) (lf 139653681234026) (lf 12684992683) (lf 12684992683)) (lf 12175328513094859710530) (lf 141302345375905)) (node (node (lf 84122774184073) (lf 3187075) (lf 84122774184073) (lf 84122774184073)) (lf 103915996881045) (lf 6107619411) (lf 876621)) (node (node (lf 10805829787) (lf 14630838362) (lf 10805829787) (lf 10805829787)) (lf 68723570810925) (lf 14564368537) (lf 8255266875))) (node (node (node (lf 1122313) (lf 3408153) (lf 1122313) (lf 1122313)) (node (lf 89464347790445215167578120) (lf 119859250413626) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1614019) (lf 69825498701903)) (node (node (lf 46732801122323) (lf 3391829) (lf 46732801122323) (lf 46732801122323)) (lf 16040468655) (lf 630859) (lf 15570862244)) (node (node (lf 32437539397651) (lf 1089543) (lf 32437539397651) (lf 32437539397651)) (lf 3825541145) (lf 1744981) (lf 131407411994799)) (node (node (lf 123705863954589) (lf 11275477032) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472861) (lf 122610379350227) (lf 1720444884026638398))) (node (node (node (lf 918828892453732484) (lf 3227943) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 32438747504683) (lf 117661971955796) (lf 32438747504683) (lf 32438747504683)) (lf 14430101703) (lf 140202833862863)) (node (node (lf 6641530511650192507012) (lf 3277151) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 864788446912544912) (lf 5436465223) (lf 1071984270166769830)) (node (node (lf 981871590655615122) (lf 14362386518) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116998273120764072) (lf 1761367) (lf 1007699)) (node (node (lf 6644097059) (lf 15436226662) (lf 6644097059) (lf 6644097059)) (lf 8523341855) (lf 53332555817045) (lf 141304358772929))) (node (node (node (lf 1433759) (lf 3424565) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 126458467762266) (lf 129205167055019) (lf 129205167055019)) (lf 15638143173) (lf 53332690051105)) (node (node (lf 118208171548823) (lf 3391851) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 16040714439) (lf 16712016041)) (node (node (lf 10805813397) (lf 1187975) (lf 10805813397) (lf 10805813397)) (lf 103916399583387) (lf 999917878962077846) (lf 141303956054201)) (node (node (lf 99517145063587) (lf 123155503644696) (lf 99517145063587) (lf 99517145063587)) (lf 106115691389089) (lf 105180088500219139439820828) (lf 3326211))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b525e7c4470aa92f363c18bcb84262cc45e54847923e211a5e5c9690dfe087c4a44bc98bba0e4c3d64bc785e60e2a412c07102922094424c921109113ae2b484eb0f712f1618c86ba97870c7c3604bc1848225225dfc02500422eda5dec20d17771bf435d4bb9889a017a5dbc5170a8d2ed6403886897671f5c3d44bb18ed221ec4988910975f198c5d6c4b10bb52eae1d587aa97531f643d54ba78be6152a5d2c7330f712e8e3ee8ba18dea0d5c3c24b9f86ae2e7637d8784906f212449088369737187c3d44925924e24925ccc58d172f1f9c3c14b958b0e1e225c9c5870f0d2e462c38782971f1bb43c44b8d8fba2e2e1a78784971316443c14b8795b621ea5c2c3e715a92e0e40188f496bb1bec5ae4b818c5e15ea5bfc6eb0eed2df6333858096f708341904b7987621eaa5bbc20d0d752dd639386da96e314b45b84b738966176a5b8c6030ba92dbe405888496db0ef402f4b6b9012230a5b4c7e30f0d2d4e3ee87e316a52d9e1858b6591862d8e476888296c3249c45f4b5f8b221e225aec3510f112d6e22586c296b324c44974b578cca16025aac5e30f492d4e4bc878f12e9217e48d885e96a30db4449c80d11252d3e3ec87a8969b008c010830a9697118c59b4b49889612425a3c34f061625325a2c6ed0f052d0e39987ba968316743c14b3f8c2e1ea2276c4530ad213b43664b3d9196247449a4b3b88c61b72456c91b11592ce635587688c87147c32184530ad12cde29585850af92cd61dd841896671f641dd87aa9663118c597c6f30db921ce4818872965b0b9c1cc830696571ab4290876891e724c44794b2989ae017a593c1890c52134438c4b258b4e1e1a591c7230e4a0142590c4d10f512c7e29585870af52bae27f8aea963b1d1c27f808496370a0438d4b1984561bd436e4aeb85960212567c27b07212b065758a8b0f222a3c3cb8a9115822b3c3d44b0f8e522a22583c56d01e627fa57bc76b06fa1752560caeb15161e5c5488791151e1e7453e89db1346259c308861300be0ecc5608b0f160e2bdc3e74b07960e170c58bc27107192c3e1f783ed01092bde5758a8b0f222a3c3cb8acf15212b0657b82fb1346259c17c801b0ed62bac545879d14fa1e445478797152219a425685db07062b043e74af795d62a2c3c88a8f0f3a29f430889db12ce184c02f83b315ee2c5c1c54af795ee2bac5458791151e1e7453e861113b6259c309805f07661e5c54889a307da2c1c587838f162f171c3b64b1581ee03d45664b1393fe030c516488d911a23e648688f8961f09d41c28af90bb52bde5758a8b0f222a3c3ce8a7d0c22276c4b3861300be0ecc3cb8a910b922bdc1c54aeb95d62c4c5484af1815a1db2576c3ef0cde1f4a575cb0f151e2bc4575827f050209e44ed89a312ce1e645768a7d096612c42558af90036021402f815b05f6184c5884b1395ee2bac5788b0f151e1c4456787cc961f2bc4575827f050209e44ed89a312ce1e3c3c98a9114fa12cc25884ab15f2006c042805f161e056c17d83ef03120e2a588c38b035e1752587caf115d609fc14089db1346259c3c78793152229f42598b0700362c360ad85d4961703cc1974b09843e0cb257ec56d0a8a2bee58088c695e3259c4d18aeb05022bec57c8a7d0f262a3c3cc8a9115e22bf257dcaeb15f60e1c3b64afb95e22bec2ed8a7d0f322a443c98a8f15fb2b3c3d54afb95e22bac13f828104f22bec53e87990f262a4454787130f861eaa57dc9db1346259c2ec8b0715221e3c5478afb0c26017a578caeb04fe0a044ed89a312ce0dfc57e8a9115e22a3c3c98a7d15f2176c583c66b0cd20212582c80310fa0c22581c0bf0a892c0640688bc95ff1b0435c86fb04212bf6575837f050209e44ed89a312ce1e3c3cc8a8f14fa0ed402f8afb8c22176457cc53b0a72006a577c61100bd2bae4d189db15f22a445778aeb0e292bbe57c8a9115de268c4b383ef071a0e4417c82fb00361c644ed8967096612a453e8793151e0ed41d9805e95f32bbc4d189670f3229f438c84b315da0e3c579c2f905f6006a576c78f151e0ed45764aef93b6268c577817b15e6056438a8aeb15222bb438c4af395e62bbe577815b05f629f41c4879915222bde1f38a5295df268c4b38aef15c2006c17c8af695df2bbc0af817d14fa1e4c3d88a8e95df29f43cc8a9115de2a341f783890e2a0bcc39d8a2d15120cf455e4aef92ce268c57b82f90706006c5708a7d15f21e643c981a915222bbc5474af787122bdc38a4af994fa057c3cc879302fa2a4454787d50f592bde0d389db13460b2c0428af589f61c62579ca7d0f262a3c578c3ab14a52bbe3ea87ce95db276c4b3878f0f322a3c53e83b30956017a575c7430e820212574c82515cf01443fcc7f910312b9639486ce95c71fcc0064ae189661c6256fc0c515bb003402887f3123e205a56dc931110d2b661d987b095af12c433485d295ab0bcc1d2838a95a70f5c3dd4ad188c615e222cc459095a10d2567c7d914a52b3611182251597003403887f712422092564c7f9158f20940384ac5900a24a2561c42b0e252b063ec87d714a52afe11586dc957b1b943b94abb83e61b0255cc4450d812ade10382f7062e006c55ac4450ab12ace22586b895632954557c6e50ee12ab63728a2e95571b945324aa9867a2892553c029014a05e40ae807300bd) (ReplayFast.packedGroup 6 0x2e0e10f87690d9e2e0c4894c87865a321649a8c83923a222a640c9351803247447b468b8126024419b8b3513950c6e18a805700a618b4328862a862b01dc03983150d1619e218ac05700a60c5431686550c550c660b68682862b01cc345831b0c5e25fc18c8c0113ce16ac64082f702121dd40498091011e0cdc09789cb062a1f6420c4c81938631f44f34c7f938631f619e8774980317743ea8c010faa31c637c878498031e046388c0106b631ee35d8055128607a41084c71939e274c4dd8c710a2e31a46154c79919e23b4447431986321db263bc8c9124e244a345c68b063531ce62a89ba98df04dc4dd431b939e274c63789e7063618bc2ee8c7318eb2f544dd4c738a2e0254048808f026e04c419b80b7189e22f440688c70ad21ddc22786e3091d31be03b807300ae014c637868d0cf21f543164c6f8f0e274c4e7862f0bba31cc63789ba901320244618c4e97972f2c6274c7398c62bf44e14c719386318e1a789ca98832fe41844afd8a2e31aa18dc0e9139e274c31785dd0122023c63189c315fa279c18d80b7018626ec620813895fb273c2ee862f18c6270c07489d30a2e31c44dd80c315f931c6048808f00e625fc08480a3027231be1ac89ca98c70244047807312fe318c63789e7020e0d4c09c4c6f81d2274c28b80950122023c039897f0ada231c40688bd0a8610dc0838139066e1ddc371849098c703a44e980b70637145c57e431980ee01cc02b80530b7e18ac33d86250fae1eac2df805700a61894345862b00e601dc33d87d7139e274c31785dd01260244631831b13760c6420b89ca86333194463880d117a0c6457189c28633145c18c88c7101a22f4636c54318cf10dc3604c658a2e315218dc9cf0122023c039897f06363194636431b93a60244047807312fe31b428b8091011e02dc18d4c63939e274c28b862f0122023c63189bb18de02dc632831b989e0c6c45e8137101a03a46334c6f8122023c039897f18db04c4057810898cb014c4a180a901c9318e63289e718c6270c635c0c3189e31a645e80f3101a319e463856c98cb0e4c4e583bb13860d0c07982e5018615b462dcc5b0611318e3c383fb00ea01cc1d883f098c3145c2a14c5f8c621a0262ecb87065d316e5e0887a98b31cac3dc4c57889e122a62ac0f30ad9314e1c987b098a30d443c24c4f8a2e1512626c4b70bb5312e31d87b8989303cc4dd4c47882a0eac4e34c458dc61dc2621c7370d9d310619b8774987f14843fa4c3d8e3a27aa61dc51b0a3a2b7261cc887126220f261bc79f05da1da261ac7d50f5130ce30687a898631c9c36c47f792421fda574cae900e130be0798330893b1c3c25f849c985b03041844bb781862eda40bc81700a130ae2c885a913a626ec571c5171593030c2a24819959220623fac7f515c52ebe0618308916314cc5d7426584ca09ac2db85b50282051424d849715b90f2648f88b0878f0f2402c83c6985314b42ea4b9b8f562e6c5b64c278f1e1e94491880d125e2b4a612c0ad02052db61df8b6c9847134c35c4c219842186c3d44c218f521eac30e8b6c983f2c8425a4c1d8f961f3c1f58aea983716442d18a7098331ea43d583bd15dd305e31a8a8295df184c5774c1587760c8a609c4610db1304621f86be981f080435d4c0d8dc62aca605c4450d71302610386ba980f0f5c5f54c05854a017a601c3530f0d30061a9878497ff2d644914bfd8b2a1e225fdc5a90f112fe61c987aa97e716a43c34bd792e22f5c1678b7b12892f5e167894506b225525e8cb3d0ad12f3648e88ca97972bec2b44bc19262231a5d3c35316f716a45a9c6f90f112276414890311392d1e1e087aa91c70bcc3b648bf86921dd2271c4e109c50b3e1678bd6910300940108ba690d30bcc1d2832090cb0d2c5bd482d91c62006038880110590b3e07982ce900f0e641b7432b8a3e18c42db42cf92ba0b3c5f98591100e1d841958954900f2d4c4aa42cf92ba0b3c2c88806907f22fc49388e6900f0cdc3c486ff067e2522167c95d0b220b3a401c87f06de201444b42cf859e25744aa8bdf129a0b94195c32b100e22045a3432b8f0621a45e68bc0859f25742c88bd107a2257407480250046008400f89550fce1f8c4b28975179625642f9854b117e23044618803100a202441f88651252220c08e87a503660e4c1958789081e1b8c37d82cf048a2522195c02300420d3c4a6832b06152f2e3ee8979163e14ac2be844f0c5e118c5e589688e731ce43dc4bd192ba03a44aa87e70fc61f744b2897512f21644012802300422f444ac85f30a96230c40488830df21e241a7894d05ca0c2a5e8cb1f166e18bc23189690e5a1ef449a8805111623dc5e84bf787621ec2435c15b0721202e405886a97971cb43dc892f126a2034402886311ee2f2c3698bc10dce1e241ab894897a32cdc2278bcb17a1219e48e886697eb2b143d24bf3866e0cfc4a4895516a62e725f8c05f089a1b025f7c6e316ed2b16562887e97db2b144604beb8c761ef25f4c66d17cf1d143e54be588c61b625f1c7b916b223925f0c2c701092c06580892e89c7138c3dc4bc18046007c37186ff17812f7e1a7878697bb1be43c14bdb924e21f25a3c02300422d1c3c34bcd8b222f325ecc3bb0f652f2e59b846312d2087c4a48bcb06ae1e225ebc97117ab0d0c3ba4bd391da210a5e8c32d0eca)) (q (ReplayFast.packedGroup 6 0x14cc2bd8579012602444a1897f15e610bc21485db0ab20df41c18c99081e272a631c43119ce274a30bc43119f223dc4f3831513a614cc2bd807312fe185c6508c250ab2318c3c486b7064933e618a88f713ce0254048805300ae1a2c3164c7f8b0a31fa0b7c16f0d0533de3558737191133d6641832e91ef23dc4e94cf391422242667c76d0e261c5425981ef199d33c610686c099d71e5c3dd4c4987a20c5462487ce91ef10c42998ceb0eda0c5421885330b0223dc039897f0b263092675c46319d533be039805319db02c40ae4ceb955e277a674c73b0f95339e299876c98df0cdc1a18c6e91ef23dc3b84ce585c61db2671c5690d9a338647c88cc99bf32043dc4cdd84561b6a345c68b0d4d336e37686da99b31ee42278bd099ab1be45a44c9193ce1a2e3f389ca88630c5404a868b0122014c02b84310c521a9c31589cb0fce279c3b886e3169110c666a8cc9086123de04a808f0dc61b94648848e886333644f784310d16275c02980570bba276c3128b490dc61bbc47b89de99b3312466a4cd783d21b0266ac4310d16275c18a80950122014c02b85dd0d4e189466a8b49812a023c5a44cd58dc6335437789de99ab025404886a713b61f2c4f788f78e5a23da669c44f0ad123de04a808f0f3218d43dc89351266247449388f711aa112c244844f0d9a1d8c35585b513c633462498712921b24dc3ad890b921a242a667caf30505333609c89ba88631a2c18a80950122014c02b843113be2adc31286a719931f944e54ab78dde2aca218c68b062a0254048807500a601dc02b86c50ea210c431287d70d4d10c603b80750d8a1d343458095011e01544a1897f08961ae436084890dfa33241088ccd08622adc3b64ccd928625fc03b846d003614ac665c2f70ed9332603b80570032079c25a8718997314ac2bc468b99721a2c2c589d296c7083437886be8d2b230c5b183088d171a2c4f3805700a632e42cc862b0b4e26ec4e789d70a3e1a542ee8cc913de191463589c3166a272a664ccb90d16279c2d389bb00ae014c2cc862b139e1a5418a85dd0f9e0f444e58b351386331e19d8cc6966b024c048834f166914f600a80190a79331e07980c305ca313c1978adb1179331619782e505da270c5bc89c699870cbc58a832c904f209c038468b9972014c02b87750d1618ac2cd834313751a2e34a833d0d16270a65cc9d700a6015c31286290b3e32e42ce89e6998323a448e88cb18a932e665c89ef1376024c04888bf1386272c3ec834307761de420c86eb069626fa65fc51f0c62315265cc54f0bba16144ed86351376274c28f8cbf123a23a449a8cb8997f025404788cb0ad2113c622848a99731e6431a86810f720d0c3ab8778996701c4414890310a606e2652cc250ed923ae47688ea994301cc4bf80db01aa040a63fc52b15a1313600b815b189931ee3ef89ca98931f644e5480d81d20cba402c76b0966176c1c38ae08c2f024404783530b4232ca18ac9cb194231fc4f387dd0c2e27ac63d89d3062a177440283d107ce271c3ca82ed101a32c43d289c307260d3c65c480d924620344438c490b3a1e1a624c33706b23124197480598f6274c6508c7f13ce1f7430b8093012201540298417082a0cdc1a7835706b20e4c1e689c3137e26ec17280f3194a248c494880d100a221c43f8331060e087c0f989df19771bb435d4ca587260c5430b89eb0bba1e943c8879313c6275c2e08ca506f61c6263fcc7f18e932e60498091081e1f1c20c4c7f98fe272c18a8091011e036c1a6859f027132c63ca83990f493296296876c8c2f31ec18a807700e6183430b8672994331ec18a807700e619e4301867a98f732e463d8ca1194a27ac4f7862f0bba32c44e54cb998f6328465289eb13de0c5431783371972279c2c28cba997b1cb43dc4cbb812a023c3b986e3169132e63c7852b0b0e1e0c3718cb90afa113c37686fb13be26fc396821f0f7232043694cb98b0e1e0c19b878f01d21b8c37686fb13be26fc396821f0f7224d4402888b11ee0cc465ac7650d9d3266039897f0242028c0814c7b9942329418a862f0bba01dc039868d0cee17042e18cb513ce161c63d4905925e24c44824c7b93de27ac3c789cb19321df41ab834f0802101c4e18cb9125e203449187a50732271c63d838a997301d44bf87b90f7a3164393872d07ae278c4ef89c70db62c6c1184c9993d61e2403b80750e3a32644f14cb78ea21c4a65ac3150eea02440478337067a0d0c4e189bb0b1232ce06d813899631e3c0498091082e10641e883930f7a32be5ff87a4995b2ffc3dc4cab8d061e94653c92511cd329618a807700e6183430b86769943014c02b865b0cca18a418a8ca113ce329463a83150b0a0254048808f026e04e42bb8553091132966528ca699531ca435586cc994f0c5404a808f0b0a2d22652c65b062a014c02b86650c5232844f3833719471b8c3b94ca18faa327e2c38bdc993b0b941834c8f8b0e2d12623c0d5064d0c6e04980910f7e1ee41e8879b188d0c5618a8c8f0635326e39387b898b31e5c62c4c998e261bb43a84c9791e622f2648c46313bd323e64889df191e279c2318095011e1dc43ba86e30686123c2c989ba992b118c3798591091d32466488aaf13ce324e37c8b5e99230cdc55e89e7191f1be42c88783191b1f8c4e54c8b81860c2a644c21f0d9d) (q (ReplayFast.packedGroup 6 0x1db428a85689a0b1bd436c873d1a212aae3c78929126a20643dd488b911629a44438aab0ee52d7e25885029117299401f840107ce29b41e887e314d61cb43c787bb126a247444586fb1a321e2451382e516be16a452f89f91a070cec585403f807e1b8c4e7895b1a0600fc3718997139e256c6824d47808a04e2682c6b90d763414224820b00bd341635c86bb087e08045798d050035221e19b833d110d21fe48e887e9a8b19145304d4384161aea47fc92711fd340e1d483a71a0535060bb84129a7f10fc21a4d3d8e2634ee26786b89a7309e41c448198e661cd440c4823904601c240cc78f164634d440c4d378caa1f3a69ac5f907421e92159c2b505660cb2591c3df0c821ef240cc8191645030606083a1061134be0b983089a43079c1c44d1f886e1ae267fc4f70e25207e02888e1103d2e1e3228b2b8a3e15a2452c1870d4122462f18a60910f3464513488585ca03cc19d833118f215c243cca670e3a29aa421c6510af11fde3fb800c807f00fc1ab8a690ff30cdc3b942d585aa01443fc88788f17246c452448184fe0e2201fc03f1a32289c5ce8d1e881b1bfc2d4878a848f0114097403f9a5e348401f82471a69093e0f681eb0711091e68c8a270dfa10343ee87e30fce094c3c48a6d14d6298c4fc82471086093c24086be848f091c35d48438dfa27344ac899504ae07cc4218a650dba21f623886b890870cec079863b0f1e0b94396892f126a247443f888b119624541858331065e15c459580b907be114c56646cb889e1b62129c0450b5204da01fcd21139e256c68c8a27007e0e4c1d583a9074e29ac02f84491a6a1bf43ee87e70f1229b453185a913f203cc19d884308f6094c12586c284a718ec172825303e60c1c442887d1142249c468893b111215c449783310d961c9c448484385ca096c12c81f304260c1c5c38330807f34645138d21081e06cc69a82e50dfa08e44e68959132a1f743f187e70f1229b45358a630b5227e4079833b110e0cc41098259007e11ec08d884311da24e449787270e5a224636f8a64910f03cc31d878f110e224449888a111ca20f449d8687023624bc67c850700861cd467f4d358ee229a2699c0f313f134c659e8c549a5f346451386fd1a42347c4cb855f0f1216a408282fb015e1db2696c45d0db1227611186af0d9d1af622486bc87c31cbc3988071113a0f82695c7370f7134a613c838c9a4f0a041c44d2588b615f2691c2f30711348652f86fd16be29a468c8a271a4227e419d87729a43346451386fd0b261e2468fca691a3b0cf43b94d1b887e1ae268cc20d10d1345e22d85789a2b19943e941cd833e05dc0e64d138ec61b3a688c71d14cd343e37f8b5e9a1b1bfc3c44d0b895e1c4a684c4af0869341e28f8a609a0b053c1c54d0380be340622486b899ff01c4411880e9153247c4544cfd85da0f5c1b743f5835606bc58f43f387ea01fc1f9416f925223a42fc816f0f4933e61ef864d0f793366162828499ab188430f805e8c3b186c30e805e999f18e434384df0ad1331e02d805d078933161928321030a0382652c9130ed12f8601d8be0994314ac2c38556993b19bc3e74c8d935e021263bc5d50bae10cc25b4c37986e31dc62a4823923e208a615c42b096d23de3b48c770ad12306014802d0ab50c6e3e987cb07ce1fc2188c2e7060d015e02b83cd0622157c04a808f12fe01dc47b4057879a10c402b860d139e0c542ee831b0faa1f3c1e889cb166a270c66385a913750c6e02b8c8d0622277c4f7872d0862015c30389db079a18ec2ee860d139e272c59a831b138624d448e88c1185532660868c4e98971f543e5492f8f1e312a02bc057125e3352631c31d0d7d30f610f86d2925f167402b468b8ef61ae202bc315012a024402980570d1618b2404c0c3101224aa47bc6f90922123c21f846c918f0a0438c48c381e624c4463856e86230c443768c3d13b610c41e6807500aa250c4bf85dd18c627ac30689cf0d721aec28b84370a8622f449888c7125e230c393873b13de18ec2b487b9087e113c3cd86dd138e079457988f691871b6c4618cce98c730f402980570f4618b4624c59d19a930f618a809501221a2e2d1868a95f32fb42a149e3923a2302420c4b30e250c4637689e30622210461e48c383ca2be2420c3cd0862025404786070c1a276c4e787830a2e1f544f7872b0f2e18ec3dc8935123a232c2b4844f091d0c461888c3d13c50c461e684310c1a273c37685170c0e276c4f1807500ee0c443ea89ef0e9e18ec395879719b21b62188c4310dda1e1419b894312fe21041a988c30d7e0c4410388f795f21db2461c9bb079a03cc218860d139e145c03a80770bba10dc23885430db222f43a789311892221c66248418dda1e144e187ab066e0f34218860d139e145c2ee83930d721aec21b81f30a86230c476888319390f364e988f713ce16441e64617923a21021e6c3150862274c47b89e7079a14cc2bd89cb00e625fc3f1878706b232921e6c3cd11ee279c4e9805300ae161c2c6862c879b27ac4e988f713ce10c4299831500aa014c2ee857b01d233e430b89c318c632644e383cd196224a448e888b194227bc67e83d10f9e1f744e54cfd85ca0cbc4e5833719f71f743c34ca1938e32c4494891d11160b94049809100ea01cc3da83d707f20cbc4e58337081d3266218831513a6) (ReplayFast.packedGroup 6 0xf5c6ad4dd98a8e0c2c6ebc43703e61afa6eac35914a1374e3d487ab0d72135c6e8c1890c49373e6d686dd059237361188dcb83ca1aea6e4cb3d0f71371e0618dc58bbe15126c8cdb11b21370e54b8dc1933e0f5c19c821f1b7936fe0f986ba9b7b32146ad4dbb86b21e326dcc149019220cc4254db787ae0cba6dac6ab0e6e233c6d9c9330f7136c62258daf8df21ae26d6c6ed0db136466c88dab946a36a65508da19b0e287a6c8cda11b21369e4e1894f1735369600688af08ad36866d08da39ac228726d0cd871b2d367e37786b89b2f365c52c4d9d9aee267a6cdcd87150536661ed83d915d1365e4b989e71735365608686829b2724d4176882e9b23270c4a78b9b1449363e0a28adc9b1b0cdc1844d7b8b4235ea6c5c08d01121a1a6c4cb6d0f55275e4eb8013001e00440424d87868e1dd26c2c8eb0ad2360e6ba86809b0310ec6bfc00d114d35d621284df0a8a150c05f84c11ae935f617388ce9af70d643c34d79831e02740b281469aef1e6c3d08a869aeb10ec45188a90fea1abc22b4d7396b2267a6b8c839104d35be2ee87a89adb06e43ff88529ad728ac3188a289ad3298c530863114bd359e42781b89acb14642ef86810d06138c40e8853037205940b685b70a8a278c46b4d63941e0d1c5124d618eea357e1a0833d141535766ae8d5f14fa19145384d5f8c6a18ec5374d5d952229ec3188a869ab70bb41964d59951a178c54144f389e613f42474d5792e22a344d689e5140a1a0c34081b7036a3556284850715d1354e07985709aa30d0c1a089f09a9f2a442f18a869a9b0b1416481f0994b08bc3704c4385021c52587c4f90e2526de3ca8791148926ce01e80390af926be3c98791150126ae3558c42934f2a2c2f18a80934728e44cfc3d70f79266e28087510ceb01fc33c46718cea0204338499780fa01e433c49938f2a1e3c525498f8a5e1db24c5c75f0ec215b463c8330930f2c3c545498385ea1db24bfc5590aae135c3148183090604e24bbca6f0bc629c24b7c9630c5215524b1c559030e15524abc2f70a621db24a9c7930f2a28fa4a1c2dd05361c52498c03d00761b822b2c5650661246e0f3891a924f1c5435d81ef123524862ce8b8e923f12cc21a491d8b3a2d4a48dc29d042124663f28c208037257c00d491792b6246a48ac957123124464bb89169207259c48a48f192e62442477c97b120523b64b788f091c3253c47748d9928e23b246ac96b11c1234e4a588d8913f254c46a408592c6234a01bc943113d009e0138036808f009c0234041810e0102021c087008501060178040808700bc021401380260212008c0110109003e00780848037266c00d491b932e006a48cc9930035245e4d9801a922b268c00d4911935e006a481c9b7003523c64d5801a91df262c00d48ed9306006a470c9a7003523664c3801a91ab263c00d48d3933e006a44fc97f003501ee03d801a80f301e400d403d807a006a01dc03b003500de01b801a80fb01f400d40398072006a028c89f00a1003644f800c902b227c40a407191c201c23fec8e10ff92076481881c8fff240c3ff4529923614a23fdc91b0ff5216e48d885a9073246c41c4833923620ca409c91b10251ad649086b491672484459486f924221ba436c91f10d920be48e882e919f249c65241e3924e078a45dc92711a922564938894905724c441548a19262234a15bc8a1056d2086450882081432284050489991422262422c8a1108921de47688d890af23b4467476992321da242ac9170ed120be48a8768905724443b446b591de1ad2414c8f10d6914a645d8528856f21dc15b41e390aa078a410c85703c5028641780a080e320ac038481d905201c2028c82100a1206e40d80508fff2074028400d8ffe00323fec7fd00191fee3fd800c84cb1e7c13243e18e5a0f8258ac03116292b360198acc9a971dd45464c4d8a76313260ec03d18391fce01187f2980f1e6c603440d86b61032129c35b04a52c7601e8b1c81f300c407c41b9811206e20ddc0890375032601080c89a931e6c56941fb804607ea0fcc02303f1089e019822688ab00d422a4457806a115a21dc0250875142e046850a8083007c0204043803e010a063c021018d34663f18baa9a0b0d3c4344c258696346259ac7e31669144e01c8c2488db00f423640df812a144a014c02901bd038e01480e281c300a407040e58052039216ec09305b90b8604982e083a302440e84047806e011a0e9c09103a52bae01e8aea820700e408141078072041a082c039020908d601d8234846300ec118410980720422073c02901cd0b7e04982de839f02440e74233807608ca11bc03b046d08460158210839b02440e64c2b899e30aa3f9c6ad0d5e00340fc87f3123e216267fc1890c5a30c602e83ce9673011409b4af38962174a555c4b10e31244e37d878c807f00fc19b8357120b1dd4534403f807e29a468c8c7d144d00fe01f8b9c911724143dd4887924e244c59c446b89621c4a01fc03f080211ac534888b07ce265c4e783e307ca02141e886f11a32221c51382e514da2aac23086d90dba1cf41098a67065a32146754aab8e4e1cac6188cff14cd232e258873d0e2511ae445803f08020f9c5368997139e0f8c1f2808507a227344ac899512b61f8c3f38a6b14c634645138aab123a232c682844f08d6119c52f8af30c76)))) (q (q (ReplayFast.packedGroup 6 0x389c6df4e37926a278c71ac547086e1afa713c79b0dda2a5c3968dbd843e36f43dd4d73868a030c173830b11062dac43d8b5915b60e541cb879b12ea27a44d883d70f7a1eec320863f065e0cb415980eb042e208c56388270ff6205c70584389ae307ac1414b81943e0ce45c08a5a98e314cc2ca883a97031dd4550893f86b231c241dc88912660cbc3de80e91701007646e8143003a1e6c52e879b127d007600e883a92f716a45ee495b8a2e29ea49fc9ef12f6306241dc9ef12f6306452e401d803a20ec49f8a1d12b6358a49fc83b003a0d1c49f8a589283164c231857c907700744a0883a928f021c045824484c309841b849418eea24fe4b989e7183120ee00e802c8873146c21c854289c70b9c4d689e509c621ec56d8893065e1edc04e836e89c70b9c70a8309017e26b44f287b709c622223dbc32f056635c407c44e3912a0dbc707836c84cb138c340402d8eea296200ece270672389c132802d1c6a35cc320863f0c761edc17387ab0f52251c1c983bd0bba015c43d8aef15b6224c00e893f12820dbc1b682af103a209c41d832f065a027407c82170ff6146c7014d738f560e4c1888d7310f538d613283670f561ea430983c5053e1c9c395871514ad388e2c88b4492d72d644d1402d83e6388c3d587a9077a015c577802d0d861bb4396896a9c4707cc71186ba9c5f1cb452a4e238e5a37ca4afc72b14ad09964af82651a91257e6a48e271c4618ec31f864105ce24d443f8e2f128f1eac3d48393077a015c1848aef0186257c6ff89469c5f24d443f8e15126622540fb81f500460b9c2d68e2f07b227244c88827158e1eac1c98309017e385c71587fa9c5f24d443f8e151266225464182e70b5a1eac1c9830906de02fc0618149109620e407c832e9c47389c3dc893510fe37d47178e229bff0d646ff4e2f87b61ee44998895126a320c17387ab07260dbc0ca832e9c470f5c2d687b9126a24cc44a887f1c2a0b9c5a687ab07260c44184836f017e030c0a4884d108e213c0dc8e2f077a388c719c0570f51388e71181f31c6300b43604e2f927223ac4e487ff0be21a0a716c5a9168938ae28d86b1105d38a613b87149c4f256c5074e258a2e15b2711caef0f51388628b882e9c2b0b9c1cb80c50611256e4a589bf183123760a188dd0f36385455248dd828623744ad8da89c3f068c20a4e1d8026003c01d4e1b8612059c1b74e17909221bc13683710136052263fcc7f152d23760a1895b14d6287c552833911ba18bc31d8a7917222c7c0748e170dda382454b4e198e6a2b1a70bc2e7126a320c6db48dd943e0ce44cf8a6b05ce24d464188dd14f2296c1eb832f1af603cc50348dd97221bb46e144c38d0e130c300c05111ba180270acc3314d9256e619895a9c1f0abc412495b92b6273c60c8a4c9b73026c6dc4d9789f230aa6bbce0f06dd050e6bb8d97028628dc6f58a27145a28ac2ef85191bbe384e5168a2b0c6a267a6efc93513c6150c620c4371b5d050e0a18c411bcd360e35686af159531066cb814314c629f428c8a17151e360c6ef8e0d13fe030c620888316d635bc2a24e118dda1ae2620c2e71881383e44c893a9c1b16543c3835914a5377e19b83450f0e16544ff4ddd8dda1cb454441439b06050c5108b891b0e2a8a6cec5951bbe1e1a0a1cd971b0635dc0a18ddd1b39382e2fa85f115cd37d61738df49bbb361c0a14d9d9aee36745358a85154218d46ee899e9bff16543c34ddd8c6a177c28c893513c62b2450385951bfd36766bb8ddd1b3a18d454185910f061bb453f8e098e5a352261dc1f503ee30ea6eacdd50f0d381e5b2854a9c0b177c28c82e7068a030c56488bd118a22845b785b706d20c22701c34516cf030c5b38ac89bbb24cc45d893505ce0d9c6ee8a69150614642ef8635105e16d424987051536378c3d587a90e32062414f82c50c4a0a0c26b81e70d812e2637c8b889c03146c28e87f49bff1e0c3c38dfd06b21bb46e08a009bfb37046f9c6ed14a9099649a887f17f20c420a1ca1f1b46285431a8a110bbe14640a18a1b141e099445e8b590f721c9c6f142659be61e1c1ac82649be71654132c545018627c20a1c985129226f4173899f126a24cc4178895117637cc35982650b6e16d40a081450286125c24c87fb1036209c1ca83d906d9149e29387fa9bf703a46db4df993ba26945744df78e563522374c6e90ee537ce3588def8a4a233a6d5c1b90d11365e6f78d831b2e36aa6d3cd871541365e6cb8a330eea369c6b14d979be62abc6cb4df39be637dc63f8b4b17ca14040d686769bef2a546c38a189be71bbc6f94df5872a07dc1834df38dc637c63b88a949bdf327c6c14ded91f224dc6a44c1f983e33543d44c1f8f560a9414f86c10e2a1c6422284fb183d364641785b50b6e36d435684bb09ba050424f83c9102d360e6bb8d5d1b22360c5358a85151e28d44d8897514f22a942ef82e7133e361628b89351272278c5e68d85105d360e6ee8d83154628846c38a369b0737746c18a771426361c5144d839bba360c6f5ca0b146637a61a087749b0735746ee8de51b06379e50b8a8d068e352a6f2cd9b1429360e1738d771b3a147c49a893913c62f3441788eb0ad200d46f28775068e28444a48d829bcb00d453489711b07177c6c14de38e2637863d487ab164237426efc35914b9377637c8dd29bb7) (ReplayFast.packedGroup 6 0x383e0ca809d0291253e4a7800514da14b4173801d07321dd45518e0f125221fc18480b714da1674738c44b0ab139be6bd8a5c9c1f29b42968775154632c45368b938b3a177472a4005929e16b41b3801d1326001450b83d7067220964ec896513420b9c1cc8b511252248c43f889316b20c241b787bb0f7a2d0c0b3809b0e6a06644124b5185ce0e6465884cb16a217fc0b5817306de236e184887f112d17fe2ff87ff11b500164a785ad05ce00741cc836713260f5c0028a11137a25242968e0f066e2e4c3de8935126621fc4928895196234d41b7836d0bee0a4440d883310b639bc50e8e711ce70cec4f84e718b421e1a737c349052239b4064830d03b207e2736c007013607e41864b93866e18ec5098d5f17262872707c949137a0b9c1cc8e1b1c1e1ef449a893310fe249444a831119620db414781d90bee206c732c85b03f1383e70d8985137a0b9c1cc86410c7e3994494892310fe224c5ac830906de0db43dd809b1c1d399631d8a130c5e32c42ee8775143a323e2c38b910aaa11cc65c400586ce264c19c80048e1b0c3404d80c88a53004447840059cca14b42d682e70732386c5e98e6b1252248c43f889316b22d341888df506120dbc1b68beb0f761ef40fa809b055e19040a4884b109a20cc43980c904da1cdc386882f0a52001473189d1191e2772735ce1b05ce0e6465885f716a200043de8935126624e443f889511d62d34188836f06da07d46c58e69903e39aa000ccb10bba1dbc17383990c76317400089d10b0e328441d80b7160931765eb8c5d16990006320839916a232c42fb8e1b05ce39843ff8001006221341978149111222541b74e1b85ce0e6470d4bd38b5a0b9c1cc8bd31252248c43f889316b22d341888df506120dbc1b68beb0f761ef40fa809b055e19040a4884b109a20cc43980c904da1c344178529000a398c45f89e497a716b41738399196217dc5a88bd31cd239b2735ce4b10ea39aa734ce6918fa25c2736c7bd126a24cc43f8895169a0c441b7836d102e07d4725886d1cd701ac38e826c9cd33984733c7751359399672f8c7186720b9c1cc8c711c3734d4494892310fe224c70d4c71939a25642d682e7073231c43de8935126621fc6418925112a0cbc658836f032a17dc7254c71932a27344ac85ad05ce18ec7308e6314be249463889f8818334d456280c09cc718fc32082e707323984494892310fe224c5ac830906de0db43dd80b91c1d398631f864105ce0e6465885f716a22b9c56387350f7624d4499887f112a392c1b74b5185ce2d4272fcd8714d1397649588eb0d05396e05b830c9cb31cdc54a4e578b0e16844fd47078e0e09b2167c021003e0b3c08c4bd38eea2792441c88317a6046272ac44b0aa9394e1888df51ca307d456e4e4f8a4602742b64e4d888a1552725c2e71bea0c243ff809b109a05224a7c01d129e2a445108e438672390a667c1b9199d390e2f98cb1125221fc4f182e707321dd41888309154607cc0618a091b3a29ec6308e0d886e1be435f494f85ce00741cc836713260f5c4a7896513b2285c6f38e4300d638341a28a5313fe37fc53885170c9a392c3de4e0d85ce0e6472687bd126a24cc43f8bcd124a22541848cb106de030c2a0819513fe15b47068a709c9b0b9c1cc81990c9a0dbc538889710fe0c240618e499c1a27fa721ca170b5a392419c89d912ca0b9c1cc87351c861eea724ca170b5a3922725c935126620bc492889519620db42fd85fd0e0e0784148881f10ea09b2724c9a112ca276419c8e46809f0b9c494892310fe20bc449836f06da0784386826d009e07dc0a480bf0619391e17383991c8a2d0c721c935126621fc49288951c2a37d4658836f0bf6390c42388169c8b0b9c1cc881d104621347228cb10bf617f440b8b519bea0a445a8887a9c8b0b9c494892310fe224c721836e929f0b9c1cc85f31962248c4498b5906de0db43dd87bd055e10e42f98cb112462d643de863f0c821eec1cc82e711260db4157836f125623ac494887f13c624942d688811606253c4de8985103a2b1c4268149018a0c342a281d91c79253e19c894e9c770314186494f93c62c0c3de86410f760abc5f5887f05ce0c4470a8df5061207d4061894f18e238ea21cc63f0c82368c2d684389c870b9c70a83091c8302fc0a444398be632c4494887f13c60b9c1cc888108720d1c4d689e5158e21245818149018a0c342a281f51c792c0e28e8b02887317cc658892913c6220449588eb12462d6443f82e707321dd41888e151bea0c244d689e503ea02fc21c44eb8c9613aa5e8c64b17a21ce271dc99913a210e24a7c9b9130210e60a182658c7e09920a1c82308722b1a00ec143003a253a6b9c72d145d2e063958a30929f28d44a78a248873205c21c87f6929f270c4a78c1892cf18ec712401d828600745478a5313b6259c60c48dd8e562a2a00ec14311ba007450f8aa51702281c45f8aa101860d143cd897513d226c41738d73061221ec441889316b22dac71d81f503ee267c320863f1c7e2b1c1ec836d055e1eea71fce0b159238f628d851d0fed38ee06182e7068a16b445f8aa11ae60c244418bd310f62d64449879b13d226c41eb836f06da2fac3de87bb03320abc53c862f0c7e14cc56388490cfe045c0748e398b2215ea33fc199036e19fc0a4851d1c0535ce1a28d7307ae)) (q (ReplayFast.packedGroup 6 0x1e6c31786351ac22a84541897313ce14b430685d307ae1eec52c872b153612ac6974de582f2156a6d5c635150614b431d8a77140a0ce42c48d9b1b472f6c41d4d9d8b0a366e296860d18a7155c05b8c53061121be173886e9a5f2db43d8426184c2379a64fc6ef17c909863cd82e704c212543de87b907b60f6464f89bd130a285450e8a110bbe31643998deb116622fc6974c9f9b36327c3cd87bd1c0a22fc5414d9b9cbe36742ef8d9a9b3b1e6c3de83d907b61ee41738d87150626b44f28c590e6637ac6b2c8b31a5f14646b288e911ce278c41788bb0a8616d421084bd093d125631a8de484c3098424a84e2991f1c9c647486f872e34ba401c1b91aaa1a1a271c79b133d12566d184e31cbe12541a2863b0c7e190431785dd0f360b9c45f8971135a29dc29985d502760f5c3dd8735158e382c1ca88031be9138e2718e5e8f6f21bc13644e38b5a125431d863f0c821e6c6c38971135a0f5c19c8d4909c60e547058e1884c31e6c4cf8da30f6e098464fc8bf14d109861a2863f0c820b9c061811d117e2a844b889ad07ae09846a447b79cbe125431d863f0c8216b43cd82e71b0e25c44d683d7067235242718397072a1cd44118d55109e06e434488e913c6320c58187b6985b00c401983348d6b07d4185467f85ce0e5c61642618e6a09844f1887f160637d470a830b03ea050a130c79b0c5e0d14061811d117e25c44b989e7135a225c31d8a770a66190431f8ac704c21c9c173872d0e562a6c33f8397191e0db233fca9b135a0d14061811d158e2124474889712e216b41738d550d121ad433f8c8f06e51ad6437884905ce07d41368e3d1c7e0dcc45e81491056002435a411d811a02240438689023a185c474426185ce0a341ca81f715de380c2ea8e3d02760982647c25d0e2913760dc88510a122b9a24acd8713c900766aa8daa800b0d9c00e8993000a28dc50584dd144e125464f8c8f1c25327e26e8d9d144d1256002801d06ce264c51b84dd144e282c64f8495191f24d46418c8e9c870e6c148836c9bd70f6c1ec8ac6991f323c6f58a2907ae0bb419f8b0a9bd7161c5c88787066e0f5c6ad821f0dda28ba647ca251af627ca24ac005003a0d9c4c98a3709ba289c64f852d145a12544cf85dd0c5e18ec6478a28892b13745138a2d092a24a4641899f0c5e18ec5148587163e1e1c07483371b6f0bb46db4495933e12546a44d9d9466352e6068770993f00146f542658f7a0f641ed87a50d0209941cd84c515d1305e2cf8e5489bb27044a68a2d0be6305c51586350a32384c49a89331272249445d88eb0f4a16dc2da8299097e0e741b58051105e22d42138705093e13743404c179416305c19f8d4b146628b42f989c1129a27cc5128d9d126a24cc49c89e3179a249447587a507360e746ff8a290c76145c64f4d9d945a352c51283d713e628cc5f58dff145112563d2839b073a12526a5cd5f182f28b43ba8a3307ae305c491892516b22fac514853305da164441d4c17945a282c3ba8a3307ae17cc4e08989129a1e941cd839d182e352c3de89351272278c64188eb0d061a04262881705da0cbc6ad810d042e38042a249c39386003c009801111c1352e5168a0b0eea28cc60b85f30f4a0e741cd83d7138226244a686410c7e0bb424a87bb126a278c641832f1ab603ac10b821b02851256516863f0c8227044c4894d0929249e493876c982f27cc2f987a5073a0e6c1eb89c1129a305c514863b0a2e2fac49a893913c62f344758c9f98c215b434184c90ffe214c0c781b8982f37fc51244958e6a2b1c3918ae6800b00740028c1714420ce451083991a9e32c4491889306ce264c1738e43150e0dbc0a081451a9629b449588eb114224a4641887f15220c446fa830903ea1dd45518c9f092a3654197449593da26d44bc8a0901923674418883514f61fd43ff851f092a16d2724c4ff0ea1390e51083391442352c5368d4f196224ac475892910fe2a441738367132637d43ba8aa3193e39bc50480c107a60f544f689b512f235543404c9f993e35726a5ce431521305e0028367003a264c6a58339182d37564928cb0912317cc4484c17800a00741b38993182e352e50b8a1507ae25f260bc00505ce00741cc83671326305c53e83d71a9621ec5b7889316b224b41b787bd0b5e32c26a5c3d71a96375453182e707320d9c4c983111bea0c240f981f5016e39244918b590f761ef46ee8b911ab9392653e89d912ca2684173839906ce264c65884cb0bba17bc40d8ca11aba29c43de851f126a24cc417889506de1aec0a286ed0ff61ab45444dd594fa0b9c1cc8367132617a46588929124621fc5ac83090f7a030c7248d5c982f00141b3801d13260f5c70d897d12c226744ea87751506305c43d8b6f16b224b473087bc982f25f44ea899d12c2386c60b82e707320c446fa81f51baa27f473187bd126a24cc4928895196239ac1b7836d0996145440f8e4b105e21d403587069bab16844be8dd49acf362c1328683104605b46b34e77818202e473b4e798a56156273bc63504ca1a045638ae70fee12ec29285b49ceb1dd45414c1785ce0e641eb897d12c226744ea8a610be632c4491889316b20db43dd87bd16860abc3208e4492fb178c31a8cb117fe1ef24a7c5f31962248c5ac8775182e1ef2006c49f116a01444be800c800b00145108339129d) (q (ReplayFast.packedGroup 6 0x205c423880306de383c5e948038bee178c4ea896115ce21444ce83db07b2200a6aacbcd0ae5344e04680890d09334e3cd8cb11a6a17dc2f1872512c227546cc4ccf8f360d641eb897d13f925de1cc879b05ce0d1406084e3126a24cc43f8bcd124a0c245a68cb1016e02e42ee85f70bc632844ce89d512ee394c2908e03105d249e6588ca70d011c16086801d09c624cc492879b0a5a16b41eb86b5867239aa26ec08d1aa9085e3768926803b0434002801d143e1f8c507401d821a001435a801d14d6296c4ba89e91362137449a87050672085a382c705140e1e6c6e18c7f86b22b4a629c0e91c49303628b85688e0b24d443f89e312ea27a44d882e7068a030c33f8c0c89bb138c31d8a790f360f5c3dd87270e5a2a5c25cc6f317c900763f1801d0f360b9c5268a510c6a14642ef84b9126a24cc41788bb0b6a124c3828a570df2098438c44b98bbe18d44c889c90f360b9c3de87b918b20f6c1ec8e050e663594563401d8972007449a8c8305ce29344fb84dd0c5e18ec52785330b2a15ec1eb80e917a70ce419744dd87ae0ce426e4ad38b522e3a26ec93510fe38546fa899113922554641879b05ce37041968a5504262cc426e8a4e954f109422b401d89c618bc320863f0c761e6c1738a4d12aa27244c889f7149e14cc2ca83d715a615ec39a833901d2208c563883b065e213c5ed888f1bea38544758e0b003912e61738345154e24d44f1887f0cfe2d3452689c91322030c18581f31c1a12e2568c1f319752a9e3cd83d70f7a2fac3dd862f0e5a293c52a8533129f164456846b58d6a253c52d86b5129e2a140868aa7140e16841ac878907ae0ce47134aa78c6a2f4c49a8c83068a1e6c17383d7065e370407480f3154d2f4e31a84e296970d1433f8df515cd253e0868005129e1f8c49a8c830f360b9c528863507ae0ce4197832d1b8203a41098a550c6a24d45e686f31696293c28f8cd30db9253e002810d0fc60f5c3cd87bd118318d452846b5821a0f5c35a88c1126a320c52d8bd3140e16841ac8339129d2f4e1738345065e0cb407480f3043e2a9e53c8b4b152d253e713878891831e6c5f58a790f7a18bc3dd872d18fd1ad61eb852d021a1e6c17380050fc6183435a87bb126a21fc4a782e70b3a0d146cd46b58c1a001408687e30a5a1e6c17383670e4e1ad4460893510fe253e4fb85a10672314a460c52d0c1a23043de8beb0c5e395c2e98c290aae1554267842b1a5e03640678aa702ba020403c8e2918551ad6002810d0fc6042c396835d1242295224ac59d1ca910e670985d2821b04346b08a1d06722a341cc879b05ce12541eb8a69129e17cc658892311262d641b7836d0f7610e43de449593ca26b44b88a8d143a0e643cd82e7092a2a0c6ac863512fa32c41ed83d91252248c495887f11422d644758b2d061237d40fa8e771acd10e61578438892b1e6c1eb8e1b0a7e1e6c1eb8bd2821b379c6b08a1d0672043218cc6c112361c62130c91b0d75043608682611ac229a449988bb126a278c3cd82e70632125454185190bbe233c2da84930e0a2a6c38c891b18d90c66130810d1ac228745348935063227944d68971042f18fc320887f1c2a37d464189e305ce0f5c196821704362b1c7058b0302850c6650e879b06322874534893510fe38541738ccf14d21ad450e418f831e0cba35aca050d8a1e6c49a887f1c2a37d44f289ad12e2320c17386b509ba29da35ac5330d69137649a8bcd1266145c2b48d85119e382c21284dc999f27944d68971126a21fc4f180c3181b0c2c0f98c670973152c2a385f118750436130893510fe1e6c173810d0c6a18ec25c8a1d15422a0c53b83d71b560d146ce44b99b42098449a88bf021a18ec31a887f05ce361c6af89f1142a284c2c48d9a821b09843cd84b91a96287408683199b822a52086c10d140a287449a8c8305ce0c6453b852b0d6a0ce450e46b59bf6250218cc319150518062f28e5e86331e6c49982e70a3e233c36289e512e224d45e68569084a0ce449a8bcd0a3e15a42b6893911d621fc6fa8319042a178457384dd90a222ac22b893911d624d45e6806d199d08563418681031e1372086ca83143a085454a82e70f3624d443f83450cfe37d4396810d0a561b9c08589e512e224e44758933117630042c28e550bba355c340821d1a263642086c6e713ca26b44b88937121624d45e6893314ee147c2b688cf01da03c435786ad021a1fd416888170a121d6a10aca1d126a0d145418c830f360b9c3628c0d042a37ec5a54215926a21fc1a28df50cfe26b44b88bcd10ce24cc1738a770a3e15b4467856901da03c4212810d00de0b446d281f5042a08f2086c345021627944d68971127223ac49a887f1aae35542f08687102e043435a87f489872abc50c44b99b5214b43068e610972305c5024319927223ac49a887f05ce0e5c4378319061112e61308e610a7e16b450e834514b224d443f8df50cfe042c296860d118224e44758933112a130c6fa89e513ce25c43cd82e70c021ec41c98b6d06de12e472544c3821627944b8806b036a130c6ab460193ca25c429f83d91aae132c3004e618c1a14b46c388bf182e27c2130c2611bcd397e0a085b69c7f0b9c5ed88bb061a03240048145093e16f270cc8bb0b7909863cd8261133d384e0d485d89c0710942b44d2f82f20294014426184c2) (ReplayFast.packedGroup 6 0x124a5c94b137e308248cc94b137e24626b3c08d01161d6a6b2c79b07b2355e39a87ba99a700ac48c431599a6024404a83150d5125ce295855683f725cc0fd4d138c0e1ea2015c02b1c61334e04880950d4d31c601a80310add25ce6d380051b0e279c4b98918987b14ac72a4c3b8186151a4bbc597092b180c2968e5483f7361c52c400592ee125451b8a2d1416001431786350c7628ac514853303f52cc639a82d118792046392823f0e46205a11fc5f9073a1e920fdc79b0b2215e42278463145e1b9c39683d7187500160028c710f461fb424a8977146e28b4505879b138226244a683d70f7a24d44f1886719062f346008d5719a61c941768b31145e086410f86d30d9e344c6ad8335084a0cfc6498a2901ee03d422987fd0fee21744088ac703f60104168823e96630bb46b2833706b2344c19789f3042603cc5988a2899332f344f18c991c4935963798921144e17cc64986b9145210dc6304cd38f360f5c3de893519061b8c3738a2f19a60cdc1ac8d1313e6084c176832f0dba03cc2318a289aaf1c9c3968a2f0de612e436d86d91452084c2278d13124230345134d13866e356a669c6e7145e24845bd8c93144e27cc51485f30ea61ee4667c9351272278c5e688eb189e36547124c71892a001451a89770fc6289261ec90d0f7530ee3dd8935180230f24bbc4951466357c4bb4b5b843e356a4bbc4950eea28ca10cc6af04321b3a412c6ef04c21c5224ac001104a288419c8494925b329c34248db8e3a2a7a24aca211b0e2a8c46d8b6f125a32c42ee8a910be629b46a7852d0929236e5108d8715462a445ad8a6d0be632c449588eb12520b9c1cc8a211696385459681f313da26d44bc88db12ee278c706854291b728842f98cb1125238546fa839905ce24ac4758c831696236a5adcb5b144130b672e8cb096b7361c5518b2d03e61be45ad482580020014552882517a71f8c52e4baf9026206a4bec68103261a224bbc1f518763804284884f0d12064c0dc48db93da25e410a86830d0214243ff88530372064419748b581ea1fea41dc52b0b0a1552412c0011546361c51047b78a5a18342ab43d587aa2b1a086c1f30183112c36040018002001408680c1151e285c3cd83d70f6e20943dd872b15161c9c38a8ddd04c12096531839913b2259440cc2e7126a24cc43f8925112a32c41b7836d1c8617a42fd85fd0ffe207c4268875158a07cc18680bf0a820524417806b0e0f078438347b786721edc4bf853f07321e6c17388250b5a35742c3880312ee32c2401c2e70bba16bc650836f016e236a3dbc53f073227644b289a10f360b9c3de8935126621fc49288951962390c1b7836d0e461c740b585ff1036207c0288817028a16c44198875116a20bc0f0826d0fea01bc3568a890dda1aec0f98b2d068a38fa386c5fb0bfa200a157c3d907b61e6c6f58d990e3e385a060c7e314a50076563872b0f6d00063cd82e7003a1e8c1cc8001137a26140608a110be632c4494892313c6224c5ac83d712fa0dbc1b687bd17d62d0c3dd8199055e18bc5098ac710922854299813b142217542ed84d10c5a058c58181488183000400e810d07ae1e6c4be8a150a5a26144a489bd05ce03043de8beb16861eec317864114261cd4396858719722c7c4138a1908d203a442f876d015a234c0ea8227066a206435ac9251111030650a852d129226f41cc82e7126a24cc43f8925112a32c469a836f06da390c2ee85f70e3a04ec12e881b0ffe207c50d885b109a21d438a8c290bb213ec0608e6d029103060c6806b0cf209b465081d91cb5013e37186b880030074086800107ae1e6c4be839905ce030435a86410c7e18ec38685f3196224a4491892519062d643dd8c2d009e27544dc89d10a66165419c883a809f0b9c491889306da0abc1b7892910fe2144038881d158e21d4426804f0a3a38f40a481f51c751c363cd897d18e2298235ac3990f360b9c3de8935126624e443f8925112a23ac4288cb11a6a0dbc72186b50bee17cc40d8833158a07cc3864ac58df21aea060c79b12fa0e641738baf0f7a03042f98b4b023b2b1465840c1868a04743cd82e7018225f44ac89951cc52ebe1a2811d05ce03041cc8935126621fc492889510a22cb46fa8cb106de0db40fa85f71cd12d2e1a28bae906f2b14184411d939a17cc061811c8d6b27342f98d12800300741cc810d0f360b9c29f80010d6a18d432083d712fe20dc19c8e1b1cd624a4491887f11260c246dc836e906f18d43cd8345106e39aa4bfc52b0a5a357241bc79b05ce0d140608635073224a443f88511392264473146b58f360f5c4be87bd12662494528852d0d691c1629085688003043400e83990f461e6c17387050c6a00046ae852b0b0e20dc66789fd0f1225fc05b83d70672368c18448378c6a27544ce89610c7e1e6c17383450182398c6698deb125221fc05cc7231695000631d86410c6a0e643cd82e70a5a02e41eb83390002386c494892310fe320c4498309065e0dbc04d80f9106e383a4bbc925107521460108023061902e629686410c6a0e643cd82e7068a03041eb80011252248c43f889306122cb46fa836f06da02e40fa8149109a21cc5ac87bb0e6a1cac13648038e4a3662382c01d073204343cd82e70e0a25dc2718935126624e46418925112a23ac6588d350bee178c392896113aa))))) (q (q (q (ReplayFast.packedGroup 6 0x380a44dc0f70ad90e8e3ff889b074538161f587df0cc21f3a408c7951021380e06188189bfb0eec1934dfb87ce1f3a6f3c3a50711377639486ab1705370e15f82dc82eb1f5c3e5417182ea05c46274dc18b2615ea6dcc37b050536ae13f87149b5306bc0d4838c9b4f16343f38bde9b4b1a542a542af855e046262dc5170186316c62a4d7b919e232462a4d7781060fc26b0c3e70fba1f3a67ac82b1245317627c85d8980b0eec1d582fc97af068c0e749738b0625ca45ac21f0d5a22d41984bb981b60c8a5b2c45108a62b2a5a8c3c10786017a594c7ab0f520f041e18b2896631eac3d486bb03123012582c5191b8d2b9628b80c30d2a151a4cfc42908d9252e582888892930d5c52e48df87160a7c1c848938f2a2b04520488393b60044007890290d32b6c415832f065a1ab407580ef159920661cc85e910070c245b285448c9f0d3443445af834a040a0cec19d158d0ac619782b1066112562ab855903122ee2223c6fd008a1232147c6ab15c9098635b84d883f7111c41d41e18022004c01c41db8c8e1ce2088c5190b6d01a600281fb00060f5c03481110b462872088c8bf0b4a27c2034c79b00d2358450e81110f761c9c395872d1436286438a86ed04c104464a489bd07322062034c985129226f41cc879b05ce19f450881db143a044403489331aca1eec5a187270e561cb450d8a1903c224a4491887f11260db41b7819900e221d410b8b2d066e1e1c3f38a0e842f0764147826c83c326144a489bd0b5e28542968216822328444c28949137a0e643cd82e70f7a24d4499887f179a249444a8cb10e4a0db41b785dd02d61c8c2ff87ff103e206c2d88145106a217441781e103f21fec596830d084a02dc4a58ca1022215c450941db942226144a489bd07321e6c173867d03b61ef46b28b43092a24a4491887f11260db41b78199104e216c6af830703b20a3c0fc4495930a25244de85af092a28520edc39905ce24d4499887f124a2254658872506da0dbc391816b0ffe207c2ff883510ba16c441781e103f20c1c1868349129502e61868e4106e100760ed81f8800707ec002801d01720f5c2d18339000501a61cc879b05ce249444a8cb10e4a16bc1b7872302d617fa001c88310062cc41cc879b05ce01a44cf88031662000c43d864e800732c42fe879b0e4a17ec40f887507321c742f482e711262d646d2836d1aca000c136464f900632c42fe879b0e4a2cc42fd87ff11be0e642f4806905ce19f4184854116a2392c6bb864f06de00d40188897179a15ba5a8c79b19e901a63cd806d00d201bc3238e4690072cc4441880296631dbc1738c5c91071e6c44189dd168a1f9c4e4488b9b7e2cb2441c6e70e5a222c6b3480387321e6c173867d1106200c4cfc929124621fc641889316b22cb46fa836d06de35943dd81f503321cac136887500e200c4197480387321e6c6588b510c8a16bc4ca88031331220e3cd864716862ffc5a8485181860462386c7e71af502e62d180b88bdb008400f8bd7169a220c4a242af908a234205cc3990f360b9c1eb87bd126a24cc43f8925112a2144658872506da0dbc391871d02d60abc19c80b8855f1e6c030806300ca27243f38dc1168a37e205cc87f05ce0e6459681f502d62144641881f10ea09b41558d5a803b07ec002899f1b0e0074157870d01710abe6c382af13ca26b44b8839905ce19142d78a771252163c2c1887f140a2d2c53440b99b0e0abc4f289ad12e20e643cd82e70bda24a4491887f11262d646d2836f1aca2d0c534819901722b1a2f6cd87055e27944d6897107321e6c173867d19622d442fe85fb1b4a21ec5a58d77140a19342c78a76855f17b4157870d868a169450245ed8c8a369a157c9e5135a25c41cc82e70bda24a4491887f11262cb41848df503ea1c345348b4b1c2a28142c78a770c960aba386c5831662192c53b45ed93ca26b44b885ed0e1a192c6d3c58b14ed17b62cb8a68803b0ce41eb8d8713ca26b44b883990f360b9c6d386470c9216bc494892310fe224c5ac8b2d1bea0db46b287bb03ea00722d7c6490c8e0e643cd82e719621c942d785ed0bde0dbc5738899158e24ec6b24da79b0e27944d6897107320b9c5418da71252248c43f8da5061229a405b8da09b4f361c4f289ad12e20e643cd82e70cfa32c45a887230bfa369443d8d7719eb06640cd836f19ea225a6bbc3990f360b9c7238e4b1aee35926d2c3990f360b9c4498b5906de35945a181991c89368e38e8a9a966327944d68deb017327944b8859b0171267e0fd83990f360b9c002867d07ae1ef449a893310fe249444a8cb10e4a0db41b787230e3a0ce40b582e7073221443cd8b2d16fe07cc0fa89e515ce205c45b886d0d7609b4371806f0a162cc205cc0b914091c363868cb0929705140a080c883f700140fd899f1296287a6cdcb6b10a9252e50787e11295267e0fd8005133e366c52d87e11b4616346898d9d9b3a293a6d1c3390fc22d143cd8a550e5a0f5c6de4d9d8c8a29426cdc7e71b36168c6ce4da18a5a180c2ab482d905a193a4cfc1fb000a267c52d85a30fc21e6c6fe8782933f07ec0028d9b0fce1e6c4cf8935179a36742d385990b1a281c5358c6514f136761eb83391c4e1e0a6cdc7e71c66334a6cac7b918b21cb45494d918fce30862d18bdc923316643c341fb83f6283c0fd8a1f1232) (ReplayFast.packedGroup 6 0x270c1728c9313a631244e786f900aa3bf446286bb16de07cc1088c8b002a014c4dd408f812a279c62489cf13960d5c64989d30a2e024c37c808f04b607cc03b807500e600dc4e1831513b619ec1728ba10fc62dec4f589bb0be62d9a4dfc75d0f7119ee37e8093011e01d412c867b046d025603b807500e600dc63e89c2806f00dc4f38ecb137e1bf404a49bf806e279c7658b77012b0d044df40379d960cdc02b86f91926274c4e58b3513d63bf445e86bb1782081c01b8c49139e3b2c19b8c9313a6145c37c8095011e15a42278c729d970c544ed89cb1dfe312459a86f9069e273c4f58c9313a63bf428b88bd16b22f0478185691e0a113c36c87850e4e1f747654f059dfe272c1a78c9313a62cd44f586f91dfa22f45e08c49139e3c0c35c8517012a023c03b899f18e7123c2d48c729e073bfc37c89cb0d76081c1a78c9313a6015c01b4f0185da0cc277fc77513cd3bf635c8efd0896273a77ec31513b63bee2f98d1f18c1331600a820719893be62f985171da53bde05b854a9deb0be43b64ef38a561db2777cb6118c133be19e8308806f0c544ed807500e601dc317863113ae00dc6774433886612d2774c63b18b100a600a80288e73164c24842959da624ba048c0c306760c22029c05301ca024404780731dd23bbc09742938c7e1ce211ec295052608f2778c1ed046115962b28c5496eb084c5ba4eef8b2a04225abc53316ad3bb600a80e49da30f9c3e64bd98fb22f62681c2e50661332645d85b498f70eac3d84c7585ca340a61ec017005127be18a800493bf24d45e68e24806f14ec29c80368cf7024c047825b03ca09621e6c5370ed90c5618a89cf079a31244f343cd862a273c2cb83cd012202543508c7b00ee01cc7688c3d0cf51fe614184318ea21c521e6c315139e180c2184315862a31d404a809100ea01cc03b85170a32274c1e689d70b1e1944350431598ea169418a4753867a270a18ac9cb18f627bc63a8cc913d60254048808f00ea01cc03b83150fce279c4ef83cd0d423b4431789d70bd21d4c2a280b702720d543fc86eb137d1d4e3c788bd16b21ee43a987709dd717f43d24ee98122023c0298139026e028c0724c7b98f631d42d2831499a333442da4c75937631d45ea89e69dcf229c21d4ee58a863b8e3778d1e98eb31d42d183149dc31bb43c24edf87ee32460f5839098eb31d46484edd8a721db2275cbc116b213aa586c53b16193b6e10383269da724d44f18c6e99df17543b682f319dd33266648ed29db312cc2e94ed78a7a1db276ac42d0ed93b4e76987a89da302540488ed10d413b4e30384309da319444ef89d29d9f06d43414ecd82b60e3a765c92f13dd3b260ad85d895e3300464440af815e2bc2666c31d0d751efe1ee87350f7d0ade1ee873505a2086c15b4c6f9a3e150a5a4c1370272028c08449df9d92277c04a8091011e1bbc5a4848f0922273c22784370a2e31bc4648b610a8e1dd405b833706863332637c5170122023c2b780e918de1dd2764c55f0ee21b1404a808f00ee1b8c247899f09213b1e221871309fe10d2691c3b11a4515963b385649d8b005c0704ec385e60c84760c3ad075e017a75fc3ed0e861f4a75ec7a50e460e7440b4ebb86a20d4c0234eb990ee24e275bc52b0b0e1552293c5250a4d3ad61798bb89d671ea430e8eb187661eaa757c22d0db53ab61f587ce9d571f64754c74707d21f32753c4a90e3131762968c5d18513a964dd80110026003c46c4ea38a1217c40c94ea18152038a74fc18500513a763948a309d372ca4196832f043e03cc5004b2994e62d6c51e4705883a1c12015c02b16512d460158b5083c300ac0f04b9b80562e6a598c02b1661125601584949c3b00ac70e4bf180562fc260fc02b183d01ee015807a932f00ac4cb4079805601e201cc02b007101f6015807c807700ac01d49b3805626ca01ec02b007924c6015893099ab00ac66a461d80561872662c02b198930660158c1896db00ac5b64aef80562bba57fc02b15fd017e015805e9d3306240be838c9d1f1e6432287b8980b30147474d898b3e04c2602cc05006e187c48a802b0fc63622602c7b1180a245274bc4cf096936e614f8db885470a8c16f4e958dd608344694e93830e18942a9855109113a4614e82829d1300ac7444e8f91e200ac01d803d0ee22abc37186dd11a93a366f488d289c305f40af419d89c20672745c73b0dc13a26393872d126223520eec1dd044d064e31d8680822f15bc274856c81e303c42b68193022d3a1e2d18b44823b04745964dab8e7e36aa742c73b0f993a0e3228c589d03147c73fc6310ad139f632587389cf7147c73d4ceb8e6e33aa73dc6450ad939e63cc86450f7939de28f86310ad939be2f98c609cdb1f8c3c24e6b8b461232734c5170add398e2e98e618a021c4a72fc7410cd21f4a0e2c1c50d410bc6178851d119d39762f487930f49396e28c85e90a89395e2f98cb09ca3162473c485f90be089a725c27f0e35391e16583f69c8b09fc1f683909c831f846894e3f83ee394271dc7d71a2538ce3958cea96871bd43c4482d8f7a2d0c4164e318f3a1aac42a469581861a545714c698a322b8c3228c689c4f046461c83309c37168c3c14e1784621b820cdc3df065e066c3de4e158136051a709c60d1c1b14b42ad4e0b8c6a1e643de85b707a204ec1c54e038a32)) (q (ReplayFast.packedGroup 6 0x3d127e4c5d706f21ec21bbc6b70cd20be4041837717ce1bf411a81f1070a175c27d87ca9f8f385451a43778d6e19a41f382f901061b8c3e287f10eda145423f847308fa1bbc37e84490d42140c11a84b103e20ddc13a805f02fe0c9c5128a5b1f8a2a5454d8a1d05ca1e444e94fc59ac61dca7e1c8890ee2281463a8a769f8317cc5294fbf876a017a6c1c65703421a82434c86910560f746c14fbd843e30ba7ddc3e701293ee625587129e1f3b047874fb7834a02ac0844fb5952e17a453f4ed98a723b621eac3d307a90d2e106834b06513e260088f888acb232444485649f6714b462e8c2b0bb13ec663085430a3229ba7b3c05f07723d9a0ffc1ff1d8d3ebe13b87189f5b1cec3e94fab8eda0bd417b803c9f5308ac7c74fa78db21b8437882309f4b14dc08085809f471bc46074fa1886e2d8a7cfc20d0de21aea7cec20906513e6e06d8e509b1f1bc436d41418282363a7ccc71d14893e5e38e8a969f2b1c7451a4819818628e440c8a5a9f2711a401e4f91966a1b727c7c6f10db93e3638e8aa49f17124c2da4f89801e004c4774f878a0206bc16580109f0b2d443d94f8390b6206a7c0c4b305053dfe38e88ec9efb004c007801100353dee3f887ce9ef313c454b4f778e8613c216fc25904ae0a8416f4f75979e017a7b9c2a105b93dc67a58a789edf081c1924f6d8e8a1d1c0f04f6b841e1b027b4c355039604ca5f1cbe30d093d9e06b83229ecb17a42dd4f6385c20a9a1dcc3b9076e017a7afcf5f0ba93d862968c291ebf174c0a984ab00bd330e641882f0d5a330a65cc58719713d761d98d389eb71e7c3ce8a3e99bf1cdc66f89aa967f1f8459f4f598fc62e6a7abc2070d813d56023848884fb09f40084f538fb22e6a7a8c33d14513d3e3d883fd0f512fc63a387cc8a9b15341e083c317e115363b583270a9a1ec27a6c38f034e057a7a5c71d14e93d261d483a700bd3d1e37780929e8b1ec47a1c3b51e830ecc02f4f3f892e2ba275dc7ab076633525aac5ad12a62d5201bc0371d753b0e01b8ec29d6700dc759402b806e00aa5a8c03716a12e6e01b8b9a966300dc5984495806e12525f8c03717e1307e01b8c1e802300dc008400f806e003a009c0370025335601b8cd48c3b00dc30e4c19806e3062669c03719a5307601b8c1c96db00dc5b64aef806e2bba58ec0371639011e01b804695d700dc575405f806e017a79ec299074513861c78389034e13825d5c7d917551b7e01b8073001e004c008803d0dbd183e01b860f0c16017a09ec81b027a209a294c037002614a2646c0370cd219ac6464f3b8a6e040a760c0371d813ce60c483ca9e6f232c03b4f35806e0ed41d9837900be2bbc25585d69e6713ec798c5330bb62d5c2e98f2f82fa37e2796c0a302053cae36e86d91e530b241184615806e185430c805e9e4f182c2ec4f259e4614ec29c89110f1e23ba791cf23154a1e4c5434f238f1e1e6454242838e321c4c16282829e4300dc008800f0026227a78fc2c305053c7601b861116a21eaa78dc0370fc6306278cc3571a1904fe27b842f096902f600c84af0509028657387f7017a04fc0504b3b8dee2cea78bc2011a993c5617d82f911c13c4e3a387d29bf306946fc4f0d835e3c32788c6ef0db53c3e0a9838e9e1b069c2ea4f0b83961a9a70ac71d146106662dd85b503323852784c3eb07d2270a783c10100f13c160d580b49e0724cc6a44eff8e22176a77ec3d705da0cd2765c0fb00f1326664c86829d8f08ac12b4e9d8b1a15e2748c8cf12661f02721c2ed1445387626884b69c0f176c2e9817d02b9380e02c862c9bf302ac0ae4c13806e1f3c60987ca83c300dc00781e09bbb3a7451748919122298c2f48a7c9b7303f407281389b6b13bc2ed85d302fa135431644ef89de133406f4d75839e07440bf8045026935c6161871499fb19b4659c7410f9531ce3a187cc98b70b2c3a6494b92962c2a624c0370022004c0078910982706ac5754be1886e12325b2c04504b52cd61648073806e01ca587c7631ae9274e3738ddc800708e400148198a322062034c7b500d1000617f80008e970b944e94749806e05e402f46278e92020c3a546238c46016c31342159b160852001c7b5000527be01a8b6490330b9c40c406985fe01a24f5c7951c8500063da800093cf1e5c6da44a189423b1a4edc2e71c05274e19d8c5a939f022465949cb92d237e211fc795047d18063d08600938f1404587419d811a06720edc79903b526ee3cd8cfc8e0f0a4438347ad858235c20f7c1ef1b7119ee0f38e908b5f02ac2d744f18e3a2a4a1fdc48d09e2124218ac0370022003c00988d4812b00dc008800f00262452049cc1300ed023e01b8745163a01d436e4077806e003c0098011126101d601b8be080e7004470e405794d62a944b38a7880a70844360403780ee01d403980371386014c02b833b1375015e0298337012a2dec4f3405380ee01d40398037138602544f38c49139e1be44e5831513b6014c1ac89bb05ca030c02b89eb0be61aec35c81f3086e381c645405780ee01d40398037138602544f389cb00a60b941ac89bb011e31244e786f900ae1f8c02a89c701260e4c1fd867b0f9e1e0c317859118b6274a33dc03713dd024e04a89e713961f8c02b87ac80ab0eac3d74053811e02544f386f91396014c73689ea80a701dc03a8073006e) (q (ReplayFast.packedGroup 6 0x11fc2398fee851710fc1454b4b944228dc5a58a089f33182402f428b88960a2a3e3d06b1f310a2e14582870d6e1b8c23f8ac509061bbc37e87c70dc640d461dc5bf07a21db417a82f71fc12f5e17a82f713651f1e0d785bf0bba0f4421b86650caa1f1c3b68fdd0c26417c3d5802b17ae0e4c7e180ad014e0d7c512812f18753f0e1e8810906be28947fc8c3b98763f0c5ed875f201a41a2836c07b209541ae6588e149b4b291c51983991b4941a65348a47153629dc54a8a330a2e318435582e71b3536965348a47143a281451980c3068a0b9c6d25067830e0624193428b88960a2a832ca450e3a2922831ca3d01e627d2830c3b906951e7e16587ca85171adc14384d70dc611fc562848308e61bbc37e879f1fba2bbc303906118322db42018401054e40d419082c305ea0a2a830c7ef005641767e28a5887ff0ffc20086a6a01707c403d4c97947629b40348a268f3f135c56285dd086e3fbc82e8aef0c0e184c82f879f016e2ac45348a9b143a2a542a58c9720411e7e80585151562291c54d8a1d152a1e7c82d505f8fb23062805d05307a210dc0e783f101060b0c15e8c2b054e176c1c98b51027637e4512813105ca402c61d875f06de22547e1505d958a3f72785c7df1e15416e17689d2955709dc5558010a0b30e6451250579ac6296282aca9715421ba450f4b5b99061dcc5238a1d16b62a52829c081034e30ac2ed50518bb605f40d3815ca09f1d4438a900987021db21bccec1064d0a1e1bc9007050e1b8c80489c70df206bc00780132055412e00790338ee214a2804c379200e0a1c3718ed90df23f248158af38a762bcc0074fc9834e01e429d85d487e73b6435b86e3158a40aa1bcc2870d6e40241f9903306f21ea43d883b3076a0eac02f84cf1f921f1c1fb437987e60de429690471f650de637c8378a08f0e0c3b64fe191de23b44698c8111a93d3e7bf8c4886f30a1c35b83f3206640243718f4f208e412c8229025205614e400984430bb20e141bc815307063f8402f82a705b641367f38ffea0972c3482485392055412658690250ba5411e3718f4f20120fda7a7c3e71e9d40ce04182c3057a1de46158ec90bb201ec1bc8153088640ca822c00f09f23b2629d8ec89e9f0fb47a790418ee232327a7c3ed20122c34812901d01290fce1f98f4f2081410e55190230ee5311e17b8c46a0831be481d503f8f4a17cc6885015a02a28a281eca451fd2290c4e98a0ca02b288c5188a2714164054517503b8dc63f7281cc8db154940de3a7807697032e0451b50358ee2409e5238aa300d228ca594cb2914250fce81383f2a0670a9c02f503194922a940348a34859f0b3c4a250278df2409a817c5390a763dfc4885027a04e40243348c2b050e1b8c816876d0bb202c41f8843f00f540b629c853b20571dc44785009810230ac8045029800a292a813c287204e14e429d877900f20fc2813c5d50ba6069c6bb8c2aa04b30ac215807ca0470cf451b4e178dea385a810c21f051d407e5548a58a03b19a42e9901b8a7214ec03e5019a0321e6c3cb8a44a033292c3cf8a9ea02f37e40bd87b0a007029480149b7936e29243cf8a9ca02b0bb4807c51713a53f9605585af200604e23bcc5390a7601ea1e5c05b00ba0f2a143c44b050e1de435b8d831fc600440ac81af0bae30ac14087150dde1d427f1c2f9058e3f3613d81f09b070fb41f78010990333ac6408cf68f231e447f24779850e11f4239848308fe10dc37186b70dde1bf422486f91f9a30ac80380111b0606bc8038011034e06840d583d10afe175428a876b201e1d4438a827700be0fcc7f58fe32026404449a89e30ef200147f38a468ef30ee4190818b066e02dc3bc854714d1404e4c9879b149140463de87bb0e5a3f62807c76b0a2a401c00881a103560f441f5823503e209dc388805f0f961fc43d88b5107260614512813118773f0c5b08bdb201a29a461d8a04a01b0b946b1830914aa403406186e91421403637489f0a017291c45f89f4a00f0b2c6b84fcda00e402c0d78f87002201d438982c303e21dac2ec817b0f623f32805c5d7029a004403a82c303e21dac2e94fe59fca2a92803d007201306bc0d385d6a00f0054008807502ba0b0c2ec876b03e14016040808307f1400e0bc815c9ff70014524480785ce201a1bbc1ed0ed90a1e1bb808301021b8c35b828709622b1437e8ffb07f1400638e8a569fff2a6c7fec71d15413fee7e68b4f07e13fe609a813702fe03927fac6ab0d9d3f367e68ff49fef299c3558a649feb2a847f9cde9143d3fc638e8a8a9fdf14cc2bc428786ee020c040828707f13fb638e851714e93fae5b687b09fd328f428b8a3a850f1adc1bb8083010200543348fe90ba605743b5805908e611f437786fd0a061d041438fd69fd319a42eb4fe79abe1dca7f2c78f0f2e2a725dcc34d1771396672c8a9a9fc71dc45514fe18106020419380e10c9e0fda7efcaa514f218ec5474fd9951218ec53943778df20dda66fc79719bd3f5e11a81f09f973f6453d47918f1e1e4454f437786ee1b8c7e584f90ca6231c7e78fdc9f970ddc3718fcb08e611f43778fd709623f767e68fdb8ee22a827ecca911cde29b27ebc8c70c4e140a7eac1f10dfa08d27e9ca770c762a327e8c2db054d3f3e3d887a907561fba7e6c7711b450dde3348fcb0df20dda7e5cfc90946) (ReplayFast.packedGroup 6 0x1dc45508a6914ee31844f1892920d2419c17a82f711e1421e14386e30ee2195452c87df0f9d40d68008a5a87e71f9452c41bd87e606f481a87b0a0f71e6c837ce2f0f7140d637e844916a22db452e8a39201701a45124ded81e636da67bcded19ed3f4e54e8a75151639bc5334e6394ae1cdc52a41bd837a0fcc7314fc39a9228e2731c6e30dde1bf47148c451903291c1eb8c809c532a8c6f48a209a8329140348a30815702ac01c4b7d8e3a296a555c53316f9256e5248a410be628ea241cfd3154509f64ad8a6c838b41d43dc41bd8dde427c1f986b7050e1bf4224909d038a1fa40de827d09061fe62588e6289070a1c35b83f3213e1bf484e81c50fd211240de827d08e611fc37184830cf21db42be851301fa00e417a903484e709cc374c2d7054d120e37e848308fe0fcc14385d51f863edc801876d016233b402c8d41210e1fe41b1898300f509f63b5853b0dd209f404184b11cc22aac389871920f6175c16e9088837b020403f906f0ea2250c20a81bd0346017c2ea8e290dd1071637e83f30dc607143b6900b05ee40d2805d03505ea40aa0e2d09d08fa11fc0e286fd07e61adc3b5853b0dd209f425886532116175a374c53b0dd109f613e900a9cc312c4730509fa13a0fcc37186fd08920ee481a509d8dc6426284dc2f71229402e38a8b3520161d420e2c657038942663b88a58a10b29348428a5aa12f17542ec866918553f5e1b6819702910fce1f987b120be3f5a848ca7318aa280282eca7518aa280a7ebc6e30dfa11245a8905c9ca7280c50089d313e136963568e5287e70a1c1f9866b21223eb46d2876b0a761f4c7eb8078a12b0dc41b782ad04d93f5e03f86b70dfa11247eb871104ee175c0a6805ea0a31e548285093947a420c6584da587e619ac2ea8157029a06940cf900d089610dc37180e508fe120c23e86fd02621a846d28fdaa12319ac03f80810fa61bbc3a643f388960fca847c00f02a2415c02f508d969a25326a0c17b1a8142260bb841487e71adc14383f30caa422429d87cf0fa61f7c820908b0bae13ec04a508b82ba05dc23f847d0d4142261f986550baa11fc23e86a102ee33b43b643f3850e1b8c1f9853b2076397c8198743209a1de2820c76b1a9a1de21f9d03b15ae112437e848308fe10dc371876d20821fc41f987c3209a41b4053800f05ee02b482b805f1fb6421c6d2cfe71b49421e0e38130a103362c4ec43f38eda2b5c14385d50fa602c43a183f2a0830a1c37187cd21021d0c820508594a639bc527508394e217cc52f508195ae0a1c3e88743001e0fce00883f2a0db19a48364ca580ee3294498507f81ea27ba051c0a3007141f62f98a88a0f7057413e85010bad41e638982c50e3141de49984e2a0eb1cb4839c4e314851fe600887f8a0e3413403d4d8994f229ac51a8bb7140d07f60fe81f0839f362409a8355039d41be03f8751209541ae03f8750a0af1d0c1398714a0ab13ec6155053800a28e2828c39906e1413e2be80a31365413613e8714a09705340ab904b00bd411e2e990470bb1412e71480789b4b2a3453485f31b49390e1728e42a08f06a48014c9b96b2326a804c3d714913fbe396872b15253ac61a78322850f0a1c35b8ac4850f10fc1434c3ba08e176a5efc2790e311fae0d790528f9316bc2bf428788960a1a1bcc2fb05f224521b2c6690e822d7a170c6651fdd0a2e1798378850f0a1c23f828b09ae1b8c35b847308fa1bbc37e82e10f92182402f836507ff401c13c87150e3212c43a8436587a20d947f38c8086cb181c1798ec11d8630ec19383ff0fd62f7c1b247c98f923ac43b5853b0b8e17142df9009200e231c389807d0ea140263138fdd0a062bbc1d987ab071e1fbc16183e520653ac67589007175a4024258902d8e320e142ed5009a00e413a802c1ab03c13ac68268aef07661eac3f78403200a1db2640caa3153628746408a948f93135c17990671d8618b401584010fdd0fe67588aee85c30a1c37e86b70516135c37183ed07ce0b841fc87c90c12017c13c90050e3217143b647c987da0f9c17087c9209640242e288c72059412e5778f3504f20a9a804c3ef07da18b40a985db0962412a802c38106ea0a9a5efc12b0d4d0fe61f683e705c20fe429d8fdd15de1dc41d982a704ea23c21fcc3ed07ce0b847ee8aef0766402415343298cca3f0a145c2870516401c1fc86f906510fe67f089c7035e004a194c3290516401c14383f90b8a1c4c37790050ea12eb62e087130a021d421fcc3290516401c37186fd07f2403481a432985161adc14387c9158a0ca246ac7dd17bd1f262e087c90e250ca614586b7050e135c2ee84370dc63f8446a86090c06181c02f847f090611f437786fd065214ec2e2871904ee40aa194c05f200e0ca45d681ab03420fac1af813720ae414482a5069948e32c451950519fce36925d6d00717590ca680683f11e160ee41ff832106520bdc07048d5850e0a2c7f0844b11a92eb6555876d05fa33b45d6800e9fc314e47f048d58516401c35b828709ae1b8c37786fd11aa414429d85c50e261d0482e83eb1e1234742945051a00e135c82e83eb20be18b40be85db0962003c4e18c7d0a51235646a876b0b8a419c38987190c5a017c3e2829f0f5523563b6898305ee1ba646a88f111a60d04374500d8eda260c17b80789fc3005c25990509f87)))) (q (q (ReplayFast.packedGroup 6 0xd943608f150dc63a341028aef0f523f3c3f28fc49d1b1b0478a891b0c4e084415287b10f563b3430387ef1d1a328e48d8211054a3b3429c845919460f941f180129f3302041fb4ecd85f63b3278acbf7041e2bba651c2110542246c2df815921b1172e1b286e320763c5462285ca8b9f14e487a45cb9946398485784ab0b9e12cc47882fb1f32172c760838a9f33401c0d785289e2b0be4463828121e612ac2588715040a017c3a88153200e42aa651cca30a7214ec4784ca3a1ea3e6447845cb9cc242bc25985cf0b96170425590ab19463c527ccc2fb02b61a9458685db07fe401c25584b100be3e6400750f5896610d438984ff215d43ce463828103e212c438a82c90ea143c6307855aa1d7116c21a50a98a7240ce2ea85d302a6129c02f46a582b62c3446f838b0bb6183c77f818909a218b2242ceff0909116622c807c890b1a9424286a2a01f1b042dfc91b0b7e08427fac34d1ecd3e660d58f988a53003c2944fdd8a7214ec03c4f99830e02d27b1ce990c59120680384809dff18147cc4ebf873e1e92701c05d1c051ba65e3838f05860a1235bc76d0d8214e410388f0879f0a941e745bf854a0e3223ec539002605642ed43658dde06f2143c3d714b907f65098a7314ea087c7fa41bd83fa10fc0de41fd8df21ba435b81fd050e0d94577905f07661bf423e8f6317bd11f614381fd06ca2bbc2e385bf2152172423e45c78ed6171c46f447d8dd210fc2df82870bb6056c3b682f90fa601f403d874c86cb1ba422585bf03fa135c14386e308e611f421f8fdd06ca3afc316815303123a641c587d30ed63bfa75fcebf0c12017c5ef85c921d6237c17d90328dd31be43744fdb94c6285c8078a8a8dd31adc2df81fd09ae0a1c7ed8aef0c26181c1d987ab0fde1ba4239847d087e40ac31390f3087e1b8c62690f09fb716fc0fe84d7050e1b8c7ed805f02a6062474c838b0ed60be417d85db204a12cc258827f206701e48194fdb8b7e07f4143847308fa10fc81586271fb643ce28185c50b9242a27edc28703fa10fc81580590d6e16fc26b86e3189a3f6c80086e921e340cc0ac90eb00f143be10f8a10a1c30a2c179829d21c140ae5ef82790b9212c487588df20560e32876c03d007215fa854c5db21d6237c17d9024853f0a7c38c45bf8df216fa824cf49071920fe41f8c60962f0ecc58b45bf887e07f40de90a90b7e1b8c3b682fb05f24122875c2f904ea0e42874c6630cce004a873c5010e9d43963298657002542de85b8a8aa1c70e2415c84108dd33d24374805e985f30bc4fc4e639cc61ee27a0c7b108823d02870cec10711437e62c8a568dd309c437441fd887e07f286eca4f149a436e63289f6a1b3004c11982cca1af23a434150d58682283a869c53908721fe4868d0790025243648687b8a19717641bec37d0ed942b64d98996a0db0e1c38c41fd8df207f2693c2f91a4d07f637e81fc9947328c2e790ab0ff240ac1c8827904fe017c0c2904920da4112824c8f111c33474470502b85f60dec03d84309e2b42bc2e7838b05f63c5468e88f0994717641bfc37f0e3107f635b81fd19461bbc81590a9037a0a1c37187f9209242bc2e790cb21570be4856506d835a02d2824c66b215641b417c9048a15719ac17d815b1c8a4112824cc431a9a00420fecca3037a40ac7af8279161a0a1c35b904903fa0e2415382f905b624520fec5d3096217540ac8f5f04f21c5459a8b0d15ee0e9c0fe8914a09306f4651902b1ebe09e4586828720920e2417c90aaa093328c0de902b0ba612c42ea81591ebe09e438a8b350d6e2c3457b83a7218a2452651c1bd20563bd40de902b2092365c76488f12152238419e8ca2a19f05641c850cd85f61db2865c76d05f63f9c47850c989fa140437050c785f23f341178010a18b09d40f850c38eda430617c90baa0571be481550bf944242f617289d2a17701ec03e8079206d42e63b590b8a05706f42248f45037a0a1c371853b205642ec4638fdca17742ec6218fdca1771dac82a85d1215b0a041c84bb985e60e945dc50a9837a0a1c85484d71d821be45e3815b215942e600882291f9942de2f98a66a16b17341c850b382b2195c2eb50a98df242a27e6cfcd002142a60de828721523b2485650b1918e01f4857c71320f21d42856c6b705e61bf42248ec105160e245e3874904ea42ae74688f0a1530bcc2678ec10d6e0e245e3828b02b61d2413c8275204919d60418674a14f14b48238556a14b01a45178a0b13e6087c396833f21470f5c6438d48a14324d46418db69f6714b48238fb318560204801509f82421e1a65bd0790ff232da84cc2a515893d8e2e087d320aa1d0c3888f62837b1be40de507da0fa2992841d08314f141f683e8a969a6f0c9c190835301c10ca63b585d9087233b2139c7db1a6d06f637186b7037a11fc19484730dde1bf484c8771204e2a8c54a872d0c1a29a450e8a470c0e2bbc2ee843700560f043f78c81043e0f5c1768d4904e624d45d689e319060cd40748c610afe29da84cc3290dc6417c84c43298dde0ca25adc9930f490ca619481bd08fe135c2ee8c45152a2a8c3968a470d6e10dc371844b0dfa29a48138a5907720f5c6a4893513c62d6c19b8c61064229dc3b58bd6a10f264c8454329837a421c2258328a1171e94844d05914710ca626b85dd0d6e10dc371862d0652) (q (ReplayFast.packedGroup 6 0x43ae00b8102a13b0f5c51d504b8e8245da2d5c7cb0b561f3a822d16322653cbe19c8a328b573ccc62d4479988a11e454d85ab1ff92d7e2e98f2f0bb52b7e07986b7867e0cc22d5cc45229e09b2153c20b054d11e6622826d229e06f4622826d0dc62a8423c876b0a5a14cc29d8a690b5628748a187270e821d0c2948a5921d62a342f986b715bd16ae62284790a7214ec47881bd2089121660086d288f331140de826d08f23b6456b85d50ba612ac24287430a52055c0a69174890b09b423c85d30956175456b8ed9188a412a23cd09d188a2a840de8a4704da1b8c2ee85ab0e861bf450e847916be1f7c24286c1146607cc19c811c96bf291c55087410e8614a41f58a1d16be29a439385dd19ae403456fca77148e1e5454a89e5135a25c4519906905ce24a44f18c011c4231845818c4f04321ab439284c915bd11e63a18741037a11e25afc5dd0c1e1b040f982a50542083c519811d066e0d1420781c1140916ae84e81bd188a09b47dc915d0dfa2d7c8ac91790a52250c1f591330fbe36d43168cd70312060c0be846d081e06c42d58127025212228bcc3e90fa52d7e13687cb0fbe2d7a8bac8f122ea017a7d7caef0b8a3eba825d04b211e14a28bbc3e907d614a2710ce2114ed45d610286c0a2e71aac52a5171949a289464589f6a2df13ec25b516d9c1a2f0e5e187b0878b1ec436082a5078945ae53a8b0b140545a63d885d522cf0a940bd805ea2cb1f7c8005163810201fc3a64d77810235da875c7df1d591216360867b041e1c64255848495bb1c8c56e4f3389fe3cca7aac6ad087516ae2d58f5499af3b647018f8088f314cc87584790eda07840808cd70071306672a8c191851458614e8ae0a277424c5144b5f8a6644ec22f8db516bd450e0de914304d9423e826908f00f5450e8a187d2a27709b429987cb22761fc28afc7f10f95457630786c1053a1c5289dcd15227611e28add15514b545663a0846aa2af1f7c52d515587d20fac624515385b6103a89dc3e9227607828a8ca6b14f22b8c51a514fa0be29628a6c3ef00f2440629d9100a2970f9c89a51498d56295a8a3c4d10bb530be53290ef185d45164e183991e413f163ca8fc4a287401c8a0c7150cf61b0288fc523223d44fe5778bf6a27b42dc54e513b8cca06ac23c5139988601ea801c52d0baa400c2ad50d38966434a89bcb2d144944d61f683ef012940ae02c902aa2670fac33587d0923f14e448f4fc98cd63f2207ec0fd007144c628b8a4ea25f0854712497d8e621d544be8ac6a25b145c6d94d138fca344a277c4ef01be13d4389512b84f23b32894c2c103d608da6d9c79b1b6635f63cd8d7ca24f18443d451258fde1ea2253c4a3094e11b2891c0df0911448678e87a89a2f0a040f84bd79a2e2f5a88fc2230fe9431617c90c4a23b0be41c74e1f835e387a161c2c30715446e05b8c4e84e309c41c448838026220a88cc01501c1445e52b8d2b8f2e34aa4d1c9a30f3628e288ac08d01121a22889cf491dd544462968554a21f28c41cc8a449f0300647c0510d8a2a1752885c35503961062884c4ab118d3c1648b85f312051a9617d86a51e0a003a787cf0f09561c62787c2f31e1e017a883c2e5105d4416299815b05f61a9445883910cce09fc0075103918e349c2558f48a2030bec3524af195e224d27b0c60f1ec143ae25990ea9f7f3bac7ae8fbea1ff2d443d846c78d8e15a287ecec105e63bae1c5838902a63baa121c21f0485121602f81c909093bae13c805e9c532bbc7af4cf187423baa640c0e90afd15862fe81710f49108e27485610846115260cce0d0b3e34ba1dac4ab1fd509b60de826d19e23204714426d990209b487e8c190fca0ed437e9028a1fb320452e50fb81aa383287bd0fb21ed320613681bd076a32043608c4521fa0804105828315de12ac7f58a58a1fb291c52c8cd3000a0eec87b50fb854a081c5a890f989560a0a87bc20f21eb2bbc3d84c81876a1b8c62286fd190143c67b58aeea1b30d0c4f94fe78dc63f9a821c0810cae31da136c26d037a1b8c86c8cf1208543661368e289ecf17f42fd881684db311454a872d076a291c80981bd0dc60f5c6a48935126630044928895113a3d9c6788a47154227944b88fff146641a43928701100e3f14265816b04ba1c5438c881f096221d43a882a904d93d9e6228a950e5a1b8c1da8a471a9224d4600889d126e242c499892519060f5c55089e5135a25c48098c81143a01a452c821f0e4a28cc77e86cf1ab61b4c3568337067e28147b38a7708a603dc07a89ef0fee1fd416888b710223af43ad84cb0a153d9e0de85930d823d9c107820709620a0a7b3c5330b9e1b048578bd7041e12ac7b346cd8d5a1b3223cc58108f215ea822c2010d812aee5ed8abaa0770cf4513502b8a5a03748784abb95762cb2647c897126a0db464787ba9f8b0e64173836c916b1abc45a4e8d8732309a651c60f1851172e8228b0c895b14ec48a43f3870612b42ed43b586ca172c1f986c10b9e238457787b1076a017c2558ec92161238615283ff20561ec21fcc3f90f510fce37e88e10b960d943608f150c4e246c1f98fcf15de0a9410287ab1d9a1fbc65188f087e7181c1f987a891c3172c1b286c11e2a1b8c746820104162bbc3d48fcf0f620ed402f8fc511c240ce17d853b0ed93f1629c9033094e1a441304e8d8b96) (ReplayFast.packedGroup 6 0x27d4522863b1a623ba2806ca43148228f47f4900ca13b42741e58aef08f242de10786baa13b30d484d83cb15de1f843f1847921391ade22f86b6a13b28e46a18004a1370f2c3d483cb08f2426a61ac3cb08f21f5461a909b8c222cc2848d127166134ce6998a5e9857223436946b798562d7a1e5c3cb0a6611e42c8857b0af2116c3b686bb015a07a487646b59812083412d825705b208da1e5c47907961ad435b90758fce2e2a35bc4790d6a0f2c1a791990d6e2a5c53c8aa51fbe460c80987b9126a2f34535851718aa2dec50346b788f20f2c35a834f2332302435b8a73210629ec812c72d133227444ae8a3d184e35241cd839d126a300438e8a750e462ddc35d881b1426083c3738c8904323e04356801b012e1fea35bc47907961ad41a79199187e1adc5bd903c987f0d3c8cc8a6d204a297a291c523187d416639285f30c76220411f912ea07b145c4c9903d148629044fa863b0e5a34c43dc503d8a2e40f45448fd921222cf4603503d93261cb46a482ed126a2f346418517105e30744ff83d701e615bc3648334a04b28ec5328959139a298c84e8c070c760bb449a893319062f34492881116f626544ac89f91aa603cc62a8451223e0cd235bc47907961ad41a7919913262a645258a9104fa29b435b8b7b14111ade17689ed136a25e4079901511122ddc510821f0d6d40562f98b61124a233c62788110d5a1abc05d87f49ff70b9c28b8cb11da624a4808892f1cfa278c4178965134227646f58b030d5a1abc3fb4403880609627e5d07d10122802676c71d216d20264048cb095e727fc6768a028d6b0f2c57986b4998b168c78c4b29932629945368a27213a27e43968c75190a1eea579c479136f1f9c70d494b81860cec4a546b59c860f2c35a8a49152e25d44d889e914d62a3c53c8a350a2e26dc5528fdf23063fec8cb8c0713ce404c80483570d5e24d46c28a9d19062f342ee8c7500ae15a450380e901ee03d44f785a9008a094c1548ff903822bca4dbc7dd22f22e7c4db8a9d13a6287a35ac4790d6a2ca451d8a41147a30745254b298d6a2ca45399083145229ec3968e8c96531ad423c8b2914ca2a2460e8a9896531ad44c984790b5a2b945948517183a25944ec8a2d185f1cb41eb87bb1266225449a8399184e17f42fd9024983b145c2f9863b1da641d44974b29932616b44ac89cd14c6289c84e8399180e1cb48c68935126617742fc8925112a20444dd884710da04ec886919e95cb2a445368a370be632c449489e31a3e3f2a35ace43079611e43ee87cf0f961e145cf8c1d07a20fa41f5833706b21ad43a08cc48d6b0d6402383370e4e390c4db874d202a13d4245843715ca1ad41cc903c95cb29cc50986e716511ad61ac83370d6a145c5728e528d6b298c61786b5207d40365228ced8c76279a615cc2b0d7133168a280131e123df4008800f1d4a3c1434a891687970f2c52d48b78b4e33121e5ca3908f20f2c8068ced132619f452a8a4d12aa27244c88a4f14ba38bc28b82ed1a9224d449b8c83180220bc48586ad0d5e2ddc50786e7043e3bf436980f701ea114c4f787f71da60b4445b85fb0a161d6a187c0c313c621fc5db8dd7061d40368068a39132616b482c8a55149a25544e48a4f14ba38bc28b83d71a92468c61350258e4a4682806c3cb19db11e43ed8e1a998b0d6c3c643cb94b60f2c52a4bed8a2e278c5e68c01105e313c2b786ad0d5e026458a87f70da61cc4563496ba0f21fae33d8718879728e423c896b079616a41a98788879711e41e5896b149a294c5f686b90d7610fc10384ad13061faa5f6c9f7149e145c52b8a5d0d5618ec61b496b87962fb44c98a4112b628f452590870c7625ac4914bed879611e45268a53132617cc8c787630d7210dc57c43cb947211e452683cb16a633b4662803717d92be657c908a9e73460417e4ced9846037c27a8914998b123c248899f09fe24566bb87d28797293480685a90efe2fb41e5876b0a7614e466289148797260c1e587eb99ae426c3b643cb930611e43f58f3907960bdc676817d204a174a79cc5d50bb6380c268862d1e72061c19182f7204b409435c47eba2c61f4c3f586b8a34b060c0d84bed8f2a11e435c843714a6293c2f98e6f17da422a8a4d149105d46060f486ba9f833f04845513786b62dea806c4790f0a1f3c3e5897b23020b2c1f881a7226e469c66b900ca26f0cdc1ae91a50f2a17542ee908b0d7624a40f9887f226d469e29d8539181201e28d2c53b0a72303c03c4dbb8fce169c6dd51a3926a24cc39187250bfa22548d0c7ff103e213443a919f99060bb44dd882f06da383c38382251df946762278505090d466e19d89f6a3331f743c25197954a29e47ef912ca32b364c3dc51679afa24ca1e5d19306460c941e59166a32702940bc80e0a3230d6c3c4518f94ba404c51282e714b6422c4949131105d46365358a3b184e29b278ec7d51e3a30d28c5c005148546266cd8542a30f3c6c52a51858fc2448223cc6f908f12ca60fe888d165142967218a23214a28da8c1c72d154941ae040906aa2a3454450351818f9e1f2c6bb8c5aa24700f403e9122a2ff3fbc3948a9ea2fb14b430185990aa945ee7b5805e8b9f1b042e7820f040e0a0c258917b0ef2332c03d517b8ea245028bcc7dd0f9e1f2c3a09154a2eb058c02f514390ae2152899c1e50075))) (q (ReplayFast.packedGroup 6 0x11244cf843f03e6082c100848f061a017c01380b702a2062a187c6ff0b461e342068337149e296c1cc830f13ed1f0605c84170caa18bc3e08a5511322994539851714860e6454c879b05ce20ac4918d7d126627744b489a51b662d6c67887250f7a132c3998d988f8302e420b86550c5e1f045258a391e36404c7f4872d0f72441c49a47c1882e390417380b9082e195431782ff127e25445728a79154a145c3cd88cf1266460c80487c095cb0bfc32a862f127e254437c87e71b762b941ab85a30f192b963ca839905ce0bfc034827d17622d2a4a8ca6b14be325c37d8dbb165124fe5268a4f0a2e403220bc0b9082e25448c3895114e6299452182ff152e295449f918b22463f2a49fca9714ca29cc3ee893f1f9525463b2875d0c5e3c8457c8f1b15ca263451e895114762904525895b1b0a32f2572cf210eba18bc5728a7b14f21cb4656909295cb1d747908af905fe001461686af0d5a1d94317912305fe001437d8ae5152240f45474ae585fe001437d8ae512ea26c45529183140e1ee449a8d8513c62f342f88d8912ce10ec0768d7e95cb0bfc57285f30e5a3fea616cc2d14bd2be651c8f210cea1aac17f899b000a2be453a86fb1fef1aec33d871495f33c8417f800515f2448c17f800514ba1bec80b4af9949a18bc57c4f218d5619a433590650fba43c47908f1b1fed3c865228b071e4143c653a8b071ef93fde3ee8ff70d5643c41f487cd0e862a7489e880912f6280a878c00f002600446248f05101225ec7524ff79fee2c1c6f550658cd619a483287d50d56025452b8743200e1f32832ca4d0c5e28e45278af994b6294c3b1875d05fe17cc8458af9124e24a40128d8d93c62f345878568882f105c52a8a7314ca290c544913111333c6c54b4417817218bc17f8899082e363451e8a7b0f361cb43dc8933124a44ec78d8a789b1b18bc6c6906521e245161ac8b7aa1e327d478d895b15f941966c684170c5e3c6c28b9065226243c45485065a306465a6c6c41705fe325c616d1231e360bfc5948a6a882f19ac33484171e421f741f487cd0e863c6c83244178cd219ac8a2841706b216a467d4b0787d231ca20bc66b0cd218bc78d82e70fba2c1c5388a7921063df44fd839907d2030c6588c2d0f9a24a40d982bf10fe363420b4b078fba145c5838c4922aa281c3e68743186e2a72583c51705ce1e5446788c922622c1a8a2c7dd1bd60fa43e687431e3621e289ccae3141144c628b90949cfb31545044deb801e004c6f548999472293444c8e7ca01b403452e51238b52011437f84f30cf206b40d18252a01b459c83d4e7d94ba1cb48064899913239f452d87d512f539f605c8899149a18bc52d8a4f0faa27dc5e4c74b17922bf26f5c011122d34c63948a669a27005c00c82fc913328e45269131212a294a148c52108a223da05cc3cb152a448c69880b9148e16b43558cd315422a6c3ae8a7714d2145c4f28971052230bc55140b99a62448c68983cb1a62448c52382e714ee29a428b8a9515421e544158769105e248c43d88991ffe0a4405c8aa2991f0b6c1058b6485231f7c8ac91770f9d02e649a8a4707321e5417389ad13ca25c417f85ad20d233c473e8c8f0bf636646f583db052e0a4442480b8a25b112402f5123879629a45238a9514ee11e417f91231a621a2482f86bb000a1ae4224820b15de3faa344ca8d135a25c455085f307321abc356875d0a2e1e94494892b13c623ac737912716061fd442788a30d12130421d5123879629a452391231a61449e06285f50a89448e5468a770a2e2a5488fd0951542417c551848321e31cb46d94ebd8e4a3af20e7c045039d252e172894aa18343c48b6502185f643027b2c6e7204138f628c8f64968f2d1c30e87a89b171cec3ed87cb0cbe1f340d7900700ed09966c58264814338f40504c8f8f36323a75ec7951d791a960ad86a4839f167c0e74b0f806a2c3a888c02722452f462298bd0a1c70f8c87146e985e61ba27f2c1a51fc9000e17f800284431abc1104459a0361162870c05d21c13ece2a98fb29f9b0be47e64f658f263d92798c0191e55317e2ef8c5e9ba719947984c1f983e374a5ebc76b17ad44363a19138a13b1b148bf505185ce41427f0cfe11db1201e3ca88069e4f14b4793509b8c1a44427b7c2f51edd02f604180bca0271ed48094e9788563a5a84ac2e70be61e5467a8cb096cb0d545b246898a2e2b2434086890c7a06e2264c4c9087534c61e58a5884431cc411086ce95e72aa43ba46b7813642521e5c3cb0d6e11e471c83cb1c822bcc29985910af62b1467380ad186b07a417e4af38d6e0f2c23c8e391a6230d41e58f1b08f22bcc80bcf1b147238bc35c84371e3629346a48935149e278c5e6910d176e27da579caf320a540365298a4f0c7644b271cd0f70d7534c661a83cb17f73c6c52e4af386b62fea35bc47915e634c429985950af61adc2bc4d3195e62e9c1e5909b0fc21f8c61a8e4314ba403484d83cb0fc6295484d83cb0fc6293c84d83cb0fc630d452e8fef1a9224d47218a4d2032145c8a44af3a13a0f2c57985330baa405c71c4af38796426c3f08c3515e634c45254af38796426c3f18a4f186a0f2c84d87e120321f8c1438a5d202224d45e68a4d0a2e0bb488f8af31401447e079896714a52d4635e8b50a21b28b44f980f312cd34c65208a3d1fd2) (q (ReplayFast.packedGroup 6 0x4272264c76f0142132449a8a5311c2296c4978a5d20022fb65f6915922692fb63e08e5f133e0252470ca5313d629747748a57101f27ac37c86bb0d7210fc22488e11e8643d2366c8df05091326526876f0142278c6418bcd1802132436686e7141d1b36512913714a6145c4fb8ae30be6296c4f58a5d0c763152264ca531392255451285170992297431d89670ad2113c3668a0f04320b9419c80f7043e03d419683dd13dd1b3637c80e901e61b344fb44c9848a294c512899112aa27ac52d90850be62b8c58189f7226e283c10c87f51146091426446cd86b601142d48253088e123c6ba84490102037a228cc2301bd091622886cc8083203c40b804103ee09125d8c15307212e7633583ef0f9d06de0db868293d71f541fc49c787de267a3e0c7c105f6056c722499f82b242ac4a1c07f0cd620448a649138dfe4642408c4b308f91f063a1827f221a12cc38d46c78f721c9c621463980fe05642ea85db09a233fc701862d071e061c35285fb096e006414245fb89660a0403c45cf8b46244a1e3c4ed0fce0f2c32a85a30df20f1c6dd90a489db28e4512918514aa13b41e585cf149a293c32a8a5b050e18bc83d8933112a249449a8bcd19061d944f586af0d5a25544c889c90c7203d43fa87fb1d7a17ec2fe881a8c731d8c2b986c91df913b61e5862f0b9e29342768a4e8b9f0f2c32a8a5c83ab168c5a940b98f2a1e6c55240a1817207545348a77152a291c5198a8d0a2e0284551826d09061e6c2e786ab15361a2455085f30ace3b4c46486c70f71173e0ea80a11546291c2418a7714d213b628b82158f361f02050c5cf03aa02e45198a77148e417c54a84ed0d562a6c35786ad0eca2a845348517151a26b44f28971014218bc31e847916ee2874373821f042a159c44488c9066a15bc604897113ca291c1e989ef012e335c478456796c23bea10ac63d0c7217cc3ca856701ea2fb43fa8929102102864d689e512e202845de8a1c81431d944a186af0d5a17cc3ca821f133e23445e68cf311d205bc3928681042a1c8c283833501420f524cfc6af0d5a145c2b680f50fea228c408892913c6132473749438f2a145c4cf46918f9e412c3e544ed94d22a34523905f154217cc3ca8517152a26b44f2897105da233c41591891192239c47a88bd124610dc2a280b70f4a1c9411f872307261ae4573834b0dc62874276897d19111a2687b8e39037b06f436045cf83aa29621cdcaef0ba9075605c83cb0c5e1a4478d868903aa2a245328a73152e0e6c54c894316c239bc21b85cf09e1250e499907287373c6c1cd8a9683ab1a4405c8689069e075478d87630eba0f2c31786ab169619d45ce8a79154a2a744cd91830f721be449a8d3d179a271c1dc8679035e068c207894318aa448c5034b9d81721a440ea868916960f2c4cd86750d562e7453a87150cf62b125cecb9d17622a4437c8ba720792ec61e5899b0cea0d3c37c8c1d153e2ddc4a189c71a7a19e41dc81af0346103a57cced309c52b367ed8b0711051a260ea8f1b0ec60f2c5178a29144e28b451a86ab0be628c437c8ed30d1228dc6b9892e8d1319a433587dd1e1231cc4e141d5879618bc0ea8a6514e6290c28b8f1b152e1e541cd8a991486364c839439b8cd219ac3ee831507d23ddc3e641d595f20d3c78d8b4b03aa28f451d8a4916f6292c37c903c83ab3c6c5a583cb0c5e075453c8a6b151e25d44f48aa52306145c3cd87b917a224d45e68c0100ae31542b480f701ea281c2288acd22461b3c3738a1e83ab2d2c1e5899b1e3619d431787950d12274453d895d1332297c841872d184e0bb4271839b073a1c8c38e8935102e29d44178e01228207541b290248d132d2c1e5862f173a145c3ca86890e5a4652344c5170f2a2e9c3444b9d8df230fa344c68914112d6e4f1854496970d3c594c6f923312be61e5862f144628a45168af9146e1e6c39687b9126a24cc49c892511d63c6c5e689e3144e28d482c85f319312be61e586690cd61f7478489c30f9a1d0c5188f1b1f291a4652a8a390d221aac3b287630eba0f2c31780b915f2289459486f91c722a7c731914912692ca65268a4f14a6297452d86f918392be65128f1d079618bc52787650ec61d745268a5312aa26444e48a5b174e27dc4cfcc55202a2322348ca550d2228e244cc935179a259a348c99f01720f2c5268899144a1a4431786f91c72406452e906f126a3004572ca5713bb3d94507499f817228944a8c6f916ed1a4644c83cb0c5e1fb45128691127f0d4c5f949138df21e3244cc8990faa244a493c3511739244e8908a2491330f2c3178a5b144a293c5d385170f2a1a244fb47c19b26138a348ca5b0f2a27dc52785170d130bb46bd441785921f3205cc5ad01720c3c5348a7712e2279454a8a470a2e1a2432a8aa30f36105c6698c2f15411a261878a47152a29dc53480b90d221aac54d84170f8219d43448e61215e2eb41da47c1951a145c52389710c5e0bfc82f8aa10be641a44938d8d12511a461878a8d148e29a453b8517152a447c20bca59061f02e431784170caa1f043ae8765061e28f45218a4b14721f9c39687b9126a320c2d186f9078e36ec3c68a0d13ea0cdc7de430f9b220c3a1e3c35712250c3e720862f0caa293417f83c70eca194c2d18a5d20f601a449a86ff10fe0c3c349868d0d22296c1cc86b90d76) (ReplayFast.packedGroup 6 0x15ec229845f11dd1efe374803c8ebb29743df801b0eba0f2c31789a3126a30048298a550b221be44c5499b891e123426980de93171e0c3f68e3915c925e60c287b08f7f1d7400d859116ba240c52e86ff079618bc649833713461aec0f98e430f7e24d24b4c35b17f9240e2ca891291f70a141c648ef8b5e23662ed8e1d0ba9224e10586c2906f030c71340e7830a039a405d11714a91efe43f91708ebb006c2c8801b0a661db417c82fb13661be468d47499a862bba374c4290d71114e29985790af610bc2d785da88630a94240441b8b2206f637f8782808330b45ef401b8ede02840de804100360f9c68c8a79187e3d2a00dc041037a1dbc050801b1e3629e47a58c25142629ec78d8a790f1e1d8487e8cb707a227ec19f8cb4803701040de876f0142006c5144403990e1eea180c8370f490b4e6cd8ac880373c6c53c8f4b14f63c6c53c878f0ec2006c889830107a2284c19c8cb480370be417d82d300350c063b091130f7e0f941f18f7d0962406c730902c808306f4020834f165206f4020834f0ede028417983a50646341410782071e360c0443c81bd1e361dbc0508041184a3414103820f069e0bcc1d2832306021ba40ad84030f2202dc7f885f3189e22f45ac88db0c763652201c791152e29ac4ba8aa51fbe27a454e8a1f1222145c5e884030dce106c58a8cde860302dc1d282f30ec23bac02f874907a20f941f18187060231247c488831bd61e3c2f9863b0f7a2c0462743018962406c2ec4041837a3c6c0208879037a010478d8f790ede02840de830100821f7482283e70f9e19a45cf8431145a2b041728acc886306f478d804106021f743b780a107ce1f3c31784310be61c74518914515fa280a218c517173e28d454e8a1f228a281c19c80f305ca087c4c589d2860301040de8f1b0ede02847bc8301007e298c5338a1114da1b9c31d90ef19bd0c060de8f1b00820c040de8f1b1fe22a3a201c9df1a550c063c890390a2e3fbc31d87b9126a24cc4f18bcd124a2efc63884030be640fc70a8c4f06023612201c63b0a2e28d454e829585ca279a020c1bd1e361dbc05080410fba0f9c3e08b9d1cbe1f3c4e18bed1bd63124009800f0c5e3c1457e914511b101063b780a1037a3c6c0208a6512b2273401f8a63144e29ac5088a6d21de1cb419c86e70f1e0b944978431126a0f7c1ee8c831802340c10c907f0da501060de876f01421d847a48f1b008225a44d28a89145e2a6454b907d1fb21e3c1728d850d8e404449783d11dd60bec1698e88808306f43b780a10ec23d240208eeb1a4e0bec405876f014206f43b08f4900823bac17d8d270806114a020c2950eba010428b81bd0ede02841e883e507c6224c51b8a9112f226d44f68a211f1217cc1728339043e136c1968cc3111224a45b088cf19e21c9458186ad0d5e2b72449c76f014206f41f183e507a20a543ae85170806404451689651342276450b8883126a0b9419c84db19851d8688488928863321c80844038eba01040de876f0142100c1e89103037a01043ae840307a20a543b780a111263d2477582fb05a62b1403e807b123610c2201c5f30a2e377c80842958ede028420182f905f6202c3b780a108060bec17c8041052a114e1698902880701043b780a1037a3c6c3df88931e923bac1f283e3046e1d8451b8a9108063e2431784528ec31dbc05087bf0eba010414a81bd1e361dbc05087610c5e224c7a48eeb07ca0f8c44184538962406c229489389562eb480d90ae8ec31cb40de83570a2e1ee449a8bcd18aa2dec4ff42958df6145c2f982948ebb01043b780a1037a224c3c78a370eba288410f88ef0ec20a048848f491dd60e3c0a983ff00bd1d863c78a3714420ce43b08f1b1e4a2eb47a48eeb07a20cb44448b61188239ba3aec76f01421e3c3ae88ef85f20bec405c2d311dd1d763b780a10eba1efe10090f28ebb1dbc05081bd0f1e224c78d8f25175a3d2477583e507c63e2411b84b1080618bc229c5d30bb6054c316440386ae1bec2f98afd14122fcc02284028083145c0de8f1b154a3f7c8c180410f7224d45e68c55228a281a020c1bd1e362a3c3b780a1230626c44f48fdf154a25d451a8041143e35ec17c82fb12220b4e259880513361c4a020c75d0a2e0ce410f86e713161b3c67180f301ee23d447d88fd11f2114c5b088eb101624dc8938ea30f7e208c02082d3102d35ee0de8f1b0ede028437d86bb0402082c7928bad1e92017c775848102a60f9462484b11cc2176a0dec1bd149d32d6539821f20221cb437389351906300465a832c9797145c5e54bed8f8200446c1899e89930bcc1d8913f22563d7403d807907ed12b6335914c837b1dbc05084c9095a2fb464c82f30eda40bc10381bd0d752fb664c8bec995b0bcc1038d16927f3b0402f81530dd112b6256876f0142132464c903910f2294c31d90df126a2f3449f863b21b524fe3f6893e895b13243b780a105e632b425642958e5a0a5265bc35319792eb62559079215e32dc5d684a10bb6056c8584cbd85e63b047618323041e035c02f44ad8eda3b742564cad85e6081c8794c999e2a31ce36083650d7530fe3e08e5f133e3df2264c4c9149d30b62e4838c8993132452a4c1d8f82397c4cf831491c31c14407c2e91b0113263b780a10992203c4708bed13d71ca452b48e19c5e2972407c9eb101e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf3e17c81e503ce1b6c4f083888303039c24284070eba093c2d18019002a0b8407385cf0d761ae410283cf08de3bfc0c086a0890b039c376840701ce2b043ae82a30f7d101e07386ed049e101c3b080e705c2121449f81a10b46231c35d86b90b8a0794350846f0db9121624286de8ec33bd4203c0e70dda093c17080e70ec2039c5608407219a01e23b0c93f0ec10a8e0ad82a316192b3667f8c77158b016c61842559c0618b414281891d99093e12a80e7049e1bb407386939b960ffa1f9c4b10e7a2c6a127c24f07e60952229c0831f310fce80d90330eda0fcc03e42a3a28e313212ac0e70dda093c229869301ce24fc1f287ed0f0609544f0875d0db611c40f286be84ab039c49f815907ca01fc17c8281071e0a8c38c87ed01ce12ac76087850f0625ec1ae8b190456080423d825488a7093c073845307ca24c449f445381ce1bb422949318dda039a229c693049e039c49f89310eba114c560c5390a7600ea229c15901ce238c22985db085e4082498c159080e01e429d8930927f0f2c03a8aeb0db524c607388e30baa176c67f84d1096618b401d818705f60b0c352469381ce1bcc12780e70d260be43b6893113c21b6c03a8159127d2786165874e927f039c127869305f21db449881eb071e3d0c30883c692633cd47d787b08d2740cc34985390ef201e478d83f68d2740cc498876d0706176c49f90bb085e1a4c16582c70dc124fe1c08f1b100a1c5403c8e46926300ec29c876d0706176c402842f0eb913b608281d383a606c201dc03b007a1b72127c0e7049e346488084ed127e020c70186ed07fe24c435d86b903ca135c1428f6292631cf46218dad08ce24c249fc93f01ce093c68c910109da277e37686bb0d721d7421484d7204200f47a48d20927f039c1278d190dda1d8234fc7e3174113b634f80e70dda0ffc2e384ec8d3f039c49f8539161a1a7c85d876b0dda0f1c25381530e9e4104102899f9a02017a34fc93f049e22dc58680e7090a1b7c29c80e7007a1bb434f493f961a039c2e9893f218610bc376875c927f093c58680e71db23d7c1d38d2711bb00ec01e8b2e916f1f8c02a486b802600444d14761a20212146d58013002200f434f475d8dba1b64164874e8dbf310c39f80108d3f3e44652469988ba3cc2349c74f1c2d18e63958a668bf7237454844a78db608bc0f590cf0dbd01063088f4315de09e4020437f894e1dac7df84ab0f620dfc2eb44a78eda2bdc3d843cb8dba2cd436c424f81ce1bb41e59101049e0ffc6e584a6849f039c37683cb0fda1e14880897b049e0d74179876d0a72173c68090fc8b9f1bb435d82072175093e1e587ed01ce44043768927049e33fc2e786bb0d72080421f90ba8b9f44042428d27012a01ec12dc45d087e247a127d10101ce1bb412d83c702b20254127822d1dea174c36e842f00f5096e88084851db2025412d807a8b8f13ec27b86d889db2c342e9853922661aea1ffc6db09fe1b721e5c0e70dda0ffc1e58c9909d90f2e37683cb15de1ae42e3843f20421db2276c3f90d760f2c3d3891b185a1c621ffc74907971ec435c84491e850f1e2eb8d3b18ed039e073801b061f1f6c61040e78036039c32883cb0a66194474e8ef508b6433401e40e780361dbc073830f09da0f1c11bc7e7069e173a073c01b1b22039c31c82370df21a6211bc01b200e0ffc11b8f0f07ee3bfc29d85fb216518e607386390d251a6635d86b9040e083c224893e8d271be400d82e105e61db4604902e8c731d8487e4237a00e0ffc1fb8eff0cae3d7a073c01b05c2296c80080e7200e08da127c07f01061de410090b8846f1d8400d80e707ee02043a8865707fe3bfc4cf4109801e3dfa073c0e700360b8437c823681cf042437c824f00fe041c31c853b05f6056c05a80e7058518e603f80831a3601ec11482011f99096e17c8f171885093e00d810905c21be4127825b012a194c8808c0f094f116421f807c84b70b8437c85a30cae0564880810503621e0c34c869f208642cc22484a7090d093e12d80950ca6093a12dc6570909042600d810904b50de617d886a84b725ec37c87e1046d093e25886390eb908de11b86b90d7610fc48d8379071108de35c843f06f21aec48d8bb1079d042637c801b0b46011445b835b0fc208dc03f8b490d2644040848ff8846f0b7c11b8201049e0a8c12d499f82b22c3485990430bf61c524c5c0f313ed0ede1dc83b721f1204654f90bf146d024617280908ebb3b6458690b08c732f7c77f4485880e056488090ab00f1101e03f808110210b863f083f88037006c29984070cca0f2c2c882e10af6117c22d8c130faa12140f083ed22023bd44d1448581022bb41f7899f22c5114e0408638880f1d7400d84070796198c3178f1b0b22324c8a286f9069e0d5c8c59029000a011c3969013038a28344cd8935043e1b9c2278484880f006c22986670cc61d742c8853319263bd48a286f902061e0c17d815b001e101c1614453803616444c5875d228a114a4b6c96d1352278457449a3807a00e42c0498b80361d744c589df134616442998ef5215a43a4259907893bf164429985790af6117c22d8ef50a6643b4051910507c61a924d1c6670cc644141f1800e931734643ae48ef8676322a23ec08100fe056403c847d050a134482442c385860e3a081c9b302063492229c5330af2) (ReplayFast.packedGroup 6 0x18bc12a88c911ce389462a86810d0603dc28389cf02de05b45ad42558f821d0c3358669124a13b48344183815a1d0c3b886e304e102b60ae80ad0306039c3ee8ea8830702b4332815d0306105405082551ffd10560c18415095b12b42e0caaf152512b63b886e51f2d105682f80ac84ab1f641f483ab095a1eba0c1c0ad1d563ffc3a387750b823c441168d5e815b09d40ae80e70e8e19ac33486ed1b5a105449f86db17e208b411787d50d721de423a84710eda09542248b8f015a02c4053835d212e04c40c1862c882b05742e080e684eb170c332815d0b9602841f6841511c609d22e5cab10b8709d42e0c7470cd619a4276cf110dde08bc1e5877908ba3eaa13aca59156229643a38f11045a09d2256caef0b862c5a20ac76b0b9a2b3c3bc43c593ee03cc527412b882a04ac208428b8516176a13acd630ee905764bb844b02b909c61628714840b1d0c38a415d92860f140ae860d0fe209c410280d513be14b43e091590d4908161388943078a05743f8820513bd09c61e2815d04e2250c3f8860d04ea277c8ac89c7001d09d64a183c502ba1fc413a89df1b62250c1e2815d04e218348ac8bed138e3a9427688bf0a5109d61e2815d04e2250c3f8860d0c16167c256894322b22fb44e3827484e3250c3068db10e86080e47d87d282bb0f144a1852d15ae3b642e985d5095609c481590fb00be05742e0900300f2080c36045c1928605647dd90fc82bb01fc3e0815c84e309c41e2c943078a172c2e0915d0d821d0c3f545cb878a250c29685cb2056383482384ab22f5172e33586691b6214b42aa859f0b9632344e188bf1d49172e4a18743078a14b47069047096619ac334876d014e41c22a8c33d21b10f161e2866b0cd2250c6d887c117da32342ba8073001e00f474589430f8211665578314878b250c296860d1c26172c82384ab21fe3d4c4bc83c4851713dc21788d884f70d5459c42718a5a3062102c44b05e6183c305820f075a2ca41388205051609ec0098551222109c61f6827084eb004c88842058106112c22c86b9040a09d417c8fd496530fbc0ac88de95ef347451a49439b62352c54d89431ff92ba63b88775067a2ab2572ce9f0f612b763948a54836b06d426e4ad989b23b02263c4c709821a023e8c3e90e861f42569c9c70a512b363068ad885231ab414845cb8c1a19ac29687c10b963bd42ba8c050ed9250e6d8894314b1277e23c86b8854b017c3d882a50d7509ee17c801104f6360c1c44997840a1aea4a1c7d918651fc639d87cb1f5a36c4306846b122a1fc403bc3eb00ed1b3604086cc922b1d1c78988fb8f960fa43f847bf874e0b5c2074761845a363a243c45d090d1ba65af84b711b2016c6fc403b8eda1bb477a82fb00751b7e179828b075a0a741c746cd8fa6069c46c85db0d2710bc36c468f8e8a245201dcc0b007515d6334866b002515962d0891289db13b43e09159138513b60408942895b11e4559415782ae3ce217ec01700320bf44c744a7925224945e685651aa5128e2ce8b5c837b16740de44858cd22f9a1d7c6f916810de63ee866b1d590b8639f8eae85771f843c142738b8e10bc1e5410981ce060408480810cd60fbc0ac8b9d1ac23eb413987d522020aec17c876d071614cc56683af08de13b215dc15907de19ac03f8081095a171429c82f30baa2b3470188fa8213039c3768181021219a407382e10576003c1f682c506f111be1a98ad285c30be40088d830e8e129a15dc181021219a4073803b0dd20f2a12ac7471a5a01ea084c1090302039c15f82550dda0aea12ac0e703020afc00a853b02b62c3400785db0e8a12c42518c4b04a90afe1f68f128577039c15d869300210aee0c080e700760aec49f8f1300250aee3a284670db104260c080e71b161f6c32a827317ce0b841f68d831892004c084425b80fe01e417d85c48303060415d8159035e0afc8558fdd03020aec0d78159057e42ac333865701ce1db417d825b132d0fce3c78caf0f710afe0c082bb035e056403f80e707e617143b582be87e701fc040874f05f21d8215fc0e70dda060415d80e700fe06bc0ac85c520420bec23780810eba10bc4ef84388577060407382bb090a14e429d8533057e265c1f98678890b039c0c0846f05763c6c15f86ed09fa24fc1e5867908d215d488286df13650afe07386ed0ca624fc1e586df0ca6121415f42bb81ce1bb40c080e709fa40dc49f82c505761dac85a42bb9dea039c0c084fd127e40dc162837905760f2c237803d0d9a10bc3f387bf082a1a3c3c147bf88de3d2430290ca89fb13f428086d88ec31bcc253446f88de060407387610ed617343df8add00fe06bc1c890ab03d61d3c66d4add802209ec1c889e18de624fa3dfc76101ce1bb456047619dea039c376846f01ce1db417d803b08ba10fc48f875c8d9b19e47c983ca8b9f1e3c52e45c58d9a0e42242c73f04fe1c6c1bc84b300790afe32b90e5001e00ea15dc2bf05761b6a162c2c1058a1b6a237c18101ce020c86484fd0a021b6437a846f1de21db2237c08301021dac80d85cd1dbd093e53d8a3718ea28220c0c0e70dda093c07386930301093e498824f01ce060480d808307fe171c2e98eff1a8608c2203ca6d227229ea0c0c24f01ce06041e7c7e71d0d060607386ed090a0be420380e703020f3c863807f02b21d3c1c781eb0db5)) (q (ReplayFast.packedGroup 6 0x55c1bc903482af1bb40498b1d04e904060ae810901ce12143ee868e81431bd46284077a0ce34da020c15d0072039c3ea86ed212100e60b680ad02ba01042998039151a29a403b8a4701422a843ca85f302ae4564294810116ae374c7d280ff096623c450282ed1306060a080c03900ee291c176816d0a522a340ae8a6901422a842f98795008214cc0568101140a116c7d5818394660e6419d80c30601055e01c8a9b1ffa028601c914e80ef00e40b680ad00ee028418d8ad2814301dc01c8ffe80ef00e45d58a58807302b4020803900ee3ccc3e580a11a2a0ff420080810a66055c5ab85790306164c796851306462ba20c1c041015a14cc0ab807700723ccc0b68fa70db2260c7d48fe682af010422f803881433ccc6bb8d1480ef00e402080ad010214cc03b8b570af2164c2898ce680ef14cc27f84f71876345201cc0ad008201dc0b68533030602844e3820302ae3e946e98aab096600e44c18ae882af0104299820308b63eac57441018a660a2a050c077015a05b40208533030602841018479020206ac5ab887d0af50406056816d008201dc050820308f214cc0c1905f0d761a2435c8ce7051610fc22481e922d2268c0ab86130202074a145c0ff1b81080e056816d008201dc29981831f5a06ac2764077808214cc056816d030601dc29981ab034e0a2c5ab407782da010468a80ad0e9a01dc29985cd02da010468a874d00ee11a46e990551b3d060e007886a814314cc714827907663b3457081831a4e268a03bc0410a6605b405682a303063454050874d008202b40b685330546060c68a815d1ef601dc0ac88d90baa0064701847c83070fbc6c1801313450286056816d008234543a6807702b21f3c29985d50bb6415446c82030ae901de0f08b1d16ad01060ae818300820dfc05088cb03060104056815d06fe02840b6807714b10dfe0c1915906fd0f4e05b824686ff060c1e9837e895b1c947b38ebc87a702b40b68077155e31f451787750ee20d045f78a1887370bb444e82450a460e6c3fa822507a603d419a40779f5a1cec03b437f80820dfc05684790eea2aa45bb90d486ff060c1bf80ad0e76457a1fcc1eb04610dfe0c1804106fe1cec82f868915e50dfe020818302da3fdc1b291408083060c0b680ad02ba0dfc02084ad15a501061fc852907de0102256c74109622c6c80d901d0bb6380c0a98fb900bd0dfe1bf8183015a12b418dc741063512b68a584ac8b573ee431644ad86fe02b40c1816d095a2abc60e43f98e8216aa1bfc0ad0306172c1fc87c5008301041bf45cb815a19940c1816d175602542d5c4b11636406c71482790e2d12b67d6873b07de3cda0c1c18305af16ac7ff4183830616ac25641838b5619ac2e587790d9a060c3ba83410e3a3e7c50d41839fe217cc3e3892913c62f343ba87710dc63d446af816d015a1ebc16b874503051ebe6af83370be6145c7378c4f086e02dc2a8815d0382011412380e90ade113c7d4848b158236d216bc2d701251b363bc80ad0cd616ac0b6831b0e8a1ebc1d282f30d9a060a3d7c71d18fa28c20c1c01303051de62d586e90eea0d047cf8a1e8dd331f451a46e182920dc22e5c5ab0b951b360ac83ef07151a961038ac08cd740d42d5d05f0b5519a614e82848b5729642d58ab08ccb0fbc3e945aba0be16aa31ec035006239a44cc45ab876e296220acc670a950ede3ba8aa91f3e43521cdc8230fea03d408b42d78dee1b3466e8ac0857f081c63942038f4e1b0414e838c82db05740b682d701cd05b6056816d057e080c1f487d30e863ffa15fc0ad04060fa41db420394b205b605682bf0e8605b410142bf82da02b448a84ac82db02b415f816d082a11e41cd4415815a05b43a18d711e2505b605682bf082a05b42d587d9156105b620a8533057e01fc04180ad1e261d1c163816d0b9b1ba4276c46316ad1056276905f149d0afe55780ad082a0afc3e08f788aeb2bbc85444ed82ba157c27685750b9a02843e08ffe8b9b02b42ba85cd08f22abc63e8a2f1be21bac5bb8a188b9b13b43e085750959172e0ae88788b8718f444d457589da02b448a44ed82ba157c16b84150142417c5584415815a0b5c20a8a55155e296220ac3ed076f1f643e7439b80fe020c3a18d3d209a415c7c0908f0ef20e6a16bc0ad1e261d1c1638f1082db005c3708539085e381a056c66b0cd202b40088575001e00f40b6815d01ce09d637683ca82db19ac33480ad191a116405686690cd600442ba800f007a01cc745816d1e9d060e00780111efd05b6335866920be0252056c0ad02da057407381831d0a1f743328a4f05ae057431780ad0e8605b407381831d0a1f7413a86c514a636b42278c0d119237cc2b342d7815a05b40ae80e703063a143ea82a98fba296a13ac15d02da039c05681831d0a1f7452642558dea0b820c1c15d01ce19ac33489e082db02b43e0866502ba05b40508183155e29ca0c1c183015a1f04332815d02da028413a905f07d21d0c31782550a2e0aa413885f30ee21dd43718337067a0d0c5568c090ace34f41db88c911ce30347128c710d021a0c07b84df0366273c207816305ae017a138caaf152d095605687c10cca05740b680a1155e2a220c1c0ad0f8219940ae816d01422abc532416d815a09d482f8183151a2a843e08a470f2a057453485f30cca29dc28b89ad0552) (q (ReplayFast.packedGroup 6 0x23be17288ee855f0abc712448d891a2a5a486c53916e523ee140911c91e31ab46f7422f845e353436d48ed8af219642bbc57d0aee15e246ec6151ee911f63b6895708f92366504872b1405221e37783cb89fa0f2a23ec47d110d234e0d68b4891970f941c4489f8e7a1cfc008489b87ca0042449c6db07fe1d3a443c76b05ea3e4c2be407d8a7614e403c407b8fc62e2a03cc07900fa01ec00848838396169413d486b84fa29ec2038afb1cf91fc653485e915051fae55083f315450a6e14d82dc8b2f165c72a47db8e4e1b7410984028faf079411847c19cf22cf473d47b394ba00e452847af979a43723bec0390e2a1c4c78f805d027d1a5e01880331a050ad63dc82b50f79157637d919889231bf455940378df2247422583af006e124434b8c630ab91de63ed87828ea71ea435c874d89ae2cc238bc9b9137a10344f244c98b1a0aea0e8cd770f9a14043e740d783a2062a03bc07705e60f345bc87e3149e2de43f087d501c2357403b87e301ae0ec452e84c914a2332c0598bc707a239e4270cb3d21b9132603b8b7905e60ec429880d5188e0c8c107877f19aa155a070c077002e00545bc87d50fc606043458b0d1d9243ec2648d9680ef2fdc5bc87d50fc2035c17983b10d16138403b8cd5053a0c8432a877d0d8501de03b81e7053a1d34070818706461df476a86b881c3038402f832309ae1df435c468b8c1a060206bc3b10f560bcc1d883530646035c75a8109019a1c5c19081e7053a1f8c3ea875300fe0a143a6805f17ee135c04084a90e261d443458b8e8ea70bcc0af82c307ee2f1a3a6c07d00f601e4007471785e60ec47a68d228d9b2f3465f461d89e6266a294cb591142382a18ac7dd160e33f400783eb1939055e3ce8886812b2d8463640858de2074a039c9cf0d0501562ef851916cd00f63b586cc804f18743d94011801e01cc294400f812a004400788830fce2f72009ce7b0c8a3722008c00f0b46220a007c0551efa021401c89d70c6219f40088013001e00f401386f9133616a42ce8ea5122e02542ef87dd17162bf44e140858022003c0098f8911ba0c54396800f0022004c46e831500aa3e2433e826d0d8a021438b80551efa0044009800f007a009c28b89170b3a1be44cd408580260044007878f0f321e5c3cd8911010a055c44f80e70a5a18345668f5e8e2f01547be863b0f7224d45e6867d00aa3df40088013001e00f401386f9133616a462a8ea480ab164402a41e197f2024202ac09500aa1f745ee40558026003c00889b30a66275c01e81e10afe18bc28a8717122e3e2433b8e89012a1f9c6ff8da70f0e3a944e1835701861e6403487b9113e24d44f18e5b0a8a24442ee80548e2f161c29589b28d9b0f9c1c540738eea1dc4371833700260044007802700e60d0446982571d2a1d4a35ac7990c8a1cb448645218a421ac446746918ab2135c650468f8b161a26231857e8ce729b42f98aa48aef15dc0d683ca88fb0bd42898f9308f919ae2318c95097213d43ae46659b5a3ca436e465589ae0c9c83385530c490a7e0c484d708560a7c02f45cd93aa00e44f644e78f26002404d8e3d0222139c24f45cb80b218a22e0caa50c6a2a122bdc13f0e2515d677788c88a1b353c55244ed94b6178c52844d394e2145c53144bf8c8a303213ec27d0072048e25f812314bd0a1e1438a388667356c8318332897f048c68344b794b617a4526448d9e462a948c187b8890b1e3c3d284bf02d23cf223ec1ad0af1116637d85870a561164226844508f2328435d820b0402017c06989b288f3350c66a44598df63adc4498cd4886b0b0c1fb43f19182294a1dbc599057506de2f281b686ff22445428a8f0bbe29aa1bcc7e11d650c6e35988ce85af113c5f042a38b8e12da104c1ad04d9080e647912c83d7117421f848a81f703ec104805f040607aa104c1eb0dee0822147c76b086903ee07d835501ae071c123427188921242104c20905b62d92136c673007219e20ffca95051e2a6a0e9c03904d9048e28c851714dd03ee0f5812306aa011437b81ff045a03ec0f0846103a6123421f80a281f71bdc1aa804503fe048c07d81ab038201e46a3845d01ae123c24684d30772454c02f4123824609c40f5422d845a0b6412c427588c214342454271a0c2080e2248b6283d701141aa86fd0d6901d6041807f05b2096403a840e83a70d540228d47091e12340e384d307723e7402f41918a322a1a0c7c7e1168d060e3b58e4c82db1f0c3e281b082bb1b0410782070506134402f4101a2c23e02056c11f0afd01060c8818e807300e402087db02ba3a1c0734041815a040401c865500821a4452c4101815a00e43ef8a58815b010401c8655015a32cc02080ad007219546748ab1160e381422c40ad815a00e43ef8ab0815b00e43ef83b680830b5c08080ad090a01042e040ad815a00e402081571c0a295a020c71d0081055e009800f002223b2080c04122ca00e2020c041020209c401c8655090a456c3e740ad82da368c01c8655015a055c2e0871d02db00e432a80ad02ae04041388aa082af1d1c3e541019c7600e2056c0390fbe295c01c87df0fae2df2020c0390fae455a01cc15d007204240b680ad01ce04047d6873b0f961f7402083f11fc21bcc36d818302ae3f220c1ce030f5a1c520abc1eb0e2904060ae803901ce0104056816d0202) (ReplayFast.packedGroup 6 0x384073876d016217642ea8d971c21053678d80e101ce09cc01c81810dda053419482a50f621aec3b686a5198d053607080e70dda09cc01c818105460bec00c814d09fa0ffc72085d703da44cc0bc817b064e414a0a6c0e101ce09cc17d86ed029a4604673414d8072038413980e705f615dc37682a30302068c2e983c70ed60534008822f040e414a0d1c27301c2039c17d80190aee1bb40f28039030219e4317826d0cea10e40d1814d21ce14540c58f11050e297452680b7226638dc3de41e581c2039c376803902f6175c35d867503ca439c788457781ce1f8474342fb8dda01e456085d90872174c0bd83cb09fa1eac23482fa8547038407386ed0aee0a8c56085d90872174c0bd84fd0f560bee3f0826c85471bb4607427381c2039c01c82a304e6133c70842a381c224c2139c2730d260a8a139c4fb0e9e45bc03f827281c3038417d8fb30b3a1eda17dc0e1186614b484d8e130ef61afc860876d014e30d2070c60d01c22ff43f0868b05f62c3484d8e130b422b92586c60d16191a2e3068b0d1d6d0bee306801505f519e65f980390f22406434588b70cf12c362268f448cf3295c3cb8a5c85f714b401c815b05f62c3462e86750cf23c342e24bfd986604225fdca7514062bd48b54bf397e626ba343ccc10d0d2dee3768752935f26bc5bd8a9c97e7253c68c8bf314ad2fe63ea8bf097e7253c68c879d14a12fc675d87a897c328941728be097df0b1c11a4bed8e3a2a025f4c28113bd2f8650789d314ad2eb645d8cd096fb27dc5128345141d2dee3ce8a8487e30fc4526497792ee2a2a40ccbb1149a27dc512881914a12dae50b90bd15152ba6826853693071d043a1801092f30b9402a497796f6299a264ca1114ce274c53243cd88b21bec26483cd12ee254435d86b9088610ac57441038a6a006400b859108b615e42be81ad020525de22c8b17149a116458b857701ce260c37d896908b22c5c2bb80e712a225dc5b58b7d12f227f42ef83f096fb28ac2ef8c6e96d725dc37d84c912d225444ff8a2d12f3030c68f854692ef1bec264896912a223145b7897713fe36fc4778a2c92ef116458b857701ce29445b585770df625a44a8845901ce2c5c5128977162e15dc4a885df144a11640738978879b2c5c37d84c914a61bec4b48b170aee2e745d883cd16fa11640738dbf17592f7658285191b352ec68cd8a24975b390c4fb8a2500aa29425cec3511a1d2df622c8b1714990f3637d83cd181e01e25bdca0315022c145184b3b940229fc5448dc7145d2c661158b3a8aef118c6d68b190a6e15da5b9ca3f147627d45828a2285ef0bdc7c98f2a96cb296c4c98fc11499126624c8f3e8237185c08d461b8c362db2446c7ab198e22325afca150a3228425adca7b0a3e2a1a522ca4514362b5c50140b5816a01e25abc7cd035e1f2a4a7cf5b148a1e845404191832229b23a6c74d0f5115de2c886f308c6253c28085768f87164471186f308c61fb43e187890afe3db407f835c968f1f747684b418f9e0fac0084b3d8f26249445d87a50b6e0e4c09d838c8d53072c2d286a882bb1b04639815c85070bd414141b58d0606d434046c38dc61b9c361820d14392bce5148d6b0c7600e451b4ad781e60cfc62a8c791b6d226644c8ee893372b5c579461d8c3a266c2bc857f01023cea59cc5910df232542318c9f09ea266a59ac4691f552b3e75c85b4911b1ea46e887aa8cab2234584418985ea0bdc03c415d8caa1ec2015cb790f521eac015818902b9034606880788cbf197c5674b318b4e2e3a597c7d516531f3c3e69163163b14041364b178fc62e7a0f0c1e10f512bee29b88e295eb31e465f428385e60bdc141842b00f12bce3d587a90312426402f4ae98e3225ac48d8f4311821ec256bc7a91642135c18c4ad38df2267a567c66100212b3617d807895631f9c52e4aab9d2e13ec38a4aa985021ae44ef8e97118d1b5e00c801522661b5c35d486b90d6334c548486b8abe14fc78d8a870fc6177c31886f9228a2e2c4358a36952714dc3b649e185e60e3a4efcaf50e2914de29b853500f126ce2d083590f1111b61ac8b68881b103453686ff0b3a2f4c3c1440d92922fec29f8d0f0dfe11b451b891715222a1c6ae85df14ba1f8c206886a88db1bfc1a88bd30f09094e2d480450dfe3fe412980171aea0204236899a922f1f8470d43cd85f60f32460c1090c4601dc48b8a251182245c52948c18212245c52881090bba188c48b81e113be26cc4f087d514ba230428c879907e222f45ac87b920de1c9c25c49e19206277e084862303c21f5448b80770bba44dc5268d5d08350fde1c78389034e0fda4e3c72d1d1d106e5278a2515fa27da0f0c40d083626cc0f089170212188c03b89f7138e293a4ebc2f91dad271e5e48a24938728b45388c6b13fd268e5f4914b17d2268a4d9c9171499268e3e78bf112af19bc00841e1922e293431789170212188c03b85dd03c21f2c3e782cb07de00443a28741081a255c4c1c51914a1255e4ab8b6b144a25e44bbc9fd140225dc501497994aa294452b86ab05ca1e74169497785ca38c24abca2507e32b244fb41e18212188c03b83f1150e2a4451b840d14122c144628b6f03c228221f8c109122e0fc24a1c63514a5245e0848d190c4524562cc88dd0aae3934069c0d300f124460738a6514fe31a42ee88b71f69)))) (q (q (ReplayFast.packedGroup 6 0x17ee42786390e561f1c54585fb153a230c2f48a810212257c3f38b9f1a81230e4af872b0f8e2a2c7f787e7168a1cac3e38a8b0f6a23645c0884f0c7217ec54e8fef0e4e163453a8fed15c636b445e844f1185256e3f38ee0909f1be439587c7151624c44af47c78e5617ec33e8b97109e23a447389e3124a1f1c55b8fee8f8f2a7489e897702121f1a427c72b0bf62a743da8b971702236433e87330e6a19e44ad8639227a030c42782e506760c041d0839f0e4625b24adc95b1fdd2e5e37c895f069e1e2433e872b0bf616442ce8a75227a291447489e31a3e3f4a522c755032517ee4af80e1172e1cac7f787b50df21f8c736807b17420cdc1ac8b8111b20b945e18639148a29d45cc85fb15a20152522c5190c8a31a452285dd116d2f0e37c87e30f6a3fbc7368359174203845cb83b71722357453a851f1a3229125d2c64515ad2e5e3958a80972721141f48add95ba295a532cd3114c92dce5188a1b15020ce41728bfa9623427454c4aef952e1ca454e4ac18b1a14d474e857d0cba43aa152c6ed054922461cc80908163161c2c68ced0b1a161c0588891021203bc00d8ac1000902c64488aef19da2244084801b0a66177412a8ce70eca17546898fa301612bbe7cf801a9583339c0c4814d096611a41b2828e957f2afc16185d50bb213e40084abf82b22c42524c76b0aa91256524820f092a156419184450311292655f83248f6718c431d87b28d6f032400386b68a9b15341e0ccd5078229222a6c54d15822f0a2a6c54d0ab62b0622690fe949333541078a49064e2afe55c81889493335410785530d8125062f18ebe86ef118c1bb405380ba014a1bbc6ef0dba0ddc79548879282164c07f88870af129063e587cd07da211251ec005021203ba3bdcc3d00521dea51dc30f147303bc8058a5c93eb0b2c802499b85ea3b5a015c02b1335255e19c833f13e5217e38e8a8114ce280c5188a1b068a276a422c66d12ad1d96333866300210c6e1ac91988477321460341d785de0c6a0d2c0f10afa15e407f83ca81e32afc29b40ab8156069400a40ab815606940af40ef81de1bb451c80f114822e2a078caef14762b044fa8b73147a418c7f4876501de1b144e2898d1446390c061833b15c622f44628adb178221145b78d030562045c08c80f111de075c413823b10bd29065608b7320c628f451c8aef14761f8c3ee87e71492292c52089670ace23225b9ca39158203bc59dcb99164b324c59c8357008d2c362b388e695df03bc4adc6ed156524c62cc8b968ecb256c49880ef0eca28ec4ad859916892ba62d08c3c948716745a2495b9472256c52487e31add256e52087651476178c51f852d0eca2e4c51d47658a7e290c33e85df0eca256a572c6ed1a3d2b362d38c029487290407783cf147124563258ba49087118c299884281df36c451d80e7147e1be407785e90bbe292448b8a4081df03bc51c43e195c62c044e340ef9b222b044fa86f91b62039c52189c5131a29045668337069e0d5c7218b73141a011c45e86e7043e23cc56d8331122a2c2407785910c3a0f8422786d2959b36c451d8ac113ea290437c80e7147e290c8cc8c93149628f46ae8ccf138d2b068a28a38929f0d64592493f83e623ba48ec34f123924c63f38a38922b087c83183308ecb28fc78d8a3888db16a423646c98eca1b241984805900a253a45aca49017200e44a944e78c1a3fac892406d8a321e4c2db85b509ce051c036849e8a9b153410380d48d1f197407f868e909f1904767480580724062185c2eb017e0c2a3edc59b0aae038c067441797de105c11a47c38faa1f323dbc0d50ed909963c782648f1b1d9445a46c38dca1b0a21ac0d50869096e0aa825a8ef714dc8274779900a1162298c73b0e25038e2978e4c81ab14bc071407981aa01e20a7c14f00f105560aa80788197032c03c40cf819e01e2066c0cd00f1056e0ad8078816302c403c40a7814e01e2059c0b300f102a6054807881c714c403c40a5814a01e204bc09700f1005e00b80e281cb005c072415f802e057a0b0c01702c1005600a815e896f12dc528474f88be164c2bf47498afe15f4337866d15d11a9610385368b832a14547863114f112362e0848c8d2711643b6468b9bae152233acb3b14c919ce53986e7142504163ee8b070f961f3c3a083eb001d02be0578104886b186448a41bf93ee0cfc507417782ee06fc21a4607816e2f2a2ebc2f30502081c6938fe307ed106650b86351429043e10f8c8310ce0cfc120810f06610af620c82bd082515de3398a908a8f17cc564453b93c621fc2a58dd711dd068e5a181a31689137e01c84df09d738b463f87ec89bf00e481343ff85c20ffa0a8c15100f102e605c89931491121e8558f871635116617c8acc887310fc24343ff80221cf404943c78616151c3828e3e8373303463086830d021c140dc84df109e22a422b42bd857a3dca14cc2991ad90ca66aa8934860f01fc1fb40738c7622f45b089e316b213ac473816f19f20ad403942fb8b521bcc3c642f797ea0c1a152c01908d21992151c6f31c462f943bc87d50f8509ce37984630fb62f92117c1af127d079622c858717221e240d1c3570fd906062d0835b1685053617a82f681c33c6c0a68aef0302038407386ed216d06060a6860701c2039c01c818120a61bd43a441799c66295a0a6c14d0a76) (q (ReplayFast.packedGroup 6 0x2ce37c80d101da011c0c881270d3202cc3f68b390f06070c0bb80ef13ae07f643e866482ef05dc52641c3857e19ca0bbc37f1aba048c57c40b38df2302437c80b301da011c2d18179024e075434c86730cca04fc5e28ccd0d3225ac19340b38df203b402385a302f2034409381910212238c28a8ec10bae199457d844f08ba02a4059817682f3144413841779e461a6476086df05860e2c02f823107a205dc788818b0e4e17746cf84370f7624d45e689e302f23ec46a28a5e82f33ec452f89f901e615ca093c6f90d761ae4107820702f2112402f843f08a6049c760814f178d049e07681bf01a2039c7918191024e03ba0bcc0e71d2e42ba093c287141e29547178dbc81db034437c84df01da11bc07386bb0d72112421f8cb70e9e25ac33d80831d2d03b606884df0df203b427581270a1e13f42e384610e7a140a093c0ed01a2049c26f86f902f2336c35c81910e1604244eb8e971c9608c20bcc0ed0df2034426f812709d6373c22e85a90e7e00440e18a3902121a4c29e80a90d723b2c23a8130824f137c37c8b890fda12e4231868f0e7a3e42076c0d109be1be4073837681a31be40c880d102f20edc270837701da07f40938a25078e286420c8b5f052a286a1e3ca4d09e2295a093cc930df2049a0fec35d192503b60c886f901a205e41bb85fb0cf20edc27081231aba07f45be886b10f227644b289a114fa285c53189ff14e228b45898e8f0026179c2f5893501da278c43f8bcd078e23845db4879949a177c52841fd82f20edc37c80d106ee13840fe8879149a177c50a8a8109e228aa43cca8b142e21e453141fd876e138437c80d102f20ddc0c885fb03fa29345458a1710f313c451643778d76246c35c8aab0e3107f62d48179076e357427080d10df2064486f89351272278c5e68c0111d6293443c8a2914de284c1bb81fc90f3318421b8681233a3032407c93911d624d45e689e318c22efc75187051606203c6c2486b9aba048c023886b14fa298c4ff8a71145a3a3c5808ae290d71ee458087b9126a24e45e688eb149e1a042b48505089e122c21b85431499138668c84e09023270c53144e181a203bc00283b78df2245a0bcc0d11c8228f2068c6f900ee034471c80e081a31be435d86f91a3601dc37c90b70346081c56983c3174e06240688eb1040e064403b818f15260a1c6ae84e102f1068e35d896b0d723a5c224843f010619ec3a741918df206445e9875283231be41db86bb03e61ae421f84490f8636c45108aa50aee064451b891b034628241a2811d01de04243a741a3876e36c437c86b9087e11240d1874e83231be435c843f0d76062410381910ce701f43b641918f8636c453686f90d7210fc22486bb041e017c10380d103122a943398577086e06442a189e312521e941c98eb114b91a6634c818889ab1354244480b8a5e155c2aa80d91e8119ce3398992892b036c24a47c781a23ac20d3c1a700291f0e37c8ab11c351d763f380048e9f1c5438c84fb09691c2e80580ee8ce7042479144df8ce614fc26f870b0b522a14073810908de244c81846739b6221e226fc3b70a3219cc33e863509be13ac3858a9d052a2a5a385d145200119ce33986f90e3a2a3c6dd8a5a8ce71be45458dbb14ad137e5d38fc6834716a43b780e7021211bc0d184de89e303844bd87e314a225ec3f18a53076e0ddc31a880b126a30047b28a5486ef16a437c85df076e18d428c823900f619e45c7833700d21ee407789351266278c45d86b90b6e10dc6308376824f118c335875d024e13f43a7437782761be411c82e5149e0ddc23182730ed614dc36e83d1192110365b58a8883fb19cc0fe43b7876e2a7c7c68a5d0fc60ebc53643b7953e0edc3e38f8d09e214fc0c8840d1532297433c87e317162042278ca5d10d611b459d8a7a876f14fc33c86ed0df62a64073819110221bb407381910df6288481c8a99153e19e403b905b01dd01ee2fd807b061e2a7c38e84f10bf601ec1878a7b0df22a941db870b10d629b2385c07b061e17ec52e407b89e201ec2fd86f90e4e1c2c53d87c314f2312c3ea8b5709fa09b2385c70b0f8701ec2fd86f90e4e236c38e8a571b5a367c3ee84710f051c2e2fd870b00720384552470b89e217ec37c870b16b609f428f859d06362a12385c70b00f617ec37c87271b5a118455b87c314da21ac52e45758aea30323e1cc4b045e1f0a385c72700f613c433c8a9d12ea26c454285c11b5a113c55b8a6b06fe15a45e588c916c222ec63085b70b6a12f404d849b0e16360417788f6909f147c52747c781c240e2278c727193e01ea18dc7d50f0501ee2fd872716220c6c5778c4b0f862e4c3e384f10e5217ec588872706362bbc3e183d10df21f543c2830f130e00e456e807b06ae2dca3e3c5fb16220c6c37c8aef0faa16a43c144f18bf62c4418d8aef0df21f543c185a90bf62c4418d86f915de1f543938785061e261c56e8a01007229fc19b87c307a2312c03d8b4707d20d5c7218845143229cc57a8e9a863713c42fd8b110df21f1c18d89ea8f8f1ca45018add0bf62c4401c8a81061e261c3e386f90e4e19e45a387dd171a03bc8878ddd1c8632c419d83011252030c5e68a65197e2e4453a47c7930e269c2f1872914fd18e67698e788bf73fbc31c8b8f0bf60d644af46398b5217ee37c872b0f8e2a2c2fd907512bd) (ReplayFast.packedGroup 6 0x12b443688470f2a33c455182ad07321e9444a8bdb05ce000c04f830d0a8202fc0a488cf07b20dba0cbc2ad124a04343ca872507321c743d28895096e0c9c536800302d7027c0b59051042e07647328870813f008c492879507321e9426587250e3a143444a82e70ffe207c0f8884d10ba21d446781f9042e027c0cb4327896e008c492879507321e9426587250e3a143444a8bdb05ce33c4256881f108e21b442e821702920c241a381f9000e065e0ec8fd6829324943ca8cf107321e9444a82e70a8202fc4678149032e0c9a25bc9250f2a0e6408687a509961c9438e850d112a2f6c17382ff06220c341a4802102e61ffc40f884d106a21d435b8541017e233c193902307b30f641ed87070dc10c9e7e288070bee1c1a156c9250f2a0e64064810d0f4a132c392871d0a1a22545ed82e70b5a39742f787f114da25644ca87ff103e206c41a887500060ab4188830d06921ada156c9250f2a0e643d285ef0996143444a82e7064e175a086c9250f2a0e643d1803909c21e9408684b6842f1e541cc82e706de41441568216821b2f6c492803909c2197c347810d16591a3e3ca83990f4a1e8c17f8d63092212da32fc0c909c229622ebc1f1119d169e3ef8b070b4d163632d87df0fa21632270c71d09c10fa63ef873b07d113860648c7d153613843ef8b0709c2169e3ef83e91c0a1d04008458d8fbe33f4702801089db26b44b88aca87d31f341f4865f0f95138601c80c9124a1e541cc87a51ab21e8c1bf833d0bad0c9e2d8852703b241420f8c2971f060072064c327007203240f88dd503221bec5ed87a309c21684504833b111513860c88577198a2972117c4fd045d0c9e1cc80c903e20c9c18787a31baa16741bf4327924a2d843d18a87064e16642c685a714da17a420341f197b607c43c48337111507c60f880c9124a1e541cc87a30df61bb40c884e10f4a0c3c2768a52882f2c2410f8c2a83e32f6c1cc82e701923c640c88cfb066e0c2405b8b2d03e62d343ee8b45061e00e42868895124a1e543d183670f4a0a5c2ee84cb06fe21bc40f87ff0aae217442685150ed603544678417003a07c412e836d06e2065c04d814916aa26846d28a888cd70bfc4ab8e728bf70cec85084e28bef01ac0a440c99b6203220eac33b0d6d03265ed892507320b9c17f85eb03aa17ec0648e5718e607cc1869145162503262fd85eb0f6a298c492879507321e942ee8d350bee2564073850d17b60b9c17f83670dda1aec0f98311061a40fc39290d3192e1ffc1008835012e0cec06445fb83aa1f9c2f580e717b61a3c77041d58bd61ed449287a305fe0d9c5b280e70d8a2f6c1cc8df30d7607cc188833703a917ae49287a30bd612dc65845eb924a17ec2f58bdb0cd61a3e19b8ad1165919ae4ad85eb8a1a2f6c49285eb14c229fc52885fb0cd619ce44889fc8cd71f9c4b08a610f2a37fc0918c2e8bf71e8c1bf8cb08bd724943ca839905fe0d9c2f58a4d0f6a1e8c3d28c97198a0dfa2f5c92507323972286c50d139a17ac4f28bdb124a0e641b385fb165a07cc35d8c730df627540348b5513da0c3c4ec45fb866e0ce419d89bd1372168468645eb867a14344e685d788962aea286c92519622f6c2f985e913b227542e6850d13ca175c06189b90b4e244c03445d78a7e039c1cc82e706120cdc4488b311371171e6dd89c88a1b2f6c1cc82e70a1a1504677450d8a1a26f417383990bd21dbc4ea8bdb16c2171c05f830d03e6021471a45c78f2a0b9c467806300c2012444a85c7109621c40a4870720a1171e3ca82e7119e012c5ed839910b6007419e83108a1b17a42e6806300c2012444a8bdb0f2a0e64173834707ae0c247e28807017e15040a488cf109a21cc38345038fca2e6a278c43d187a1562270c03903a613840c844eb9b560042274c459071d138637d81d289bf141c319868089ab1dac76d853689731bbc0a64475918e0842229c0d50b0a3e6c41d855912c6011c03c805f08b6135220ccaa30ee21dd437186eb14422ddc811440d96c22494678875f224d0f1e37781d2876f115427284e90b6906663ff881b109a1fec20f8198864f3c8c28687a515490afe50a8a2b000628fa138c0190e9d0546100820b00be054465141fd9b3a1ee2093cf23021202e2076c1910df2034405982950cf2137c076834f192607f409390751aba048c1388d95126a2f3438e905c84e3287c5358a9d140e2a1453c8a970c8a31946708f64824f02cc076834f0df2302409341fd8df203b4059834f1812039c093c1fd171d03b6059827101a20a5426f804701661be40c882bf01da049c1e785fb0cf235741db87b8857f034414a8679064e29ac5428a970a320afa193c0d101660c9c3f3829509be06446888fc70bf619e41db87b9078e29f428c840c878f18d45f643b7926a278c38e8976864f034414a84df008e064405986f91712049c70a806901de048c2fd867905ca394c1938a1314e6274c53a432785ca19e448880f3002628544e98a80857f287c51a90bd15390a560598283052a09c6073810904e203ba14ac0b302ee0a0e37c8c090d761ae41078449087e0a0c1dc87c700bd09c6002875d1d0d05de37c8376824f2a1453c8a9d1d0624d44f18bcd22a236245c3837f086e113c73540b381661be40c88a2500d203bc0848377024d02ce059812781a240d2076c6f90cd5))) (q (ReplayFast.packedGroup 6 0x6061d282f31bf6438c42241738d7a0ee208dc5851ce10236058808d023626143628033006a05cc4d8878f13221f9c4d0872d0dce1b4c47c89370f7218d414a899c82e71f8c4c8408d811a26d209fc34f1321046e045899913220d5c649408b82e626d40c0808b011b1f744c8408b811a267428f8031006a060409f857311a233cc08d808b032e1b9c4c241978f0a0cdc62886971311060608d86e5135905ce01a808d133a147c01886450ae62f3449a855f0e5a05ca08dc08d133a147c0198031006a1dc44d6811b136204fc2b988c9119a22ec47c86d10da61aac39389a903021cb44da41818f260c3c4d087130bc63e2a09fc6450c62043418789a082371dc44d6811b011a267428f855f006200d43f087d5136a357419489c68237022c3a9408d811a02c655789ac811b1b14073852d011a16643018e54811b00e44da89a10c7602344668bcd11f224d401980350e5a26fc36a408d807226d44d0863b006200d42b8408b988a1be44d6408992a61e84542408795e628b2032c7d90faa2962031c28104f205540a584a900bd01860fe81091f85013637a804b8e7600e436c8d3d027e14c200fc049003e2ebc021404983aa279404382ad009202c44e88089011a147c1a481811391012604381d513ca26e402680e713aa01844f6804b13b2012437185c6809702c44e881d513ca021c4dc804d01ce275403089ed0c8a273402589e9032e26f40468c5f11d2278c5e686ff0b52011473782d7181901864dc804d139a07544f2808701ce27540cb89bd06b602c44e8808d061e276410b8c5f11d21c5c5e685a916ba1f7408d404d83aa27940cb85651379012e1b781d513ca065c4de859d06ed012605889d100c2018c02580650092013404389cb0116023435a436f83aa27940cb89c90fc61c5c0ea89e51392021c07380b102462744044808d03020d264ec82170d0d06060ea89e5032e33144de411b98a6094a058c9c9032e26f40ea89e506ae075464989e4810f065c4de80871f3e2702043c37913a20dbc4f483490f6a065c4de81d513ca1bd4043808913920d5c1ec818112622d0c4dc80b101e60cec08d88e887b327241bc89d106de27a41a48197137a07544f286f5139a0f644ea8109138a03241cc83d71266252c60389b91b7627621ecc37913a227241b789e906921e3c0cb89bd03aa279437a8089011a17a43228c69137236ec4ec8c5f17c623a43938bcd0d962e1a1bcc1d513ca065c4de86f506f227645cc89c886f30d241b789e90f6a065c4de81d513ca1bd433e89c906ae2e544e683790162165447489b910fe2ddc35d893f13810de60ea89e5032e26f41bbcf1913910dbe0cb89bd03aa279437a836f1cda27221b7c197137a07544f2835713910d264e489ed03aa27940cb8ba313790d1629b8463110d0c9e6e5853686231bf4106832118220622141c14f00bd085e318863b0b9907563ba833d068627044dc89c9032e03ec4de4197832e085c4f4831113da1f5401c828303aa1c9c03d8de3042e27a418889ed1ea627220eac21713d20c444f687d50b9a0a0c4ec806100c6012c0328049009a07544e586e71ace243c475808d075e2e244e68c5f13a10c4611c87b5061b36c40764283842e27a4141818f13810a0e10b89e90472090e17f837919a628ea10bc1d50472085c4e0824313a20a0c18785a3006e03b2141c9d905060ab64ea82959b62039a141c089011a178c318868511ce1be46d885671399090e121886700c2018c0258065009201340ea89cb0dce324c37c83370d7607cc4a3424380c2018c0258065009201340ea89cb0dce022c04689090eb601ec39689ed062a272210bc6f905fe0184031804b00ca012402681d513961b9c11c808b011a085c43389090eb601ec39689ed00720dda10bc06100c6012c0328049009a07544e5808b010e0ce412141d5939207544f2821716fd07560258065009a018c024806103aa25b4141871d16f627a210bc34113ca012c032804d00c6012403081d512da272410b82838fc61c744f442178682279419b8ee083ab085c4e481d505061dc44f240b193b227b484091150c7602c44e841d59392085c37786eb13ca41d40ea89e9042e1bbc4ec823908de011c59c89d1156e27342f98b0d2229085e10b86ef0d75085e4e082391236367c6c389e504720ab401c816b15c2085c2968294842f1a4c10b42ad8e2a1c6439e8e96842f01a44e241d58dde1d4c4e487e3032f37a44f241918d76068c64c90f682e72674747899882d71064086c7c30219052635c86bb089a0804105843500bd04360a4810d032225243c441498df60642086ca5d03222c5c0c88aa50df604345bb8a36821b1e8c2ce85910b5229b42bb827d14f628244048407149622f40848bc11aba39f2060c58b1085027e064850d112a2f6c492879507320b9c3d2871d0e4a132c04f853f021a17bc0608311061a00843ff881f106a21d435b8349068a124450e40c183e6030404f410d813e14fc4928795073204343d284cb0e4a14345ed82ff029212dc011816b04720d1c002886f0cfa17fa0b5c149096e24943ca83990f4a1c9438e889502d505261b382ff124a0324086879507321e9404f853f09961c9438e850d112a2f6c17389711506409c04286bb03e60c4418681730ffe207c41a887503a9027e492850d0192065c4b8810d14d2) (q (ReplayFast.packedGroup 6 0x3a4a1a7cf530a06001214ec60d076a429a14dc6e31ea6140c7ac86bb0d7211342228b6d09ce1d3c3d8829d19a909de30f8cd50c1a09dc1384181869e1f741878b851bf6060414d8b468d2b310c3db45eb8e6610e215fc69514a21f743f187e7021a3c8c53e8db114c20dfc15f85eb06ae309451591451a1e27f45378d5d15c617bc3dc8b6111ce2912339c3dd1aad17ae34a8a511b621f7407642bf857e1a545288db10fba2ef407642bf81de1a5452887e30fce36c453e8a850fba043451585eb12660afc6038a6e857f0afc51580ef0ce61a5452887dd0d7919ce34a8a510fc62a143f38db106fe32c4494887f14c225a433942bf8d2a29443ee810d0df60afa368c3cd0d9736c4059469594a21b2c5cf83af12f62e2437c89fd14de2e34515866b0ea60b94530830f150a0dfc34a8afd073218bc6fd80ee8d972e7c1d780ec8d7b0afc08646b797d214da147c28f08b11a761798de68d37020c03f826c857b1a6c34e82bc8d6b0cfc584469791762322347cb6d1fa115761ab855c8d0f0144453465f85e60a043db46558caa3d9232ecda90ced172e1878b2f0faa144c62d8b5688f31bf423c45c581aa156a24ac05d0b9503ee06d80fb0929154e15884988a2709b4008879f0f9d037606e917a86cb3d5c06a435f92d61b020d6c1ad0a2504a63938715011701ec0454121825204842ac424d84f24122098c133026209341af408b8e562a6a042c52d0d26021457090d304f2183a042c44500320d94045815900fe171417986b9010a403a0e9c52d03a50d962968daf03a71114349408b81160d9435c81d30116367c1b2c159035e328c0d5852d06ca111422c89970169022e0ac81af1852154c045465b80fa056c2ec45e586921ef2241ca8d14ee120c31880391505149e2de85b90a4e17941bc46599abe3cbc50e463d840e193a246cbcd126a1232129c10d1aba41bc49a8bcd0246293c2b680e901660d6c12945ff9452147c515402b983e1bec015448591ae24a449a85b70b6a138c24245f7896e0dba276c41906dd120613c848107ed012602484ec83e301240f84199809235b2017c02f009206622f7c02f101d175e017804910591266024802f093101ce0178072836b00bc0da45cd809200bc71f4485809212121cdc02f00920e6a256c0490959148e01785228b8f00bc6c042d580920b522cac049185d15de017804912f90e8e02483a287ab012401783d4828300bc02481408ae700bc0248868827b0124017813c8ae3012479e4527805e149a0cec02f03391596017878c8a8301244f7450d805e3802270c02f139d050e01780490285137601784dc84cb00bc13244cb805e1ff2261c02f0fed130601787fa896f00bc3fa4439805e01245634435805e01244134419809200bc4114407805e012440043ff805e012440e4071805e012403843d980921ffa1e3c049103d0146024805086f3012440d437780922b9a1b7c049102d0d260178d84868300bc3f9432980922c5217dca530f66293a16bc8c709a209c215cc61512e50ab628f8ba4853706a458e429985da291a14ac6f707fd085e02d874e83ab2af454b4089811222d20c9c189032506960e080ff026502ae055857c832f164c2bc4193819a0c8a096c2b9053503ee7b780d481e30db41b981691c1d00c63ba8341006102360c4876b0b3e0232018c03103121dc43718d1a811b036c55a408b878e1ae201ac7df0cb61a8a019c6590cba0042018c0fb00620d341908323040e083c0668ff50ee22abc3718a19184607ac096843880630ee407d84491b3e130a017c02f01162adc4d2402f811a261404589a50de200d44d6802f130202344c288bf006100be0468985132a00d44d6808b134a04fc31e877511a233cc017899080632ddc4c4402f811a261401789b5006a26b401980311dfa0cf44c68c25131102c62318c9f068a1b5c36e402f805e2614046c0351bd226b2017c08d1332265401a89ad01162694019802f006202c44c4813f13020cf40ea40b1811626947d08995016200e44ce851901e2150a09fc6f708c6164c0d240f1811a266404589a50dee118c07888bd15b6022c4d28463006a26b40198031110e238c4c0898d06863c02058c039133a17742ef85e913422ecc4d8408d807226744ca8035135a157c31e88c916c2023419e8341132226244c280b118c217742f48bd9136102c60458fa11349023673380358116269455b808d006a2f0431e8994806b022c4d286f3005e00c441e8991006a331483a89311b7626144c4899513020ce44284035932222f404589a50de6268401a8039171a1f744ce898914862654582898100cf0d6417d40359342264404589a50de626d401a8989069e2e2c490813f132900d60468999134226d431d89910116269437980350162265460688d119e6019c0cb8e6c80cf01244ca88bd011a266428b9127136a18ec472892300ce24f44d881270be639bc2a381930f4a1a0c2608298827f02344cc863b006a30345e68935132223943f189b10be6291449740b1811a26644d089b50c76022c4d286f3006600d44d9888513010236649808b134a1bb4058898905ca02343c189910fce0d6459240b1827e324a046cc93066e022c4d286ed006600bc01885870b2a1dfc4ca89811c4e030c4c48b8b1321022e0458999016202345c441d585ca20da0cbc3370d2d) (ReplayFast.packedGroup 6 0x2bac27a84fb091612243c08ad90645013629f81290099015652789f714ae45cc61b404b80aa012c0da8e15062a289202ac04b036a01543ee8b8880ab019c02581b500720afc3c9851902e617cc649833702da0d7411c82e5046224a469a895513ee0b4c02a872303e108c60da8039057e14640b985f30a7e278c1f8416d80720afc3c9913702ee2f82033c03d14aa012c01e81b50f460c547bc404b80ce012c8a28a4e80cf019c0258129021606d401c82bf02e605b48a2895482db1e4c28c85f302da2d8445d840d0a861c9439183590b6905b63c985190be62324473816d0a8a278c0e2c16f0e4a44ba0b6c5f311ce2324062912f073e0ed2033c04b036a44dc0bb8e14809700f409481b500720afc3c9851902e617cc0258067145e25345148c6501e6106c46488d116c222ec67985450a8616d405d841f097a1574505833f043e171c177833080cf012c29f8129036a00e415f8173160a22f44628bc116de43743ee80670cd6276c0778b471bf62c7404883931c3e04b46d44067836a00e415f804b02e62c1445e8bc1025214fc2ae90dc8097012c09481b502e617cc2ae841a809727ec01e8a01025206d401c82bf0f2605cc2f9804b0d5605dc501404b80720afc28c8a01128a27cc4f8821f05ca0a444678769105e20ac8c488c911ae22f42e185b51606449c0bb84bd0b8e1734501882104ce098c24c403d836a1bb401e8b8d009614fc033812900720afc28c81730be61ae421b8543009b22f45e090dc807b019c0b681b50dda012c0268047025200e415f87930a3205cc2f98243038a22f45b089e31142239c49485b70d023974658813b0a0a0e4c07781eb007a1a4a0e2c5190be63b920b6c04b038a019e033804d836a1574026900080cf1bb40da8039068e1f744d180ef062a14fc0258b8d10bd012e0da846f0b52019c025813f0545012e0da8067226e012a033c7dd00cd012e716812902e606d4379804b08de0b1c01c82bf0f2614642f9853f04621d143a3801104aa3cac22e825b1d9642248458923114232ac2db81b302d909560da87a30a7e0b1c3798e2d04621d143a38011025205cc025846f00720afc3c985190be614f477a876d2112422c7788f711252248c36e8bcd1142113c655856b0b6e06cc074816d827605b2118c03904aa1b6c1188ef11dad0b1e0da8e2d0f8a00e415f851902e61bb416389690db2113c1f08567119239fa1f0c1b50fba293a163c6ed036a38b43e286db058e1f5c65d4347836a00e41a39000876b1e4c28c85f31cba24a4491892b13c6228447585430b6a137c263841f0876228c1e4871d093d0dfe6068bbf161e317a1acc41f00a23b9a15dc09b02ce051a0dac1b50a7e03b20e2c1730be607120dad1370f4605cc2f981b50fda2e2449381c58252106a0dad1370dfe05cc08687a30a7e049c2f9830d06ae164409482bb01ce048c0da8ed3048630940e241b58a7e04343d1812703690aee15a81b504850ad61888b6308920ee2121c9f31452159c4648c64836b17cc0da80c3018a27ec2f78567125e2c8c15a88e70e66138434141b58be606d44fd851700e6313a0dac2e50be62bf419d853b12ba0c04474893502de0e7c15a81b482e714fc37c8173145a0d64076913713fe2c4c172833b14a60c3415d8b25183604a42698243178231921acc3590aba294a1acc1731fe205de01c817682e71be40b98b8d14a505ce37c853f0f4603b4493820d06a20c440b987ec85fb10ec453872500a10aee29f80e7057e17a428c82fd15221f7437c8b89171a0aea17ec9ff151214fc07382bf0bd21ed4076830d18360f845de8a2c857704a440842a5854a302433285371f5504661978c390231090e45e887b1bb1063e02b87e10b460aec3c386ff031e2b341ac82431449063e02b8cd30fc2168c3c382bb0dfe063c1ae421b8e6a086c201423b847636da154c50b00a222e2060c0c101cd015e15480570b220c3452d405785520bf40938a790df22a940769137140e03cc52d89b7151e015c4648bcd16c224d45f59009184a04241bf915085fb2adc17e8a790df20aa450380f314b626dc547830d0b3a039c2468056861b3c6418642a9861e00e41fc8a07076a1be415443f98df216a4154c2a90f050ed62c8859d0b8229e41bf83b514d50b0616083f8876b1be457e8a35171a296a17ed14514b50bd600c84671f4d095634d87d2838714d4471415188561ae2099c2f51db504a617e810185f618bc0828d5d025214b46398133020225ac3b680ef095606240a88004825318bc17d81051aba0424077801b021a1dbc0e18087013e24cc37686bb01da095433d81291a91070e31782fb020a35743d183b50312070a1dac10919ad0d3e3928376868f1bb439d8dad1a7a15ea17ec71d03490a6e05f80c50bed09de544813514e5073e50b8135142506965458a75026b18ec318810d00720afa099c1090a5a1de43b640ad973616247a985031eb204d47e783ab19aa187c306827704f202b422c80cf01fa0e242028401026502b62c4852b087a116c14e8e5109de19740568488826b162409a829b14460bf40d280cf04ee0ed20d2c5890a063d64523852b0aae188413b80fd0ee60cdc1a381a5039e283214ec4651a1104d61b3829d0a060d3c1aa8045026a0ed63d881fb16d904d630f827709de0ed47288135087a03f21dac0cf08b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2941c841a783860e0c3db81c30706263c1c28ef50a5a085c0d341c38596070c1408271118e310c80389df099e360c708875085bf0a0416b41c385d60b2c06a82f9062a263c1c081c30b0e0fd416f871b085610bc2578eb712c6156465c857d0ef60c9433b868d213d070e18a898f07020dd417c82cb022e0f440e18b3f17f2357408687990f7a24cc45d87b10bba1c64249884f0b69070e18a898f07021c6402b8315131e0e0417c80d505d60b2c08b83d1095210ac2578325021a070c524896f0bba124c08b8793066628a42ff8645159e39e2199ce1100d1070e08680570f260d9c2cc85a102022ec40e18a530e2a178c5128727149e2504164432587de0fb4007431581aa1a4a17ec0c100ad0be606a869303a6263c25783810e310bbe2c3869085d70b2c47180d50cbe23ec16b81ae85bf260c72342cb85960b4e29681d30962176c05e846a8597021401c8e470a5a210434942c98c6a147c3cc8e8f127221dc2da85b711d624d430b8013059e1a0c34081651af212ec423836e858f01a451342c58aaa2ba42ad42bf81de291a158c10d15450a8e24d84970bed0a163d8871504f23352141c2eb0981099e1f38fac84cb3aac42241dd83ba03c2131c7d91d562f9c5a042558d9e1b4c3568454849f1f643d58b6d164211241af42498e3e0dba121c89d0a1908fe3978576846b018c3894233813e41da0d4cd27215606a40bd8014845f14048358676835f3b0422686c1040e0c7c2e24175813e3c0a05ec2cb035e1404008406384fe09e40318011094a02f4141411782ea045a115c51116d9074e1f1889a83571c8c276414f829e0e2a0bac2bf15060d0c4fe8175006229420d0cd65083212b20bac2bf15060cf4515412f81ea150208cc6af0981045e15f8e74815311647a48c8f05060e3a047c355019604ba02ac2f91a2d00b63778b770f6a2adc377822f0152023c0d5813104fa0fbc1f581a10f8a0b2c0e983d104721b140168175061e0d84527805504263e3c16f847b08ee1a9a02acbb11c860ccc02a888f10ae15bc079822a80ab20141998889111e2f6c4678857211a109411580f3022e115c45588af102a010c08c89050176015435984c284571dd45024175956e00e411a41319632118c29b8580805b1bbc054808f07d644dc80f91370dde023c1f5802c81531bbc55b8be51b1e1b643b08f47045611740d581a107d608cc0548f9f02ea44dc022813084671bbc5bb8d8f0dde1b643b08f47035606841f58ab717ca05d4022913708ba08ac377876d014e04c60978131049211c435f417587d608bc01c823302ea08d65268a4f144a294452982fb13ee177c57e423387d60fbc01c8818846300f402b41d38dde1cec14a8d8f0db20fbc115877c838724a44918c8316b21ef412741bf858a0a120dac2010de23b1a0d1c1d10b95060e096838c82e71e3c4748929126a05bc34087a504ca13142b8415795422f54503414994d214640ab40358b1e072c01a41278e862112081c2e50561032624b85e70b69030601e8db1149901a60648a0f0672295410f82e5061e043403385990f1e0bfc3d18e2f00d2100c07783d10182400406b80d50f6e1a4c0c184450c32185436082790b7e1c54835815e81af0a046938ac504e1032603386fb029103060e9917c80cf00f452640559462030c501404b81ca03f201ec7a30a7e00f41878127021a168c5a980ed061a012c02a82bf01ce042406080ef00ce018449980c91449019e3938d8f049231ca02ac03d0b460c3c186853f009603b408691370df216b42f480550206035c843871d00ce295a06bc03d061e14fc37c85a301da0c3402585e9226e289428c8b53066e24a44f1887f05ca27dc8b880c30d15019e033869280ab28944fb85e918d2293a026c233046a0b24621404b96ba03b201ec03d0c5e0134025859117ae1be435d86a50ed900f606b810b009a16440258b5d008e05cc0da803d030200e415f81c30df2187422f913500aa0bcc29f838b23261354349416da32623ea06bc04b007a06d40c080d713ed019e5548536807b035c026804b036a00f42c888d4807b03bc0b981b500720afc3c985190be6019c34084df0a1200f4494892313c6228444085430b6a180420f82fc807b05cc284850501de0134025803d14aa08fc39289550eb21d541bb8b9d05da164437c83d5008e06fc507848f089e105a033c7930a3223a447389e31176150c80085b5086e124c1af405587260ed2026c0d700ce06d401c82bf007a04a402680ef0a3201540a8c6f90345035e5d3804a80cf012c5a581b4809b012c0da818106ce04a417f8039057e1e4c28c81730be614fc0338ba7009a22042a180d711922f3449288e902de40fc263857081af14fc86e40678a7e06d401c804b1336019c3d1818105e604a431182bf02e62e9c37c876d1a7a05b485b871300be054421980a9029e020406b4067809606d40c082f3025200e415f81730a7e019c4cd87430e8200441f78ba70df21db40b686b9178e10b40aa416d8a7e1e4c2f983930f4a1ebc494406780962e9c02581b503020bcc01c82bf0a3205cc2f9804d0a8a02dc0338351041a0c92033c1b500720afc28c853f02e617cc0258181009a151405b8543086e1e8c01e81290c46011c03387c521c21be44eb8cd9167a23244738681149e141462b8c0c80cf458c1798b290a26) (ReplayFast.packedGroup 6 0x1e840918069026a1bb485b8191010a267c02d83c305da01dc3ea81d101423e144cd80df008e3cac2ee81eb089e025c2b48a4d179623dc2ba8bcd0042108447484c714ae1acc2e3407780ee0c440bd40858f120c6c03b407b88de00e40868069026a003c07784e3126a2f342af8ab700d204d486e4077821a01a400780ef066e0d4c4c5823a80d300dc52940618dda0a9201fc7d5006e003c4464037831e00f45268599031e00dc55b8069144900ee00787d5034500568008056801f01dc00a8057001e035c080859d0619005668c800f807601dc00a82e5010a01840078a4f14ae29540608a53141e015c19c89dd0caa23e41e88937165e3ba4086403b80ee005417f808500f6042408b803f05f600ea01fc07700f6230401f88b7046101ee2ce8077002a0b940308085001e19e403d805701c2045c0578a4f05f6295c52a86ab020a0d6c06889f6820b003c0708117010a02bc527851f00c2295452b807705f6005417287870faa279c08640af86ae2da203dcf19018101de00a8061031e01a401e87e700ee00fc1ab891880ef01840c7801500d201dc3f383ae80ef063c01e8061002a0b94042800f0cf2042409184c8802b01dc00a818f007a29342cc8037144901de00a818f007a0c3c086808500c2003c0578237145228c45178a270b3224c478c86e31416087c66f862f0c8a045c6d08d2f16e10056007807b14ae289403b801480f7003c03d808501ae043408280e100ee045c5148a2d1d1e11b449a86cd13e504160828057123a040601e810082f71674076417783ce19a2082c057007a36c451340d7810a018400787dd07ce2ca2042c177010a00f406b408582ee0414042417782ee0414084811700c2003c33c812100ee2954526851917c105de08283cd0243019c02b4105820a11146d7410588b23bca068c0f3042d018655b8121007a015c0c780610faa07840308121007a015c3ea8d1900ee0412030c061024200f4068805680c3048401e805700ee063c08481170d3e0f346ae803b80c200ea090c085149904164bd835d1dc104060078d1081af346402b4085801e299c68c80158e3a015a007c015010a0f3c007801500ce063a042c085001e005418780ec815f1f9c4a74085802a063c01e800f007e25441634015802a02bc0864015802a015c01e800f010a00fc0c08176815f005402b803d001e021401f87b501d9021600a8057007a003c5264015802a021468c86d0810b1f5452080af024e1f3a00acd19001e042408b801500c329342ef8a528077293489b841a802b34640078109010a00543ea8a551bc214c200ac00f0212045c0868799010a346400a8a4d149e29546d580d7119224cc25f8061089e1c9c01d40d796c22b94630408581ae003c0848d1900ee021451240d7801e04243178d5d18961f5405787ce810b0b94042802b8faa00aa042c6c5022e0434042879911e224cc83740af8e820c92042cd5d0246045c086879904a641bc5d8893513c6185c6418bcd0cea0b3c52781b10ada2f44194403b9c2e1b6200ac00f02120a0408b82d70f5234643ea810d1286003c084811705020b5c3d487d5021a1e6446384931dea277c621853d0a2a1b1c49988bb0b7a04ec85590071f0e27d43a885910d11003e0d3800f0e4e02bc01d85150a5a045c06a90ab027600540428f5917f204344bf88c70f3207f42498e191265021600a81a700760354855852d027606a408b8515015e003c02b808501ae0414463810d02021e4c393849302fe16f2042c1a700760354693852d05be06ba00ac1a700760354855852d1a4e05ec00a819f05be06a42cc8b3f0d421a8c3f380d71d821334463403b8d2604840d3898f070e1c64215803b1d32379201dc121131e0e1c38c842b0952124c77a808505e604ec01d82c5022e02bc00787270bba18a45fc810d1aba1e642dc817f9d721ee201dc121131e0e1c38c842b05e616642ac803b187904860d38693131e3bd40bf81c3024215642ad822f0b3209c2117c22f17e10486220812100bd09c6042898f05e6153c24a8afe83873bd40d38693010a05fc4c782f3187a168401d827103860e3438c8b2708561552042c08515c109c65f8880b045f1e9c6948cd4838709e402f844115fd00ee4c7870d031e0bcc512803b00d105fe349844502fd06c61e2833082ff16744b140af8a5602bc349852b0b0e11144b140af8a561a4c2958ef5015e017c177817f001e263c22084a905e63adc147829d20f23c9c61e861508d2004407f8b1f024e08ba0bfc0a5131e12a483640af8a563bd42c381a704f202bc2aa8ca10386048622c842b17bd02be0d3852b0b0e02ac1d9827900ba02bc46f845917be2b8414f842f0c5215f42bc8ac102421a343c340af834e14ac2c3837d015709e41c4838d08b22f7c570842f0155003e62180d50e2a09e434a8459001e161c3898ac30952258c02f400f8e2a1a541bd800f050a0bf2007c7150d2a0e1c22c82f3034e310c042827f04f203545a382710ce20b2c2d080af001e30f40bf81b11a160042007c695034e310c06a871504f2021422c8271059616840578b470ce20e1c13f82eb0ab61c4c25484af00be469400742eb8d2a2b0c22c42cb9eb22b0c2aa896f09a21c4a138c5990c2a2b0c2aa42178a3e450c2b6408584fe09e40428f610c1e004427c8c5d0cb60e1c76e41c3931e)) (q (ReplayFast.packedGroup 6 0x6600c84691e5500be2ef837e80430084017406d8bd201b2046c3dd043501ee046807a825f03dc09741978a5e13c20c7c52b08f9032628c80c88107020c17a418180ba1a3a0bfc021053505ee46583068047008c2e6416b8dfa080a009c7990025009601285c6807b19b401e4157804607c20aac6fd191d054637781ea82970f8c3df411b8a56046a00ec2970039052681d8066826b408c1584129955a018a091c43f088d04862ed811681cb00fc05e86e701c904363cd87bc800b001472c4109800a0522083c005203d041600286588203001424140ef800a0a62024c005009103b600286c281cf00143f540e5800a07fa070c0051c41035e0028ffe81a3001483440cd800a409a060c0051f9d02f60028a1c8177001454640b9800a25c205ac0050fdd02ce0028a9a815f00141b14097800a1fa2044c005154101a60028a7680cf00145344063800a28ca02bc005140900fe0028a94807b117c0cb403b800a296201bcaed188609fc0088537108a00da01cc0050072045c53b851f0906006c5508d590b6900de25784f701fa160200fc0051b45006e00d89af00721e4200dc005006e006c08b87931e46007c044898307de2a8401d803d05e62f1c1c4814b04f2017c22186c1041a3fca01ec01b022e1e4c51a80050036045c3c98aa1067a007c791873b03a900ee002801b022e1e4c791801f0e762a5c55086e515ee006c08b879301120e9452d4037800a006c08b879301123c8c00f898307de00ec22c838b0e762a5c55086e5006e1dda01dc01b01123c8c00f898302aa001400d8f23003e1d0404481170f261cec4638e97152e2a8437286c1040e2bda01bc00515420cf452d83a5146900ae11a8714803f006c08b879314b6001400d81170f262a840448f230e2a007c3898063170a1ba200fc01b1886022200dc0390172006c00f815b05021c5400d80390172007c0ad845902b2054c01588c70ba244243fc805f002210c46a6401f803600ac869401b8072006c01d803c803700e405c8459003e006c47d807d157e00ec01b401b807200ec52d801f007202e47a484ab1636006a00fc0390172116400f84b10e220e440e980390b9e296a00fc0390172007c2ed88c700f9007e01c80b908b22f7c280848700fa196c77f80bd072209fc3b28209016a007c01dc78f02d500ae2e48713007202e401d815b0b9205648688039017200ec0ad85c902a613fc015403b8b9200e446380b8806f00dc01c80b90076056c2e48b1a807700e405c8c43007500de01c80b9006e00f600c803b8036296a01bc15902a614e42598bdf20f2017c25080108057247c26b8bdf00bd006e00d8005007202e4550802b03a60f9445881070eea0cf40188a348057001401c80b900762a8200dc0390172006c01e802b006d00f630782d30c16093201bc039017200dc0028aa105e61ba201bc00500fa00e405c8aa1016a00dc0e9803b95aa1ba201bce61121900ae01c80b9030e007c48680e515aa074c05e86530b55007e0028aa10eea007c0668156803f0014550833d1469006e03e80390172176425584b308b22afc7a48a5a802b1e642de400f84ca098a002c005002a1f741878039022e1ed46d8803b001e03bc2ae91450df22e245c6827d1c86006c02b8b4f012e177400f8037005628a44a689f3146230dc63286b30d6223245b088bb1f62151406480ae806f0c3c002803b0c5e073c0d2826313a609da015c00523320cdc0078b8d1c860c3c3b785ed003e1ed413e801b00ae2d3c2ee855d0072045c01d80ef102200ac4fd8a1314ea030c5828b67100622f40fa81f7072e22842da80b3022100ae1878005171a1ed413e801b00ae2d3c2ee9199066e003c721876f0bda007c2ae87dd0072045c01d8bc913e2280c729802b119215a422786650dba07b476b402b8076003c0778b6117b622ec29081d70a8a37d4064829a803f00141878b8d0f6a09f400d8057169e17740078e4323320cdc2ae8039022e00ec0778a5f12b227e46b48a111a66289c2648a6718aa098c46488d109fa09b45ed88bb19e6063433f8df50aa616d200dc00f01de00f40948a5f13f2289c0338c54802b36c408680ed001e03bc1eb80050df226dc8a28357162e324c02b803d0252297c4fc8d330f8217ec08b8a27056a006a002c00f01de1dbc01b8069002a00140158239144a293c17d803f176227dc079801f149a06f42fd82b10072045c3ea8e7700ae019e04f88c8803f03cc3a58afd018617c41ca8397003e0aba01fd137005500ee00780ef0ede1e843cd80ba80571b2c01d8ab714aa0bf4362802a8077019c02b86cb00720302015c039000a00dc015803a800b36c40028039002a293401e803f00ad001600a8037001e03bc00280d1006e1bfc0f240d1801e00dc00a80ef000a240c06880e70da22062068c015006e003c077810d000a240c5d8879b050e390c13940c1802a00fa05dc11700720ac2059c145054502be05d85c68143050404240618072045a00ac0150df20d442518311041a2d4409040158142018400a8db101661f545c4803a814301846d880e7012f003c0a8407b83122f5c22d81ad166d01de5e6817280c301ec03b83cd00c1021629385e10b7101de03b8a4f0dda015c01e808506a22e545264085824214ac0a6876c80f7293c03bcab70242157c55b803708de003c077807b022e) (q (ReplayFast.packedGroup 6 0xec5a78ba9001e2db426b80198d82014c0f481ff0ed9001600082b1003e03d40444001816600a4033800100c6006415f8025000a02d47ab8207086e007c0448df7007624d46fe89e31ded001603b80b30052019c002800100c60094050807f0972040203fc4b900fd02d603b80b30052019c002800100c600941108a9300ff3b8c034851718c2039445e4025817617742f980890f620eec01d40198002018c17987b5005201dc059801f01120ec45bc8bf7016a177400c80250eda2a4c26a863d0475009605d863500ce14643cb80691dd224d44998025105d00665fb8067017606fc0f281ed00d2017c44c820f01e6193c02b400181420014014806701661e5c3da8001057e007c04480c101f201fc0d3876d08b21bbc00c40f985fe1bbc078c6bb0d72246c3a684d70f4e082402c817d042207a41c740e58f2e2d6441587030f71000600080a1800a1ed4378801f01121ae405080b50e9902860598029000a007c04480a11c6624d443f86f10d7607cc35c8145181e3e7c031806700ee039447786f100ae0d54022822c81cb019c0f980b31c6624d443f87b50de223bc02b8c831126084c125833501d210fc4cf808f838e023a050c1450de21ae460783d10de210fc4cf83bf07ae0afc22c814e811702ec05c806902021792002c03b00ee00a405080e5000a035c1d587b103da079402f820b1775001603b802901420394002803f00ce02cc15f803b01ae1e5c3558d4912660bc444a8935105e38ac64183d7017602e4390871f01e226ec1b6826904d61434260808b027a17d40b280f881e30f5c3cb83930f6207b40f2805f0416060412e837302d2022c423850d01e2088c77e40f98c7e141c5f140e5816600fc10b8066814300ec05082bf017a02cc01f86ab000a00a4033879700ee02ec10f80e507a20f7c1ee81511706337c4d585190a3a146c28b863f11ea23f421c843500922f6c47f8cf3116620e424e825d03b21a7403181051a0623bc07c4151807e1b9c05e40e5817a00fc10f80b319d624d460080e4814302f4059803f000a1b9c67b40298052035a042c21f15bd00a601d80b30f2e02ec01483ab0f62079c31a8ab71b2a24d46008479007e02cc7b280bc805300a455b803e8053028401d87b500ee1b1404281a503721ec431383bb077a2db41df83fd081211342ad802902a2015a014c063034a02cc39b82bf0f2e042c697802903ea0a243178d2b126a320c1244085817618d405987370d561b1405082bf0f2e01dc05c87b11b2a0e4c390871f13ce0214499424987ae0cec2018b0b042601a416681ae81430afc059807719aa0f0403180a1007e051400180bc828b1bc46a140a18176079c31a8cd5051a17743cb80b90d561cdc38f8c591266225445d88ff0142233c38483d702890886549810082f707b40bd41778a561614225883b1eae258c1e0845300ba08ba058c6ef016104ce0d3876c80ef01dc01d408b8e42092203fc10100d202ec15880c118b217742f7407781de01dc17182e500c6193c1d2834d0c7a32f40c9805b01ae2eac3d8807f044205da03bc2e500c601dc04583c101ad022e07782e50116018a03bc2e500c603bc03b808b97ee035a03bc05701de0b940318c25017a0cfc1d282ed017602cc2ee8ce500ee2ccc158808b0e4204cc164806909aa14dc11dc187223104ce0f6807d223204ca03bc5dd00ce02241018061034e0ac417280bb017201a4080807718c905ee0f2805e82ef2784161817680ff01fc0bb817a8443057c0f24217817618d428c89e6837f069c47141af83c206bc00841b98f561ea40f28b6c810b22ec47f80850b6616c40504085917622541b8870904d602120a8c59f179d05163b385b306e5028638785b504d6149405040f5966600ea064c8ab115e130c1108406805b00b451240a98a6e1adc8a58d26813717a428c8bac81071ae436086fd123500b6031824d145a018411d8aaf0ee20cdc2a88105145e1b8c02281b5027e2adc5148087144e177c041809b14621e74016409b852a1cec0e08ecb0db2091c2278606805b09340318a2d155e28bc3b886e304761544082804501061ed409f8ab704fa289c0438a29066e08b401681b502aa0d0c0308a31037e03d404d8a228107020c228815081370114054825b089209d400840258d661ac45b088bb189e318406481110136009207ac5df03721ac43598217028a03d42db86971ced085e2ef894d096e130c41888ab042e2d8445d8c4f0c02031a10bc8c911ce3a0426f8aa683730bb42ef88cf1056085c41788c911ce22f407b88d70c0206e2129c28b13050936126812907d2334c7e3424d8ee2018a11dc77500c508de28c8cf51cb908d6262875a805f18c401742318f1e165203dc58500f500ae621802a81931e7406440838e8a020a117c5ad0c51086e2d6862a841316b4312415f8b5a057a0b0c5ad02c1080e2d6862283ff16b429e41fd8b5a12d208bc5d9022d07de2e9811683eb175408b415b82b6045a0f8c60b022d07b6309811683d7172408b415382a6045a0acc159022d079e306811683cb184408b41e18cce045a0ebc657022d0756329811683a3194408b41cf8c12045a0e1c605022d06f63018116836312c408b41af8cc6045a0d6c4b3022d06a6255811680fb01f408b41a78a66045a0d2c52d022d068e3d1801b1a69067e3d1801b0f49) (ReplayFast.packedGroup 6 0x1bbc23186dd064e23b2043c1bf004e2ef404341bf8eea00ea0b5c511089205aa0dac7990c8e13942da41b3834e07442bc417983be089a0b1c23502c505ae0d484d882c70aa43ad402580fa00920a7c0b70235052617482828247113c59541058f721c9c14240ff9a5e30f4274409383fa1c6a043d0d5007501d631b843880e706c40fb406d8dde118c795402980ae00a44bc8062806f06a438c403580562b52016c3a500ee36ac0e9801102b22f1a013c02d00c600a40828107066e0114013808900da0ac403080730292146401a80bb00ea04fc37e80870126425415f800113061c5401b8712812700fc35580b313061c5438980372252095c12c82d90cf5021e0e080fe80eb009c19b8107020a00a4016806d056201cc01a80bb00c202240a485e90036018c05c810b00d204040378e5b060a1e94655892503662324091406f917a2d844f18bc111ce071201ac061008a072c2d287df1a8e00d40498b49030e086c33085111e1500d62d281cb1a8e01bc01a407389220412036c02d00da0002037c187028501b60168027011200a40828045020e0cdc036862f00de177437e8ab3029217cc2f480bb022e072c2d2888302c63f940a7806880df01b4013802d0052041408383370dfa2acc0a4806f027e021c080406f8dfa2acc0aa80890f6a006c022806301720cdc01f872d1d1a0afc03787bb07a201cc05d8097020218d42c98075038e05ac02f83fb026f06a4857407588260ea40a140738dfa2acc0aa8045039616940bc811700be271c09b807500d101be172893512663004492872519e21c8c3d2836f06f20c14454878b026a108c3b1850d04461b52036c701005a009c04487b50036018c17280b900520414083833700e6157c09f803f09221cb40a487b9126a24cc4f18c01124a027c3928cf10e460dbc1bc884710da22a41e4878b00da02ec2f980e7060a0c0c09a87630a36143411181e30daa09bc0378454826b278c4178f550a9101b615f88bb0e02045c28c85e911e201b42a24073805a01a4039813502c700a401680270112018c05c8105020e0cdc0438491007e052428b85e90462045c15f4135805201cc2d28105008a0cdc08381cb169200b401380890f6a006c0318087092200fc83581490e5a3a343dc82bf1266026c08b4073820a124401680bb00d2009c044801b00c600a408581490a2e17cc0398545224e0c1465587a517fe0202013c107036a2db401681050052009c05d806302160cdc0aa86fd15662ea402f8149026a058c0e387b10bba07b40c387990c6a351c123859301d201a473b85ef179a020486b41b5820a1bf468041438b2601146dc8142804f1f94013861b04561aa20d5c27917be074c0f59048833b06c40e9418583da079409c805e8303135c1af800082cf09fc10240d78112018c15f839900c2035c5aa83e90175059633987b9033a1eea0a8c007028d04e616d83a704f20a9a08bc1cb01da074c08b83a722a5045e0e58009025206a47a4811700bd04a683c88c7002201f40eb81f681db06c45ef88c701d9042639a85ea819719cc59185eb0f71028e051868517c6239439a873316b21c9459181aa8147068c2fc892c810319cc59187b90e66138203bc73d021100b619e8105019600a40838337005a021c516402d819600b455b8148805b0cf40148105019604fc5148af3020e1bdc0168a37010228d400d894d02160cdc28b85f300e605cc6308bcd00ed021e0e585a50145020604380810ee1021e19e8107020a00a4043814881970cf45578a2e81031b8c06586210101032e37181070f620efc040408f8756079c3d84087810e1dc40148105008a0cf40168a37020e0cdc3718129010204fc0aa81b5011e071c5148d9f087e01fc06580e91f6e004c0f6818a810f00b451b8727170235cc37b813f0e2a28a43b8875719a605540478083145a021c3d884370bba20fc3404081805204140408106809716946a38883009604dc03a41238a3e177c712854501d20f4a08bc15311f6062c03e80cb035a045a051c0451a8e09ec0da80a308ba048a03ac593008a050c07f81390022012c0c28074829f069c0fa40ff81fe050e2c9827a827b011437e8738826f011437e850f0b4a351c27988a4821306c438940f98f6207dc0d48b6c81eb017c0a981f481db002403e80e5836207540fb40d991ba036415c40b5874e0ea446e40278fca442c16d8026814306a40fb4093826e234c351408f877e267a025ceed009502060aa899e80ff011421f808f02d501de022822d086e3034227848b00ee020427a809280ef19f422840658dce1b9405e4053837a06942cb40298aa2018c19d8056804b056c0fa40098386073c02f400582b2075c1c5876b03e9000601d8001003e334c044400180020ac400f808900520004158807700c202cc3ce8005007e1aac390871f00a6157c05d8067021223d43ce86ab0a3220bc480885510ee20ac45e85df0e5202e48c48545004a18dc31980650012002c24d841d0b761c3c36a81670556050a032c437017210ec45188a71152014422a80c5195203b403140258a321e742da811109360092029c0bb00ce177c28c803f017201a408080e123120a4446b882b022222f42a280258876059c343400580020ac400f8089000a1bc435c80650e99001600280010562007c044802500533d4c01d402580c2)))) (q (q (ReplayFast.packedGroup 6 0x40449780ff0922019a07fc5f3033501060ee849100ce010402b81dd0112018c05d85f301860b940bc839f00360ac401f80b90e460ddc1bc806b0f1624d44f181350a96146c21d40ad8be61c8c03fc72d06de0ddc1bc806b0f1624d4600824302690116173839902f101060ee80890e46077404480b900c60ac405d803f0922019c17280450036042c020892316b20d3c0354041803617cc396872501ca0dbc3ac806b126a320c0208199028a18fc20c822507ba0cb2020c6410082028a035c0ad00d5011600d82390e5a011448389330e460592022c01b0be61cb4492872501ca1c8c1b783790f16011403589351802227428680ff026a1ab40bf406b83fa064421c4045808a1bf41aa823900d602b41ef82d5126a24dc0ae8c831216084c197875b04ae03a4282820100fe04f20d2c175057d05960fe872502c9058e21c82d102c505562c1852b03960d548a980d8804b0e9c0d58d2700490396392872302aa0dda008c1c501ca0042055c1a5037a3bd43ed405980b202aa08bc355022d012e1aa81cb0095043632683db0219012e37e804a8143069c05040a982ce0f9c054884504a61f4a0b2c37705aa05943ad420988b634fa102c1f30309080e172808483ff07fc0044195813e24cc44482e707ae05d408c82b30329006600c8bdc80df00640374135803204d20b2c01902c907f600c86728103006404040cb8032032a051c0190145035e00c832a81170064045400f801e035a0fbc019046d026e00c809a83cf003c11741e5801e080a01cc00f0071023600c808c83c700645c141d5803224520e7c0190909071e00c8caa837300641db4021803200820dac0190ac1066e00c85ee832b00642eb419180320a4a0c2c01905ed060600c88f082f7006474840e7801e039a0bcc019060105be00c829082bb006420140e1803203820aac01919e1051600c8be2828700642b941198032066a088c0190221044e00c8348820b006441740ff8032233a07ec01902dd03c600c87b8819300643dd40c5803216d204bc00f012d022600780888183003c31640ad80322c8a04ec0190c920f7c3de407780ee13aa048c00f0032022403380bb0be6040404381c6811f006428c8118810f003c04480bb0be6040457e8068809f20347b4401b80320e842fe80c50601006600d800f810e334c007854d010e003c1dd87b1040a021c00783bb01fa1ec42ee80f102f20ac403380bb015a02f405c85190f3218d400c80ef03220afc37186ef07ae0854271803f0d5e1ab449a8933127224ec10f872d19062f3460088bb11d61ad477e86d30c0216dc04e8195036a01240648255056e097c897401982f2019c05d800f01e20ac404386350a320eec3d885dd05e614a40ae88bd11ca218c0f980ad017a021c2a185450d0610dc05b8d9f009e305401f8337069a087c02b81130481003e043800f1ea6003c0bc80bb015a0ac407e81e7012218d4034851f019a023c3cc808707561ec408285dd19aa24cc0ea8bde801f05e404380c101fe003c12780b2801f05e403380c100c214640438b4f00c60b9405680bd0f3a2ea44e98b6d007e135c007801881ff2eac04340c182f2019c03182e5017602e405682b101fa024403481010182177c3cc8349138e07dc01f40fd82f2000207cc0690a3e02ec6e28066818305e405681e5019902b60438179015a0ac45a78ba916da0eac2688180815b05e4000808719a602b40bc81010176124403380690182259c63280e900ae1bf4607807f0d7103c65998086818302b40bc8067020202ec03488c9179a24d460382bf039e0612056cbbd03c605e404380ad0fb206e400040ad82f20004048c179012202f42af82b10176018c05c802705ca02b403380cd03ca03043cc86350a32177c07886e303ee00fc396821f0f722e0c201893512661ab41ef8c83180222ec68186d302220edc0da809d019102b60bc8091019a021c05683ab01823354310827901fe046a048c1790922019c15880bb00c6021c07c803f0e5a03f40f282bf1c1224d44f1887f0122021c0a1815502f50246033809100ad03f63cc86350f7224d437e89e30d72303c582843f00ae03f403f40f9892205e405d80870de2051417086bb181e07cc29b81fd02f606bc07c41fd80ce0d1401441ed8f3218d458288bd193607b20dcccfd160e21145a04143810e0d540dc87b1077e102c0a141e982621bdc23181e1079505e60bc81dd0062021a0f2c08703d205ec0f281fe83cf079c04384910f622db422681a9063107de37788251b3e1aec39e8449087e246c0fe87188123030c04888ef072607da102c17b1ed6083c0ae843f031107fe0d581b117bd07de3d881f30bba10520bcc1791aa21dd20bcc08703ba0eec0bc820d0696062455c8ec500b6061c87f41dd804e1dd2039c1a7035e01ca0e7c7990bbe2c8c0658849039d05663cd8e091bb636dc17683d703b904c60d38b1902620a542d78f07035a0482039c07303ea056400841ed8dee2f920f5c5af024106160f48185010d07a663d8086811f023c0434179810e0eec4324003800605e46ed41e399a6021a0efc63700821a0a0ecc749024e15fa08cc8f10232233a03ac63300e9075e39d8f9f0e2a0b0478841d5892633220e7c51916c222ec2a282bb0221071e0408682820f1dc43ba86eb020e2ef450741c582b2075c0fa41bf8b16) (q (ReplayFast.packedGroup 6 0x2b6c47380eb10b2077c26f81030831006e0ee8089000e019c031800900060b9400d823900c202ec2f180a907261c8c0c2815703ed005605481671e9207bc7534009800601840ee800700ce146404480bb0bc600fc03182bf05ce04740229095003602fc3568009017a1c8c011400983ba02e401f86af0d5a132c42e82390039001e0ee8089003e07740018061017600fc003800900d2018c24880bd002a015c65f8c79040500560ee80030176018404485e309220f9c031804d05ca005406a80179a4e01541c98204802b167c2258c1712c6079c02e84d108ea1b02004c1dd0112007c0ee8063000614ac1728061011202ec2f18693088a002408d85851076061c0cb40098a561a4c2228e51016e05e41c980a8800f000c03081dd011202ec2f1803f00c60afc06882e71252248c450800700d200e428f8493020a1aac225835f0165001e0ee80890006018405d85e300c60afc0a78044800b03a4780400383ba0ac403180b9011200243628003000a0d9c00a80690c8a00ac033871d01660b94003801b002d00ae55b8008802f1c042f485190d8a03c43918725126a24cc1e383d9020a22ec04d884d0222031444f8427031a05444144015805606fc004400785ca006c2f485190e661cd43958727013622244998119021201c442480e51252248c08288a1022203140a38427000e20a2002c00903ba0ac403180cd057e022404f88890de205d45ba8dda8007077400080090056000c00b8f4901da01dc0e981ff0009000e0ee801500d2002436282b100c6022406682bf04720b9c04f8889126604346b281d500e20ffc430884d046636dc00181590ac6041444b4015805619f40ee82b100c602242af8025032a0afa004c1dd0562018c05c8089007e1cb400a8067008201a428b8009138e1c7432285e9126602cc07388bb0e461c941d080c506de124c1e490af05ca136c0c0849e802f070c0d480ed025100260ee8089003e077403182b1002a019c0208043057e01a428b803f0e5a00ac33e80b90112002405e806505ca087c046801b03c6057435783df002e242449489350e4a03940ea8162802f320c6008d03025e1b4a008c1c302d5002608b8139001205ac7a4805f0392054c0c588fb1d42005c05382c30021010e034803f01720224173809f073224cc0868d6503aa0684494887f01c20c2435686af017e0122012c1d1009e01745ef81ad0362074c012404183ba00fc0208065017a01ac2af801500ce00ac031858b00861464158872d01720224172821f011a006c0f1815d0d5a1abc1ef804b0c8e101c21c88af02560392025c0890bd21464158872d017203c40738935073e1c8c0bf83790f1604d2021c1dd0112007c0278043033a2f7a021c1a7009e0e9c02c404180d6077400a803f0056018c044804b003e019c02b8139009e1464061823905621cb433e80b901120b9400d80410c8e192403683ff086a10e4429881301ca06ec02189291246185c0a180eb022901b611283dd02b9013e0d381d10012028407a404b802a012c0154041811217a428c801b05621cb405c80f101ce24d4499839f0e4621fc082837902ae0c2c047401583ba0ac4015804f00d2010424880bd002a077402b803f0562018c02989c7126a320c101401583ba00fc03480890156271c28f8645126622ec00f844b01061c644ef86c10926074c00a813b215616fa027c1dd007e00ac15880890b0614ac03580b5009e02f4043801f0a56160c396806300da1854172821f00b20f440ae408783ba00fc02780bd005614ac2c1806b016a0ac4396806301120b9406c821f02ba0f4402c801e809f00ac03581dd056200fc396806301120b94027801f0a56160c05a806d02721852036c52b0b0625cc0718d2f08b223ec1c780d304f22372027c52b0b0602d40e5835501b2055416d820b02960f440e980330192057449a821319060944027811f0afe431423280ce80d70774020c2b1007e1cb403181a5011100ae0ee80bb0562018c05c80890082019c015810100d60b94065801b01ca329c048406b80d2022415880ff00c500ae0ee806b019a02ec044804100ce00ac03180b100ae02041c9801f193e01b444f83e51a4d020606185f3033e05e4494876713c6151a035c1dd0176022402080670be60ac403180b900d601a408082e5010e022c00d811307ba0f7c04080a3038e0e7c26e406b80560774020813f0112018c15880670176007c02b829503da07840984041956e00ae0ee80bb0562018c05c8089007e1cb402080bd00ca00ac034892f126a24cc6418c01124a086412281a30e4a1c8c1b783790a4605242b281048057077402080cd017a0ac401f872d012e02ec03180890056015c03580670be6030c172821f015e05e40ae839307a2104c20881cd030501ae01581dd0082033405e82b1007e1cb404b8063015e0b9410f815d07a2077403180890236112c05b8d2f107617740bc8393071a04b4208402b8abe077402080cd007e019405e82b10e5a025c05d806301720224172821f011a05741e883df0056019c00d821f0e5a01ac49a8c010432322439287230d5a05fc056406b8e5a0644035843501ca22b4095c92918020952015c52b03ba018c17280890236112c60b80b70bba05e41c9812b025a0e3400f802b0d820a846e1404183ba0ac401f872d0176018c044804100d2) (ReplayFast.packedGroup 6 0x16c20781c102bd002600a80bb057e03bc00a8055009e05bc03385e90e4a1c8c00686af0282035c46b88bb10ee278c5e688e7125606d48974005802a013c02a80690a3e003c00e80bb0202015c2f18c55067e03cc4688bcd094e33cc47487250e463c040db808f033d000e00a803f0032019405e80070016005400280610b1a0794004800300ad001602883e71a4e0132001c01500ce02ec15f80ef00aa013c19f80610bc6087c3928723001a1abc3568141000614dc3b6809b087e0824360849303e638f446b89e3021e396a001c0610a32011400186bb012a11fc2398889000a0762004c0250b26010c2c68061002e1dac04d8091007a002421f820908b612a433780df009201bc02581d902c2122402f81250315005e3b68537008a000c0368449010d003602780550e461c9428c85e303c607dc08287270e620e7446b871306ee124c03a80c4801701ec77940098eda026c3608ac30852049c2bc4007802a013c00f8015009e0034003803f05621cb400780670bd2006405e8065001201a43228e8f00ee0fcc49987250e461abc45d800a8013013c00a80070b16157c01f801900ca02f4006800f00ce17a428c82b10e5a1c943918017015a00cc0128057008e0cfc0148935019200241e884490a2200d472484888053005405e821f00ca320c6008c890da6113c64086c880130154031872d03fa076c064809d07a210e4004917506ed00960288043015e02ac05485370952082200bc015009e01543918725043e1cb415f80ef1c12309c0f1893512660e743568c0111760ddc36988ab0371003e248844b005100360278015007e001c006806900a6019c158801f003202f4032821f001e00dc04b400f802a013c02a872d057e03bc70483d7126a24cc6418bcd1802249419a84ad01ee0e6a006c04f002a07442c5809105621cb400f80250022006404380bd043e01f419b833f00da015c0248082800f013c00a8055007e0ac439680bb000e18d42f180f10e3a1c943918935126624e45e68c01117623ac00c80bd00ca0fcc10c800b00ce0074007805700d2147c321824501ae06dc0628e4f0019002e02a872d0a3204440b4808f06d205041b586ad02f5001e00a804f00aa02ec01f82b10e5a002c03385f30002005c0348101125e001c1f9893913c62f340b8872511d631948974017809e00540d3800b00ce02ec01f82b10e5a1c943918019017a019410f805900ae0cfc03e80ad035e01cc03c801702fa01c40ce812080fb005415f80ef2145016600a81a7056200fc085804300b202b405581af00f1016600a804f00aa17cc39682bf01de3824613839d00fe24d41bc8c8310663bf404c80588017013c00a80bb007e0ac4396801d00ae002c0348101125e03cc49a8c83179a15b43b38085092202f2038c08100e2054c8c9808d00bd01de57880f0800300540004055802a02e2027c0150111013629b8096804b018c012804f00aa120201bc06300fa024c140804d045200dc03b808107ed01e60d48137118e0484250815a80bb01740248078815b0f8c13f80ac80073d5c0014035806a000a03dc07b0005001e00381728163001c0e740af8c7a000a056c69d000502ae65e80028153064c00140a789aa000a051d0b70005028634c8002813f2e14001409b8312000a04bc8e30005024e656800281232f5c001408f800e0e8a046d0e10005022e5dc8002810f0ee400140839fea000a040cec1000501e6761800280ef30940014071978e000a037c317000501b6190800280d70c8c001406385e6000a02cc007018d01561d6800280a30e94001404b8626000a024c20f00050116103800280870d34001402d805a000a00ac10700321dd400a8d50808304340d040398006069c0e88133166a00e40c48581035a07aa01cc003034e2cd42c781b28063075c001402f8006160c0c7402980063d5c35c86c106ca3dac30a855b0aaa01e406e831d063e12a4014402b80060d342cd80fa80530af4130402780060184377873b216e34f478886d90f5a118422e809280471bbc2318c9f0dba1cfc6e68f9f0005008600186ef0266053409f81e8803b000c22580db0b3e0d94738401b8bd214646374019977a000a00bc003034e017c06090b71ed607d4239847f0f9100560188002801f05dc001400b8006112c08d80dd03e207ea003c2ff0007000c0ee803a8007009c0ee80890006001c00583e9003d002e0ee8089003e000c003873b00c20774044800b00ce003c133862f013623243778c9f0db2048c034400f800601840ee800b00ce1464003873b011202ec03182bf001e027c84a89291192239c4f1802f193e01a2005cab7000d00261d38d38800f0774044801f0006169c0ee800300c2018c05c80890176178c003806700120d9c000801500d204040058afd00dd002e080806900ce146404480bb0bc602e473780f9224e2c0c391872500a2229c21d800b0e0a1a5c01040158006157c00483e700c2077400380670a32022405d85e3007e018c05c8019017a019400a8057159222f45b089e311e6239c49484df01ca22ac11f8167108a1f4c4c1818d0872087412a401583ba000c1f38061011202ec2f1806305ca013400b85370d2600543b64019800601840ee800700ce146404480bb0bc600fc031823905ca006c02b80290032020456486af073e22f45b0834103f2))) (q (ReplayFast.packedGroup 3 0xab40178068800b000c00a800705620afc01c8069002a000c00c80bd0dde2adc00880a30142019c041851700ae0cfc56b8ded0c96320c0024007802a0ac415f80bb000e18d4271893513c60054001804f0dde2adc00d8066800f005405d82b1057e000c00a804f0dde2adc010806700d23be46034005809e015449489350081000e00a803b009e005400f8015000e00fc00c80030b4e0054027805500c202f410f800500ce01a403280bb0202002402b833f01e632fc25388cd11a22f3472e8723176a33cc07e823d1e02023a004c01500ca02f4030810b008600240318051013e0f9c05680af0156017403580a505ba) (q (ReplayFast.packedGroup 2 0x15c021911b00d5002e00a8009000e01a4002808b00ae03cc3e0801307a21c9c01a4009800600b40024007800a01440318a930eda3bcc05380af02d900160018027002a00ec00a82b1057e0f5c003800500120054027800300ce17a428c86ef001618e4034400b8046000a004c0150006006405e802b00ae) (ReplayFast.packedGroup 1 0x40018031002a0ac401d8055009e0054002806300a2001c03480090c8a147c00580670bd202c44f18bcd18ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h44 h54 h56 h58 h59 h64 h91 h100 h113 h114 h120 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3328,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u114 Z875 114),Z4026,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1620,Z2354⟩,⟨⟨(R u71 Z312 71),Z3568,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z4135,Z1048,Z1048⟩,(R u100 Z1840 100),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z513,Z3805,Z513,Z513⟩,Z1275,(R u71 Z2004 71),Z2700⟩,⟨⟨(R u70 Z673 70),Z3943,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1465,(R Z2222 u123 123),Z3098⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3380,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z911,Z4047,Z911,Z911⟩,(R u1 Z1650 1),Z2374⟩,⟨⟨Z391,Z3620,Z391,Z391⟩,⟨(R u70 Z1095 70),Z4165,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1879,Z2483⟩,⟨⟨Z556,Z3868,Z556,Z556⟩,(R Z1317 u122 122),(R u57 Z2078 57),(R u56 (R u54 Z2757 54) 56)⟩,⟨⟨(R u71 Z720 71),Z3963,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1500,Z2265,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3434,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z975,Z4082,Z975,Z975⟩,Z1724,Z2392⟩,⟨⟨Z433,Z3710,Z433,Z433⟩,(R u71 Z1148 71),(R u6 Z1918 6),(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z590,Z3901,Z590,Z590⟩,(R u27 Z1384 27),Z2124,Z2846⟩,⟨⟨Z771,Z3983,Z771,Z771⟩,Z1525,Z2304,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3505,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1009,Z4114,Z1009,Z1009⟩,(R u100 Z1778 100),Z2418⟩,⟨⟨Z469,Z3756,Z469,Z469⟩,(R Z1214 u120 120),(R u7 Z1967 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z632 u69 69),Z3921,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1424 u91 91),Z2181,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z811 1),Z4005,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1558 u32 32),Z2331,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3337,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z4031,Z882,Z882⟩,Z1628,Z2359⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3574,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1055 u69 69),Z4141,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1847 100),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z526 u91 91),Z3828,(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1292 u58 58),(R u56 Z2025 56),(R u54 Z2710 54)⟩,⟨⟨(R u70 Z679 70),Z3947,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1476 u125 125),Z2253,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3386,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,Z4053,Z925,Z925⟩,(R u65 Z1670 65),Z2379⟩,⟨⟨(R u65 Z403 65),Z3642,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1110,Z1884,Z2487⟩,⟨⟨Z563,Z3876,Z563,Z563⟩,(R Z1321 u122 122),Z2086,(R u56 Z2807 56)⟩,⟨⟨(R u71 Z727 71),Z3969,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1510,(R u100 Z2269 100),(R (R (R Z3205 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3443,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z979,Z4088,Z979,Z979⟩,(R u114 (R u100 Z1731 100) 114),Z2398⟩,⟨⟨Z443,Z3718,Z443,Z443⟩,(R u71 Z1155 71),(R u54 (R u6 Z1924 6) 54),Z2610⟩,⟨⟨(R Z602 u5 5),Z3905,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1391,(R Z2142 u58 58),(R Z2853 u120 120)⟩,⟨⟨Z781,(R Z3989 u32 32),Z781,Z781⟩,Z1530,Z2311,Z3257⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3512,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1019,Z4120,Z1019,Z1019⟩,Z1786,Z2422⟩,⟨⟨Z474,Z3760,Z474,Z474⟩,(R u57 Z1225 57),(R u7 Z1976 7),Z2656⟩,⟨⟨(R u6 Z641 6),Z3927,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1431,(R (R Z2191 u44 44) u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z826 65),Z4011,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1569,Z2335,(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z4037,Z892,Z892⟩,Z1635,Z2363⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3579,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4146,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u100 Z1851 100),Z2469⟩,⟨⟨Z530,Z3833,Z530,Z530⟩,Z1297,(R u100 Z2048 100),Z2742⟩,⟨⟨(R u7 Z694 7),(R Z3953 u32 32),(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1480 u125 125),(R u100 Z2257 100),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3412,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z945 u91 91),Z4058,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u65 Z1681 65),Z2383⟩,⟨⟨(R u65 Z411 65),Z3661,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1127 7),Z1892,(R u57 Z2505 57)⟩,⟨⟨Z575,Z3881,Z575,Z575⟩,(R (R u27 Z1346 27) u59 59),(R u121 Z2100 121),(R u56 Z2813 56)⟩,⟨⟨Z735,Z3975,Z735,Z735⟩,Z1514,Z2283,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3470,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z998,(R Z4093 u32 32),Z998,Z998⟩,Z1760,Z2409⟩,⟨⟨Z453,Z3724,Z453,Z453⟩,(R u56 Z1170 56),(R u70 Z1940 70),(R Z2618 u59 59)⟩,⟨⟨Z613,Z3911,Z613,Z613⟩,Z1416,Z2156,(R Z2857 u120 120)⟩,⟨⟨Z790,Z3995,Z790,Z790⟩,Z1534,Z2320,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3521,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1032,Z4124,Z1032,Z1032⟩,(R u100 Z1827 100),Z2429⟩,⟨⟨Z481,Z3773,Z481,Z481⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z1991 71),(R u114 Z2677 114)⟩,⟨⟨(R u6 Z650 6),Z3933,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1453,(R (R Z2195 u44 44) u59 59),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R Z840 u113 113),Z4015,(R Z840 u113 113),(R Z840 u113 113)⟩,(R Z1581 u91 91),Z2340,(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3373,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,Z4042,Z902,Z902⟩,Z1639,Z2368⟩,⟨⟨(R u1 Z370 1),Z3596,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4157,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1866,Z2477⟩,⟨⟨(R Z551 u44 44),Z3841,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1306,(R u57 Z2070 57),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨(R u7 Z701 7),Z3959,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1488,Z2261,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3425,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,(R Z4077 u32 32),Z951,Z951⟩,Z1698,Z2387⟩,⟨⟨Z424,Z3696,Z424,Z424⟩,(R u71 Z1139 71),Z1905,(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z579,Z3885,Z579,Z579⟩,(R u27 Z1377 27),(R u121 Z2107 121),Z2823⟩,⟨⟨(R Z760 u32 32),Z3979,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1519,Z2300,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3488,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1002,(R Z4099 u32 32),Z1002,Z1002⟩,(R u100 Z1773 100),Z2413⟩,⟨⟨Z460,Z3739,Z460,Z460⟩,Z1194,(R Z1952 u118 118),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z622,Z3917,Z622,Z622⟩,Z1420,(R Z2167 u122 122),(R u56 (R u54 Z2871 54) 56)⟩,⟨⟨(R u1 Z798 1),Z3999,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1549,(R Z2327 u125 125),Z3294⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3546,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1039,Z4130,Z1039,Z1039⟩,(R u100 Z1833 100),Z2433⟩,⟨⟨Z496,Z3789,Z496,Z496⟩,(R u121 Z1260 121),(R u71 Z1999 71),(R u114 (R u100 Z2687 100) 114)⟩,⟨⟨(R u70 Z664 70),Z3937,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1457,(R Z2217 u123 123),(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188)⟩,⟨⟨(R Z868 u50 50),Z4021,(R Z868 u50 50),(R Z868 u50 50)⟩,(R Z1586 u91 91),Z2345,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3331,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z876,Z4027,Z876,Z876⟩,Z1622,Z2356⟩,⟨⟨(R u71 Z313 71),Z3569,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z4137,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1841 100),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z521 u91 91),Z3823,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1280,Z2005,(R u54 Z2701 54)⟩,⟨⟨(R u70 Z674 70),Z3944,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1466,Z2250,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3382,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z913 27),Z4049,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u1 Z1655 1),Z2376⟩,⟨⟨(R u65 Z396 65),Z3632,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1097 70),Z4166,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1880,Z2484⟩,⟨⟨Z557,Z3873,Z557,Z557⟩,(R Z1318 u122 122),(R u57 Z2080 57),(R u56 (R u54 Z2767 54) 56)⟩,⟨⟨(R u71 Z721 71),Z3964,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1502 u32 32),(R u100 Z2266 100),Z3158⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3437,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z976,Z4084,Z976,Z976⟩,(R u114 Z1725 114),Z2393⟩,⟨⟨Z437,Z3713,Z437,Z437⟩,(R u71 Z1150 71),(R u6 Z1920 6),(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨Z596,Z3902,Z596,Z596⟩,(R u27 Z1385 27),(R (R Z2138 u44 44) u58 58),Z2847⟩,⟨⟨Z772,Z3984,Z772,Z772⟩,Z1526,Z2306,Z3245⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3508,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1011,Z4115,Z1011,Z1011⟩,(R u100 Z1780 100),Z2419⟩,⟨⟨Z471,Z3757,Z471,Z471⟩,Z1216,(R u7 Z1968 7),Z2647⟩,⟨⟨Z633,Z3922,Z633,Z633⟩,(R Z1425 u91 91),Z2183,(R u57 Z2926 57)⟩,⟨⟨Z814,Z4006,Z814,Z814⟩,Z1562,Z2332,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3339,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u114 Z884 114),Z4032,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1629,Z2360⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3575,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1056 u69 69),Z4142,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u100 Z1848 100),Z2462⟩,⟨⟨Z527,Z3829,Z527,Z527⟩,(R Z1293 u58 58),(R Z2033 u36 36),Z2712⟩,⟨⟨Z682,Z3948,Z682,Z682⟩,(R Z1477 u125 125),(R u100 Z2254 100),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3388,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z928,Z4054,Z928,Z928⟩,(R u65 Z1673 65),Z2380⟩,⟨⟨(R u65 Z405 65),Z3644,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1122 7),Z1886,(R u57 Z2499 57)⟩,⟨⟨Z565,Z3878,Z565,Z565⟩,(R u27 Z1334 27),(R u121 Z2093 121),(R u56 Z2808 56)⟩,⟨⟨(R u71 Z729 71),Z3970,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1511,Z2272,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3445,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z980,Z4089,Z980,Z980⟩,(R u114 (R u100 Z1733 100) 114),Z2399⟩,⟨⟨Z448,Z3719,Z448,Z448⟩,(R u71 Z1156 71),(R u54 (R u6 Z1925 6) 54),Z2613⟩,⟨⟨Z609,Z3906,Z609,Z609⟩,Z1412,(R (R Z2143 u44 44) u58 58),(R Z2854 u120 120)⟩,⟨⟨Z784,(R Z3990 u32 32),Z784,Z784⟩,Z1531,Z2313,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3515,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1022,Z4121,Z1022,Z1022⟩,Z1789,Z2424⟩,⟨⟨(R u27 Z477 27),Z3762,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 Z1226 57),(R u7 Z1977 7),(R u56 Z2665 56)⟩,⟨⟨(R u6 Z642 6),Z3928,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1434,(R Z2192 u44 44),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z830 65),Z4012,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1570,Z2336,(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3353,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z4038,Z898,Z898⟩,Z1636,Z2365⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3589,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1071 6),Z4153,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1852,Z2471⟩,⟨⟨Z538,Z3835,Z538,Z538⟩,Z1300,(R Z2061 u120 120),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u7 Z695 7),(R Z3954 u32 32),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1481,(R u100 Z2258 100),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3415,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z948 u91 91),Z4060,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u65 Z1684 65),Z2384⟩,⟨⟨(R u65 Z412 65),Z3663,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1129 7),Z1895,(R u57 Z2506 57)⟩,⟨⟨Z576,Z3882,Z576,Z576⟩,(R (R u27 Z1347 27) u59 59),(R u121 Z2102 121),(R u56 Z2814 56)⟩,⟨⟨Z739,Z3976,Z739,Z739⟩,Z1516,Z2294,(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3472,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z999,(R Z4094 u32 32),Z999,Z999⟩,Z1763,Z2410⟩,⟨⟨Z454,Z3733,Z454,Z454⟩,(R u56 Z1176 56),(R u70 Z1944 70),(R Z2619 u59 59)⟩,⟨⟨Z616,Z3912,Z616,Z616⟩,Z1417,Z2161,(R u56 (R u54 Z2860 54) 56)⟩,⟨⟨Z791,Z3996,Z791,Z791⟩,(R u27 Z1545 27),(R Z2323 u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3522,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1034,Z4126,Z1034,Z1034⟩,(R u100 Z1828 100),Z2430⟩,⟨⟨(R u27 Z484 27),Z3784,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u121 Z1249 121),(R u71 Z1993 71),(R u100 Z2681 100)⟩,⟨⟨(R u6 Z651 6),Z3934,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1454,(R Z2196 u59 59),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z845,Z4016,Z845,Z845⟩,(R Z1582 u91 91),Z2341,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3375,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z903 27),Z4043,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1640,Z2369⟩,⟨⟨(R u1 Z373 1),Z3602,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1086 70),Z4159,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1869,Z2478⟩,⟨⟨(R Z552 u44 44),Z3854,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1307,(R u57 Z2072 57),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z704 7),Z3960,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1490,Z2262,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3427,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z954,Z4079,Z954,Z954⟩,(R (R Z1716 u36 36) u50 50),Z2388⟩,⟨⟨Z425,Z3701,Z425,Z425⟩,(R u71 Z1142 71),(R u6 Z1909 6),(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z580,Z3886,Z580,Z580⟩,(R u27 Z1378 27),(R u121 Z2109 121),Z2843⟩,⟨⟨(R Z763 u32 32),Z3980,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1520,Z2301,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3491,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1003,(R Z4100 u32 32),Z1003,Z1003⟩,(R u100 Z1774 100),Z2414⟩,⟨⟨Z463,Z3746,Z463,Z463⟩,Z1200,Z1958,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z625,Z3918,Z625,Z625⟩,Z1421,(R Z2168 u122 122),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4000,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1550,(R Z2328 u125 125),Z3296⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3563,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1041,Z4131,Z1041,Z1041⟩,(R u100 Z1834 100),Z2434⟩,⟨⟨Z501,Z3791,Z501,Z501⟩,(R u121 Z1261 121),(R u71 Z2000 71),(R u114 Z2688 114)⟩,⟨⟨(R u70 Z667 70),Z3938,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1459,(R Z2219 u123 123),Z3095⟩,⟨⟨(R Z870 u50 50),Z4022,(R Z870 u50 50),(R Z870 u50 50)⟩,Z1614,Z2346,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3333,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u114 Z878 114),Z4029,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1623,Z2357⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3570,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),Z4138,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1842 100),(R Z2459 u64 64)⟩,⟨⟨(R Z524 u91 91),Z3826,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1281,Z2011,(R u54 Z2706 54)⟩,⟨⟨(R u70 Z676 70),Z3945,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1468,(R u100 Z2251 100),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3384,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z916 27),(R Z4050 u32 32),(R u27 Z916 27),(R u27 Z916 27)⟩,(R u1 Z1656 1),Z2377⟩,⟨⟨(R u65 Z399 65),Z3635,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),Z4167,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1881,Z2485⟩,⟨⟨Z558,Z3874,Z558,Z558⟩,(R Z1319 u122 122),(R u57 Z2081 57),(R u56 (R u54 Z2768 54) 56)⟩,⟨⟨(R u71 Z723 71),Z3967,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1508,(R u100 Z2267 100),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3439,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z977,Z4085,Z977,Z977⟩,(R u114 Z1727 114),Z2394⟩,⟨⟨Z440,Z3715,Z440,Z440⟩,(R u71 Z1152 71),(R u54 (R u6 Z1921 6) 54),Z2594⟩,⟨⟨Z599,Z3903,Z599,Z599⟩,Z1389,(R (R Z2140 u44 44) u58 58),Z2849⟩,⟨⟨Z775,Z3987,Z775,Z775⟩,Z1528,Z2307,Z3246⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3509,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1013,Z4117,Z1013,Z1013⟩,Z1783,Z2420⟩,⟨⟨Z472,Z3758,Z472,Z472⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1971 7),(R u56 Z2652 56)⟩,⟨⟨(R u6 Z635 6),Z3923,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1426 u91 91),Z2185,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z821 65),Z4009,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1563,Z2333,Z3306⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3341,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u114 Z886 114),Z4034,(R u114 Z886 114),(R u114 Z886 114)⟩,Z1633,Z2361⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3577,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z4144,Z1057,Z1057⟩,(R u100 Z1849 100),Z2464⟩,⟨⟨Z528,Z3830,Z528,Z528⟩,(R Z1294 u58 58),(R u100 Z2038 100),Z2713⟩,⟨⟨Z686,Z3951,Z686,Z686⟩,(R Z1478 u125 125),Z2255,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3390,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z931,Z4055,Z931,Z931⟩,(R u65 Z1675 65),Z2381⟩,⟨⟨(R u65 Z408 65),Z3645,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1124 7),Z1889,(R u57 Z2502 57)⟩,⟨⟨Z568,Z3879,Z568,Z568⟩,(R (R u27 Z1344 27) u59 59),(R u121 Z2096 121),(R u56 Z2811 56)⟩,⟨⟨(R u71 Z730 71),Z3973,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1512,Z2276,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3446,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z985,(R Z4091 u32 32),Z985,Z985⟩,(R u114 Z1736 114),Z2401⟩,⟨⟨Z450,Z3721,Z450,Z450⟩,Z1158,(R u70 Z1935 70),(R Z2615 u59 59)⟩,⟨⟨Z610,Z3907,Z610,Z610⟩,Z1413,Z2150,(R Z2855 u120 120)⟩,⟨⟨Z787,Z3993,Z787,Z787⟩,Z1532,Z2315,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3517,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1027 u5 5),Z4122,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1798,Z2425⟩,⟨⟨Z478,Z3763,Z478,Z478⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1978 7),(R u114 Z2675 114)⟩,⟨⟨(R u6 Z644 6),Z3929,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1450,(R (R Z2193 u44 44) u59 59),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z832 65),Z4013,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1575,Z2337,(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3359,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,Z4039,Z899,Z899⟩,Z1637,Z2366⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3591,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),Z4155,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1857,Z2473⟩,⟨⟨Z548,Z3837,Z548,Z548⟩,Z1301,Z2064,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R u7 Z697 7),Z3957,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1486,Z2259,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3417,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z949 u91 91),Z4061,(R Z949 u91 91),(R Z949 u91 91)⟩,(R Z1687 u113 113),Z2385⟩,⟨⟨Z417,Z3670,Z417,Z417⟩,(R u7 Z1130 7),(R Z1900 u69 69),(R Z2511 u50 50)⟩,⟨⟨Z577,Z3883,Z577,Z577⟩,(R (R u27 Z1348 27) u59 59),(R u121 Z2104 121),(R u56 Z2815 56)⟩,⟨⟨Z746,Z3977,Z746,Z746⟩,Z1517,Z2297,Z3211⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3479,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1000,(R Z4096 u32 32),Z1000,Z1000⟩,(R Z1768 u36 36),Z2411⟩,⟨⟨Z457,Z3735,Z457,Z457⟩,(R Z1184 u32 32),(R u70 Z1946 70),(R Z2620 u59 59)⟩,⟨⟨Z618,(R Z3913 u32 32),Z618,Z618⟩,Z1418,(R Z2164 u122 122),(R u56 (R u54 Z2862 54) 56)⟩,⟨⟨Z792,Z3997,Z792,Z792⟩,(R u27 Z1546 27),(R Z2325 u125 125),Z3291⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3524,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1035,Z4127,Z1035,Z1035⟩,(R u100 Z1829 100),Z2431⟩,⟨⟨(R u27 Z490 27),Z3786,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u121 Z1251 121),(R u71 Z1994 71),Z2682⟩,⟨⟨(R u6 Z653 6),Z3935,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1455,Z2201,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z847,Z4018,Z847,Z847⟩,(R Z1583 u91 91),Z2342,Z3318⟩⟩⟩,⟨⟨⟨⟨Z35,Z3376,Z35,Z35⟩,⟨Z905,Z4045,Z905,Z905⟩,(R u1 Z1644 1),Z2371⟩,⟨⟨(R u1 Z379 1),Z3610,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1089 70),Z4160,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1874 u5 5),Z2479⟩,⟨⟨(R Z553 u44 44),Z3861,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1309,(R u57 Z2074 57),(R u56 (R u54 Z2755 54) 56)⟩,⟨⟨(R u7 Z706 7),Z3961,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1491,(R u100 Z2263 100),(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3432,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,Z4080,Z973,Z973⟩,(R u100 Z1721 100),Z2389⟩,⟨⟨Z428,Z3707,Z428,Z428⟩,(R u71 Z1144 71),(R u6 Z1912 6),(R (R u114 (R Z2590 u113 113) 114) u118 118)⟩,⟨⟨Z583,Z3895,Z583,Z583⟩,(R u27 Z1379 27),Z2112,Z2844⟩,⟨⟨Z768,Z3981,Z768,Z768⟩,Z1522,Z2302,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3495,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,(R Z4101 u32 32),Z1004,Z1004⟩,(R u100 Z1775 100),Z2415⟩,⟨⟨Z466,Z3749,Z466,Z466⟩,(R Z1212 u120 120),(R u7 Z1962 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3919,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1422 u91 91),(R Z2169 u122 122),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z804 1),Z4003,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1552 27),Z2329,Z3297⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3564,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1043,Z4132,Z1043,Z1043⟩,(R u100 Z1837 100),Z2435⟩,⟨⟨Z504,Z3792,Z504,Z504⟩,(R Z1263 u91 91),(R u71 Z2002 71),(R u114 (R u100 Z2689 100) 114)⟩,⟨⟨(R u70 Z668 70),Z3939,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1460,(R Z2220 u123 123),Z3096⟩,⟨⟨Z872,Z4023,Z872,Z872⟩,Z1617,Z2348,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3335,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u114 Z880 114),Z4030,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1626,Z2358⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3572,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1054 u69 69),Z4139,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1846 100),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z525 u91 91),Z3827,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1291 u58 58),(R u56 Z2019 56),(R u54 Z2707 54)⟩,⟨⟨(R u70 Z677 70),Z3946,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1471,Z2252,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3385,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z921,Z4052,Z921,Z921⟩,(R u1 Z1659 1),Z2378⟩,⟨⟨(R u65 Z402 65),Z3641,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1105 u118 118),Z1883,Z2486⟩,⟨⟨Z561,Z3875,Z561,Z561⟩,(R Z1320 u122 122),(R u57 Z2083 57),Z2806⟩,⟨⟨(R u71 Z726 71),Z3968,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1509,Z2268,Z3200⟩⟩,⟨⟨⟨Z188,Z3441,Z188,Z188⟩,⟨Z978,Z4087,Z978,Z978⟩,(R u100 Z1730 100),Z2396⟩,⟨⟨Z442,Z3716,Z442,Z442⟩,(R u71 Z1153 71),(R u6 Z1923 6),Z2606⟩,⟨⟨(R Z601 u5 5),Z3904,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1390,(R (R Z2141 u44 44) u58 58),Z2850⟩,⟨⟨Z777,Z3988,Z777,Z777⟩,Z1529,Z2309,Z3247⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3510,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1017,Z4118,Z1017,Z1017⟩,Z1784,Z2421⟩,⟨⟨Z473,Z3759,Z473,Z473⟩,(R u57 Z1223 57),(R u7 Z1973 7),(R u56 Z2654 56)⟩,⟨⟨(R u6 Z638 6),Z3924,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1428,Z2188,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z824 65),Z4010,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1564,Z2334,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z889 114),(R Z4035 u32 32),(R u114 Z889 114),(R u114 Z889 114)⟩,Z1634,Z2362⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3578,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z4145,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1850 100),Z2468⟩,⟨⟨Z529,Z3831,Z529,Z529⟩,(R Z1295 u58 58),(R u100 Z2042 100),Z2726⟩,⟨⟨(R u7 Z691 7),Z3952,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1479 u125 125),Z2256,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3410,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,Z4057,Z937,Z937⟩,(R u65 Z1679 65),Z2382⟩,⟨⟨(R u65 Z409 65),Z3651,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1126 7),Z1890,(R u57 Z2503 57)⟩,⟨⟨Z574,Z3880,Z574,Z574⟩,(R (R u27 Z1345 27) u59 59),(R u121 Z2098 121),(R u56 Z2812 56)⟩,⟨⟨(R u71 Z732 71),Z3974,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1513,Z2280,(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3469,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z989,(R Z4092 u32 32),Z989,Z989⟩,Z1746,Z2404⟩,⟨⟨Z451,Z3722,Z451,Z451⟩,Z1163,(R u70 Z1938 70),(R Z2616 u59 59)⟩,⟨⟨Z612,Z3908,Z612,Z612⟩,Z1414,Z2154,(R Z2856 u120 120)⟩,⟨⟨Z789,Z3994,Z789,Z789⟩,Z1533,Z2317,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3519,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1028 u5 5),Z4123,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u100 Z1826 100),Z2427⟩,⟨⟨(R u27 Z480 27),Z3767,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1988 71),(R u114 (R u100 Z2676 100) 114)⟩,⟨⟨(R u6 Z647 6),Z3930,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1451,(R (R Z2194 u44 44) u59 59),Z3052⟩,⟨⟨(R u65 Z835 65),Z4014,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1576,Z2339,(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3372,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z900 27),Z4040,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1638,Z2367⟩,⟨⟨Z368,Z3593,Z368,Z368⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4156,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1860,Z2475⟩,⟨⟨(R Z550 u44 44),Z3840,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1303,(R u57 Z2067 57),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u7 Z700 7),Z3958,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1487,(R u100 Z2260 100),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3424,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z950 u91 91),Z4062,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1693,Z2386⟩,⟨⟨Z421,Z3690,Z421,Z421⟩,Z1132,(R Z1901 u69 69),(R u114 Z2583 114)⟩,⟨⟨Z578,Z3884,Z578,Z578⟩,Z1375,(R u121 Z2106 121),Z2817⟩,⟨⟨Z752,Z3978,Z752,Z752⟩,Z1518,Z2299,Z3231⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3486,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1001,(R Z4097 u32 32),Z1001,Z1001⟩,(R Z1769 u36 36),Z2412⟩,⟨⟨Z459,Z3737,Z459,Z459⟩,Z1191,(R u70 Z1949 70),Z2627⟩,⟨⟨Z619,(R Z3914 u32 32),Z619,Z619⟩,Z1419,(R Z2166 u122 122),(R u56 Z2865 56)⟩,⟨⟨(R u1 Z795 1),Z3998,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u27 Z1547 27),(R Z2326 u125 125),Z3293⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3543,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1037,Z4129,Z1037,Z1037⟩,(R u100 Z1832 100),Z2432⟩,⟨⟨(R u27 Z493 27),Z3787,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u121 Z1252 121),(R u71 Z1997 71),(R u100 Z2683 100)⟩,⟨⟨(R u70 Z661 70),Z3936,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1456,Z2214,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨Z856,(R Z4019 u32 32),Z856,Z856⟩,(R Z1585 u91 91),Z2343,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3378,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z907 27),Z4046,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u1 Z1647 1),Z2372⟩,⟨⟨(R u1 Z386 1),Z3613,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1091 70),Z4161,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1875 u5 5),Z2481⟩,⟨⟨Z555,Z3866,Z555,Z555⟩,Z1312,(R u57 Z2076 57),(R u56 (R u54 Z2756 54) 56)⟩,⟨⟨(R u71 Z714 71),Z3962,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1499,(R u100 Z2264 100),(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z141,Z3433,Z141,Z141⟩,⟨Z974,Z4081,Z974,Z974⟩,(R u114 (R u100 Z1722 100) 114),Z2390⟩,⟨⟨Z431,Z3708,Z431,Z431⟩,(R u71 Z1146 71),(R u54 (R u6 Z1915 6) 54),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z586,Z3897,Z586,Z586⟩,(R u27 Z1383 27),Z2117,Z2845⟩,⟨⟨Z769,Z3982,Z769,Z769⟩,Z1523,Z2303,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3501,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1006,Z4113,Z1006,Z1006⟩,(R u100 Z1777 100),Z2416⟩,⟨⟨Z468,Z3754,Z468,Z468⟩,(R Z1213 u120 120),(R u7 Z1965 7),(R Z2645 u123 123)⟩,⟨⟨(R Z628 u69 69),Z3920,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1423 u91 91),Z2170,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z808 1),Z4004,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u27 Z1553 27),Z2330,Z3300⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3566,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,Z4134,Z1045,Z1045⟩,(R u100 Z1839 100),Z2439⟩,⟨⟨Z507,Z3803,Z507,Z507⟩,Z1269,(R u71 Z2003 71),(R u100 Z2693 100)⟩,⟨⟨(R u70 Z670 70),Z3942,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1462,(R Z2221 u123 123),Z3097⟩,⟨⟨Z873,Z4024,Z873,Z873⟩,Z1619,Z2351,Z3327⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
