import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2263850 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3522869) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 117659958689846) (lf 125355399856260) (lf 125355399856260)) (lf 117111478853827) (lf 1603340847750348836)) (node (node (lf 1433759) (lf 3490145) (lf 1433759) (lf 1433759)) (lf 11879686309) (lf 8560262142083443769480) (lf 1071986469458690218)) (node (node (lf 118209782145171) (lf 327685) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091763) (lf 14027448521) (lf 1941681)) (node (node (lf 8117414157133615939732) (lf 12215001142) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 138551150084252) (lf 122610379350219) (lf 3178761))) (node (node (node (lf 172037) (lf 3440961) (lf 172037) (lf 172037)) (node (lf 1035923583015338118) (lf 138550948364346) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 56629748359235) (lf 1612349146651181094)) (node (node (lf 3422724115) (lf 3457387) (lf 3422724115) (lf 3422724115)) (lf 11879702695) (lf 129207314800843) (lf 16980484331)) (node (node (lf 119307817394327) (lf 15301910628) (lf 119307817394327) (lf 119307817394327)) (lf 12416630936) (lf 186922681647124) (lf 3080313)) (node (node (lf 14966579351) (lf 16643981329) (lf 14966579351) (lf 14966579351)) (lf 96114251522628260181950494) (lf 995415378645057692) (lf 3522835))) (node (node (node (lf 1122313) (lf 3539273) (lf 1122313) (lf 1122313)) (node (lf 10994520702001000833058) (lf 136353669906516) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127008023109831) (lf 15638257893)) (node (node (lf 46731190509587) (lf 3375481) (lf 46731190509587) (lf 46731190509587)) (lf 97318457409680) (lf 15906480331) (lf 1957999)) (node (node (lf 10404368998033204142098) (lf 327687) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399583387) (lf 188022327492630) (lf 139104060407996)) (node (node (lf 2617548835) (lf 128653061865496) (lf 2617548835) (lf 2617548835)) (lf 175926021685296) (lf 2883616) (lf 3195163))) (node (node (node (lf 1417373) (lf 3539285) (lf 1417373) (lf 1417373)) (node (lf 1053944579064422562) (lf 126459138850916) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 114912455614661) (lf 59930564976683)) (node (node (lf 30238650343447) (lf 3359103) (lf 30238650343447) (lf 30238650343447)) (lf 12550824083) (lf 14027448519) (lf 17114718415)) (node (node (lf 2214830107) (lf 15301927012) (lf 2214830107) (lf 2214830107)) (lf 68723570860085) (lf 119311441666201) (lf 17047716088)) (node (node (lf 12013887651) (lf 17046683688) (lf 12013887651) (lf 12013887651)) (lf 13624729795) (lf 15369789635) (lf 3162411)))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 128655075131446) (lf 30239724216359) (lf 30239724216359)) (lf 125908377182403) (lf 130307766132933)) (node (node (lf 1187857) (lf 3424613) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 58829174300739) (lf 1941613)) (node (node (lf 7896026202252887867526) (lf 12214255621) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 105015777091735) (lf 6107603027) (lf 811091)) (node (node (lf 4228128799) (lf 13422960712) (lf 4228128799) (lf 4228128799)) (lf 4228341791) (lf 122060556427466) (lf 3178765))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 10920688686960707141640) (lf 119860189937736) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 56630687883331) (lf 128108608643271)) (node (node (lf 5570224147) (lf 3211631) (lf 5570224147) (lf 5570224147)) (lf 12819226795) (lf 1053962173398221003) (lf 130307900350669)) (node (node (lf 6789122479188201341064) (lf 15704563818) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1531963) (lf 121510599237781) (lf 136904835801273)) (node (node (lf 2214846489) (lf 17046683665) (lf 2214846489) (lf 2214846489)) (lf 140200551866543) (lf 140202699612375) (lf 3277077))) (node (node (node (lf 684626317392527492) (lf 3260747) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102816082665643) (lf 125358687682646) (lf 102816082665643) (lf 102816082665643)) (lf 8486466157489772093574) (lf 15638257865)) (node (node (lf 46732801187861) (lf 3473785) (lf 46732801187861) (lf 46732801187861)) (lf 3557187619) (lf 14832738501) (lf 69826438324303)) (node (node (lf 120407194837147) (lf 12214255623) (lf 120407194837147) (lf 120407194837147)) (lf 102816351084699) (lf 122610110881991) (lf 25636626494)) (node (node (lf 3422871587) (lf 426024) (lf 3422871587) (lf 3422871587)) (lf 175925887369248) (lf 1859683) (lf 3391779))) (node (node (node (lf 385031) (lf 3473751) (lf 385031) (lf 385031)) (node (lf 7315234859) (lf 139653278580836) (lf 7315234859) (lf 7315234859)) (lf 119311039013063) (lf 13355929156955920744490)) (node (node (lf 47832447049751) (lf 3473791) (lf 47832447049751) (lf 47832447049751)) (lf 29140480991253) (lf 14966972619) (lf 131407411994799)) (node (node (lf 4093911069) (lf 15704580202) (lf 4093911069) (lf 4093911069)) (lf 4094074909) (lf 136903762026649) (lf 3219847)) (node (node (lf 29139809902627) (lf 14227767348) (lf 29139809902627) (lf 29139809902627)) (lf 1613893) (lf 15504007331) (lf 3309867)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 109963645616186) (lf 56628540203047) (lf 56628540203047)) (lf 125908377247941) (lf 1044961022799544484)) (node (node (lf 663569) (lf 3359079) (lf 663569) (lf 663569)) (lf 3288719399) (lf 12175328513094859710530) (lf 68726792478797)) (node (node (lf 18143619768341) (lf 13422862408) (lf 18143619768341) (lf 18143619768341)) (lf 100617327796375) (lf 5839151171) (lf 1859763)) (node (node (lf 10805829787) (lf 14362484822) (lf 10805829787) (lf 10805829787)) (lf 8523341879) (lf 122060489179290) (lf 3293453))) (node (node (node (lf 73735) (lf 3162439) (lf 73735) (lf 73735)) (node (lf 1333091880732491784) (lf 136352864600136) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 118210990497987) (lf 131407143526599)) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 7315497035) (lf 16980484325)) (node (node (lf 7969822190145161576584) (lf 16912523388) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11584834534455804051498) (lf 990910679573102740) (lf 208915598770236)) (node (node (lf 2214830105) (lf 100065759117336) (lf 2214830105) (lf 2214830105)) (lf 860289795624386718) (lf 140202699579599) (lf 3277079))) (node (node (node (lf 630829) (lf 3211601) (lf 630829) (lf 630829)) (node (lf 129205167038635) (lf 138552827412566) (lf 129205167038635) (lf 129205167038635)) (lf 40136939708425) (lf 136904835899593)) (node (node (lf 117108257235091) (lf 3219847) (lf 117108257235091) (lf 117108257235091)) (lf 3691405331) (lf 1695823) (lf 13503516619794991923246)) (node (node (lf 102815008776339) (lf 13422362631) (lf 102815008776339) (lf 102815008776339)) (lf 846779546229620890) (lf 122060287959190) (lf 17114718399)) (node (node (lf 87650737709102135901454371) (lf 14227767336) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 5570601027) (lf 6778806307) (lf 3211559))) (node (node (node (lf 647215) (lf 3391835) (lf 647215) (lf 647215)) (node (lf 4094009381) (lf 139653412798566) (lf 4094009381) (lf 4094009381)) (lf 128107132035269) (lf 130307900334283)) (node (node (lf 84023517546408279781031942) (lf 1105925) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1387141674136010772) (lf 16040845519) (lf 140203773452463)) (node (node (lf 12684861595) (lf 16912539772) (lf 12684861595) (lf 12684861595)) (lf 68723570810925) (lf 1117012018962432152) (lf 3326211)) (node (node (lf 55528357437477) (lf 15435874356) (lf 55528357437477) (lf 55528357437477)) (lf 55531042021443) (lf 1876069) (lf 3244337)))) (node (node (node (node (lf 1597603) (lf 3277119) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 125356808634426) (lf 127005338427555) (lf 127005338427555)) (lf 8412670172895966150788) (lf 61029808365639)) (node (node (lf 1712273) (lf 3506535) (lf 1712273) (lf 1712273)) (lf 4228243495) (lf 129206375243971) (lf 13429720636300764741676)) (node (node (lf 1261025489527685128) (lf 14362386518) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 828762948696850582) (lf 102157552558725185994768402) (lf 3080313)) (node (node (lf 10671579287) (lf 15435874321) (lf 10671579287) (lf 10671579287)) (lf 34638576148511) (lf 139103053766861) (lf 3244303))) (node (node (node (lf 1122439) (lf 3375433) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 119860995244116) (lf 58827831877675) (lf 58827831877675)) (lf 127008023060679) (lf 1071984270166999206)) (node (node (lf 12013756563) (lf 3473779) (lf 12013756563) (lf 12013756563)) (lf 3288719401) (lf 12249124497688531386436) (lf 16980484269)) (node (node (lf 50031738724379) (lf 1105937) (lf 50031738724379) (lf 50031738724379)) (lf 105016045559987) (lf 990910679573102740) (lf 208915598770236)) (node (node (lf 88521290514576) (lf 117657945423896) (lf 88521290514576) (lf 88521290514576)) (lf 1144019320927797406) (lf 1144036915530088606) (lf 3473689))) (node (node (node (lf 1679505) (lf 3391829) (lf 1679505) (lf 1679505)) (node (lf 129205167022243) (lf 128657491050586) (lf 129205167022243) (lf 129205167022243)) (lf 12101424440460528091144) (lf 61030211084387)) (node (node (lf 954848892909928580) (lf 3441021) (lf 954848892909928580) (lf 954848892909928580)) (lf 12550856883) (lf 5302214727) (lf 16040943791)) (node (node (lf 837756402579759250) (lf 14362001415) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094124077) (lf 119311441764553) (lf 17114833145)) (node (node (lf 15235063971) (lf 15435874344) (lf 15235063971) (lf 15235063971)) (lf 6644392003) (lf 7181459523) (lf 3424553))) (node (node (node (lf 1695889) (lf 3318163) (lf 1695889) (lf 1695889)) (node (lf 11879686315) (lf 138555109113976) (lf 11879686315) (lf 11879686315)) (lf 8560262142083443769540) (lf 131407411962027)) (node (node (lf 118208171548823) (lf 1089553) (lf 118208171548823) (lf 118208171548823)) (lf 1396149973036711974) (lf 5436465225) (lf 16040927409)) (node (node (lf 14832378013) (lf 327697) (lf 14832378013) (lf 14832378013)) (lf 139100906021021) (lf 190221619183690) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 17046683700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55531042086981) (lf 1603340847750594628) (lf 3391797))))) (node (node (node (node (node (lf 286739) (lf 3359031) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 119858981978166) (lf 1368103) (lf 1368103)) (lf 125907571876035) (lf 128108474425541)) (node (node (lf 1695903) (lf 3514795) (lf 1695903) (lf 1695903)) (lf 12685025453) (lf 8560262142083443753096) (lf 1071986469458493610)) (node (node (lf 118209782210711) (lf 1089576) (lf 118209782210711) (lf 118209782210711)) (lf 101717107957927) (lf 14027432137) (lf 1908945)) (node (node (lf 1302559) (lf 12482723857) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 122610379350171) (lf 3211529))) (node (node (node (lf 303109) (lf 3473729) (lf 303109) (lf 303109)) (node (lf 1035927981061849222) (lf 139650460008506) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 47834058006599) (lf 1612345298024710182)) (node (node (lf 5570207763) (lf 3178861) (lf 5570207763) (lf 5570207763)) (lf 12819243183) (lf 129207314768067) (lf 15906726093)) (node (node (lf 101715094462601) (lf 15435874309) (lf 101715094462601) (lf 101715094462601)) (lf 16644513974) (lf 1531270608053633044) (lf 16712016089)) (node (node (lf 14966841503) (lf 16644186232) (lf 14966841503) (lf 14966841503)) (lf 105015911309487) (lf 1135028616763637916) (lf 3178773))) (node (node (node (lf 40134926082057) (lf 3162443) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736874783114616866) (lf 138552693194836) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7896134315035445444742) (lf 136904835916005)) (node (node (lf 46732801122323) (lf 3408249) (lf 46732801122323) (lf 46732801122323)) (lf 1466419) (lf 14027432133) (lf 69826438324327)) (node (node (lf 10404369013426501156891) (lf 1105960) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105015911276715) (lf 1540278906820018198) (lf 2089087)) (node (node (lf 2885984291) (lf 136349643374616) (lf 2885984291) (lf 2885984291)) (lf 175926021685280) (lf 23622975520) (lf 3244315))) (node (node (node (lf 1679517) (lf 3359063) (lf 1679517) (lf 1679517)) (node (lf 1417261) (lf 128658162139236) (lf 1417261) (lf 1417261)) (lf 119310502125765) (lf 61030076801099)) (node (node (lf 47830836387863) (lf 3383707) (lf 47830836387863) (lf 47830836387863)) (lf 837769598262853778) (lf 14966989007) (lf 17114718383)) (node (node (lf 1946378261) (lf 15435874311) (lf 1946378261) (lf 1946378261)) (lf 68723570860077) (lf 136903762043033) (lf 3162371)) (node (node (lf 15235113123) (lf 12214255668) (lf 15235113123) (lf 15235113123)) (lf 15235342531) (lf 15369789603) (lf 3195179)))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 136351656640566) (lf 56628003282983) (lf 56628003282983)) (lf 117111747322053) (lf 128108474179749)) (node (node (lf 139273) (lf 3457381) (lf 139273) (lf 139273)) (lf 8707709976289488486564) (lf 58829979639883) (lf 68726792478821)) (node (node (lf 7896026205551489900678) (lf 12214902838) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101717107859607) (lf 5704933443) (lf 811059)) (node (node (lf 2080595991) (lf 14227767313) (lf 2080595991) (lf 2080595991)) (lf 8523341883) (lf 122060556427418) (lf 3195149))) (node (node (node (lf 1351813) (lf 3178821) (lf 1351813) (lf 1351813)) (node (lf 1333091880732508196) (lf 125357748158536) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 56630687948871) (lf 128108608643239)) (node (node (lf 3422773267) (lf 3285391) (lf 3422773267) (lf 3422773267)) (lf 16040452267) (lf 1679437) (lf 130307900350637)) (node (node (lf 7969714099905612644488) (lf 16643981317) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33539064487963) (lf 119311307415701) (lf 136904768684216)) (node (node (lf 2214846489) (lf 17046839422) (lf 2214846489) (lf 2214846489)) (lf 140200551866527) (lf 122610245099679) (lf 3162391))) (node (node (node (lf 900799099506311300) (lf 3342667) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129204361732267) (lf 126458199326806) (lf 129204361732267) (lf 129204361732267)) (lf 8486466157489704943750) (lf 136904835915977)) (node (node (lf 83417800140907063963435012) (lf 3506553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187603) (lf 15906480325) (lf 69826438324271)) (node (node (lf 102814874558611) (lf 12214919222) (lf 102814874558611) (lf 102814874558611)) (lf 855787295844221098) (lf 122610110881943) (lf 210015244632126)) (node (node (lf 6644097059) (lf 12214255656) (lf 6644097059) (lf 6644097059)) (lf 1597507) (lf 6913040483) (lf 3522851))) (node (node (node (lf 647175) (lf 3490135) (lf 647175) (lf 647175)) (node (lf 3288703013) (lf 128658296356966) (lf 3288703013) (lf 3288703013)) (lf 128107668906183) (lf 13355938164155175485482)) (node (node (lf 84022336846697872777953286) (lf 3506559) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1387141674136125476) (lf 16040714443) (lf 140203773485263)) (node (node (lf 4093878293) (lf 16643981319) (lf 4093878293) (lf 4093878293)) (lf 8389107765) (lf 136903761928345) (lf 3227907)) (node (node (lf 55528088969251) (lf 14362001460) (lf 55528088969251) (lf 55528088969251)) (lf 46734143692867) (lf 15772442819) (lf 3457325)))) (node (node (node (node (lf 1597575) (lf 3440955) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 116560715481146) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7822338331541218279556) (lf 1062975421309026468)) (node (node (lf 1187977) (lf 3408231) (lf 1187977) (lf 1187977)) (lf 4228259887) (lf 120410416455883) (lf 68726792478765)) (node (node (lf 13745439023113) (lf 14227767301) (lf 13745439023113) (lf 13745439023113)) (lf 105015642742935) (lf 5839151123) (lf 1851570)) (node (node (lf 10805829783) (lf 14630920282) (lf 10805829783) (lf 10805829783)) (lf 8523341871) (lf 121510733455565) (lf 3326221))) (node (node (node (lf 188423) (lf 3211591) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 138551887888456) (lf 1400875) (lf 1400875)) (lf 127007083520195) (lf 131407143526567)) (node (node (lf 12013707411) (lf 3359091) (lf 12013707411) (lf 12013707411)) (lf 8781505959783715651750) (lf 5436448837) (lf 15906676941)) (node (node (lf 7969822190145161560200) (lf 17046683653) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11584834534455804051482) (lf 120960776315028) (lf 25502392380)) (node (node (lf 270365) (lf 102264782405656) (lf 270365) (lf 270365)) (lf 1144019321196298414) (lf 140202699579551) (lf 3375385))) (node (node (node (lf 9887797121271134814212) (lf 3342673) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082649251) (lf 139652339056726) (lf 102816082649251) (lf 102816082649251)) (lf 44535120453641) (lf 16712016073)) (node (node (lf 117108525670547) (lf 3375485) (lf 117108525670547) (lf 117108525670547)) (lf 3959840803) (lf 5436465227) (lf 16040943847)) (node (node (lf 120407194820755) (lf 13422878792) (lf 120407194820755) (lf 120407194820755)) (lf 855786745484361882) (lf 118761685827734) (lf 17114587327)) (node (node (lf 11208532131) (lf 14362001448) (lf 11208532131) (lf 11208532131)) (lf 5033746499) (lf 7181492323) (lf 3227943))) (node (node (node (lf 9961593105864873607174) (lf 3440987) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234853) (lf 136355146301546) (lf 7315234853) (lf 7315234853)) (lf 114912455598217) (lf 130307900334251)) (node (node (lf 87421443301523) (lf 1089543) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 8781650092566125297862) (lf 9372022478413690945710)) (node (node (lf 14832345243) (lf 17046683655) (lf 14832345243) (lf 14832345243)) (lf 68723570810909) (lf 1117012018828214424) (lf 3350935)) (node (node (lf 55528894308389) (lf 15704342580) (lf 55528894308389) (lf 55528894308389)) (lf 46734412161093) (lf 59930162520133) (lf 3309873)))) (node (node (node (node (lf 873787397950718084) (lf 3350935) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 126456320278586) (lf 127005875298467) (lf 127005875298467)) (lf 8412670172896167501956) (lf 61029808365607)) (node (node (lf 1204243) (lf 3539303) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 129207314784459) (lf 13429788191944845393964)) (node (node (lf 1261025489527668744) (lf 14630469637) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 855785096552431766) (lf 1744981) (lf 3080313)) (node (node (lf 12819095707) (lf 15436226662) (lf 12819095707) (lf 12819095707)) (lf 69823216705591) (lf 139103053766813) (lf 3260687))) (node (node (node (lf 1237127) (lf 3408201) (lf 1237127) (lf 1237127)) (node (lf 58827026554915) (lf 125358553464916) (lf 58827026554915) (lf 58827026554915)) (lf 118211393151171) (lf 1044962122311188646)) (node (node (lf 801725406134829203) (lf 3506547) (lf 801725406134829203) (lf 801725406134829203)) (lf 3288703017) (lf 14027432139) (lf 139104127590605)) (node (node (lf 50031738740763) (lf 1187975) (lf 50031738740763) (lf 50031738740763)) (lf 105016045559963) (lf 1761367) (lf 16980484317)) (node (node (lf 88521290481808) (lf 119856968712216) (lf 88521290481808) (lf 88521290481808)) (lf 4228358193) (lf 1144036915530023070) (lf 3490073))) (node (node (node (lf 1286277) (lf 3424597) (lf 1286277) (lf 1286277)) (node (lf 837765199746654370) (lf 136354072559706) (lf 837765199746654370) (lf 837765199746654370)) (lf 1477220814650114056) (lf 61030211084363)) (node (node (lf 954848893111279748) (lf 3473789) (lf 954848893111279748) (lf 954848893111279748)) (lf 12282388643) (lf 7449731147) (lf 17114718439)) (node (node (lf 981871590655615122) (lf 14362402902) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389107771) (lf 136903762043093) (lf 2089213)) (node (node (lf 11476983971) (lf 15704342568) (lf 11476983971) (lf 11476983971)) (lf 13356277955) (lf 7181459491) (lf 3457321))) (node (node (node (lf 1302663) (lf 3375457) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 139654620758136) (lf 11611234469) (lf 11611234469)) (lf 7969930299079227113608) (lf 131407411765419)) (node (node (lf 118209782161559) (lf 1187973) (lf 118209782161559) (lf 118209782161559)) (lf 1396149973036711958) (lf 5436448841) (lf 1958097)) (node (node (lf 12684861589) (lf 1187880) (lf 12684861589) (lf 12684861589)) (lf 103916332482716) (lf 190221619183642) (lf 3514795)) (node (node (lf 125905692565667) (lf 102266795671606) (lf 125905692565667) (lf 125905692565667)) (lf 97926090784102505085681668) (lf 1603340847750594596) (lf 3424565))))) (node (node (node (node (node (lf 548883) (lf 3408183) (lf 548883) (lf 548883)) (node (lf 30239321546787) (lf 125356540198966) (lf 30239321546787) (lf 30239321546787)) (lf 117111747289283) (lf 128108474425509)) (node (node (lf 1695919) (lf 3375461) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 1663051) (lf 1062978719843958954)) (node (node (lf 6715326495144419672198) (lf 425989) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107957911) (lf 941365585509941392) (lf 1908913)) (node (node (lf 2214846491) (lf 12483436602) (lf 2214846491) (lf 2214846491)) (lf 4228341815) (lf 121510733373595) (lf 3227913))) (node (node (node (lf 565253) (lf 3506497) (lf 565253) (lf 565253)) (node (lf 26940786663461) (lf 116561655005256) (lf 26940786663461) (lf 26940786663461)) (lf 56630151028807) (lf 1612349146650951718)) (node (node (lf 1812127763) (lf 3309933) (lf 1812127763) (lf 1812127763)) (lf 16040468655) (lf 981897982156300482) (lf 15906726061)) (node (node (lf 119309428007063) (lf 15436128358) (lf 119309428007063) (lf 119309428007063)) (lf 136351858475160) (lf 186922681532436) (lf 16712016057)) (node (node (lf 8191210140627843104918) (lf 16912449553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309471) (lf 1135028616360984732) (lf 3195157))) (node (node (node (lf 79790579942186610048679940) (lf 3195211) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736881380318609451) (lf 139652204838996) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 8486430125394151096454) (lf 128108608659657)) (node (node (lf 29139004497941) (lf 3424633) (lf 29139004497941) (lf 29139004497941)) (lf 3691421747) (lf 14832771277) (lf 61030076833871)) (node (node (lf 87421711769747) (lf 425991) (lf 87421711769747) (lf 87421711769747)) (lf 105015911276699) (lf 188022327394326) (lf 25636626542)) (node (node (lf 6644080675) (lf 138548666662936) (lf 6644080675) (lf 6644080675)) (lf 1441185969645944864) (lf 23622975520) (lf 3277083))) (node (node (node (lf 1679533) (lf 3408215) (lf 1679533) (lf 1679533)) (node (lf 3288703019) (lf 136354743648356) (lf 3288703019) (lf 3288703019)) (lf 128106595147973) (lf 13355938164705535475786)) (node (node (lf 47832447000599) (lf 3408255) (lf 47832447000599) (lf 47832447000599)) (lf 33538661834789) (lf 16040730831) (lf 140203773485287)) (node (node (lf 4093878299) (lf 15436144742) (lf 4093878299) (lf 4093878299)) (lf 68723570860061) (lf 136903762026697) (lf 3187075)) (node (node (lf 8338730055520019054755) (lf 12482723892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15235375299) (lf 15772475619) (lf 3244331)))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 138550679928886) (lf 56628540153895) (lf 56628540153895)) (lf 125907840344261) (lf 1062977070778040516)) (node (node (lf 270353) (lf 3506533) (lf 270353) (lf 270353)) (lf 1433647) (lf 58829979607107) (lf 59930565189709)) (node (node (lf 7896026205551422750854) (lf 12482723845) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642841255) (lf 5704933395) (lf 679987)) (node (node (lf 4228112411) (lf 14228267092) (lf 4228112411) (lf 4228112411)) (lf 4228309039) (lf 999920078253801626) (lf 3244301))) (node (node (node (lf 1613957) (lf 3227973) (lf 1613957) (lf 1613957)) (node (lf 1333088032240467976) (lf 126457259802696) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 98531217785703672605851654) (lf 131407277777063)) (node (node (lf 82814444134824463330082835) (lf 3309935) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226791) (lf 5436448843) (lf 139104127639757)) (node (node (lf 7969822190145161576596) (lf 16644087928) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638576115739) (lf 121510330671253) (lf 2072701)) (node (node (lf 270367) (lf 10200875032) (lf 270367) (lf 270367)) (lf 140200551833775) (lf 140202699612367) (lf 3211543))) (node (node (node (lf 368669) (lf 3457357) (lf 368669) (lf 368669)) (node (lf 102815948431523) (lf 128657222615126) (lf 102815948431523) (lf 102815948431523)) (lf 1646665) (lf 16712016101)) (node (node (lf 83418980732527781374738436) (lf 3539321) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959873587) (lf 15906611405) (lf 69826438291535)) (node (node (lf 120407060603027) (lf 12482723847) (lf 120407060603027) (lf 120407060603027)) (lf 855787295844221082) (lf 122609976533143) (lf 210015244632126)) (node (node (lf 3422904355) (lf 12482723880) (lf 3422904355) (lf 3422904355)) (lf 4765294659) (lf 7181475939) (lf 3178789))) (node (node (node (lf 385055) (lf 3539287) (lf 385055) (lf 385055)) (node (lf 4094042157) (lf 136354877866086) (lf 4094042157) (lf 4094042157)) (lf 128106595147913) (lf 131407546245323)) (node (node (lf 84023517438318590189256710) (lf 3539327) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1387141674136125460) (lf 14966972615) (lf 140203773485231)) (node (node (lf 10805813403) (lf 16644104312) (lf 10805813403) (lf 10805813403)) (lf 8389107757) (lf 1117012018962530504) (lf 3260675)) (node (node (lf 55528894275619) (lf 14630469684) (lf 55528894275619) (lf 55528894275619)) (lf 55530236715075) (lf 15772442787) (lf 3522861)))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 117660227125306) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8412634141899923931268) (lf 1062977070777794724)) (node (node (lf 1319057) (lf 3424615) (lf 1319057) (lf 1319057)) (lf 7449485359) (lf 129206509478091) (lf 68726792429645)) (node (node (lf 1261025489527685140) (lf 14228168788) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 855785096552530086) (lf 6107586627) (lf 2039929)) (node (node (lf 12819112095) (lf 15301640209) (lf 12819112095) (lf 12819112095)) (lf 8523341855) (lf 139103053766869) (lf 3162383))) (node (node (node (lf 319495) (lf 3227975) (lf 319495) (lf 319495)) (node (lf 25841543503907) (lf 139651399532616) (lf 25841543503907) (lf 25841543503907)) (lf 118211393167559) (lf 127008828350631)) (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 7315529805) (lf 15906676909)) (node (node (lf 1269787) (lf 17046741118) (lf 1269787) (lf 1269787)) (lf 11584825526706189451290) (lf 118761551593620) (lf 208915598770236)) (node (node (lf 270361) (lf 109961363914776) (lf 270361) (lf 270361)) (lf 1144019321196298398) (lf 1144036915530088654) (lf 3408153))) (node (node (node (lf 1286289) (lf 3342675) (lf 1286289) (lf 1286289)) (node (lf 129204361715875) (lf 125358956118106) (lf 129204361715875) (lf 129204361715875)) (lf 44535120437257) (lf 1117020816129425608)) (node (node (lf 117108525703317) (lf 3391869) (lf 117108525703317) (lf 117108525703317)) (lf 3959840787) (lf 5436465223) (lf 17114718443)) (node (node (lf 120409073901723) (lf 14227767303) (lf 120409073901723) (lf 120409073901723)) (lf 1548349) (lf 999917878962077846) (lf 140203773386943)) (node (node (lf 11476967587) (lf 14630469672) (lf 11476967587) (lf 11476967587)) (lf 5570617411) (lf 6913024067) (lf 3375401))) (node (node (node (lf 1302673) (lf 3490139) (lf 1302673) (lf 1302673)) (node (lf 7315365933) (lf 138554169589866) (lf 7315365933) (lf 7315365933)) (lf 128107668906181) (lf 130307900137643)) (node (node (lf 100615582834835) (lf 1106053) (lf 100615582834835) (lf 100615582834835)) (lf 30239992635415) (lf 1712209) (lf 1958125)) (node (node (lf 10805813397) (lf 17046757502) (lf 10805813397) (lf 10805813397)) (lf 95509714816837451367415836) (lf 1794139) (lf 3416479)) (node (node (lf 55528894341157) (lf 16643981364) (lf 55528894341157) (lf 55528894341157)) (lf 55530505183301) (lf 59930162520101) (lf 3309875)))) (node (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 128655343566906) (lf 127005875364007) (lf 127005875364007)) (lf 1630279) (lf 61029808136231)) (node (node (lf 1543675923) (lf 3359083) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 120410416439491) (lf 13429788191944442740780)) (node (node (lf 101715094462613) (lf 14630821978) (lf 101715094462613) (lf 101715094462613)) (lf 855784546461073558) (lf 46734814781461) (lf 3080313)) (node (node (lf 14966579355) (lf 15704342545) (lf 14966579355) (lf 14966579355)) (lf 69823216672815) (lf 139103053717709) (lf 3293455))) (node (node (node (lf 1368199) (lf 3457353) (lf 1368199) (lf 1368199)) (node (lf 58827831894059) (lf 126458065109076) (lf 58827831894059) (lf 58827831894059)) (lf 127007486173379) (lf 1071984270166769830)) (node (node (lf 1220629) (lf 3539315) (lf 1220629) (lf 1220629)) (lf 11215841098488869093392) (lf 13758980293) (lf 139104127590573)) (node (node (lf 50031738707987) (lf 10200743943) (lf 50031738707987) (lf 50031738707987)) (lf 103916399648939) (lf 47834326425623) (lf 16980484285)) (node (node (lf 88521156264080) (lf 125354526933016) (lf 88521156264080) (lf 88521156264080)) (lf 4228358177) (lf 1144036915261587614) (lf 3522841))) (node (node (node (lf 1417349) (lf 3473749) (lf 1417349) (lf 1417349)) (node (lf 1053937981860438178) (lf 138553095848026) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1477224663142154248) (lf 61030211084331)) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (lf 12282388627) (lf 7449731143) (lf 16040911055)) (node (node (lf 981886983818403986) (lf 14630838362) (lf 981886983818403986) (lf 981886983818403986)) (lf 33539064504365) (lf 119311441764505) (lf 2089209)) (node (node (lf 12013854883) (lf 16643981352) (lf 12013854883) (lf 12013854883)) (lf 13624713411) (lf 15504023779) (lf 3506473))) (node (node (node (lf 1433735) (lf 3408225) (lf 1433735) (lf 1433735)) (node (lf 12684992683) (lf 139654889193596) (lf 12684992683) (lf 12684992683)) (lf 8560226109437932765320) (lf 129207851638955)) (node (node (lf 100615985488019) (lf 10200743941) (lf 100615985488019) (lf 100615985488019)) (lf 1396146124410372118) (lf 12396576851988690042896) (lf 1941737)) (node (node (lf 14832345237) (lf 426001) (lf 14832345237) (lf 14832345237)) (lf 138551150198956) (lf 190221619118106) (lf 3547567)) (node (node (lf 94569074278532) (lf 109963377180726) (lf 94569074278532) (lf 94569074278532)) (lf 97926681079912863791333380) (lf 1603336999258325028) (lf 3473717))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613411) (lf 126456051843126) (lf 56627600613411) (lf 56627600613411)) (lf 125907840311491) (lf 130307497681093)) (node (node (lf 927837191354318982) (lf 3391845) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218149) (lf 58829979623499) (lf 1071985919098699946)) (node (node (lf 7895918115861830975622) (lf 1089588) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015777091751) (lf 5839167571) (lf 1071986469257216176)) (node (node (lf 2214846487) (lf 13422362641) (lf 2214846487) (lf 2214846487)) (lf 4228341807) (lf 122610245001371) (lf 3260681))) (node (node (node (lf 1122437) (lf 3522881) (lf 1122437) (lf 1122437)) (node (lf 22542605918217) (lf 117661166649416) (lf 22542605918217) (lf 22542605918217)) (lf 56630687899719) (lf 13208364209366475784230)) (node (node (lf 3422740499) (lf 3342701) (lf 3422740499) (lf 3422740499)) (lf 11745452199) (lf 1053955576194228418) (lf 139104127639781)) (node (node (lf 119309428007061) (lf 15704342533) (lf 119309428007061) (lf 119309428007061)) (lf 16644513944) (lf 121510599237829) (lf 16711884985)) (node (node (lf 1318945) (lf 16912621692) (lf 1318945) (lf 1318945)) (lf 140200551866551) (lf 122610245099727) (lf 3227925))) (node (node (node (lf 79791760533807327459983364) (lf 3244363) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218878664867) (lf 119861129461846) (lf 96218878664867) (lf 96218878664867)) (lf 8486466154191170060422) (lf 16712016103)) (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (lf 3959857203) (lf 15906513101) (lf 61030076833839)) (node (node (lf 102815008792731) (lf 1105972) (lf 102815008792731) (lf 102815008792731)) (lf 105015911211163) (lf 1540278906820018198) (lf 210015244632126)) (node (node (lf 2886000675) (lf 139648178307096) (lf 2886000675) (lf 2886000675)) (lf 175926021586976) (lf 23622975520) (lf 3359011))) (node (node (node (lf 918828892453732484) (lf 3424599) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3020251173) (lf 138553766936676) (lf 3020251173) (lf 3020251173)) (lf 110514274869385) (lf 13355938164705535475754)) (node (node (lf 47832446984211) (lf 3441023) (lf 47832446984211) (lf 47832446984211)) (lf 33538661834773) (lf 13893198023) (lf 131407411994831)) (node (node (lf 2214830101) (lf 15704342535) (lf 2214830101) (lf 2214830101)) (lf 4094074925) (lf 119311307448473) (lf 3195139)) (node (node (lf 1351717) (lf 13422362676) (lf 1351717) (lf 1351717)) (lf 1017924579749298371) (lf 15504007363) (lf 3260715)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 139650191573046) (lf 56628540137507) (lf 56628540137507)) (lf 125908377215173) (lf 1062977070778040484)) (node (node (lf 401425) (lf 3539301) (lf 401425) (lf 401425)) (lf 3288719403) (lf 12175256455500821782594) (lf 59930565189677)) (node (node (lf 1253401) (lf 12483338298) (lf 1253401) (lf 1253401)) (lf 105015642841239) (lf 6107619411) (lf 203416228479026)) (node (node (lf 4228112407) (lf 14362001425) (lf 4228112407) (lf 4228112407)) (lf 4228309023) (lf 120960977551514) (lf 3260685))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (node (lf 1333091880732508168) (lf 128656283091016) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 113812943986883) (lf 128108608413863)) (node (node (lf 10134659219) (lf 3342703) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 5167996997) (lf 139104127639725)) (node (node (lf 7969822186296669536392) (lf 16912449541) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 94902964506261946789871642) (lf 120960776315076) (lf 25502392428)) (node (node (lf 2214830105) (lf 10200973336) (lf 2214830105) (lf 2214830105)) (lf 140200551833759) (lf 140202699612319) (lf 3227927))) (node (node (node (lf 630813) (lf 3178833) (lf 630813) (lf 630813)) (node (lf 129204227498147) (lf 136353804124246) (lf 129204227498147) (lf 129204227498147)) (lf 44535120453701) (lf 15638241481)) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (lf 3691405347) (lf 8707854109071898132676) (lf 69826438291503)) (node (node (lf 120409073885339) (lf 12483354682) (lf 120409073885339) (lf 120409073885339)) (lf 855787295844155546) (lf 122060287959238) (lf 17114718431)) (node (node (lf 6644129827) (lf 13422362664) (lf 6644129827) (lf 6644129827)) (lf 5033730115) (lf 6778806339) (lf 3162407))) (node (node (node (lf 647199) (lf 3359067) (lf 647199) (lf 647199)) (node (lf 7315267629) (lf 138553901154406) (lf 7315267629) (lf 7315267629)) (lf 119311039013061) (lf 131407546245291)) (node (node (lf 84023517546408279848181766) (lf 57349) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 1387137825643986964) (lf 16040714439) (lf 140203773452495)) (node (node (lf 10537361557) (lf 16912449543) (lf 10537361557) (lf 10537361557)) (lf 8389107741) (lf 1117012018962530456) (lf 3293443)) (node (node (lf 29140078370853) (lf 15301640244) (lf 29140078370853) (lf 29140078370853)) (lf 46734412128323) (lf 8634112179769926238370) (lf 3178801)))) (node (node (node (node (lf 1597587) (lf 3277117) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 119859250413626) (lf 100617059360931) (lf 100617059360931)) (lf 8412670170696942895236) (lf 1892455)) (node (node (lf 1450129) (lf 3457383) (lf 1450129) (lf 1450129)) (lf 3154468903) (lf 120410282221763) (lf 68726792429613)) (node (node (lf 1261021641035644936) (lf 14362001413) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 855785096552530070) (lf 6107586579) (lf 3080313)) (node (node (lf 14966595743) (lf 15302008932) (lf 14966595743) (lf 14966595743)) (lf 34638576148527) (lf 121510733455517) (lf 3211535))) (node (node (node (lf 581639) (lf 3342663) (lf 581639) (lf 581639)) (node (lf 58827026571307) (lf 117661971955796) (lf 58827026571307) (lf 58827026571307)) (lf 127007486189767) (lf 1071984270166999238)) (node (node (lf 12013723795) (lf 3424627) (lf 12013723795) (lf 12013723795)) (lf 26941189365801) (lf 7315497029) (lf 16980484301)) (node (node (lf 50029725442067) (lf 1187847) (lf 50029725442067) (lf 50029725442067)) (lf 11584834533905444192282) (lf 120960574849172) (lf 208915598770236)) (node (node (lf 88521357631641) (lf 116558433779736) (lf 88521357631641) (lf 88521357631641)) (lf 1144019321196232862) (lf 1004422578034032798) (lf 3424537))) (node (node (node (lf 1417361) (lf 3375445) (lf 1417361) (lf 1417361)) (node (lf 129205167055019) (lf 126458467762266) (lf 129205167055019) (lf 129205167055019)) (lf 1477224663142154308) (lf 1925227)) (node (node (lf 702645114753925252) (lf 3416479) (lf 702645114753925252) (lf 702645114753925252)) (lf 92484965266054652776169490) (lf 7449747535) (lf 16040943823)) (node (node (lf 120409073868947) (lf 14228185172) (lf 120409073868947) (lf 120409073868947)) (lf 4094124085) (lf 122060220711062) (lf 140203706269886)) (node (node (lf 12013838499) (lf 15301640232) (lf 12013838499) (lf 12013838499)) (lf 6644359235) (lf 6913024035) (lf 3408169))) (node (node (node (lf 1433745) (lf 3539291) (lf 1433745) (lf 1433745)) (node (lf 90673421238059478307651620) (lf 139653681234026) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128106595131529) (lf 131407411962059)) (node (node (lf 118207768879251) (lf 1187845) (lf 118207768879251) (lf 118207768879251)) (lf 11437260579116744491030) (lf 5436465229) (lf 1958121)) (node (node (lf 12684894365) (lf 10201735192) (lf 12684894365) (lf 12684894365)) (lf 139100906021037) (lf 50033349713947) (lf 3449251)) (node (node (lf 88253503491431971867082756) (lf 16912449588) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 55531042054213) (lf 59930162274341) (lf 3375413)))) (node (node (node (node (lf 73733) (lf 3408193) (lf 73733) (lf 73733)) (node (lf 819750800901554310) (lf 136351925076026) (lf 819750800901554310) (lf 819750800901554310)) (lf 47833655337027) (lf 1612349146651181126)) (node (node (lf 1812111379) (lf 3391851) (lf 1812111379) (lf 1812111379)) (lf 11879702699) (lf 129206509461699) (lf 15906726117)) (node (node (lf 119307280507029) (lf 15301640197) (lf 119307280507029) (lf 119307280507029)) (lf 136901614297241) (lf 186922681647172) (lf 3080313)) (node (node (lf 12819095703) (lf 15704662122) (lf 12819095703) (lf 12819095703)) (lf 69823216672799) (lf 139103053717661) (lf 3326223))) (node (node (node (lf 1630343) (lf 3490121) (lf 1630343) (lf 1630343)) (node (lf 58827831861283) (lf 128657088397396) (lf 58827831861283) (lf 58827831861283)) (lf 127008023044291) (lf 1071983720075411622)) (node (node (lf 29138736029715) (lf 3252619) (lf 29138736029715) (lf 29138736029715)) (lf 11879702701) (lf 14832738507) (lf 9298226494919463764140)) (node (node (lf 10404224882845128286226) (lf 10201653272) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916399648923) (lf 188022327492678) (lf 16980353213)) (node (node (lf 1335331) (lf 126454038577176) (lf 1335331) (lf 1335331)) (lf 4228259873) (lf 2883664) (lf 3162395))) (node (node (node (lf 1679493) (lf 3490133) (lf 1679493) (lf 1679493)) (node (lf 1053944578930204834) (lf 139652607492186) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1477224663142137864) (lf 59930565173323)) (node (node (lf 47830433718291) (lf 3539325) (lf 47830433718291) (lf 47830433718291)) (lf 12550824099) (lf 14027448523) (lf 16040911023)) (node (node (lf 1286173) (lf 15301640199) (lf 1286173) (lf 1286173)) (lf 33539064504349) (lf 136903762043081) (lf 2072825)) (node (node (lf 15235080355) (lf 16912449576) (lf 15235080355) (lf 15235080355)) (lf 15235326147) (lf 15772459235) (lf 3522857))) (node (node (node (lf 1695879) (lf 3440993) (lf 1695879) (lf 1695879)) (lf 15906218155) (lf 8560262138234951729288) (lf 1071986469458690250)) (node (node (lf 118208171532435) (lf 10201636888) (lf 118208171532435) (lf 118208171532435)) (lf 1396149973036613654) (lf 14027448525) (lf 1941713)) (node (node (lf 14832607389) (lf 1187892) (lf 14832607389) (lf 14832607389)) (lf 138551150198940) (lf 1558295504352788506) (lf 3383707)) (node (node (lf 1026915284114751620) (lf 116560447045686) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 112713432342723) (lf 13134568224772871192612) (lf 3506485))))))
set_option maxRecDepth 524288 in
private def p2263850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18da3e8c0070fa231ee4688766957f06d41e447698ed20fc455f4c7983662ace559807298ef09ac1e04c7581ca150a639c099012e016402b86db0eb61afc3834c7181ca0bf2637c2c505f531b633586670962123a635c68b152531a60d6838f078d319e06282ec96ef031c5bb4c65836a1712631c357078531860da811898bf0b1c1ab82ea98bb1e240294c5b83e62c2a62cc36b18af1ccc62acb670e35314e54388c498a31dd446a8bf4989f157c2b5899112ee31362838c4b818e1482624c3f70bf1311e1658aae988b1dd446a8a9298870e0c1a54aaf8eca2aba620c4270a7d30fe465877b0a4130f606382ec98770fdc2fc888b0a3d30e603986d10f3a21e44564c37847208fc2bd8579027204f42468487154d30d65a085fa9087233c421437f87ba12f420c437d86fe01841be4c338b96173453686d314e530c605b8104898f131c261860c985f1b7c616c2190c711f6e22087da985713242094c29887e309c31b85570dbe1b740818086984f006421f86370c761b7c10f4c2589921062611c5dd0c213086021811a983f154423485569573166c55c4c1d886e18da60dc55d0aa53066324863896b72e2438b4901916220f23edc6dd0c6d1de64828901177a03740118021003e1c6446088c311921dfc3ba877911c21fe43ed82ef165208b416182c5121a080c484831d07060e9c5ad4c178d12183260acb5316f1304e20e863e982318e4607c385181b080c17c4c0b87361d22604c9270d16247a603c295078d30165a188c29807069c2e04c01881e14d2590cb210c3d2ffe101831897fb218c29f4bfb8e5e2fe659d88d297ef158c3954bbd925624143af892f06d6008c0108bbc97eb0dac3994bf387221d225f8c4270e922fbe58e853e97db231c4334beb957a14fa5f4c8e310c52f9e323864d17cb248c5dc891e97c71e6c455881897c3174c5efc4270c3d2f762ef87128f3f008c01082c516991dce03987730f3d2f6e1b0833297b3143c2bd4bd78e221a025eac1570b212f4e42c88d710f92f461ed8444979f008400f81b502361edc5e6c77710fe17025e5c6cd0e892f2616282ee978f1dd442c8524978b055c1a94bc38d66019a3efc77d0fbd2f0634f87068fb3231c3ec4bbf967622125dec2f117772ed43994bb9804a008c5984bb7881e18325c9c6b717252ed654287fa97670b641a64b21964222625d8ca8510b52ebe2e5861e975b172c3114bab85b20e9c1a64ba9886a2c525d3c4390c6d2e962e08ba38e8a2e8659d887a973f2e5c3da4b9d855a021a5cdcb97103d2e6626b8744972f235c3fc4b9591ae221a5c9c6b900cd2e464658b8f91061eea313c6c30c4d2e36205852e9717200c471881c97131ddc46247bf919e1efa5c3c1a307711f0646887c0970b1c6c5c1cb3d0e912e0629f84dd0e892dfe3bf8b7d91c21d225bdc2d9062d2de6012802116ef141c2914b7586b61cca5b9c7790fb52dc62d38b6f8942164235ec6bd00cd2db63bf88e10e892dae21f855696d31ccc5b3c8c316cb235c46a4b638eea23543994b6196761fda5afc55b0e552c5e0128021162d2c7e58f822c96bb16ac2ab4b5b8e9224ca5acc6c10c712d5e58982ea96ab128c2c848018efa20025a9c8590eea2d46461871a969f2cf438d4b4d8e3a230c46b87f905dd1dee3bd885e969710742a94b498a46222e44588b110b92d1e42f8b4591061ffa5a1c8d710b12d0656487fc967f1c843a38b3d91822cee47188e0967322444604b378bfa2cd6570871c966716a42ab4b318b9617f2597c8f1003a2cb616e82db00351f4e45f87d2901f1dfc4074b2b8c921b6c31e4b29858e2c9e011802105dd2c9621c8b14963f2c7c3ed4b23881e120a590c45b107f1dec41f4b1f8ef223243904b1d90ce231c4734835917e20d258dc50f163310ac29f4b178a12148a58ac5590aa52c4e38e8adf95be1fe2588c7c50fcf22ac3f34b0f858e0d841754b0d858a083417786230fee2246471889096170fdc2fe4b098b9617ea583c17f0b4612fc2668684960b156c2a84b03858a2384473877f0eee1fdc40e880705da0f0c08882fa96030a3c1204aff879e12bc24783fd1086233c4154afd8c22183c26586b500cd2bee308860f0996104a577c4ef15dd2be612c868695ef1b4c3434af58b9a1a2c3324af38b9a1a2c549866515e3234c44ec8e311392bbe158808695db17a400d4aeb8b9a19aa574c33f0b152b9e124834e95cb0fa428f4ae38bc61c4a570c88715bf235c4614add81d2039c5464adb90122b66458889695af0bac56ac1e70c252b4e1d585b30ead2b4605e82ee959f05fc1a64acd869a068c2c54acb82ae162a564c77911152b1e07282fa958b0fdc28f4ac3841a0be255ecabd10c52b062f28712957f1d9c0034abd8efe215a55dc1fd0c252a9600381f515492ae62cc8066956f0b7c170801a956b1a0434382890982019a559c7971563014c3b4878a955f1d8c0034aad8bd6128c3424aab8bd617b400d4aa981922a9e0038aa580a61d8c467878895471c7417c8aa191822a7e471880295332a643ca4a9d90c61dfc54dc8c10e2d2a66467884e8d5b1abc3568066952f128454ac5ad0b112a4e1b58730952310e42a74a8f893a0f9a546c20f04222a2e00380730ece23443cb4a898f2e01ca543c72f150b1ddc46c4a8387be0f7433f4a8181f6154a53fc6350639) (q (ReplayFast.packedGroup 6 0xf842c88da70e2536a63898b2d91f624ec5964da780ea015416c82dd02b1369636086809b4723ec49d843f15da006c16d87129b430e0c3a34d9f872226026cec1f305dd366e2138d558a7e187c681cad910d12cf604c8093127601e424084830802112a2d0cb3d0e890cb66cd89a31aaa16844c987650e7e1cec3ad89ab1a06264419687169a07340c5c24d9b8ebe35526c6c72f1b1a23626ccc12b12ed365e04c80970d121a2c38386d3133d365662a8b7496d30d545b4483d9192010c458883d08b5364e36087469b230e0c18a4d8f8c8618e26c6c8c710ce14fa6c5c65116451dde1c1839107161dda6c4c50f18810cb628788c3118a230446b88c711c621c4473832c9b0f143c693ca9d0a7d340e1c1807500aa0e441c58981130a0b641a6815b016a1542196cd030af61d24161813507060cb46934b238132024c5914ab7956e096a6c2c3e9168b1c5c602851e90bf217c5a282ec9b070e2c3a34d8191ae08cc40883309afb039466f839119ee0bea664c2fb15ba0be23ccc79900e51c7e320860c8b43264c02a80590b42168c6648c9f0ad2268c2ae8991021e35f42878b4f0e92063c3a2829d126e022438f88c31182235c471887110c615e42bd853f09b20294039879b11561ec45f980ea999334e46644d7f90fe34526bec55d0ad226444d18ce38a1e338a6bdcba10b8135e62e38881910622026bbc01702ae32f26bac47b131135ce3ae8d7193461d6c6a44d6f8daa1d5a6b3c1e10e252bc657886668eeb1dd46b34d6d96ce1ce26b5ccf10c4135a62518aad069216426b3c8d50e5d359662b89a29ac702f41764d6183e625ea6afcbbb05d5357646c87329ab734cc2e04d5986c21cca6aac05900aa168a3b2c7651aaa1d744d18d498e36230c3ba88d51a92269a6abc3550e6534ce5f4887a8ecb34cc3b2807900ea16542db4d559a6601e403a85bc9a8f172c6494d3b8e6607cc46f880105d534ce6a38d331a76269c6a9c98113562fcc3bfc8e10efe234c6a44d5197f21cca6a7cbf90e89314e62987189a9b25dc6a5c1b50b8221f43ba88d51a931ccc1b5897e9a8f34cc4d58d3b134e01e403a805700aa0e044bf836b0e66234c3bf88e10e920e0c1c5898505b216ec2c1834c9a8b0dac6a1c5c10e6635065b2887c9a7f025404980fb1a7b0c7c0984d3b8eca01e403a85950b7534e665f897695f317b457c4d37858a0baa69ac0bd1a5934ce02a80590b521d6c2d14d3181f6306a697c3bd0b8134b61f4853499fb33d4389488783e62c223b2c05900aa33f43b285a90b411d9667f898d00b201544d585a10b02160c4438764976719e41a94887910e1a8403b80570e7e1bdc3af86830cfe268c0f187110e2e096c460834d16fb1dfc1c18b7c910f34ac360875f13461e265a787448eef26145d989808ecb267c4d5893711ee022469487450e921b0414e86c90d86266c3af89a30e2e230c46287750eee2164443887f0b82062403987950eca1e2469586410c92265c4c485cd190a0fdc5858c490a4a09cc0b380529a57026404b873b0e0d34a6470877f11821c5c6644d27869a2612692c6c10e89348e44a87771a43239c3a24d1f8d1217e268ec7171a37230468cc77f11c22fca68bc55f0e5534560da85c09a27031c1774d11841a1882687c31f12ed34364738807918e201a685c8e71a13231c44a4d0783e60bac5a08b0a9a0b23ac3bd851e987f30fc38e4d0390de22cc47085790e1e1d1424285c90cc61b0433f899e9a03179433f4cff80b201542d24cfd80f201d42de805900aa1d6c2d24cfb86ae0cca67cc05711f6075c0fe4cf790d6220c4054cf5802a005c2f74cf390ca235c45a4cf1841a25ea677c507084e0fdc29f8abd0a3d33b604c809300f224ec02c88fb0896106423e4aed927623ec2f38aec97d72fac66a4ceb83e60bc2674c1f31661339e4c88ce58a0e338e54e854099c32fa44604cdf81ca1502665c099012e016402b8cca99bb1b043834cdb8a0e147a66cc759134d334e20e847c99971d143608c8199021c1a661c3830e91323e646899f017a330c4bb8c8f134e1d7c4d1899f191a330c4bb8ccb131a173466989910ac2262466bcb351615334e4d1899f191a330c4bb8ccb017a263438b88c30eea216466a4ccb817a323c4d385cd0ad214a44d1897f0e2e230c3ba87f9110e17ec34482f1198f0d543a04c8f8b9a1a2c647898d0ad2332a647c72f11b21ddc42d888919aa323c4c84cc39986331c6694cd58a0e1482669c99f0b9a32344d385fb150f2a1c4444cd183561712667c21b0c7d333610d863a999732d44d14cc7998e33263af89a2998f2cd46618c8d133e33162e685fa9987267c34589a70ebe33064d18cbf836a1c6c5e6cbcd118932f6253859099770e2c3a44cb9836a0f0a65bcb1305e132d659a85fa996717bc389482791da0f0c3bec77d104d32c6253858e995f109c656c6c30c3d32ae1aa80bd05e225fa542ca85111132a62138622994f1b0c3104ca5844a0f02651c3f50bf132862888aae993f1d6c4d54c9d81ca326e1c282fa993306cc2e041b18362170264bc68b0e61325627c85c6992708343114c918d161cba647c5610aba2624624898c991b25ec645c1f312fd3226285850d154d321e38e8aa105f532162e6868d07f217e2401c80311c61eca641c68b18fd32063af86be98ff1d7c4d34c7d8d82) (ReplayFast.packedGroup 6 0x3842431c4bd10c50dfe016837e9c7705fc2d28e3980ca0e0271bc4a10b1138d625086849c6718ec1018e3185f234343a34e2f894213ca450c8b11141227e62a8c968ff7231c3fd479791ae227a3c5c3730d9201cc3cb88d10f161cbc349869100a538b6354867f097a18326b6cd6d0e3538ae0ce834c9c531a8c35280669c4f09441a547958f2a01ca712c27f04b9388e26486129c4313d42e2437386e61cca3c8c05310f21e4270fc50f0a7d33de16280e505fa33dc2a24e1d96ca219270dc0dd05f92f8e5f1807298f731ec0034bd797ae0d2a70cc05307f61e34416c8bf1059385e149829105f138561aa8d629c271c3466f4e11816205bc06c4e0f89ea10742404e0d83ba076c1a54e0b8e22177c2f1825d069538263608e07883a18da702c6c30e89380e27e8a99953201ca700c259069537fe201860c9bfb16a43ab4dfb883a37ea59ccb390e2d37ee27a847a9bf308cc1a94df7893e0f9a44bc8b10d82225c3124df58a1e28e26f9c40d0c192ad61a9834b02e22ad25e1c6b5178537c603987950fdd20c646788309bdf17ec30085cf07f5225646388950c4137b6166839b066537ae10d831c876b067c0d18b0487670ed404083b29bd3109c38b8ce10a89379e46c887f1b6e1cca666c5e919992ade55b88949bcb110c27084ef0e0d378e1d28aee9bc30aac12e4ddf8b3e16740334ddd8b8a135429f4ddb80c601941bd4dd988da154a6ebc7191672188a6eac35b14392bee57d8dd3805a184261dc5cb187537461668dcf870a0be26e6c2c30e2522d645a870e973b00f45ce4dc9805200b429a4dc78a122b126d6c64d0c2935d616382c513f535ce2ad8532918b07cc46288869a9725b40434cff833e155a679c5cb0b9a29aa3cac8cf0f2923165a082ea90c70f7425348598e1e33cc29f4833805200b429b47678ece1fe66b989aa8ecf08d43bf87430ec108d64cb82350efe268c196899b0c6216544c685070a7602640498b450ece0fa41fb856f1312192424147678c620cb42ca898d0a0e1dfc4d18717168a230c46288c107f20fdc1f888d7118e238c42c87f910fe218c290810f126e022447b853f0a8216fc2e0809d09aa059c216883312f623443c587a50ece014c065800710cf07bc1b382c905d508d6318832d0b2a2634283877f134608d469347c980e603ac3cd88ab0f6108d63bf89a3153a18c419685950efe14ec4d188670ada15bc4cb898d0a0e1c5c5a288c307f2235c42c82350a411d8e1c18756846b268c4cb8717118a231c43f88c311ae1f24214842b021e15042df85c1013a06b40d9844d0b9624dc04488f709fa25ec4278851119e23443b187950f161e94003807300a6032c10381ed059208d40e84bfd858e0baa445c51f111617f2433c867131923861d3831c90cf141c38b8b4511820fa44718c4f17f91dfe3af8cff0efe15a44bb8d4b134d1eee1628ac68eff343c19686310efe33fc3dd864d133614ec6b48989084e269c04c8097012a024c03b80790e8635d438386c10de61d142ef88e711c2183446388e30a5a219c43d85450b8203740da8d989aeb1a2434f899f0d8635365fd87448f77269c29d89971336172c6b48989084e1eec6a6861e9ad3194c59e4d4d912a231c47387451a1f1d744d54aab9922267a46ac6890e5d1eee360875d1356265c4cd85cb0a76026404b87bb167a1c1c4c48689084e1cbc46c88d311aa231c47188d710ce2254470887d0a8a188c5f987490b8203741018981070606d4687831a8f771b043ae89ab0d86267c03b805711f624ec55586fd0f752aae32988fb1276016455585eb082a14d40688d4c9aa7080c3114a87950e17e2627c099012610742138d748eff0cb46a985951b8e191c3bf85e50c621d943898c4f094616446d6873b1ad1313e4c685e50a7623ec49d807900b21064596898112fe373428380990126120c23e856b189e10744bb885701ca238c43185429aa71dfc2f2832d0eca269c3898dc9165a35cc6a94dcd8886372e36986369b93179425185911b5a0d2457b4dc78efe191c5e0c099012e1b4c5e04d8b8aca362a6e2cbb10a3d216e463885a99970d24389477f8c8e1d7c4d3877f0eba26ac3a48bf319960e2c4c085dd1b8726146d1c2d90e25222646388888f6f231c3db46318c62268c3af8da29b6736cc4744da39b4618c44d1899100aa01642ad85a49b47368c4d3897f13021d944c8855101ba35cc4d583911b3d3706190872a9b7f19f42c84d9f858a367c5fa4dbd86d6031c5fa88d9118e216c3fd82ed0e1a14826d1c9910c62268c3b2805500b216942ad8b050a9e04046d14dbb8c9a1caa6d1c9a70ab634fc6d1899b00aa23ec49d807912fe035c4bd8bf50a6a23641f48bd1118e362c4448ce9132d18c63188d489b7315645484db782d217026d3c5d30d8634426cfc8d9100e0bea318cd73135618c46cf8b849a57239c3a4480d9052203255bc8c711ce1d1a3ddc7130cfe1a0425181e1156d18c64c887650f76155c2a88da7087e2cb438986290c6234aa6d3c32d0eca24ec03c8db70ac211141f18da69b6f266c20e832d0b2a1c542b9871d086211ac4648b2d1a5622c438986c1112e172430f47bb865a16544c6899101ba03ec4bb871d036a232c44187bb022a36d6063897e9b672b6430f4db1802e02d465e4daf8cfa0d4a6d6c07500aa36ae05c81589b4f))) (q (q (ReplayFast.packedGroup 6 0xd74769c1ef05d520c6418882a9d4f141c47388eb10b62fb475387c69da322042df4ecf963a1d12766c74919723b2e3be88ec9d9313e45594d9b8ba6366a763c64d0c1d3b16176833319720f0c0b0809f030a05040668ec38f4e1f0a760c5d30d86213447287449d7f13bc2214ebd8bba190c31b4ebb8d62183a75cc40907cd3ade2ee860c9d6b13842824eb38bf62a243468ab09d631c4418b4eaf819a1db43d4479b83e20d6415d82390f353ab609e8aa69d571e9c3c64ea9812202342e249939326004c007801110dd3a9e440853f0b7e3a761eb84d50a42147c061844f09663a72752c2c710993a8e5bc85070af2136474a4ea18ed61f0a74fc187014a058409f479b8d1e1e6a74ec3fd105620c455785d708593a6e6058e99909a239274ac5d10b9e172c01b851f19aa0fdc0618e949d2f00dc26c8e95885a001c41b4e93858e2d0c5cb884d05de2ff42e785d10192030c1ae8aaf18ba3a461fc851e9d1f0e2c49f8e8d96c21d22745c50f0a8124fe1ab893e9d130b3417c4e8784961a0a742c53507b6154a741c5b10b66004a740ce6507c6154a55ac259156911be23784750e0d39fe45c8879113e22d25b3cb67192d39f6504868b140939ee0ce815a9cf301e403a85ba9cef2f0c03384110c2539d615582af03c939ce10c863e9ce3096471486809cdf38a433f4e6d810a13a4735c68711c6096a734c6490c6d399e27684e907cd399601f803b0aa5329e2e98ca69cab32ec72a4e5f9cbe398e53b868b14d139860ce81589cbf29dc7288a689cbb323c4cb4e5b99e6396634585f89caf0d6c64b4e5597e627ea729c8b510f239462e685f89ba700ac6e94d4794d227845388d47141d16e604085bc8b6b16e404185b49c9f01fc03d85bc9c9b1bdc37e867e9c9717ac3894e498342041a723c40b08f53916200847a9c8706840864e418bce18da614c0930095309e0ac858e92eb28144a589e292e325b42d1852e92db14d40be852e928f1d942c9894692d3040418b4965976a1cc24b0c06302b1257601f803d0c7d256e2e5820d109a188c4abc53d05f9254e30988d783aa235a4a7c9af063e278a4a5c1f3161d251e2c0859711c6019a4a1c64b0e5524fe163893b83e60baa49cc385078124c64fe82db05ba22ca48ec5df081223ee25183e691eb1594478c6510e55238e33f827f0d0d235e13d81fc91a307c458448cf8bce30a2463c5e7184d006e48c801a917f245445f48bd921622f245dc931117522e649688b8916f24d445b48b5925222d2459c911116522c648388b0915723fc4554883924a220a43cc92110f121d6481887490e3243c438486f923a21ba043c8fb010d21ae47d886a90ab23e442a4039804e00e2017c8f3005d206e00e881a8097009c0254049804e0122023c08b008d01160458044808f00c4023404580620112043c8f5010d004e009808680230044043400f801e021a00dc95b003522fe4ab801a917b252c00d48bb92e2006a45cc96d003522de4ba801a916b25a400d48b392a6006a458c947003522ae49f801a9107259400d487992c2006a43ac943003521c64a7801a90df257400d486b9276006a42ac939003501f603e801a80f701ec00d403f807e006a01ec03d003500e601c801a805f00bc00d481b91e2006a03fc07f003500ee01d801a80a7206c02940079036001a039c87900e51dbe43c876e8f1f22ac3c7477191561dc23b6c8ab0ed9212645588488f0f22ac3c3476b917e1daa3d7c8bf0f5d1e9e45f87a68f0b22fc3c2484591a221123f1c8d10fc51e9646887a48fc3233c3f047cf919e1f3a3d5c8cf0f551f1e46387c6909b235c45a482991ae21c2408c8d710211e8647187a08f27238c3c9481591c621ba13bc82904ed074641481d0815b20a405647f5905220523dec8290f791fb644188748fd7220c43544b9916212e23cdc8b10f351c3e45e870e8f9722ec38747c7916e1c3a3d0c8b30e1d1e7645c870e8a33215428c44b9909a12e216bc7f505ad09de3f682768f371fac13b41d18f9607423c9c7c703a102b63d080ac80e71e74039478f8f3601ca029c79300a51e363c680528ee31e3c02940078ee2001a3b7c76f000d1db63b680068ed71dac0034c29802630a2613c013184d2b760198adc951b00d45464de5807e379267ec0b919f938fe2e58dd69c5b177c7164d698aca35a2313c5d30c4d378e01f8de29bd70b6c6f54c2f8bd230ba076c03301d92bde2f28af6857b023c15e40cd804203320fbc02303ed07e601181f881e300cc07840eb806603aa077c03301dd085601a8214842700d4109442d806e10b21fec02507f92bfe0128afe87f700941fd4047803e011a022c01f008913f604884fc819700840654e3d8ca2345a69fc5631a7d2f063208bc097a300fc5e84c2b805a30aa612c02d184930c601d8c30889700fc2254443807e110a223c03f088d112601f8448888b00fc2224417805a105a025c0390095141604c850481af00a406b40d980520362160c097058106ee04a81ba809300e402441bd812a06f2580c26516012bbe01f8aee820b00ec08241078076041a085c03b0215042601d8108843f00f410f410d80760432209c02d0825036e01480da837302540dc4223807a088a110c03d044110660168418882b00b420a441b805a106a0ffc02b03fd0806015820083fb00ac0fe4e118052) (ReplayFast.packedGroup 6 0x3db41638509186e3d8c27b8333070e3ce27fec5df0c26183c37b864f1506104a7fcc07113c229ec53e871b11862e5c28d8973126632fc4e38ff91ffe297c7fe8a529fff15744f08a7b06ae3c3c53482c705da02f438d85351196103c4408c290b82069c099812b01f60c8a7fec357058e1c6c28788c311821e845cb882917d2317c1768fc70a7e07a47c083d71d5d3fe64e38357058e3fe42ae8fed1ff702f45894ff986ae0b1c5ad887f138e146c4b9893314a61c6c46188c1172e2fa462f82ed03d202f47c08fed0ace28d464c80cd0f462abc7fbc41f1fc53fd605e85369fe715642974ff1813a03b2568c1e715a13fbe2ae85329fdb165429948f18ad623c27f5c8d3167632ea7f4c60f0c2619442094fe7976a35627c6cbb505d901c67c680709fcb1df47d14db38d9a10946d98bca9f1b0e2c7c64fe38a2214fa7efcd591a8216fa121c175037101c612180710ebe277a121c07104861d7c521838b1e9227141ab892f12de0b1c747874914ce239c476864d0ff6201c3be8bfd078208947448ea7141a294418f8bf69d8b141c29f49438ad6250a69ec0fb0ac634f2548c55f1521090e163851b1d8a3f7c4b7892f14ba0e2c1ab874911ce239447687fb10221df45fe82ed1daa0cc41998fd1078207a409c813d0572090a7f0c81510f53f7e3af8070848703343d187e1155e3ba41214fdd86aa0bb27e1cfc30b1101c60388fdb8e5a1d827ecc69f0c193f5e3098f0b91ae1a123f3c8d70c1d09de0648cd480e301c465d8b4f148226844b5892b14f22774472882911ce1fec42d82c71e3e1f9c52d8509109a15e42bd85c9090a04f409d82771d1e29cc53286a70d0a235c57286128fcf32ec0388b4f13ba29042ba87e69df30b74389407199763b1477e89dd14f2296c7e98fd714da26844b5851b11da1df4472881111ce34243fd82c71daa0e2c1ab8f251e160ccc19883c117fa0bb40388139027a07a411280cd194e3be27ebc9dd11ce1fec1ab8e8f17fa29940f38ebb8c82177475d4fd594e617345324fd391da1df47e8c38b1f9f0d5c65c4ec58aea146c7628cba9f9b0b6c7e5c5ed0e253f2616d8ae29f8f04e42bd4c138406304a7e2c04308b53ede3648fb69f8706742c74fc1843a18fa7dfc16f0162035a7dec16f0a6d3eee408881e9f73083438c8aa11d113ede0f98eb29f6b19145d34fb38d4e1d027d8cb5b10253ebe0f482ee9f5b1a9c3094f49858e3d227d5c2330d012b7e38d8adf1e3d0d8e1b1873104d20cc27d4c69711a13e9e06981809f4b12ec2824fa386b632e27d0c97f001e004c00888b09f3f17745db4f9d97f21d227cdc18b014a05027cccc551ab13e5e27c842308b93e560c781890231116627c842308b12e7e5cf811a96272c4c1764f93802221d27c8c01111713e3e40883328f3f1e7c4844f8d8e9223947c5cb651ab13e2675580cc9f0f23747c2c8810b813e0e2a2853f015203aa7c0c09d1eff144c2a04f7d8d8629b27bdc40f0c293de607d812e9eef103c2974f7597fa3b547b9c1e9154d3dc628980a50a813dbe204852e9edb2c4c76a4f6b831217027b4c7bf18b93d9e16388d911a61fec4078f6306653d962b18eea9ec70b1c78f82ed018605027b0c50d018614827afc5cb1a0d3d7626e853e97df2fbc5e54f5b8b9a27ca060c79515123d5461f851f07f20fc462e80c118f53d663248ba69eaf17442e78c7a9eab142c2868c7a9ea71ffc3bd87fd15923cea7a8c5df0c1d3d3e3ca87990ed60fbc62e4f4d83b6096a7a5c8e50e911e1606480c318ba1e345578785040e011c1164f4986ae3caa7a3c50714a53d161c28a0e9e871f0c3e2876b07de1dc27a0c0fb1e7f158421c85529e7b086c2208f1a9e770fdc28f870916150a6e14a829b04553ce638d88c316861e543cc8c5d07de3ce43b54e93972e2e5416381f319123a4a79cc50d018630fa1f7c50b07de147a79bcb8910253cd628f85c907d2184a799cb990b7d1f9e47387fb1daa3c7c1638b2711da1df4472881117120e2c1ab8f2507820ccc1988bfd05da0ae40e180c30e2e05044b587c30f8a1dac3f38f2d04853cc64c089771a7e2642588c1411622090a797c55f09053cb628585d90f8d3cae0638cb917360bb2794c5ed049e1a02793c5070a813c961ab8f23835a0f0a790c5070f8d3c7e163835f1e3b03241764f1b8026003c01e4f198cce12c43354ed98c2218340e98ed89e2f1f8c5444f118bba1a7c7884f158bbe1aac3094f138bba3c46320860e9d6717343658eb29e170b1c1c583571e153c3e0f98b1317f93c360f986009d8b23b43be88e51022239c3fd82c707160d5c7624f0b85da0ccc1e08cb90786027c0b082b9019a1e9c3cc4f0989d2218a783c3331e0b1fd44764f0387b6155a76ac2c71da93226177851d8e1214742fe4c3783d207bc64442b78102088213bc3d911ca20a44768c370bb6121c245865f18f62abc62e8a8906ba07bc15b82769e03142c2868aae9dff145c3b54efd87162e1277dc69b00a6229a77cc2430fce1ea277bc99912c62aca77ac1f31ddd3bce0218c6092732afc49c89c7063e283a778c44f0b7d3bbe5ca8b970bfa34d41774eed8aba3bae07d85509dd31764773c51510993b96105820715153b8e2ae852e9dc31b0c3c44edf98ba3b7627d85be9db718443068ed9850e07f2263c4c70a093b5e07d83169dab)) (q (ReplayFast.packedGroup 6 0xe4484050e585da1fec871c8d917e93d4e0638f52a1c3087c31f50df8d921e52621c233188543764158781008e031c1fd50db813e04fa86cc2a704b9338638d8ce10a8542ae01680292155435e3a4857b070604d41a648178ee2205a86ac39b1709434e34a872e891f0f3c24750d19aae0d32867c257010d433640682fca19703a42a050c98aae156422250c78e3243163d088c0a16f003400580090a12141c85b4f2587123c9284cc0dd01f64262861c4b319b5430685f83c302ce335285fc16b19a942f62b08550a1770cf412d50b9835a170285bc01b0b5221ba85ac35b0e6142ce6ac88baa1630d846b650af8aba372284fc1f506ce0baa419c833213e24d2837c8bd07160b6443848339066230c5b2906ea15b095c340506f8012002c006875b20de22ea855c5950a6d42a61c882f88be72d942f9872ea14f1b4c7ac45f3968621342f9851e9067003400580091066429638d88b8a13f00340058009106622e484f871b10e2230416c8b3b17e6242a851c1f3196942860d1819d069d427e1c5800d00160024419909d970a22e284dc0dd034e04a284ccf271231425e0da909587862d6c41041f79e021f340fb508f8c6e41ee31d86df043d20ce483800d00160024419908aa01f173c2e88aae9ea707cc7a982ee9ba707cc1fb8b0b05de1c24807485f90be1492419c00d001600246e988330ca622ca419d0951ba620cc83489150586016c014802720f624843929097018e423a84bc3f70a4a218440082ef03e6240a7bcc029004e3de284ac7231ba7374c3fd88d920dd424e2e785d1154d374e3888dd312420b0c006800b001221d41b5893a92cb2594176509191b21cc2847c8ff032704cc097819303714236350867e90670024005800d1066422e3af88baa11306d4626908797a61702842c3f703e6222a841c759117542063ac8934906720cc02d805f0e5a16946e4800d0012002c2b488ab20de41fe46e907d9102345283ac62301c63b92419c00d0016002441988bb20ea0b64487800b001200344588b7511b21fec83d8921127e240a83dc711005a00ac3268610a0f3032483bc3f907e22a9a83ac0090016003441988bb121641bc4698b3b17e641c63ae8934a0df0034005800920db2fd44584ea38e6635f63d088d2957b141c66f8abd189520ce006800b001222c43ac8935123220cc48a906d1216141c1618d7d11fe016c0148027001a002c0048ea310de41bc838907382521c9c09550719c8604340cc858aa0df06e40c88cc50b153a8e28388f3003a2fcc75388e711ca216c5f687c710523a8c29f506d8eb224d4006800b00120b644588071121d41ae274858ea0d3156c6e44cc5832e06e239cc69706da1ce2355c1f519891aa635586a900cd419e073876aa0cb018c03086bea0c7150c681cd030c4521a610680e5084e010c63a886910da2dcc3de880d045e04641df82fea0c3194c241505f885210ac545505d829e163a82dc17306a141661a6827d06a5415e162836b11890a5e14b81c7048141561b581f320a722243fd85fb20a31c2c175504f874e0d2a826c4af07f5412e2e8904985921f1a552c1ed154936461018d909b9717946e5504786e21a5c39850458ba20b2442650438ab6153a820c2ed168e148281fc199020940f62f385e9116940ee17d829905f940e6288841f0a8540de05f82cb05d940d61b587fb11120bc417580c5017e1c2c16485fb0bfa1a5434b83ed154d39ae3888e6aa067102c7f950318022004c01d502f8da618e2816c51118f514e6014802d0a7140ae2a9902989da2f42813c3e90a5d4096208871ea0470244045845f130d3fd61f48ff4a04314242bd501f815e035a80ec0c71625406e198865d0e8d40663df8f9aa02f234c40a85788feb1fd446f50158ef61f2a809c46507b61052808c3e109ce110a807cb470a451e76564879ca01b00c401a895f201707cc11646bd8d761af2804c0370066150a803c5d31099401602988529f6b17747da404b809627e47498ffd87163ff43a45003884e400630f87090a7d3ffe323872a9ffb23947fccb6516e93c8e7918a8886cb0d943994edf90fe379c76f411197da216c793811119a93e7e1f48cda9a8335043974e93809627dc3af8e929f0f06d41e34f6d841a3a227b3c5d7040e18823f3c7e70d013d8e2978f4387ba3cd625e84149d27012c4fa8efd13f1252e2c58fbf0a6d24e63228f9e809701c449c89e1009629a41c3cfe71295012e7f38f9914f63a4c522893313c22c3c0f48d5911b2216c78f89a91daa25cc1b082c705da030c7a188df0efa30f44e380bd1fbe3cd40d68f630782012c1c3856b1e9e13e451a4f6391a6205446c885b05720efc7a78f6709a614242bc4e9393c23e6453d8361058e0bb405e8adf146a3b547498569138e06d479acf871ab13a4e05e836113c226a44b989331ab23f7c46e88df09f613e4440877d193217040258ab1035a0ae45444adf8aca300249cc07114fa1d7c56f404b93562afc1e48939138e069c09988f10095388e0da80cc95bf01c44f089a912e624cc53d8ff9148a1c6c4618adf1d2629a256fc07114fa3fe456f4c378bbe388c7fe4adf80e2278453d871b119622044618811172e2d0c4608a4512660b1c1ab82ed01862b7c4d48f6d12e6317c0f48f4303ce1ac42e085bf035a30dc79a87a0986f317c0f4835715be) (ReplayFast.packedGroup 6 0x3cac47f8029004e41cc6f88c03101a2334004800d0016017c4388199214937c6004800d0016017c43884230a72321c79588ff0052009c6eec10d20e5300e004800d0016017c43884230a723cac47f8029004e41cc2118c871232017402d911121d914e6419805d00b606e40ca81912225108e004800d00163cac47f8029004e22e438d88cb1102108c6018423001200340058ddd117e14e445c8c8712321c6c4608a9f00ba016c876873f07013776004800d001622e464389190e3623045f48f270012003400588b90e36108c46588811e5623fc014802701ba300e601812a8f0f242c79588ff058a016c014802705f603743c3812a8847242c6438919001a002c00488b90e36232c44088c117d22a7c79588ff058a108c48a8903064637746f8838d04120be26f8c90b058a321c48c871b11862e5c63b8f1d11822a7c87a88cb11022d0c47c88f3003a2a2455890c30b7d37762838029004e377484d8f2698ef0d9c769478386ce31dc17540ad818602b2211c90b190e2464006800b001222e438d88c1153e43d45f48f2b11fe0b142b389111c2e0e3421187830a26329607385408f071c6c466877d11962204464890111862e5c47c88f31be21e0c6528a889be3146c47c88f30f4a40e464a8df11efd40e60d983bd019a0bb27bfc7a50a3623e400e8f7f019a0bb41b38ab109f617127bfc04d06d20af41e4442392160024006800b1c2e0e34643891911721c6c4608a9f21ea232c4408be91e5623fc47c88f30052009c1918f7f1512108c64a909b0a893dfe1918009001a002c70b83830a3622e438d88cb11021e947bf8c9920e13dfe004800d0016242c643891911721c6c4608be9153e0b14479801d05fa40e41028f7f18f5420e36d8756a0e3242c64389190e36230c5cb8009001a002c02f88711e5623fc162883300b600a401380dd01ce04a406681b903220bb41aa834c9c2f242c006800b001222e438d88cd0efa230454f8f2b11fe0b1402d8029004e0bec06e832302521e1e0d381b9032a0644875426786d206cc84a405f9216321c48c8f2b11fe0b1447c88f3001a002c004838506ae017c45f82670ad2159c45c89110e36425446188c9118223340d981ad172e240454f877d17fa0bb474482fb078202741128e17019a1e8c3d487950f0e32960228f9684cf0024006800b00be372445f405f92160e1464389191e5623fc1628029004e003400580090a36141c1338ca5125a21d483888bb1b3e017c06e90f118c541c613390ef194b017402d832906f60d5c4858385190e246479588ff0052009c38d90951182069c54f90ed0255099e006800b0012329438d892d04ce20145b2907084cf3cac47f8c871232329438d892d0ad624444858385058a003400580091d120bec07390830a0e0d5c47c88f3003a356446c88d311be216c3fd87c7101e1df48608cdb17fa072c19883f307d6099c55350718eb242ca652c90b06ae230c5cb8bfd070a230454f8e89119a1df41e082251205321e79588ff121600340058009222a158c45c871b119a1df4643890f070a43546318935034e4422643cc87194a064479588ff222a158c64380f90052009c8854ca5990e445465283ab213a24d2652c90b1066017402d834d070241c479588ff12160b14006800b001244542b188b90e3623343be88c1153e43ac17d81a71949445679588ff190e03e402d8029004e04ac6628550a14b20cc02e805b001a002c004834d07021d6485250eb921620cc006800b00120f0c631835521d542de2ae8534a13b242c1c88f2b2139321e4858c87126a0e44795909d0012002c00690b71176242c64389350722016c0dc8f2b11fe0b1401480270256037417d880d119a43163af90a4a13b23fc006800b0012158c84e50b79216321c49a839100b606e46528d9ea1032fd445d4c879e5623fc6438009001a002c48582c510661c4c2e490810ac6157445c89150e3642dc862508190663cac47f805b03721c4c0168029004e04ac29a80dd21022452889c34d22231d641c05081990e42dc840510f84ae0d4a840c5c900120034005890b058a443446c8bf50e1e213445d880d11860bec84090a4a21b17243e3510b864604a2643c75b190d442648582c52212329417d5109801a002c004880d119a441e3ae90a4a1df1d644964ca59e5623fc014802701ba04ac09485630645321e02d81b91e5623fc02e800d0016002445d838121de321c2b18c591171321e79588ff12160b140148027001a002c004812b01ba1d7464388b885ef0b1446c88df0ff6201c3be82eb194a0bda877c90b10660174006800b00120e0c1c28871069643bc3ab510598a2207a881c2570d0d440615883b8a1ff095c1d4835280bf0dac006805f0056208440f87fb0f8e2d9417585c9152607cc3448fe9124143f61b58391058a239c47687fb100e1df417582f921f7089487cc36b078143de12e8350a1eb0b141c780e905f53dce0f78f729e3b0da478e50f3884614fa878c1a70255318e1c28c62a1df0aac04386eb04b943b6485853b058a20cc006800b00120374086819905f6067c1c290eb869a21c2874c3f10ed541c61c8875b12693cae006800b00123cac65f88b89e57242c795839120e1439e1b580c721c93cae004800b001a1d7c45d836b036a242c1628f2b078622fc4109069100e2b1c48c50819216)))) (q (q (ReplayFast.packedGroup 6 0xfdc5a48dd29ab700a40878327001a002400590b3211524b6015892111f200745a18b9705de0bc438683690a4624561fc90f092230d9c0fa82f091e7040c043c5ab0aa100b62228556804f245448c800d0016002443a802b124200b401388f30a36141c496891111721c5c46188c91182232c5ca890117d2220404388ab0ade06d479d88b30a7e37ec2e24911922a246400680090016017c014831f115623cc84488b091e7245448c802b12420034005800910ea00a402f88bf219e0c7c45888ab1b9207cc0da85651222109c47988bb215621bc2878d5b0a7d23ce00680090016017c014831f115622c4015892111f223cc00e90eda06a438a867c009001a002c45f8915123221d4015892111f2007445c8717118623045ca8b65172e2fa4867886f215622ec876810f116207cc443836b0d2a1a5c17882eb06e60b2c7c450ed801a002c004911a97c72f8c1d050cf801a002c00488b90a1e31044598dc90ace433a496c02900be003400580090fae2dcc4648721125a0c7c45888ab018e4462043c02b12420034005800910ea172c014805f063e22e44588717214607cc4618b3116162e5c04350dd857607c41154f3b884e0fdc7e2491580be0034005800910ea00a4016802711623cec496831f20d222ac48a81b5018e44643da887d184222cc2af8e2120c13cee0158921001a002c0048875116207cc2e580290e2a1c5c8518327118623248578b9516862e5c5b9891516623cec043d119096e0fc486e808721d9446e86788b8a23300ac49081f3172a2e5c4438b3105e20bbc13a83692221445e1ab82c7118944561b78732a227031c21151118056248447c801d096e43c61f8808718b942961538352a133040c18e4dd383e6374c3858b0a9ef31b0c3a3490f89ea0ad4383412187da173c2fe408791e6007416582c9155d00a6014890f0016002400688b106ae3de445c802b12423c3c4814029a1e200b4013800d001600244588029003604844599099010e140421a847ca133003400580091ef222e4852891500be20cc38b831711962e3c888408780be0e941d180868243003400580091ef222e485289150e42230c5ca8b43024100a60058009001a22c47bc88b9214a245438d88c3172a2d0c014891102433cec4814029a14a2454006800b00123de445c871b11822fa428390f100be20cc014841d0a86444c06e8925062e0c6410e8437074a021a014c53b122a017c0168029004e11fc2b78121213204a2889c02b1242017c41985431c7e2ffe06e8bfea223017c006800b0012037407d8c43115544263458928a1e3241c006800b00123de445c872111922dcc4618b9716862e548528915120600ac49088f911e60034005801d001207cc79d88b30c92220c4438b3107f20fc487682cb05922abc3b590dd05e20d9c1b4878ca1bb00ac49083f107f207cc47c88f3003a031c86e878521df09bc11850ed805624840f988f911e600741778c77018e1e1279dc02b124207cc79d509b835a2aca7bcc00d00160024845800b0012003445890a5122a2fd446c88dd10b62fb4440909b00363de445590b3a1ce1c34625509b8052009c6268f270b82426c47f50a5801a002c00488b12166429445581b50ebe351445d50eb81ba0e0c18b50b3801a002400590b3117143561b59096a1670024006800b2166433e65f88aaa167002c004800d116200a401390b30aba246438d88c117d2048409480dd1d1621bc8558c591175048602f883300b604840dc8195062d42ce02d8029004e064a852c05b0052009c2b481929ef3017c2b18f78a13b40e486750738a0e150a838c58909e219fa81cc6eb0b5a1d5a0c4c1890e91377637b8756980f3154549402b805a00ac6ee892d180e1ac46d64fad855a0882621c1b5018e0452603cc07126a0024005800d1176377449688b11066017402d802d005636b432683810d121a7c3088c23152624a42e4888311b6234c36188a11676360c3338747188621c2603cddd180d3b4e5b2881e9bbb3b4c6ee89249da700340058009005a00ac76986130d121ac445d871911862d9454989069da7241c39088c316ca3eb476989349f5b230459d85df1c0a24a27bfc2cb10993b4e006800b00121d6c769836b11753cae110831c9da7003400580090eb61ccc45d4299862a0c7407d832685230a641484e1783920704175429185220f026f8c5df1f593776016802b0c82308a68dc4b50b7d321e168850d1099017e02f8906980f1d74496490b96c6207a3c3ceab019514e62e4871288471424290405f9216017c49a8391084614e46f888ed0efa1e1a29cc05f126a37744854423990e246402f893512160e4479588ff058a23e44798029004e00742118d1b0e3624b42b4856b122a24442838539100a202c4038b43172e1fac440882111ce430479390f31dba1e0c3a580dd01d22ac40948a89034e301a29cc90b058a3cac47f842300be24d429c839100b600a401382fb01ba04a40d381b9032237c4476877d21d537c6485805f17e624d268dc90b00be346c49a4ddd900e300e4738bf28a73300c0ca8f2b11fe009c014819f0a71300e6438f2b11fe016c0148027001206e40868539825604a4211c7271216017c49a83911c2d017e6438f2b11fe00a4013800d0016002402f8871084614e460183ab1bb9300e004800d0016017c43884230a72) (q (ReplayFast.packedGroup 6 0x1c1c36186891a9944a60ab858e9ad72adc6b54a8787ee2a1a893c3df08293ebe5ca88649c0f0f7c6024d9d8a1e366674c874898fb02dc3894b3d812a024c2838c3f017a04ac562c0dd0a8114f663e8b3d1336190429e45a185923eba29ec5a11b3214f428885130e1a1c244cb871711822cec3b3912711862e544c48b4311922404562898d0e921d1414e818f172e01dc03a80791f42381c26b845707d214c44bd80bd1b39381e49b808911ee2a2463d81ed0bfa0fa401580bd0a6136664cb871711822cec89388c3131216845f487490e8a0a740c78b97126e022403b807511ee01e4879853f0f32107c7d0904512f61dac0f9809d05960bba63ed12713122cf44cd8099012e016438d88c311822e5459d8c7d0b9217742f389970ece10542978745131a1b048948c4898fb449c4c48b3d13361c6c4608b3b11862d0c29d807918fa265c3b38ac5131a1d14360863708860f6c2974ac58a0e2b1266ece070a7d31f663e89a70e36230459d88c316ca026404b872f0d1233743a24c7d8d62449c59e899b0b42037438d88c11676230c5a1853b00ee01d403c860d07d23e846cc898d0812110c63e87449b33025404985070a4602f40638d988b431684672898ca25704cc09880af0219305e1f48c170e5d16868968b3d13362a742a085450e12107438d85a10d8218dc4bd85dd225544b659e899b0c821c5c4608be90a823c9c384898d12f644ae38b876711862e54297899707d2322e64585fca24f2cf44cd8649224e265c04c809701261204241841d07d21c6c46188c1172a2cec5f4853f0e121d1436085f922531a243835127967a266c04c80930c8a2c8c240898d083a409e54e8ec4967b026404987171192230456c8be9204e449c4c48b3d131a141c29f841d0c9e1202893cbe9167624dc04488f7084e31042a285f50e12144c28886cd0e92188c0c7911f9dca25ea813c997204e08d488e89a6967b185c29d864f1679409e4cb871711822fa44618b43172a447c2e59027224b32342fe5123831e1e62890c4fd0b89447e4c685070a7e2b94627511d926e022447b8717118623044658b8916ca2cec4408de70e5e1d145e587490d2e1a543678f6b1565446e2fe870b05dd44661f48c4e986b07cc61a893e92af1c344ab4f3595063cd2888c3191f5a0c5a884c2590d0943c63a2853f09ba10b283ac2df05c222f2800c89117d217d429f85450d9a1c24288851320e917d64488be92001071613982e900a6317442688a70bea071434c85d9155d433e3f688eaa18b156c29750bb899a05fc0334eff8a2a3bfa857c439164a3d6431e8e4101ee17a401e50ab905215e4810874909b6063404f8163053a1e3c3cc8a890f8a1dac7ab813f05a6213284ec717118623044658789168a20a459d888107f20fdc81087491e6616fc0c6829d1c05414644487fb20a217f2651c695194505a676e85bf0b8213e40b48ab2a1172604008800f002622f2837c5e10bc622f2835ca211b9e2832300c02500461802834cc87059e1daa818c053114e1a627f3c5f520a13f8e835858a9e7b032464c8bd319a9212624888490f893cee4bb80110026003c4554f1b858a0be2740c17b01ad39ee5258f6d142939de23a8c2a9ce30f347f14009801240c235ec0090d791aa600486a89cdf002479e4e6580123c6a727c0091ced38a60048e70956b002455a407d801201f270ac0091c9d37ee0048e6e928f00244a3407b801201ea01dc009007501fe004807e807b002401e4ddf8012399201fc009007d2576004895c9ba700247404dc98012377a5e1c009178535fe0048e28972700245c94ab980122ae257ec00915f92aee0048aba80cf002403346ad80121ab26adc17f02e60d3a602c4cb08292a962b380d6925300244944935897a1292496c27d217524a62ad8e6492431d6c3af8921117124960b88158924322dc5c2839120dd2466360863e920f09ec12d48ff858a2d5a47cc5e50dca18fa437c3f907e22a92419c5950e82385429b405f8b9607c402f829b1065017e58488d100bd20ce7728a89045609bc558429b84160a6c310451d81c615020f8c1f100bf07ac553405b801200f401d82c3058a0b1c45e88e110e100ae0f682c905dd00a60728114804f3014291401d8a0e00360638b4880173f9c58740098056248402f800d00160024014801d11fe0c7c45c88b110ea07cc39088c31052016c49a802712521734851868b0d1e22ec28e88bf215642bc43789190f12143c32d85788a3b2e5401589210bfa24b428e80c92222213202ec5e50dd242b2013c027124a1794419871280b70024006800b0056248402f8029003a23fc458887503e60c7c45c872111862e5c62f887116ca009c492883300ba016c1d386db0eae1d6c45d838106d6413c5d58e7b033a23e4884873091f3017c1d3909c803b241c004800d0016007445f810f11f222ec6bf8b89218924561c18cb89207066408348f9804e249401488f91206236454949038052009c49288f900562484006800b0012415443a48f980562484006800b00121a2434588b50bca1b4c02f805d001a0c9c83486471b9618e410e82c10e0e37942348dc8803b031c0158921001a002c004801d06ce24445cb881f10ea0aec55f401d818e00ac49088f9003a240c0f98d5b10ba2184564880105de0bc43858369122a00ac2fe89209693) (ReplayFast.packedGroup 6 0x19f44198741058e0d544c2891506a50cb62ca832c8ecb2ce430f46bf9916239c01689a70eb61afc4d5402d805a1d942ee87668ecb00b4196867713461d9403c805913361ddc4cb85df0bc2178c4358d771b2a26123bbc677134644743fc41c582ae0d42016c67713462cd401681c5131a14bc3bb8b3d132e0fa42e4912496a735847d04b3d8a5e0f7c33b89a300f217747bb84450a9e1c5c4c888c915b24012555cb53084507160e280bd0cee268c61f81c50eee146c03b807500f214244c98e110b151e1e34585fa838b07144bb802d0a66263433b89a30f0e26442838d688f0f19dc4d18b510eee00b42a783e30aa207144bb8533131a01dc03a807916862d94555886b016a162c4c98509189625fa0e2c777012a00b4299898d0cee268c049812b01ba0714576899b0e36230c5b287871322153c1f1886b1557178c2f68aab132d1e1e33b89a30e36230c5a1850719c2446466d41c5805a19dc4d180f713222a7459e402d8eee19dc4d1807700ea01e402c81c50bbe17842f184a710d616244c9802d132236d44bb8787131a034429b8b3920091e1e28785e10bc621ac04d85df133e19dc4d185dd1336022447b871b187e230c5a18b65200e336c399872f096e42fc17386930f0d36d603a807700f21ddc02c81c50bbe17842538589132600b44c8850f0cee268c2ee899b0bc621ac02b825d133e1cb438880550e3636d446188c9131a401c56c90050a6e02c47d082c7130a0e041a850058bba266c2e4840f1312109c30f86c1200900b603a807700f21ddc02c81c50bbe17842538589132619dc4d185dd0bc621ac02b825d0e2200b44bb871b1b6a230c4c68b650ab211142ab8733016a0d541a889851ab23e826dac5090cee268c6b4cdb5187d07163bb8677134601dc03a8079132e430c2f285ed0bd6266c43587170136230c5a18b65172e3e846b4898d21a607144c8802d12ee031c211899315962614163878586c20bb2016c56101ee00b20e2c67713461c5c4618b4319aa031c33b89a30e2e230c5a18b65208e3354064850711922dcc49b808911ee07141fb83f110de1e144bd41c581922e542e48937011223dc2fc81c50bf935a603c807700ea3e8486185ed1ad219dc4d189970bca266c38b88c316ca411c4608be9172e17ac435809b0eee14dc05e80b1015e00ac2c58993227626448699138a27717ac2f290c8a2732d94287853f126e022447b8429155e0dcc62e511f8b9224dc04488f70c3e188420e85571322143c58d84290a3a447a6b4c9970cee268c38b88c3172a17241f48d68a263081c3b5512d96ca0dca861c9970cee268c2e4899f191a1a2c65a47778cee1ddc7ed50058132025c02c91270c06181c3834e5d8af2196c3a247778cee268c38b88c316ca23543bb4d558a5e31ce29b80d10ae11dde33b89a30eee31cc3a98d55133617942ee899f132e382e3458c529aab19dc4d1844d0c2e1c5c4618b6516ea2614399867700ee015c1aa8e0b0ca931ce33b89a318e61ddc4c48649133625ec32789971aaa263429785671a71355633b89a3011201dc03a88f700f21c5c46188c111962e545a18be911023ea42df85c11aaa264c2d489910a0e33548618b1902ce365e80284fc9aab19dc4d18717119622042df88c310522d945c4808911ee14243978de7168a15e425b8ab109a633b642884fc991719dc5ad89a298e70fa433b89a30b9231cc4cb8c8192f61c5c4618b95191531ce30187778132025c3a787068cef19dc89689968d7f177c4cf85dd1c0a266a33bc6770efe1c442e4807700ea01e402c85f118e6266c640855b0aca1afc4c88989017a397421385ed0bd621ac0578fa10eee33b4394897b222207cc58689808eef01e403b8075190201643bf86770be21afc72e85ed0bd621ac7d080b118e6266c2b289890ab6264421386710eee163c442899317d2387a676c099012e1c1c36086d50c3e348c4d54c8198e617c433b8099012601644c6912f190226242af865319d932066cb8c731336172464089910a0e109c89886c11aa944c604c80970e0e1a2461d4c818cee172404c80970ac625dc64091310e0e1a243508a87134d44c636086d5190726ac0da8ba4990317244cf8c83150e31fa639c5f10b921794323899f191a31cc6408c8313561b042fd8b6d1109320604c809700ae01646404ced99da0f8c23e4d978e4619da6b4cd610bf91dde4cd8689110e25ea379c35505e11afe2b291270a6d19de3bf9131131a14bc04c809700ee01e43ae8677132e17742ef86030c0e1bca33bc75d13561d7c4d3877f2262263429783df0a6601642f884150ca619dc5768d970eed19de02c877f2262263429783df0be21054329875d13561d7c4d385330132025c03b805700f235a433b877710d617b435f86f38de61c1a3bbc9a700ee01d402b805500f202c406889771f420e040da836b15261ddc89bced3078519de04c809700ea01e4344868b0e0e267c33b85ed10d602c4057858f0b761542898c5c90132024c03c80590a3644b44cb912f0ebe1d7483089a713562624898899b19de2a1c4c8868b133e17b42f5886b088a154c08080f7130225dc89acbf3226706d46bd5131934e265c04c809700ae01642f28647133e1afc64187070e5e1b046a7512f87be1062896c5df133e17744cd8099012e01dc03c875f0eba19344d389ab0de6))) (q (q (ReplayFast.packedGroup 6 0x22541b58a9318ee3c7417582ed03d2030c044812b0ac61ca44c88f9f0c21022646e8881130224dc04488f701ba0bdc1c6838f070a261416f886b079631ec5578a8918ba13dc2df489580aa036404a809300ea2252596c10f00f201dc03a8fa1102e265c49b808911ee0bcc596831f05b23cc41e588f1130a141c66a898906c23d8406483f31ee922565bd88950251343e6288864995734644694c8386c21cc25e0c3911e351e2e3c58cf090771d0c7ed478b92f639ac687899b0f16107441d499f83ba1c4a41dc817132e190c01686370d8232ac4bb875d19051e2e4bd8e6b1a1e266c40b89970ab626446c58989195625dc0218bc10eba267c4d5878b08b60fa40168817132e190c3068cab12ee1bd40da802d102e265c321861103ce362c4c480430efe18e4101822d0a6e1f7405e8b8f02351e2e49b808911ee20ec41c8b6516762fa43a287490a8a0a740c7878b12fd343e2ad8d0f132139e6866889a9a1f205c4cb8d8b131232ac4bb877f1a1e06d42138043126e022447b8e789cd732ac4bf8977036a205c4cb8d8b131225ec021877f152623643db811b017a14ca655c77f102e265c03b807500f215a47d0864d15260dac46c87fb0e560c7c4c08533058a32aa543c5cb150d35c61f08e6a912b158c0864817a23222546b889aa86eb205c1ba513b8ace14ca6b2c36b1ac944e612c8680a24b0dac82a9090a2470f0c1e482930579447e16282fca23b20a42bc5119912a343a861c5d1038217ea3e8c7d10425306636d8c18a00b2fa459d8937011223dc38682cb05921d243a289150a821dac14e912296d32da438b4fff83ce32d26a9cd091aa53fd600b80d69cf340043d9883902363fd422d4d419a821702708c5691ffd36362838d8c9b6b38743974d6b9a7e1e526b4c26f04ea0f226b0c4b50b8d34fe1ca87489a7334fc03b807500aa01e416c82dd130a3e8406b838b1e9235cc4c64d298b961882673cbf51f41225644a8743191a0b64025898498070e442e5820d156e188244ac8951a522fcc4c04895930225ec1c887430132025c4d38ce71a721a2c4cf88950e0e1d8439186470e4a194c4cd89890b9608346b086cd0d9e300c1c88937012a024c04488f7100e342485482ff0c460b3c16880dd084204c43b5897701c21e626b0c6471ad6266a69cc98119a6269a673cce7134d33c662989a299cf26043448cd2912b1b0436987471336239c2e5820d1129334e5fd8bf299830f842224cab817a0bb44bf4c8f858a0bb2646c02d0e25322e3a48c81831e1502627c50716890fce1f9851e970343f45f94b7b812a024c02a8133026202bc06c4b53863e1caa59ec3a716f52bb64608be911862d0c04a8093189e33542a180bd01ba04aa562c427200220e24c9c1db06a524565f48b3b17011d9e1c986cf0e8d1afe47388e510b62d9460b851e8cef031c338cbf50adf2ec4211447b86da0f02192c391158d08d6251858880b3031c4bb402d8ce2263435f899700b226241fb8677134608d44cd85e5133e00b44d385c9126e022447b8721118623044658b951676220464285f90d1e1d6c4d58c990e921d1462e8393072a437a02cc325046a266c02c86bf0ce244bc04c8093090618a423d4325864a25dc35f8235133615bc4cb8c8d0ce2263433b89a30b921c6c4618b950ece3cfc58589888ecf19dc4d186bf046a266c38d88c117d20164338912f131a026404989910ada141c3248cd30a7d15be11a899b15da19c44c686771346037407b8ce6864b08d44cd80590d7e19c489786770132024c087856f0ae610e4324847c846b19dc4d182350ece0c944c485611a710c9635f89970cee268c338898d0e2e230c5ca85c9191a2c2a11ac6bf132e19dc4d18671131a172403b807500f21c5c4618b95046a26245a98b0a846b19dc4d186710d7e1c5c466877d119622044648ad911862e5c5a189150ece0164897802d134e08d438885c90132024c23d841d0a9a188c1018ac50e822cf4192831913250c964bb83550cee1c440da83c307060c741924b3d86aa19c44c686bf132e24dc04a8093011201dc03a805511ee01e409580bd19563e8406c8c9905da026c386886f0a452b1635f867100b244bc04c80930dfa120a48acac5122906ae0d585c0958b172433b89a30ece153c20e871711922b643118eeb132733c44c0491592ee19dc66047f987c611123b3c677134619c44c689910e2e23045f48507158a1d9a225c3e308951dde18c831703be3eb23b3c9910ece1ddc4bf802d134e1afc11a86890e820d544cb8677134619c44c68717119a1df44618b970a0e1c442e48937011223dc3fc8b3711fe0bc41fc83f1208a260406480c30ed60c743c68383106709bc1e047f98d7e265c33b89a30ce2263438b88c3168617dc66d47778d7e265c33b89a30e2e230c5ca8b090d7e32344cb47678c2e01dc0ef82208ce31afc33883e90cee268c4cb85c9190119c603a807700f219c44c9802d134e1afc11a8537132e14bc64785ed0bd621ac7d080d112ee19dc4d180bd0bca266c38b88c3172e00ac4608be911922b64057809b126e022447b876722762644287851d0a7e417c3ad911f0d9e26aa3b3c671005a269c3ad8e788ce300b44d386bf046a14dc4cb852f191e17b42f5886b01a225dc33b89a300f201dc03a8fa10e2e23343be88c3172e02c4388858f0ce2) (ReplayFast.packedGroup 6 0x1a84341516b805a165c2c98066a2d305e429947878b9a1e1a8b3c5e10bc622e27c8c02d00263e426a5c02d0b5a16bc6a5486798f6219c55851658d162a1a8b1c891153e324c38582fc9b2f16fc64c8d96a2c3179c2f48874a2bf1c4457185e110e9457601686ad0d01456e2a785570ac204127c9c02d00263e4a8acc4eb22af1644599858922ab05cc6c55153815e0412715c1a31c55454610685cb03e617f4442888f153e1f7c40082f904560eec175514f8e2218ec72082af043d45362c9858ea2971a1433f82ab04b545260168011001e004c43851458cfe45143415147870a33228a2c5ed22870aa412d4f77805a103c7bb860d0c2225b4266828700cd450627383e1094944fe00c849f04b944f6080831ca2330b8416f88b0820f005c08351098de21d5a84ec5092139362e0cc8d8aa19b172c62450698346413a82fc6410c71413e0cd858aa09b10d42a7503f8d8627ca3e7c0d101ee04b23e6c7cf0f9940f61d783ad1f4140960cf80baa00b33bc28388e711ca23ac42d8bed16ca220466d8cd50a7e1cbc39985bf07f205ac21586971b2d03ce079807a9fd7012c4f24fdb84f20b027cfc55f12593d3610e86389e631b047724ef7909a23943a64ee59a9e324275cc4ed00ed3a76142834a9d2f3fac85a4e958d86300a61ccb3b102a1d243a28579053a136c61c4e939976279272cc5cd1cb139ce1668e649cdb279416689e29cd712fc2534e659afa1cba72dca1903e627324bac9751395381e0cf83b09b8716442c4817302b136a603085a49b1702d40ac4d6593c626bc4f28d49870a3e8a69ccbf513dd33e6016800f001133c62e585f89553142c0f68aa899b30dfc2c8858902e613242d24cc7836a421c6254cc182f60e02656c35303b6088264fc50710b21c3c2158429101a3322646c02d0022004c00788ba98ff11fc24084c3083131e67a489c4989b0abc03ac02d00e930de01685b31d060044007908b007a00ec18e4c1d826a0d4a5fec7091d392f1e2838e949777195c72d46ab8d1e1aaa4b4c2dd12d12e76016816f00cd2dee3859068968f1d0c02541f1804607c2437c02310dd2cb601b905e96471a7c61b40718e8601c24d5c0351dc9269e4918ef693471acc812499b87a63a5a4cbc4f11cd926462e98cac931b17a473949898bda44224c2c3cf2099260616c904e92ff178475c4977854e3d32496c4e71981241e3038e0692070784496486183aa241a40bc0b5207d1dfe2f2903c89ef11fc2708482865b00b4008800f0026220a04ccc1d0111025605a8902811300b400780130022257203cc0d1017501de0168b9c80eb0044732405994863c9c528402d812a262440b89970c9e00b202ac01903f900b602c802d0112268c3bf897f12ee01544d58075132234e438940558112268c02a8cd880eb205c4cb8089134601e403b80751f4202544c48d8b131a01644bf908912ed024e5748bdc8113022402c807900ee01d47d0802d0e36230c5cb8c5f1b8502260168817132e079c3088095131201642018da880b302544c488611346016438d88c3168602644c680930ac226447cf88611346016438d8095131202644c680930ac2264440b8997005a18343448088813301e403b80751f42260443089a30e36230c5cb82c500aa269c04a8989102e265c016840f065a13dc308409390c225dc03c807700ea3e844c089a30e36230c5cb82c5102e265c01680c71a26079c30883e9178d01664308817132e02544c48b230132024c24183e900f201dc03a8fa11346263438d88c306462f1c5bd805890c3015463f478b8f7a218202ac07900ee01d47d08817132e00b402a836b0d12183c0f3878b130225ee5dd8d368f170154344878b131a00b440b89970c1e079c4bd897700f201dc03a8fa11aca25fe04a8989102e265c478c31f11e125ee03c807700ea3e841b580c705e22d1c859478b812a262440b8997005a2eda29ecb9717f90bde1cd8e88812b25fc04a853d134e0dac3c589a305ee00b440b89970c9a183c0f388e70ff63734175409786d634da04ac78b13460bdc3ae89ab012e026440b89970c9a1c1c360802d1b061d1c4c2839101291e2e29e8d488c631c24620453d993e205c4cb875f13461c5c4608a9f0e861cb4016807700ea01e47d0853d0c8225ec749899b130a368c4c08391041a3c6a29ec817132e1d7c4d1871711862e5c17b802d0c1e079c62f89850c621d7c4d1871711822fa44618b9705ee1e2c226853b0a7a3fdc802856d0a4e331c1754631805a18c46d1874113020d5447f4aed85be1c4a568c1ad18f124de5a18cda817f02fc17748f78d222aca44ac043046121ae16c83a706291e2e17b8817132e00b43098cf919191ca600a80d689ef2b4429b42f7902e265c34486b100aa269a04acda31301022603c807700ea3e844618b4300aa269c626897711862d0c66d83e90a0e14ec28d8715102e265c01686b10c1a1904327899b0ada2bb202acc8d00aa33c202bc36112c90156161878b131a01dc03a807900aa005400b80b305c202dc4c28fa106c21cdc46c87fb00ae30f44bb4057902e265c01680950126015c094812b0e5215ac0fe8afa80ab01544bb878b131a01e403b80751f420b0c873405580f201dc03a8fa11526236442d87fb0f16015406c8cf900f201dc03a8fa112f60b0c4c68817132e00b404a8093165a)) (q (ReplayFast.packedGroup 6 0x499615882a90d01498e930874911ce2e2438c8b47143d49864f08a7114f62a8c5074c27803210641bf925b00c6309a920d24114f5497e3a9858ca4bb00642098063097a309c92dc1a303361632613c015184d49661d783ad0021495e04283b68f9b05bc0ac472581061c9404287cd076d49260258a209953294c5388ca914691f363e68725010a020c00a85ad0b123f8c249815902de492492ac4750a652f6e1638bdaa493006420a85e324921c4a4cfc99f0c7d492616d83b08f9b00643e692490926494e3278412804f009c38b5251825e04c40ba80d8a49f174c310524d943627c47e789bea49728fc2e98a3ca4931c940428083152a0eda923ca150a0e284a922c4650a9d458e38b8a728f9b1c9404280830032005420c837f00c605641db85ad0b191c9616f8ae300320fa43e68653082a12f454a87249f5f28d44f08a7714fa29a45298a71141e271c2138bbb041a03948b188848e4b16242d389891fc60cec3a082df15da077c3924caf91123424921923a8e4b191c6798653010a020c1c183b90e4a0c6406e8faf0e92239c4448d092476490c5198a5114ea32bc537524399e6488a91dca63149229845159235884e2642911c5fd177627cc0f989da9f5f28d453e8a5314e2109c72f8faf0a891f369118fe306761d043e684e913120fa491a923f07061d24473888917121d041f489890e2e29cc5328e5914f11f369118fe306761d0491a814f068e00641c183e90b12124c25084150c921f340f38cf324424904679923aa48329cc5328a6d14f23de45df8bbaa47f29ec91eca7d0e2e2b8472f523b8e32230c4608b95167617f491cd2370e8d3df67be8a72a46f298c3618a60a46b3f8c0a78083003216b454a849309ce105423a84770a9e0e9c0dc8533064644ac7df52238032488c329864d082d48ce53d8b451489488e90b9222a4631c5c536522386fe488a913d22713f148be38b8a64a443488453e52238b1e162419d85ad244548b659b8a66a4572cdc534522994da27649128a60a44f29ec4f08a69244b07cc59b52238e821d82910ca7b13c229a473190a313f1487e1069192a43b299c53789df141a27dc8a8c2c522a133ce6798a630ba6298290dca7d14ea464c537521994a6336c52252178bc62bb290ac5cd2145484e2f48712a423173459b520f858a2a8a906c80511861c5c50589c30f76293a905c37900cd48262618412a40f31d40655205951a0be2901c4cd0cfd4806033849b1bf547fe0cf819906a547f60cc80b5021947ee59c8d288733193c5db4397872e0e6454451f98bba154c2a891f789da1fe28fac20b0d8e18828dec011237947ce1fb8b95168632145858aa99ec21494554851ea3e33f8c431858e9ff73fec29b51ef8dae1b6467c51ed85aa1e828f5c6e50ead47a62a78551088203e467c4ead82723ab28f2c5b323c942be32490aea3cf17a42f388bca3cb16c403a51e381ea0c9a8f0c2dd05b624828efc5dd0c8a3dda8eec19d05b20d4c715827d04b9469e2d985b1227a08748d3871105b6474431f51a7843a0c748d3854d131944f616e800f043a44f2641c36119061fd63fa8332a3b70b6c03d51d98f7e04fa8ebc353054e0c72826c5592099035e29a896d01ad47560f3800a823f14dc08f852ea2e71bbc8b951d3894619fa8e8c43f007d469e84c831d227a469c5c891c7007542661d79098a39f0dac1e151cd985204aa6f1c4411bc60e8c1d291b0a37f46ec8df51cb989a18ea8e4c5e90c7e1b7436f8010a38f10fc31f51c5964a04045c84e459b7215642718e44a38712142bc51c1997e271a8dfc1a309e20ac48dec00f002622da8ddc4f103460ac400851b98202155a8dbc6dd0dbe33e28a5c4a3229546d621f8441001e00fa8d9c013001e004400d51b1a2e2022431485569f470874737855692170d6c4858fa2a35f1b8c3708008a35b1bac3ab4b918bd2179c01d411780861c845c88116a357010c58f51a9843a0eb418a51a78dde1bc467c51a5985215b409751a3874e1d5a8d0cba30b85096e341867f03c6096a86fc6cb21bd366e3618d9aa33f141c670519d98aa1ccc38d88c111962cec4408d2f0e91465e6bd87488f9b019c148c7050dfa0a2a112cd73218a05ec2658066842b162c2c4814f0936019a0fcc36b05220f041758783044a08543e681f88c370e4430d9196a3370f045cd82eaa3330c7c0244e2786ee389a8cbc747232b314447251938d86348c6534ebf8c723afc31d5191870a0cc212ac2550021463e1ab8f0f13a5463638c88c3172e317a8c5c63f0c72191422151898e82461e1bc918586ee019a8c1c21b07712bc62e68c970d162bc2419c275106546060ad806703360ddc8bfc24d069545f61a39142a2f745ec2f585ed10e945ee33f868505561b5c7c950bb81a244ea016c02d2175002601680088d7b00b435e46a9805a1aa2737c02d1cdd393e0168e4e9c5300b47144ab5805a2ad26fdc02d1bf500460168010801f00b40074013805a004a741c02d1d0537260168dc8978700b45e14de3805a378a6bfc02d1afd233e01688ce972700b45c94ab9805a2ae257ec02d15f90126016804895df00b45774067805a019a356c02d0d5945e628390c695470834551517783ea2c2413a82eaa2eb192436e9173886e18f28b8c02d00ea003c0098011007e18f28b7c6db183218dc21b8076a2db) (ReplayFast.packedGroup 6 0x4afe88387550d02496e1a18712a20f162c1a28bdc967f1634494860324ca3cd43928383167e441c0d192b724b6194420192b8a4b7441c0d18f350b1a24a43019265167e1c941c192ab259213c400991bf8c9a4b1a883c9290b12193c9554b3f9252180c79a858d167e1d54340834317b92cfe79a83ab074e1634494860324ca182c3928383046a2b2c2c4807f007a00fc45e849b11f23fa41968f9110ea2a8c02d8fa092534b1492d90691e6a2cfc88392b70b1a1c941c189290802194c45b807f257d24a683492b707063d0c964858f0d8213c48df834700261a1445992c70b921794196874d11ce34245ef892923654b163a98b3ea20f496c79a858d0e4a0e0c1f482b107520aa41d1926500ba4b1496485c90e22055c24d8f4306a211d429980d300ce0ddc329921d220e29ec4fa89dd1702282a883c71911822cec3a49226967f41a479a858d0e4a0fa411a8acb042a162c2c4807d10f201fc128833b1e86441c59f86810b92194c7c88b3525952cfe45b807d00fe0e0c3608653167e3e42883c7250b1a3cd4565823500fa01fc834858b067600fc10a8251007a0fa447c832d0b964b2c56488c9220d4b2e2fe81e70521496e79a858d0e4a0e0c1bf925b2252162496292c90eaa13c400984170ca64ae2964c683068e163a962c2b1150601f279acf3520d216343019265258a0eda963c00f25714b16834858d1e6a180c392875324ca162c71b815900c2450c3408751076d4af60d192bca587003c7c88013117e16a49604e379c6e003a960cc4f00354af63a983b69e6b3cd483492bd076d4afe5c28f90a57b1c942c692bd20d21d4c92ac5890b163d0c3e692549e6b1c942c692bd20d202141588e5315063cd403e847508ca14cc3e680af0b162c543a985bca57b0dfc92d8e5312c216244cb84f1225e01948a2496186fe25842c74e5385623a1c8a2458d8b1a394c301929123e14aee6d183b8a57322e45c288b6a56f003c2749128a56b22dc45f801b116a22cc9588882a5672b2c8e08588964329cc5188a6d13ba293c4e185d30d86109c0218b20907b29ec51a89e114e2294c4e38427107a1c6a7e2ca2f13b629ac5268fc51381320e1638c82a563141c6cd52af9446283c1669260a55712f41ee8412a54b287c53d807113e939ee5008e7b13a5394e952858d0c06394c1d983b7010a218c95587410b1e05c477c8158a55b287c4fa82c706654aae2c6864d1ca61d827e2c4271f894aa653d8a731462293c53692a79ef2109c685899091fb2f3c47e4e538ea6394a952c08310c6496a7c7cf8f118533ee1638cfaa54729145118a7714a629c44fc8a7b058e174c8bc529b82560c24099528f8096288a594cb2912194a2604283b09ca7163430187250e26162c2c480b923811636729858d0e4a47c40ab91c10b120cec3a0834520d20fa4947929b25120ee294dc58907522a540098c8d116a21e42e6868b0bf22b2446487130bde1c5c3238d4aa51f0e9c947871307be24a470a51c190c60f7403f458d9ca641a41c1858d0e8247c41aa87cd1fda11d43918f430b121d4c1db80850b7a15748e0874911ce23b45c4877d0e4232e44e151c1a38229ea72dce5b13c940fe81f89f0a533169c009800f1bbd1636729906925320edc2c680850b7a1d846b987cd23e11636042886325361632950c3db08854a6e72980810f9a14cc94c929aa53f29d494ec6c314dd4a6e3918760a5331d4c72991f103361f342c484bd07ba495420a52978e0a497e100924186fa0a2a729d25f06fe4904729529584020a2a949ca6914ee1734913528b9bbe3852729c72524be4a2c729837f0ca6105c1ef858f25230d143894e539ca64a3e1c1928587d24a12946cae11775394e1bf925b07d22a54009800f191a105c45a88790d16394c56488c90e2e194c7c8528ba4be0dfc392858f02ae0d14944c07d24e30f7c389525f86fe496c93883b706fe496c54a925f12c3004c007896108314a1e0258a12a50b48fc3a488e711ca2e245b2871714ca29cc6488a78924b24943a0527181020dfc2c792850b121d4c9388475010a309c2de85531b1605c43a0528586fe163c94285888f9b02c43e65285810249c432987530ec14a0e2a985bca50329a45228a3514fa29c47318a869cbf397c53e527f944249ce4fb893f13bd49c620b841b002e258291ec4710986106a909cb3724b9309e23283db082d1c9639290690022309c938923d242549c62f1860b24e1484e613872520d200441d491f106761d0416f83a307060fa49099272a4fb22242fc527b8e6249d61b589eea4e7487482b874924ba239c4449242a0af29a44fc8a0f13c229c47319056a4c70b7c9094c278e4a309c834801105520ac493985e30c16103c340927510c61624391807700220aa42f181e50562006493c898d05b60b0c1c1875324c549e62a48442a4e748f4613808124e611d493ac01524e949de46d90b4a4eb14cc3e691f0a4e7020400c8015082a018c0ac91f0a47b17b49324c278e4a0064613923d0bc6182c938801102aa068c2c688630936494a938c2df055a49be12981e4a4db0ea41d58010a47b309c392801907d20dfc20b85890c92194c0d18011075248f4920c7410676163a91ec383131249045c2923ca4bb275c5308a63140a3de46858da6984f49743278c26a4d7012c934c719143d499e4d68aa31361))))) (q (q (q (ReplayFast.packedGroup 6 0xfa496e87129e6f286453289ef058e0d6c38b8f3706694b7696882db05ba22e403e807b25aa22ea96cc68b17764a6656488c924ee49a2618c6490db63d0c20a84170eae018c032914d0e0a16bc2d681591b560054007825f056618ac389472583e648422c6d2df0e6632446ea4339900e2e2438c8a1f1d12282a180cc310c9a0c04618929907be163496c8da322d61c94935875d07720a8c38991ef06714b66618858d09924aee329841aa53330c42c684c91d2948ae82192990aa53a563268653082930c661883010e4a49ac74a860b0b1a48ac55c8377259a0f7c3ad92baa59b0aa4151828aa1ef0e8c16c90f6a58f16440b985a48e4b0f7c1ee868524ca2a0c1a3859103461c92962ca3b258a2922961c3a90b5a004a948d2910b213a562c68e950b2a48ae1808c3107ba0f6c3b0870325853a5661883df07ba0c042c692c715723a54909c2510d093a5696383010b1a2ae4264841b0c9248f461883df07b60f741f4926b06ee4b0c95d838305520a8c1d1828b03ce484c5328a7b14e627745368e951415484e679921324554b2e2798012a58f0c0461883dd07b648f43b092c387520eac00985ad0dc213ca94cc5a719f149ae0d192c6a4c31c4c922c2e105be377a920ca6b13b6483c5044cfd941e27e416292609863163461892db19f947be16f8200a07b33e48f784a10d0538d6008929898630c041d3858d0eaa33f41d58e350c06103c6148597037214b41918133186216541c1903d241b27d453c8c51241940f618083a707061c644608a9f207a435652889f7141a1eec4e2503d86021c644618b650c061c4c5fa9118986316a43898c310aa138d62c68cfd0602165c1d581b922d61654296875509920fa4809841508ee0e9c73b83ab07520e0c71a4e2f8b5a1bac7174e358c9248741918133207a094471a86d50d0612840078fa1065a3e4c84588b900b62a8a84bc6d50d0140f681e8a4f141627d44e180e51b3d40f638b88c3172a490c5028a6113ae483c4f74e778b52153a67ec58d24ce30921d9c3470b210ce61a1833905150c062c683b30c0633f49328301132f00648df89970346004a3aac5271ced0c069208cfd0766180c2c687550c9a0c023aac5810eaa19fa180c58d19fa46fc92283b30c0649ac20785970a5a149c2ca916b060233f41d9860324ca0e0c61490d50646381c0974301a4ca0e0c1d781b91c6a1c4c96882dd060240f47c89149007204cc1ab90971e75495e62788bea48b33f41d9860324ca163438991bf248a149c8b58551033e02dc71a803aa37f005c25191bea48b30ac73b924499fb0ecc32692c319fa068c92b83b3259633f40d1858d0c16169c00982a905464b3455c873f05154b369618760a5970ecc32692c30b1a4b6c93552c38ea633f295eca430a0e294291cc07d258533f62c68cfd2471217e50f89f506c2217a957ca41143e29cc5278a6d13ea141c66d85d3058e405242fca41143e270c4fa80c7058e217a91cd2392483163493583b30c9a4b6a91cc58d0766180c93592390c1649027b6cf6d1f7149068b58595258e0ec415482a3248149ae1d9858d24cf193c615524d8096284c9238b44a4730eb491c4f6d8e663db446c5239a5964b44389472589e2004a1d9c3b30b1a1c942c08e532579309e72d8b368e4b16343929239184e493271ac24f002217b471a524d8b2a4b625c1d2af170649aa86ad0d5144229e44fb89c506ae425a86ad24d1366287c86a89e4a49b0d6c39992cd16ca48344fa4c278b1a0ecc392847108ee11d461384c920260fa436a8a83083214b42ca916b1c5e3ca43ae864907064b7497183b11c0e06540cd812b00f602ec1618fb91eda208446c924d25be4b842e58719166e499c46188c11cb62e5c54f8975158e39ea971c2a924ca17b494b4fb9944228345378a791f72277a970cb75143d4b7e5ba8a189edb201c5c48719143e27745368f6d14154b761d783ad191a003c8a48d951f211c96264841b1e8610542cb8591002e1c92613c3b30b1a13248098c27034616042d38e53002633e420c8b150829309e2c684c92026309c23a854e984f132420d85270a9d2cfe80985530c9246dc893863e87674b742c683b3184e16541f486470706012c50e8a1914421a2c59f52dd984e16341d992db8b2a1d8296cc6530ec1309e3a98c26a5af32346a592d58026004400788b510f21a2c59acb351ca14b4e2e4863f19e5309e2c68c2719fb005c1ee91be984f0ecc963858d22d61654293852d0b2e13241f4841508ee309c3298cfca5a30b6c16e807e99fb0e0c1d881b919fa4a6c32485ef03c60764382828b06aa4b34967ca65143e29cc53c868b24ee2b245dd52cd8e2e230c5b28733212e2712965d2c710c6003c8df52c78106066c431859099fb0e0c1d781b90e264a6c16d82dd115621c445d88b906b6425a613c58d0766165c042808110c616440ac89298c9233f21d9c58d09920dfc6138c25225e106c00b847512520ecc2c85257a4ae16f21d9c75303460edc0d180850b7a0ecc389830f0aa54b166278a64a57f2234564877b11921c5c5208cdb149d48e61bf8c25002e46fe4948590a20f0b348bc4b3f99e62cfa79aca4314a2313c53c4b3f8e5e236446988891676397c2fc9238925305cc392c19b02b116361c187250b1a3cd4494860324ca2cfc2049069257e441c95b807f237d) (q (ReplayFast.packedGroup 6 0x4c96399835b1e0f2fd44f24e6d86b60dac4f243398012190419c93251cda1d041aa932b143e29cc5368a7b0d8647c409a89f5058e3c1a995c339264a4caa783c38b1e0e360a995d28f2653012c50e8ee114354c9e5228c4f14a54c969928641001147868f08712a64b002419c8e6d0e82193c1aa860b0c060c041f486f71c9a1a0425092ab046609f4727897702e205ec2c58fed264a287c53d89f507160b1c9838cbaa64b1c6c46488c1119a240456c8be90efa408c0258a11139a286c51193250aba152c19389b306364a0c65c5325944624342de8a15030631048018ff7084e1c2428986cd1356188a98fc427263e1c72991cf7514f5047618a811d06394ac61c58a10a4634c84918871714e628c452092b1149d4c8646188c116862cec3a293170d86292c66d8a3ca62f293466d8a3ea60b315c53a51918e924644975523380ea33e418d51918d864bc2858c4ed088941c605a803a9e8b3d145114f75943e0e2c9544f47a46639ee7a38a449cdb0ce43b04c63894241c25adc58b0b1e16b443143398eb60ce2593c335066206340a04339964e0ce2597c9eb19b627a2593c5af1cd924c6971806690cf2c9c4824339a162002430186d50d0208cc98b8a9704aa103c61486410c160c041f487131bfa0b0c4989305013602cc05b800f0a660c8c14692e30ae23ee40948e4f034e057c4338a1f13ba29b450589f5041a0e1463183391041219e38c88c3119223044658b971022240454f8be91102408c73d8b2f16b624344a68a11139a27947fb8edd192a43d44338a8896b70d6c8c84b2f93fa272c4fd89091292278c7fb8edd06b63dd2498c71305860bcc16e8b2f126222c445d88710036215401788b910ea220c38d835b16b637a446188c1162621fc6f38b9717d2027476e8ff71ee942c60049317081e47c43e685330a36180c18089610b5242c42b8531f91924c7656c8c92a163043c61486410f9a1c4c6d580b902be05b485891fd221542c616182f305b62cbc49888b11176220c438801b10aa22e445a8de906c242c458986930d2202747c4531b884e324a73dca1514020e1473d5319947a28dc6208a24a47316b491c53178012180c32792ab0826163c0318dab0e254c561c289fea6270b345055311811226344ae530f815e00ea986c67f05561a12985c6ed1d0d4c2617689eea5ef294452189f716ee2712971c6ed04961a028edc2dd23b525863ab825b0b1124a697191f11f1e14ca12dc4eb10c5002649484710c92119423a830100124b743ad83e90e821bdc12d840b1fda11dc4b0817b06f61284794827d22ba172438892f70b7a02040d08221063a489c5c1c04b17064a0e1c889fa84b74b7420c837f00c601942c4858f1f86096c73080b5010a4a0a983cf0506614c0e1b08334a5ef154c0578dde84ab17b412a868090bf05240a9885f00cd478e18e831523c600ea004c0090ec14a5e5708b30a4ab30c46464f378aa61c4c08085ed007511de2c48f8f0b1d11c67a186550da63402004c92908ee1324809841508e238bc18092f70daa30948b58f2900123ee473685af0b023a1c6184e6d86023772618c00f1f2645247c88fa1184f21e41ad8f0e80131b546188ddd0b5e1604743800892eb326c4ba49618b1649545ce80b110bf3ca403d4477a60611d44b0892925ee1b5423b871105863934340837f03c214cc059930488ef0c044948ddd0b5e1b5498192f712c211d47dc84651cee11dc38985c90bda4c1c662832322564a5c1f4837f0d06163c119813510be1c6c46188111aea3cdc7368c26a60f018c20c853301a635d4982c88310ea21c445c88bd070a2a8a4b0c96118630b6c16e88b1117621d443c887106b63c3c45c4961860224a46ee85af0daa4c0c23a8a970e2617b46188961252f102c29980670f9a163c33e929692c30dfc4b086830b1e0a9c6c5831c9863018c20c853301aa034c1938c30a60724a497b8654a603310450d52fd94a229bc6208a329cdb0cd419b835b070a28326bacd751cd94bde32485e51e863932974d2eb0e9130c618b83150076085c67c4929a5d24b7497b8c3108ea4bf420c837f0b1e018c4948e60a5ff26a4499897314d2288c53d8a7113c2283c52282cd041a1c7446188c911822e544268ad9153e17f42858d471a520be40f58c7b09ba0e5a97ed1f11fda3e3e0ce87cc98634ba496e92f718620c047a184150b1e018c3a081351cc2362c1aa80b925fa3e3c72a88e711ca2e244088721143e37b45054f8f944629ec5078717059a0e147c752fd8caa1c4c315831c92af255c3114bbf943e29945398a7914161a2c6058bbf1ca14bee10e831c8013003c00480750639396672c8a210736283272cd2f90736396272fca6914ee29f472f8a851921396672c8a18a5f34be45024e599cb2287297cca091cfa394297bc58925c60dfa61aca1f14ca29cc4ee8a7913ea17343458c34a5eb286450e8e5b0b9a17f2979c38b14314bc61c58a1aa5df3d0c20a84c90b114bb61c58a20a5d70e2c50e52e998621d82973c1f313ed30c63ad8c30a5bb16546124c31a5ba0c0461852e58b5a16bc96b522f801e0562618cc311f720fa42c688d911122e24921922e9f73288450683851f714b8e2c492550106218a96fc88917122eec8b152dd860230c46ee85af0b5a4b7c3ad92dca5bf17bc0f1801103be1b8c38282b2a5bb) (ReplayFast.packedGroup 6 0xf6c00b830107d21b8c66283ff0c9218fc10182a7043a47f491287130ada4b1461482c301b204ac9378a7914e628c452089dd13ea17341b58d06a4df1c5c90f9316a44b0f742c7814f07be101403392211539487e38b88c311822e5454f9355149228144de89ef01ca447a54ed21f05210ffe8bf83df07d233cc912933d03ce49bc1ff8a9d14f2294452187170a0e23045f492fc953b4b1454e8a7314da28c48b28a40953b1c5c9468a9ca4df019c12482bf24420a2a912d17f08021952910c33f0e2545fe20380670492182c15f917f0515487e8f7834aa2ff0cfc933517b97e628127e2d03f0d860dac5374a9d945e2a747004fb3a6864a72700ca3f14d62934690c5071881318e4f789f7268627ca318c21f269d0e765f98a0883cb3f0c631930d0025024e049839d01261d7c0f28009012618c4784858f029e38e474a463183ca024c00483010c624acc9af82df22fd18c63ae8f090c620b7c1a58ccb83c61c4a318c6470c9a44a42f788b5116e220c43a8da3243e22f21cec589097a3a520f2c39d0126002432686531e860792301c3490d090e7e6658684873b0c04004860301261d043ae80930c9a00243298f43225221e443a864711060fa445881f31662221459d807f00fa00ec01e92ef1f863a540328063060218c4388831d26ad07962c783410dee1a0a049c39d0602002469080931b5e07949a8839e9b5f26242c38e74873f0d541cf8711120644a445c88b1007a00ec43a8879063a07cc692c8ff1179240e38885871b5d0e7e1f48fc5097a461c1cf8760873b348400483010c060e72318cfe9240234948de460385be38021cec1e501263484004830107d20e742e4871106960d34715867d02ae45ec45c88b1244a21e21ced35103ca024c690800906020fa41ce839f8df248821cec3e924de161c1a682e1244107963058603012634849a880090602240c7d9864f073a0b7c12c8e0d03c90e766318631088a49bc2c392ab069a0b8416c9119117200ec017881b10aa220c43a88b7116622ec45e8719257208341cf839d17121e2436687951c2a306c4558edf03de46aa937d1290cfe22e49a288b68c631b542d785a90df219fc12a801b1172220c43a88b30b0e109c38b8bab1192230445e8ad917d218c464949038c06024c69080090602240c7e285871cea2f74170833d117222dc9a286809f8b163c1a086849207180c63180090daa16bc37c868104aa01f44818bdc9ceb0b7c7e246f98b5e0b840ab90ff256d024e0498d2100120854128858b02aa1624250935106020fa473a834b17ae47bc37c4e7595962ba414292210bda2ad473a8010a44322e44588879110621d438d81f3252d44c65ca8b3081270024690821504a2180c340860b01261be637c828a8127348404980089a4348849a8936522621d041f48355252648a44fa8a7313ba29946908a6ca45333cc3c4933f207e2cdc91481f30d86276a91cca6914ee4d0c53e5221a6ca44c4004936b1e12163c0a78fc326a248e416f8cf306020fa432a922126d20d2c70688d7049a078c93780670b4e102c99e92c526424b9c96f871711b23244539536999e648841f48355267e4da4539934314f14dae9b2800924720b7c180935f049a0d2c1bb8760a6d31c6c4618b9519e64cfc91192e70bf94d9e2838ec0a6cb002491c913106024d943ad8b5b029e0b7c1f492e50dc6094c1a58381057e0acc0ef8712a6cb0c044b0536394e629e49a18a64a4734d4400492b31e1244a445c8883116a48e4004913125663c24894807d07d21d6c97251318012180c5769130a46348c47a35361829e0e029afc5890b1612f40a78066a6bb0e4450451318c16180c9a8800907d24acc78491290b1e3f0c45c88b1110622d40a7864f10ea22cc89892399dc222da898c8b90ba6215440d802f0eb616a402d88bb00361c6c21392391192232c5c488591c9e2b644408de70a26144413186231dba44c43c65351a6a21904238535b82aa0d4a238c64908e14d661708712a6af4adc7d091bd211632345c08f92a6a3002432086491e8644a49319350a05b2a24289902ca6ab4844728868b25cd4d4e5398a6313e6276c50481f311fd4d461f48724a69f13b4278863ea69b0b7c2f4926f043200429a5ca6913c227e48a88a0e9a4307cc36190511a411c9645c88b110f221d439288b4a5cf4b9c4ef521594ce277c4fb921514e9305660a8912a6930e445034fc584b20d4a562c99d12ce28bc53589271382276c5628fc4a4bb28141c8925ca68f16a43b053458d821e2298bc8c316864c5a9a1cbbb150a325a9a0ca791dc229ba982d30514e54cfe53292370f114cf696292bf0bf94cee1c88a0aa4df49bc0084fe98daa480219ccf27149500260048339082e194c7f445b9810a16e299cc4770a654cde10e8314a66b4c3c888533388ee47c4431933181061f32933c6030e253fa67a18415099211dc3918532882f1934004433980120ce4329841686730024328860318564aac3058fe900c60ce43894f6d863e0c5a19cc58f1f8636aa004c00906723db42ca92669edb00243208f6d265e287c53d8ffd14f14cbe38b88c316ca4c945108efd14f93db618080090c064cbc50f8a792662282c1ad83851ed94cc66ee87131a960b6c16e807c9ba308346e8532f8012180c9968fb90e260b6c16e88baa65b1c5c461932b96ca))) (q (q (ReplayFast.packedGroup 6 0xc0c20b800919b12c8e1b589f4882f024c181841705c71324171460b82e6164220bcb3f0eb60c0c0498bbf082e100c657860b16460fa49268f75254532be0498bbf082e0f7459f859b001216446c58f0298c70e2c7a24c259852442a5dfc60b0606002404984c90c9e4aac20983db0b2205cc0aa8067167e0ddc38186f70eaa0a4259fc3030126132432792ab00124b1a597c9d1041a27fa573cbf513e50c0e00483011bba2b9c00480930992193480990430ca6449c7a185950a5a165c29383e90b222cbc1818c291b4605548fe81b902563ecc7d74b2f95ce19343298f43012613248938e4c9643172c5ef4ae7860230940048ddc958b174c311483da2fe0e723aac24925950c4601f803b0aa90b8e32692ba81b32f4c66d40098012024c2c1858109920c041f4864d0ca6191c80991270836149c8b585950eba03642d5922b261a0b8c181d2971cbd0b8e6d18249243a0d3c82b835524ba1ccc9a18c6311b2276c0f9905081b3024c004864d0992194c20d8595224e191c1f480d9195e368c7d98e5e81b3024c004864d0992194c893830280131d5441e83010126160c1888ab9001203649108ac505c60f6c26483e915ce106c23a864916424a5c53d4b2199e60fa49498a45168a32fc28689c715024bfa573c755107a0c04049858306222ae400480d924422b14146826308061904573892b12d626845398a7b14da28c48c885d31b6623ac4408edd1932426c2e04ae78c820c4400487550602024c2c18ab901b248845629293107a0c4418080930b062ae400480d924424a3c562c37715cd036641e80930622166c55c82e30eaa00242c184c90602036241ec75b062103661f480d90836192441e8abda55e1c5c4608b3b23224c9a41eccf320b20b64913922924ba29b44ee89f50267454450540d9802e0fa420186410ada33149468c2920b20b6406c8323026620f4590917f158a2932188d3470126132417185a502fe05f43aa80090b060fa4188841b0c923cd496292bf24850c46188801707d2100c3208f35157a4cb49574abd9e6a30a42b68bab1c860c8c0978b2f13ea29045278a0b157a270a597c71711862d0c5b28bf5165d0c461f48f471e6a0c4420d92c5257e19245dd932122c50c461f484030c8248c2171cdaf01261654293800908121d541ef83db09920b8c73b85ab07d22efc2a980fb0e260c4459f9253259d2efe5df923e85c71d5404985951b5e0024204840107be0f6c1e58019002e0fa490f92e50dc60b8c38952538e2e230c5b2858d204732fc4e242e385860a341718fc1259e33cc38b88c31192232c5b2884d12022b644409325204624bc4b78a7514a2299c51989f714de48b42e085bf0a2607b45f08de9030e135c545521f881239626d7c0930b2a149c00483db1b5e39dc3b04daf8602024c2c1916b20b20b642ca8009081214b42cb852708021d5400b83e91c86309497286e3057e092466282b3069e080c1aa8c2926a604ac90f89f514f229944ee868b192e415446c4c25a5b6024a3aac00907be024c181c5811c990026049858306020fa400487550606309496e8ab90b2a499c92b82e1117e22e46ef92c0984b13246129253083130962c1875522d6495c82c82e107d230946d7525785be09341a94daf80fa4b949454c25881e499c32082df05b241d444188b51172377c43a88b30ba6249698f801a8607024c18080090eaa16041f48daf06061c4417086851172377c128801b22d6495a181c58306a6499c128916b1849024e049830312493d4e7a989f6a443169c2d580129f8b156c9154f539466290c4ef8a671ea62712730ce611ca227ca730ce511e1a276a5adca2f13b629344f98a3f003a2702181c3030ebe024c1ee83df03ca3f1418186530c8e193400b83e92442106c0318e6116b64a0494bd1910096239c44492f4a4430c0c391830301260f741ef81e51f8a19344944cafa4424a5c65788e723213f16181875f060619343298fc501260f743ae83df03ca191c1f492811b464974679921d244622145648b3b11b632441ce4fc586061c8c04983dd0b1e053c202806707be0c0c6d18fc30eba0794323864d07b60fa494c8fc520ae29f294cd22b0e260afc124833f23de0a2a7e2c6470ca619347d9d25d243a32bc4738745073a3f147d9529794ea28cc5378a5125da4a9a462c2c511894a162e68a74924b0f742c4430381260f74181858887ff0c9c18b430381260f7400b83ff0606163c7e189249cb30fa491f928525e64bb497585cd0d164a642fc4bbf977e1c5c46188c1172a2cec72c8748a5272d3c8c8528da51a230438b9322a51b2cec5f49191146a294c5388dd59cf63102181c7610b5a024c1ee8fc3002616a400c83df03ca0ffc00b858f1cc2018412f816d07b60c041f48303251a100432492c51e6a4b646ea9304a51b1b8c1f486550c7e080c10e928d143e29e45398a650d1649dc5648e50a51b1c5c46188c116ca2a7c38982c324df16348355239870a2862181c6e300320fa420184090c8215b461492670e0a0acc1118311060604c4957871711862d0c5b2932525ed48865118a7d06b648e28c8d1910e890ffe1ff809307be0f742c792210e8148964f481f313a146163a08405230938067008a2ea2ff1c644608b3b0f121d24361934887ff024c1ee858f029e0f7c0f287610b523f0c2d6801322fe) (ReplayFast.packedGroup 6 0x487e20b871b11862d945738ee118d727c46358a60a41f1ccc648927499fb0404218803e95ab286c3618a1c882f33f456a86b1082e4a3a86cc8a111d1369668a89c299fb2b5435884172452483c3588cfc81eb03d401d4519800e14625abc55708d6154256ad0d9243e2b5453e8a230d3e177c91489f9058e0d843098a7b13f2079c5ab4ad5a1b2487c34f9229247e29e44fa8a1f058e0d842ef838b1b4a1fec56a8b0e9b4b204c47383310e8e08cc6d2523fa1b24cba91ec361058e0cc2918c36b162548ae9788748a4531824171521fa1b24a3c907d3292549369e6d389c8a2bf09fc1a550d98dfa105a84dd33b14f5399e8b5858a8eab178c2f085c90c9e1d541c183a71f2216b47334f9187560e9c1d4800f22bd399e03f81570b2211d44968e671f2229b44ee90d913e93e4638e8c59119227c44e489eb13c62b6426e8aa29ccf2ccc06e8e6713ea367c5054e678e3a316446089f11392278c54f820d05fd1d563278ddd0b5a16bc2f087110eaa055c82c834d0702018c0bf8925894e44a23aac5e30bc21c4403e8755124936a695b8aca924b004c845832d1f223e4c67c88b5116600fc2e98b331249088e00486131b52088c73344dd858a279c98d89c88447235c0f3841705020a140fd81c51302088c674915f06fe37740ce874f0566426c1918fa1191a352c1b584dca2bf0e0c1d483ab22bd33a66748a94a2bf422c1968f911f26483c7d050d9941641be5fa820d11b2201c78d4d259a4a0d326d4c417001236a43094e779466109c5284da99b52399e57681fc9b53235c14281fb1b5207144c083830ea60ea41d5841b0e26004c1a28dd5893a16426d4c37f1a4b160c6ee44178012105c67ec5df177f184c2ef86f7167f235c3404abd874a0e8c00844dd80fe01ec03e88b12466349220bc7610c9e2af42e487110bc2178c3028b3f14e229ec51a872111922b644608be9116e055c20b84dd0706068c67e83a3237a4adc2d385951ba913764fc89e114ee29c48fa88b7013625cc49989a906a64164119906f040e283c67e820d19260e3c92784dd08422a2a20bcbe902ae28d45388acb0b22166455c8595094e0ddc82c92cd01060ee420b8dd4967f2af42f185e10e221d843278b3f22ce29cc4ee8a6d13ea45fc5058bbf2326080c8f18383074a0e8c95485a7001d2efe0ab8acb082e2ae4954838320b12cfe55e86050bc6178438887610c9e002459f8bbf1b521d04381837906ee019c26785871cce20f483783a51ced41be1a990d923c5399e45a8ee1110536a655c85950b060ddc82c8e2b0e364b3446188c91182232c0078b4315b22cec4408da8977f020c042807f256e055c7334b3f8bc61784388921f167e2b2c3a0858b0602457c45a8883007a22c419d917f063a41ba59fc7f90b3216546bb8b3f177d487e03f81571596399e55c905907062e1255ec7610012184c0f388d7157a27e453d8e6703f6074c55c87410e061bdc382835506f223fc0338a0f099e124c91491509ccf1d8453d80090c261c6c4608be90c9e28d453888d703fa0a143a081c50b2a1c0c37b88b72456399c90f522b91ae07f414281c5116e426c1c18cfd24530e941d191bca43f1274279843b1ba92af655e8a6d14e627744fa917f1b46282a8bfc20d1b4e0b1456d90a8957b485c55e515185be0d4c159815500212af63b080090c26235c32781fd050a1d042ca871b1186232446088cb16862b6459d8881038a2af46d490a10b06399c009837f07460e0c8bf9150838b0b840e24abd80121d84309864f03fa0a143a085950e061bdc38d88c3119223044658b4315b22cec4408abd1b5322d4459888310aa206c43a88b1117e26446538f79072a3ccc6d44abd8e3623044648ad903fa0a1446b8abd21364a442c2835105b220f638d88c1167620f28a8d24113e5426e0fe82850502235c1a5837f05b2055484d4abd893a13cc20e843b157a0b645be834a957b2af48bf8a6a957b26449ae8abca25f2fec3a3510b88620f9a856c157159641641a6859122d605fc25f85a4954b14dc552852ea137088c159801286ff235c1bf81fca0eb003c7c8501385b241d27d9c6d921593ebe71d834e9d3b3a740fe4f75925a155a7a3c4a10dae19fa6eacdd514a53c0e6918be09cef0e8c0074e5f86e21cca20bcda30bc2178c20b8e59a3722cfa6d7d05922d536a67b084211355081e0f482c9040e1e4a674c49d00fd32be24e801297ab01946d44bbf8bc2178c95a4b3f8602155a55ecabd145e29344ed8a09084e1c7455188c90e164c7255ecb4f1ef11d562f085e3007a478a23aca6f13be29e4506920f13ed11c61428380883722c445e88831172483c43a441986d627a220bc92d17aa00fa1bfc285069d0c062f085e30075024e536899114e50026171864700120c046ee80928607004c0aa859081270b8c049837f0b2a1324181864908350dfe171830306fe11c472c437f85c6024c264830307d211c4324923f224e368c1bf89dd14f2282c5c089f486ff1c5c46188c1172a2d9459d917b26aa2b9c53a43038c820b8e1bf830305c6024a1bfcb3f0eb60c0c20b837f0126132400484192026106c23a854f225e39341f48abc88330c0c20b837f0126132420c8009167e16440aa8ab906ee48f480983010ea904ce53689dd0266299254eca6d13ba299467489f48eab1bdc3aa8a9c967f)) (q (ReplayFast.packedGroup 6 0x2ab4340868309424d0c1c183a9074e0eac007841aa687240c6ee534191822a7c17f533f94a22dd450a4e8f9d1e22ea6cbcea91b2d4cf66ca8870a58300249608066a6770eac9368013001e22fa812d02514654cbe07b803aa6532c646cb517d8ea645f42c8532781aa44ea991c0c310dd209e4138f78a6431c3478e4b098b962c2443785f8a62f055c03f52a58ace14ba926c49b230d489e2e58cb499bf1ab43a048d191c62e0a20bccdf141d0b8e17485fc80bf26cc5ba89c4809b013420b8a7b0ec219545348a710b961c6446188cb172a2204171805f0b2a14bc2b381eb9a2a271a02fc04d251e013420b8a7b0ec219544f08719148a29a453885cb11862e541718b970e5a25cc49989a913f2489c0f990a3262e12dc1f882d9249a195c0f5805f070623420f5d2a503d54c7e05180cca63b1b1456e4e19a25a386298bca6913c207cc53885cb1186283c1628c88a5ff31748f6cf0123da2aba926ca7b14ee1c644618b9514d232144fc86ab119622044648ad9172e172c4b98933135247cc4f081f323ea4bfc926930595620eca97fc6c51016187a593c00305a6070c59352f59afe4332975c2df06a12d062fe8b411a6d4b96644889285530aa41a652df858e1e8296ed1f10a6d4b6e28389fe969703ec5a54e879afe1b647434c89972a2e5c644884ca5b333d49ac52cf836a032a966c35719f60f140d98140a597285416389eaa3a72ad48e988b90d4a35fc251916b20b94b0624d92c081170244045898f084e1172964c2e90a454b1e3558a85208d4b166c58f749a3f347c2c852c18e06133a95fc07f094d43362f68f47219a00428a5c0190bd6452a866c6d904a942b62f584a311c542065ba8a1aa04b2dd45084e8f96ea21c26abca6714de28cc8668a429313126c4c44b61a10222c2379c2e1215a409400741338bd6128c7a38fb30605024e0a78590809b1bf40268a6d026629cc36187610012277420b8a65012627d40f9874516c21bca049c04d14da04cc53986c313ba105c32a91930e8a082c47388eb1112342444080931482299464289a112d624ac22689f50d56202e64c85bf156213541d9c8511aad04ce3b08009009a277420b8a650caa4a9409985950e8214dc4fa817b1d1e019c1bb8a1e8267013420b89dd14ca04cc50f8e8f13e904ce20b8655009a1d8400492a5089a27d41d9813305b207ac0d183a320ea128436b916d2592094455c43b3809a1d8420b865500124a944fa844d02660b641d981ea826727745328a4114da26844958a0b213604cc10682c518063c6c1fc86cd100a202c5cb888118ee365a95dc1552573416473351d3956a22e42f591d287670e941d1907509421b5c1d98682a56f055c17090ad16e20d4c2d58257001d2ad62f682df15694ad617090ac99a3014c558885319a14abe366842b0c3d334654484fd19a1482e27e85bea2170e941d190749aaf2a2427e81ad0b85347e4c4815711712ee67d48a850e712e0e8b58214853717ac251910a809b105c32a829b009a1a8c3b085950d4200243a0852f1fe614dc2b38fbf02f60c9c740858b1fc6019c00a80af0b7a16e41bb906904420c6c5c146a38d46126c281840b0b26133a060c08d011e0f1a026c29b082e19540268a6101821a8400492a50e2e230459d87490706012c50d81eb05b24d22060c92312c626642268a6f018212ac38b88c31182232c5c48de716ca2cec440872f0e8a1d247998bb8818303045374bb98d2e0a7468f40c18e2e3bf446188c114362d9459d874907064d2416c8d57252d013620b829b0caa1d843508009254a013438b88c116761d241c1917b24164bca026c44d009a274438b88c31182232c5ca8b3b110203024bcc00f1f2503064bc89410b961d145e586cf018101363508009254a013438b8efd1182284c59d874917e60e0c90589fe809b172c38b87891186232446088cb0d9e2e545a18b7315b22cec4408bb925023aa402652a58d42126c2818599099d03062e085bf03121e5442784fd07f212d42fc404d8e920e0c5e585cb0d421cb432b844d1dfa2fcc1ca804d01824a94954c49b254f140c26752a593ca278c905c2d903d74a5c713920a81831e543c08ab90b8232fc13183bf008e03040f58230a547213c27e5297869a0d2c0a79296a53b232c44088c3172a06d46b085c7096633c247dc5eb11f54a6610586cf1a512346466877d11862e544684f3594860fe479a529784a2019a946c8c316ca4452940c037006a188a929cab90429487e24d84ce88f70aec23d4f2394ce31644f74d1f80a62ac44298a8909fa06242e242e387d2347c171437595620dd479148d190662342623c3f90d2a17e214dc41719e6487c3969253133a259c4938a6314d627cc4ed90a303e61a2438c800911862e5c379804d147d017e34d88a3114a1e4406485a1188e0bba026c1f30e32230c5ca85fd07e2428c25b88c915b22dcc14d88cd0efa230459d8b970f121b340268395250101363ca88a30d3601348bb82cb00bd4a06419869b114622943ca879103120da41e15253882e487c6798ee113b227c453090a303e61a2434787190012230c5cb86f3147a27c44ec8a6103e6494a379c5950a6e1d0405e86f2a4a71c644608b3b11862e5c5ca892312c626643c486c90e920e54759924d81920da41785241905e0fea90fd21f268229d291fcb651921) (ReplayFast.packedGroup 6 0x317c76a8f251e3e07a479c4fab8dee013437e83830266193c91481c31ace165c2c9932d125e25bc4d28a6f144229d44ef8a330ba61c8446188c91182233456c8a9f0efa47d46e88a0d075e0eb465e84d11c3227147768a51084e188c7d4d02d13ed38667e789f69acf162c29b819b0f9908566b3858a8387177c932868110c2184a099c04d0eb6085402681c30266352c70c8f3594f22994539868b1c6f27d454988d920aa277270cc6fd04ae1b8c1d48fb326861a0a37ccd4b0dc60ea48e986f91a3f0b844ad4133809a04cc6ee460b894211ac3058a9691a312844684133809a08540e183a9075641d453c8a6d14ca1bf40998a730d16324446c888913ba221c4fa4c47858a27d2099c4a10266347a0e1c04d0eb6070a235cd7f1e8d070e10a8a6d14ca01342358a791482172c50f835b0e6623644448c4711ba22045f6885b11a625ac49586f7038637f45278cdb0a0e33541fb83f10f422c6405082d318f6214490541c38dee1bf453c8a410b96287c1ad873311b2222462388df0efa23744408b891a12201c4d0896b12560e0c3a981c313ba37447d48a0b075e0eb483a84d11c32458c8fa93051c5f06cc1e14e19894245145ea85888387172c39988d91112311c469880f10b60fdc5858a870a3e149434b870d0a160ccc198816303864bfa6dfcdd1141511ae235821514f2299450f835b192e23643fd89dd127e27d23e8cadd0fa136be1ad8b65102242d419886891f5511ae026821514e611ac6a586550dfa16bc86680090daa0df41008e2f03ca38da235c04d042a29cc6b7821514e61bf40268daf100a002438186d5143e29b46df916b237e3ca445c865513ba11ac6e88a0b075e0eb483a4dbf83ca487c6df4daf943e3fe453c4987859a21342888add1bd1022e4cc808b130d355e008801310f134e69a28a2a92b7160c6d74215809a256c2d4875b042a34e438b88c31182232c5ca8be911023aa46ab844d26aa38644978a6f14ce290c4fb8a511e6a141c35593289c331c5c4618b6519223c8a6abc7171aae230a69cc04d12b616a43ad821519e6146c38b88c31182232c5ca8b6517d2220432a844d1c32113428d8d390b52324449789a513ee29444ef92e70d56428c916868d1ce20fec4178c9900a538665ca8cf314c629ac53a89f3133a249c4ed8a4d24463ea48928e710d2a386293fca8d0c45256e32a804d24fe1bdc8d1875b042a4d644ad91a315a637f47c8843525b2456a4adc71b11822a7c4648ad911862d9469c8b65192229bc4fb8a51141a277c162895aa6b329d44f9935786d64d4a8f9c6c70f29355e67991f31aae4d5653a8c5113e547ce5338c5113dd355e5b28b95192224bc4b789a5148628cc6ab89f70d1e47ca9a8ca49140a4a5c4de534f941a294494b89c4a5534aa45265347909a14442898a8c9a7334e4533534594c228ec6908a48a617286c50a8a11248e3102917c6c10dc60cb4008800f002646cc4598b2110f132f69178013197940b65cb82c706ae3c944268e1720593dd62d4819f03363dd42c852c187ee2d12954c9c114124a5e0da8028a4ff01343ad821524ab1c5c81e88c2a28728844fb904f86ae0b1c7fd4f7596ae3dd281ecb9716ca16347c9d27f14cd085637e82149d1f0ea455a807c984f230c5b290b511862d9454989e4982b003c8a48fa1184e3e4a10ac2150ca9202e00780131d1d0856026875b042a0df440580090daa30542d685af219a080471781e524aa38de351807d1c6e019c0a680d30a6206042b381ba9c6f092c1484e2f8b5e16b48b58581128e4c2c2f59254982b202c35182150012013436a8c15046a36fe2c5885f1acf1f3429b4c15809a3774405916b009a1d6c10a837d0daa3ca4100829104961c6c4618b650e0646fc747846b182a003a235c0091c5e12842358591016214d210ac04d0eb6202c026871b268a230c8b58215172e1be40f285af219a22c443c887511760dac94b4ce794de348452141e58bd6128c0f24c3196ea27ea4c4c71312eb055c6df81c4901701343ad804d0caa26244ba871b11862d9461880092552019c8a5844d0daa1c144058e8f219a16bc6ee8c15875e339a405c71b11862d940a68a970b1e162c2d785a90ea6003c405867d0e260b74673480b851a0acc101871b11862d9499f8c15119622047548b97264a25bc5378a671442277c79a89f71c7e3b544054975809a1b544ba8d258bda359c3404975809a262438d88c316ca2e5c618914b11822fa454f86d51d1e34940b9817d1c6e40e46ee8dfd0b5e160499f800f1c9a1a0c15387110176478c06e8fb91aea3c9c4ba8a129c6f452c38d88c316ca3a3c36a91430d021c4405d819f207a0eb46734d258e36230c5b28c311312452c02686d51fd2019c388849b228a1a0c4bb91e319cf4c947dc4989809a1d6c38d88c316ca2e5c61889892582053c0268d251c6e1be42d785ad0daa339c3a98355209e095c0098fa11f2621e494bc05b1275413e340871106a5349686683ab1ce9339e02686d51c6e16b42d7875317ae095c6738c8c931338ec02686d5209e018c24d89891fd21a0c388917d1a49413e0268067029e38dc3a98581252e1c447264e37809a37745b78f90986301343ad804d17aa4d141be86d51e520804148824b1c6e16b42d78c8d002630c271bc2351bba3a3c8278e36a68b013436a8f2904a2)))) (q (q (ReplayFast.packedGroup 6 0x5a675481689bdf1b247594929925214ba379c1570de52ff601b8bfc8c0318046f744dd8e1613720aed18102b9490e2f8924297df10ac5f7533385ba4dda0fbc02303ed469e37891a6933f17a44cf51b199f246c28eec08123b930de2d88c368d53177c354460b8b5a182a993c52d2665265e2f589969c8b10d472251f58ba647d28a7c019229d455e2d49156a2df19248b74057858e015a64dc2c5193502b628680ac9d1f165c9934e8780c23a1a2ebc6ed1d1d081e2eb8206a6070b1c98151bfa37e08d2961c1a3258508961448224999f17a466747cf8aba1f3a737c21d1cdd38a62f68e2898c70ca4631527989da49e289fc085227d123e257848e934717744d1493587ba24d2016c289005942561638d7d1ab10e261c481ad2129023e046808f07913d463538f508fd71fac29f53a58b96431a9d1c92b12d629b45208a4f13ea29ec28382c706ae0e2c65d88e711ca23ac5f687c71022220479385d50bae4ab464c8f9b1ee23a829d0c6c70422493a7a3c69f1e8d4e7e5218c5913d14e766be9324a7374cb44fb501d858e439c1ab901d14f13c161c58d831e0a33ea7cfc5511f3e155a67ec55f0aa233f42a74b8b9f9e2e2c3dd4adb95b61892188c5510bbe1a7c389860f016e075c1884ca18a263282785c5df0d3e183430792ab1e154c2e99288d917da4c2a9ccd30d10c21a129cbca13142a288c4f2932511a6422459d89b311e239526e2cdc526494e567b48756a7271c4c0eb860e993b0b3464e5391883a13d423c451991be1df46a443d187a214629c7c56b0e554e363e390e2a717239465d53898a0e3a9665d8ea511c931e60258c7913c94df69be890d130628545118a21248e286480293250e8a1d2446c86cf072a216c5f6904b1ec22cb429f53879ffa27da9bed37d142531e663c8a1314424e164d99383a64a4dfe5d890b298f34dfc9c18a7d25da31e29c1c2c721ce3ff44e3538194a242244e2537f948629144db89e9264a3b4c7e8537d94864dee7fe8a44a6f340145f951d3802e474c2c8537782024442391c04d0ebe1c8a9baca3f1e4e293228cc1ed0a314dce0f68b10a6e3003c43c536f939a44944f2536d846a1624389892d0bda155c8dc803a9e934bb47a4536b80f601fc03e8cbca6d30fdc51a4d57801e355a391c72314de01343ae8a711ffa286a391c04d0eba4a3c391804d26cb28849acc75d00951c8e026875d0c9a1c8c9ac804b14314d663268653009624344c1894d1422279472d836b26b243b44d953598ad21bf40048535017a4c945da82f085ff343417f534583a600f2391c04d0c9a194c3919323268a3ff450c53458ca63ff450a8a1319de284281ad03511b14c8e9918550a6871c4c88885eb261d348e6918bdea6531a2c1fb8a8599222a147284105802e0412991c54f125a4552982ca530d86293297fd03f13f14a2651786c3146948b691b8a68a45328fc3618a44a2ab16248aa8590a4470324991521f94161fd6166835b216a0e143fa4f219e42293a901ca1313ca310c4d951d389d6129a8acc6bd0e82184c142837aa28f293456389c09f5306d44e04f7593f6285494b89b29ed3020c9444f1f875a1d5a78acfa118be45226eacf691f352c461e083c3051e06145884dbf93de172c4f84db189de45626d5c0b51b62164425f858a8d53165c8b586a91e2a09ec34048e38942238a4a9c2cd228d18160ca819f0261088e24d920283a328845218a51141a141c16687a0826713342c4404d8266088c026875b02663c7c536804d0c0a48a453c87530e0a1bf43278a310b52293c2138d4b0dc6287c4ee85751f5229cc2e98dab1416254c10186231126226444d8ad91a1220443f5888118823fdc76e870d0a260d6c4d0896b125649dc6f3869318ba1efc557823f164e07424a9c2b312a61c442f085e323c51816026875b1e3e29e450f89dd009a2dd446c8807177e18147ba4bbf9b7e29b2302cf1f02661bf47a38a7309a218140268a79143e29044d0896b125637741c189f516ea237c3be88d3101e23643fd885b247a0b1c7b08f1d1e4a1e0c11e823f1e9d1816026875b1e3e01343028f75141629b40999229177e29cc2e98a1f0c9e28c44ee8dd5149e109c6d54f759eea37741d790749eeb0eb46ee4dd59e3e287c53c804d06b61bdc3028a6d026648a45df8a730ba627746fe83831eea41d41d68a0b059a3744402880916ca204456c8735066219746884605809a1b8404280831e3e29e4536813324522efc53985d3143e193c51889dd23a6293c2138605141636ae6e88adb192518160428083177e37746b3859722d6181438992d11b563752302c5e30c0a09841be8290a3a7287c6fe838307623bb448589c2977f177c34f8bbe9e3f04cc78f8223809a48a47d4804d0eb61bf4111475587564ad403d42238eaa088a8b1c6b51786053c7334f478bbe3d1a78fc04d0eb63c7a7d4c5df0daa1a7c8b14f1f809a3c7c099864f0b5216bc2d692290dfa1bdc8e9932d125e25bc4d28a6f144229d45198c8d14a2174c14684270e42230c46488c1119a2b642fa877d0c461b147d451d38bbe458e4a986809e3f01343ad804d1e3e37727fcc4bf0b213eae36a869f03853c7e0999229009a1bf437b8fab0e2e230c46488cd172e2b643be81c3265a24bc4b789a514de288453a8a4313be3ee42e991f5075e0eb464684d113ee) (q (ReplayFast.packedGroup 6 0x3aa43e453a387660b5c3af86c114fa193494f87e78bbe1a7c3f3517da2fa1a1a90dd05904b90b5e3ae82d711ce486c16b875f11ce23643a292f797ea29f290dc74513f10c5616c8314a21b28d44788a0e808f1e0462e804703de08c23b7c1e7221a184216bcd0917da216c9c0850707661c540e783290eba486c4a2890513f22724326875f1e4e3d9c4fb853f19b61d142148cd507d21afc04e93b10b921dbc9d18d1105ad486e9c0875d10b6141c1d98b7924364bdc3af8bed100e4eda97bc85b16f2336c7b083e925ee4ec63268fd8a5ef0dac68493b50e6623c446988df16761df4047874513c24ee4507521ba702141c42d8b790eba0ecc9d8875f17da216c4d28059138a4bdc4ef864d01c6037c29f8e7107d210ac4d58fd924354ee66848f67100e083487a86251e360e34596538d9a2a26ba1ebc2c507ae4e329dbc9a514fa4bf429f88f1085610a49bc8a0ca76b2fd44698b3b0e8a28d45f08a76a76342cc6a789c6a75b0b143e3538187661c540e78a3d13d21d7c52190e30eba1d7c521836b0c9a1fec9c092290bbe1a7c30781e71a6e368c4ff53818eba29143af8d4f14854de61628391215533d667a8ef89a9f353c5fa5371875634e299dcc9f1a72355c2ebc5d705c2055c87f4d3982aa39d45544c9f875249b41d5801326e12aa604085af0eaa263e25183028baf1bb412b85d70bd61da6251868688d70ea499d43b38ebe1c540e7875d0ed20ecc4be890513e227ac4f489ef13ee27e48028bf30e921d144f18383207e0b642508b7d2252055c71d834c87671d749c0875d275a0ecc48b898f12b22aa451b43b38eba4eb43b4846b0a0e0ecc5fa908911b226f442d8bed19b634e429f83e90ca614042b5841d08f10ece26883b296fb128436b8e4b15f201fa1d9c50717ea2364469885b20962cec1d9446b8eba4eb43b48715039e28f451d846b1d36128436b82d915f2392c03f912902ae38ec5fa834d16fa234a3b4c75d0e2a073c9d885bd0b7206740d081a3195a1da44f1897d120a27c44f589e913de27dc9bc89f88ed31c540e7875d276216e42de819d0342068c656876914fa29bc53385cb193d3db61708e2b20b2330405d4cad85b232b418e4769a75a1da451b8bf511b2234c42d8b3b21662fcc4dc8a0105b23db23b4d3b5147a28ec2e587691cea3a6c16c8f2aa7631d7438a81cf276225f448289f113d627a44f789f713f240145f987490e8a278c1c186c1207e0b6495a8ab51c9622c29d8c75d27624e065338a4314de172c53e8c9f14a24e04677831f1b8a28ca9d8c75d275a4ec49db8917131e2564554ca4b14922fd42e588d911a6222442d8b3b216626e45f98a01063e371451383f7150e328c2fe869715514ede9d8875d275a4ed628393b5198e2fd44de88d911ba216c5f6888119b634e429f85bf07d2194c2b59390a76b141c5fa88d911a6216c8258b3b122a0ece66d8f610e920fdc1c983b2a7671d243a283830d822ad29c6c2c527194ec63ae93ad0e2a073c51e8a3b08d63a6c16c8e4b232a1d243a283830d824ad455a88bea75b29c453485cb27594ebe91182eaa75b291473d8bf511b2216c3e3921921660b141fb89c7141e28d49d4c31f1b891da69d4846b17ea33bc469876916761d9a235d229147e0dac3a28bf9192d024e250809308d54eae73d8a7d141e398c1628e64a753298c8ca8e048ed3141c5f793a305920b2c1d9c50717ea236446e885b17da22047488cdb16f24024754876907654e8e3d08ec111a62b9a64fca5114de290c506892f12de26941c882c5193d4e5e04081550b16164425f8e3b17aa16941a8817d0de64e5c253801904b94e5e251825900f53a6e52189ff148a46545f94d7d9afa1cc260bc2cd1d35186e5a18b65182e336a0e7c61b039e27d29c7cb7511b2200e4038bbe805306d464e880300512efe5df89dc9fb3177c7ec538789aa365a30dc1cf0c36279283fcecf1e4d186e0e7861a9e17141c5ba88d911ba216c5f687c711022de466d8cd5201239c416a82d31932170455781b50f46032a752d0b916593a8683f8b748c371d743af861a9b8b194c9c7461ba70e27e20e7c1cf14da186c2e58a1f1482293c2ba93a30eb62f1e50f8dc514f1186e0e78a41149e287c2ba93a30a0e42543ad8a7887af186c85441cf8aea3a94384870b1e16258c51e89231496286c5e383570eb229c49788cbb1e7a239c4728bed10223c9c29f833306620f5c7b88f9b039e3a825e3cf0b149628f45378a1b12461c245fa88d91fbe371442d8bed0a7e13545e34f0b8eba174c2e59359143228743af864d1e164e5c51053a790c21a02985cd5914e9371638493251b8a3f7c46c802510b62fb45fe853e9d4b4c2c5258a3d0a0e286c9d38ea514e14e9e5258a1b147a141c84a875914dd105e20b89c6a6ef003c0099376a713003c009801111654dde00888be9d5f34dc17681ed1d5d4c2e985937726fb1d7c510537b8bbe1a7c9325377a6ee4c2c3ae875f14a24e2453e5377a6161d7c521533388063b6a985c72d26661d74985939726f94cce3ae937b26663ff452953338a0e4252902c0c90a413ace2848eb29b2f00846cb415d802a05728eec0152665469e1d691a6a303068c8ee457f8a1215fa056c2cb015908960168224a1570bec07480e7240940b601a902c86eb03041ba4eb3804242aa668cea919a1) (ReplayFast.packedGroup 6 0x415e16f915106960d4c1419360a06b174c3334fb38552071416f807c9d330b1474c4f9f8bc2178c03e4f5f8bc2178c03f4bc585c22f127a9ca4914562984502931b13ad2d6e5ad8a629bbf0e4473e401d94a2290c5338a3313ee277c00e89c49bb30b0413c828306952bce52689eb14922bcc5284dd384fe4ef41a84da780323b6a6d0c2870c1a13040334d4fa5b62802143c611050e183269cc2c521c9329e63c8155256a39d403d4c798102020c4c740cf8eba033a573d229147926264938967133a2aca4bac91f12be265455943b7807e00ec2ab439f81f60c7c9dc8ed685af0edc91940dba10229ba067c0cf01b61d7c924928f00963fac4e689fb21fa395206dc2d7019e1d7c92480db1bb23fac943804b2709036e06782d71852036c63c429b8e220c7206dc56324a1033e06d839f05ae157c329872b0ebe0c8414d80cf1a9e415c9e78301a2322392067c75f0ca6157c18085a70b56033c90b8ddf0bc24cca067c2e102ae03dc00780bb019e2f0c1548e3b08e244a44318dac85530aa41a843018aa2153c07b843106022bb46ef429b85ae0e7c2af86530e56036c190875f1f663f2c14d85a70b562b9c6ef82e102ae03dc38985530176172420e80bd12ea29c44f089f9141e29a40f98b0c92eb195c4c4897495cf17ac25192210db2440a4c4d2b7001e0e0c12b87491a72071214dccd90aa20a6c9974975948629bc49789f713be2694506921d14ce0b1410683f9215220145ca8b97110e3c7463b8efa81b70b5c1cf855f0ca61cac3af82d91b4646644ba80db18fe4b6421a8431007e2af40f1834b1ba638ec2a6858919b2129c25d8f2e81b70b642af85e10bc6377c06d8cfc92eb0b6416b855f1f96392c67e928b01b7036c71a439f8ebe0b5c4ba8a7d148a27844fc839f2776271c9bf92f6873f29f41b58a71146a26a44b98933148a283c10682c51ebe29a41cf8a770ba61ccc87288d90186032442d87fb100e342469b8c771e3647d468881e9071e1b147a749758ebe25d45738989278e369c9ed83911b4227c44e492ff13e608343a38d0b194d36866de89bf135a45fc4e0498995ce25d43af82d705b2368c4c48a3d147e26dc4e88a25148627a40da836b104e0e0c7a98da102ae040406d8cac9ea7290c1b589551316244c51d873303e640d26d0c5e10bc622fa4c4c2d71b4226244f889e713e645944f785e10bc622c49b6815702023e7c2c8498985ae17246de8bf5137e270446c93d10d8634242f085e30c3e262420e8e589b430b6416b89df14664a7c7a989c5008617842f193c111761ecc0ab810101b62cec6d08cac9b4f28f451f89d113fe45fc4f44ae78ebe25d416b93bb278e4f3c47388e51a122d945738bf52796369c4f8497585ae0e7c3af93df1ea64f8c16b839f0ebe25d49f08f5292eb3d4c4ba93e39226262c4aa8a3b136e28944f4922521d925d616b82d91c963f2c4ba89891b7a4db62d585a705b23e8406d88b0931316ac2d382d91e76036c455497585ae0b647258da31f964db471d8975131236f44554f53948627147a989f714ce277c519870d00194f7e3af82d7073e4eec9ef93e113a227fc5c089e8a7c34f841c88bf319a6239c47288ed111234245b2877d17ea4454060894513e227244f78dbf13ce1a546438c93161610840f853e1940a27f44e589e327960fdc0f9836b20a223629efca4314ce28cc1fb921ca7bb1a2c4f953db93c636f44d853d996c63d2a88ccb6527a926267e59119131222c27e5c2df1f95439e50289bd21ce27ba9ebc85309f94f5639793d397ea2b9c34589eea7a326d44e0916513794f3e9c093c3a6921d229e0c9c513ee06d4063811aa48b153c2a893c1086a4f0a7d9c55f27622f742019244873f177c9d8869f25563ecc1cf85910b1e488461550e7858a439a9e6cbc30c194f2e50693c997ea278a6ecc55f01f60c7c5fb8dd924a303ec18f91dda3ba49429e3ca7513ee29bc4ef917f14194f1612e834ea787205c735c5911cd6162a6e9cdd303be0c7263fc47f07be31fa71ac5a70b5638d2267c741099e461a5d0c5c51742381206dc157277604041d180bb069a05ec06d53c18a9e15441f088170b214efe2a7892d0b114ef61448380a7770b647b280fb063e3b5c2d38abd22214ee603b8318a76f00ec01e83188edf1dbc9094407880e18329d1d01518952aa64708aa9236543a642d87c70a3e0b4416790e8a70338141ce4d4f94fa4a7c6a74e2d8d16334a6f9c2d10ed52fae2838bea9a9f29bc5338a7d13be300c5064d3986aa3542470c5d7002249b469c46b38b5e1d521d9c6b31be50b5e3ae82d7146e27ac52583b314a61d7c5288bf506d6236442d87fb216626e447086c1260a177c32693b10d3e38b43078a830826079c4788d37140123866a78a508edf16141a742d7a7020b5c4f8875d0a0e29c43b7875f14de2fd44698b3b122a1d2414e93b48edf29c43af8d4f14dd0b5e3ae82d68a8701d40098cf92116404c47042d7a7021c540e783b305ae1d7c28393a3276e27e41b5864d0a860b145fa88d910b61fec66d8d3707d21dba2a1c9a912e6141c97b88d911ba216c5f6888119b642cc7b08f5d21720fa44e393b1221a29dc21386c70f92150a9dbc6c10d9a1b3c9da903f0d3e4ec4541911917b94ed62838bf52112236446988dd10b62fb459d88811ec240247938bf32172))) (q (q (ReplayFast.packedGroup 6 0x16e48b8926327754d5e6489356a77701fc0ab859109ce087c31e45b98bce16e295dc6f305e6468c1d382d90dde4aec2a152b785c24ada45fd2330bd233a208ec75d0b5a16bc45f91550db645c43ad87531c5a14dc29782a50ae20b6410e811c854b14dc29780bd0ae2034403e85e70e2618e415282c3040608bc344870709ea398438d88c3172e4eec9844e6194e629943458a78845f4e5438d88c3119223045ca8b65172e2dcc54f930927764f14730923113ce278c4f989c908aa0be464b83bb045d4c26533927526114eee38c88c3172e4eec9e2c9f727834b9c17753bb9196220491885c511822a7c4618b6513c627cc17c83bd192d4e5653c89f516462592716d16b0b26160c12482bf0a0a38b41a751558bba3b6a73fcc8d1f420dac73f4d8ba2aa129c73580631b15263e56086e50bca3f2c2eb82e1262e25749cb898ea3cf16b42d791e68607179c2dc8302a5f71d5c0cd8e6b0b220f8472050e19cd6164400c85e707c2438296cc6ef27291d5600b82e102ae1d540858acb0a5202ea8e5c3ab02aa472a94ac3ad25f509861309294a57f370c65792d9257d4ee60da89b2a7570b644ad53978b5a16bc009538586d634e27c6c36b15260b147c6537f9942317298bc5ad0dd6128446885910bd64c5a8b4c00f002600e25b7c1b902ea45a2359c5d70d6622c47d0815716dd4db662e81ed19414d862ef8f76a5b7034429a4d339a6617126b2cd7511b2237c3fd877d25b635925c5ca21141a27144fb8b8b14a139e67a186831e86241c34348699cf21c34434535b937a281450c802914914c6e4838008a5b70dac17552859d020d3a5b7c5ad16dd39e6213820d01ca39e46494ae98c8e2ba2900d333246616428f3c44324a144f657d8edb03fa019420950f7a4660f849284f6d8946370a374c6e90d0d38560aa83ab0b5e02042c58e3917aa4f126d4c75d00792ba636d9170931b006400884430de2263245fc5e905be004493686f115d122de1ed8eda91571bc403e84331c811bce1d491088b731bbc21e8636807b033c01e86f30bce17a42f285b902aa068c70e45b9916e1d7c06786470de617942f485e70e2200f42dc85a7073e22ac00783a3227922ae2f485e7117e01f445d88ab1b7a3e822dcc5bd0b72385427184f102ae36a490d8bd5058243dc716c02d0e0d31fe10e863c916f1d7c06786f30bca17a42f38711116e055c7b68085124b0aa45798e3b1249048e2ee84390abe31fc2a9872b0246012245bc5dd0bd2179c3bf91e7116e21e471688ba9f5f201c6374ab9957238ea7b6c3b9243538ae1538bc49c3b020403d82e1243535466178010996335443a246f3807a033c323875f26661bcc00c82df185e00440aa81a31c5639d471d8af319611bce067803d0c8e4ccc3af86f30da6372c0498639083a4804101814f1f5e16ac7b692b709463f0c33f8e3b0d1238ac16c928514a639ec4fc8a7d0a7e3874549528987222832942d28911ce23944038bed16ca4a14397931aa5134a245b28bf327954a264328bf3250b28046a7853e9f5f436496d91708de7033c323875f007a4a2404081551eda4adc37983e11f862f5471d825d21411bce067803d251205540d185ab23021d7c32393330c6e18ec7d786c10406163c78486f3250a1d1447388e5100e2d949e593d526372f044fb52898c8e4ccc86c931b256e003c9448bc4a637191c999801726354cce27684f10c6d4c6e2de91d124a13db60d081a31ed9486e90d8352a5b71ba412b8687178a128c01f42a5854a0a8431c5289854e0aac31c518393de3a6e5248a050f7626f26bbca5313f2283c3dd89c6812709443528680807b033c323875f012617a42f2803d02ae2b2c576859117aa021424992da95db055c6bb8aca8127033c3238aed012630bc74d8083230648a274dc0cf0c8e024c16f875f15da4e5c86c4e399c76162a579c0631c71024e067864701261b7491986370b2210f498b40938ebe2bb4067864721b2067c1d2815501260e0c9cb926b0b220b0c170848500f60f8431b8b5d0d823a6c3798af3250b27e453b8a690b9a4eaa579c74715e64a2447388e50a0e1f1c2f992848de7191c37a860c81271d7c06786470126033c37990d8a5b7169412e817f03891b9e25086e715f14b6627584e7199d3fe612683509aef3fe46bb46f382aa1bca86cd25100ee2bbc31c46f3819e162c2c88e3b097e128c2d292b702fa0b8415486f296ab199486c874695db1d7c95a80cf0c8e00f45aa86dd0c6e10f4576807e9e632fcc4ff403d8bce17a42ee877f116e00f401f88bb10f23cc431e4b558ebe033c3238b5505be30bc008815520b20d341c0817f0b15472e08481bd03492d563af92b5019e191c5aa92b723963ebc1f083030b221b7c0a786390b4a0a8426684c50e0d4ade01e803f0c75472e2c4858b02aa49441f0803e96ab4ad48e586d31afe25740a78b549f5f1d7c5ea80cf0c8e18ec31b86df189a09740aa8fae951f10f4547528b802600441db52899476292448f895f13de3a9c8bd528793de0b1450251cba56a329c02e8013002200fc8e54e9b9d3627a28e5d1cb26212ba631c821903b64d6c8b8476f8b32461c55c859b0d5a09443b746af8e26494c57486af0e81494631d8c4d0c6d48ce27584e70c6d48a631c84ef0c7548862c88157068a3d7c3895103a51228b2840c4e708f1) (ReplayFast.packedGroup 6 0x16a408e875d04be41d414683ed0b5e1d742d6825f20ea047402685a9242e1c947848409225201f2392c5370a5e15c406a80d11786459c30643ed949e28c45368a651cc2109c53985d314f226844b5892b13ea2c8c549936311b2234c1f6888917da342482a85f50f0e31042a286230d8a070428987d084bf1d6c2d485af0b5a047412f8f0923e244a40a787250812104490b885500ce01f445a801b1166206c01788831176098c2a184271bd21c6c07488c1171217d476f86c523e51c960a7811d0eba01343ad85af0b5a1f3c17982d90a861d3c3928505167a019a392c3e9080a2bcc56e87248f9f0fa408e875d009a1d6c2d485af0b5a1c6c46188c91182232c5ca8b6515b22fa4440922f1d5223443e7850500ce10549cb82bf0e0e1a2443c8cf124f521e66358a6a8f9f0fa42028af315ba21e45dd88b484bf04743ae804d0eb616bc2d685a90f9e485c29b852f017a15c406a80d1178618342f08f9f117622c412f8542967b0afc3838753277a457a468ccf314de24bc5288a3314ea299c50684271bd22f7c7fb931d17591f3e2d4875d023a1d6c2d785ad0a6e14bc2b8811f024e1f3c59e871b11922b644618b6511a12b7616f801104a649b41a548d199e6099c7a947cf94de24bc4d28a51146629d45338c8d0e2e109c6f483a9118217d471f8be90d8a080c7fb831b15ba2832188c9f106c229ba12fc2c52461047608e85a904be47ac46891bf0f9e33ec3208fab0a4e0c423e7c11d04be179430585a90eb647ac46891bf07061b943ae92ef1ace165c8b58d7f1e5249941db91b1075e065419187cf216a0e1e5328a7913ba287c1c389f4a16b1c5c764c8c3119a2d943be805f264a386670c8a209acf359c8f54cfba3d6179454b858b1ace066c30490d891a31b942f285a90de6234456991b084bf04742d4825f0bba1b6c3208dfd0fb631cc86c425f84be1d6c602c75d18690c362d4808508824b648dc92be84bf047436d8dfd07061d743ad85a90de64aec56991b10882155c06e8f350e32230c4608b65153e1dfc7ff89f718de2832127ca6713ee428c4ef412982a639aa08ec25f0dca179408e812923d646fc305844311f218dc03b82ad0dfa066c1d786811cce093c10f412984be1b942f2811d0eba16b42d7822f128e098409491e684c31b942f282610946110c47c82a70dfa1a02130c5e51c99097e08e825f04c230142ee87130db61d5c6398639061a33ea602cc050b2a1d7408e8c3499f71d5c96c8cfb0bce436261ad255186933ee3ab83b125b20ab4221863c98e7020c97d4c0584be04742c48f431ace420a130c64104c1263e5288c9d14191826304800884c3097c08e875d0db61d6c6ee87050dfa00246b3859722d6164c1318c73131e32f41d892bf002a0df4130498f8106066c1d790e0854b325c50e425f84be19044c7425f8eb61b6c3ae85af0b5a047412f9171054a45ac1318c72854b16bc2d686db04be45c43ae875b131a047409484430c7a0a8410e82a5082a30142618706825330a400b85e721ee390431c84770b1e0f6c10e853102b247f4191857102da04a212fc75b0eba16b42d7898d023a097c8b5826318e6352c9cb935298e70a3460a8717125625ac4d08a3114e6299453c85cd0b1a236446e88891102328c2e085bf217206cc7644c159186232c5b28881204a1634754892f12de17042df90b9036613ec764425f8eb616b42d7898d023a1d7412f8d4b272e24a660a8c8c84bf097c4948c05001124a62d685af131a097c03e875d023a31cc494425f8eba1d6c08e8c350e2e230454f88c316ca16b42d7898d023a179c3ad86db0b5e1c143a9825f1f8218fc6ba820324dd18be85a936f1431097e00b83e10c5e163c159815900c2097a4c7c5ad0b5e26342ee91550812479a148ccfb144104764c7811c845f16b42d78088823b1d7408e86db0c8208bc37992bb1bba1d6c1c183ab0dfa00248b0916b0b26098c54791c90b920a4425384d11e6a082638b88c1153e230c5b28b950efe08247ffd27504cf4d5c64889f2841324bc4d2896f141a29445198a6713ee277c78d92e70bfa099c87a820907ea2aca3bfc733141a299c4fb92e711fd0a4631485c90e0619042c884f302ae0cec1a38d57191a41d43bf82910d163ffa8e4c6db045e04746ee83ab0de64aec04491c909ce18fc4cf821ea39308bc08e92911bb92a3e2f38a8f0025458632085890b162b2c657814f06760d1c8e485e90efe458443c88bb11621a2c89251c9995e02244ae84e7092647240339345052108be08e86410eba16b42d7898d045e45ac2ca85812586347c6a59353801e355c6468e0b1169347e1d48d1f00f94b0e36d85e725864e5c12482bf0dfa0acc004862f07cd08be2d785ad131a047432086db0eba1d6c117844326a6352c00780751aae25e464688b525a61a2c85188b0a6a71d6c03e82e102ae44a415492b795e6129a117c75b023a190436d875d25864e5c38286fd0012179c6d187130a6e0b0c05e92b70b0e0f8431f8203054e08bc1a78e6106aa1c5c9a98ffb118627dc4f78b65192d4ade2f383e70b1e18bc1a482b292430b7c490514d99423b7a181cde726fd047608e85b91e860c0c2d685af1aa24a8436d925122e23904893807d02ae45322dcc5dd0812485c95b871286071bcc9778f430605047608e86f325761b6c3ab83ab22e2)) (q (ReplayFast.packedGroup 6 0x22e02688b10d8e1c5c46489010116232c44088c117d2230c5cb8b65089223ec8a18c270d12433439a9149001e46cc7d08d571e2a0d9476e881b005e3104823936c8e6b355403e46c793e2413c50d44d78bae23840079389065a46cc7d08c8d00b6215440d802f084e1c6c1b588c3119223045c48b9715b22fa41758c410e1235b43118273038245321dbc71711822fa44648ad91202109c6f48ff71882115c2fa80a901d21c2426b927e84bf0e3c54642098d8e1d74104875b14f2097c08e83b72646287c2ae835b138606d46a18a7887a34ab47dd8cb8876f1b1c29d875d04121d6c08e8a7304be146c2ba804d0e6a45ac2c98cfb076e29947308a0b14f229b42e9896b125627d45918bf511b222243fd82c51a720bac7328bbb01460f4239ac11d0b12162c56593bf125a05542ae8557102e46bc8d146c78eba082439a8a1f023a1d6c5278a7314f229b42e98a31134225ac495825f0aea27d416388d122d64b849ce826311b2234c46e88df0a22144c684880f11021df485c84270ba62f7c31186c10d8e1b144d5875700e61e3c1c187f30f8a0af496648d18eba082439a875b14f204745278a7314da174c518825f0b1604d450f89f5058e26844b5892b25c24e7446988dd0a22144c4078881260642e411e823f18f62a2427c85be8e6b08243ae811d0eb601345278a6d1462097c39a859722d6164c67d8a0b14e629e42e989a1125627d45918bf5058a34e446c87c701461fec4038d090a2234dc87a81e711a229948b18afd1176459a468c42716422eb43628a8c8e6b0ca4104875d023a1d6c0268a4f14e629e453685d3146226844b5825f0b12162c5658485029e0554468872514ca39844fa83ed152641d496388d911b613443708ce9100e342445091a3037e2f7c3348a0b0d8e090487a8f16841308242ca873504be047459e93230aba359e9969022967b1d7410487350b2645ac12f811d009a2cf46a983b7a2c6485c45d83b70bc210241434b3d84be08248b585950e6a33ec59e8a7499f70e9c67d4b3d8e3a232456c811d0eba2cf45b0c38308e92cf6506811d14de174c6fe87cf8d8234444ef47bb8dea37f239ac2090b2a1cd408e932d14de24bc4d28a51146629d44fb8a210ba61c6c21388c31192233456c877d17c2188c36387ce8e6b082459e875d0b2a164c8b5825f023a01345b08383074e1cd438d91630812230c46087d116ca2a7c3dd906d1177055c57691d30b22137c3838279050607123ddca51141a27dc45d87bb18de0b840ab89c501ba01e25b0c11d0eba013412f92b519f61cd438d91630812230c5b287d116c12cf6104859522d6165c59e8383074e04743ae804d04be1cd48b182870c2a1784238827b038a178c20d47358e6a1c6a59ec11d0eba013412f92b5167933ee17982d92346416437186e102aa150a59ecb3d0e351cd639a8cfb1aa71c6c88c88c299f733cc4608a9f118629bc49789a514a228cc53a8a0d13ee299c36290f5084e0b149a38e3e967b230c5b287570d821cd414392170bc22d8239ac8c915b2230c5b2873510f2483c5268a2f1642298a39aca6f14a228cc5f08a748413097c08e85890b1624b439a8209277e155c2ae80b5033233e440b91af19d2468c10a8fc91e8508261048b3d04be1d6c2c5813512c20e0c38d88c316ca20449928c6b852227da60aca0d13ee28841c28b679f620a4259ec75d0eb6047402682091162450c570c71b11862d942c64209823a1d74026825f0b1616240a7820911a33d0c959935f17861f462f181fb0c1d082612f85890e6a162c0aa8caf029e2b2c08e875d009a1d6c10485371b4202f47af85e31f42323402d923084131d743ad825f0b121cd42c58155195e053c565811d11a2468c3e88383130e1344249806704c633cc1044987802239fa468c6e1245e00446ab8c8d112648fc45a47d184be1d5a39ac25f0b1202144318081042a0fb637183a90ead097e2d6825f0b2614148b5875b0eba04742d485af009a1f4483a8a31149e29cc53c8a6d0dc60afc1f684270ba61c1c50f835b0ea61a2413f87350566354c46c47d1823a1d7402685ad04be164c282916b04c6165c3ad87d1051a1b8c15f83ed0e0e2f0c60a87168fa316bc2d685a9272e0cb48d9800f271200446468427116a206c01788550e2e23044658b890bea220476f86c50d8e42e43ca43ed8b5a1b8c1d48e2c84bf097c3ad85af0b5a16a408e875d009a1f4483a8a79143e0a341f6872523e2102420881350a0a2b843448bc3029a22e47e4921e8fa304743ae804d04be1d6c2d487d111624c9c8f88409082214cc2b8810f0b5e16b42d488d1065a46cc0079389002245246468de9084e22d440d802f10aa0d6c38b85d311862324460838915b22fa42fa862318821b1436389870a261f22468c5ad0a0a16a45708689051a220c4684ae18dc61c1c15f8067029a3e7c9c9807c91a329bc49789a514a228cc53a8a2113ee109c2e9871b1186232446088cd15b217d43be87cf0c4522c629b852f08ee15c406a80d11b4217842f18871209e22c23e8c25f0eb616a42d785ad023a1f441469397001e00448a48c8d1aae1c5c45a835b16cd22ce38b8ae119e11f4699687d09107309c38b47d199e629bc49789a514a228cc53a8a67144227dc2138717118623044668e3f0bea1df43e7c6c52059097e3ad85af0b5a) (ReplayFast.packedGroup 6 0x6e42b3846882b3085c02a85930b2e020404280290eba022c0b78dc3094e0f946d0875d011605bc371808500aa164c0408029042e370c253859702b238b4720875b164d086638c88c311822d9454f805f0b1a263a10bc02907d9082638c88c316ca1dfa02bc9f514f239847c68a0a80ab00a44a5808a8053015c3ad8055002a16b42d7800f002e347c014808b081e30120b7c649009902d64fa8a1f154a299202bc5ad0b5e0154007808b0052102c8f8814d00ce0afc05a80b9026a015c3ae875b081e3c2437190bb267214e4237868907fe05bc4fa8a1f14f2282c1c28c8282df1c64127880b118500a63ae808b00aa00a432785ad0b5e003c3718017002a1d6c10b859722d6347c5e182bf0e0e13d40b78208842f022c3278017002a015c29b80d308ee2f0c253861500ca07f2104c9f5143e3f7c53c40b3843a3062014c5ad0b5e01540078029002a005c68f85a90eb6022c3ae8f15116a33d416e8327235100a62d680550b5e003c02b875d0b52022c02a82090b5a16bc007875b0a6e02f405780b300524a5467a4057802e1d6c0ab912905c20ea495b834c80534d6c01487191186232c5b28b8f25524d3c72b8f7480ab16bc2d6875b01161d7402a83e9081e4b5c04580550802103c3ae875b0b521b8c03e80570b2e45ac2c1852d057e091c10b82b3198a086445ad03d100a230c38c8a1f149e257450542b38752495a10bc3ad042e0aca02bc05523e204d4045840100fa103c3ae875b0b52015c72488b5167a2b7460aca1f14f2398490f4b3d875a085c16d831c95bb2b8460a48b5a3e23efc371808b0b5e16b43ad8add029e4ef41c082bf10eb11bc299405780aa47c4045840100fa3c242b38057267108662b38e4308d1015e04585670dc616bc2d685a90eb61d741d48add029e094c9de8381198a415c00482bf042e1c1c1918473225501562d785ad0eb6022c3ae80551a964e5c6468011116a00fc8b480571aae193c23e84f502df1c6c76888ca80af00447d085cd0d16428c43a40558b5a022c02b864f1f3e3ddc30883b3050e159c8b585371f7e163c02a84a680af022c02b858102de1d743ad8219164f49544fa8a1f14ca3984552ca6d09af445c4ee4469864604b20b7c4d702dd086602b916b057e16042c186e30eb6022c3ae83a90492256c616834f05661c441618b2707ce0d540168203009a107438384690a6a02f4552821913ea29e47308964954b27bc8728a66843338fc5358a6f0d1608624aecc9d138514c69439308843335b4537416f91a2306410c807c80af16b42d4875b01161d742978aa50a6214dc2b380bd1d0205bc2c784a707c2257492a89f5143e29e4730805692bb163c2428537017a022c29785670dc61d743ad83a90552309c5d582c304660a9c969895d1cc24e524aec7191186232c5cb8797171e4c249a792a90d1619a242fc85f13dd251e2d785ad0bda0044376894688cb16bc2d685e50dca4c44117895d08ca2cf24c7c98f14413d4e5338baf14dd3c5e1889371001d3c562b392da8f0b020c2508dc2823b35d408e8f750f0a4d3a74dce9b0053287c5058a4f0052270a74dc71711962e3c7ba904f02392d9e5b389f69cff19142ee82869c5b139c1f08e6a92974a944a54d558c26079c5a64755811615642b380150ea934e62ee8712984f2f146134ce98052282a651c797206930b62c1916b24ae347a613c52f0a6e159c7df9284967b135c6164b2789ae234254ec71b11862d943979214951b12cc2df499994424b7c4fb491d94ea173453348d188660f9a1ffc3ad07fd217e50292391d35202e5b2862e8e4b012423e453180c6102c55244d78bce17a403e420981a2159c298411d93d626bc94b89e28117082436a811d0116135c39187250bbe1a7c7a384c70d02183c383829f10c11c963ae87250eb629e426b8a1f14ca27d497088d90ff624fc4ee47f5a6e241d23f3c2350b12162c24d81491afe217a392c72509ae4cb239ac69f274e183a392c75d04121d6c08e871711862e5c26b8a21009a1b5439287e714cd1c963ad927289af04743ae820901161b5418884579f221d5a1b2c5df050d0c4637584a115f24c5a045c75d041216b436a811d009a022c6a586f90eb629e439a85a90b5e01345368a31149e109c50f844913ea0c441f48a1f14da28c4026836508ae236c97044579592240422b84f50e0e0a7c54e85df0d010d96344869f24ee29945648cf086230b1c5188a4f084e26844b5892b11f61c9453285cb10b20d94344831124ee2b2465143118d1235fc93b815f159217ec0fa936c822729bc50d87f5140d022e04583e9041216b436a811d0eba013439a875b0b5211242d784d711a20c449968112876f1c6c4618b651015044e49789a512de28cc5288c8d144227dc1db84271bd20a3438d8357058e2c4c4648389013a240422b845b09f2044c3e443118aea248c4b18999145a292c4f88a6f14360c4419688b10e361a2446188c111962e246f390cd172e20445f4888100fa317c7fb8edd013609cc62e87bf164e2aba468c1e5123a1a2445887171186309c5ca8cf114cd22c64418a6e89af16bc2d685a90bae4e5c26b408b841216b436a811d0eba013439a875b0b5211242d788fb09ae022a39ac59722d6164c2c08d7f0a0a1b1e34182790e0d022e22488fb0e2e022c5199389184e1a241b2d0cd0e69)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d402f875b0daa45ac2cb8d7f021a3ca41db9074821b140425086c680bf1b543ad875d06224dc402f40b580522a5c02b80550daa1f9c7d0875b191a1d7483a858b026a1c6c4618811016a45243b18bda816b00a454b875d00ae015436a87e7011605bc02fd17108ad015e04580290d461d6c04085d700ae165c8b58d7f00be092c15f90cd0bbe497a03cd38f143d015e01485d7010201542c587cd011601e402b85590a6501e602a858b026a00a411a86d51e3e175c040808b0eb61d7450f8a7914160e1408681fa80af022c03c875d0eb601542c58029046a1b5478f816f0132175c20783e901021f3409a86a3021a14cc38c8057118623040a68b95153e01f442f90cd0d1233c40894099810202148f585e521b101e601485d70102015410a40579afe019c15f846e80ab00a402a805700b745ac2c08e8680ab022c02a8401081e0fa43ae875b0b5e16b42d4816f00521b546a58fa122e2003c646801123660cb46ab805b103600bc42a871b0b9622cc59b88c317121a5434b81ed0606213202fcd7f1261015e3ad805706fa022c02a8401081e16bc2d480290eba017c08681bb0132287c527811d00f222e423290cd0d1202d208ec08b080204343ae89c30d461b546bf8067219a11bc971807d0a661c4405e80af07fe33a204cc5af011600a402a8401021a06ec3ad805706fa017c20785a90eba047403c846500fa17b47e68098823b1d742d4808b005216bc02a8401021a1d6c02b837d081e0fa435186d51afe019c866846f04964b8c03e85330516172438880bd015e079c1ff8b3726b5043685d8e8f25ea01f202fc6a30e020afc866806700fa3a3c0dd807880af022c02a8401081e0fa42d785ad0b521d740b780290daa1d6c37c85d711c23c5c99d86b30a8645c464691b3065a206c01788550e3a016c1b588c1119622cc58988ff17d2220434a869719323e040f68c5d155e328421487ea80ab16bc2d6875d00521b543ad805500ae45ac4a386a90b0242b474389291a95015e02a875d0b5e16b402b8d4b1f42413c8a440578eb601541be85af011600a4351805700be35fc03390cd04964b8c14585df040102661be87171186232c5b28b97171e047405e81810b0e4c34344862f1f7101e60a68fa680bf00a402f80550b521d7429b80bd08ee034c251807d1f9a3a6a02fd2a50115015e38082bf219a0794033807d01a614da02ac5af0b5a1d74045816f00521d6c37c85d711c23c5c9cb9169007e1c6c23e847f119613d42b3888118ca3cea014c08b00aa103c3ad875d00ae086402b808b00aa103c3ae875b0052017c217875680bf015402f85270b2e015c993808b0816100420780290eba05bc3ad875724d606e404c83ad253632f4233847325a213cc593858522e64afc189807881333da46c5824680bf015402b875b01161d74014858b026a02644b08383021a017c0fd412d85821c1a02fc40f00be1c6a086cb6714f10266045805500ae4c9c89d405781160154200840f00521d6c3ae805704b61b8c370859115da05544c34057811601542058401081e0fa43ae875b005205bc8d180570b2e45ac2968267021a091c159875707060ea40ac91a3011602648b885e9277504368d1875b011604b41d48cf9209a47f408682e11ba622ea096d1a3256a37f408640578052468c0458055081e0fa43ae875b02de16242c58acb10c622fc0aa814f209a47f402b8fbf025a0e0c0acd20d19e61c6446188c111962e5454f8b8f2306435497c8bbb166e27cc95482e9228d04b69af92b3049a0b7c045834b05120a0c43a4057848e02f490e80570e32230c5ca8b97248614c202ac12d02b200a43ae808b02de01542cb916b0b2608245e187d1050e18542f0828126d60f4437085010e0d0f460948cbc841304b4014875b0eba0f4409682090eba1d6c217c38300be1c6c20dc9f5143e29e44e192e11da63f3a02fc8c3119a2d943be805f0b1a3862104c0550b2645ac2cb812d00521d74045816f04122f0c3e882871e2a17849b543d184321d5a104c12d0eba1d6c10482198db62c9a104c08b00aa164c2cb812d02b200a43ae816f0eb608246398b26842f38b42c842098116159c65e82171e2a370a0fdcb2307a2270a096c029025a1d74045816f22c6252c49c8615176e45ac2c9827b050a07ec38885e119f622ec1a58383083504b60ac80290eba022c0b7875b025a01542cb916b19f60acc10c82090dc2472c25342098eba022c0b7802900aa45ac67d8219025a05643ad8267041108663ad808b0eaa0862104d16b02de129c280804908fa10dc217803f05be093410489f514ca29e47308b23141629b446289dc84131c644618b6504120d547ff8b61069514e612e8980825b00a43ae808b02de159c10c812d02aa099c2c88e2d0df611e210ccaed02ae085c2c8412d8052022c3ae816f02b2159c10c916b19f6165c3ad812c84cf0eac3ab412d8ace06e4253850108f2107421b8267209a0c8c05e810d0259099e67980570e36230c5b28b970a62099c4fb8a6f25ce277c5868a0c894f004c4c342198b12162c5658155195e085c00884a7007e45a42818e46842f140484041598eba1d6c014808b02de021404086e300aa165c8b582171e3e056400b8dab1cd604d43e68247056608645e18e7f0c2a079c7dc8d652649086610c8c148567022c2ac9244848f) (q (ReplayFast.packedGroup 6 0x2ac2117c71711862d0c5bc90bf18ba09d41388cb4843321e453742158dc61d5a0ffc9ff0e3623045f48a9f11922b64461898b122607fc42682cf05a2432c5968ce105ea188a0ffc9ff165e255a01cc0290eb614ec0408085003a442437986f1075a0ab40b6803903fe074438d8a41143e29cc5328a791416398428385cd1ce507fe88482ad010a179404c8c1904c1074646188c116ca163448e81d080af290c50989ff06b61c6c1668057118617946d741c783b207fa0ddc35907820994197416d802e179c31f83e11b8500e62ee918a803b00a42d685af003a00e457480ce807f190c2ee9250807316bc2d6801d272e16a48d98d4b02da00a49bb832d0022003c01f80390e36230c46088cb16862fa44408cdb1a4216fc1f4938909ea013423e416d803a352c01485ad0b5e4ddc0089397001e00fc03a88f90eb6323459586db271208bc2ee8d5707ee4b5208ec507197e316438d8c3f118623044658b8916862d945f488811bce336c3998f810b7e032c259836d1d5502ce01987c8803b1d7401485a901661d6c00e85d7039e02d401485a9016600742eb81cf0e2e00a42d4828d003a175c05981cf0eb615d40e382f3042a036c08e88c31182232c466816d16ca2fa4440877d006e10742158f2701ba2cf475481bb16ea0bcc14689f7203a3c943e4411d8e2e32fc4c1894d11862304465816d16862fa4440842b19aa3c9c85c811c842b00a42d4801d0bae073c014801d0bae08065098d951485071e32b81c7016a0a3410480db02de00dc21584290e2e230c46088cb16862d9454f888116f23aa410040db98aa036a104c94d1306286c38d88c3119605b45a188810856109c66d90b90b7e1dcc54693d6838f28dc5218a1313fe0d6c98a871b059a4a3446188c1119a2d944088a9f17d21df41b1833106663a240e38f71162108064a981fb96ea28320ddc5070e2e23045f4809b1f0201f401383e911f504767c087c8816700a42d4801d0dda175c2d685e50eb604745278a41143e29e42838b7511a606ec059821d04c218e208ec01d03f610743ad85d70b5205bc08e41fb8bca1bb42d685a91b9639a4130411d8eb6179437685d70b5a16a40148a4314260d6c38d8d6d11821a2454f92e30d0204748a582a71832110a0ddcbe9153e293c505853f070a107447c82031d1104762f286ed11f23f0410189ff262a3a2200ec75d0039015646188c116ca036c02a8a1d261627ca02ac5d3264a266200ec5a9003a00a4146875b00aa29cc5368a4114f2174c4fa8a6d149e26844958bf511b223745f68f211102047476240558eb616a402a816994a2017e62c89ea80ab1c6c014801d0eb6017c2838055089a0a3446188c111962d0c5f488811d8a3c9c8048ea919b616fc2e08a8d09aa13f40c38a98823b0b2c1648ea480bf244c4c58955147e492c51e89e914860dac38d8d6d118623044668b890d261a445cb8be90efa379c3b8879118ba1ea43f9805f0f4214fc16582c908522aba02fc70d0a26328417582ed03d203340da912280ab007401485a90eb601540e7805f016b315499f405f8aea00a42d4801d0eb601540e7805f0a0e1c5c46188c116ca2fa48128c4101b5017e489898b146e28fc51e8a13144a290c1ad8de9084e1c5c46188c117122d944088be90bea379c39893190cba1a4c386833520323b7a02ac75b003a16a4146805500be24ac4b58a4f14da28c453c8d2110ca2fb45b2887f0169017e3ad85a9051a017c48b8959144e294438b88c311962d9444080b58e6617041b681ad02d1017e02a80290eb616a400e871b0a0e230c46088cb16862d945f488811c023b1497e8cdb0e5e16fc66a8a8d1de21a4c9c34055875200a43ad85a9003a2904489898b146e28fc9258a3d144a290c6f484270e2e037446188c9118248fc56c8a9f17d217d451d862326323fdc362805f00aa27fa00ec0290b521b8c2d785ad003a17c432085dd185e494431c875b083a080c10e81bb115604740ac8d7503f605b438d8a4f13ea2f1c05a41fb948227a44ff93150e362a8478d41bb8b5a16a42d7801d0c82177492892a1185e3b6a0b7c71b02db230c4608b6517d23b1499f410d946229e473083f7150a29ca02bca41147e28ec44f8a42803b16b42d48029003a05bc61788ab002e047402b821d075a0b748f14057821a1b8c6ba816d00ae29944f78f990eb6299a02bc1bb03f629cc4f9805713b507ee2e680b48377293c8c789ea816b141c05a884d16a2282a0b6cd75021a287c50e8a15143217348bc4159943e491c6938a14823b005c014815705c21d6c492401d805216a42d785ad131a00743ad8c348227284472d85cd19ad04365208a13147627a44e8805786ae3c3a00ec3a90eb6007416c821d1b46179c8f1401d821a0c8c02b8b5b003a439c3458a9d1e69015e614856d225606e40b6817502ee469402b834c821b290451f8a3b13d2290c3458c0681ff141c4038bed0f8e0be476285c9182502d61c288590e1e10744068c0d0c79022e7d485c080bf144c386825f2155015e05b8e4280ab0b643898f9f1c560c72014c0b522d600a436a85971afe3ca4856805700aa1d74045816f0eb6017c086807b022604742ac80ff0aa1044e3ab8383032a0ebc7038113083504763ab8383032a0ebc7038113265a2e2a089c56701a211a2086c0290eba022c0b7805500ae) (ReplayFast.packedGroup 6 0x99a00dc05500720074014875b02de00bc55486eb09422be454a859117aa053c0ab8067003607e62f5822282df0bcc1d39039194e150a017c055003a00bc250860b0b221c440ab8b7c805f07e41d5875b003a00e402a816f21160eac646802908d61c6c4618b4319b60fa41c188cd0efa43044608a9f0a0e30fc007801100262154017881b009a31441388fd9267507e600e8d6f00a9070637581c083a3055473a81d100f619e45e241d18ede1aba0e0c4a1152a494c39d81bb84a21a0a0b7d1eb0dca17941d5808909421b9c471917c82db493c53a411d82de317207fcaaf0ed631743e1823906ba050419a40558eb600e400e802900aa03fc0e7811d1416468c16c86e120ea055471c8214823b00a407f805514821d6c5368a730ba629e44fa8bf5058a3c8446c40ff803a1d6c84183830c2e00a402a8a4f148229e401c811d10fa42e440f880514e6141c4d0896b125627d45fa88d911a6216c3fd880f240a3d8407f8a1f02da0ebc91e9075047a08fc11c84d11e9d05b61638a0b25be373c1c285cd0bb607e207fc02900aa29043ad8a7913ea2fd446c8a4f003a1b6c8d1875714160e0c16280fe823b29e45b28bf513e901563ad816d016a1c5c0dd850702da04743ad8054823b05b43ad80b502da4cb40dd875b02da047401c801d0db607043ab8383075e323438d88c3102207442ee9201026a31aa0e8c01d0db61d5c1c18a75123a299c510896f125e2694283871b22f2230c46488c1119a0b4c5a1877d1d22336c86083f123da31743cd89de8383141c38b88c316ca192432090252582299a0ddc75b038205b608e82f300521d6c01c801d23461b842a181699c2a055400c8e6a823b00a43ad857502da05a405a81bb01b604740e841bb94264c540dd41d19486288453a824d141905a63ad81d102d108560aa83ab069907463ad81d103ff283462c89e283a31d6c0b6804d03a208540ff811d8e36232c4408ea911862d0c5bc811c83ff29d453782190e3623045f489a503ee230c5a1801d03fe0e0c66a871b11862d0c466877d218223045f482270a0e432c4648ad927422a243d285d30e36230c5a18b7911822fa42839179190e0b3c1628b2d240d086601c801d0052323470a815507560b7c2f18353069a162c0ea817f15f9085610a8a0d1412382c5024215843233cc38d88c117d207dc10a871b11862d0c5bc88cb110223045f488c915b22d942838b192196336c61f822f14c63a4439c83f71b2d091e8608270845f2d945a19007274232443998c87222a0b3c4ca836d1e9d085638d88c117d207dc4618b4316f223343be88c915b22e5410c8cf30a0e0ca400e89a514ea299c11390cb190a4e845448795048e08bc10a86e10eae0e0c86083c106ea09ac3478cb4842b33cc01c801d191a0eac3e7875683ff1b843ab41d1805228f49258029147e27fc38d88c915b24e840ff416d80521d6c00e857502da02d436d8757070606ec10a871b1186074432085dd0c3508565108a0d059a1c6c46081d1153e303c130416d8eb605a43ad82650e2e05b4461821526a909c65b28b430a0e3a4439c83f10ee21e343d48b7b05f62b1c07380ca842b1c5c4608a9f1186099400e86db0eae0e0c10a86410bba098430d8203141a3c6c4fb42158e2e230c5a18b79119a1df4465888111822a7c5b2801d0db61d5c1d58383007215d41388cdb222a32443998cd521721cbc62c8a05193e26541b6869109a2014c3b8878d12ea212c3d4848f042a09dc38585d90bb6419c81d4277919a1df44618797190e19ac065828f1f0d085610a829505a24b3c1e342718a0e299c5a28c8d07ee28cc8b791750bd2087a132c01d0db61d5c1c1802913fe1c6c46188c116ca2a7c13286db005209841018f1b13d109960148a3f1486324451d425f84f60972126c5d3220d089e2158ec4842b19648bc41f7806e00cc839895882df3294557416d806e00cc8cf8958804f0fdc013409994620fdc53240398eba007410a83ad00721d6c53c801d042a0ea450f8b7511a6203c46c880706b60e0c50582cd066604d40b68099177d05b61d48a1f055a0ac404080851cd605b45df4057802e05ba01cc71711862d9400e824d0eb6015c01c80b503ee2dd43768dfd01323c7c7dc41f7919622044618b65003a1bb46fe80990e46288446a82a3010202148668e530e0e097c7d284f5183e171c07b93b8838300a410040998bca026437e926480af1c6c126801d00ae1c8c37180390eb602d46fe82a31e3e07044618b6516ea3ee20e0c8cb1102230c5b28a210e5e1a2438384f50b7d06ee489898b1486284c51f89ff06b61c6c16688c311824a346b68811153e1a4434983331baa0bea02bc029003a00e4126875b016a1b8c6fe82ad07063c7c042808102da362c7358b33026a107421c826100ae099438b88c3119223044668b651022240454f877d0b1a40944b78a0d14ce0a4448e83f7059a06ec66b884d08b641ac0e0822703ed09965108a1d14224ca450c42618bba417a12fc0811eda01f2104caa313b505be218915a80730074014853b007205bc1f681ce82df00e4014875b003a093410086e31e3e036c0b78d950a760a34104416f8a0e14ec14689a5125e288450682cd070a1c6c4608a9f17d2373c17d90cb041e039c596816e84b73e6c0dd424d803a0fb210ccc550431091e64286ab04ee))) (q (q (ReplayFast.packedGroup 6 0x79c178403d8ff6216c5228c3d058e288c01e911314bd09ae61082bb018a2ac2133c421084a2a2a132c509198d096e2368c28848f2abc1b48c5c845f403c2ec8698844741141648699042b176c42641f98ee620dc2838f270a7e1f24002842c83a31c441f341cf8b6e006c2de41c58a12141c52340bf859602fa0b7c70910d105a62848a5e82a707cc4458b4901860324849414d9caa2fe4992414186d60e445fa90e311be1fec403877d05d643ec8544133900e438a086c74f0ea20692060c5d910990226522936914d1015e04c8a4080ab1bb478f40398d221a4c3c6402f83ce225200dc75d003500a63fd8d36803b0f84221401b803600743ad80c10072015402b802920ea00bc599819f1add00a601490390dd612845b88a970f0a05345ea85a502664512017c0c100aa00e400e9075042a00e402a9075005e03043ad8a7900ae287c00d801d14161b543f38d6f132e2dd422288df01b61df46a489c2805f030402a802914821d6c53c8057143e006c01c801d0aea47ac37285e5088210e41c18089005e060c0cf8a0b16ea0d6c3f38551059a23644698bd50ae6216c403880f1fd2043c199833102be08cc340869f0dfa026431c85250406027c78d81411d86032a060c0550eb629e402b8a1f003600740608db11bfa0e0c0868b3304462dd407d88df1fca270a086c01b00ae030402a8a73005229043ad8a79086a11045188a6d22ca07e453240c180aa29cc02b801b0072007483a80c11bfa1b040868a0b02062ccc2a881cf14da1c8c3dd816914ca074421884631cd6476c30a8153268a42620b4c0290eb601545208a7900ae287c5ba88dd1102236c450835b030626844b5801b003a45945788af5146208f424280db0b1216444e18bd5029206d403385c70956134c701410d803600e402a90750eb629e402b8a1f021a2ccc07c89c30a322dd2086c05500ae287c166801d0eb629e45ba835b070a234c4078333026a085a02bc01d00ae468c370801d0072015c3ad816f02d1015e02a80390eb6015c0868f470fe9043602b875b0036096c0b440578eb6015400d803900ae1fd437584a116e240e457c814f02ae0d1c12388b880af0154532802914821d6c53c801b003a39840b48083045e04345368a871462015c8ad80150389043600e8039003601540148a410eb629940b4822f0106336454781c5002a456c086422f94ca10d4086416980aa00e400e802902d241d205ac1551cd5015600d801d00aa1d6c1178db11bfa099405a81f916663964187871284331ad438341f9803a36c46fe81f904ce1c8c04180390052139c2708dc30b1216445ea814d178604b205ac22f003a006c02a8db11bfa09943ad81f904ce1c8c0148cd904322ccc8ab80fb09be1c9405a42199b6237f40fc82670106139c10c426781061104186849322ad099600e801b00aa088c117c055003a08bc37091a2845f01541178f47003608bc3ad805504b7096c3708dfc84b700749109217093a0712126c5dd0c8218da117c055003608bc37584a116e240e457c814f02ae0d1c03f82479afe2ab2117c0550dc2006c117875b1bfa0e0c38d88c316ca11d47ff877e845f00a400d875b003a336402a8083007211043778a8f133e071601c801d005201fc5658bd504ba2ae40e242239b623da46fe421999ea370a10ac3af1add02d60148573264501563ad801b003a00e405a80551ade4dc48df8215033e2ccc22280db1acd085602a801d0072006c05a875b005247ac37285e5005e067c0ca819b1eb215442c8858b0ae6126c2d2817d1849036e07c90bc80ab007401c801b016a01540608dfd039e1c8c37a821502062ccc2a880db03a210c42318e6b23b618540a993450639036e00d801d007202d410a8103166610740608dfd039e1d6c360805501b508563ad81cf00aa1c64461932b1f7107463fc8bd10c19036e06d8cf30ec9073e00d801d007202d484180c1833e066c10b8b32816b003c9454055803600e400e802915da1d6c0b4928a803700a402a801b016a073c37280c100aa006c00e8029016a073c8f591bf07061b942f28a1f007200bc50582cd0eb629e46d781d1100a3042100cb43172e4ebc28f40b58036015400e875b016a40e40fcc4a10dd600a43c28a970b222f540a68d7f2289030625085e515ee238c72689770c7102d602a80c100521d6c00d801d016a08040fc87230e36230c5a18cdb07d23f620fcc055003603042ef80390dca190439a40c1803a00e402a80c10eb6006c6b791bf24b20ebc646800f267903062ba80290072006c3ad81f9016a030406d41fb859a4e92060c201042a141c38d88c3118223345a18b6510222a7c5f4877d16f207ec0fb822721960b341c28dcf0182430417d8211041e2a2407387c104b63d3a10ac90d129a260c51089fb2292286438d8183118623044658c4f16ca2fa444083f90e72089c6288215071a2a2464c8ab083f31d6c00d8055007200748f586e50bca0e0c8df81d10c72080c0fc42158a0e24344a68983144227ec50c871b118623044668c3f16862a7c3be824719b507e66ba871b118623045b28a9f20d60be461841d18bca1b9432486fd08861a0447c81c183b6087a017d1eb0dca17941d780888037015401c801d0052006c01787f50dd6128457c8a950b222f540a7815700ce07e445c402f838241d463c83ab03a2) (ReplayFast.packedGroup 6 0x227c4f149539d06153a4a5c1b51389042663e8108928f03542b4812a92773be47e6807a92730b845ee47778a0e2452170c2df05c109c63a0861506aa09c22eac7110eed0fce6af88d90192030c42d87c707e617547b9493781f60c7c61491dc926303542cb8532925303ec15d4925858a172c77a4921841a402a47dc7f1224504ce0998f1a91c741e417848e18af615e40b183cf154d096e07d831f05b22a040dc825b17ed06e618b8131025e181406a81b8918b0dac4bd47eb86d60b1469d40f78c963cfc3f580f717211c3e3879261087e1aba305c019087e08ba2b9c64b0872182c5d3439f863e158c7758a81088223140d185730e220e7a462c969118915ce2b18a8108823bac0d1839f15de0b6c16e857291ab4364914933306263e8a462d1d10a9a37aa45fc1a321b122f61f48b309177192c091c1230fd522e68b5852f0a6647c42058b9c916b15943b148ab8d5218f244fc39113f121e64d7832513d504a64fc836d1525035e09485912382035a043c56301f2021a3f5c7eb174d04a600b8083025121d621f8e4090e30d44154825c90d3271c97b8bb1189500364e28a43146627dc4ef800d14cd217e4e28c4b14851bae37586ed001d215602589cc9097109c6818c409093292c8c98a4c906f294c2878a5e9013202456c8b73100a2e542e5820d192607cc8058451166120be49f8b9b1fa11fd63fa85cd00e2287240dc38b142d202e4ed89cf246a274a05dc0bb00f50bee17d8a0e8feb3d6c4f740fd94460b1c4fc403b81fa00ea0b4c16914891fce4f18a051276272a3f5c55f0c9610e454884f10d5d0ece32783b28fcf276c34589d6848f00ac488824705e11f3e867857a8f9b433c2bc471f8bba1c7a3e4c46124111eee8c081ce8f3713c40e7478b8bbe1a7c76347859f660aa40f082e185c201ea3bfca690edf177c7e58bdd1db60b84204807a8ecb16e476d47638ca61caa36cd2290c763afc9508da68c5b006400a93450c5a183a36bc6d70db2003a3aac4311501132e04184ca8ea327e466989e28e9f0b144fb47359d322fca398c4c90a691c961d1910e8e4703540bf85328e1f110499990428e030d441a5819b0771134e85c85bf027e134c42446f9818e06d484385248de70eac1d4800e8b6716cc00746f18b2e033a069c0d300f51b9e1628d12846b08d4565807a8dc729c450789e11ba2288a2b7c56f0e5d1b1e12c92ea8d6b405c39746b38baa3b9a357c55308d2153a318c631001d19b62ee864526664942260c5e5098245043364573a3a218fc03e807680ff155c2a884390ae501f60d18cfe80f701ec03f807d001d19b63368636829305242c746a98dbe1b740074699886e39a232ec5e5205d18be2f28dfa8c4306d46a2460b8d8238ca2f9c8c11676230c4148e5c8bb31b6c7ac45d7891a15e22e3cb4f1ca916f62848e648b6f13240bf85a28b5f07b4001802b05d605ac7c445ad98f63d541e685228b53205446940db8346036a2d2c70916ca20a439785938cbe15e22c3c033006a447c4a445858e8a0a743a4456d8fda23743994543875e003a265c085077112ce265852e894f14bc29984cb173901d62f0871280272cec40a90d680231a44397400f802600440078cf900ea12cc8de8543117a129c2b6457f951a147a2b6c2d720ea12cc5c291bc8a870b5c83a84b31a3a46f2298c70b05920b2c3b589ab0f321b3c31045198d4e177c7eb44b38eb63234259836b1f4112ce16b8c5720e9129e1c1838b10e2404c18e449d8e8e3b2c87c44939d9e3a2a16bc75d237a0b5c845875f191a2fcc3ae91bd05ae422c4bc90fd1f41123e2848d0517e511f63238dca85af1d748de82d71e7606d467c80751f420bcc0098011001e1d7c646807110e2404c18e83830e923b2c8e742d7863e1d740098011001e4edc16c82d688ef0184128915c8183144406044738a6a13246b943ff87fe2942236d06b14420b34506446b81f203dc6a8803a88d315340d0925087fb3acc3a2422f8bba41ec75e42239e7e3d6407c91b68143122c3628664800b2d945a185090e661cbc28f827502d612dc62e877100a61ea441788a708d2001406582e7044608bc4264005800a02842f983fc88d32d0c284851f096e20a41fb83eb0d32088c06580a1013e213432f857e84472d0c28f84b71ec2088c5574467813e4082232d0532121115e1b6801b06c510be03085a2847b08f41984425a26e1cca0fbcf6b0a763b1466d81f71de20e440fc4421926e21921ffc3ff1389106e0da8d4087ff283453e832597e6239c4038bed06490fb62f383ec864b384c19243ed87b6423a1e8c9c5141a44d453e43c79af62fca1dbcbf314010cbe73d801b038b0cbc0e28a3686fb3d146319282854b28641528a2086eb39f4506436d9cc629f21b1ca5514ba1a2c52c435d94660fdc53343598722280a197c1c51be90cb668a89b8807f093436e803e82371e2c08d4191a0b233041a6417782ee06440dc431197e60e447d788e6861b0acc8a94277a30e09dc1a6430385520ee217dc9e313623f444fd42f585be3fe215dc55b20562c12159c08303420ac65e89042815f14d406b80af002e2c148588552852b0b145348a7d0ff60dac14a82ea855b29a414a885b14d229142268089055a222458542ad8e12147a14ac1f313c10a465078a71041a447a147c1d31d7d09de170892084e3)) (q (ReplayFast.packedGroup 6 0x1c641b688c311962d945c784370aae0a6c2c682d9186d168655380a8886f037407d8ef313790a6e10e829b1f810c06396830081531a2454e86490152021436e85010e0e10dc3968e610e36230c5b2883b06da0b0413c82831302163221bc0a9153a140421b864912862a644de80491b7a12042b28aa081532a74324872d015210cc72083018d821b6c1b683010e8902a654e8649015216843548c7f001d168639685a10ef22b847304779a6b2016a2d0c649199a14461d2862e88af2e141b640a9953a107422b8ab9154a1f9c4a1810f05e61cb4730871b118623045c48b9716762fa470f836300360db43a490271bce151429f803301521de40c780eb0a221eb43d28c7b153203342d04457883a2a7455c8aa50e5a1f9c3dd8e610e3623044658b8916762fa444088fd204e379c2a2853f08ae3aa401980a90e12144434b869503e2014c9208b368f772ae4552872d15324d6402d8adf06c6498c0ab87bb1cd52b7e2878d0f0a7d2ae63248439199a2b7c0818ab895bf1cb421c8f41137a154c2af8cbf1cc12b762d585a7001d2b56530868b14d52b463ae92750e5a0db49168cb0959749743ae836c958f096c02d49959b52214e025805a88af298c3488693132a247c3968de700a6214c2df84fd09aa2e6470f845695731aa443a8100955310fc22081031aa2040210ac2cf042911ae21f844108d52a9e38d88c111962e2459d88811bce3b74799871b11822cec2c28d3f12eb25d45318697131125d6349868b12e92a96526868b14912a8651f868b14752a76517868b14552a669ee89ee937b270434589bc8f031e040cc80148f0341c40cc801688bf16fc2e084b515a1028e0518e22808b0fdc3848b37189207cc0fa81ed1e021e0462e84b50a4a117c06380449307016c62c8a1e92870c7c4a1491983ce357a0fbc14b0e25016e3af8a2113ca1d7454e8a231366016c5c089cc80b707dc02d864716a627ea0fbc1f70ad62a820fbc75f1442016c32389191426185c4c18a111542043c2b18a15248e2a9450c85dd15321d7446c88d311ba1afc511885b17da22043a48915072607da552c91914260fdc66d885b11b22a62550c9b3153b1d7c510891914264e0c4f2491993ca24644d9875f0c42288249dc5e512752a663af89e517ea288248cc05b12322a5e18f8e10935702f456f4919939a27944fd875f14422e0448c499f8a6e14bc2b48ff48267074c0fe405b80b604cc4d580cf142e284c4868983129a1d7c510899f021e23c43ae8a231caa0014472499f9356033c50b8a130a12267a49bc563126d2a5643e88d90e922a542e04133942226ac50980cf142e1d7c510805b0c9a04cc50d89e5264a19c446c80c717da26cc6c4831f17ee285254ac3bd0e6526ae3af8a21152a15a44d54a958ebe288402d864d02661cac18f89ab936606d44d54a9182020aea099c75d13ca1d7c5108a1b139a27ec10689fb06fa04ca542ce0511ce2fb4684854517fe189a4d5c5c110fa2d94783405b8eba016a4ccc2bb0a69016e02d8a150ebe288450d8a23133228642e5890d1306253454285690aca26cc50884271a4636cc3678a8f17da342429f85451fee2eb405480e313562732547c8d90e72239c6b58ede950b2a144e64a8797e236444254a8594362664511875f144228645dc890d130625344f28e5b1cda449434a82bf0ff64144351cd3505e10afe46c88e706e62f2c69f85851565016e3af8a1b00b6285c4e68a2114322ee45108a19130625344f28e5b1cda4c948928d5f11b2234c34a870d05960b243fd9051102a2384178405b933228645118a1b00b627ec4e6820d0ab60df415f8bad083a154c06e82ff1ca90afe56c88e91ca9016e50c875f1442288c02d8a1d15aa3b9202dc9990ab6016c2f584a326721bc48b58dfb1d0e1b5c71a81031609016e4cc89e51f9a28644e6855b0ebe28843928101160a169c2d58e35088a1b5c89286a30d12016c32990c51ae611840698707057e019a4ccca13019e285c2848999133f26cc66389e49333033c3ae8a231426285c2848a1b1432172c4cc873513c926664cc856313f60c7c6e289369333286c5098a19142a33bc5088999275227ea4ccca1b14261d745118bf326fa28644868983200906160c28a20932f15a439548438bba28642f28a1d0d164dba233c1ed130e41120c2c90d0a121484399816b0a3e1cbc25b898304ea317442187bf0af615e404f83cf027e119c0c681850cb6170443f887b17122cec3a58a230eba49a2233c5090af615e4233813f00de124248cc75d1445108e2a689190e8906260c485c0800b2d0c0028422931f006c3b0498d9e1a17f49088efb04ea3f9a4c5c2cb01860bba4c3c7090e1a32224bdc5e70bd24c3a11ec2cd0ed631ec3cc83970479051601d8145017525e6227851e9097172c425411b82361482470c02111c124de1cf893692d3052c8f1472582963cda1f6c01907d902862e980a08c5f054470e42dd8da618ba16dc2d90e49056e3728d0082970b6c0ad407b829601ea0a2c14500f505460a8807a8203040403d40d181a201ea0abc15700f502e605c807a816f02dc03d40b1816201ea0adc2dd00f5026e04d807a802f005c0ad4015802a056a2aac4350ac2155202ac0850102073c02a496193d6291c4b089b88eff1dfc9474961818e15ba4aec6bf0e89255e9448a7c913f) (ReplayFast.packedGroup 6 0x24dc507808914fa190c2ee860b15f627e40f388c482a72a8428d89370ebe022453e805b16ea236440386e30c8617743058afb23aa27e2044c9e10a361d7c0448a6914fa28d44d4893312e62a9c52f81691b8e216c46c89f921a6411c0a94aa79b52016c4fc8d59055a2362552c8410f7a3182550c9c70ebe27e40da8d4514f921b62ad80ae820b156c8218553034204123bfca690c861dfa406c0d10a65202e204893882df283c529816f14a6283c0728427041a31d4831886d0e16203440544eb8d021a1427584a4953b0d2c1d283a3001d2a663ae89f90eba0dac54c89190f152a661b5865114ee26ac3998d5f11b2079c42d87c70b92174c307861114e21bd41f48fb5243126ae4d59384951f3b144dec99b0af126769d68a0e932f386c15d492992523bb469e896d198925d607180df1515240e28f83e90e3923563af8a7c90ab0c4c947442188423b12421c56523bd20ee18f89969017294c6388a0e8153156c6b980a90a691f9e43a92608f773f4c65d47798ad22dbc068812a846b0b6472582348e571fac50342359b463f3411a815705b6163c7f1800f20d2240a2aac2d901f63b5c88885d504b22af42aa91bb09d21a1a305c6430c151c763218eb68df71b4c34046bb87e217f2345c68b0552162c2c784e9001d1a2e0aa8acc893b0ae41c986cb093919de69f90df0e8919b67df81908c7b2c9421c848106161bec31e463f9db6184430681d30dea363a228c2e11a710ebe204861283bb10e40ee437580ca1aec55d41dd8bba191431d908f03ba2b8a182cf3f0ac203e4336854e85ff26bc17f830486270b843894305997e27d2180cef313cd0bfe4d789e3036a1d741e389f8820b454c08284150a6909fe0bd834e848709fc1a7420b8bca368a0d7c5e7020104c608b812f940a00244e5912513c5045e004831f1c2237143ae8cf3022e04bc2b492ff13e23fac4fc8d2304b627aa097c56900122a4c46c8d09025e298c5308a6924762d2c4c8412f952623646848569224a276442a89e104b6202a08bca2b139e44944f340098e5a002454e83131cc204c44de811727520dd208bc72d022d0386287851c8153132489340098e5a0ebc3968009025e26f4054836f035e1d741b68ddf084902a6396800906ea110c3f3820d025e26f418080a914c61a5c3ae836d1806377c36786cd1312038417f8bf2815302a439680090d162b2a097ca99088602a4568820b154a158c396800906ea33cc09783e907ee17dc55080970a6a1ff43f380bd16e62c342288920825f0dac0548ad10e5a00241ba8cf3168207cc3f3400984162a9422680a9001204bc1218eeb20522a02121c9bd0263188454c40098e5a00241b1820b154a156c2b18aa1137a19dc54c412f84162a9422683051dd60c7c07d8c29026204bc0cb8242860b2a64396800906c6082c552844d015226f40578677154100261058aa5089a02a400d80cf00120c14054855b00962b1c05745a18ab616822d9c55b0e56168618f80ae860b1684396801b06da4e04221400984162a94396801b06da1684226800917e60dd2004c0a9019e156c34480090e560aec396801b060a0c24025805b1b460f7c893810115e6078c1a545a191ca2d949e9420b95321f9c22185a1041600d4054872d06d633cc6048ad10d1607cc4ce875d06da36cc54785b18ff62fb4175870d188116860548443084e33cc311858d98a2224a0c3c8c31182232c5b28be911021ccc13a81868a2316c42d941879052143c2a08db70b823aa4426857b030e029c62e832b23b1110e0548ad4887b143c86344378ab6370220fc157017502a639680a906ea045e21b836d19564f52054c72d086e0db40548117154e3982180c6950d22298a08bc43710a6107c18080a9089a045c21e85e71b4510f63238443199e18f49ac821d00b61444007441f9532191c38a84370e5a0db408b8aa5060202a4268843d199e18dc720809b0b921c449ac805b0b1a0d8c2878adf17ea00dc20f88d911a623745f687c71676220464582c90b0a3aa45de8a8a8b1b021454c872d086e0db40ab921b0706115e7ce8bf4887b2a6408b8aa50e5a10dc20e843d09da139c0258adf00b60d8c2c8926302ad10de3ae872d075f3984189cc5915310a9606e8ce2822f0c043968313087e052c1d7811706da1d5c17991a7186d045e189843f02960ebc08b8103063a18d46f584370b1a1cb4730871d11862d9454c836b071618bc1524117886e0ebc189843f0296110420e80a90e5a39bc007831d051a037455480fb0c8e26f473087e700861c7408b88c91182232c4808b3b171e117408c8f95096a2e642d04437875e0c4c21f814b0e5a115c737831d1552191c21b45a182ce25d222bc313087e052c1d78103063a18d422b858da6b2368c02d44578e5a10de5c28e60875f0c4c3968441086e003c1d783a50ef21d8221bc72d075a0db41d183830e5a2e143bc8e6086270c043968437070601f4189855708ae163431e86471cc21c644608b3b0b420eb41d1836d1976210a2d0c72d001e16c43a4836c8b1b0c0421b83130aa6155c396821d23ca1d841cf855b137a2a646de8aa088af0c0421b83130aae01f41c1872d11aa18fc7e0864723ca115c7304313999e040418985e70c7d10de1808ccf0e5a10dc730864710ea18dc0808eb10e4e154a21bc72d06021f9c05482f30b42)))) (q (q (ReplayFast.packedGroup 6 0x110c03886d30bca1f9c02d445b88b61c9c2c3858d12c6190c2ee87db03ef1abc21f81f68b0f16344b186430bba1d7c4b789450b0e20147c5805b0e260b8416f86e288b716344b18e3d12a2190c2ee8031006e210422d83e90c7d21062c689630c862fdc49e803100662a92312c559180116364a2858d12d600d401b8e3f0e32257c46188c911822b6454f92810c4a161c2e485d30d82259c3898b9705b2052c4a683570d3e2a0c0a9458d928a16344af8035006200dc5d6889b0fbe402c4a0458d907e1d7c3a18035006e1934025805b0b1a189c4b3869f1fb21e2c46b85df0d0a0f7449c458d928a16344b7483f8eba25ca41cc08d0e5e1ccc2bc857b04ea12c40b29030906f470c33f483190762fcc4a44823806600dc2a244e58bc6178409444798c8a177421c8ba708f2139435742cf859e37ca3ffc8292041096612c825102a2051c24c80668e0302040418a9d0e011f763af8a5a8c2318441ed8afa8f7b14448f4430588720c12048c07b00cd023e6b8814a811b0234048808f1af2232a047c08f0e322682047c7bd12fa0dac882808e8faf100429747bd8ebe26923bfc2030cb91b8e45b914e8d4729f494f8f5289d71794853445d89460b8222cc267175910b64b5892b151510362ef909688074ccc45f43f3881207da1b6cac3041a2b6a197c5e50df50ae673c8128852710047fa8534850b055c1a8422985c20d420dcd2b31e12163a0b7c42d10620fea0b4c5d105a61e820a9c71105862b5a0a4c17f02f6052425180ba8253034429a411d850a05ec03340e582ae163c926868a80834a643678393156d00fe2ef860f0c1a235c206840309d500f666d83e90b7e4e44762402f93f21d7c53e803f005e11341b5804117ea236401e89c711e244341628a99065e05a40ee80ce80831d7c53e80411356283a020c8f5081e15943af8a7d06d619444789199138e14d424180bd09ea1bfc6d681e705e21ffc4408c64807f00bc4f08a6913f200fc07285650ebe194c53e804110760124094811d251d04a653e8a6906da449208ec653107627e43af8a7d06d615940f9811b07d241446ae411b85b214d42418fbf0a02064416d83a5001d01061b58a6914e2172c4f081f3141e025c5a087fd07d22dcc56c89211a8e010420e847e81cb278453489f911aa25cc49989a9148a02260f9836b17ea44946af88d90d2e0b2c16487fb11c6414201fc9e114d227e40f9802f089a24cc30b875f14fa0dac01f8a450fd6357c5fa928f141e1c3416582c911b2234c6d4886917da205452f839f151e294a01fc9f90ebe29f41b589e1005e29a40f98565007e29dc1b681290b9a236444487fb0d4617fa01fc02f0c96372c21985e510a900be4fc89e1146a04744e38043011200bc522832f018e06d408d402f823a271c51a808914a6054c3af8a7d005e0024072402f8ebe04744e38a350112294c01f802f0d12039653e89e1008626a44b981b506d62a4c46c88dd11be1edc440877d192a473c55f82930096039201fc1530ebe29f453b89e1023a271c51a80430112294c4d4893312e61f5c3ee8b7316ca2e3c4408823036a0dac5498c6106e632548e78abf0d221a4c0718293156500be0a9864d0ebe29f453b89e1023a271c51a80430112294c4d4893312e605bc46f889b108200bc53885dd0e3a1b6478983e90812080c0e981e708b207f411482630502379401f837303062a4c15c88f6805f193453b804314a6109c5f0845d08b61b0427a83e90e0e36b415a802e82df1d7c53e89e1023a271c51a80430112294c4d489730f7a1df40da836b02de473c55f829300963e5c072416f9072224440081530c9a1d7c53e816f0e3a3c4c0f38b0f0b72016a0b7c77d0f7a1d7c53e8a7713c228d408e89c70086022452989a912e629c45f091f500961b14072415391aa054c4f08a35023a271c021808914a605bc41f81b927620fa422d416f8ffe054c2ef89e1023a271c0448a350d3e1e2c0f388d7161e016c34086d314e2368c0b742958c8e19720a9c75f02a629f20dcc41d084e11f4538415393c229a40f9811d138e28d44d4893312e643b2072c36b18c232e407180e517c504764f08153141e27e43af8a7d0fd6054c50781b913f22784044875f14fa0b142b48a3514d219341b5829514ee04741f985c90bba29c4106858d1951047650782c514a626a449989730d122f0c549815f1262236446e88370ff62fb44ce88811fee31dc2ed8edd02390fce53e89190c1d0a560dc8a6902a6283c4fc89e101121d7c53e8a53146a1dfc2ef869f0f1629c40f388d7041a109c14a8096855b14cc29780d50d5a461214ac681112e1ff20a9c1530373043c0448a350ebe29f40dc864713f20dac6ae89f9011228d442d82ad243217741f48ed90db106e63af8a7d148a294c4d4893312e629c40678a5f1b1200144324153863e30a42b4883b0ebe193453e8117251e0b6472581b901ea17b46d1408998522a842b18089148a054c1cf892882a723549478153154227e42b182950bba182c930412b817a065c095429586d61cb4507856314d20a5432388d9118e325c53b85e524c1054e5078aa1011229144f08a71041a27e4162938517ea02f446c90b7100e265a044caa1146a27844d4893312e6146c3af8a7d126e283c0a98da902d2022453889f9270a2fd41b582c507e502263af851b1542) (q (ReplayFast.packedGroup 6 0x11fc20480ae88ff052c08091108897103c23f848309c2112c7bb42b385660aea248c62d09210ac62dd82b08b43269420485a0934b16847e48a90931f052c18e4939841a1602468c5e101ea175243cc0850dc204b2217c065085d0a2e3a0828b1b91211639385348e03102417046b990f2278a35bc5e711a118fe2ce86b708164a9a316c8450f3118262ef867e8b032fcc68690a88a871d741e8430b8dea18b2140c14b061602ea10cc06104320a0457e45298bba18fa24bc41d04990eb61d6854286cb278465d89cc84871f6c3548f4d001d085e3278f7a83733a4c4fc419781aa06020a4c1570371035e16c80d7001d02d649989230d86249a026c149016a00640aa804d0b2a3f0c2c581b9092e090c8c386b90e8101360a480b5003201340aa80810036263c0ca82170346065c0d0918124361c4416183650a5223945b28581037214ba2c0d3d507fe0a24200852d239914a600d802f0a524f3a1b2c0b5003205240aa8081042e068c90d87110036263c0ca9181005e013404185650ad20ffc1b28fc30a4e4f541f388d308922cec294c745043e191c5ac4365829202d4041858110c614dc12180611fe9085e04081550292263c0ca801b009a02d400c80830b22085c43183e51b461c4c161828927aa234c59d801b005e4f3c323908e851300bc4fb83ff12ae299c3a4856911ce14d43fd80bd2781065656e82172085052605a8c79094617ac7e1916b04a2484c14490a081af0e9490d40b582aa035c2c5859500361d840aa80d70b161654733801b05c2416405a82510e020d541d2819f070600bc7e580bb01a24f641e840d7816a0b840d181a112b605247e140b585c2020c05a81a302aa0d4c665862e809b035c026819506c905260aa834d20b2126c73a814900cd06560ca869f155a0794128916a832b10242f0801901ae01340aa81951cce090e00c808122d609747e185372142125c8c38cc081af0554040921701ae45ac7338fc30346090c29b8365092e128c033825d02f642821b2d217127218ba121c409127247c206bc15501ae1024170893924d6416206bd21702aa035c82c8711032b0dfc30982890485035e0d1864d06c901360aa81a31cce035c3048365009a068c0aa8e6701ae182429a83a50b16067c0ca85291cfe30944d2460982aa068c733819f0c1249ac204869f05c21f4405d49a58a4e39fc2b8452996ba34e421f82e081af05541d281a30b16399c294852d06ca013432280d718520c8c30240d782aa162c29485970e523fd449c80d686cb020c14383650bc202d2142c5e10bc60a124d0c1570b1d26762c68748932f01a43d0498d8d261a44371403d910200f24bed3b114e920164928804807f1a7c01f49758eda1f124b9c3691c5d25be4f5850f13d925ae3f386e292cf1e443714185830a29824b1d29f06d911664f589ed1b12279a167ca51270a27aa018c031059d0236018808d08b110b6046842c92bf02348184045806202340224005806202340024959806202344ba445f8062023422f46778062023433b4089811a00c4044423d8062023411e4955811a2632470c031011a238215fc08d00620afa2d6c0310b5916be04685ae848f0234018824692a302340188f7284cf00c4046826687fb00c404683fc8a630234018853084d7023413541f9806202340fc494d8062023483b40ff811a00c407f4201811a00c41004039811a00e2059c08d016525260188eae928b023477d4047811a011a4a1c08d26f1250601890e8927b02340189222925302340188b08924300c40468cc891ef00c46684397811a00c41cb48ef8062023475648e38062403a46ac031011a437a462c031011a30e245fc08d0062427245bc0311dfd22a60468031200107c6018808d03e121be018808d10dd226e0468b2c912f00c47aa486980623c0242ac08d006237ba420c0311ead20fe018808d1e7120c604680311f6d001e01880068edb00c43b64823806231ea3b5c0310ed51f9e0188aae8f3300c40468a888f2b00c404687988f23023401887948ee700c404687728f1f00c4046878e80e700c404680728ee302343b8478d811a1e42029c08d00a51e1e046878c8e57023455846e3811a31722c6c0311d4d161e6858b2088b7109c5f5436d93be28345378e7706d9110e4f589d314a22e04500422393ce28cc4e78b8113f905064f78a05250e275c0a08a66830b27c44ec872b14dd01ae3c38a67148624741ae85fc80d34c4c50f40378f02154a01ac561044610e446385530bd24cba019ca17030a284a018c941006625ac38c858d12c600d401888c311922d945b9822d03ce25148068ebb00d100ce0198be90886208c4ac403391a600d401980371292251416282fd100e239c0358bf312e501ae3ac806997ea25ba01bc94500d225543d9803712a216344b180331886250c49e40698f6616344b1803712a2192c01880331076318449e4037907e0234221895908b616344b1875f12de191c0358069006623bc01b854510ca2fb45b2887f11ce3b744188745127a161c4af8de7128a411c558836b1152325c36845878ebe25bc22189590b1a258c01a80370bba25147c58cf700b6368c4a4445b928a2554221895900d601a43af875d12de4ed44b944438ebe110c2ad8563127a25bc4aa8dbd1289110e4b789410eba25cc22d895f0b1a258c4a28647224a) (ReplayFast.packedGroup 6 0x252c49781210bfa1dac1fa820b14ea1aac3c380c5173e091a071c07712960a2407142b18b92368a144cf851119038e03b89c514a2068c506875d14fa252c0958a6725ce27dc4178a21146607dc071892f041629d435582891842031442a8ba485131ed43dc87b3172e2dcc59d82eb112a0eec3a441f7808604ac5338c610f6a1ecc3db8b9517d221fc6d185450b8a172422785fc83470bcc2a1807783ee0c7c144936505b201dc6d185d501f62944537883b0ad21d7453e86531cee4c6c5428a751c963f340944077851207dc18f883b0ad20ac47758a8101f63b5c2768319034601da158c75d04b629bc0958a6714fa29442878653150e28ca144ca9703ef0a240fb89df141a29bc106875d14fa04ac53389f71782194c4048a328513191c0fbca0d13be15a40958a670eba29f44ab89f725ce0b140fb8a51051229bc7a58b971dde24fc2e4870f14410a26162828883ef28344fb82c5025615a43ae895713be299c0fb8a6f0513201456141f78eba29f4506812b009628844ef895713ee0b140fb8a5d0a76498c144831107da037417080d1083d07de49c8d9d0b0229bc3bf891c825704ac52882b114661d7453e81f707fe0db4537845b05b22f7453a929f1e05116e3ae81f7138a29f402d92ed197623b43be8e1886db07dc4a5875d02560ffc53e85dd1b46016c6bd8cba83ef04ac52882b10eba193453e81f7141a20ec521836d0bba14a436c83e9043644f41ed8cdb1d7a215c3608b6c86db1d7409592bd148629441588a3314fa29bc0678ce717e22fbc12d886517da0e2c1ca839308b620a443f87990af61f0464c90da83ef193409582b10eba29f44fb82c503ee29bc2ee86d9040616020fbc9f7058a1d7453e839105e604ac158861706da258c36085df0d3e2cfc3c5412b88f204ac4e289f70bba19340fb855f0ab6150c47982428abf1d7453e8a8b148507de3ae812b138a27dc12d81f704ca290a0fbc479025619342ee87db0ab607dc2a1412b88f227dc1588c290c9a1d7453e8563073e283429482c507d2157c12d8bf30b020c44473820301ba1fec13086a90dea3c4c24781e714860bbc0958b048abf0e7c30585630c9a17743ed8c29010e1abc6a8846b0ef244f223cc9df0c9a1d7453e8a6f08f22fdc4fb831f13b2283223cc9c50c9a0ac42a18479019e16845af44798c9a0ac451989df14de1d7453e84790b660aec4fb80dd0f763bcc51087b30ede2cec7028a7488f31d7412d8a430a12331c4fb42b1856223c44e289f71086290c23c83e90df111e63ae897d0abe194415888f11296345c8cc8a7d08f24ec42b948438eba25f42af8651056223c44a58d17233229f4421840f26c215ce797929f09ea4682158c97d0ca21d742af8a0d12ae150c158840f09ca3dda158c9f7058a277c3ae8a7d12fa290c0258a211b520ac449c85090e6a29bc2e4857292fb25f454785f10eba28344fb82c5148629f4528892f0b1a2fca4bec84312f92a3e4be884313ee23c44e28a8f14a12a2e6d48f4900b525f654588f114de29443ae8a7d12962a842b28a430b8221fc43d885b1676336c70283e912f92a8654588f1138a29443288763233227dc2258a8fa112290a545ca6f0eba29f450689df13ee276610682c50b0126ae2b58b5283830a9c0e0422d93be4b9c116498d8bc20f743064765a4c6177432187648d671c4435948d182e21e0240dc0c3019225aa359c5e102ae4ae2345c8c311821acc54f892088bb165466f814f20ba1174345443b887637da003c70b05920b2c2fe800724810bd62cf8b9282bb16746e48595230e057417a47dd881e13941cc47d187163672392c7af0f2916c60f98b4c86c71d7412d42b382e20b6a12dc8530e2a1f7452e82b314aa27544f685b104b60d8c89245b1856629544ea87eb1405096e38a87dd14ba27b41b5802f08ae28e412d88b5063e273c4dd44838aca0b6472584eb0e4a3f3421a8cfd020216ec04083a51355096e16c8e4b13aa27b41598a5503e6297448d8a29224a1a5c34a820b1b46295c2f682bf148e156c12d8a91015d0afe1b585b1057d00f642d8bed0079115e4ea82b314aa246c4ec8a5d011227b2186d0c5061a35ca1f9c55b218a25b42d142b385621d7401742b193b22974158864d05661d244728b6517ea27b2159c38306b2206c18f883b05b22fdc51c8317148e037479388650c36178c2ee88d08563276452e864d15160ac42ee89ed0a520fcc22b42b1951627643a1864d137606d44ea8a5d14ae27b41b5804b00b62a3c16c8a9914b21b0c2e9882707060ac42f182b30c0e3dec51484831a46291a303c8d71d390ace2f085e31786181c069807b0a6e00b41a642b193b21d0c52b804b00b629744ea89ed151e2a6452c82b10d122a4c4698b3b1c090ac652b81b513b229744f6836b13aa1d0c025805b151e2a6452c8827072a174c361849d0c9a246c1cc860d1452104420480431a46291c54882b305761f4415880dd00ce1344630815f0f221ed44c68c449533177c6d14a8f94060d648374a8b93b226ec52e8a391b7a27b2544ce0514b1115e1ac845693b31c543ee49d383de1b8a4e7c1b51a8526ae0ce8cac9353074417047d3810a02040e742138f2a1f4c109428f8bba0a3c30746dd90522192234cf591b722c9432486dd08d10c3618682ba934b20d43ca462d87062fc2241c55b0b42))) (q (q (ReplayFast.packedGroup 6 0x23945b280f7007e0d8a07bc51b0e6636a4736403f91ca2d949ea86570e661cbc13a88290a1215e42bd84b102ca00fc48f895e807f23945b2873311ce216c6e3836b13cd00c60178ffd007e048c017851b019e0d8c284844d0062236446988dd1676205444087450e9216148bd85790af64d2426d818d0b961e643e387c1015604fc0278161007b037c2e140318062194c017872d0e6603dc2b58111007a110a088c02f0e920dac44f40f7805e00c407b403f8062048c017803f01ef044435c40898b8206d4002403f8ca600bc28d80cf0e5a15ac221803d007d00c60918653005e146c0678363011217c4018803f807e4f3a018c50911ce23944038b6510521cbc39985790af609d4258816527920dac1c88905139227c456188390f0e123401840db97ba4f3a044c123011200bc07b812a811300bc28d80cf06c614243968185028205342e580db0d9e1b34044802112124e1448240898b96053428481830e92227c1b5873311b21f1c16280891395060e28488e711ca1f1c5b2882905861cbc39990d30af609d41aa813502ca0d34154872b0772060c3cc40db99621d141aa88e711ca1f1c41482c30af604d41a682a901b60ee20fbcd8d12c1048e325802f0e5a048c2ee81f70886141c30d86bf10ca1d147048ec483ef177432584391f6a08bc185863a8247192c28d81230c96113430b802f0e5a146c38a8443028205342838da906c6068c762841d177a372c00493d50d6a1d442b788d90186412c4cd412b935e44d44f14111805e03de5fa8cab27b500360ba81bc800f07dc4e2812b0222003400380f7257904ae00681f7138a15ac3ae8a7d000e04444fb86170ca6290c0958a67048e29440388a211b5208b412d424783ee27143ae8a7d022227dc006812b09d60e7c48e8735141908b622681a3007a1d142c28c8b17e63d740fc41f78eba001c4fb8a430abe099412d411193ee001c52181f714a2033c3ae825b0a1204ac5338a6f0b9600343298a7d13be4b9c44583f1045a012c51087350346044450680590e920c7c16c90ea845b290c49789c510be031c9d1885717d622445f4842b0a3a14c20fbc9df13ee001c067875d1486096c284812b14ce29bc2e5800d14fa49240fb87c727463b0447389c514ea1d244ab831f0aa907de0958a6713ee07cc5378007019e1d74521825b0a1229f449781f710ae217459d8891102a2b245e587490af62cc40c683f10a6107de0068653000e217c16289ab14190446475888111ce00340038a43007a17042b581111389068e4328bed1686239c66d852107e20ff201ec8e7007a23aa062c8e51052239c42d852102c615ea03bcd3f0b0a1e62035c50919b6215c59d8be9102a34fc2c28e8b0af60294059400d80ee003416c9364801b01dc006831f185201ac2b180fb1dae2a0477583190c0a3ae2035c06b0256001c521835d1466299c5288cef084229bc20e847c801b001c521875d018a096c284812b001901ae0958a6725ce04ac5338a330eba031453a800704b601ac446877b1b8e290a062c077000e290c0958a67019e36a402d89f7058e4b9c0d18a7500d6223c40080c5073e344c4e240c5a57a03120d1c12b14ce1d7400389df25ce36a402d89f7058e033c521835d14fa17949768357127e41443fe881315920cc478682330d121bea03bc9df0eba29f4506812b000e290c1ae80771b52123c12d40c594ce29d448e879d00d501de4fb8077141a016c0958a67058a28cc3ae8a7d000e290c1ab893f1a0e1fdc48e8a9f05ee080c14a4077941a1d7400380cf04b604ac521835d091e29f2003c0770eba001c1e840419afe09440ab868305b612840074007808229440d1800714de04ac2ad875d00ee01244a58a7d0ca64d9406281f714ea1a8c7078ba083ef0b642ad86530092120c08d8e4b046a3f342968101083d031603b894b112622645ca88811c4203120d1c077008229443ae894b000e29bc53e8d7b1c0a1d2453a855b000e01dc3ae8a7d25da0b647e580af1c962a42020c75d14fa04ac533800714de172c03b89c5125e277c02081a310fe21ec3ec8d09167622a49578e050e9234fc3a2861d14ea1e6486e87e313ee4bb459d832905b24ecc725809b048a081c44d41a380ee252c2e040c580ee01240038a6f0256299c83083e925ce2cc2003c00713bd010e46a86e2800f191c03b89c50256299c3ae8a7d125e01240d18a0d129627dc973882f1442001c2ad8b5f056218f45198043024217f41f483f50a6a25b405e8ff50e52308404d87b5172e091a021c077138a068c50680070ab6191c5af80490c7a28cc02189f70256299c3ae8a7d105e288416c894b111a223c5c787df1de6308411680dd017a080c2a880a908060c72003c07712960a24497812b14ce01dc4e28049034628343ae8a7d129627dc9738a51018a159428d800701c62cec226882f14420b643a28d3f03ee01440278855158229d20fbcd3f0e8a161406f85c510fe1fec63b82eb06d21e1c42a882d128a180206fcb9901bd038e43d85c0800f113438582890bfa17ec1f484b720c2001c27a8d331ce1037e3c892a2818b01dc4e28a510eba29f40d18a0d13ee04ac533882f14424b9c4a5892f146607dc06f82b101c61c3416480c5110a2cec5f489150b0a3fdc4ac40c580ee271402181a3141a27dc0958a670eba29f44178a2125ce) (ReplayFast.packedGroup 6 0x116e1b18cbf14b5115e54683fa88831d041aa8ffa875f17841d744218fa63c7a1ffc73b07fd107e3a083ff97ae09446e4437186e229743ad8a5e87fb0b2c3b5437186c60dc21f5c56703c90f4622088aa877726048d182570a210e7e52c88d50e8905762cf815c871b3774307401582e200521b8cc5914b507963eb81e486db03441934361855a0342199c2d9153a0cbe468835284b3144c426409184ae094412c800f092a44fc048432b81ce226a190c8d106950c2e1b1871b14b50bde2918a38857f176c41142b994863164520402d91b2234c4038b3b0e9235da008c6450bba3ddc2b38565081e308c5db8689089a1ac44d18bc30d3e0ae40ea81d303ae3064008811d0a6e00b482d411d9f7e04741a840118096004215cc6450bba103c76d4011943e288c4f28a21143a26cc486801083cb14bc299840b01a6019a090c04d03ca0b840ab83531fc6095c00740e58b2a048417080e483c332fc4d841c3918620a45b2872f0b26061a05bc7130eae1a041a186810cfe070c0f0892d081202dc2ab41538e02054a0ffc08714161d6c0ff422d8aca194c6e04183864223d2043c75f010e278c5068621136104862ca845d0e7a0792043c9e3010e1934043875f141a1d743238653141e04845034087810e27fc002875f1419021e3af8a0d045a060c50282f7010d060e4f1836b0e66234c59d801b141e012c02d81830eca4f3a005cbf5176a002a116c75f141a272c50189090eba283c4f193c911b2234c3fd8b3b102a002c11681f3140908b60f481e70ebe2834484878b14124f3c2ee8f1315fa1a240af812f86d63a5c65886c90459002e1b58d5f00160bc438682c90af615e4658816309b608b2043c75f141a278c1b589cb03e6119434b8695010e280c9e48d5f11b2234c38682c905961fec828881511c20bc2043c75f141a00144ff85690eba283c4f1836b13fa272c0f984650d2a1a5c34485f1025e24241858a07057e012c500805b010e3f2c36b832b155a0ae2195c25704a22b745c1430b8cba070419742f78e5a00144ff85651396043c5028763129e4f241b581f311b2357c44487fb058604c417880bd05ee2b040c242f783e634b459842958ace1f7211ec92b13ea0d8439b88d911a61f1c40785150a2e0ccc91e813b047e08f2144c7c102990846108838d05f108c610693410e31007e00f802304610a16997855684e31bb42884265858a40ea0fec5e30e22235c0fe8285085d096e29b80bd04e1004638d88c3119635b43c48b65225a22041b886cb0d92004447b4235890e15e20c4c8cb1102230459d8188819f32ec067823506c5033e9e78bf304b6033c0988569063e36ea12dc74506d6096c36189cf137d096e1b58fa91a85091e0178bf511b21fec3968bf30096016c1b58363046a1d241c181d905860b640c187f2846b00bc3a2836b000a02d411780cd0366350a066c0770f4a2fd446e888111b21fec1b5822d00060b241768d15019908be5e586c914d508b65fa88d3102a1d241ca858506d601dc3ca87c1116e15ec0a6822c83b319b429981d90a6908b68728223859604fa0fbc00f0b7615448a988170a6614d42db82a883b313242d18173159d010616c804d1f961b5c11a8e4b0de201048b541838c9a1dba090c36b0e5a2fd4111814111b22d94444818317ce272c0f98120835306a41ca88268243236446988890ff6342459d812105d62f2c69f8530803b48cc00e41ab87ee39420c1c3911e9504ae3d38794822320548104089893e0c4a01fd1a70a2100c67628b7917fa16fa002c75d005e04441b18ffd0a120014095803f00623ff402d890501ee23944758881011103de16c874517ba40fa01fc12b005e04441b1800501ee24146df89ef13e2076488a90d30e721cac0c1865313ce00fc6d98076830700bc0c181ab0d9a01da0ecc8d911ba216c4408dc71a2a279c9d489ae81ef00bc08883631ffa03da095c005005e04441b18ffd0c8e04ac0d587491a7e0e0c07b812b0c2e0014017811106c63ff402d82d90a1227bc0ec8d1510fa21ec5b28c911189076628482f3135e253c76b831713d603740d18f2683572394475803f16ca22044d58bf52719060e0178745196223ac01f836b110226ac9c6412b8c8e00bc08883630a12177409586c112b904ae2ee8647000a146c1268261083a086c76c83db0f9244f410c8f5911e207f4789868903ed044628d899481ef1424018cbf506d6234c6588b3b102a161469f85790af6136c3cc87c1029a19c2002c51b000a265422b4005806223ac44088e710b6239428480f70a3e19345b2872f0a1220a42bc84b10e6609d42bd81650d1217c401283e90dc620e46d6860d0f7e16940ec85e10f8e026c195813f03560012018c02f0a1203dc08880310a3e0fa49d893ce806300c407b8111005e142428d86430bba1d143608ebd0c72107430881d302561a24481412b805e16143a287490a121cbc35a8d8d11b2234c26d88150af606343cc87c10256302c290814d813e058c09f412b8d82185c0178509121227f450088750a3e231404d83eb0cc6208c82489e2822300bc284885710b6205446c872f0e6609d42bd81650d1215e425884850e921d142c2818d0d82196c26d8609131103de018851b0222115c07b8b651b520df47a5802e82230444017917b0246371c5a1885b1529048e5f989fc8223)) (q (ReplayFast.packedGroup 6 0x178c2ee8c010ca2055c336844b074606520a4c2bb00161d7c003801b022e04dc18f8565117201840a4872905b21c4c29981e303be00bc1a9895b063a0d2c04a8355050641348a886c119610aee00581d98ebe001c00d93d511a62cec661802e8293045c18f81370aca002c45c80610526466416c8713009a17bc0ab864b20b20e8c18482d701763f8c29684f6822f04dc45a82d9001604dc38981170ab62d7c98d90c50a6a25b40a483e30c521fe4276847f1eca1ca20a4c137001601347e2904307464eaa08bc13700160b6438981170bc617742f085d51b764c3c0ec85270291076600582d9026e1c4c3af85370b2e2f0c6d6847103f9045e005875f000e0b64389801b005e045c2f485e702ae07641c181ba83b30b6499b921a822f002c3af800705b204dc389804d0baa07641c1831503be17bc08b810683b3002c3af8007003600bc0ddcb7f11a64f52098d21b0f0201840b88538823705fc1c0400b8eba002c04540f78ad22032067c50f0e8a23ac3f685790af6220424988fd0b8216fc0b08e9f095a02be3df86e281171d7c003403b85b2392c7e581008017033c005813705e600ec098802f00121dd4472887d0e8a48b4045802f1922234c46e8b3b1102381468a89be8077033c005872d026e0b647258da30bda06ec579803b08163d0c2618a910b6a111c057834b069a095c8388f2a815f0e941d182ba807706ec09b872d1b4617b416c8e4b0016046c01d81290a5e076405784c5097e0e941d185b5088e0aea01dc72d023606ec57981371b4617b416c8e4b0016156c2b485b5088e00ec29b8fbf0cda0b6c1a883a5001e19f433c80f6807704dc2b4855b05b2392c26284bf00761c9c16c91108077025401d82db05771b5c123c4f3001d06ee09b872d1b4617b416c8e4b005e002c04682bb037625c41238569058214dc2d1817302fe02ec1a680dd070603343a442c185b24d0a123c1370e4e25c208dc137116a1594329831f2332046a0ddc1370e5a091c16c8e4b019e105474a88b50aca20ec8cc81d9074a0e8c36b800f0a021204383914103760b0215dc13705b2392c005872d09062a441f942478d1235fc39788d316760b64725802f27661d24389807b070619cc1a940f789fe13ca067ca990e5a002c09b80cf0c9a103c47a85652332112c797850307e5033e09b864d1076002c067855b10da0aec06e80f711ce23943db8b6517ea272418089ae81ef193401781371076002c12380f6819b239c06688ea819f002c01782f1232a033a178c9f101ee2c7422c400b88b6002a097c8d911ba03365f688811d160cb2005c2d91582023401784190e5a1cbc46e888111a623643fd81370c8e20ec28d8329060e205459d938d06d60bc4005812f13ae2924531850f019904be0f981ed13b626b40d8812e860f04dc323883b05b2156c0ec8647026e2d7c1d283a3060e0f4416b4419841600220f4c75d06e904de3af80070eba00bc09b8005122636a404689e917ea234c59d88150016079c912878b147504de3ae875f026e001c017800503d222ec5738419196107a60028937136e06d420c8d42826f0ca46d4875f000e001401781c5147e2744489808d13d203365fa836b11a632c459d88150d9203342bd8579001601dc09b848d03d2208a19cc339147911962f5847e87ab2f2c03b439f835a0e541e142f18042008c178405b80b6287a1bac02f14f50dc6246848712d50d9638d88c1167607cc1b243639b9207921b0c3610a650d664a2869b12e606cc452839507263254039430b86aa461c1e484ab03661b8a14cc72b19d9023604683710e860d8c3b0408d86c6296c4f68465142e0dc418588c311822e545cb8b3b1a7e0e7c52b8bcb0ece1e643f183750b9611e432b829923f61b0435082f7011a0b240f6879322ee091217bc5ed227102361b8836314b627b418588c1153e0a645e08a031236230c59d8d3f073e295c3b383750b9638fc12c8a4708ca285c16c841d08f22f2c3cc88c915b22d0c5ca83590f420b2c411808d07960f3451481010bfa2c5417482f686b3246c1ea88231c96026a12cc89b0596096214cc4790cae0d8c52d839f14ae0dd41b889ed0616230459d8d3f0ece2f2c3ca87af119622045f488c3172e2e54396891b0e922fcc3a2861d06b20a641098a4711523e0a1acc5cb059207b4861917719322cdc25b89448533080c1b1837108ca285c1c1835905b20a6223cc39f14ae0dc418588c116762a221baca55073e295c18588c11676119450b83710e921d14702838306b21b0452c82d927661a842ef8681211a02441a69187097a0dd21cfc465142e0dc423c8359073e295422dc5dd1b450e7e1b889ed0616230459d845b0e8a291c2328a1708f20d6416c83931a7e232c4408be911862e5448d8da3158217a42f38a59073e026c364884f0f3214a49058051009e20c44ea45299fee208c35581ed1932215222dc37108f20d642328a1705b20e0c4f6830b119622044618b97172a1cb41b18a5b1236116c4dd80fb063a27547a08a291a7229542948a39183618d46d1452983e6326476e83f712a914761c98d3f0b823ccc1df879113a608aa23ec2d91b462b042f485e70c5e04047d1831c850303ec16c8eeb0aae10fc6f18ed7063a37ac093828102a239ba23cc36314b62e141b8446586c6296c77e837186e227b222ed07d1195) (ReplayFast.packedGroup 6 0x332054c02d0082045c05483dd0cf6356c29b40a980821b5401b800b005a010408b85eb015215a40848fcb0d0a0134725833d261a1b0401785b501ee0604082c1a7174903de29381791352069427782d681533f2c0168041022e17ac342804d00c200dc2998dc902f202a4066c0cd019f16d40d286d6819b043437540a9811a00dc020800b01ba1b54360802f0926110a01bc041005a002c7e580cd006e02a403d81168153156c4b680630bd6100420483dd07b6041498685530a9e24c44a980f909e216ea01bc0cd1f960104016803700ce02a406780f7022f0b845d9831281ef3f2c066803700ce02a402086c10016392c2f58405093243144d4843b15764c347fa8dc9083a10fc00780f9160a09c4017874511ce34240a08baf0309033e0588e4b0bd612643014037819a3f2c2ad802d04a200dc2978d73019e025638882e107ba484a01bc02d0ab6033401b837704a2019404a905905c22ab42d14095805a156c066803706ee09440328fcb067e02542d1403784a20d2c1a7871105c2484c55683e1006d03362ad8041005a19bc112834f1afe01846ad84a6808300b40058ab50082094412b80cd0e220b8407b855b02161a2408b806712da100420483db0aa6153c4a98105034200bc06a8fef1b920fa4003872f0c62061446c81410b9649f208bc4cd0965042e33f8a83093225b403340f7808203341a482e10e2200b455a804d04ae094400580f70cfe2a0c24c849f00ce0b5c4b6856902121d742da81a502f205d429b40f7808203341a4833d05c21c440168ab5009a095c00580f705ae046c1ed81170eb20ffc35685b50a6e042c0ba81090349045e06682e102360f6c020825701ee0b5c1a48711005a2ad4026800b025e14dc29785690212003408b412f819a0b8408d83db0082095c07b82d706921c440168ab5009a094400584cd01ca019c2b48179026d046e020825701ee0b5c33a8689019a0d2419e82e10e2200b455a804d04a2002c0e88401080a019c3af8007023605e409781378212045e08b81a4825f021c614894703421d5c669802e8237046c0db81968237042408d85330eba05d42da81a4823714ac0c081a71a81042e2b482ac81ef03dc34480cd05c20104128802d0016021c08583db09da14dc3ab8dc9005e334c003410b808219d40168ab5009a042a07bc75f008219d40168ab5009a002c00380bd0d120234043810b01ee0b3a085c75d0dfe16d427940f7883a36d470f40e58a5e25c426684bf0cfd03360168ab5008209443898bdd02360d3407280cd0a5e07948938af3005a2ad438985e50016039472580f70082094406681e5061a111c299930f01a62f7429791270986046c33e804d04ae1d642da81bd09e6069416b40cd8ebe00b455a8e4b023603340c880ba819b156c0168ab500820134046800b1c96039407b80dd021606843ab802f0016021c0668bf281cb00b408d834d06aa2ad47258041009a023412b825102fe3724033800701ca0b5c09b80bb01520374079812f0e6504de020802d04a2372408d819081cb00b455a804104a2372408d834d02fe019c725800b0106064407280ba823701040168ab50e26179433e8e4b009a095c128807b01620544033800f015204dc26484c50a6a159408d4137805a2ad438985e51c9602c4020825100f6019c054825702a2003c33e804d0a6614dc2b284c30237111c27981178eba16d2026c25704a201345c1916b001e13a47f189a10692392a020c02d156a010404a87110ed20b8204ace4b02ae0d4a020c02d156a010404a80cf9c9602c41a94095812a0104016871105c21a1c1ee852f0ad23fd47df827e812b01040168d5b019e025435685a2812b2ad45eb8681230e1c442f580b10321010604a8041019f133425f8682808300b404a8d5b0081025629985370aca202c73c404180ce024c01680670e22177c71385a30a6614dc2b28e78805b002c0168347068a392c7e58157016201ec0cd80951afe1a0c02084a5126a12fc29b40418eba132a016cfcb0082002c08b8e4b0bd60d0c01683b5012a1a1c1f0849f2086046c2dd402d8ebe045c72583430bd6002c003802d0d0e1a1436080950d120eac6a6802e805b001c08b8e4b068617ac020808d0706002c04383dd093e046c017802d0a6a02f4242808d270a25bc3e68748805b002c0178007065215a43a4802d11d61cbc44086890d021ae4360832d1cbe033a08dc3ab07520b5a08bc75f0eba002c26582e100820e0c00381170236156c1da81f6823700bc0168bf50d71045e170800b01a203dc05d842f033e046c18140e58152042c2b4873101ed02a62ad8472812b1bac88040419f96013400d83830016132c1dc91010082162c2c784a3062603dc2f2804d0016073c116830c8083006c0178fcb01ca001c8b590ad0f0a0d549ec400b85b204dc00580951c9624ec0204095801604dc16c875f022e0c7c0ec866d012a41648b592dc812b002c3af82d9026e1c4c0a48195022e0c7c0ec866d0152025418e81df02ae0f7c42241d9801607640cac149022e002c16c81370e2617742d081950bc2178c0ab921b0fa61aca0cac00b00361d7c003813705b21c4c08b85e10bc6055c017804d07060e8c1848b7f001e02ec4698fe30a5a034c5e187331b5a0d540fe4149822e466418f800b0ebe0b6409b87130aca22e403082930292))))) (q (q (q (ReplayFast.packedGroup 6 0x1e003805f02e22f0c09a835505b20e9c18b831d003602140408b3d055e0a8410e80170c0e04f43278445000a006c04683271a621ccc62b88d30222290209ec7070c2a130c09e850508c2154a09ec4c308de1412097c2d9074e0c740978125026f0abc098c7d3234504be16c83a706a60c7400d85e303a600540ce838c824b088436d824d0c82468c276918122e1017e1d382d90036017c197834a80bf017c1d382d90036041c15591a30fa604042f08da2820f486c12e80610f01017e1d382d90036018c129805e80c747fc00a405f800e017c8d18063020604ba031c00700be468c0df80dd00c61c6c4618b650e660d545d586e10332003a031c005003602344958a73149e143c745886517da20a43ba857b0af21a4c32f884d1bce02ac1b8405f800a006c06e808d0a22017c52789f517ea23645f68e8a80bf006c046871b11822fa4745805e800f00141d382d90036023453c8007026e468c031801504a6076c288831d054a2942031c3a705b2018c18e8107214a486a083c2d9074e018c18e81372346001c53a801b026a041c153834b02e2005c05882d9074e0c7410e8a6f010a080c3e98131083a11145628625112620a40924131800a29e439088c3105204946989022824b006c04690211485041e16c83a700c604dc8d18007001e13b41268f2a80c70e9c16c801b0262001406e81372346001c53c83a705b2006c0428333054e0924435813d10e241c43c0806302e612a40a38a51020e33940928f6f1485051e0028a79003602342a680fb13ee25fc4e28a43018e2aaa09ec01b074e021419982490702001400d83a7010a0ccc153886b01ba29e40bf814701ea03ec0928f6f0279051e0028141a04629e209eca5119ca290a09bc007074e0b6409b813d0282486c15583528283006c3c0806102e237844c0413d800a1b0453c83a705b20c741018c4d0dde29bc59c816c826f001c1d382d9003604dc00ac34b002a0d4a09bc007055604be370800e82430b2c1b84007874e006c0418081024206840cc83332346035c00381e30dea1bdc3074121874e0b6418e8121234646040ce89928243001416c83a7063a080c53c8a750d8204843178deb14de2ce492741218db60b6400c83a7056e0c7208dc681012219fa08bc005049e29e2086c773115d0426002892b143e29cc09e813906e1041607b8ec90e3603e600289c3121629e207bc9e513062882073c31d0406375a054cda305b2022c05d815702a2003c1d1831d043a16ec8648550810f29f44e3855d010e283c16c8eed1a6203ec6d184ed07c6022c06880bb1fda05442dd408b85b2077c55e831c810f29f44e38375010e29a44fc82c5011602f42d889e0811729f44e380951fde0bd404540958e360dd2045ca7d138e3fbc6e48263216e0fa42ae8fed13f2021c5348375126623044658a9f1102022c17080951d0a0f6c53b80dd01f2153c1328b350b76134422f408b938e42dc9388a7d138e3fbc0ae90b707d2167404382f3265e1054592934b14e1021e1ba82f30aba27e4162871b11862e5c04580bd1fba021a045c0050d620a542ae8fef216e1024170815d265e02ec0a88b6f1849021e05e80d50d7a1d0429684e51aa90106213850f10b100be1c58ecc805b23bc2be40058eba0012005c01b011900160028852800f075412f40058e2a07a4045802f11ce23944038d0916ca02a40028bf5005a0024344800b010e0e44003804113e227ac35c8295139213745614005800a002c0438007008236a451e81c507ae27a2054cbfb005f0104005802d279d001e016875d005e010400580e726921d7c05481bb000d039e016875d005e039c054875f000e002400586c30eea23941ce40e78ebe001c01680a90012002c3ae802f010e0e4489740cf8e264cbc8fc40a98ebe001c002800b0152010451e8b2f0082001451e802d147e1d748c9802e815302a400c85e10812193476d40a9a42e02a4987855b0a6a4cbc170800b24ce10da054c0a905c2156c020800b160a154c05d84ed01a2060c22240a98ab6010490b80b120e218944cc404181521a2406785dd00821c742048312819f02a4016800901150336614819281531d7c003872f11a62cec00580870eba2fcc017404180820014045404181161d74020404d8bca095c02e84c10dd100b63ae875f000e001401680418016021c0178bf311ca2d945fa89e8806f0f3c25784d2805b01047e58037005a054436b402d806e00b472585eb069202a434283dd009a356c7de404d806e392c1a485eb01521a141ee8499090a3f2c0268135133e023402086c10b461d64017857d219e1d12054cd7f008200dc0a386d6806f010437a802d0082045c7258fcb0152039c06785350a6e03342b48036819f101404a8066806f15940268037001617ac0848e4b00821b0401685270b4612644d484ef08921b940178105019d039e7e5802d0082045c026808d0152392c16185eb0796002c05e8ff50ad203dc086811b04a219ec03384ab080a26a455d86d5083a1b0401780870a1e001c38a874511ce23946a68cb117da1f1c414827524ea151c2bd85d1177a039c0b2896a823717ac1a78685160e0f74297404d809a2ab2086c03713d600b42b480f7000e002c9c2808681ef0ab4066c73f1b9209441a740a9805a010408b85eb1f9600dc00580a902fa03540ba81210212) (q (ReplayFast.packedGroup 6 0x2b4c28891b52346087c47c405f800a00cc36a807b05ee179408d805d02b612143ad805f202223e410f8bab06aa02dc53c856d020d02de019815b00be12143ad801b011a02dc072ca510e2e143c88e88c2815f02bc09f405f806601ec02e86d502b6179400d86990c9239a421986f322820b8425d805e816f00cc36a807b05ee179408d805d02b6404447c821f16d22eaa048cb9726563e4a041c00514f2287c08385a916e901ee002875b003a01a61c3804da65a288453389df0e2e230c5cb893f13ed00ce00d86a5009a00cc37e84c10cba25dc57b4033809a1a243ad803300d2408c6298069800a29e450f8ea1138500ce002801b011a00743ad8689009a01ec01982f31afe043c034892b14f2299450f8a6d149e1cbc1ad85cb0a1e1dd46a188d911a61f1c0b48865035a0b5470f8e8b01d610a43b687b080d3314c0af8a2114ce294453787171166143c2e588c11196489c8638be911020b547388a8d03e2277a019c06918a62884528850f006501a60028a7914ca29b452780690b96143c732407b800a01346bf86890eb6007403d8091010629b4002804d143e0074532868909ae27d2041c10f02be006c046808318a624bc5108a67141a02dc01987170a36145c28a88c3059a2e5c4fb8357129102de5108a430a1200ca041c0fb11621c4c161814b016e03dc00d808d1106020c2e58a66816f157406a8e84812f32fc4d94091800a1d6c34481410eea21f44618717011300146d24083a18e36542848a4280f71724344875b003a045c0028689003a1cbc46c8b890e3238dc532404d8d12020c629807b0dfa1b546bf808915a6020c0af86890eb6007400d8a67141a024404b804d14dd025e4978329003602344fb871911862e5467885cb0bf623343be88c1153e20a416290a303da07d442682110a2e22dc3e187f10f0e0af42578c69027e15f2048c0830d121d6c00e85c9049d01ee0418d7f0d121d6c00d808d01221c442f685eb0bca19cc03d835307060e9c3798c5309a21c6c4978a51141a29bc3a7868a81230244041868918a61d6c344801d14ce29bc2e5811681231b5400d86fd0c6e107404186890eb602346298d8714a1020e00283291afe057c344875b003a1b5400d808d0cae29e4532872f11b2234c46e88df0ff62fb440a88810efa024404185c90b96173c5368097149e041c2bd80b70c9228c47b88edd09a502de00286d519ba293a04bc005003a299436a875b1afe29e400d86890e5e23643fd88df0efa024404185cb14da172456986fd009b01343ed800e812300140af801b011a143c5278089000a282c28a85170a121c344958b2313ea1fac04b894903da07d40da88b711f5020e002875b14f21a246bf86d51cca020c0448c47141502268d183bb05661442041c0050eb629e400e868900363994046872f11a620542bd80ab020e237444088d9111229941948d7f02be195c01b85f880c71a540c3403394de28340fd8a66803b007404182570daa1a7c2ef867f00660eac044800e8067007404186d50d3e0bdc2ef867f012200cc1bf861280671b5434f85df0cfe006c49a84e92359007636a85df0d3e19fc019801d090a1d6c00d808d0e2e230c5b288290af2143c99f4033803a177c36a869f0cfe1214041801b0eb602dc0888063010a24d4019855d01c900ce00d808d0e2e230c5a18b65105200cc2bc850916ea290a031c6d50d3e020c2ef867f0222006c288875700c624d47d540638daa1d5c34f80830bbe19fc088806309ce3da469892ab1f55044656982f704ae003c2888110816f1b542ef8083024a1d5c92d86d5024a1d5c9bd869f0bbe19fc04188610c1e184c788864f016e4aaa092c75b003a020c28882571acd0076002801d13861d6c0da8a791a8a27d200ec5df0daa1a7c33f8083003a018e327801b00c612ec26f898d0949018e383829f1fb500762ef86d50d3e19fc03180051462121400d808d149e143c00e8a6d18821b74083c00500360234527850f0af1007612686410039018e00286d5010608cc0318a0b0eb629e4083851104ae0a9c50f806904c20e141ad83311006204a083c5df0daa1a7c33f8757020e4dec02d83ab05ee003c088c49f09ce0a12083c0050daa1d5c3ad8a7906b6282c16683830e66234c40783310466020c53289f50fd62772041c69f0819018e00286d500360234518875b14f2018c3ab91a31dda287c520835b0e66142446c885b0a3e0fa47d5805680c700143ad8a7905e61d0c4958511051a27744fa8b230e66350c5b188d9036606b440f887d0ff63b742df84f90f221e3c37188191daa0e8423d401788020f9a00ac007074e0b6400d80150102018c18e8b3d054e08741a58353196605c400b4063800e018c07d80831aa6408a041c005000e018c07d8a791cc2106c4e14063802a006c04283a706660aac098401585b2006c1d380150106332c0314083a436041c190401585b20e9c18e801b010604440ed801506a6067437a91a28223001c041906505b20e9c71293bd0695020e16c83a7063a1c4c0ef82210c56179c319862f234645c4271805f9bb21c1a003c05f05b20e9c18e80071c1a260415382d9074e049418e400785b20e9c02f831d000e076c15383412435001e16c83a706a605c402f831d00362f0c0978007024a144400c8deb03a600546ee86150106155c2a884630889) (ReplayFast.packedGroup 6 0xdd4347868d005a042400b83930e9623ac4408d1506ea0e4c3a588e5105223b43be879711ce04b45de80830ff6173400089730ee21e1c3e288b700de01b2057c111177a020c39a800112e622dc3c3406f82421f1a036c06d0cd608ec45b857d04461f1a00bc1090be205a4048802d03860dd4096868f0d1a173409d812d0e8a2394414848b00de016c5de85790afa005c28b81b3015d005e096848b09a21d148d088e509f220a43cb80f70af215f4335850f026a08cc05b819f230e08c41a8871105c210c400b413b821204ea12ec1b3035a259a09dc1c306ea04b43478bbd1746117a09cc2d9027104260e1812d0d1e042432d83750d961b245de857d105221f422f4139950203ec53f8da2821304b432d81c306ea1b2c00286c9005a016c347868d177a04d40848383072a056c46a879501061fbc37181b306d2058c09c857910e621dc3fd877d19d6448a09cc2d9177a143c45b8da3016e06fc0c2921a82130dd45de874911d6220422f402d83860dd49c581c306ea0e2c194812d0d1e1a342e68bbd102220a409c802d0cc204ec084402d83860dd45de812d0d1a1a3c09c8797105217340164139905204e2084c57b02123bda09dc70d0aee0cda016c66b0af208fc28a802c82731b24365865b0afa04ec09c8966838717c43ad81688213016c1698108807320a42eb8829109a408416988ee800f001c36d800b003627cc041875b13ee1c6c0e188c316ca4cac9ea86410bba1c4c43a82e0800f006c04180070eb6354c4fb4007800e1d6c9cd8082800f27c400d89f301062414005875b13ee001c12e89e30d261c6c46188c111962d9454f88810e660dbc01c825f0e1a22dc1078d2f05f1097e4148215200e0b441b8824884bb020c62989f6838724140e189ea81e703cc00741c38a1e230c0e186910ee9094e2848ea2806b192401a410b8bd6042a000c2c90001093e2f887f484931c342bc40359e8200d208dc2f7023508f62ba85a2846b15d42dd42318aea12a2116c5750b6902362c7808c844b1624046421f8b1602320abc157011908062cd808c83ff160c046414f829e02320aac155011907f62ca808c83f7166404641f78b5602320f4c4a1011907962d3808c83bf128c04641a38936023207fc2c701fd011e28781a2803f007c0234001800216ba0edc2012081006600c828e818b142406240e981d20caa0ecc50904690756010881a828b052c0a2416f879a05ba0e9cbcf12b107460118950839f00944a641c58bce471a0ddc2d9153906de36d826083431e7c5de419f8b3a40ca0aec2df02b9066e1ed87c8833346443a286c1211906562c8808c83271c5c21388c117d217d47c186cd0d9e1c920c2c7110bd208742f38184832317842f18100830f06d42e2890f07910616080831c83070d5c9834005800a3df20c0c00506d905fe002823c82fb001415c4179800a265a03fc00500fd05d6002842c82b300140ac416d800a3f5202bc00500ad0266002809882d300147304165800a442a0afc0051849056e002909a829300145914147800a4ab20a0c00512d104f60028c3282630014193412f800a2772096c00514e504960028322822300145054107800a1d82082c00514f103de0028a3081cb00142b840b7800a293a048c0051481020e00289f480f700144e14069800a29b2032c00514c9018e002865480bf17943fc4055800a006c3b040379a7e16143c840338a0e1ccc6a188d911a606d40d6885b17da2cec48a85210a823e045f9801d8b0a02ca00dc05f00ca00cc3ad801d0daa00dc2f5867f090a015400d808d01ca006c046871711862e545f2806280ab00142f5867f093e121400c801b011a29e45328a6d149e041c04185cb0a1e21cc3f6811b0de61f1c46e82c321a100de002806500be00cc3ad801d0daa006c046807b006e29e453289dd13ea1fac0348a0b05ee01541d3822112d100de00d808d0cae1c5c46188cb172a20a4048888117ca0ca417b809b00c6299c52892e70b82172c28785790af617f40d9803680c7230c5b2872f0e662fd493a89eb1b7e018a03ece8b0a1e029c7b887cb0fda15ea03dc00514da248c5378a611496143c38b8c5318ae230c46086970d2a0dbc4148be90dc6061c2bd8f7111c5019600280330eb61b5400d808d00ca01f403d825717ae1a0434183550e22121487f81350afa21cc3f68b8911ba1c643998a7880d300140344079800a01e203ec00500ca021401986d50102095402f875b003a006c1c183a924ca0a8c72985eb094a12ec38387530caa2d5c997810480cb001402f801d0daa14443ab807d016e003c0cf806516ae1952032c6d50a221d5c03e80b7001e067c019801b01ee450403284bb025903de36a87570de6017c019867f0d0645143fc8279183e1c1a05bc00500be00cc00e86d5086a139c27086550d061c1c13c887880fb001436a85110eae0e0c02f80330eb602dc03e82f723461bcc2ab80dd01ee17ac99782ff08ea367c0ff40f780661b5433f809301ed01f636a85110eae01f436a875700be155c184830f0e2617b423240f789be21e205bc6d500be00cc3ad801d0e06349405b407d80fa0ec205bc0050caa14443ab838316ae153c03e80dd0ac2003c279849f020202dc07b8a6f13be08c450640f798b20bfa05bc00514f229944ee8a0b0fd627d202fc0330daa01ec17b805d00be))) (q (q (ReplayFast.packedGroup 6 0x16e414341c3835a016c096801700ca04dc0da8bbd0d12208440e88250ff62cec440813b038635840d4413b8e8604b40ad845b0275070e0da882700d2054c69c41ad825a00647e8838b06ae207c40e88111676406a09bc7430385038e1aa836b0e82041200cc12d0e1a006403d81b5026e0dd40d6804b00b6088404182c502220b2c164812f002e01945de822b0482116c03480e303530d9c1b4805281c706d441381a90726038c59d889101be099c4c84241810606d45de8149093a2fd421288d911a6237c1ca87b716761df45cc80df079209ac3cc422b8096016c03d81b506ea116c00291a084431a2425584b509621a4408291870e8207f42e18fe10af106b600c807b0122020c3868cc6826f06b409b80190586005c0328083058e016c6d183a7032205a60988316826f005c03282c302d2020c16281110e2634e457185e1045604dc110422b874e050200cc01700ca006404881ad045609041618169074e1c4c2ee85e10bc603d418e8221055e1082120c2c30aba34c477680fb09da020c28883ad058e0c7402d82a7002a26046d1918708221392115c1ad002e019400c809105860904115855d01f647e438942418032024400b80650d120a52115c0b7035a0dd4386801700ca04b407b8d9b00d2116c0b4c16900b506b608882c50105006600b8279020a06b41ba801905860194096829f0482098c137827304d208ac150885716763de469c806885431c34344851f07d21c7c0348f7911da1df4419422b86ea1c2c161812d0706056c1c9839501f604bc18e8083040604cc16482cb1d7601a400282a10faa08aa150cb3b112222745e586270cd60f4c0ba429f8e1a1c2c161801700ca04b425584b1096e147c42b8b3b113a34e403480051ef2360c335838300b60a5e1199187069509061ba82410e1a2ef434e8053114606cc15088e711da216c3be852102d60f0a120c375177a0e2c1c9839501060b2c164870d0e161a7402988a3240a1f843f388d50f22215c1208489113a19aa13cc1ad03871cb408341ad80ea020c396870d0e16425408ac2c500b6005408840758eb6041200cc10f00ea020c00b8105016e1c3416180650d120b1c02d8115109e1d6c1ba80d9035a0064473885b17da14fc26a897909f9006669f87490e8a16141c1800501be1904789844d0032181a0d6c2c505961d6c1ba85bf016e1c3443f887b17da2cec48a8c8b0039036625a84b701b216fa08ac2c5016e3cf416582c9020a1c3400b812d177a1f9c08a836704de06b43ad8374835b058c40e81c3072a06b41e241c38f5603ac46a907e82c72cec48a8036822b2ef402984b507de2f4c2df405380a6229c34e4075816e1cb403a805b01060b141b58111006600541ba40758e160b1c785401d8e1a02dc00e854080871c343e78744805701d40ab401780561c3413c8017025a070c1ba868f0d1a010c04182c905961d24473885b0a420b9c17480c9039e4142021c375025a020c3868bbd05920b2c1ca839300861e443719205168621f464c40438d921d1447388e510b61e5c902878d0dc61fa43f3824109122baa015c27900b6005c09681c306ea1a3c34685cd177a010c034800502c6143428380b7052e0e0c0ad839107260e5416c829f00f6020c0da802b018e1ed4472811517961c94078429f81f60c740978083040607cc9728d28852f005c0b1850b0a1a04b42e681c306ea09e40218069000a04fc3478bbd1ef2239c4728d090f2e04bc7b38d29175e1dac3f28847052e2bac26c8c6c82c7070c0218375025a3b04034413f8a123b02021c279002e04b40e180430a12173480a850906ea1a3c34685cd177a14843e388732042058c3b887c5027d06367a0807b018e020a09fc5090f8e21cc47385792042196c04f813f031a1d32021c017025a070c1ba868f0d1a17345de829f016e141c3e3887f11ce34fc64c80430e890a7e13c805b03860a7c1c1806d02b50a7e00b81c306ea04b4041829f1a5500ae5a18b9700550a8669f88d50e8d0a7e347868d177a216c3fd829f00f600ae0638f1d1a2600ac37185f710d2148a14fc8890b9a00d407b8c5b025d0a06140828f07461b7c0c28f4c851f07dc0f2800e851b04bc8428f4101ed060e088839b0652060c72a40298052239a13cc1c3009505a61638082802f17c40b48091025a070c347868d0d12005c13c82858096016a141c2251f1e023213fcf0910c64cc410f427983fa1d041aa83750be204b48c38379005a01ec08480b7046203dc11d82650a6e14cc7a18405044a02346628275a4f205540ab86a9199e09c68fe815e84cb0dd405e82611b46056c746825e84c317a42f380d084bf020c6478110847704b403480050b0e3812118c567171904260fe83750b9a17c45de855d033e3fbc29780f71e86101411280d103ca07dc007828d00de01a45e88e051a6223b46d9815b0efa09741e1406f8bd24982016c375005a0e0c1ca839302b6042403788e6821307f4096810900da04ee702806882130b640968e05027601a2037c2d90106043c0fe87fb1a1240dc03780b7021204ee6d185e90bce055c090d21b0fa6087a084c12d0b9a01a40028e051642239407b87970c7e102c24285370cd63efc6fc406f977a067c07b806d00d200146948baf1c2e099a036cda308fa17a40c285e703ca055c06b402d9d9a0dd200bc12d0386) (ReplayFast.packedGroup 6 0x29dc4fc871b11862e545348a350d56294c49988cb110223045f48b970a360b441518355230e12ac09380bd0a66039408780011fee32647c0896a824f09ac534411f8e3623343be88cb110223045f48b3b11862e543968127045a1d143a486c10706047c299853701ca0fa47a1810f04920bcc169874106aa461c255840509860b5c14b8cf3059a08bc0c985fd0bf209cc1748269087a381452542d785b2368c2f4862f01ea0c7410e8635048d0b4e4838da284931c6c4608b3b11862e54159839d22f617342fe8e510d121d041aa82df05d210f41db411f8e36230459d87450e5a02f4124810f01aa0a8c1aa91870956047c1f482df05e60af41178192849302f438d88c11676049c3a483830e8a1b04466877d119622045f488c310522e5c5ca872d01ca3efc29783e904e20b641a68355230e0de42558729203e486c04292a105360a5c67982cd0bfa17e40fa826905da196c12442718e36232c5c788fd11822cec3a48745053a22044618b9705664d441ce89110d92117c59a412785a22e4c1519187024e14cc29b80e51e860a948c284c3044a05dc19d833f02aa055c93c87d30f3609c46678dd900c61c1a093c2d10546461c25583550e5a02f4169810f024e0fa47a182a5044a05543e9800f09a20b7c17982bd032733cc38d88cd0efa232c44088c117d22cec4648ad911862e5c5ca923b0bfa1e242c285f904e64bfc13482ed1c0a1c341658a4b19160b5a093c2d3023f043c38d88c10a5e047c09382f105e60af45bf83830636080c38d88cb110223045f48b3b11922b644618b9517ca48ec42487890b0a08bc69f910325fe064c3cc8ffb14d60b2c29442f1821e02f416fc71b11822fa459d88c3172e0e745c287890b0a1b2444f82ed0e1a0b141658a01072a0b5e059854085a703947df82a50a5d0b460a782a50a6e14bc06a80e4859f3bf44f242cd93e6279c4f589f10a1e366a160c375010602dc02d816d058e1f4215ec2611b4505ee0bd81710a6e3d0c04642bb8e820de48c38fbf0a56407c16d84cf092a003c1d281a485733d0c8938684856f3d8c11242b3913e1d22157c5331f7e0abc0bd83770e520d8a157ccdf0d8e01841b142ad9f7e0a92155c37d170909fe13f8532854b0234784821e85472e4c3a0427f850609fc29742a19dba0a7e12e85c0852f28ac5248d8914c10a1e1be8748850329a44598a7084f344cc702426f8dae45b2135cceb13c109a6517892706b1099e30981e7196d090e0338dc90a6605ec3a0403987161d3401c88e50472328a120c4010d6d08ae2e4813d0d0108860a781ff1c52055a0ffc1df0bd619fa0e8c7110bd6055c1a841c38cfe024c0d18066835b17743ed4197829e065a0d4c1a30449066e0a7808c8303143c3a28585191643c47ae89a4827f283400a8a208253461c1a640f982ae087a06bc641049a37640cd8706807314241c5874d11ca20a40ec8038819f1774320824280f30fa438f40418296060499a40298ab234c42188128803303dc02080b6802f04b406b80690ba600a41ba800b00321d6c0828017016e143c3d088d317ea020a00bc02906ea005c03a801901ae1a24032875b020a03e409f829500f2157490b81a905c2033a09fc75b027e04120d4c3af0106052448c413f80f606d46a2808281f301943ad8015020a016c5ba88d90f6e0d6c09780831abe079c10b83af01ee052c099807b01f204c48758ef2826734c48588eec80eb00a41ba8075003200a41ba80d70106002c048812d00d2174c1b5825281af005c03285dd00520dd434486411e2606dc36d860d049a036427080d681b3086409940d788c2131a014c029010501c62ee864107da1832014c0d7002e019432085dd025a0064014807100b60364048813f0a120c4c46388cf03ee090a09fc0d9012206b442b887b0faa04fc47388e51e5a1f1c41485db0cbe0194320812f0bba0244625857900f60a0418288c701ee06a4902851f1ec214842df845503a243bc0ea413f835a1f5443d885700ca190409785dd01222ef43a287490d823ed443a86390352080c902851c81b302445de80b70a0e03640d6885710f6336c09f858d0b7e3dac3a2858501be113c32c8858835b2cec3d086590e8906a603286890956104c306413f977a267405b413783fe055c3a085e1080e461a06bc00500d200a4048812d0032005c0328b4700b606a406b813f05b2368c90b85e10322055c09b821f03ca0a3c0b291d6826f00ac0d68e3a81af04bc3a1811102b604da015c2d91b46485c01582a901ae0a3c72c8195086a24b20d6c1fb230d06a69b380b6826f0834718811080a71784204860c8053005c0968019026e014c0148069000a38144738d0917da201c2e9807b020a019434481a9035a016c14a80f703861d048c384111dc62f7c05b41c381ee07f46c480b70aba368c07d91f8835b01c404141a98e86056c0888ac3025d00a609b8105002e019434485dd005219042dc860c8053016c0418357071617743448ebb0c82079c306840923c21d240148110827703dc5de80b71fee3b744774053810606d409b8105025a1d0c00c801700ca2ef40d6805b038635a40d48cb90706056c09d82d908b6239c4728069000a1fec3cb85d30442319c029422189560a5c78c41a9826e04140d6805b002e01940da8bbd0d1206a407184b51b92468400285dd0c82)) (q (ReplayFast.packedGroup 6 0x35ec6d182d9025a381403485e70bd2040404240bb836a0f1c08840858e920e0c0b44001969e0034042855d0e920e0c0008da31dda2a0409c91f6800301bc3a286c10e9216140068085021e146c1ce93cf113e45ec09186c90b9a1c5c0d088c311962e545cb88810d563b7400080bb216e0fa40c485f90f2a22dc2f940bb8aba02f413080d524c21c4c5c981c510ea0b0c38282ed23de07041aa828a810b01bc006871b11822cec3a4838301e6368c05d80851f7e067411a84d101ea32fc4da40f58e36232c47e88c1167616144408edd01fe0b6438d88c116761d241c185330a9605a2042c2d906a6078c8c0921b010a08d205dc00d00de1c6c4608b3b0e8a1d241c180f31b460b6446588fd0b0a220423e92ff045e440c76e80bb01ea03fe6e485c104c6097207ac71b11822cec3a292370b921d241c188cd0efa232c44088c310522e54396853707d20f7c59b85f90bde07d4134865b03c630742be40bb85b23efc05d835303c6486a079c71b119623f44608b3b0e9222044618b95073a227c8bd81231dba1aac5f98677136206c437140e59b4611f42f383a3074a04048da85568183123441140bb85b23efc04283a3055206143fc8379203e155a037c00d0e5a01bc054c375010f32fc043406f801a07f400c81f7051e02a40378065002e04b40b680bb11ce23ac44488810112020c0fe8fef1dc603541f482a30bfe0d548c381f50956042205dc7450e9200141c180bb02b502a60fe825704de1a840d1918880df00340fe801903ca07dc38d88c1167601bc29985370a963d0c152819b05462e4c1bb833f230a1c4c0548157038e4d349e7406f801a07f438d88c1167603042ae8ee301aa0a8c8c3840501a201bc09993ce818307f400c871b11822cec3a4838303ca3efc152808d0a5e152c0608da300da022c1f2804081831c6c4608b3b17e6078205dc1851b45006615b821f044a15747df8f430a6d00360068019005b27e41ba8a2314d21c6c1ab88c306ca14f200cc019001a00b435080bb010602dc032805b058e0d5c1c58cbb1b3a23946c0822a817700b4350800d059e1c6c46188c111962e5c59d8be911022ca43a2874925624bcc14e8edd01760d9417582ef06aa05ac3a08dc91e660624131896681770b0c38692cb058e2b04980402d8032003416082cf0e36230c46088cb172a2e5c59d888116521d143a492e90b0a1b2495892f30d560a8200cc00d03fa00b400c89f906ea24cc07e8a2314ee29a4529871b06ae17341c488c311963fec8638b95172e2044060888107d2144c62f85f903da1a3464c80fe805b07f400686a10e820d546ed817b06f609f415c8537017a012c72d805b196e279200cc00d050a00340fe827f01ca1c6c46188c1172a2cec00c853707d21d24979804b049e396c2fe401983fa09fc29580d5172646440dc82611b9a1102006c00d03fa372400c802d06ea28d4529871b11822fa46c48a710da61794049402d9b92094417a81fd003a03dc04180b700ca08ac287873502220b645608e270c5a01a200ecdc906ee2d3c3a287490d820e0c1ff4019801a372413181fd003227e41ba893314ee29a4529871b0b9a143c21e88c311960b24165882911022f642bc85c102c20dc200cc00d02ba16742cf81fd005a03dc04180b700ca05b4287823b0e6a044416c8da30bce449c04d80190a6a039408780f5017604d42bd887310522fb43e3887d11ca43cc85c801c80330af403d8019036a0e0c8cb402d801a07f46e4837704c6146c38d8b4f1186232c3a28749172e20a4440838301e60544087802d05b20d3409a857b0afa1c3428b850f0a2a136c43389eb144e292403b8edd0002208a016cb4f0e921d1414e871b11962204159839d024600b40d086c903123b742e0879902ce1caa0a8cb4f0e920e0c3a2829d0e36232c44088c117d2230c414832901ca0cb429a850f1eba32041f4857b0f3204d43e0834d029a0b6413840f3801a2d3c3a483830e8a0a7438d88cb11023724131859d0b3e02f400c810f005a0af488180b5045e0a82016cb4f0e921c6c46588811a5e0b7a00ccfbf1fea09da006c02d0d421d041aa918706f2047c00680f706ea020c05b806501e602f429b83e91e860b740348d890b96006443282e9226103ce05b850f010603dc07982f305b22b040348d8917e2172c5f7884b003221941ca83930392084c5cb8cea81e7097c0888d190fed003608f822d0e3623045f4800d146a294c6c4850f14e21b4c10582dd05ee049c20b8f4301a214da006c71b11822cec3a4874507061b0455a812705c20034299853701ca3d0c2618e7905ba095c1a08447017613cc079400d956a034400641278bd6126433f400d81ca00347df8ff5203e14bc0d28f43098639e416e8257088e091a08fc1a3011a02c611081550dad00b608f80f706ea020c05b806502da08ec016822d0a1e1cd408882d91b46179c2f480b10a6614dc0728f43224e241c07a84c30e8202ec19d81510d520b5a058cda30bd2179c16c82bd12f6034c058807b1726038c7668383063a087490d402d823e0dd405b80f700ca08ec04182d117260a8c0719187005a01ec13285330a6e3d0c1529185044a05dc13a411f8e36230c46088cb172a2fa4440811f13f224cc53b8a69146a294c2e686ab024e3b74745850f087a3fdc05390450ed632643c34127823e) (ReplayFast.packedGroup 6 0xa744148cbb1a7e285470f850f208a02a40458180805b1c6c4618b97001a230459d81fd03722ca40008be91196220401d88c915b21d243a28e5525e61b04179805f25e2172c35081ff0e92161465d8395142a4abc0168795021e159c3d78f830a6609640df80d080bf2b040a581df048100ee0fe827f0ace00b665d8d151365006670288e711120222006c72d001a0dd4043800d14d20254465888111822fa44618829172e27e4000844d0a36294c00c850f1c3e00b453b803b05b2082c5388b1b0852172c04a88cb1102230c41488c1126627e422690450f42023c165805f1046271c42881b5253a448201dca531c3e143c499844d141e0b1484f85c10b7e06cc26a8299095a15e2016c3751c3e143c4148a6912661734822884d059600b45388b1b0852208c3f38851105616fc22b84fd0d1a0a02016c9330c2e26f200cc1fd00be07aa006c00100320194006819f0ab2461c01684eb0d4201a4121825100e6239404281bb00762ea2042c55901060444492812e80e71d243a283830d82107a016c001001a00640328083002e04b40b6802d00e6239c47688890ff6201c3be80851b464714057c0690113221c0974085825a005c0418bbd02b604444b982c506222f0439a878301ba145c5928069000a083c1b88b5480e72fcc702811100d247146d1402d8ab207f402f8084801b00640328083177a000405b802d001a08b428786a100e6239c47288ed17da412c414877d0112044416c820b00d2172c047805f01c601ec0708cb91c3e0e4c12c408f9b921cfc2bd8251026a0d42044c6a1064a1cd403d85c9027a159c23b82f706c501ce35087490e8a4ecc1c1815b0d820b6420f8e27230e0de439f83eb015e0d8a016c019016e01940418001025a05b401688e711ca20a4039850f20961f1c165808907260e542bc848d091605d2044c083005a239c09680b700e6143c3e382cb209623b43be88e50f2e222400b8bbd0652113428d8089000a199c332848d0ed61f9c3f2882b160226142ff82e50781022601688e7010602dc039850f209623944148bed089a185c2878bbd137a387a039c8eb110207f402f8088805b04b405b8083177a16143a487451a7e2fcc1c1815b000a1b243cc879505b2368c2f385e90f5e00b404d850f016a219400ece8b01ba03ac18b810f026100665a780010032067c8c385590e921d141c186c1003a0ffc02f82ae803b067c8c38559003a0b646d1834b03c60d8c03080730bde1d541494073835e2c9200ec19f279e11a459290af0bce205c13b401980320004226822d0e36230459d87490e8a01cc047801d00be0abc3508741230e0de4057c40b0a0606f415d8536811f0a7438d88cb110223045f48b3b118620a45cb808f015e245c5268a49260a34fc3648a4b0f321e546d185e70bd2026c05a870d116e07b42e083bd05d502d64149045018215e2057c29d17d22cec414850f1c3e320448a8795106a02a487886170c3248dc05a904504b102a61e98578811f27ac4f98e05011d01ce38d88c116761d243a2829d17d2230c4148001089a0acc0d0917b076e143c70f8c81208a245403988ad0152195c04586d081534e041ce808f8a1e175c0c0408b8b96096200cc00103fa003402f80190ab202167f982ad0a650066000800d0e36230459d801905b2330c016405f8ace08c4299918701aa0a8a016c00d03fa00b48c38379081608c429b8fbf0e520482016c1fd0546053c1a640198e36232c44088c1167600042268745073a1b240fe8bf3006e213c90584ab0b82461c0d381b50546065c4d8400d83fa1a843a0811f230d0006000802d00020a14000800d1dfa2842006c00d000200642e3871b118623044658b951676220465d81b90e8a3b744868a190d82018c50e8085136615745408eeb09da017c11a80811f9a023c38940858e36230459d8cbb121a232c4408edd119a1df44618b9701160d9405f40638b0a1d1435586c9053d0066000800d015e006403d80830f76016a00cc00d00021c6c466877d119622044608b3b03fa006404280a903ee02bc65d8063136502be0fe8fef1dc63d0c141406383fa1b5c35081ff0e82052c1aa8ac100c6061a054c28f03fa09fc2a585490e36230459d91910e921d141c186c10535021600681fd000235d41be80850106016c088835719762c0c473807b0ff6358c7f7408585560006000800d0e5a02a2037cda30bd20392000c00d000203cc042806f1b46082c2f5813280df0034037800101e60194042855d021e020c350811102b62fcc16288e5015e12ac121825104563bd409740af810604445f988ed0efa25cc16288e70ff61e0c5de851b015e1b8c2e4813d11c6024c17b810b0135021603d80bb036a00ec6bd82d9010903ce00086a1001a03cc2ae87190f1223043608b3b05ee1d241b083830e7e0ffa079c0010d42003438d88c116761d243a293b307061b0420f91870956049c170809b01e600ec0b440f38e36230459d874911fa227c8bd812301e62fcc4d840f38e3623343be88cb1102230459d808b836206d464a803700ee1b8c42081f51ad232d2000c06f001a146c00080f700ca005c096816d01e6043c2ae80f51b463bb454080fb09da0f8c11a808b02ca18ba07ac0830222056c5f982c511ce23a447687fb0efa1e0c05783f5090e13ec25c40f38002003403d81b50176)))) (q (q (q (ReplayFast.packedGroup 6 0x2fa44618b4305e629349ba8507044e3484748808f9a7e213406f80a70b8a06d4059408d9196220464c88c11676230c5ca8e050e8a34fc49188d5009227c2027ca3f007b3b8451e403b8e2e013c01d8a63007a230459d8cbb0e921d142c28d3f14320e0c364806d13de230459d8cbb14320b64465888119322fa44618b9705e6247c524808d1e4e043c05980031316275c0f7883e807b2d3c8bd403b8e2e013c01e88c111962cec5c78cbb011e00043a4874507061b0401d828f043a06140e28423131d023e4608617011e293459d87450b0a34fc3bb8010811f230c5a180851196220464c88c1167632ec5f48b950b9a1d243a285851a7e0e0c36488d50f1e1ec4047808d05860b648bc8a14811f1734179810f011e01244f5408f9e4e45e405380ea811b23045f4807308ba26e2039cf2701ba05a201ec71711822cec1ce88cb110232644608b3b119224044618b43172a00f42e6874917e6242444f845d136200d44fe804519ae009c17490c6807b000438b88c116760e7446588811932230c5a1808511822fa459d8b950b9a1d142c28bf31a7e0edc3648d4f1e4e213474880a700e602cc62481b50079013e0008a3f1a3a27fc0278b4f000232ec3a48a1300ff0e0c036404f8e2e000451b8a3b1a3a230c46088cb172a2cec5f488810e8a161469f86c90f1e1ec44f486c91226185c35585bf197e3e0c4e8922510624844027844f02dd00ee037807f1e8200ea03fc07f01ba480a024cc850091022e0fd81a880d7024405b8507198e011c0fc83f700d50096990920480471a9c340867f11ae4aac6f84021804a0084011911b12090226810828900ed021e0d08904810b2de448b40738d1e058c3714039825a174c00b8bbd0071017e5ca8b43109a4b242ff40498d561b8a01dc113143900be8838a22805b2e545a1884d25922c2a014c5091d21004608686d080031d6c000802d00221a9c2ef8398802300a40968029000200b4008806906ea1ac414a827900f500b60148285000200bc2ef802906ea020c01680691b4604441628939025d00be01483750106005c096803b00b60b1c1c5802f00d200146c185d31e0a2d5447387c7026a12142bb81fd011900be014803b00b60dd400085dd005e177404186b113463aec32081e70fb61414020c38b06ae0b1c175919b0fee0ad459d8d930e0d00be01483750076016c1c5808306ae0b1c09680010e9200bc47388e511d601ec5f688111102051c1988135047208fc09d81fd054a14dc06a9158807700a41ba812d002e03dc0168069000a174c01d8e0511ce239468487970cca121401480690ba6020c000812f22fe187c088841d05b234c44bf8ae3026211fa01dc12d0ba602dc70288e71a122f7a014c75b00021ac40208029052a012c04b4029808200a401d928f1536000459d8be91976464472a8a1b1422177c6c48199142a24b469880968077010438d928f005200ec02081fd00021ac43a083550092376c46088cd16762a7c3be805f00e607dc14781e51976464436b937b04aa177c34081ff04960a9c121855d0282273417d8d7506fa2b0a039c21f044a05c4962405f91822cec91540498e36230c46488c1119a2e5c56c8b3b153e2fa43be8b29073e32ec50d8a11142a1d9c6f484271882400c7fb87090a261b344a186230166385c0e940418076000435880290082103c1cc864f052a085c38885e10bc6012438d88c311822e5c59d8a9f04b6372439f827b0262181c1a883831f5a41c43a483191aed0126312819f11ae0472020c001005200ec020805f00921cb4043404980021c6c4608b3b0d621d243a2804907061b042ef807327661a040498379067a022a024c04900820004014803b00be14ec3a48bf31a7e1d142c28bcb1c0a0e741c191030f2a0b646d187170f5e3f242e485e10322232c04d8133171e22040788fa9138204642e2845301cd01260208001005200ec02f871b11822cec3a480490706368c2f081911d6204cc098405f8d621c6c46188c1172e2cec5f4805f010a02242ef86b10e9201cc9d9838306aa0ddc1bc81530117181c727408580be1c6c4608be9167629c44918a2d149634fc3a280730a1e3d747fb8585230e1cfc3ca841100a6110202fc71b11822fa459d805f010a3814044ca351b12294a042ca4d1b1228ba02fc71b119622044608be9167629c44918a6b145a292c69f87450d923b7464c8ff70b0a269c3ca826306ce37243a0918708223fec029c2c907f901269e18a70808300ec00086b1005207f43a08355230e1044220853705860b1405e82670e3617842f188c11676010406d8a0e807700ec39088c1167606e201dc001005227e439088c116762fcc3a289e315324bfa014c0010022268c75d81e7005200b48c686410bba288c38d88c116761d1436086390c6e3ad406c402d80021904358805308a100a600086b10e3e268c4fc82cf0002004422d91870e82167c293852d05fe049406640018eb60002006c1b301450006006928f000200341424001969e0004006802d00761d243a28e5519764bcc36080492322286c7e6871911862e5465f89b30052396c45e4049964a36e421c8f410206333c11a81010092391201dc001005a00345a781fd1fe610042ac853304fe395402f8fcd008100b60068001089a1c6c46188c1172e2cec5f4802d03721d243a28b2925e6) (ReplayFast.packedGroup 6 0xb1463780dd025e08340348ebb00ae079c4268d370dce0bbc28380e300f602f405b82011e7e010c662815e805f000c0888bf306e9000e00180190d620004017805f148a29dc38d85091446230c46488c111962d0c4148ad91102148428f90b907d21c7c53885d3200e4b7c16a89e123ea32fc2bc8fc70196122c095405f805e000c00c86b1000200d438b8509118623045a18b3b0a3e01e48c840359dfa284a017c71b005e00d45388003000229142848a7712660ca446188cb200e220485c89f9008f20a428485790076123402987c2806b000c000802f148a14240318018805f0ca40018035005e011c5358b4f007b0f5469f803c807714245a1803a808f2d3c3a285850d9234fc3cc803d8e362aac3e088c3029a1ffa01ac001005e2b9c3c4402f805e0b6400c86b1000219042ee871f0e36230459d87490e8a0e0c3608f4d01ad00be38d88c1167600bc1ce8a76805f1c6c4618b430006000401a8a45141e14240178a71200e0b144fc403580061c6c4608b3b11862d0c0008f31279e00be284802f0031000e0018a77006a2d3c9744035806a006401e8047005500f619480350006000451f8a77124e0064526845b14d627cc38d90271e7a230c46088cb085610a45cb8b3b11021d9c85c87990f2a276c3f1805318ee0914103883e806b000c53b8a090e36230459d80351816287201ac00314ee4d745048019006a29ac4f982c5041100d63588d3900e20b82001c03d0006174c01a801900be4a4c53840638d62361438f403d807a0ac400140438d62190438f8d39035a218c021403d8006174c01a80190e36230c5a1803d00ae29c202fc71b11862d0c02bc709005f1ac4572871e80070064001802f00ae011c015928e80af00bc01a800300ae29c4529893313f21c6c46188c91182232c5a18b9715b22fa44408025044e409c21489e123ea42e43cc879500a631dc3958a8d189d015e529801908b603f48bc402f8006006401780470e36230459d919100573f2416c8da30bc206440ab802b01f20a3c1d191d680571cfc01540479a72033c0a581f702062daa017c00305e600d400c8001005e1c6c4618b43010a23045f48b3b0b0a38143a28d3f14960ce44f886c922f2409c05380b30f320b2406385ac805f000438d88c11676116c3a28cbb02b21b0424b4003806a006401e871b11862d0c5cb804713f20094017853b14e2283c38d88c1153e0b1410888c915b2230c5cb893313c20a445518c771a220e3c3628795107e1ebc65f800301d900be5388a0f0e36230454f82c504222fa449986b114a6089c0178f27204e348421480e9146a24840df864f0706015c38985e102ae486c1a687d30e7e03e202bc7111bfe0b82023ca0f0e36230c5cb80190d62000475d86410e3e079c1f489f91a6e0d543a08c4f14a607744638c2a807b20f401a80190d623aec32085dd0e3e079c1f4871b1186230459d8be9007a34e40d681d710c6010c2018e55026e0dfa021cebb03ae1ac40ca8071017100f65cb8b431a7e2fcc3a28585076e278c3648f2716ee262c0594035806a00045228019007a000475d85dd03ce27a438d88c3172e317c6d18a12806b0004522801d9a3a27fa00cc01d0002024400c8375025a01940b68075006a14240968bbd00d200147028ec11876010c47388e511d60314055885b0f2e2204748851f014240d485c85bf07e20a640e6823702e900d6000809100ca00d4179850906ea2ef430b8083198e01ec14680b7008e3b1403e805711ce239442d904b1052371c4de40579a7e1d142c286c900d500d62848375177a056c0888749182e239c47288eb10b6250441488810a421f0c81090b90299006600e8375006a01a4032812d000201d400c8082806b00740b6800100ea024402b8507016e00d4025805b00de07940b2806c806b020c0488507016e1c341ba8065177a056c3a488e711d623b4444885b0ff622043be80250f06345403d803501ee026476e85ff0dc607b44344057803a05b4096800100ea0dd4039808300c6015c4728cbb0e9201fc02d405780ca02445a18b97109a411402f92050596015c0e7818d122101ce30b837500ca000404880b70106018c39a808910ca23946458f270e8a32ec3a485850d92016c1c1878f05b201cc3d8812f021e03ac0fc809d1691022605b8f3d172a213402f82cb10de17ea031c08306ea056c08882c51b31013e01a81ab01ed007600e8095119622044618001003a29145348a77126632644fc8049972a01243558b430b9a119c434884d0596073c29182e92421007600e8716807720a4290814d2041007601d88c116761d1446188291686000469f8cbb003a28ec53185090d920224290401d8076000400e88bf147d00764608b3b0e8a230c41486770d92213c00e81d9119622044618b431b8e482a00ec8c1167634fc2c287450d921e3c3d88e050b9a2fcc65d87490706232c4408be911862e540008913147a284c4ff82d913d200745e681b5136e3d045128edd00c500764f489ff146e143c7bf801c80771c5c01d88c11676013c5318e0514c1013e049853b11822cec01d800119e6013c41e808d14d61d9c49388cb1102326465d88cd11860bcc69f8bcb0f1e1e544f987c50f621174233814301de20fc05681f50ed6025e1f88b368127230459d803b000233cc027883d011a29ac3b388cb1102)) (q (ReplayFast.packedGroup 6 0x1ea4416800f002a28341628bc91dd21e8498f83fb116e08148d5400f80020132004c001020d00160008005020a020c0488055002e05b4004800b002216f2004c001000a04140418bf511b2222402a801700ca02bc0008005020a020c0488bf511b2216c859807b11120154096801702920194027800106ea041401980b6800b0004002817d13d100160008f23000a002438d88c316ca2fd4000871b119224044618b9716862e544978a3306ba00942338045004e3a44016870b0b9e427c0ea4009800227dc4f3871b18a60fdc96088c30d2a315c384850d0a162d0c66b852502d607c44e4400580024e7c0008013000a316453340058002004c38d88c316ca0014005801b0a124f5448e884d058a002400a8a0c800b1c6c4618b65002600145fa80010e36230459d88c3172e2d0c4978a7d14de1d9c69f801c800b004c62c8013089a003c38d88cb1102230c5a188c1089a1c2c38682c51d22006427580048033000453e8be91676294402c85850eee023a004c001058e2884555800905ce35b2007c0010e36230c5cb886711922dcc5a189df25ce119c2d882eb1912344c4c3898b0192173c74888e3003e09b40ea400580021c34385871b11862e5c5a18b950042003c0028a748027000400389f7233a27e2008c001058e0452007cb9516862d94233884d208e0dcc16581cf05c6148a002d205009100063ad800080070b1485c8b4322262c5c2848ee9042a2134411876b00621eb43e180ed193600ea000c00100060014007801101220dd40098065004632ec00c805a8047142447388e510b620a428f857907d2121428c40198bbe1a843a287490d820e0c00c802280270dd40418bbd0cae00d4142832905b2004c47288eb005e00aa009c3290a1234fc2c287490056207c43e8f330b8216fc01b83bf01be014401488570616004a015cb431ec200aa01ac5091b8e215c42e8b4316762b2443e8d3f0b0a3ccc2e08edd118a09742e581f51615004600280030d42000438d88c31686004452285090a3e0fa401a85df0072183201ac71b11862d0c52289f90a12147c55580c31196220485c8933172e29a449e8c5f00572d0c284851f07e241144ba803a8023000438d88c11676003c00280030d42195c00885df0e921d141c186c10032008c015803480470b6408d81288033177c1d9802280231c6c4608b3b0e8a16143a488cb1102230c4148b970cae34fc65d801913d228ec7998cbf0b8201dc00881b3077a1f043d285cb007a1c3498f82ec807b15ec11190c68057142446188c1119606245a1882916762314440857f0a3e15e42c28bcb079e124200cc5091182062459d8018801f0014000800f0be200ac5de8375012204440418bf30a120b1466383110e6a23942c68581039620a42bc902107b202940c5876d0f6203b201cc64f0dee008a015c003001e001435080010056291450789e10a121c6c46188cb1686220428f83e91be21c7c7ec81e714e2193c1068a35163e11542df402b8056318c5c2402b8006001432b80010e36230459d8f311a7e142400cc03d1189003e00280030d420004396800f06ea0244032811101062fcc28488e50e6a20a42e4813d106d003e32b800f126629145348a0f13f202542848aab058a230c06480c303b62d14437836707f2251437188e31969003e5a78f31117e45ea002c003000a00645ee800f0bbe1a840a581ff03be4e6437b8f508033006414280190096288c68e89fa800b000c002802b001e0a12015c00500ca0004048837500061a8432b815b0222020c162801900b60d5c3a4818311ce239447682330ff620443be822b1a6e3c743c18ded190e4dca00cc0030d4200e400186a10162461c363802b00322e1c12b81d124c900668c3834f04a200643a0402b8d4202c48c3802b032a09440ef8228800b000c002800f251e000c002800f00022e141c592f307260e544868a1313ca1c6c02088c314362d0c5cb801d804a172c38d88c11676230c5ca8bcb08ce00743ca883f00a607d435d40418d421b4c0ff893a801f1a84058800f007307ec08f400f85b60b648c3834d06a20e94128800f00ce07a4100819a8057022c10f80198402019a002c003000200645228a69141e001453885cb0e36232c44088c3172e2d0c5ca89330cae1cb44fc82c5004a45dc64389291a362512002c005251d00762e5871b11822cec4618bcb08ce431c44b879880330064000871b11822cec4618b971686021c69f801d0e924d241c98391113e2f2c3ca8799140a00942e58467112e20fc42681f5012e014a00cc71b11822cec143800580061a8436985e50cfe068c0ff80b100ba0bdc0e182e1230e0d345c3820101f1000e001812d000202441ba8bbd00561424041801900d2001470280391d8223944758047005f220485c401980060004048802b0a120dd400c80750d6200bc0418ebb0c821c7c0f383e90a3e2d0c43e85bf09ea010422d805a805f14241ba812d177a056c0888749091e239c47288eb07d2216c4148797042a220438f8521204207642bc90b900d2001404f88e1091612342e98667104608dc3cc402b80060a140178003025a0dd40008075012200642f8845b00d2001401585d3016e381428388e711ca366c5f7885b0f2e199457f8cda805f0064001811106ea00bc47388070ff6216c472815b0002024435880831782) (ReplayFast.packedGroup 4 0x15743de8081185e2dbc068815e80270024003801b003e1c6c62c800b004200b4011850f0ba6004a00fc01f003232fc013401f8012001c00d800b006a0064015802d0046007c16285d3041a1c6400988c91182142456c8a9f004a00c4562400d8c9e003201bc2e1242e21c201ac009000e006c0058005002a03ec01b802d004600741ab85d3058e1c640098b130a1202f4012855d0c4a00d201bc00900360054996400d881e003201ace85026500ce014873711a6203c46d88a100b604445de80690ba602840bc817f0a2e14541cb8823047e0cd42bb866880630bf420e80dd1835003e0698144801b1574272896d2799001600780290012002c0418065177a001428d801b002e05b400893d51cca237c28b85150efa05244b28d5f03e607d40f688b70fce1fc43d1800d22450006000823c802b000400a402f800211b2016c00114e900ae0008a0c80530004082402780022712012c0011485008e0008a6e80430004528401f8002277a00ec0011441003e000800f1e45004e0008012801f003c00cc00918b2001a009c8c31182213496f82c5027d003e00080090036001c4ef92e7001e004c5108015141a0da447f401386be3c3a007c001000e006c48e92e713be1c644618b950bfa2e5c4608a75022e1a3c346892f0016001428d87710f0e))) (q (q (ReplayFast.packedGroup 3 0x1c008800b000a094c4b28091017a00342ae8fef0a6a10442048001026601843918173006e00ca001c009000e002c00280130db6093420e80030e3623045f48c591c3e0082001c0050012004c0db82030c82177436d8007001617643ed887500061c6c46188c116862a7c00a8027222600944d184c708a208640178067019e086c0074015800a190400486db10ea1774189932a8007001400985dd0012176436d824d0c82001c00d800b0be20064016871b118623044658b97153e2fa444080150056007c0128aab0186000a00ac5dd002a00fc00e8eed18be079c308401f800a002436d824d0c8211ac43a85dd0bb2) (ReplayFast.packedGroup 2 0x445de800b1526259446c8d5f100e079c0078111003e3c6c17e8091031e02747f885bd1e5a0afc3d6400f8bba00fc77686108003000c01481490012006c00b812d000e004400580690ba6000405b850f1af90006004801b0006005c000800d80f6106c01440018012006c001812d00d2174c0148149002e)) (q (ReplayFast.packedGroup 1 0x1b6c126841d001a02dc56f8028801b002400d8003002e003408780050002177400485d90a7606dc10186db049a190400180290292006c00b812d000e) (ReplayFast.packedGroup 0 0x9000e002c00280030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2263850 : (runProg 6 (evenMask 217) (s2263850,get4 s2263850 0) p2263850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  intro h28 h32 h44 h46 h47 h48 h52 h58 h59 h61 h84 h90 h105 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2263850 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z895 u84 84) u90 90),Z4067,(R (R Z895 u84 84) u90 90),(R (R Z895 u84 84) u90 90)⟩,Z1721,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 Z311 71),Z3762,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1095 70),Z1850,(R Z2748 u125 125)⟩,⟨⟨Z516,(R Z3905 u84 84),Z516,Z516⟩,Z1349,(R u120 Z2043 120),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z682,Z3986,Z682,Z682⟩,(R (R Z1533 u90 90) u96 96),Z2304,Z3351⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3616,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z947 u84 84),Z4088,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1749,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u1 Z376 1),Z3806,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1142 71),Z1892,(R u120 Z2781 120)⟩,⟨⟨Z560,Z3926,Z560,Z560⟩,(R (R (R Z1422 u84 84) u90 90) u96 96),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4009,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1560,(R Z2377 u112 112),Z3410⟩⟩,⟨⟨⟨Z141,Z3660,Z141,Z141⟩,⟨(R Z1025 u5 5),Z4120,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1789,(R u120 Z2674 120)⟩,⟨⟨Z428,Z3858,Z428,Z428⟩,(R (R Z1210 u84 84) u96 96),(R u70 Z1941 70),Z2806⟩,⟨⟨(R Z602 u5 5),(R Z3945 u84 84),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1462,(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u1 Z795 1),Z4027,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64),Z3443⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3715,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1056 u69 69),Z4147,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1826,Z2710⟩,⟨⟨Z480,Z3880,Z480,Z480⟩,(R u121 Z1261 121),(R u71 Z1991 71),(R u120 Z2840 120)⟩,⟨⟨(R u6 Z635 6),Z3966,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1488,Z2258,(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨⟨(R u65 Z835 65),(R Z4047 u84 84),(R u65 Z835 65),(R u65 Z835 65)⟩,(R u65 Z1679 65),(R u121 Z2522 121),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z903,Z4072,Z903,Z903⟩,Z1727,Z2579⟩,⟨⟨Z315,Z3778,Z315,Z315⟩,(R u70 Z1103 70),Z1864,Z2753⟩,⟨⟨Z524,Z3909,Z524,Z524⟩,Z1354,(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z694 7),Z3992,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1537 32),(R (R Z2323 u105 105) u125 125),Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3620,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z972 u28 28),Z4104,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1760,Z2623⟩,⟨⟨(R u1 Z383 1),Z3820,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1150 71),(R Z1902 u69 69),Z2785⟩,⟨⟨Z574,Z3930,Z574,Z574⟩,Z1428,Z2156,Z3098⟩,⟨⟨(R u32 Z745 32),Z4013,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1575,Z2420,Z3417⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3666,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1032,Z4125,Z1032,Z1032⟩,Z1797,(R u120 Z2679 120)⟩,⟨⟨Z440,Z3862,Z440,Z440⟩,(R u57 Z1225 57),(R u70 Z1949 70),Z2820⟩,⟨⟨Z610,Z3949,Z610,Z610⟩,Z1471,Z2201,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z806 1),(R (R Z4032 u84 84) u90 90),(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2488,Z3479⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3721,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1067 6),Z4152,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1830,(R Z2725 u61 61)⟩,⟨⟨Z493,Z3884,Z493,Z493⟩,Z1277,(R u71 Z1999 71),Z2845⟩,⟨⟨(R u6 Z647 6),Z3970,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1493 32),Z2265,Z3320⟩,⟨⟨Z847,(R Z4052 u90 90),Z847,Z847⟩,Z1693,(R u121 Z2529 121),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,Z4078,Z916,Z916⟩,Z1736,(R Z2591 u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3784,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1116 7),(R Z1875 u5 5),Z2761⟩,⟨⟨Z528,Z3916,Z528,Z528⟩,Z1362,(R u57 Z2078 57),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z714 71),Z3996,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1541 32),(R (R Z2328 u105 105) u125 125),Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3642,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z977 u28 28) u52 52),Z4110,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1774,Z2632⟩,⟨⟨(R u65 Z399 65),Z3830,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1156 71),(R u6 Z1915 6),(R u120 Z2790 120)⟩,⟨⟨Z578,Z3936,Z578,Z578⟩,(R Z1450 u61 61),(R Z2165 u105 105),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u48 Z752 48),Z4017,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1581 u96 96),Z2425,Z3427⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3690,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1039,Z4130,Z1039,Z1039⟩,Z1803,Z2687⟩,⟨⟨Z451,Z3868,Z451,Z451⟩,(R u57 Z1232 57),Z1958,(R Z2829 u56 56)⟩,⟨⟨Z618,Z3955,Z618,Z618⟩,(R Z1479 u125 125),(R (R Z2219 u105 105) u123 123),(R u128 Z3246 128)⟩,⟨⟨Z814,(R Z4037 u84 84),Z814,Z814⟩,(R u1 Z1649 1),(R u57 Z2497 57),Z3500⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3735,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1074 6),Z4157,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1837,Z2732⟩,⟨⟨Z500,Z3896,Z500,Z500⟩,(R (R Z1295 u28 28) u58 58),(R u71 Z2004 71),Z2850⟩,⟨⟨(R u70 Z667 70),Z3976,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1499,(R Z2274 u112 112),Z3327⟩,⟨⟨Z858,(R Z4057 u90 90),Z858,Z858⟩,Z1701,Z2541,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3610,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,Z4083,Z937,Z937⟩,Z1744,Z2606⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3791,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1127 7),Z1884,(R Z2776 u56 56)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3920,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R Z1372 u123 123),Z2086,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4003,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1546,Z2363,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3652,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1013,Z4114,Z1013,Z1013⟩,Z1780,(R Z2642 u123 123)⟩,⟨⟨(R u65 Z411 65),Z3839,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u32 Z1168 32),(R Z1926 u46 46),(R u120 Z2794 120)⟩,⟨⟨Z590,Z3941,Z590,Z590⟩,Z1455,(R Z2169 u122 122),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4022,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1585 u96 96),(R Z2431 u112 112),Z3436⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3708,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1048,Z4135,Z1048,Z1048⟩,(R Z1821 u44 44),Z2701⟩,⟨⟨(R Z472 u90 90),Z3876,(R Z472 u90 90),(R Z472 u90 90)⟩,(R u121 Z1255 121),(R u7 Z1971 7),(R u120 Z2836 120)⟩,⟨⟨(R Z627 u69 69),Z3959,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1483 32),Z2251,(R u128 Z3291 128)⟩,⟨⟨(R u65 Z828 65),(R Z4042 u84 84),(R u65 Z828 65),(R u65 Z828 65)⟩,(R u1 Z1659 1),(R u57 Z2505 57),Z3510⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3756,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1086 70),Z4165,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1846,Z2739⟩,⟨⟨Z507,Z3901,Z507,Z507⟩,(R (R Z1344 u28 28) u59 59),(R u48 Z2016 48),(R u120 Z2892 120)⟩,⟨⟨(R u70 Z674 70),(R Z3981 u84 84),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1517,(R (R (R Z2297 u46 46) u47 47) u61 61),Z3335⟩,⟨⟨Z868,(R Z4062 u90 90),Z868,Z868⟩,Z1710,(R (R Z2562 u52 52) u58 58),Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3572,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z4068,Z898,Z898⟩,Z1722,Z2570⟩,⟨⟨(R u71 Z312 71),Z3763,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1097 70),Z1851,(R Z2750 u125 125)⟩,⟨⟨Z519,(R Z3906 u84 84),Z519,Z519⟩,Z1350,(R u120 Z2049 120),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z686,Z3987,Z686,Z686⟩,Z1534,Z2306,Z3352⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3617,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z948 u84 84),Z4089,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1751,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u1 Z377 1),Z3810,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1144 71),Z1895,(R u120 Z2782 120)⟩,⟨⟨Z561,Z3927,Z561,Z561⟩,(R (R (R Z1423 u84 84) u90 90) u96 96),(R (R Z2141 u44 44) u58 58),(R u128 Z3095 128)⟩,⟨⟨(R u71 Z732 71),Z4010,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1571,(R Z2379 u112 112),Z3412⟩⟩,⟨⟨⟨Z161,Z3661,Z161,Z161⟩,⟨(R Z1027 u5 5),Z4121,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1794,Z2675⟩,⟨⟨Z431,Z3859,Z431,Z431⟩,Z1216,(R u70 Z1944 70),Z2817⟩,⟨⟨(R Z604 u5 5),(R Z3946 u84 84),(R Z604 u5 5),(R Z604 u5 5)⟩,Z1465,(R (R Z2194 u44 44) u59 59),Z3211⟩,⟨⟨(R u1 Z798 1),Z4029,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64),Z3445⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3716,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1057,Z4148,Z1057,Z1057⟩,Z1827,Z2712⟩,⟨⟨Z481,Z3881,Z481,Z481⟩,(R Z1263 u90 90),(R u71 Z1993 71),(R u120 Z2841 120)⟩,⟨⟨(R u6 Z638 6),Z3967,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1490,Z2259,Z3317⟩,⟨⟨(R u65 Z837 65),(R Z4048 u90 90),(R u65 Z837 65),(R u65 Z837 65)⟩,(R u65 Z1682 65),(R u121 Z2523 121),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z4074,Z905,Z905⟩,Z1730,Z2583⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3780,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1105,Z1866,Z2758⟩,⟨⟨Z525,Z3910,Z525,Z525⟩,Z1356,(R u57 Z2072 57),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z697 7),Z3993,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1538 32),(R (R Z2325 u105 105) u125 125),Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3632,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z973 u28 28) u52 52),Z4106,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1763,Z2624⟩,⟨⟨(R u1 Z385 1),Z3823,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1152 71),Z1905,Z2786⟩,⟨⟨Z575,Z3933,Z575,Z575⟩,Z1434,Z2158,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u48 Z746 48),Z4014,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1576,Z2421,Z3422⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3670,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1034,Z4126,Z1034,Z1034⟩,Z1798,Z2681⟩,⟨⟨Z442,Z3863,Z442,Z442⟩,(R u57 Z1226 57),(R u70 Z1950 70),Z2821⟩,⟨⟨Z612,Z3950,Z612,Z612⟩,(R Z1476 u125 125),Z2203,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R u1 Z808 1),(R Z4033 u84 84),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1640,(R u57 Z2490 57),Z3486⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3722,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1069 6),Z4153,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1833,(R Z2726 u61 61)⟩,⟨⟨Z495,Z3885,Z495,Z495⟩,(R (R Z1291 u28 28) u58 58),(R u71 Z2000 71),Z2846⟩,⟨⟨(R u6 Z650 6),Z3973,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1494 32),Z2269,Z3321⟩,⟨⟨Z849,(R Z4053 u90 90),Z849,Z849⟩,Z1695,(R u121 Z2531 121),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3593,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z919,Z4079,Z919,Z919⟩,Z1741,(R Z2592 u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3786,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1118 7),Z1880,Z2762⟩,⟨⟨Z529,Z3917,Z529,Z529⟩,Z1365,(R u57 Z2080 57),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z717 71),Z3998,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1543 32),Z2360,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3644,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1004,Z4111,Z1004,Z1004⟩,Z1775,Z2633⟩,⟨⟨(R u65 Z402 65),Z3833,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1158,(R u6 Z1918 6),(R u120 Z2791 120)⟩,⟨⟨Z579,Z3937,Z579,Z579⟩,(R Z1451 u61 61),(R (R Z2166 u105 105) u122 122),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4018,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R Z1582 u96 96),Z2427,Z3432⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3696,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1041,Z4131,Z1041,Z1041⟩,Z1806,(R u120 Z2690 120)⟩,⟨⟨Z454,Z3873,Z454,Z454⟩,(R u57 Z1234 57),(R u7 Z1962 7),(R u120 Z2833 120)⟩,⟨⟨Z619,Z3956,Z619,Z619⟩,(R Z1480 u125 125),(R (R Z2220 u105 105) u123 123),(R u128 Z3247 128)⟩,⟨⟨(R u65 Z821 65),(R Z4038 u84 84),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1653 1),(R u57 Z2499 57),Z3501⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3737,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1076 6),Z4159,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1838,Z2733⟩,⟨⟨Z501,Z3897,Z501,Z501⟩,Z1322,Z2005,Z2858⟩,⟨⟨(R u70 Z668 70),Z3977,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1500,(R Z2275 u112 112),Z3328⟩,⟨⟨Z860,(R Z4058 u90 90),Z860,Z860⟩,Z1704,Z2547,Z3550⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3613,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z939,Z4084,Z939,Z939⟩,Z1745,Z2607⟩,⟨⟨Z368,Z3792,Z368,Z368⟩,(R u7 Z1129 7),Z1886,(R Z2777 u56 56)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3921,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1373 u123 123),Z2117,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4004,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1547,Z2365,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3653,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1017,Z4116,Z1017,Z1017⟩,Z1783,(R Z2644 u123 123)⟩,⟨⟨(R Z417 u105 105),Z3840,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u32 Z1174 32),(R u70 Z1935 70),Z2796⟩,⟨⟨Z596,Z3942,Z596,Z596⟩,Z1457,Z2170,(R u128 Z3198 128)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4023,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1589 32),(R Z2432 u112 112),Z3437⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3710,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1051 u69 69),Z4137,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1823 u44 44) u52 52),Z2703⟩,⟨⟨(R Z473 u90 90),Z3877,(R Z473 u90 90),(R Z473 u90 90)⟩,(R u121 Z1257 121),(R u7 Z1974 7),(R u120 Z2837 120)⟩,⟨⟨(R Z628 u69 69),Z3960,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1485 32),Z2252,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R u65 Z830 65),(R Z4043 u84 84),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1670 65),(R u57 Z2506 57),Z3512⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3758,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1089 70),Z4166,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1847,Z2742⟩,⟨⟨Z510,Z3902,Z510,Z510⟩,(R (R Z1345 u28 28) u59 59),(R u48 Z2022 48),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u70 Z676 70),(R Z3982 u84 84),(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1528 u90 90) u96 96),(R (R (R Z2299 u46 46) u47 47) u61 61),Z3337⟩,⟨⟨Z878,Z4063,Z878,Z878⟩,Z1715,(R (R Z2563 u52 52) u58 58),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3574,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z900,Z4070,Z900,Z900⟩,Z1724,Z2571⟩,⟨⟨(R u71 Z313 71),Z3775,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),Z1852,(R Z2751 u125 125)⟩,⟨⟨Z521,(R Z3907 u90 90),Z521,Z521⟩,Z1351,(R Z2059 u112 112),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u7 Z688 7),Z3988,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1535 32),Z2311,Z3353⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3618,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z952,Z4102,Z952,Z952⟩,Z1752,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u1 Z379 1),Z3816,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1146 71),(R Z1900 u69 69),(R u120 Z2783 120)⟩,⟨⟨Z563,Z3928,Z563,Z563⟩,(R (R Z1424 u90 90) u96 96),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u128 Z3096 128)⟩,⟨⟨Z735,Z4011,Z735,Z735⟩,Z1572,(R Z2381 u112 112),Z3413⟩⟩,⟨⟨⟨Z162,Z3663,Z162,Z162⟩,⟨(R Z1028 u5 5),Z4122,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1795,Z2676⟩,⟨⟨Z433,Z3860,Z433,Z433⟩,(R u57 Z1220 57),(R u70 Z1946 70),Z2818⟩,⟨⟨Z607,(R Z3947 u90 90),Z607,Z607⟩,Z1466,(R (R (R Z2195 u44 44) u47 47) u59 59),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4030,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R u32 Z1611 32) u64 64),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3446⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3718,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1060 6),Z4150,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1828,(R Z2721 u61 61)⟩,⟨⟨Z484,Z3882,Z484,Z484⟩,Z1274,(R u71 Z1994 71),Z2843⟩,⟨⟨(R u6 Z641 6),Z3968,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1491,Z2263,Z3318⟩,⟨⟨Z840,(R Z4049 u90 90),Z840,Z840⟩,(R u65 Z1685 65),(R u121 Z2525 121),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z4075,Z907,Z907⟩,Z1731,(R Z2588 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3782,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1110,Z1869,Z2759⟩,⟨⟨Z526,Z3911,Z526,Z526⟩,Z1359,(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z700 7),Z3994,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1539 32),(R Z2326 u125 125),Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3635,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z975 u28 28) u52 52),Z4107,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1769,Z2627⟩,⟨⟨Z391,Z3824,Z391,Z391⟩,(R u71 Z1153 71),(R u6 Z1909 6),Z2787⟩,⟨⟨Z576,Z3934,Z576,Z576⟩,Z1440,Z2161,Z3158⟩,⟨⟨(R u48 (R u32 Z749 32) 48),(R Z4015 u84 84),(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1578,Z2422,Z3424⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3675,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1035,Z4127,Z1035,Z1035⟩,Z1799,(R u120 Z2684 120)⟩,⟨⟨Z443,Z3864,Z443,Z443⟩,(R u57 Z1229 57),(R u70 Z1951 70),Z2823⟩,⟨⟨Z613,Z3951,Z613,Z613⟩,(R Z1477 u125 125),Z2214,(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨⟨(R u1 Z809 1),(R Z4034 u84 84),(R u1 Z809 1),(R u1 Z809 1)⟩,(R u1 Z1644 1),(R u57 Z2493 57),Z3488⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3724,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1071 6),Z4155,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1835,Z2729⟩,⟨⟨Z496,Z3886,Z496,Z496⟩,(R (R Z1292 u28 28) u58 58),(R u71 Z2002 71),Z2847⟩,⟨⟨(R u70 Z661 70),Z3974,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1496 32),(R Z2270 u112 112),Z3323⟩,⟨⟨Z854,(R Z4054 u90 90),Z854,Z854⟩,Z1696,(R u121 Z2532 121),Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,Z4080,Z921,Z921⟩,Z1742,(R Z2593 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3787,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1120 7),Z1881,Z2770⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3918,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1370 u123 123),(R u57 Z2081 57),Z3052⟩,⟨⟨(R u71 Z720 71),Z4001,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1544 32),Z2361,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3645,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1005,Z4112,Z1005,Z1005⟩,Z1777,Z2636⟩,⟨⟨(R u65 Z405 65),Z3835,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1163,(R u6 Z1921 6),(R u120 Z2792 120)⟩,⟨⟨Z580,Z3938,Z580,Z580⟩,(R Z1453 u61 61),(R (R Z2167 u105 105) u122 122),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4020,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R Z1583 u96 96),(R Z2429 u112 112),Z3433⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3706,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1043,Z4133,Z1043,Z1043⟩,Z1812,(R Z2697 u84 84)⟩,⟨⟨Z460,Z3874,Z460,Z460⟩,(R u57 Z1235 57),(R u7 Z1965 7),(R u120 Z2834 120)⟩,⟨⟨Z622,Z3957,Z622,Z622⟩,Z1481,(R Z2221 u123 123),Z3257⟩,⟨⟨(R u65 Z824 65),(R Z4039 u84 84),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1655 1),(R u57 Z2502 57),Z3508⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3739,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1077 6),Z4160,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1839,Z2736⟩,⟨⟨Z503,Z3898,Z503,Z503⟩,Z1336,Z2011,(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u70 Z670 70),Z3978,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1506,Z2276,Z3331⟩,⟨⟨Z863,(R Z4060 u90 90),Z863,Z863⟩,Z1705,Z2548,Z3560⟩⟩⟩,⟨⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨Z942,Z4085,Z942,Z942⟩,Z1746,Z2613⟩,⟨⟨(R u1 Z370 1),Z3801,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1130 7),Z1889,(R Z2779 u56 56)⟩,⟨⟨Z556,Z3922,Z556,Z556⟩,(R Z1374 u123 123),Z2126,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 Z727 71),Z4005,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1552,Z2372,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3656,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1019,Z4117,Z1019,Z1019⟩,Z1784,(R Z2645 u123 123)⟩,⟨⟨Z421,Z3841,Z421,Z421⟩,(R Z1186 u56 56),(R u70 Z1938 70),Z2797⟩,⟨⟨Z599,Z3943,Z599,Z599⟩,Z1459,Z2185,(R u128 Z3199 128)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4025,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 Z1590 32),(R Z2433 u112 112),Z3439⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3712,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1053 u69 69),Z4138,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1824 u44 44) u52 52),Z2704⟩,⟨⟨Z474,Z3878,Z474,Z474⟩,(R u121 Z1258 121),(R u7 Z1977 7),(R u120 Z2838 120)⟩,⟨⟨(R Z631 u69 69),Z3962,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1486,Z2253,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨(R u65 Z832 65),(R Z4045 u84 84),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u65 Z1673 65),(R u121 Z2516 121),Z3514⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3759,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1091 70),Z4167,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1848,Z2745⟩,⟨⟨Z512,Z3903,Z512,Z512⟩,(R (R Z1346 u28 28) u59 59),(R Z2034 u56 56),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R u70 Z677 70),(R Z3983 u90 90),(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1529 u90 90) u96 96),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3339⟩,⟨⟨(R (R Z892 u84 84) u90 90),Z4065,(R (R Z892 u84 84) u90 90),(R (R Z892 u84 84) u90 90)⟩,Z1716,(R (R Z2565 u52 52) u58 58),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3575,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,Z4071,Z902,Z902⟩,Z1725,Z2573⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3776,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1102 70),Z1860,(R Z2752 u125 125)⟩,⟨⟨Z522,(R Z3908 u90 90),Z522,Z522⟩,Z1353,(R u57 Z2067 57),(R u120 Z2908 120)⟩,⟨⟨(R u7 Z691 7),Z3991,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1536 32),Z2317,Z3355⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3619,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z954,Z4103,Z954,Z954⟩,Z1754,(R Z2620 u59 59)⟩,⟨⟨(R u1 Z382 1),Z3817,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1148 71),(R Z1901 u69 69),Z2784⟩,⟨⟨Z569,Z3929,Z569,Z569⟩,(R (R (R Z1427 u84 84) u90 90) u96 96),Z2154,(R u128 Z3097 128)⟩,⟨⟨Z739,Z4012,Z739,Z739⟩,Z1573,Z2419,Z3415⟩⟩,⟨⟨⟨Z163,Z3665,Z163,Z163⟩,⟨Z1031,Z4123,Z1031,Z1031⟩,Z1796,(R u120 Z2678 120)⟩,⟨⟨Z437,Z3861,Z437,Z437⟩,(R u57 Z1223 57),(R u70 Z1947 70),Z2819⟩,⟨⟨Z609,(R Z3948 u90 90),Z609,Z609⟩,Z1468,(R (R Z2196 u47 47) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4031,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3477⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3719,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1063 6),Z4151,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1829,(R Z2722 u61 61)⟩,⟨⟨Z490,Z3883,Z490,Z490⟩,Z1275,(R u71 Z1997 71),Z2844⟩,⟨⟨(R u6 Z644 6),Z3969,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1492 32),Z2264,Z3319⟩,⟨⟨Z845,(R Z4051 u90 90),Z845,Z845⟩,(R Z1687 u105 105),(R u121 Z2528 121),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z4076,Z913,Z913⟩,Z1733,(R Z2589 u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3783,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1113 7),(R Z1874 u5 5),Z2760⟩,⟨⟨Z527,Z3912,Z527,Z527⟩,Z1360,(R u57 Z2076 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z703 7),Z3995,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1540 32),(R (R Z2327 u105 105) u125 125),Z3376⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,⟨(R (R Z976 u28 28) u52 52),Z4108,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1773,Z2630⟩,⟨⟨(R u65 Z396 65),Z3825,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1155 71),(R u6 Z1912 6),Z2788⟩,⟨⟨Z577,Z3935,Z577,Z577⟩,Z1449,(R (R Z2164 u105 105) u122 122),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u32 Z751 32),(R Z4016 u90 90),(R u32 Z751 32),(R u32 Z751 32)⟩,Z1579,Z2424,Z3425⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3689,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1037,Z4129,Z1037,Z1037⟩,Z1800,(R u120 Z2685 120)⟩,⟨⟨Z448,Z3866,Z448,Z448⟩,(R u57 Z1231 57),Z1952,Z2824⟩,⟨⟨Z616,Z3952,Z616,Z616⟩,(R Z1478 u125 125),(R (R Z2217 u105 105) u123 123),(R u128 Z3245 128)⟩,⟨⟨(R u1 Z811 1),(R Z4036 u84 84),(R u1 Z811 1),(R u1 Z811 1)⟩,(R u1 Z1647 1),(R u57 Z2496 57),Z3498⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3733,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1073 6),Z4156,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1836,Z2730⟩,⟨⟨Z499,Z3895,Z499,Z499⟩,(R (R Z1293 u28 28) u58 58),(R u71 Z2003 71),Z2849⟩,⟨⟨(R u70 Z664 70),Z3975,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1497 32),(R Z2272 u112 112),Z3325⟩,⟨⟨Z856,(R Z4056 u90 90),Z856,Z856⟩,Z1698,Z2537,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3602,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z4081,Z935,Z935⟩,Z1743,Z2594⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3789,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1122 7),Z1883,Z2771⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3919,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1371 u123 123),(R u57 Z2083 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4002,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1545,Z2362,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3651,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1008,Z4113,Z1008,Z1008⟩,Z1778,(R Z2641 u123 123)⟩,⟨⟨(R u65 Z408 65),Z3837,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1164,(R u6 Z1924 6),(R u120 Z2793 120)⟩,⟨⟨Z587,Z3940,Z587,Z587⟩,(R Z1454 u61 61),(R (R Z2168 u105 105) u122 122),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z766,Z4021,Z766,Z766⟩,(R Z1584 u96 96),(R Z2430 u112 112),Z3434⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3707,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1045,Z4134,Z1045,Z1045⟩,(R (R Z1820 u44 44) u52 52),Z2700⟩,⟨⟨(R Z468 u90 90),Z3875,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1237,(R u7 Z1968 7),(R u120 Z2835 120)⟩,⟨⟨Z625,Z3958,Z625,Z625⟩,(R u32 Z1482 32),(R (R Z2222 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z826 65),(R Z4041 u84 84),(R u65 Z826 65),(R u65 Z826 65)⟩,(R u1 Z1656 1),(R u57 Z2503 57),Z3509⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3741,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1079,Z4161,Z1079,Z1079⟩,Z1841,Z2738⟩,⟨⟨Z504,Z3900,Z504,Z504⟩,(R Z1343 u28 28),(R u48 Z2013 48),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R u70 Z673 70),Z3980,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1516,Z2294,Z3333⟩,⟨⟨Z866,(R Z4061 u90 90),Z866,Z866⟩,Z1707,Z2560,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3615,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z945 u84 84),Z4087,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1748,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u1 Z373 1),Z3803,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1139 71),Z1890,(R u120 Z2780 120)⟩,⟨⟨Z557,Z3925,Z557,Z557⟩,Z1411,(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4006,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1553,Z2374,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3658,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1022,Z4118,Z1022,Z1022⟩,Z1786,(R Z2646 u123 123)⟩,⟨⟨Z424,Z3854,Z424,Z424⟩,(R u120 Z1193 120),(R u70 Z1940 70),Z2804⟩,⟨⟨(R Z601 u5 5),Z3944,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1460,(R (R (R Z2191 u44 44) u47 47) u59 59),(R u128 Z3200 128)⟩,⟨⟨Z792,Z4026,Z792,Z792⟩,(R u32 Z1595 32),(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64),Z3441⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3713,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1055 u69 69),Z4139,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1825 u44 44) u52 52),Z2706⟩,⟨⟨Z478,Z3879,Z478,Z478⟩,(R u121 Z1260 121),(R u71 Z1988 71),(R u120 Z2839 120)⟩,⟨⟨Z633,Z3965,Z633,Z633⟩,Z1487,Z2257,(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨(R u65 Z834 65),(R Z4046 u84 84),(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1676 65),(R u121 Z2519 121),Z3515⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3760,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1093 70),Z1849,(R Z2747 u125 125)⟩,⟨⟨Z513,Z3904,Z513,Z513⟩,(R (R Z1347 u28 28) u59 59),(R u120 Z2040 120),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u70 Z679 70),(R Z3984 u90 90),(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1530 u90 90) u96 96),(R (R Z2301 u46 46) u61 61),Z3341⟩,⟨⟨(R Z894 u84 84),Z4066,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1720,(R Z2566 u58 58),Z3569⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2263850 ok2263850)
