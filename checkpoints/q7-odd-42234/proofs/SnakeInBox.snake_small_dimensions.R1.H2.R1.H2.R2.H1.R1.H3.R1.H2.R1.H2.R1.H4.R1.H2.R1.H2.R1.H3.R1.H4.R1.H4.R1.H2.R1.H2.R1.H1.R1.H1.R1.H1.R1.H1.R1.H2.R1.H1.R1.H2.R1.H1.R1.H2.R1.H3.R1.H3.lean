import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195163) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 1917073) (lf 125905692598437) (lf 125905692598437)) (lf 6644359235) (lf 1603340847750348836)) (node (node (lf 1302663) (lf 3457347) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 119861129461846) (lf 1417261) (lf 1417261)) (lf 1044953874766020744) (lf 68726792429645)) (node (node (lf 118208171548823) (lf 3342701) (lf 118208171548823) (lf 118208171548823)) (lf 483379) (lf 12396716465226540220432) (lf 62129722499121)) (node (node (lf 6375612447) (lf 15301910628) (lf 6375612447) (lf 6375612447)) (lf 8389107771) (lf 121510733373595) (lf 140203773386943))) (node (node (node (lf 172037) (lf 3260711) (lf 172037) (lf 172037)) (node (lf 6912598055) (lf 126454038577176) (lf 6912598055) (lf 6912598055)) (lf 14295802051) (lf 1612349146651181094)) (node (node (lf 1204243) (lf 3391821) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 15705342052) (lf 11879686309) (lf 11879686309)) (lf 981897982156300482) (lf 132507057823917)) (node (node (lf 7969822186296669536392) (lf 3473779) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973625493) (lf 22817710100) (lf 8892402629997261095088)) (node (node (lf 14966841503) (lf 1187975) (lf 14966841503) (lf 14966841503)) (lf 139100906021045) (lf 6376087639) (lf 3195139))) (node (node (node (lf 1122313) (lf 3260721) (lf 1122313) (lf 1122313)) (node (lf 1333088032240467976) (lf 138549740404776) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 14430036163) (lf 136905372803303)) (node (node (lf 46730922074131) (lf 3539287) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468967) (lf 139654083887216) (lf 7449468967) (lf 7449468967)) (lf 14832771277) (lf 69826572574767)) (node (node (lf 120409073885339) (lf 3441021) (lf 120409073885339) (lf 120409073885339)) (lf 101716973658265) (lf 1540282755446259734) (lf 140754200363224)) (node (node (lf 2885984291) (lf 15301927012) (lf 2885984291) (lf 2885984291)) (lf 516127) (lf 140202699612375) (lf 3227913))) (node (node (node (lf 1286277) (lf 3440955) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034107016) (lf 125356808634426) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14564253833) (lf 9150666052579048063144)) (node (node (lf 117110136348821) (lf 3309923) (lf 117110136348821) (lf 117110136348821)) (lf 7583703087) (lf 7449862223) (lf 131407411994831)) (node (node (lf 10478020867438799962132) (lf 1187973) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 11584825526706189451290) (lf 14564368537) (lf 140754468831452)) (node (node (lf 29140078338083) (lf 11275477032) (lf 29140078338083) (lf 29140078338083)) (lf 139650795946142) (lf 23622975520) (lf 3522835)))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 16644186232) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13624713411) (lf 130307497435301)) (node (node (lf 1695903) (lf 3227973) (lf 1695903) (lf 1695903)) (node (lf 7315234859) (lf 131955757547606) (lf 7315234859) (lf 7315234859)) (lf 50033081294923) (lf 13429788191944442740780)) (node (node (lf 1253401) (lf 3309935) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 1761493) (lf 1657386792661942320)) (node (node (lf 4228112407) (lf 1917061) (lf 4228112407) (lf 4228112407)) (lf 68723570860077) (lf 999920078253801626) (lf 1153061708313116862))) (node (node (node (lf 1220741) (lf 3424553) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 138548666662936) (lf 127005338443943) (lf 127005338443943)) (lf 14295867589) (lf 131407277777063)) (node (node (lf 1812127763) (lf 3342673) (lf 1812127763) (lf 1812127763)) (node (lf 15906218149) (lf 139653278580836) (lf 15906218149) (lf 15906218149)) (lf 5436448843) (lf 139104127590573)) (node (node (lf 50031738724379) (lf 3375481) (lf 50031738724379) (lf 50031738724379)) (lf 101167217803412) (lf 14564368533) (lf 811059)) (node (node (lf 2214846489) (lf 11275395112) (lf 2214846489) (lf 2214846489)) (lf 139100905971869) (lf 6376054863) (lf 3285391))) (node (node (node (lf 6198790635083801870468) (lf 3424565) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716705222823) (lf 117659824472116) (lf 101716705222823) (lf 101716705222823)) (lf 15503909063) (lf 136904835915945)) (node (node (lf 46731190542357) (lf 3473755) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 15906611405) (lf 13503584177088541343790)) (node (node (lf 120409073868947) (lf 3359103) (lf 120409073868947) (lf 120409073868947)) (lf 101716906541208) (lf 119311441649815) (lf 1153058409375531192)) (node (node (lf 3422871587) (lf 1917063) (lf 3422871587) (lf 3422871587)) (lf 4228341807) (lf 140202699579599) (lf 3244301))) (node (node (node (lf 1679517) (lf 3277117) (lf 1679517) (lf 1679517)) (node (lf 1342104577880981547) (lf 136351925076026) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 14027366537) (lf 131407411765419)) (node (node (lf 1237015) (lf 3457381) (lf 1237015) (lf 1237015)) (lf 7583703081) (lf 16040730831) (lf 140203773452495)) (node (node (lf 14832345243) (lf 11275378728) (lf 14832345243) (lf 14832345243)) (lf 103916399583387) (lf 1794139) (lf 1153060608667254972)) (node (node (lf 55528357437477) (lf 12483436602) (lf 55528357437477) (lf 55528357437477)) (lf 4094042145) (lf 6913024067) (lf 3277077)))) (node (node (node (node (lf 1335431) (lf 3522851) (lf 1335431) (lf 1335431)) (node (lf 2751782947) (lf 17046839422) (lf 2751782947) (lf 2751782947)) (lf 1663171) (lf 129757741613220)) (node (node (lf 139273) (lf 3211591) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 125358956118106) (lf 4094009381) (lf 4094009381)) (lf 120410416455883) (lf 132507057873069)) (node (node (lf 1261021641035644936) (lf 3441009) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 29140480991253) (lf 1794263) (lf 132507192107185)) (node (node (lf 10805829783) (lf 16644087928) (lf 10805829783) (lf 10805829783)) (lf 8389107765) (lf 139103053717709) (lf 141304358969585))) (node (node (node (lf 73735) (lf 3162411) (lf 73735) (lf 73735)) (node (lf 1035923583082487942) (lf 116559507521576) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 8412670172895966150788) (lf 1071984270166769830)) (node (node (lf 10134659219) (lf 3473749) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 138553901154406) (lf 3288719403) (lf 3288719403)) (lf 7315529805) (lf 9298240007368015970476)) (node (node (lf 10404224882845128286226) (lf 3473785) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228276247) (lf 119311307415701) (lf 3080313)) (node (node (lf 270365) (lf 12483354682) (lf 270365) (lf 270365)) (lf 1135011022429847708) (lf 8523603999) (lf 3416479))) (node (node (node (lf 368645) (lf 3359031) (lf 368645) (lf 368645)) (node (lf 101716705222821) (lf 15704948788) (lf 101716705222821) (lf 101716705222821)) (lf 8486466157489704943750) (lf 132506789388457)) (node (node (lf 83418980732527781374738436) (lf 3375457) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226795) (lf 5436465223) (lf 132507192090831)) (node (node (lf 981886983952621714) (lf 3473791) (lf 981886983952621714) (lf 981886983952621714)) (lf 1531963) (lf 999917878962077846) (lf 208915598770236)) (node (node (lf 87650737709102135901454371) (lf 16644104312) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823216705567) (lf 1144036915530088606) (lf 3162383))) (node (node (node (lf 385041) (lf 3408193) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 119860995244116) (lf 129205167038635) (lf 129205167038635)) (lf 15638143185) (lf 129758144315562)) (node (node (lf 47830836387863) (lf 3408231) (lf 47830836387863) (lf 47830836387863)) (lf 797232803100295312) (lf 14966972615) (lf 8855513644349823500462)) (node (node (lf 12684861589) (lf 12483338298) (lf 12684861589) (lf 12684861589)) (lf 104466222637210) (lf 1558297154224209946) (lf 210015244632126)) (node (node (lf 88255274378863047984037892) (lf 14362484822) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1441185969645944864) (lf 59930162520133) (lf 3227927)))) (node (node (node (node (lf 1597603) (lf 3309861) (lf 1597603) (lf 1597603)) (node (lf 6912548903) (lf 116558433779736) (lf 6912548903) (lf 6912548903)) (lf 55531042021443) (lf 61029808365607)) (node (node (lf 1187977) (lf 3195211) (lf 1187977) (lf 1187977)) (node (lf 11879686315) (lf 136354072559706) (lf 11879686315) (lf 11879686315)) (lf 129207314784459) (lf 139104127639757)) (node (node (lf 101715094446217) (lf 3539313) (lf 101715094446217) (lf 101715094446217)) (lf 11363464594523139899412) (lf 1794195) (lf 141303419347153)) (node (node (lf 12819095707) (lf 17046741118) (lf 12819095707) (lf 12819095707)) (lf 68723570810909) (lf 1135028616763703452) (lf 141304291852528))) (node (node (node (lf 1122439) (lf 3309867) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 126455112319016) (lf 22542605918217) (lf 22542605918217)) (lf 56630687883331) (lf 132506789404901)) (node (node (lf 1237139) (lf 3408215) (lf 1237139) (lf 1237139)) (node (lf 3154468903) (lf 16913350780) (lf 3154468903) (lf 3154468903)) (lf 13758980293) (lf 69826572574823)) (node (node (lf 87421711769747) (lf 3219847) (lf 87421711769747) (lf 87421711769747)) (lf 170428463464470) (lf 52232641372183) (lf 141303956185305)) (node (node (lf 88521290481808) (lf 14362402902) (lf 88521290481808) (lf 88521290481808)) (lf 4228341807) (lf 69825364451407) (lf 3547567))) (node (node (node (lf 9887797121271134814212) (lf 3506487) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123428) (lf 139650057355316) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13356277897) (lf 16712081641)) (node (node (lf 117110136283283) (lf 3490145) (lf 117110136283283) (lf 117110136283283)) (lf 16040583343) (lf 6375989323) (lf 132507192058031)) (node (node (lf 4093878299) (lf 1089543) (lf 4093878299) (lf 4093878299)) (lf 34638576115739) (lf 16711885015) (lf 141304224653533)) (node (node (lf 93469629776035) (lf 17046757502) (lf 93469629776035) (lf 93469629776035)) (lf 140200551866527) (lf 23623090256) (lf 3293455))) (node (node (node (lf 9961593105864873607174) (lf 3522881) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167022243) (lf 131955623329876) (lf 129205167022243) (lf 129205167022243)) (lf 1044953874766020804) (lf 62129722662989)) (node (node (lf 5838659603) (lf 3539303) (lf 5838659603) (lf 5838659603)) (lf 434227) (lf 1712209) (lf 1974385)) (node (node (lf 1302559) (lf 14362386518) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 122610379350219) (lf 1720444884026638398)) (node (node (lf 99517413499043) (lf 15302008932) (lf 99517413499043) (lf 99517413499043)) (lf 4765294659) (lf 1603340847750594628) (lf 3424537))))) (node (node (node (node (node (lf 548883) (lf 3244315) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 16107044881) (lf 125906229469349) (lf 125906229469349)) (lf 6644392003) (lf 130307766132933)) (node (node (lf 1433735) (lf 3490115) (lf 1433735) (lf 1433735)) (node (lf 3288703019) (lf 125358687682646) (lf 3288703019) (lf 3288703019)) (lf 1044953874766004360) (lf 68726792429613)) (node (node (lf 711652314142883974) (lf 3162479) (lf 711652314142883974) (lf 711652314142883974)) (lf 417827) (lf 16174948559) (lf 1657386792662171728)) (node (node (lf 2080595991) (lf 15435874309) (lf 2080595991) (lf 2080595991)) (lf 33539064504365) (lf 14967070923) (lf 140754603065566))) (node (node (node (lf 303109) (lf 3309863) (lf 303109) (lf 303109)) (node (lf 88859811084653856798556166) (lf 15704719384) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15369543875) (lf 1612345298024710182)) (node (node (lf 1543675923) (lf 3178833) (lf 1543675923) (lf 1543675923)) (node (lf 12685025453) (lf 131956697071716) (lf 12685025453) (lf 12685025453)) (lf 1053955576194228418) (lf 139104396091597)) (node (node (lf 7969822190145161576584) (lf 3506547) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996881045) (lf 186922681532436) (lf 9445818464107209818288)) (node (node (lf 8191210140627843104918) (lf 10200743943) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021037) (lf 6376087631) (lf 3219847))) (node (node (node (lf 9739988966106397196292) (lf 3309873) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1333091880732508168) (lf 139649252048936) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 15503777987) (lf 16175145191)) (node (node (lf 46731190509587) (lf 3359067) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449600047) (lf 138555109113976) (lf 7449600047) (lf 7449600047)) (lf 15906513101) (lf 69826438291535)) (node (node (lf 102815008776339) (lf 3473789) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280873) (lf 1540282755446259734) (lf 140754200363192)) (node (node (lf 3422855203) (lf 15435874311) (lf 3422855203) (lf 3422855203)) (lf 1040447) (lf 122610245099679) (lf 3326217))) (node (node (node (lf 1417349) (lf 3473723) (lf 1417349) (lf 1417349)) (node (lf 1400875) (lf 126456320278586) (lf 1400875) (lf 1400875)) (lf 15637995657) (lf 131407546245323)) (node (node (lf 7822122132367603810436) (lf 3375461) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288703017) (lf 14027448523) (lf 131407411994799)) (node (node (lf 10805813403) (lf 10200743941) (lf 10805813403) (lf 10805813403)) (lf 11584834533905444192282) (lf 136903762026649) (lf 140754468831420)) (node (node (lf 55528357404707) (lf 12080021521) (lf 55528357404707) (lf 55528357404707)) (lf 4228358193) (lf 6913040483) (lf 3178773)))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 16912449553) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1614019) (lf 129757943210180)) (node (node (lf 1695919) (lf 3293509) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 136353804124246) (lf 3288703013) (lf 3288703013)) (lf 50032947060803) (lf 132507057873125)) (node (node (lf 18143619768341) (lf 3342703) (lf 18143619768341) (lf 18143619768341)) (lf 1482805) (lf 1794261) (lf 1657386792527724592)) (node (node (lf 6375596055) (lf 16107044869) (lf 6375596055) (lf 6375596055)) (lf 68723570860061) (lf 139103053766869) (lf 140203706269886))) (node (node (node (lf 1351813) (lf 3457321) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 139648178307096) (lf 127005338427555) (lf 127005338427555)) (lf 15369609413) (lf 131407143297191)) (node (node (lf 3422740499) (lf 3375445) (lf 3422740499) (lf 3422740499)) (node (lf 15906349229) (lf 15705358438) (lf 15906349229) (lf 15906349229)) (lf 5167996997) (lf 9298240007368016167116)) (node (node (lf 50029859659795) (lf 3408249) (lf 50029859659795) (lf 50029859659795)) (lf 103366241058964) (lf 14832804037) (lf 24831082546)) (node (node (lf 270367) (lf 12080021511) (lf 270367) (lf 270367)) (lf 851282596235411612) (lf 8523604055) (lf 3293443))) (node (node (node (lf 237585) (lf 3473717) (lf 237585) (lf 237585)) (node (lf 97318121824393) (lf 119858847760436) (lf 97318121824393) (lf 97318121824393)) (lf 127007486173379) (lf 15638257833)) (node (node (lf 46732801155093) (lf 3490139) (lf 46732801155093) (lf 46732801155093)) (lf 12819243183) (lf 8707854109071898132676) (lf 13503584176538181550126)) (node (node (lf 837756402579759250) (lf 3383707) (lf 837756402579759250) (lf 837756402579759250)) (lf 136351858458792) (lf 14967038151) (lf 1153058409375531192)) (node (node (lf 6644097059) (lf 16107044871) (lf 6644097059) (lf 6644097059)) (lf 4228341791) (lf 140202699579551) (lf 3260685))) (node (node (node (lf 1679533) (lf 3309885) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 138550948364346) (lf 129204361732267) (lf 129204361732267)) (lf 15638143173) (lf 130857723322570)) (node (node (lf 1677910035) (lf 3506533) (lf 1677910035) (lf 1677910035)) (lf 91882494582086001678942224) (lf 13893198023) (lf 140203773452463)) (node (node (lf 10805813397) (lf 12080021509) (lf 10805813397) (lf 10805813397)) (lf 105015911211163) (lf 190221820584010) (lf 2089087)) (node (node (lf 55528894308389) (lf 14227767313) (lf 55528894308389) (lf 55528894308389)) (lf 1441185969645944864) (lf 6913024035) (lf 3326229)))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 92369177608216) (lf 56627600613411) (lf 56627600613411)) (lf 1613893) (lf 1062977070777794724)) (node (node (lf 270353) (lf 3227975) (lf 270353) (lf 270353)) (node (lf 7315234853) (lf 126458467762266) (lf 7315234853) (lf 7315234853)) (lf 129206509478091) (lf 139104127639781)) (node (node (lf 1261025489527685128) (lf 3457393) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1387141674136125476) (lf 1761475) (lf 141303419363561)) (node (node (lf 12819112095) (lf 16912449541) (lf 12819112095) (lf 12819112095)) (lf 8389107757) (lf 139103053717661) (lf 141304224751857))) (node (node (node (lf 188423) (lf 3195179) (lf 188423) (lf 188423)) (node (lf 1035923583015338118) (lf 117659019165736) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1630279) (lf 127558852591782)) (node (node (lf 10403094675) (lf 3490133) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 139653412798566) (lf 3288719399) (lf 3288719399)) (lf 7315497029) (lf 9298226494919463764140)) (node (node (lf 10404368998033204142098) (lf 3506553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3422871575) (lf 121510330671253) (lf 3080313)) (node (node (lf 270361) (lf 14227767303) (lf 270361) (lf 270361)) (lf 1135011022027194524) (lf 52232909938767) (lf 3449251))) (node (node (node (lf 368669) (lf 3408183) (lf 368669) (lf 368669)) (node (lf 101716168319113) (lf 131953475846196) (lf 101716168319113) (lf 101716168319113)) (lf 14027382981) (lf 16712016101)) (node (node (lf 83418980840616371454885892) (lf 3408225) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040452267) (lf 6376005711) (lf 132507192090799)) (node (node (lf 1286173) (lf 3506559) (lf 1286173) (lf 1286173)) (lf 34638710399027) (lf 14564384981) (lf 25502392380)) (node (node (lf 11208532131) (lf 16912449543) (lf 11208532131) (lf 11208532131)) (lf 8523341871) (lf 1144036915530023070) (lf 3211535))) (node (node (node (lf 647185) (lf 3440961) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 125358553464916) (lf 102816082649251) (lf 102816082649251)) (lf 14564335753) (lf 130857655943338)) (node (node (lf 5838675991) (lf 3424615) (lf 5838675991) (lf 5838675991)) (lf 1080961229026328720) (lf 16040714439) (lf 9372026984762365821102)) (node (node (lf 14832345237) (lf 14227767301) (lf 14832345237) (lf 14832345237)) (lf 855787295844155546) (lf 190221619118106) (lf 210015244501054)) (node (node (lf 88255274414894044026257412) (lf 14630469649) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 175926021586976) (lf 59930162520101) (lf 3277079)))) (node (node (node (node (lf 873787397950718084) (lf 3162407) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154436131) (lf 117657945423896) (lf 3154436131) (lf 3154436131)) (lf 55531042086981) (lf 56631493189671)) (node (node (lf 1319057) (lf 3244363) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 138553095848026) (lf 11611234469) (lf 11611234469)) (lf 129206509461699) (lf 139104127639725)) (node (node (lf 6789122479188201341064) (lf 3359091) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1387141674136010772) (lf 981902380739608722) (lf 141303419314385)) (node (node (lf 14966579355) (lf 139271) (lf 14966579355) (lf 14966579355)) (lf 95509714816837451367415836) (lf 1135028616763637916) (lf 141304157634800))) (node (node (node (lf 1237127) (lf 3391789) (lf 1237127) (lf 1237127)) (node (lf 10920688686960707141640) (lf 15704850472) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 56630687948871) (lf 136904835916005)) (node (node (lf 1269907) (lf 3424599) (lf 1269907) (lf 1269907)) (node (lf 4228243499) (lf 17047568510) (lf 4228243499) (lf 4228243499)) (lf 14832738507) (lf 62129856897103)) (node (node (lf 102815008792731) (lf 3375485) (lf 102815008792731) (lf 102815008792731)) (lf 170427658059798) (lf 188022797295686) (lf 141303956185273)) (node (node (lf 88521156264080) (lf 14630469639) (lf 88521156264080) (lf 88521156264080)) (lf 4228341791) (lf 69825364451359) (lf 3383707))) (node (node (node (lf 1286289) (lf 3522871) (lf 1286289) (lf 1286289)) (node (lf 8560081976655523119240) (lf 116560715481146) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14564335815) (lf 136905372803241)) (node (node (lf 99516339658901) (lf 3514795) (lf 99516339658901) (lf 99516339658901)) (lf 8781505959783715651750) (lf 7449731147) (lf 140203907735759)) (node (node (lf 2214830101) (lf 1106053) (lf 2214830101) (lf 2214830101)) (lf 94902964506261946789871642) (lf 14564384921) (lf 141304224653501)) (node (node (lf 1351717) (lf 10200743953) (lf 1351717) (lf 1351717)) (lf 105015844126878) (lf 23623090208) (lf 3326223))) (node (node (node (lf 1302673) (lf 3547567) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 136353669906516) (lf 837765199746654370) (lf 837765199746654370)) (lf 972891882010476680) (lf 62129722662957)) (node (node (lf 5838725143) (lf 3178861) (lf 5838725143) (lf 5838725143)) (lf 3959857203) (lf 5436465229) (lf 62129856946257)) (node (node (lf 2214846491) (lf 14630469637) (lf 2214846491) (lf 2214846491)) (lf 4094124085) (lf 122610379350171) (lf 141304358887647)) (node (node (lf 125905692565667) (lf 15435874321) (lf 125905692565667) (lf 125905692565667)) (lf 5033730115) (lf 1603340847750594596) (lf 3490073))))) (node (node (node (node (node (lf 548899) (lf 3277083) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 16107315312) (lf 125906229502117) (lf 125906229502117)) (lf 11880144576919061954627) (lf 130307766132901)) (node (node (lf 1695879) (lf 3178821) (lf 1695879) (lf 1695879)) (node (lf 3020251173) (lf 126458199326806) (lf 3020251173) (lf 3020251173)) (lf 1663051) (lf 13429734148748914294828)) (node (node (lf 963853893275631750) (lf 3244399) (lf 963853893275631750) (lf 963853893275631750)) (lf 417811) (lf 16174948557) (lf 1657386792662171696)) (node (node (lf 4228112411) (lf 15436128358) (lf 4228112411) (lf 4228112411)) (lf 33539064504349) (lf 14967070875) (lf 140754603065534))) (node (node (node (lf 565253) (lf 3375401) (lf 565253) (lf 565253)) (node (lf 96218610196643) (lf 131951596797976) (lf 96218610196643) (lf 96218610196643)) (lf 125907840311491) (lf 1612349146650951718)) (node (node (lf 1812111379) (lf 3211601) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 136354743648356) (lf 15906250925) (lf 15906250925)) (lf 1053962173263995074) (lf 139104396091565)) (node (node (lf 7969822190145161560200) (lf 3539315) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366442524836) (lf 186922681532436) (lf 9445818464106941382832)) (node (node (lf 1318945) (lf 10201653272) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 8523604059) (lf 3227907))) (node (node (node (lf 9740061023700435124228) (lf 3375413) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1333091880732491784) (lf 102266661453876) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 14430101703) (lf 132506789404841)) (node (node (lf 46732801122323) (lf 3391835) (lf 46732801122323) (lf 46732801122323)) (node (lf 91277957943850287122169894) (lf 139654620758136) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14832738501) (lf 69826438291503)) (node (node (lf 120407194820755) (lf 3506557) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280857) (lf 14967054551) (lf 140754200232120)) (node (node (lf 6644080675) (lf 15436144742) (lf 6644080675) (lf 6644080675)) (lf 8523341871) (lf 140202699612367) (lf 3178765))) (node (node (node (lf 1679493) (lf 3522875) (lf 1679493) (lf 1679493)) (node (lf 25841543503907) (lf 15704997946) (lf 25841543503907) (lf 25841543503907)) (lf 14564335813) (lf 131407546245291)) (node (node (lf 7822230218758660702340) (lf 3391845) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 62125695672361) (lf 14027448519) (lf 140203773485263)) (node (node (lf 10537361557) (lf 10201636888) (lf 10537361557) (lf 10537361557)) (lf 105016045559979) (lf 16711884953) (lf 140754468700348)) (node (node (lf 55528894275619) (lf 12080783412) (lf 55528894275619) (lf 55528894275619)) (lf 4228358177) (lf 6778806339) (lf 3195157)))) (node (node (node (node (lf 1597573) (lf 3391779) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 16912621692) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13624729795) (lf 129757943210148)) (node (node (lf 927837191354318982) (lf 3342661) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094042157) (lf 138552827412566) (lf 4094042157) (lf 4094042157)) (lf 1486230763086635074) (lf 139104396091627)) (node (node (lf 13745439023113) (lf 3375473) (lf 13745439023113) (lf 13745439023113)) (lf 33538661834789) (lf 1745091) (lf 141303419363565)) (node (node (lf 6375858207) (lf 16107217008) (lf 6375858207) (lf 6375858207)) (lf 4094074925) (lf 139103053766861) (lf 141304359002361))) (node (node (node (lf 1613957) (lf 3506473) (lf 1613957) (lf 1613957)) (node (lf 783718705347707014) (lf 98967321215016) (lf 783718705347707014) (lf 783718705347707014)) (lf 15369674949) (lf 130857454854342)) (node (node (lf 3422773267) (lf 3391829) (lf 3422773267) (lf 3422773267)) (node (lf 8707709976289488486564) (lf 131956831289446) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315497035) (lf 9298240007368016167084)) (node (node (lf 50031738740763) (lf 3424633) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163456660) (lf 14832803989) (lf 2039929)) (node (node (lf 2214830105) (lf 12080701492) (lf 2214830105) (lf 2214830105)) (lf 1135011022429913260) (lf 6376054815) (lf 3326211))) (node (node (node (lf 368657) (lf 3506485) (lf 368657) (lf 368657)) (node (lf 101716168335497) (lf 125356405981236) (lf 101716168335497) (lf 101716168335497)) (lf 127008023044291) (lf 136905372803301)) (node (node (lf 46732801187861) (lf 3539291) (lf 46732801187861) (lf 46732801187861)) (lf 16040468655) (lf 1695823) (lf 132507192090855)) (node (node (lf 981871590655615122) (lf 3408255) (lf 981871590655615122) (lf 981871590655615122)) (lf 136351858458776) (lf 14967038103) (lf 2072701)) (node (node (lf 3422904355) (lf 16107233392) (lf 3422904355) (lf 3422904355)) (lf 8523341883) (lf 1144036915530088654) (lf 3293453))) (node (node (node (lf 918828892453732484) (lf 3350935) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 139650460008506) (lf 102815948431523) (lf 102815948431523)) (lf 14564237449) (lf 130857723322538)) (node (node (lf 47830433718291) (lf 3539301) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849705) (lf 14966972619) (lf 9372026984762366017742)) (node (node (lf 12684894365) (lf 12080685108) (lf 12684894365) (lf 12684894365)) (lf 855787295844155546) (lf 1558297154224209946) (lf 69826438225983)) (node (node (lf 55528894341157) (lf 14228267092) (lf 55528894341157) (lf 55528894341157)) (lf 175926021685296) (lf 13060754226330580041762) (lf 3162391)))) (node (node (node (node (lf 1335443) (lf 3195173) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 98966247473176) (lf 3154452519) (lf 3154452519)) (lf 46734412128323) (lf 1892455)) (node (node (lf 401425) (lf 3342663) (lf 401425) (lf 401425)) (node (lf 7315365933) (lf 15705260122) (lf 7315365933) (lf 7315365933)) (lf 120410282221763) (lf 130307900350669)) (node (node (lf 1261025489527668744) (lf 3482023) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387141674136125460) (lf 1761427) (lf 141303419363537)) (node (node (lf 14966595743) (lf 16912523388) (lf 14966595743) (lf 14966595743)) (lf 8389107741) (lf 1135028616763703500) (lf 141304291885304))) (node (node (node (lf 319495) (lf 3244331) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 119858042454056) (lf 1384489) (lf 1384489)) (lf 47834057990211) (lf 1071984270166769830)) (node (node (lf 1220755) (lf 3539285) (lf 1220755) (lf 1220755)) (node (lf 4228259887) (lf 16108044400) (lf 4228259887) (lf 4228259887)) (lf 12249124497688531386436) (lf 9298240007367613317292)) (node (node (lf 10404369013426501156891) (lf 3539321) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228177943) (lf 990910679573102740) (lf 3080313)) (node (node (lf 88521357631641) (lf 14228185172) (lf 88521357631641) (lf 88521357631641)) (lf 1564735) (lf 69825364451415) (lf 3482023))) (node (node (node (lf 630813) (lf 3424567) (lf 630813) (lf 630813)) (node (lf 128105521160357) (lf 136351522422836) (lf 128105521160357) (lf 128105521160357)) (lf 14564253893) (lf 136904835899561)) (node (node (lf 99516071190675) (lf 3440993) (lf 99516071190675) (lf 99516071190675)) (lf 12819226791) (lf 7449747535) (lf 140203907735783)) (node (node (lf 2214830107) (lf 3539327) (lf 2214830107) (lf 2214830107)) (lf 34638710399003) (lf 136903762043093) (lf 208915598770236)) (node (node (lf 11476967587) (lf 16912539772) (lf 11476967587) (lf 11476967587)) (lf 8523341855) (lf 1144036915261587614) (lf 3244303))) (node (node (node (lf 647199) (lf 3473729) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 126458065109076) (lf 129204361715875) (lf 129204361715875)) (lf 15638077577) (lf 1941613)) (node (node (lf 2080563219) (lf 3457383) (lf 2080563219) (lf 2080563219)) (lf 1080961229026295952) (lf 16040845519) (lf 9372026984762097385646)) (node (node (lf 14832607389) (lf 14228168788) (lf 14832607389) (lf 14832607389)) (lf 103366643761306) (lf 1558297154224209946) (lf 1720444884026638398)) (node (node (lf 99517145063587) (lf 14630920282) (lf 99517145063587) (lf 99517145063587)) (lf 175925887369248) (lf 55531981545509) (lf 3375385)))) (node (node (node (node (lf 1089541) (lf 3211559) (lf 1089541) (lf 1089541)) (node (lf 56628003266595) (lf 119856968712216) (lf 56628003266595) (lf 56628003266595)) (lf 11953868503918561476612) (lf 61029808136231)) (node (node (lf 1450129) (lf 3260747) (lf 1450129) (lf 1450129)) (node (lf 12684992683) (lf 139652607492186) (lf 12684992683) (lf 12684992683)) (lf 129207314800843) (lf 139104396091621)) (node (node (lf 7969714099905612644488) (lf 3391859) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916265447589) (lf 1744981) (lf 9445818464107210014928)) (node (node (lf 12819095703) (lf 1187847) (lf 12819095703) (lf 12819095703)) (lf 103916399665325) (lf 1135028616360984732) (lf 3162371))) (node (node (node (lf 1368199) (lf 3457327) (lf 1368199) (lf 1368199)) (node (lf 1333091880732508196) (lf 131952670539816) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 12027664488512300269574) (lf 15638257893)) (node (node (lf 1220629) (lf 3473751) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 136355548954736) (lf 7449468971) (lf 7449468971)) (lf 15906480331) (lf 62129856897071)) (node (node (lf 120407194837147) (lf 3391869) (lf 120407194837147) (lf 120407194837147)) (lf 170428463366166) (lf 188022797295638) (lf 141303956054201)) (node (node (lf 1335331) (lf 14630838362) (lf 1335331) (lf 1335331)) (lf 8523341883) (lf 69825364418639) (lf 3178761))) (node (node (node (lf 1417361) (lf 3359035) (lf 1417361) (lf 1417361)) (node (lf 8560118005452542083208) (lf 117660227125306) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15638077639) (lf 16175145129)) (node (node (lf 117108525703317) (lf 3539297) (lf 117108525703317) (lf 117108525703317)) (lf 1450033) (lf 6375989319) (lf 140203907735727)) (node (node (lf 4093911069) (lf 1187845) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051498) (lf 136903762043033) (lf 141304224522429)) (node (node (lf 29139809902627) (lf 10201735192) (lf 29139809902627) (lf 29139809902627)) (lf 139650796044462) (lf 193520355377184) (lf 3358995))) (node (node (node (lf 1433745) (lf 3391811) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438178) (lf 138552693194836) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1044949476048404616) (lf 68727060930637)) (node (node (lf 84023517438318590189256710) (lf 3195245) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3557187619) (lf 7583965263) (lf 62129856946225)) (node (node (lf 2214846487) (lf 14630821978) (lf 2214846487) (lf 2214846487)) (lf 4094124077) (lf 14832853195) (lf 141304358887615)) (node (node (lf 125906229436579) (lf 15436226662) (lf 125906229436579) (lf 125906229436579)) (lf 6644342851) (lf 1603336999258325028) (lf 3522841))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391773) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 16643981329) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13356277955) (lf 128108474179749)) (node (node (lf 1433759) (lf 3195205) (lf 1433759) (lf 1433759)) (node (lf 4094009387) (lf 15705227350) (lf 4094009387) (lf 4094009387)) (lf 43435877294147) (lf 13429788193594314162220)) (node (node (lf 963857191810515078) (lf 3285391) (lf 963857191810515078) (lf 963857191810515078)) (lf 3959840803) (lf 1080978823360118928) (lf 13577312605488510795824)) (node (node (lf 6375596059) (lf 1916933) (lf 6375596059) (lf 6375596059)) (lf 68723570860085) (lf 14698504347) (lf 140754602934462))) (node (node (node (lf 1122437) (lf 3408169) (lf 1122437) (lf 1122437)) (node (lf 127004935774371) (lf 136349643374616) (lf 127004935774371) (lf 127004935774371)) (lf 125908377182403) (lf 131407277777095)) (node (node (lf 3422724115) (lf 3260753) (lf 3422724115) (lf 3422724115)) (node (lf 12684992677) (lf 138553766936676) (lf 12684992677) (lf 12684992677)) (lf 1679437) (lf 139104127590605)) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (lf 103366442524820) (lf 186922681532436) (lf 9445818463007429755056)) (node (node (lf 2214846489) (lf 11274616839) (lf 2214846489) (lf 2214846489)) (lf 139100905971885) (lf 6376087583) (lf 3260675))) (node (node (node (lf 11342651529) (lf 3391797) (lf 11342651529) (lf 11342651529)) (node (lf 101716168335525) (lf 116560312827956) (lf 101716168335525) (lf 101716168335525)) (lf 15503843527) (lf 16712016103)) (node (node (lf 29139004497941) (lf 3440987) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 139654889193596) (lf 11879702699) (lf 11879702699)) (lf 15906480325) (lf 13503521126143398363182)) (node (node (lf 120409073901723) (lf 3539325) (lf 120409073901723) (lf 120409073901723)) (lf 136901614182553) (lf 14564384967) (lf 136904768684216)) (node (node (lf 2886000675) (lf 1916935) (lf 2886000675) (lf 2886000675)) (lf 8523341855) (lf 140202699612319) (lf 3195149))) (node (node (node (lf 1417373) (lf 3178813) (lf 1417373) (lf 1417373)) (node (lf 1342097980676988962) (lf 131953878499386) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 15638077637) (lf 130307900137643)) (node (node (lf 7822230220957683957892) (lf 3424613) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7583703085) (lf 14966989007) (lf 140203773485231)) (node (node (lf 12684861595) (lf 11274616837) (lf 12684861595) (lf 12684861595)) (lf 105016045559963) (lf 1117012018962530456) (lf 139104060407996)) (node (node (lf 29140078370853) (lf 12482723857) (lf 29140078370853) (lf 29140078370853)) (lf 4228259873) (lf 6778806307) (lf 3227925)))) (node (node (node (node (lf 1204359) (lf 3457315) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 17046683665) (lf 1368103) (lf 1368103)) (lf 1630403) (lf 127558718357668)) (node (node (lf 1187857) (lf 3162439) (lf 1187857) (lf 1187857)) (node (lf 7315267629) (lf 139652339056726) (lf 7315267629) (lf 7315267629)) (lf 1486237360290627659) (lf 132507057873101)) (node (node (lf 1261025489527685140) (lf 3408241) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 33538661834773) (lf 1745043) (lf 132507192107217)) (node (node (lf 10805829787) (lf 16643981317) (lf 10805829787) (lf 10805829787)) (lf 4094074909) (lf 139103053766813) (lf 141304359002353))) (node (node (node (lf 1105927) (lf 3522857) (lf 1105927) (lf 1105927)) (node (lf 1035920284480454790) (lf 102265856147496) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 125908377247941) (lf 130857454854310)) (node (node (lf 10109040946669330530323) (lf 3424597) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 1433647) (lf 136354877866086) (lf 1433647) (lf 1433647)) (lf 5436448837) (lf 8855504637150434525356)) (node (node (lf 50031738707987) (lf 3449251) (lf 50031738707987) (lf 50031738707987)) (lf 4228276263) (lf 121510599237781) (lf 3080313)) (node (node (lf 2214830105) (lf 12482723847) (lf 2214830105) (lf 2214830105)) (lf 1135011022429913244) (lf 8523604047) (lf 3350935))) (node (node (node (lf 630801) (lf 3522869) (lf 630801) (lf 630801)) (node (lf 128105521160359) (lf 126455917625396) (lf 128105521160359) (lf 128105521160359)) (lf 127008023109831) (lf 16175145189)) (node (node (lf 83417800140907063963435012) (lf 3318163) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11745452199) (lf 5436465227) (lf 140203907735787)) (node (node (lf 981886983818403986) (lf 3441023) (lf 981886983818403986) (lf 981886983818403986)) (lf 136351858360472) (lf 14430036119) (lf 25502392428)) (node (node (lf 6644129827) (lf 16643981319) (lf 6644129827) (lf 6644129827)) (lf 69823216705583) (lf 1004422578034032798) (lf 3326221))) (node (node (node (lf 253969) (lf 3375425) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 117661971955796) (lf 129204227498147) (lf 129204227498147)) (lf 15637979273) (lf 1071986469458493610)) (node (node (lf 2080579607) (lf 3359079) (lf 2080579607) (lf 2080579607)) (lf 132503030833321) (lf 16040714443) (lf 9372026984762366017710)) (node (node (lf 14832378013) (lf 12482723845) (lf 14832378013) (lf 14832378013)) (lf 104466222637226) (lf 190221820583962) (lf 210015244632158)) (node (node (lf 88253503491431971867082756) (lf 14362001425) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 175926021685280) (lf 1876069) (lf 3211543)))) (node (node (node (node (lf 1597587) (lf 3227941) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 102264782405656) (lf 56628003282983) (lf 56628003282983)) (lf 55530505150531) (lf 61029808365639)) (node (node (lf 663569) (lf 3162443) (lf 663569) (lf 663569)) (node (lf 90673421238059478307651620) (lf 131956025983066) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 129206375243971) (lf 130307900350637)) (node (node (lf 101715094462601) (lf 3506545) (lf 101715094462601) (lf 101715094462601)) (lf 1387137825643986964) (lf 1794243) (lf 141303419347177)) (node (node (lf 10671579287) (lf 17046683653) (lf 10671579287) (lf 10671579287)) (lf 68723570810925) (lf 995415378645057692) (lf 141304291885296))) (node (node (node (lf 581639) (lf 3260715) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 125355600674856) (lf 26940786663461) (lf 26940786663461)) (lf 56630151012419) (lf 130857387475110)) (node (node (lf 10403111059) (lf 3359063) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 16644915320) (lf 7449485359) (lf 7449485359)) (lf 14027432139) (lf 1957999)) (node (node (lf 10404369013426501148690) (lf 3187075) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 170428463464486) (lf 1761367) (lf 3080313)) (node (node (lf 88521290514576) (lf 14362001415) (lf 88521290514576) (lf 88521290514576)) (lf 516155) (lf 52232909938719) (lf 3514795))) (node (node (node (lf 630829) (lf 3473719) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 138550545711156) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15637995717) (lf 15638241449)) (node (node (lf 99516339626131) (lf 3473761) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 5302214727) (lf 132507192058063)) (node (node (lf 1946378261) (lf 1105925) (lf 1946378261) (lf 1946378261)) (lf 33539064487963) (lf 119311441764505) (lf 208915598770236)) (node (node (lf 11476983971) (lf 17046683655) (lf 11476983971) (lf 11476983971)) (lf 140200551866543) (lf 6376005665) (lf 3260687))) (node (node (node (lf 647215) (lf 3506497) (lf 647215) (lf 647215)) (node (lf 129205167055019) (lf 15705210964) (lf 129205167055019) (lf 129205167055019)) (lf 15638143113) (lf 68727060930661)) (node (node (lf 47830836371475) (lf 3506535) (lf 47830836371475) (lf 47830836371475)) (lf 1080961228892078224) (lf 8781650092566125297862) (lf 9372022478413690945710)) (node (node (lf 8117414157133615939732) (lf 14362001413) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 104466155389082) (lf 14967087323) (lf 1720444884026638398)) (node (node (lf 125905424130211) (lf 15301640209) (lf 125905424130211) (lf 125905424130211)) (lf 1597507) (lf 59930162274341) (lf 3408153)))) (node (node (node (node (lf 73733) (lf 3227943) (lf 73733) (lf 73733)) (node (lf 6912532515) (lf 125354526933016) (lf 6912532515) (lf 6912532515)) (lf 11953940561512599404548) (lf 1612349146651181126)) (node (node (lf 1712273) (lf 3342667) (lf 1712273) (lf 1712273)) (node (lf 15906218155) (lf 126459138850916) (lf 15906218155) (lf 15906218155)) (lf 129207314768067) (lf 132507057823949)) (node (node (lf 7969822190145161576596) (lf 3424627) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916265447573) (lf 22817710148) (lf 9445818464107210014896)) (node (node (lf 14966579351) (lf 1105937) (lf 14966579351) (lf 14966579351)) (lf 103916399665309) (lf 1826911) (lf 3187075))) (node (node (node (lf 1630343) (lf 3178801) (lf 1630343) (lf 1630343)) (node (lf 10920688686960707141640) (lf 136350717116456) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12027736546106338197510) (lf 128108608659625)) (node (node (lf 29138736029715) (lf 3490135) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 138554572243056) (lf 4228243495) (lf 4228243495)) (lf 14027432133) (lf 69826572574799)) (node (node (lf 102814874558611) (lf 3416479) (lf 102814874558611) (lf 102814874558611)) (lf 1396149972701069334) (lf 188022327394326) (lf 136904835801273)) (node (node (lf 2617548835) (lf 15301640199) (lf 2617548835) (lf 2617548835)) (lf 516143) (lf 69825364418591) (lf 3211529))) (node (node (node (lf 1679505) (lf 3391803) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123400) (lf 119859250413626) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15638143175) (lf 16712016041)) (node (node (lf 117110136316053) (lf 3195235) (lf 117110136316053) (lf 117110136316053)) (lf 3288719401) (lf 7449731143) (lf 140203773485287)) (node (node (lf 4093878293) (lf 1089553) (lf 4093878293) (lf 4093878293)) (lf 11584834534455804051482) (lf 16711885013) (lf 139104127525053)) (node (node (lf 55528088969251) (lf 11274616849) (lf 55528088969251) (lf 55528088969251)) (lf 139650796044446) (lf 193520355377184) (lf 3391763))) (node (node (node (lf 1695889) (lf 3424579) (lf 1695889) (lf 1695889)) (node (lf 1053944579064430763) (lf 139652204838996) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1044953874094915720) (lf 68727060930605)) (node (node (lf 87421443301523) (lf 3309933) (lf 87421443301523) (lf 87421443301523)) (lf 3557187603) (lf 7583965261) (lf 62129856716849)) (node (node (lf 4228128799) (lf 15301640197) (lf 4228128799) (lf 4228128799)) (lf 4094124061) (lf 14832853147) (lf 141304358756543)) (node (node (lf 99517413531813) (lf 1916945) (lf 99517413531813) (lf 99517413531813)) (lf 5033746499) (lf 13134568224772871192612) (lf 3162395))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x25245e18c918d6e1b544cb8c8f87861dc25e1cbc3041e18ba5bac023003e0ba45ba47b78f6e23aa646c3450e89322e1a2874299131d6c3064c878e9e32165c9893a97df15743a34bdd8ca6191c62d4bcb931e2f2c5b3896317ba25ac5fc802300420d1c4b382f9062e211c42687b10f6e209c4598bef0e82158c61a4c578d9e2cea5f7c023003e2fba5e5c98f1796315a636c9410e9d2f2e5b389630aca2f2c5ee896b0046008417c8317108a211c42487bb0f621ecc4a4882710e2250464089970f1a1e44636899313161d1c4b38adf0caa25fa641c93f104d2f2e5ee896b16ce258c0118021068e1cec4b382f9062e211442387bb0f622524413887118da265c1e18bcb0ee2083c10c86b70c5e260a636c023003e1e444c582e904760cd43c68c6d07d932062d58c7c98af263c4bb8bdd12d6008c01082f9062e21343db88b3004a008462b4c7f87221d4a63ec3c30ee531ee5af853a98f324bc45d4c778b562c4c29d4c75929622da5eecb6712c60d145ee8bf98aca1d125eecc750e722fdc4b3864717f22f7263acb6712c631ce1a28c4f8aca1d1a5f7cbef04812f76329864717ba260c627897e98e3196c3cb4c6f840619443064c6d8722264a635c023004231a617c8bac98cf080c3288c658d161832608c4d318211f6e10c8bc28f5f01e43d787da96cf03cc5b34c638eee31861f986ff0bbd317e1c3835e98bb16842b74c5b9306310c4bf4c219842149a62cc8ad127e234a5b3c977004a008400f81b3022a2d9c3fb4c578a12149c4b94c558b3e177a5b2c7b116c9314e0d9811498a30e843b34c4f985e310a626c69f00d920be3dc882e98971b0c3b74829925e20a2624cb9311c5311e61f8752988b19d43a84c43804a008c5c14c41885a182a604c6a3181130fe5698848987b2b4c4574c3b8d7230e62f1861e986f178c3114c3597a225ca619c5e30d721882618c5ab0ee530be6058826985b1724615c6e90f0530a6224862c984f176c3b78c2597262342611c2d50119308645785e1183f1ecc46a4b099612252260ec6410e81306e219861e9833303c4384c178f6e24cc3994c158b5e304e2ef8c1189aa1dba5eec023003e197c5ee4c0f927e211a606cbaf0edd302e49f88e498131a940364c0795ce20923fdc8db0ff530165fd8730980719643a04c0190a22ffe4a5886e97fb1ecc49647ff926e1ffa5fdc92d125e21ca5fcc21913052fde32f8b9c97eb1dcc270877097e70de43b24bf180f204cc3e98801927220025f7c023003e0864122898305d219044c54bed8cee2d2a5f5cbe710892e563998b950ee52fa629d84df0edd2f9e3dd89490ee52f961d0837097c7080c32b860c97c324c4593862090570e043a947b58f6a20aa5efc6a900d92f76120896697b71b543c24bd98e6a1d4c5ebc92b17ab24fc49e4bd38f6224f43a94bd1804a00842914bcf8c761d1a5e6c5590e812f2e011802105f20c5c19b8bc995ce21125e3c7b111e12f162d287729787008c00f8bc196da09025c0cb8110552efe19b8bbd96fa21425ddc6b70c5d2ee65968312909f1ee44274bb7976622b25dac7bb12921dc25d9c7b1176324ac3994baf972a1cca5d6c735125624fc423831697571edc4594ba98a462e9e474891511612e9618b8ba391662e8646d884c973f24fc4564b9d86861d1a5cdcb1d10952e6635c8b978e6e1dc45cac9291727252c4a44b8b8bc62e2a5c8c67712fd2e3e30f8b8d969e24a25c5c02500462e262fe8b2f965e1cd25c3c92d125e24425c2c7a902652e0e2f185fc970324544984b7f8f3e20c4133481f924e207a42ec7bb10b92df63dd8b7b92521cd25bcc2fb16ef008c010831696eb09145b6cb6d10552dce216848296e318ec3a04b6f8d7e1dc25b6c7b516d724c439a4b698d261d8a5b3c5090f6225cc5b2c8ad0a452d8e2af874096c310ec29d84e10c3d2d7e45d8b5d925e253a5adc4490c652d663ea8893924e224a2d9c5b3087614ea596c735106f2cb442347a9900a1ea441b826696af1124323863296ab0bec1c3831296a70be410c83170c462d464228b4f929623ba5a6c4c500d92d2e2f185fa969305d42cd84bb099219c259ac4bb16692d1e17c8949129e1eec3d9884510de215418a83ef02160ce25a2c60f0c1a131c350806c967b13cc59e4b4384f219ca5a0c2270c9218ca59fc6cd0ce52cf616c808c96771e443c14b398c4208f459bc8ef1296209259ac4bd0ec12cce36d8b318f1e1e0a597c8e5165b24fc4954b2b81f603e456d4b2990ae2c9e48a88f4964b1f4403c4b23817a1482590c1db0c212c7e1ec85cb0f152c763da88e8963703cc19c4b1984320cda58bc0f3162b032c29e852116272c2445b4b118cca1dec3b14b0f8f62211c18a4b0d8f42001a585c0c50a412c263dd88aa960f2114582c7bb116e14ea576c00703da2bb2581c5190a2e006a580c58d00d92bfe1d28ae295fb19b433982ab097a01b257dc1db03b12be63e98af780b21e8c3e34af58f3e0314579c79d000d2bc624f867095df001c576c0590f3a24dc3e24aeb866e2ba64948ae792962142572c7d1126e228a571c69b0d3201b2570c3cd0ee12b7e33b8add87221d4256dc21f04422b6600380790f4224e43e94ad78fa601e256ac74f15a71ecc4a04ad18e561cc448d894b12512b3e204866a959b089c3194acb83ea0ca2564c2030c1d) (ReplayFast.packedGroup 6 0x28246a9859f1c3a35743a04e1d8b3e354c6ea89f11c0a283470a8a091c1a281464189e51c423872711c1db0bf5387670e874f0cee27e2710ce151412354c2cf893d0f62234c2ed81b313ba157c6464c838722197c4f082e91905387e62383129907191c32989fd13f2086433b81eb0eae08f4641893c9c3b357470dc6530e8135762b18d5c9baf375c08e4e19870e1d4a70bc0e90a7938565d98e05141a37646a9807f00be20ac4f4874f0ea619d41bc8a010a163854335850d094138563c08e139a9a0dc2706ce05141a37646ea807f00f638343bf87910b9e28242bd8733125637be3d8893d1bdd38466b283709b0719d46c14e0d9bb23814506809f013a38345048e070e46383e397867519bd3836703809f013a19643924e0b8cea381c3914e098f6224f43a74e078d9e2802702cdd51aa601fc03d858b0b9d380e35c876e9c031cc433b8cde9bff0de45ec4bb3976624f2688c5e31a2137f61c88dea9bf72d3c49d4df98e5218826fbc75303d637c64a3884f062537666ec859f00fe01ec2e9857b1be137d64a48df3929624326f8ca0d142201f403d83e118fa25243dd893b1bdf1d4c1bc838106e227a26f6c0df024937ae64287529bd31d3c6f3cc850edd379666f87309bc720bc1224de183660e446efc5db1bbb1d4c6edcbd511a537666a9807f00f6162c2e94dd78a6611ea592c6fb0bb11e7e3cf8221164937562848d529ba70edc4f44dd18cbe27826e7c2f9062537361bc86750ec5372e1da87849b930ed43828dc78d6e1e126e2c82911a9370e1a783289b831e3c6b74dbf87ca176a6dec34b01be0d3a6ddc1b313b936e60f58b4a9b6f15746464db587861dda6d9c09f013a1c943ac87209b63027c04e87930c821c926d7c6b70edd36b604f809900be258423d84810826366432988ef13f210c43dd8acf11c636ae33a85f896b310f45ac80789b5336944fe4da79af223426d2c09f0132368e22486470ab212026d0c5590e8d367e3988a089b3b0d146ab89dc9b37032c18b4d998ca6197c4fc89e11b2f178c6cac2190c41364e3dd891b05f21caa5e3c2190e5618845e3891c9b230f0c63e8d8f866e36364a78855925e21526c5c94f1b1324bc4794d8792a636165d5851e8def1a3437b4d838cd628026c0c68d140135fe05e85249afb1ccc6bdc9291af31eec4a48c7c9aef10cc5824d75917e236c42c4d73917224fc48e4d71843227826b7cd3d140135b66a589dc9ad7350c3994d69817a353a6b3c1b30e66176c60fcc1f125935961bc87529ac710cc04f80990ca611ec4fc841303d62e0a6b0c2191abf0ba41214d5d93ba356e07981b31ab314f445b87bb11a2176a6abc1b30bb5355660b853c9aa7017c02d85770b2d354663a89289a87350c4944d4f976e14826a6c07b00b602ec0a64d4b81e614f26a4c2f90629305e60b88be9a8f016c4b080b501cd35164558d4381e61eec45b853c9a6f34dc18a4ccf80fe333c3354d4180fa01ec69fc3a107b534f604f809d0d9e1a343914d3b99ba27941a189e11a730ba43824d3798ea211269ac519029534ce219847c989331242fd4d318d6e1e0a697c3790ecd34b61a187429a572cbc2fd4d29877a2f12693c78f0ec534963c787609a470fbc3dcc7b910f134862d5876e9a3f148461e87549a3b06cc0874d1b86020ce2569cad311cd346619b823707d9345e0798d15876e0ce2689c6750ecd344610c86229a1f19043c987429a1b21444a587f49a1726744ae808f018203245774d0986f20c92683c78d0ec134163ad836e9a07001c40e8d0192721e82586c1b307e91e8e3d18419161933fe0d88af995f201e267ec4330a7d33ee079853e99f30a4414583f499ef03cc19d4ce78826185404f809d013201fc03e89a10ab2197c12d8ce708f933d617c833899e706ac1e083f299e30d0c1304cef818e0c52676c0cb0a4533ae0d985de99d30dec1f74ce7846600642284ce585f60dec1894ce38c9618b2670c7c500b1337e56a892c99bb15944ee8cdb8196148266cc2ff15e52ea65d485f895e71e7c5794cd58e5e032c66a893299af251466acbab0a41334e065831499a301e436387d9119e2422667c411197615f43b04775877a1dd2666c937112d0ebe20484b908610eb61d780670759332e3b287630b263022664c5e3155e1b3455b4cc78ea6331649d8cc38f7625245704cc1898612fc3054cbf845618ca65ec6d9045618ba65dcb35094132962278ca4997313142184cb78db21c9265ac05d00be027c35987269967169454c4b018b1e2c02658c4470c5932be6418846995b190c3174cab84322f02654c8ad0f62234c2ed4ca797fa1cba3edcbcb0fb631ac4b54ca58dae18b264ac6750c151f6e5e58b6712c632543ed4ca3841e18da3edcbcb0fb62f0e64c89728fb72f0c5e58b6712c603a406f850912ee1cc449687b311aa1f6c08f81a50a1625ec5bac5a10bb51f6e5e58b6712c60d044b38b750fb6262c3218982994310cc31b4bc397862f2c5b38c9512c5327e1078336993b0f346184c9b856e0fca64cc0250042324e3998b65125532465cf892a9787324c5b3896301d22f2c399892b0f6222b449487bb12922f444b980df0242011c4b387db13062f0c5ba8c911315325e153806c992b1ccc49587b1115a2f442b0897299272f2c5b389630682259c5ba898b0fb61ccc4c189290f76)) (q (ReplayFast.packedGroup 6 0x27946ce83790ec619d469d85fb115f076c19242398dee28146a989490f1a1ec43c383b5160627f47538a01047222b445788b1127e24bc48a8871121e1fe447489f90bc615944ee8d9d06f21d8c33a85fb0bf21c140ed82e919ce278211cc6f7140a35746a989490f1a1ec43c383b5160627f47538e7b0b1627b450088e7125e22ec11c85651ad9239e04f80990ff227e42f1861f0a3e10cc2098d9908f91fe6439878d0d261d8c1bc8e770ca61d0a11ccd5d1aa6162c4f6851f082635746a987b11cf62c0c4fe858b13da1bdc50289490f1a3a9c2b289dd036622ec3fc88e7013e02647628433087214e423e86530cbe27e44f085e3083634743108113042608e46858ec78cf617ea762ccfb1cf536760d983ee9293354c6ae858b13da25244f28d9d129e24bc4578cdc9b3b39ec58189fd0dee28442d58e031409252673d8b0313fa354c6ae858b13da284437b85ab140a1ae46da809b0132253c4a4892f129622bc45d88d10a4214f42ed8d9d017a042c761c0e9023627726b7c78d0f051bde6a987931ade354c3c98b030cb21bda760c5ab1d7f06cc75ecda70bb53aee3c887409d7319d43a74eb792763ad64a5894919013ace33a8eb185d21c2a757c09f013210cc23d4ead8bc63752755c3db0f15335e0658cd69d4f1adc35c878314213a663458a009d2b194c241848108461142581ca010f62354c74c8a011aba354c4b089a1160615f42bf8ea713d23a542c5805f0a2e10c473d8647142216ac64e809f0132253c49788bb1d5334cc29d4ea784f219c43af83749d2b28043238d5d1cf625844d08ea7141a162c34989ed0c161834209851f1156252c4a48e950d6e1b7c6908a109d2b3a543174ea780b6017c3a6859d16e7157c5b94ea59276252c4a48c8e9d4730f428f4ea1925e22ba74fc51f15ab2b544574e9d8e063a6e704890e9d331e347414e97974e17e274ac1d316053a4e49788e69d2314444f84e8f925e1fe2746c3c31d130be47448c7e9d1705742ed4e899282215419c4e7b9cf627c242dc87b10b53a1e497894f0ee13a1637f83f29d071b7c3c14e818d6e19b273fc6b91cfb1cbc496892f129e323a73dc5111ab9389e1da87709baf02dc1b84d4d9a9a27a26b8c3b507e5357602d805f0b2e35744fa809f013602646b88a090a1227c42d0872f1c4e24a44ee894b116e14ec6eb853c9cdb1e3c36a87829c9f14ec30f8dbb964e22f25becb7d11dd35c67368d5d0f6236ec6b88a110f06381c3c187870e8a1d0470e89fd140a1adc1da8e790cea1d8c1bc8e7710e624bc7274e7993fa28143a0865f1ce32784727892f122234e2727c8f31b3136ce72d88749ae339b44fa85a50ed636ec72789f91aba39c45028d81183a27f42f1876f129e24bc4798d710def027c04e807d00fe36cc37b87269ae3196c6b84d81813e02746c04b5d8bc61ae4395876f16ba247a738c9f50b4a39c41bc83c318fa25244a5886f0e8a39de1f783ed03660ba44ee834713c121e643c887b11ba176a738c9f50b4a27e43b186750786027c04c8e7513fa1ae473887730866254448a89130e0a0ba44f0865f090139d632387409b7736ec739c50913e139c661d8d8b0ee536ee73689f50f1a28442d28793140a3574640894f129224bc4a588bb10de0f0c72c809f0136026423d84810a66197c4f082e907e61cec0928dba9cdf191c3a34e6d80b6017c2cd4e6b81d204744ee4e31813e027433a8e310e4139a6113862e9c9f016c02f8e4f0b35399e31d862e9ccb2ecc4154e63925e22ec29d4b738ca62dca730c5a51af9397e60b853a96e7027c04c8b729cb310cc29d4e4f9c9e39645004e5d92a21c2472dc915122535c66b886209cb301fc02f86930cd6394620884a09c9f393c6ae809f013201f402d807f00be394434986f10b2e10b431e84829caf104c729c72f1923324428f4e519ca227f47298e558c7a182a729c05f00b610b42cb4e5180b6017c2cb86151aba027c04c842d08f6103c4d0807f0a121142727c6b713ea28043678a111c9639245044e4d8c9e3102725c69d013e02743c9864d0e4d39262d28c0c9c8f080c31f860e974322cc5d083149c8b104c28f4e4398f61dba720c0f31a960f0c6ba83389c7f005400c851a9b9b37341f64e3d86f21d8a71dc63f0c1538e63118e378e520cda71ac33916560cda3eac7d500f12e3e5c7872e9c5702f4074811a912f24dc44b848c9abb27d402d805f0b2e15846ae4d818d6e36026aece2b141215544f885a11ab936066c087229c6736c4718c6cd140138be49788bb1a9535762aa8d5d13e138b634e8d269c5727743998e270aa627c2714c1b30bc1389e494894b116e38962d08d4a9c4330942ed4e1d8dbe280270acbbd067138362f088d991b623626ebc0e90866375a702c5a11acd37be3118b2b0a7d360e101834e9a9b360c1b8857f1a9937b65eb87569bb32ecc63f4dd58cee17e26c1c75d1aa7017c02d859d1907142c2cd47bb97b228223d8cd531c2a28247068a051c0a37646ea89f10b3e01fc03d8e1d0efe1dec2e785790af628343d887bb1bde234a3d9c09b01321eca3ddc09b0132176c0d989dd0f67157c1a28dec8f63283404f809b013227941c882f91906360c49d893d12821eec3d887b3116e234c42485db062a06cc05e89dd0abe120408e843301d215026c1cd830ead38766ea89f11c2a) (q (ReplayFast.packedGroup 6 0xf41194431805a10c2105c02b041508260158208840f00ac10348b780523c1a3e9c4b90fa50ebe01683ae90a303cc39989291296214445b8cfd867a083c67e86348f3b178c2f485eb000e07c43ce893710253d7e394830303de17ea7aec29905e53d6e34a860c9eb305d42ce8f5780d60eca7aac5a5172924b6496892f1ea7253c6184f51889e18da7a7cdf50ee13d3624e866a9e9713d427387249e931274370866a9e8f127427b4ded9bda1cca7a2c3d30ee13d0e02381249e8319943064849925e212279fc2010c193cf621586129e771a5433584b90c153ce60b483709e6f066c1b84f358d1e1a440364f3395c61d8a798c27106dd1f463e880789e5f0a7c13e4f2d85260c4a795c3990ea53ca616182c1066d3c9e1ea8f258b621dca791c0c707320c52790cd130e151f3602c88cf0f993c7e2da853a9227244c48a88d69e3b0be4079833b1aea150278dcbd511713c6632a87469e2f178c5394d019a02001a445c8cf11153c5607484330aa1222649388889e270ad415983369e2309dc1b74f0f86f20dba786c8a5110f24e44434f0b8cbe1d0a784c65f0e9315943a44f07816605940734f0583aa082a781c04702353c060eb836e9dff09f41b74efd8d6e3bee219862c9df3011c2b281229def03cc50c4ef596be352a779cc850ea124f649f893d0ea13bc614d836e9ddf167c776c6df0f153bae35b878a9dd316ac6064ee7843e17ac3104ee58cbe15643a44ee38a022b9657280789dc309e41b74edf8846182a76ec41309f211ea76dc6550e853b6633b87509be719dc76948ef9be623ba76bc65f1b413b5632f87469da71c143a88bd5121d3b46215860a9d9f0ddc1b7816715f9313603c87d10f791ab633a870a8d431a8462646ab8d5601ac356488f926e223a766ca751d971b7c53b4ec98bf618042f2841c91e724bc47986209d8b0c041e6835e9d4f01a403386ae9d2b162c2ed85a114950f7e223863287bb0f7c04383dc97ff06cc6a583ef17fe22da743c94111aa3a2c3a94e7b87aa16fc3b94e799d0e23ca73bc2d304f939ae2c9859100d937be12a8253090536b62d485df1b33134429d4d7380d201ac1d54b8d8e622e343114d6d86520c940b880e29ac70e045324d5d8602354e1db83369a9b196c696491d923a1caa6a0c1f70c1934ee3c88c02984700f46114ce78dba0f5c3c24cdd807a0b541164c038ab2300a581c64d0c2525260658ba10a3d240e3b0872702ea0a8c1d548f589821d82423c1eb108e36e2474c9d10119239e2c48411094523962f18aaa915b30bc12047d1926e1f42423cb9b06251f4e20484a28f8f157c54c47c5805205c460447b78e5635cc29d47b19bca28223d0c79b0f051bde49b890284cb27e413282391412357473d858b13da14dc04f80990e5e394c37b8929082627742b3894b08f622dc3cfc43319f51bde4fe8e7b1aba162c4f6823914121cbc729892b125a24a4209841b083224fc497894b115a211c46a88b70a421e7c2d586f714211e7e08489fd133a027c04c808f12ba14ec29e85d90bb610cc05184d102b611f421f864b1122278449c87c70fca1e8402c80cf000e1e260f3838d05fa0c4a37bcd5d0f62280436f87830eb215f433542659cf635742c589ed047228244fc899d011e25742f182650e5e394c4988929083224544a586f684cb08e45048c171cf610cc6ae858b047214dc50487b70ace27e44f6809f01321cbc729892b0826106c49f847d115a14841328a111b8239ec11c8d5d0b1614dc4f68a090f6e159c21989f91ca6106c04c809f082611f4397892b127e22b42908265142224a44a58851125a24bc46a8931122a23d447284390876178c30a8a050cc21e2429e85ad0fa61884473879f133a023c4ae834113ca031456d479f841e178c4ce809d0132023c4ae825703b617ec33d80590f3e1f12473c99d011e25740618ada8fa71cbc496892f11aa21cc4988915122624ac49f88e5133a023c4ae86bd00f21f4c49c87c711ce178437d86ff169633e402c815f07e9239e047895d0bae06c402c867b05ce1c2a3c4c0bd1cf610e421d87b1133a026c04c808f12ba03a429c80a30236176c1a081ab13ca0be456d8621066e1adc1da83b71a9a1e22132ca0913f21cbc496892f11aa24c448a88f5125624fc4068439087604242f1899d011e25742d5853d0bb2176c05181ab0362099450286b916561882132c5e3133a023c4ae86f90cba14044f088a3114a24dc49c879d0fa21f1c3f2800700f20164067821303ca0bf413281d091670bec18947f98a3e2e9c2fe47b793f227b42f1899d011e25743978e53126224a42098419122a252c75786f791ea22dc5b08dee84731bdc5028b0313fa1fe44fc85e3047239ec6ae8d530b161ec403e807f0f6e27944598a110dea16ac35c8e4f086636b450048b3940a27f43c687871d4e35043b186751cf11ede4fc85e313da026c04c896100be1edc508878d1d4e22cc757861f11e223d449f8915115a22f4290853f017a032c73548b38a2e10c23dbc5e3013e02642d586b91c9e10cc75784810826197c28f89e111661edc6b148bb9b7614ea3fcc2391cf62c0c29b809f0132268403f8e948473354c4a4878d1aba1ec43c383b5160627f437b8a051d4e162c4f68a01047223c447788f3127e252c49788e5115a243443787f913f2178c2b28cdd13ba) (ReplayFast.packedGroup 6 0x179c2f285e3006e14840628fcc9fab0bec7e9c72b109e26827e8cc0f13413f3e01b84d71f9b10fc00388949f9707ac5478fc31f9326dc4f789771f813f1e32387429f8b3e5454e8a3503d627cc4dd897b1f823f0e4a68f669f830bec5cf8c0f11060c5c45985e50bce3efe06680c507062bcc6708fbd8836147a7ddc5e3178d3ee624687a511353ede17d81eb0e663264729892b125224cc20d8419173e303c4418c7511b2148418985e70a76176406680c5070600dc04b8aee9f6b220c2f18a849f4b1e1c7d24fb38b4229727d8ca4b0b4229227d7ca710b4229ba7d6c5e30b423eae54386df15093e967ca8fa91f4a28fc5528a6917d629527d2cfa91f2a3eac52d89af13ce291452f8a5d0e5e3924495892912662e7c4408c7517262364290856f0ad614f43b985d9019a03147d24fab9f523e547cc4fa99f2a2b14554899713ae283c5218a6d14fe2a7452c81eb0e5e0bec4958e53173e303c44088830836106429083130ade179c05281571f4f0e0c5774beb877a2fac4d04fa5830604c426782c31f47200456b4fa1925624cc5cf888111062364290856f0ad617942f385d9014a133c56c4f9f95ae1f940674f9d95ae3e6e44c848c9f332ebc7b349a186f626827cacf951f2f16942d58a809f2b2a3c2d08a9c9f270c0419b4f9184d619ba7c7c4e709e212027c6c3b71f170e041f64f8984f23b3a7c3c4ff09fa2be27c2ca65076e0d7a7c1c53d1f0303cc5114f7f81e615027bec19b02993dee350806d1ef310bc3084f7785a60b5c0ec4f75845618da7b9c2791e6a19b27b8cf350cd53dbe321862c9edb3d9c50b4f6b9ece29927b4c4f108a127564ea8ab49ecf0f343b94f65879a0d72688caa9148634445594f6389ea1bd42e8c0870ba917362e880890b993d7e04280810ba93c1e38987170cd53c166ba833a93b3067c08349d58cee2a824e8c0f31439273614c866c936300544d849c9870e19dc4da89c5987e1d424e0c03f007a18da4dec5e3110526e6336861112af07544ab49b583d62d524d8c0d9135b0ca419382a7041126a6670817d0fa126962af8e6e93430bec4cfc1eb062526561db83ec92fb157c4b0c6530e8d256e335829f0ce5255e14d820692970c041db8219066e24fe60083ec927308641218d4b008524de0f48b4a925f1774489870a924f0be47af401b931a006a490c9791241247e4ba891e923b265448e491b9322246a48ac9991229241e4c4890691fb25b447e48e192ca238246fc98511bd236e4c088da919f25a446748cb92e2232a462c97d118902364b0808c9187258446148bf92be22fa01cc027007100be4ac802e90db0074436492580563c12491c2c71e0d0126013804880870244021404581220112021c031008501160188044811b256c046401380260232008c0110119003e007808c8037273400d49219372006a48fc9b5003524764ea801a9237274400d491593b2006a483c9c9003523f64d6801a91c3269400d48df938a006a46dc9c10035233e4d4801a919726c400d48c5937a006a461c9a1003522fe4cf801a8107020c00d40818102006a01fc03f003500f601e801a807300e400d402f805e006a436c95700350216042801a807700ec00d405990da0162003c86d000d1f0e43687c28fd721b43f54079919e01e23d5c8cf0f551f2e48387ca8f5b241c3d647a7920e1e9a453c907114d2276483889c9083241c4204821920e20823d2c9270f49205e49388168fe3249c3f847e7924e1f9a3e0c9270f8117b649c85ec914324e447e489992722262419c9391065205649c88148fcb24e43f24831926e20c240dc93710351fb649b87ec907724bc41d4809925e2022441c93f123912d649f84b4901724fc4054297927e0a5a3f0c93f0fc1058649f8160815f24fc0574881927e231242fc93f10bd20464a588108f9f252c3e7487b9296230a3efc87b0fbd1f7643d87dc8faf21ec3eb486590f621923fec87b0ff9201e46d880690ff236c465487d91b622fa202c91508090b1648a82c483a324540e8472b924a1caa41ec9230e5520ee48f872a9023246c395480f92421caa2f6c8df0bd9203647085ec896b228425a440591021012405c87d0809202643f8404900f220c20242c5907a0b1214bc83b052d074640781d08fc320340e847df902207420b0c80702c11f7640581608fb320240b040af8fbe02ba3ebc7e1015d1f3e3ee80ae80f31f6403c47cb8fae01e202cc7cf00b11f263e480588f5b1f2c02c40078f5a001a3d5c7ab000d1e9e3d380068f4b1e940034b2b80662caa56dc03515b51e76011879c971b178c5c64cb5813a32d2667c78d199d3c261a38f089ec318f41ef4ef9868e3be207ec03301f90bae04a82ea81a3008406840d38042034a0f9c02303e507be01181ee83e3008c0f84223806a088a21ec037087910fe01b843e883f009420f441d804a1072021c01f0085140604b8500808b007c02240cf8042033a7aec6531b413c1614d8f049e0f02747ae4d3d8f1e34f265cc02d1971114601f84508a0f027c28340e580520392071c02901c5039e01480e685e3027417842f5813a0bd217bc09d05ed06e604d81b8809300e402441bb813606ea59ec03f1679040e01d8102820b00ec0824231807a08c2116c03d0459041e01d810685e70274179420d805608320dbc09b036d08be01e822e8467)))) (q (q (ReplayFast.packedGroup 6 0x1d0a7d4cfa914b228b452b8e95077a30c4801c94f1faf0c0441d4e9593c626ac4f2896b12da1ca42f285e714a20ef4618894f129a25444a98c7910be220472d88d90a763f5c74a8e6b0ad617642b781b1050212a47f6c12f15dd3f5e4f189ab12d61d943b083790cea1a341af835d14a604b40978d390f4a137c15e87d49f530bec7d48a431fae269c4b382fb0a3a17942f383bd06f630c44a7894d12aa212442f87b906be36747e9c129025e2bcc3f180d106293ea617d872d076e3ea45638c31129e3fb441d4fa985f63f4c3968fa90b2608e47f6877313322aec73589a115c621143b1887b053a15ac24286709fdb179c2f285e3129e253463c88810a7614f42b7856b179604bc7e74fb797d62b1a7d4cfa9157626841bd8c0f0ec221c434683ed05d22b027d4c1eb1862253c424876506f222ca7d3c0970126177a7d2cfa5076a3ea47d38a5b12de26bc5308a4514be297453585a11f6e29a43998e53125624a420c8b9f18ea148406680c51f9322042b78fed0ad53ede6b78fad1f6e3f1617c88829f6f35bc7d68a5f14ba168445c88d30a7614f42ec85db05f2134452d8a5f102220f4455887f0a3e15bc2b5841b08323fa444ec805113a12327d6c5e314c61b7c5324fa79f4e3ebc7df8fad1f623f7c2d08a8b146625dc4f789b71f6d3efe54185a115213eb67d882fb076a3efc5468a33150235bc0f58fad1f92204442988ab1fe93efe17d83b50b4225ec4dd89f3146a2a6c0f58fbe93eb27d4009800f002223127d3cfc51f4e29cc552897f137e2934541900185f61ccc495892912662e7c4418c751ffb236429d8fe59fba17627d3cfa7148e29ec17d87331256220c76687829f4f3e9c5458a3312ee27bc4db8fb714913e9e7d38a5514961cbc4958929173e31d429d8fe50a793e9e7d38fdf92f626ec4f98a3515323ede0f587331f8224aa7d3c2fb1f4e28fc5688fa71fbe1e0a7d3cfb71f4d3fe61bd8ff785d2252a7e2cfc514e62a9c4bf89bf149a2a0c5488d6f05f63fe45cf88811106148428f856b080603142558ffd0a7631d446885d9099e3fda7ffc41f000e22327fec51f095614840628403137e25fc26b8ff69ff30bec45c88d30a7617642688ff9102220f4455887f0a3e15ac1fc84af1ff7107c44bc89711093fe62ec84d1137e25fc2008fdd115621ec2b7856b025e12a47fbcff70bd63ee27fbca9f0dbe2a827eec40109a2148428f80c5095e3f727e2cfc51462291c53e82fb1ade3f4c766c5e31d993f161da8fc5151a28cc5248d6f03d60bec7e488531fea22ac40885e31f553fd629080cb143615943a0864716322a127e2c3b51f8a25ec4dd89f3146a292c54d81eb05f63efe6b78fe310221cac45588450a3e10647df821110b60cda7f1c5e315261b7c54a4fc5876a3f1452b8d6f0d6e3fd47f18ff38602220a7f1c9ab12d622e446988f10a7614f42ec85db09a23fcc4558bab10f615bc2b5812f07fe12a47f1883c9feb178c52786df14a13fce4d5896b0a42147c051810b02b6106406787e3111e2bcc773843e9f8b1cb417d8fa7148235bc7ef8883107a1edc42988d3175617642688fc49fbf178c51c86df14753f164d3896713be148428f80cb0832284c2b287410c8e38d451c4fa99f2a3f7c7e28fa90ee6253c4a68ea118f22ff47f38ff11fe614ec29e8fe50e6629ea7f2c88117a214842b5851f01460ffc2558fe49fe71ccc5454ff18e662a927f2c0371fc93fbe17d88829fcf1ccc54c4fdf9f2a296c536896f135e29845228a5f14ba1dcc7f3894f173e220463c851f0a4215bc2b58419019a03147f64fc59f2a3f1453f8a7314622fac5234fc59f2a3f145418a8f146629243b981eb1f9225327e2cfc5153a2a444bd89bb13e628d4525877303d63f044a64fc59f8a25fc4df8a4d15520bec3b9894f129a3a8463c883b1102147c290853b080215ac25580c51fbd3f167e28a5912d626ac3b9894f129a3a8463c88810a3e148429d853d0ad6106c20c80a31fc93f163968fc50ee63e9c5214fc585f6253c4a68ea118f220ec4408bd10a7615ac26b8fcc9f4b3e943c38f951f8a296c536896f135e279c5308a4514be29747f38b9f1102147c290856f0ad6106406680c51fda21f463a895311a21dcc3b785db02fe136c1618fa302613fb629d853d1fc2060c441813105fa3fae3d288029fcf296c52f89e7135e22e4469894d0a7614f42ec85db0ee61dbc268817d05861ebc3e58895115220147f4856f118e3a8428f8fe708361ae42804fe982fa02a40aa81309fcf296c28f8419087d3f167ca8fc514b2291c526896b1356278c5258a491f862e7c440851f0ade15ac20d8419025a04bc7f2853b10fa254c3b9876f079e0d6426d8ad71106179c6804fe589ae3f844418fe3860e3ee27f0c5e30bce3f3a7e2cf951f8a29fc5398beb14613f1617d8f951f8a25fc4df8aa915062a447e18b9f1102220c28f85210ad60ff406284ab1fb614ec7efc4d71fbb107c442888f15e617ac21f4fdb90fa254c7b34fd98bb223445c98f669f971fc43ea4fc585f63e547e28fcb1486277c4b389a71f862e7c441851f0bea3f027ebcf671fa3220c4a64fcb9f2a1cb47d38fca9f7f0bec18b8fbf11653e9e7e888b911a614ec29e85d91796025c268803703d63f542f285e71f9a22ac45a887b109e15bc2b588b3025204bc2548fa69f9b) (ReplayFast.packedGroup 6 0x41b45585045957e1ae4558502592aa1ee44a6885f129e212417d83bd06f640927d0cfa1204f142c53f4fa18a163e84811c5ab0a2229ba5f8c2bd17e13f0618a835f07da36741f780a502aa0b7c06887e70fa93e8617d8569077a0dec81387729d2b029481143599d2a418c7e08a59148e25ac4d589e314ae292c83b8a5506b2411452643598b4a1cbc495892911022e4c2b78773025a0f3c1ac8fa0a0ef291c525907720de293283bc3010b4a26ac4b58f6720eb253c4a689531d4220ec44088d90a3e17942f3856f0ad6176420d812f099e3ee2838c5e90bd62b62835c6cd0c59410e43289549fbf3a8420985229f83418c74a8fdf132e275c5078a43158e29fc8218ac50e6624ac5cf8c0f0a3e3f04554906b11660de45b48abaa0d7104c0ed861120ab1a4c55d4fc183d63f02821ca7f14860bec8218aa920d228ac0658cdb116a213c82a50698aba1d0431d864d15663fe4560504385f607ac5d28a2b0aba1d041db89a106f62114607881110e2178c1f6904195660ba43208ac09fbf0bec8318e9520d241047cc85a50b6216bc538897b137627cc54d8fdf15221ccc4958929173e303c5c990430faa220c28f852107fa03143d281c519c9412e17d904a9fbf1cb47ef5041a08229f454d8ac30b4a3d9c2d2894f12aa3a843dc8cdb145215745f58aa70e8219341de837b07da0ba455f5041a0823d9c2d28a9920d62a442ac9070a0e71574838c7410c7619345498a9720db1ae45705043879e410c3b8506b8b4a27cc4dd897b0b5e16c417d8ae1079a26841bd884515ce217440883391e520d7c2f285e715ae02a46804bc9979226825d2c0cb174a336a820c94d11020d448358a990b4a15ac2428beb154a2adc82086930ec61d843388175053a0b4c2cb827b098a0754308506ba0d616948368a9120df194c5e6506d929e21244d0506ba0d62fac5488a950ca640da835cbeb12aa1ee44a6888110be253c42482fb077a0dec1af88b306ba0fb45bb812f03ba079c17482df04ce20d42b5883b08061e944df89c71396193481b5069946a16944d3896705f614dc1de837b0ee6253c4a6895510aa20ec42f88810f720d7c1ae856b1b3a04bc09681cf080634043f7906781fa0ce2832cf93043239d452750638a123a52830c5a51f31417e3438059120141762aa8740a0b727ec4e18af8a0b306cc0895057842e084c56c505586f60c52829c4f90e4541463e88884a09f183c305904d8552081a825c3832093079c1895047911e2212800c2e91619109e34984271cd61d827edc5551c353e961748708884f1aa43b182a7053a18443368671084e13bc65d4e959f2a3a542f78fa51fb629f452b89d313262a3456382fb1ffb3d9c7f2c94f12a63a8463c8ffd10753f6e2f78f951fb63f94562899713ae2a3c53f900114b13f967ed8f951fca3e645454fe59f2a3f6c7f24d778e6635dc4944fe59fca2954822ca4b1c92294435b9040a0871adc8208a949fcb0bec2f78f67129e254c7508c7917fa20ec46c853b0a7a1cbc01b8bcb1fca29ea820c693207f19ac81ec7610ec62cd48064fdb9fb6194c81b8aba9fb73f6c3299037150d3f6e32990371fb6294281dc41f019e1fac4464fdba06e3e547ed902d147540de34987610ec6182c262900d82ea165a7edcf951fb617bc80682fb0e5a14ec29e84331796405c31986b705ae1dbc4a7883b080240dc11650398f4e1fca81bc2d7006e06f40e980f90c1a3404349869d11221bcc266843ea01b260c7b38c7b006e0bec53a900d1ecd40d65af876ea01b253c4a98ea1107623647f24fa59d2a3e548068fa5151a2b1c3298f67129e31e46a587410ac628a2819cb47186140c63dc8954a05b3d9c1e68219205d3e967d28a111332194c55d86930c1a1d843b182a71cd53e967ca8fa5205a2922817cd8d1f2540b61de8c3112a6236432987410ac640ae6ab8a14a05319343064fd385d20fb27d2c2fb1f2a3f4c7d28a329fa70bec28e8fd3077a0dec6189027929e25344aa884910be1ee4812c31506be36741f78155014a05ec811c13301a240863f38802a03b0f3419c4fd385f6147480e8967134e0ef41bd8c31129e25344aa884918f220ec42f87b90a760d741af8d9d0802073c7e9501f929a1dba80ec2fb0a3a0ef41bd8c31129e25344aa884918f220ec42f87b911660c5429d853d06be367401181dd014600dc2008129200d406e3f180d0a0331a4c30550178c7618b2806ce951f2a40345618f99158d40368068a5914aa24b4524500da01a2b14399892b181e33940ed8abb0d2640562168610a01b3e548068f99147d40367ca8f67129e2ff48068fe6a0271a74305500d92aa1ee47e1885f181e0bec28e83bd06f6367418a835f06ba22cc1f68129025e07040f3900b85be2dfe0688b7f0fc53ede06e85349d2b3e5474a8a37149a2aa47d4c2fb1f4b3d9c4a78955109221543dc83bd06f634644594e958b9a0d447d28f951f523a5452b8fb714813a567ca900b1f2a403452c8a2d12d626ac4f18a5514963a543978e49125624a4440888318ea2e4c18383090a7614f43b984df03120f3c1ac87d50aea0ffc3d2501187a20f3c57c500d9f2a40345628a43201f2cb44d0500d97d628fc496c733077a24b27d4cf951f52402e5478a3317d62922804c10b0bb53ea67d48a9d146a2fac525500781a21e9c3f450058c82)) (q (ReplayFast.packedGroup 6 0x373435b890303d2414c52982e90d820fb41f9837f03563e1c2ec505393ca25b487987630ec22c042ec82a320a5240e35b890314a60ba435c823d1946293a6e6c3511b9a240c5294dcd85d2373469c490392061d84879c68d14a1240e4f2896d0b1e176460484f90ec6196448150658aba4192878c5ab21c543be52986b9149d05564f2896d02aa2942876c4f90bb143ae1078e66a1d31d943b186a91601439e1de872f125243965c98c3121c7144452450df8fa22b5c6a7851f0836106467080c31a0143663218c28a183028c19c50ab8fa22b5c6a780c9018233847fa8d009f43179c2f28d00979b16ac29e407786b23e8403b8a41158e42ac51480cb05f643045618bcd062a21145c983cd21b12f3686f83cd179a2a34870c5ab205f3bd46184bcd83d62a9c5e6864d0c762afc55886b9043240bc3b850df81960bec18b884d175621145c98ae707060e144c98a0b13a60f343b987710b6216bc19c83371e5203ac86ec21121b71f443ea87a51fea3382860c0cb1416274c17d85690e6624ac6078317079a4302869c1d704f542ae520856921a62b0c1de837b21b6268455390dd151a30c44a7894d12aa217c3dc909d215543762ae87410c9a18ec55f8ff71561436e4228b9321b330c486bc5111519435607c8af2a1a7282c4e990d18e6624ac60783bd2197430467240779f4201dc1ac50c98f82084c021824082ab2da434986530ec218341538b0080ef01dc17d83b702aa28ac820c37b214105561db8a4321962b1450789d7132e15a41bd9041151e055445981db20d226845545069a0d2415430650698c9a18ec5608ff71565386e2b28e1a82ab0dec17d8845109a303c573885d175621c419c833706be42741f783ed01f208440aa82e3219204ca820c37b05f641a42ae8741155226844228c0f15ce21c419b899504324102867cba10a41433640888e30bf5432e50789d7132e0bec2b48733125624d45cf8c0f10be1ee484c904b06f6339418a81dd018a43241db909d02660d7a864c803100a1e947fa87aca18f024404a8244a18b0adc160823ca16f1ccc4958b9f216d4306399892917261dcc2d785b10ee224ac607909910be2e7c0ee802305f64254860851f21870ff444150c18f4e1e9440287d502660af41b150b98fa2338420d8526a16f1f443ea8ce11fea1e9484ac0c51a9d3fd620a851e9f472ff4430407785f60ef41bd90a10ad23e8c03b8ff50ee242542d585af0b6242e4459884f126a42da85cc5691f4601dc84a85b10b5e16ac1de8ff50ee20bec1bd90a11a3242de39990b385f6273c50390b3108a2b9c42e83391f9602a41af50b385f6426418a80c521653466494893515ce1ee468c50b3939e281c7e590b310a53f2e19c8f291f9603f2859c85f06be2fc41ae50a78a3e104c30850958ad23fd47b35067982217627fac94f1092412c84c82fb12aa1ee44a6885f077a0dec84e83ed06be0d74459831505be425203bc2fb0ad2277c4d38a3f077a0dec03b87330ee21dcc49585b10b5e303c42f9099062a0d7c1ae80c517e13e8e8538fa3216e0bec1a890b9218216ac3b690c320ce21cc859876506f222cc422884d15ce2eac2888ff4a16742cc33a82fb0b1e0dec6ce8847218a30244bc8965130a157460e50c386a21adc3b1876106f2163c45983ab181e0a8c43890c3218b0fb417490baa187196438f50c1a14e42dc833894f1ecd42fe2ac8e74a17b35e442250b7a16207ac7b385ab0b6242cc85b50b980b6017411c83ab0ec942ce8598693217142de1a887630ec2163c1d5876305460de43b685ab03d61adc85e8c0f10e20fb485982e9216e42ea85ec76305460de40f381dd03d61adc17d856921320c5406290b3216e42ec17486c107da21c442f835f170a0d7285dc511151142de326871ea167144454150b1a1620f4485b50b18ad242c27d1cfa321662b8285cc511150d42ce4a79067909233927d1cae1214e42cc2d585af0b620ef44a78849213207ac2b4906712aa1ee41bd83ef07da024c1748fa3137e1a744e55067929e212484c894d10be215417d85690ec60de418a835f018a032c09988030fe2419a859c76f12aa1ee485983d1213942de4aa87b9213942d627f85dca16715a4853876f2163253c4a6885f12aa1ee485550af8aca39d2856c559090542ae424909905f60ef41bd83ed11660c541af835d05be0b8c0ee80c5170942a672d88b0a14f2104852c5ab2147144451950a18196367460c8314a13f09bc3364841877a1dcc03bc9550f72253442f894f10920dec1de89a712ce277c2b488b3213a210403b509d86f63d960d583ee90830e0c17d82851ec9121e0798a1280ef253c424909912aa1ee44a6885f05f60ef41bd8fa307da0d7c1ae88b3062a01dc05281c10266200c40288170f4a21043d681f108320bac243909b8cf213fc25a509985f60e1484bc0cd0629425606281c117093e8e4aa87b9129a217c4a7884905f60ef41bd835f06ba0c541f680a502660ac47d150938026003c01e5091862a055c1af508f8a1229f2846ccc312514136307860b03a64132845c8011066099c1b080a50265422634b8610a10f18e430650858cf213fc3814fc1925624d4607885f0f720bec1de837b1f81420e3f280d0a10307ac83fcb2d116541f6605907b83d6180283cc56920493e867d08358a0ef14245465063957e) (q (ReplayFast.packedGroup 6 0x1ea45f583bd06f60ba41f6887310e221bc424885f17260c54459904b06be1dcc3b88bf502ae07740c385a50d8226ec4f9908a97d70bec54b91470b4a0ef41bd894d17d6217c4408aa306ba15ac1318ab5090a1a4c33847a98ad242ec4a7894d12aa217c3dc91510f5139be2b28e6e8f53212417d8a79077a0dec84e83ed11660d7c1ae904b05be1ea285dc56905f642ec7b385b1077a0dec174877107da1b0443988711092217c825831511660d7c1ae80a502ae07745c250bb877a30c485d500b85f61474285912f153616941de837b0ee6253c4a689551092217c3dc88b3062a412c1ae835f22760fb40ee8129025e402a89fc87b11a144be28e912f2296253c4a6895510921ee489f5151877a453e1bd8fd2a29b3964319513f90be0bec1de837b07de0fb418a88b306be0d7482581b105be029489f514b877a1dcc2848f94a293169463e51479a522a5a897c0770bda44bc8a2c9550f7244ea8a1c4e50a0d44be3c983cd05f61dcc3b88bf50b4a16c44dd89f3152e0dec89d912f0d8221cc3e58849100a0e1418a80bf026517b603b85ed0e9a1e5289bc68b0c15432e30889570ce142c64ab860c8bdb44dc2f68baf14f62b0c51f894d1102253c75090b121962a642b5848517d62adc55286930ce2255c85350b18bda44dc5d790b0a28313fc2ec50b1947e42c453d513d82fa0ce289bc5ed0a3a44dc2d29024a26f17b489b8a3f158644f48168aaea27f07745bf513d947e253c424913d06f62fac4598aa503b618e434e860ca27b1e6403b513b877a44e61bd8d9ca26f2ebc2f65135879a2c6a899c26306b944c6094856ea25722042ba45ed8bda3d9a650c20f19413f06242866a8bdb17b42d28fc1225544be17d837b1b3a0d7c896c85f10e144ae2858a989f8316942f68fc12253142c51a4fc18e6616bc2d885a50bda147428589bb13e63f0288ec37b06bd43c610c8ae98e622ba47c94c1f812e024c60f50d18c7a30a25f8c2fb062a0d7c1ae80c5030e2fc22f6c5ed1ece432e2d289bb13e628d453890d1153120ce34987668bdb3d9c17d85b10b5e16ac2f689df134e28fc5188733079a2b8484a892b12522e7c5738cdb1f9517b62d785b10ad20bec2f690b313d626cc53d873321e20f34570892b1252303c42f8ae7070a0ce47c98f2901d6084456b8801106604cc88e50b3879a41022f6c5ab0b5e16c417d90b313d626cc53d83cd15c21ccc4958929181e2b9c7e583391f263ca400080030146086456b8317110607ac2f650b3a24216ac2d785b10ad2432c1e68ae106f642ca865c2fb0e6624a457383cd2196449e0198035067d432e399892b181e432a892c1dd062d33be3498610870b0bec1c28ceea0830bec820512384c619b2890c0970126281c60fc5e1183e1cca88fcbe912994476133836285130e243a8828906b9441688a8ec4a2071a0c49b501d86024072245c3bd21cd01de245807721ca296287fc219177d43964f1896b21ca292c2d290ff129e25344a98bd5110223643a787530ade15ac14a84ad07160d5c02c883b113e100c24684cf0bb143fe6948a4aa1cb0f3441590e51275439e1c08d9ca0e727940078013002223f27edc92b17d32f54415448b80ee2fa48398a43070e386449d885d05f60edc54e835f025204bc8738a7f128a236443d894117fa215442488b320960c544da81dd15521ccc5628fdb0916402419c448b941e275c4cb80d10fc61fa457987ad091615aa7edcfdb1f2941ce5f4807720e628d41e6911aa0e72fa403b83cd223643fc3998a99222e446c4f989bb212226d45489073143a440c8825073a236386449d8b93186241cc540511b8b4a4412659c94112762ff45c9873319661dca88cca750d7229e24cdc48d113e01644cd8006a21312a42ec4be997d244248135117909e251c70c5115830602a40995113831a16a456b42bb8576099a886cb2d062944262b48077079a442488651118ac61d12887c011119d44368829091134e277c17d83870b6216bc70c89411276212442e8b93062a0d7c1ae8771014a2fc2885c01112354426884909185f60e1c84851098ad20bec1c38e19128224ec424885d172622cc825831506be0d743b8877303ba029415e85b11709441e39989cea1233cac4a0893b109221748485023a04644163b990fd1299440e2d785b105f60e1c70c89411276212442e8b93062a0d7c1ae8771017e2fc2880c73321ff24ac87ecbd51c3143ee4a288d90bb543e60e0828504cd2d9e051853c8223008400f8b67022143de2168612a117422c56b50f5909a1fec08850f3815214f2878cb2d20952fa603b8be91486439e70c894117fa212475083870e6622cc4da8ac503b62aa4833c51f08264196329860e97d301dc1e68be886330bec4a0893b109220ec42e835f06ba073c133805303ce04cc0628318a0a71ffc6704be99c3224ec5c987730b5e16c43b8838705f621741ae82bd06be2504750856916162fa44ef89a70f9620140998dcd819a14825f4c7730b621dc415e88490ad222cc82587a997d207743d44be985f6426418a80c5026516f62de8be89207137c29d43598b7a31ec62541558b5e419a03bc35900ee296452b8a2d21ce29541de8155149a43c43b9894f12a6215446c8903149241948154903a1e21dcc4a789511cb625543dc895311b231e441489e3135625ac1a8853b0866) (ReplayFast.packedGroup 6 0x96a93bc93311b224c472d870907ce178293ac6bf0b5e1dba939c1ab0bb549c61708f290e0949be375808ca4db07b41c68312a4d70f4c7948770a4d309dc336526783662382932c3c3066d498e5ea925f0e9d498636690d8a4bf2e7c44185f10a3d26263458988a4bb1cbc48d525b83d634aa92cc1a103360dca903d205240e06da92bc0e9034a046a92ac1b324a730141f752518dba1b6c046524f8c661b64116524d80c200a40138125024204040db524b8bca179c579524984ba098416482f2a48f1574922c3470e89490e3da924185d208f291fc82f247b0ba491dc219047948e62f38aee938b271418a523785d2265269bc0cb1a6e352a91ac1eb05d2472c43983eca46716d463e5231868a2592917c125024206440db522d8d1a19aa915c47f2286120a914c883244f22e46a552258dbe1e12911c6470c5d488633b801aa43f15943a0521d961607b40f2921b819a486620d841915dd485e17488cea42b204449d4fcd89a23f32909c1a50bb548462b2811ca41f06641ed520d81e60ce4905c85910fa352a904c5591241481e0c98786a40b06540db4bf9868a2fe2901c68324030e4c3ab51ff8d2e1a5403651fd843217a419d80f90f4947ee1a291f981be0c9a8fbc379065536ee29f8dbb0c4547d620784e508a147ce21c843b15b147c61d383a900d92d363b18761074e0ea45a64c978ec61d843068175192d47be1db91e5067147b61da8370a3d7147c53f51e98b3e14ea8f3c40708a147964418852a3c710cc23f51e182d20dd28efc339161f2c3c42951dd876e29b28edc371053a0dda8ecca4323af0e047fb51d58e062e1c3984f2f86e20dd41688f2ea3a7080c30651d1872207ac8e551cf9a72302c48741ad872a06b41fa51cd867246941e087d0a3973a4c42491c98bf6471e3948312a38b1dd46fa8d38a38712ac20e51c1a2fe17e28dfc5e705fa20ea576c1e515d946f61cb86830ea146de2f382fd110546be33b85e30d7246d43b891af0c3e23c46c48bd512221d441f18704a35f19dc74d91aea36300dc8d851af8d7246d43b784dd006e1dc48d7818d0bc619dc8be87af112a46dc8ddc5f923732c744a1874ea36f13741fc85ab087946d633b8c86a36719dc74d51b195ee46a28d7c6b90cee0afc15a8c3311de1c128d6c387219d46ae0cb8102a35313748d3c18d15ad469619c82bf0675468e05f82ff0629468632b804708fd467e0088013007546762dc8c4aa3371b343175199805200b429a51978d1a2ada8cad0f906b9464e065910c906f20dc18a4bb5976a24ea87ac0c50f49007e010801f17962ddc87a8962a32319dc385518f8cee1c0a2f6c7cd0bd9463649d887b0ad5462e4328946a3132eac41e518785c20fb28c2c2ab0755460e56b8fa1102146061ae8fa30e6145fe58e880ea2fb025c04a8708a2f70f3c360877097bf1a9c5ef5179a18e07ac4fb5177806e00cc29f51758fa245ce3de8042a1cb01644544af595ea338268cc41b0cf241ea03bcd1914b2439403b5171877a447c3b9516f8c821d1a8b6c38922d7459c67091698cfa1d3a8b3c38b0ea50e261c491658cfe1d428b1cc791d4214f40858520a2b73a8463c88d90a42402429e515187121d42363c90b0d8d01de68c8a5900ee295c8ad879314a645442d285ab22b145461de877312aa1ee451682e907e606ac1f6837d06fe45744a88e5b129e20a44f189ab12d6454438484ff1f0e2bdc8b0c7bf00860854121515193c626ac4b586c10d7e454456b87a9149a2bdc8afc6790e1545760d983f2a2b7346452a8a590e6624a45c983cd0ee630c42d2915994921444525515784323e4a8aac67b0e09454e2f582130c41454635b86b914a2293c349863d216342c43365147877a3672833c63d1881346615c8d191486419c55489b5a22e26d2833d11722022b148a38a7f1c3225045aa81db1d42419a8a3d101158a2d54897c1db20d144a687d8e18a1772bdc0d582df15ad41a6329842d0c1d346615c8a4300ee2b1c68c879315820dec174912914861e4c56082e906f642ec521837b1166076c83451299552449e85d89a0a1af1f043e450bb981e21c44ca50a38f722372848c5d903021782845c4ff09661c0a68cc2b914862b1417d837b0e6624ac6078ce5076e346283cc1b10bb5408e05180fc9d2b178c5594841856a090a18cc56512c10ae615c83191c3224ec5c983cd223630c4420431985720e1c17d8e95079a446c8118e19128224ec4a3885510ba2e4c3dc835f0ee62fd43b88187224e0c6404a899486330bec49d885d06ba0af403c87cb1072201418c5023a236408c538500b8ca6183261fcc3f06293a5615c838705f6147480585a50b620f3483c90911c32250449d884910ba0c5474a835ea0f3412c70c50758a12142c7ca504b928e40963dc90e6a01714741e6911b204a1dca172c2e50cfe1c127d4ce1916ff376c2ec47a9812e3e1a2f6c8ff0d090ae62f68a41057228c43d485a50b5621068518a348f530dec1de89a712ce0bec3b9894d10be22041ae8263108228d42b58485147619c43499075146d0ae62f682b90b4a44a215cc51d0bda0ef43b9894f129a255442487b922761ea451a82fb06f60ef442f835f025e04a41ae8d9111660c5415c81c7050a2dfa3d4c51d20f117b62f6807720161ea47d485a50b56435c54d4beb8c8e30a23d4c2fb0f26))))) (q (q (q (ReplayFast.packedGroup 6 0x17ac1fe8d008faf0be404689790e6624ac607909712522b9c95f893518ea2e7c4af8959003a0cec29e853f0b42444c2d488010faa04d444987d70a3e0fe456d843e8faf03143eb52ab8af615844b2528d8b42485e28588c49d1306940db8193031e485a70ac57b12ca003400580091c2a247c2b08009001a002c70a891f19064aac48d4c83811a15ec4b280610052009c0048c830f1a481c9604e15876e02342bd896505f200a4013800d0016002470a92b7255626441a388cf251a247474492c701d24af4674528d801a002c004857b12ca023470a92b7255626441a388cf0616018c030835107560dec1db878d0ec61d0433a865900360ba44a5923525194aae185806300c20d441d5837b076e02344bc857b12ca00a4013873324a624a40d28ae72576047270ac57b12ca38543998565132148161428aee9c2b15ec4b2856506f624ac60788b3011a25e41db892915ce3e4c0df820f257e0be484b89350f7231d44af8959004e0034005801d001200ac48d83ed05ba0a2c7898237216e25a42d4825b0a76192c21d88de811b15ec4b2855b011925c6367879a811b15ec4b2808d0202021c185806300c200b40148027001a002c004802b023a06949028193031e15442198e1513321e1c3c586b712e233a44658377256609f433289310dbe184459388df187226024b8c08d0af625940808027005204740c98061240a38544cc878700120034005818f061621cc4388bfd17aa4acc4b88e1925562472959c06300c20034005800906e20ecc955c78d24b9485e006800b00120fbc6748379257138562bd8965011a040428489750012003400580270052047428888c5034a05e417c8959003a0f0c2d28c7d129e25344aa884910aa20ec44087b9212e0ce419b81cb0ad615bc674840301523fac098408d801a002c004808d0a12247a1f3c6450c5d02360468999078615ec1f38009001600340468999078601840db857b12ca0be40148027023a03a419c8855129e4acc3b943e78a6e259417c895f12b2003400580090aba246c399909512522e4c5738f270ee22fd47e5408d8af6259403081b707ce02322a6c3710a8b1e341d943e78052009c2a2854d0239023670a850900c206dc03283e706f2023490b89910f1a1d94926c5110b2d485e2bd896505f200a4013873312522b9c968833887cf385403081b70af6259417c830b12b20034005801d0012485c1da83bf07824aac04687870f16246c3ae878f0d6e49bc00d88df0e6224ac4988c0f1cb62c9c18983151dce156c9269199069625d411a9097018a0f9c382870905261ea21f3c731126623644988b2712be256400e83e705ce3e1c85b879d0bbe4b4e26e861ea42f15ec4b282f9242e4b4c19c5217801a002c004885510b621cc49a83ed24ba003400580090aba34ec926801b068e485a969c57b12ca00a401392d181d2156c08e4e1580c206dc2bd89650616018c006800b001224741d9808d1c2a15746ec891a9c2b15ec4b282f90052009c006800b0012493408e80e925a2385448d52d1872215ec4b282f9001a002c0048347119e0ce4483885518ae21cc7e9801aa4df1ba4937408d80c600340058009076a0edc465836f011a1e2a967c871259b2f5463f52cb85b20f82964c27707ae0dda963c391005621cc438884917aa0c4c56e81eb0cea402c4c052c587220f0c17c894f12aa212442a87b906260cdc961c23707220fb2960c11d020e27640ce8786a57f0be41e080fb0671425e1c79096a57b069408e4ce9876e33a2046c2d3011a1b9413e52bb8a6e0be4006800b001203a40838197067206741db92b986e2232a95bc029004e002409081250323064408352b58c921d1a957c4190f4935661d983708af70024005800d0af6246c6b38d59123e142c46285a10a1224826acc00d001600242bd8cd5123515ee17c800d001600242bd891d255a356448f52ad8722032c9514d598af6157c641457b801200340058d5912421564004800d00163564490850912ea4aac17c92ad21420e3c1c6878d13321e4c00d80cb036615ec07780eb255e176c959c5a52563144446252af85f2257c4ac801d11aa234446e8ea1109221545c987b9062e0cdc5b783f3037e0b8486d52ad82120c2c3a287410cbe0d22955c061001a002c00483b5076e0f0c46589990f1a1e143c385c10b92172c7be808d05a60dda2bdc009001a002c6ac89210a1225d406581b305f20184032810f0fee1fd46078ae7062a0ce41bc837b076a0f0c465899906e21e343b287870af6165a6acc1b3001a002c00480f32556247c28588c50b423562955c0f30366032c08792a98fee4a9e5cf8cda9743032c5d08cdaa54b1d143a0865506914a8e18a88492543250463f4c8380c201946419198a53f08b431b43d587aa0ce40c58772a53b1a043a7529b814a04c294cc39722c94a5e1ea80ef06714a563998d510a7d26264c4802d005619443095293824e0dc2434c7ad10d14a462da920aa51f178c3db520d92e20f3418085ab24194a364c08b7113094a2e8f985eb11054a2607d853ca50f171c3c351ad819646b2942cd6506554a0e408892897c308645f08730a13b0ed42cf878a9e4b0eec84e43d187a23c92940c3f302ba0fb293fc4af0a3d49f693d83ef02b6148293dc15f0a4149e61078063004e00ac157821504420bcc4b489850c96) (ReplayFast.packedGroup 6 0x6cc4b489650682046c12b80e9041e0cf2903c06112da00a401591f7001a0024005806112da0edc4658d59123a018c5ec891a9d1317844ccc70107e9018e046806112da00a4006800b001200ac194832b06860d1439e8379119e2384031801b05d23a241da83c3133206cc3c383f50b3e21e2744c00d001600240468e892411383670688769d130034005800900c225b4014802b06520d0c467806300360ba41a288e106560de40798e89127e0ce2744c00d00160024030896d005200ac1948343119e018c00d82e906560de41f6887117aa481a031c00d0012002c030896d005200ac194834511c20cac03189991d1224741d09211241a25e2908c55901193a261e1800d0012002c030896d005200ac194834511c20cac1bc921080c70234014802b00c225b4194873d00c6003400580091d120ed41db88cb0f0a339c3c392510d9e09f40cd83769d130034004800b1d1234ec4905211836646662a683ee9d130034004800b1d12237c030896d005200ac1948343119e08641a288e101e60cf442a9198a40f0034004800b00c225b4014802b06560de41808545919635642a24e89811a00a4015806112da0ca439f86d51a7625e4006800900160d1447080f30e7a3a2467e919990e60cac1bc8d9c99fb215463c8cfc9d130ed45ed4991876a0fba2a2c75312390236004800b001a01844b6808d0602232c6ac891d005200ac2a2899907860ca419583790ea625044a38bfd0f721ccc1f78991036648c22a2c00900160034030896d011a0c044658d590a8a247270ac06112da00a4015832a9ab300a40158c8387420caa462c8e101e60cf22a2c009001a002c030896d005200ac4628941128a251c5fe88d90f721ccc4c8832906560d0c1a28379119e238458681b305d20fbc2ed898d076a1512462c06112da00a401592848faf106428f408d80c225b4014800d00160024015808d076e232c19583a1123a3594030896d00120034005808d005200ac195837906520f0c4cc83b5128225144a38bfd11b21ee4399899106860d1446788e1161a06cc17485db131a15162cf87910f0d0236030896d0052003400580090056023442a885b10e624d43998544811b00340058009011a21cc5fe925d066e083c19c806112da00a4006800b001200ac1948343068a233c470821901e626145ab89208af71e4c60e454d97a621c22a2c99106520cac1a283791b3a2382046c33901d201844b68029004e0034005800900560cac1bc83ef034a0474933406180c226641e185450a9a02344aa87b91d110236046897900c232044cc454d811a25e4030833513311516046897900c22664006800b0012151448d87331d6a24a22a2c57b0aca259219ac85500cb253c6404061811a15ec4b2830b0052009c006800b0012385446583350a9a019403083d90fad019619a857b12ca158c6414061918a0c2c004800d0016385446583350a9a15ec4b28029004e019408e806102350196462854510b624d4004800d00163854465808d061627640cb92b30f0d018603180610e7a1e143c3806503363562462c30b001200340058e1511960cd42a6808d0af6259401480270faf041c908454586160024006800b1c2a232c19a854d0af6259401480270a8a4842032c06300c2002c03280870b8e066c2cb83770ec2199413e4545866a002404689790616018c030810713b2067495d85450f0d15360318061036e064c0c7854d240d0cd6004800d001602344bc857b12ca00a4013891b0e6624cc46c9257066a247c3eb811d034a4a342ed47d7a4ae0024006800b066a247c8cc891b011a25e4399892915ce24d43dc8e89076a0c2c031806113b24aec1d9875d0f0d0cd6004800d0016385448d873312522b9c49a87b924ae3a2493787d7011a25e4004800d00163854465891b0e6624a457389350f72495c744926f126623642bd89650052009c07480f9066a047446292129d1315ec4b282f900c200a4013833901d23a2408e526f8af6259417c8029004e0efc78991a507e603a495e5257811a25e4006800b0012246c399893311b224a463a8ae70af6259417c830b255625d493782350696495c93c83bf042a0cda93cc2f9011a25e4399892b181e412484b892915ce4afc49988d9173e0024006800b1c2a232c4af8959003a2b5c85b8af70002084493f8337067623142ec52578052009c2d48dad24ae14f2824c38d209149be0468979001a002c004891b0e6624d43dc893311b224a463a8ae705f225a494583bf1e260cdc1f6822124f20e444c2891d24de167c736528b92d20be40468979001a002c004891b0e6624ac60792ab12ea425c4948ae7257e24d43dc893311b231d470a88cb00c6009c015928b06720cdc07c820f25724b040df821f062626141bc83910c96247412d926f0b3e39b449182f307ae0dba937c53b086649ba960c733125231d44af8959003a42dc2d4853b23e6340e21a8d0304454ae61c68313256f0a2c1f6528b811a4aac17c8979001a002c004891b0e6624ac4ba892915ce4afc49988d918ea3854465895f12b200743eb80f9066a231429d843324de4a2c46f47df8fbe0e34134526f805a009c32590ed08f923161da873312622c9c4958b9f12be2564031800d001600242cf85a10a72444c462851f256e26143c5926f0dd61b7c0a3827d06ed4ade4ac801d0c46)) (q (ReplayFast.packedGroup 6 0x4c6e43f8952a6330ba43988b870e094c5e264817500d94c560b1814ca62722042b5856f0ee6136c0c280a502ae0b0c3e587d515ae20143d28fa102620c1c4414ee38b4a1cbc49589291266392472988811726236420d856f0ee605542ec818505863b8a988c3a30ec54c3e3b28761074a3022986cae307521d92985ce931092471c2fe5309845218ba983cd5314d54c1601280230c014c0e4c283030f494c062f991c6a5ff0f34570833725fb1adc65152fb81b203840a652f9819a41e462ccc590a414bde4ee80110026003c470528f85f24a3a97ac2f9066d4bce27f9284a3eb120c8fa847e81cb02d407252f1a5da0cdc19c821901e62882977ca2d149e294c7fb8a44a5db2a148ab8a5ca5d70ca405a8d6ca5d317bc13281b30e6224d43dc8d2f07dd4b9e1738af8a3d30fe429d4d3d80fa01ec03f850b0a7616844fa4b8d80fa01ec03f850b1c0a27d25a6c5ef0616027404c8b4d1a7a27f42f1872f171a24ac498820f18162c9c12d861f03b6249435b8b4b0cea19b45004d3d8e6224a45738c7514021b7c614862f13e2083c17c8337076a47a43c54b4d88662d344fe8a010dbe18b25a6c099013e10cc23e84130bde099404e805f0bc61cbc4958931126a302c59387b90bf217f433a81db1402096c69e820f140a188435b86fd159e10c43b3856106f22c344ee400980122d328f8c00923e1467e004919e97bf00245ef51ff801247fa799c0091e65325e0048c96a1d3002487450938012424a7bdc0091ef5109e00484269ee700247b94f8980123e22041c00901053d7e0048f5e9ee300247b840818012020201dc009007502160048084807b002401e403f801200fa4e0c009138139ae0048e6a8d4300243504ecf80123b3a79ac0091e6935b60048d6c999700246654c0980123022580c00916012d160048b4480db00240364afd80122bf2571c00915c52bfe0048afea5cb1ccc49482f90c9627f4971c5e310214b8632589fca5bf05d40b48372a43b487429052dd8b6a1dba96dc56102394b6625c84a0a5af0a8c17952d582ce052a968c29b04f54b1e0b4814ca57b0be45dc51a789a6469a946d28d257a246a960c6df0c6d4af639b800912522b9c4988e5b1256302c34988db0d1a006c946891b11862b8c0a98675005e22fc43692c123aa1c1469c908509fa0b841738ce10f9a4af440c892723994b06004928d12361a3400d869311b6230c571867500121cc449a87b912661fec4958b9f18161adc1d48153007a00fc01788bf10da18dc46f8b4b0d76076c19580bd01b60384470891f036633e435e810f01de42e295ec0090e6224c472d8153007600e4017886d23aa1c1469c82e7119e1ea407780fb11c224841a080db0ab6048295dc17325670c9c195834304114a36004803d11862b8c1d4868d0d321a6c349808300720bcc9598325251a0822959c009075200fc01c80850686082419580e102e610c43b2873d2557141c23d528d8cbe097a945c5bf078e1dda942c5ab0bb12bb620d841915d949be2f1925d24ae499c93752798a7e137429e5257969624dc92b526fa0ae2b5c11e828f15ed499e10b90c50c4149760f4925783be2bba928c52303d648c420c831706361ca417f927b0bf61e9414a87c8a463079417e8316a22f03cc0874b55a22e2d52908c6e324d1481e3c78784a1bb0e340f6831a9c2b168429d4dc381e216dc29e4d5985c607a411e4bf39cb634e24c6c37b05f6211a4c4c5bb0ee52606367878492f346bc00d497597e60c524b6c4f908f925a616e83ec92cb16d429e495f878e2be24acc5b50ee523163c787868c63168429e45458dca17143c5408d82fe06043b9406385960bca030c78b0e261e1a016c2e907223b4a015c3ed00531d4400ecbd510e1002e15f800a801b07240df831280170acc1f640099c2a263400e8981001226244b44009801a0024005802d11be01844b6802900560cac1bc82190a8900b600e89811c2a2634016802b0c72183a013cd750a7d0076006800b0012018c48d8e15131a481c030896d004e00ac3998929126a2b9c3dc921107da0fbc16e808d12f2007432e923104c2083c1a088c4803b481c006800b0012018c48d8733126a1ee490883ef011a25e41f68631051e24cc46c895f12b2007446782df036206ac4b287d50f9216a425885d892cb0034005800900c6246c399892b173e24a45738c75240e24d43dc921107de18c41f6828f12ca02344bc88cf05be370c4ba81b11ab224c43da806112b200743e087e70086033c29185f70832090410887a49ab3481c4af8959003a03cc0d38d4b067a14fc26e90dc811b0234006800b0012156c9334965a40e00340058009011a0c1419c80eb01f225942ad8920930b0c144414631801a0024005920700c6246c0468733126a1ee490883ed05ba38544c68d59041e48c44678219130a190c48386cd1bda18c448e845b0d1a1c826e1c063011a01844b68029005615846e15231804e00ac909c65d04b53566006800b0012018c48d873312522b9c903806112da3e4c4658ded1ab11516006800b0012018c48d873312522b9c4958bd5240e01844b68f930a8935666ac891ca42301844b68029005647da906c1b31ace48262f084d30a013856006800b0012018c48d920700c225b4014802700561ccc494893515ce1ee470a837907da0fbc16e82e9034a) (q (ReplayFast.packedGroup 6 0x120c66786470c5a18bc6d289f1021201f411680f3002a074c9f18d6d11821cf442d878527530ed419e4ccf8d6628446678da513e24fc44f2864706861d0c079878d27c64ea450653f1a7be1acc5088a010dbe4fc45048da50c8e27c431680f305f20cec6ba93e2a7e338c49f7ccd513d94fb65cf8520a7d7027c04c805f0c5a30a422185670862120a203c407090538c67188a00a7d30be419d4eab910215aa718c6b314221b7c03e807b00fe14249d7850b0b9e3aaa667c6b3142219d47188a0d14021b7c6674d3d8a1234f44f853e78bce06fc2fd53e5933a023c9f0d3250d954e8635993a114214f7e9ef86b31422083c07993e0a7bf1acc508820f27be2824398892918ea4e849f1c433089214fc4f853e193e211249d053df8d6628443238e1d0c5d32b636a8caca7bb1b143b882bf1d214f6e27e86bf23a94f6605a80e2a7af24ac2f18c0b0bf14f5617c8b1aa7a7362c3bb53d19bd61dc2203c481080e10c29e7c5ab275214ea9e0c28f052a0fd29dfc4b10bc14ef614682eaa6872bdc7a7c7bf00853a462f186209c6708340ec4e318cee28143208e30915f0de44574d8183a60822359d34313c236046d889fd0d664ef270bc67b19c136c61e185e3043239e431046b38d6638cc5028d81078636c44378b930eee16ac6d289f09b634d0c4f082e91b0217bc359826507860fb41bc87670cea3d3a6c0c6b31d22253c5fe8731141236046d889fc9b031ae450287931b0136c6359934313c23a444a78bfd0e6228244aa87b912a2396c63c86b70bde09941e1899d12ba36c450282e90d824db48ae928107e60fb475889dd0356175c3d4838d1b4a15944f28e1713e13a4603e807b00fe452474889f48d674d0c4f083c30ed6027c04e8a0d0d664f0433b8a05277e28029e0c07b00fa01fc50693c513ea321c7484f4f9e9e34e29dfd3bf0e421c8c32c87948d6728342f7805d00be4f0435953cd85be1f429e0c07b00fa1dac1f093c0a79707ac17c83911be22b729e0c07b00fa01fc33a93c513ea4f1c9e0875112762e4c748cc811d214f061bc83811dc227a29dfc6b70d9a1dc44fe894f276b178c9a2c21911e54d0e04f809d00fa01ec03f9345140a4d0c35b93bf1412196c39287210f2619d450693b513ca0d0c9e093c5279327d49e3c5190a2e230a9e2cc8722914ed61e193b52787250456e53c1813a026413081d304bd4efe9a28a0526861adc396876b1402197404f809d0e4a1c843468794a6874d0c9dece7d14114d0e1e193430ee14eee3468760a6874d14502865b0786027404c807d129e4ef49da89e50686098412f81f5046636949a189f0a76b21549da93bb1ce627b29dec07d00f601fc2d585a513e214444fa53bb813a026417c92f51636083c4ee834704bd4d0e63c865b268614ea9dac8551092027404c82f925ea083c12d825f03b60d1c6cd89dca68b4d14504873112522e4c1e18771190227c435b86b913fa4e8e3258c28a68b4ed49a293a313ba0d1c2ae8bf727494e8e9a293b513da0f0c4ce808f12ba06cc9d185b1277a21cc46a83ef07e60a3417085e11f0e0e3c9dd53bd9d42336c9ddc65f0ab22e744f253a3836608d41e1808f12ba31f44a7895312aa3a4c42a88d90f7241e42ef83ef07e613fc27e828d0e024e8c3e49297102e249a631c3c3118231e43dc88d5129e318a9a2c9f10b564d144ee93b99a964ede63c8064a68b0d1c2b29344a76b0f0c04f809900fa01ec03f855f17ee197c83984810e8e0be4219834713ba39cc2d58b1b1aea3dfa9d9c0bd062a037c4f253b1872235229d7c07f00be142c287850d09422d0c46153ad8ee64eae0c4853ca753382445c53a7872a1d4a9d2c09b0132016c09281230162039a70bc09b01320d1470b8122a7472674047895d25cf0b8497353a19c3a18da9cfc67f05ce1c129cec56b0e9e121433a866a9d333a644fc539b8c761d0a9ccd263083d4e569ca9072a05f0ef4817539787c2075c1bb539581960e4417c8b0f26f53d163608f44a7270e4c9c8c67f1bd9240e27089028b7b31d45c985bca71f07f4195538d878a1b143b8538b98fa4e264a7894d1d424e1e5ea933ba676147a9c2c3810ea14e0e28a80e306554e061c983eca6ff134c2708702a6fb076c5a5537b87862c6a9bcc2e91b9337241f6537785d20fd29bac0cb13b9344e1d08d12a6e706a42ed53718dfa0fc29b7c28f07d94db633a86fd0ece0de41f6536b841e096a9b4c3b51b394d9e209842d0a3e27b29b2c14906e94d8e33b8a04a6c3056c872d0e50a014d7e4528500a6bb380450451bb8cee46ea9adcb2f0bf14d663dc9000a6af31d470a4c278366309a9aac76114194d4e0d98e209c17027c04e8e0aa6a32c744a18adc9ce327f41a18e70a69f302c45c534d9106214c58d534b9fa225629a4c0b9020d4d1e64f862ea68b026c04c807b26714d0e500843320d5449617e9124a6830f4c3608776a67f2b5c1c98af6a67b104c305533b882632543a75339824604940588106a66f17f43948316a66b12048f38482a6671144206866aa6630e841b7512d8f720fb24cac3b706022654896835ca65f09e4338532786520c940b89326a65b0c94995c39d073e01b2994c329064a18343078171098e4c9e155806ca64b1ebc48553238b561dbc29d84df087d4c8613b836f05b219b298fc64917394c761a183450091) (ReplayFast.packedGroup 6 0xedc19b833901d221a44f0834120e60dec18a80bd169a0472434c9350f7224c472d899d011e257491b82e9042a0de41be837f19e61d9c7c38eb2880f0d4450486b3142225d43d8872f126a1ee449887b51cb61e3c50285ef04ca2e344ee899d011e101c4f28341074227843b382e90cea1c2c38284d509fe33cc43493e50fa208643de8043048521a63598a1112ea1ec43c78a0505d224d43dc89310f6a1d34047895d077e08541f692811ab21eee434839a880f2824397892b181e17bc18582f906961eec4f690971c26101c32589fd1e163b9260dcc1b08f53c2e2f182f90d6628444ba87b114121cbc4958c0f212e24a45738931164e1e3c5028b8d13ba267404d8099011e257433c867b1a9e1f2467080bd018a0474074833b239a087c35d87a5086f10dc30f4407813e026402f84069c270c2c1a58b4d8d6628443d88a0925ca2d323ddc2f914121cbc4958c0f171a27743dd83792766381e04d809900f63c2a3ddc05d12ea1acc50887b10f1e017c2f782650ece1abc3dd877d275d1eee2858e128f6325d43d886f90f351ec63dd8a05141a381c4ba8a010f62282439b892b24722f5438987170cda17bc02e875310560de44f4827904120caa91ccb9f171a2774906c0bd01be14844f64e07941a281432e87b08f77283403e807b00fe41cc1c887ba99bf09e433647b18f621acc508809f013a19d4703872092eb28244ba8cdf1419382e06f832a99bf1cdc6e98cde999f0e446f64975941201fc03e807b199e41cc5c689dd0136026417c87311256303c4ba8e0b13da3c2e96d850f0a12041a705c07f00fa01ec83987311256303c17c85ef04ca425c785876906f24af418a8e0b0be6220a785c2f90e6224ac60790970cea3b966a78e0b933a023c4ae80c51a7a106c20c8aed257a34ac1c692389a7b2e7c28f497580fe01f403d90730bde099405e8974999f34f450285ef04ca1d941bc83a113d2333c4f08b8d13ba0d044f4809d01321cc44948ae71c160c8c12b8eaf841e3572705c09b171a27741a08f0301d2346e1db8d1a999f1cbc49a87b9246d2e367578ccf141a374c8dc8b8c9ba71acc50886771c162812667c5ef04ca3abc5c688ed0f721d941bc81b307de333c1d08dd2999f3abc3598a11171a23b43dc81b30bde09943b2837907de0ed43c3859f07ea0ad4427807d00f601fc8398dcf171a23b442791a311c631d466789fd133a023c4ae81e505f20f0418a80cb13da14244f891f31efd3abe5c68b1d12621acc5088eaf0f1a367a757cb8d163a250c49886b3142228343978a090f224fcc5024cb5876e439a5c6cb8d140a1acc5088dc1196934f63598dc1142132d65c68a050d6628445068d3d0f2219643598a110bde027c04e87250d9e32d269ecb8d011e2574504872f125624cc5ea88d91bca1a0c34093a715ee22949064d0b8cbe120a5c6cccf13fa2e34506867717da178c2fc8d0b0df21e6c772807f1c3a333c4fe8b8d141a19dc5f685e30bf2342c37c879b0826076c04f809900fa01ec03f8d3d20e636e44f0865f08f934f6084809d01323c2c4f0834304c2095c1948739041e02d475786231ada23dc43e8d3c9e1706cc084809f01320ba4785873b08f93c2e192832906f202d41fa8d6d10e614a463c8eaf1a793b9620981db0212027c04c85590a12120c39d865f13c207ac4f285151ad9342e5c68a0d1a164d72738cadd20e5342e66789fd0bc62e3450686770bf22fb40ed807d00f601fc68590731b723b944f04d0b8d66284466789fd0bc62e3450686770bf2104c5f681db013e026473989e105d2440c0ef8d0b04323c2c241847b1ce210cc35b86230f0a23e41da87b922b93c2e2098ccf13fa178c04f80990ab21cfc4f8847d01e610cc6dd4d0b8e8a157c4f68325083610641bc8d0b0a4230f476c4e7386863c2a5c6c6b3142217bc1328b8d14121e343b08e730cea333c4fe85e300fa01ec03f90731b722d2c2fc89e103b63b967858ee5013a026432f825a9dcb104c667809f013201f403f8233049e00643a0855908a211f2739c1b30d6628442f782650f1a1d843b283790cea01f403d83a113d234fc18083b70f0a0fbc35b887310ea215472d8b1b1a7227c44f083431dc92e369748b8d1ce54ba603e807b00fe27b49f5872f25d21adc49a87b9126623642f7826506164e8433a876706f206cc74453a1999e27f43978931164e178c30f84331d2227b472d872d0212027c04c8b4b0bf21c0c38293e70826106427e828b046e07bc23d88130ace223c29b843ca5d3333c4fe872f126a1ee439686b3142217bc13285e30212027c04c805b27424fbc4f292e9169617e40ed841308f6159c50093e327e24e0a9fac59f1acd4fc61bc875b26d21e129f1c07d00ba01fc02f87670cda19ac1d0827b00324f8a974c5ef04ca19d43b383a113d20edc97453a1999e28049d08e30a7d7335483953e38a2212829d0c6b3142201f403d807f00be110428885150a961284461878b16860f6a718c07f1c3b103c2284ccf821238c49f889e5199e282470e864b0e6224a463a93a127d611244f880f327c54fae9f58636a7e719dc3a753eb80fa0d3c116801503a635b29efc5150a26230a9d0c6290c4e4e8270ecccf1c621acc50881090bde38749f54ccf8d66284470e8e310c8e4fc44f293df0d6628442f7809f0132017c31684430862)))) (q (q (ReplayFast.packedGroup 6 0x28346d48d45266527a64f8834513ba06cc13289f916e627b43298239141a023c9998675173e183446981fd25c108e613289f9047201f403d8e4b140a318c508878d0eca0de41d08d3f13d21e1c1db859f17fd318e07981b30b56318c5e6409b84ca27e4329807d00f601fc2ac8741013614443c689f52292284204dc26513f2194c506808f0cea026c30648c384ca27e42168a0111861842999c26513f2023c33a92e9a67a147a636c26513f2017402f860d064a2676636899d0eb61ac2972c01503fa35b2970cda90bb548e62d285daa41b0e446e7515b92ba1d9a7c3cc7f20e533fe0d58cfe9a0f08e46834c25984a4a12790ca010c193b9605f83169d87076c95e4e9984ca27e4703ca010c1536a603e807b00fe16849e448c384ca27e40fe850f0a1a230a500ca01133b09944fc86750d262672636c2651d3126760478a0c92bb0de495e4549a712348204ec94122b6251204dc1fd27bd023e3a7894117fa367c13289f90a92381c3a789411d42251446c89470f72023c0fe809b27be27c204dc26513f2152470389ed0e9e25047508c79128a23644a387b9011e07f403e807b00fe148405e809b064e0d144ee80f30c624f2204dc26513f207f404d809900fa01ec03f831d278e27d42d086311a963b0a047c09d13c227b44ce808f12ba31b41bc8da906520d144ee81b3161a148428f85e10bb60fbc16f82e3019212bc57b91a69b532c8c4f64c6d80b60c94195834527b1152656a8c6d1bca282403f807d00f641cc70389ed109231e46d48cdb0a42147c4ee80bd08263b9403f807d00f641cc28c854904ca27e404d809900f6041c1c882f9023a0c4c39f8f0b83b6183a772c9f104ca27e404d809900fa01ec03f89f50c6203a408d811d068e1cfc71f904e9b5301fc03e807b20e6381c4f68cdb10aa21246f28a0900fe01f403d90731c0e026c04c89dd0aba0be49d2834713c20e4418a80bd023a03a419d82191b5138ae1c389c49c270e0491b454980b6039c04d809900f64e942a4811a9c0f09944fc8de516e628226f8d2cd1171375e32a8b4c813b09944fc8655013a02645dd4dd38b5e312a6e8c0df06820ca2689c5a10ad533c61c88df09777080c6784b8d870e1d425a6c56313cb0d1c3a347b387864bd23d8c291051a08f2359c20f1775153e487840797aa2b72132c07d00f601fc3598a11171a277413289e5080e1e34506854f0f6641cc6898941169a09943d88b8d13ba351e1a38ed49a2701fc03e807b171a2774132854f0f6641cc3598a11080e1e3450689e515b9153e13287b1171a277468983450e8e374413286b31422101c3c68a0d13ca46e41328d130d662844203878d141a279474d82650d6628442038791140a1e343d88b8d13ba0d143a3809b0132048c2f7805d00be1ad44f2809f00fe34e435b864713fa178c2fc8a01082611ec2a793329a271acc5088265080e1e3450687b113ca2e344ee807d00f601fc6899072969b47444f0440780fe01f403d8b4d20e6101c50689e5171a27746a38e0705f202f46e0c3911389351e2038a0d04ca1ec403f807d00f62d3483989e5171a2774689d3a5068e4f2c4f044078d6628446e082650d66284411c876506f227945c689dd00fa01ec03f8a05169a41cc6898d47080e142c28487450b9e0d1c3c389e1076a48d2689c07f00fa01ec5028b4d20e609943598a1104721d941bc89e51a2627840f591cb10e624449bc4d1384ca2e344ee809b013201ec1a38745023615749a44b4d84ca2e345fc89dc93cb099411c867513ca374c9aa49e584ca1acc508878d0f224d8c506497587024e14434c01d246d1ec65c689dd0aca09922a4c55d020d101e2948d4684cb101c3d885ef00ba099443483b5076e27a42a489e507424cc4192892583aa08222a4c6b3142225d43d88869076e27a41da878f140a09944f082e91412101c39789310f6a24ac6078b8d13ba026c04c807b05f207ac11e92bd062e2804107821906f202f44fe811b024a1b7c31b8dd70a92041a434c26513c22824203872f12522b9c4958c0f171a277404d809900fa01ec03f886920e60be40f583391c560c5a434c6b3142225d43d88a090e5e24d43dc878f140a09944f082e907da0de4203892b173e2e344ee920d064d09963d88a09080e1cbc4948ae71256302c5a689e910d2083c132833725ea344c4f281db07420c92132cb4d13d2101c3d883b504ca27941d08e13064909963598a1112ea1ec41e083bf10d2083c50484070e5e24a457389311cb624ac607878f140a17bc1328b8d13ba267404d8099011e257417c833b01d2046c05e90dd062a0de41c783e31f0e3c82434cb4d13d2101c504872f1256302c2f7809d013201f403d807f04ae076c6898869076a384c83989251e1e4af2709c4070f6201ec02d83a103ea2f9419380b3278e0532689c7b10bde099439482f90bf6344c4f2486981320274203825703b6097c5a689e90f622824397892915ce24ac6078c0b0bde09945c689dd01360ce4074811b017a0c5c4f283a110d12d363d88a09080e1cbc4948ae71256303c60585ef04ca2e344ee809d013602641db8301066e0ce410780e904be095c08d81db19ca279419188698ece19d45a592e0880f28243598a1112ea1ec4397892915ce24ac607878f140a17bc1328b8d13ba026c04c807d00f601fc20389e90602) (ReplayFast.packedGroup 6 0x16c994400980b600228f8c05b23e12f7e02d8bdea3ff016c8ff4f3380b63cca64bc05b192d43a602d90e89ef7016c7bd442780b6109a7b9c05b1ee53e2602d8f889ee3016c7b8401180b60042007c05b001d004e02d80129cd7016c73546a180b61a82767c05b1d9d3cd602d8f348f8b016c3e24ccb80b6332a604c05b18112c0602d8b00968b016c5a2404980b6012259ec05b167901b602d806c95fb016c57e4ae380b62b8a57fc05b15fd512e1ba944b06dd513600a81d506ea512e0cc92c6a89307b45a582950625511e2238634a88b016c03e800f0026004401f8634a8871a34337544182da47e2a1fc2fb15a1082e153820aa87b016c8f8876328770aa4195510b80b6004c88548e980b617142e388e8a873167c3c347899a021e2457b543780b639ac358543580b6080c8e9860f098e4c9aa19c3c3158150c6394833aa85f0f0c19c41038a2a040aa16cbaf12b14cae02d932aa8570a9c0ba83b0a853122ca13c01d270950962ec907921c9508e02d864708fa11e42b28048a843016c571866ca83f016c1d283a306ce01b458084990b11443e02d8013221d50761018328a837142428a80e2a8330f5c1b782d30f153cde0d08f36a82f08642f181eb0bfa238c4768ae7105e213c19b823d07c60c4aa0ac2d70459504e174915d14520d141f683792502282c4e989930bc6086419281db047a209c4128c0b169e2b9c5a585fd0c460cdc33c867b07f22ffc3e454119b163a429e9c6b927a630ca720c5ab1c81503e02d800f00264a32a06c6710cd60b4c13d515585ce4552a05c05b0022003c00988caa8130edc71a54078fca1fbaa02c05b0b1a163c8f88f32a61b016c9868760a80713ac20684a0a803006424d827ca7ff19243174b5b8c962d6a9fec1f71eed4fee375878a9dc7392435c8ee2a7f318e431753f78c7a18ba9f8c14106e94fbe1ab856e9037206c40953eb8432087c0f753e587264f8e17383eca7bf33843e487d1102e249c93853d9906233829e4c0470acd4a6e2b9856b030e4a6a9e3c6db0f054ece13182aca5070c0494153af8b56253c4a689531d4231e45ea88d90a3e148429d874f0ea64a1420d815f08761a0c87253a5868e3d0a9d0c3cd06020cfa07fc0ff01014e0e3a79379990a31f29bad1af14a54d9e2e39072a6c702b4098535da2c6176a9aac1ab0f514d26113825ca67b0f343bcc883129a1de2999d385190a3d9a981cbd527094bfe5c9887b0ee61dbc2b582c309b63342970c30114894b462d085d8a4bb178c33b91f3a42a1d3a8e8ca6103d628ba8e1ca4507024bba8d6c19d07b546ae033859ca353299c33b8a60a34f285465a8a44a33f016c007919ea1a7178c2fc5093949e336c510505b83b6083c16e8258a0af138c25b85069fc3069477c4ca9836632a466d4d1d819634727e7c1b7037205ac02381208fbf0be42f1928f0e56220c790843b0872213c45c83b7077e0f0429e87d500f203e459587a5107207943ef83129e431edc395843b0872216c71a4e9984c619ca725c9a11832453a718c3d906f629aa703c5c90dca1e0a6d4c2d90de1369617c80f3019606cc58d8d0d021d367e5208f0914512c3e5878b1a9a8b016c0088013001e247269fc47f090212fc2184d37a08228a2683c6e5150d32c6023825e98ef0b5c03ec05b00f931b633b8a870d9e2a22631d1d11471311e18092fe85730c2c15c4c238a124e0a377c2f91a6d1bb602d816500d91666376808b0ddd16562ca80690b312ffe394930296e7008c92e4aed80462bb25b2c03723e50ae63b582b8942300d482b4a0d85f646b2504c98320b528161ff8fce9403100c7f049fd812e469a4fcc037235127c61fd91c293db0b3c86949e983aa4b424f0c0b7235527762098478933b11fc27284829187016c008800f0026237a132ccb1011d08e636f866c811f016c00780130022270203fc05b184501f6008909280bf2b1c5e68a8c80b709944fc805f0ca6195c327863d1412278450289fd05d21cc449887b51402086411e81db0c22104c216846b00b501ee103861080bf023c504873312562e7c02f89ed1c8a3a6202dc07f00fa01ec02d9073141227b4399892b06962d949d29374811f09944fc808f03b63c8204fc10f01331ff445a408f84ca27e403f807d00f6016c8398b7313da0be40478ba513b9023e02d826513f22dcc4f6808f141a027c04c8565274a120c2408347082610cc4f0823913fa36945b889f10f1a147c63b8a10847309944fc8e4b140a0ba403f807d00f6016c83982f90432280411e8d07104a28445739264811f01fc03e807b00b641cc13289f9011e0e4433a860d03b6026e6238dce80bf28041328c4113f101761e68f9280b7026c4a78bfd118609944fc805d00b6017c6318a0916e608e47ae8559068a1d049ef81fd0c1a26749c1423998c628244f4809b129e2ff44618ea1013e02644f88e3117fe12045068565047127a604d894f17fa230c750826513f236944f889e917fe0c64506823984722772631cbaf0135230e13289f90ca6367a04dc09b118627b204dcc6304ca27e4703809b1cae2822631c09b141209944fc86570c9e18f439b89e1140a27f4495893105d208645cf87b5047a28040ed93670c212ffe047867504ca27e43059333085a27b204dc26513f22dcc32989ed013627c44f483190e862774636823903fa)) (q (ReplayFast.packedGroup 6 0x53460ff832ca6ab4d541f94fed8c7e18ba094c1291fd9533e1d7847ca99b1e3ca3e468980b2240434454cb81ba1d6c0bb54c9870e2e348c5d18b06bd531e1da914f14c5531667094c38ffe04c2903c6dd240d511e3259446a983410451054478dd2511a1f3c6d507cd52fe0098906a97b0e441f754b3a95e52caa5dcc770c6552e62098f0aa96f18fc31954b5890a15aaa59c1a109ea0b64a58c00f00262452a57c4f503420b6400854ada56e0b8c1224afb84c62beaa55c5150a262452a54c7250e3a0a9417854a7902e1f22a52c49f281944b68968946a9470ba4769444d889a113c007803ea943004c00780111241527e1bf87a8a93b1f44a4dc7bd008952663cd8786a92f3014a31549587021534873549384be097415082f2a9231b943c5548f83fa0ca2a46c6e90dd6467aa44c0f31a391d7e3af9488a917036c1935489864e036c60454878b562ecc3a98733125224cc5c988d91b7f36fc618481b8722002c1f68313257208dc111881b03e1521642a883b0bd238d2a41c67312b627b2a40c5170a32237aa3fc3ed18320c4a798c3a31e6151f6665916b28f151ee2af86591d7551e63b187610b2247c2a3accf30f5151c60fb860ea8df1a5431d90170c5e500c0eb8672a8c70ba48ae546183ea0c92a2cc7650ec245ae35191f0a0ff07f43084fb587121f448b5488b8dce2a1a3ecc50911162a343ec8e6514b93abe13a8010911714243ec8a5d11162a3c1de850b1eaa2a02445c5090a1a143c3ec8a5d20fe2a0c4458fb514921cc4495892910be2b9c757850914ba143c28689210a160764a2c837928e60cac2968767053e2b8c13f808b010e3ddc16885cf0f155166284850f0a1a24840ec8263076e4206180835c9f6b248417d837b1f6a42043988a331256220c2f18a851f565136325862e911714243ec8a5d03b6222c5249061965a3392445c5090a1e143449081f5146607e473581db20fe2a0c8308a890fb229742858a8113de26dc4bb851d289a1cc417481db125624c449a8c0b1cb61ed43dc94590ece19d42fd8d390e1618045a585e5218a135425786cb083a222c484545986f248daa26c2e9077a1cc47cc892b126224a449a85bb0b72302c72d8b930f7245ec3b883ed25021f449b6837d19c21c2c2578600a0c31424830868d150d4186284907f1506142c54087d914ba143c2868921289a39ac296945514920dec8308a8f1a4e0a7415381d91f6b0bec8408731146624ac1138fb4a8ab07e41d3832aa89b14242858a810fb229746929061151d41fe28487d914ba143c2868921289a07f452481db03f639aca30876706f241faa26c50928c240528c0c6eb0f093de61de918098db31b41d383a91ef131b619594730a5a2f7c3b347d98e6624a45c987d918d93dee1ba819902991f66284850f0a1a2484a3194710a121f6454194591ef6142c287850d1242518ca3c806d0e6624ac6078929076a51540ed81fd289a2924a2b8dcf07222a32a2acae70a12143c286892128aa51baa39c0e1065551be1ba81d902ca083ca3d546386f214243ec8a8328b23dec399892b17aa143c286850b28c60e943a98a8ca8c7248435094729ef71424287850d1242142c034806b1ef6076c0ea81fd28ee257452454598a121f64541873312522b9c4958bd50a1e1434490850b28b2518c546946f28ea19d43a8837928f251f434a8a86a8fb01b4358827903b20dbc1ba820f076a0594a3dc32b25ea2922a3cc06704da51de1b7837507b20532a3ac50b0a1e142428689210e6624ac5ea87d915065164a318a8d28de18442179473950e09e4336932f0dca1282a38d45506dd51be0fe8c7f1491518e28487d915061ccc4958c0f0a1e1434490946303b607ec0fe8e6b149251843b3946d86f2373aa31d46328d151ae31e8264a8d31844217852b28cf1d9ca32c3a5074601b2a31c50928c31a4c543545f8eca1d841d28bde9ef301b45ef8f78a8bb2d0c3368aff055612f435a47d98fb251663998929172631b27bed0750ee531b62848a8f0a162a04287850d12423e545e2876f076a1adc7c48a868fb314246368a8d0fb232ee3c7945719960e8c73547d98a1231b454694590e6624c4593850f0a1a248428587d90cea2a1c336932f0d6e1b947d58cbb1d221df4107836f266207641bc8ec314911f662848a8928b231b454687331262396c5fe850b136e25dc287945d06de0ddc9988379074a0e8c0938a4900da3df40a68e6b0f1605e435b87030e0a0b9c17087a9085206c43ec80bd018e14d42b08a1aa8bb1424544945918da2a3439989350f7224a457389311cb624ac4408c0f1816143c286892113de26dc4bb83b507b20f5c00884cd28ba0de41d283a107460fbc1f6806d14920ba417384a705f20c5419c815b02fa4f7aa2ec5090a1e143449083d90bde142c540944b06ea1d9c3b28127029a3a9c3be8b43090a15ca636d4590e6624ac5ea85090a1e14344908c6d1e1f4fcc5444c6da8ba1b6c36e8c6d00221d441ec8f0ea8bb2a1ca2dceb90cd95166284850f0a1a515449054578f1e4c3a6dec3251b7a0caaa2ac279150d514e374878b09e218da668c77117ea33429b7c29526dd4ade14892b6a8a30c0c1089264a89f05340368199074609b41b753178cd619c416986d1221d016e02d9316a63b016c98e532780b64c9a996c05b26594c3e02d930ea653) (q (ReplayFast.packedGroup 6 0x2adcad0ce5314ed567e7298a791462525c50c559d8b5637a2acdc37b2b2156662f191baab2f142c21850f194d62ac456190f1148156564158a60ab2721545fe873114d228fc8ab8aaeab1b142cac6559194d62ac455f8ff714815536a80874f2a9a25044388e930bf229845518e13146d554600980112aa1563e31b950eab1b5564203558794e6394c552552191d62c745d589312a4155866b18752aab3145c65c4acf94fa394c56144078a165584aac8acf29f2181c20383b50a2e1464ac28085122a402c31e864f2216230c5cc801aaac35564ab087810b0619aaab0d56107b2556456794f90c0e101c1da84130a2e1464ac3891f010a00f401f84992582402c32b88c32216233c87f8c9305f202f4839958ba6560caa567c50b2ac2556420383b5075e550c28c9587159e19ac3c084f50026167c042957f2b13196432386f4959f0b645678082ab0f16241b58670ab0b1464040483794da296439882fb106d55065528ac51586550455755838e5e29847ed8aa6ab030b64335557f92362e5448a557d9ca6247aabdc00d103555e655586b91569532617d94c8aaef1bcc047556daada29aaabaca69158a0ae452a557385f22942976d2ed146555c68c4851eaadf29a452a82fb06bd55b615c8a56aad704444b1556994ba352c50b55678a2e1464ab2c91f1ca6246a88ec2fb2239558e03b8a6c96f32de44b75561880e145c28c954f01020f6aaafc7d3081202128e8d1d1148955761a08326a53f192494f555b801e006aaacc4072aaf146428b8906aaab145c28c8084aaa7004caa8c00f120d553e28b8519010555365ea8ab913aa1d3aaa5c9d50ea155068d78abc9c6729ac52b89a114810ec6034806b07612fce1c88a4c880f142c5f984071c66181c7f894ff0022051c0d085890fa609e4336863d0c9e1bd2a7fc2d529eb09cc0ec4ff187ae0f640084e33880e2fcc00c83b5082610c41d7806b265e115c7f881a1002201fc13983d729ea53fc32f86592a82314471955418b3e543c55d8aa10ee6253c74985f92a03275455c54ff834200441eb932f2a0153d62cf864729fd3fc699794f50b12051c1b5801100fe0b641eb81d91eea076c7f8865929e32aec5508ab9155646bc55a440797e6115c237846b0826101c303863d0cae10ac329864f2a821f4ca7c8011034253e4008819d0aa253c41ee55498ee61dc4a8886b92a2553c6a7c8011032606741da823103b209bc334806d0f061e6c3b391f106f205c4977811d29e22e7c607954914f633b4513554985f21ccc18a89350f7254ccaa480cb21fe28c2aa4d0ff142555165348a5b2326285aa7cc2d905a219b2203cbf308ce115c237846b0032104c21883af2a8601a4aa0806b002a00440a582d90b1219ac20385110ba927663988ac4880f00540a5858900220b2c16c83b50efe17044ec87231eea06dc3b094f901ce083408e865f080d53e60ed81f50cc22fe455c950f13aa53e455085f92a8a23b45178a172a8f1ee4a31554586024702aa0d5412a8706840cc8588aa83004403f82d103b154fea9d807714da298453191af14cd54f60fc806c84ff019c13f553b80ee29aa62fc2fb18bd2fce5f99539811602241ed55379472298c8a78a4eaa6b0484091816b01cd54ce5318a4f22722882a98ca6714a64104512552f94f2294c6768a24aa5b01dc532552b8b8a1622a94d50f0bfa2944a93c1eb14752fce2858bf2aa4b2adc3998bfd15724a845284ff1aa1e2a845c48ab697e72fcc32c8bf30c9e3fc2a91c773129e3a845fe95218e5e147c53d551f958a394c53f54ed8e5e2aba7f8cbf300320ebc99795212a0200645f983af2a42104c321865d265e543c1da858929da0dac35b952303b6547c3b8894f1d262ff42fe8ff0aa47022ca8655218b8a1b6ca76551f958a2e24554551d85e21e54391546186865182a8dc343064954665538ab11482295ca0bc2f9282d545e56385ab151954562d58a82aa2716ac5425511958216ac544550f91ca2a82a86c23103b1542e5438ab70e5e24ac4948b9f172630c48f54bf397e65412a84c5ab150d541e2d58a8aaa0b022ca81c08907c154062cf83b529ff2aec3b9894f17fa1cbc55b54fd8f321d82a7dd2ad143d53de192832b0682038aa77c77315752fce2e294f729de194c28580190b8a53dca77808b076a104c21883af00d64cbc2c494ed0c8e197c1b5877d046207640ed820d17f22ae44ea86b729f22fcc5398a191d9a28c42fc94630f7223b25f9c51f11622fcc51d54f9955a2a8c53c85e30ff153dea7a849128cd53d62c483670ecd53bea7786070b8a022c3cd8c2b0cae08c40ec836b29ea1622a79c2f921fd53be2e294ef06ce162428583aea9df171404483b50f3630ac330846f0a1611aca7794f2a9eb13bc3c154f38032005421883af00d24cbc28881b701ce041c08e840794a253c455c89d5080d53c6429892b0e5e289c9ea8a8aa9df07d41d7858906d60c9412781d8a9db142c21884bf08ae13daa75c3a500d953a656d833692f325e446d54e780da12647b854e58cda1a3c79a93f1a6564fc2a71c2d507c153860cb80b7020d09060f5824096fb2df474843cb87920f2c56b54b1802252c2a6fc3a70d4a1d8aa6ec7230e3a0b1c14c865105e14d260fa9348a9b71944a1a54d986122042a6bc227296d535631686370c7e08b2a69c6df1851) (ReplayFast.packedGroup 6 0x10b42ce563384323572b18c7532c5f0e041c88a44ab6b558455c459d898a181c209859d2b6a2b0c53d851f1d422504ad995a6ab6b56b439795b512562e7c5ea8e192b66583ab15c82b14cd577eb108731126a1ee4b1595df145d58ae15c8a2d077a3f4aaefc3c31fa533b60a58ced2bbe58ac3b0562d87863672b15c64f0f3158a65558a652bca28eab13c7b914ca2ae42458a22ac4b2f6455c5623958a29b47328ac6ac43299c15c8a52816f02dc01d561f877a298ab0ed5790e5e24a45c995eeac37541c56256199726576455d55fbabf61dbab0bd4dd0cd95856570958cabbf052c327814b0c7a577aaf2c3012bc9577e0a5842d0cae33b420990f12a8a1444aef56138b562972b08c2e9132958267328a6cabbf1cbc4958b9f23d61cdc4948b932a920ef4535948714b954367928ad6a5ab0edc88e4ced8296577c3b08d250ece0bd428585110a325434b0492d52c1a17143bd8457138233b2a97ca851a9628827c1cf83150d33b61bc841308d611bc32b842b23e22adc399892b126a2e7c3dc810725de0d2ca9a952f19da581ab06c78b0fa61622b04c3790296181c17a85450c7a195cb04866b0b061e2ab04c5192b920044a0588c32c12443aa86c14b2bbe146469282f50b8e5834040878b1dda021c303950cac0f28648008a3086c34ddc51c42bb86c20aec1af550d8cae10aca8686698cd209bc2c4813d00d9577eb0385c705ea577ca4c560f8a3e291ab06c5c7010e02243c5863d0de1577e2e395de96ef2ddc4b55607829610b4b03560b94ba0edc97656099fee006ab03c2f508261464ad285452afa1b9cb02d5e32a9d55f688580112af957267bb954eaa8b29a451f8aaf23ae2af2a8fce6514b5052eae4951f2ba21d840a587989f0b5514522414b8296021ca8f850b075e3e1433889e90a3202040eb82632ba210c4237876706f2115c28895c905ea104c2e38f490b1219846b992d7024e095c1a0960514d22a2c5138301076e0d6c58d885510c158167d195aca94f529c0f74f85aa3e5744285814b2b9253f43b38379075e171c2c48127156e1cbc4958a6506023e12b01c2e9146d3e1642f8f848297142c218806b00d20ebc28c951f2ba2052c33586712c0250320a5d51f0a160ebcae88519086201a40a585890b3e11bc23587670a2206dc6b98ab72c06038c18f9338ac071cbc4948c75150e14f4074811d1f0527060478f75138157f611095f581f22d92058c0b10075548e1a789ac99db33b4511551fab920bd420995f50a16146465c8431075e01a4035866b0ce257fca0696010112547c37a85c72931547e35b85110a161b7ca8f95fd14d2541c1e69522abfb1cbc4948b930ede57f43b895111c02575ab00c14b1d5e13d42c455eb94e657ac53e55ff8cd60b4c33855fd95c22982afdce950d723d9c5334e959ece298a4bcc00f12f137565548e951ba925e66a288c3002225e4a584ead965e3ab27c8c6e71f213ab60078d451186004446d8ead003557e604386f4abef1b9c135866c9e933bb47a492250b8e1dec960866d059e023aafac4132be7142cad155f1845218daaf7d5d50ee157b60ff8324abd729e48d78a748fa713bc3e955cf8f361e12ae4d5cf2b925744af44fa38e5e0c047d155e98a164eec1d78f06ab93573c209850b08620ebc03586430cba19ac338940d0d9e075435b95c92a3e0ec419580bd2bd229a46498a5aabd32b841e69593129d579e821835cabcb0f3487f55e39d5e19b2aeec26f0ce1051609e81452bba01b2af0c21916f9572603b8a6914c24744ae48a62abbf0bd403055dda13e0202929c1b307020edc92955db876e43fa970c2f925c1573e20995cf0a161444a8f8ab70e5e24a45c995d9950e57546184191887214ea090c1251362064409055d7877a29aaaeac3bd14c9573e2858cb91a4a190c32e95cf21e1574e0f58a56aba3162c65c50f194d60edc8784fa39f460d82ae7cab72b9b358c5ec42f58a2e0bd2acbcbd52b422ae2203c51f14ed0bd617a84070c0e402a203c407098a565aae5c2710ce10bd628b82f49bab2aa45608dd5158d57262f18b88aa172a3452b93d514510bd628582f49e8f17143728f4699231b3c33642f5880e324465c863d0c9e0bd4a8555c784da241aae2d4f904e219b4338849d0de9542e20985110a3215f4a8594f9265e19ac04286f4aa170ed4a8555c3833a467aae0c79921d156fe4958bd52b4331fc528559f96020e8c87442f5880e32e4327865708de181c2358c910826144417a857d2acf4cbcab342f587ae0bd41ec84c5076a104c28c857f020e56841a595bf2a6a2c04acf83a3055a09b448d55a1898a104c99595b306ea01b413695a1123556fe1a5859d2b7e05bc99c55bfab3e2adaadec5790cd613d437a4c9199220f72ac6cd2114b93246ac68653192156ee6009462a387470c52b55ab8af21e0433555a794d2386452a4c91ab1a10b4ad3958d0c0e101c262846b08de18f432b864f2b7653e41da841306960f6c8d681930246564c4398c9114b628c453c914f148d3246ac988732a6232443998a692b5628faaddc57d2b6619ac338859d00da1df414e8b68ab7329fcadbca59195228aaadace5314f956ce0b98175065556c652e80f3142d56be16c8782ab4f142cac686072b4d56b67298a5aab57453c52a55a994b629fc15c8a46ab4f402cad2c4132b47)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e4b428499093a19b40fd806d0dea0504a7c954aad0f145cabfc5191235389eb40864f02965a1c30881fd1c4d557e1da957e9c4f145c28c94812abe006c39784990b0e1ae4494932b1726389c1b856878e5e5a04327814b12522e4c30885170a32557c24e85872d0e09e4aa5866d29f21bd2b43c5170a32557c2c381db11fa237c00d86b90ee20ed44ae8370ad0b4cbc13c81d9093a19b416b86f4ad035a0455d5683990e1dc2b40c64f156e59feabc8e7cacfb052c308567b801e442ab3cc6d324d159de24e86d10cd559d61cb8752a35701ac8d5567386e20dd4168827cace32ac45208ac329e6295ab37c2a707655566a8a8c7c85eb2abc51f94171549052e28582f52ab2052aaedc39114a90bd617a84232bb5599e1e691dc959f58d456742f585ea052cb33966d960215fc8ed566baaf22aeab34d32b0b39599e0a584c505ea599c036814102ea0dc2b33c14b0a1613148d55665843228c2b30c849241958961db8a6aac1b572c2c091da807700fc01d8550ab0f1e44ac355f383562b5aaccd599125157a66b38a288aef15dc0a5c5170295574e69c8a40ab4b13d437955a394f22a243778a24a0f7294483d8a3aab0f17142e387850dba004a67bccf71431559e1db8a60aacb291c0f58a30aa5308b43e9552794a62a2453c8b171449519e3c88ce6a8a72a1c3778a2293031e444c0436986d219c29add5790edd41f655b873112522e4c55d8f49aaf2323a7a3c14706ed1f4e27884f50c6d181e115801084ab09b40ec414b8296181c209850b0a32095432387d3075e197c7a3932f11fa236ca409417119d3d1e3e9860704aa197c323841315562a84528941714751f4e329825488cf3ddc37842558c0e1f4c233876706f20954af4865d12932adc5288aa12a4e4af212ac14b08ce1d9c3b08f490a161f4c1d7851904aa19ac338955f0ef6519a12ac46729fa104c30385190fa63d240a58467120e19843b383790a1610c403480e708d60ebc17a95a52c1a06dc1bb85850f161adc7a381d903b609547a18a51257a25227a3c661041e093c7a18a511e8e252653d8a2705f225227a3d50f0e5e24c459386211555119e28587d3075e14640a5841308ce4cbcab244678fa63d24233850b0c0e197420995872a5223ac5d584069d5b574c52044679e92142c3e98457075e119c28c814b08263ab4aaf95a29d5b142c1d78519082641f499795ff1e8e3ab448d507d8826543c2858ab72a024d6cac34f498fa6190c83e94fd0a1610c403586070c96083422b83af0a32052c17a8f4928a6241a83ec7d30a16181c3258643075e14640a584132be64cbc48d88fd11b6247400d88cf0e5e19dc83e892aa9eb020c04280812aed027e079809ea8cf0da42c45453ac1a519c780945329e9519ead2837703b21614314878a8fa7142c0a5842b28ce052c17a85190826559420996650b0e1f4c1b88f892c494dde55a937714751f4e3e985872a9709e41bb4ef1a6563bc4ac546078a16181a676c1f5044e53d2303c14b05ea33b42628cb926560dc40a486069d2f004411294f499db052c17a8ced0a3231442099661086201a4ab386590c8e3a5c997966706f2543ca808aa10bf22c744a1954b1571599e1b781d50b3958360a385c72c193a5e48f88df11b6006c48e85e30cee3a5c28f562586f2589455b5665a65e568a756c0811d59598e9ee8af8acc3194cab355c79bd63482ad2c36904e65834a9595c6aacf052c17a8ced0826559cad254f5a9ea0042ae3c5c70021562636794e6aabf4cbc04294f18cd657fc37a46078c0e10ac995958b06de0dc437682712b8d33b625c83af2656181c1b783712b160524376827104da557a0a5c413029633b4aed94f12ba21d843b3879306f2562432f864725de01dc5308a2f282e298aac4d4f12bb657440a58767075247c425c83a706f21d843c98ced0c8e197cb2d85112b12543ca848f6b129e20ec1808a648ba3022c2e84979810602140408978a9e3142ca78565f95622a9c55f8a412c871ae46d85601a35e29828ecd1d9158d54fe521964314b153c6aed8ced0296196432f864729e254faac4d5ff0cd6503433885192b120224b0054f18296576c323865f0cb210c467683af00d601a41d896530412075433894f0acbb363497a565b94da2acc5608ff7148559666ca8a2cacaf293cb198a2cacab2aac7fb8a3aa3b329b455991d91581589eb138954aca714642ce4ced8296594c3238cecaca7052c3c6850b0ec21d8c65c8b0120170a9c8054ced8a1633b29a8ca6123a2298c53391a9148a4d445f65651953e28e44d08a4eac9f2904b19964d876e21544399412ac97475c51b5649876e2992acccae72c6533b60a584132bb610c41d786590cbe33b4b248a7314fa29d4acc8a78ac93591c5538ab11482295c2f181eb0ff1591e7519630aa9b3a8428f4ced80d6146467681db04120754338950f2a9a2a9c3fc8a7cac8b28c452396438cee2632aedc653029556b653c91d7146133b603483b10b3b0cac192834501c5052e0a58ced0b3a162c32b863d0c0e104cad68a69155e28fc53d96331a7a214aad6cb010b1656b4397964325c2394c53a95db1461590e1d3832b017a24ac4948b9f15ce149c53a9641ac6628c2b1fc7b9229d58f641589412c772154b195639925658de5ea9630998b331441556359cca56b22cecced0296) (ReplayFast.packedGroup 6 0x51c5ea8e108e471e5439156bf940e273c4c783b50ee6253c4a689531b122f5446c969d274e016457b88a92d7a1b0c6d856bd95ae14040d585dcad774d9448d56b98a22586a8dcc6812372389ab5bc8532c652b4e8818ad324055ad652696b38e6224ac5ea8c7f154d5ac6522925b145d5abe0218244ad4b024c04a83f282bb142c0ae561d84e219b20aec15d1af9569e03b8a60aa3b003c88754eb89a2187a9b0cb010a42176c2ec828126c1429634684990a0a1634265508d8932141426542b5856a3cc4a755011a3e21d9a78ac8a30a01257e38d847a9143459c8084723aa3a1c8c163866e8d0f4cac15ac37106de0504b46428f97aa58a44af415dac3a057414785112a250a3e8528731051e27ac3a686f90786569c15a85ab14de178c2cf82bf1432156c78a42bf926623644958c0b03664efc2f084af21a50ad62d88931164e5a742f196230b5e2b5c45088871256302c62189350f721a1c57b90d3169606c420e83f90c3e188c3b6823707e50a3e49988d92d4624c4593969d0bc6588c4958c0b18861ed45cf908d00a6015c49b81e9051e2e0c12284190b5e16c493787d10f7a010c060852082bb587437c96a5147229d4558872f125624c4494893317aa1ed45c988d90e9e16bc2d887530d021a0c0ae96ad218a1dc415a82bf04795ab62fb8e5282bb270c4fd87d102ba2822b55ce2715ed5a96b0e96a512ce269c4ef8a410e5e5aa6495893112522f54b148b2717261d3c9ee86832d415a9639796a52c390576451815d2d4f14042f056a5926224ac60587b50df25a945058a7d211a24dc0f4828f24755a9649988d92d4624ac60591032c5224c4593969d0bc6588c621893311b22f542d785b115ae1f4457b88a30a021d4c0ae85e0a11b24c4593969d0bc6588c4958c0b18862e7c2d585af0b62449484687d4ad47025c04985e0ad4316bc2d88ad7274e2bdab4fc6b71b295a7610b86c51d21569e49a87b91256302cad35699812a0244b48c21904855a36138806cac7f24ac5ea93a6ac532f5494e5623806e00d4311561d8c0a1444a8a55e5ac662982aefc49909954e061719380a11b224c8464dab882636ac0a54f6595ee1eec7b28ad6ab830a6c492495fa74e257aad3d36f126d3c564948ae712622c9c10c86231e2a0cf2892c5b121bd42360028213087a188a713c41b0d0217e247fc1b10bc123ee34388fb11fe1f34066912519b20c5a4dcc0cd071e0c6a302c9b9158a1814301908d0d26389c3088a6d03b6418c8308a58a11b26e455d5063ab4e57924dcc6050c0626e4831908d0d261844aef8aaf157a1ae4b468a3f14d22af4ae08ae1077a569c4aa963f14a9577e3018605211a1a4c30889b92d1a180c302908d0d2618444dc90632bbd57961028b011065577eae083792bbe569e153869303fa47c424c940cab272c043b354a395c2296a846d08d156d455e180911d1a2a060c0548adaa11b26e4b0e90638c0a389c5ef83a5028226e43498ab7175e47b4b4b4cc7956a34e451d49b98c0a180c34e8e271372331c308820503fa2c04a068833093247c2663cab70c0a1a7471386512c5126e6302869d1c4e1944301952d0d3a1844b48876121d20a9c580460593721814b114bb98702528a4dccbb9155e26e455e86b90c0a29a4561860315c225345ea8cc720c6080c30886752709418ead38ac2998f2ee455789b9157a1ae43028a6915c2253c42a83cd22ae28fa5dccbb90c0a26e43018657198e1cbcb0e89291726418c84686b712562f5475c86110cda07f4aa789e8aabf17a430f4cc794c6299c51786b917c21cc4394893112522c9c5c98ae7198d411655f95d71731331e4d789e714c628bc35c8be104323d141ea876f0bd20cec312853909ba2d625dcc9b91772181466392e10e5e0f344948b930ee243bc822892b17aa2ff41c38b8d0cea3a02663c60514c626e473f8a6697731814b0e89b98c0a180c663868b13722ee4308820503fa503424f968a97732b1c536868b0c06296417d83870c222b1452c81db177126e6663868b0c0a180c4dc8611040a07f4a06849f2afe180c4dc8cc70d161844102860503fa1944a06849f2abe5204af28519119d557e28c88ca93731814663868b0ca226e45618a5514d20bec1c383cd2b263a06430894f06ba1dc41318e8093731814663868b0ca2180c4dc55259002445283ec38705f60d72590c5eb23f9210610b884093731ccc4948b9313722c8453149b993722b82590d2e10e6624ac6078b7712522b9c4988b27135e279c5178a45043243fc19d83d3164226e635b89b89643303431091530c4a27e42f48d0101462c8418b4cc7957618143289629156d180e301814a976b0e1c66346059c4e181483e869523fe2ed40a0932b2b665a6c2cf955e976b389ca9286750cae2ed433a873312562f54b4c874f078659c25dacaaf157a2b145618a550d722b14a798bb515b9557e28c851706ea0dc413c955ead3716243338374ad332b1c56e8a58ad2f55e43b8507da0fa549671386050d16194434f86a12a4a562c996969581b60d3aa79c3c31589442e1ec83d7001e0ed41eb83d91186442c88794f320e55a4e2e293c6ac1b0a9cae2960d10655a4632887132d1f255c336559fab3e1d82b46c201160253f2b44cfd314755a0662882051601389e32796812d125a1c71385172d17146448a5689a65e)) (q (ReplayFast.packedGroup 6 0xf0471a50df8c0a0574330828f2bde330c33a82350ad22b8c0a9970921be1cbc057c6b90bc624ac4988c0b1cb62c9c6218b4b21a645f438287032116588c61d8c3303ca07b415984fd00b21f241fc87a9111a22543d285b1083a10f406280aea1bf057414795ef08e2330c2f1970321be2bfcb8257098bc6294c87789e312d61cbc695892b1262302c72d8b270e0a4214619828b27ce529ab81c58b16021a6c66aca511446335453b4cc382ba0a3c2388cc32bde293cb8194fc870b0bec1e8917b070a49d48c98d9b052242dab81ca210b16335453a50df94a650fc5334cc382ba0a3c66194fca03f415c28384e90cd53e16138936499870574af7828f0b161e647bc97030d7211c43b1873325c20de44948cc31f093de62c694650ec504d65958c32815f106c17c85e31ef2302c5a581ed15da1eb407c80af100a2f3409a8c79030a253c3bb4f799fde407a6d5c439165511c62388ab708e22aac0ae8f7906f2181433095ef08e22ad4abc80472e1219d452897010a16008c0f281ed0e6624ac4988929126a36ac5be91d5173e2c9c5c987b90ab600d4005809718762a1c2688a772516437ab84c15d0f323de4238828f2af21ccc4948b9315c21d842c6946514c93de62388aab0c0a057433084712a1e2ad414787990ec619d4abc80470eca2c041408733125224cc6d58b7d1a562e4c46c855b006a008c54385ab250a4a2c83c8777078a1ea2238d5ef051e05742388aaf17e32af45f887992e122bfc7bc57098d72178c52a8a692e0f0becac6cfd115c13de6a328c1b8b1a1d825f8c15d051e1e645f88ae30b1e1d925f8c763051d11c6af7828f0ad25c1c1bc97091ef219d457f850b17e218140ae86610e5e011c6d5847118353de60ae87991ef21d841474c1b8d72011c398892b126224a46058b271726306c570855b2b192fc64fd89c3149e29d4b0f8a6305f61cc4886892b12520334607885f17262b843b98bf517e15c26b838f792bde0a3c0ae87990ec22bfcb8157079ef20a3c0ae97058f321d92b80c5e31a5536ae35c892b1262302c72d8b270e0613e460dc5e30d7236ac60d512595c61d9a7bcd5ef051e05742c58b010b1e0a04b8083a32e061cc4970892b126224a45cf8c0f1cb62c9c5c98b77224a3de4b81caad14a6299c2f1943eae03057414787990b1e3cca892d17d15c226bc5318a5b1d220f0c7738db5044244927bcc6b70d7243bca108a6304c60dec17d8f789d030ef41bd82fb1d0144965b79124abdf0574af7828f156e1e64a0255ef851e05742888799280a1cbc4948b932bde1d941d095d8adff145c034901107520c94195824f01ae059494685890cce0762b7dd6fb0ecd5bf61d08c512df75574b7cc0db15c557bea0295790b1a2c048f88763053e1ccc4948b932d2e57bc1da9330a80b501498656f7a52a10e456d833a851f0a3c3028aa9158e05745608e012a815bd618885fcada7261456d56a984f20762147c60502ba55041478aad153e3804558428f851e25fc4fb89bf15462a9c35c872f125624c44948bd51cb62e4c3a7939f0ee21dbc33e83c52d410a3e147872f12522e4c55f86b9191d0a3e8d78a031316272c397892b12525aa45c98c4b1816310c5ea85e30ede1dcc35c86c514062afcb69828ea0db2afc8368a6aade705ac0b68326ade3285c4158a28addf29e48d78a7caddb2a248d78a8cadd331fc52c56e78bc65b967e2892aa9b3536467056ddaae229faa6cd4d915e5465e34793f08d4708240ea919682bb057435196e92dce5b940ae86a32dda5b7455d56ed8b1a47c4b7446a3adce5b940ae94650d46145c28c891527e22aeab75c7650e2e1d9ab53cce115ee1f4445281ab2d4d5ba632e9562adcb057456396e512823594b73d6e702ba29b45598ac50cba290caccd5990e6d5b9e0ae8abb0a32145c48a82791dc20dd40cc81411e6a5b2ab72c15d194e2b12b71c5fd1736373ab70c88311e15b7e16883709a6b34d42c456dd8d1a052c808930d0e36577ab6dc519123d5b66a328768adaf0c4464956d586f60fb2b69c6831a560a443a856d19ece2912450d15111415b3e04685daad9b088474842ad8d220ab28a8c68322a15b2eb3b96cb0021529600c94a4ad971b4caf156c78e5e24ac5ea9594ad7f20ac53156bd9056232a0aec65d02b94fc624c932ea32f0bd424c867085eb4fc403642ad873a0bbc13881ff055905760ae82f5232e057455b815d05ea1be479a850b0c0a2abc5528a3f15865af40a986750bc6281c4e7898f14f61d3c8dc8ad3128224ec4a28af71b122e4c46c88a52d3a312cb6356bd82a619d42f18a07139e263c2858a7b0b5e16c43a791b915a6250457b8d892d3a2b5a17ac15d05ea2adab5dd0790bb22bdc2688723914a5af217ac50b02ba2abcb5c8a3f05ea5afa389c27116010bd60ae87230c0a052c852871314aa5ae437c8a3f154a29ec5578a07131e53cc17a821905f236c497a841b0d86214c42c8c0f11b24124a124713a3e240443b18b010e2609c484f8af12d751c8e0ae8723156d5b2617c883a8e4718140ae87232d855b1e56b85012d8b02342ee56c3947e2a9452a81eb1586576c04d47238a161c8ab60c6c30876187a391c15d0c0a2a945578a7b147e5ae439196bfa05a29a2391ca3f15862b4c2f186f923725afc343806b0932141439186b70da21b4c3b7967b129a) (q (ReplayFast.packedGroup 6 0x24c44948bd51cb62c9c57382e51d7218444f48af10a3202040fe963085cb502c461801300225284007886d221e22fc017801b22ce1d3c17291530cfa0c045f091fd0f915c361e49702ae1748ec517570984024222b81c5e90bd634045b291130a7537ee6fd8e90ad635ac4b75cab1154e1cbc49496d98bc639c2b65c43b08725022b0ed61d0f0602bab58c0612d2b5a54397540986025022b4ac92b17aa59063a78753070246a2910c00f0022488446d5639955a4fcc54f4e719ce229aab0ec0610f3557beb198aae80c3193c03055e594b659947c954bf802252faa2bc6cf0d164a0ea7c88fb8cda27a4308414596021a94988406191f60514057806111d22adcb3c871719cd01860578061028a02bc47d83d707b259ecb4980af028a23ec1eb83d92cf61c5cb3b8ab691f7051405788fb28ae4a0c90388e8a8af051405788fb0f1e515c4748781156e56d616894430af24eeaa2bc0af25072adc4cfc78f133d46c636e8784a24716b456d4e71860220425f4c38117aa217c9c2835d0cea448a47dc14511f6214c5348aaf0cba58cc51f48fb94d22fa45614605aa1e1cbc9418a64828b197428580af23621cbc47d85111ce2051437c860528ae537c580559781f62d92ac4c0110026236a47dce710cba142c05781450e6624ac6078b9f1816543c37c8aa1155629444ff89c7130e29dc51d959703d6496c3a6945717063ef45808419050223eaac0d45716021a941d18d26a36302bc3c781450df21974285872f0a22181649988d9125231d45738931164e24ac5ea8c0b2a1e2a845558ab913fe261c53b8a3b150e389c88182190c0a188c29c833d274e0efc8d854fd8c460ccc4085193843e0cda885ca83211a287a848ca8d211a28a27c3d091150d39c60578f871ce2051432e872f1256303ca7e910b232553f6397892b181e2c04a6f919394ca464c5505317934228c28c9ca51134228ea885cd2522d65baa852d5e5146d4246511908d8366445a7c3c0af0f1e39c60a288df8e5e24ac5ea95b4828b02bc46f87171f0e339c367868d0cea0514397892b17aa1e0c2e285c71ce23512813c3d71f12020a7c3c8df0d1a19d40a2872f12562f5432e8f87270a43c27c3ca6114c6178cb584b8b95ba2912567d6390e5d237e32e88de933f1b3c3c148df828a02bc399892b17aa303c46f899f160234924cfc1450e6624ac5ea899f2c6243c24cfc1450e6624ac5ea8c0f11be052c057899f0f1e429458096d8933f0514399892b17aa303c46f80af0d9e464c0a09027159e17145c580af204e2b3c28c85c70b8a1b3c7c383790cda09dc0099073221e236c17c899ea04f5b2c1ec954a9f0f02bc56785c50b8e1dfc1b782771f0e35125c5d10b0f092b3e05780612aaa442a46fc0af0d9e427c46f8acf0f1e5a4c3c187850b8e2e2c2bc8d24971756048398013001e502c98b89a111b509ee009827a959f02bcac488df815e1b3cb0e41458a16051213dc00f29f9051632e80af028a19d413d902711bd24962e0878291bf1cc44958bd50e9e43c213dc68f0d223cd41cf82f5124a4c9cb4a832a828b19740a241b5ae062a320a2c0af0d9e19b446f908d00ce52948138925028a1cbc4958bd5036a00541a78d6c836b57bca7e4145a11a019c05786cf0cda237ca5280691716409c37c80db04f65b2c2e381b5028a05dc1bc851100c21cc41da892915ce5904878873112562f54b8189350f7224cc46c892918ea24c459387b5173e302c56796bf2b2a1d5c2fb85e30d06424213dc0672a9e09eab20ca752c82296ab81c82b14b957be06b9522ab131b3c84f9588a11b02bc367814b17164234036909f11be409c397892b17aa5626335849f0a3253f6b5e891ca84b3e9ca125091a2ee2f44b5f959516c2389cb52882b24fa5a9c9338a2e91bf02bc81386cf212201a40a9806702821a1c17a92c9076a0f6433582790a32127424f891d123e237c017886d117e236c39785e30a2224ac4988929124255f45ea8b2715ce31d420d841924062d849edc7c924632ffc71a51938d9e01b486fc4990cd542465c5814b211a01b405786cf04e253925c5c0af1716409e3c794049f0b0f647f88013001e247a5f8cd6725ed2e2e32e80af23561b3c5c5817302ea19b4492832a971746acac4483786f21d4c6a246059f4e2e2c8818b6128490ace5938e5b0d7a3a441598704851f1af437d909115ad05761388f8515e22452057c0af0c0a0574562828f0f322aec5548ab30bc6275c507940514b21ccc4958c0b17e219d45718cc31a56434c0a98a6d06f620dc81390ab818a2bb25f8d02715521d84a028a590e6624ac6078b9f13ae283c7bc909514da42646728aed0a3d02be30280af154218140ae828f015e2a7c55186b9154a1e64399892917262b845308cc31ef253f2057c0af156e02bc557815d2bde2fc414743858bc60e12661cae30b1e11c657f8764870b2d2c57685f8815f02bc55595ef015e293c2388a210e6224a45738b931256303c5cf815d155a0a3c66197030cea4f6c1c2850b14e933563d485d8870b2b8c5568983138627ec0659231070a298c57f81412d36167c17c9341252e464c6cd8291215502be302815d0cc257bc2388cc30cea08d486f8a51156a335428e872f0ad224ac4988933015e302c59387fb00aa288c8698c3b035e031c1fc8115083a01143e1888cae0b) (ReplayFast.packedGroup 6 0x593cb948ab1155a2a7c33b8a630e9e251c3dc97539c2628e2b27c2850ca6593a49fc93f25e9455e1db9156ae9f0794158559bab3629aab27d64f25c25ca4142865f2e9e29ac5538a4114ae08645e49306ae9f0a1432f974f2ea3592c551574f850a197c970925d2e9b178c5338a3d1faa294aba5c00f11b55d1e5338a3d136a294ab22ca792c8a296aa9fd7492a7655fcba3953f15515d26b108ac0ae8f46bc15c8a4cae8b0b541195743957e1ae4563574195461ae455455f9811257e2b9fca6b14fa2b1c5148a572e7b575c820573b89921ad2b9cca7f174228aab27c50b2c9d5cde3c387832a7236a2b85c8552e15592eb258a60a55700fc04292aaae5b56b452d555b8022556ab27c2850ca61444b2748ef9a7223bc6ca557faafe29b2b27c2850cbe5cb45539729157e29acb278284ae6b215496a572d850a197cb965589801e5622b96d7292e5a25bc4f38a6714ba28bc52d89af14c246a417497311d262fb4b99c1df2e5d5cc61748873122225046798d391d623b6490186bd072a1ea2b97c5e30e9e46ec8f989411286251c20c830518f2362415987b91a022d846798ad6ae5b5ca4b96964b15455cb6b9485e32d6e19dc9c2972bae322502b5bca3d2c033fccb5b557fac02299a60dd57f0ed65bb4b7791af1316280ca888c1aae5319641424c3d8a3e30f4b5f563bac765c9e4a0882aac7758ec5215725980258ca090c0df068a158c090571d9b1a0cf2b84c87d10795bfe0e9803caaff54548b84c1ba75e3d9a334c3cd14b510163538c1a850b0a1455b84050c060a145348061157a2abc33486930c22418c52a837b2afe3fdc51f557f8d261844b8481f7294a55faa7bc66503b119a60308285080a2b0c32b9544880b0a1455b8285080a2a94030866114d22af455780af0dce5c7428b850b0a22146453d8a8b12365c8c33481f52dfe2b8ca7b814b20220de496b8301076e1264aef86710b1211d413181d7024e095c1ad834110c2289c42a8b1a8cd3246c0de8a8b0dce1b94b3d81790d6e178c5348a07139e263c52a82fb06f60edcb9091df16ca187c47888f91816303c42d8dcf21324bd40ed8385041e19d40ec87671ae619a2b91cb010afa1a6caee572185c208841f68e91169e21bab8fc3b7208110161428405156d45fe290909f819a42aa202c0610cc20a1455780af2e3a142c28b85192e22246c20290df03ea5bfc57144058f160ed428b851912361444545971114f62a942f18a69157a281c4e7898f14aa0bec1bd953923be101484f917f15c5427e8ef85e30ece427c6b9806d22ff054c8bf4405837a178c2b486750cf619e43b3866d0cd6427caf18d7304c61214036817902a61f2467087ff0f4a106420251df81f203148ef44058f4a04cc202552190c20d7a431d521070910161ad8439080a218a8bfd17f07093f5e7eb8940a3170c041c09385076e462ab8ec285154a018455e8ac30cee5c6e3a78941154a2abc53497198bc63f5a6f9c2e10d7a37ca0fdc6a903f61842b8bca672e2b34e4517570f99ca2942302c4ef09450a1614286050e6e24a4573970ba5aa2992b2bcaad2afb58cc51e52d5955658cc51d46058cae181290ecae722672a1c58d8a229f4706cc5114605850a181274cca5d211a285a5c2c52114b52bc653a89b313d638d453742e5854e059c036428585ca018414286610d26180c30881db20c61ccc49887b511fa24a4573892b181e3394b2b48fd94c6299c51782e92e150a1617282850c061a4cb848611294a076c10181f70e5e24ac60785191196339447e4285815e3a6437386e505ca145c28585110a321cbc4958931164e44cc1428af1170a02040fa96ff15c653dc808837909321624338812704c63e8a5c2c011281e1d9c80883a9093234d2578c6b714c225bc53189e71f5a502c52e88cb1d22187c0bc81bd044226145b24285815e0b9474c86e50dce142c899872f1256146428b86b700c215a496a92e1243a0a143b38af115c50a16970872f126a1ee4495885f181e15a41bc88832e1e0d74b8991c706be0a145c254d9814a0ac290ec72f1256303c5bb89350f7224a457389311cb641cc00883b7243a22fc00d88db123e425c84292b91a2a414c88a52d594c23eb47e28a44a267142c397892b181e146428b8b010b1e15f434d86712bba27a414e88cb010221b4a7b90732266339290ec7311256217c96a9072970b0c4c88681c1014a055c158c3ed07de0ac40bd8b84a2671cbc4958b9f002655f446d88bf005e487274cc0af05ca142c28b85190f061e2cb888e9921be2b8c94681f52dfd437e86f90109d335c44397892b10be0ed497096b1226619d4571875b1d3144ce3b3866d06f244ca74cc1530e5e24d43dc892b173e302c49496a51d321ca418382fb149a26ac523896b0bf617e47de92b70832536274cc85f11063a64b89ca4d0bc6293a74cc37b07de44340d280bd02ee049c2c38e9906b55c46580857d12b55c3e1db96b194c2298cb0ec5e315a14ece17d8ce506f65b540ed835d05ba4eca90ed21d123d47f655a8fa514753d3604480870de12f863728f4c95e3198c09e858885cb237cb0e86b705ca2ac4b58865714821cbc4988b2722a624a457380af0dca1b9c6a2817914d6282c4c98511151a0c0410c90ff067618941e495f485cb5ac432b961d015e1b9c37286b70c060184288872f1256)))) (q (q (ReplayFast.packedGroup 6 0x2864873979f9802345abcbc3450e8d48169c2893b10ba0e041db918b06ba02949024d178602345abcac43309f211e2b95cc571555367e62b8a868623367c1888a6b156229f455f972b2e5a295c1a18345148228a41db9751ae4a518ab96ca6b06f65c7c51483472b215cae1888aa714fa29ac6cf8b510e8e1594514953f2f2a592e1db8301156206cc55f8a0b13262a3458d80f310a6216442a8b9f0ff621cc7de811328260fbc93e90d7808a0df486b553f94d6295cb8f8a7c8623367c188953f06860d14b2597511b3e0c44a9f8343068a1444b96972b2e9b5d3450b572bae565902b96d72d14e954fe5a887472a7e1594aca89470f72298465a8a1eaa7f2d443a385651b3e54fcb25ca632c7254ac510553faa7e2d446cf964b142e3684ba6ca5d14ce46a44d789e712de5d32bbac2b310ad5d3607981b30bc659048dd91f31282106418283031d1e3404b9781130f7e0ba4022564b8602367cbcf9640ac8b178c41d563b996a286aa9fcd9f14b629e450c83810cee1d44a95c9470f7232d2188cd9f062254fca95557fa42a3862a95ca63155a2a7c527952b13920d1c51c553faa7e55fc5518a61149a0e0417d8ba1143e0d1cb25557faa7e178cabf83472c765d32abfc5e32afe294cb1dc67725c247caabfc3910ea625047508cdb142e0becbc8553f94b629cc5238a792c8a2b7c1a38947076e5dd450c431196a23684188552b94c629d45278a0d1441409690a8ade86232d441888a6314ea293c17d92ad189e2882188cd9f16a2409418887290bc65c4c9568c4f143d0c466cf8b51204a58c44a288d91282362463c8ea11d265e44a958a6714c229145f683110a4154ae1c082fb060e0c245298a4d12d626ac4f18a490e8e159428f8df316c2285420c81b31a02176c2d68ad6a04b296c5398a4714f2178c56f82fb2429367e81287910f0e2d4475d8559076a315ca87952b14d62ac454683010e56216c58d96331b3d54ae812879116762d443a186b718ae54ac1a18aab2a1e55844a0893b1b1220441808d95145d54ae8128c572a1e55849709214a04b4094a95953f0a225e1aa9fd57f14d629f456395d72c7654fcbd38a56ac770d0cb2f557faafe58eca9f834725c25dac85991af2f2d58ee1a183452c7554ae81287972a5538ae17d8e2aaf535bbc53957a7a0820d1c514563bac7620ac4a0894710aa1ee4245963314255e96aec8c852ac15e5e53f979714b15e8e7b38fef12995e8663f979f8bc64852172d04b064e0ca41d882e4af3b0a9c036579596a23682801d0031ecd5d9eab09619ac3224ea825c0b302ca038a812d02516a22ac4b5f89411d425e1c53a904b2ece424cbc6c55d13c9412ebc68747068a412abc6c55d209540962889024af0b2c8c193575996ca14ea812c6f92f1a5e54bc290252eb15e3637c978d2f2a5e14bce8345068e01dabcecb510e8d5e36bca978d2f095e6e5158a0d14b15e66524964f14ad5e5e9568a2aaf2b5e2452d4d37958e575c69b5793962e28a2bc8d2152c61412e5318ab11566587c510904b2d7d5e3e97092ad14895e36bc397590aca4092bacd759158d40968128a8d2a2e5e2e8178a28a04b0f348b8882b0b56251c8128a1aaf1329f453f964f14dd5e164b789e72f0a2972bc3ca6315622acca899170af0b29b45358a612f074ebc640575995525cac415564f8b5645c2844c4c9211154ae5a88742a11313043934b518a160a16b2782852eb22d4432690890f1a101487487871ade1d8428b869317be18146d481672a5542261428b510c9a5d64b27878d21d2180c58082a721125cdabbfca5d14de410450d4b51850a197c5a857758f7244e2b94cb652efe187a5a8d64f050a5d64b94878d2e6e1e1c6b782d907b606645a897558f1a35bc3b086630b112d46142964f2eb21e34bba97291ade1444bbd878705b20f6c0bc973725c20ed435b858f16023ccc140837925de2d4451791d12ea92d46977977b25c22d44a9bd5372f033064b284b519fee259c4d389df146228dc51991df2e42433c066978103ca3b9c5a88dceaf03178c5b28c392eff393c47885a9173e436abbec1eb28fd5dee51e8a67155a2a8c5298bc92af95de639f847aaeef34e45165531aa6229e2bbad64f050a5d643c697572ee75014b9b57718b1a2c048f882a90ec55d6614286532eb15dbe874840523e15d66142865f2eb15db61bd8b46aed729e4a199530aeb30a14bac86592b4e558cbb4c077145e5d9cb219748a16729845268aa914e642cc50f576780ee298a7eac5e31fa95d66142865f2ece0a14b2797572eb2298c53a8ab3153e28e418083cd0a222acc4fd89c313062a14a899549129e254c750882918f220ec46c8fbd179a352c2f285e701f234043df82e920f2010c5b98244aecf0a14b279757155a197cbac5765abbe4042bb1c2a906495d6e4a78e9316955d66142964f2eae1444bac975b14da5d865309643145d5d6ebae902d2eb6590cb2dc2e9132e275cb2d963306fa0dfc42b88551cb60acc43994751d615d7e35c85ab23895d765218a370d722b842f19002aeb75d6c816caa92a2a40b2badc5e30cf619e410c96331fee0edc429885710b221541bf8c0b164e23644398bdd1866588c6888d952d4a2bdc26f828eaeb3299c55185e32d6d5d5e3c994df160251628b5d16b0ec95d56174947eac9f0a1432982850cbe) (ReplayFast.packedGroup 6 0x42cc9708e412cce55244a7895510761ee42f19532afb354c453357cd96a20394ac697cd2fba31ccbec57dd8d26418c30657d9adc228ac9d28ac114fe2a3c86bcaa90366283c4cb8a6d23ba345c079885310b221545cf87fb10e63ef4089927d07de518c86b57cdadc22d44ab189e52f8d410e1de8ae120864472ac6cb512f9a31cc53297cd2dc24e9455d958d2af22b844a788552f5a4b527f0c85525c2291caf28d1519d203a47f057cd8a225f324b6c43312d95f3653296e12f9a4e94b338abb2a92253c4aa8c790f725f6cbee8a1b2efe5f64a31837914665f86101951aafbb5b849d29667157655244a78c792fba288a79ec75b1e7a47c2befca152fbb03cc5e657db95122894a888d4aafb3451c50d57d794de345c50c57d5951e29b4515830123ca345abe9c4bd0d5d5f46102860caf9f13ac24057cda74a5b84288872d15762994abc97cd150e2b844a988d9129e362463c85ab179a4a147d3853b179613f46a58dab9442287c6d58e90af9b2894a88935315c15f1e53f977314d954c61de9530aee728acb8f8a58ab1b55e4a8792e12b195d56b9a894eae735ce452c502da05a28da9d2c0e516a24e94239c793243e1e4c9dd868d0ec62c04bab82a30e3e1b4c39382a70e861d041a4847304b65c8c11957378f2643a434e876116020a9c1518b032e53119439353a581ca1e4c5a8921f27495c86a8792e12e4225bc4f38a63135e297453685ab07863c82b90cf0900ed4e96072879318060394bab92e12dc23904b3397572749390652e8a6d1c82285ab70c0e50f1a5f1cbb980e516a21e343a097c70ab235bc3c382d9076a1adc39697370dca0f6c0bc81992eaa16342c78b010a0e3ccc571828106f2325c2b292e12a625c84bbf8a5b2dc22912b90d2e12a625dfcbe596e11a662852b70c01f161e477c8678a2113b6268c50f80cd0bc65c84b9496e11dcd5dfebbf8a48af9729bc5238a19227230049ea573781ca1e34b9b97c781ca5d5c4cf8d3b16a21e343a08787076a4b842b297c7274b29dc528837b274a2a1abe4c4050d3a325abe3ca5b14ba5f165228da5142d5f0e3ff81329def3bdc53740e58a220392245c82b003a122abe0ca2b23ba290cb9290e6ae5b29f4b968a56af7f0ba449f57bd94fe29645638a6d141a28aabdcd2ad14495ed625e860aa65307f499449dd928224ec7508b050a3e10cc4ee57b1898a182a9d2ca23161f032c5874e378aca4e9261ec2191c6e36525ddc60d03b6373a13fc3470e9503960728a6b15622a3413f8ac72a2e575c7b3894f10aa31e429d84390876282c4e98993060238d2188c3b7036603cc68b885910aa1fec439811328c60fcc0208a4105ba2eea13fc0e5062230f413f8b51151a29f453597b51a663ff6a7b8a289a6706cc0798d1710a621645cf87fb10fa147c089853f08260104699427f96761b7436d827f1a8930f60728a7d151a274c4c98a6b062217bc52b82fb187a2b1ca8b8ffc987b2d440728a7d14ae30f4b96874714d62a341db8da50aca28a2b95d2bf15ad30f662b8ab881cb0c445a880e514c629d461e96bf0826251c3dc972b155a5ec47098ac914715ec653197b9149d5cae072972b2f0d586641589412c323a8434592e8abff57fc4f48670af570becb188fa9128216a4a425767868e1d0a072c31116a20394bd597b12ece29b4bddca5d2f6f16ac9c5552baa5620aabb3cb5106220394bd597b12ece1e5c3a1834323b20f349c49548aecf5d9c345860b0c1a108c0fe8519271224546408920af6331ccbd38a5aaf57039475b80772f561e5c7848961275258c44a089471d421ee466d91a69d6f29745368eb72c615eae072831116a201dcb4f89e58aca2792b4fc9612d3e1a2cbdb569fac3258c29d4ca1b2c9e28aa4b0ca6f14fe291c50c83bd227640c461840e586225eac0728961275253de1a28318a7532d4418897b514ba296c50b80f30a32145c46581fd25ca183c1a1931d082628bcbd8851f04321cf4455878715ce4ea24b0c0e5148a0e4452e8a5b135e5eac53389e712de0c445a897b525c24ab48678a17018a0c642b283472f6228bc02082e90432090c49f8825076a0efc1e08b4f18ea1e2cb81969e90cb1ea42f040e5af560c445a894f72f5e21944b097b52f624c74072834723865ee65aa94b92c8d5ed6660850709d2443abd8c4810906479c279910faa721e2a432c3112f565ebca7b8b510aca1cf407285190a2e4b94a1a80850106006c04083811fee443a072c3b707025ec4072851910ca4b841d6835d06be098c09397b50f16151437397b925ee410483957b9a5c221941c0835f024e04145a881a3037605bc2c486632f6f182c2099646af6b1df4339866d0afa47fcbd9c177032606e2bd8d2e10ea625044a388490f72469c6698a2290cb21944a39630af5f56b4bd397ad868e0c62bd3c3b72f4d53debd5831116a21d0c3c387831c365cdc1da82d92f4e0f6cbd683430462146428b808103fa53dc30657ad8692146428b80811d7307dc306860f1d473ae42098ea2af570c445a88b3b1d761e4436e86db0aca1e1c1da97ab14b62974a058a1704fe369452257ab8f221e1c1da831116a21d0c59d86dd07b65e9cbd5827f8f222d4459d86dd18ae353411885190a2e02040fe8b4504fe0762bd5c3810692146428b808103ee1834307867508263a8c3aa57a794de)) (q (ReplayFast.packedGroup 6 0x19d44c68a3aaff30dec17d8cd31342284abfbc79106f6514c9dd868d0d9e2c04177871e9b970bec5148d4506f6428436e8dcaafeb42c453e97f52fed5cde3c9864d2e6e1d02bfbc30b00ee196c2398a76afeb5fbcbe557678f26196cbb357ef8cb2159475d57cb86160edcbe550b186165fbca8f8a5d14ca3adc4eeca5b0b3e4be41c897f5162e285c32985650616171470d83190ef60d1c79d850713ba1d4433a90b0afeb279c4d791a914c21d4c4a08e931d425fce5858384afe3130c28357ef8616547c52e8a5b1d6e211e2cf8b17142e0e442e285c70f22502c36e878505960be442397ed9c362982423c6591e121c7c5178675108d5fae8b88a8eafd310e43db57e7a7d2186c29f57d9afb21e9215dc803106a445415d57e587122504750805716163ffc28f57e399c22bccbecc0c506295f367de97591b9a2bdabacc67b03da2d2a0bdc0e514d20c2c0bd520580464812b5dc0372d7550960109424ae6319dcb9855498ed65522b0bc68b2c2d513e00a944e961f0be458757498d36572ab86c68d1a4959ae37c966a884f142c21349258dbe24949128c2d0f06172c04782d10ce653e425e807f280618daa74c33901f603e4a7453dfa60a4f7a902c30124093d96b528f64ad773e9cb5d531380424c4a928cbd124a142ae04990aaa4af4c1492b4af192e62bc27eec0371fb93b269828ec8a55700e4955544fa89e053a1acc43b06b1249e9828926a8bb09e4a2e543d80d650f210ec5eb043948860099220adc3163c9874ef180d63bc2a07c011281d345617c8d14a06f109c81b50278dce409ab35c6152cd552ce29b87d8a86f1324a1b5401811650023c0c78129654c560c79314a5b3102496c405b8556016aabfcaf719c22b5c10e8af2aa3f0becabf5449a116107aa1fc28b052633e42eb870aa5d31cbc4958c0f19ca076c49a87b91e4a24c45938c0b05f60dec88680cd018a26dc4f789771c3210dc541892d150d390627e85d8886f51241c281e50cf242dc67086bb086e2bca6c2c093012a0fd2496c6930c1905ee496817b01ca2d442b4898f139e281c5578a7b1516295417d837b1c8242e46c285e30bd217ac55286930c1a182c0ed8413062621144268c0f10ba31d45d588710a463c9406287a7100a04ccb86956ea173033486750ab8356175cbac4ef58b5a49ca10ec6bd043a18826c2c37b05f629ec2b488630d26183430581db08260c4c6c2884c90c72af41bd82fb14f62a2c5578a07139e263c5528863018a0c544258845109a303c58e8b2718ea2eac4388b610a463c9477a8b4b0cf6386485c4ef583da17dc15990b890c70dec431884b108a21346078b1d164e31d45d58871070a2d847de8f250cf633843e88e198d7a002c310486386f60bec18a88b303da079485588090cf2218a404c37b19c22bdc6668af3087220244398f25091e23dc311861f0016201e35d8ad6891f21f4403853b0b52123a404c43918f236244048b61091d05ee0728ef501ca15a40bd8c651c32399452b4e198ad20bec1bd8733220224ac49489351562264c4e98a0b151a303c42f8c750f720c5484c8f25018a0bec56885e90bd61e9c40281332e1a4472632d51f14f905ee4c789cf155e29ec52a8ac32bb60bec70c894112762514b238ea11076217446c83fd161614842f185eb0f561e9c00380cd10722014446841f00ae12bc15d85e102f604ca496c0e516a21be463296e1133e1a34496896f13ce298c5348a5b14ba291453687330b5624ac494893318162e7c6078b9318ea23645e6853b20f210ec74092e905fa0bfc61883c716c94ba64d789e712de1d3407b92e914c103deba49449000203dc85b4e81878a1b143bb492d81ca3194b70899f0d1a2d442b497c91d0229244968a589d031ccc4958bfd181e33940ed943f1d022acc2f1860d15515f264c789cf155e2a2c52a8ac52c360bec1bd83bd1ece253c4a6895318f220ec42f88d9179a17a42f5956f20f244548798feaadc3299463296e114a15da617583f0adc339043998929172657645a882fb15a22aeca87958d8f1e5f22720c0e5156d31960728ef51c820394632958cacef1a2cb3b4c6598ca29545678a5698cb1be45a882fb06f65b84399910112562ac44c989d31416302c5cf8c0f19ca0c5484b81db018a5d246328aa6ae933ef4a24905f07095b8617d8b51155e2b0c70c96471282104c41d85e3226e2a92ac6ca7b274b29f46ec8a469c8303947208ef594d229ac6ec8a449c8303945288ab722022ae26d6d7a714f903962888b511c8231cc5a880e52b1a3904bee97cd2dc24e943968dad2cce298c52e8a170d7216ac77a8db4accf599cb8c95492a26253c63c952eae331ae4570894f2e925c6454157498d722b844a988d9129e31e46c488550d7216ac5e68fa70a762f2c21d8d171b5536b6533898b13962ab453c8a89144a544455185e303663d9c4a789531d4231e441d88d91f7a14ec18383090bbe36b421c8d0126bd3906be696e101ca56349d28b511c821a4c305860d0856076c80f94c113ca1594ba489570cda19c435b84ef23ce1204020807714ba28bc2d582e91b6a2e4c4128244a9835f64bf1976912c243bc35c83bd29815f8e52d8a5d142e29142d58ca8aed31a4c30681db15c2599c4a7977f109231e467297de9c835f34b7093a516a239044f297692b4d3906be696e1274a) (q (ReplayFast.packedGroup 6 0x56d4528478190c603943c88d4d0b3e5fbc32c8781151a2904514920b2c651e062e285c70f221dac2cf87811116561c0078011076e22fc017886d1d6e52823c0c78107b60b2c48d86750e3d3ade1808f2092373f5c3a7486394ae4b84bc842bb81ca167c0bd8a47057629fc7b3894f2f125d5c4318a7310aa53dcbeb486394fe0ef453c859f27a617bcb3395312cc90aee15d8a7d0f1a501453b42bb857615debd395ad0aca2fda15dd7ef2f4d05ee15d8aaf0aee2adc2f18aa514d20bec53d8a8b139e281c4c7817b0b3e0c2c2b497c906f617142e388e90dce0abc43186932bc657dc58094a52e1a246c55e80a1076e3fdc75b886f108a4ae43ce8dce90c729a48948ac28aef0aec5458a69155e281c4c7817b0b3e0c2c2b497c906f6547c2e285c711d22b0c1578863156e1b9c34995e32bee529448d80a1076e3adc4228dcf03b624b42bb86109d6f2b9c63a92bf25ea14ec10f8b6490c70aec53d8a6902f615a418597c92a3e2b0c75b859f25f2218a75bc8e90dba1e3c55b8d37ab6a481a4eed055155109fe32d827e90135b244a746ef929e4b8441d42bb82f6167c2b488090e520aec4e18a7513062a1453186ef06f62774559961f1ece4be44a7894d18f2217c5e6853b06be0d7420090f3222a073c7f549dd94ea17142e3878d28a6230c55689dd153e2c1c55549dd94c65c7c510830b0bde23943738785076a4d82377c2bb150a29d42cf8ab114c6260c63f89411f5244a47508c791f9a14ea239cd7527a90aee15d85e30b3e0c2c2398a5d14da2984377970714cd1bbeb9b8eb714d511ce15d85d10bc6167c18584731ec601dc37797eb15062a1c546865512c31a4c496884793d219b2377c2bb061611cc03b86ef0bc6211ca98830b00ee5dcc859865529824812423c30b00ee1bbc2f1859f2a6244a47fc44738576178c18588472e6e543cad3865b08e5211e18586ef00ee196ca98830b21665a7c69b46ef94b601dca9889608577171c2e285e323621bbc15d878d108e29845328b072815211e423878d0bc653ec1bd89dd1db62c1cb2a8ab493bb1e342f18aa31fee3c2451b48478f1a211c2f189dd160e4816b8f8a22960f1a4c37394f90f092776b8f8a1e908f5c7c97b42bb8dde46c42e385c50b3e0aec52e8a6513ba29aa15dc5eb0bd21ca42b4884712ee26dc0da837b128224ec4a3884910aa21743dc8dcf1a2a33a41db92b703625f6415d4847908e178c9028b07154d48162f19129861658c4b238fa9128200947508c791fba14ea423c7292a6e3fe415785eb0bd2178c39497b9141a44a47d489a312c606ac0d897e50f511bbe8d885c70b8a167ca2986ef14d6211c52e46ef8f22178c39486ef2b56222c70d8aa715060c2c1c083b50bd617a42f187292a1e26fc4bf89f729f25eac33a92f92c8e27145aa84af240956ae3c894fb801e004c0088e1b11b5514e3c897372a1e1b3c9dd868d2b561e12377d53728a61bbc54654538702514c6e594fa8ddf1bbc5145537a5ee4ab46a251b18b8e17142f18a5b14ee29cc4c686e7236229f43c69720a3632634bd78dcb9b96222a404c17b1012298c2cf91b12f462aca8d8ca850b8e17144618a6314ea547c55891b10f1a2ab4a9b8aab0dce5c8634987852b561d82a9bca632e3e2884a8f8ab10f1a0c2c1db93619e1254da8d8ca7511160ed46d297ef144142c666d8a2a9fc3352c515498d801e004c9b0488b8f2246c2404c17b0b3e42c44c6880914ba299c4458fe114da5c1e35c89e712de0be41e18db5129e215463c92bf066e0ce429d8221043e57d27f0ca6b0b3e1e3452e97ed13ce25bc4d787de9117296c2cf97d5142d20260bd898d1fc20c2c4048077111654c62b280470cbe3e3c2ea819f032a3be2445c30b2ee654c435c9706901305ec4c68fe12162167c2e285c7111620245448a8d06f61e347fb8f09146520262b4972110115cb63499282ae432c1ca86c78d1c352c1e185972d063120261bd830b2e421e34be58f0925f20dec17d83b71fee477c4ef8967134e547451b82af2a1a2c1cbfa837b05f60c54189909f03ca07b440457f58cf23ef45d38384af970c2c784977aae435cb4ac885651da9222e0bd90b10b8e17144c68fe10b3e3fe43c6888b21d210141bc888b0f1a5c82b95c70920921ea2b90c65328a61a4c64b488b8f1a0c2cb90977f29420ed44458784ae430decad182fb003e1bbcb908a1e8ddf0dec377572193b6268c97b83b7055e5434727853b0d7622e44608c0b173e216cbe6972aaa1b0bec21d843929d2214c42a8c0b173e21ccbe6950c9ff35c7c5144fe18b3e0c2c53c8ff914fe0ef47b38961129e25543dc8fe09ff342c47fc8a7c9db70d1c76d4ff9af961e347fc53618022247a803cdcf062a07948034ff99e123fe4518498d82f642c42cf830b131a29745358a5b0f265c84bfa9361142d5fd652d97d5962e2972b90ca6b0b8a171ca059207076a3694bf78a16a6c35cdc32c84732e41372e34594f8931b05ec858859f0616263403b8dcb2ece5e8c5634dcb85f65f547e88c7c931b05ecbfa90b10b8a171c3c8898d0c9a5cdc75d85651b9526360bd90b12fea5fbc3c885c70b8a167c6e582fb06f62634a508a1b240e0ed4850498d85f61e4432c801f2fee263458b8a1e931b1be4bfc8845109a31d45d588d90a763e9c21d898d1f7a4d824c6c7612776) (ReplayFast.packedGroup 6 0x441455351d790aa31e495f92f5067257f429d51059562178c8828ac68e471c8c54291d715051c8e90287a323d61c8ca8a8ca918fe287c4a089451d4231e446c851f0a76176420986590aca5e52391c6f918fe250449d8ea1237e2e4c2de8b0b18620f14391520b8ee61dbc1da86b71f11481e2d58c7f128224ec4a28ea118f246fc5c988d917a22c2c74085d92156176a902c7a31ff947ae5598aa923af178c89451b194fe433c50789d71d4221248f5916ba13e0c4a894cc7f1f3f5b244a047a38e5a0394a3387912d263e7c2e39073131a0be4bf795368e4716ac63f8941128a3a8463c88d91f7a147c5e891771f4e1e8c3915105951a2ac44c989d31416545c1e182f91e41435e6a2800f1186263400980112942236c43688bf2f0540b624f827901013ff65378a7d14fe3fe66fe8c809f3f1e44a33878718ae3e467f883d92aa53daeb768a829e0b03ecafa4dcbaf5229fa431cb9f270d0a1618094e882f7080c994823281cb03940bd8a55155e2a2c43185e3154a2adc1428b078d26418cb3e97dc850b2abc2f18aa514d229ec5618b071056167c4a082851d42215428f95ef08262b2451f423384c209741648232983706cc68b8d0d222d246e2bc8b010eb23e42431c0e502f6295453d8a8b14d20c0441e872b1756216caf78d17147e289c1a08b23065207d4b4346ef8f1e537c580916b1a4915de9c48f66862308640798f0485773a8429040e581ca167c0bd856905760c444e18a75130627ec5428a63149e15dc55686ef15663d9c4a7894d12a6255442a8c7910be23643dc8bcd0a764bcc83c840101f21d2c54f8ff91472514491b87a506fa1f223a5c5e724961e94670880306fa4412377ca4f0b3e17142e388c3055e1bbc4fd89c315625afc4a089451d4231e446c85210a7a41e477a85d90bb6028c27e81b31f3d15de5428a7514c603942cf86f92eae2ac4bc3882b0f2225044a289471a9a3a8463c88d90f7228e41db85210a7617649c0927f09a25092188c2bb02f6178c1888a5d148a2984072859f0e950c4615d85e301ca167c0bd83110aee218c48d8c1b0ca65f7455d8f6b129e3fe4b9a4c1b94e62a0c5518c1b2059246e072859f2f12435c1db8729160e264c50589d3158e372c836486381ca296443180772e2629443299531298115de18880e50b3e17142e3891b0aee1bbe3c694052ede543a2bbc0e50b8e17142f1859f0aee2a245418a8d036a0e044a38ff70f7228cc65a83431e32159450d45778dde15dc5838feb1ff92c1e2f585e90bc60e043a98941128a3a8463c88d90a3e2f4429091770a7a1764051927f1ffd15de2bb8a7c8ddf178c5398aa713ee25fc37782af2b11246e4b589e31492291cb898a5120e60abc3778a570f1a2c1a377c5eb07021d4c4a089451d4231e446c85210a7a14ec77a80a316c90c46072859f06221bbcbab97891236435ebf58a8c9237178c48d8729076e1934b0c89931416274c5638f671b970d64626d485129d246e553917115511bbe43197372e250c46072859f0b8a171ca2983110f223534377891b150e372ca50491b8f221934645891b1b962e167f58a2292373fac97b46ef8bc61ca4a878aa7146e559c367963317d2214a188d71314a2372c83942bb81ca167c0bd82bb14c60c448018ab2862329d453180e50b3e2a145278eb715621e34a028aaa857705ec15d8a4514ba279c4b780e50b3e0c4453386ef14da1ae41e18777129e31e46c48bcd0a7610ec21c878196561882377c31114ce2974072859f0b8a171ca0582af0dde28bc3c0874b14c11e063c0878d280a29923c0ca5d13ce25bc4d78a6b2e623a4c7508c7917da2e1429e853b03be028cacb46ef94ba1bbc3a5cd5b29ee285a377ca5b14c239cc5fb878d0aca5d34535431194ba296c4f3896f01ca167c37c975714d6356c50b97ef14da31f49d78a610c9a5eea15dc17b05761e0418880e50b3e1bbc5248a8f151231f44a788552c6628cc7fc95312ccd1bbe626817b01ca0aec18886ef0e96167c48d86532fba2aecbaa8c7c923731340bd80e505761e0418886ef0e963d8c2e8859f205a246cbae90d7236219d489451b1aebe596a894d5bd21bd435e55d966b1b6131360bd80e505761e0418886ef189a3fe61a180e50ba2194c10193290466096496b8324989b05ec07282bb0f020c442cf891b183754c4b8c90d71455246e8018ac08ddf167c377474b8f020c44072859f0f2e218c48d83452a6215948ec874b0ca6306cb2f43118f0203942cf85c50b8e0c443c68c4d149250145434c4d9ff250147398bf9189941567f58a1e989b2ad47f589db1346284c97b82af18993fe64f189ab14a641cc1578c4d145a3fac7848a149fd7352c6ba8d16862303942e385c50f02167c1884fd7973e2f546b297849d6f20ac4a089451d4231e441d88d917a2147c290917723d20c2418390790bb62bcc0d987e3019d0c4675b8a8d1416274c52b8d45157e0abc626831114813136174963310ae216442a87b5164e21f44398b61127233cc6264311951a2afc32f8bf70aca28a4188964b154d3f368eb8a329f5306cc87d4eb78602204449d882a8f0303942cf87811d6e5d5c377ca590dde5b4275bc8630b3e246c1a28c4f8cb2313a48dc91b151a5e2c563491ba7525fac180922890c75e6452c478181ca17142e387910f025d5c839888b0dba))))) (q (q (q (ReplayFast.packedGroup 6 0x20646c488491b9e3b9c0f84135948e29e409a8a7f00ca29e4b9b8a7d072219344248a770e471a2c5dd4135a8ce1e44b498f85250e2632078c72326d203c44f189ab12d6293c5248a4d2e26294c52c90ef0b56393c09a88d520f2375209ac439087625ac4f1813481e31c8c9b480f115522a7ca8a97410f12253c6da4789950627dc4bf95a7153d06be0d785da826b31e46c48135179903c639180f115122a149b48a8f0d72554c3c48db1146526669f887f68f132a3c3c4894f137216bc11a891111aa21cc5448a850d7226dc4f789e503620e3c2f093611436266495349e5951e16bc2d88a89150a1ae484289b713de25dc97387090e0a175c33d87a9078a0fca4dcca89150a380c54747f78a3224823c4ca89150a2a3c35c89b713de25dc749882910923624bac8789146607ac1748d1922a62e0c122841913722bdc67087bf15e6010c17f8d9a8f13197c4f294c1143503c6aa993692b5603c43fb8a39156616ac97c89fb1386260c3c4894f18fa2aca3c4c2e903d63a4c7508829109231e468c9251048a14ec06280cb00861ef43df924b0f120fe42fe47f7956616ac9b08385962e28820aec3c32a9103c6ad585e32aa64da41c2872d01ca36ec3fb8c4301e216ac35c92f902ba36ae46a8fa71ba9310e5e88ba718850576749882918860574489d17913bd057642a85e30b561ae4a9b8e4e81e3178c6dd8997141e290c174891310e623544888dab01e216a42d6815d0d7a2b5c74486790cf61bec47fc8ff15ed3a2617485e31b723ac447188eb0bae20445d583f519b30c3c290415d85d2473c38486750bae0fd41f98379076a1d9c770815d160103c6174891311aa07ac2f18dbb25f203c435e86bb19b236e468c97590df62bdcaf985de99b3238c4768c75105e14ec30e823c81e34be41748913122207ac2f18dbb239e42143848e4f0cf613f421c8af719c21efc66c8827117223c493382450a7a2b5c078804299b3220c8db8cd8922707ac2f18dbb1d263a8441488491a324944be6824501963d3a3fbc5e32aa656ac6dd93690e5a244c43988d512224d843fb85ab0d724be47d38dd517962c544b147f7846a178c6dd8997141e28ac06581b32b5a16a42d68e890d7a2b5c3e887bd008a04543fb8c0b173e5f32744c5a90366178c6dd9085254e19ec954838f1d114aa60d980cb15ee1efc02292a902294a9e38282e1254d56b658b8a2a9b5724442f18dbb2cd645f455d85ab25f2261c6ea49139d2631e462193612b5a16ac5e686b918f2178c6c48b610c3e36ac7d3891322f936ae6c494c11b5556b6a608a2aab57554c9b487232b5628f45608aad2b5a253ca199548ab5b07ac2f18a0313163a4c42a8d890bfa5b0420c9530ab571c8c9b49511155a2b04ad588d50e464da4a8893611aae2892ad5ca031316569e42a8c792b0f14eca9bc43b2a6d554e391936914de29d4539955314fd473e8e78db8aaa729e435c85ab0bc627ac4b98db5129e21546c48c3b2d8254de21c953185f20f0ca745369870a1cb4072878d1ef2330c55083850e5a03943c68f7919864da4528409f83663bd43d480c9013e1482891c0f31d263a3c63c8d890bf2445c6a592791d2210640609122a6d30e1439680e50f1a3de466186750e464da454352a78366032c95385db0fee347408a818b293953067508cdaa6d329dca8794c110e623544888ab526d22aaaa7dc3b528714da63c693692a6236ec77a94fb071a0e3ca9b87a905f25dd49385537804a505c4b355319d6228eaa7dcdc905d228ea9b4c78d26d1537e17087049b7700dc01980351b754da678494df115622c45a78b1d0566588c6219759144606cc9b485e0a9bf336c51154c1aa1e3a4c7508c79155637343c68db90bf245dc2fd8cdb16162bb44ef8f0913b54da60d98ef50bb61ea42cf838f26d21e1a7bccf790ec10e16391872d01ca0e145278a4d14ae294c8d78a5914a24a2c9148c63a8a641ca1c2c723070a318c5468ab114fa264c4e98a0b2e862a9c55f8ac72a2e178c97c8e4f1baa10ec21c8c791b1204d402f4c8598fe321469043858e5a03941c28ab9294b48a49458d4528a70f6490243858e5a03941c28aa1275348a4964d17f240a5624945d28b02924b22902c1472a964e1a8bfc3d71fe20f64009974a870b1c8c8bf872d01ca0e144e189fb155a0e4433b875712823a84424851f23d614821c2d2050cee0e149e153878a2e56121c2c6771d2636e47508cdb070a28cc50d93618aca351a1c2cc791d423a4c6e68b0b22ee0e12902c391240a25043ab8ab50cea48a49b09387244249a63739268a70f051c28c954b0a2e006a9b0c3d707b24882902c39113963a84424851f240a14828bfca7322fe29e2945c6e704ee409c24f8672a2ff45fc53a5229893a1b94903cb432aa93e161eb8f84a2ff178c8aacf9f15bd37562f18e4f08762354488894f25e63a0494587d122aa3382631c7971baa57ac6318a9f2a2a5d046f38c7e98c745fc5429513155a2c5c63f8677144225047848c62a2ff481cb764dd5956629fc4eb8a0f15522b041c886770eae25047498ea11baa45fc5f64385872219dc76c8385128e1ee46c25205940647ae84f8dcea20b46acb9d47238e5a039439181458f26051498747a3893a1b4428b8b4301091c8e3d186f90e46278c4b58a4f1492291c5268a572f062962391c7a30e46) (ReplayFast.packedGroup 6 0x45dc95f851f05f20e4486780c5004242e43ea8889192a167c3c583b525ea087c86d867f27ca007456e4c95a3d2107c259925097c31adc5f08abf28ce1e4459d96930b8e35125f0c9d31416264c52b86b70d7a1aec17c8be110aa31e495f94851076185cb8180f90a7d2f8652b8ab91b4a28a494589d31416264c43988d512225eb452082e9192a167c3c583b507b20fcc6a285d71d662f8264acef525f2176464a9065871a1ea26d2c0f31b4a427458a4c6380521cb407280f101da2e8463190652402296456083910c9a31fc4a08ea11092147ca5c8dcea40316ac7fc90ef0c9a4e2a832c72d01ca03c40768ba10d6e5d0c55c868b2cee59e4335866d1a8a40b628c902c98c71be435e86bb0d725d0c52c839118c63a84424851f0826373c0ed906498c70e4450789d7132e23544a08ef515ba2b5c17c867f0cfa42e457b4ba1ae6e2eec6318ac1174255e2631cbbb2e6e59ac5d0c6931776194c496860b0856583409ad4652b2504468ed827c81db1cb4072811101da04d44888ba1145a309c69c8a510cea4a2c5f08c6297431cb407280f102222eec07681350052250463f85ef1326290450589d30ca62e8455f87912fde37561a4874297430be448888731a720ba43848dd5174232526eac4ff071a0e3c3444c9589fa13fc1748cf305f242e41f683bf0fa237543d4454f9e161ea2088c135129e32540148135129e2504078854f02222b7433a86531745473e63f8ac6a1ab0e44800454f81da04d44a7802901e21cb4072854f129e348452182e913ae265c48888d510e634e438490d5145606cc78593c1013d435648882e90e1234e433a887319e6194c084860b082610aca3287671602435414085d71e160fd48d0c38f0f51435648882e90e1213fc8be821925f2147c45588b1169e2b9c3da92871dce4fa486a91749bab4124657917481db03b44b589ab005204d44a088d510e603c439680e51baa2eec61397ad14ae28540d985e11e16027c33f92009e170efc17083f29bab03b409a894f192b348452c4ba387221834305841303b6147c5d18dce8a9f5cdc560951128661dda076c72d01ca03c401481351282253cbd680ec82232b1ca8b8db481db08d42a78c95019606cc6ea88ab116a2d3c63a87fd109e4a1c8bb81111a3a045407680450f7a2bcc2f582fd0c4206fc6cd4dd599b632566908a2a8a9f17bc5dd854f117222f45cf8b2719b6268c6ea454f9776325445a87fd18fe153a64acbbb0caa3c2c47b87fb0a9e147c56e841319293c2e5dd91770bde336c6ead28717a2152451489b90a3e3b9c5858ffe826b03c409a8f0b1baa296437c8d8910aa4684516965904321ca493251a198f216ac329853b08662f3407497df068e011c2b28ef9234212047e7842b0112141a6eac029026a3c2c07891cf1ba94a1e21c955ea2eb1ef4670804303ce09126eacc7922ee3a845e88d890a3e2c2c6ea9175009e13fc8459287122e290c953c8d92509473e07880291e165eb474794891d422f4463c88551456276c2d595869e1704d401480f1239e3a8428f8413254e28b41748a2d1052194c10c8f0b04794a9e6c48ea10a3e375429097ad046a25ac4d58a15036603046c48e8f1dce03cc579949b0225473e39680e501e22eec01491cf1416264c42a92a714824a1c10c80f927d14a9e74797ad0a9d473e09a80f100523a845858c7922ee147c5e88d89137237548bac5ef1dce3ffa6eac43907fa187a2a4ca2528ce1e44b4987dd25ed04d601480f1026a37545298a590c9a5cdc2a48a569bab00a409a8c7910aa3a840788bd11baa473c63c885522e9375675083910a3e104c6ea81372b8e2b0209bc64d226d04d639680e5184e04dc01481351d422f447508b0b2fde280c51e92879b12454c42a8219257e189497a8f4f877e2d9209ac0f100523a8466d851f144a104c3268134826f03c409b8f4f14b216ac69089532f5a23648154f4f826e03c40148c7910aa3a845e88f4f239f5cdc5018ac12a22561a7a7cea117a231e442a8f4f22eb282c56395172b0d3d3e32a8ea10a3e104c6ea91370a922b026eacc7f12762e4c6908aba99ef31e4bed4137805203c439680e5026e309e52994670f225a4c83987dd8b8e1e261ec8786826f5eb409b454f9452032c84841378caa3a8466d851f144a104c09ad137144500a6078872d01ca29d45238135005225044a7854f0d7204dc53f454f9a4229fc52381379776473c53e40298e5a03940788135148e20a442a8c79026e1cb40728a750d7229fc5dd8f4f14fa1aec35e854f14620ba453a8029021228c44d989eb2cca4afc8ba824280530e4401496068a9f29d435c8a7f2f5a1adc50c854f05f2427458d454f94320be47bf861d19ed04de078872d01ca29d409b8a7f10aa291c2a796650f65153e078872d01ca29d409b8a7f26c216ac6138a18826f04d452383510ad22eec53e8f4f0f1216b42d48849136627ac4b9813714325eb46ea41378a9e0e440d991a31b660b849738ad71e56031c4008947026e1f726d9c7051b660fd2928c4ff0bb2376c56e478997763d3c53e87891bab00b45184789977629f41c88dd50f1206c42ed88d317aa473e56e8f4f8cea29dc9458be11d133e14902898c9bab0b9c33f8ed297771e344f2d0e9080a51923c4c3910f1226e633e854f89fe153c3814789846a27ac4b985ef0f9a)) (q (ReplayFast.packedGroup 6 0x1526a878aa10a922ae43a789411d263a8429080bd1c460ca22a4caa115722aec34086830b56261c4ff8fd7275e22e44698e812d7614ea04fc2f514ee027c17a84250e5a039401485490afe2aac55a8aa12a02543c64283451b7636ca642caa1157232141bc8325064e076c05e8bed174e1482642caa1157232143ab80bd12820ca4749937c9b772ae46218dbb144627fc51d8393072a356c47797310b5216b435e8e932d562b5a6e5c01d161936cea808ab9192b1d5c4a38c498f7226467d19376813f00a46248991013e5182624c2f514ed2646014834305ea1cb4072809f2a360c9c0ff90f52ce601a40a394e1209606dc77c409f8e5a039401482f5084a543c2a4857f2a020de45508ab515560d0c32f8bf70aca027c35b8ab914463e8c3ab8d5b128e167c3dc89910f15027e04f87571282250c7498d891cb62fb4748905b0e09027e6dd8c43141628a40d98db322460b8417388d5013e17823d1c3050f4915fe1d0878d0ec61d947538b012ee20a7c9b2859c8a930bd421280290f46152421282f52a1e1cb40728029074251846248c510afe19d45598ac1148659ac4774c49802a163c58081f90b3915fe212854900521cb407283a105ea2a8400a950f18a219d4753859d03b6075499883b5189215fa2a4c2f5084a00a42a487a3aa021e8c64a874f12762e4c6e547a38d461e8c6e5cc8115751e8e1a1894d1fae2ae22bfc5ab1b95152628c872d01ca00a41d082f5084a15243d181410b3a0824154857f18a1372eabc87768f4759cc1ba806b00ce5704b3445498e5a03941d083432a360c9c0ff967326c2412a17ac72d01ca00a417a86f912f21e8c62b859f1ab65fbc2a4497984f225e4a7286d10022051c1ba919726551e8e28c872d01ca00a417a9757084a1e8a4bcc6d304ee5392467c1b314551e8e37c85170f462454041808121ad0bd639680e505ea48a4467928b00223fc490248cf85ea00a439680e50a3210944bc92292752529428b928b270e520400d8039007a247c45f886d005e48842f18dcb119e5cc41748e932e6617ea6e5c3430cbe524a4bcc78d28090bd6212872d01ca00a44bc801504f22eec3cb82f503b2372c11882d505ae3b3a6e5c34317f235b2351cdcb14e90bd639680e5005210944bc8bbb04f2076c0fa81f90d460bd433a973b097a2d0c35b8f630b12051c9658ee106f232543a8894112763a4c5c98d2115662d2c5544c95acbe2b1a5ddc279002a0e84998946106ea0504571859d2b8a1a8a4bcc72d01ca00a43a485170a3225e23a4c3a11776320c19283450e912eee5dd8209055257147984bbb87420d0c0ff832716025bf43a4d04b17ca145caa78c94884b1cb40728029084a1d2432694670f225a4c5dd92070a2e347c87a806d094607f400895b30282171c2c44d1f8d3e3b425ddc7910c9a3aec09b86cf08ca585a3a4c72d01ca00a4212874917761464aab81fd0ca6309a642cd1f1571309e306860f098e59a403386b08e932eec9458c271d4a08c447086530e9123860fe96a88e931464752851700362474467891f05d20864a7b88e10b3e1d2411e81db0c1a3d6c8ff932b2b660504b4d474990c6209a212c72d01ca00a45dd8c850e9219349038425003207f45a280692b660e7c0a082f506e209cc1f080890946550a212d207084a43d2903c067040a2d1287ad32b00da0504b3944258d3e182c90384250d3e43d2470c5170a32356c4704425884a5b6a903c4252d1543d630584250a325edc48e4749990a1cb4072802917762aec3a485ab1ff331f44a78c791f051d263cb83450e91321639680e50052321432681370d1659e430681fd08561a1c28b8c95ab0a0f82642c0290e5a03945dd8c85192933561a28cd49d4b19541a1943499ab4cac9968327040a036c03647498ca61d2264ac5170a32247c48e89151902194c9c44c8583fa09e4b4286970d2a0bd25ddd76f07422eec4cc8c850eb2163cb409652990b0e846288bdf0d4e1aa40a082f517ca3cbc13983e10342022447349998d265a04076c61102961832014c72d01ca00a40768723950e4a2c078c0f107b248a4a5040f1a516151490294a081db00a45248a8501e22a3c0768a8d18fe0e444a0884913322a1c35c8a890c9a1c8a4ccca8d1d4a31fa076c02901e21cb40729737150e1a4c076959f0eba2c0413895cb2b8a04d62c0837281db1a4c419851713325192014c0f10e5a039401480ed149e04d45558c27a516309c1ec88c30dca318e24e8b432901309e945854517c3481446141358e5a03945598be1026a3fe455841358d6e5cdcabc86930cd619b424c827102692f865598be1190a2ac25f0cab32e6e2ab42d592f913f6270c4c18d2107860be44a7895312aa3a84424885518f223643dc92bf25ea0ce429d92f3257203e43e48be104361e941fc851e97c3260c4e18cd497430be495f8811062a1f542f485eb21e903b639680e501e203b45d086b70052318c3b58be1192a309c1c89251240e167c2d485ad1676280c4e58e0ca4a30adc16182c1127d481e17c920718f214ec30b883aa40f1dac35b88d51dea176427c9201138e272c3c89616a4033e9c2ec84d51c1b4c943644c958e5a039435b85ef192a29449458e0d0b8a4d9a706d28b0f160f648398da5893a481a64ac6bb0d7a1adc1c892a11d42215463c8c95012e024c7068d84992b) (q (ReplayFast.packedGroup 6 0x74c0eb85650c1e0dd4a808ab906f23252a2ecfd314853a5e014807f028e021c13c837525ae3a5caa1805b0ce13a5e1bc82790f2e00a43a0851120ae126499595c528ba0ebc35b95c7086618ac2b281d903b63a5aae3cb41284557163a187411c360d245a0822703ee118412d54458052191ca22559d8c8e00a2a22c0291e03145c28c803c80ff1a1c03f8b3d0c5d0ece0148647026a00a41d98f012a6e18bc03f8147288954de16c86f2a88b00a409a83b31e020ed4107822703ae0dd41bc83a1288a2b0452c97bf14853c06a0f972304f21d9c1ba814115c50ece28c86471e0104d62888135005219041d9808901161b5c13254bb990229ba7fed5171ffa2a321d9c1450a3200a432094bb197a348400886cd028e476c1b8837703aa0ecc034817511cd0ece1d994e5068a53d608281bb034553966278d6ca977146401486411e03145c01ec03d007e18ca4e0c40d007d10c6a808a872b3a2ae209ac5111382022c04481350052191c223826509d210c4aaa8019168232e4a114431938200a404580890c8e099427486e10d6e0f7c1078447026a146428b80851e022d041bc94230862131ca5d8c5115762ae41e193d0a9772aeca22ca51156a0f0cbdf8a3aa7fb0be45264ffd8a762d7c63e4cb19ffa291a4e0ccb10a321e5c01489c10c8e1d0c7a3844329ea348437995c92bd6571c0a0836f063a59ba7a3c6330c5a0b5c37949c18a3200a490285170c8e270401f8f890dc600424e0d4bb138132c6b368cb1026a00a428c82b50c8e145ca7a8d210de6571cae4836f07464cc41064d218c5e08ac0eb8f47288932c6b368cb099db1634a328b010b1e2b8c1388d20996300a43248519056a145ca7a8b41044e10cc31786b70de6021cae395c9059a33b41b781db19620de474bce9727fa0be452c8e4314914ff6b9c8e4314922e9450d53959506390c5544e9794de29fc721c5ab1c850da63a3846104bd0ad615a869909321d9c1b48588984f1a6c3b346878c6631dc31641358a2200a431d81350f2e14643a186870112022c1ef84471c3655541328b4103a61b8461383488d0f00a431d81350f2e1d0c28c8e1b1d2e0d2428b93fd0d0e4e5421594e4a7fb18ec61381fd29e94e56343842b0d2a3304aef4e97826a1e5c01485191c3618ec7398e9723563d649ca95370c1a182c0fb842329e94e5628c92051dc257149ca4e97805218ec9fe9619028e3a5c9ca53fd8a32481428b939527fa020a09ac0290c7604d4044808b07be111ca3584e92c8e508c215955528ca3c02b23c2272aa955de27784eb0c5904d6014863b2aee591c4cc8134ac8f18ecb1cd66d2c3205045ef860b2c721d9a09accc30d2624b4b23875d12ae04d433855779e7e591cb0c81471d2e55dab23c6931066182cb1cc42b28c958662c488e709725ed2b06c3d907ae0ed48398f851a8a5284b0692f69963197c1a38cb0ab5756ac5144cc7ad2e254472d9579198d585e5588ac714ae2904ba182f904322b52b06c391161d3a5e043808b2a9e07dc74b53fda7fa3e22afec3c305f257de10c86b915a90d9e995836700b612f42c44ef39de61dcaaf9c2f105320a8c1b755ebab8e0ddaae5c68b2cf1571e28c82732b8b145c04153959a8a52844c694b1272a4bdaadeca6114c629b453391af14d556d64228dce9ed73dac54255ad85f2334aad5ca21144a46bc50f55a78c1e0aa43054f4997263d22acfc2f925453c661a38f18ab27412c1955587958219dc5545375949e296452b93751499557e03480670d69555e4c389c713fe2be2aa9c97f137e27dc57c553789921ac2a72c4c90c1553066c68c7ca94b5afc558549baf8229b2a44cd572de14fc6535963314814ea63c98c02a70f196cbc6537dadbe0dd29b4c7270e3a0b341785367915214029b2c2f9255912fe240847f097e141a992c1b314254abeb2b8a66a55319a4539966527a54946b198a3697df0d145f751979aae288a8c4d6391561448e63e9637129943d632a834302f5435e7108f66a0b733d4523414b82965d927bcc7670996519279fc58f16022f7c79f40298a2200a27b1c2a7041937ae6f58c7c9eb70aac1d94e238ab237e632f87409987330c7bc4dbb868e157476a4d8f87862b52690c1352b952b566c787708fef462466d4749ab820dba391c6a3153e2ab4558867705eb2b54290409f95525d046904029813e1cb40728723013e2a1c04f8a8f150a29bc4db89ef12ee00a439680e505ea2a343a48a832dda178c4bc87f714662b4c6d891b90d861b14691894f129a2f549d38bbb0f91348e1e18f2718fa2b5cb508af7128e06c41ca8d228fef0f0c5428a830bc629bc4db89ef12ee08d415687f70e9e4e0c4a0893b0b6216bc5c987710d8a36ce5dd87d48bff076c2ff4bbb9d4220ec28f830506064aba3fbd1af0bc61a0434187f7129e25347508bd50ea64e9c1bc87c9256602f4292883b08322ffa3fbc3c30ee22fd47938c7d0d8a5a8456b8079128e2bdc42187b903620e54bb44749813e2a3c39680e500523a9451983c30e9225e428b87f68e932a1410c8a892a921ae44a788551b1210966fc833685eb5d5c4cc874913325d5c5dd409f85ea29dc04f82f50e5a039421294670f225a4c2a4c7dd2aa110962128029013e5d5c37c82f515562ae42a48345190a2aec4c389ff2f05321655495151ab6287a2bfc7911a99) (ReplayFast.packedGroup 6 0x17642ed974b09a214040be8ae4af6b10e457957af976606d26d6cdad14b55eae495892917aa31d429d81b4af532a2c524900f14655e7e5348e5f14b95c7e53d8a5b14e6291c8078a30abd73fac50949c986021eda2c2c5852bd62ad4b81850b0b0a1f7401485c10b3e2a1c5508a651392581c5c249c994ca29444e48a3b2e3e4d8451149c985d20bec1bd81eb139251fc55c83b50f1a4602650c85518f20cdc650853aae07142c53b55eb8a1600a437595ea8b0b2adc2e08a870b0a5e7c2f797030616142c157859f14ee1cbc4e389ff155624a44998c7511b214f429d9079087610e4397893311b224a463a8d4b01f603e456b87e5110e033c649974b083d5e8e397892918ea14f407c80fb1a9645dc29d8ad70faa1f9444980cf087e47a4649579f8b822a1c285859f2e061cbc49988d91f4e24a463a8931164e24ac5cf950f055e29dc5e8853b0a7a45dc55a8aab154241e45b08fbd2f3310e407d80f92afe2d9433d81e31a555c0e55b86eb0b82167c397892918ea2a1cac7c53b08663dd4aa751b1841e563a2c2cab714a2167c2e0872f126623647d3892918ea2b9c4958585055e261c4e38a87155614ec29e8fc50e52186c19b92bf01f25c0a2c2cab70b0a1bac28585c1236257ae9fb822b2a9d46c62cf872f126623647d38a7714a21cbc49a87b9125231d44958c0f173e0abc4c389c7150e2a84532970f1b9a14ec1bd82fb03ca07b47de8ce115ee3c948868ad7018a46c22c2c3d70b0946163b291850ec116162c295eaaf130be48865787810e022c03f8eeca5b7011c96d578387b21e2a229c4530e415dd6023825aaee7190c03049139226278abb8c67714a55da6520867714795d965518a1f2c062c32a38c65728e15d7e60d8a26aebb18f4ad351db87b2051c8ed575583521ea2ba6c4cb265550ee80891f128755d2e25785d8a613192c98457419ae61d9aa29d4532cf5211e34588470c195ce640b93eaae6f17a4bf44389871200749f2570dae1a298ab99c0bd0e6624cc3fd8f8695d71ccc1db8aeaae632f7c0368767054e1832b90c3d70f154f5e9eb872eae330d04a1a570d9cca2ac28c2cea723095c1e15597d2adfb24ac49a8bd50f725bc4b188a6b2272295ab79caa714ae496c52055d3aba62afab76c6eb0f415b7e6078bd52ac238ce7198aa6845308a47f656bb951a290453596bb14515b6e0d883eeada3562c1ce829b06e95b260d98a1e881b103431656c1951a29045358a292d7f0edcb5dd79f28c55aae374910ea00b1e44802566facde2afab4fc6d516755a6e0a394f49c9729045538a6b1c96295ab49d1e7097d5a2e2e285c700255a1e1c8959e987f0e4456e82f9187d53667498beca0fb003c009801a98bf0e44a5e907d18be06c40e0c1c129b15a161db940a8a8b54e42a250258bc64092b40c93d10a559e62af8bf6acdf28945448a672cdb5e7c65a4c0185f230025c5d385171559a62b1924498030ce460094bcaccf2c6c60090e6aca359445314df98abe37e2b2dc65316c5595e3719308aca72a3468b8a28ac9755dc2068686ac8f19d430595009eaf1b8c3394d219f26299a3eec029028a348404485c707b2051c3ee8eed0f1a14641b885111eae0e7cb0394f49a4300a43238d20abbf1bac7ba550380fa00fc483d2c1120d34860a295030b8a00a469085192bbd581e1a28e6e9a4300447f886eb1a41577e0a295030b8a00a4aef86eb0106110c31655df802600f2a81c1450052571c28c86472a055726b7981b6ab8f0f5c9fd55038052540c0a280110dd20992ae2d60307d954deb038a78aa07051401494e5807a511403f93fb00255116374844b0c594f0e42a8cf49ebf021c08845c3997a00421d9d5c106e9051602f859f00520ecc320814521623d7c65e80110b86051c0d08f3706ee552c690837903ae1adc319843315761dbc4a68bd50ea63ff29cbc7b314ad42c627884f50c590ece02f802907663d7c2c290b1010e0684aa586f30c8e34827afc51900be145c2888f5ea3d714ec54450b1802209cc1bb8f598c8e01fa088c11106ed3a5e16682c90c5d25e616782d30c5d0ece02f80290fa6022c04495550b0a4e5a1b3cac11a72290a171d0b114fd04d613886910cd9017e01483b30c8204d474b8cbd2a0625e401483b30c823a5c65e8145026a0ed41a8807f028e14447ac82e323d64f0c995839d06ce129c28282f100be18ac390405f86f20c2c0de862f0d6e017a9e1c01506ea07542ce80692b66239a8f5c015068607d4a7242e3861606f432083510c5a2d0431986b703ae0dd41bc932b094e017e55d8771129e25344a9895518f22f5446c87b90ea6545c54689931416274c520805f20f214ec1f680f905be0b8c7b28ce1236310d45794f599d2e04d41d981450052190403f8511028e25e41da8f5706ea075c319862f08661adc55d8771129a2f5455d95a11ff93d5e7ac88e7196301a47ab49799d2e0ecc0a280290c8204d41da89790d9a41ac13c8f730c5e10cc3368141041e19d4345837506f214446588a59158e2aa417c91b1278532c665894450e9e3bcc4a095151d422124290851f0b5627bc4db91eb14915116546951714ae14ec6ba92f49d2f00a41d986411e01325624e86e116850ece09a9505076509b61368374876700a43238135288a0ecc014807f028e1e5c3a08e972a6e3d1c3178455044e)))) (q (q (ReplayFast.packedGroup 6 0x1bac7368abd05a21e0c157853b117a230463c8e5b0f72235483c8ab70cda563c3ac8eb3147d171e3758733125624a44998b9f18ea23645e8853b1f4e10cc9608ab50e6624a463a853b086614f407d893311b241e449a87b915ce24c472d892b181e18541578a6506023e4c68197a32be213f426f91fc820f14dc9fd82d105aa0ed437595c7010e022c083863700fe10cc28b853b01064fdc45c88c110fa4c2422f8463181e1ee4499872f14d22af45528a3f1fd60ba44d08a2707e629540d28123023a0c840ec45c582964fec16882d5076a39b437595c70c2a142c157876b14f627ac4d98a5b14f24fdc53987330b8a171c49589290b5a16a46058ae70faa01e47c9881f12124f9c11186cb2631171e3988ae508664b0453b45c58cea19b453b45c18f820ba4b57414b8a1617142e3814b2d1601f40078011007e170448380288d0f18ec34345c18b8e17140a5968b0b8252842cf88e911163966285898d11860044007803f117e21b401780390e66353c4958931125224cc5cf8b2718ea236428f853d0a762d9c83c85d91dea104c8f4974b087613e423e8061003639647ff841f043a414272cc0f9087610e407d8adb0e5e24c4593892b173e178c7de97991c831af4748488b8296222a69bc07d25825542445d68b0b8e17142c2c00f0022540a0a5d1650b0a052c28580291e363c14912878d11164a2c15785c70b8a17042cf933f1a6e39040da8a89146621a61c088689c834cfc285859f0b8217142e382af0b0a4a2c0a580291e0a222c912878d22ca34dc28580291e3620ac4a089451d4231e446c851f0bb2104c27c8e59284534de4d789e714ce29749b384330a7622e463c8b9f17aa23547208d36a6cf191c343533f8b0a052c28580291e363c14912878d11164a2c2e0859f157e2a345358a41076e5aec99f84330a7623043dc914f2c0e295a99fc50b0052171c2e2959d0d0d4596285814b005216147829225111629e478d8a312516296c3c68a7d07021b9c1db8301246e3d665f488709e371924b2b4f058a1600a42e385c51eb111765058ab1132611745354285925624a44418c750bd614ec782853c8297142c2e0814b050a167c2c2928b01ca3c6c2b48288920b1e94482428985125ebc37c82af22ca5c34bcf8037087610e4399892b125224cc5cf8ae711b22f447d39408a2cb26bc4f38a630e6624ac49997ab173e236421d851f1dea17643d7974b26cd0a265378a7d14b60e041db8733060258fc4958929126a2f5442f8ae718ea1ee4144835d06be3e4c0e390f305613c6e157970d160a1cbc495892912665eac5cf8bd515ce236401b81b5087610e45e88fa7281234de5e88a6714d641e428f8ef50bb25d2c3d4933f22c92c165828a6e850b161469b8f1b02960a1248dc6932cfa24b2142d36d0a16167c2e082af0b0a4a2c072872f125231d449988d91f4e5eec573891b13162a2455683b7087610e4142491b806e142c2cf85c1055e161494580e50e5e24a463a893311b23e9cbdd89350f722b9c4988b271256303c60586e72f7e2a144bb9079076e0c04b198f930672582c10f861b086e2924a028b0712362a0c86f86752f8110de180897706f6373c18a8f2525d2028c21b865715055efe01b850b0b3e1704157858525160394397892918ea24cc46c8fa72f762b9c4958b9f17a25b2c397893311b2167c83c892918ea14f44958b9f17a224d43dc8ae7181e1b9c15783b706023e4c07c80fb1a06293ca02891b21be19d4bd184fd09be4752681c03706f64ae48a7800d1a0642da9b6c50b0b3e1704157858525160394397892918ea24cc46c8fa72f7624d43dc8ae712622c9c4958c0f181647ac29d8a8512ee26dc1db83012c663e4c19c9079043e5efc5249405160e2a0c2f1861f2f82246c9b657c19696434c95b974b294d5efe18083b706f6373c18a8f252572028c85b879d0d76187abddc96f14c6297429d853d01f203ec5b285eb06062b4278dc58525161704285814b01ca0abc2cf8a6f14ea2c1652d89eb12e611761db83010e6e24a45738f930672087c07c80fb16ca2c120a5c5c10b0a4a2c2cf814b1a6e3c6c5348ac31056117449d4f1b8b0a3c6c2198d37251617042cf979faf561cca78dc6e71edd34de373878f1a6d052e2c285c12516167c0a5879b244a0b54a7c92c10cea10ccbd5872f151629a4561853b07023c6c3a8414b82962af42c285c1251629a42cf845d11a2243443790792f3e563c51f579fa51629a41db86e7055e453c7598a5512365012ac7c64b2cad3ace1db89cf131e0ba48a7923719e629541be90df0f523aca22ecc7515ce2a2c29d83b708664b041078f9282971cbc2c285c12516167c4948ae718ea052c53391eb08664b0410783b71a41052e4948c750b0a1704373928b055e167c22e82d505a24b04a10843302a6163c29d814b2f3d117649988d90b0a1704373928b055e167c912891b2b1e297483c814b8b8226dc4bb89350f7224a457389311cb60edc7c9820f258218bc9fb8a830c961174bd48a3302960ba47e986750e165ee667997b786fa1ea2ac7c585125231d4373859f2b1d2b9658289288b0b142c2c286dd15ca00a444587910c820b541658c1d0c6a116c65b533fa0f23bd499f4ae5956e170454387330a16167c2c286f914ee0abc495892912662e7c63a88d90a7614f48bb8fa70a3e) (q (ReplayFast.packedGroup 6 0xb4cbba894885a7192c4a442898dd252fa083c14b0a16041c01493fb05aa142c01486eb2445041e08382890a222a2a144c28905a6041c28897ae85a714440a5905117420a2422e82d30a161b9c0838a6f151229745418a850e5e0c041db892b126224a449a8c0b181e2c9c57387b906720cdc21b954e875f0ebc82b915f279211e221bc3b7060243fc51985e3136e27bc4bb82af010e022c75795e3284219d40a990d31a56106c95b84372e721f225d0c14b20a211743738289020e4fecbc382d505a218dca10866d02a619d422482af12ee26dc5448a5d0e5e192c49889351466396c3dc923705d25ee4758445d8a22041c54342898a22041c9458a86820f142c29b8ba1020e03949458ab6820f2e842858107029615a49b68b510512319422e970d23123994a56417b808e05eaa56c73312562e7c28f8413226e29928c4c537055e282c4c989d314d60c041db8733125624a449a8b9f10be2b9c63a87b91a2e354c19c8f0524fa087c07c8b652f3e16a43e887cb11d220146708e71a22a241a22ec50b0296041c5d0936d18ca0a245a89189293217bc1578abf1416264c4e9872f126224a472d8c751e0a11742d48ad71ce24cfe2d485e90bd6340407c92950c2e4cfaa4cc863176146265588863125653b2144cba126da14dc2858107055e1dac2b4949923121be4144970d295a540e397892b17aa5654397892b173e147c20c841b0a4224a463a91770b5a16a45e8893311b22b9c4988b2717aa20ac90189e72d4e1ebc3ea80c3113e123e5ff848f2ded52b6505899313a629ac2d485ad1c1a45928c4cba126da041c397892b17aa4624a5696c70e5e24ac2f18e01299f3fcc53354ad8e5e24a44958bd523125b645535499a6da142c0838c64a6db052c1eb936d0dba1e2aa1fc72f12562e7c5e8927b19c20a541488d2aa6db041c0a583d729314b5694a83330c453c162d692889743041c0a596ed27f60b5465645c794fa296c399830114ee2fa4495410782964144083448f8b5a178c29c80f90c46123c56d41079742041c169c08701161b9c3499604820f142c29b810705a603945d0814b16a21cbc4958929181e2b9c53285c703b65c3c10192d48b8f171c72bce570c1d2e862e381070a6e142c16980e5055e15a4397892b12522e7c5738c7517a245dc5d08a03155a299c1808d5326ce171429d4ba18a1614dc08382d301ca1cbc49988d92d4615a4157850b0a6e041c2e382d302962d440728ba104be1cbc4948c7522ee24ac5cf8bd115ce24cc78285ad0b521ebc3ea889f26124d9e2d483b72812000c5725309973e2f4453085e31f7a5ac44c291df86062ffc5b2848f8832123a782c2af0a1614dc08385c701ca1cbc4948c7522ee24ac5cf8bd115ce3c1212fc72f125231d48bb89350f722b9c4988e5b12562e7c4fd8a63153e3ef41db83011a2e354c19c8a21041e03ec07c8ae50a763acc27e84df1f4a1c2451c82dd008e0d0412f4eb397a23acc56b4ba18e5e24ac5cf8bd1126a1ee449988d9125231d45738c0f1a06477c5d0809313c633a44f34ba18b5216b4970872f125231d48bb892b173e2f4456b96b126122e8452653098e5e24d43dc892915ce24c472d892b181e4264672943f216e087c6a951dfa2ee14dc7d38f058a765b2cbdd4d03a5c227ec5318a4f076e354c95f837b2132477c5728d030a752e861db8f0485a74a2c55b814b2e420b4c35b85c72516041c9848aab156a1cbc4948c7522ee24ac5cf8bd112622c9c72d8c0f07ae4cc494582af22fa29442d685a91b9a29445d08ee7071a42da99fc5ad0f5e2234a248e52a613041c2e3872f125231d44958b9f17a224cc46c8ae712622c9c1eb814b2e420b4c99886b725160abc29e853b1f4e2aac52892bf1dce57d2830c14b0f152e865738ba114a1171e0a585c720a31b7459845c78a16171c083814b16a229ec8288a770a16296cbee892d148e076c83051658e6e24c44948b2715ce4a1ca0450518a1629ec08385c714b6052c5a890510b5227ac4d98a7512e614dc045872f14ee24a43738ae72fae0edca0495e507ee1144023915f0f160b44339515fa0ae533a828c5c7020e142c53a8a7b0a6e0abc58245c78a164a2c53b45c5887210ec595853c820f052c9fd95c70a2e171473681070b8e29a455e85190b5216b415789cf140e1f543e08ad70dd60b549fb8aa5131e0b441da8083261228fc174905110e2243c1f992810bae457c445505185d2273c4c78b9f1f7a3acc439882910aa076468b81db2d5d3c164958935173e1ee47de8eb28b8f16a42d686eb05aa4fdc1da82af0ad2171c0508ae49d6749f44454ae58b5216b4399892b125224d45cf885f15ce31d43dc8bd122ee49f4b5287cb15ae1f444028133103e0c047c989071a2e23a4670490786fa0fb4141835a91d31f2c3f487331256303c5cf80571a9e436c06781bf19c9222eb5292e715ee0df41f6481f8e6624d43dc89311cb624ac5cf8a6714c23ef47d08af7287e19ec69545c78dd60b549fb83b50c2a0abc0418637037a10cc98492950fb6171a365c37d15ed171e39789350f7224a457389310f6a24ac5cf803301f203cc93e96a500f22b5c3ea88230f82010c2e38f93044652b486d45c7ad4a29845178fbd295a2bda083c5c502964fec16a83b51cda571c08380a10b8e1b2c21992c1156d1b2e9fd95c714d2) (ReplayFast.packedGroup 6 0x41c07b8c951f0a351400780130022230c436802f117e1ccc72c892b126224a449a85a9173e396c5938ae70f72147c93e80610f42414435b93e523bd01861ec8d450a163e14399892b173e147c20983b5126a1ee493e892915ce353c0078011002622fc017886d00c24b348fe9137259125c615a814b01ee1c4e3c589710f0d0ad607b8107029648a438994a107b20ad2389c14b01ee1c4c5f089e50efa0ad667682b497c303dc38986e50d6e3a240a58107192a1cbc495893112522c9c63a8be107b2318c4614be18296041c64a8be1240a318e9438b9f17a2003c00980112b123e4478288bf0bc65b4c7484713829603dc631878b0d26507c33687131065318e0a5978301ee3a24083872f12562e7c49a87b912522e843c58c631b4a052ca0f83b517a231d44cf874d06a2041c8bf90511fe2003c00985e31f7a3e4478288bf102249f417c92e720e60fb4a0787bb0ece0a045804c63af06325463188c29d13041c28591130dca3a22889c14b020e142cbc18da51319325677686df07b2023c64a955491bf476c30744078f9233843d28c9901f2469207bcab701ee101c46f448f8406184a203ca8701ee46c42039703091e1dac399892b125224cc5cf8c7511b23cfc55c851f1e0a5a8c5558f911a9e02f4399892b173e2f4449a87b912522b9c4988b27259a294488983bf044249f419e833701e603e43948303019e188cbda87e2a22717bc56b87d50f5e221c48586c9250e3b9c5ff87a501f20cec20f8219094e28ec101958a891f2aaca8785690e6624a463a8f3f15721ccc4958b9f17a224d43dc893311b224a463a8ae712622c9c5ea8b610a3e353c4ff8aa1259a3ef49019425091e152693e91fc891f1ccc4958b9f0a3e10645ea92031f7a27fc6a7892918ea3c145738931164e24cc1df91132aae1f5444c80c3091d101e07b88df150e142c07b85492e06052c36a878b07b20ed4083872f174224ac4948935173e2b9c3dc8bd113fe2ae42038521259a49f48fe946b154147f65ea8b9f1f7a480c20c87ad0f921fa45ff8339163603e406751db83fa3c028d8ca870a1603dc39789350f7224cc46c892918ea2b9c4988b271cb624ac5cf91b10df21e6c53b8aab17422f444ff8ab9080e3e4477a91db076a49f49f291df0d7a1f54aab8ff52461477e943908b27b5476e0a58786a36303dc37c88df0a9303dc3cd814b1856041c2a446efa5024d52212c29b04f903de07b8ab68513080c1a0832481ef0a243a6850b084a29dc4c389c713fe2a1c55a8aab0dde01843998a51125624a417c8c0b173e303c5738c751b9a3e44ac08a652b1a354c68a8aa1044203da212c289150e2aac399892918ea10947c8c43b1f2110962858a770e6624a45738931164e2aac2b491b11dce4a1c8ed8221077e10928edc92918ea3c144988e5b126624ac55589ff138e261c56b87d5113234045ff91df130a0a142f7933ea363142c53b8733125231d4782892b155627fc4e3898702961adc35e8ad70fca476c3c583b52362187430c853f0666220a8efcb9f155627fc4e389872a1e2a8444189851f7a477a8edc7331262396c4958b9f18160be4be68ad1267e0a128d8c73712562e7c49a87b924fa24a45738337067a0c1407980cf1a9d46268be8bd10e0a1c0c93f92e6a0fb0be45684f6583b608f279fc037006614fc4db4289829639b455a8289156d32663e88af301f249e2144d07d06020a2464c814b020e39b4b5591b12e0641f41db873312522b9c6a9820f27ee1adc8c48f3f0e6624a45738d53126a1ee44988e5b12562e7c0bc8f64a31305e48c4873312522b9c6a989350f7224c472d892b173e3d9693e8f64a363003c008863d29c941f61448a649e7f18fc79f91d320fa58628c4c63f1e7e586409e8bdf2e825cc283ec13d17bd32660a58e6d156a326455b4f918b5214ea64cc50b0512052cb558e6d020e326453b955102f2271c4ff8a8714ca2a841db83010e6624ac4988929126a2e7c72d8ae718ea1ee47de8337226649f41078eb31eca011c325834129253d961db89c7130e28ec8fe8fd3042a5eda759c301076e3ca44818eb299332944532837b1292192c97087331256303c49a87b912522b9cb248a6522665c3cb6a8f93008e076c16e936a974300dc0199295136d11763258e691e010a26083828907b211744f2877d28d5117614483d9020e10dc0a58e6d156a2e8414483d908ba142c0838a7719322a8455b830b076a0d443a6872f125624c449a8b9f1cb61ee48be8f91099a261c4e38a3b210a49f498c867b1ec9326655b8ba1029639b414483d908ba142c1da8a77150e1cbc64c892b126224a45cf8e5b15ce31d45288f0522ee373417c8949147647f419b838d042a1ea25d0c14b1cda2e8455a4f659eca1eec16f83eca0a30f647f8907c97432adc5508ba106160a241ec845d0a16041c1da8a770e5e24d43dc89310f6a24ac5cf8c0b06a21d347c88447130e27fc51d927d1fa63ef43dd867b256e1ec48d885fa97430a241ec845d0a16041c53b8aa10e5e24d43dc892915ce24ac5cf8c0b076a3e442668a87129228ec528927d257e0e3417c8d191e52555a22ec1070c96099221bc6e92aa10bce11383de85a7423450c428982961e2c37482890c7a58e2144c51902961e2c73681070512051c7af91db17ca0ddc1b882f303aa075c1bc83a52d36))) (q (ReplayFast.packedGroup 6 0x145c28c862f041e5bfc47488fb957e59bc55196072e8d23a653b864711d2581c0248d6d2d761cf4ab089411d42147c2908413017a120c19583b10a0d23a6b6f885310a33e4c423d2f51489189ead9859c886f10dc030850b0fba041c1ed443780c2142c0148107029610dc3c544058a160184014814b0f1a35bc3c38c2b0dbe21440cc86270c7643a4202961900b6325a313c8510c4e142c0308029029635bc36f878d18561e1c73685170a3202045a088470b1a5744283942290a3142c0308029029635bc36f878d1856041caa846278a1601843ee843302961e340148d6f0dbe14443138741215e009c22d860314c9211e3b087652e0e550a301ca231a662a1a013ca6f14b63bdc01397d68b8f4084067454594fa097e53c8e0114e503de31c862c81e30edc12f40e5876e54ca030c511029603dc03082b501ee01840a5850b01e2039477683b50dbe1e0c534810706021514561879b17d2190c429862f041e354a2a2ceed2cf606640c983b50dbe29a4545850b14f6267c5788abd0932180c2e3854514a9171e8f8971121be2b8c0bb80bd01b65d7a2a2c3010b8e1512301c9fb1549171e1bd8c0f062a281c4e783c88a8b0c0442988711aa6453c107944d147d0f265cf8c0f22d6147a078c0f101ee01842a243af86023b9c9438c9915e608841e480f9067d03c61d7850b01e201840a585692f5e31942e38b512e1a52643018a6a8b8f03dc03080f1075e041c0a586df0f061e6c31c8846875f142c0788061020e15a41d785c6903f1af4b6645c7af5e171cb86480b860258722e3cc650b8e180e399892b125224d45cf885f15ce31d43dc8bd11e7e3e447828301076e354cb52927d0672088410f8ad701f2200473890da8b8f25bc4d789e714d6502c530873302f2178c49589291266394c5ea8c7511b2106c9018f91259a180c1df8ad70fa22bdca1f90791db2540a1d7c50b01e2018407b814b1dda1b7c3c183b50f36171cbd786430c5e083c1d7830b15d2180e4b789af13ce29ac5308733125624a449a8d4f173e2b9c3dc85490a3d0ebe9708bbe86b7075c11640f1829603dc03080f1056b1b94887425f948e44e450c40f181e2018452e80f702960c0412f8733125624a46078ae71aa6083c15a8b51160e24b452481db19c90ad636f93f684bf01840788a5d020e52842858a6f01ee052c4cf8a8915061cbc4988929126a396c57387b904be2d4454285e3056a0ed428b92ed08a24ba41d78a4915e21df4a0242b581e22a0c0a580f700c2142c4cf8a890e5e24c472d892915ce24d43dc825f150a178c5a8892b10be29741808a6f076e354c976820f0a2e114497483af14921e2c28c892103ea5c8c0ec858904c619940938d2f06b5097e4cf8a8914ba0c044db89771dda1b7c1da8d53041e18bc32597a9146648dc174821506fa1bbcb88870b0cea437a078c0f70296267c030850b020e180c35b86df16a2097c349892d0c1627a420991e708461ccc33880f1125624c40bc8b9f164e147c53a8ee70569097e07b814b133e180c36f806110162e845a886b70ad21cbc4958b9f17a2207c180892918ea3c1449a87b915ce303c1db8d532d4a263412f821b11d1097e556825f1a05207e397892918ea3c145738931164e24cc49589e714c629847c892871d22241c56d83051c69202e285872f12622c9c36f86b712e627ac4d98a5b14ea29cc766861f08764592301c06101ee041c0a590610a2e202c3018b5108a225842b4850b00c203dc0a5899f020e0f6c397892b173e2f4449a87b9125231d457389310f6a2e845a88af102f20ed493e96a5103e263408383db02f215a447481bd2901207e5318a6714c23e447de92e7075e457c51780412d21180e03080f7020e207c34989610c0623ea40fc0f710164184083806107b62bc424c8517076a1ccc4948ae7103e18bc428820f25ea3e4c4f28a44903f1ccc49a87b9125231d457389311cb6052c4cf8569103e0c046a98339041e03e431b84330a76192c5728f13042a3ca41f98a3d160b175c384481f8e6624a457381790ad2207c960820f25ea0cf452280f313cb47c450b85192e225bfc3b396f90655207e399892b173e29847de8a67126a1ee4b52892918ea3cfc93e8bd112621ed4219853b0a7e192c2d480f301f228bc9738ae5103e4582405c14b01ee4184083806107b62bc424281790a2e0ed44cf850b12e627ac4d98a5b060227945a8845114ea1cdc495892915ce354c19c95e50442087c07c8b0516ca16a48b28b2b0c32202c209972d075d2bc6b88954293cb0f6c0c991ad13ca27ee34992830c0625824f2c50b14b60c04399892915ce5f5c6a9820f0c6e18bc22f84630c960474b8f80db15c65c4486f498d8e5e24a463a8f9112562e7c5e88ae71266241c7c99165044218749b3853a92e3474447e4907876e0efc56b87d511324c22474cb9f17a227ec53183b7153e2e7c93e885f1f7a1f5c180833901f21e9c20388050266241a15ac48512e627ac53a8a5b076e0c0439b892b12522b9c7c995e50672088407c8b0516ca16a457885e91016104c80c83ae81e35a14a05898d001e00444618301003621b401788bf0e5e24ac4948935173e2b9c63a87b924fa345c6a983391f223c1411080f922ca23a4759406181ee041c030922928a5018607b810701e203dc914897107b20ed428582b50296) (q (ReplayFast.packedGroup 6 0x16247cb49e58786545c8488be70fe90db6195958b06f20db464742d388660b4c320813903fa183c22a874085a704e40fe90870d3e1a7433a864126520d145a28cbd0f221c349fc820f03ae434416980e118be0cacac5907506f231f41b6c94d12aa2f543dc875121d10b4e307841328d615f44f281452b1604ec7ca80bd06da0ed43b9894f12a63a8474788d90a4e0b4c65b49e5a11a0edc7c9885310aa2f544a7874f2a2e31f22bec413158e2a3c51589e50af904e63208e4702713b463a78ac69c8f108c2218e47221d32de6ab8a1a827319047528ed10e82443c2af84552026190401e8ea51da2443c21987430e82322c82892071a3e01b422a844708b604dc307831d196e003c1168139195a1464b398ffc996f3a5c65b4ed18c82481c83086a11da201b2830c6411d4a4184887d24f01ed44160d98a18a1d328a48a38a6aa0c31e4c320803d0a1e14642ca90510f2202ec05a843320c2581c0dc8177073e3ff67ca8dad1ffa439e54790df93f628aa7fed38b1ff94186320803d0a1e146482880bb016a3a94043822d20c1423652e93cf14d54186a7b87930b2a1e447ca8641240e18bc366870d210e182c209845522de0c740bb9673034a36b42ed954d11a91a1e07b86d70d0d41463208515007940861e1833c86db0e7c1b640998132045280cc65b17393eb656397430edd3bee0c781b69dcb31f41e193c3129d3b3663e8ac69d67253c42a92649c2f19e470b4e898d3a3932738c1eb0cee472a72cc8492b5a29fa725c47f0906139466085069c632d2c38293e7051608dca534685a4961a12686d3d51a1a42326d2c05b28f135fe32487429adb47ec06f875d23e210a429a44a3aaee128a6a9c92b129a1ddc4ec4d3380da2f7c7684d2f8a4229ea2eaca8d16ea2a6a2e7c5cf00c21752681c76319db13242cb40af80c202ba64cc72f158532563188a8a92db16844b64c659ed62a3a631c2ff1dc925b6495892912662e7c63a88d90a3e38542ec841312d92bbe053815f15dd317e83481fd122b14342878914824b03841a28563288204925f4c2f1058e0b2c1b742cd97c2182c16684650e392f86b94860a9673086459c4bbf868e4ad25c5cbbf06860d1c5c54bbf86860d1c54e8b070e812e2e0a297c6960f296417c8a2b14fe275c4cb81b3255a336c56395b9174a22d45cf87930b4e213c3dc88d31582425c7858cf910c92beea028aba95d328ac0d980f3141e275cbab8ac115d22b945368d171fd6216442a85a90b5a1fec43981131e16518ca4e4af1864e4cb407082a900d92ba68ee8ae58a1605124fdc5371039279629b87dd103b3e546ad4435844620744118d0100f216a421a853a939b0e4417492cf07d927161c883c318fe4a844a3884910aa1ee418992c324c9267e0308a5e932b2154950498d8ef61df40d14961a3fe184410281fd281a12ec03649219df614ea483c17f227923ee0f58aa091d31a444e6871e91cf0c1457948df8026556a428c63f23a5041e9c98106908f35fc194445d89f23ac2202ca172b5a2912083c733125231d45738931164e24ac5ea916917aa4e9c3e4810717fe1ca421c92d4875b03ec19e42e583fa03b20a5c6eb0f05041e56885e90bd6101c03a970480c31444030845d0a1600a431d82e50dbe1f740a5862f020e214411681d30c1e104c0eb866d0cea5a7c20283ad29ee59bcb60857d9d3e36b21d6c06108ba142c014863b05ca1b7c3ee814b1dda18bc0838851045a074c307841303ae19b48ff8675290615f41ed8193241e083c1da969f080a0eb40bb80bd11be211c292860291bf0ed455f8a4114ae0ba4718893e90a3142c030802905ca1b7c22e87dd02963bb428b810707b618ec31782272b09211e4558ea115ce25049c2884688bb144428580610fba041c0a5802905ca3bb436f84052d3e0f6c28b83b50c8e18bc107845d2a86561424c8519044e075c0e9866d0cea1ad403382ab0b3a1f7401488fb1c9621444a08b8a90a32154428445da35644144f6866c85cb14442858061005210140a5969f05ca18ec780845d0fba237c33a860d03b607f4473963114a259844a048df8a160184014840502965a7c172863b1e0211740de85ef0fba185430188e70e9e25044a38ea1109221543dc88df070223a4a7b899091d34b8447483b71036294a474c3b71c2628b440dc81b25e9237e28f84130c1e237c0ed920d1489239e5358abf2d82290418083b72c0e0ba452b837b127e51fc4ca820f15f5180e53e8a5b14f225d4518445d844e07dca38860d03b2131c14f86b085cb144403084050a161f74014814b05ca1e1c3c183b50c8e3c0436a9501215e59bc35b845d2d8255844a189471cb61ee4b8a90e71445117636a950114ee191c8578e751a5a2d04970845b0c0623a221bc6491a590b9628580610fba101421b87912a02146422e877d0d6e00a4323814b14ee241cb03966f11ce0b9439e931d06865b04ab08941128625147508e5b11b2147c209848309f21c1c2f082e92649241e28580610fba10143c89501086e146422e877d0d6e00a40a5856925c2241c09388e726c223ecb6f8ab914ca21c4487956107025ddc49d89c516aa21741db838918bd239e044810529ea068c034816f11cd241ea808ab923162992474ca6114d63eb48f9445d80c2142c01486470f2210dc04484050fba052c3c5845d076a) (ReplayFast.packedGroup 6 0x3c34392170026004400786870cb200e401f855f28f652c424084f9184a5282343d4a10d0e159497b8ec12962018496789f48d0f0044009800f007e00e432c8d3f09021a1c27c80291d7627d4a588c25984a452296ac6590022004c007803f233e01f45ab85590052154475d85d2a59f16846ad4d879b0e4522964d3bb2aa13de642a887307e5318e1da92f4835f1a7469241a99d1202140408083085a06a40d7806900d61a9c69990670c22195c32988c32a3a081cb3d8c512b32232a0d7c1a9010a0204041842d007e00e428392ab08fa157c31e80af0942554434986111ef257fa0d4c0850102020c21685092942006c45f886d005e162c735859113ea0a04ad386a92eba4aac2d086530c22230c2b0967b03b6081497b9073194e1cdc46a892b126224a42ed81af0bb2303c5938c75035213fc6318e150f52338421c821d15e5480649988d90bb2176c495888124022b5c27f880111323fa4246856ca587019c1389420a50733cc785906507e906d61a181b4990b4a0c8708029028a5cfc98f928321c20514b9f8029227a3214945c797217d31c61a3924518e21d1a941c509227949fe2b18d46a27b44f4546524f88921542918d307060229aa57ac2e903d60f0c63e82f91b22253ca3f82111d26212441d838d071e346418b85e515e933b67538ceca4533e6c448520f819214828fed3130edd479e1648a9aa35711246d18beb09d23d1a8b7d4271f19458680b90ada82a18ca7d4c2030c123e1e02484829ea7131419595b30a66165a480ca5d13ca21547a942d385a62a3a342cf5d263a42b2187c9f300c2283a001cbd5173e1d4c3a7851f052a057c2598ce10f5a01643f4888d1202000c067830f0d0a220a001c003014e4e627bfc003014a15cc2b78c1d89b212325f4c1b102b20fd2164c74d036a0d0c164859f2d3e41d4642457b94da0c048b042c98af61d340da834305922fa46428509151d2fa616480610f222fa4540892515292fa632081b5059230747d486d50f220d0c3a786750e3e1c7427c85d911a622043a983790ad615bc24281270cd655841ba829917d130762bd81b5068a28ac69d8a1a859315ec0da83450686190460e8a2b0f221b547bf8941128a31e446c853b0bb210cc27c863529520b243924f7f836a0d142bd8a2b0daa190475d87910e9e288c33a906b08b61c7260ec57b0c8206cc2ed88d518f23dfc712843320d6270655d8061152915ee3a681b506861dac642857b0ed641d22bdc76b036a45bc1a1874d190a0d1432093790ea60de463e894f12a63a3c42a88d9232e1b34317820f0af62d144f2457b8abe30740da931d068a1904287862f0af6110cb7f832b017a03844e08f86a2df06d41a1874d0ed614246424d0f9c4a287a365c5a522e1151e1bf86ca836b479cb038d0f200a06d4a8b8547235616ac536882b17aa214c8b751ab9a1e40140da95170a8e2a3c52e848b8916286a8b7d005036a151c2d58a2b1a2e29b22a3c1b5134a40148b787dd1f2a151c8d551df958e169454d51ab957637762d28a94836b26948b791ab036a29bc2a38a76836b190468791ab1bba2e7c75088d31282176c8ef81b517de52228efc64122de343c8d591df1d4225043a98379064e47f45f78fa30a8f19042a3906aa40b500c33551fd973e234c65b80db01aa27045434ddda2de343c8d591df23ce148405e83272c0e0de46ee8cb6a3cf15648b751df8ab22a328d5d6072355477669e88b8938341ac3668f7313823dc28d5cd0f134a401429b913d235646c66ad8a2aa3574ee46408a1922d73f5c4a6513da27a28a28b2ca8f1b4e32da8b0cb45158e2a3c515966714d944f656395172771444e7608a5c8e2b404c3fa457b8c5a1c5424043b3876632142ac857aa11b2344809cb932291321632083b317de012480990e1190a28ac0d9908d10561d3c536867515761b343368279295542364a288d922261782642c64117de423450e85a522924f144a6867511023214511508d8c822fbc09c81b3009244f48468a70a27b0f0c0d990e922922fd43b889bb12f62a444f991130bc2234c46e8bd50f721d3c90183f30d020adc691511389f2368a887c2df07e543a64a7894d12a625547508bd511b21ee45e893a70e9e176c2f096a307e612c49e085a50b5e16c467089bb279a28d2870ca29158e2a6c848c1b3211b16947109148a02714441d94c858ad61b347e043b3a0260ecc2a4d60714350ece09c8c850766404c2a496071455152609c830b19020f0c4a7894d12aa3a8442a87b92c0e268c4ed89631432287c514851f0a921482830c52114ed404e64287dd1f2a06cc2ed88d11726356c63e8a8e87671e4c98783a10ec63024ad98169076532163209607190a5d5c7fecffd1f2a2d1480990519ab62972809cf951fd62a3c1808c7d150e253c3668855268d3ff67ca8b451456285c50d83011902253c65086cd1445321609c9607190a28ac50b8a1b2c9e28a2642cdad168a3ff464290e1158e29b465a830124c621c27feca8d151e122c52e4e4786ea0dbc0cc92ca997b0ed41b78b45878647724f2cf932b620cf22bec9d1150114c677b833c85a728ac7f58a6c82730b4c07b86d50c8204e4994801903fa421c3868c030e821a7434586b70d3e128c5a28675068a56cc307836d0a62317cac59627191d0db62be836d017a412c4f28de90b3e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f43c7947d1996082c10d8e6b0546484a10dc78129621e3c96441818026003c008821b11960c043c094b100c227d401e967b0302231445f886d005e1ccc4958929173e2f54440888315ce147c13d856f0ad616141fe8f93090a12ac46181cb0bc604a4ac4955105021a4ca06421b807a59ec0c08781296201844fa823500260044007886d005e0d4410d82f9060a0c0c6a78733125624cc5cf88810ff6147c2b7856b02ae0fec5ff87a715e6200c3f487bd0262033c02281a70306044a10dc013043641cc01e967b030200440078d4f0e6602f44958bd508ba236c931891d074255745f8445da0e6080c64188370655086e01e967b043637646a2421b8f0252c422e874d0f0252c41a8803d2cf6060403089f5118a004c008800f117e21b40178b2d212e1ccc49589351ca6220444187b90ad60ff42f592b909563094bf141818022004c0078781296201844fa803d2cf6231445f886d1a9e1ccc4958929173e2b9c28f81811196346c1808f930316028c441858507fa230c2d18ada830300f4b3d8733126a1ee44948ae71256303c6a780bd0022004c00788f5123a23141a88edd07de0fb40ad818104364adc6e79073074235ea10dc781296201844fa8b9f0a3e220446280130022003c45f886d005e3bfc10d8ce10f921ffc3e8929b1e260fec5ff4eff8f0252c403085a313e93b761a8803d2cf61ccc49a87b91a9e02f476e8781296201844fa803d2cf6353c0af8733125624a457388f5118a004c008800f117e21b40178c250b46086a76ec379118a0e34146907307e635eeaae81b325ed086e5cf851f11023fd42558573253602940c3880310021e9456b8bff04360cda612cd4f02be1ccc4958b9f0a3e24a457388bf10da00bc3dd8ce105f24bd484a888303960ff457948f58f0252c403089f5007a59ec0098011001e22fc436872f12562e7c5ea88810a42147c9d3882b0e9e1d4c14a84b319c21ffc666929b07f63072462c781296201844fa803d2cf6004c008800f117e21b401783b5118a3514397892b173e2f5444088f5123e1d4c9d396bd0e9e147c1bc839309660dc467083bf0782049c3e884d98ade13642b948f5807a59ec47a87d8918b23d401e967b0022004c00788c50fb2247a462c03d2cf61e04a589685076a01846128733126a1ee449988d91256303c0098011001e0be4436802f212e35ec1f283e30bb617842cf9283118a237a6bdc7812962018401e967b2d0a0ed4612873312562e7c28f84130a42303c0098011001e0be445f802f06260f240ed95890c222f7c3548693074a3bfa47ac3b50f0252c403080130022003c47a891d1af65a14612d073002600440078c2517ca4a340a6816918a135ee1df83c10f0252c422e87812962004c008800f05f200f4b3d806113ea22fc436802f0e6624ac494888315ce31d42f485eb0b662b5c68080f92fcd2cb601e8b2d2cf523d6b4283b5077e0f0447a9550984b0044007907302220534033839f1dfd23d601e967b0f0252c4397892918ea24ac4408bd500c227d40088013001e00fc45f886d005e01f496088c30b661f4445d837907260e541b88ce1024e15cc256874e917700f45ec967a8f0300f4b3d872f002600440078d7b0b56169495894a0850f0d8c762828704cd1bc610c877115aa253c39493448d0f22ec312452b86760cf418283031e9d039e4b285b5206900f601e80e708bb161446140e78d0e0044009800f007e00e40738781097d039e3c080130022003c32988db0bc6197ca8e845d0c2a00f407385cf0d0e309448e878d1ade1e1c37883b511ea3b742958cb89dbb004400780130d0e006c3b08765261a19d41bc923520e523d601f8039255611ec34c88f4984b004c008800f11b6006c01f803924423a7476e91ba88bb00f407385cf0022003c0098687003600fc01c86b71ade35143c084bf0ca6197c46d92212a3a178c3a791bb1286104c72d845d08f51e0601e806101ce52844fa85a10aca356c97b403d8022003c0098687003652c401e88c30d72003c0088013007a1e04461403d8c8e00f23c0c0e7294252c42d5876f129e362407394a1250e16ac008800f002622fc436876f06b2253c63c853d0f02039ca5086870022004c007803f0072178cac48653097e15946a592f68b0b004c2c240e78ab2039c0088013001e00fc8cf8551184a142448f859f00721d143c68d4523da176c0d281b302464bda8f6c8d511a63a845ea85210ea631fc05e8379064e41ca073c0110026003c01f86870072039c39d84be81cf0044009800f007e467c2a88509123e167c073924506864bdc654907281cf0044009800f007e467c2a8868700361444284859f007254741749217123a4b1c839834901ce04740d2887923d9039e073817302e21d928f6c1a5036e4c5467483f302da47b446552c78022003c009868700360ba401f919f0aa214442cf8db725ee06cc2ed88dd0f72518c1fa83b52d0a0de45f292c70ec9485e008800f00261a1c00d82e9007e467c2a88c250a2227d4284891f0b3e22fc436802f242e41cc6db92f70366176c46a88d311ba3a845ea88810f7214843a79169274e20ac2b78cf301824f04a62521785d20be44e68c7f07220ed41e083bf1282250c95187851092396c06686b72e553096009800f0022144401f919f0ba61542343c6870a124b52343c0110026) (ReplayFast.packedGroup 6 0x75414d83e309ba05cc1a683270e763b7a26ec0e300da0c9c95984c50e76182a12ec3a10eca137412e80610aaf162c0a244dd87421d8c3b284c9002200541a68f3300da3cbc059943c869b019c95d425d87421d8c3b284c90022512c14f8e6b00da189c0b981d5256500ee1d0834523f20c9419387dd01b6035401f829b00da00ec3b184c90ec900ee1d08345064e035419291f90fba036c01f81d507c60a6c036878d069a00ec7ca845d010e09f457184970cd61adc3b7894f1d420e841a2832701b647e43ee80d5007e0c940ea829b0f1a1174043827d15c60f8c0368c51098a02243c984970cd61bd426c87390c1600ec7ca80bd04b9136695a8bcf2b8111760a6937d07c20dc21f1c0850106020401e403b868a0c9c06a91f90fba157428980850102174c01d403f874200fa1a6d3610f1a0e841a2832701aa036c8fc87dd064a2aec5718c512896165c26295c10ca6182a12ec25d05bf1484538425d929a22041d08345064e036c192856f024e0dd49be95c103aa0a6c13e96fb00da13142608565008e342a10dc3a1064a0c9c4d895c101c200fe7bd933080730e841a194612bda0c9c57880d901c21a64797814d010e066413e933080273e3c25f401187421d8c3b28b6917be1aa40b495b303fa59ca007c78129620044009800f007e006c69b88c2805f5d2c28f401b807a59ec00d951d007252c439b892915ce2e4c4988b2712562e7c0088013001e00fc45f886d005e467c10c83c328a20cf49328729060a31f40c087710c46167c29c818b0d8a528456b85511a020fe42a9851f123d082e10c805c8303312c36184dd0c4900e601e967b0e6a24ac01e967b16d6004c008800f0302236c2f180391a8a220c605876b00365474436802f0f6a2c9c1058b8317da178c10c8d95060a0c0c9338c3709be0fe448286c88417004c008800f007a060446d85e30072351444182f920e6302c00d951d22062f545cf88bf10da00bc0ed81df0416247c6b28dbc84171484713851f083217dc57787548073303c0098011001e060446d803d2cf6006ca8e803920e60be439a81eb062624c449487b515ce086497a83e3047900e6605845d007a59ec39b892915ce00e401e967b003654740078013002258cc46583a1190636f405e8d4f123d00e60098011001e060446d801b007a185401f803903b608245c1806b074e104c69386610a0e11f20c0c01b2a3a00f4b3d80130022003c0c0891f0e5e24ac4988b9f0f6a082c48e821b0432148405e825d0742320c0ed823d05d238b446f425d8022004c0078181123e018400d803d2cf6394c209820b123a554434982570c221284035820684af1a4c865421b8026003c00888cb007a59ec00d95992a39082e01e967b003654740088013001e060448f872f12522b9c495888117aa2e7c03089f5117e21b401785210ea61d3c729815f052a12cc57b820b119608647c9835509b20f2a105c0110026003c0c0891f00c227d401e967b0e5e24ac5ea8753173e14840af874f052a21b445f8e53096633843ff87c9111222042f7835103534a6c1fd841e830306040d48d44836f1af490041a9803600f445d837903520e440ed8dbd20e506a61ca801b2a3a086401e967b0e5e24c43da87b112662364593892b17aa004c008800f117e21b4017823d05d20b7c1f183e921fe1ca46ca86230e9e137c9df96a6831324a4573821912622c9c310872906760cdc0c485e90c4a454c3da80f301f22d94579917310810606009800f002206a203ecb9f214d006e0088013001e00fc03e801b2b1252dc461803d2cf61ccc0c0892915ce06dc46292f5043e088467a8c750f0252c40098011001e01844fa88bf10da4afc07c8b651c2906de00d9589007a59ec3978657126a1ee400d958920e6080c0088013001e231401c807d04ba096c1a082dd22ba4bda00dc01b1a8a00f4b3d872f12562f543a788c5007a59ec00d8d450e5e1e04a58806113ea58fc00780110026376449a87b912522b9c4988b27125608d401f88bf10da00bc03e868126de19dc3e48ce12aa24b0446181b70606464a0dbc5e30dee205c44081ef1712220c1828af307f20fec311861f0ad6088427086c8803700f4b3d80110026003c4628781296201844fa8235117e21b4017821b00361cbc49589311252302c72d8ae718ea06dc2ab82f904161d9c33a81810b4218c470a92f524e24afc07c93e70b8a10d20c0c0110026003c0c0891f0a125282105c0130022003c2ab82f9007a59ec185821b0e5e24d43dc892b181e17bc462803900fa0de410592d7062a0fbc12b80bd069a06940098011001e060448f919f25b5155e01e967b0022003c009872f126a1ee40c0891f0072467c839855706f2161497b834101be572408d4585918a36722abd073036e1d9c22ed40f2aa106de008800f0026060448f8e6b036e41cc0ff83a704f714b419541b78022004c0078181123e39ac01e967b0e5e24d43dc892b10be303c46281b704f61d6422e93b3119511763c094b10026004400780610302247c2c884a11cd65d24aa8427b836e004c008800f0302247c2c98f332aa106de3c094b10026004400782f9007a59ec0c0891f0b2606dc735872f126a1ee44958c0f118a00e48cf83790eba0e8c18a8d9d017a4bdc08e83db0aae173c3c3421b8022004c0078181123e1e04a5885ef0072)) (q (ReplayFast.packedGroup 6 0x19d471e83c88323214c45c819129d140b66058b9f2fe52c463ee85951346276c4b18a1b0072285465c87870f0a13d435b85cf02f23d342ce8a1f0bc6393c21d8439205a0de45889258a05b0be486780c5079223c456d8e909feb356c6548a489973293c5108b171509086e7ac8edf0fba165401c86150c9235fc1a38e2304363fd465c87850f0e1ba42e7819b1c7e3d7a7fecea70ec532e61ec83d7001e1ba41799447185613c4273944529aa093465c847c9feb192436f8e831e3648940d0826484371f741a895b91f5a31f44a7894d12a631e444088d90ade32dc879821a9f5b292c6548a1c985b30b47d68fb587b20f5c0074fad985a3eb27accedf1eb13eb63c391811ef7172c0074f599e12388c7a7ca191ab629ba77fc38f25cd3b7e3ee859f1dbe29c42d285a114fe29bc3c38f851c0e29da76fc59f0fba165401c8edf0f061e1c16c83b507b2003c59986e51c463ec477f8f09143a168450d4eff8212032c66d88ab116a2e7c0d98ae70ffa1ee44698ab5021e1ec4ab5818b07e636742f08f0b051a468276fc7dd1c463e5276ec68d152937862d28de89b370be46cd4d7b8b623ed26bbcfad156135165598a432c6629b269bc2312d51342e13c8374998f59dc34595cb0cd619b4816800e879f1b141e78770992f46343a74c7b8bd2220a612c1d906de083c6314bff8a1e1434040842d28e11086221842108f12fc61158f770c5d2f9ea94800e979f0aa41044b6b8c7e50d245fc6df117e4b024ecc4bd280627625afcaa90b4a2a42371d30512fd021637086e3001d020e28c8517010302040428083001d2766331862c85df27644958bd51da10bb6176868d158e19d46f28ac485db2d7c32286cd0e3a1c7c16e8b6b158e0bbc36c82ec85df29b45a283011eb23e32176c6cd0c8a2d7c38f82ef00da2dac5638ac505da0b7438e866b09c6003c09d8733125624d43dc8bcf06e20e7c9668a58979f0ed40ce819307da0fcc1c881b314b228ac1a080db1e052dae366864516be1c7c177871d0cda19ac25b806d233618b44f696e128052d7e32286cd0f2a1a34335919b0c5a089c5b58bcf00d62c4c12594ab16bd2f3e32287950d1a1b34335919b0c5a089c5b5820f158a01b49618a6d15d70c045754b6b80d23c04a014b5f951e1a343358ac500da539c25c84b71f2a35dc23e4b138d9a1a3c39086d9896e19aa171ca8f05c62c4c7f046d78db21b5c0074b578b6a2a6a596c4471edd1bde5ea8ad7253a2bda2abc76b1f2a137417c8c7d129e31e441d95690bc6155c37b8ffc95cb298c68b8a2093631914116491f951a286c5248a3318fe007486a491d952e2a245298a25157e16846f049058b92172c22495f1001d23d655695e11479237e1808a5c91b7083c56a48cb8daa4362462c95916be2592461c5b518f6256245fc9ed0ce522ee43d893a90db195cb8c484181de0f0419c48378b96172400d47b1806600d49f447818ede0b0c3b946f78c920ae230fc6571881167634987610c16131464b4585944a3c2451e452d90aa20ec2f190a489bb2a0c82a8a6089b354e43c284f50f0d09ee735852d28a909760dc8176807300e4287825d007202d426c425d84f6185426e8039002a09743c9878d00760e84bf085850092187c37b937d06e2167434980b5064e1cec39e83e10c160224b4946f789ba161412e803b07425f840248039027e02cc5ef832718a21cec39e859709821314241461f8a2a00e22cec3a106ea59cc033859c84f700e428a827a8b3b01ac14f859718a1136626e8039002a0e84959806b00ce165ca1d427b89ba09743c6803b04f6167426c83b5151e3e5465b8be711a1167601d8a1b04ba13743c98a890f1a3e5401c83a12fc228cc05d8cb706e223741da95468b0b143c01c427b807609743c6803909ba3e548d880a106a209ec1da80bb17c9137612e878d15c9136601c801507422f940598ef1256509ee13d8ec114390f8e6ad8a2284f725644a7894d12a631e444088d9043714ec83c92d11dea15bc2b584d102620ffc4018893087d00e612e87930f1a00ec1d0827b18a219d401c821b09ba0c9419380e320963a9c1ba83710cca09e41f183b503b61f7426c87390a26103c316858489b3076c26c85130b0b155c2c28a81151e2a0cbad91488b0b155c7ca91b11d82287c50e8a2527a6178c9a586b90666039a2abca210aae2aca26ec25d043600e43ee827b18a21e4c3c6803b07420d0c98e873b0e7a1374195859d20963a9c1ba937d0cca09e4116862f07c6144c20591f48aaf3b0454244dd87420aa4ae0820926620dd4723803f003206640348ea707c219cc04584a0843709741d084dd064e1cf410d44dd84f63144354869307425f8401c87dd0cea09743c9878d0076412c1ba83712ce60ed400c81d70a362d5c6638aba843700ec1d097e1009209ec628825d064e320c39d81fd0c120f8c207847e807309ec628825d074200e45ef86a701c22bc4641873d0c1214d201cc4dd04f6314412e87930742155c2af803900da1abc0708279256500e612e803b098e130c28580390092086c39d84828aaf097413d8c510f261e341d0933106ea06642ab83270a164bea2abc37503324c7439d873d1c8e0f84a71808b2fe21424317933489bb09ec6288067053e142c01f427b84ba1e3401d83a10eb2155ca2584dd1cd60a6c13d44dd8c4e) (q (ReplayFast.packedGroup 6 0x13142608b0304a24da2844ca59142a292c5228a490b6a3faa5f0c69d0c9a1e4c39387410ec21d8c844817500da11941538b02859b2f84166860ca5f7156485f864708921e5c3bd87470aa252340808348a3270de4896d12d0ea5347e3278d1ea15b2f5444087530ade0de4093837287770ee41dd837d293d246e3498cef12362582818d0ad0c59402e1de8d292062457211dc3b705d22344412886f25a23bd427e84ff11161efc56b8043042a08ea7fec5db2eaa1762681cd030ec93ec61d48ffc854b29247d885ab00c22962130d1932015040e1a1820310a209841528102a4933e24617410384064922009c013097e15440448102a5ef15643298da30892434427484bea5d34c6c2b752d7ae16253a96ad63315254b26aff957725b14b1e1d48bdea5771954696500d8ec240343b152b1848e52da166c2cd05420bc2955c2f10e414a764968a76a51b0ed4a4b5267808211ea7a9c2e9167125867a9876681af035c195400980221a4c9868b69001205d44b0525981ae0202922c6a92fa148d62ac90d108921ba425f52218f1a485e3c387851e9a484e27a85cea40328640d995370f2e21dc03088d916ea29c28f6d1b101ae04fcbd98370a3630d14a4550298d1640a2236c46d0c1d402e3498b690ec205d4805806ca34346843ee9465094220cc277821b2d1d468633895ff12ae519410d8832a33f1924bc651938d321d8459a84c504ad46063298d32833f13c40cf800ea2e70bb455d4dd78c161834aff895713bb4b64277866c922b2aa46eb850b122a43d48b989dd158d45ce285891521aa43d613c860b1f5a4b6499750d5872219d434591ff15822b744a387b928ba0ed477090cb82ce552a6ebcaa91bae28ac2848915151e09e40fb80f3125a18340ec8ac70cea083c1c8968127d143263a387450cb21e5a853c019002a5bfc314860c8da71b44369800ea14b1f248649218a11b1aeca758702a073289454480f3118940ae5258a59149216d49c144179a02105c57b4fb9860247947c94fad8cda13bc3384f518dc23d424f0c9e1011609dc1b782d91dbf144c2888d0d8cda19cc25e84a093c3278419283272b8234341ba49e193c209e461749e186de0dd482a819913c2003c2e486e51c0e1cf42a884eb0ce534360b2941a9013202463e4c2f8a2a3b7a58ac7830f0a339c0d0800e93a32fb46179240913b14ec29f85a113a10d5617481b3153a3e542ed88d311ba22043dc856f161a0d54a31481d951e00e41698ae91f291ede32f87b714fe157c3a387b714fe14241a38a2b0a16207454747b78cbe1edc52c851d113a0d1c5c58a2b0ab2032c5478d0d01e62d1458a87dd1f29227628e87b7113a00a40a28e6f2f8d227676b87b71f2a22723dbc7b72cf229fa3dbc3431dae2a3c28e87b71f2a00a47378ae88f6f0d0c76b803914da3eb4169851d06863b5c5598a8f0cbe011c2b290f515520c042f196dd0f6e104c8f1489d8a3a3ee476b8a8f14b256dc784879305f23f3c074853d1172230463c885b11aa2aec19c85db07ca22727e7c565008e197ca9a8ef9002e3f3c0448451097d3ee628e8e6f2b723eb67378ed700720b4a7a7c73d17153ae62f18419083600946c48c330d7230ec41d96230ede07244a688810ade15ac05684d71f7138c6bac867b1c6135e675c8d790fba26ac4b589e31496294c5268a591dfe295c9f98941128a251c75088d90f724d8450a85211f7a2c1c0d980c90b46169c2f08f0b25ce1ea41c983f49dff1e347114eb99af2086c75c803914b21e34a2f4eb98caa3b5c1a18a570a2a3ae476fc513010135e63ee8d790b4a21945254d799af221961a18ed684371f742ca803904361e344328a4b14b2369e2d28d799b4e2c1e9b0902a90cb3b7c3ee859504361e343c980391dfe2c1c4328d791d7e28726bcc7dd0b2a00e410d8793162e3b7c77f878d160e21946bc8cdb1346258c29b8c7d05f23b944a7894d1b2220ec44081cb0ad615bc2018183015240e407e4d799af222aa583cb07153921962d28a97143a032c2d281b3137625ec2d883c305f242841c7838d0a4222d45cf87b911a63c2c4324eff9b762c5a76fcb171b761f74538859504361e3453f879314f2423450c81b30b4a25cc4f589b319d613fc27e83c322923b944aa80ef0f72367477f83f2962f1f742ca821b0f1a1e4c01c8f9526c256e48398f4f1f2a3eb458b83512466253c7508cdb1dbe2892839ca151d8229227e4c98b13962a5c7e48ac0a0ab0dd41b7819907c140d635c92dc9eb312eca014edfa5f2253c4a689531d4231e444088d90a3e2c2c8f48cb98ade15ac97982e2913b283c4eb8b9f0a42303c17c83c91b9e2aa40ed865512590b8e77a85d90262133c44e421b9eb23b7c10d8e230cb632e43ee859500720b8c7faca49162f32a450d42e38fba165401c82e3142a3b0452c8ff514a10b8e3ee859506a21cb417c8b17003e28744d18fc905c6288c7fac68d0d9e1d8c38e850528c93f2617c91491b0e4be4772894f129a3f9420c80f918f23f2265cc7dd0b2a5d9c10d4b11a0a63fa23efd3532291086e7848e2304363d6476f87dd0b2a00e465c8ff5142a286c50e896313b6268c97c87df05c6197c58847df85f245243ef8fe496231f742ca8039142a0be44d189db12c6286c65c8b11076a0f641eb800f099a288c2ce8a1f032238f65cf902d0a42) (ReplayFast.packedGroup 6 0x191c85f8c290f1a4bea313ca5305f22b04a1986058c8e112461486330d6e236a03fc1a100fd17462f18d928947037c91744958abe4322248c1b10bbd10362aa901887bf0f0c52c42d38a1604f2155c563177d04f6014813d05430d1c737413d8a22009c09e82a100c20514bd2973e854301840a297bc84ab19243cb8d2c827b00a43248d2d036a009c0308796804f009c2858b01027a0e9c12a413d894604f403087b6827b0184285814514ca04f4030850b028a575412dca2314ee410452842558a2e146431381f90101009e013813d8a1600a403081452c0e4d84a9640e3a226285a013c5190a1600a4030814504aa18ec0138bdf2e621d9c30691db1ae5009e285802904aa18ec0718061028a096c1508019004e42c41ef8589041e5bfc288816502ce2d14195956300ee2402013c2a30a1600a412a825b009201a42838da300c20a8c285825500520a8431d8f470866096c0a282ab2c3204f40078bf103fa2d1401380772f8a5dfa155c0e30546142c01482550542006431d82ab081a01847a38433028a167c2e785d1032a04f4ad2817727ee2d141698027017a5bfc3b9860f1fbe253a206c2a30a1600a431d806102ce1d6c2c4860d0ba2074cad293f68557142c014825504b618ecbb78dd4854318ec780425b8546142c014863b00c23c0431d81f705e6089c5a0947127fe11643798e9704b50956151850b0052038c030814505420aac753876702ce162428885170ba20204ad282552a590aae030850b028a0a84071952d0546142c014864900c2051428882ab1e020bcc11386f327fd0aae03080870ba234d2150c0610a2220745438ec11445038e151850b005201840a282ab0ece31242068069092a35cc071808105420d0c56542a185460184285802918921034248849501020aac3b381451ae614442c3858300d20de41ee94f5001e25e4115860505413126285959c8c0b1adc40e8c8f18922552155c2a30a1600a403084bd081a192431d86af05561d9439d97630947142c03081452a591036302840d0945181627786f30c0a021cb254d7f868e35fa0a5c7871856052c988c3d9001d1aa6a2f8e6b0d524c4258bc0f1162e517a98dc2a315694c661bc893ea62b57f451a530f85aa08c294ec00f0202154290ec64d1d75473e6c782b9043228ba6c7c6b91b1d1bc630a8a2d14b243bc1e186f0a30b54147238edea14b0ed43c3506d85f227127a7c2f9078651fa738cadf072239c44a04cd79456335c8e7425394fe094c5154eff985e5a5c3b882790d6e3b7ca828ece9a0b41b45584cedab5628aa644c2b9142d2eae6769184924717249e3482d9452336c53e4599a266250217bd53f14510b6e1c8809a85430b6c0ec82a105ed12966178eaf1dbd09ce37286e7001d095611393fe84a70be45d24247975620b2078c51304a6306432a84690ed6388c76b824701e20f7416a974503ae322482a40f184a63b5c1238e230caa30bc0eb80f11a0a1832078cc1910ca03c428480290caa5e340fb892d04e5094e12a8c1910ca03c428482a300521954bc68ed70ab21294349892d0c16094caff842b2806004a252c509005209ca078c6552f1a142407881db253911a6711878d0f6d09ce5118a9514a232a42d28eff1575095601c85090546306401486552f1a145404081f703b20954496860f0c1a248c1398e231dae1564699842b0eb6096c3c68f4f094a11642348599214a003c27b859f26b6253c899cea114ee288c66d8a50a14b04ec79b8371033a1542844c22716b53f563c68c2c983311245a08c2e81e3291c52d837b01e230644594f4b94b6285c66d8a449c7b48947418cd3834213642e741139d1e044a581c82f0e550aee05e82ba909b1d8c6b9900c8f270edc7dc42a38cb20a8a388c5a514e119a63348a7e8d4b505c20d86a51096213458e87b5175636e46ac8dcd20bd1a9620d81eb2092425c18b8e3d018a209c8524557950629745248a331faa2a1229cca7314b628c453a8fd5148d0b2e5a28a5d14362924bb68c7c85470a8c3c982cb28b24c52202c3bd14bd0d36525895914910a8e151879305961d94987834d168a1a34bb3874128b24b841bc85590abe14e442284048a734b8490e440594a2288c6698a76869b1e4cbb382cb28b24c3c151876506f21a34a3d8d3b00c21e4c26c92e116061b7459d86d52a1e1cac4278405076e0d32202c40514b50d36970872b107a21f442d8a87113a0ce429c8f8285970a8c35287931cd63d2c388834d1a761e143c18b3b0596173c178821b09b10d3615186a51cd62c0458193a92632086c1a697670aad3d2e15186a51cd62c0458187930e820d3498c976704363d2c2ac85579f2a42242ab82d29e970a8c34686a51cd62c0c98c821b069a1e4c97097671a763d2c36e8b3b0daa543c441885311723e0c2cf8787076a44ca59dc78503421e0a36ec00f0b9e1b7459d4f4b9e962cca98cc34d0f264c563a087430aca0d22989ca6d05f62962984c1a10f090d363c9874105461a947358b011606016c60485591c7e0d32983d57310752f868a48a948e4f0d0c193452d950a16d4549445ba5c22124296965085471e4c3b0876302ea1d0c3a08be100da47c415187270aca157c22d900d00523c045a0834897c31e4c0ba806b0b2213049b4821b1a9a0eaa581c7930c9a1a745f087430ec21d8c0ba82a300da)))) (q (q (ReplayFast.packedGroup 6 0x2ed4644c797215d2ed60309574971b19a42c480610d26017c2f78b8d176a264c56389d314d629f428882fb2a2e2a34aeb8fe50ee52ed634980610d1632245da8ac4991319d402f874f12762e4c6448a691ece0184b5c4ccfacae256a644c69300c21a2c5dac7971afd2e369b08a548cd31a4c33a86691bca295a334c0610d26162402f86692a7629ac56395d70e6624a45c98ae70ee23e4c35b820f1fd919a633a8cce8b130184349868b00be16243348a631562440452746698cd219d4b178dec8cd34114563458980c21a4c345805f0cea162455f8ac1157a299c5298029171a24ec2848b932a2257ea2c4c50b00c21a4c02f802915862b145348aaf14aa1ae45da4477991228520dfca5b148e29fc33481be869729245478a5d079a06fe1c38ef280bf017c08dc50b0fb9017e02f859f0cea046c0df874f12762e4c0308ac529e61dca0dfce0f023737dc349868b00be47fc55f8ac30236142c53e411b93a601845638a571326167c0a9811b0e6624a44998b9315ce23649a082f90bb6176448390648237167c50589d300c22b1c4c981530e6624d43dc892915ce2e4c4958c0f07860be46e7934125ea2dbc1f792b9037e06ac85b405f9bee47fc0a080610d261a2c33a850b00be020caa58d0b04f20ed41bc817502e205b42c485110cc638345468ac32a2e3554074834b1c1a44f408f811b08ee1184023862d2c2d38367068ded158938367798ded2c350d2e1a581f703b2083c70687331586256452a4e0d925624a4573893d272e2b1a6fbd1ff02821a549958d0b0105256e00786e104c900fe0b98e6b0b16036414d803e88bb14dc2d0845d2a2122fe4ad88be9b67535ca6a4da387a63ca43bb481b911e10fa3a4c42301011a6e28685911cd61a6caee826f1f5a128222ec061152d09062b18746828b0864120403ba6c228f40a28aad1b662a8c01d8da3077e0f041da845d103608645f88a53068a37dc3a983790e920c926fbc76b1406272c4a08d891d2230dc26f8e0c9b67368c1df83c1007611740308a97147a206c1a88145155a280c4e5898b29ee294c1c882f92b3e31fc70f89411276076c0f381dd20d2212443d8a79212e031441d85e92fc61e9440187d509124a6a6d1c03b147a051455682191b4625645294da380761174030881b147a05145568a031396262c1a294f7154636cc995932d064e46c46d14db380c201a42538c4d06f20c9c1928da381aa5704a3b4c4d8bc608643a98941128e3a4c6c487b92206365461b83ef07da137c0d890ba88bb28f40a28aad043200eca19845d12b253dc5294959932a4bd222ed43300761d345608a3d028a2ab410c881b1406272c4c58aa30bc636c436186c517e2294c1a288ad152e25647b585092dde31341bc8327064a46c406a95c108ba32be0439054989b37ac3a985bb1b6625024acc5e312b24d2c4a78303060a21546c4833d2b2e30da5a9d21b0635206e0a292af10a62f54b15803a8b0b1594864403b828a2afc2c28a891b7628f440d8a531b6e2fbc01d878d14ce2b041808b530b3e16945a88a9690370be455f881b0f1a2b040a288ad152e16942c28a891b7628f45a9cac1155a50cc63e8d8d163122b6285802890372afc2c28a891b7628f41858565028a2ab40848e1b15465dec98d82f904321a94a0b8413157e07ac2f183a314f2106c40d8153212e03347998ae310962d4ca3287610f6a10cc26092670481206e501898b0f92417c3e08b4b008622b2352d049195e35622c2cabf028a2ab40848a031396262c4808a53103629e46268f090b0a0be410c8da3158254343528aa29b47294c17c926510a6220c2f18ab504c22a8a626c1451202294c29b8aad1406272c4c5878d158254441ac943318fa0be462649018a6e00ec5fc8a670f1a2b04a888f67129e21540a28aad26c255f240dc53710360c2c0a289011e125dec55a83a39a6a0e8c57f8e6b0ec134d63b285931e65240617c8145155a14dc40d8aa30bc61e3456094332696142c54b481b8aca05145568f192a1a28f4a198ac12a220864b2e87728c4f419c21687591f6e2f7a0a2c14512010cd61d48326828b0514551881b1582189c17c8a891a6a083c19a92649a6b18ec73386330d6e10cc7214145828a189c40d8a792a220aac51e81eb15822a2408489cb13160be4a198d35071e142c54b914926963b944a785e50bce03e44248af320360c5a69ac1eb217a373a0a2c51d0616206c560862715124d84a889621057205147e44cf185f207ac40895b49037189c40d8d7f15962ad2624c2f903d64332565c6df244a3a0c71e8b3b07ae2f9c2e784ed1685206e030878d10360d4454b8abf159633c44a0894518f223643138a890b4214ec2198c4899e331fc3a98a5306f247ea624c2ab147a176427c94232c0e10b45298aa317e30e4417c8df69597189c54b8abf151216840848a03131629e456588b911a618c48f58f0520f2176c2ec80e901f210cc0d284f917e2147c2098ef928452fc64558ea110f625042b5856f0ea612a4098839320a52b2e53c8abf1406272c4c58003973e000c290481b8aca1e3455f8a670c2a240417d8c7f1282251c42488550f722b2c5518f19147a2d541db81dd10352b2e3c68abf14ce240463f8941109226845df8a3c9203581c52948db8f1a1d02313d19f1cde0d14313481d99e231fa313c6270de7) (ReplayFast.packedGroup 6 0x336c45a8b9f0ffa1ee44698ef91a3a32a42f0818b0b4613fc97392828bab477c6bb401d9a6e043432a978d01ae1a2c33a85d50a0e35e43a7801d234d141e32a874f12823a8428382da8bab043432a978d0cea1a4c06b8d37046a29d452389b3143217543a782f9036630fc49d8947017e1ee467c879d10213a7e3d28df7877e1f5269bcbff02192ed69678a1496ff292c15c8a5e923f0f1c9734837807628923c4ca352bee2a4a3abca9b2a1628a49488a8c8c13424c53a451b84322562086c68b021a1a4c06b867509e61d5c28d86090cc70f0c56346098786275c4cb8a0f156629645218a7f05f25a1c1e0802d077e47cc06286bb20e1146e345869301ae0434279875700be19d4b0b851b16fe40ac4e68a428a371a2c34980d7021a585c27987570cea198c28d84230c121454040878904f20de45da4757906e2afa28dc6750d161a4c06b810d23fe13cc3318653209e183c0ea87572c2e146c41bc03b14a628949b28a788a371a2c34980d7021a47fc33a86630ca6413c30781d50eae585c28d878906f2461477047898ea224ec4a38b930f723bfca2e4757876a432c65e451b8cea1a2c349805f0cc6585c5bf90d5205513ce3cb965a821b0434329868b01ae1a4c8e1959b2c5e19d427986031bee4b8470f850783b611e6722860e848f28e491b8a6283cf064c0bb410d8ca6043427980d700be47fc0a986930d1619d43a38349007611e430784130846141c28d80a1048e008c0f38a0b14ae2ac453e8a9b14822a3417c81dd0a3e22ac4588ae718ea396c95f8e1524e22d920f3c74f12823a84b0789431cb6250442a8ea100461ec43ab851f1462079c75882f9257e49c43d4475792823a8428f8a6e848f175474f8ab114820864174851f048e08f2283c515185e409c69b447980be1a5c8ff868b0c12081c71f85070dca11145a1905708f1141e00a8019204e00f47f885068bab29f416d8a4688cb20dc3c4803c821b13cc2ac85650ca61a4c02f80d723fe1a2c33a8349123e24743a1810d1c7e413c209846508aa108c040813f0eae0dc41bc92010a3e2e7c75088d312821d3c77c85d48eaf19d41da877d0efe583427b866706ea0de4900851f11563a8457389410eae542a086d2e102193be60d98a289c5725044148d5e8a0f04ecaa544f381ae017c8ff86950d16194c4be855f085a0d24827860f0a12143406e81d50a6a016c0b48d0b0a0e11e4a01845109e619ca05cc0b90209247e48f8a889c3b0ad4544410d8c0637dc70e810d14d62ac451493f1076e56ea086c2e90e9e45bc4a08a63142e20a442a82191abe0cec08685209c3b28bc5208749876e52545094517957e299ca958a24856b2a345428fcd14b9035e28b805f23fe1a54349868b0cea3a94a7b804901ae4cac15a86531b5a30bc68287490b2a1e0c8f680810816103c8fa847d0e7a13e419380bd1df238ac70e4ef9951a0bd45374e2b88ba168451a8a711d6242a42904e1d8bb2235470e8ea10a4229e270ec8d511ae3a8472d85211d6228c26d6c1fd11c23e24a7f82308e931a549958f370ca6017c8ff8693185e34142e7859509e2139c8f6874908f90ad637386e50cca00f41ec836e81af194c75294f70092145c02f91ff0d2a1a4c34586750a0e0ad41da95391c5615642af8e3f1b5a035c3048e1d08f938ae0248675266a120c28484131bee147c707ca7d14b6525450c4df791563a845738941294a1d3c9f842b58d161a5428b82b50a0e3a94a7b804900be47fc34986751bee38ac39e8f8f1c1d38ae3a0965b0f0a15646d68595242638fc0cd819501ae0c74190817681af183c20984230a3e020475080d712820de43a895909c1f1cf43bd93350b9612926fbcea529ee012428b878729221e2c39e86e70cca4cd47d4823103b230ba15acea529ee012428b86950d164c9c9948609185e141c23e840f08a23da415a45078a0e139c15a4d058a1e14340404b7f96fe1ae43b8894d12a22f5472d8d390e9e29025bfcab10a5a4e0a334c1bf1581145e33486952656321c6178cd500be47fc349868b0cea2dfc1da913d1f2a145c86f916496ff44f47ca85cd0cea0dc41b7813f027609dc3338665010200f420784f70e9e13e45bf4c8784f207f45dacee129fe41525c6caad14c62a4c51c8a2105d2402a334c6930d1619d43cb92bb0cc72d148ec836d0e9e5a0c4a0894710aa1ee495786b92ea6298a2c4cc791fc114665638a6b2f162a3228bcc872a910db655893f11b1a34120dfd039152d017e02f88ad037e017c28585190c76144403086930d1647fc34a86750f2e386c3a08517010207f4ad9860f08aa405c35b866306d9017e2c4806100be19d42888e0f158a29a4a8393328b130184349805f158e2b0c5358f9908ef1444a8b434b958e5d0c5cb41bf8a161a4c02f86750cd22e340df8ac314d2295453d8bb5144d06fe33a869300c2017c5c685890c7606fca9d834b14da29fc5158bb514b10d2e03b95a908ee29143a780cb12823a8442485272972366a0dfc68b0d2601842c48e0d00be19d45c685591bee0d2c10781be9c1b1e5c5b8434b958e545caeb87731b1a542a0dfc1bf14da5e6c53f41bf8e9e250442a81bf0b5629741e689e4837f1d3c4a288d912762e4c4a081bf06964d747b64df78b1218ec319845528e23c025dac0cb1c552e3633485890d261a2c02f8b8d00c2)) (q (ReplayFast.packedGroup 6 0x3694986406596b229845368213175228bc0328a630432297453685ab12de279c42a8d892d3a267ca2880fb01f22d9461b4ba994ba49fc7608a1680cb29b45ac806514b9267e531821914da2d144cf4b598a12084a4cfd71d18f924062d29035129e3a8475c851e842700a452f821314da24048488a16920300a41098a6d14be298c53085e3120216949b08809145e2914b218bef0cb2299a480ca5d14c6298452d802914be084c53685b50bc631f44048a45133e29ac15193612ec224024cfca6d14c225bc4f38efe813b168404e93f2842700a452f8a5b042629ac5318a610bc625bc4f389af133e2ea47f1879114ce46a4b2091bb1282250c4a2894708323a4c6c48e5b11b21ee45a5906517ee28bcb8b82e903be1af435d821919e65cbc5ac8c36a0cb15942ac8a1714ba06cc5ba4fe38e8a1d0c2b285590cb2285c52e96410366168487d499f842600a452f8a5b14c2298c5d48343133e28ba5d4ca6b0052297c52296311fc637ca4cfca6114d6178c4b789e7135e0d1450b821920e223544a094891fc25902109ca6514c2084c5228a5b0052297c53182a314ce1e342f1896f13ce26bc42690650cea2b8c50b8f4b02a6032c0d98ca91d422ea42d3899f211a106c973421394b6298c53082a314ce1e344b789e7135e39cc5fc8a2f142e06cc174908d1d263a844148fbd0a42147c06480c108322dcc92b92410cf6084c90c508d90e623541f994fb0bb541c6750882917763ef42908d5901921f22834c7290c360cea832ca670616298c014906514da4d8497091cea0cb0c2c3c6884d0cea54345308f09145e414e2f18c489e471694afd4df394c6299c2f78a6b23520e4456f8e711be625044a18947145e3a4c4248d891cb61ee49b0975907220c2c4b789e7135e285c6ce91a325c20f047918e391f1e2b5a827cb931cf5267e2d785a3133e29b2822c4e1056e1f42820c2e912de26bc50b93f31286251c81cce5b0f723ac40d69474a04f15645fb80490c8e1124009500b999a1ffc2b583fb00e904de09b8a649e1b107c78685009fdb298499d8a6a80eb15bc2b58f7f026201d42464fe394b61be44a0893b128a3a8443d88d90a42147c20d8fe10ade15ac052815724e6176409884cf0a02229c4024fe18b4a16845368d3b14b931b663681fd1a093f7eb1496629f9b19ec1c681ed239109a613487e09f9316c4b674fb78b624dca7d4c2ff018a0c5a411c82304453e3e7d085fb0bf2079420b4af98cf619e437e8cf325022be27b5c2e919e64a0437787d11c2e3ac27afc78d0f09026604c85208e9700cc3a54f01ac4655fa718c0571c610b2e3b582ca81cb03945314effa35e4eba590c729164138e62f1908c9af30a8c9104aef80422bba477c5e311dd22fe36f88be9aef0c0489a42658dbe099234dc1431ebd053e0a7869a9a871b347b843b3836a0eca68ec6df0cd5053eb91808281b301847f1408181b2020209fc13f0101050e0a1808081ab035404041498292020205dc0bb010102d605a8080816702cc04040a18142020200bc017029d053600b814c820b005c0824015802a05320a8c01502a13016222855b0aa126a68ff8fac923f14547d647a1945e299c6028fd28b9715442e585c9094916de0658c3e8a2b1a4c06b8ac3156216dc53e868b157e19d439789311266396c46c85150a1e394c38186b72e861e842cf974a8c3b5d0c35b95ce8a2b1a4c3458abf01ae2b0c55885b714fa1cbc4948b931262396c0db805f23fe054c33a891f0c3a1c1435b8515076a573a28ac6930d162afc55889311cb619d438286bb0d7a24d43dc892915ce47fc50589d31326054c1f983ed0a2a295c1c689a919e9145635b81b70d262ac468e8c2f0a2a36b268ecd1d156130960fe8c2e8c3b19d4345869323fe054c02f8ac3157e1cbc4988e5b12522e4c48f8ae71416274c4c98c250d764b9c6a1859f031a062c6bb861d067935de3498eeb076a34744948ae712622c9c4958e39041e186444182f914ae23846174c258d261a2c55f8a0b13a6264c8ff81530bde19d4561805f15360b9c3e48c2525ce169c349868b157e282c4e9899323fe054c2f786751586017c54d82e70f9230949738d438e5e24cc46c9272984b1cbc4988e5b0e062224495888126fe133c2688b8f0bd617a42ba841f0f4a0294649491f957e2a6c50589d313262b1cba1834b233a247c382451586f224a457386930d2e1a5468e85150a2602040fb8d0b04f21bb4612832b14ad34764948ae712622c9c53592311a36187430c94fc8b6f14240db450f895e394a0dbc69300be20b406b8a8d036e28a46a18c98836f1a4c06b8ac300be20b43458a9b151a2afc5588a0b13a6264c8ff81530cea1cdc4948b9315ce31d48a48e150b6618c478284390b8a502491881b701ba158421685350a1e143402d81691a1602020dbca9b125231d470a84390b6624c472d892b173e282c4e98a7d036e4622283c5b72511035e33a869300be035c0868d37003a141c53e8a7114de1d3c2d0894511b25eb4583cd571431141e283882d0e9e250475097ad054a336c50d82a519b6168450e482d9536168454645078a0e1d3c52b8a8d2f5a5e4a283c9411d42141c52b97ad1059247601d891c8a0f251446c8507160d007669b810d0caa035c02f91ff02a61a4c345978d003a264c55f89d31416295c54d8a7d1452) (q (ReplayFast.packedGroup 6 0x2d6638e8abb00c22a546b385a70e3a2aec0308a951382261c5eb89d50df206cc6b387330b4624cc49a85bb11b21ee403885e12782439238ec13d0e5e24a45c9938d12562f545eb8dd31e4e1c724e0c39517b11c769d385ba88cb1e44a33892308c917262d585a113810e1e197888285a71684495892912662f5463a88d90ea60a5416943578b923dea169c8810a7a3a2c2ed96a3110615bc0be80ab19c20d5ca61413d9556023e4ea813d0daa2aec35b83c30ee225345ea95a113aa023c1648ab6827b023c55b89d5070e2aec09e8a95229225345ea8c7f0e3904f64ea808f156e190409e838715762d645118ec1150e15543a382d305920d225acc08f156e04f44ea838715760f0c32082ab048228ec1a28a51258a3df209ec08f156e27541c38abb076604f4ad08a951623404c49d471d859229421c3c9d5011e2adc32086750f221c7447d8b59070e2944645952b144523ee3c8814b09ce2c52047c73312522e4c0478abb190223ec36bccff150d023eae683510e6624cc46c892918ea24ac4408bd517ae018454a87532d460a541ca808f150e168431885db0ade1f6c588408f977e1ccc4958bd50ea62754ae68c3f0dae0de42cf9419011e113c7b74bbfab9a018454a873312562f543a9839506f2275461f86d7126623644948b93110217642ed84f903560f94625800f177e113ca5a84f698972f5c157937d0b76049c2678570987f30fc543873313aa312c55d88fb19ff144454a4c4b8daa2c7a61fc73312522e4c495888117aa320455d8061152a1684ab087530ade0f641bc929291f71694494893317fa2e4c46c8e8702aa2f5c79388fa97af1a045504bbf8b3e003c2e494ee91f71e042dd43e79be214ea1c3c3e714760e1c17d88fb1c3d0f9e1f38abb2c9e2efc54343e793aa1e4432d838705f60d443a9894113aa19d441d950f0daa0f9c38f820f05ba592449f4bbf977e288c506850914ed2efe9c389d496b7363464e4adf900a4a6a566c0cb013104f6030802907661f7409e88ff80ee01922dfcacd185d16ee55086832aad16de2df93ac816f02dc0cb8014816f02dc0cb814c896317642ed84b119fd0a3e35d86fb11fe0a3a2a7cc4b0d864b4a23cc72f17ae3caa186c5bb078e1dca126c5e318162f544418bed061a1d42109c4331c29038e43188d280cb0194323847900ca038c5358213049a29b45a2854f0892434431986b7185e5a0c33a90a68a9f285c5ac854f14b601948d485b7204e2912126c21300ca534c532421388f2084c50b40e388f2285c10980e308f22d6403285590892004c024824d16b5038e23c87470e861e34536855901c511e603284792c0e291223ccadf08f229ac17c80650aba1d043c68a6d168a181256fc54f14ba11e453582f916b2299c52d806512de279c4d790af26c21e345178a6d190216ac57a8fe488f30be41858b5914ce153c52d89e7135e11e453091a92c5e2b7c61f8e1f1282427caa6447985f20c2c2a78a5b2c5e1d4c70f894103b63a8423c4b5980ca19041518a6b1bae2efc09c8a451d762d645368a171e3241b45174bbf854629ac0328bbf059229125dfc06516b2285c5308dd7054629ac5f88bbf145d375e2b28a1716b30a8c535854f14b60194164978e8a9f153c5ac4213842629724d2c3491349153e03282ab145e375c52292e10a9e29ac5f8962f12e229822a7c06516de0aac51782a30f1a299c5368b4505d2189c2a78de28c4f2dbc2b186269bc70f0c03282ab145e0a8c53382e91bae2914970896f13ce26bc53091d11e9e0e342858a5f229216944a889551b22396c3dc82151ed5375e032960716b136961e081a707e52d6650b821316b12dbe2af8e748a9f13f435f8e5d16dd081e0e982068243378c4764065824200a452f8da50a9e235463c80650ab2323652e85a12ad101960908a5b1b4a285c0148a5f0a9e235475088d317aa323437c81b31bae29b403286530bde1d043c68fec8a9f04840148a5f191a1be46d28a170366375c53680650ca625bc4d790650bb617843a085a70f1a29ac6f988b51d421ee44a093a70ea60e4c2a74df3824200a452f8da5142e06cc52d85db0b4229742f084f900ca194c7a5851f08261a126ebc5a51c423c8a6d2c06526c23694a7b8a449b4b0194329812100520c2c532810d1bad3236090802914be296c4b789e7135e299c1518fe114d6323408497ef14da31f4001894c991b048450b802914be01947f08653191a156475d8ebf14d932360908a170052297c7f090509753194c6204137afe23102090c065026e04842af897d085a194c98e8e4a8243298c0908a2f026e299c5228ba92bfa29b25d4ca4525c201945d4878d14d658bc4b84ba9acb6019209bc065085a04da090c12116b3142452e4971a25e387a090c121068e285c109cec114da01849678a5e824325f4032c065042651ec0908065042629844b8878d1be659e45224971842637e4090c065024251ec109411382262502090ca610426157c5ac8a17024232345328a4523a225c46f988271a6a303ca36412196b2285c5338a6314c228bc03282130f1a29ac9f993510432250441485091abe01040904b5994ce298c5308a2f00ca04245d4878d14d64fcc8d4821916b12ea61098a6314ce157c3a28a65145e042453083490432267c53593f323522d664e8894303d20acc820499f9a6a) (ReplayFast.packedGroup 6 0x33fc03086bd11aa234c5ea8a950e9e19fc33e88811d4227fc4c386bb06a2378c543850914ee4e9c290851f2aae33842d3900a9bc7018454a85a107c5181e62a8a22889f1adc58f8247185e18b4317844f0c0d31565288c7f128a251c46c87b90d6e0e440d994bd07ea0ed437f8c550f152f868a28d2895f32ad457c8ab91be22f846f18df314760f0c4e64df3848e5e5c5284df197c20d1cabc92b51bc715945f04dad980e357a5f0ca2315f255e43b587971d8242fc5434af997c22be45118ec10a122a1a57cc027152a55e41238be10b4a1afc36086b704820aac1a28a3b14a22be417c8aa121d636425f0c027152a1afc3608a771b5a2a1c2d289ff138e2f841e1894f129a254c6c388c518f2220446c974b23d203ec7ce856a9b5b55e435b8bea95f307ac17489ff130e271c5f083c312a225547a78e5b0f720e347b547399d4e340a123c2470c8e55e2123c64715562aec35b87390f1a2cec6b782470b9e3d7c1da95390072294417c8af91632197c51d4af98e721adc55d8f5f0f1a2cec6b782470b9e54e401c8a51004e0ed423989ff130e271c35e84cd10aa21cc32f8dad14762be48294473906e2a5c2398a88848f191c39c86b715763d7c1da878d13f2019412380f11be22ad443ccde310f137c63238aaa848f191c55d87390d6e1e344fc8065048e00ec9238de39b6e29441bd9654848f191ca878abb0e721adc6b7878d13f201942cf80270cbe15643a283491f621424123487994765d4451142479a060de46f18aad1442091c0d988789bc75954b5b4dd7906e2a5c5448a5308e711cc7124d75866e490c42b4b1b949628547128d75163536b63298aa09b170deca3f44a381e62592092c3450ac604942514cffacd62aca39ccab50ca654043238ab92af21adc55d8aab0d7a1aec3238aab0cbe28ec3298aa127e625047499103128e1ee44a18e5b1b1220a4a8791bb082627fc4c389c70432188c2198eb105d23dac12184f9076a01043c2873908f5331eba18ab0989718ec3054c0d8d9a19b2598c4190bf9139681a8d8b186504de21686530abe120c23f84e5026d26e635f85b91819258631d9234874f39ac1d38e6b040a0cac73582050b262f7c29986108def2584308452b8b42402431844fb8b4613ec2ec407b80d61a9c03d418192fa29542958a4b1b5a060452b8a2d12fa29544e88a4f142a26e437b49f98f061e141eb835693731adc52a8a2d1ace167c598878b251a294a37bc219142a278c4b589ab0e6a24c44948b2715ce36543128ee70e5217a4834833701d60efc68089f91acd14ae4e88a4f12fa2954516806107be086450a873312522b9c19e80f321c50606516897d14aa27445278219142a278c4b589ab0e6624ac4988929126a2c9c5c98ae70f7258cc522852b1496018452c83df13721bc40c0938d14a258fc9c0833d0d6e03bc37b8cc7149914ae4948c7515ce295410c89e312d6312c52480f3252a370c2954c4b94aa4fd452a8931164e24a45738c4b01de03ac49a87b912562e7c3a6821913c625ac4d58cff2c7e0cdc39483030c46365426f8dd70a12291a6ebd3810a42436c085910e99ff0ed41ef871314a1312e10c833d06760ed41ef872927ea3bac6ca49d192fa2954625873312522e4c4e8914914b1274650a897d14aa312c67f87331bae29249fa8a15145a294436f8eed076a27426ebc92918ea03cc94a8d4b12ca10cc2cf8a591bae0ed47768a509baf03cc19e820f258229426d6ce6114b133fe4be8bbd14a9312e4be8a55145a292c8ac8bbd142a03cc52a806114b226e435b83df13c625ac4d5937b28a20cf43948305041e0b04399892b125224d46058b9318ea16f43dc8e7b0a7e2b5c3e884331a0218d41fc97730c7a294c52682e90bf24a0470b49d1a1b2525c529497d869228544e8897c976b01dc5cbc7dd00c9274632387470ab229241528d5a92fb0d2450a897d0052292c4e88f5d259e29224e8ca4f069228545168b97149215644e84b9792fa00a45da8a4a92fb28b45278349142a25f42af89d1949a08644b589ab0e8e1d1432c8a5305d2590c52c878d14ae4fcc4e886771286251c0f482b3207126e63b583df172d1bc63b586f083bb1be453b8a3b139a0e443a989470f724ddc0bf8941109224ec4e389ff130e06c417c9687241a412440880c503ba17a41c897e31a02201c4dc4bd794b22b1c5548bd7158126a661781fd04f236b47bb89a90de930fe1e195792d2e253c42a8d89155630f451d4bd79ce2290a378c6f1149d2d66afe8aaa900f1af440342d985b2570a1c4c6772709099e1c48fb9110620ec4088221043e21c44308941108a33a41ae8add062a056c133867d27b10986004826093ab28740658a708e3b37d496e45c98db604f69888786811f04f455b808f14462a842e48a5117e24d8451d45c9827a2adc0478a230aca275432c9796811f04f455b89d5011e29dca3d8abb0366172438e85a519fd1c7609e8ab713aa51ec75e8aba8b9304f455b89d5011e29dca3d8abb1d822a1a047c13d156e172455d808f0a3a00a48488a948b9304f455b89d50f22300c54385c91ab504f65ac813c8b77076c6de413d938216ec047950f027a1cc44988b272c4624ac4c389d50df2000c38e8a768b772f5c037807100e616ea38ec08f0e621c7455d8061152a543c4c38bd705a61f625dfce15150d))))) (q (q (q (ReplayFast.packedGroup 6 0x24b4349884b92ae182c4ee86708d0b159411d8f950ca6051463e894f12a63a8463c88d914ee2a1c2c4c51f08261764bca853a8af73e5402483558ede2c243b7894f12a631e446c8cb70bb6176429d84f9086611f4209851f220908ee5da81bf8ca600e40df97dd004d06fe329924523020ea40df80390c1e108c1959259028a096c57c94f7009238fc97b92d7191d06fe01c8653248a096c8c0815329ee07f40ed8145007201946178b45037e57644a7895317263a3c63c88d92ad63cfc7ca8fa70bb632dc0d995eb0476287212dc92d0d26091eaff860b25b210ac211808b13d21c720a2ca43028a194c1238ac11576096c305860d085615ec2c494f70072418c0248a2b00ca57fc1aa94030ab2004a2c4ca43048e2b040a28653157615ec174825b0c1a076c30584230856094c52c91a100ca4c4c5d1457b828a194c1238abb04b618340ed860b084610ac1298ac70af629644ab8b5500ca1f7438e457b828a091c329825b0c1610ac30681fd010615ecb038cd523b115ee0a2824715821e5c87385591351096e0a28247157619d4086869300be322456380490e9e4bdc4a08a8f1f2a1622129c65309e61a4c6204247828a091c52c8c5f028a091c52c94f7028a091c52c813900522a741518ac714fe2acc37c8653009228ac873949b0ab2094c290851f017a104c89b868508fe1414220932b2b1608140fe806d027e59ca129c1b3158e283c4cb8b9f1d42234c4a085db0bc24e9c3a98ed10b460e4c9df90e4848f0a8c56381450722091c63f89411cb228ac17c825a848f0a8c56382f9048d05162bd8a5904a62d4c2af8bd705461964563839115522acc2f18a4303d64834b71884b08261ed459381451a2201048f14bd796a62aa41298ab30bc6290c2bd8a5915762f5c47688f91b7219d461480651b2a1adc624ccdf1a0930a62bd807697af290c554857b14b2094c5598ac103d648fa5a9ca43155215ec52c825316a62b1c1518ac11566178c0f58d9305f208644418c49104a08f447886fd1b292d4e53f8a0f132e275c2c24ae998aa4fca2c2c1eb072231fc9e58e1f12821a0c17f82fd10922d4c985425384a60a8c563857b14b22aa45f88a4284a7094c6828abb148615ec560858517ae191c03b806504f20b543ad94651ec64cbc336842903b2415c315c62b2845094e55d8ac10af629645218647155207ac57484490ab230a431990310dc2094c1078c77248204044138551181e01fc0cd89a12a960192574ca7f158215ec52c8a43155207ac507899713ae2a3c574810905f2558c3ee8a9d1f2a4be46438ea110522124585851f248241241089218990f4be417c8a4305d207ac4cb89d710e6235467985db25a213fc27e8c87071a0f9437782151ae9321e17c8a4305d2283c4cb89d7219e51741e483bf104e1f448ba4ae995822ba452c4bd794b242fc5b790af15d328ac57487dd00ca0dec72c887320012ba67ca95b88b0b2f5c2bdc5850af6581c81382a305922b1a2bdc5852c0e439c547811b15d215ea2c2cc870a121612643caa91566178c52182190b0a321c5158a0f132e275c53f879300ca00e4563907112821d4c55d837913c1321e2ac834519fe43222c2ca431566086455485e3190e161467fc0390f2601922c2c3450b09321e45690e698ab53644a04ba3968a362a4d4cb710df22aec95291d9185e26a41cf8c8692e3066400a48b79a0a09e457e8d0a8e3b19b433884ef0941181e35b8af9240a18b222cc71d0e110b561b78e4720aa0b54317425b8aca194c75d8cff0ca63aec1c88abb2052076c70f4247872225c20b1cabb191215946a38c3e822f11248d58f47022e42c460241118222113c54341118c0e0444030936107c616846fa8a1c822328ec12d8c552c0e37c43a682471c42044433a950114a22e8c53b4111889e3154710825b2c0e15946f88ab5048e1adc72e8aa10222405c9fb904d29c222dc22c811d02c63bea088cdf10c0e01843a789411d421d34227825b048e1adc550901727ee413422384130a3e180c7c28df31c7e044272ece712c0e2942710cdf1156a096c12386b718e6581c5508e7114a131ce63993f69beb01849678a9493ff31e44ff4df38116021c2e795c69be31adc123825b089e2ae43038d6f1ebe068485885ce9bc7477429d4cffa9ee296267ecd6f00fe3d7a639c42d1a0a074c3074c559bc6181a069c0f30f9233843f387d1239a069c18280d3222d27fe29e909d19f921e62788d6e889f091c2278da08c0f2be455d444f84b62ad457c82471576181c1a383450aba28ec52888db1572113cb2489cc8c0f2ad457c8abb04b61adc51189ff14a2181c55c8f5f1faa21e41da913900c927fe813825a90f3096c55a86b710e22f5443c8ab927e64344550487995f22aec12d878d217d096e55a8af9048e1adc67f89ff15721e347af8743076a2aac62a8c7320ba27e403288790686096a639ca87156a315457c8cff0d6e27fc55c8d6f0b3e0f8a62acaf9156a33fc4ff824715721e3490f49ff95562ad457c8cff048e27fc5288c55072231fc5118941109231cc1208347147639c46e7912f154131ce57c8ab519fe27fc5288c5514464d840ee49ff848e27fc6398a2293ff2be455a8cff021227fc0d986b70bc2176c37f86fb0b3e1d3c3c58947076a1ee41f949ff91ba1ee451189ff196a01924ffcab515f2) (ReplayFast.packedGroup 6 0x2d7e285840c922b1424206c40d04aa05145c58746881b197c0a242eb84aa051415182eb14fe2e1c66b901914b10bae55d814505462b1c32d86f9046a265c4eb850b170e28ac2068b5f0366296405f839118fe466449d8947168a0efc17c87b91c3e0fd467c82eb122a20fc9258d92970f0a8c0a2825518e12d7e1518ac7081a5a1c52c440d828a103487342558abe051453f85590aca1edc66b8a5904aa00a48734255876609525acca790cee29ca5a9c5e315052b664e7898f15b101fe858807e96130ff42b5853b0956280426b8afb883e411c21f4af98f7a1efc3ff8af7095a12cc94d852493bb45a49a18d5e919f1cbc4958b9f1616394c6e692189097157c76a47238f2e2dba35ac7b70f2d1a166ec8ac68b0f4844007436789fa168c2ec42efa71e30ba0d4c72f170e1c2a057c36705de0d9c5608ac70cee2aa433f867d0cea2b1405781a90e5e24ac5ea80ed18fe29640fe8082835329fc5638a0f132e2a743978bd91ca624ac1c08395173e220467087c90a421ffc44481a8815f2b1c33b8aa90cfe19f433a8ac5141e265c4eb842d20ce187c62086111566290c05781db0e5e0ba454e893112662f6472d87b511b20e5411e828f042e3e9427e87a90b4e12c21b3c5870f320d9c55480091575160e33a8e5486cf161c3cc836714fe267c55d43678b0629b418083668cd3169c939436795822b143428e530e5e24ac5cf8521125231d449887b51cb62204441925f0bc617d45598669089230bc8448a4306ce0ba497e823c8cd32a744cb8a8f1f2a38545b38668860f179c18388108d0b161c3cc8afa8b0f160c536879914b2558c989858714fe2aec2138aa9158a1ccc494892b1102303c1bd831518ea265c28587d920ea2a7470a8b67102219a6500856a8b0f29b41bd8ac50e6624ac6078315018a161c5548abb0b83195c2ce458794da2b14399892b181e42646728a0f13ae2bb469e45838f322aec66183a314fe2b142c18ac115521cbc4958b9f0a42170405e892915ce24c472d8881153a283c4eb8587014e031406080a51022497c52c8a2b0ade178c1d083270682169c2d1836724e24f822e0c3a314fe054c0668f33074229622c3ccc307462aa453f8e53153a11c41a88a0f132e275c398892b126a302c5cf8c0f11021ee47de8d4f017a161c1bc87631a0605a468585c11f9a46dc2bb45c186f20d443a68a0f132e29643dd8c8317ca0a345e783b507e65574467458794fe353c05e8731126a1ee44958c0b1ca6283c4cb89d70b0e29641d08c830ec6340c0ed867502d217ec5f285e7076a4f8c90c4587981e2e7c6058fcd07920bf490c851e8b072aec3cc945f16d216740049465166a131432b825688e311c43b045778f5a1f2440287a507f64a6a244c1eb08623b1c146924b22e910c62e087c88643006438e431d8bca04bc0948fa109122b5a033c117028a1e5c033831d0ab242fc6db8c850d460b946768c7d078606cc874431d80ce3e5408b81450642191c63285772cbe0c747608deb017a33b41bc8345064d0c860338f95022e05142c1960708620c822c1c6a318ca31f4760894f12a633b47508c7911b215942c4443180ce3e5408b81452c0e438405c858315f210c22c1d60721c23e540a28e3f0b0640c435b84330ede46d49ca45838c5a18bc22180bb045a4df413b839f15f902e69bc964080cf1e5c08b814500521f743239607217e59bc1ee86690d6e2be4041862f0172075c11594830cda256c24c85870b061ad40d18067037519a60a280e70fba01945a28c8f129a25545ea87b907120e04ae240e79452198c546877101e6253c07388551536345c5cb4577828a00ec55f917100ca15dc57c866913c20de46f54669805200ec1904577828a2ab451e8db1154510aeb4e86c5078a39e21aac74f192e24ec43d856f0cee1d3c49d8b9312823a843b787730f021afc0c28ad711320d54255841909190d568dd8525014a3e82172cb5f05ca16948ef91af15250c767ca87231c0625345ea894f1d42148453e93f314e50b962d28a968477194c08681be83bb077454941178476058c08b8653028a25f41a482b900ca1f7417281bf01ae1e5c9cd42e5822e058c02482e5028908ee0b18049022e051411d8af9063a00a43ee835500ca2d14570894f12aa21543dc84232ca60e04b444423944a345c544431d828a08ec0b18049063a30fc1aac65323550c760a2823b063a2a542da8a86864350cc334431d847605140b18ff885cb2be4329879720de3e541aa423b8ca6045c0b18049028a08ec3cb92f70e821d0c17285950846019471f91610886115419080bb0c16183c8ff831d26fa0dc40bb819312b5108e89e84232f4d0b9602f82e50105108e7ca857686430c8492c91ff0c1908ee08686530c1a182c10281fd0d0a10ac03684232a0a08ec995836d827e0dc211dc117021a0514032823b06da19b435b8cc48d0b00a496c94f0847701940a2826306da0e0411d92af17a6214a11dc3812c2228e435c8cc482c7045c32981630476581c08680290c1a182c215842319aa1c74aff857b93d2022c96c423b822e322408b81630ca6043401481bf9096183208bc653028a06fc11d89a90af61a1408b86f11476045c5ac803a822f3d7432981168d0b194c4d48af92266253c6ee876e8af7051432981bf047626a457c857b0ca606fc11d86851353)) (q (ReplayFast.packedGroup 6 0x31745248a8916160be4773836715b63a7c19b46ad8096292c5408ee716160be47c887a51bee38d2293c13b22490fae1ec837106de0f9c770814302762b8c3358f370ec61e3436786b704e2049c776806102f22a643b38aaf157a2b8c03683f71cd6131453d8c2f1516012c2d0898f139e01b425383eb154a178c727843b0a4e207c7488ad71656226429e848d225622e2293c04b0b4223c447b8d89173e220446c89110ada41e48c4848d199a385a1f5cd330c22195c0ed8a3f05d2086411e8827110215ba1f3c27904e2050c09d849700d90c3e54b82a31531094e5ab8a8c836b227c24640e38542192436f8095009a018407181b5151a4b3c54d41b581c6192436f862d086618bc107804d00c2094c540857d061e292c0da89ff12810c3e0d98f1d1802167c1da8eec836b06d454b8ea50e9e19dc548425381c6192478d804d259e094c65b859f1dda0ed44ad83d9292a0192129d2cf0c92234c5ea8c7f14920d0c0da8a89286a4fcc54140e38c921b7c3168433009a02540308a1b143a28a42d080e307ce2852071c4330c924c7c0da8837113a22e45ea93f3143e118408140978b423c7204ac62d10f233f2048ca9b14524b3c546404d8dbe2faa025c091061e012c02680948123012c02680908097276c60f8a0700964d844ef40938f1a37e2026cc1f140e012c4ef809306860d1c4f189db0a12013204acec113dd024e02589df183e3b5c5034091a59e27ba039c203064901c609f806c80df3744027c1f51a09012e0259120809b02440498acd13d5012e1f58a0b04a6283c3c680610546280c04a8093012e038c35b81111ade167c025892f0cea40fa025c3eb1416094c50780e30d6e3d7c1da82a302221e3404a807300e201bc027804b009a596c1d1899f1a6a554c4f389e306f20becbbe40e387d6282c1298a0f0f1a0c3c0378071009a01cc025804f01c628241518a0322fa244448b8d8911b2149c6cb95528a4f025c83792d113dd094e0378071009a01cc025804f01c628241f58a0b0546280c11a876b0d7245f44868b930a4e27dc08b850b04a627cc2d2935a8a4f01bc038804d00e6012c02780e314120fac50582a314061ae48be93b512210fae2938a032d46234c46b8bd51cb64fcc4fb86b31052149c32983eb0d591ace2938a0300de01c402680730096013c0718a09012a024c04b887311aa244438486b70d72283c2ee859f1ae21e2a356ca03012a025c38586750c19149e0378071009a01cc025804f01c628242938d852d4a0de41c083b513ce0f0c50784650f221e1c3c28f372425149e439882900de01c402680730096013c071969914110fae0ed90c681c701cc038806f009e012c02680e32aad08fe31e8b6f18e61c34833411581b6491469940e3822a038c503823f13ee0fac501868b210e076c35943eb812a025c359873103b624c43068e5b0d5908fe0718a070a4e282c04a80970e6e24c472d823f2322280a11fc09501c6281c04881150e6e24c43da89990485038e293823f14160254039807100de013c0258097009a0b2450180e32aa619dc8d9870a81c7149c505823f022a0b241f589eb01c65a8a1f5cc730dbe094a11fc52714160254039807100de013c0258097009a08fc50183eb2aa619dc38589e307d62444414917887d70fac11f8a031226149c5058115012a025c442860d0d6e19d474d8706910b244c08a860d00be276433943eb822a08d44bc83eb06b618ba1f5c913022a3d0211fc23f022a08d48cd897906b508fe36689e30a4e282c08a807300e201bc027804b009a2214aa9891507d608fc4ccc20f23350fae1bc80950126209c3da90fd10ea279c76783b507d52456026804f00de01c4039804b022a2214aa986cd13c6149c5058915041e08fc41390fd13ce0dd459f866d1e6a05044ec423f83d60254048823e922b04548cd491383b6149c50589e3012a024c1c883f52cc221ca442c68b18191ace3988b81218d149e29389f7022a1a4c3058413046a1acc503888511ce31441d38e5313d5239e496825b1332418a442c235022a149c4fb86b30b3a1a4c49689a912ae018433687b78d9a1e62359c59d05461e3435989a90a16045a359c6930c1624b401c97dd2591149e60f8a070a4e280c04a80930f6e00e44f386b307e636141de8379110a0c3a359c115012a024443988751052396c12186b322f9221601c89e7012a024c04b88850cea1c2c48c87b9076e0fca442c03913ce024c04b87630f1a05142d283bd0bba428cb5247b7822a149c50185ef046a025404b89e31226209c3da8829181e21d448889a11b0a1c2c8be89e706f219d435b92c30ece18b43358b011eb1149e08a82350546281c293878f141e02540498731126a1ee41e183f28a4f1b3434681a98cda1c7c47482c705e1045608a8647140d045639889310f6a18f411a8913218e076c08a832b06f21cc45fd8d84822b431c31e823512260134027806f00e201cc0259553017a02440498735125624cc5cf87fb022a276c06f89eb035217dc29341a9812a025c32181a914051ad654d8f1f151910360a280ae85d748242ed42558ea61d3c1ca86810f9905160a2825505d6103432486b50e81103620681450f6e2ffc55447b7828a1edc1758ac11566178c48a840d0a3a265c4eb8ac70cee2d7c54e8f9515d2325c8f991bb07f627c40e188e71109) (q (ReplayFast.packedGroup 6 0xc4025818895df00c40258aee95ef00c402591fc95eb012c01893e095e700c40259218886b00c4025843495db012c0188af4850b012c1424adb8096529a2e2c04b0b890ebe018804b075d101e018804b080d222e018888a8793012c01883c88ddf00c43774ad780624622083c04b0062041a566c04b23ad284601890068e97012c3a54a0f80963c02505c0311ffd2826025905e8d13012c3444a07806236aa501c04b2a6127fe018804b1a4527f60188bba93ef00c402592e69143012c01888a093e7012c018909e93df012c018940893d7012c8ab49e7809600c4b5049e3809600c466843cb809600c41e541298062012c09449df8062492a4edc031009652124ebc04b00623c824e9c04b1dfd273e025803127bd272e018804b25fd1eee02587ba938f012c0188ee2938b00c40258b72938700c40258aec937f012c018926e937700c44fe49b7809600c492b49b380622c824d7c04b006247324d5c04b22d926a60258b64934f00c47d049a38062012c85b49958062012c86d47a980621ea24bcc03100963f2a3d5c0310f55001e01880068f4f00c43d34961806234023d2c0310f49256e0188af2925f00c40258ad68fab00c402587d48fa3012c01887d08f5f00c402587ae8f9700c402587ca80f300c402580788f5b012c3d647cd80961f3202cc04b00b11f2602587c8922f012c57b491580963382489c0311fc924360258a108f3b00c43ce48f580962caa46bc04b15b522165248a3320da2a3243cca4d27fa28dc4e28aa68feb3a4c5c147158e2a2a923d8d32f09760c8238acaaf0bc61c520a8c19902a11c5638a8aae8f471e141bb819b24251c565349601147d18961d091e11a0516fe1808a688a8315643a243559d2a2aca19fc67309da3432166c64b199d0a1e47a8aa28227012c018885f06022b847b383cd203a49ac1ea84e11f9601e40548839050d00de10a8221147100d61ae836302b24452019c04b006219dc1aa40318062044c4e787a30fb100c601b803113ae00d4019892915ce408201bc113220d00c616689b7006e270c22489b30a8226ac19f8113139e00c44df863d206207f472b40319366044c4e7833f134e15044d58035006200cc398892b12522f045cf8ae703b6147c290833b0bee02f418089af190637944e945418f62044c5de89ce84a3192c128433f859a26dc01b89c30c96534c4e342cd8a6e044c5d089ce82270b3463a81131e7d0b363fa8113136e00dc4e1803500660b344d1960713560be419d885910fa45da166c03100664162089c037138642fc43c81130f1a275c1518037138600cc2d2833f204e0b3219fc1130f1a275c2d28037138600ccb0382cc8227274c01b89c30066044c4e587910592275c74689aa822700dc4e181131832269a128c4490b7d044e08989bf13a619dc01a80311c561d3a089c037138642fc08989d30a2226ec019878d13ae09442d282cd9dca26aa089c1131eba00dc4e18139263a09444b089d684a33d741a189a7006e270c09c89cb006a00c401983c31b5a0cf2089c9ab132a1ec201bc541136e0cfc0898615006a00dc44285e3138e26fc00e87150c4a1adc45e89d70d72272c32690290e3e1d0c3a08251059922f63c2878329f20d5a442c541136e0cfc0898e232c4623e44d38541136e0cfc42d882f006a00c401988848e2b23e442d882f0a8226dc19f8113006a00c4019871513564aec4d3888586760cf418080651abe0f0c4e5846513ad1c5647c885b0f610cfe4e7871513ae1cbc0898035006600dc4988929164e2b9c31186250e521adc3c283b5067d1c5601a8033177a4082368cb6d1abd044e01a8033006e044c4988929164e2b9c19d87290c45044e88386d1022626fc01a8037138e30dc4eb8035006623e4593885b12a21c549d089ae8e2b15044db8c2f0a22482c2d289ba8da3044c4df8035006e1e343c889d313964fcc4a08d89186d044e01a80310226269c38a89ab0da2275c3c6879113a6272c7158c7e8da31c5408989a70a8226dc30a8885139619344e3801d226e40a44ab866d0ce21b4428892d8910b00d401880370d72189459b8d5e8e2b044c4d38035006200cc38a89d70f22272c6af8825169e2b9ca1896228e2b15044db871510f314444dd47158ca615044db803100662fbc4d1871520b1044e2a089b70caa5e344d180f113a600c401981b310ca26ac0898c7e840343dc1008e6a8a8315044dd8615006a00cc01b87a3139e16842a188b9117a22045938c370c4a26fc35b89c701ae1f0ea5a866a8a8301844eb93b700c2275c2d58033006e15023d1c7351aa245da383c63d089218cc30781d3185d1ace18187a28d5b0fec7cd4527809631d429e80f9172616f43b987810662460a260c53b1501107e5418cfb143d0fae1ec836f04e20dc409d806d094e3b840a183f707ce049c79b8eed00c205e4571866b0ec61adc367878d07d6149c73584c1098a30bc397892b125224cc4408c7511b2107c5568a93150a0d9c2d08e15087e48a42b6441f9dc230bc397892b11020dc4093841f14e23174537441f9dc230bc397892b11022e7c1b7827106e2049c28f8521017a1ab46418327083e159c6f7834e883f02f40ed8c2f0212557410485ef083e22343e18043195628cc62e8a348d5b1cbc4958b9f0a3e009449988d9125231d45738931164e22040258ba10d5a) (ReplayFast.packedGroup 6 0x356c33b81b312f616b40f188d5122225042f08c771db2480c1ca87a883c716a42d685e30cee04244bd8e931d4231e46c490d31696389c290841901820324507889d03c638c640f89a89b4b330469bc0e31529330639e8a4b17ee15647ca83431fae234c6ab47fda8221dc239ed3651536032c0868a9119b622ac45a8b9f15ce1ff442787b911a6437439e8a810196445c9ea83e52b591cf6396830f12f611a47db81b307863c2c2f08bbb0f5108ce2f08e850ee10436718872d080a05143c8810d1496194ca7b823300921cf43e3842d1c951cf67188405028a1e44119810d149653dc02486530f1a34dc39e8cc108261ac2660c97b1c6210140a2878d15361e4454b810d149653dc50e8233146a29c428f82e9036622d45cf87b911a640040d68da51e1617841c987a88d63569c30584831cb233043584e598c16120c23f8695228534de202814514e238c43c686531536218c3298da1150210140a2810d149653dc50e8e310f1a08cc51a8791152e0ba40d98a9b12f621c44699001035a178477a839313ab3c2c3d44233821a292ca7b8653080a0514718879117ee0d0c101967925ca11b4119481d8caa038c69b81dd8c1a07dc682410d9c6210140a2878d15360e4440e89411092373c0ed8ea10f222a5c4ea8a710a3e104c30786110caa18ec08681dc93ab38c420281450f1a2a6c1c8881d128221248978dce903b38c420281450f1a31fc54d4405880a2a6c40e8a351cea2a5c1e189d50272292c96289590ee2083c35b93f893ab39d454b864d13aa207451a840515362a4c73c8bef1cb139e62028a9b13aa0f0c5408c31129a2f5463f94f7149539d671884050ed6397637c87968f132a4c35c8a35078608643c486b38d661dc24eac9d51c87390c50e4e599496146e1e1851a9c871dac4fd8db58a122a024eace31080a1dac3cb8a1d153629c49b28a4b13aa07f47608c2f150108ce10186550686040c11949d5a0522a5240ec40515364d846da8a4b05f25a1c40e912f13a936d69b08a1d0caa101454d876b068636840398f9506f2181e0d98dde880b181c2028655040624b454a44058c0e00e42028db5150230c44aa87b90e5a0c3c51a946329ee28726dac76b0c4d181e3b586070c4f03c41518509022d181e1518e59152618ec31386b702223cec34986068c4f3964549876b1f2a2a04525862707860be46da8e43129e10cc42a8c9f296d189e72c8a930ed60a8c08b81370c4e012272cca4b0e5a0c3c98a8a811d825eb450e4e319c362874718814520de3b0454045c980ca519c2e487829caf518c5d1886e9c632a5471a906f1c6138d631d807f80fe3a0a718ca8104c22a6c5498e3118ae1e0c3c38a970dca37c41ec8065070259b47fb8a1d1db628d2718c59f1502386c6ad8a1c80ff01fc9124e2b86020f343c445cf8116021c2e74e2382e60cd20e6c1c9039a0b12614cb4f18ea30a2706c5551c19388644987d49c2f10b48fa498184322c6493283b513020512687c3451a1d36b66d6848c9bef1adc35c8f5f028935b62af8d6d17f136a66bc878d054637c46d48b3a8403195c2c98bdf040135de06f8e6b0eba35da13dc27b1a0937d610c8d929aef0d04a684d0f81be523c682445d88ba2a2222ccd7713ca258c50e8a13041e085491b82e90c5e0df435b86ef08b10b566878a90853f0b5413c829f0d5d37c62e7800f2b5e1e1a239ca53076e11ca0fdc5351cd607ec6824ddd8a8e24ba6d6c899125d36ae06f83412839335e2178cd69b2f289454492cf152d364e75991489b173aec6424d859e522bd26bdd07f1a0935d6101865721ed35c6aff861080f718fc03d4d51948634a45174d238c9e43da680c0dd02ed33fe4fb83f307760fd267ec1ab13ed33ee2b0853499c3292c9988a5e99af1a7c3094cd597aa330a668cc7d0289333e5d98caa998b198c5ca8ac699872ae4655c08f0e9d321e5628aa916fa2aca63bc6bd29bd31ce2df881098e32a2cb0d85a100c22a6262fc1b103565f0c48a4c559dce31364d48c38987f24a463a8931164e30a6a7e853e8b1323642c44c1f91022f543a787530ade15ac33f867d02b20ffc26b8c0180b206d25fdcbd511024e725e9c1451f2a31f44a7885518f23a845eb853d01d220ec01d814517a6045c3788b870bc614b25ebc145150a29bc5448a4919b60f0c67a95fd143603a45198bd3868e3f3a572cae515092f062018bbd8f4e20123cecb190f392eee1c796da972f0a8c3a68aad0bc62e5a130d0370caa09825dacf1714e92d4e5a98a84806700cc54f4ba3969e2b9c61e4ba192b624525cbcaa305462a9a5c5c7d1122914b64c1852d14ea2bb451c4b87953e28dcafe8a4c91e74fac2fe46b3929e1ca44794527947246bc51b403180621aca12ac0310a4d012e025825495b3012c56c45ed809617b257cc04b15f1277602589dc919f00c402588ce8aef00c402585768913012c01884888863012c218431d8062012c18e428f809600c414744b18062012c2584585809600c42c240d3809600c406942678096099a403c0310096201a5c0c04b00623e3a5b9c04b006241125b6c04b00623daa5b2c04b00623f7a5afc04b00623132001c0310096000a5abc04b1c61151e0258546877700c41dd4b378096385a595c031009640b220bc04b0062105a590c0311ff906460258190960300c40258d7a8313)))) (q (q (ReplayFast.packedGroup 6 0x274c076805f1d063e5202fc0ed13a627fc22e8add00ca122c030814500be54541de8381285200ac50d8d7f146503b64e989ff0e9a03b47ca8c6516a200a2076c9ff150a25dc22e8add00ca0e0424589b50e9a167c3c383b5056a237c9c28d2d1282251c152884910aa1ee46e094c91c3e4ae4052879d04cd017e02f8c4b01da2dc422a939a96a3017c5d44add936a2b745a4cb630fb92b762cf8f950f0e1e0c1ec8df10dca274e4ff8a8688ab274c0308ba90052045c22a92b093a7167c56e448b8cea26d42cf845d0cee27fc5438a8313a61834305848b15bb3e543c195ff0dca4b62245c0650e9a01845d481450052322424549ff8b5616840a28061018d274e2cf8a8702363e543c3878307b21b946f849b5936a19647ca859f13a6191c5a849d3828a16ac7ca874d0fba191c632874d09e526d62cf8061018e16846cf89b500c2031c2d0874d0c8e197c70e49b580c2031c2d0859f0f0e1e0c1ec8d071be126063c3878307b21b6c6f8491983121cd2136c5911cd6162ca32944f04d923ae2c88e6b0b1609bc19047398cba141424147238f9a210a0cbca8d1e1e2a0a0c7c1eb1759048e0c781970245139e003888c88cb0e4c9e08dec821b031c7f340d3876e297a063ca9508ca2a5c0638a3505d20a7c0698a9b0f1a043454884e7133e0e8c69a8a4b00ca0de489344e788ca2a5c0638a3505d20a7c0698a9b0f1a139c3b28d0302e61c8c5258039064e01941a283b7143a4574b5f88731502215449292d48e47034c54d829f0f1a139c68181530ec619d45388465152e031c51a82e9021a2a444bd81eb0e460e3439c8e931052212468c8d9b08611ce60698a9b053e1e342738d03021a2a442328a97018e28d417487630cea07ac391837b00ca0e340a9897b10e624446798d391d621ea435b86bd13f22b2c54944e788ca2a5c0638a3505d20a7c0698a9b0f1a0434548837909ce19d434c91f1149607ac391d1cb10e624446e444e786f2119454b80c7146a0ba414f80d315361e348068b351a3a2a4c2738a4b0072252c03244e7821a2a4414f80d315361e348068b351a3a2a4c2f1837908ca2a5c0638a3503d60ba417c8b3928fe0ed46fb42df8e721d8a069c465152e031c51a82e9021a2a4433b897b0e9e250c4a289471cb623643dc8d391d6213fc16f80d314390b7e6ab8981035a45741c98917058626ea069c465152e0434548867701a61d3c4a08e93018e28d47388a4b068a39bc5498bed03b63a8419480bd05bd034e0638a35021a2a442328a971ce2292c54a874d01a6049406f83450ac6090423791fb065214d4ae08b4881a714740638a35021a2a442328a971ce2292c1748a950cee25ec50e84e70d6e1c8c75884ff09fa26041bc838107260e5403289e112322a0447188eb11da2b9c3fd87b922ba0b0c06949819b961d4248cc50d0a3a0de41c983950f92222476481db0656038404088b712e23b82391c2e9121e24645ea87b90712457403283b50b933e2468244e785d22ee469c8ed300ca24641bc87b90a1a45741da837106de3b84059849584e24aca232ca95018e28d42328a4b021a2a440f582a315360a7c3c886cf18ae26d40328ce7162a139ca5482f9241a19044228a9315ce2602232c659092a2a4c1518a9b053e1e440638a351916287439180650b9211942cf8d5b15011c8eb928cb4892b0a8c8f3402b8cee0ba4015430f864e0c94ae08375195e412c0b28015029a035214fc72d053e0c3c54d84951496043454880c717e228d224ac145085629c4396829f061e12541a28e42853f10ac5388145021a2a4437c829f153646bc3918a928f131afc497429f818e051451a878907862a54174842b14e20a7c73589d328c60fb450e83792c0e2dfc96182711c8d274e4378b93190236d214fc0c7028a1e241e1842b14e20a7c43787c797263df214fc0c7146a05140868a9505d21be42158a7128c60fb450e83790ece1a6468296070c8e0a7c5bf442b828a10ac3e3803900ca0f34180872d061e031c71596070c0a28745408f951fd51f1e0a2872d08560c3c08680c7152228d44bd8a4b05f20f0c3c48aed0c0a3e5239ec6ef1d6110ae0868a91018e28d454d842b152e1cf433b93cb149510ae54d8145018e28d4215906d149510ae2158a811f2a14740a28a9b021a2a444bd83b31526274c63e442b828a2a6c28e810d1522031c51a897b078641b4525873d07662a4c2f18ad3085636c48dc86c316be2a544ff837907020e544a7894d00ca1f247508855130a27843f3945115e6042406785228e7b147406380668b5b0e3c3d445899d4231e42c441e38f821f52063c1e314e237e439e8a4b03c629c406382a30cb61e4454d8145072231fc4a387b9169a58b450e40c783c629c40638a9b0a121e3454081451d8228741a38cc0818f031c549874d0b59031e54b810d152219dc39e8a4b03c629c4396897b07222b744a08943128e3a4c4248d891cb61ee4bac8bed21a631dc0f287c71a8e28749d891a31b3a031c20b83c11c7224ba660c72d0f8e3b5239ec1e32cf229c22d6cd370f2d078e0f193611439078e39e8a4b068616b466081e315361cf452585371f2a1e347394cc18e7a292c0f18a9b00720194660894f1ce61e347b3814499831cf452583431c5e16b676b8a8083c71cf4525810d15222fdc2ac8a81198215fc54b8da51526) (q (ReplayFast.packedGroup 6 0x5eb45148a7d003a2b1c54686630206295c3ab8b0f0fba0dec03240998122007411f84f2812f1f74b9e806481232ac400e8ac7008a4d84a7b8a4114ae086417c8d93115a2a6a022d13d003b018432f801d105a2a3402297ad1ab628a2022c061012e197c00e8099012253dc55c81b7037d0076284865f20de1e4455f8559003a351c4328a291df2011452b401d8cbe025c04c80610a9653dc55c801d037d152e32f906f0f222afc52082e9012e2ac410c80991b42156477c8049069221dc00984450a96197c04b906f0f220264233cc2f03fa3fc41f884670f15197e35287912fde300c32f8a288d4b1a9451488470ab2197a423c6a514522afc04c80611df2211c5ce8a57008a14240484847812e02643a386a514522ac45538abf15720184520804901220d2410c8013124e10cc4f08c3706f24d6447c46a5812e02642b293610e8e0d14352465f8cbe2a3204bc09701324d8455c87cf80c21b7c317862d088e110c686835b859e0d6a04bc7cf0f22025c81380610121025e3e78ef914521e4455f8a57012e142402286f2812f28a45468ab90dbe295c04c8061018e18bc316820f0866025a3e7d0bf151a42bc514865f80c24b3c063409995720184423809100c2031c4238a8d105a026432f8a410cb22afc1748647156208643298aa70bc6264c352894b0d761af447b8623087226d4439886f105231e4920893903b6077c3de87bf065225843e880bd01ea0c1409587ce936b191c5588659157e194c553865f14820184423882d151a1a944a586bd0d7626d4493810901320ba410c941319e60ed43e88f890f7a26b402180bd01be357c53e93ed104d23de47b88f910fa20bc3dc893919e6078a4a5c2e90bc6365447b88f91b1221f441787b9122224e4a098cf3129526d60308847151a20b432f8a410cb22afc17486471562194c55385e30d6e1b9c3728d95001e23dc47c8d8902f221f441787b9122224e4a09894b8e121ef41df84fd0fa1211e04c865f1482196455f82e90c8e2ac43298aa70bc61a94493850911d229f435b8d9511de2ce447885f703b62e7c423492784320194b26923091d30184617801904f23e245a18d0d0cda4c3c249955f2a7a0762352ca41157e0ba45588219154e178c4c98a571d5a0be459c92410d4a1aec41388250f6a54646058c0f169e2b9c43a8db91b9e0c5c31193e919e619e41c783f90146283a43bc06524620edc7bc40998cbe290432c8abf05d2191c55882190ca62a9c39d809910ee2fe45148ef911d21adc3738e5706ae4292474c78513f20ed47bc923090ef290455f82e91562178c52b8ead2b362ce435b89f88133197c52086590c8e2ac410c8653154e178c55f806101220d1452b8ead05f22c0c9204045846a01840638a7d1952032c66d85a30b4e026445a80450f721ef434fcf0b0fa1112e00c844b29a9173e2e7878a88131024305446d8d3e5ec208dc3bf0fa1017e2368941122221cc145826700be046c7ca879108ba0ba4063859f13fe169c2d193f312ee3efc3a7875313a619fc33e83950a9a245448b84550fa2201c5828f0a88db046c06385a108d9153631d86df2f0e405c7338f3b280619aca37822c88db0a2c133805f02363e543c8845d05d221dc35b846d054a0e4463f8943128e396c3dc87090bae0fd2236c8e900be046c7ca879108ba0a2c43b8fab0d6e031c2d185a708da17bc6c4882904ce0ba4185854d0726086477383bf047a07cc40a892e8a9b0ba42a68b0d29ee286a474c11b1f2a21dc1458fab0d6e362442a8c3d04cd21de08d89d308da3e546c488550516099c2cf878b076a23a41bc838110ee0194a0c83d9187a003c22a863b1cce55dc5a18cdc91d3017c08d8f950f22117414582670b3e1e2c1da82e9225921de02f811b1f2a1e4422e828b04ce167c3c583b5139a0a942368ea105d20de443b81b314360d146878327164629ba43bc3f310e221dc5ea88d90e9e208e37d85e088db046c7ca828b04ce017c3c8845d05d2167c7df86770e9e250c4a38e5b0f7234e475886b70f160ed416dc5d707e50a2e411811b05163efc32a846d13a6035c8e982db054911b608d828b1f7e195441181db13a60fc606b860c8517208c22a811b00be3e543c8874d0bc60a2c48e915505490a2e08d80c70b420c2c08d80c70b46169c02f8f950f222a2433b882308aa17bc3a681971286396c63b87d5102e251c3dc89411b1221547498ae90bc608d42cf846d0d6e1e2c1da88e907260a2c38585d707e123a649393eb066d11b6310939f27d5040e1018649173a11b4081482382363e5407189d2891703140668ba08237017c3a680610f2e0514245865b02360b2415292cd10a61ecc107919b13a5046e02f874d00c21e5c245865b023601940148b4d10460a94966887113fe58ea411c48b2cf200a2245c11b00ca01840a2805f0e9a1e5c1338077059258f4a89405f8b3e26d402f89d318ae3e542458b4900c9122e4e9805f0b3e315c0a2835109161adc88f96148917017c2cf89d318ae05141de89b50602122c1338d4d054a4b34411885310e22534a89901d1aba0f545fa82210faa5a1c3f889ff196a408a245c05f0b3e274c62b8381028a26d44119513129658cc16e885309161c7a411c351233623a410789ed00ba3034429848b8cea4c0a22ac9ff1509099e4ff8a3281db1eac411405f8b3e) (ReplayFast.packedGroup 6 0x22e44788b1d109e22ac20d8f051f5237344df40ff8c8e04e408180ff0a3a05ac02f801f0dd6018436f88630b9d04e6081816b003e018428e863b02721b7c71a854d0efe173a09cc63b05ca04e408180ff02d6017c37984130a3e2e7c469869a8de71d34307964703fa1d3c8188945086623644238cb685cb17bc08180ff0a3a05ac02f801f00c2031c4be8349072240143ef9526820703fc0b5805f003e018406386490de617bc08182e526ca31fc50d8941128a0be47508c7911b21ad441d41038272040a379c01f01c603fc0b5805f0dd732ac4a288d90d370f8c65b416b9832007c07f80490c8e42fc2ac84490f22004a07fc01f2c0e191c2b28ebb01fe094437940ffa6c242bc02f801f0c8e05acb03887700c2031c28e85cf0dd21bac00788852062110c34d80ff2c5e58c449d887b1bbe15bc0d28878910b007c28e80611c7d21e6093898c8b9f01842e7862f1c7e08b243bc01f00c21474857877d0c8e2fac9b088638c5e38fc66e484790c622e429d483589560b8a2ccc51d0b311f7e3a9894112762514750887b11b2147c2b583672e961c361fd8ffa8d6b14ec5e88fdd25a1197e6ab88368be71d3c3a98c7f2ee22fca293c1db07e114664a0893b128a3a8443d88d90a4215bc6ab9079014a033a23bc0a502ae04c2215c1111bce32aa099c133100224ba187c345061d0bd64fe87d4803f10ac23b801f0df2051428e8029018e169414fcc7d00cf253c4a689531d4223645e880338bb606cc001401f828a147401480c70b4a1d34396811700ce4dd417c801f0076149c6fa89830065007e3a682f90b4a33b40658cdb0fee007c5d282f5254622ac5cf85f305260e645c988d3053e2a8a23bc647085605143a6851d08ee045c1d9851900be221489188630fba4e2445c80c70bab1dbc77e8f1e8a33191c837844921a24584319870d214d11de32381450e9a11dc224928b0a222fac83580c70d6e023c6f044778c8e185421581450e9a147402f84770172019c3ee888510f2247406393f30cee250464b902b279e0bd48df8021018a281223bc615028a1d3428e872d0766221443c91230fba031c2c48f1f0c6210cc5e5906b011e32ac64b902b05ea250406291bf140910ae28e842b0fba031c23b85d5028910ae23b814500ca43f44a6851919a21694288842a8a3311dc0a290fd129a017c7b3447788ee14740a293610a3200a43ee80650a22017c32f83b320e5197e32f902f1eda287c18092631299197e5448a83236a3d9a28cc0c726c2051428c85a50fbe285228cc145018e0d0c8b5914888ef051428e97ad0a3211dc35a865f018d1ad62888029027241ca32fd7ad0b4a45244a6895317aa23643a98d5706f25f8450a4477828a11dc28880c70bab2c4463f447788ee051228cd7ad0e9a05143cb906f1ce641cc23bcc7f26ca24ec75a8a1a85cb28545248863244d0a7e3c08b208477018411d416b81c61f3a073c5a521ad02668519462812f032406081b30e9e20ac9e084b30aee24540de80050ffe3334617805f00e902460b581ba808b1e9441a401d808a007423b91de808b025c5148565003a2b1c07380450cb229f4048809915190246073809104a7498455c409984a631f204bc01d01ce011404883b314ae29f404b91df195102460228091151a00a400e91df01ce1964563865f0cc630c2048c045005200748ef8091154e2ac42f18ac7013220ec4a786630ee5026617c80e70cb2295c5f7809881cf011453e8091154e00745638abf01ce4a2c55880290baa0b9428c829f129e019c7568e931d722e0a28cc0e70ab22fdc52b82f9003a01140488aa7156200a42ea85e31fa1039e02280e70fba00a400e95171912146232fc95311b2253c0228a7d04a6176c2b291631451162645c8c79173e253c28f852108322bda129c94f0b12254a073c01d158e094c073801d1d9913960a1837081cf2afc00e8ac7129e254463c8e5b0d6a139435f84d101ce3e9452040e7808a0074563936101cd13960488aa7008a29f4546801d053e253c7508fbd158e094c3a08c790d6a10cc4a988d912a2396c7498abf1326197c48b867b09ca2ac432387571a7229042ed87971e123be23abc6b70c59197e0488aa7008a29f4546801d053e253c7508fbd158e094c3a08c790d6a254472d8e93157e224432f867b09ca10fc20c85e50bf1139655f8ac713265d0c5ab84e48e832534440894f1d421484352c1570add197e546801d053e2b1c4a78c7912ca25543dc8253157e02445538993122a198c07c80fb13be27dc80188090f760fb22aac30d0f0224ba2a5c6c1042a2b520dbcc110fa23c52022c0450aaa06dc00e8c84808b06dc02244f396b640720dbc1b7003a2d3432d87972cd106de27981b70122007456386592cbd13ce0db801d158e29040488aa72c0e190452b8ead157e142c682850d15720ba4ab68f4f04f20de47238ee1080b541468641bf814a15ba0dbc241068a295c17c85630e8200745208ac7036e2afc0df850b153506fe6fa8d931562266455c41b7803a397204bc01d158e025c53e4099803a362c2aa802921c1024600e809120de1e5c0488653003a15643318d8b0a1253dc52b82f926c2290400e8ac7012201dc53587dd080a37d43028ab0812302440db8139013217bc00e951714ae0be453e8ac7151a264c4898c80836f007404c8091022e))) (q (ReplayFast.packedGroup 6 0x4fc4148e5b0f72090c63b8cf3036b078c02140b7820604e404e816b01fe007c03080c70e9a15745f781b5016e4fcc33b894112863a4c72d8bdd1a8e091c69c825d82fa28e2123c6b711d2113a05bc1b5020602741a28db70aba04e400f816b01fe01840638d47048e0de48d883252b820dbc1ba877f22fe02dc6024247953e28dc10c960312fe0d443a68753154225044a1893b128e23a475088291cb621ec3dc86b7048615bc382939f00862fa457c41b5a9ee040a0bec5e302f904fe26784db1d3904e60b581030616007c03080c7027217641b384ff027e24ec43d856b12823a8428f83fb036a1fac28c413f9056019209cc8d511a63a845ea88810a3e1d3cab096410ad6104c33a84851ae1027602f813900ca04fc04e8cb71bb620aa04ec13f0e9a007c03080c701fe05ac02f813904ba019412382b509ba0274180925d14410ad608183430e9a007c03080c702d6017c09c825d0bde01cc1bc87de848f04fc3a6801f00c2031c07f816b0272097403282d505a2194c06b824707e104fe3a6801f00c2031c07f810302d6017c09c825d068a159418c8d472c820ad44a089451d4231e446c813e85ab0b54510809d153d0b56180925d143e28dc18882d484bb00ecb3741438076365a09cc16b0206007c02f8061018e04e40a194f70ca60e745e885210a3e02f4209825d05c631e446a869a85c7365c27788d3183e2efa12ec049263a50720a1c05f0206007c03080c7195625044a28ea118f223643758565068a2a1c09fc6310a42176c07480bd034a047a09cc14302d6040c00f805f00c2031c28e8e3f027e131c17181390a42147c05e8413064e4acc195931d00d609c4154866f20ae500cbbc915e827305ac02f801f00c222ac5cf8ea118ea234c4a0813927e6197a09fc51d003e01840818e3f02861d3407f805f0b2a031ca7b865301ae3cec17197d10cd601b42048e51016a04fc044825c8287040c00f80ff00be0184063851d08ea38fc37386e5001e0f6424a94f70ca6035c171860b06e2102c0a14495803e11d437386e5001e0f6428e8061020638fc02f80c7098e0b8c79b836f09d21252171c35106f24cac3a984a7128224ec4a28ea118f221ec46c85210a3e15ac2b78cb720f22d9c1fd82e289d3024482581a3020a02c2263c51d003e01840818e3f02d6159401d83451a8e26b405e80d507ee05ac3a6801f06a2017c03080c70a4222ac5cf8ea118ea21ec46989411d0e15ac2b7819722d243cc171447582d61d34081801f01fe017c03080c70a3a16547a684c70aca53dc1a286ab1956023c3a395c91282325c99c8ea1090a11bc23a84cb26565e12263c10300be0e7429080bd098e1c9c1bc8fa31bbd131e00f8061018e1474081839d0a4202f428f84130d6e05ac3a680ff00be165402484c70efa3bc42748e3f1cee42b445c88d309df176465b84f91d5113a61ce816b00be040c00f8061018e194c39d808f1fae234c487865f0cd20d9c83c8ad6898f3d3490b8df1167a13a4277847d08f6194c39f86ab2e9a0c9a1cec05f173e234c8cb416b820603fc00f87910afe5fbc32c8c030092140c4c08ce702d63cdc0d0932b073a1e143d1850526d21b3c13e84c700323da423e45038206007c3c88c030afe03fc03282d118ae1b3c3c884d926121b72168d7352e4d05ae3c88ce71302196436e92130a0652a2081c0ff0b320b44081801f0be6157478c816a8be7166407f82d102063d741a48a510ca60fc42e7c1f7185d16661688103003e173c90e864d0aba16622e7c2d101fe007c32982e50b334a8407f8ea11092336c90681db07e2288a172c65300765eb411d811105f231fc1c889431c3e396c0ed860d147619d469c42d1803e018406380ff020614dc17282d10b9e1bcc4c18aad05f24fcc33b83911ce25a1c95685f31282251470f8a39017a03340628a210bce1794749885511b207b471b8b81091606942cc90b48de7007c03080c701fe040c29b82e505a2173c2f182f90be71fdc8f98677106d173e54f897f27fa17ccb4392ad128224ec4a380c510aa20ec43d87b90bd217ac4b087a50fde200c2cc856f0b9e241c1e094bc8b9f03f468a84768b331fbc2d185a7125e03f48d242d185ca040c07f801f05a244a2293c791027b339c491835702790b463c88061018e543c62b86cf0b3e0d5c4fc88bd0f0a0b44b1786750ce61d54242918c85cb040c07f801f00c2031c527896b2e2629340be8d3b14a505f69f9867715d225044a191f32376070c6c48e5b05660c1420c841b000e258471c889f125e169c2468c96820703fc00f8061018e1d3402f82e502061be4293817d149e25acb898a4d27e619dc4a089431276325c63c89fd056630a426b8f050fa905f663f8941127625147508c7910f623645e885210a3e2c2c318856b0ade176c8f4859902fa20eca8f847705fa2ef22ccc53b1616280435a45279492065c5a98f9e8207040c2cc801e85cb0b94081805f003e149c2ccd7ef0075149e2f7801f00c2031c1c887de85cb040c07f801f26c205ae11d8a508207017c081816b1ab629220b5d365020504e616a8a82820703fc5108a1505f2040cbd08a1e8207040c50a82f901fe195463f83911c3e149c2cc4103942a258c50d80ff1442017c00f8a130206287c11d8a2282070be4b9b85e3251e07ac441880f0e562044ab8843b104e) (q (ReplayFast.packedGroup 6 0x6840eb87d31d5d1bb606e8a5f017a031c54c81c11496037c50e8c1b0fb1037636f8019018e2a647c48b4304f20ed47f884eb067e19b4615957725821c5c1138a970f3628d4a4b8ae301ba2872077c1a701de043a0b2c16519051bae0e08a4a8dcf4cac2178d7a8dbb17943a541718dda05c40708d0b0db11b1e3d786c68db7412c64146d99496070452f46b18722256417c957a8d575a3438e46a7a03a4a5c07588d687cf0be4935407184ee09c41f3800f09265004038469b89861b6232dc681122d193622284f68c6707d451a4625a2f61f444d545f38bc6153c5b245c381f226a22cdc3c1125d16663cd92248aff4f9c18183368a5349c44208af482f70d0432b817a83830edc0e042bd8146346a0e0c37b021a24d43dc83ef05f624ac607831502b64ae4672885f06ba070488e413386f60bec43988711092217c18a835d223a0af40c380a502ae04ca28cc5eb0f491416259851e8a0710642fa80311021136e0638e0115310bde4948c751262396c481937f1b324752168ca9100c22aa211fc0fb067206346aa41199c1e0bdc0028118840f29f46ec8a7a823358bc5ec82d0813710b4bae863d0c1e31045ff84db0a16081c4ab93f70d6e046411f809b03f614d4a1b84c90b361b7c281409b97fe10b4bae863d0c1e136c103863303b631042af809b0d262adc31e842d0c1e2ffc26d975d040e18cc2b0843306ed026e2af85610866026c1bb95db15850dde28583768137142c04d83778fb21ccc4948c751139026e561809b14a908fe08c8bff085a5d7431e860f09b6081c9fb86b71ec2255c2848d05188219d434e86cd0d4208fc65685c30a0614d42b0907500ee299409d837506ee0de41da913d127a354a281c67500b605a483a807706ea29b46f48a6a82332ffc216975d0c7a183c26d820727ee31042948119085a1a8438780dd1f0d04662948bff085a18f4620811903c61a9c024922a823314a405e8bff0c7a10b430784db03b6310433a86b10092046418c80dd23fe140c6f28ab68a072b0c6348a5689b710b468281fd0c1d131e33a91ff1bda03848fb449589b236a223ac0490ca6157c2848e16826f0a8c09b446786b619b2227c65b169910c65e495ee87e339ac14e8593156e1b3ca10439d87b20f5c00786db0d1a2ccc276866f06ca1d8a1b0c80108ed0c461a08f431e06156c0748c9485eb516403080110742349c681875f0c4a56cc1a095c085c71d3c3a993a7052a12cc2f642d784420efc19b42d5926a1ee44948ae70782241c1f7417f87da05fc1fa42d1944e29a453d8a0d14a90ad69208c0725e9091e0848243153e2ab40308a93130629d415a800508aa2ac43c68f0914722fe41748a4f05f207ac123887311aa2444679836705a234e433a867b09621d8c01b83bf26310b463b58af51e52301c86242b594ea0014558878d0212090c5568db7248e293c51c824710e6244415a86b71b8e27e4a6342b585d229d40028ab10f1a01845558d390cea1d8c80683791ae60fb44fc90a504bb1b9c1ab4247949e0be451c8a9f03d6260c74988291092346482490970861090e1218a75000a2ac4123950d1441091e0028ab10f1a41bc0d98061000a2ac43c68261155a115490b85db19520ed446e8a4f0f724aeca318a388487090c3c6965a84872ac40028a751556035c5d4422f85f246920f1cbdf01ba07ea0bec93311b224a45c98fc882d74dbc95b9700827f06c46ef4139929a31f2081c2791dc232c419040ff8cfa2ad204ec5b5172621ec2de85550ade2004098401f845e08c498782d71f1100163a6801f00c2031c07f810302d602740028aad131600ec512855917ee28f428b8219036604e455185e3027e27841bc87532332377c4a083c1077e168c17a413f822237ec6554139956a025e432801381ae30bc13c88e10cda0b5c1184005820602742ac8bf702d603fc0028753128e1ee400994f70ca6264461283f08027007c03080c7000a1d4c4a08ea1128e1ee44148103013a156404b8bf702d603fc29080bd00265d9454f9603146e0d1410c8f650651004e3a989411d422f444a18e5b0026175c3a989411d422f444a387b902fa0d82009c6771d620972002c103012e167c04e801f00c2031c2d385a302d603fc1c0839507260194009800527e619dc4a08943128e3a4c7508e5b0f721b8c33b8fbd122a27dc3e8870b0e0a175c16183f2800b007c07f810302d6027404b859f07020194009897f0009004e2ac8bf729ee194c0248013088a119a002c103013a15641bc816b0e9a001409c85210a3e02f42098327068a4c7450f86530d6104e6002838100ca0e4c1ca8103003e02742ac8bf700c2031c04b85a70b4605ac07f874d115622c445a8ea1169e2b9c3da87b9128245a448a87d11e160f9409c94f7142600dc4ee4139953e091c61e8a36800b0e4c1ca801f012e018406385a70366001445a8b9f0271001600f81b307260e541c08061018e025c2d385a30a42147c0608005119a220409cc7b911a627542f04005800a251446c85e109fe1eb43868ade800b45a43d689150aee20146668005016f123494d4097816e007c03080c71aae235446988dd1d422f5444087b917a2148404b851e816f02dc07f809d0206007c03080c712c628840be8a1f10ca284c09c8653027e19d451190f5185d04fe10c82e90e9e325c4a08943128e) (ReplayFast.packedGroup 6 0x6c54a40f586122a5203dc7331256303c6058fcd236e233a006c26d1536003454886931529003654e830b0382297c1368a9b001a2a4c5488a950dbe3474908866d04f25354275940325b201ec79d400d84da2a6c0638a990382297c54e897b152a062c1848a970e6224ac4988929126a303c72d8ae70f7231dc00683b517760be467a92f52572087c07a88830bd218644ad870309fe245207ac731125203d440887a90c324752006ca9d04da2a6c54a8201153a031c54c81c114be09b454d8a9506122a5c0c587311262396c63b8b271256303c605897b06f25194253800d0d6e09cc69c87030e0a05e427e82e713ee24bc40a8887257a0be477381f1212e178c2fc90c3083900360e08a5f074a519457f8a9d0612031c54c81c114be3e242538379152e1cc44988e5b18ee24a463a8b271256303c5cf897b15fa19ac13182770926125c00780a102f22c7c540878b0b3e006c17b853b14e226a421c8dcd05fa17ac00681d103c2283a0c5ca9504da2a6c0e08a5f153a0ddc0638a990382297c4bd8731126224a449a8b2715ce1ee40c58293076a0f5c1ec8d9d17760fb41f7936f13ea0b8437e81ab099a0be47738cf5125e268c88680a321050a4e0c580c715321cc454a8a9b04020be40e08a5f15365194253892b181e2a544bd83130526006c5384293852624ac6078929212e4b8c3444201873a0be40e08a5f04020dba1cec1c1073a297a142d0690a7d062e33a8a951536070452f837903160a141cec3eb04e50a161bc80c71532070452f87670e6224ac5cf836f04e239ac5388cd90403031c54c81c114be09dc398892915ce25ec3c5859f06ae0b5c1428a8083170e3c1c68379018e2a6439889350f7224cc46c892915ce2a5454d81c114be0ed417c90ff19ea0b5c51a83d707b227d4266897b0402245c497818b035633cc38085dc8403031c54c84b30cf22a4441982011ca629c21bbca9706131b3c3c7839d0f0909d617f87a484db031c6ec8a9883b343f47e1419b8cae34ca0b8c3972721006e00d8d0482a330bc13c8fac81bb164c136401b818e2a6439989350f7224a40b8819b0e9a006c06e8a9302a2292c0e08a5f04f23fc448f85d1152105460cd814f018e2a640b8801b076a03745498151261a53345488a970bc609d450e949724aa28d41bc81f503b21d9a13ac0c71532158403780df146a14d47e9841306f216ec5c441d995c61d6ca39419b818e2a643998a9b018e2a6406e8a9303b22a442f1819b15a20c0452f41d9953605c400d827503b2297a13ac019018e09e47f886e51f5a0cfc3c1868b0f3507664948ae71256031c54c801b076a037454990fd0602292c87f833903fa28d42848dd10af9066e4958bd502e2006c13c8ff10dca516a0b8ca9d00360ed408687c71251006e0b88a9103362a6c00d81d90f161b3c26d8a9683b3031c54c817115220374549819b15361cc44948b9312562f544bd8a9d2c52374c3ec90751862482c4508a5e8337066c83a810d03b2066c54e80dd12522e4c13a8a970d1a36bc3364275953a380c54941d98336098c13c8a5f04de39ac54e80c70382292c98687990d1a1d9c1bc83bd018e2a64398892b10be42020cdc0dd1526031c54c819b14961424540872f12522b9c13a8a5f03b20754b198d1706ed07660cd8a4b04ea297c0b88a9101ba2a4c2848a810036031c54c872f125231d44988b270bc625ec3c586b704e62d8456892871d2205e4184820f121a18cc0ec427584f24cc20cdc0dd1526066c3c78a9702e22a442f180c7153206f44bd81c10e66297c4988929126a3e247708b270f72142435b827306f230e454081791c3226a417f881083370e8c4cf86d882e305c452f81c1149607f40cd81518d2605420cdc0c715322a6c263901482e300640638a991dc2552c1bc816723fe1aac21786e70c223b0c525415191d607f4808842f19dd006e00d8ee12a96066c0b380148037006c35b80dd1526297c0a88a9704ea1dec139825d15020ebc0b88a9a875f05e40638a9912f61ccc495893112522f545938ae718ea0ebc4d5427589ea57e42e941518d9e05420b8c99f0dd5006e00c833f03aa3e2452f801b09da19ac0a8878502e22b8c3ad94730dd505c633a8a5f018e2a6454d83811bd9006e00d81518a12173200dcf8914be006419f827501ba2a4c00d8301033606540ea878502a219ac96c817086ef28746e88a3482e3037454980c715321ccc4958611137a2a420a8c0c7153219d40a88de515350546137814f0d322b8c3ad817102ed037600c870d0dbe03747769225067e075c13792c10c5e1c3c9fb84571a3a3c1c22f86ed0a6a1d64b9d40dd8e1a1b7c00c86f3076a1c3436f80c71d0603743878b43290618bc783879b0e1a1b7c1da8e8301ba1c3c33982751686054468e8433018e2a640a78ae30eb60f6c1bb81931a011c3e38686df003213aca018d0d25b212ec0eb862f0dda117c29a40dd8e1a1b7c0638a992582083c0e981d70cda19cc25e873712522b9c19b8f9305f2297c52580dd2b151c3638683b5018e2a6454e873312522e4c61887d88e1b2a743868a9b018e1c3c52f8a990e6624a40638a99172632743ec470f9f121edc1d1470d818e2a6430a87330e1a24ac52f8bd51aca3b82386c301079a031c54c897b1f3232cc39985b10b5e24a45c98ae724d62c044f146f3867e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x130600e800514ed0f6e1ed8cb6812b1b7c04a442f91aa234463c8b930ba90fa679c8d0287cf28dc4808a3287b74b744a789531d4231e446c851f082613ba1d7c2fb025a20eca90439d83560f1c1f7431b8042008c18d437793ee0fd4785838d17150cf60328a6885df051456242eb8e6624a45c981eb1aa20bac5a28bc522e50bae4948b931022178c559961f17890a4e0ed8cee851b0e3c18a4245a18a2bd2100c91726bd04363e8901a818f1a2c726400d801a0f0c06340d3977606cc6ce83f3071a0adc4d181bd185d031e00680d3149604344948b9318622a044958b9f018e28742848cdb14e1031e00680c71532034c525810d12522b9c49a87b91256303c17c92b917260f9c6188a810ee22fd45dd8f2712f604244bc80011346142453840d3818e2a645bd800d17260f0c0068f270402287406987730ee22fd4146824515350a360d980c7153200344bd873317b232cc4998935072623643dc83f3056e279c136d3bf0e9d09160d980c715320c2c3a68733126624d446c87b907e60fbc5b9828d10ce228c1cd80550bc21bfc28042018616003408483c30036031c54c800d14e21ccc494893517262b9c3dc8f27036b32043b88bf51a9e03d607a87e3022a033c0af96da822b029c86040f58fda1f4481182c10679034e0638a9901ea2a6c00683bd0e6624ac4948933126a05f45c98ae711b21ee45708c3101a6036435b83bd12f606cc8a383f30bc20df41bf82dd056e13e43d48a970d3a044e327872081a7031c54c800d01a61ccc4948b931ece2b8449a87b902fa24ac53883bd12f62a4408981b3228e0fcc1be837f16e6245420d8d3c822700340638a990e6624a45c983bd18622b84573817d125603665fa8301022600044bc40d3818e2a64006876b0e6624a45c9914a801b006c06c8a9b018e2a640068a4b01a62a444bd8a710e6624ac4948b9f17aa2b9c63a93a70ea61d3c1bc8393052602f49c783270656080c1a781090a3e12cc48a87c90fce033c05380a10146144c4d79279150103660068a4b01a62a4406c8a5f022a47c42538379018e2a644bd873306020edc4958929126a217c57387b91a360d741af83ef07da0a0c0548c5e822b031c54c8737153a38b454b81b5143a0a2451a82e912f624ac4988929126a2e7c72d8ae718ea1ee408a8a81076e33cc6ae8d1b246e4a0410a821101f20df43d48fa518da240c4ca8a70822b24a45738a9d036a28741448a3525aa18f408a82ee836b38b454b81b5146a080c48d8a94836b031c54c83b7292d036654e800d1496034c54880110f1e2a5c06383a106a22a64399893112521ed463a80d9143a0a2451a82e90402076c0fe8205036a08f41078219152630bc6f984c108665354960877d04fa3382100c3a10656036c5ef86f6836b031c54c8733126a1ee41748cf312621ed40ed81fd047a091410a8c2f150216a40da417f84322bd206cc0c71532034c548800d14960e846368a710e6624d43dc8a9d00221e3c54b83510e9a25ec08481b302fe036414683f3076a0dc48258c831b060c9a0bfc1b30212031c54c8733126a1ee41f79001076a28d41b882032b25036639981b3126623644958b9f0bc213fc93d87ba81a7034c0638a9902fe287439989350f7224cc46c892b17aa06cc0068a4b153a25ec54d93a708ca38043a7837700b222a417540d3818e2a640bf8a1d0e6624d43dc81b3001a292c06c83790742034c1f740d98e9a006c0638a9902fe287439989350f7224cc46c892b173e06cc0068a4b153a25ec06c867506ee4f046938a970bc21c041fa83f3077609b43dd40d9803629c40638a99001a292c54e820101b2076c17acd6906550af62fa8c9281b32a5c0638a9902fe2874399892915ce24c472d8a9d2e0234ac54a8a930e52036415e8a350c960b349a383eb01a50af669c8eb109aa14a2100cedd1a4d05fe0638a99003600345258a9d04020af43978ded125624c449a8a9b1cb61ee41ce8a5f07420ebc1a08a3502fe2a5c14bc78f05e905fe4bd82e91a723ac47e983f502fe0b0c1da81b119c21ea413181e9052d0ebe0638a9914e21cbc4958b9f2f090e7610080c715320af439789350f7224a4573892b10be302c18083b71a360fbc1f6835f06ba15fc0d880a905060ac215ec0c71532006c538872f12560af4394925e86ef19d425386810cf22a6c54b91f11a4d0af600d80c7153229c439789350f7224cc46c892b040200345258a9d12f6220c18089850606297c1bb83bf073a0af40d890791ca6178420c896113750e7633a86830cf62a6c54b83a11a4d0dde1f7936f03620af65798e528403006c53880c715321ccc4958b9f057a3ef410042bd92562e7c136d27b14e1080600d80c715321ccc4948ae7001a0804084897b04da1eec3e487e706ee0af4067437794e20a4e0638d4f153109b600d8a71018e2a64399892b173e302c006820115360de454e837d052a2c8c5258a5f050217bc641955d2b82360451a820919c224dc7f88a930dd2111c31b4201818e2a64538873312562e7c28f8109018e2a64399892b17aa1d3c1c9897b072a1a043e487e7173e10641008001019e1482100cbd50e9e1a049318aef1a9d0746175804307d209120e0c1b305d5062e06f955c81eb3f6c086407bae961072006ca9d018e2a644bd81c114be09b454d800d01ea2a5c03d8a710037) (ReplayFast.packedGroup 6 0x2eec08a8d9d01a2501c07e4139920e0f048cc410381c61b7cab290d114e5018e01e801d000a006c4b987dd001a0d4402f8a6f00c6291c17c8c7f07225a1c4a0893b1c3e215441d887b257e07142b7856b014a2f0423b4063803600f400e80050fba017c5378d5b143238fc1a2806301aa0c649b089ac80c7006c3ee800d007a007402f800502060de43a9893b10f615ac24289431cb62504414932b073e29bc6ad8a19068a004c2ca840f0816018c002805f14de356c50c81390cd6132c35b86cf09f2463c01d41399e6a130c53c96070aca4d8453a847b146259940208d5e8207006c01e801d000a1f7402f8a6f1ab628641a28e3f002600348d88327064a03542078411020624ec43d856f024e0dd41b882710a52079c036869b0cd61a5427b8bcf0efe39ca081c013007a0074002801b0e9e19d433586cf14f24fcc031c31914e5004e01e801d000a006c4b987dd001a0d440a28711278a31f44a7894d18f22f54440875318fe0de41c98395148e004c71f8a6f0ade15ac4fd8127095a28641b8937d122a0d141f087ff199a0c9c0bc80d502620fdc07c848d09ae150a009c03d003a001400d87dd028a1c4463e894d17aa31fc523875306f2254c46c80630592004c0819387160d040e00d87dd061e2782009d7e10025018e00e80050f2e29e49f9906f14e500f601e8063185d00f609c801b007200f410d84710f1a05143ee800d06a21cb41188da6807b04e401e80390546006c3ee810302ce1e34191903d1a39059e0b3813900361f7400683510e5a0514118c2f918fa3b944048d91129e25345e581cb109222042b7856b0152060c20187a5100611dc146813082cf040c09c801b0fba00e4151800d06a2291c5248a4f14a62744857878d028a0f7c1a688c3118a361c4a689530e8203e41fc888111b232e2081c13900361f7401e803905461cb430a8103148e294c37882ef0f1a08ec2388763201a2934b89812b0d6e371c1b280d6825728b4174965911de2ce447885f71a79040e15182f902561e343b1900d06f2129c081413980361f742cf8f951ade1e340f3878682070a8c17c812b0f1a09840818a7302ce28c2095c615028a08c463d813882070a8c09582f90c2a00341308103028a08c41f386b90bd22f1a081c12b05f2040c4bf8a83146e580c10c90cf127e03141da83c1077e371c343843b135223dc8a941038bc6040c0c8c2f902ce28cc85c90cf0792214c43888b9121e0b5c95f85b30fa227dc59b8dc882cf178c678412b88ba00ecad14103804a008cb71403d803600f4238821b0d260a8c01c806315fe2b8c0b481670fba0fa49be8c2f06ea19940818acb0a5213346b7859f076a375c0a98675001a0d44191833f07ee064416c85e3060a20ec40791c1118e0acc2b7856b025612ac6d6433f80360a8c01c803d08e2018c57f8ae3185e1a4c10d816902ce1f741f4937d06ea19940818acb1ade167c1918529099a0ed46eb81530cea00341a880a105b30b640c8432394ea2a14527824707090b662f182d91d2620ec37190d316960be41819565145a24dc57942d98bc621cc46388d5122215bc2b582d905f2291c4b58a49145a31dc5b681e90ff20c861fd883485b3178c40891c111c60fec2558b4b136e55944e18a2c832329cc9fe897f1506293454f8a371632276c4eb819110b223545cf887d0d69040e3ee83b51bae05147ca95050ee60b644a6831f02061bc45c382f90a5a31ec118431fa44611420f3c6e50a51059e1ad8cdd06e500f63c68aff007a1994723403d80c62bfc5718c2f0f1a1a4c01c82a300361f7401e808b2a0a0b641b6403d8eb22b8c3498aff00c6006c0b38277007a04ec18f8371016a079a18fc78d00720a8c3ee8c2f05b30fdc0a2800d05b208c417c93fd148e2924527890114a50b66221810284633e540a28bd318fa253c7508e8f10aa31e4304956b17ae499429e835911e9059e00d87dd1a1a10443394103a53e18b2031c01b0fba006413c806315fe2b8c7708d0b02d204ec238878d09b61012031c01b0fba09e400687b10ec21e340a285a500361f7400682790f621d843c68145265e12147d68cdf1c7e0a8c905894d110215d4093954b29f252bc16c86f50ab2493a00dc06306421adc285801b1a0a3b84aa58167024e040c27a8ae3028a41d49978c8f090a44ac4a6410380c63414285810300c634147708509003a017c285801b2a96049c1bc82310cea1d4449d887b0add08c62af80631a0a552c285932f1dc2059c00a808925b214fc04383210a6a0c7c19187472d5218a45fb82308207552c770816702050c8603185c8841b4e0c0a24199ae1214f206bc4c9097619ba031cd0500c60dac285850d12e201a438e819909b6343419f950518ae13d406b40638a1613bc68282791a1614fc2a68321265e337ca7c8fad00d612e425b8ff119620a8c03186f518960da4315820c86d32d04113864906d25aa42af8dee8a9b34146858aff0cea0de42848279003213bc28583b51eb615f47f886e5067e315c06bd55f01ae20742a6457d803a017c77981448a7f09e402d87b08a530f641eb803c89eb1e341d144ef8a16003401c801d076a34142848d0b06f20e7c45b86b709b60f640a28771129a2f5444084ef265e121402f856a89df311400e44db84e64b2a081cf5b02050836b548f63184e0832263d32b15e1)) (q (ReplayFast.packedGroup 6 0x137204ac20d001a191cb03801300ca27fc396823b05de02545c2423b8c8e27fc29b8589085e0f6c77e853a84630a8c3a388db03a90836b0380b900c20ecc0a289ff0a6e004c0328f67041a33dc4a7420d92a623644a6885f129e31e442a8ea10a6e02e403081450ad227fc00980652fae00145e8853d1a964bcc83c801d200603e436e8027143e18ec47341d5828a27fc29b801300ca1cb41a18345168a3d9c18084f3129e254c4aa8bcb1dee03cc07d8ea110aa31e446c87b90a7620dc509927d20064bcca28923708020df420340b98a1606fc04d81d50026581c29b80650172267c3c68145168a32744a788550846004c0328c9d129e25543dc88552c0e14dcb3c864708b102e60ea801300ca581c29b801d2cde02e4071964110d21d2205cc01d002627fc05c814483ab581c7c0800d0c62230442d80131a3601920dfc2a3059200720c8c2a30ab243220b1c01311fd052e4928e3c82871e34130412b80262132078c01300ca0c04978901d090e582a04bc0130f1a1252031c55f022d00e60ea84248027004c01c80f1150e274c9b083e28073058c03181bf02c61f7400680f10026025c0a588e50bde001400e82a300721e34088814305be2a1c2d0837928ca0c8c2538c43032204aa0dfc1bf02c703c40b182a3003a017c009814b0bde023ca3d820c82c7052c009823102c6025c472823b003a59e43a79307128108ee118936101e208ec6fc414381e2050a0b1c14b0bde004ca80823102c603c43968a8705b2024c1774231802604440b18097029623942f782312a0200e41a642318026044455a81630026052c4778a3a82c7025c0098aaa829708c4396814b05de51ec396814b05de08c4146801d01e2058c18743738abe194c70b41638e5a052c1778231051a00740b180970026343c1728a50851b004c3c686a9154108c6396814b05de01840788097002601340318005003a00e46bc83b50462543c4bf8a831f7e4ff44eb4231800a007401c878d162e194ca868dd4809b29d454f8005009a090a0a5c28d003a052c0788013004e1dac7ca800d06a21cb4118414b8072052a16cc03900262944009802701e2025c1e182a32a92253c42a876b1f2a1cb417c92f519ea087c5e58acc851b0dcc4a68bd5051a31fc0a5428d851a03c40098a871d820b621b9c0f100be31f216ccaa11a1e288a078c509002603c415184c082c7004c55040f18a12004c0b180f114ee001400e8039069215043c682d881e3004c2608163012e004c01c80f10222543c16c8247069b294417c8bc714750b663ee800d012e058c07880390026543c0a286f10b4a20220b1c50900c6025c00980f12a1e001400e803914a20be43fb8dbb144503c6284801302c603c426041639eba058c2848013069200e426041638a12157478c801309820a8c0b1428d800a018a0b1d50d02c5052e0098a50812f0a340a580970cea0b6400983510e5a023c00e80270ec62944006878d028a079e2d282308297004c04b828d011e007433a814b28ca16443b0878d028a0a8c0888027001a079c2d2876f12aa1ee41bc8509047600ec1e19688812f0a340a5833f069a025c0a2834d054600743a7894511b224ec5c986f90c2a16946f08f270f020da60aa86c6869b052c1b4834d06db1e345b7436b85f228421a6c01306d2009c006834d02220b640f3814b06a21cb40a28f950ede254472d89a5007608c4bbb4369869a004c00e805f06d20184215814486d30d3400e82d9002604440f3891d1c12243cbbb802d14750d36284814a85b3052c16c833f8a16003216cc14b00720b6400e82c9028a581c00985a5061e31f4706894d065f023c704430f8026017c1f18a8685b300e404b801302220184006801d03ce052cb03809b204e023c70488b9121e086c69c8d968437284c7128a3283cf052c284814b0a160a340a582ab03ce004c00e808f0e9e251446c894100be003465b8c7904350a3604d814a83cf052c155850903ce08ee3c6814500260a8c0888027191e253c63c800d150e086e7128a2283cf2dbc0a5c063000a00740df8fd50f1a052c2cf81e71afe001400e803900260f8c7fa41e7837e018c002801d0f1a00e485783491f8d06fe0318005003a051400980390fba00341a8872d0b4a08c452841039c360d249cd40978c821b54b4f879128ce2c5447d94a9200a1c9427882490c69018e0098a76809b0a8c00e403d86b619ca00dc277242227647ab4013807a0074002801b0026018c04b804d14e9025e0df83790206006c01e801d000a004c031852714f2185404b8a7315d2076c192951b068a27820dfc03d003a001400d81030026018c0f3809714e629d43a989431cb6149c53c89411b1219dc71c8e9321a62ba440f8973037e0c0c182821b07820cbc3ea8c3707f200c210dc753128e1ee48cc92b7035606c420b892e83cf004c0268062837f006c01e801d000a1d4c4a0810300c6185404b964514e5040e00d803d003a001400980630a4e29e429b89730fba00341a88a4705f231fc1c896871282250c49d8945128e387c42a8e5b10f623643dc810314ea0b5c09c8167076a06fc2cf85a30f161f5449786b7102e200423b81e7107615cc0e284030f49079e42a82f90002028c41d93e90bc608649cf81f0837f06fc35281e719d606cc27f84fd06ed079e06887e306ce1f420b3ca4720b6) (q (ReplayFast.packedGroup 6 0x42c04b84d91a6a37c41bc817916764bbc35b8ff7146628dc4b385e30172220c3c980f911e2087c01b8c4c800b0014039809901e100160398005003a1e3401d810300e6018401480490076004c3c6812b15962eaa078c029009200ec22a83228133004c0398061001a00a401d80490c2a03c408585570a7227fc04c8230821701840148143012d03c6002801c81cf04cc570402b802601941db803b2c5e00aa05cc5e3076e479467a40638076004cb17875308b62502014c50900c600a42ac803b000a00743c690bf20de1d141a4809980c2001400e803b0f1a04ac33a801300ca4b84024977b048e026451697132c0102661bd8ff712ce28c451b85e323820834441879308322184488885311e238e44f54005802601941db80490076001453c8a47139a28c2031c01300ca00a43b5853700764b84234801d000a58bc3a98941128e212442a87b90a120edc52383150272059a014c50900262d1401d806500ee36ec03180290232189c85940638076004c0a28b4525c21812014c049002600ecbb58145168a4b84014800d0b4a57ec4aa87b901ca1ae42f1877880bf0ef481940498092017c80282a3003a001401d801300ca018c52390fd16aa214c43880b91aba3e341a382371461018ea3d805f8026019401d8077028a0a8c00e80050026019401d805f148e43f41de894d22363d9c00685110515017e02482ab028a0a8c02f801c80930a8c00e804900c6051404c844f00bf142401d801300ca017c0ec90728133018c039c03b02c5018ea3d804985460074002803b002601943968a47005220ac006894110921b2c17780b90aca1e44151801d000a004c032921d04fe4c5c539403b809200ec6b6812480770124031834506322fe401d950f00260194014800d01ce001400e878d028a1694801404d80c20032024c049009a194c1a196791ce601cc1018f3d023d0126026806300920a8c23a80b880930124026803b00c606fc09b81170f1a41bc04b404d80c600ec555803b0132001400e82a30222018ca87801300ca0c0441d894f009a39cc3c68ae10289039e01d8a76813300ec026967914ed013601d8a3b002601941db801300ca0c0401d80631632214c42b8bd5164e0134415801c809b543c15181111b2900ee031801300ca00ec0788029060202e415181d5009a29d450c8a79076e2ed49a68a6f0ab22fdc51895bb2bc9013603180f10052003401d80b903aa039c73980290172003407382a300260194180810b0132167c2d185a7287234c41da804d041a21cc48882410476086a120ca1f1f76284a11dce570366259c51b83ef1e1642146ee404d9472260c0268455155a28846179463037a21cc43a8ea11cb6148428f8d390192030433d8af28133004c032823114722ab451083b70132355a118c01300ca0c0410688c711aa15ac2b785d90bb6197c1b384a9025a5b242f1880f2ae22c9c20c881f1b59042e0098065060200340a28b450b4a1dcc5c6820d129d039e009806506021e340a28b450b4a400c0738773172e253c4a98ea110aa23642908bd10a3e357480e890706ce045408583fd11ae288210dcb972d6d083642a883b0bc649420eac0130ca6096a08fc01300ca007400283811056251c3dc811f1dae368432c9536823f001400980651056251446c8a190366017c2ed40f180c600ecb3c80490a120dcc08f803b2cf2142403180130546267c3c68145168a03c4aa4411f8026007408f8061001a51ec0ea89412c810756009806510aa31e457296330435047e02f814500262d1408f40f19b1a03c208fd4c101e100ee1a2811f007644443c6812581be158c1a28241024a004c23791f9065250ac29a403b823e0d140098c4f06324d8401d8bf90f1a007400281d4832306c467e411fa9ee4d840c8801300ca051408f801d00be45c208fc013168a018c0c88065028a0d141518d6d00765524014894f12a600347ca8ea111b2400c11d8b53118a14842ed80e9017a06942b2811e8323004c0328145068a018c6db81910f2e2d146b68301005200342d28c7d129a217c440820d15c615ac24282310ce108ee9548a748463098cae08d0906b9083606d8334812b277c59b406380c602541519607204d018e04a872d041a0bbc3c680130296018c543420d80c602541068a330a920a8c544801300ca0ef4a31887310de21545c98d5d15c2083c35b9222841b018c04a82a31512004c0328977068610dc324878d028a59e4537960714360f740d98ebf0b3e3e5c2d785b1004e5f741668a83011208c47859147041a24bc1bc84ff083619e4a3085e1184213a446a80c1065a3a4c4d385fe84630514009806510e621bc42a8b931aba323c623820f0d6e110c18f420d83663c2c6ee914683ab29cc33b8602837f007400980650a2e1d24434882a81730074002801300ca0edc7074095ac0e02540df9026812b581c00e806300260194a958a1a80c7004c03285370172018c00e80051056250442a96072fad018e29b80b92c0e0a8c009820d13fe025431d924511ce08c469983a900c61e3421b8e3f206210cc29d8c7911aa465a031c1d500e6018a04ac0b92c0e27fc0098065012a3fac50c40958172191c118801300ca083400689ff0c2a1cb411d8095263a11843a187570f1a05142c489650ede2f2c07c894d2006361c4408b08847714dcb0389ff0026) (ReplayFast.packedGroup 6 0x1b3c79a8b1f026e054c3478675026602bc0308aa70342006c55841a19326178c398892b125224d46058ae70f7217ec869817714ae4cac09c878b076a15fc95b8883060a2bcc8474177adce1cc20b1c5e31f89051609b8f3502a619d409980af00c200340a28de513262a9c546882d15624f5c2f1872f187e5c045688929126624d421c81c3060a31d446c87b912b618c4ba5833102d624520a2c6cf00c237cc0a2862d086604dc33a8133001a37945468c171c29051636786450e2e1e0c58a8785034213b45a18be6826f001433a8133015e2b0c552874f128231e409b85e3155e051432180050d9e31c44908a8a828b00140578aa50d9e018409b85e3155e2c7c09e87170037006c652800e826f00140998ac300c2003433a874f127621ec34786cf23e604dc09e871905f2295499581390f163ed40a186670c99050e1ba81270ae61214339413986ae1dfc7884137800a04cc56180af0cea01848f9800d0e9e24ec43d8c710ade02b405c894511b225047498aa506a23cd40a98005151631c419085f882671a34693878f277604cc18486cf02ea0eac14e942082671a343c786cf0ec64c348f884bb0cd504ae2428570824b08042ec41178d020b4a081cab110162a9a071c5e50bce101a057c117015e042418486cf0d16337c07181030cd61214030800d0df23414399892b173e22042b5882d1f5e2f44001411f8c9e44da057c68b1c9a1b3c345866b022e0c240578cdf00e209dc0308595023e1e2c1ec8365001e06e424d8493016a05dc355411f80c2038c367868b0cd61214006859f023315ac65388c6822f1b3c345866b015e0184327860d0af644da089c82b1f65040e36781030116044604384a482071b3c345866b01e201841ab878b02064b64a2b41038d9e1e2c345953901e3337c61740e78e5e24ac5ea8d672de1038e00286cf01c6039c51381b30d1622f433580f10226001434586cf117a1e3c56180af058e0a641ab82f10f16319c1da95db233103c603084b709c61c6c07840e38d9e1a2c335806101c612dc27184a10c9e1022071c005131e1b3c345866b090a17bc37c80e3158602e4463887f1c9a3a844a2810b14f5039e002898f0d9e1a2c3358485015e17bc37c80c714f6039c08180e3158602e4463887f1d422514085c2e30a3d040e367868b0cd6193c030810281cf193c03080e7020712dc27180f188121282073c55b0e420b1c14c82f1008e1204241844525b1038e057868b0d9e1e3ca6e40b9800a01840068c710ad502be3458c90812f57cc390409380c215bc0064073903e3152032c66d00e219aa031c0050b31017e36487af121501260028c988077147c29080c915e500de0028ab6805700acb7e8733000a289ca4a8ac2805729145358dd9067900a639982ee804f001437c80ae803b0c048f74013ae6e178c0cc8883107a55c407d88f110fe106c40f8dad0ad5001601580050212017a002c02b007600a400980650e5a009c177803706f60edc0028a1b2efe367443890fd01260072015c037002601941bd802b10920c6c42a803b076e4b844ff93d51f2601240318a21043e2b32031c049002601941db802b10aa3e4c396802705de00ec00292e1068e018c41d861b109603c2031c9ff1cc501260098065076e00ac42a8f93041e27fc63c80050c924532015c01300ca1cb401382ef006e0dec0028873128233a43a9801d0f1a00ac0718d7f1f4500ae396802705de004c01b806506f601840068049007600a423989410ea600743c684d91be22cec35b83b710e644e402f83ed05c2218488e812f1e4a4b84085802b143e258c07285e3110623c462a405f8052286c015d3610009009e01b801300ca0edc00280290092009c439894f2276552461882a11435009e01b801300ca0dec1db8029004e00ac2d285af00be286c6ce8b4701cd017e014802b0ed63e542d885af0b4a009c0098065076e215401b803b25c20dec4248315022a4074084850b12f2408c53790430fde425ca92402b8052009c01d8013000a4d841654027806e004c03283b700920dec64e89550f72212418d8027116607b442a92bf00764b84932800b00be20dc5dd87a913fe3f62013c027000a00a45418ec126c2287a013c01300ca0edc01580271ece018c4a7402780521dac002803b00260a2c7ca801d004e4d84bbf4063806e00ec00992e110aa49941078849005601941bd83b7000a00a47b382cb12aa018c3dc8968805700dc009806506f60edc002823500764b8439689ff193a13cc4a68bcb1b22217c1ae81c7193a25543dc837b0016253c63c84f301f203ec1db802a80c719540098065068e09640ed88b2806f00ec0148a49002601941db800525c21cb401b82ef00c24d8458d4037807600a4002936120e500160028072804f2d44013402b959a10d2002c005006e026c01b8049007600a4009806500c211cc0318a4d145a00ac00e878d15962942031c049007600a4009806500c211cc1db800d25c20dec0318f25246e0fb41338a3712ce0b9c1708097003a5da4bc8918b192e02662f3831c812f00a401b878d159628ea031c03700260194002887121fa0db400e4037806e012401d8029002601940308473149e0edc51c914f04865e0201bc0490076004c30a8037003a470c0df82e500c500de30a801300ca0184024803b005211cc00292e10f1a)))) (q (q (ReplayFast.packedGroup 6 0x1872125c00505d909260028712848f0014af74243800a59c2120c00529e508ee00295da846f00144a44231800a550210dc0052add084e00290f0841b0014aa241d9800a36f20ebc0052ae907560028cc8837f00141a741a1800a28fa0cec005131d06560028798828b00142b34137800a2af2099c0050f2904960028ac2823300143cd4117800a2a2a088c00514f5042e0028a5481cf001451340af800a2aba049c005154901860028660805700140158ac300360bbc03080678b4a0196288800c80c3006c1778c7d000a29ec37c8066805700145618a7b18e200aa019cf270f021f42015c01b05de1be414f401b800a1be4030800d0d9e02bc0998137003600ac07380330216263c5618aa5155e2a2c6388a7b012604fc0c9841300ca147a085c061001a1be45e1810b151a29f40df872f0cba011c4b6410b82163ebc5378bb5032a29ca085c10b1f7e168c3978bd91ca624ac49983950726106c00188d9040238a2085cd6701e3000c5d84093800a018400686f9131e2b0c5528aaf151631c453d8193027e1974032851f0832024c46a88d318f22f5444085b32406300405c4093800a263c2ec8d5709f2289c00180471172084c23e406591562e7c7508c7511a625042d985d924060802019c00500c20034019898f15862a945578a8b18e2019453d8a3f0326178c09f858515a624543e48eb70ffe33343f3833d19be028404988ab173e2d3c63a88d316c20492049c00514f631c4697851f019e10646ab913f00e900ce030800d0e5e24ac49889291266302c5cf88810f6a2c9c63a88d918b600cc5538a8d105a2ac453e8093148219a470a85b31f7a41e48798439137d00ce397892b1816316c49988d917aa2e7c08580f1150a29d42d080328217042c53940f197b20e4c1ca872f1256302c62d8bd510561d3c44086810bc6245456887ff1f8215ac2b9818726c5039e00d802b026e04cc05786cf01ce0fdc335848500ca018400680f1105a0462078c061001a04440788a850b420462088c061001a3efc08c40f18bc61cbc5ec892b072a0e4c6058bd518b61d3c34087c90062220a032c0050cd6126c2428019158602e40a2887f00ca3ed44a28e1081cf0014015801b026e04cc05786cf00c2003407880e702225b0c030800d0e5e24ac4998c0b1102068446c8c5b06a2337c0508117154e2a344168ead0bb6178c2b5856f0bfa06c4190411792562f543a7875318fe2fcc5249713022d04460738061001a02bc099801b005603c437c8111033a00145618c712bb6181c513411180c2006c01581370d9e1974023856123ea19ac21484a109c65f3a073c0af0266006c01581370d9e1be4073806f00c200343678133015e04dc015801b01e21be4073819d022106fe030882d1ad628a20cec19d105a57a20cfc48d0ae506760ce89771506286c39781b31ace2f6449982bf0b460e541c988d9040217820cec5a11ace258c50f85e3032b1cbc0c9811d92560b4c7044111800a2a2c03792cf144d039e0028061001a03c428e80e715862a945458c71147e00142f1898f023a04445fd88b8823b064c569813f122a1ffc08e84391c2a22e463c8bd511022354415856f1dea04c208ec7c91112271420e811d17064d3c2d9413f872a04fa0c9c6811c12325c4699108823b27143e482011112176420e87f511a9044629e80ab21e620f443f856e81cf1cbc4958c0b18b624cc46c892918ea24c459387b51102018400680f101ce2a9c546882d1482176c2f18e1516c218c477a85d9036215ac2b78439015212a44df40e7800a01840068bd906f204440738cdf0102548a073c72f12562f5408980e68223382cae0866c81e30014557898315622a7c54285a10e6e37945ec892b12521a0c3408395110231d448a82d30ade43cc4ef402b8d9e04dc0788111003604cc057802b25c22b3c553961d156100ae01580af0266006cb758110805702bc099801b02221be4ac187331256302c5ea8c5b126623643a787530d061a044158395122e22940158a5b0382000a015c0af0266006c08886f92b061ccc4958c0b17aa316c3a786810ea60e543418917114a20ac49988d90056070450b402b80de00aa088c005026602bc552801b02220014561800514d220ac49d8aaf0bc631ca088c1370d9e03c204bc005158629ac553900f148100ae015808b0d9e0442015c005003604cc05786cf06ae1e2c1da8097088a3ed4007819d032643c40ca845f08c6142476f95c10056047405e819f0373001438a419f9cca353c52d402b800a0d3c975802a832b1b3c04b813700c20654a01806b096e4aaa0cac6cf026e19aa04bc6cf026e03c436783570f1604dc09980af2a72144c76f95c10cd60d5c3c583b500c246b4a9c85cb0942156c03483b1184600aa00dc1370d9e01840dc8cdf2422025c58f844d0036191411692c0812f001409b81b924221b3c66f8d1d026601845968cad0c863dbc13284431f6a4b64a0184e50f162c4c65884b7012e067c0ca824b0492341439c856701aa3c0a0dcc1371a3a1b3c3368061195a27b416781d700d6500c4d8906a8343303cb1b8e32828b00145618a69017222ec415413780c21a4409b814502961c5c4ec919b13da2cfa0a2c005026e19d409980af028a5c6c56141458e6624ac5ea874f14d62a9c558813d8bc63fca09bc675026e37940a2813d0e2e) (ReplayFast.packedGroup 6 0xa7e1e6829f18f90dce6a4810a86c706c40d58b8a825b0d741b18547025a24ba1a9c88122610cee21c84191bc506466e28d5e828718c450d40c9951a397c09240a780e21854085896b009a032452681430c86192c3988a53145a24ac49889291266302c72d87b518ea236419d80a7149238542198a510dbe4b041078d592482077c0b085e523d217e433a846682c338540b084911d623e9459b89031035058670a863109fa13fc21f889112c2245c05190f303623a2c0b0418186b608b4336867300321a642768346814f01c40a1810b0e6224a4573864b014e11240c0855b0322154461795df06ad0cee038814302161cc44948ae70c96029c2cf82a5089206042ad8551032303a4080833b291a328a0a1ca5100e2013436f94d306e618b4524892908664d5a064c04d00e2042c31e809b148e1ccc49988d90192355c50a81430f9e29420a1c251008e25b452440c980e2026c523810b0e6624ac5cf851f08261c1c15240a782160e0452980a714ae3804526811900e218f403f8a50814f0f2408580710c2a01341b9892b125224cc5cf888114a231d446c80c9149a06445238d4f0a3e106405383530dbe013461792e119be09e457f814286a7042c6a78a49054a397c2959079038710fc06787eb11290646038810b06e624ac52886df125231d4440861512d6013428487d91a0a0a943188e15037a02ac502857525c2049c66f8aff1a1503260388373125629445cf8693013639547228a4680e30f241dd8a510036294c0648a4d02161cc449a87b91262396c4958881173e302c1d4874d149e5c4c4b5804d0322070c69582b30bf21c2c20984f9095e0c441f983f519f20ed41a98379148a1eec798836f06e2054c0af806d00e22b8c29084cb0b22291a188c4af0356175c49786ad0ad5070e0c883bb14a2006c52980c9149a042c39889350f7224c45938e5b125622041d4874d149e5c4c4b5804d0cf219ec0e181b1122e1f3443581ab036224bc4038e190e120e6c2eb93ee8387294400d8a530192293433d86790cea0eec0858731126a1ee44958b9f07521d344b583f307ea0ed41a98379148a1eec798815f0ece14847358a4683230eec528801b14a60324526810b0e6224c4593892b1816293cb89896b009a0b9c17081c30cf21bf4380819116fa30e41f387d5102e0c1446b83f906210f9e08587311266236402685a70bbd070e17482e105ce042c398893311b234ac0e181ef102619a43e843e38b42171203dc807110e01ec59290d287b71cc449988d912622c9c6a78e53083219a421e83b1112a223c06187af166e0aca1e4ca510036294c0858731126623641b3804c87770324085873112565c4c44143b1887a224444a8961043a1eba1d4c0c902162934528801b070b294c7008a5681930e040644151985e05447da8ee0828b182c308865712ad0326064810b14a605141c28a2d0082293c10c86d0870b01341d4810b008e195c50a81b30e6e24a44998c7511b20e1452482a51c2a5e542ef41458192013408583a9028a1cdc0238933142a23640d9838516ea29221c2d471185d0326026810b14a60ea44b583850e6e24cc49a88d90f72051432b83b10ab6154c50a8a470366353c3348d6706ce1784064859f09f213fc23e89f708820fcc1fa83b507760de4528878b148a09cc77084e4876324cc46c892918ea29241528e1512da10cc523847d0ac213e46758a14828b042c39b892918ea17bc527804d076229241528e15087205142b08d671429051652482a502161cdc49988d9125231d452381451a9e4b4472990790a1e04241d9cb6720750ec62ad8180870b042c1d4838507621cc4527892b12622f5472d87b5076613e423d844514a20f2433a874f0a290f265298a2d05d2042c1e48a5702322f64b1788bd1f6a097412443c9945a33bc0ed923a876728b45298eb11f4a19d435b8a510cda22f44ab8cef02310ec6026810b075229241528733125224cc63a88d91c2a10cc876847a870b042c026865717fe291c398896d070a29221d4c10b082610b47298a46870b195c4ce84832fe2173c3094381803629421b9c73302150db690a87528633168435a40538b560c62028c05300a10266096809886cb1ca4614434f80d650ea045c6e901150d361148db2869715a42cb40178ad2005a00ac569002905362b4814c869315a471f43478ad212820a4c5690b9900360a4800c868b15e400643438b1e003219ac581001905060a0800c828f051c00643318b160032196c58d00190c8e24e800c8643127c006431f89320032041c0830019038e39480e2863b00842bb43198d72281a188c5e311e501460288b56861f0d2c09243098792433a081c10302490bc61e9854a85db1ca43ce4287850e04da175c7a106790b9607d85c285c7151408842df8e66044216cd70d015d0b3eb798124859712bc786408b8116112a164c02109150b1e0128af28047008c56d42bf80d65b42158c025141501c613c807085571b549fc42a38d2e5f420a7c14f1a09092e00d824a854331ac0ce41c7a5c20cf40858f6706f63b946c8894d12aa217c3dc821b06ba2eec1f680a90506071c158429f86f6579a002c00505d50a660028430851b0014188428b800a0fc2103c005040d09fe0028c8684ef00146384267800a31ca132c0052a45098600285be84b7001456c4259800a)) (q (ReplayFast.packedGroup 6 0x4b040d0820f03d60ad20b0c1431a0a06f4002804d002e1f64399892b1252302c4408ae718ea058462d8237153e4ff43188e1505ae0b9211bc0050fb21ccc4948c75009a385400b8d05028600143ec87331256302c440892915ce31d40b08cbb18b606f4053804d046e1ccc0de892b12622c9c4948ae718ea18c42d08881257e03e47188a050ad508de556863105ca0be416b416184f2013436f942116860e942428d0b024e16842ba4143806e142400b8733125231d43ec8005009a32ec68286310fb6385449988d915ce24c4593892b1816029c28e8161156a2a842d0814282c32a8402680a7156a1854399892918ea385421986310fb6168449988d912621ed472d892b037a09ec084856101f209fc11b8a3b1c2a28142d08c0f1816002c7e6816109120fe484d427f808e192c17984be84f731d47c141f9903e2ca416b41ab86c617820c6c1e51711062e2ed85d906ce13fc1b1407b8e6624a463a853b087224d43dc893311b224ac605807b031a06ac630414382862aaa0bfc2f9014d050e21c92bf01f201ec039400b83622dd2002c0170016050c52c82ef262629b4554840d005224ac6078ce5000a0cfa0a1c00b002e147419f850920ea050c0ce810b01260cf408b8f67077a0dec17d8be1129e25349a5884910be0d4c2f2814fa23a04bc1b54143a0ea35f2055d261149d002e00b833f0a12341483a81bd01ba02ac52c82ef132e10345478733125224d463a87b91c2a2aec346876719be0de435b86cd0da6113c13f8ab302f22d9c00589a8815741d400b80ab0216024c0a783a3028606520a7d075006e02ae19f8d05037a1f64399892b125222045c98c750b7a1e043b785b71e3e14f449787d502561f6c4b08893015610fc30b888282871a3440481d5189104ae1ff856a820b404c494403f892e19aa006c00d028e1b4a00bc01723e21644214803e809f24ac494893510be2e4c5738c750f722f141f68997155229b4547830105aa0d7422d835315a20a0c071403f802e47c463684a707420de4027803f009a5334284812b0e6624a463a8104825704ac3998929126624d45738c750ff61ee4ab583ed07de0b9c0d981ab03625b2450d814301c627941998ad0825749545124105876e323201fc01707422d141bc804f067e00fc5a28f54807f4954515401784f6005c06f8c6d031600fca66876b0656076c2b0804f0ece14d43ec867508261cdc1a7893112522a8c51b96031cb61ed463a8f051a7208f448182c102fd00fe00b818b0256037c636832b2b82267c02782bf08560cc473585930b221d640ca8105181a1cdc4948b9315ce2f146a24017829e0e9c73581f90256053c4cf875911d6164c1d385911cd6013c05e852f0102005ca66901f007e10842848b7b0e6e2b9c49987fb22162b944058e9888430fac13992c2807f1b7c2218421284218dc325835a802f04ac0a7899f0eb223ac040852f0a6602f41d38331009e065400b803f0882114c020895f08fd114e5a28731125224cc5c987fb178a314c5154451868e19ca0a7c12b224a03840a7442b88b204aa1a7cb2f0c0104ae09594cd18da10ac13d80df08521d9c1a786ae885710ac0a7c14f1a0910ae2849733009d0afe1da9331168904ae0958e0b18da062cae0804f067e2aec65e8f54825709ec21582bf1a0a04aca39433791ae0cda15fc2bf032a1d92215c04f0e6609ec4948b9301c205245a28271057f30243b34271885610320ddc45b0bb105262288c50820b3cc413882bf195e54140a6834708a5005e19881491cd6164c4cf819508be06ec1d3803f020a0f7400b81a288bf1b4c7b89421093609ac00741ff87b205320fcc32b03f20cac0ff826488b716842d28a8e88b31d9c4cf868d032910a606f8428829f0cac095c32703ea06fa027c12b006e267c6368195009e053c06f8459085247c222cc0df0ed604dc04987670cea15840378e0b0a6a06840ed841305d218044768c0b105e1ee4487924119e63ac469c8215043213f457a404f806e053c01b804f067a1424156c0e7022e09dc7f5404f874231448928699098e03840df804f2b1504ae01b899f299a1a3417782ad01be11641988e6b0b261d746bb91490b4a06844a7894d10aa2204095833d048e1b34a10829b03b104ae13882bf1c8e049c095944288b3037c2149010855b5334177845901cd00fe34688eb133e1d7473582ad03b200fc13244599d821156284811688a71b4ca2144518eca30240ca4429885233ea227d78905dd06360c693aa8897045406844378b4e24ba218c3bf0b350f8e63a83e2885f0cf4130933c88572f1419f44258ca2123a211cd4f0249105e0888a73176a34aa208c1d50cd90f4e18f8670801b05041908f7300190c86190866a844f0f4c36282210ff9004e21d801283ef07dc11396a880030004098440f8d821e22191c6e106451026204866a881719ac09a8409863e01b2203c01b006d101607d80f904b50c8e191866a88034b743c085b72646240c71043f79d160a543e443f582ea18e4843846d2f390fc62168137015e187c30881a103b63d4a1f4c87b10890f9e193832b040606fa155c1af051638b207bc8510c72421c15586d50c1607f411680f71d2e114a1e4d45f0ec60cb4a32439186f20e443b3812487770c9c192904b073500ce5c985bd00650ea62d292e90edd0e6e1ba937d0071) (q (ReplayFast.packedGroup 6 0x39220f1c72f125224cc5c988d902aa078a0a4c011032a0524156c63d0b390aae827825482932ebc2068149191d078e397892b110207ac7938d290b4a353c2b783610aa90526399814903c61032150c2a112d5078e8a480648293052420681e32ab224ac5cf8bd11266236420686c10d7e0aac33d86790df606aa155c40d002206544958c0b260a45240f58c7d013a0a920f5d30d06860cb48f88f3283c71034647800514e60524002840d29761adc399893112521ed45738011081a00142248223188e338c1078a5b01ba050a0a4cbaf081a078c0a4873312522b9c35b81eb03f7083c11141eba86600442068d210f6603745294149881a11740fd4011802200da087d07922822452008c72f081a00447a4892880231ccc08789291726004420695d50291043e008810e82932f14032410f975e57642064011832a0044a2f810f0ec651942628e54821f0654008945f000a2f7c1a18a770e6624ac5cf851f126623644948b931102103455a8f450b4a05542ed83110bb100460ca840d000a00440f28a7714a22a843998929172624ac55a89870139004600880050cea3a9c087814909924932087ca770e662a842068a5112522e4c4958c0b156a4c1404ecc0b181e3f345cf8f451e4e49d48db8dcd134500461a88195081a09fc0f5810f00220272087c27f03d610341a88195021e079404ec73314a22ebc84a8d4f12522f1406683c7013a2a1a0f2c3a10ec5043e0f28ea70992043a0f5c19503d60aa6a2f83c906862f7a0f5c19503ca0d0c19694650ec6043e13f80050cea043c03682a928ca0bd20f2c195055631443b4837915421ccc4948b93081a29444958c0f126a1ee463a8ae70c2a2a1c1ce8bcd0b560c6c6e787b305f2368c07c81eb03ca10d2155c27f000a19d47538149021f1034087823514a21ccc49589311252302c5cf8c0f1cb62b9c5508a87156a3ef46e68fcd05ee413c4e7414987420522153c2fb06f64654672429997262b9c186828285170f54141d26b13c509fe0028a7684f70cf4473886d0c7a091c0d0427585f241f463d85eb0f4a03e414242719cfe2a12133c5b909ae15aa111c4490c6d07eea19877283c750cc3b841bd87e64ef41f7418189a2134c72f416d90aa098441d942f0bce1794202415b833a090467a92f515da202407c81bc829f24bc3e88917166e106c869414394625594920410f956a00dc3998a771256302c6078aa114a228ec83d8fcd24b607ac68c84190e52179c164831681bb0e8406e8c2f04f2391a075c9f7166e1c1206ed249185e541413c8ede803b1cc449a87b912562e7c7de854711160fbc0ad8d4e802f2b8c2044005802e001400e810b01ba0aac21680370d2633bc0a281db0cda1adc1398179026e187c0d082e9013602bc0ce82f907e2086411e8827104a20a46078ae71222471c82482d70b5a1c2206ec00501ba1a4c2138e4d0329037601b801d802e0074053800501ba10b404d80eb021e1a4c677861f03b61cc44958931181e1ed467288fc821f001400b801d014e03740758bff085a1ccc4958935181e1ee453282fb06f60c5405e81fb0ac22642075c1af1c5a1a7473582a71a45037600b801d014e001421680dd01d633bc13981db12ba0faa06ec005003a005c05380dd000a007402694b30e6624a463a87d90b423e0c216856103c503ae3498c4881bb3414a3480dd03b6456a074ce3b2d1d00760028e890039039605f80eb021d034617e8274803b00142068195084e1aa453283bd175e09c2002c0e5029e02bc00b8005014e050c19e8093009a147414c81a101d204dc22a80af067a0bec0fc83b70bc60dec0ce934d04ce3ee4441801d075e21bc422821f11e20b9407c8bbb062a30e406887e5100d03a604985e3067a1e3c665828b1a4a30243e2816d0a120ab496d80e90039053e002814301ca024c00b814f10a621c40c080370bce179419e80a706f6006c09b821b0c2a067491b8d1b1aba03b407c845483030014072840701ca060409b421b8772461a0c0c0e5002e00140538143067a053c438885306f60bec1db923719d236741f68bbb034a039c170803702961b7c0c0884510ba086c1ae812704c619b4a1087592995060630a82fb0126147418a831303ca3ee4225822310421fa20a7c017000a029c072809302860cf417d837b181e0c4c0f281ed1342068442f804d033a0edc10d835d04c6060409b814f006e179498085f50dbe04a433984ff090a12d20c0ce6d0daa24140b0414f802e001405380e502863fbc19e40e58286005c00280a7030203945308a9f05f60dec398910d125624a449a8ae70f7229846078ce505f6559c7f792b9022a0bb2072c143002e4b840c08005014e013428e8731125624d46058c0f10be1ee462d88830bc6179453180e5076e0dec0848bbb029d08de3d5880c837b17940764181837a050c0028733125231d428686df009a34143ec8e15086622fc9608ce31eea0d6c0c094211dda01a4a9c8346837b005c0a180051542029c026851d25c21ccc4958c0f16f224d43dc885f11061794532964906f62eec6ce814e82c31e3c5ed8cd31cd9050e00b8005014e013465d85091a0a050c0b0819d0126045c09b8277046e02bc17c81f9037a09ec29d88b918f2302c46a9759031509ee17c81f90bc60b940cc4237814e1b7c7c48b43076a3ed41ec84eb059a) (ReplayFast.packedGroup 6 0x1694694900301ba2532027c3b706a23d5453f8aa90e660c046a78929126a394c5688ae7060e1ee420d85e3022a055c55982c724c20df402740d781ae0bbc049810b229216944a6880901bb22040ea87c281af1be4730899714fe2aa452c80291a9e0be449580cd018a0c2472989c3071a106c504891513be34aa068c3c3125624a444185e30531008e00b80050616008c177811104820cf42d29149074225344a9888111b215bc6ab812717ca4df41f0809d82f2253c42a8ea1129a1d04290803d022a171a011c01700462d147aa8a6c8047005c00480110d1a00141d08c51004601dc53f8d671a9e28ac05e8c832aba57041ba8e4702d2035c1a540779cc2005a011c011002e037422d40178022005c004868d013a008c03b810b05de0cf40ad82b880ef0024008868d002e027401180d100ee056e3288d41010503469708b450022002437c800514da296c399892917262b9c93283391862083c0688a6321fe0b5c63e81498e6624d43dc817481a31b349fc40238c9e239a00bc0230126001408882ef001200443468241002e042c17c80d1013a0cf41bd8773053e253c4a6895504c6212442f87b90822373c84b92b91d8a2614ba7409d80120044346809d00220024346800d28ca02466858082802f008c17780090022024419e8093002e02bc2f1900301a3008c032827680bf138402f40ad8bc61ccc4948b9312622c9c4958c0b0a9e46dcb0e87d5134603440f68b30813b0c7c99780828047004400486f9000a1d3404e899714fe2aa4399892b125224d45cf8ae70f7202b455985e302922d14536816b1aba58cc10f81572dca3ef4011415783620dfc1f7402380462824b8041498bc6024483e8a58815b0044004824b002e05bcab1409d80121be4002815b02e605b45a2809d25c21ccc4948b931256323c056814902ae220a0bac5af0b621f2c03c87f3108606f40d990231a9d05b600880090e6624a45c983c30d1a1dc435b816c82e7056c399892915ce2e4c00486f90c2a05bc5a292e1051505be00880090d1a1b340b6ccdf0105056e399892b12522e4c00280090df2005c0088091013a2d140568149191e3fcc0abc61915d50526530896f0e66178c4958227172a2e7c2d785b10faa2b44058c7d7006102b6531873306023e6449485b117262b9c141409d94ea0b7c1e1892b125224d45c98ae70f72296ca518f672c6632741e783d109c203643e8809c81231a3400683a118a20dd41a1832d2d19005e00480110d1a1b34191922d064219b418f91f120220d0c1a28335002e102c137829b04d60f74195800f01aa02c404881a2807b2e7c01e409d836620fc0de409987861ccc4948b9318621b5a033c2a518f90046008803680a7229c280405181aa0ca2008c011157500f6440852108ee15ba008cd7d0b4a0194a844009881a0654008809d007a0024085805106a2079c15440518022065401e8009013a17040eb403d813a0264057803d000a044409b819d081a024c02980670ede2d744a7894d12a20ea40568e931d42362475c88811cb630cc61d85250ad6421402881c904ce055c1ff899a80cf014c04e8011032a10340f5816f0022065415f405380a6019c2064053813a026405780930bc600f40028111026e06740088195081a045c13b89011c9e07ac21c843b02164be40298855140502660088195055a05240b6809d0132042c0498615007a00140888137033a10340b9815b04a22bb40d041738292027404c8011032a0afc206816f867a0ef40e34149813a10342d2814902da25543dc894d10be253c42480990216024c00281110022065415f8bbb067a0bec1bd911d06e64ae4189835d018a5d3a01ec011032a1adc0f1803c82db027401e840d02da09043bb416d807a10343b88149813a10342d28011032a0ef415f833c8133185401e809d0126001409b819d0022065420681eb0b4a05244a688810ade15ac0ad80dd04a20cf40d091c504c210bc33d82f10131056e08885a5129a22042b5856f129e3a844a988d918f225440ce81170e823ef433481bb1e3e176c28f836721e627dc5008311140a20ec1e281cc829302742068195002207ac2d292dd0eea045c06e833c807b027404981370022065420686b70d721b040a4816d02de253c4a6888104821034008809d015e042c0028111026e056c0b9856b090a11241118ce3007905ce04e8011032a103415f81c682b7215408b91bf02b505be2068195002202740b68c7d081905b609b86b9015e09dc2d282bf04a2075a0a4c011013a04dc20686b9015e1b0435f86b70126065498681eb0b4a05244a7894d12a631e444088d90ad6355c24280e70cd619cc571869902e605bc14695c106b6562c111816d022d05268a481ea813b0654008809d03c61adc00280090e6224d43dc8929172624ac5cf86930ec22da40ba8379029210341ce8e4915c20aa4a518a6712de29141d58dcd05020a747d685c10dea0bac15787a924ed078e349876116d205d4336866b053a2cd4036409d881a39f4002840d0292078c398892b1816316c4948b93223243bc15a86b9013a2a7a15ac1e3081a0524877800522320044398892b1816316c49a87b912522e4c0ca8aa3155a271c15a8f6714ce0afe2388343065a519479942b58d8a1b0c2d8876d236e2eec0b589a283c705240088195081a00140f581e32232))))) (q (q (q (ReplayFast.packedGroup 6 0x6c09b803f067a098400989c8807f0d04004804d000a0e8403983eb2df65574192867504e6388c1a581f5007e0352039c01d015e0d04049800502220e84aae8325017a076c2908ba71695014600e81170012013413b8d5b01ce011c1a0864b2692013c36f82cd2cae18bc67180890886014405489e9290619b425e8346809f007401b40398012001414b401d803a01cc0278009009a01cc00e80390d26014c050872f125624a44408ae71ca6104c6b88cef090a080c689960a814300240268073003a00e4349830b06a20e84934842107d6246c139800f0e6607f46a7866b0936124c49580a1017a1214036888107ce054c08480cf0fc61ffc94d4073800a002400e80390d26014c53a873112522b9c03980a311ce296c1db86572bc9028e1d0815080e70014004801d00721a4c0298a75003629e4398892918ea2b9c49887b512e601345378e150c6216cc21c83e31dee27bc0bd8a5b14620e841748f651235014e36f88510cda0d6c9fb4039807209fc00e804f976e147c2908413017a30bc9c792c720fd00e602980390012013413f801d0bde0c2c399892b125224cc5cf8ae718ea236428f8413009e1be434e84252c16168496891e903020b2a027c93311b224ac5cf8bd1125231d4573804f150e29945df83e31ab9014e01c827f003a00241d08e2d1a9e1ccc05e893119061ed40ed820315562ad491e8a3a8073002400e827f007205840268bb10c2a17bc1858733125224cc5738c7511b2013e5cf85210a3e2f4402983b70602357408a804f1105014e52e8a670b420d9c8f48126807300246b483a11be6320c9c7839b007202ec998808b1f69008e84481be803b0024011801b009a0014039801d12fe2a8c539956714c21ccc180892b125224cc6a78883173e2b9c46c81150a3e3e4c334836701da013e86181cb046d0076039800900460c2c00280dd0012013400d873312562e7c28f893311b219a42908bd1126a1ee44948ae71262396c42f876b003a013c02983670146178c05840a388322b9c5318d5d1a360edc0ab8307002e028c1be82c680a7299c4058aac809f00240268669173e148428f8bd11f7a302c00d876b0c2a1b7c029836701621ca42f885f524e2013c3e88af5018603aa058cb9f0a3e10642908bd11f7a220444183010162200c44d8477033d014e53381fb1ab90076399893311b219a44958b9f0a3e2f444948c7515ce24c45938e5b1816007430a85e300a6533c1b3881f0a061f5200ecb9f0a3e1064334852117a2220408f8367024e297446f83b70039049e7128e150c62002c07c81c2823f299c22e8a8906022d9c5848ad081bb013452d872f060224a4b0e8ae718ea29d46ae86df041e4b042198e15044629ba039c0090046006c185804d000a0e841f5827300e625fc5518a730e6624ac4988929126624d46a78b9f164e2b9c63a88d90f72147c334836701ae14dc4fc813900ee1e2c54f83b5022a03b406e83f9076103b639483fd066d037608a8b8f0c4603d446b81b3241e10544fb83f281af147c6a78a830b42389400591e9005e0eca039c0730012008c02683a107d609cc06b89f9027201dca0c878b001e0ed43978e53125624c44948933004a302c5cf8e5b15ce236429080bd1906076c334811501da0374b8040ed899a006c556804f01bb19d40a8404f8bf61ca44d3804e81af01cc004802300360134185876b0e6624ac49889291266302c5cf8e5b164e236429080bd1906076c05480538a3e10642908bd11f7a31d457380d70be203740298a8906ce19ec1ed828f171d014e63a85a11c4a3854968800b16c22d9c1f180cf16fa1fa437d805281bb2ab454283670cf6168470a881b021d035e33485fb2e021ca45a98aad24e2002c1b38af515ad02a61d0800907d6013400282cd08420d2410440738742002401183eb000a01cc00280090046006c53c872f126623640268367126a1ee44948ae712622c9c72d892b181625cc1d083eb04e60c2c4fc81390f160ed403b8a75103e05ac0c58b6d0b4e1f4440980a90cf22cdc0d58701250102a620b857f03dd01de1d083eb04e627e409c9419001e01dc571815080e7006c397892918ea24c45938a7912e6013453785a11e0a3854318843301f2027453a807b00e502760268df3059a4b041a4822c80ef0e847a88c2f03a6059468540238012008c3c7807714ca1ccc180892b1106543c465816080ef51641d081e5181256cc0b4839a80472a84004804d156a1cbc49988d912522b9c4988e5b12562e7c13f8bd100460d441b396490cd20c0400ec01d24be013e938892e804700240268ab50e5e24ac5cf827f17a23ef449988d912522b9c4988e5b110229946a78669074202f47298367190610641cd81270ae6123444f889b0f5e02c492f9270802f0c0410d923706be04bc07640118b4a24ac494893302fa2e7c4408b9313962364017851f0ad61e048ce83fb1b59002600b8005004617bc004804f033a0bbc088810b0b4a452417c8ca91dca20244a689131b26072c440856b0ade100c05481830f4e1fcc07e40098022008c00b8009000a0c2c633804f05de044412081a10b4a45244a7894d12a6215444088d90ad6355c242922d0d9a1b4c123809c809f00240088023000a01dc53f873312562e7c28f8413023d008e00b800900221a34002874d01ae008c02782ef0126) (ReplayFast.packedGroup 6 0x24d43dc893311b21fec4948c7515ce005c02682d714ee1a4c054910d06260b540ed892d0176071467785e900e62864058816701860edc9348a5a8163002c05840c394de059c1ab83b50f1609cc080845708d6006205dc04f15a102a60048013014e00141bd80a914b502c62d085b31c4a2d9c08640a9802e0014004804d0026029c01f8733125624cc46c804f181e2ddc4948ae714ea0b5c53b869314f20de41c6818b0b420544537404f802605fc004403f802e0024027803f1c59028e3f7892f01fa08ba027c009009a004c053873312562e7c02780170ed6147c20980a90e6624ac5cf8dcd05f2028a054c0170026002434986df01d233ba051c73312562e7c28f893311b219a45e8892915ce24c472d8615156a0d9c6c28413211627dc2c1870481430284399892915ce24c472d892b173e0bdc6c28ad681431414344838d1e59013e002804f14ee027600b80090dbe4342039c1b301ca3c2c3d289610faa01cc27e85de809f00240028733125231d400b804d14de168429d84330c7a3b2c316403f835e1a741fa40198b9609742a84017802e00242038017012600fc004804d000a004c0538137015e04440ce82f903f201dc02788d30cd20d9c3e88019122a053c5d38fbc80335d645cd8018809f044417c807703f2178c0ce8c0b173e0c2459597591616147c1bd8b37058e270c418821f04d100fe0048017000a004c053803f0012005c203403f822200fc42988b911a6243c08882f900ee013a044c2f900ee19a40ce811704ee352c968853b01ce13e427f8433008e11f4209851f116a213c00c80e32ae101de066838f219d013e09b804d06ce19a402782f90c2a024c0ce876b006e1b7c6c2908501d61f4411183bf193d013e17c8137009a0d9c3348615012606743b5811704ee4b4429d84ff086600dc9608d85041e03ac08d92f4807f2e7c6e68b0b0a3e024c4e18c0f18160be400c82c70bce17ec33a80370dbe19b413187e1041e0844317864b034100762f485eb12c2001c403888d2891005e0098009000a00fc00d80a7009a1ccc150892b125224cc57388d9002e013c00e93fd15462a7c334836705ae42543ea806998f61464441401d803a013e399892b176a3f1200bc01b014e01343b5804f002d01861b3851f0b4238548f4802f15f5013e30a873312562e7c6e689350f7224cc46c892915ce220449882a1003a4ff455186691106425428f83671b0a0ff472d908b13ee0ddc38482b10622072c0e783bf05890076399892b1f8a1ca4399801d1255010616482bd062d005e1508a73014e0be400d8a790c2a1ccc49a87b912522b9c495885f009a220c8db85e50082005c52d4041809a029c399892915ce31d449988d9003629e44958c0f05f249b40208a6f0dbe24c43da8b1f059a088c10781428083168495f800b2282038a01fc00904fe004c05382f915421ccc4958883003b303c5cf85e70bca3ef493682c91a9d00660f6838d1b9d005e1bd83b7002e3572009c009000a0074088801900260cf413083b7007e02bc027801b026e01040d08b1904320ba44298857173e1ed428f823d00a3104c1494041809e0064009865711cd00fe00c8009009e1a4c02940138032002400983a1009e1a4c0a8401980120134002801d0222024c0098537033a006405785e3009e006c09b803f067a09841db880f2ae220ec441881103722c74593841b0832218443988d5117222ac40f866906ce14843d78079125e04b405e8069112a20e42a3828d087a43e40d28c3926e22d2a01fc0190012013c00d801d026e024c05785e3000a044400983a107d609cc4fc813928321e2c00783b5007e0684030930f05d2144c22280770ab630bc69f81512d5201040ed867500a101de0d080e7037e518c19382bb10e500fe02780130032001401f8c2f0742342c0fa86da80d3067407380c111ae1e4a00cc01d001201340498013033a013c00d80770dbe04dc19e83b7011206841748449044622fc107835b090a508433680690cea0064776859f06ae15ac15788c7119223344148e5b0f72356439e4019aa72337400c834681131b7c9d140738b4610da01cc1bf0775004e00e8117001201340028111033a09dc6ad80e7002600e419e8261076e013c00d8693026e014c057973710da09ec0d089d710a621647fb85eb173e220446c837d005e04a42b74039803a0024026811704ee356c07383a100720a2409b81a105d2013c34983eb1236014c13981db015e19ac10c8485047a3aac4134013803a045c004804d000a044413b8d5b033a024c00981a1009e006c09b8089015e178c10c833b013a01cc130409d815e08640ce81f9013a19ec0c588d51d4220a428f85f72481027605781f9022e0ba447786bb11ee045c057833b0bc6067441d89d7110620440cc957111aa0f0441388e301f2106c83c89be80e70c14181807312b619ec3de810f00860642044c01d00260684004804f003604dc1748093009a045c13b819d0dbe022419e8261076e328443988c711aa48dc0ab8cf318ba15ac968837d0f5204bc2548915042a277c3c94089801200740268005022e09dc6ad80e7074202a41f583491906027422180d480e70ba4182830312c2256c3df804300a2076c0f48c83021e02f462c4051824217ea009c01d0126045c004804d000a044413b8d5b01ce014405785e3009e)) (q (ReplayFast.packedGroup 6 0x31f2051c3c30d61027633a808f012f1b3432181a880ab01540304089800a545c662405580aa3984560824b157501f65448c75172616d496e85bd0b6e1e04363407382561002034c733000a24a45c98663178901560208055155201a40028de5154d01a60028aa7011e19d455186cd0cd61214398892b17aa3cac49988d912522e4c440897f0c2a16947249675178a15c43c085ed030a13ec363405580820154002868480ab01546f2800500aa0b3c398872901a101560208dd9000a01044c98ead0e62025c4958933126a0d446058c0f110223643dc805500e601a40d8923880e70014331936e80ab015425984ad0bfa4cdc2f385e5253615cc40180a50f4901a60028993141101060028a4d14ae38040208061867e005a020ca590c2a0102028c5a51d0d0106002873112522e4c793893311b2295c2d28e49178a2f643c086c707ca304a00bc051002e024c0208137000a049408880af0bc619dc08591bb0e9e25047498ea117da27cc0174041800a005c049812500a204dc33b81110e9e251446c894118f221540858041009a39c40d0864b04a20222020c005002e0bbc049812500a204dc33b81110e9e24ec5c989431cb62504750810b033a018417c8f271e8a01cc0208fbd122d01861cb81ed23950106497840f1822463a00bc00500a20b8c0028051002e01044bf8aa7149a2a8c54f872f02e211e44958b9f17aa2c2c3a9916919b201a43e4404180a2010400280510146005c024892b126623640028abf13260184026809c802f001400b8a7d14e601447008a78802f005c52680052d65005e00b8051008301040514017800a0144024893311b224ac55f899301460184026801680c346dc4408c0f173e302c6a78dcd1f7a0d9c84a8e53119e27cc20c8ec7238e1e941c18803113602da00bc00500a2028c024892b12522e4c6078b9f157e264c206927500c20be47938f45125e3ef46e68883002e01f2030c0050092018449440a3800a0e1204ec0050e6224ac4948b93198e2b1c5588b7d0ee2178c1c3407d800a264c55f873105f209444958931125220445208ead1816303c3da91c71a32063c7d480cd091101460028051005600da03bc00505de049413b8dea80831ccc4958b9f181e2f540204061800a2b1c5c98f271326545c12a8a8c80a300149d2800500ee5acc002873312562f54028801b19850146399892b181e2f545cf807700a20104002873312522e4c4958b9f13262b1c558938d1e4e373405640518e6624ac6078bd5173e01dc03e8041a37a0184020805080c31ccc495872900c101062f3804080fb001403e87331256303c5bb8253000a2b1c39989292a2e0aac54640418bca3ef4020407d85f201de002838114ae25ac5268a591bca1ccc0be808f0d0624ac498892912662f545938b9311b21d4c0aa8395290e2d940558a4880e70e6406692a280c3302c5cf8bd5236e220c8de8f2b05fe0b1cb7a852280bf016448a888d12b610740c6405780362ae2006c1411e6a0032028c735125646dc397892b17aa46f423c8ad105fe0b1cb6b8b88809f000c495403f800a2ae2017c52102210076008872e802f269c48b80bf03da0c5a009c92915ce24c472d82f71b0a1c12007ca1f1c4a2a0a004ca5302c62ab2002c009003a101c00e8137001201340028111033a004c05382f9005e003c19e837b076e433c02890a110a621c44698d1b1e4a086c1f683670faa1f4417387f1021e1684811400f805e005c34980090026029c0268005003a044417c8077026e06741a89269007e433c06580c501ce014442988711172234c487866906ce013c02b828105ce0ddc1f681a5076a0efc21887d5100222643f8813100be14dc04e835701fa02bca4887870f164fa40078219020226340d0813b0335017e02b804d06ce067408b827725a214ec219805f015e42ac21c81e1091a373c1f4856c80bf1b7c31e8ce30f9d013e00e8009009a001408883670cd2004c05382f900ee067400b85ef0e9a013c29b80a3122e129ca32805e80a30024002801d0222005c00980a7173e303c28f80511b9d00fe017801d026e00fc42988d3121e002400980a7071a0de402fc01d001201340028111002e1a4c00980a705f201dc2f7874d02a2013e0ce811704ee4b440c584ff1e263ca43448704807f005c0048013014e00740178693072200140888b9f0a3e104c00b86930c16004c004804d000a195c0a282571f5a12ec7da92df069500be01b801d976200740178009002e38b41bc869d0026029c6078dcf03b601f2017c009003a006c13f401d80260024053873312562e7c02680730a3e104c49988d90cd2336c6078dcd009e2ddc4948ae712622c9c01f80170bde1dac00e8cef03b60c4c1c6802f00be0d9c1c68d4f018a19a416b87a913464b442f08ee707ca25e202fc733126623641b3892b173e147c6a780c519b624a463a8ae71262396c0308d850146422c48b402f8012004c053804f0e6624ac6078017173e0134039851f082617bc01f8b77003a33bc0ed8313071a0de467286931a9e031449988d90cd237344948ae712622c9c3b58aad14ce0b5c934802f1dce265426683eb001d00be02f802f0bb6176426a8362803b1ccc4958b9f0a3e353c062893311b219a44988e5b156a2aac00e888280e700fc0028a7914ea004c00480a70e6624ac607804f16ee) (q (ReplayFast.packedGroup 6 0x1cc44948b931e8a24d43dc892b17aa03a44b583df2c7e4f941f9808d02ed010600480a714b21cc44948b9300ce005c00480d3014e010431f8a5314b21cc44948b931e8a24d43dc892b17aa03a44b583df0ee258fc9f286b704520d34734844d02f205da004cdd9018a030c3998929172632046ec807101ba034c06280c30e6624ac60782f9212e24a457392bf173e035407e80090bde005c30a80a0818b376406280cd002e002431e94d3007d03161e1801700121cc44948b930ee21adc86840718012011604d8016805b3d140ba401781a605cc038804501d6067411d8137015e0be40868017022217bc63f836d1282250c4a396871c3e17a42f588551cb61ee4062895b12c2204c08a85eb031607c417681870059062e9f2939f030f1aec21841158cfa19fc164410d82e601c402282f9015e034c09b80eb021a045c8128093022a25044248855107648340ed92bf05f20b5c0ce80eb085a183c30886570cea068401689b30d761f5208ac04502e603ac63f8070821b05cc02280b9021a061c01b410d808a034c0758bff041901160b98071009a062c07e80d10e660be4495892915ce31d416b8045018616cc11f82750fa901160c5817300e201141bd807b030e00fa022c18b02e601c417c910d007e062c068817300e20be4399892915ce0b5c4958c7b10be303c07e818700f6058c08682a7022a087c022418b82e63764038418781a6061607281708307178c90a838882e7034c206817301d608ec09b80af0d7209049e8417381a610340c18dd901a6050c0b9418381a6293c1ef8b9914a5000630a8de90ede19f433f894f129a1f343d6883b11022fec402856f0ad602142018179000220320c0ca890946289203acc1d00e905fe31e8c2f21a211242ad8cbf0dd20d5c94e417b8d6e3ba20bbd275125e45a448b4175937202ac5c5417381a205be5cc80d482db2f548b383d10be5034e0b6840701a505b6069801b007e034c6ec838082d3030c0a1942c824b12cc1c985ec81a7034c177810b01d60494051c615017217bc63f8941128e21243dc80a28113019404441618d9a06a2069c16f024a05a4044812502c205a4074873312522e4c79380dd01fa24d43dc8ae70a6e050c5fa877105f24254069897882d305a46ec9487149105a66ec926114a1058605c809b0249052649988d912522e4c2d2876f0f0205f41b4412582d200ac0b4814902c205b40a18124829305a40a4802b805600da0a4c14902df03346ec8a58829305a40b0816d01a21be43998929172605bc11a814882df320406141498e6624a45c9938d01d22b9c29b81430ee6052467a416d8e6624ac5ea8b9f017217bc37c8de517a21d4c14a93a70a0a17b20b0c161148d05a605c816d01d6042c17780af02d2146c0d0416982d200da0b6c0b90e66031cadf803e82d3194434581dc8297061c2b540b98012024c0b480eb02da04dc33b810b002e14749e581a1006e039409b80b9015e01840a540b981d64fcc49d887b1286396c4a08d891d2619dc2f190d31c7205bc19e8171017212ac1fd889713e105c670389f91f6a0974099416f85f647ca0b6c009080e05a600480eb021605a46fe811705de0904618416ba4c200da0b4c509002d00160028422819300140644167800a56f2015c0050055059600294a482c70014b124103800a040a031c00500c50586002820682b70014aaf4157800a065a0a9c00519d905460028258829f00141874145800a3be20a1c0050cc504ee0028ed0827300141714133800a0922098c00505b104be00295d2825b00149f8412b800a1a8a093c0052de10496002824282430014a8b4049800a012208fc0050461046e002950082330014109410f800a575a086c005246103f6002899281db001409940eb800a0492074c00514ad0396002811881c7001451440dd800a29f206ac005157d03460028ab0819b001456340c3800a2a3205fc005154d02ee0028a4080f7001453540738d06196a013c63116ea3fa462e4009800a5ad4002802700e600245588e01155a017e00d8cce8013001403980a7009a009c00b851d0bc602ec398892b126224a44998c0b17aa396c63a88d918b6002455f97590a12065c0058e150b4210e4441807b05fe421402f4009804e02ec03980a70e62002449540bb800a01cc00d873119aa24aa039c02700e6293c5d88005259a2ac2039c005004e1cc44958c0b17aa316c03996e9158d01ce002873112522e4c4988b2712562f5460585e302ee295c03980ad9e4e02b205bc6811bc9002600486770499015e002805681631cc44948b9312622c9c9ee892b2c52178c6058bd500e624d43dc80ad011a0f1cb1f8723037902b64e085f280e71a0c3a882910bf501563988929172624c4593892b00aa0e2c5ec405597aa45442f1854f16ca0f344c44027800a5ad402a873112562f549f9802680c3001416683d900c5009e00280550df2009c053803f00e60014398892918ea2b9c37c804d151a3854219806080e704644924061800a4b041078c6300c5015602a80271bb2029a02ac005004e015c55f402780aa009c0308055008201cc398892b17aa3cac94c93f30e6224cc46c8929172624ac055897f122e16947248e09081e1becb624073802e1cc44958929172631d444080050c2a41dc2d280731c2902ae33e8de481530c8c2c340a5ac26) (ReplayFast.packedGroup 6 0x4362638008821723840044103ab160022080c1d9001103ee972800881f3005c3dd40f7a6560022078d32d001103a68e9800881c3038400440df81be002206dc0db0011036600b81f281a7005c0f740cf802e033a065c39f001103261028008817307f4004406d84060022020c34100110066005801b007e017c005c06d0df2002c00c805b00390066009800b008201b439b8929172602e407680cd028600fc3b886b700310316004801f11c2341205cc0090d161a841cf814101b64e3c79740b78d160062020c0090682010203ed23314dd01b6005805b0df20424036899701e229fa036c00b0026398404a80090c9e347c903932b00da050406d938f2ce5002e00b800b00fa037439889350f7224a45738b93019a04247938143036901f619f800b00d31cc44948b93009f03340a18bc4805329d418680688017013c37c810900fa265c5548a43005224ac4988933016e2f5444087b511b202e419f8509151e116c90181bb001615ac2678200817302dc4cb8a7f02762f649d380730f7e2294b5681d080fb39840534069872a17ca027c04f019a01a405c405d80120d046ff91f8809f002437c810900de01744cb8a7f009e00a202ec6f90212017403e40b9814e005c06681090e5e24a449a8b9315ce1ee47938143172a30c43b88bf5024203d4a598d4f01b902560418009001a0252053c72f12562f5465580a38012004c0068083012b09e4685932b0d1e0f4a03ec00900de08d44b98a730e6602c44948a7517260944a5d407b8146262a02ece53004a03c202ac0091bda22bc69540198c9e06a2009c0190026017402a808d007d004e02a80bf014e035439889350f7224a4573892b00f6006402e83010ed603f430a807d0186220c01f80b90176058c68d8fd305d203ec07c837f012a004a05cc6df0c96338c9a38433076a3bbc064407d80aa029c00c805d00fa00fa053c05500ae017602a873112522b9c5c980cd00f60064570805d0d6e083c1118c9d0185014e0298008814b060456040a397221b8a04ec0ed013a1d3a046c009009a18f436f82a31e764fdc31689ed088e110c22840558032015404d873312562f543a786751caa104cb1a407d81ca249202ac0552d2901c603e8ac0801f1d3c33b800e80ab002400c80550036379433a80f7011d015600c864300aa1ccc4958bd50e9e19d44948b9300e224d43dc8b4501da0064ab086cd0e3e0b747c54071814a29b202ac01924c25732028c4391352243472040358e6a24ac4948035110501165cf8c35000629e201acae718ea0a1200cc051006a013400c804501fa01ec06a80e30e6e24ac4998935173e23643dc814500aa0374334920f06ce17842878cfe80ab0114068873712522b9c02a8bff02590156022807b01a2202c05f404580120234051873312562e7c5ea874f0cea0154101804480ab014401a804d00321ccc4958bd52ac21d3c33a892915ce24c4593805501ca01c405388bd0d6e097461e83b5026502b65f18008814f1ccc4958bd5024e044c6b340a3811a1ccc4958009006a013400c805117aa22043a787530cea0a546ba85090e6624a44998ae718ea1fec46c8c8d2ad6459c03c867d06ce245c05185a11c2a3174169856b2a5e0ffc2f5812881470f2c976407988ba2a246a58a248033006403c800910da046203cc019020601ea00cc05101ca023403c8035009a016c02a8731125624a44998b9f17aa22045738c7511b21d3c33a92af0ea602acab08019186a582c0898c5d023a0fdc87985e90a310066004855b117a09cc617810103fa41fc00c84570c19016e004842d01be158429a8d051af6016c9c740a1931603c453c408d80a25a5203cc00900a21cc44958b9f17aa59041018dab0e9e19d4022c611082620ac0224051806a006c028803e80e3284c9298a2e80ab2ecc0b24051806a006cae640458a3e296a020d4db001100d602080d1019a043c0b78009008200d408c8c67007d0106b04813100822d145cc8e6514cd0106b04803501da1cc44948b93191e1adc4958bd50e9e19d4327804117b206a46b14041801200d463395cc803b037400e80cc806b00d4020807b019a1cc44948b9302423d9a01ac537006a01060228731125624c44948bfd18162c9c5c98c5b008201545318a6d145e29848ce91031e4e01445b240418e6224ac6058c5b12522b9c4988b2717aa01c40208ab305a2290c68885e3060202dc8b391031b2a2c6448b84df07950106398892b1816316c4948ae7172624c45938041153e082c51b404197aa45440208355016e459c1e8830124d616bc5c5404197aa0102038c7311256302c62d8929172624c45938a6314da28bc5309103015900d607e80d100f6033405f810f0bc60c041138731125624a442f8b9315ce2f143b88bf507a2017480e80790f9603643538839100a430c01a90f91711011611a8e65008901563988929172601546948aa880ab1cc44958c0b18b624a45c98055027a2aca02ac0550b4a0d52033c9e70bb501160b38a6312de29b453086f9016101068a8816c802f0c2c004c00901d608ec02082ef009a01140888753128a23644a08c791d4202e42f7810b05f2005c08b831906d9005e00480450222042c075804105de5a1c06580e7017205fc00b4045808a02e2020c009021603ac0518016801300240698a53008228b417480a714b2)))) (q (q (ReplayFast.packedGroup 6 0x54cac38c7d07864e9c2d885af0ee206cc41180448007005c11a86f90e6624ac6058b9f17aa316c02587530e9e0a5400185210a3e4e9c06084b30bda00ec1819262809729fc53980b114e9005e6f2800b002e19f433f8677143e25fc54f804b15061cbc4988929126a2c9c5c98ae718ea1ee4028804d1b8616cc20f80f320d210e401a8303060a283c4d482e10359014633b8a9f0df2027a025c0170cee2a7c37c808f009239fcac34017811e005c026801b13162ab455186810bc60124544811d0e5d012600980198036061200bc7311256302c62d833f0e6224cc46c800b020a2aa4515868117b20e5403988a50381002e005801701aa004c00c805b00a201740618049126224a472d87b5172631d491980cd0096034405480bb025e3ac426a8507007e2bd402991ff0d2a431406d81db0205012e02e8049125231d449887b51cb6005c061805100b6002c06a810918ee012c05d8069025d0176028805b0032005c00580130e6224c44948e5b17260174054812f0d6e01ea02ec0130032005c025804080b7006400b867500c2012402d805d01a1012600b804880b7005c02d80c3009602ec028800b01aa03f40848931125206243da8c750d7a01a635d8d6100861ef428387d080c3005c02d805102d2033202dc0170cea012c028801900261cc402d804100bb014c01f4041807e007c0204051802e013403280c3009224a45c980a0809704a400cc0170016035405f8731125624c44948935173e396c3da8b9318ea1ee400c80bb00ba04bc75886b709aa018406180a10ed601340288069019e03747de8507009607a412240cf8016005c06a801901761cc449a87b9017e24a449588811262396c02e812f1d6213545c982e90d6e018406180a1009a01440348fd306f20fcc3da813303b60d3c862831080d31dac1df83c115e9014600b800b0e6224ac6058929172624d43dc80190176017406a89311cb63ac409786b709aa01840618b27017e03f410c8b4b00d226f461b81df07820c1402840a199020332030c01700160354174801300c201ee02780e513f101a649b90d3095e012a030c04d019a050c16d8c7c80bb005c00c80bb00161cc449a87b912622c9c05f80d5023619e433d804b076a050c03180d10bc605446ca404b802e002c06a82e901fa004c1a88fd3250203e200cc00b002e1cc44948b930026012c00c80c300ba48cc06880cd00c200fa00cc019046a002c00b8731126a1ee44988b271cb624a449580bf01aa03f400994b301ba01a403d80d101ca30b203dcc0b0bc638e45a590d31022261420c83030f56258440c8431256e034a034c04b002e01a200cc04b0016005c39880130236016c00c805d00c2034202ec04b002e030c0058731125231d44988b27017e035407e85e3103e204418183050a0e26a41b240198cea002c08d87310096016c009855b0031016e4948b93002e013a025c0170e6224a45c9804d019a31f4090800b002e1cc406a8929172601340668143173203443b886b72745011e36f8c488063302c03d8bd5154628f45568a89050e1a0c340804b137a178c10c89090c46137c21c86c900620adc16192810f9101165518aad0d062d92020c10b185d00b6186802c803301040238c2f19be1b941398fb50246552a00bcde500b6017405080170032002c08486750e6624ac4948b9f17aa22040228b93186a1d4c33e867f019e01f453b805308190286005801301ca006461680d6802f002c02d805d01be04e4084872f014224ac49489331c022e7c63a88d9002d037e6f2800b01ca004c08d817101af1034730805d80ba3792054c0410231017602e800b009a103402d873317b224ac4948295173e2f545c98c351e8a05f41ca817680bb0194005804d081a521c544405b80b6037c5ec83790226341202dc73112562f543a780130016006402e8675023648445ec83790266570411c9054804319d4054811a8033002c084801900b6035c01087331bca24ac4998b9f17aa220402288d9186a1d4c33e867f01ea03fc067c1091a9e057c02c87c9113e1f9c7bf80ce81ff29bc53a828f123103d651c810714650086095802081af0064005804d081a1ccc4948b9302b9016e02d8021801600643998929004224cc46c8c75125622045ea8c0b00f6002c009835102ae1d3c62e80270ea616840ac8805052a15ac25687ac80432e4c026815d0819006600580e50212004c07a80d7025a0064206817113f229dc35b8d4f0e663794010892b125224cc07f800317aa23641b3939315564e9c3348a3b17460efcaab412d80160134206801981ea14dc3988929126a2e4c57387b918fa04b479385af003104b60058a791cfe29d206bc0d7025737fc09640f580b6035e00580e50026142406b80f502e2333a07ac00b0212103409585a51a9e1cbc5ca813f014205f46f28021078a19fc0ba40d78a12002c29b804d081a04ac397817d125224cc49a8b9315ce23643dc8155003304241e1877101ea353a005c00b0036006401f4039887200c200cc00b00361be4084873312562e7c00c8c35000629da00cc05b0031005e00b80d6801300e4004413d98de002209dc3e7001104ce70580088263319c00440f5802e03d2096c289001104a64368008824f2b24004411996d6002208ac2650011044e9c7800880df01bc004408181020022087c8510011) (q (ReplayFast.packedGroup 6 0xc00680c7006d0036001800d001e02bc001809300060bbc37c8003000a002408b85b503260d6409f8011078a1b1474093d112a60e4c10092a6802300141ac85b50326004470488d3129a3bd40db92848023001400486830962245401988d0801f000c19f802a801b000c284802a8017000c01b400980060672002c0eb0007002401f800b00060044006800901c61cd44948c75000a004c02686df001e005c061834907ae1e7ca6a400d8006026c0084009800a000c009801100160134006801b0e6a24ac5ea801d06921d4c1bc813b0012412c797810e803b00340088003001630bc01180fa80370034002800300260044026800b001e0d2400b8fb500a6022c34a80b501ee04ea00bc01b00c50046008803f0022007406a80d10016038c399892918ea2b9c4988b271256001402680fd002e030c6e185b301e64a5483480350872261418188d712c2201c31040178006004428a80170016004c0208c2f01d203ec127810a803b004402b8004802f002c00880e3000a01342848e0501850046006801100161ccc4958bd50ea60de4001813b017a2e7c8304011801a004c00280030016006c399892b125224cc49a8b9f15ce1fec3dc8dff027602f48258d0b06e20ed47da84cd185e30d42908a75143229e429889c1002e02ac9f2822117150036010800b001a1ccc4948c750a120072006c013000600346ff80130006001400581bf0022013409d810101c202e4012839b03fe02ca012c04d06de0dc413e80b3010e0532010c00500361424005872f125231d400ec079000a0134397892b110224a463a893311b2002c05589c127261fecab587ad100a007448a89350f72000c00b81b306ce1a7a00ec00b00260d440138a1a800b002c00280e30e6a24a40668c75003a000c01084a30186003c01f4021800a022200ec00501a200740a1814e803b1be40028021002600fc00e80948043000c04d8005019a0344012802101a900960028003007e14547264005804a00a4002802d15750016002802500161cc449987fb000655ac4958bd5173e17bc37c89c1006229da002c00301360012016c02d156900a60128abb01320096001800500520094206402d80161cc449987fb2ad624a45c989c1005900a6001873100520012016d393005900a60078025001624cc3fd956b11b224a463a8b9312562f54bed8f4527263c9c01481b102ed009631c81310d1603b40b0400f8026002c617850903ee06fc07d4005800a003c55d4005800a59fc007c005081a0014398892918ea2e4c001800b0026009400780a518fa16d4138400f8106042c13c801f044a003c07b905480631d4c3a781250a3d00967308064801f1a541e94005800a002c398892b17aa2e7c0078002802f002c0d383c101de0fbc1bc80bd0275003e3a98379164604ea002c005001e2aea008c06b019203c2007caab00161cc449987fb2ad624d43dc88d912522e4c4958bd514464e340d98465005100360368651027a335c35080e102050016001801302620014062813114fe29bc076817b016d00160018131001600140df80fb185d00160638003800600fc005800301c6003c06e872f126623644948c75001a01340098019000a14ac061400d800600fc00180cd00161ccc4948b93001a035449a87b9126623640a281430465003637c80130006003c06e800b0e6624d43dc8929172603340a280111e4e003400b80d1004a0ed41b880f701960c7c6a140258ee2326c4f140178006033400780dd0016038c399893311b224a45c98145182a3c9c49a87b912622c9c4958b9f181602fc07e93dd0fa220fc00b80bb241e3ef448a93c1126d005e11a81430379003e0018013001e005c0128015007d009600180cd0a12050c061942d067d005e001800f004a1cc44948c75002e000c01f4017809a002c07180130032005a012c0d101aa0334010c1431731005e71280c2801f000c01f80030e6224a45c9801b009e0cfa001c0210006003c00b804c8007003c00980030042333c00ac04d008e1b7c682815b1f1222dc1ec80148043017c007c72f12560cbc012800f002e1cbc4958bd50e9e009400180130042051c5ec83790121003e19f8509004a000c30a800b0e5e24ac4948bd518ea003c0384025999e0094001872f12562f5404e4025800600c439789291726092c051802524c201f2018c01300061b3409a800b006206fc022800b037e004c3358cdf022a0824040849701e100c619f80030df2185412581490e65000e0018cce802f1cc44958bd50e9e00945ac40039bca000c005872f1256302c62d89350f7224a463a8931164e1ed401d8017009a01240188a1f146e2a7c5518a832c064e4c0558dc30b6606b4aa987c9043a085c40b80d9248100c6001801700921cbc49589350f7224c4593803b0ed619dc018403b802e006c01d4017802e00eea87808f0006002c55081bf00a9005e00b803a805309b40334017802e1cc449589311252302c5938b9318b6029c6f28bd9052a009453f802914e50116347810c802f000c0098de517b219d41bc932120aa57040804003999e000c0268017004b004c1a8872f17b2394c4958395072600945cf8bd5110214843a784b300b21eb444f880525360fec03a4017802e000c00d825e8007000c01dc7311256302c62d893311b224a45c98931164e2f543a78bd50016) (ReplayFast.packedGroup 4 0x1d3c00dc013000a001c00186750cee043c0494007800600dc0068003002600140048007015e00740d0820d003e08640858c2f022e006c3a78941128621546c48e5b1d6234e463b84d500421f544d991f30072188a010c3c10759006e0068003000a001c106801f0216008461783510342000c0048013000a19f433f81170036044402680af04ee4b3c09f87c9122a1f043ff80431ac2209c5fd803d02f209ca010c003002602bc0d0821905de090435c86b31b1d00760028003000e006c0888657015a3a8c093401b800600dc00680050006006c10680c5000d006e5ff8007801a00240018005002602bc049811f0cee178c026801b022247cc8dd874f060a0c0c20c841b1282250c49d80071b12396c159887b113e38e412d848d029615ca00dc003006e000c28e801b003a06840068003000a004c004811f009a02bc04985e30cee09dc5748c9703be47cc8dd89f107f60c14273401d8036000c08b827700de356c073401b8006003408f8019000600140098093015e0cf41308182802700340018136801b000c0064011800a31f45fd894c801b0034015400f80060bbc08b82771b7e01da006c003080e000c177800f01ce0034760816b022d003e0018407000a000c03782ef001a03b419f85a5270619d404b8036801b000c20380030056))) (q (ReplayFast.packedGroup 3 0x6841778261079a384c439887110de21545ea8b9317ea0f54312400d801a001c0018013000a024c33b800f009a007400a81110e9e251c3dc894511b224ec43d89431cb6250463c88551d423a4c1a8801b0342039400c82e91d62489408b8277005e372427f83b50a3e41e45b3857f07260c7200ec0130006001419e80930cee006c4ba81a0801f001400380030012004c00d81a105d20bbc04986770e9e25044a1893b128a251c4148e5b172623643dc8d391d62003c35b86c10446083c1208d590ddd006e003800d0036192c072807e8037001400182ef003a006c9e2401d80ca007449d894517262364007401d800a) (q (ReplayFast.packedGroup 2 0x642da8241246625344aa8bd511021ee49409381002245a435b80850ade1eb40008179100a4d8a00cc00f001a006434a91ff01ee05040484019800e003431e860d0172020a00ac013000e000c002801b03420ba4007800d185e042c13c822b20aa09048c9400f800e00340468013000a0024001833d0036) (ReplayFast.packedGroup 1 0xb000e003400780010dbe005c1eb83d928d500060018005000e0024009800f06a200342f7801b03420bbc1748015022e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h46 h48 h52 h53 h58 h59 h61 h64 h91 h96 h100 h105 h112 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3443,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,(R Z4006 u53 53),Z884,Z884⟩,(R u1 Z1656 1),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 Z308 71),Z3627,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,Z4123,Z1057,Z1057⟩,(R u100 Z1850 100),Z2770⟩,⟨⟨Z507,Z3817,Z507,Z507⟩,(R u57 (R u27 Z1229 27) 57),(R Z2034 u36 36),Z2875⟩,⟨⟨(R u7 Z695 7),Z3926,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1485 32),Z2311,Z3257⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3503,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z916 27),Z4026,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u100 Z1721 100),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z368,Z3672,Z368,Z368⟩,⟨(R u70 Z1095 70),(R Z4148 u53 53),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1900 u69 69),Z2792⟩,⟨⟨Z577,Z3839,Z577,Z577⟩,Z1309,(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z2908⟩,⟨⟨(R u71 Z732 71),Z3942,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1514,(R u48 Z2383 48),Z3319⟩⟩,⟨⟨⟨Z141,Z3548,Z141,Z141⟩,⟨(R (R Z975 u28 28) u52 52),Z4046,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u100 Z1774 100),Z2678⟩,⟨⟨Z425,Z3724,Z425,Z425⟩,⟨(R u7 Z1129 7),Z4164,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1946 70),Z2815⟩,⟨⟨Z616,Z3876,Z616,Z616⟩,Z1415,(R (R Z2195 u44 44) u59 59),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u1 Z798 1),Z3966,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 (R u27 Z1540 27) 32),Z2420,Z3353⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3593,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1003,Z4083,Z1003,Z1003⟩,(R u100 Z1834 100),Z2695⟩,⟨⟨Z466,Z3773,Z466,Z466⟩,(R u32 Z1172 32),(R u7 Z1978 7),Z2844⟩,⟨⟨(R Z656 u46 46),Z3902,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1453 u61 61),(R u100 Z2264 100),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z850,Z3982,Z850,Z850⟩,(R (R Z1585 u91 91) u96 96),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z4010,Z894,Z894⟩,(R u65 Z1673 65),Z2586⟩,⟨⟨(R u71 Z312 71),Z3635,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1067 6),Z4128,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1854,(R Z2778 u53 53)⟩,⟨⟨Z527,Z3824,Z527,Z527⟩,(R u57 Z1235 57),(R u121 (R u105 Z2093 105) 121),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 Z703 7),(R Z3930 u53 53),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1490,(R Z2326 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3510,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z4030,Z931,Z931⟩,(R u100 Z1730 100),Z2627⟩,⟨⟨(R u1 Z379 1),Z3696,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1102 70),Z4152,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1909 6),Z2797⟩,⟨⟨Z590,Z3858,Z590,Z590⟩,(R (R Z1319 u89 89) u122 122),(R u105 Z2147 105),(R u57 Z2927 57)⟩,⟨⟨(R u48 Z746 48),Z3946,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1526,(R u48 Z2387 48),Z3324⟩⟩,⟨⟨⟨Z188,Z3566,Z188,Z188⟩,⟨Z982,Z4053,Z982,Z982⟩,(R u100 Z1780 100),Z2682⟩,⟨⟨Z434,Z3738,Z434,Z434⟩,(R u71 Z1142 71),(R u70 Z1951 70),(R Z2830 u53 53)⟩,⟨⟨Z625,Z3880,Z625,Z625⟩,(R (R Z1422 u91 91) u96 96),Z2205,(R Z3103 u123 123)⟩,⟨⟨(R u1 Z806 1),(R Z3970 u53 53),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u27 Z1545 27),Z2425,Z3375⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3602,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4087,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u100 Z1838 100),Z2742⟩,⟨⟨Z474,Z3780,Z474,Z474⟩,(R u32 Z1181 32),(R u71 Z1994 71),Z2849⟩,⟨⟨(R u70 Z668 70),Z3906,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1462,Z2276,(R Z3210 u122 122)⟩,⟨⟨Z858,Z3988,Z858,Z858⟩,(R u32 Z1601 32),(R u57 Z2502 57),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3486,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z900 27),Z4014,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u105 (R u65 Z1684 65) 105),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3644,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),Z4133,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1880,Z2783⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3828,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1277,(R u121 (R u105 Z2102 105) 121),Z2889⟩,⟨⟨(R u71 Z717 71),Z3934,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1494 32),Z2372,Z3295⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3517,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z949 u91 91),Z4037,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1744,(R Z2643 u113 113)⟩,⟨⟨(R u65 Z396 65),Z3712,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),Z4156,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1921 6),Z2803⟩,⟨⟨(R Z601 u5 5),Z3862,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1334 27),Z2158,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3952,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R Z1531 u96 96),(R u48 Z2392 48),Z3331⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3572,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z988,(R Z4058 u53 53),Z988,Z988⟩,Z1798,Z2686⟩,⟨⟨Z443,Z3758,Z443,Z443⟩,(R u71 Z1150 71),(R u7 Z1965 7),Z2835⟩,⟨⟨(R Z632 u69 69),Z3884,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1428,(R Z2221 u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z814,Z3974,Z814,Z814⟩,Z1550,(R Z2431 u112 112),Z3382⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3615,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1039,Z4114,Z1039,Z1039⟩,(R u100 Z1842 100),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z481,Z3786,Z481,Z481⟩,(R Z1210 u96 96),(R u71 Z2002 71),Z2855⟩,⟨⟨(R u70 Z676 70),Z3912,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2300 u46 46) u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z868,Z3996,Z868,Z868⟩,(R (R u32 Z1611 32) u64 64),Z2547,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3495,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z907 27),Z4021,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1701,Z2607⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3663,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1086 70),Z4137,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1886,Z2787⟩,⟨⟨Z567,Z3832,Z567,Z567⟩,(R Z1294 u58 58),(R u121 (R u105 Z2109 105) 121),Z2899⟩,⟨⟨(R u71 Z726 71),Z3938,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1500,(R Z2378 u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3524,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z954,Z4042,Z954,Z954⟩,Z1760,Z2674⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3718,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u7 Z1122 7),(R Z4160 u53 53),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1938 70),Z2811⟩,⟨⟨Z607,Z3868,Z607,Z607⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2188,Z3095⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3960,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1536 32),Z2396,Z3339⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3578,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z999,Z4062,Z999,Z999⟩,(R u100 Z1829 100),(R u100 Z2690 100)⟩,⟨⟨Z457,Z3762,Z457,Z457⟩,(R u71 Z1156 71),(R u7 Z1973 7),Z2839⟩,⟨⟨(R u6 Z641 6),Z3897,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1440,(R u100 Z2257 100),Z3198⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3978,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1576,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3388⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3619,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1048,Z4119,Z1048,Z1048⟩,(R u100 Z1846 100),Z2765⟩,⟨⟨(R u27 Z490 27),Z3792,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 (R u27 Z1220 27) 57),Z2011,Z2859⟩,⟨⟨Z686,Z3920,Z686,Z686⟩,Z1481,Z2304,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z876,Z4002,Z876,Z876⟩,(R u1 Z1644 1),(R (R Z2562 u52 52) u58 58),Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3445,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z886,Z4007,Z886,Z886⟩,(R u1 Z1659 1),Z2579⟩,⟨⟨(R u71 Z309 71),Z3629,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1060 6),Z4125,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1851 100),Z2771⟩,⟨⟨(R Z521 u91 91),Z3818,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u57 (R u27 Z1231 27) 57),(R u100 Z2043 100),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3927,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1486,(R u105 Z2313 105),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3505,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z921,(R Z4027 u53 53),Z921,Z921⟩,(R u100 Z1722 100),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u1 Z370 1),Z3689,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1097 70),Z4149,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1901 u69 69),Z2793⟩,⟨⟨Z578,Z3840,Z578,Z578⟩,Z1312,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2909⟩,⟨⟨Z735,Z3943,Z735,Z735⟩,Z1516,(R u48 Z2384 48),Z3320⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3550,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z976 u28 28) u52 52),Z4047,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R u100 Z1775 100),(R u100 Z2679 100)⟩,⟨⟨Z428,Z3733,Z428,Z428⟩,⟨(R u7 Z1130 7),Z4165,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1947 70),Z2823⟩,⟨⟨Z618,Z3877,Z618,Z618⟩,Z1416,(R (R Z2196 u41 41) u59 59),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z800 1),Z3967,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 (R u27 Z1541 27) 32),Z2421,Z3359⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3594,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1004,Z4084,Z1004,Z1004⟩,(R u100 Z1835 100),Z2729⟩,⟨⟨Z469,Z3775,Z469,Z469⟩,(R u32 Z1174 32),(R u71 Z1988 71),Z2845⟩,⟨⟨(R u70 Z661 70),Z3903,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1454 u61 61),Z2265,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z852,Z3983,Z852,Z852⟩,(R u32 Z1589 32),(R u57 Z2490 57),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z4011,Z896,Z896⟩,(R u105 (R u65 Z1675 65) 105),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z313 71),Z3639,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),Z4129,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1857,Z2780⟩,⟨⟨Z528,Z3825,Z528,Z528⟩,Z1269,(R u121 (R u105 Z2096 105) 121),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 Z704 7),Z3931,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1491,Z2361,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3512,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z4031,Z937,Z937⟩,(R u100 Z1731 100),Z2639⟩,⟨⟨(R u1 Z382 1),Z3707,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1103 70),(R Z4153 u53 53),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1912 6),Z2800⟩,⟨⟨Z593,Z3859,Z593,Z593⟩,(R (R Z1320 u89 89) u122 122),(R u105 Z2148 105),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3947,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1528 u96 96),(R u48 Z2388 48),Z3325⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3568,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z983,Z4054,Z983,Z983⟩,Z1784,(R u100 Z2683 100)⟩,⟨⟨Z437,Z3739,Z437,Z437⟩,(R u71 Z1144 71),Z1952,(R Z2832 u53 53)⟩,⟨⟨(R Z627 u69 69),Z3881,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1423 u91 91) u96 96),(R u105 Z2207 105),(R Z3104 u122 122)⟩,⟨⟨(R u1 Z808 1),Z3971,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u27 Z1546 27),Z2427,Z3376⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3603,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z4088,Z1034,Z1034⟩,(R u100 Z1839 100),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u27 Z477 27),Z3782,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1186,(R u71 Z1997 71),Z2850⟩,⟨⟨(R u70 Z670 70),Z3907,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1468,(R (R (R Z2297 u41 41) u46 46) u61 61),Z3211⟩,⟨⟨Z860,Z3993,Z860,Z860⟩,(R u32 (R Z1608 u28 28) 32),(R u57 Z2503 57),Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,Z4015,Z902,Z902⟩,Z1693,(R Z2593 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3645,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1076 6),Z4134,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1881,Z2784⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3829,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R Z1291 u28 28) u58 58),(R u121 (R u105 Z2104 105) 121),Z2890⟩,⟨⟨(R u71 Z720 71),Z3935,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1496 32),Z2374,Z3301⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3519,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z950 u91 91),Z4038,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1746,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u65 Z399 65),Z3713,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z4157,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1924 6),Z2804⟩,⟨⟨(R Z602 u5 5),Z3863,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1336 27),Z2161,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3957,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R Z1533 u96 96),Z2393,Z3333⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3574,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z991,Z4059,Z991,Z991⟩,(R u100 Z1826 100),(R u100 Z2687 100)⟩,⟨⟨Z446,Z3759,Z446,Z446⟩,(R u71 Z1152 71),(R u7 Z1967 7),Z2836⟩,⟨⟨Z633,Z3885,Z633,Z633⟩,Z1429,(R u100 Z2251 100),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z821 65),Z3975,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1552 27),(R Z2432 u112 112),Z3384⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3616,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,Z4116,Z1041,Z1041⟩,(R u100 Z1843 100),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u27 Z484 27),Z3787,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1213 u96 96),(R u71 Z2003 71),Z2856⟩,⟨⟨(R u70 Z677 70),Z3917,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1478 u125 125),(R (R (R Z2301 u41 41) u46 46) u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z870,Z3997,Z870,Z870⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2548,Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3498,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z909 27),Z4022,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1710,Z2610⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3665,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),Z4138,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1890,Z2788⟩,⟨⟨Z574,Z3833,Z574,Z574⟩,(R (R Z1295 u28 28) u58 58),(R u105 Z2112 105),Z2902⟩,⟨⟨(R u71 Z727 71),Z3939,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1506,(R Z2379 u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3528,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z972 u28 28),(R Z4043 u53 53),(R Z972 u28 28),(R Z972 u28 28)⟩,Z1763,Z2675⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3719,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u7 Z1124 7),(R Z4161 u53 53),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1940 70),Z2812⟩,⟨⟨Z609,Z3873,Z609,Z609⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3096⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3961,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 Z1537 32),Z2398,Z3341⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3579,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1000,Z4079,Z1000,Z1000⟩,(R u100 Z1830 100),Z2691⟩,⟨⟨Z459,Z3763,Z459,Z459⟩,Z1158,(R u7 Z1974 7),Z2840⟩,⟨⟨(R u6 Z644 6),Z3898,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1449,(R u100 Z2258 100),Z3199⟩,⟨⟨Z845,Z3979,Z845,Z845⟩,(R (R Z1581 u91 91) u96 96),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3390⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3620,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1051 u69 69),Z4120,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1847 100),Z2766⟩,⟨⟨(R u27 Z493 27),Z3810,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 Z1223 57),(R u48 Z2013 48),Z2862⟩,⟨⟨(R u7 Z688 7),Z3921,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1482 32),Z2306,Z3245⟩,⟨⟨Z878,Z4003,Z878,Z878⟩,(R u1 Z1647 1),(R (R Z2563 u52 52) u58 58),Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3446,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z889,Z4008,Z889,Z889⟩,(R Z1661 u41 41),Z2580⟩,⟨⟨(R u71 Z310 71),Z3632,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1063 6),Z4126,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1852,(R Z2776 u53 53)⟩,⟨⟨(R Z524 u91 91),Z3821,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u57 (R u27 Z1232 27) 57),(R u100 Z2049 100),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z700 7),Z3928,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1487,(R u105 Z2315 105),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3508,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z925,Z4028,Z925,Z925⟩,Z1725,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u1 Z373 1),Z3690,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1099 70),Z4150,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1903 u69 69),Z2794⟩,⟨⟨Z579,Z3841,Z579,Z579⟩,(R (R Z1317 u89 89) u122 122),(R (R (R Z2142 u41 41) u46 46) u58 58),Z2910⟩,⟨⟨Z739,Z3944,Z739,Z739⟩,Z1517,(R u48 Z2385 48),Z3321⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3563,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z977 u28 28) u52 52),Z4049,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R u100 Z1777 100),Z2680⟩,⟨⟨Z431,Z3735,Z431,Z431⟩,⟨Z1132,Z4166,Z1132,Z1132⟩,(R u70 Z1949 70),Z2824⟩,⟨⟨Z619,Z3878,Z619,Z619⟩,Z1417,(R u105 Z2197 105),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z802 1),Z3968,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1543 32),Z2422,Z3372⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3596,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1005,(R Z4085 u53 53),Z1005,Z1005⟩,(R u100 Z1836 100),Z2730⟩,⟨⟨Z471,Z3776,Z471,Z471⟩,Z1176,(R u71 Z1991 71),Z2846⟩,⟨⟨(R u70 Z664 70),Z3904,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1456,(R u100 Z2269 100),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z854,Z3984,Z854,Z854⟩,(R u32 Z1590 32),(R u57 Z2496 57),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3479,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z4012,Z897,Z897⟩,(R u65 Z1679 65),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3641,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1071 6),Z4130,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1875 u5 5) u53 53),Z2781⟩,⟨⟨Z529,Z3826,Z529,Z529⟩,Z1274,(R u121 (R u105 Z2098 105) 121),Z2887⟩,⟨⟨(R u7 Z706 7),Z3932,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1492 32),Z2363,Z3291⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3514,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z945 u91 91),Z4032,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u100 Z1733 100),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z385 1),Z3708,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1105,Z4154,Z1105,Z1105⟩,(R u6 Z1915 6),Z2801⟩,⟨⟨Z596,Z3860,Z596,Z596⟩,(R Z1321 u122 122),(R u105 Z2150 105),Z3052⟩,⟨⟨(R u32 Z751 32),Z3948,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1529 u96 96),(R u48 Z2389 48),Z3327⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3569,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z985,Z4056,Z985,Z985⟩,Z1786,Z2684⟩,⟨⟨Z440,Z3741,Z440,Z440⟩,(R u71 Z1146 71),Z1958,Z2833⟩,⟨⟨(R Z628 u69 69),Z3882,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1424 u91 91) u96 96),(R u105 Z2209 105),Z3158⟩,⟨⟨(R u1 Z809 1),Z3972,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u27 Z1547 27),(R Z2429 u112 112),Z3378⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3613,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,Z4089,Z1035,Z1035⟩,(R u100 Z1840 100),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z478,Z3783,Z478,Z478⟩,Z1196,(R u71 Z1999 71),Z2853⟩,⟨⟨(R u70 Z673 70),Z3908,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1475 u89 89),(R (R Z2298 u41 41) u46 46),Z3231⟩,⟨⟨Z863,Z3994,Z863,Z863⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2511 u53 53),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3489,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z903 27),Z4016,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1698,Z2594⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3651,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1077 6),(R Z4135 u53 53),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1883,Z2785⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3830,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1292 u28 28) u58 58),(R u121 (R u105 Z2106 105) 121),Z2893⟩,⟨⟨(R u71 Z721 71),Z3936,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1497 32),(R Z2376 u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3521,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z4039,Z951,Z951⟩,Z1757,(R Z2645 u123 123)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3715,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u7 Z1118 7),(R Z4158 u53 53),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1926 u46 46),Z2805⟩,⟨⟨(R Z604 u5 5),Z3864,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u27 Z1339 27),(R Z2169 u122 122),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z766,Z3958,Z766,Z766⟩,Z1534,Z2394,Z3335⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3575,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z992,Z4060,Z992,Z992⟩,(R u100 Z1827 100),Z2688⟩,⟨⟨Z450,Z3760,Z450,Z450⟩,(R u71 Z1153 71),(R u7 Z1968 7),Z2837⟩,⟨⟨(R u6 Z635 6),Z3886,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1431,Z2252,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u65 Z824 65),Z3976,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1553 27),(R Z2433 u112 112),Z3385⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3617,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1043,Z4117,Z1043,Z1043⟩,(R u100 Z1844 100),Z2753⟩,⟨⟨(R u27 Z486 27),Z3789,(R u27 Z486 27),(R u27 Z486 27)⟩,(R Z1214 u96 96),(R u71 Z2004 71),Z2857⟩,⟨⟨(R u70 Z679 70),Z3918,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2302 u41 41) u61 61),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z873,Z3998,Z873,Z873⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2551,Z3432⟩⟩⟩,⟨⟨⟨⟨Z35,Z3500,Z35,Z35⟩,⟨Z911,Z4023,Z911,Z911⟩,(R Z1715 u36 36),Z2613⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3666,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1091 70),Z4139,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1892,Z2790⟩,⟨⟨Z575,Z3835,Z575,Z575⟩,Z1306,Z2117,Z2906⟩,⟨⟨(R u71 Z729 71),Z3940,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1512,(R Z2381 u112 112),Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3540,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z973 u28 28) u52 52),Z4044,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R Z1768 u36 36),(R u100 Z2676 100)⟩,⟨⟨Z421,Z3721,Z421,Z421⟩,⟨(R u7 Z1126 7),Z4162,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1941 70),Z2813⟩,⟨⟨Z610,Z3874,Z610,Z610⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3097⟩,⟨⟨Z792,Z3962,Z792,Z792⟩,(R u32 Z1538 32),Z2399,Z3351⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3589,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1001,Z4080,Z1001,Z1001⟩,(R u100 Z1831 100),(R u100 Z2692 100)⟩,⟨⟨Z460,Z3764,Z460,Z460⟩,Z1163,(R u7 Z1976 7),Z2841⟩,⟨⟨(R u6 Z647 6),Z3900,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1450 u61 61),Z2259,Z3200⟩,⟨⟨Z847,Z3980,Z847,Z847⟩,(R (R Z1582 u91 91) u96 96),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3401⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3623,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1053 u69 69),Z4121,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1848 100),Z2767⟩,⟨⟨Z496,Z3811,Z496,Z496⟩,(R u57 Z1225 57),(R u48 Z2019 48),Z2863⟩,⟨⟨(R u7 Z691 7),Z3922,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1483 32),(R u105 Z2307 105),Z3246⟩,⟨⟨Z880,Z4004,Z880,Z880⟩,(R u1 Z1650 1),(R (R Z2565 u52 52) u58 58),Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3452,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z4009,Z892,Z892⟩,(R u65 Z1670 65),Z2583⟩,⟨⟨(R u71 Z311 71),Z3633,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1065 6),(R Z4127 u53 53),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1853,(R Z2777 u53 53)⟩,⟨⟨(R Z526 u91 91),Z3823,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 Z1234 57),(R Z2061 u112 112),(R Z2883 u64 64)⟩,⟨⟨(R u7 Z701 7),(R Z3929 u53 53),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1488,(R u105 Z2320 105),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3509,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z928,Z4029,Z928,Z928⟩,Z1727,Z2626⟩,⟨⟨(R u1 Z376 1),Z3692,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1100 70),Z4151,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1905,Z2796⟩,⟨⟨Z580,Z3854,Z580,Z580⟩,(R (R Z1318 u89 89) u122 122),(R (R (R Z2143 u44 44) u46 46) u58 58),Z2911⟩,⟨⟨(R u32 Z745 32),Z3945,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1525,(R u48 Z2386 48),Z3323⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3564,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z979,Z4052,Z979,Z979⟩,(R u100 Z1778 100),(R u100 Z2681 100)⟩,⟨⟨Z433,Z3737,Z433,Z433⟩,⟨(R u71 Z1139 71),Z4167,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1950 70),(R Z2829 u53 53)⟩,⟨⟨Z622,Z3879,Z622,Z622⟩,Z1421,(R u105 Z2198 105),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z804 1),(R Z3969 u53 53),(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1544 32),Z2424,Z3373⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3598,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4086,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u100 Z1837 100),Z2736⟩,⟨⟨Z472,Z3778,Z472,Z472⟩,(R u32 Z1178 32),(R u71 Z1993 71),Z2847⟩,⟨⟨(R u70 Z667 70),Z3905,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1457,(R Z2272 u112 112),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z856,Z3987,Z856,Z856⟩,(R u32 Z1595 32),(R u57 Z2497 57),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3483,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z4013,Z898,Z898⟩,(R u105 (R u65 Z1681 65) 105),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z315,Z3642,Z315,Z315⟩,⟨(R u6 Z1073 6),Z4131,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1876 u5 5) u53 53),Z2782⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3827,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1275,(R u121 (R u105 Z2100 105) 121),Z2888⟩,⟨⟨(R u71 Z714 71),Z3933,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1493 32),Z2365,Z3292⟩⟩,⟨⟨⟨Z88,Z3515,Z88,Z88⟩,⟨(R Z948 u91 91),Z4034,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1736,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z391 u41 41),Z3710,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1110,Z4155,Z1110,Z1110⟩,(R u6 Z1918 6),Z2802⟩,⟨⟨Z599,Z3861,Z599,Z599⟩,(R u27 Z1333 27),Z2156,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 Z752 48),Z3951,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1530 u96 96),(R u48 Z2390 48),Z3328⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3570,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z986,Z4057,Z986,Z986⟩,Z1789,(R u100 Z2685 100)⟩,⟨⟨Z442,Z3756,Z442,Z442⟩,(R u71 Z1148 71),(R u7 Z1962 7),Z2834⟩,⟨⟨(R Z631 u69 69),Z3883,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1426 u91 91) u96 96),(R u105 Z2211 105),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z811 1),Z3973,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1549,(R Z2430 u112 112),Z3380⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3614,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1037,Z4113,Z1037,Z1037⟩,(R u100 Z1841 100),(R Z2750 u125 125)⟩,⟨⟨(R u27 Z480 27),Z3784,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1202,(R u71 Z2000 71),Z2854⟩,⟨⟨(R u70 Z674 70),Z3911,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1476 u89 89) u125 125),(R (R (R Z2299 u41 41) u46 46) u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z866,Z3995,Z866,Z866⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2541,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3491,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z4018,Z905,Z905⟩,Z1699,Z2606⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3661,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1079,Z4136,Z1079,Z1079⟩,Z1884,Z2786⟩,⟨⟨Z561,Z3831,Z561,Z561⟩,(R (R Z1293 u28 28) u58 58),(R u121 (R u105 Z2107 105) 121),Z2896⟩,⟨⟨(R u71 Z723 71),Z3937,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1499,(R Z2377 u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3522,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,Z4041,Z952,Z952⟩,Z1758,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u65 Z405 65),Z3716,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1120 7),(R Z4159 u53 53),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1935 70),Z2806⟩,⟨⟨(R Z606 u5 5),Z3866,(R Z606 u5 5),(R Z606 u5 5)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),Z2170,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3959,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 (R u27 Z1535 27) 32),Z2395,Z3337⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3577,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z4061,Z998,Z998⟩,(R u100 Z1828 100),(R u100 Z2689 100)⟩,⟨⟨Z453,Z3761,Z453,Z453⟩,(R u71 Z1155 71),(R u7 Z1971 7),Z2838⟩,⟨⟨(R u6 Z638 6),Z3896,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1434,Z2253,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u65 Z830 65),Z3977,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1575,(R u48 Z2444 48),Z3386⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3618,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1045,(R Z4118 u53 53),Z1045,Z1045⟩,(R u100 Z1845 100),Z2764⟩,⟨⟨Z487,Z3791,Z487,Z487⟩,(R Z1215 u96 96),Z2005,Z2858⟩,⟨⟨Z682,Z3919,Z682,Z682⟩,(R (R Z1480 u89 89) u125 125),(R u105 Z2303 105),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z875,Z4001,Z875,Z875⟩,Z1640,Z2560,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3501,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z913 27),Z4025,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1716 u36 36),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3670,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1093 70),Z4147,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1895,Z2791⟩,⟨⟨Z576,Z3837,Z576,Z576⟩,Z1307,(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z2907⟩,⟨⟨(R u71 Z730 71),Z3941,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1513,Z2382,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3545,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z974 u52 52),Z4045,(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1769 u36 36),Z2677⟩,⟨⟨Z424,Z3722,Z424,Z424⟩,⟨(R u7 Z1127 7),Z4163,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1944 70),Z2814⟩,⟨⟨Z612,Z3875,Z612,Z612⟩,(R (R u27 Z1348 27) u59 59),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3098⟩,⟨⟨(R u1 Z795 1),Z3965,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 (R u27 Z1539 27) 32),Z2401,Z3352⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3591,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1002,Z4081,Z1002,Z1002⟩,(R u100 Z1833 100),(R u100 Z2693 100)⟩,⟨⟨Z463,Z3767,Z463,Z463⟩,(R u32 Z1168 32),(R u7 Z1977 7),Z2843⟩,⟨⟨(R u6 Z650 6),Z3901,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1451 u61 61),(R u100 Z2263 100),Z3204⟩,⟨⟨Z849,Z3981,Z849,Z849⟩,(R (R Z1583 u91 91) u96 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3403⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3625,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1054 u69 69),Z4122,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1849 100),Z2768⟩,⟨⟨Z501,Z3816,Z501,Z501⟩,(R u57 Z1226 57),(R u48 Z2025 48),Z2869⟩,⟨⟨(R u7 Z694 7),Z3925,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1484 32),(R u105 Z2309 105),Z3247⟩,⟨⟨Z882,(R Z4005 u53 53),Z882,Z882⟩,(R u1 Z1653 1),(R Z2566 u58 58),Z3441⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
