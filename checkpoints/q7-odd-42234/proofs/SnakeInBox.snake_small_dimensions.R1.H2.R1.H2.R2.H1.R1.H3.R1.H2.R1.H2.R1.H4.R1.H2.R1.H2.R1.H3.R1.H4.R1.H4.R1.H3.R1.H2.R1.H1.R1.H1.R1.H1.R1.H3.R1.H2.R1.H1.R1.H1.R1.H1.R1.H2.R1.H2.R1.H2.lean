import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424615) (lf 155653) (lf 155653)) (lf 6912598055) (lf 972891882010476680) (lf 1071986469458493610)) (node (node (lf 1695879) (lf 12214902838) (lf 1695879) (lf 1695879)) (lf 11745452199) (lf 5436465229) (lf 3080313)) (node (node (lf 118209782161559) (lf 15301640209) (lf 118209782161559) (lf 118209782161559)) (lf 105016045559963) (lf 12765570287405265141786) (lf 3260687)) (node (node (lf 6375612447) (lf 126458199326806) (lf 6375612447) (lf 6375612447)) (lf 21475344444) (lf 7181492323) (lf 3277117))) (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (lf 162730271342600) (lf 129207314784459) (lf 68726792429613)) (node (node (lf 5570207763) (lf 16644087928) (lf 5570207763) (lf 5570207763)) (lf 1532067) (lf 186922681647172) (lf 16980484317)) (node (node (lf 101715094462601) (lf 117657945423896) (lf 101715094462601) (lf 101715094462601)) (lf 68723570860085) (lf 121510733455517) (lf 3473689)) (node (node (lf 14966841503) (lf 128658296356966) (lf 14966841503) (lf 14966841503)) (lf 13624729795) (lf 128108474179749) (lf 3342661))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (lf 129205167038635) (lf 14027432139) (lf 8523735147)) (node (node (lf 46732801155093) (lf 14227767303) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163456660) (lf 52232641470487) (lf 17047716088)) (node (node (lf 120407194837147) (lf 136351522422836) (lf 120407194837147) (lf 120407194837147)) (lf 1135011022429913260) (lf 8523604055) (lf 3424553)) (node (lf 6644080675) (lf 15369674949) (lf 131407277777095) (lf 3490133))) (node (node (node (lf 1417373) (lf 3473791) (lf 1417373) (lf 1417373)) (lf 12684992683) (lf 7449731147) (lf 140203773485231)) (node (node (lf 1237015) (lf 17046683655) (lf 1237015) (lf 1237015)) (lf 136901614297269) (lf 122060220711062) (lf 3482023)) (node (node (lf 10478020867438799962132) (lf 125356808634426) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 69823216672815) (lf 140202699579551) (lf 3391797)) (node (lf 55528894275619) (lf 118211393151171) (lf 59930565173323) (lf 3375457)))) (node (node (node (node (lf 548899) (lf 3359083) (lf 548899) (lf 548899)) (lf 56628540137507) (lf 1044953874766004360) (lf 7315742821)) (node (node (lf 927837191354318982) (lf 14228168788) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 5839167571) (lf 16712016089)) (node (node (lf 6715326495144419672198) (lf 15704342545) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819325099) (lf 12765570287405265141786) (lf 3195157)) (node (node (lf 4228112407) (lf 139652339056726) (lf 4228112407) (lf 4228112407)) (lf 1597507) (lf 7181459491) (lf 3375425))) (node (node (node (lf 565253) (lf 3539313) (lf 565253) (lf 565253)) (lf 58827026571307) (lf 129207314768067) (lf 130307900350637)) (node (node (lf 10403094675) (lf 17046741118) (lf 10403094675) (lf 10403094675)) (lf 169328817643556) (lf 121510599237829) (lf 2089087)) (node (node (lf 7969714099905612644488) (lf 128653061865496) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4094074909) (lf 139103053717661) (lf 3195163)) (node (node (lf 2214846489) (lf 136355146301546) (lf 2214846489) (lf 2214846489)) (lf 55530505150531) (lf 129757741613220) (lf 3342663))) (node (node (node (lf 684626317392527492) (lf 3219847) (lf 684626317392527492) (lf 684626317392527492)) (lf 129205167022243) (lf 14027432133) (lf 7449927759)) (node (node (lf 83418980840616371454885892) (lf 14630469639) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 170428463505446) (lf 12617996332616565440534) (lf 3162371)) (node (node (lf 120409073901723) (lf 116560447045686) (lf 120409073901723) (lf 120409073901723)) (lf 4228341815) (lf 69825364451415) (lf 3162411)) (node (lf 10699552938607316860963) (lf 47834057990211) (lf 130857454854342) (lf 3424599))) (node (node (node (lf 253969) (lf 1105925) (lf 253969) (lf 253969)) (lf 15906349229) (lf 14027448523) (lf 1144045712696787118)) (node (node (lf 47830836387863) (lf 12080021521) (lf 47830836387863) (lf 47830836387863)) (lf 136351858475188) (lf 16711885015) (lf 3178761)) (node (node (lf 14832345243) (lf 138550948364346) (lf 14832345243) (lf 14832345243)) (lf 105015911309471) (lf 1144036915530023070) (lf 3522869)) (node (lf 55528894341157) (lf 8486466157489704943750) (lf 13355938164705535475786) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3506539) (lf 1597573) (lf 1597573)) (lf 127005338427555) (lf 58829979607107) (lf 68726792478821)) (node (node (lf 663569) (lf 14630821978) (lf 663569) (lf 663569)) (lf 11879678096) (lf 6107619411) (lf 136904768684216)) (node (node (lf 1253401) (lf 16912449553) (lf 1253401) (lf 1253401)) (lf 855787295844155546) (lf 122610245001371) (lf 3162391)) (node (node (lf 10805829783) (lf 136354072559706) (lf 10805829783) (lf 10805829783)) (lf 6644342851) (lf 55531981545509) (lf 3506497))) (node (node (node (lf 1613957) (lf 3473779) (lf 1613957) (lf 1613957)) (lf 58827831894059) (lf 1679437) (lf 139104127590573)) (node (node (lf 1269907) (lf 10200743943) (lf 1269907) (lf 1269907)) (lf 1387141674136010772) (lf 120960776315076) (lf 1720444884026638398)) (node (node (lf 7969822190145161560200) (lf 100067638165556) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723570810925) (lf 1135028616763637916) (lf 3440925)) (node (node (lf 270365) (lf 139654620758136) (lf 270365) (lf 270365)) (lf 11953940561512599404548) (lf 61029808365607) (lf 3342667))) (node (node (node (lf 630829) (lf 3441021) (lf 630829) (lf 630829)) (lf 1053944579064422562) (lf 15906480325) (lf 69826438324327)) (node (node (lf 99516339658901) (lf 15435874311) (lf 99516339658901) (lf 99516339658901)) (lf 12416639143) (lf 12617996332616565440534) (lf 3227907)) (node (node (lf 981886983818403986) (lf 126456051843126) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228309039) (lf 69825364418591) (lf 3309867)) (node (lf 11476983971) (lf 12027664488512300269574) (lf 130857387475110) (lf 3359067))) (node (node (node (lf 385055) (lf 1187845) (lf 385055) (lf 385055)) (lf 4228243499) (lf 13893198023) (lf 24696963180)) (node (node (lf 47832446984211) (lf 12482723857) (lf 47832446984211) (lf 47832446984211)) (lf 34638710399019) (lf 14564368537) (lf 3195149)) (node (node (lf 12684861589) (lf 125358553464916) (lf 12684861589) (lf 12684861589)) (lf 140200551833775) (lf 23623090208) (lf 3473719)) (node (lf 125906229502117) (lf 15638077639) (lf 13355929156955920744490) (lf 3375461)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (lf 1035927981061849222) (lf 113813212455107) (lf 7315693645)) (node (node (lf 1712273) (lf 15436128358) (lf 1712273) (lf 1712273)) (lf 1482899) (lf 6107586579) (lf 25502392380)) (node (node (lf 1261021641035644936) (lf 98966247473176) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4094124061) (lf 120960977551514) (lf 3326231)) (node (node (lf 12819095707) (lf 128658162139236) (lf 12819095707) (lf 12819095707)) (lf 6644392003) (lf 1603336999258325028) (lf 3490115))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (lf 10994736881380318609451) (lf 5436448837) (lf 1135037413930401964)) (node (node (lf 46731190509587) (lf 12214255623) (lf 46731190509587) (lf 46731190509587)) (lf 12685058213) (lf 120960574849172) (lf 17114587327)) (node (node (lf 50031738740763) (lf 119858847760436) (lf 50031738740763) (lf 50031738740763)) (lf 139100906021021) (lf 6376087631) (lf 3195173)) (node (lf 88521156264080) (lf 125907840311491) (lf 1612349146651181094) (lf 3375445))) (node (node (node (lf 1679505) (lf 3359103) (lf 1679505) (lf 1679505)) (lf 7315234853) (lf 5436465223) (lf 140203773485287)) (node (node (lf 6641530511650192507012) (lf 16643981319) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282290327) (lf 122060287959238) (lf 3326211)) (node (node (lf 4093878299) (lf 139650191573046) (lf 4093878299) (lf 4093878299)) (lf 8523341855) (lf 122610245099679) (lf 3440943)) (node (lf 3557072931) (lf 15503777987) (lf 16712016101) (lf 3490139))) (node (node (node (lf 1433745) (lf 10201636888) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 16040714439) (lf 811091)) (node (node (lf 87421443301523) (lf 14362001425) (lf 87421443301523) (lf 87421443301523)) (lf 1414164371881811994) (lf 1794139) (lf 3326221)) (node (node (lf 1302559) (lf 138552693194836) (lf 1302559) (lf 1302559)) (lf 1144019321196298398) (lf 6913040483) (lf 3391803)) (node (lf 1368103) (lf 15638143173) (lf 130307900137643) (lf 3506533))))) (node (node (node (node (node (lf 286725) (lf 3457383) (lf 286725) (lf 286725)) (lf 6912663591) (lf 1044949476048404616) (lf 129758144315562)) (node (node (lf 1433759) (lf 12482723845) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 663631) (lf 3080313)) (node (node (lf 118208171532435) (lf 15302008932) (lf 118208171532435) (lf 118208171532435)) (lf 12685107371) (lf 1558297154224275482) (lf 3293455)) (node (node (lf 2080595991) (lf 128657222615126) (lf 2080595991) (lf 2080595991)) (lf 175926021685280) (lf 6913024067) (lf 3277119))) (node (node (node (lf 73733) (lf 3457393) (lf 73733) (lf 73733)) (lf 19864535048) (lf 120410416439491) (lf 110016824868412175078228012)) (node (node (lf 1812127763) (lf 16912449541) (lf 1812127763) (lf 1812127763)) (lf 1532051) (lf 186922681647124) (lf 16980484285)) (node (node (lf 119309428007063) (lf 119856968712216) (lf 119309428007063) (lf 119309428007063)) (lf 68723570860077) (lf 139103053766861) (lf 3490073)) (node (node (lf 8191210140627843104918) (lf 136354877866086) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 111063963566275) (lf 129757943210180) (lf 3162439))) (node (node (node (lf 1630343) (lf 3506553) (lf 1630343) (lf 1630343)) (lf 102816082649251) (lf 13758980293) (lf 7449960527)) (node (node (lf 46732801187861) (lf 14228185172) (lf 46732801187861) (lf 46732801187861)) (lf 1499191) (lf 47834326425623) (lf 2081020)) (node (node (lf 120407060603027) (lf 138550545711156) (lf 120407060603027) (lf 120407060603027)) (lf 1135011022429913244) (lf 6376054815) (lf 3457321)) (node (lf 2886000675) (lf 125908377247941) (lf 131407277777063) (lf 3539285))) (node (node (node (lf 1679517) (lf 3506559) (lf 1679517) (lf 1679517)) (lf 15906218155) (lf 6375989319) (lf 140203773452495)) (node (node (lf 30238247673875) (lf 17046757502) (lf 30238247673875) (lf 30238247673875)) (lf 136901614297241) (lf 14564384981) (lf 3514795)) (node (node (lf 10805813403) (lf 126456320278586) (lf 10805813403) (lf 10805813403)) (lf 69823216672799) (lf 1144036915530088654) (lf 3424565)) (node (lf 3557138469) (lf 127007486173379) (lf 61030076801099) (lf 3408225)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391851) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 1663051) (lf 8389501035)) (node (node (lf 1187857) (lf 14362001413) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 6107603027) (lf 16712016057)) (node (node (lf 7895918115861830975622) (lf 15704662122) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819325083) (lf 122610379350219) (lf 3227925)) (node (node (lf 6375858207) (lf 125358956118106) (lf 6375858207) (lf 6375858207)) (lf 4765294659) (lf 106993846205060452603936802) (lf 3408193))) (node (node (node (lf 1122437) (lf 3359091) (lf 1122437) (lf 1122437)) (lf 32438613270563) (lf 981897982156300482) (lf 139104127639757)) (node (node (lf 1220755) (lf 1187847) (lf 1220755) (lf 1220755)) (lf 169328817643540) (lf 121510599237781) (lf 210015244632158)) (node (node (lf 7969822190145161576596) (lf 136349643374616) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8389107765) (lf 1135028616763703500) (lf 3244315)) (node (node (lf 270367) (lf 138554169589866) (lf 270367) (lf 270367)) (lf 55531042021443) (lf 1062977070777794724) (lf 3162443))) (node (node (node (lf 237585) (lf 3375485) (lf 237585) (lf 237585)) (lf 837765199746654370) (lf 14832771277) (lf 7449927727)) (node (node (lf 117108257235091) (lf 14630838362) (lf 117108257235091) (lf 117108257235091)) (lf 170428463505430) (lf 1540282755446358038) (lf 3187075)) (node (node (lf 120409073868947) (lf 117659958689846) (lf 120409073868947) (lf 120409073868947)) (lf 4228341807) (lf 52232909938719) (lf 3195179)) (node (lf 11208532131) (lf 56630151012419) (lf 130857454854310) (lf 3473751))) (node (node (node (lf 385041) (lf 1089543) (lf 385041) (lf 385041)) (lf 8707709976289488486564) (lf 14027448519) (lf 1144045712428351662)) (node (node (lf 47832447000599) (lf 12080783412) (lf 47832447000599) (lf 47832447000599)) (lf 136351858475160) (lf 14564384921) (lf 3211529)) (node (node (lf 10805813397) (lf 139650460008506) (lf 10805813397) (lf 10805813397)) (lf 140200551866551) (lf 1144036915261587614) (lf 3359031)) (node (lf 88255274414894044026257412) (lf 14564253893) (lf 13355938164705535475754) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3539307) (lf 1204359) (lf 1204359)) (lf 127005875298467) (lf 12175256455500821782594) (lf 59930565189709)) (node (node (lf 1187977) (lf 15301640197) (lf 1187977) (lf 1187977)) (lf 1499317) (lf 5839151171) (lf 2072701)) (node (node (lf 18143619768341) (lf 16912621692) (lf 18143619768341) (lf 18143619768341)) (lf 1548349) (lf 122060556427466) (lf 3211543)) (node (node (lf 12819112095) (lf 138553095848026) (lf 12819112095) (lf 12819112095)) (lf 5033746499) (lf 59930162274341) (lf 3522881))) (node (node (node (lf 1105927) (lf 3506547) (lf 1105927) (lf 1105927)) (lf 58827831861283) (lf 5436448843) (lf 1135037413930598604)) (node (node (lf 1220629) (lf 10201653272) (lf 1220629) (lf 1220629)) (lf 12685090997) (lf 990910679573102740) (lf 1720444884026638398)) (node (node (lf 1269787) (lf 102266661453876) (lf 1269787) (lf 1269787)) (lf 95509714816837451367415836) (lf 1135028616360984732) (lf 3522847)) (node (node (lf 270361) (lf 139654889193596) (lf 270361) (lf 270361)) (lf 14295802051) (lf 56631493189671) (lf 3391821))) (node (node (node (lf 9887797121271134814212) (lf 3473789) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1417261) (lf 15906611405) (lf 69826438291535)) (node (node (lf 117108525703317) (lf 15436144742) (lf 117108525703317) (lf 117108525703317)) (lf 12416639127) (lf 122610110881991) (lf 3252619)) (node (node (lf 1286173) (lf 128655075131446) (lf 1286173) (lf 1286173)) (lf 4228309023) (lf 105785658223678075989245982) (lf 3391789)) (node (lf 1368227) (lf 12027736546106338197510) (lf 136904835916005) (lf 3391835))) (node (node (node (lf 647215) (lf 1089553) (lf 647215) (lf 647215)) (lf 7449468971) (lf 14966972619) (lf 202317522370640)) (node (node (lf 47832447049751) (lf 12483436602) (lf 47832447049751) (lf 47832447049751)) (lf 34638710399003) (lf 136903762026649) (lf 3244301)) (node (node (lf 14832345237) (lf 126458065109076) (lf 14832345237) (lf 14832345237)) (lf 140200551833759) (lf 193520355377184) (lf 3506487)) (node (lf 810742502000967812) (lf 15638143175) (lf 13355938164155175485482) (lf 3391845)))) (node (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (lf 2617548809) (lf 120410416455883) (lf 7315693613)) (node (node (lf 1204243) (lf 15704342533) (lf 1204243) (lf 1204243)) (lf 1532087) (lf 102157552558725185994768402) (lf 208915598770236)) (node (node (lf 1261025489527685128) (lf 100065759117336) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 8389107771) (lf 122060489179290) (lf 3375385)) (node (node (lf 14966579355) (lf 136354743648356) (lf 14966579355) (lf 14966579355)) (lf 97322144410151951708749891) (lf 13134568224772871192612) (lf 3178821))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (lf 102816082665643) (lf 7315529805) (lf 1135037413527748780)) (node (node (lf 46732801122323) (lf 12214919222) (lf 46732801122323) (lf 46732801122323)) (lf 12685058197) (lf 990910679573102740) (lf 140203773386943)) (node (node (lf 50031738707987) (lf 125356405981236) (lf 50031738707987) (lf 50031738707987)) (lf 139100905971885) (lf 8523604059) (lf 3227943)) (node (lf 1335331) (lf 125908377182403) (lf 1612345298024710182) (lf 3391829))) (node (node (node (lf 1286277) (lf 3383707) (lf 1286277) (lf 1286277)) (lf 7315365933) (lf 6376005711) (lf 131407411994831)) (node (node (lf 7822122132367603810436) (lf 16644104312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015642742935) (lf 122060287959190) (lf 3350935)) (node (node (lf 2214830101) (lf 116560715481146) (lf 2214830101) (lf 2214830101)) (lf 34638576148527) (lf 140202699612367) (lf 3457327)) (node (lf 6778298403) (lf 14430101703) (lf 136355080093924) (lf 3539291))) (node (node (node (lf 1695889) (lf 12080021509) (lf 1695889) (lf 1695889)) (lf 11142328850567594852390) (lf 16040845519) (lf 24831082578)) (node (node (lf 118207768879251) (lf 14362484822) (lf 118207768879251) (lf 118207768879251)) (lf 1414163272302936090) (lf 52232909905995) (lf 3162383)) (node (node (lf 2214846491) (lf 139652204838996) (lf 2214846491) (lf 2214846491)) (lf 1144019321196232862) (lf 7181475939) (lf 3440955)) (node (lf 3691307043) (lf 15637979273) (lf 131407411765419) (lf 3539301))))) (node (node (node (node (node (lf 286739) (lf 3506535) (lf 286739) (lf 286739)) (lf 30239724199971) (lf 1044953874094915720) (lf 130857655943338)) (node (node (lf 1695903) (lf 12483338298) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 663629) (lf 3080313)) (node (node (lf 118209782145171) (lf 15435874321) (lf 118209782145171) (lf 118209782145171)) (lf 12685107355) (lf 1558297154224209946) (lf 3326223)) (node (node (lf 4228112411) (lf 136353804124246) (lf 4228112411) (lf 4228112411)) (lf 21475344416) (lf 6913024035) (lf 3309887))) (node (node (node (lf 172037) (lf 3482023) (lf 172037) (lf 172037)) (lf 19864518664) (lf 129206509461699) (lf 139104127639781)) (node (node (lf 5570224147) (lf 16912523388) (lf 5570224147) (lf 5570224147)) (lf 837769598329962642) (lf 1531270608053633044) (lf 16980353213)) (node (node (lf 101715094446217) (lf 125354526933016) (lf 101715094446217) (lf 101715094446217)) (lf 68723570860061) (lf 139103053766813) (lf 3522841)) (node (node (lf 1318945) (lf 138553901154406) (lf 1318945) (lf 1318945)) (lf 1613893) (lf 129757943210148) (lf 3211591))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (lf 129204361715875) (lf 14832738507) (lf 7449960495)) (node (node (lf 83417800140907063963435012) (lf 14362001415) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 34638307581975) (lf 52232641372183) (lf 2081016)) (node (node (lf 120409073885339) (lf 139650057355316) (lf 120409073885339) (lf 120409073885339)) (lf 1135011022027194524) (lf 8523603999) (lf 3506473)) (node (lf 6644097059) (lf 8412670172895966150788) (lf 128108608413863) (lf 3359063))) (node (node (node (lf 1679533) (lf 3539327) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 7449731143) (lf 140203773452463)) (node (node (lf 47830433718291) (lf 10200743953) (lf 47830433718291) (lf 47830433718291)) (lf 136901614280857) (lf 136903762043093) (lf 3547567)) (node (node (lf 10537361557) (lf 128655343566906) (lf 10537361557) (lf 10537361557)) (lf 96114251522628260181950494) (lf 1004422578034032798) (lf 3473717)) (node (lf 6778363941) (lf 127008023044291) (lf 61030076801067) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 1204357) (lf 1204357)) (lf 88859811120685952352403462) (lf 58829979623499) (lf 7315742797)) (node (node (lf 139273) (lf 14362386518) (lf 139273) (lf 139273)) (lf 8781505959783715651750) (lf 5704933443) (lf 16711884985)) (node (node (lf 7896026202252887867526) (lf 16643981329) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 105015911211163) (lf 122610379350171) (lf 3277077)) (node (node (lf 86441664369572614550798358) (lf 126458467762266) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 5033730115) (lf 1876069) (lf 3440961))) (node (node (node (lf 1220741) (lf 3391859) (lf 1220741) (lf 1220741)) (lf 58827831877675) (lf 1053955576194228418) (lf 139104127639725)) (node (node (lf 10403111059) (lf 1105937) (lf 10403111059) (lf 10403111059)) (lf 169328347742228) (lf 119311307415701) (lf 210015244632126)) (node (node (lf 7969822186296669536392) (lf 138548666662936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8389107757) (lf 995415378645057692) (lf 3277083)) (node (node (lf 2214830105) (lf 139653681234026) (lf 2214830105) (lf 2214830105)) (lf 55531042086981) (lf 1892455) (lf 3195211))) (node (node (node (lf 368657) (lf 3391869) (lf 368657) (lf 368657)) (lf 1053937981860438178) (lf 15906513101) (lf 8523735119)) (node (node (lf 117108525670547) (lf 15301640199) (lf 117108525670547) (lf 117108525670547)) (lf 170427993604118) (lf 1540278906820018198) (lf 3195139)) (node (node (lf 837756402579759250) (lf 119858981978166) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228341791) (lf 69825364451359) (lf 3244331)) (node (lf 11476967587) (lf 56630687883331) (lf 127558852591782) (lf 3490135))) (node (node (node (lf 647185) (lf 1106053) (lf 647185) (lf 647185)) (lf 1433647) (lf 14966989007) (lf 7449976913)) (node (node (lf 30238650327059) (lf 12214255633) (lf 30238650327059) (lf 30238650327059)) (lf 136351858458776) (lf 136903762043033) (lf 3227913)) (node (node (lf 12684894365) (lf 117661971955796) (lf 12684894365) (lf 12684894365)) (lf 140200551866543) (lf 6376005665) (lf 3408183)) (node (lf 125905692565667) (lf 15637995717) (lf 109411845445267746617638954) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 12175328513094859710530) (lf 59930565189677)) (node (node (lf 1319057) (lf 15301910628) (lf 1319057) (lf 1319057)) (lf 1532085) (lf 5839151123) (lf 25502392428)) (node (node (lf 13745439023113) (lf 17046683665) (lf 13745439023113) (lf 13745439023113)) (lf 4094124085) (lf 122060556427418) (lf 3227927)) (node (node (lf 14966595743) (lf 139652607492186) (lf 14966595743) (lf 14966595743)) (lf 5570617411) (lf 1603340847750594628) (lf 3547567))) (node (node (node (lf 73735) (lf 3539315) (lf 73735) (lf 73735)) (lf 10994520702001000833058) (lf 5167996997) (lf 1135037413930598572)) (node (node (lf 29138736029715) (lf 12080021511) (lf 29138736029715) (lf 29138736029715)) (lf 12416622757) (lf 120960776315028) (lf 17114718431)) (node (node (lf 32437673631771) (lf 116560312827956) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021045) (lf 1826911) (lf 3359011)) (node (lf 88521290514576) (lf 15369543875) (lf 61029808136231) (lf 3162451))) (node (node (node (lf 1286289) (lf 3506557) (lf 1286289) (lf 1286289)) (lf 3020251173) (lf 8707854109071898132676) (lf 69826438291503)) (node (node (lf 117110136316053) (lf 15704342535) (lf 117110136316053) (lf 117110136316053)) (lf 105015777091751) (lf 119311441649815) (lf 3260675)) (node (node (lf 2214830107) (lf 136351656640566) (lf 2214830107) (lf 2214830107)) (lf 8523341879) (lf 122610245099727) (lf 3440941)) (node (lf 1400995) (lf 13893165251) (lf 15638257893) (lf 3440987))) (node (node (node (lf 9961593105864873607174) (lf 1187973) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 16040714443) (lf 24696963152)) (node (node (lf 84022336846697872777953286) (lf 14227767313) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 33539064422427) (lf 16711884953) (lf 3260685)) (node (node (lf 14832607389) (lf 128657088397396) (lf 14832607389) (lf 14832607389)) (lf 860289795624386718) (lf 193520355377184) (lf 3522871)) (node (lf 1026915284114751620) (lf 15637995657) (lf 131407546245323) (lf 3424613)))) (node (node (node (node (lf 1597603) (lf 3375473) (lf 1597603) (lf 1597603)) (lf 162730271342600) (lf 120410282221763) (lf 8389501005)) (node (node (lf 1543675923) (lf 15704563818) (lf 1543675923) (lf 1543675923)) (lf 1499299) (lf 1744981) (lf 208915598770236)) (node (node (lf 1261025489527668744) (lf 102264782405656) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 33539064504365) (lf 121510733455565) (lf 3408153)) (node (node (lf 12819095703) (lf 138553766936676) (lf 12819095703) (lf 12819095703)) (lf 13356277955) (lf 1603340847750348836) (lf 3195205))) (node (node (node (lf 1122439) (lf 3424633) (lf 1122439) (lf 1122439)) (lf 129204361732267) (lf 7315497029) (lf 1957999)) (node (node (lf 29139004497941) (lf 12482723847) (lf 29139004497941) (lf 29139004497941)) (lf 12148056213) (lf 1761367) (lf 140203706269886)) (node (node (lf 10404224882845128286226) (lf 126455917625396) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100905971869) (lf 6376087583) (lf 3375401)) (node (lf 2617548835) (lf 14295867589) (lf 1612349146650951718) (lf 3424597))) (node (node (node (lf 1417349) (lf 3408255) (lf 1417349) (lf 1417349)) (lf 11068532865973856059428) (lf 7449747535) (lf 131407411994799)) (node (node (lf 7822230220957683957892) (lf 16912449543) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 855785096552431766) (lf 118761685827734) (lf 3416479)) (node (node (lf 4093911069) (lf 117660227125306) (lf 4093911069) (lf 4093911069)) (lf 34638576148511) (lf 140202699612319) (lf 3522863)) (node (lf 29140078338083) (lf 15503843527) (lf 1925227) (lf 3318163))) (node (node (node (lf 1302663) (lf 12080685108) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 8781650092566125297862) (lf 2039929)) (node (node (lf 100615985504407) (lf 14630469649) (lf 100615985504407) (lf 100615985504407)) (lf 1414164371814563866) (lf 52232909905947) (lf 3211535)) (node (node (lf 2214846487) (lf 119861129461846) (lf 2214846487) (lf 2214846487)) (lf 1144019320927797406) (lf 6778806339) (lf 3522875)) (node (lf 6912532515) (lf 15638143113) (lf 130857723322570) (lf 3359079))))) (node (node (node (node (node (lf 548883) (lf 3539303) (lf 548883) (lf 548883)) (lf 56628003266595) (lf 1044953874766020744) (lf 1941613)) (node (node (lf 1695919) (lf 14227767301) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 114912791199888) (lf 3080313)) (node (node (lf 118209782210711) (lf 15436226662) (lf 118209782210711) (lf 118209782210711)) (lf 103916399583387) (lf 1558295504352788506) (lf 3178773)) (node (node (lf 6375596059) (lf 138552827412566) (lf 6375596059) (lf 6375596059)) (lf 21475328032) (lf 7181459523) (lf 3350935))) (node (node (node (lf 303109) (lf 3506545) (lf 303109) (lf 303109)) (lf 1400875) (lf 129207314800843) (lf 130307900350669)) (node (node (lf 10134659219) (lf 17046683653) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 186922681532436) (lf 139104060407996)) (node (node (lf 6789122479188201341064) (lf 126454038577176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4094074925) (lf 139103053717709) (lf 3162395)) (node (node (lf 2214846489) (lf 139653412798566) (lf 2214846489) (lf 2214846489)) (lf 46734412128323) (lf 127558718357668) (lf 3227975))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 129205167055019) (lf 15906480331) (lf 8523735143)) (node (node (lf 83418980732527781374738436) (lf 14362402902) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1396149973036613654) (lf 1540282755446358086) (lf 2064632)) (node (node (lf 120407194820755) (lf 102266795671606) (lf 120407194820755) (lf 120407194820755)) (lf 1564735) (lf 52232909938767) (lf 3522857)) (node (lf 6644129827) (lf 1630279) (lf 131407143297191) (lf 3408215))) (node (node (node (lf 918828892453732484) (lf 57349) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218149) (lf 7449862223) (lf 1076488969238724782)) (node (node (lf 30238650343447) (lf 10201735192) (lf 30238650343447) (lf 30238650343447)) (lf 101717040857240) (lf 119311441764505) (lf 3383707)) (node (node (lf 12684861595) (lf 136351925076026) (lf 12684861595) (lf 12684861595)) (lf 105015911309487) (lf 1144036915530088606) (lf 3506485)) (node (lf 6778429477) (lf 127008023109831) (lf 58830516477995) (lf 3473761)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (lf 100617059360931) (lf 58829979639883) (lf 7315742765)) (node (node (lf 270353) (lf 14630469637) (lf 270353) (lf 270353)) (lf 11879694480) (lf 5704933395) (lf 136904835801273)) (node (node (lf 7896026205551422750854) (lf 16644186232) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550758555) (lf 121510733373595) (lf 3326229)) (node (node (lf 10805829787) (lf 128657491050586) (lf 10805829787) (lf 10805829787)) (lf 5570601027) (lf 59930162520133) (lf 3473729))) (node (node (node (lf 1351813) (lf 3424627) (lf 1351813) (lf 1351813)) (lf 32438747488291) (lf 1053962173398221003) (lf 139104127590605)) (node (node (lf 1237139) (lf 1187975) (lf 1237139) (lf 1237139)) (lf 1387141674136010772) (lf 121510330671253) (lf 210015244501054)) (node (node (lf 7969822190145161576584) (lf 139648178307096) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8389107741) (lf 1135028616763703452) (lf 3391773)) (node (node (lf 2214830105) (lf 138555109113976) (lf 2214830105) (lf 2214830105)) (lf 11953868503918561476612) (lf 61029808365639) (lf 3244363))) (node (node (node (lf 630801) (lf 3416479) (lf 630801) (lf 630801)) (lf 1053944578930204834) (lf 14832738501) (lf 8523735087)) (node (node (lf 117110136283283) (lf 15301927012) (lf 117110136283283) (lf 117110136283283)) (lf 12819308727) (lf 1540282755446259734) (lf 3219847)) (node (node (lf 981871590655615122) (lf 125356540198966) (lf 981871590655615122) (lf 981871590655615122)) (lf 8523341883) (lf 69825364418639) (lf 3260715)) (node (lf 1351843) (lf 56630687948871) (lf 1071984270166769830) (lf 3539287))) (node (node (node (lf 647175) (lf 139269) (lf 647175) (lf 647175)) (lf 3154468903) (lf 16040730831) (lf 202317522370640)) (node (node (lf 47830836371475) (lf 12215001142) (lf 47830836371475) (lf 47830836371475)) (lf 1531963) (lf 16711885013) (lf 3178765)) (node (node (lf 14832378013) (lf 119860995244116) (lf 14832378013) (lf 14832378013)) (lf 140200551866527) (lf 23623090256) (lf 3424567)) (node (lf 125906229436579) (lf 13356277897) (lf 13355938164705535279146) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (lf 819750800901554310) (lf 12175328519692063703115) (lf 8389501029)) (node (node (lf 1450129) (lf 15435874309) (lf 1450129) (lf 1450129)) (lf 1482915) (lf 6107586627) (lf 208915598770236)) (node (node (lf 1261025489527685140) (lf 17046839422) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 4094124077) (lf 999920078253801626) (lf 3277079)) (node (node (lf 10671579287) (lf 126459138850916) (lf 10671579287) (lf 10671579287)) (lf 6644359235) (lf 1603340847750594596) (lf 3424579))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (lf 10994736874783114616866) (lf 7315497035) (lf 1067481769849749676)) (node (node (lf 46730922074131) (lf 12080701492) (lf 46730922074131) (lf 46730922074131)) (lf 12416622741) (lf 118761551593620) (lf 17114718399)) (node (node (lf 50031738724379) (lf 117659824472116) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021037) (lf 6376087639) (lf 3391779)) (node (lf 88521290481808) (lf 117111747289283) (lf 1612349146651181126) (lf 3342675))) (node (node (node (lf 1417361) (lf 3539325) (lf 1417361) (lf 1417361)) (lf 4094009381) (lf 1695823) (lf 110621361574202983892762670)) (node (node (lf 117110136348821) (lf 15704580202) (lf 117110136348821) (lf 117110136348821)) (lf 12819292311) (lf 122609976533143) (lf 3293443)) (node (node (lf 1946378261) (lf 138550679928886) (lf 1946378261) (lf 1946378261)) (lf 8523341871) (lf 140202699612375) (lf 3457325)) (node (lf 1351717) (lf 14430036163) (lf 16712016103) (lf 3473755))) (node (node (node (lf 1302673) (lf 10200743941) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 14966972615) (lf 24696946768)) (node (node (lf 84023517438318590189256710) (lf 14228267092) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1414164371881812010) (lf 1117012018962530456) (lf 3293453)) (node (node (lf 8117414157133615939732) (lf 136353669906516) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1144019321196298414) (lf 23622975520) (lf 3359035)) (node (lf 1026919682161262724) (lf 15638077637) (lf 131407546245291) (lf 3457381)))) (node (node (node (node (lf 873787397950718084) (lf 3408241) (lf 873787397950718084) (lf 873787397950718084)) (lf 19864535076) (lf 129206375243971) (lf 8389500973)) (node (node (lf 1812111379) (lf 16643981317) (lf 1812111379) (lf 1812111379)) (lf 1499283) (lf 46734814781461) (lf 208915598770236)) (node (node (lf 84122774184073) (lf 116558433779736) (lf 84122774184073) (lf 84122774184073)) (lf 33539064504349) (lf 139103053766869) (lf 3424537)) (node (node (lf 14966579351) (lf 139653278580836) (lf 14966579351) (lf 14966579351)) (lf 13624713411) (lf 130307766132933) (lf 3227973))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (lf 129204227498147) (lf 12249124497688531386436) (lf 7449960551)) (node (node (lf 46731190542357) (lf 12483354682) (lf 46731190542357) (lf 46731190542357)) (lf 103915996881045) (lf 52232641470535) (lf 17114833145)) (node (node (lf 10404368998033204142098) (lf 128654940913716) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 851282596235411612) (lf 6376054863) (lf 3408169)) (node (lf 2885984291) (lf 15369609413) (lf 13208364209366475784230) (lf 3473749))) (node (node (node (lf 1679493) (lf 3441023) (lf 1679493) (lf 1679493)) (lf 11611234469) (lf 5302214727) (lf 140203773485263)) (node (node (lf 7822230220957885309060) (lf 16912539772) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101717107974297) (lf 999917878962077846) (lf 3449251)) (node (node (lf 4093878293) (lf 119859250413626) (lf 4093878293) (lf 4093878293)) (lf 69823216705591) (lf 140202699579599) (lf 3375413)) (node (lf 55528357404707) (lf 15503909063) (lf 61030211084387) (lf 3342687))) (node (node (node (lf 1433735) (lf 12214255621) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 1712209) (lf 3080313)) (node (node (lf 118208171548823) (lf 14630920282) (lf 118208171548823) (lf 118208171548823)) (lf 12819341499) (lf 1558297154224275530) (lf 3244303)) (node (node (lf 4228128799) (lf 125358687682646) (lf 4228128799) (lf 4228128799)) (lf 4228358177) (lf 6778806307) (lf 3244349)) (node (lf 3691372583) (lf 1044953874766020804) (lf 130857723322538) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d4e36e884d16252d4627484f511f6239c5a7c489169b03042514b4b8dba21344e449e78d96279a5a4c84314fa128a5a3c0c105552d1611682330a0613fc09b813b082210344f146b1869e1ac23d5c8470f550d0e1cf844307890d061a1806106812d0e05781089683113422485a2967f08442e54b3d889e0f1259dc51b0a2613840568525029927d629289f496730f742e44b37962a1d8259ac4e709b92cce55c867e9663181c2d14b2f83f21742596ca8915552cae29b857096530f1c2e84b2783f20b22592ca731075294e52986e096470d543564b2183f2172a58fc3c1096d294e013802314a52c7637187f896371b9c3e284c696331a5457eca6710952ade27686908fef17642eb8b048dc3227c3708afd10fe2adc43d8027004a1fdc35f88a705360ab4441875f069e1b9c42c8ada95fb2adc43d8027004a0ab43af87610dce1b7442c873f0f162bbc57e88a6962b213c39f4afd804e008c10e82c50d7e2bf41c04aef8a822c42370c89f156e21ec3908877111613b458a86e08fef1fdc45146e18dc21a423fbc32b15dd1b8601380250bb2175c449889715d61fdc370876505592c5e53782b095df009c0128aee962b1c8443b84ed156e21ec0708027004a0b8c43f82ad0ebe1d8c37386df10b2214426d85351622229c35f88a316270cac34c4b1186aa1aba587cadb161b292c2634b07907e1f224fdc54113f6131a565c85b0f892ade5868b070bae2adc5654b0d8e4221dc585c2e5161313d43484b07852621fa579ca330fe12b2e2ec85d715e62b2a582cb01112d2c0e35486c295e7225c579889296032bac44947838e0220643c14afd8656228a561c027004a2a02390c7211586227a382c029004a129a36dc0750db61c12569c32105f11d0e57886aa8e432bf407580e90e411cee24885370a051c860d98023004a047439086e10e861c7c36f87e50e361b9c42c887f004e0a4c43d8ad30656228c35f88a70a821abc2ba86ab06ae120c323873b04392bfe3dd884f0fc52bf644580e10052009401181b3023a1c7438f86dd0dbe1eec3f28afd145a129c4434afd8a6a15c257dc6530d552be636e87bb094d2bde170869095eb06cc08e4af395b22baa3a3c6e50e8d1d0641f874095e3299c3f84aef85622bb6573869895d700a40138a5c95d30f042d14ae7937a1d8a572c9bd0f792b8e3238ae18af216da56fc5790b752b762bc86470b712b6e2a086ae95b32b1c39f4ac383662b0a56bc3df0b912b0e012802315852b5653387e095a7009c0128023023a0ac4564871c95a30a1c0444acf8dbe1f924fcc9f910b12b36564878a9597009c01182209593213c3b04ac7909e1fca562c2c913ba1cf2561c683023a2b064218abf8fd61c8a55ec6470d592aee3b5885b0f112ae636f883c8e4f211c3934ab78406225a55ac6af08ce1ab237ec075027e1bf4394c8490e512ace30b8a30956310a428c4a698d0629a43574aaf898e11943554aad857e16a2555c029004a2a9a554c841141616e2553c48909492a9618d869895471b843a14aa18cf61d7c42d882a953f109c28d4a9d8c62019a54dc83b1533213c4264a978dba213434c4a9589ca1a42520c029004a2902549c9dd0ebd2a4636e87fe951f14d426d4a5b94b61d0a546c55909c127664ec876a9517284415447698dca1da2544c7bb150f1b74542c83b0d052a0e534868295031a1441d8a7f909e1d841564a7d8dc61f0253dc7f7104a1efa53cc2ad14ef1f0453ac7eb0ecd29ce42787ba94e31664537ca010ec929b63238a6b8d0e1ab4534c83914cf216c42c4a65946620e2531ca130d09298641e883f1041297e2ab84e094bb15e42cc4a5b904a2102437c29f10cf0a7400f473b90de000c433820d80ea083437f88370e752966373877694af009c01282ac94ab0f7c51f4a53844a293e527874294a30f042044a4f8dc221043434a4d879e131c23385b694971f2441f885e94930f7c2e64a478dfe291641b87a68a8f12442a383cf098d290e1e385b69483122c2524a3f89c6137251ec5d50b9928463428a110ec128ee245888694730f7c27484dc8e9f1cb440c874e946f0c841544a3584060ab42dd875f1467216c3fe4a318af2165a517c1750a6211142298602945b139426d4a2b8f56211c3cd4a1f88f2287a514c66508f20222513c2490c0928962bd86090bd5288e2bd86110bd12886425880990b6202250fc28b0111287610f8a1b8ffa216c39e4a19860a145211dc23b0621285e1d284a0942b12841e383a50745284e3f98a11909e20ea507c0f301e22712506c771141720944014a098552075c2d44a0786de158435e4a0581660ab2501c14b0a29280637087f693ff03ac16549fd84060b224fdc7c513f31b9c3dc49f783e616a24f0c00b03d227824fac52300cd27ce19c89d293e30a84151801e93df17fc3028269088e019a4f6c6fd0d9f014c36786f093d718fc2dc49e98d9602ec4f3c6c900152796214860293c7002c4f0c0530d92211c37749df8d0a0b2441c89dd90b61daa4edc7c513b31b9c4ebc8390cfd27561e384c693a718b4315806693a3109c4e7c55b0a2527361af86ac9397185c4e4c32b0d2d271e1ef84d887ab0f5421183a2938b082410589c3801601d436688490df9270637e8074937f1a544dec6df10a126ee1cf85fc9373040426e49b78d4212e24dac0d5096d) (q (ReplayFast.packedGroup 6 0x18fc2c085b698271b4c02a80590aae14c435f890f0a6a026404984e30812101c1d283c1078e0f7c48189070d0215e441c883b107a1b9c36e86df0ffa1fcc3f285b70b2a19b42b74c0f8da6138c29a805500b2155c29886bf121e303c608cacf11cd303e369805500b2155c29886bf121e1a0441d86dd0fe60264049807b115e21d46078a3f080203ec1d283c10766007c481842b16ee242c0ea86a10c05303e04a809309ae302c0944c0981663022606c1011669302e17480d505d530261d284b6980f079c5184a43874a1002369c05900aa1b4c52185570a59301654186aa980723cc5fcc29b11dd290e48b86d30eee016402a852d0a162fe447785351486243c33f88390dce21645d4890b122e14d403c805705360a7412586050c7a1aaa521c9170a6a0264049807b00f2016443a84e917e6241c33586471486242c5ff89030af2300c1e28401078e16dc40086df10be1aaa601c07900ae0074302829b0495290e32385810d56216442f86e70dbe20744008a430bb2240c600c6090ce1290e04c80931486101a5ffc07900ae1894301829b053a092a5fcc9170a6a2fe25fec6070b29291e1e88a4700e92fe65fc890f0cfe2fee5fa883897f32f9c5fbcbf3120d2fd6373885916212fce04c809317e30f7c2eb84e9080d2fbe274869097db1a044874beb85ca239c5f4c1b30ae12f9e1018bde97cb03041564be3920615e45f0c2030b712a46101867b0b722a444164bdf86aa2c441648bdd90be1dbe41f876e97b7217c5ecc83f10012f5e4318a7d09412d260608a1596921a12415c6410bfa242a3bbc05900aa14ca369c07b00ee15ac02c80550a6601dc03d85650a1613e447b88fb0a6a22bc43a86bf121e1ddc369829910551b4e4878535115e21d436988ef053e20ae00f882b0d051b4e4878535115e21d4341882b13e21b4a415c489107220ec37386dd0f8a1eec50a84c68da7243c16184890a6a01e402b88f304961a0c41c86d30dce1ff44158bd71216180c31289030c0a18f432c89070af208242dc4bd78b1219ea3bbc8f7121e01dc03d856509f223ec29a81bb05420a5c14e88f30d061b4e47788eb091222ac438883910761b9c36e87770f8a1eec26584c709422f0404e80f30716030c00586d10da61cac09f88ef11d60d245eac31505f12f4e02b8875039e07ca5e8c7cd0fd61dca5e7c7c7109e20b2567c1b30d0615c4567883c94bb0f1c04c80930bb2100448183a503ce29725e6c20304452f2e565883897930c544794bc781d6132a5e2c7b901d61b9c3e284ca8e87245c48580c90e852efe24484a0975f1afc4894ba98c821aaa5d2c3c708051d0e2a0857b0c1219043a185968f27242c064857b0c122ebc485860917522efa06fc0df11ce13d406f88e7174a243c48580c901be239c3c980b311ee2f0e33f883b0dba1eec5e0479381661e4c489857b09e60354255890f11d619fc41d86dd0ec21fcc2cb860705620c4c35347938af618445e188f709e61e4a5e1c69510a21b7c3de8bc1174b13ac47d40df974a037c5df4bc18912128a5dfc90b0af603244898597177b26fc3fa4b7f8d7e243a3c9cbb1121d037e3c981110b1a016402b805510ea18dc35384ab16fe037a5ddc57b0b2d2ee6216851a8f27242c3048792976f0d3c5d9c1b307051e4e3c9890f01922eca5daca1105612ece485857b1763298c2cb47938f2613a447d4ba58c12242a3c9c90b0c122e92372c6e50f252e961898ba50192242c2bd8ba9175f21643738bad8fe2165a5d5c6510b6d2ea635f8917174f19045bd4ba58192242c2bd89130c222e445d1c8510dbe1fd42cb4b9b922e2dee2a086aa8193032436e876d0dc6243c0f388eb052a079c4758b7b09ea239a5cac7b917031b9c415867a96f723cc2748b9b11f52a1e0d988e6937b26f43fa46e3950e0322364c78d16e503265ca80c909e2239a064cb7b121e2e0434288430dc61c8c41c86e70ed62e5424e81e711d6076c416890b0af622ac43882930cf623bc249849501d60b340058b9d043603243644ba18926279a5cfc5350a252e760d9811697370a4c4778b9981d62e5e1a482ca972b2e04416890b0af623dc244867a970323ec2758b7b03ce23ec5c08b8f05d52e4e30386a69723184434b4b8f852623aa5c6c2030b752e06426890b1702244c5c5c6110d292e065c084eb11cd2e26246848f13c52e065bd890f03ce23ac0eb858d17022e24189833511e606cc3438293107a23bc36f83490f1a0e0a5c4c05900ae0b0425586370d4d2e0608881e711d6075c5c08b8386262e0a5c3c297170b0a6400f46138af6184c1d68594970706cc343883d0dbe1e341c34b8180aa21d41608b7f8532036a5bdc7f3121615ec5bd8b7496fb1dac42d871a96f7076c0f287bb09d223ec27784f511ee239c1d683ab0912128c4558871011602dc05f89e296f30a4c4774b778af62dd630485948d9b21243664b7383660e1a5b8c1b113db27b403a4b6f84ae0e02365c257070d032608d86cb035a1c1c0644b6d81d60b325b5c1ab06a60e125b4c0bd05552a9e0608aa696cf06cc2ba4b65862a0e0a5b1c1b302352d8618a82a896bf0c542bd8685107220ec37386dd10561d843f9867b05560aa4247848d093e030c0f081e90016165436486130d961bbe377805296bb00742164b5b86562d6634c8b5795361a0a5aac9bf1079) (ReplayFast.packedGroup 6 0x3042625cb8711d5304643a88af170e23ac62189f111e52e1e43a88af170d219e477886701c21b4c26c8c11122e1a0441c8c4b10b618f43b586bd068e0b2a632c6dd11e5312e1e388ef1082209440182030b7930464778c0f8c8e19fc41e883f10be2c8a433c6d309b51c8e36984db0e46245c36986e70a3e23dc33f8841104a200c41d884f0f7621d44578c110202041426c88e7078e303c48383e510cd303e32385b70cf2303c2514c118e46245c33f883910b61dac47780e105960d5447747238da61b9c28f88f70cfe210c3f587231072216c3b584db01c2304408088ef05960d1c1a48b1511e5304603b88af11ce30445a14c47868e0e12608c0e10366045c607c0c1171d275631f890a8f4f06cc2bb46e780aa01642968c4b11fe026404a809313aa243c37388fb092214dc33f8c471072239c42d87c5098e303c26546e78da6312c37389c7120d1bfe0f382ac8dcf1b4c62588ff18ca240c4ea890f0dfe245c26c83c709b615e43408841104a200c2db863d0d7a0b5c37346ff8a761bfc60889068dff16b44e388fb092214ec455808b180a19fc327864d107620f441c884f107e216c3e987e510be1f142b886af02fe01d437f88370f4e131c27f839307a530fe26385b71807282c3e54bf798ce1e3a4eacc3f18ca240c62586d30d7e245c4ea8bf711f52a1e5718bdb0d5d275661f88ff0d7e245c29d8c4b092231dc42f8859107e216c3e487891806275404c80950126100420384af070a1a2c0988a86905718f44154c7798062b6a5fbcc0309b20f1c47f853b0d5e217c41f880115c62fda632c05500b231942984c7596ae2a92639c5d30b9531c635583c7161931be2ec8a5098cb1a84632890f189623fc36980990126015443a88af00b214b41e08401078e31bc47d84910a6e276c2634c6f87820f5c26d84b7014e007c0e785a898db0f9426c4c0386aa0d3c6014a518132024c5284c658bb23192635c86118d319d4633c8251045319602a80590d422ba42964c6393e2092a630c3a518bf19fc59284a098bb17542d14b8590ea22bc5c24a758f8229d41554c5b869e1ab262cc6091775315e0758bc706aa2f4416546e3921618243718bba98ab0b2c50782c898a71bfc03a4c5196ae1b7a627c0b301c2049a625c8ff00aa016429684f1189613bc4874c4b91ce1a1c62384e311f5311e41e883f0fca30ee29b8be895ab2b542b84c358aee1fa63f587e88dcf23bc1a386d30d0620e4373876b0f8a30d447d8c4b09b530d604c80950126124429b8acf0996131c4738c0f81c20f1c60746dd80b2015436e85308dbf182c34a46dd92262c541a386d3115e016402a88750a6627c414a830b11d6146c195839f0d32213442886dd0dbe1e2c41d876307060aac0d980b311ce12dc2798bec97c7006c0a58bb8962b1b4c03d807900b2015c02a8b1517c61afc48986bd0a6214cc61d86390cce242c3058079115e015c43a89f105420a5412688eb06220cac287869f10a21b7c3b187f505560aa40598c35120615ec06484b7074a165261dc9130da622bc02c805710ea27c414a8c4911d6181c31d832b07761a7c42886df0ec60aac15480b303ae12dc34485a6944328842f54c278dba311a54dca9b0d3d2f8e4878295053623bc15182a1115e21d44f886d30d7a18f458a807900ee016402b805518761a84613852d029e0c4412686590d0220e437387fd17c60eec4fb4be397c6241a613c2a1115e21d44f886d300f601e402b868310761b743f98c491216199c12683110a1e309c4818b77074a31361ec83a2984f0ed46134c4b81c20b2a624c42913ca0c3c28d4c3b915e21d44f886d300b2015448985330a6230ec214851b0d020c3c41d89e50dba181c623c84d0d2930ee48982a1115e21d44f8807b00f2016402b86670c7209341888b550a1e240c61ac3bb184f168c2e083a2962b015c02a86a5052a0d12369cb1511de0a4c58a88ef11d61b4c5ffc29b11e51b4e61a891306562c544778c27121e1b4c29a8aa5109a214436e86df0fc61d8c04a80930ae206cc47384ef05c604c405982aa962b1b4c613890f186a2ffc47d853512262c5462387e30dba213461d4c23812a024c6114c47812a024c2b881b311ce308e27782e518452c564898099012a024c475832b162a1a64425884d10a21b9c36e86df0f8a1f8c3b18571055606cc05988e709de101c09483c701c2133a58ac32b16292bb657682a8962b175c2ec89071206080c30b81e70d3e087c58a884c988b06cc5e38c390ae1303e607812898870c8434c4c4181c2132a613cb57184d30fe02c80550a61309e61a8c27122530f614a88ea98772a946124c3995961f8261bc203059930d65ff86d300f601dc28f856496ab1a0430b8b54986715e45c64c319466212a617c859185b216c40e4c2b8cd617f2614c8ef122e2c4442c86e71096309e34c832b063623ac612c29511e5308e06a813098432bf434c4c1f95fa1aaa60ecb550d0130463238c0497ff2ffc60886c2983715c434c8c1995321f8a60bc09501260404609c2e3025d3046369807b00ee147c2b44bff80aa01642ab85310a6a1afc4878bff18221b4c2718099012a024c097813109ae303e257840097ff1b4c02a80590aae14c435f890f1826303c34088390dce1ff45ff82d3147d2ffe03d8059078e0f5c1ef842b120e176c5ff890b182b))) (q (ReplayFast.packedGroup 6 0xbc448980c90ed6243a378c2f101921aa436042f192060bc436980c9121e1b9c48382d90a3e23dc24484bd0132024c33f8c5f0de220ec41e8839074a239c27b884f107e216c20084090f761e343e283c70b82128c26684c70226150448b8761988e1af2378c90705b21b9c28f88f7091203244878099012a024c33f8c5f107620f441c83a5075a0eac427883f10b61fcc3dd87610fca1f1425180b30de2150448b8777080204a41e386dc8de30444455808b10e2131c265856f0ae2027422c815b07a61e9442486f10e12014c06289f183c6200e19382a88eef1b9c064890f00f2015c43a88af0dc619644f842f185b21b9c28f88f7091212f4064890f12061b4c455808b10e215e417884f702221ddc33f8c5f1076210441c83ab109e209442d87bb10061f1425185b7149a16ec26684c704ee283c04e85430f9301d407a870110321c5a3bbc2d901921b9c28f88f70912243c1e38c5f012602641d2877708051f061a386bc8eef16b42ed4723894229ec2cc42f192060bc447b46dd81c21332178c579091222ac04c8093011621c433f8c5f108220e41d283ab104a216c63188030f8a100452685bb099a283c17888ee8193032448387c9120615e43bb82d90dce1b7428f88f7091201e443a807b00b21f0447586bf122e19ac2a08647187e1c8c6318ba9078a242c35089ba8f83240c47b87c110b31afc48b47c18af2122404c80930a82191c61f83c718c6101c1d284a10f822c7452e47c98eee0b6406484bd0132024c457807b17351dde36e86bf0eed1ef650682c88eef0b6436e86e70a3e23dc24489170a821a243bb885f10b22d4441f885b074a1ef43e487e1094e13d426585710226239a3bbc0c9120e191c5bd82d88e47122404a809310be216441f885b0f7a1f243f084a3099615c45f580b30226038409388e68dbb244c06489070da61ddc31e8647122e1b7435e88f3068e0c6c391884d909a213c638c78b0701308e30386768e47244c06489070eee191c39189168eef032448389130eee308c5d189030af2185c6388c63074a2ef65de859498e3244c30b80c9120e31be2bc8c870b6d318e04c8093078e1002614c5790c2e1652611c4ef0eed2e6e2ec8409080e0ed41f44b518132024c42f883f0f922e9426340c98dce308c28f8b9b0bae032416c86d316a210a428d8b490d4231225a8c8f710ea01641e2886f11de2e1c47584890132024c204840309ea2d441e388e70f7203ac42d87c50999308e5cd85d701921b9c16c86d300aa0164489853318c621bc27786911846245c2a08c2898c7015c02c84290a362d2431d8c48973703242eb86e705b201e402b8875115e31bc489851f0c4a23dc2d18489074a12843dc885b10b2318c31e8659173531be02a80590d262e8c2994c2381921b4c03c80770cb21af436e82cf06e92e8e2778c6e957b2b9425049bf907e1ef23bac4a1137e1ef23a1c66f0d37309c40f40c98bae0322254ca7b0b29032648580c90952244c30582d90d221d0c36e88f306361a6c426884f0f160e041a488ef05c62dcc47347439226182c48b854116322ea2254c2d90dce0264049851f11ee122435f89170c821504355885f107e1f2426383c7080d0326344805500b21dd429984a91226242c02b86390e86182c2d186dd120623cc064857b17462a923fac83f0fe91d0e02c80570eea18e416c80550a6612a42d1874312051dd616c86e70a3e23dc3448489121601e403d86bf122e19a42a0864118e2172216cc8fb05b2243c274877493e31a84631477585b2243c4f886bf11f61b4c373877505e2136238fc83f0e3d1dd648b86d311f60b6448784db11de0d5448b88ef01c20b2c3ba879510ca2fcc55e890693e327c416c890f11f6015402c84e50a6527c664488ef122623ec36984db01c2308c47589f111e60d2463f49f18dce23bc36988fb09b6038426c8875115e27c41d0851b06162c5448b835518fd323e173869098471ddc16c890f0da623ec26d8c8900ee22bc6118b4298ff31fc5894c8d86560304645cb1310a220fc3b182aa991323ec16c890f0da6015443a80590a66139451684d9182e041414980d9096e0e744374c8798621a52642c4e3138d320e0ae8570990316043288be098ff214463ec76f059531de3ca877498cb20fc42f86ac98c717f42ff842903aa318a16cc2d911f5219e00d80ad17711dae33f883b109e2134391caa518c90b6616c84e30e450b6643386d309c2038416c88ef0cfe20e442d876b18ee0b2c1a38b1518f70d5448b4c7791de13840708b9711e5219e1ef886698972f4c2d44b4980ee0154536c0b10299219e16c88f70e4619fc420882510060f5c48383c709d6239c43386791692312a433cb8d11dd0b6637386d305b20bc643783a1171e146a16cc6d30dce23dc3bb82d9120e19fc41d884f10161d8403c807700f6138408088e710ce242c33385810c7e0a6c16b829311e62cec35e88eb0816245c06085f314da0bc4155486780ee21d4457886690df21d4457886e971f01dc02a829b16bf0a7c0a642d98dce1ddc47b86d31156022c03b8875115e21c41ef84e105360b64149886711e61734475890b0baa2d7c481486789c2041414d829d167610a400f47238e46219c63b8b8e98f3185c34a4c7796b6244a608c63d0cdd219e39189130da6219c483867f09b20f9441d884f109a) (q (ReplayFast.packedGroup 6 0x344e242848313d9344607584ce9a1f08442e84d0d8c0a098c1254d0b88ee11cc1d14d0980fa02042b24d07808600fc26e4d0588ee0fa267cccf91a070d3c3574cfd99fa26b4308899e9a0318fc2f44cff8336053267ec9ad19ea267a06fc0df120533ee52e86110b2933e6588894699ef1f743e68cf58af61652643c02f190d33ce1af86ae9867267c4d38c3312b133c623d866b0acf020c2b545638ace02142b14cef810201f42b5410b833e042a676cbd1059933ae1d9840099d3067c08741f585820a5c0fa4ce78c16185c4cc4ce5829a1462671c92301d62532471c01d03aa10ac30248df91b614c425848db896e05cc25848918da6147444848d7873e0edc45948d398861a5430b893a919f172c1f985d0914b0c8430b88a511972b9c34b48c7854a00fc02082dc9187018c0a648bf805e00b416048bb808601042e848b789860b32459c5fd04c618ea457c5a9107f073441f48ad92320b8c49848a583ce28da450c94f05c62492448c50b0a42098c033487589de21b62eb869090d3079c154485b86920e02427c4290745212627788478bb21a42131c5fd04c6181241fc25f03e520de1a48835840620ce1648abb070120c61018223178e011a417c1e51461208e4118676803f223400f482d911220b2412c8811049206645288188fdf22843f747eb91521faa3eec89d0fb91f6643e87d88fa721e43e947d191321f423e6c8950f991ede44287b68f6b22443da408990ea02223d9c8750f651eb643987ac807b00ac01e403390d600ca3c3c0210f0d01260158048808f023401a8046811321b40444017802e022200ac0150111004e0098088803f231c00f482d9186007a412c8bb003d206646f801e8fdf236c00f47eb91c6007a3eec8d7003d1f6645b801e8fa722cc00f47d191a6007a3e6c8cf003d1ede45f801e8f6b232c00f47b3915e007a3d6c8ad003d01fe03f801e80fb01f400f40438086007a020c041003d00f601e801e806700cc00f478790d2007a040c081003d00fe01f801e80a71e1c029400b8f0e002a38cc7870e311c3e3c3870e80eb1f7403a46d78fba1b5a37ac8190de91b6640c86d88dab206436a46d1906e1b4238ac8370e291c2e41b870a8ddb20dc376479990921eb23a5c8490e951ce642487388e132124384449b908e126a3a4c8470e911c4642387108eab20fc3aa439b907e0e6a3cbc84f105910fe427843e8e5f213c39741c9909e07220b0c84f02c11e5642787d28ef3213c3bc470190b61c023bec85b0fa11cce3ca8732831b1e540c6475d8f2a1df2392c7950e491cd63f587348eb71fac3ec47598fd61f3213dc82504f50976412825c8cf720d433d4757906619ea3aac82f0cf51d4e418867a8b171fbc2c5449b8f6a126a39bc7b7093510fe3d9843e87371e5c1cd47358f320e6a13dc75b04f51cce3ae827a8e631d6413d425d8eae0972397c75304b91c0e3aa825c83931cdc0e447018e6a07220c6c7330319058639781608df31cc40b040758e0601d237ac70100e9014e37c80528de71bcc02946d98dea014a005c6d900151b5e36b800a8dab1b5400546d18da2002a3ddc5790f75283e01b8a0e938b00e44e24c918af23242514c043145103de01b80f6818f009406341eb804e07aa07ac03701e90f4601d83d087a700ec1e943b180520ec21d7c029075d011e0118046818b00940624c178bb22fba5a1c4ed182d2cf60188b3c890f00fc5a143e980860fa2147c099090d036601680d881b700b406d40dd805a037204bc097051d0a4604b8290836f02540db4049807a01220dcc0950371287e0218a1e821300fc084410b807e042a086c03f0219085e0208216821f00fc08741b5812a06d210cc04104310f1601883c483eb00bc0fa41f7805e07da0f9c02f03e532ee0168cba8fe7110c3f9434380620d0a1a2c1750a6601941a24ce1884e144a66fc4270c0533761f385d099b730bc3564cd9884e17f266bc5cd03f233561648cd397ba1ab2668c4270cb617f2667c42708f9203e412880e999b0aa43b1c83f0ec5202e427880a9997189c2fe84430b452a6e54d8682999302d408b46fb8df601d2663c27904ee0b2237bc0530fba1bda662c5490922131a661cb331041330630586969047208c41287e6997f15e44b847838f0601d2366c6cd00151e7e41b879e8f3b21243ce4cbd8c1225d265dc0a902ca037265cc3c70b9132de6178670996b03ac48f4cb394962f1a658c2090b0a16e2657c6510d5532b6305897499570f5c26c4ca98aae1af2616c3c718592996532867e985b11fc20047fd985a1ff2653c42507453296248896e994719c434b8a99103d32861df85a28c6b01d437d86e88c6718cc03286348f47211c3d14c9f8b2e16742be83ae993b018c030863686f306740d08a2c86ef0de4041837698cb19fc5e584ce900331944004c9b8a52149c0334c9980c6019419f4c9385c604046498c97825e32561fa84dc992705ac0da819509b532463408a650b75322618d8964990f00c42d34c7f86920b22416c82d0cf51ef610187bd0b6d2b460208ad0988f00b401884b697d7139425a4bcf83ce20f46034b9b91b602225a8c19d09c12c7600d8af3803a0a9252ec5790af6268237dc8470df520f653782a88fe70e7c21647c589de26423ddc5b715e616523bbc67b179e131a3b5c02d006212e2378c6f1122e) (ReplayFast.packedGroup 6 0x3a7e564878b1d3b2dcc6c88e7d125d208e24e8315122a238445382ab01663a6428f8995104606c474683871d371b943f64823863a0c5474d88230fc21e242b785710702120c24281ab069627b2411c77d09fe2e0428183990276380c2428437104615ba74dc315055207641558499092e380c36a84850e1a15bc06387ed0dca2dca74cc3c109713a5e2b781810aed3a56242843d0cdd3a4e2b784850dde366c4f3858717013a462c386d09d1f02cc70b4e8d836215c2745c3c11d0d3a2605984b89d0f138c2584e85813a03da502c1d714093a0e28f84b49d03147c7024e7f9bde165a73ec4f5108d39ee0338e798886146273bc5d90b492b9e5738c429ceb124c2634e73988630642b74e718122344a737c5d30d2139b61e38e658912131a3a5c5d715ad15162a2834f062a0e043c6878b0f121d8c3bc8a6705560aa418e82f90d5e1ab455a815703b2061c29d864f0c82232447e874b13811516732854498270404276812e90db13d4436474f820213b4609454589f2340c2a2834f062a1ab41c0864f0c821e343c587630ef20c7415582a905f20bdc04f815703b21d3a735c5fd1cd31a8428949c789d2271a733c77d0fc109ce1398e6590ca1b94731c34f1c6b0c541c0427384e61b141a783150d5e0e0429a853b1a3e1e344918a2d0ede363c07082cb129909ce724827296d311ac1474273869e1abc3568ab50a76151446488fd062a391c71a878d0f161d8c3bc8b69055609cc17b4e6199fe146272fc5350a2939762778e049c7b38f42894e5b8d261b0272cc70b018d395e2d48e55907e180a729c83f0b4939460618bc09c9f0f943f74e4d890a15ba725c9a90af6266a724c8650dca391e1a78e45862a2eca721c3131725390609b85029c7f38e428c4e3d8336146271dc2150ba138e60b280a901b138de0b284b89c6b0c545d982f91c671de43c54e318baa2b5a717c6250d4d38b637283849c5718942d44b69863e2da2714c34f1b7d389e0ec8de69c4b089c2ff4e23869e388618d8bb2951f37fc2768a8f1261387e4758013002e00543ec4e1d822615c257ecafd0d5d386e0c180a3027d38660c5853f1381385e50882aa9c2b00543f74e138ef20be2708c68311b109ce05a82729aab35540634e0f90aa38363f485709c171c4407a4e09937a1a5a390c09d092a132a08cc02500461c8408c4e079292247c6ff896c9c0b0f042584e0385520c740ec89e29c03125405184ca9bff13b46c64dfd891e02ec2514aaf94161d4a2a7c54f155d37ee23284c695f7153c5868afa9bf315ec49f4df78c8e24f26fac641127d37ce0d98918874f1bec4e083a71bd628521d3c0bf016e1bbc1d386cc9be31e644e04def8afe15f43664ded8a8236ea6f5c48d091e1b326f4c4e909b5379e37d8c530da20e9c3774de583a2092a6f1c6d103061cac09f4a8f8eda217416586af01c22a3a6f0c0f113cd377e39f821e9bbb1bb40fe8047044136fe18a8dbe9bb712244c44dd9869225626ebca7517812eb65c08bac9bab13ac1ef84dc9ba70234112427784ee087a6e6c683107629cc6e64dd187221e5a6e7c6fb0dde0eb42534dcd8df6314c37783a70da2372e24780bb14290e9e24683a7094134e61658cc71a7203da6e4c0bb09491d3e09f874f046d371e32089989b8b15ec4c14dc389d210226e0c48d0b0e1d526dfc0c117662b341554dbd847e17fa6ddc489099536e618a8db783560e0a6dac4890ea936ce18f8db181860aaa6d7c017002601026d6c5eb086e17ca6d5c5cb1af3169c2d181cb1af11d2e394874b046e0bec04f813e9b531864242866e9b4f079c54546fd83ce1672139c2730df9369623987f29b4719e424f85989b4307640f18b889b3f030453c8b4c9b3b0e942e985a69b37123424789e69b3314d40708a2c9b2f12643684d95920a23444f64d9383ce30226c8cb7310b624bc171895898132b1c564859918120ab26c7c4e71b1b040426d4d8b8b0e362624b87969b0f08040fe89c29b0b0c541554d8388fe15ba6c0c6fb0f3535fe0eb8b609afb0e946bdc5a70b4635e613381f2863b0c740f182a89aef1e8c3cd4d4d8912217c43189bf160e35343aa4d758fd215ba6b9c3b1018a1c3c3d04d71874a35be0eb85a69adb292c3554d6b8dca21926b4c35f0595359e2c086510f2e21743554d658e0e031a6b1c5d30b91358606984ba9abf0eec1d14d5d8c1e1b3a6adc57b0f2d356606386d50e1909760f28317045a09726abc13b13c5355638586f29aa7024404785749aa315e42bd89630cb225926a7c97f0a6e262a47fc8ff002e004c00a87b49a9b1fa42638d3b0add352e1d8800b0f4134ee1cb84590946128405d84391a7535262bc857b12e619644ba4d478af215ec4c68659131d3516555848909fe117c6984d438efa20245a285ea9a831b443954d3f82fa028c0aa813c84bb185412e4d3d8af215fc6994d3b87621e6c3d189e70b0a0f4a69cc71518a534de6798d358f2e2172698c57f0afa15e401d8bc1017634c2699c03b08be34c61e9800b0f5134be1d684a08f5f1b443d74d2d927214dc49b4d2b92de14dc4b64d29930619644c04d2793821c240624d2593821e6420a4d238922132a690c31510d1347e68f853b0a8225f268fc9890a6e265268ec23d0c01346e25b839d09b934662af8561002d345e2368477080d34561a4831b0701)))) (q (q (ReplayFast.packedGroup 6 0x3cfa643cc87112a0cac4344f4b86560aaa465c8cb05553d1e42886969e83079c139cccd0f1a0e02044c88d00b600c4016802b0022003c00680891e8220647a38f5904e612dc3528889117e1f647a988791e9304c40968191036909ce7ac888d1e9222a4006800f00223d0440c808900b6017c13988890a5a3d2c44c8f470022003c006886d0fa61a9445f8f530fb13d2e008800f001a22247a384f50fa63d2c2ec88950af23d32139c4f3111a0034008800f01123d0440c851f0f6a12447a488a90fa63d1c7a7829305361f6413988849eb31a347abc68b1eab00c4015805f080a2da42044f5383662d3c7a8caff0ae13d3e62b88809e9b1224008800f001a1e5c3ab87c714fa2f1c5a78825052621f27a5cc87112a15e4244805b006200ac02f800d0c8e30fc1e3840308fe0a3c234856f010a11b43f2851b137e05345a7829510f93d26006800f00223d0435f88189e8f150435f88a89e83022402d805f0d2614cc2778c469a8b21543f48be881130044007800d1a8a2064044829b110a003c006801105261f6455288510ec63d0469088949e8b37f40f481e101863d0e1d683ab13c50226006800f0022351440c888d11021dac444848900ba017c79f88511096299c577875511523d0444a863b0af215ec44c87dd0bae19642e585fd0bfe172414084710112092c215836f0aba1af27a0c031005e3a8a79fc011001e003455287b7052a2c4c3ec4f3b8c0e185c2d488949e6f2e044254d459e6e1afc454888d0022003c0068f3b1a8a1f6279dc76b11122204244854118ae21e4016802b052a0b9467c885f10c62c1c3f48dbb01c23cd40934d458d7e22a4446876b11123cdc44084890a82315c43c805b005a00ac008800f001a35143da8f391e763cf6093868d02513cee674810f032e145279cc1b5031e3c9c28a4d458a821224435802115de353442f885d137e2c1c3aa87951a8a131a79bc6bf11520044007800d05260a6c3ec854511093cd60d285709e6711cc28c4f3183320dd2797c87d1e5b0a543db4f2b89ca311a794ce9b07053c9e0ca81b49e4b06d409346218c420cb434f4bbb83d22eea791c6290c4e019a601c4cd180616ea790c3cd079e270a19dc33b067a019a78fc34905963c7663b867a9e37051428c4f19873a0fa278bc32b179d3c5618d88369987330c3374f1386563c460f38ccc9e1f02ac15080429e1b15ec32085951e1719c4784cac7103d3c1e2bd8ecf18b106b619781ad070d3c161658eef06a61bea358ccb70d613c0e21a83ae9e033b3c2ca4eff8afe1d524f0c1e113c13bee2bf87968317185c2bc864703163be42db469b904219c20c5c6170d36191c77f86ab08c600ec3568efb031615e430b8ecd0db61ea45de8463071615041e84eff8c2e2c6277ec4e509b13bee323861704ea2b7477cc7fd0ce13bde1908a77855629dc2514ef5832e0422779c4631de3062c4e04eef859609d41664eed816a0aaa775c32b199927ae2c089ea9dd30ef47434ee7802a005c01f4ee589261b32771c3a509613b862a4897e9dbf122c2814edd8182385a76dc0bb0da13b6639287ce9daf185c33b4ed590961df427f475d8eba215a769c13b026e031a62cc1e718b13b463558ba90c8e2682578cb7715e22ea2767ca010ea508860f382209d9b024433a4a9d8c5e2a72765cdd303ce2402764cae312e53b1e01d803709993b1637d8ec38dd2011a760c5810f2d27a64f486ee9d7f0eb430c86fc9cb70d3c71a8d6b0d5d2a3e4118945115a396c1a78ebb0a6a150449b8aa510ae2a643728e23151e246275dc34f1d761aba75ec5b70cf2131a75dc85d15322a926dbcdb713810c9675c83250dde187434a4325864a1a6275cc3231d6f187c34b4eb5960e26fc6dd811317813ace1d28bbe9d4b26fc58387e9178238746dd4e5b9cb622b6411894512861b141a78ea50a6a150449b84e909b20f1c1ef893d0c8e1ab442f886517b21b9457185bd1d5a24ec1018919115a39f2752c34f0d5e2194372838503560e0418b83191d5a24644308c6710be1d0447488b510f63a9433a84851a261b3c3758047044607fc10088ad10da24f2752c8e9116a21ec327864d1d4a2704738893b1d631b3c757c6190ced3ab60d983849d57123c04e8a149d53186c3384ea78b0a07f42dc4ea58c7a1904323893f127a3a7e31285d51ca7394c2ff4e9d8baa2ba2411c8231d331a4c3614da1836636467078c42982713bc58f48238a8a245447088a713661b1418a88231b42267c0f38d210eca2b246338aa30f16089410f885b16e60e1c6c88381008a09d44ac892f034a06c42b68c130cee262430c861b0d9e38626d0c3151d3e0c5415580b3104614d46d0897b168e24bc74e878d0ede3a644df82a903ae12841d28ea38bb2169a74cc489131213b46ff84db12b23a4e0708b969b433a6428f8d1f09ca2c7a411c3151046267c0f38d210eca1d7c5648a0115462b2c3c58225043e216c5b983871b220e0402281f912b224bc0d2834718260b744c480e11b76132c4bd8679092213cc2cc8995074a367628f84b090470c5474f83150552075c411897b1b3a26b43128e769b3b36cc18a82ab055236840ec81d701760c746ce87891d39367648a88e1114e3a4c5c087e50b0226fc4d38d9d0941368618a891511c2229c6d084850ade3a6c74e4ea18366031a411c3151046) (q (ReplayFast.packedGroup 6 0x3e0e2898f8188f617f27bfc65f0ab61af27bec1b30182045a7bdc63f1ef30cac6514f7795321e2a7bac68710823dce63386709ee309d41c04f6f837a0aa27b6c48f0f2d3dae0758dba952f2a5c3c54f6383661f4a7acc48b09453d5e19383809e570ca40d888ac9e4b139c25b4ef785160df26f5c35510ca36e63728db186560e025fdc35301e60b2a5b2c3291b612cce1a48b649553190435641918322043a549c5790fa129d629b8bc69153030453a8b4e913b2144589469f8c2e1a7a44ac2170ba1221604f813c90f30d8c07382ca90d71a0c5e584cc8f031b643c042cf85962a4c1554089871a104a02fcc770599017652283d2805f122c017405b81e6132a018c9dd059900be0608ef6805b1a04015cb8110710086101801195521a02007c63f0b022a42006c0211eae2104633883b15920044007800d00be209414987d905362214018802f1a4237aa010c011001e003402f882505261f6414d888500422ccc45440218022003c00680890fde3d5c41d8ac900be209414d888505261f645b0831500ba016c19f863d005a211437288430fd23cac4358031004200bc5fd887900561af429a86a11d1a15bc2b885a91ed606ac44a889d03d21914738402b801a0044007805f104a0b3c0154bfb97662b3c5c9c347111314d435e476b869a36e2016cf5710762b240068011001e017c412829b110a0a4c3ec876b111236cc795805d00b60cfc5c98f57108a1b944208c6710762b240068011001e017c412829b110a0a4c3ec886b004238d418e867706960d34738402b801a0044007805f104a016c016802b06e60b5c792415d870a05741c0488d88722efa43ec1810706056c5e0418182be2f0202fc88d0022003c0068f571072277443e82cb01c20b2402f886b004206040ff8bfb1ce203cc073801f10f23cbe27584da97f721f4008800f001a3d5c42286e503620e0c18c83291e5d21ce721838083033d5c42187e9111a15dc2b7818103623d5c41c89dd1082319c439886b0062008401786750cee331c2338607138216a436786191129223643e8f57108a1b947b6838090fb003c006801106aa22a402f834706921edc14a87d906a60d4435e863d1eae2104633883b15922b1c41c8031005e22344448bfb090621f46f5c8950b52311e303867097f70d54454805f068e1af431e88991ead21f6439886b13821bec43e489998d22102446c35511523cac02f83470d7a0044007800d1eae20e46238f59112a22345c08f6309c6007a446c011001e00342bd85790fba196444c487d90fa21cc4358021111a37bc30d861917021bbc6f580c3117f0784156488d90fa21ac0108def1702165c0f08dea80bf017c454853517f63d5a02fc011001e0034018802f111a181c2d488950c12017c3ee42b38606092a02fcf6b06260b0c008800f001a016c016802b00be1ad479385ff0bfa0c0c239842b110a0a942ae855706920acc08788bf024e21e27b5cf2b0022017c35386b50bfa11cc285842a911b3d5c42187e90a6a3a34008800f001a3d5c4208c671072277479d805b1e4e21143728acb10761e545648a730a6a21f4439886b00423dac33b84831eda0e041c383490f6e0a54446835303661f643da89c118a60aac15487290e12031c0ee813d09161b44280838d0941223600680510a6a0b0c795887d10e621ac016802b004215742ab888d021e3d8c5e384cb098e21e407981291382314c27887090f3a222425184a1018a0e2c15486d103be0ec27b6c011001e003418b83271e5d3dae7ab884118ce20e44ee8f3b10861fa429a856f1eae210c3f4853510d600847388f69835615c279dccc70ce13cae0068011001e206479587b7052a1f647ab883b15323cec4e44f2b9e56214455c8f569e573cec755c31b0d2d21f6008800f001a02243f7868710762b2443e882505261f6414d8885062a3bb41558879017620b42788c4695370c8454d487d8022003c006887d01e2038c00f88791d5620b42738c469d570044007800d01121fbc755887c999302ec155487d99922224008800f001a02243f78f57107227741658dcb10fa0a541a4888499930044007800d01121fbc7ab883913ba0b2c4218abf159600c40168c4709723cac40c851f0f6a0d2424c87b7052a1f647b48537003e139c3e981b319913da6008800f001a2b3c265887909ce007a795cf571e5620ea7acc031005a12e47ab883b15320044007800d005e16a430386a11eb13cee018802f1e752cce18a8b32900707a44014f67904a0d3c14d87b69ecb091c2ff4f63806200b4008800f001a124424487b5105a3d8628f84b89ebf0d541644f5d94e61e5c2c784a09eb31a5440c4f578022003c00680890d061fba7aac1e717613cfe0d0819b06212cce1a78011001e003404487ef14731a0c42286e5070122fe008800f001a02243f781b3115b0e0c440cb330f190226456887d052622047ac88bf052a22141a4831301120e0441b878d11321dbc16580e114713cae54c8f3e915b0224456887909da3d5c02d802d005604c409680ff0369321e2be857f13cd22b604484e91eaa02247958889018200340078011190e206435f82a70bb2175c44a87d103ce0ab445687650f6e2a8c14d821f040622027adca75094d3d3e101821e990f0044007800d190e17642eb88951e9b1f4478bc6171e2d321e643876310a2) (ReplayFast.packedGroup 6 0x119c6fd454f9596299c2a7500d90be21744df8a992017318c25050098182401e5898ae51eb12d2628a82951691401628a8513085202c45a482a10f65116e22d84670cdd400e1aa89fea00310a42894b23964623ba7ffc0c111cd3ff63048bb08dcf147c3734a6594ca16da7fdc3a507822efc47b4ff995123d627fbc6110b2d2ef630b8bbc8eeb182c3ba4fe38a6a14dc7f14ff59eee0e0a7f9c1b315a93fc60a585189fdf124469a8f8a9fdb074c10b4feb8c7a1964338860b12151cce0fd8f5e86c30d8432781ff0e653fa64e0832d0d9d32e665c84c69fcf0e942d14fe5826204bc053810e98c70e945988694942f285c6314fe38a2623fa7f0c0d509693f7e2038f1908113f7631383b90bfa11e41d14fdb8636251a7ecc6090bd13f5e1a4885b1fab38cc17b4fd38492180a40dc6db10353f4615082a310493af65198acb1d793f3e17280489f9b1d6c4314fcb929e062c4a84d9789ca12c20bac45302ea019a230c4971b2d06163ca84ff1dbe1abc2308185013e09e44e08def0f2d3f261ec85cc9f8f23bc00a8013002e20927e2c96918fe255a2cec029004e16724e6c35f139a0b2431e8b2e9e673ccc28a4aff81863a3457f8bc09f87239c00a801700261f4a7e0c4851f5d3e860b880d89e8b18fc49f4f239c6a2572787ce8905920b2c10180eb124d3b9e49e8931106e24ca744c9fd130139d61c58e74898b0e94744868710862afc0d98117098a2b3a73dc3a51d0d0cee30386a706260e1a006c00d067536be0068ee6953b003454e4d09801a3c8a683c00d1e1d33be0068dae80ff003403f4c9b801a33ba448c00d112101f6006807c807f003401f4081801a0202020c00d00812a4e0068d068087003402148bb801a22ea508c00d193527d600689f493ef00344fb4067801a019a4f7c00d13dd274e00689d293e700344f946d38a321b4c28d48c782ea05a418846fd9e8a2f020b9c00d1a121f3402188c70dfa13bc3f781730c0e00f433f883b158e2a4c201844d1f81231e37e86890dfa1fbc68487cd1cf614d47d046fd801a34243e688c702e6181c021803d0f6612d425883a508a21bf44e987dd1f82101c50887ef1e5b298c5bb4a11801a341c00f807d007e00f435f868b036a1fac0978fb30a821ac479680d88dfb05cc46384b11a120e9425a87cd0c0e034c06b87d30fb21bf43fd8a010dca210433f8a110fdd3f060068081051d34264638d091cba1fba684c00d010205cc312862f085a1ecc54e88c7007e010c7e08a3f078212e40b285191a113f0600688c702e618bc0408625085a1f7401f804309c2144c00f87b509220034021803d01020f0414784030cfe175441d8ec10fa139ee006803f0086138400f88c702e6181c04087b31cf612443da85150a26111c21689d302ca12e425a8a6315253efe2a486aa9cf739ec3ee8fbd8af600b27b1c4f101b139ee46381730c0e21e43ec8e7b09620e94341883b158e1bf273dc17310f21f6446386070cfe20ec5638ac9152612e405986fe952700340208043074a0fe42ca85cd1525231e3508173801a00fc0218173147e007a0b9c00d1cf61fbc463867f10861fa40408527051e147c3da803f008600f429b8571034a05cc7b18fb989e204a273dcfb91cf6007a7dcc00d1f7d39ee00688c70a5201f429381b501020a3c28f87b5007e010c01e853702e613bc09487d3036615c43f686e514233ab47dc86bf0fd5231e35388c70d7e00343f587b309de12d4258817105760ef403387d9066e15143db48c7801a1fbc353867f10762b1c50884b9074a01fc1598081118e398430187dd16ee0f043e64e61888610aa159c261056528465088fc2918f003403e86a71f7a1ecc7e086bf0d721fbc33f883b15923f0c25c84b51cf6231c19d833d0886398273dc00d066e0c1419c8e7a918f003446384f105d93f0e18980b305760aac3ec4fc1801a01f404086c50ad63efe2728d069f7b145450c8fbb82ce05327dcc3551ecd3ede54187ee82e705cc29684af095610027dac25f04953ece0068fb29de3116c7784e7f8cb2174243cc00d10f21fbc31287cd0c56181c14a82930f6e209473f87eb06be1a0441c8a670d5a3ece31e864711761f4273fc00d0526209414a87b700fa01fc04080330f5a1e1c1ba83490d0220ec41c8ac713ba2b2c1648f750c7a343445d86bd08561f4429a85570af219242da801f0b2a131c1c78c5490f31afc3f58293104a21e415b82e50fa60034350868d1a0e12d400f882d18af15042448c5690f300343f58293104a0d5431687b313a60cf431287cd0c0e00cc3d6878703ea02cc06887d303663ab43c6878f0f121fd438f876f18ce299c08b811d1e7621e41648ab501c6270410d8e7e9f6315441ac86b29f5f15042b749e1875a0eac4f04fad949a0f3420b87349f53368c7d44fab899a118c2654fa99b0e087a13bc20104ee16e26d1c1e503b6278a592c0eb022d2b9e59284a4946f2b9c51b4a7f94fe368c3cb4f658cba3d927d3c63d16413e962488537098d3e8e19582a88f071e0c1b24fa189e22b3c3e94f9f81d23e7a0c6c139069a06327cfc54b1b753e760f2821e9f37122c62f4f99862a2f3a7cbc32f0d313e560608f589f1f12447c74f938ca21ab27c8c47f08053e3e2a484ca9f1b0d5c1ac89ec9f1715243574f89892214dc2654f8789121e5a7c2c4890999))) (q (q (ReplayFast.packedGroup 6 0x2b242c682f1103623cc16f88ef06920b2447788450dca210463388ab011621c442d81ff06260c5c18c8b6b0d4e344c61142df81be239c03c807700f60b7c6908e1e90372fe4177890f10561b1c33f88450dca21045518c670b1a0bc406f88ab0116015c02c8a4311d60cd435386070c6e19dc33885dd08ba12145b58b6d10361bec10186e916ff011c1114b6d8d8e2114372884115461a4c045887106a207fc1c0815d1f3a1e063c0833294870b0c15382e887970f2c2db49d99ce219da444c4f109691e4e06a84b88de3038452f45c186563c4c7a3433b97963e2206fc0df14022104415891706761afc5f6433b81be2804429807900ee01ec48986170676272c70f44c5911215c219dc1b3052a0a4c47988ef06360d247fa869684370fa420040df81be241c10d89131566079c4758293052a23bc78a88f2843720ac48b8b7f0b82037c483867f108a1b944218abf1082282c2c682f10af206cc19d8a310b2a0e9426285bb097202cc10d811c898b131473d88fa8b8319fc2e0863d108a1b942c682f11eea171630386a706262dca2e0c0df120e19f42c685790132024c2e086f10b2a0e942e246f181be19f42c680990126181c304890b0bfa0d0c2e2c5db0805170647b80df120e19fc41c8acb1082282c41589170b1a0bc42bc807900ee01ec02c83c70b6e18fc48585c107ae170c70f85c50c0e17fc2fe842b0aae40722e2c0df180e241a2e1c3d7170d170647d8489078e01e403b807b11f60fa426383a11fc5037e4ec88eb0de2243c06f868110762b1c2e085c30de2243c06f8681107227745cf83df0b8a23ec7718b6d11dd170e2e8807905263fb22e0c5c30b82290a06fc6f1121e037c41589170222163404c80930f261964485868110762b1c371902b16ed1bc606f882b122e2e1432c86f0970b276447585d70b920f645c349d993b2243c5f988fb01be23dc0f38b84a0471fec3a3821e970b12246cf49d981be23dc0f3868110762b245f247938132024c02c85c915ae0f6427b83c508111bc62c68099012601645f985d711f61e4c811840881bf1634378807900ee01ec81a890f2052242c4ec8ee30426037c70f8a6318b1037e2c68b850766037a4ecd035121e2e7c4ec50299056245c32c858d0de2044403c80552052006c00e83b307b212e42e880d90526085a814d035121e2e7c43789d991de40a44ec82cca06b1634378882b122e0264049807900ae01642eb84ef0812101c35f83b30c7640d432c85ff0b96379468384b4a06b20ac48b85d709de1afc4898099012610241d2890b0af62ef206fc4b101be12e280ed01d0a2940ce2bf81bd0b2d206e455808b0caf206c32b503180f201dc03d82930536387c69088f2a05f0d1c1b58e4511e52e7e0fc8b9f11de3b8e817890f0d0220ec5638ee3148720ac48b80990126290a817c5d70b9a3b8e1ec886e973f20ac48b81f90b1a1bc403c807700f601648178ee30ee631dc3ac88450d02243c5f985d711f6172c2e68f890cb20f1c1ec88ff1a2210b45cf502f9056245c0fc80eb11f60f7c5f985d1121e18f432c868112162104816c6091ee5290e2e8865912161b8c5218f2ca0570e942044ee39056245c0fc8eef05963b8c1a388f72056243c81686811076210441c8a7318ce2b2c81788fb07be174431e86591802242a817c1bd1156022c43884891b763eac2a181e5074d40ae47b882b122e2fcc2eb88fb0b9617342448659078e242c266857b1fd71e5c3e34ee39056245c16583471fd6243c3408839159640ac340883b158e1634378890b0dc63b8c7964feb9056245c04c809309de175c20485cb0d7e0e9432c89131216185c2bd85951e123faa816c82b122e1a0441c8acb1ffa242c815c6590d7a174429a83c707be344447d4ffd8af63ff2814c0e101d6295447d502780360362812cbdb0d65408e203839d078940861ac8adaa03f096c1c35005887615da66dc6eb008d2d0e5a1807900ee015403d829b053e0a4c4798e1f01b20d3c6df8beb11ed2c8e2bc85b8951714ec355482b90561aa414d8293151e23ca415c8ef15163104483882b121e1a0441c8a671645327e30d86ee98830d542bc8203100216e2415ca8b11de0d54415878914ce1acc2a08bf311f520ae545858d10560bc4477835507020c4c353860719b52a2e3238907105623bc545885f15721a0448788650dca21846338b070fea163417883551156022c438864d0c9e21cc756815d070a0e0433b88e7035612142b68e710df6095c1938bf309ea1e6c64f88eb188223ea545c58d10560bc4477807900ee01ec80d88ff151615ec588890b0a6a4012545c647120e18f454580791fda390e2eb85ca9517243c477882b0b1a0bc403c807700f6407c70f81e71eaa390c545501f80ee01e403d901b204223fa415c9130c2e23bc1aa882b1216397e3208cda905701dc03c807b11de244c80f88ff20460d542c686f119b618f441585ff0852407458c8e5f1621336e66d8670a047163402b80590c75307660e890ea0432c4429a8b48a03f2c6480d501d80ee015480e80190492053280ec07900ae1ecc0a5824aa03714ec58848d78776235a80cc66b0bfd405e3578189099540562448c5e9bd737ac58840a7812a024c02a8131025e029c06e501385c61a42620c489012a024c1728c41025d404630f8670a01f03a42a884ca9bf7) (ReplayFast.packedGroup 6 0x37c48185d91786243a02ac0df120601642ec890f0baa241c15a86811082319c4ea883b012a024c02b805505b2040427588f7025202cc06e8af900320e944fb40c981be240c02c85d901331aa436240598132117448780c9173e239c02c89170d1e2d0c47d405988ba243c02c8bae8d1f037c481805912261174487807b00f201dc15a8e1f174623dc04c8b9f11ce1afc48b85c38a823d4a22ec45d013201ec03c8077056a387c341883b15922d845ff445d81be240c0eb85a701320ed443740998b86243c04c8683107629cc34e88f70d1e13ac47d8eb3056a170c48780990d061a7447b868f09d623ec55c80df1206168c303845c8d3b01ec03c8077056a387c2e1890f0d0620ec56480591226037c48183c10dce1a742d3468f856a170c473807b00f201dc70f890f0d0620ec56480df120603045f281d70b4e0e9457c40998b86037c4818a510132024c20483a5014f01ec03c8077056a387c48788f70d0620ec1748af9014e3ffa2e1c8ef01be240c04c80930b86075c2d2868f1216216447384f5080e0f1c5b8890713aa1ff460a4b7181be240c47785c303ae16943478059122601ec03c86bf0cd227ee7f685ca8e4b045c39287c290b3037c48188ef00b2244c5d188f713f6216447d49fb8222037c48182b511570b9c60b45c380b2244c2e1807b00f201dc15a8e1f01be240c5d188f7012a024c3b1876f055a2f9405988e709ea04a407086bf18f60b2a2e1c0df120601ec03c8077056a387c5d188f70fca22ac47380c10366170c6cf85710e3a122429a811711f603846f448ab81be240c5d188f700b2244c04c809309ea102420383a5078e22ac4838bf311f61afc2448bbf13f6245a455c203043e1afc39e891713ba3d7a02cc07b00f201dc15a8e1f01be240c02c832b0c0e16940eb8aec90e30e942d545c3959201ec03c8077056a2f9470f421b81be240c04c809300f60f0416c84f104350b6625e82d901be3a2c48142b581be240c14988ef056a243c43882d916e2244c2e185d50d0e241c420884518ce1b944ea8bc48b8721c447d809901262e1c2e1840290e3037c4818b7112262f2443888f707821b9c45585a690e32dc44898bc9056a243c06f89030132024c244868310722b2c5c385a308060f1c26386a110e12e1e06f8b8712052f2615a890f052623bc06f89030baa1a1c483883b1082080c5398c671546087c4ea81d71ff616a25e2c6a706260cd442d88f296e30a4c47782b5121e1a0c42286e51a2a309215ac29311de037c48180c91746176447b8bc911f6122415a8e7d11ce2f2c4898871178a2dc215ac8fb05ca239c06f89030bb22f2c48980590c0e0ad42d24bcb81be240c5d188f711de216662b88589793037c48185d90132024c2748409170f0ed45c349d58c0e1a3c4ea867096e3037c48180590c0e3f9c5df4b4983562dc2502ca73177d22ae15e84b890e301e403b807b0a6a14dc5a488fe8d1f037c48186070c4a1a3a3d9c01901b11a7650284b88d1f0164489445d907629cc41080df120601644898bbf074a1174312890b01be240c338863d0c7e241c26ac5d51b551176338863d01be240c2d185a90baa20fc48385ff13a9048e4288ea510a9016602c8c1c81170c84465405988ba23dc03c807700f6016405582a3015e0a644798e1f06421a74428876301162d1c473408b812a024c79e405980b20a54479869510ae1b941498d1511dd016602c88e708ba23dc03d807900ee323470f405980f601e403b8e1f139221444df876308ba015406e8bd300f601e403b8e1f11ee0164349853301be240c04a8093173e135419589c913e22d9415482ab03b202ec045812909da1a3c47d8eb30b4d022e42a87e911de22ac045807710e2048c087884d06a20d4c1a488f305421ecc1c486cd13ce270437784810ade01e403b807b0a6a14e426c88ff0742144a26ac05501ba0254049807709a92e7e06f8903171f0b8c73e44d5814e13540934b8596a61f1a5bcc53709fd2db65fa884a96970c8434b4a4384ae087a22ec45d183922de45b8bc680bf017c403482b8e82088a22ec0df1746240a178cc35104d0b7e5a5881e81bf0b7c064845d01be0aec17886070d4e185c48942f185e2117414a88f311de20ac48b82df0d7e244c475c31b1d561b8e7bb885a8da70e8468640df81be239c16f845d05ca0a641788095012601dc093813109ab13b4087445d9056245c16f86bf1226185c03d807900ee170470f42f180f201dc03d82931c3e40c43b1885105be20ac48b86bf1396244a16fc2f111de0b7c487867f10722b2c41d8ac701be239c04a809300f201dc03d845d024e04c407081010dc623ec7c488ff10de2e3c21486d288bb243c03d807900ee117470f82f111de19fc41d8ac901660a6c5e482aa88bb2de4178c2f1069223cc61e882b122e0bc41a488f3121e0b0c16f867f10822a8c41d8ac9158e037c4738095012601dc0f38c59043e0ab448581f9040602cc4838127026219642e882a309aa043a178c90f05be19fc41c89dd10762b2406f88e7012a024c03c807700f60bc470f81e70596313c15642f18d8e243c33f88450dca0e041898b6b05be20e44ee884118ce20ec539858d05e2037c47388ab0116015c0fa86a70166035430388f70cee19c422e84a31782123c69c481b866a1a9a16fc90f0d8e19fc41c89dd1076)) (q (ReplayFast.packedGroup 6 0xa6402150b790121c6a85ac299052e4232859c78506c942c606a8f24a15f313c1c24d57826e355a856c287042d42ae1a18402a1530a7c853c29d02e542962ea8ea49e1731643048f0aa1473ddc71a50a1842633762b0855f0d6a01dc14f8215053a42342e84213853e084c35e908b053a4234270421386e20dcc35b821319ba01dc040909305b70b6c2e8509f86422d2c84ec75d05f1426e1948386a1331d8c38150978642330269dc4e31a7542561b88373002d422625b88db01b141de83b85612111424e00b83e11a3142466df8926a05f198c817508f86e603f416e508d87ca010a845c10720c1422683b855f0025421e1958382a10b245c2e65083981220ea840c3e50ba141fe20584fea0fb004c00b87eaa0f711ec0d0828b002941e65b78224a0ef041427050758cba196c5c345c78ac2041c2e384e0a0e702fc73850718852092a837c60b194533761f283e70026010a109c213002a198c66e506d802e004c00a801ea0d7182c7b95069863239c2833c8811d59419618d8a971c41418e32f86bca0c3198c3328b869a3334642704127824e058c0da505f86d61af282ec299052e1faa435c48910d5416e5f58d9702e2114403350598a2a144c0a2842100cd2d4e1aa85b116a5415e3b787550b06315282ac2e300912d4e3568b5310b9414e5b58e70a0a3189c2e98d630b9637940e88604a09f0124200504d848a0052825c3151b4d4126340883b15922d82823c581005901e62ea8078a08b1a9c821c33920830cdc033503f881a27b25c8c355129518462bd8b910c22288281ec25b070140ee27884b1077a12d4297817507661f64069893302a2053467f80850a261fcc4e9823f0d4e17fc18988f3128a196449e829d106e24c281cc30d1d6505d6065888880ab01540ba4fcf80aa3f3a006c05500192a7602a8a9c9a130154684401580aa0052009c0550025005e02a80169a33015468c4c9380aa324a508c055142127d602a89f494530154514404980aa012250fc055143d019e02a806693df01544f749d380aa274a4f9c05513e540de244802ca06b080c4ef503183d228c412d82a8a05f0f742e7502b80aa015c0098017002a010c2e7502980aa148428e8066a04b035480ec16f096904d6379813518a53fde2bd8ff69c2b015400b8e14973701542ad855d17353ffe4f886ce9ff709a413382c09fc701542eb840307fe13d40244fdd80aa274c2ff4fd989b2138427581089f6b015403389f5083a144a7a8c05506720cdc180806713ea108428b4f4788ea3d1628d8a5f0a263cf60b48bae9e43080c2bc81e720461662786c5cd0b920a2410b4eb19222237445182031d620a544b44eb18af22dac1c0815d05920c5c3b88c67141616ec2dc84650c9639c475889c09e07191c8128adc9deb0d54359424b8c0617f4142824a9de7015400a8013002e1eda778c34918a93b8e38487129d670a0c1254ea580aa0f0470285a30b4e236c229826700cd39ee3238b7a9bcb11c41d0842a9b5f0a8c15087d89b57199435e4baf832e2eba6d1c60b127d36560d08d3c9b0f17542e54d3d8332145269dc3db09b12c3e2448b0e805715ec0154d39890619ba699c2330f5d344e1b983711c3d22161968380830f141c27f8187110934362fd851a81f303e403e4cfb828e0a7403e4c1f983e1a52677ca8f12652db65b6869498f7157470f4c578912122c49b85571271313e0d58e70989708542e54c3d9716214c63386110ce130963288c40983b340c4994bff888a10b25fcc5370add2fd62bc861717e712245f6cf370d292f964b08f1712c52f4e0f38960979724cc18d8ee6979306741ba4bc58a36144c0b4814c978701842994bbb8c2e25825d7c0ad02992eae498891912662e8e1a48e20973f2c4c49d4b8780aa004c6d7490b921625ca5b8c5790b29242e485893c96873d1449e44698882146c2898169089614ca220c46908820a3a59cc3430a36144c0b4844f0a652abe5578c14962b06cc7a88b4c95f312243bb867b079e0f3463b8c5495a303ac06081b313fe2df408b4a519542348250bc055002a005c009881893c3101420384490789275678b897e922f0a2402b4913820e136a487cc8d1241015e02a80569217323449349078cf234ea481c6091e1923ee2ee8cfa91ef18545dd452f80aa0594033452b8a56018c29748f38d522a3a477c0271b45239e01389e090df00ec79048598072361a20cc4191fb91b9e44b8d948d3b15ec7ec468f872634ca22ec3991a790b662c08baa856b024477842b380763bca10dc38d1e0507361408de481bf075415940c9839a3ed2053c0ad1de902561d283fe80f7015400a8013002e1f4203ccb3900ef01540098017002a22ea02cc05515a1015e00a8cee80ab037c48180590bb2175448789070d0221046338aa313aa01544778203043e075c2d483a507820fe405340558192245c06f890300b2176448785d5120e01ec03c8077056a387c340884118ce275442286e500aa239c5b9902f06260cac18a891311e62c54353405581be240c02c85d9121e175448382b50d02210463389d500ae015447b83c10436024e2d4801d03e5015606f890300b2176448785d5120e0ad4340884118ce275402a83f91895015602a88fb0912037c48180590bb2243c3408839159620ec539809501260b64059812901c2285c26642d991f6) (ReplayFast.packedGroup 6 0x45b64ad90e918bd44de71a8940a263113c73b84d9226e27d42928b752262438c1a381b506ea021c141827d0fe609ac28d8313001a04cc5d78ee7025243348b4c2f922ab1de48634b7586e22dd28a7cc5f20ce247a89bce770d8d44c68719103226e146a23ec6b708f92dd68ab91548ebb11ec00b437786ee058c3ae850b2262453a3aec16316ea147c3ae86c2a2cb0a748b24cdf847e337c00a5165853e01f23aec16306ee2dd41d983f707da0e94814851f22ca459c2eb86b72052147c1a38dbd22d201f414c85ff044e1d748b5c96912862f9618a915c8ebb2f2c5f2832118861d7417b5169a0f60dd28b3c51f0d8d45961b983710d8e175c8b3865f220a45928b3cccf1b7a459650b801300f61f348b1c579177945865528960a2bf1dbc55c8681134627f44aa4c7580263bcc63a8e149f6f147c360437782c60ddc7db851f0d853ede35c8fb6a2bb25a44ab88371349456e2e890d49f6f058c7db915980360e7c5af4fb7a1c6058c7db915506ea455e14e829f0101230e88888c2a2ab438c3f9801316bd438e04281990fe6146a7dbc16306ee148404380830fe629b428d4e79977a26ba1bbc16306860fb459e801b07f20c0428d86b903420dec0d080870ad60ddc16b84dc99fb25c480a899a99c31fe45008a7d108219fc4bb8bbf1309240e481899696eb0d0c59e801b16bf0c0428d4a69a1aa29a2535c979130e40544d74a698d2a214442587f514ce33f42ca90e291872b1c54c869516e90c060b481990299058e5af830120f633840b1834722b229ac0d091490bb20ed47db430199c2230c353833706720c0473c8066918745644618d9519c229ac8ab914902c60d1c1d987cd01021fac40c8a690bae4552534c7eb010214d453451598d7229aa8abd07b16bd29ae6ca8ce116be058c8008a0320b209048ab8a6b0bfd45560c5807a94d71fac03f8081068e18f48aa8a6b1c29455e5af8ce120b2090435b85fea2ab175c3354ce19b2a2d7c83d837b1b2a2d7c0b186b920f61454670814d00c23acc2ff86b706f5453e0d0914ea2a7004c70a8017105a155c8a84ce199c2004a8a8d015003d453e35c837a94d329a470a50ff8a2a440c87f5131851617f25afd13116bd3ede3f585351f6d453614d837c97b72f6c7c9514ba21a18fc3058ef89f6f3edc3575149802611cc7f85147940644bc289509792ce26a44d79097128145164d58957190226928a1c4e109b213b4053513f8cd201da6facdf5128944ce32389629d133a244a55107972a2efa5afd10722660ddc1bd80870fe644fc353851902ce2d7a8a0c2f912cd44fe89986c28233046443b513d8c162592899c6b9226544ee874895d178e2472883c0850fe6441a89cca8f12d544de3f99135810e0dd2899c1630a2a144c058912ea2630c2c860512f8fe60e7c040512d97a624ca895c5552253005c0098a92a23b4474681512792ca25847968966a24b1ae4362511f8a32052c5498c9aa21b080c4f548c391860d0c185851891870d0c883911f06f60d0c88389cf221a005c00988c30789448e547895aa2433eec353511f81060d0c28c911f0a261ae41fc808707da15ac26e8baf02ce1a9a881c0a92205447e1a185130d721b0a88dc5951e02280488d90e8a1a725dc4d789850912434a5bac99d16ea26aa88ccce70d2d33f667e89b282c70a840b150f7865624ea0b1d0f71b2a058c00a506f928e254c18d906e82c741ec0b1808307f2006488c511d9ad6388a88dc8531d55446625a91032181444667391111339445e34b8961064224ea88ac36d06de00520b1c2a102c5444e29a90d51a7a443c357885f0fea165467391118c1226aa887c9971332253c7c98bdb190134f64d989a7135a256467e82030fe228cc4f54ce592ea25244b88c2512e5058e87b83fb07f20e9467285d50bb2058c3f9907b002a068483d8d3d0029442635786ad0c8e4372866c96712b63b7448e507b85160a0c2ff4163868e4424289853520f617f414b829d0a3204cc0b381630d4e433488786af10be2ae434088f312cd443e4d389b1206a2562866c1a1068e155c1748fe521da2f2c86690c721d21de45694ce5803a0f141a1910700c63392886c6b90a2d442e756891aa2133394883c1a10332145a672c01919c944161b98371002944068808a8f12d625840c58962a20705940a65101951e25a287fc3f9096943f64ce8b77135543ee0e985d0a1ef0a84043808521ed43e64b18e35127941be31f906e95cf2b9c33f50f7853a0dd287ac12d025e05ac06e50f38b0216e2878c963127a391449350cda1a619fc41d8797219a43be4ba858112e543b64d789ab12ae2694875c63f0043160401050e992ba12244ad50e787f20fb426c48fba1aa166447d90e583ce24fa871c6ad133219444cb50e1933a26944ab8f211285437e2a0897ea1bb15044c050db812e09aa86cc9a7130226844938ba721af35ac75649039206268286aca5d133216044cb50d393521dd44bb50d18a822612867cc8d1249433662f87751351432e4bf8b771305432675686e50ff5431e3b6883b0cfe255449589ff130943164e282c8a187062c3e6435d88a617f2087c197015a043a1adc35b06ba270283ec01520f92abe2c08aae916f1f1c3b688b6a1833ccc3f985189d1f3a3c25c50bf977e1284245897ca17b196435e50bb8abe15847e350b9852e))))) (q (q (q (ReplayFast.packedGroup 6 0x3d6c5df87b90f862b2c3b486e505520aac1c38e350ed6076405980bb034a0d2c43786dd025147668e78a050ed9475628f916d0cfe20ec41c8a7313ba47548d7901512e6475e4a490ff2069475614e829f105a2efc00f51d3a39e25228e8c64718b5473e1018c7ea39b1a6418d8b131265472e18d832b1265472634c86950c16322206fc0df0d89471e4c18bbf12e9470e35791c314d1471602b8b8705b9470e3288ccea37b182c33851b592ca151449f51ab815a00fa6eccdd912d5434686889b09bb7376c4bd5169a3561aaa89bcc5b226d455606984b49f07109c7c14f81884e3e0289dcef31a0641f2866d1c112cd037e36386a701be46d40b6826182ce29b20b6c5150a32156c3f940df86d21b1c353831302c62744866855d0aae1ad41f691970bfa17fc8d18443044e098406f800d00ce01fc0b8816d053e02bc1fc83fb078204a4773913b237a455417b50cd93a20da436386a70626058c28a90bd0a26059c2218baf00ce00348d3847d031e459409983f907f60f048738cbb1dce04a48669169237b43fc8de91c1934646fe41b8954a37b1a0c76e884512361b9442d51bb93022f1c49351b996e6247a11bc2fb05f209c411b51b7988625728dac55d010a1fcc28951b38026050c8d38066a363295c43d51af92ba46864a583491d11454e2ad9152a277433449950ff86922522687c0771a1e22ea1b4c6c50d8e1aec1b48e3d010a1fcc1f681632346176a864c0f110dd413689d894686d3176c1b486c70d76058c668904d21fe0fe41f691a1234615aa1b4c6c50d8e1aec864855b0fe614648c9836907f23a0a1b4c369078946b62fe82850c0546ae323896319e62542861c013142e01ec00a90c320f930a65cd8a6394c630a268ec6611a3930a60098a1700f6005461487cc8153144c21384b521fe02a48d4c0830cd5469e330823d847a17fa8d2c14700f92d2e30b8b4aa34742f4668855d0d6a39fc2ff828100ed468666884d914aa15645c390750bfe174411e81cca09b334459e83c5068601943018e3d209a092a8cfc595222f26f45a550fda22219fc41d8ac7153243f42ca9116a33b1af48cd851287ef0e9467e419b87ee43040cd84b4a33711d43f9519986aa251a8cbd04d0bfd465611f8602a327144c0cd85189b7b0d244aa40a98a2a43fc29780a91b7a01f28c8c3492069463e4c18a6915b5462e1af8948a30b4304741819b8336440a8a2c3cd098d444e14f829d152506460988299032204b2876c4c10f2d432628983f70685337e1a78960999f0d3c4b14a69869e25923aec1e712851aee28f8b3c88fb004c0a643f78a2643fc1bbc0850fe50da60318a6c86cf458434c8b8b1911058e1b383b502c509f632386411341058e1bb83670eba438c1cf847d02c6113c1d285d70d760da41a3829b04fa34f488890d514d2230c3ff914484fb0a6c19b837d230a09f21b4c34713ea019c0a2851b0536444a1b3c47d06d20d9c0b1844f08fa0ddc1d283ed078a1484257851f20520fec1fb85d7229e0d1c1b6836f199e06d466f807b00262e1c50b87cd1f72185c2bc859521923f0a1b3c47d06ce0da62d08e7686cf058c227847d07f20ddc1d283ed078a147c81485d7052a43b486a9111068e230c42e918b06ce0da48848a691365462e53490e084fb0a0c13e826a8d77462c8c4447d86ee1aec23e875d873e180c83d89bb061a146c0d0875c88fb0fdc35d839d073e0ddc87186c506da005c2ad847c99fb338467e897116ee25d267ecce1219633f480a8b771351463640f8670a3170db42ad8016a3130c2c28d51878482180a871c1a121c53ede15182a1152537166e2897e8d77058c8c38fb70d750da61b484d90aaa44ae00a912aa30f1aec1e081630d760ddc81490eda1da461614a82a103ed333e2ad865f199d43b61b6809721d945de2ab84d88d771aec362514fa0f609042ff8603084e19aa5bacb1322dd1aee0b18b3d0baa0fec2d083f906ee113c1d290d316ea0db404b86bb230a0dac8bb82e9229d46164fa8f51048209aa8a7c36f06d60db41a38533028a05bc28d8fe5084e44540098e1520da20b4244914ea30726a44d189412303182c7bd50ed86120bfc1354b7586da025c1b7836b089e0d1c1d2829516ea27d419b830904d52dd6174853316ea05bc7f250d38aae439a5bad0ed21a619fc41d8a990dbe242c81a895286ef0ddc2d08e7716e945fe28585fd08f619aa5bacb750d8944de5bd895c96eb2dd41bb81630d76176489b517d95763ab28bdcbcb12851aee28586bb0bf944de0b18b7516be0ddc1e09136a2bf19641f68fed0ba144de8738b7506ee17548bb907b074a45ec1a383a522be1e3489b913d92b638d449a5137a2be1e3489e8681226e259a8bdc37322ae0a7414f906d1c2a45e680a882ca2ef0d1c149829705321f443f79035104945d614b829900f92d7e00d842916bd45c64bd8945162a24ba89ec83b107229cc4ee8bbf1d1144968b8913d0d292dd65ba83770b4239dc8925173852e0a64549515992f22efc4c3515380fe454a5bac16322b22dd28b8cc4322df1b7c49f513192ee26a44c289a309122efc2c08b949eb725dc495894101823d6a5bac1632262147c361816306ee44c45ba85a12052147c29090e306ea021c141827d0fe609ac28d834105320532898c3770b42058c1fc8e7707f60fb42ea91310d89) (q (ReplayFast.packedGroup 6 0x477c58b4723a3fe44e206ed0d50a6a0a5414d80dd19d21a2c09690d91e42443c6728b170912359c8728722860b176410c428d81520a841518c9a843308642ab86c4850b0a145784219860a0a341d28cfd076a08621fbc1ab138108ee19b823a860b0ecc10c42919e262142146c21901b2142c7c091ad002e1574362421981b20e9405483f904320a3428f82a1054620b43f78a9322a10a3615082a30fba1fbc62888188433036405483f90a160e9415082a30c061fbc5498241003e40a48bc40d981b2006c1cf824f04323822127c6a70a3238f41828fba843303641cf827f07ee007400d8163074a242c361816d0ab615742ab8cff002e018412783b50766175c14882190526477210cd0d52222230c2ca8ac7103e08641468f398c7a19c269ec47b0cd1242e06c839f0a32051413f83f71e4e34f42ab83b3076a444400d83a507f20fec2eb90d5118616543fc8ac705360a5453e881f021e03748708129121619c431f91c69a7b03641cf827f07ee0ed41d285d7053634f4481910f031647e2704c39f0a250fde06c839f0a2603641cf801b07ee1b1c28c8e3d224137ae1a4896099ef470c35543f787ee03641cf8519060a1a9a602c1e712692ea635383b720811b0649f89751efa24a21fbc0d9073e09fc3608557076a0ecc1fb49bd975226f2578c2810ba1298e10b9210937b2c444a9427f9c7a3e0c8d6801681b302a413f8a1904fe03640548da5060a1462183c60912a509fe06c827f0152480c353830708870a848a34307874a36947f882a10fba1f6440c860b060e26f467b43078fba182c2e98f7b0fa1036605480d91432036413f80a905420c1c19c833700ce1afc3448443223d0c1e05482a101b20c4c13f83a5060e457c15187d1103217643e685790c2e38242ca430781520c1c05482a104fe11cc2eb8fb281b309fc054920305421a9c5318a030a2a1f6401f807d007a010c40c81450536138479c86890d163f9406c87d3096a32344164a6381520a8413f920314c6457c15187d10fb220642ec8f170f99298e05482a104fe298c2eb82a323f5298e0b180a9054209fc90185d31f060a6c59e851106220a8c123807d1bd509fe6028af1015209fc80c83a5060e110c82182a114c54066578827f01520a841d286a714c70a8c5314fb385460c0c03f901884ff09fc29a80a9074a0f048a982a11f650c1e28c83070c05454e2ae82a30542454a13fd2150152301482c82410bfe168490b826b04fe025a90bca1901513016602921595e2176a602c0a905423012906c35512a5301605491471b4a3fc43f787dd15e21f4429a920d0fd618fc602520d8152451c1d2816d0aba052c1e09152a3470cdc3534fb385461fbc3f58fb31809457e0b183ed23452bc657880a91eca0a6c8af86c49bd714d470f907d1f8e37ac50b4ee5938212547724da7935226646d3893e95e317540548163218205240a5920d05422bc2909cba90c8232da908c47708f61742578c3a5228e14d4578520d874a46742ad83ed241a00543328d0e95e31f343ee8af10fd5483e150913e9e43267c4a28f2112b143664d3920921b1330600789589443182c5108cc093c70f344f1520d8fde1f3479687dca27f01fc040807d227d3a467488c52a4172cb4443520986aa2542392c0eb0e49481e1958cc0a4070a54054510f929e0d548875201a1aa4444461859514022b1c429881f223226944d58c258c7e19c2461d0d52222265c4cc863f11864632531c7ef00fe020403e8a62962f26044c18c2512951aee31f8ca283373f4c04080df8bfa46b433540a9874a037c47d90d3162e1aec35386890626480464c83c51d06066c2eb9193015211cc9018ee7151e48164b089631e42251a901d11322ca15aa900cb1721a61aec353833d001a110c1b44cdf99be443a8ffca8f236a258449986411e15159e0438566a3fb464c25a51fb80fe020403e90c2a3f326944ce895723ef191c62051f583162582538ca71136547ce604885ca3e31b9471a51ef92d6269c41b8958a3cb464c86087f3010a440a8cfc93d239e24c2615c953106e268259ed1ad1f0630aa58bc8fb0d8529c64b589a71e2a256247dc0df14e2175c47d4a718d7e037a47dd0d323ca0e9447d8969133a29c44d248fb82c62cf486991e506820e9458b9029233e23ec8cac961225a258c5dd8933156626f64de89c891f7473442887f50ec623ec8b1c9971a4224f247dd163232a444447d89991ef624ea8cad195053e1f3469087d8a33f436c0fbc1cf03ed2c5e1fc91e5074a12d4059919f12c244b44b1893315660cac58b519fa33e47b64cb88a51279467e8f6917b23ce15e430b919ea3db02ac14e87cd114a1f628f2d1e512d226744d291eb8526255c8e791e986923ac63b7878d1d6147961d291e50526458c4cb89510c2e23aa8b1d16323cf3c544a751e5852e478e14c87b6a3c33d6c87c50db8a161af48cd86610bf6436a7adc34912a12cf68698b3d078a0d0c7ad51dda3ba25c44bc916312e547768ee899d134a261c4a1857903ce477e2448722a3bb473442889bf177e25fc8b18980a3b724d48eac6171f3129c64a1857903ce29c469050d38bb2037a7adc06306d11b7618d883712910da628c8e3d14d9037e362836901be1b1c28f85d507f60fe41d290d323aa227c4868967134625dc4c2848923b225541498941062a) (ReplayFast.packedGroup 6 0x24ec2bc893ca5230d247e3528f92c2258c4ad895d0af240da946c06103e530ae6448c2aa5170214041866699b3197c66c5289953244927a3c4791e8d4a1e05688670a36111428a504f89ee413a942d175039e01f40f9814701ba145280cd00101ba40627a7cf4f128d4a0e12f89e4a03310a4800901920e138662c185850d9a21bc70c84c6a5031b7c4d04f839f06258c31f8964a367465c8d9807e9a031604680527f884e098a459c427116549f61e68a0e825f49f40978fe506e22e1a93ec193033a04ba93dc6171d5549e634a869906362eea93bc013002a185c3e6527598f2265a1aec42106b92ee67bd9177175e0f5c5dc527388a6144a92fd25f134549c6151807ca4df1224760526d888a146a935c2bd05922522934cb61063a1dac6d981d91b99499e28a84b90332440a920d2410a29499683d92638bfe03242d45059884e4162930c1b10705497e8e789549c4b0c6c54c87791d560bdc3038e24a4bb18f45f0525b9716261a92cc0f310dd495e00a80170f9949561518fd8a4a725fc4a79247124949269248982a4a312245c0447d88fa005c5dc4ee595920c543b587971ede3b92927ceab12c149362ab819d1ef5492e8e7894ea49324a44a9924783662c92922c3151d1d490e4e48932a483440c25c427f885209fa634c06118d148f691e8986a47f474c4ad523d954a257291dc36f222a005c009882ca47303ec01f50398d7240e428d523781a6222291acc672467192c3384fad9f5a279a74bc64b0cda3a5c4e047eb84820a8c4f287eaa46302ec47347af8f5e104a917c5791462239c2ca522d9c7212d2915c441051e11bc2fe52299d1a239a913c3571ce148962a08ef4a447274c3535221851e100282cc26320b145ce7fd9028995732ac8b9521fa3a2247290ec91d154a24b290dc18b130d48666c083aea42f0284063521589e23f82901cd9b170120f641e8598a40312244a44a7f958e29fa8ffc9f50a16461a84fc3470c0e427a8fdc4a70942030c5c451dd810210b2838c01d20e147665528962a38f2a943db4fd388423f4a8e1c24113e9194e32983cf0b6d460e0d58572a0b340a482c4bc388522f0a8bcc0470449457e0478384a2b32a3c4b0515388b216da8a8c00d0d4d4526048808f0aed451e1008655164536de01d80390b752ff64fa905888ab108422a40a9874a2ff405444bf8d9e1e046db4463836215da1cac463097e0e541e842b181860ca41585121896212e42788e38a23f079c7fb510789c61362873c10507ae010a872c0cf0971436e86d81f113ea38ba86dc2650c4a07bc0068421049543664fa86a6a1a7316c49950418ada0e1a80cc51b02d23422651c31b19453f4627889b49f67160c2db4f8392c625947c0c021128d3dee27083f309b53d8e14c87d09e9b0a644124c6981ae31a2793c1430a293c8654789629e2708041114eeb915e17fa70ac59f0151382635786ab0c8e4822686d0290a2933a68a48a0295e309948a78af11c5d339641f85fe9903080c6408a0d1ebd337e40d81f113e931a681484b897870f5c1d14b758a2a144c0a2841d00cd2d5e2058512962f40a4485c4b91ec612c21eac3d501010f160098e1486630a6c7e8425186621a620b1c423002d03760328bc281b302a42eb80a901ba03640b183a50d8a42f4363851f04a2439c67e42518baa02a210cc0170292146a087c1fb1b9902a65ab8b750d7e2d5c06e80a901b2113c10c83c521ce0d0c28d852513ea007400d83a5021e0534042808301be025c1288723001a0a4c13581d7162e43542cc87f11702242c6ed4b1799be267a087c0dd0152036410c8b7521ce2d5c1a1851b0a4a27d41fd83f9074a461c0a4829b21aa06d4087868b025e0a5486c8f2119ca443c58b8489220d2dd610c85da96af02a410c80dd1671086610c83b521a529ae1a78dd88b4326044c1894b040643ca10cc5d916ae168406c816314d627d419b821921b6461a10cc0d901ba08642878b57076a03740b1851b02960a8435e808100fe199a535cb570152037406c844f02c60e941fc83ed076a45dc9018a6b0a6605144638d0d0d790a36146898296af17643624a6b94d6460c5ab8b74857b080c4a4428d935240544ba40a981520af406c8c690a3e0a32628ceeb10a102a662883b30151314606e80d918d2147c0b18c5104320ecc0a582a123f531468148c5104822792634c5d918d1326e150807e98d3459c06c4c51a0522bc68c382410a1e109c1508fb30621240e021803f09bd086628d82a1054644ba06ec21901b21434285853502c60e9406e85570aaa15641fc83ed0bb2175c26e8b8701be2bc43918293060a435413e8cdf120626f442f87f517b2165459186090406254a578caf1047627d2182c9a7135a25644b5910d141a473a06ec21901ba1afc18248fb92ea25c47858934918731a43f3430581ba15742ad821901b2142c22783a511f60c141e285d7002e46b446190d5222216543fc8a0114fa214c57891c922b12bc6461911121aa16545008853052a0a6c90090e1065645ba47dc2190bae0374182828d057b0ecc47d428d852a0a8415183b31b5e20647a687cc81bb086406c844f074a1b0c4fa85250a3e0a342b3801b003a0c141fc83fb0bae45fc06e82511e4e025c391800d0d1609ac15e829303ae04c486c890b131225ec4b591d912b1242e86a8cdf19ca))) (q (ReplayFast.packedGroup 6 0x9cc3b28ac922220d1c551878b1efe1af410f8b730d1619840fc892d211e285a2e0c031015a4b342e0893b23ce258419084ef0586458442888570ec61b94155838716e602cc0d28925114212dc1fd81308b8300c405692cd09de15e430b85c1232a2f2c755831b10a21fd405484b70166232a2e0c031259a440430b85c1015a185c2bc84ef1d56214442987f518ce02a425b8c070ce218f45a186bd06e6344c8818a9ea59b00c4966917b17ca4b4696891e697cb2f944b452d1a2f647548ca52cd80624b3496552cf80261f32966c0ad1ef613a408284d907ae0a7448152cba59625a446e8911133a25e44c389430eba15e42448d21062a1d943af8ac904e62a8c5058acb0f160d341a58225149a2dcc76252cb93aa224c466890112e2258449d897f22c20c6c244885110ae1d546eb8b070dca02ec964ce350ed636d61a58e1893ab476c30b89d50b83170449949d58c2e3aac4288db513aa24da8edd1db12b54b1e323899ea35302148d451e188a618ea018c0310bb202b2180c85d10163402018c29323c202b427786c323ea00c431980d918d23f4425884b7009214740678301052e4882180d2a1051e10041d0851b060229b494586bc80630a5c96383a501b20ecc1fd860703220a6400f87cd0fa620942bc859501d6080c01887f0a58f0a5c2778fd1096212dc024851d019e48845af884f0d7a0f1c31e92c712d226744ab857906921ef2963d2c723cf479c4b052c795c230c493c52218086020491052c584fa18fc4d652c382d229b28f0c0ad0bb24782960c6dd12b530ae6158964a3c347848fac0ad09d232aa8f5d1f512d547868f0899d23d625a292bc01324ad47868f0895d12b6258434fcbbb256d18863c6882110a22dac33886770d3e1884325832f1ce14ade2bc8bf2a3c3478414991e6a3c30a4c36e86171d56462e428876f235e36d62bc8db4a26f21445524e2392962484711911d9576473a79ec5412239064606a82e509e60642328d18f0ca244da4f1d18b12b511f64ba865112f502b605686c68213144c79e851a815b04242ed86c523c238544d1896708fa4a2c95b897713c63d1c7bd92c112820e9c05652c1862a20dc4aa810112564ae65b98acd168d278e94592b712ee259c4d492b913c6199c1368aaf257f0a4c4a04aaf930a12244d1863f0b02243446c889f25762abc1fe8b81069a0f3c410875f0df619c46d9831d257b183437749e388ea144c28d852514d911f608486c523c2259c4d492b908fa278c289842322ad4aee71a86e50cf54ae64d1895524be4ad6506910ca3c3176c70a810912ce268c36286c70c4a33642d490db12820c5441f883713ca17fc4aa866122ca0f128d2d001234a14528cfc3491b7d45b60619230a26b19c484ec80910390b3e07880bb059d3386670922e93c74a8c95383c490cf0c6c755834921390ff66da8984874f27d435083fc84c3258c612896482131b1c8cf81090c7a4a2c1d3851504c21a9c3038f74815b144c28a829301590e9e36286c7233e176c70a810925164adc31e89f50a4614941298631074e219c1fe8f830d0220ec4208839108a2b2450589dd0dca46c42d0924d13c616048f049e393ba2e0481b849321fe44d2433c2930d8a1b1c8cf85db1c2a042494592b70a4614944fa82530c620e9c31e8683107621045398ac918ce282c2d481d713c6219c5aecb61127d219e5b0893d0b02219a4f1c95b126637f444188bd12c623c44ad8965126625748b692a5182a3a9c74a80c313c50e9e945863d1c2a3d1c7bd92b50cce0384080829304da16a434181d710762104421884514e62b246338a0b157e1b948d88ecd02c62d8433a8df3127a22d449a891909060d3475383a682c7256c4998f7d1239049e23a842c82131b1c362919f0bb60424093816325722d72556c4b918d22a7455686a6a57314540998e150d7a0d1c6ca926706ea0a5c14c826100fe1a9c1c486070d0e20ec42088390ef2319c50589dd235e3e0c92682fd241644d481b85e50ce149364d091cf12a5413e54e86a70b52099419f4b5d8a2a144c35e8d95177202c453682a500c62d720b1c1270a2a1b148cf851325464a9c0b18a6d22ae018c2164cbb836624a2093c6c70bb638544fa8631024e0ff60f885a8824f1b14363919f0bb6042423e851f0a4a148c1748e150d8a1af45dc828f024e0c0428d8af30859049e36286bd00364a1c21683e90a36413c65d8199024e06d41fe812a88fb149429192a3254e11f4950915682131b14654924d021214542898f7b25722ee405641098d8a493465485230a4a3dec95c8bb902114ae616b8ca8a56f147c92052b59e8e0422959cf711dc94ac67be8924815b3dec5d780ad00c63f641eb842ca55f3ff44b052ad8c7e2602955c94712ba491c48e52a592b643a4251513592e625b49529134a5533274353513592e6230447a896d18aa25225dcc0852269219e49a9037126d04267bd8bb909d6219c08452a786e21af2952c3cf182949369268ca8a5470dcc35e52a1810a006c211814d0a354a7e49d8b43180137ce71a8df307094a76717851504ca059c033519f8d8e176c362862519b238542d481d721b620fc2ff86610d0620ec564929b10822a8c4f291651e9e20e44ee883b15922d848cf4f4f9e9e258a94dce1f16c23bca94cc94912622d3448d5297a2a24a5621085fca527) (q (ReplayFast.packedGroup 6 0x22c34f8d71213f256c4ae896b126647342a0884b1ea6299c48e8b8f19f135c60458a8e8ca321444258a670ca2376c4d685810ea902b649080ad125d2bce4b6897b126a213648f834f017b391c6b58ada8117022c42680bc91430b9473e484d8d3e0a5c426901923c52136579869e817b022c4ad869f126602f45c788a0817b022c499832b12ba256c87488bd11e2220c018894708d232346eb891d017613d489780450406088c419873d068e0d441a98a3315961af470c925c81171a7c426829301162e3c05e9019053a0a7c3ec8c8d0fa502f618d92890d321f8c42889bf0ec602f443d88b5123224dc49f8b4303662f042c08a21046208b42bb8571017e150c73840bd86362d1c49485811d75022e426869f017a211c171808a817b213434f84f50117247c0459019053a0a7c416408b926a06cc18d88c1110e25d487792890c1618fc5108231045a1e2c3f1808b0ed602f47388576909b1a7c01886dd109a211c234912f1f9e427a51bca371ae22af655e91cca13f45ec23492b920320c6c0189285259204cc536814302d20a944e88015039e19842d2909f0d794b26018851b084e47341f4885107fe26fc3b783a525914a1680c8031250a16942d38607074a1a5c42889bf0ede4b265df91aea5734a243b6924d235e16043058bf2a25f101c2048f1908f2438e5dc86bc909b1a7c36e84f5109a0a5c57990191e2a3d32579c29700622bcc897829914da018c03081690c72438c289512f8a2a146c06e84450c720a64871d12f0b452bce94586bd0332438c28a851b01ba111431c85a2909b0c6c42683470d7a2bcc95c92c125923dfc3309290a5931a6494488510f161d8c5a38baaa5830d2448d52b980624a2c0a081472032342403e9275839e1692579c3470d7a145428d84450a6611d40b78af30cc24a44881c1a3015e0432426c31b109a4732710d0ff1c412bce28a851b088a10b48818af29c4325b44a4891f1c42479e55d8b98a3170f1c23f83fe9d6325c445289348d3f1a7c4b489a512f23ac48ae894305c20b944ab892d0692447688e8eaca2bb25a418a918b125a0b8c8ae518b862a4ae2758c69f133a25a4018869109ea24b48c591e71d620a4c4ab51e780622fba758c349134a261c75889fea31725a44a18315257225e24eac1b305562b243c583868d3f275434f82e105ca49d48c591e6a4eb258c93a892712a2215c3728ba2a317275434f82e11f9e00c48c58b3908d2370a8c5d2c1231649e2960d2c112e51a7e4ea869f132e0a4c8f3469f80621a4427a89d50d3e258c93a892710ae1b945d191ed8526254234fd1ed00624b245f7869f12b94b260188bef23da49e442b86e510a215e44ea8755091224845d18293129547b64ad831b0c2e433e34b8dff9866215a4ead2c923da476c01889d5167211a46ff90cf23da275496e91da9bff47b46ff92d0a5bb13a4204905525ba24cc5d58f7711a54b7645085790636310c42886170eaa232c24f8bbca3db47b44b149d5a3b627544b0897f12760c6c454892505c6479a964c03117de4b22867d0cf12754b2601892c912e624f46468b09124d4b268ed91cd10a2215c4df8b070dca4b7433c85792526224c466890112c225fc6fe92c8a5bb00c496e91dba3b625c296ed1cd10a21d54244893716123aea96dc4e9014e136a96cc75511394b5e69a8d02855f473418d8bed10a21fd43b1859b093e0aba96ac86f098d3aee8e688510eaa1224487410592ba256c2e1891c815b150475d4031815a00c4082851f0d1212d428a84b102ca03644e991e4a5a725744b68dbf1241041605680310d7e0412966cdbf124947d687c8acd22c547be4b089331e1625928efc97f126e3c2c4c151619276182449f51038036049c28d4105815a17640824c338dca46e2082c1051866456489c9101951e251c8fb8f209ef7258449d899f12e238a44924e49999e36fa703c95b126a381c7248c5a820b0b0c61980ad0062423c7bd84e9020a042426c83a1053a010a847d1591e423e362bc912319de2a3c89c888311e2257487488bd225a191c2a08c3f079e423c7c683130d4e181c784c6711e12301a7c6c5410af2477c57f83ad179e09cc30d8f8ca11f15044fa91df1ea62bfc12983ad0de61bb438a8047044a1cfc39e8a7314ce2b2c6fe8fb101ea37b27fdcb95094129462bc8a5098670a4c619896312e6269c4cb895106be47d44d3890511a2225c4c090dd2212122442f8863137e1d0458387550fd234bc6f68bc70afa15fc07886cd0dd63a3402388ef0449115622a915081b7036c7fd4e5f8c12397a619c0ad23ea0a4c619896b12c247dc4a34c3397ce30cc74b86471a2631044a54e97914e23844ac91ef239e0c5c18c87710ede319c91a878d1d13414c33b4d138c8e15043584c3397ce30cc4c491f712952f9e4cf90df17ce253a619c5790c3618646898203239e20dc1a4876d0ee21dcc3b78319158e282c3f4878d0fee2b746db8c3317c2457c36784651d2d344e2bc89591292191c62d84891a6900c605685d90062344c49e89a512c6310c428876322c5036e05580da9a2702b42ec8031134a265c30b89630d2a215c3728cad852634544a84ca3904219d25e5c5a1141a3a2254fccad194500c605685d900612286646891c8b830a7c3db4031815a00c488085c112d226744a1875d17ca26746908f99062a) (ReplayFast.packedGroup 6 0x1d7c3b38ac914b22b2c53e878b094a1dac05d86d50e5a04fc6da91409613030c6eb4af3835615b496a4aa78a863da2103c64b040e16e21cdc5dd062a25dc4c284f907361894479c5a50b46075c1d282a90ece29f45df439b862a25dc4c284891346243446c889f13360e6c05d82ab0eca1d7c3b38ac91402282c5658a7d0f162934252876b11e628c430d84171b9d23ce0f48593246a373a1cdc31509120e6c3b2875f0ece2b245008a0b159629f43c5922f149a34bc3b5861b0dde1bec20bc64b1ee216e21cdc31509120aac15481e903c248c41cd861919c10e6e18a86ef0d9e1eac4f383cd07361e343b58417100a16ec2db8f710e6b19244e044178eb21cd4263853f082d0e6e1e68b0717b20e6c52684168b57022c4bb8985091225044d489a30b022e043af87f107fa203418a82ab1b660aa405d81d70fb216ac3038a9d1a0214945ab45ab811600c42d583a522611f664d1890d11b2266c304922e8fa7022c36342d381761224697903103c248c402986ef0f623eb208ec3570caa1aca082c89f11b2268c4bb8985128226c48688489062a0d3c681885f10ba218c58387550ef21fa46f685830b0a45047468e1b1c023502045c0310116041408e82d3120613a426d869102123f3c220834308110b4e018808b020a047427484db0d22042422082d30686370c82a812105cd0b4e3128e77015e0b4c0e782a4823b00c43e98b0b0062022c08287d31206047487c867d05261f644b1895d21d224744a386470a8232cc77a47d994d61f648848973130243744a8885f09122c1c8dd47d98c8e316c42f886110ca1dbc5ec8c670dca4b443ec888b11f223144a5897f176e32c46d48579062e0c645c487548fb3191c7d747d3823a43e40458105006223cc31285a30b4a0efc0eb922b0fa613d441f85ff0c0618f423a8f19080e01145c78a8f12ba251c2a08ef514ce1cf411247d38fb21f4c5798df70c8e0d3c84847d992b62574874891d1266150458a47d38c4a168c2d281d7076a2bcc553829f053a1f6471487d2954f2bcc62d8a6b10be428c3b18b0716c24b72479c11d21f2022c8ac8f2123ee3e3208ec031023a2c2c47949038c4a436c2d248f3a1f224bc08e8989052625ac6ec811b12b1047687c9138820b43e40188105023a13b455b84db09b20b941eb83db12061c8a08ec105023a0b8c0188b08860343543cb411d8062041458590f9023a406487c88f3023b269c4b589ad1bb637644a2858125750416082808b21f2047425e85150a264b6c20582c31bd203845d781670d4e0a4c3038aa704fa381c180913512c50c0613e8301226a392449e5135a26a1ab442f885d0e3e202c68086c0a26b29a4806d1351a010c0649389290602487a553c97b134e24bc4d689451a0242dc7be411d806240348ae82932592256c4ae90e9123a25944998541174e06cc060885f10c626fc38f8b070fd22a9c08e84c70aea3e461d28045078e3e42964d0f9151d457680690f905264572806d0f9201a4b4c4b5500da1f229ac964910910ca1b948068ead1241403687c8a6b2592442442f876f25a22194372848922162e648068926a5bb246449880eb1bd94b264c489a7125e26b46ed89590b024b22969c95d21d224744a389650a8232cc5d34bb7976e2482968c96d123e2e644a452c99e3a2e6280cc96312ba43a480c50e7888e18da082c031020a2c2c082808b0d4227d401890e7257307c42d250e7820a43e4149830504fa439c942c96324fb25846208946a1cf0c1413e8a6b18b6219437290e724bb3ab449350e798b621943728ead123631044924faf98b6218c3f4885f17b22c1c24485411bda3ebc6a98571098e1b8424181b3124e246c492927d16453fce4b6891f12ea15047f98ba699030a4c4ac4105990249745c7925d1902022c35089f521f200c408285a503da434e27484db21ce1362082d15d04fa434c5478104a2bb25ec8ae896aa4bb43e439150d3926e246486985411fe545764c4892f195a2512640d0f9227246d45478f211902251a87cc6bf0115428e96989369577391455d89fe95432a841554cb58e4e04fa34fccb512d9022e942808b0d3e1a346554903a4ba042241ac97922ba250a34fd28501161a7c01884e909b613641ed83d70d86042492e82d3015e240c0e785a50c0e17d435e834722f62f948bd883523b23ddc87c4835a146251c1958834a147428c755525d8fe649742165289a39e255a942c08b182e1a7a92ec4470b452e8624a8ba0812b214442589bf1d7a2efc1e38094864b29cc54c879717820c942c18585016e279a8f1c44f0b452b966218ae5169d40368068928a0332594806c5411acd28de1a4811ba2fa2e62045c08b0d3e28dc018898712f225a4149895708d2046c5d2c8a11259046e24481b301d62e643b6877314e62afc3ac8bbf023613341d28045174928de0458969128625e44c3803122ba1a4451b8cad862a22a251bc4f51259022e34f80310116258c4b991d910ae1b946568963127a26042448a369e7b1dbc8e74e239e2a252a6b8c9651626160479b46518ede1d542c0924c815b46b4064860281171a7c018808b1ae2478c056896b052625742a090e9201a33e2056c0311ae22c2c6b882930d3e022c6b880ad0ca2406482e8f3d1c4519463288aa4a3c72c2c4bd896d12b60d3c56d88630fd215045f4891e9ae3)))) (q (q (ReplayFast.packedGroup 6 0xf3450785b88c43251c874895d011614d42ad855d1de609b431086dd12c1188635f862095f7182409f462192b62574478888321d222f44b486210fea26fc5838ab3254a36ec26381db013a496236ecc451142247231ac0950dba2bec31a8293151d2bee04a86dd0c6a022c29a8afb1312252c7048f3d10bd2bee04a808b0dba18d460e848917a229ac29a8c430bb2240c1828e0915f6217c43188650ede2c1c3f486e51bda131c6a986e1079a228480c910a9887025404586dd0c6a30745e88a6b19e2159c5f38c431a26181c6a04d139a263a5a6a0d17f252d310e1828de91cbe31044a94c1d891214d44a28d3518392f4636186358d7e18d25a9c925157a253a599ca0f13d52af65e38bd1173118d6045855d0ab614d431a8abd15cb0a4c4a14abd811614d42ad855d0c6a2abc418c293126d18d655e89871222237450b8957091209b48e787710ee61dbc5518a0b0eb21e34526883116d618d255ece23155f12245c0884b15491b760458535012a24d436e897b1a06217c557897105261dbc45092d0955f0a4c4bd834f0a6a1dee15e8f028dbb041484f413f8ce21ff45f0410585261b7204ac09513461dec2c089a90af2266c4b38977130a04fc29a82a709f2041418a855b0aba2e6c3308aaf0c4a465c8d390710fde0a7c8df4aaf92ce2af44d7477b812a25dc4c2848912ce310c3bd813f134613e41538105135e2e6c29a8ae5155e26a4312829d053e469c83887ee955f25dc4b3826d155d2b9646c890d113e25541a48af88ef702544bb8967027e13e415381050a6a2e6c136899b12ce0c544c2848913462364486889f07fa1d5c5c087770ef629f43ac87f1079e36ec82d89c1069a060c8a04823933e18944d64143828605da157cb531ebd025609f853509f20abc33c809511a225cc44b898112c6208c18a86bf134e333c6818aff10be217458387791bda131c17c82f7072e380470d81c71a81208e04a898112e614d44d28963112e19e458988511ce62af44df8b07098e11646984095812a15e429a82a72246208c45e895d110625ac3238d4d0d5520d631285ab019217fa411c823012b1afc6d0855d0ab6160429a883512ba259404a8968906b16142c18581054e13e457288351116231491e831510a2212c42b908f0ec61dbc52c86e512960aa45cb8b3306922dbc0d890c5218520d65728579054e3ae441a8e7d13393ae62bc8abd8cf20a9c8e68abd1ce6214401489bf160e241c2634ae5a2624484136890f0b0a160c2bc8ae51b2239cc4588877035606c475c8e70a2633f0c6468a169b4315e44ad89711b4244c484f4da18d7e36844bc42af827e0abc4c089730912258c29a913523434b5c4d351359302258c4b984891886446e35f89a49ca7004c00b8e52a11f2e3c96542af827e14d415382af223625748749135230a25ac8d082c305c639f48478968a343191c4788883128e0d5477a885f0ede2c1c5fd82c90596131c10582092191461635f8968a26b256c29a90e9162a247288dc2a7151e04fc15791352235457635f8986a26b44d435f82a7106a39f289ac2a70d7e4b2a88dc13f055e446c35f9121930e32b4496511b8a6a446c72d897aa2370abc84fc6bf12f1394e00a882c9ab30aa415581e11ab1389e31f89749ae30c548dc8acd1a410abe29a82a7055e2574874895b15fe0cac88d8d71213e02564ad853515fe0cac88d8f53123a2e3c4a385d909ea0a9c2ad855d1de609b435a8ccb04060a3c4198353012a1a5c3038e52812b0cac6eb80bb11e2220c45e8851012a26fc3a087630c923d3c4f88e26a23723c445e8bbb12c21a6442887f5137e3aee6fe922e855f14d489a8ebb055e44848db88510ede2e3c8d042af854e310c244848f11f246dc462897f10aa185c157911b0fd248a289ac2a71b4244c48ed444d889a0a3a6d0c5351b42247a898cb8f0db93aee1538ebaa243122462150f989260f343bb50dd901e1d4a862ccc90da1430e395874d1c3608da75cceb910a226fc02884891bfa352c25050a38dde33244f35091869a2f5282dcd2f14621b3c81dc0c3094528c630d81e9146104fe0458967054e04fa0c2c48b0309386633c8e188c43185c3104aad874e2ab2818c2a3241d3d1628f8f449b6b01546da5019859603cc07890c49dcb00e477244bfa2be12fa0c2c02503092bce0478af28dfb00a437e49078076241a649c4f519253ebe01e92209f5b485481d4afb879e2bea7c6c51f22413d168c28d9c9cef005c86142078b0a081a730c01724ed392625791e49c5300747864e078aae3d12290c521246d37a62d692c496bf2d7c8004db584d2416a535c2ef14d5022621a80889b5f0a546d74ce1873e398202ac26900a932ce36786ef1382081c4f34c439e6e310a5dbce9507612e262b6838496af0964365856d0ced22b61a681ab11590e5633f883b15922d840eb88450dca1dac42187e91082282c56383151c2e030c05d8839118a23e44458417079625fc2d58983170230544f5848d1ede1b343d289c1072a1f4e241856e879740c491781e10c32373437786490796279a3b3c08f070d16ae31285a487371a0c42286e51082282c41d8315118223d4443897312ea43bc60a89eb079e4aca09fc7d3011600c427c889f11b224344d18977130a250424483150b562c241cd85790b0616144cd86250b4a168c0eb83a50552) (q (ReplayFast.packedGroup 6 0x87a762c1b3016e0bc64f3879b1a962edc24282f09d7319f404a86bf1d722444451876f0536255c66d820301e20b3275cc277023a26fc6fe8489160e3b1c5df870517b20b7c6b38df78b1a3a9c6a54d67879a0e442db4cdb97b23a9c3b7820317f616f4164835110dd0abe15792d8823b09dc33e809512e624d408e878d1042214442f8cdb0c8e37dc4bd4cdb8ce2359c5c7894919b648944bd4cdb8d7e336a6b3c675090a19c449a858d23723ae419383290656359c4bd4eb9926a37de35f897919b6272208ec277126a1d043b7811d0cfa02544b9864712f61afc66d89790c92192c4b98df70222230447a8b8f12920af45fd8ec5044537de19590ce99e30d64913411d84ee19f404a89730ec633c44bd86c30d2615045ec876f126a16347538df71d722e3c08e4eb992920af47af411d8a8223d4443891f0366047419388c30652359a461c485118615c208eceed070e1e245338ebd1f6204744374df78ce220745338ef51879359e47a88870dee205431185dd1fe533c667889349a2712142b78c19139133c635f8cdb1ef225e266dc9790c0e182c4ba8d2719b23a5c72942df8c3a121416f866e987b0a6c4a442778cfa025461e827711d222d443d893d126e24d449d9293128a12246fb8541187e336c3f28e8d19e1336e1e683cf10f623a45838bd91bda2b74575ca0f0d370a6c4984277987a1a6c349867d012a344c13b899f132e224c480897f21be4b1c575885f1dea2e9e14d894e95d72bfc24487630d5621844318c670fd219c47e089f10dee20546b386228ff715042bc8489187e0f341e787f5137e2c1c5ec8a311d7e416c81d8ded228e3a9c37989c101de1b4237fc1af0ae109de13b8981187a2624323867d012a31041fbc29b1295007e2108fd31fe2007a13bcd13187a19f404a8277134e150457f8905112e0fdc42f89a705363822231c61b1ce10fde0f387f50e821d8c75f86ff044a03040238fff0dd509de2bc8d13091230f434d867d012a300c23182770a82191c57f83f70fd71f946a98cf088c72aac53d8aea87ef1fd43a08aeb1d96336a13bc5790912300c453891519b61e343f28821174e09dc29f854307ee192c4e087eb0c32186c33684630d9d1fae2bc84891d9e301a1fbcf090cea181c2b6838706261a9c15087eb13e909de66d87e503ce15e42448c0315fe09dc32586490ff6301c75f8a310cda1b3c1fb85748ff71fc43fd8acb0e8e131c2da821e84ef2bfc66d882103ce15e42448c031e1236a433a861b09061b3c37587970e7e1f1c3ff8277044a36ec4e080e9008d336e0f384890fea26fc3a087630dfe416c11280c119b538567be8ed91b752e9e42f88210af212246018de91d9a38542a08ba715fe226c6784e15904237a460089ac9a2730f44b68973110e23d4460897112f615043238c051e12186c329878d1042217c33a8fb1023a39c40d8909a8ca7191c784861b0c3215e43fa874117b2166413b8ae30ca60e2c1d7879b0f421bec0298359065209ca61ec6bf0d351c960d98aa71ce202fc3928bc0980700ec01b803918051a6e33e80950d3624f449d89430316251461e8d271a26350674b8e1e987b24fc5a18c3c8d371b0c33e80951a82269475c89ab2222385431f869a9d73344c6938e97142d38563fa899d18b226aa6a0c67d012a35044e5897f09123ae467389c91c2a214275ccd131d533a5c92b8d278546349a74bc2a11b41388e1b6911506de005c9674e15a1aa1d526d0c0830aba49c410cc429043135064e589709a4f19841238c9b1a3b10a43024d138ab63dfc213865f139e146c06e91e1061b0c343004cf786da48ea4e5c291139533c62bc8489187e0f3c3f2882110be3f0408e8fb10df63aa43774ced81ba4782631d16d05512bf657e89c897cf486c4bf473381e64322192ca731532318c5df41058406122407583250eda0b3204ac105012a25044d187330af216044cd89a9183a0a4c5f34c1d8c4a436c4818e150b512f9e4b389af154a21443b7925e97a327d428a4b7d83662e645be8b24974b142c4fa86a11a391cce0828977130a02544a0829309121b764b3867b18ee497a328c29312a9188610180eb19d904160458535012a188433c810511a225cc44b89051302258c49e8651134e340c42f886310ca1dbc58387e90dca37b42638fc11d1a0e5c149895101e21ccc42d86d1062e1bca328c5350ab6157403d826d0d7e241446889a523b2214442a89bf160e1fa45e08dbb1d1a2a9c2b78571013a120c0d98d26820b188433c80950af204144ae893312c2022c29a82930dba251a082c6210b0215e433c808b0a6a02540828a8f0d862e942ec8903135a33dc42f82930ca12e961498be6820b022c29a855b0aba307435f808b0aba156c29a8105130e0a4c711410597a2041414986791886255c55e8ba4988716142c185790cf20c6c34c885110aa26fc58387e9177e2aac5e08ec71b7615bc04e888d1a950416082897897a315e44b8899d1202224c5e8826d24ad307643d88e9126e24d470f826d17a21afc4a14bd18b0a19e418d869910a221544df8b070fd22f046dd84c7154e0274437463592a62af44944621811614d431089731302258c24491a112e6258c4c08aaf2235188604a863512660a4c4ae895b11e2220c874808b0a6a251c310896b0c8e0d54359885f160e2f646f684c7079e) (ReplayFast.packedGroup 6 0xa0c1458d1d00fd3106620897298f7333c493893d1b7e258a620c6470af21aac42f87f517b202a42db83c7109e444a5ffc2651c5d066e0cd86c297b709341884afb8a362ffc28a46b393563c2c4a1419b803e0a8c274819a85b315542ac912a849f2f6c16c419b8336093c86a801f053622743598c41134e25644d68de915f5310629a829b052a227413e882308322214454d02d10c1221662089a08d6713641eb8a93052e1acc4a289a7135a37a478546b384fa1acc411c9311e16254a359c35509b60384165827d19a50c1e183894e8a9f24c47be891a88331acc90486b3195e4832127c01f09d2007c0cd829505360a84151854f0a6a093c2928a9d152617641da85a2849f0a8c1508a93053616341278607153a051428c83a109ba038444289a712b2208c45484188ffb1ff4886488584fa221477a8b9586aa31f442f4885a426254a127c24f0d4e1074821454f952613642a7839d1af61a2c73e454f89b2136c1d080a70a35066e74c819b003e153c14d88848a9f13a415082a3152610a42a789d30d423c6a2a7c27f23fe31220cdc6c303361894821854f0d4d143e287918696f72e545a64b3d8fd22a9a568c9ab11ca255a4e4cf7716e5243e65d83868d77265c4ce86bb1331239631f813e913b443c4cf46b384fa1aca442d1f913651c9603180610c7118a62448c4488333be4886401f803e19f413bc2950129066e3138421235a037c59e917f0832146c0a5819a823b189466f80e58b5203642d2401f8cfa025413b80e512da24dc00f86bf130e0cac392894b023a1a644288bd9130644344c0411d9a4e04741b7906d19b2109c32f862916f51c9635f8987171e243a08ecd271efe3a5c836401f81ca24dc4c0867d012a262400f8647130e2c4c4258a670d5a0d541fb401f81ca262413b896d126e260446288f9111619f404a82ef115204741aa801f130616047c9885f10ba21943b1876f1b82202c7b686e516ca0b247ab820b04121b443a686f3046a36b200fc625003e1a942a7c9f50482461c8a7850f8a1e0c4200fc6251c5e09fc00f9042823b039433e83f7012903960728277023a24f42a786bf134a0cac34c8851137e2efc1d287630552075c751454f891219f404a89a7110a1c944d28b131096299c2a78adb04f23782392c63d04fa18942fe85ff084209043924885934e22142a08aff120a234444b8489244a0d5442f886310ca26fc3b78b070fd21b945fd82c90596131c7e08f5701e21bcc44e82050da20e2c5df489d912e2344738856e910b0a6c4a8469b89122fec5c082ab18a6160c2c28eda81cb19f404a827701ca22a408e8ded0d362b4238bc01706611a6e33e80950c7a163431f869b0e2e24fc69388850ab631ea442cd270d7a0dbc6a08e1e8e2f1924325863d065622744df876f160e1c5c048808f0ece3a6c2bb471789123b1c5fd8bbf0656375c05d80251612314c3cf87170a6a1af41a382c90412379c30f88851eee272238bce75076210f4689469b8cfa025434d8489113a26fc5558bbf191a37f41d28d6f0e2e23926b7c89d160e3b1c324864b1ade132c266854310de06ec70ac5d91af535be19587c903562a9c0c48f2895a3237448888a30c7a122431f864b0c920a6c4ab8ad10ede2c1c5fd90570eaa16bc70c80f109992b464a189ab0536255c5688d2711ba2444451878d0fca20846b785350d7a0d1c1b78385142e15b46118cd89adf2a9c57f856f1ade2e4e1938e7095a303ac5688b931c2937b633e809504ee039445486c29bc315042448b131ea621444258855137e2c1c53387e91bfa3b1c6f68b11154e354c3e448a98d7e22a46f44d41a4fe109c5bdca2715e340e430248a98c4a1afc2ec85ab0b460ed41df8af10e4b410c86c40e58cfa025439286bf01ca214441088a9128619c48b786071a4e33646a048a984ee1c9435f80e5023a2dec4288b130b1a228c48888dd10421e3424486710cea37844548d6e9bc3121419383290dee205400786229adf120c2428b6b16120e041a886fb1d7239c266dcdf71ce12dee39280e510a219f404a8b130d7e0a6c4ab472581ca217c6b780e50e4a217c4288b7b162626ca461c32b16e51c96072811d04ee19f404a88c310be489447088a710421f943c686710cea336c49781b31bee407c3924cdb904219d433886070f1a2dac2ec81110b460e941df90430d4e27d466d82530ada37dc1c383291ce1336e4108675090a3b341018aff177e1ee43df8a3313ba2a8c6b38cb1059a378437448c390be230c762854119b53b167a9829b12353ae64f88b370dd137de1a883849adf2dec4a248f3865623ca461cb7b1bed0bc65c7895681cb047413b8d6f05e2251443d88b511d21dbc2c680e512322e3c49882031ebd03965ec8ea7160e12242a084c7079a0f3c6f68741137e06cc072900f118621646a58223022a12926fbcb8f12b10bc608e82f104ed336e14d895885e33ae466d82f09acf0f347d946e98dd21bbc02381e304491c5e5c788ec85e32f647538489160e3b1c4df8aab0e8216342508dfd1ace37dc17889e70daa013c0d586e90e2e011c07a82231f56216266dc489160e3b1c4df8aab17b212846fe8d671bee013c66d4eb9937e2d3a6b7c11d04ee3ae44df8bbf074a2f0443d88b517b216346b38ea71d8a35bc48c4ecf813a21626b7c7410bb22e3c49882031ade))) (q (q (ReplayFast.packedGroup 6 0x41666888d271c3e40762ad865f20b136860098017007906d60da816b203934460428da09883368438b429185223102615c295116f22dc35f89b522f62f9482e8d10916f22dc0188c2b09ca41ba842cfd311a62eea837c69119560b9a51bc96912ae24b451b8986985730ac82ec8b7006240e282bd2911de534366869029245930ae27788b700621afc0248c2b225e1104289851d051e2ee47bf50318282051c68492750549407e7e388371de522de35f88b7203e26d48b5501f936a45ec6888fdf8bb240e2688d195063634441a4883723e934464a891d5129d26d62798fe101aa0b948b984f305ca26d406c8690916f1afc29a85570d6a3f7c45b88911cb922de45b896912ae24b44c381b3173238343b948b7a03e40c44ae8963128e2474101869510a22a6458388b71a2140c618d9031124e20dc48d50318366383c755501f9776185c492897f203e253a7efc55b0aae3f7c818503989de3a92818c6bf0aae30aa816c96912ae0d247ff4fdf809213bc2ec8e5d1fbe14741474c2ba22230ac807d11121aa2b444d24c2ba1aa30ac80789271302258c4a8901fa3ce3452807c63f027e41ba6d8cdb117553ffe4b48957125a250c55d89869fe73f4c42888570ec61b947a58baa9fa73aac9214fc1924a253c4b08b7d12fd3ece493898112c62df44a84fb1a2c6258a7c9cfa1062122ce32d88b29ef733641d089169ef310a45e24edb8c0e168c8884bdb803e0a2c76d855d06de42f435f82a1068b05241b7855d01060a5428a834501ba2f6a76dc01f0bae0a841518eda9e7b0b944364f29873a35ea76dc28b1db6156c00f8f210d6a40aa790c66500fe0f642e44edb85463b6476d4f03903e19da77ac36d1b553b6e150828b003e3b167518ec5143e36ac00b4ec58cc60f8c2e44c2198421aaa669c94b150e131a558c47708f61722145c2a1003e1b0c1518cd305163b140a481a100fa2ac42eb8eda9563143c5584edb8536334c762801f010619a410b85ca9d8b007c14582a31d8a3b662eb801e9d8b15ac846891699a70a2c00f808719a648426b7c97f129e27fc4924cc1931225644ff892e8d671acc4ce4c499b8e267a5f1c14b17c6280a1e4c3c913cd0d161a28514944f109c32d8a26851733041458087010a45325f1d26d17c50a2e14586c2943f245c02c8a1f0b950a2e660801f05420a8c14d830b0a2a146c2928c49227e0e846b7828b050e1742624c30918923f7403e8ef69d7306e40d14ea38082010c2e64ded87ba3f8a6f0c99d1e0e250a66fc017002a1562660c01f19be021c2eb8cd319813706785899e99bf337c36142898b9a172414486689b5b42146874cdf803e337c287829b2062175c6b8c3d91c5135be33488949a8319044ba4d1386aa335266fc01f1432175c66f450f8a46410c4fa852513a609042874cdf8a26145466f903094332ff450c862d0d4d31264e98c4899bf0e840a489178b9a245c2e44cd988ea11c42e44cd385363fb2660c5cb08f21732657cf09133d325e2c085ea98f726944ce8f09128512a62bc84a8988324f490389a097ff35ec1da807e97cf0a846bd4bc38406191c66a4a938336168c2238066950f48044a54a71998226b2133cbe71301066e2d382670b45022e04180850431007e00f819b0aae022c274917707ae0a8c51ac2a10ab11aee88886ba93c724f44a28943031624ea23ec47d12e5278644d88d5121227b2455c893119a24044f6483d88a618e22acc043007e138222ad1d913490b669448968849f079c51a420f862620f20cdc19b041e0b64127896b1bb2269c4ac911d125d093e107824f05b2007c0cd808b0ab214d48b4885f10ca1dbc37284550c8e49f41a7924b150e0f1c274848709b9093e107819b049e29c489c8c1d0609093e16c8049041e007c0cd808b0ab2155429a916910be218443188650ede319c3f486e51156115427485d90d86240c4f0834f249a11241e3824e8893101c2028449051d27863238ef304da278222acccf24b90b66107819b003e13b416c896b2272269c4ac830505ca22848e78691133e1db42bc8ac701522f0c82e42d9803e13b4107819b011614d422a8a9305ca1a448b488650dca217c5ec876f0fea2ffc323927d069e492c16c8e5f24990b6614b82d88ef7278c3bd897097ff333c4a889631ad20e1407081a5192d0b66323927d24962b8c2bc82d8952744048ac44558336022c29a820f22d2217c5ec801f0bb222843618455151e46d4790910d128d11562aa86250b56037c0e781f30a162ffa1bdc0d908a90b661e384dd01f600fc054884e841f1b0c0cd808b0a6a007c10784e905b209b41bd8293227209f4768886110c6219463387e90dca2a3c4f0c883117a24743388ead03661bfc33a901f06b239c21bdc4e902020b8c55b8c9505260404171829f21e9083e0cd829322722a4c345819b003e13a4045855519a60a4c2ac82d9041e3dec1bd89351ae2256a1bdc01f09d2066c045855905b2083c2aa8cd305263dec024853518f6191c1bd8a8f0c0e24740d98caf003627841e38ae11c1a2012549c01f09d2066c045855519a60a4c2ac82d9041e3dec29a829f0d220a74549842901be181c620896b134e3e644a24c41988231ec1bdc6471e1233ba107c4e902020b8c26e837b053e0f5c107804099a7189414f8caf81be0a742148a9286f70b7414e829f06f6) (ReplayFast.packedGroup 6 0x227c27c8a2b12ce34144d185951e0218fc3dd87f1158e125424983cf1012207c6808c971b5234cc2094d05808201bc4ea83b31b4a28ac3638041173619944b38e49218204cc4a08f4511120fac1fc892b0b9e0c5471982151b7928ae7f882a10fdd27560209167008201bc4cd8941135228ac4ea909710a21fd462c49d58082259c7a28f6109e202cc495831513a928ae037821900822e6c1b68d9d1ec23e3427885190476439c35382a31f4101be35a806e8437086c515808899ff0a8416a4b9d88be0222319c4b1097213c471c8f9280df40b42ae855b0aae14d424e863300de22dc009801520da3bcc92b87dd0f0e00cc304857b0cfe20ec41c8843158e202c56587e90b2a0e9473a90fd075e1e6c3d184b92326102c2f885e91a0208cc3218ba107a6131a037ccff0532010436386330aba01bc86790c080df010467f86330aae13e425c919305264854220840b016614d4343883b1072210c5658abf0fd204649299249255615ec5ce806f093744741d08d0480df15ec4058ac705761a9c30385950be208cc2d6849d052e05cc3cb838921fa0ebc3cd849b174201bc86950fd887215ba869c7a317420f4c01b84ce973b1e5c24a80a5173a24825a5cb4b134933fe3198cff21a643f26b7c94f1bd635ba87ec0410036156c25c9193085a111c3638fbb99321a9a67fc6330aba44841d283b31c92430403f84b519fe3eec1f58c9d21f61a9c86a90fca243010425c890b02e2327435386c6a23b176c64dc04908052c5e71d82a49037018c1de890a8c6715742ad8633116e004c00a92570fba182433f883b0aba156c00988b7184e098450b44b389e212ca319c0410d8e18cc40d86a720860cdc19c83bd05462c5a319c633193a0a5464d4af595ea246a88cd24712a1326e1b6855b223244742168ff1193544761de84471f1a146288cc01b07662c5c7c6823a9d2f3a5c1e24b4b927a258c5a58996a227066435e510f8a3e18b48d150f98b0643e2885c93d248a258a674c51f0aba349c67482a1116e05ca880c353138938ce8a08e33176521c60f88870a1eb24f45ea896283db07b42d250df953a019c35382650b4943661b686bc942719fc5098b70a1a702c486050cf81623eec9548cfe952733643f985a30e4a2a4a842c9a9133640be7858940a05b147c10c4fffa39248744c38b9912ad167e2cf80d8985702140cc837318553ee68888a9910163ebc88c8c891446493a7d7c9ab0d3a26726d8c6b50a3922463048cc28a3b156c2ae807685ab0a8c03f4261854205ca10cc0410d8d063e3fa8ab90b2e1a040f389408083098402085571909010627782610bae1afc85288750432063c32c85c90b960f641ee82d103a601040558299015e12dc25a83ef112242f41a38059032604a47ff908510ae1b946d8418f8432098443a85d71f72063c3318ad3205e0b5435e418f9f72098427790a50bae1afc888821910ea14741d98afb0162063a5d5c957130e25a408d892c831f13bc2eb8875214a444428e8e4907662bec08487f31f5e2f1414e81d3031e0a5c2e683ef025240b489288570dca2eac6d8832b070e06cc80ed2c112393ee613084ef214a175c35f9111043221d42ad855d0d6a40ac28e83b31f7201fc0e985ca9f7313bc2eb8875214a444428e8e49036a0a7c7dc4ff39a4229bc62c4fb98bae21d448b8299015e0fbc7dc82e68a3b13bc25884b70a3a02cc14784091f9e41540928ff32059086627782610bae0a8410c901d1dea433c331902f20bf417c10b50cf97c63ebe7d783b3007a010c2244faf896214747d7828f07b20ffa80ec2610542175c2ad855d0d6a40ac5d7c2a31e410426084842d15f6018c5d7421984c219641508d270546407445d88b70431431614a82e69fcb06cc4924f7f87421722620c0830d7a0664615cafb0a3600741d0889495a7198c8714291836a3f92130c29104c2155c35dc29d21a5098614886bf09de3f7c1308c4105261aec171868b20aa30ac1d28f191efe109c1a390c30ab6146c0998ad2a18726744b489432137079c82cc31504e52b4e807832b0d32212c42b8a590dca2b4c1c181b312393c6678c844898570a4435d82e318551aee1488fdf04c20a4c14e84ef0d2241642ad855d0d721ad40da91c50d763c5c1d9829f00fd423e5b989248d771aec1d983fb00fe032c09846bb912212c2130c2910d7e444413082e305c2423c1d2829b0d7626944ce89691f32250a35dd0d5177a1aea130c6bf0c66444414884ef0d22036425890590ab6157435c850b238a0a6c84789b504c226944d5863f18f5423e1488c2b853e13bc615908884c3444427786910c6603641b3885318ce09844288bd90ec61fd414e84b721aa26d406586bb22c601fc1d183c70b6e301c5a15059853600c2807d293177a24ea78bc29f21113106161836b1a4e0a847bf8c409a23160414f87d0991712dc0598c8a991f0a7403f4c2b85260a4245bc55b0aba005a148c6bf116e0a4461584ef11ca403a615cd270542344480e8a16979f0cac64548cb8656232a148cfdf052123962ec8ea4852322dc35f82911a4e0a846888c2b20b20cac80e8ea900f639845e74291a222323c4da86bb11ca0a4449e48e5a1aa239484746bba1ee1aea472c8e51e2e24fa847c94f104618fc4a94c8f854618cc277829521120364647506f865a39c282ec7f51565)) (q (ReplayFast.packedGroup 6 0x53628f9151052e21e2049c219029a024c28f80b10a29053602086c70022156c049855d00261984693855700de010428f8175029a110c1e0851f074a059a221c29f0125090e5b9891c82cf059c4a08967130a24ac4aa83491575059e22186070d4e0c4c24d8ee6829b02ac74183eb07f21722049c219008201bc1e0809304860ecc1d280110a3e14540a68149028201f44e9829d0d4e0c4c0b38e39096a138c77392052382126e33f883b10722b244ee82a903ce35ba0b3c51f0a2a22247d680b31c2e43320a6c0930a3e144c28a806f04860ef41d983c1074a0044020814d00c2051429081671a1a1a9c30385f509c6429c221899b13461f0424d44438cfe20ec41c8ac713ba35bc5b884139302249c4a88b9912c50536033910f0299090e1d98011205a42f432c89d11b2a287c1f68d0e81270104008806f074a0f041d983770126104c2ae855b0486198403f91970c0e110c33f883b158e2a645a58b711276258454d899c888725044b3899b135e268c88b8b70882715742ad8d271d522e6c03d8a170c2e284a049c0410aae004403783b306ee15742ad8ce90826429c35a851f074a0f0404984b50766110c4e986a7232e0c4c3e8807f203d024e0598fa11f823ecc35386070125110e1d983c1074a12b422189671336268c3f78955232e0d24303849ba18e2b1c5b844438cfe20e44ee844320da3f0c82b89ff1f8d110e33f883913ba20ec56481b700fe09148cb86050c0e14440bb83131dce48146b78a1322c5024e5098092882700441d983770aba156c2ab84f10a42274c06c86b51e32465c01e43778aba156c32c8d0f0a3a22ec1f68b3e8643185c63742bb933a2b844d2429198622b7a10dc63d113101be816806f0022274480085150436485463490e51d0e12e405982910576490414b807c857701040a4841307890a460418d270299086e037821a848715742ad8b9b142e3bcc70f8e61153501be10c855d0ab6155c00880410a3e36747b084f119d2464c214842100de090c63489d322a1090e24d904f02e238ba049c96712aa26145be892a80df1964055817300ee343c1f98b3e80230044037824306ee010403782bb1352004424e84f90886268c31f83210522266c28f8609135e024c24187428887090c149824300220aec037804112ce3f444958c85130a25543638f6101662df215dc2bb002201bc121837780820f041de86c70a3e1454289837713a90c860188291033640a2148c5150522490215dc219048601bc008851f0a26102c7b080b31d0e499c7e886bd155a18f414982bb0d4e181c341883b1086202c55f9253249215ec2f4424380821b1c020806f0642259c4a082431c92004428f85150a262224099919b12560c543e08e328643010436382430022147c0378e4911120f041d28041233a0d1c3419127108a1b946f942ed8baa066a16ec47107422bea121d02d04850a4694591128487004410dc51500823e3436341af83de16a2037c29500dd042e2d481d71501024e2bd86df177a214c407821b144501be8168011140614540a284431215017e4a7899718aa18fc6b340118082155c03783c1002226a412180931fa224ac0859029130a0a4c0cd89550baa03ac4d1910d0406017a085c3c1008226a425c82ed232626bc085840b0526182c4d189551a0220345ec910c81270104008824312ce2e6c13688d9113e01bc29a8941012640a428f8253135e0c84148892b1ce606bc6c84291878213c46454093808226a41e0855b0972464c2058093003610b422382dd1d3a26bc84b89a30c16214c4078d0081270f0425c91930816010470284f113522e6c2ad881b01263e8421686a7003a0e8435a8607162e268c31f900c84870a540208011173601bc1e0824305360a8c28582912111090e008806f0546381427883c1097238e428c840b008224ac5cd836d0c660a0412182270166155c4c289a90fde3e841d0829b147a25544d185810c7e08643538607036617b485b8b24802301048b380108a17142c81483c119fe066c1f98d5e85230f0427884b70a1615742ab804119fe3a946af83f518160a42008c06f00220bb410c4413a0da3f0c38b81b30d062b0459242ed87822ab2049c3c1097238142788e390a32242c40d80610e4a024c216401180220862085c5d51525004603783c10aae156c02086b90d6a104c26a910b05da042c31f858103f20042176c93f248a259216ec62f1f75042e1e084b91c0a13c471c85190156206c085842d003a0a9417682dc882701bc1e084b901663814278855708261a0c4218abf05364922209c2a300de155c70284f1078212e471c851908160a8420986b90c66089c0598fa10d4e0a6c303868710762104421880b14162afc3dd85ef255a18fc88c47bb924e443448d4633854618ca209c5d51af501be020806f1352266c2bd88cf074a1eec4678da5077a0ecc209804100de15748608a2b0d8e27568a88c9d14d9233e209804100de2e6c136899b1352236444f85351fa224ac46790290a3e094c4d78b8b10aa1fa42b78571035f06bc0d4c1a91ce1233e2098fd100de010449585571736261425884b9119e0a548c9849b8882126a467c0b30cca233c10a829512aa2df44b34413808201bc4d4899b0af627541d284130f77147c73c441393aa36941d983a5008201bc4cd89a90c1215ec2ab898511b2) (ReplayFast.packedGroup 6 0x3ff430983ab1eda23ba0b3c175052a0e6c33f8839159614d43328e65078e20ec53988430fd215742ad850b122e167c14c8d0f0d8e0e8c1d38511083a454400681671539142e33f883915960a4c73283c7091227743328fbd129e37ac81b82c903f2456a1cdc0110a6a155c2ae855b12da256c1cd897109ab175448b848d87b242e21cdc8c1110e19fc42187e910722b2c4ee883b158e16b43048b7721fa39d41d7879b0f420e6c3d18839159620ec40584cb099e2e841e982330c86117c2f7439b9182221c10c823b8526252210cc34901e20b24819800a82eb00442ab823b02ea26a44a0809506da0bbc4d1863f0b0200444bb85350aae261457f8489121a236444f826d09f230fc1e382e914e62a644058219240e16344d7839b09961f2c3e78c67141631dc4f584d508870f341e784891e0a08245fd879b10de2edc6e4439b8b1a29cc31f84890b0230fc1e683cf121a236444f826d0536255450780f313d627045ec879d10422edc5df42e98c7e12242c08c3f079a0f3c486889f0f8e1ffc6dd89eb141e08d614d89548433266c30489a30c7e243444f8ac710161f6447b8613000a014c37b87b10ea208d410c42d58d9e22342b74175802214d42ab823b02ea0b4c16a8981111623e4462898312ba24dc33f8315208e20ec421848f091a2b243f48e8d0ade121470142d582ea08ec008855705a6122429a867f107620e44218a730ef22b2c3f48aab1cca3b1c6a982d5127e3b0449e42d58a6a2b2c6dd89dd04da394416a89a112ca0c541e783cd195a22b470b8ef101761f2216ac535159636ec24484f905aa16045c042d58912258c18a88ad170232b470b83970b1202ec36686d10e261cac07a8e1b069243d2169c96d126a0e6c4ad41758022155c11d85350cfe210441c884314162b2c3f48d5302ea24d449f887b168624f449b8d671d7a43cc1e78aeb1b7505d600885350aae19fc42187e91aa620e456589dd107608ec136817512ea226c46a8983134239946dd82d30b660a6c4a982c917f603c470c42d38aae260c0088f8712e905d600885350aae19fc42187e91aa621045058c6710762b2454c8a7306da13e411d82d30b1a0ba422189811116231495689eb182a3a34903898702ea0a8428582d50fa60f443d2879d176e1282285c6710c0e183430786a70dde0c4c7b78d9a888700442ab823b09f214d416982e908861604174867f107629cc41c8acb0a6a36ec73283c71556210c3f48d531082282c405836d088618fc4f583cf079a283c36384d582ea0cc41da83a30816144420e9043208a0c4430382270bd9110e33f853510861fa46a9867f10722b2c42187e91082319c22184ad890612b2221ce6509123b1c13682a108860f4c16ac38905a9110e3d48aa70db50ba600885350cfe210c3f48d5310722b2c4208a0b10762a641b68557110e23044b68973240e18fc4f58c15079e25e46b3817505d2132c5078c3c85d319fc42088430fd2319c41d8ac91d1a18fc33886070c1a183c35386ef06263dbc5d042d381de19fc4208c67088619fc42187e91aa620e45658841141620ec5648a73158e43541748975113623544c18999134225945ae8e51062a0b4c70b42e98cfe210c3f48d53107220ec56390d505d21354928897e89ab19fc41d8ac914e62b1c41c8ffd16ee1354462895d22da361226acacb09123b1c37e40ef84da19fc4208c6701de110e94f893e81df19fc42187e91aa620e4565883b14e62b1c2218975113623544c18999134239442448e651b7628c41e78d2f079a1bbc4f080ef1df6279a221c67f10861fa46a9883915962104505883b158e0ba4221889312fe265c7328dbb13d60f3c1e68a0f174d110e33f88430fd22104505883b158e18245bb88f70c2616741d5837713024ab460a88911d1a120c37787a307a10dde7fe81e10cfe20ec56386090b3a184c47b8b7705de20e4565880b14e612247638e651b7645b472888e70dde03bc3a487ab1b9e08d4321821885d325c44b98609180d08ee00885570cca08ec17489a91282259c4bb831506ee266c6c381f9042a25541a4883286ef26142448f0685d308ec33280110aae15742ad853506ee17546c381f9042a084448b82e90d063c841e3883913ba2b2c26a8cd307de0fac05580af059204b41a4904c879315ec5c043778a6a19fc42187e91aa620ec2218377127e24ec62b8d5a86ef19fc42286e510722b2c41d8ac914e609b41bb889b11aa260c4cc896516ba12247288e65062a07840f48d2f0dde1b3c3b58e17138202ec1e443778cfe09b442286e51082319c41d8ac906ee224c466897f12c22bfc3b5831d24d239c4256c6430ce90dde41d8ac718b108ee1bb823a893707e42448b29098d0dde2ea8376888719fc41d8ac712ea24d462c897086ef0a845d7423b8cca0db43638557002233f41d282a3054201fc1ec8c4d0ba2144420e828120860c4210cc5ef173a33d20bac9f50a1a08ea0b3cbc101663cd40bb414d8106021c50f90bc82870b7428d409386de1af2037c06503e5010676588e8802301bc1de8093029a004402082190032147c8d28142829b01bc049801107660ef40a682188083024c03783bd002201042ae81670d8e050e067851f22a200340ba81b70286274a0b3c55d0ab6024c03783bd07660f041d2801100820ddc0a68c2900de0ecc049829700fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0c13688bb159e1f2245dc1ab069a0e1244cc4890cfe20e4565809b0e4201fc57383a5109d206e33f8839159636ec42286e5062a32b43b5881b1c2d223633f8839159636ec01d82c3108a1b944208c6704da24f418a8cad0ed6385c39087c91113120c232867490f319fc42187e91aa62114372883915962104505883b15922b1c7328981111623141e5c9371d1a0c545b0876b1c2e075c05d83cb12fe1894419c5ab0b3e16a21e5c579079517060b380110aae0dec3e08743174a349c04a867f1076258c4ae829d0b8225842bc8f868b83189413f85c08fb316145c047438fb200442ab81671a4e025433f883913ba46bc1e3803b002214d42ab826d02ce349c04a867f10722b2c42187e91aa61f4442286e513ba20ec5648a73158e19845558743079e0f347788833183a2e944a792970af2181c2ca83a5109e0a5c7a648339b7624c418a8edd05561dac40dc7210f911d0e33f88430fd214d474688450dca19841368951069238d449e8ba5252e181c3a1848308ca330a3ecc0110a6a155c13681671a4e025433f88391596210c3f48d530fa227747328cd3239e26023e8d0e91106258c4ae8947098e132c07880f310de161481b47c182ce349c2ab801106f602544b980110a6a09b42ab896d1a4e256c29982930cfe20ec41c88450f822b2456586e511ea221c49a831516c20aac3b5872103b221ba3e0c8450dca20e45658841141620ec4b688f5110e14d475e84c70c9219e42dd8ee5052624d2299c8c111ea221c4a490ff0d0e20e44ee8acb05920b2c10480f101e621bc75e84c70c92124c778437b8d8e00441bd89770aae261424481671a4e259c33085350a6608542e88d87078e266c14989411a422c6c3af4533802225dc2ab89850912349c4b3853512aa14cc3f0881d0f123a3469389670cc209b45d287098692236444f8e3510b62dac4a08317252e39c46114533959627744c28955098e0d241e383f1964e39fa1bdc67f0a66210c3f481670aae1984693826d0a6a2e94384895d1d1a0dec4a582151b0e25fc149817486f7155c462888b108a1b9441c89dd1082319c1a482c903f239fc2e58d8712fe0fc40ba837b0702181c3ddc67716d61c9618b8e708e13059c41c8acb0cc2349c2ae855b0a6a39941e38e7f1c7607e414085ff0c0a18942148d0f053220e44ee8841154620ec564863518fe253c69089308c6b44b410f45338022059c693895b0cfe20e44ee8635078e14ca31ac6611cfe38ec0fc894921fe0b22299c01102ce2e943308d270a6608541498d8702d914ce41c89dd0022256c2ab896d1182221c29a894921fe0b240fc8d8712e20864303929702d9086641c8acb098e124c33c84cf10861fa44ee883b158e165410c90fd0f420eba290c3ab11de3fda1d3cc43155d0d9e7468aa71fd109de2c08aae84bb256c71089788423276c7324175930a412c49b416d92ee256c4b8904b1269059e0b381750022007c33285d31ac60e9c2e5821504221afc6bd83ef07d63c841df8e6f015e02c405582e702da04a40b7853282eb05d4008816717b6007c2ab853504ba260c4cc8965091209dc1498f3d0c6909de4b2893f114a1afc4d5425d82ce004400f855717b605d413b82930a6a3cf4290825d12fe252c49083491d5a1e2c35f8a9924b509762448b530cca09b412e891b03661afc4ab8e0f06cd0976304857b09120d2455e849b0ea621dc458878d104209745b5815d13b11486874895d128e311448e449b8ede2c1c24d82c884ef199429a85d704ee312c2e783490a4224dc84d897e8a430d2424485210af6172c49d81f9062a20ca2e7c94f1fe624c2290c3490eee19ec1e38c77164e173a28ec6bf12ad09de49989610af618245e985971402214c5c5918482eb00440b38bdb003e155c4ba895b04ee05d21d3c011074e007a13bc2931e7a388484f41758cca24d418a81750ba6172c0fc8215129243fc4194175926a3fcc4b8416782ce14740ba80110aae09da28ec55702ce05d428e8983255a0a4c33f88411416168228ec1750a3a16340b382a7002209b429a872512ea19fc46a89091342122441c884315961fa42658e651d1a0f3c1e685210cfe210c3f4883915962f1c07980f113821c243ce80c515ce43f41d8472582ce05d413685350e4a19fc42187e91aa60a4c3e085810f7625423e0d0370e491eee33f88430fd2210463382a71d1a12b43a1c4890cfe20e456584cb01e203cc5e38ec71cca27046298709148a03141e98e7515cd1c960b38175002214d44b9863f0dfb18cc1e783cd0cfe23d444388411072282c4ee8acb13d61bf42658a0f04751bf647a88870476194624a9101203118ce75e89d68a3b155c0b3867f1082319c28e8983255a17b6600897e8a430a4c4a941df879a03cc0788cb310de186c0ef8bb08a3b059c008867f0a1620ec28cc489060114464b18947149a2cca285c67f1082319c4ba897312e213563048c2482cf05d40b383a78aba156c26a41678022059c2ab81751352266c304857b12ee261429a86510737122448688d90eae2e0478087590fd21fc487e83ab1b763a342cb80f111dd059e0ba82950cca00442ab85350cfe20e44ee8acb02ce25d44c189651cca0f1c149895306922cbc164416782ea0a542ab855d0ab614d433f88430fd2354c1cd81671d1a1354462867f10762b1c4bf8dc52196) (q (ReplayFast.packedGroup 6 0x1fa4746883b14e62aac4208c67159209b44f8869b9ce219d2077c23b1a4e12240b3801104da13e486a867f1076210441c8ac714e6282c5658aab1d8e1a6c31e829501de0e6c526881b05361f3a40dc4891212266449f854320b627023e7d0d50cfe2104505883b158e29cc555848910722b2c763839b149a150c244867f10722b2c763883b14e62aac4208c67158e3b344e090eb129e416c498439b920a26844cb861307351a6e1b6863380661af2285c9dd12a61a6c49f439b9342265c49e85430a7e23dc72889ec81df12f4077423b8022142c0b3803300620e6c29f89770c6608ec008895b120616ac49a81d7209108ee008897712b625cc46088f5110e12f44ba82d30c7e08ec37ec687108220e450589dd1ace3bc2319c01112ee059c285895b006625cc33f83cb107219844ee92a723a5155e22090aa8a1700440b3897312ee349c87780111a4e25d431f867f1082282c2dc829b05790f2e285897687370e6c0b3801112e625dc25e826d00660f2c953863d0cc225d437e82d28737059c008897312ee349c4ba863f0c6623d444389770cfe210441c8a0b13ba2b2c4f58c3d06f70f341e78651141e132a0b3c665006636ac14380831dea08546c3816709120d1c136839b0a8614fc2ab889f11b224344b3899b13820dec04d8def17021ee43c487ce86f714fc2a1826d11b224344e08665050e361c4cd889f068e01fc1bd878b103e0e140ae856d1d5e1c5a1bdcac906f5155e29f85430cca0a1c6c3848906e20d1c136855701361d0c4a388b910fe23b44a789c10cfe20ec4228a730dca1f3e697877590fa1c5a3a1c53f0a861224341883b1072211453989dd15961b945558ec710fa457c4e086fb0aba0b243848b990dde1bd4386868310762b245398051142a379c06281bd16c11c5e8af86cf0e130c5c1c0455d8d062114372884118ce20ec53989611a5e37bc3678b570c362ec22abc665050e361c2448371068e09b403f85d103760f1c435867f006e294c41d884514e61b942ab894711da253c1c089c11a5e06042adc3170d9d155e33f88450dca2104551883b14e600dc07880eb10fa457c62986ed008e41e46f34215803608542e8439b82ce00cc6d58371050e19946c3855712aa266c2ad83c71cfe26a48ad86090735156e6d5837112aa3bd44b38665050e361c4cd8489050609b426387cb0f9e2c1c63386e50fca3a342ad89a90bfe1a84384455b8af61dda2abc6650d0620e45658e65078e39fc8ad903686f7348414b894086cf3f743508f26842b0e845e24167806636ac1b88283050e0d1c3328ef5002209b44bb888711ea23044ad894902ce026c6c389710d06085441d88390a8614fc4ee89c1059637bc87642159182221c2c68681107620e44ee82cb042a08641e384c31cfe456c3cb42158c0e18242ff897483bf1bb48bc41678cca36ac14385d11dea020c0088bc5074220b46c3829702d900ce00885350aae156c2ae81671ca622dc83680570026005401e8489008600cc00f8e7f0fba085450b86df0eea21541d287e90bae077a10ac6bf006715742ad8167116e155c83680111ca614d45cd821500f60d9c50b80330e2e0e9c7794033802200cc72941df9b06100a019c07b002a004c3d68787006612243418a151076210441c884314e6282c56587e9177e36ec73287211d1a2a9c73a90fd079e077c6a583b1040e360216acaff0d060c5441d8839108621144568edd14e62b2456587e90dca0aac6dd8e6501760f3c3e480f506961c4c7ab82d486cf059c5cd82150022156c2ae8e530aae41b403d867f10762b241b382c30e2e005400988b706f6495c3a187dd0c4a307494d81d710651d0e00a8d11206d0dee008855b0aba394c1b382c30e2e3bcc00a88b700261eb4019855720da14d42bc837b0e670a4c70f437b8cfe20e45658e65079e2114372884114160c5420b881a86cf156c2ae8fc7116e15742ad8013002a0044729867f1082282c3d687870aae41b429a8839159636ec0788e65079e0f3407989c513d61f7442187e913ba00cc7468ef11de6077c92b862523fe1a9c82186b52529077e07883cf079a03cc4e2867f1082282c41d8a73091215e469781df0c962c8a10acdb102cf059c1bd83670022007c33082151c850d9e399816706f6004400f86bf1a4e09b42ae855b0aae14d43a1836710f248f44a586e386361b8a43cc743002214d42ab855b0aba09b40b38d2706f6007c35f873306ce004400f8aa510a221544df8b070fd22efc2b783a508fe1f4e7368fe28f8300dc3e44367917a23c44ae87c1078e39943e38b0714e62a643f287d306cd1f062eb89168e871ccc0b3837b0022007c35f8d270aae14d44c3896912ae0d245d58743078e39943e786e51c6a3cf44a147438022007c2ae855b1db2245a399c16706f6004400f86bf0cc2349c4ad89790e66085414985cb126a174c45289708e6700441bd81671a4e256c35f8979063619844a490ff10b638943c545c1891220ec41c87971596161473287331b750dee1bd86c686cf2aac4b48e8d177e2a9c2b790fd1ce20d9c75b43cb92da14cc4ad437b8f820dec2e081670e860a4c00885351a4e155c04a867f10861fa46a988450dca2104505883b15922b1c1368879007622344c0888b079522361e3803b0cfe210c3f48d53108a1b9441c8acb1b760a7444683cf1132) (ReplayFast.packedGroup 6 0xd1c3dd8307006619846548283068e00c428892a70106021c8cb8fdd0c0e054c14b868110762b248b1868110762b2442286e510722774563915f239e22e4498894f062a332491743678066226409a866105f200c4288896312c215e445d830786ce0c1a45dc9610106021c8cb860717620a5c89647bb80221ebe4b9903512911bc60198899026a03bc33082f912ba4a9c4a5919113010d9e33086bd05060d9c83d430781063de403f42f9806604d433092a7113203bc6d58287050617447ee85ff02a6181c1ef826d111623144ae894b0cfe21044228c670dca1eec42d4135810e020c019889905f204d414f8bc50fe6110445d80310cfe20ec42083071592282c4b286f10b4e0a4c0eb8b5c8de32684953863d21aa16dc1e38a5f02024472183c087010600cc44c82f9026a4a9c14f8bc50fe61104205863d117600c441d884114160c1c2c085b7078e127e52f810119350c1e4058ac912c61a744cb82930b4e35fc49e4135913222ec09a8965134246444a941358d06226417c88bb1082282c41d880b0066021c0188083026a0c1c3788c15078e2cec20587f3093d1bc641c89dd12a20b2c07084db09d6419c49343079082282c41d880b0062020c1a386bd060e3d6c60a83c71676102c8cd849f96623402183c63d1f02258a09ac83913ba2104505883b101600cc378826d010613e486a88cf060e32a41a381350c7e242a09ac8450dca20e44ee883b158e225c48288d112a2265c3d78f6d1ffa3cb430986430f2e0b245b781bd0756127c6cd86d10dde04d40d8831902c10c1e01986f1119e435441c89dd1082282c41d880b010613e431e83070f5e242e60a83c71676102c34e924a8f5f20e44ee883b10162b1c44b88d112a2265c7b68ffd11223cb4309869d059206f424183ab0f5d0c1e4208a0b1076202c7ad8c15078e2cec2058d010d3a37ac18348cf9082282c041808712c630541e38a5f250e3f62378c01112e6256c87f89490d0e210441c8a0b13ba305416583c70de122ee17c88990106021c01982159b5619941438215116f0424456c3df14bd0be644c80ef006600444b6898312ba0be40188981115a20c64188581072922b64c1867f1082282c45642f992ba260c008896d118a23e44458083010e36ac332834706e20a1c4a582151b0e1a0c6e2897f107620e442286091ffa3cb4563877913ba1b945b783ad05922bec819813324060be418c86ee91330a6c0198d270106021c45b8be3113122de01980ef1dea1a0c4208a0b1a4e260c456d2ad0b41226615085af00fd20be4fa8b748b5f0f5c7ec439b8a7e160c2c286cd01e221ac2d7888c847719fc41d8a7315560604377825b04ae2ec211ac88d06f5016e2a1805a81df03bc3634167891219fc41c8acb1d8e20ec5398aab158e24144d08997127a0e6c1bb40ef82ce00cc0778031046a08ec288c083010e19843128ccb234e41c48d98bd08477004425e8167047603bc04a8235006600c4417867f107620e456489dd0a2221e444c81d716ba0a4c92648998476169c444c3a5202921e62c090368a23004425e81670476122404a867f10722b2c763883b14e62aac4208a0b18ce1634019803104da23c44b285810c7e29346b3888d09961444149829d053e2ffa417c03112c626844688905112e1224136867f1076210441c88451592319c372877523da1f4641c89dd1082319c41d834905961e5c07880f30b0e162436684ad13811dd64688905112e24f418a876b17022d8470b85870b12075c05d86cd0b4a270430384830c8619ba11ac011097a059c07780950cfe210c3f4914904da004425e8167047603bc0198095046a1984953850b091219fc41c8acb1d8e20ec5398aab108a1b944ee87750a8614fc3c287cf129e34bc35e834706c91f3e29f83491de2001c3a14785897a4a3a3bac26d002212f40b3823b012a00cc33092a7091219fc41c8acb1d8e20ec5398aab10861fa44ee8ac7098e3a343e883cd079e3bc44a78d2f154e2704367861b105d142e244867f10722b2c76388450dca27744208c67107629cc4828963132e25446978349059603cc0788743098e22241b2caab0eea2702174c96312a224f41a48e34846b08ec00884bd02ce03bc04a84890cfe0c0441d40ef8476059c07782951346349c4d4863f121a2364177826d0d520ba42a1853f00ea1e1411a878b0ffe207c886867506ca2e2211ac94111b2227c2448a73159240ec11a863f221a27c45ec8e7119450ba614a89411a4e26a446c889f04da0ba457f8ac90a1608d488689f1100a39c46ba450b846a4ad45fd40ef81de00cc86c82950c7a08ec693848902ce19fc41d8841107229cc6338acb15563b1c3e78879091219fc41c8acb1d8e20ec5398aab1082282c6338ac9052a349c1368ecd113224fc2a1853f1ca20a6c49f89530a1632c41938dcc913319fc4208c671d9a282c6b3848910722b2c763858d04da1604526888d8a861b6c3d08bb7202921e613689a1127a150c72888338ce219d43078e708f9f059c11d84890cfe20e45658ec7107629cc55588430fd227744208a0b0066436414a863d1a4e09b426584c71aa60a6c3e7883312a62fec65890c8906708ec33f88430fd2122441d884114e62aac41c8acb1d1a00cc86c863d1d8e319c13686710cea183c5538e708f9f19fc41c89dd127a25445fd867f1086))) (q (ReplayFast.packedGroup 6 0x17940bc883b1016130c79688910d3a28942418089046237c2261c683108a1b9471a8293127506063418839159617941b986bd0c7a05e442286e51082319c41d8a730696130c44d8983133219d47ba861b1ce206c40c0838689871a0c41c8acb0bca1af431e884118ce17b4341884118ce3b341a588430fd220ec5398aab0b5e130a378ce8d0b0e22322f2c03b006e3e1446245af8af640da1b3c6831082319c41d880b11ea23044ba897106ce3cb41a5869d112236a41c68483243116764b28c0112c10b3e008802b021e00cc2d684570cc61af41a382cf06ce0a4c34188450dca167471a893e8b3b16740ba897e8b3b1a0c42286e510722b2c2448ec71c6a24ec1a1848d83560e121b3c683108a1b944208c67110e23044ba89710c123ff45b78f750cee0e140ae8645189d0b3e34188450dca457c41c8acb107629cc4ad90e9110622f44ae896512c2449c9578d2f10fa0d0c1d58b6f00a6150c3d483d31cc904d63418839026a394a015c367021e25544c2801112ee03bc01582cf1fda175424685cc859f26a44b383490912243446c889f12820c5458482cf1c6a4aec7eb878f0b0e162411685e518ce279c1ea45118c1e19c21ead2bd0ce10f2637d89e701e23eaa1b3c36707aa004434188450dca2104633883b14e620e401980ef021e2b4c015849f02f214441e4894b117221fc4a98a8710fa2e041c083170b3a19c43038bbf0baa3f9a2cec6450bbe27621e4c10f005600cc0778ad3093e0f541b385110d062114372883913ba2104633817918fe0b2c01c8a530791144634188430fd2210463381790b1a00cc1a3834906961af44a588b910fe23b44a9863d098740dc2c386710cea183c2418e71111a3a3224fc013002a1754762436781de043c0198ad31de605e44a3896512ba22f4441801121d20f5434188450dca20e44ee884118ce20ec539802b093e21f416481ff06ce18f4419449f9082319c1a386bd0c7a19c430385d518c2168a1eac0111292043c4ad90ff01de00cc5698e530d06210441c884518ce277437282c9002205e4460888707930d9c31e838103fe19d40ae872486cf03bc0198c2b0d7900ae008810f00662b4c2d680ef0056227c46c890d078a25dc4c289a912aa266c4b38179091215ec304875714fa34bc2448755101a1d5c3ac8a7d0cf61b9463b834905960f2407885eb0bd208c4119868f06ca086629f8e6480570044087803315a603bc10c802b02f20d9c46a8909130625944a9899909120d24341883b108220e44228a7318ce277456586e51a5e0b2443e83c90692235444d8675070207fc39243c9869212246638dfb06c90d9e27c8683107620e44228a730ef2277437283670c7a04244bf8961120223344a78893031e0f221b3c0ef00662b4c01583670d790f26244887d05960b243e8903701e208c410285871bc60bf21b3c0ef006630aa1a1c683108a1b947fe8b6f10762b1c304859d0c26457c41c8acb1082319c539848910fa300436786451bf62702015d06d0026005c00a92570d06122401587dc8433221c460896d12b625d487f894912e21a042bd860910722e044ee82cb0982130c10c42f992ca0d244a94215807600dc43588c4831f37ac4a74135a0da004c00b801524ae12241e487dc821f0a6c07782f906de043c35b8078821f0be41b780ef021e198c0098134821f0a5417c810f068e477c10a899b119a253c449893b0cfe3cac41d884110722b2463389dd13e219d41648bfb031d08560878215205e26a210ac10f05f2208c00880ef068e0d0c8ef84890cfe2cb441d884110722b1c5398c6713ba2b2c1b3821500b63b1c1ea8e511b4e19d41648327031f07fc738410f85f20d1c08789a9133619142bd8609052a255446c889f1282063c7a0878d10420c9c1948e88821f0a5417c836f002203bc1a383430cfe2114372883913ba2104551883b159229cc020849f24ae25fc466894f1332224c49d845710fa2fec32289f1021e0b2224fc67f108a1b9441c89dd107629cc563834706ce115c1ea89831b4e254c49f887d17f60c9c75f8cc713c10f5679683a505460f7487d83d486cf0dbc88a8013002e387c62c87dc86870bbc3498977110e23d44ba89710c123ff43408841108a319c3728b6f180a0a9c1c0867702ba12143c042f980661af43318be305f20a842ea82951d460ed45f342f980661af43318be30c7a004407781350292145414a8afb13ea0e241298cfd23be23ec8428489005219fc50a883b108220e45398c6715963b3474a8ec7042a37f406180530dde1e844f38efb076108568b08670826b198c31e83c5002e005492b87dd021318247ba40ef810e0044077801f006636ac04185d7143d03be363813505f200cc07789850106021c08492a70cc21994018829f178a323c22087f30742127a084c0ef026a2614084866119520854312907a842b03bc09a8985021200cc17c8011010608541b38b3b09b211041a184eb22390d9e09a80ef130a0be44b38109042a0a1e4cd83c71346255492f82030ee2282c56f42158cc232a414383df1cfd042609a82f912ce25541a4803301de26140418087135208544d185810c7e0c1c0848a5f078e1ef2183c01b0b5d0856041808704290be614d8135006603bc6938985010e2f8c04182a10b5e1fba09ac6c706ce00cc44c81350cc24a9c17c86f11952) (q (ReplayFast.packedGroup 6 0x443d7837503262f24097828d8c4a49942cf8834825f00444a4895b0d0620e44ee92d118fe07e42e885cb07e60fd4094812f056e05b2105c67f10722b2c07e883b14e62aac4ee823505921bf410585b50f9e399213ad12d1e9d08d61a48784843329cc555890512c625447ad899714e621f42448d2f04320eac5df42198e12043a0a2c97323ae256a049c02101de00cc008809302ce3a5c32f8427139e146c06e814506ba019a0b3c21902ce0f12049c6c7004203bc0198219012641b40b3c36f02cd086632f8234812700cc01080930d6e059e2878a18812700cc01080930d7a18947a885ff238638ba049c03300420864077867f10721af404982350912388c2bc8b808127024c0b3807b046b109c4e78bfd0d420904300421981de00cc00882190cbe33dc729808b054201f42878a02843300cc077801101261af47298427139e146c350830c82cf42f432c836f00ee109c513927f15e1043e37986ef0da20f240788eee80570d140a4801d15f50086363810f00220084015829b0129043e010802b002200cc087803102ce25b44c18981106225720c0c15d215d059e0108011006600ac161810f0062059c077818108ae086443c89650526242433f883b14e62aac42286e51082282c5648ac7042a24fc5ae831505aa075c11a85a7074a0a3211ad0d5082e206a10cc01100560084087829305a5060633386bd06e6441484a8e53002621e43ee4167806603bc0b38457002225cc24489a112c6234448280310cfe20ec4208839108a319c3728181127a146411a8219060209d435e834710e619c2180c9f50d4221c480a427588ea144a10cc63d0c8a1af41a388450dca20ec539821906c908d6242860d0ced086642286e50919060656489a1054e38d4180834b0ee9059e33392a300f5043e14d8021805600844d189551352043c09ac7ff2219043e00889a3130a49bc4bb405f8cce024c1e240218056004401089751306254c4d0868310722b2c02f80fd879e086202fc01112ea1a0c41c89dd1082282c4d0805f1962359c07e810984160d4416440fd891220e4565805b1082319c41d89a11212235444d89c10d9a14647b685c10b1a0e6a02fc01112ea1224341883b134200cc31e86bd068e277c2d88796804300ac008802100be25744a592ad06922f2a02fc05f091219fc41d8ec10cfe20ec5398aab1072277410a8489120a258c4a887d11eb601ce0ff82c880bf221c47a88c112e6256c4a4863f0dfa01cc29f8532804300ac02f894b255a00844c04089a48e249a02fc295005600cc3418841141620e44ee805f01122b2c2f2883b14e62aac2c68c6705de03bc35480fd08ae0424766810f026a24f44988c151ace27ac1058234826b1a0c41d8a73108a1b9443e884118ce3b3422b8aab10722b2c4ee8a0b026a25442c08d6702ce19c4306860f1b9632ca0b3c683167a210a09ac87d1d9a2aac244805b059219c47ab860d0d9e014c4e08675070a1e84102856d23f639d45db410f9d9a2aac244813500b6043c81d8bc1127a02e46b389c513d504d676689511ace27ac13a888d1b7606243c1410f9d9a2aac244805b06a22704338860d1ab904260158683107629cc4208c67141620e44ee8acb011217945558ac90c7e19145a1895117f6394408489f113b104262ef903681fb2aac244866701263f1c00a8013002e01ec70f87ad0c7e160460a8d6713d62934105810e811300444b9910d1291017e008802b0796004434188391596179427c920b13ba21045058c67107629cc34980ef0066022422b805f01fa3b340848997129e24ec60a8d6713d60d44087ca0f088503f613c863f02cd017e34188450dca20e44ee88411416457c02f8683108a1b948af883b14e621f456382ef1ffa184c1a18b6f00e2150c1bb84be8113199c049925709aa01ea03cc20b164500ae015810f00660044077808912ee26144d48967030204d44a0831516120c7407e8079078903f64a0829f06e61af431e80fc863b0c541a582311faa38d207ec179062a236444f80fd0f1a1e3c3b18c67063a1a6a07ec17911b2227c1c38b73034a24ac07e829d03461fbc0a08fb5153a094c738867510421d8c15481d701c906064cd8181257d0d9e3048645046219c484e8a24859f34bc53d861283033fcc4b34089811204d6149802a8113043c00886831076210441c884514e62b246338acb0dca02244ba889b11aa24244c18965127e2d742448e510ed638d418e81d9069637347388dfb0ce9022600880890056043c01980ef026a05e41b986bd0c7a06041678367126e122462f829d0baa35f21b3c683108a1b948af8839159605e44208c67107629cc1618f230cea14441c2815d155615b40d983d51b76372c70542cf8d0620e456585e510861fa44208c67107616341678933126e21ec474834b091219d42888e710f2e120c37842cf8d0620e456585e51082319c41d8ac90cea14441678a571b660d2c73842cf9082319c3388607154620ec53990e9110640ec73885d504ea16940eb821e83031a0c42286e510861fa44208c6710762b2444388c112b624d489e8315063a19d41a583871ce215b47464135893e01e6331807881130044015810f006603bc27c8683107621045648c67059e04d40bc83730d7a18f42ce8367030202244cc8d21052624fa044c683108a1b948af88391596) (ReplayFast.packedGroup 6 0x27d440688111026094c38f87e90dca045c2bb8df720e5017e14d86c700560084077803302ce04bc150805f0206106c21182a323b9040e08180850a36052c7ec405f854200cc077802b02ce0f145f1805f02921fbc28d882f0fe60bb2097c1671352266c304812f14be4954070801112ee0dbc503814901fe18f428d8515052a24ac20586a512820c447be82270e3a202c2f7412f82ce04bc1ed805e825f0f9c1f283c502922bea015c6c700560084019812f05363d1c0b68033004200ac097829b053a0214077823b167641dc20d842323b908ee010802b025e0f848ab412f80560084019812f033b3d1c5dc8ca8825f00ac0108033010a040c52f84d909d6121a081c47908e246246544095853e2f12049c2cb129100ae363802b006603bc0108095012608ec0188103033a365452f84db13ea0fac0cd8021006603bc04a8103033a00ac0498b5f0476297c16e83731b2a27d412983c7068e05e425e86a909f204bc8ba868110862afc08c88450dca1fa441c89dd1082282c55190f105aa1924325914904ea492c2bc8db70db61f7c2a981810add04be010803301de0254081837304760d1c3dd4103806603bc010802b012608ec018809519520adc09785ab183a168c16e83b5077e073c8b2929d0ab240c429281031d7104be010803301de02540978163820e297c1eb9164825f00ac0198011004203bc0498095051a381c546842901c203fc8ba86811072210c42289dd157e1b940b1812f172e153a097d0ff025d0a3611d802b006600440108ca90c7a03bc0498095078e0f5c16e91750d0221044228a0b0dca0b5414642dd81fe3cba16ac2d505ba29942bc9293031e4b3216ecf5b21e10b564b089630af2299215bc5f51cd10a364b98ae112e108ee01980ef004200ac04a8199a17a0674456402b804200cc0778095028600ac3634143833a06640a18a5e805703bc0108ca90cce00ac8458a5f046b0a7414f908c805703bc0108ca90066199c01588b701de008465480330cce18f4015809507ca381c546840b233603840cb85150d0227d4176883b108220e44058c6713ba16745cb80fd92a61a744a740958026337a049cbfd0c5a090415189e5146900ae01080ef006600445f18095012600ac66f409586de445400b8558812700cc07780211952199c04a81490a2a1a8428d919b15f620bc352831104be16a411382dd151a03fc070840b00220a5431e8681012620ec421880b157e1b042f786092562458204acb871452297a049c033004203bc654863d0022394c0a4829515f6146c28a882f23361a94350831104be16a447d40218066008404981750042024c019801101fa025407786c7217a0f145af83470cb2259c11a91752136250211ac28d133508565648d20841729cc5648c63094101e6325807881fb03f436341d183a2085a0bac65f0d7a2ee45af915681fb008407e865f006605b62138e6a825f24d4722891e81fb0084019809301de03f44ae812f028a00c433f883b159205d407e8021006603bc09781451302024c018895d12fe15e4008896d05260e5449b412f81fa024c4ae80210066252c0978683107620e456489dd18fe07e40b6803102eb30742d58d7f126d05b632c8d86825f03f44bf80330042024c077906d0cfe20e44ee91af12ba42f45af917502e903f60108033012603bc09780fd0022051460e80310b56075c0b686251112168a0b6c95b209224d207ec021006603bc09781450cfe20ec539816d15562b24049820b0c7a00c410a80fd07d2459407780330022004c00a8da10433155c5e240fd8cfe20e456580fd1082282c6b3848910861fa441d8a73002e08640bc83c7178245242668ecf0b79085601980ef028a0a4c7d8416d825e024c008829302d9082e01980ef028a00c400886bd16be44141b983e900262f1441a8da10aad051685e865906e601da097c0210066024c008812f0cb200c410586250b460e94341883b14e62efc0a2420b804204bc32c80ef0022024c15b82150cfe20e45658841141618f410589511f8e253c07e8b230af20804244867f107629cc4a78d2f02f223b45558215108a1b944e086fb04763dd41c3861b03621b3a10ccc61109d082e33f883b14e62aac11a848910722b2c02d88450dca27741a48c7f22be082c2858205043108d633f8839159627744208a0b11e2258c07e8d67046a315215bc0110cfe210450586590c7a221c47a88c112b625244b989711a9216dc1e786fc825f024c01080ef006618cc5af812f056e00c41f48835012600cc018848901de0dd4798851b02f20d1c008867f042a20ec4208839108a29cc5518acb0dca0b544768951128e253c07e8d2f0aae0114789836485ab00440498021006603bc798867f107621143728839159627744208aa3042a00c428d8b5f068e457c16a820b01de0dd40bc821903763d8c17442d592c6155c0228bcc856f024c01080ef056e189441a859f24c50ade0978021012618cc1a382b70cfe21143728033004203bc049837516be0d1c04989471c6a45d449842b78d0621143728839159627744208c67056e31fc16581f901e217441e38e650e86331c1c282d38ada19d215bc683107227741f884890d0620ec53988450dca457c41c8acb0bca21f4555884115460f1c73284cd01d603c43a1855d03fe1bac5bf412f804218cc0778093068e)))) (q (q (ReplayFast.packedGroup 6 0x319c338863d00ed01be00b8015002601bc83e84891ece136a285d0fd0941136e01883c500de41f4343883914ce142a244c031078a01bc607907c80df2e1c00888ff00620f1400b801500261a1441d806f092241b4245882d008628fa037c017002a004c03787cd02e715e43cb406f89b60a5400a8017002605cc416801111fe122c01883c518be0e9424488190cfe20ec760802b0c4a14fc2d4806f085514fe3128e5689b700c41e28015002e004c0b9882d09b6209400888ff0916317c1d28293002a005c0098173105a00c41e2867f1076122440c801111fe2b24245929b03ae1e5c2c085a90c4a00aa26dc017002600543db803123220f12244c031078a005400b80130cfe20ec54c91c7002a005c0098173105a004447f8031078a19fc41d8a990d3229cc7ac815f0d2a096c3c387ad0916317c21e86ef0e4e1bcc3cf87950b1a0bbc0c3838d076105ce0b98a170912005c26d832b1b5d136e0188b59078912260188c74831320e44ee82031082282c2dc82cd059206242c185bd1d4e2a8c07580f110de279c7618f1282e7005c00a801302e50cc601883c50d0620e453386a9091244ec00b8b110661122600b8015002614d42a084da8153122c6cf403d9f1e15246b64031802a005c0098043007a00c403d85d709121122018c0a9002a004c00b8043007a1afc50b8489089217643e68e610af21a545de8853074a319c0188400891302a40088017002a004c29f906d11fe14dc24884f509de3f0c4168629162a153a054c0150026005c83e848900f6191c0098015002e1224054807a8913175c75140a98a7e41b483e85410b5a1aac42f87f50aa614fc8368015002e004c021803d0cf21224248882d0f6a13bc22485d90f9a39dc0548d9c8aa714fc83685410d56217c42e89bf160e1e5c29f906d002a005c0098043007a15e492b85d9089213d42778fc3105a2f1c5a7854f8e66209229fc4e9002a44a2299c537188914662458bd7203514563b7878d0709143e03082411fb903be24980ee8a17005c00a80130d5e2b6c29a84db8ab241b226bc4b7089e2faa203c44908de101a26ac4d7033e245a266c1e706aa2c445ef885f04e607ec3fa87630eaa0c9c1948ebf055a15f44f444c3891614ec58a4185830a1aaa25fc3df17e21d2c2378288893f305c7e78dc2891b23f4008891488d3150429b895900222532221c1b102b20e1a216c95112b2191c545442789e605b44da90b11fc2113c298442380c214c220dc14312490fce11882f687e30c642ad43e99fea1a621eaca050f8d0f2e577885f0ede400a1e4c541161d0e6e6ed801102f90e567ed8956868b25244b6897b0d3e25bc7c78a4b0d5905f61a2817d12d90dde6ec8a6b23310d96671897c86bb0d544a6434582fa32921a1cbe912410c7653582c8861b06cc48f4301972a2c42174c53b12990b5e06c8d9c85ab3a0c28f8e3e856f186464f428d957a2562130c2a304c10a1e3b18b4712f509d62258e5c84cf16243cb423b99b210b210cc6db0f5212246dd84c70f92001c1e941a380ce2a74650419d8aca00442b54199894605f6245848912f905d6133898882db035c17284f3204a04c20b3c203143a2f820b1c48b1329046e4ac892f02c60a5408d896a82c70a546ec414986aa051e5898db910ad0516008895e8287124453a41418d6a1adc0d1403f89b213742af8561015e00fc5c3866111c504be941907081bb004406e410782fe05f416540ef8b0e1e5a06ec55507be0a2202fc0110d8900ce33092a6806311fc33b402b802e004c00a87dc804308cc17b4011802200cc0778021003e00c432c802b1ac603740a2805e81bb00441ee801e80bf00840158011003e174c01886590b9603bc7f6402b802200845ed80ef0066007c01890bd0cb200ac02f8f310bae172c06e851482073ac44ad40dd81ba33b40e685fe80bf05142138cd124e622ca018c0330042004400f802b17b600c42e98a930a26146c02f92c281fb25e44ad88eb1291017e0088021003e00ac01885d3152600cc289851b01ba20f40a091e300cd00c60088021003e00cc4e3802b004200c4008801f00662ce4234805f010a03f467d8afa81fb0f647f1405f804200cc008802b08d22ce402f8031010a2f6c00f80fd15f604cc0a3807d052e18f488886b323de219c2e7895281fb18f42eb911107b20e8c1ff840b09ea3ee412e876d0f16040c7ff8853101e3ebc07e8ba31252288c492410392ba25844b48d5117e5029e71a8930812b2a7c4bc405f804200c401986bd06e602140088c41003d00c6018802b0042004400f80ef00661adc2eb902b167211a46f64031804200445ed801f01de00cc35e86631452004c00a8da10bae0862015c6bf00431b1c02f8033012a05d404a805f005600840778033078a058c1e28967002225dc4aa803114be381c07f8429125645d48cf89408063259c4aa80a700620f1400889770692040c481894105ba36fc495410392ce0a1c053c1990789025602f80210066029c7a38ca9033a025416b8a5e812b067404284710129029e015802101de00cc1e281431952199c053810714be0a7414f8e4e814f00ac019802101de0f140a18ca90cce18f44d4805f0206266c1ef8a5f1c0e03fc05387f30a2a0bb44fa410392aa05e4008897711b2227c16e83df1256297c70381b301c2029c20585150d3a) (q (ReplayFast.packedGroup 6 0x24e42a2895e822b1aac6819132820b2f0c4c640fb851624c201fc6250d860a7c23681150bb2041434882e70c4a45ec5f291cb0c0e22647ef8fd310ae1b9424488510ede03f422a8aed03ae169c1d28bbf235e21543f488cb01660d042958d090c4e0ed41ba80870cc210ac3028245050600fc15286bd07de03ec29a8f35025112264a8885b12c50dd6244865f0d7a0dd4798819302ed197e32f82dd006111b62ec810508d904563548fdf09d20e6c27a85d9053e189444c81050c0e0454236c2a11af60ed4151411588aa03f408a9298853f04142ec829d1af60ed414f807c85b306cc496429990562142082c297053201f4684810501ae0eec12ec4ef096d0416450862511320a5c14c807d052a0a4c45686270c0e0124082846d0bb20ed46e1411588aa04544b489a5125a0b641a4917c822b1a54475885112be258c48e87410ede122c1018223059a045425141058d520e6c12e84550946009408283a79176252a082c105117e251c4ab83a712a122fe45f8629123922fe4758a36820b07b408288bb930e260478a895c820b14dc47e8993131a248c464810512bd22de4bc895b20ca247a22ac7b9137e277442884550d2a0b62236c28f08da2ee483148b38a922e42456c6250d851fce14f87f29133189405847f3853a01f23f7c42905470a8415141cd84c60732391c7a307a519a62bc8d928c6f007c6ce8523077a410a2b3c9f1166e3e722abce9d0a4b0f0419ec6a11ac22a720fac33d03e9148e27980810a3e3a0c06992228a37079c5d645138bae2b5c35f87ee88d3175c1ef855715ad08d62768235137110762eb814a86d306c42ba433f86aa2bf215fc0810d850a2e1aa8944847724641e5893683db11a44a5414b8fe62b5a06ec0810163004436140818296007c2eb814b01620afc00f8011052e020414980db87b23c32058c0dd01b6148c29289f50296007c008828b0ba618c42d181ed009202c43e4833e81630044058839d25420a22058c23b00fa02c428d433f8ace2ac40098d3d0512172c1ce9165042d036e06d80dd8296007c008828b1e7a21b4171837701ba1c8c8918a8f0b1a24cc44188bd12ba44e409385411a9903760a5801f0bae03744e341279552463a06dc14b01b6004414583690296007c09385d301b60cfc5588512867f052c00f804900c60a3c5f880db0a26036c71e819c824f00440a5828b0e46049c0318c9d22a1049e06d814b00220a2c1b440db8022052c00f833f024e107406d86a70516020464c433f81b6052c00f85d300220afc8a8841d0101036e0a5801f0022111c09385d30c6e327434580db057f052c008828b0e45049e0938f7f0475049e23a8669024e020c7bd414b829613bc6ce426582e2099415f833e8297052c72484ef1d05052e28f84ef096243040a583b3054201f2446c2030c8e344a444c35504e521f649f8e5f127521e64968b4d12f121ce32f8661002521c64ba8929131e3e5449f486b92be256c48e8f95126521a63448f0c90cf103c81f473386921cca427c53b12dd20d64c6848b12e520ce4c48491132920c64bf895d126e29444c0482f92e2256c4b98a5112690a364b5828d125d20b649c848b126920961a7895e904737e449d416382c625ea40dc9532036263a40cc9810a922632409cee1131520464988869129d1fce27485d707be271c23d84d48fdf13a42eb83df0d861ad434884df2116418407f82e68fbf0f5c27589b88fbb0d2c1a6831720d1092e14b824a843b0d243f0873d0f122fe45538483090a1c5c37589c1008e07fc10e41a98ae206a42b747d1a30e143c23a8ce08f9f24dc6968541002225123e6c01709b11f2627485d917e20f7c718846f08911ef61dc85a88f773f3427f47b7815a336467047b5852e0a6403e47af868e419a3d6c0110a591e7e31892b884970a5414c824b073e01f23c3ce5517b610ac23a8ce4834717640d142a3854601f23c2c5a30b4a02b441f877599c211d42ff47598de637747a1474b8c92454c337437d810a0df21d4c6cd07521b3a3a1ca0d17c11cce78e82c88e4b17fc23a86028e1317fc302844708551bf669a8b108de3408c559411b928a1bc4149811a85e706cc4ca8d1f0ae21f8c3f687950dca3b7c5b982f31d59046e08d89888de325142eb8f3d080f13a41ef8049080e1722360c57909161d5234fcb1512411a763238fbe8d3711146f246678eda1f1c8a290188c672b1c5398eba8bdb0dbc1b680128ac3158400940cd819a01f22efc9a712b2473c4b545cf9daa1a522d7c5831b11167e1ec859d87660ffa26ac4dd09aa13622b5c92f0c8224a22b2ca630025154e2ea8ab1122d073632c81cd1cfd06860d08b5081030a5c14c913e80ff12442a9407d80fa020403f80128abb261c49089370ab72c4c7bb88c28ab331e45cf45578c7a335a0e5c1cb042d15567c58a4b1f1d154e2a48b0d1f15153e0f08005117e0aa40af8d54839b07343024489a17615842af848889b700dc01c8451859a22e21e2c6ab04f21aba1b9c37300250df6043837c866324a44c7895300f71244622407788a212c2037c0d713a5015e25884b508a214ba021c96f178225f2015c4e507be175c64280179a2e112200accbd12e1004e0098015002e010c037807b0056495c2ea8dac8057005400b8013008601bc03d8057066241f473f802b0c1200c41e286851082) (ReplayFast.packedGroup 6 0x24ca1fdc3fb0987090c4ad8115028a251c213891d09f204bc1708933225a21ac220c0c114f10fee121895b091613e408a8145128e109c48e85d70d2213a435f8d1f07f5109e171886c87f705144a3824312b62c54213412f828a251c121895b171e24741fd86bf12d60a4c499812f0986257a097c3fb022a175c0a28947025e02021fdc1150bae05144a38b0312d600444af8969171e2474121895b07f62bdc804893287f704542eb8b0312d600444af89690486256c27489b912ba0f2e19287e2825f22643f9812f0b490b561ec87f2828b04542eb82d5123a0f2c0a2895c87970b54203811485ab045416a8f3d12650b561e582d512d20b0c08a86bf12d60ddc23443cb848643a44ae82d512d2256c44188f1117a1afc4b58aef0a8213346a642d585aa272c4b042d5854e472c57681d70b4a181c12182a723961a6442b86e510a6319c4ad8bcf01862bb444188bd03c6051c5b5835113b1090e1fd8049022a11341fd804907960fec485844112be090c42b88bb01021fcc277842905a9090e485912d1266090c4b48c51117511061fd804912c2110408a82d110e91106220885710ca22ec08a85d70056172c35f895d0c7a3efc4b548bb921624cc58989688883242c49988bb04871b941fd890b12661afc121896b06521102226c5d309de0f04202840907ba11321fdc11507f60b8c43a43fb921624cc1fd896913962f3c0c8896087f7045435f896b06ee155c1fd89d08aaf13cc2ab49d1928e0d544858933110623c445e8961225a222418983270a46257c80d853b10c221945ef8c670dca07fc3a5490b822a3cf448549cf86a6069c1c2490b92163f3c14983cb928e247408a8145005625720a2c3cb048a0512485c8750229238e170887491870a5c03e4827897212c424fc4f3204d110648e81b30d5213bc08a85d70d8621d444188bd009200ac4ae85410796251c1708933093e209c23f84410aea19d416a87e50c7a257c58384911971209e08a86a909de175c361859f2151127e0d9882710521fa4372857516e63ab41938cf087f7120c3268c6b156904561fd895b11c6247400f895f093e1f944df87e3153206cc3ac896b022a17642c686bf1185127e1fd801f12be238c48e81b30eb225ac08a85d9110622f44dc85710aee14f435f8969093e1f0c4df86e510a247347cb869915ee0cb466d8946893f0fec00f895f11c624740d9895b0ae214dc4ae857708fe04542ec848b10d612841d2849e8eb314ec56a875891c7045447188a11265238e08a8b8f128e17641fd895b003e257c2458963054e003c4b2803f0f0916de2ec8ae887f70fec08a846b971e13bc1e085d90092118e204840508d611362268ae887f704541fd84ef10920f042ec8fcf04eb1024202846b04ea0a3a1fdc963128e0fec446896a87f724cc08a86bf12d20ac65e781918166304a08ac463123a258c4b082b1022a1afc2db89691176251c63c919504062144172874107f6088c022819088c7258c4b082b102221afc2db8969128e31e45dd82030de2214c0f2923511c50ac64b5811512c647ac32389690562257c040851f250a118c4ae84e523fa10a43f9446392c6191c942811501020a7428f849d12c2220c47888bd09de3674741829307660334499912d0196488c329891d06261b22158c96112c625ac29d86470d56217c5ec886118ce218c3f4896312d6191c44188bd08c5045600f895f121625ac158891d0a7606cc2b887e114ce045234ec69d0d831b0442f42b1921625ac4b1896123ee242c4b18947056247ac4b442b185260ac44994463a28e19c433a8f691d1a118a091c537024631e2485c95b0d7e25a44b189610af223c445e8bbb24f22ef4428885310ae0eac5ec8c670dca19c4485864b0c92251c1018b6b256e291c56f49b989ea13a448e8c3b12b926d627986908b6716cc16642b192c6007c4af86bf12d61d6442f82b112c22e3c44689468eb314ec08a42b192b604444b185790b1a220c47888bd0fea1d043b18a3117a63afc45f859905621d6245dc9cb12d11e0e0f088bb1df505160a2896a8b6f1e0c21389610af216b45e98f09177625a435f89670bb619fc41d8841158e319c5518a0b0b3219d41128f910b6d1e0e008895f0d520b0c4b08579110623c445e86490c96242c4b3867f108621143f486e50f06109c1948f55056e19b437d853d23051e0e1c0838702fe1e0a485c9610d7e25a44e58427852624ca1fdc4e90d2224cc4b08947040647dc4b586bf12d22eec378813f03ca192c471842707f642c2471c947110622f448e8c7910a6215c467cc670dca19dc0d69052919713a402485d707be1f32461c96112d2122c80548bf81760ab245dc67914fd20ae6f785970b2a07841d4474b96d605740c086fb056e19da32fc5ef0be219143218e9087e716242f5435b8da21b34629835b07e519460cf90748a5736dc659448989261942236c57915a111565558d3087df15e43a5413f8af204fa18ec2c30639073632c81cc86eb037402f41518cb217f2067c0111a8d01f6067807c8197032c03e40ab815601f2057c0af00f9026e04d807c8037006c0a8414f8036053a086c01b0219006600c814e812b25cc4ad8e2701290d061ed84eb09bd0a9671a891c853f122c21c8c5e851700fc31286c68067021c041819d00650a0e4c98537130d091624885328253))) (q (q (ReplayFast.packedGroup 6 0xe945df82a301f9193e4e58f3d1272193c49f45518a361a4c2ad851910363cf488884c5139624e4411849117d913164c58d4f0aa22662075c2d51112146c2ad889b002218f407589290cda248a075c01101d606cc122898f0dbe214442a84c518f925ae0438083033a3bd244dc95303da246c6a286de91133a6428d42d58a32233c31e82d50b91146e2ad8519041a20b428d889b0d7e26ac35f890b10ea0b8482a894308c622244ce490b884e24b4484c28312f23d4c572489b841a20b428d855b0a32347c213892f113625ec7a9811a9137083428c8427009226b443a82e11bea118c62488899fe60a6c08a482d802202044d9451b8ab6083428d883309221bfe35f89928a371bfc35f882d0ab6146410689ad1a3e31242bd86090a362514146cf3d052a0a32416c519041a18f46b183d90d7e20b415382a322710f561ea8e64905b046c45089448dff18f428c855b1356264c14186ff1ac60f1c26387c70f2a13fc2f18776903713bc85246ff935614644c989570dfe250c79e824512591bfe1538de08cdb182c327c5370aa1193636f83308b9f0b8c4da456b8c1623aa2adc41d0a33083448585190d7e20b228cc55b0ad62d0c2e789cb0a31173e106890b002215ac45d8b428ad718fc467856b161624a22b5c20d121604442b581b30c7a15dc2b8866d0a6a1a5435e8857068e38b22b5c63f0fda1b94494856b19122dca2b5c7e315322c4c2e7455b841a242c00889a1131a182c2b589270ab606cc4c085370ae21f8c54c8eab1626258c2e7c295168515ae2b588cf16162d0a2b5c9a10c8619144688905041a242c31e832b1626051c428884b10ae0d1c3b1877d0dca0e1c0d881ab18a6234448288970022263415489f103b21af443384610a6a13fa2adc63f124e173c2b5855b1685173e4678bee8ad70834485863d0c7e249c30582e112a215ac35e83471d5a309c3c5456b836618fc46888970c8a14d42b5885510ae1fa43728b67070e2dac0d6906e8ad718fc9404519979e06444dc44c5868e1fa4262444d827a141a13ec48b1d81083658188cf0c82020428c827d0d52173c2b5881b058632ec4b5853b1212226c46a864d0c9e16b4024802b09de260c57b8df5089a3124106878d0fca217c5b985750dfe40845c9420d83ce12443a08b071dfe087c074820c9037206c90690d68b9f02044b586a904fa233c28c853b0c9a193c320863d136a0b8c17289531bea22246e385cf17bd1466040896b0c9a193c320827d1a8227444ea8983084e14ec245890911aa206c4a9920d10be217443185190aaa2c1c3ca87e921fa39d40798d2509fd275620e827c93a302044b58d4109161904354856b197614ec2b88b150fda37d4372829514d23ab2444c1e71212226c46a881b12a6483443088651112319c37283270e9525ae320898e919f233c2eb827c919f25ac35f88ce9373265c31f899892d7175c485414585ca0512485cde9134d233e2ec91110bae20b44678999134231e442887f5180e24fc14985d7134217644cc8c7910a2214c6338bd90e8243545de83a512a6080c2dd83c70cee088c23f80450d121002467c5d92222175c416863f0c8a265c63c885110a6215c3fa8c670dca447c7fb8b4303ca0a4c4a888d1112e19dc5b58e7103620cbc1c3482d934a18fc4d547af8ba6168a378c4b70c530eec3da446387821764277846283e314a45088a9d03e21ed41dd85a88b6714dc70e8f88890314e4240856e86770f7c19d455380ca18bc4fb433b8baa17340e98f0c8567375427580ff0aa6136207dc9310a66250407d8939119e14cc4a0833b127a2464159863d12822b3c29a87af0d790ace4988203123223a443d88b50d0a210441c8a0b13ba2f842de8cb10b0616cc16480e306a21b341598ace81f70cec49e85331282004407d903512610cee29986c70de214cc4a08919126218a449b80eb067518a634986f109f214cc4a08919126223a443d88b50c5206cc833868306a60d441a48841108621146338aa30fd21b945b9890b12d6057c37f8535190a24d44168a1492d71e0473890050ced242e1ef8a4304b6095c0fc86711cfe18f449f8e311ffa24ea314c5330c522502467c9451506406a378c533128224e4008862981f6419c48c453385ce14cc49889190bae21d4348893509d224dc3e786288a670b9c48c8931119e007c49c882d0de2305c29989368de324f448c86f11261233e498893d05ce246442486f19276080c43d88b523ee251435f894318f21bc430b885310ae079491a88ce917746044ba81470656263c34c88570dca0e1c0bf88510ec6212c24588d51212226c0d88bcf1f4627c45c080bb03b2160c19590a30d9a1cd416f488382e20c42435c93d111a24c23c8c88d13411cd632587348e87255c4d285790e86473a017c93d131a25cc01789268b9f07e463945c3924603044b7459d8ce215866178fbe8aa312442e785e317d9152e706879081d312442a580e90995130e1eb859c87f7157c2b0433b86761a12121c491170a131a0cbcbdb02db2a3c08a414f8aa2405a0a2c0d509e605b47a44019828a065c00c4145a356065c0a7412f8ade15c421d8b48814302847504115822a175c097814512d22eec34a88550fd2090c4af84c313721a42121c0110d86051608a8145128e109c48e824312b60fec4af801112d61074149895d0b86) (ReplayFast.packedGroup 6 0x227c4e14785802223221c7c38f1ba11dd61d88d7707a51cc633f883b14e637f462f903b1e851bc61d99027096d1b2600880da8d77120c29c856e863f0c7c11b469f877a3a3a225c4e321623a1c25b88db009201f403383d708951a261c684148cab19fc53086768bcb07c43c945618c0e317228dc63d03f2361a25fc3d31aee0eba210c53d1ed1100e2bf8b80877f120c321889086af21143728ab91ee20d2c32282310e61077e0ef86f285ab032c25b4289803a0b52072c0e500220a24361851f1d06099435342f38022073c0558e830d850a2607280ad0842004436186890a3e436c86f821d839e4a320a2c6ab028a1ab20c5d1470caa0d5c400417582ea204c40c85490316264a106c9ab001e255a0d1c8bb1319065e17985a4828b22cc1ae41278d8604862ec80db024e065c0d18361028a08345c7812110d604845c7821d05121e444a94121982e1764090421d92920d54446846912e5083660b829b05cd051606d85d9024e065c1b0820d043a1764093819706c2036c106814486c316ac31282f3907e168c3ba8602828b2e3c27a81971a3e049c2ec80db137a217c42e886310ca26fc3b1876f160e2f643ca87e90dca0bcc186893712fa260c0a285a0861b2efc1d2856f23163992179c17d129223d44ba8887118224d44b6896f06aa0b245fd84ff13e207fc0ae8866850f217c4df8aab1a99087668f817d00921aac4fc821c84e71a7c49b421d8d56217c4318b070fd20d0c2b8856f098e11fc1e38403074a128418641a3824e05b20cbc197024f176414a812712060202093c5d9024e169c1da87b4824f17643cf81a302a6075c3da82930bb20a5408d88a10092087406d81270229087627483d70f99049e1bb812710be218c533871f0ede2c1c3f4811925a2179468f8d530ae20d0c0d9891b043a248a08dc5ab0c4a032605685a319c20efc1da808701920b5206dc0db0bb2046c0b1897b06c2168c2d283bf0d8609cc450829521b601244978115015a0bcc6f284e90f9909ce06d85d902360d842d281d70b460ed41df8163128a1e1c08a8785062a09cc00f8377084e1074143436181b622b408d41638bb21b0c3128ae881b7058c277899f01b6269c2b08945097e045414d836112b112fe2b08a8e82c7267c2b080db003e058c4a284bf134e15e40f389591702080c39e821e85a3146c63c40db8bae158436186bb10ea0b4454781150542036c15142d1a1520b447e446bb883a25ec2b08945133e079c48a88a711c226241cd82870222109c4ac913917b6265468f8aff0d7626fc3a087631bfa2efc10f89f103f63d0a35dcaff03ce229c470878d0fca2dac2b88bf9090a120c35d832706fe06040ff8ac5043d1aee48a88a711c2375c1c0820b06a21cfc37d86e8850f251449786bb17b6045418a82870d911aee1cd8d1f22e1193e1ec82a28ac315842efc5d70acb0a4c6b887b48ac3267c48a88a711c2269c2bc8293052a25642ef837704061dc43b78c671546282c3c68f9d0b762f8423280790e95112e22584008a37417442844bf853644e2221c4b50962034c4e98ba88793035437843618406079c3348dde86830ddc82c413189da3edc15083e51dfa2cd4786819f0d1606d42b281311eca034c4e9430587760a8a16ac5ff0c0611d421542bf8ac219d2146cd1502290a26040811b01d60a242ec8b8f129a0d7466a810503f2173423483c7079225f2144cb8f023603ac0a2853b0916106442f885d10ca1d8c3ca86e509fe3b0444b890511a225449048cd503fe2dac7ab8b6510cd051627a85d9023614ec24582a701d639bc09085450d56045442f885d10ca0a844df87951af6140c27f83a5177e05144a5412187be12fc144812115620d020a2c76f09b61b943b187550bce0d8419d82a7236223e422189f116d6219a08dc28d10a6319c4d680eb023630044cf411b8bb20afc74c89b302360512146c2d50d8605164bd828d060a269c4d680eb028a146c4cf88490aa30494609451b8c123c2409f8c81128913162ec83c1152a04947924145828a1312182c97b051a03ac4d68049060a13164a284631b810c1614a829306090a364bd85d7010226b4075828d083a20ca146c28d09de429457b864f133d0a3620e89891a3e0a344a28f0b133e21d42ab82e685ab13142a8811b893a046c35d899f135a18244d3816301d6146c78482d48d77046c24e81630d76347c28d8b8f125e45c417985188d771274274851b15ee2e3c8b8866d8a6a1aea08dc0eb135a1274336899f0236208c27a8b8f10da20b471887c907be0484144847b09bd20b64c48d1f22720a846bd8f0d074a0f1c1ea482382c601248b887c91a3d19b608d864f9e16251208dc2a71e7a046a2a8c9ad0dbe20b2262c49d1db226b42ec849d01d6058c26285d70a3729c44d34519852a0452262c99f0c12175c4d38caf05ab0a4c4a240eb8ab60834075898922ba03ac2ad85190d260b544a584270526157216ac55b01d608344c489830c161464467863d05aa23ac08a896b0b960b0c14b821685ab156c07582c3041a26244c1860b0a3218f449b89cb11d625fc08a8d8712d63fb2075c51901d63cf444480110a361a4c467855105aa181c30591111b4623cc4ba42d585aa222400880eb0aa2146479e851b0c9e146c44480110d2a21444df86930ab61464467863d098a358c6c38d7907b2)) (q (ReplayFast.packedGroup 6 0x82a0c0c0350301148602080350a411e1602087c08f0300d45d04767806a3562295c0410a551d8601a8d4a8e9f00d43f546e980821ba2329c041006a194a3a3c03500821fea3a1c03524051c6e0208035245d1bee02080351c311bde01a804118a91bd601a80411aad1bce01a8c868ddf010401a8af88dcf01043c046dd806a01046a14461806a118236dc035008223ba36cc0350082239a36bc041006a3ea215ac03505691b5602080351e091b4e020886e8da300d46cd46cf806a37ba366c0350082379a34dc0351ce1197601a86d6801700d40054629806a1b522e3c0350d9916f601a86d08ae700d44f344db806a01044e044d5806a010462944cf808200d437d448d806a010436d446f806a010437a4075806a010403a446580821b62228c0410ded014e020805287ff010437943cb80821b3a1b0c0410ddd0cfe01a8d4c8567010442c4299806a01045a2429180822712037c51f22a201bc741428b867e278a053c11514d6029a0a4c93b129e05244ce424b927a272c4d242219336268c2bc86dc83971d0c4ce41958baa169202fc6791719006600c84dc806f1ed4278803680731ed401bc0d5100100d601b88d90d0221045518039006a088a01dc3df1c62175433185cd0b8e245a01bc0371596065401d88c4806f1c6c4258195118a017c4688039006e088445c824b11623cf445a82cd0ede217c0e58aef11c1072e35f8b1311b900ee01b803b099e3e242a081ca849700d401b8b6284431c6c02f88d1006a00dc12588b51e7a0882125c24b11821c6c02f88d1006e3df421388b084971c6c02f88d10bae00d401b85cf04432d8c45841cb8f0a23820cac05f083a234208eca4f0445017e01c8037023a20e44ee805f08a1058e2718b1e80bf017c14988b480bf017c46c85ad007200ec6488681119a20ec4208839141627746db85bd09b6160431e88d515920a6c3f988bd062a0a2c4dd8a08823b384402fc11d00be233401c803500762b7c40387470441047645a811d11c2017c46680390c8e2b74505829510c2316c45e411d80be233401c803b0d7e23741488c7880bf00e401a805f116a047447086bf11ba0a64589411d807200d401d86470b7a286c111405f80be231401c8035006e088c39e85d909d2277457b845080bf017c46484910b5a00e401b803b023a236429b84d10f8e1f2c3ca8a0b15be16ec2de88cd0b0218f446a803f20fe17f208ec11d00bf00dc01d801111c2017c46c854118c9017e2d6801f0022238402f854102c62c1c3f2885f032a2fa445841958b9e2bbc45c4163802223842a080370076133a02fc03b0072017c4668adf141621842bc8c03092223240088e7b11c1017e02f85d911b1017e33e805f023b232424889db1d8d02462ea83df15ae0ffc23784d4811f1ec420a408d83da334a036c535068e42f2035c99312ae24b4122898680d30f7c159404f83e218a425c404d8da61fca020c08f0122010461a884280830104340890c809713cc6c7874f032a06d2020c11d12220d84034806b009a01b4025804f011a1b9c08e89110d52191c766881d14ce0104480812709de3a040b188fd0a763b42020c06900d60134036804b009e023437386471d9a20845ec87410b1a15e45f088ed0526010208ed1490fc61f9c54c8c6718f2240412587410bb204740e5424b80d201ac026806d0096013c04686e7011e02443c687e5104219d431e8647122a15cc29a87608397024433b86070b4904760eb8dd2811b0234486811d01d61234474804d00da013c035804b00d22784785824b120220a42e986e50ece0c5447882a105361194151408d891a23a4026806d009e01ac0258069023a2784046809107961a0c0e58841108a075c6338aa30dca19dc33a82230ece181c31e81f9062a16a42e888f1073a0a8a246c11d052a0a4c47888ed091a2434075808f06923b345fb8384891b0a4c476829511e2023c1a4888107090fae1d984b0879701b40358069009e012c02688ab1d962b6462c43618d7e2452179c6bf024d092e0758ecc823b204c125890d023a240404881cb0d02075c42085a518ce308a08ec24b121a047448880910cfe21046338ed684970474125891100da01ac034804f0096024402682f31156185c33b881f153249ec14a88f085e70474488824b10263cf402487c911f2206c47a83cb2291092e474811d1222023c1958823070d072e3408a5b1ba504762468901102618942d181cb0f3e092a08dc5ab0236047486d41cb9026123448081cb00be0d820e5c6250b561afc1f58361107e072c4f282f3024d0fae31285a30b560a5448187b6839718942d58361107e17fc4f2865d07d61fcc0e543eb8c4a168c1f585cc891b20b4486808f0d360a544788823070a0d3c419848c9047204c046878d0f1e1d04633882290670a54478808f01221afc06d853b069e15cc74d915e8d37204c2c6809111d2010439f8aa30e822b243c788211a421d9c33b8ecd11e20c4c303863d0a1e1a9c2e485fd13ea1a6a416c813011a1a044208c671546208e7668fa70445204e40985d71219204e2ea868110822a8c0208813052623b2409c5d5011a010411181f90d0a20e453389dd052a1ed447883d91cfe273448a4801876612da328c3e50ba2136432884dc88cb3ca471441fd9d4e07f456f846507a11e4e2be87968f2315e44bf478791b2) (ReplayFast.packedGroup 6 0x20843c680b11a3e017c29a8b130f9e09e429e853918f2222c6a786df0d2a1a64144861f0c3a0cbc149814d06c20f2c0f6828d099e1cd41698df6828f02c402f8537028d05362e98659217a05346b18c73199637942fe82630c0a414482f8eb2828f078c31e81470f9e0cac589885310ae319c37290410ce9051e0a380b11a3e10240f185dd1a5218f402f85390a7a11a42c68bd90e820a9c28c832d052607b41018cb106a2087c0f5873909b5146654b8b73114224820a3c4090162347c0f185dd1a521dbc0a389fd0f9e0a4c0f641e38162347c29a86bd068e051c3e781e30162347c29a86bd068e2a5c1c044698162347c29a8d4f0c2e1a54429885718ce1b9433886770c7a1af41a38b8888130a241c9c0eb0dbe41ac429419b878213bc0cd435f807e16921aec34705ed0ad605d80c30fd502c634980b0851b09e44c040e591320392144c98304f3150429b80db0022017a135c83b107216bc4ee86f6847f147c91187ef1e3507de1f08ca6835b149c508851f047e0a220c5c98718f225fa0c0d0830d0104a60f38a80812f1cd433a405f812e017c37f410597d204140d68ead065a0f2c13c82b480bf017c4c586170d2a215c37289cb12720a4c4a68295051904164e48696812f1b0c04b894d0536036c4128115012e253402f898b111e04144c686470316316c430886518ce1b9433886750c360602082c0db104a045402f898b020a426c49c410586ba238c4b7409781b60b0c082805f13160d5472f898f06ba25bc1af8a110c5a0e4c756838112460c4c79e812904823d9404b81f704d50e4e1aa878d0f121dbc5338aef0d5a25f431e88910a1e04521afc0db06aa0d744b7835f0f1a1e243b78a6715de1abc4be85351b2e2fac4488efd073a341c08a435f81b6017c4c58e5f131e0d744b78ead0702248c18984f322aa488a1aec0db0726253424e835d052a04541af817d08123cf4455435f8726253406d835d052a04541af88ab1e7a11a4491897d1a3e2af21aec0db07260d740828519129a1274234817c8c4f060433b45198726253449c80db00be262c094810503ce223c2668d9f0a6a347c49184ed18da0a8a204c923069e3ab43c48a67119647444c6440586521a6a1c9c0db05260a6c0944373937e2c1c1c942b1852624e213ac64715fe1d1c3a74191a1ae340a02fc67d032224e42ec88a10092017c3e283c104e9017e44680db032224e445080490bb21afc158868d00be0e940cd405f911e223406d86bf1326064449c88a1124625bc15882e1129a101434680490366176485f84a1094e1f243e680bf131a0f1c02f87ff100a201c54c87e90dca0dcc34c440583661f0c53986e50fc62dcc0d68373939e37dc2bb832d0d35066e0cd85a308120dcc5a0863886e7168c20484050c4e2da2158c88d01b625bc35f85d913262fbc4be8325111a036c0c889391142248c35f89930f162dcc0f1c31b0a310766149894c83470b241bf857683230ac4491819112fa0dcc44680db0562248c456894d0d7e264c195888f12de2c4c5768bcf028e2144429885503ae07640f180c301760d441a989bf18ce1fa4366869b0ade116c73e86070d1616920c8c88d01b61afc4c9832b116221443b182a903ae26fc0c8896f177e0e942d385a90ba600fc0d14191911a036c35f8993032222c644680db0d7e2c4c4c942b1911a036c35f8993191a0ac44b7419190a21d8c0c88f4a915b22b44b7867d0f8a2392456c88d01b61afc4c98c8d171e248a082c94d06ba0412446cb03111a2634354812708c6155c024488d8d5222344a6846b024d22ae1af8104914f0e8c151419d810e020c0ce489b846208b43e5456b9296261c2b589828a2f14d428b8d1e912333cc6cc8d689113014c3d047fd927a24fc5a187fd23790f2627983c8902b40f40c0445188a2205431148819e7e15a2437c46306e601222afc55f1a75108e032842290cf01f425a44c58d4245544e9426b8d4e09ac508441b9316106c4a7423b847624c2152c115069e391c1524373898a118a1b8c37106e502b605685a884cb09942d44859878214fa41fc0d302ed067e0cf848690672fa44924641927210a614a895e86eb03ac320408b86ea0a8c04584291c7a40a4120918704d23cfa416cce70d29190632089a890572614868853700222642411c1b1035632d41b0445f99621b4c57043938fd20c320cbc03f032d023e3ca8a990dbe1a5434c850309fe187c30e81590726117c029808e8f0f16f426a473181b6347c704885f02fa1cc43aa445590be26fc22a833e8e63036c093886b0e6215e43c3481d94221a9a40dc399103318a4396481386524982400c937092224e23fdccbf12e51e463c889808fd715cc1b047dd899e0d823c3c17d112e206426689728e6322344cb424b8496265a020c0410f0d00d601a80410e61077e02081de850f00d4143412f806a01040974735806a010439a435b806a01041ad465f808200d432f47cb808200d443347c1808200d4415474b808200d43a543f180820fc23dbc0350fb90ade02082b68c6700d402086328753010401a83a88a9f01042a741a9806a06a2333c0410ccd062601a80410311061601a80410309195e02080350cad086601a804104311e7e01a80411e85133602080350999170602085c089130104244437b80820dea087c0350082043a105c041006a))))) (q (q (q (ReplayFast.packedGroup 6 0x94047885103d61f1c3f189bf0431051e01780f91d3224c4082c1850ff903e62eb814d01f2074c058802f1d32004402f848b020a20b4428884b10aa1fd44df8b070efa1fa425184a10a060d0c746809f21fa0cc4290841a820b19640828146829b074c0178e990022174c0bd8659029a1ae40a3417b9d32174c10680f903a602c4017801100be122c0bd83a5094229cc4df87e310a219341a1417b8d26169c76d81ef0d2a3c3442a83c70fd205ec1a1420d8b1a03e40e980b1005e3a64008805f0d2614cc589832b10a221542ae89bf160e1fa410c81ea83a7232c07cce991e7a144c0588e990bae00bc79e81d30022017c24581470cc6199400982131e1a0f6493880f923964734425877d1836140c0d2820c84273a64349802f03a6175c0a386630cca004c05882811e7a004402f848b054204548e591cd1fda15ac428884b0b9a2c1c3be83c71836132428181a501c208360998140828f051c4fd41d3805e3a6435b85d7020b04142e5417b864a1f1c732410583a642b2017c105084e00ba082c02f1d32041466e8e99005e084c082412d87ce0b6c27041058526083442a87e901620d0c2b7847f1d322144017801100be122c4df84a1074a2c1c3e9402f85863a64008805f09160414058812d005e08bc4288853109621544df8b070efa1fa425185030ae20d0c35d809f02f63ad46dd8785124e249430b9234845f0a4c106c29b239904b627a812c83d7122c34c8c1b10a2212c42a89bf0efa1fa438284a3094213fc28186bb21fa027c1c6817b07621d843cd87270f56133c0cb84150c8a08bc510412d825a0a6c14991ca825b3a64008805f09161a644258b81025a163474c81050022017c34c88550fd202c44288b07137e07ac1068f9504320a0e5c7892084333994555890717f1083649b85d9061907ae1708846825b04b40f58293252507ae74c801100be122c79b8698825b3a64008805f020a02c4245869910961df428184ff10aa1fa44288b07137e2e043c88e6515562fe4700845d120d0416096802f05263a64008805f09161564428885310aa215c4df8c670fd21b94082832b1e22423a082c91910f624ec0d986171a5e15dc0828670825b0b8c55b84ed0202324c64a812c805f2e3c149829b1d3200448e688570dca21444df849d022a00bc8e58b73030a24648c088708333122c428884b10aa26fc3be87e90946140c5f48e8d013e03120cbc09f02ae04f20c2c0110bb2065a0a7c53b15aa33ca092c411081a08b43f540bf824a02fc7df83c5029e2c446fd8218824b1f1c5838a7310be061425140bf90be0dcc43140b78c7a1722035c09f0a05005e3618011024a005c05f80b7051a01ac4508199039713d475240bf802e0a342748ea5002e04941468011017e22840ccc1970022017c4bc848b016e049410689a4817f02dc4ab8125134a080c1468bef05b20b9c14a82f0816f005c146801100be2e3c49680b717de4154170894308c625e4245866d162902de00b828d2072005c5c7892d130e004402f8491050625e458a8ae4802f04944d2828d002e192432580b7017e2fbc17082ec817f0a3409280b7134a005c3258649017e13bc57b82ec817f0a3405b846d125a261c0088908816f255c05b892d017e13a42048986817f04941468691016e26944ce832f05cd02de092828d09ea1a44172832c802f005c09281ca802f267409289a503d615e4146801100be0a2430d8619057611a4141898708da24b405b84ef187e2bdc02483c70892005c831834706d6430a05bc9870506228c4bc8c3f079e0f345f487e5137e2c1c5ec81991f3e02fc05b852a88db13d4809446985760a344ce8bef05c60b8449689430eba11a44bc844110f111a65f7905509d2157c22483dd87ae1fca15dc99d024a26942bc828d0022017c248848b130e25e45f784e90abe4154170844912861d741e38c090ffe0aea144c3dd09d20a221eec28d024a2bdc63d428980220a0c27a892d17d23dcc3f341eb824a26944ce857900221aa40f5892d051213a4277828307362fa43aa87e485130494146911101d626744d286b315ee11b20f5c28d09ea1a4407582e50d6504962348f3d051a109c14089ab051204940f54281802219642e585c907ba0f6438481d185020742092c4691e7a04941444469851a1594289898700220a0c16c828d0ae201ac3f2890b0e820124231899d05121d7432c8b21043d1026008824500bd0a3614685d7134a17644ce832d065f0a544ab8203022a47a47e2432d92ae2694101899d0af2228c4a1875d02ce087c2b386490e7e1cf455190e1158e2b2451989dd0f1e301c15482ad0b760b345b5861906520e2c04e852a85e3255c08a8fc5069214520e5c957134a26742bc81cb02ce25a414a875c851b0a4c2eb89a50bb20a34324864b05db0bb414d896885db250c4ce875d05de0c5469090c30eca2b241a68aa30f16133c1128b731d850a364a185d9133a175c4518c7b0c360a6c08a90c3062a34841a6834b0eca2b24633878b0cea0e1c0d8869a851303ac3594263888a17f20f5c01100be25e4245894311460bc42898283130e2bfc0f183a5217e3fec1ea87b90f860e5c2c489dd15961df43b48bfb09fe10344f8810e83c735ec0e785a6824b3a741e0884908c613bc1768049024a20f425d419d803a0f8c44a4147833a1af2058c14710a2) (q (ReplayFast.packedGroup 6 0x299c3578cc081b317542b285d50782078a066c4b1096a0ef40668066814f029c151407580ea42ca037c03900de2552065c305141102fe34d857480df246c0f68ace807300e44ab814b017d00e607280cb12a2052c4a7819112ae1aa4037894d085a217c5ec914710ca1b9443187e905d2048401c891b10fe0364508825302623ab45b98b67052a0d6434d832912610366065819112ae1aa4037894d085a2194372886118ce2544323803912361714338406f819625440c889570c8e052c4a78121007202042778d9d077a01bc49882e71e121a4430380d88323052c0658fca82973f7c090c121129200bc17989568243253c0658949005e255c01c891b003e25340d98121052a1d6407241218072032c4a4891b003e253424589312532079c22040cb8072175c203812101961472090c12103da252c4a48039123604c414a8f53126104c64ac80391236251c1bb8190824325640f680391236048414a837721ae33e2090c03905ce21d2072c6bf12b1032e01c80490d2600bc4a480bf0ba6066a05fc0390419029e28f823f0d4609fa01cc039014e24c201cc0bf09e600e2053c0a70d1602fc42480a7129e032c4e58956814f02fc27980a70d21032e345894f03ce1afc4ac80bf09e621b44a886471e12181c065842d05ae017a065c5790c8e217c43087f50e822f646338599044a2b8c33a83a5008a30b205fc0cb129e252401789570d7e02fc4a8801f129a1b0421640bf817e21b2065ce7d017f252401789570d7e2524065894d005e255c1728931022221fc4ac82e90242253c0f380e5017e0bbc45f8131064e0ca40a583ad06c2077c393873f0e8a1e543f48edf084204f20a5c949005e255c17280cb0242253c109857f1262079c0a5859884270b944988959129200bc4ab80cb0242253c0f380bf10fe04c41938329055a22fc3cf814b1d7e16642be82b4829725344a487f10ff2299c53e842d177e10744a54131929200bc4ab8121102102fe4a4802f01960ba4172893112ae1d7c53380be81cb24c41a0894681970b941178930814f0b9449880a712ae272c4a7855108c5029e05380cb01c9029e28f80a681cb19f417289310d7e25644a7813101ca052c31e864712a2172c0e885fe829713cc35f894d05ca24c44a781e70426052c4a8842d0af247ca109c4f30d7e2564174894d05ca252c10982bf151e11fc08a859f054504c64a983751e15039627984c4819713cc29286bf0261029e27984b500220b940408523098a0c4c13f80cb0542029c0728acd102108be0088bdb12b215144a342138d221afc17289591262396c08a82130c6e017a109c94b12a22564323887f085a167442f86070262253c0f382750ca504c65748126817f2534354842d0eca2a8c564878b1cc604542eb8a010b5a044409889490916048427a894f043e02fc0fc8a49129504c64a686a9085a04c42ab894e82632534354842d18b2087c112895303f2011409885cb0c7a0512106c94f123631e442b86e50d26272c5b98931052a0e520a6c27d12ed00060038001029907be51d846082ff2114372883913ba0d4c0838382804f0e040bf83868047008c013822483d720ec56482ab108a1b9441c89dd1eae0b2c5d983ff013a39620e9c66107f506660cc81cb92e600bc88d41998396249c35f8198839717640e54199934a06cc0178973033215c443780b0833300bc4b987e315324a0401f85b6831712143d34123881a13fa082cbe9018d03e604e82ca819324dc4e5897e811f3c444924053818a18a4386402f811e00bc27480530a6a32aa029c08f052a0454017808f054e3a64008805f091603242b786bb090a03e44288853109626fc407877d0e0a128427f85031c820e3409d813900a6185c091855b0bba105408287b08247122c425877d0a0604ec27f8851137e12841c68e410e0a048c3cf83610afe1eac36e84148247122c425877d09fe21444df84a1071a1c1419181050f62105414c8610820b1c3c0cc4053871a0ec43b0879b0f421eac2678053082a1914114861f07e503e655281148193122c3f287e3137e2a643ca84a10d2a472493c84ff074a181c20580ac805f02c40c5811503a600bc1a18c19154900be0e98e990022017c01780f90316045409181050bb200fc064835e83a71a4c74c801100be00bc07c808f0162062c24582e509ea39f493c83a710a221544df8b070fd2074a091c1ef03d6249c091899683df253c091891a83d72fd449286210835074e7c484a30ae2038405981a50255062e14a808e820b44dc3b7924d082609dc8d7408f81f2062c0178931011e041474c418b811e03e474c81478bb206140758b130656214c5768c6703ae311c2d2408f9d32004402f802f01f2023c25e81471396122c4cb8893129e15645e78c8d10a2212c42b80bb0ede1d543be86e50b0616142e385bd0e261cac0c5850303a6041c1a9908683a703dc5cb819683171c4c29c853d02f7136c07b8eee828f03e474c801100be4a4c49d848b0c2e2fb2047c0f91d32004402f848b0d2602c4047814702f624f45fa893a82f7122c5898851109621544df8b070efa1fa438284ff0eaa39946fe845d0431051e0c587911e6d023e047893701f2260474c801100be122c58988510eaa16040c28982811f051c058858d1d320044047805e829b22241d8408f8916401c1218b130656) (ReplayFast.packedGroup 6 0xd843858a450086031404e8b97047e2532021c96f00be26443418841141620ec539888f09462f0402186d10376069c91c8dd503fa26320d3c4eb00be2644341883913ba08341eb894d1d2613720c8c001062e19020c4ca73158e12842538679091e0314386846504ae096c2cd40a5814a264c067c05f16aa2642052c05f132226540008939014a15e42bd80cf052626344c7894d052a1a0c3da895f10720d244ee82c9059607e48408e7f06ca0e841ce80d5136e0542052c001127202940ec41318366419c5b987b70aed029602f8991000224e4447813108521a0441d8797108a1b9441c89dd0ef22b1c1a48c7f172e02940c48599071e0e1430c861b0362208c15b82fd038615ca0c4c681107227745cb80a518fe211437288430fd212740de87b5071215cc0c882b7031206c46fb419180161cda0c4c0a509261e0407984c10b8e0adc26d848306d104c602f8991000224e4340883b0f2e210c3f4883913ba2b1c24e888f0b2a0e3c14a895f06922e5c0cd80a50ae6002c3cd8737098203b687e83ae8003265402f8991111e090c4c980ed131a0004098868112de20e40c4822f1701062602f89910d0220ec564880310861fa455f883913ba21046338995131a08fc4a6819112be15ec067898f0a1e0a8c50881891e760ecc4c7823f129a017c4c8888f09723a3c05983130652488c06989230366069c34d8cc30aea119c32b422f80be26440c8895f111e04c44b7818900be264433c8f548313181c304898f0cb2143c2ff8303103904c6341883b15922d9440181890f0604c436882b683131a0c41d8ac916ca2b1c4018783026219e4247879f0b2904c63c1803480032654076898d0486264c0c48249131603644c58a9d02a618944c78131108a1b9442187e9107227744208c6710762b24539823f129a25bc117817f04ea27c40004275855602ec02884850ade14d413a82c9068e304435e4275911e3dbc7b8845b0d9908be4c5813110861fa441c89dd1082319c11f894d064e0004242857706fe0b2428d8672800325bc4c58131107629cc11f888f06c208bc1c480010ae6099c19d817c800302ec24780010949092602f899101da26344c589950486264c13a824908620a144b78289064e372c13b4289826220ec56482ab017627c413b428580ca28441e1824d8d4e0c4c74742498322257c09882a7047e0924126883b1592410c35382850d4e231c1b686b705120a8a13ac19104e90626076898d131626540c8895f0486264c11f82a70c0e0624124898f0c1e183413a8277854e06444af823f049204c441d8ac9049a09dc11782891c6225aa144c895033a0e740098a0906de0c4c79f86bc84ef263c0988843157e20ec564819112be223c3318665002649c41c480d912de2d941ff85bd04ce05f41f283fb09c2038407f8f7d1245093613b824d00ca018419b86a7050b03643d6427792d63bd414283e509a63eda124c65902a23d942ff8249112a11c46f28ce10aa506264c5805f1322372c06c896e81db017c4c8819112be03b4340884114160a6c886894c81db017c4c8819112be265444781890d0220ec4208839108a319c4ee86e5246609dc1a3836d06de0dac40988ff129a115c16582c91eae038410480ed04fe1e5c244897d21260a8a13fc5830b6215cc337848506c103b63408839014a03b45c0869b0b62330a13bc99500be26440c8895f0486264c4c781890d022104633923310861fa4505883b158e223c13b82a1051209fc1938329051a1894315862d131615e42ca83ef074a1e5c1c782d7092a123c04d897d12de07dc50382bb11fe12e4123852f06210b5e2bc859703c216543e0871b0ae6002c26d873706c2150c87e427f8512017c4c8868110762b245638e1705ae0b644b780bb0e36262c312827e85b3017c4c8819112be0aec7178e8f13160e945b842bb8d420aea16bc19112be054c5b289d312de0afe35382bb8bfe0904508428980be2644340884118ce3ce213bc05f1322090c4c9898f03121a044208c671e7206444af83390322257c18189ee8313090c4ca805f13221a0442286e504ee06241a38380831309dc02f89910d02263c4c9818900be26440c8895f1326410c218833710762b2444782a9051225bc508869e8513096441d8ac910722d941b084510af207843a1418980be264434086070322257c3538189051109fe13f85fe8313017c4c8819112be223c31e86b510e60a8c14d8e17129a0aec0c4897c85770b741eb91070b8509de02f89910d0220e44ee884118ce181c4c789930322257c4478327065209dc146863d10e605e414d894d02121a6c33a428d862606444af86a7051317fc1208a1112de09fe02f89910322257c123868110722774447829b0d7a253429a83fb021217044be427780be26440c8895f068e0dac81a894c8487017c121422f832208ba13ac2a112bd090e5ad8990847f0a6c4af81910561069e0d380e7022d03361f580cc845f0a8c4af421b87d6219a109c4950f2d08363ef817c83c703c436941df86a6136a0cdd0330591064618a82ef032220944ca8347026221143728387033614d42b6821b0d79066e098883b03220d2c1a68ac9062a0aac42286e510861fa4447838702b627c434d856e817f3a3405f4191826247c4422414b8b0a16f2098c05f0d062642090c59117010396428884b0ede))) (q (ReplayFast.packedGroup 6 0x2174430886517b21e5463386e500b23b244b840558536004c5ed82950d7e0a8c150805507b2175c786403f810a11ec23c865b007a0152018c9d302a6189430382a1002600fc123803102f20a8c045c6bf052a2f6c14d805700ce01de1f2889480cf000406d853b0072382442f885d10c221943fa876f0f2a319c3728059110e24d44b88973021228c4323869b0cdd01663fa800109161d549498059132e225c266405980021614580835506022f7c2818f57014609fa02bc05507b2225202ac731007100fe0098bdb00021afc06d829b007227cc15082950e122204302840b074200fc1888133228605f468f85090f2a2174588403f97b60a6c01c803f0106068444a8730807f00e402c85d10e6200f626c84e109da121a009c2a300aa00f418780570c060e7c00988c71c6d004e02a830f00ae180c1cf841f0816022c14a8133104e0004009803f0c7a14c435f80db1a3e14147e686aa80af00f402a830f00ae231c4e984530c0e004c01f863d002e02c42988c1f0d91015e14a8055076612e42588165093d015601f803d05460a5402b85f7062209a402a89f300ce0edc1dd863a80cf12e42588171093d015e1518057014e09741db807700cd029e150803d007e0a8c045800100ae0a541c480130c7a0a6c059902709e6029c00b80b10232050412085fb00ce10c41db88a713ee0f1c0a28659179e24ec190893c828b0f1c31e80db0072124400b867d0d56217c42e8c1f18422c1c3aa879504b643dc26885030afe1b8407881590fd505061888603145e0e7c258408b8116279208cc013052a24dc01e84f3014e2f3c00b40a788861a9450882410621015e2778145054500660a088728027004c15184e50289004e15182a100ae00640338155007e18f414d83b7083e0a546cb88a703ee27dc8d6902714220f1c1f2801301fe28b429a81d301b61aac42f8bd902922b84125401980ae139400c84b100ef0a8c1cf9186803300f4272805700320cdc120806505462794298401984820c44151918713ca0e8400c405789ca00fc01e80770bee17d46da82a30622015c03389d3014e04641eb88a6823313941ce84d90a1a108a053c4e509620e7426c81d30d85015e03088c700ad00fe0538241054600fc272811900ee019c0a2c3b311b501de2298076823317f44dd841f11b6019a01fc0a70546090401f85fd1376107c03384ef11b500fe053830f054600f40458247053600fc0188145073a046435f82bb13a6158c25c819302d6440a08cc2a3028a0e74053808b09de04620c9c4f3088500fe01f86070546029c120803d053600e40a2839d08ee12e435e8a1101b6005c0588b6c828b029c2fc8175054500fe05385f9061e0a8c14a808b00020a6c059803f0d7e0aec312851701b605140bac3b30745051601c83c707c6382442f8b07198a051201fc0a70bf2181c1518295007a022c14d8039002e235c68588a70d7a0f8c06d803f02ea0a2a0a2c937130225fc3c8824e823312c446f845304c503962488feb0995022e1238241011640a4009830f1e65029e0538d1d0545029e07280a7007a0a541518605073e12c427990271c72220a072c03d118e04642ff89d30a61029e07280a70233114c2228600814f00f407288c7014d039627784b4814f0a8c7ee88d70a6212e201ec30b014e0a6c1518309007a0de408c86050742109477e820d0ad100f618482ff052a029c000834705360bbc07286bf1a3e036c1be86af10ba2184432879518ce1b940a2803d0d42284483d85ff0c061f44009863d0cd6102c0bc87af09fe141424884991002222c4bf8813027a1c9c0bbc2b70ce100f635f80db05361abc43187e910ba1e5442f876305de488c0bb883f016608ec15582ad04ae064c302863d007a0d0a0c9c40b03fa13fa0a2c193036a13cc0db40e58612029c14d801701ca1814301863d0232181c1b780db16320512072c01705460c2414a80a700020d1c1cf8425041a036c07284b70166102c0008bcf126e20042a487bb1f15039614d80db002e0bbc27980b10d5e039443186950fd2181c2ff823b0c7a0d0c128803c841b0dbc1b6803082ab139426b411990e63bda053c011014e1b0a01ec53b09223efc431875b09fe140c3f4885f0e3e00f408c85710ade055469f84330e4e0d820fec4910685076642f8863160e1fa47c48342816f1f943f08b0714ce331435583c7016d070e1c38df7064e1f720ddc11512cd069e06d89b08313104420687ea819b2844066415f83ae38aa0aec6450ce104a619482aa812f079c7aa81290552057c15b4027882e0e1c01381b10d36025a097c6491a7102662678d6480bf15bc2638459025d010e10986d28003017c04c80011272010c4c5818902ba257a0c8c7b505721ef20aec293129a017c4c88349111e1a0481a8841107221144c68c6713ba1b9463f885b16d605740fc81ff062e1a6c33a863d1b0d062600082951271010e02f89910086248c34288450dca06cc000893905260a544a6895f06920e12067c6790b222b9a021c0010c82017c4c880430cfe2114372885b129a000415840a583620e1a021c0a512de017c4c88683107629cc0008939019e04440c4804300a234bc1d6848f094e0314385877f066605f40d387b483130c642144043814a25bc02f89910d0620e44ee883b0002033c088888f03120eac0c886e707fe) (q (ReplayFast.packedGroup 6 0x249c528892480af004c08a831504f206cc02b40858062004c08a893712420c545b9878d1fbe1d8c690897e80cf01640188013022a0044000842701b21afc00b80b111a6032442584910efa390400981150062234c42b86e52396019c5b9891880cf00c400991cb022a234c42b86e5211e21543f488510ec62bb40478a571c6a07a41a581a880b300c402c403f892246ba018c031006e00c42ef82e51cfa00fc86a8013022a007c0008067005e122c00b86bf01b614ec69b808480cf177c00f800100620b9473e803f01d6004c08a8095002a1afc06d853b0d6100e60088000806300c401c82e110920bcc0634039809200c4035846305e500c62ef8039124e177c4cb85df007e26840758031180100e6149803880632fdc01840398072004c08a8349007200fc2ef89fd0ee2282c86a80eb17c100fe2ef8013022a024c01f829300ce25cc48f90ff22fa49aa033c5df007e007c00080930526019c2458013022a00e435f80db06ee14ec69b814f0d5e217c43189bf0ede1fa42518a4109420c746b481070d7603e408983910522249a063c013022a005c017831b1bfe2a92053c02f0026045455288550fd2247c0d980b10ae100fe14985df0126029c7ef80c70126029c2ef80130d7e036c1bb803f2211031e0098017018e214493c40c78072004c08a876f239e104a053c293012613bc052c7b519560f5c0cf8a3e807f2f7401f4093806e024c17280131cfa1afc00b802f12e2185c14980fc81272284149801306ee00e42ef8093022a036c17280372212007c42f8863000205f468f89bf0fd234dc05287910aaa2f042b880e10166069427a812a8127004c06d82e50bbe13b414986c3006e007c000853b19f221743ca809313a6029424584ff0816037c2fe847b195502963bd89728127018406881f4810b0a4c01c40818bd6226c2f4406b802e00e400981150dc62a92033c017005e004c08a90ff116d0166009816c80af152c5b9405586360152018c013022a19f47568b73069e0c6c018403f9e1e00e2018c03d002d004e00980eb00b200c401f8a5d0b1a0a6c02b803900ce444404082950002477c2488a9080b300fc0188013134203ac7858295127900fe018867d007e069c035867d007e069c00886bf002e015c02c829b007219f401f81a7010a1afc00b80930062004c1e481470ff9024e009829b007226646738c270269021633e803f034e0214045c02f00a90216018867d007e069c03586bf002625d414d80392296005a035c199132d00fe02b803100260a6c01c83552212217c5ec80eb0b420a6c01c806b002e021402b801301021aa468f800105de19f401f4085852a00c414d886a80d7021442e8a99011601ac58980131b4501ae14d8039010a217c3b7808b0126004c67383c917b200c402b80eb00d61682049c01319ce00bc14d803906aa1aa402b803117b625cc0be82af126a004c018847d17b6015c14d88a10689022e58c808580620a6c02b801301621062035c76f06aa400c4fe892680af01ac00980eb00ae005c040800100620a6c01c808501b62214454901a810b015c02a406b80d6004c02b801700620a6c35f889c80af004c0358ce700ad01ae60b806b05364312035c06b0062004c45082f3002e00bc4ba8973230224d2035c2a3003a0eec03583c91c2901ae27282a3077612dc46d8295204d00c6033860700d600c418287ae80d7019c14a8013053600e4177867d19ce005c04080eb22c2000435f80db0a7610748ef803f892200fa02bc0eb00ad019e009806701ba0002033c01301d6019c35f8057002d019e06d801301d614ec65b86aa80b3004c075829b0162015c30583311305015e613918c806300c401780170d7e00c414d803901b6004c14a8bdb0002122c177867d06aa14ec01f812710f900c60098295006203ac09388fa806300c402ac6bf002d00c6009839312e9004e14a80130062005c017805500ae12f44438bdb00020a6c01c82ef126a2c4c1958bcf10a2212c42a885715da1dbc5ec877d0fd21b9402c89730212019c03b834700d614d429c86bd09aa136c31e8729032e02140458cb103dd022e3aa850703820e642de40858ede027461b406b810a12640354085814a02145b381b3090a120c0e14085818e1c1c35d84ce80ef24d4049881301f22ecc0638ee301ed019e083835307d1016632c8c051c6225c202bc031002e00bc009888717b6000414d803905de05f4058896d052a24d4589832b179e21444258aed0ede1d543be8bfb0382140c27f809f1036065a02ac031002e00bc0098bdb053600e406d884f1622217454c8b13052a24d2018c01300aa1afc06d829b054200c402c806710be0a8c03b8f6500ad01de5ed82950ede036c14d803905de19f44358001007e3d7c24582bd1069019e70486ab1eca18f403b82a280b319f401e801317b614ec0004057842e0f944348650807f2c4418086fd17be217c42e86e1038a1d8c3ca850309fe028c0c183990b7a1cac0cb8129027900f635f81a680630a844e981530c4a181c14a801317b6000414d80390d7e036c151803d0062021c02b808b07c215341b188951c1213a442f885d10c2219426e876f0f2a319c37280e100b2024a01ec01317b6000435f80db053600e44e981530c4a27cc30382950c7a17dc01f888100aa271c8d48067007a15341e386ab10be) (ReplayFast.packedGroup 6 0x25201dc0490b5a01fc43d8039007624ec340883b108220e44218c6715462b2c3f4813501f624dc2488fa5078e3ef449f8e7f03f23e7410f81db0f2605167d28491028a0da433b8675056e37ec39141459f4a3e24241848507a61e942e383cb013a38040d88c8302c104460e882170bfe181400e862b08e6045207dc04900fe1a0441c89dd07be428449880fb0222375209ac04900fe1a0441c89dd0a6a1f3c1ef90a1126203ec27584df0223038407f82cd20c22cba048c45909220f4c3d4871901ea3804281403b809201fc2d6803901b224d42458ff90d0620ec41c884314e62b2c3f484a1012215bc09a803b126e3e943908e7508b2044209ac039009201fc2ea80d9126a1a0c42187e90122122c41d8a73094243f43ca8ff90b1a0a0449f8d8b04ce04d428140918072012406c8935091601fc341883b14e612841d287cf0076024427580fa822301fc7fc89370f9e08442d98e8d018b0f4c062870f0f51017e21c81ab0ada136c27f87990d110126024807f0d0221045058c67107624f4949887b00721e5c2d78491093204440a2805f014e19242418674814f0f443d287a90b8e081c246405f8072124449b80a7091624d402f807f0d0221140bc81ab0a7a21cc0c68933019b036c27180cc828b00e42488937014e122c49a849900be012449d807f0d0221045058845127a21ec570863d01b6138c0a281470a7a063449980cd8542410c066862d057d051e49e807f009224ec340884114162b843248adf10f60aca0a2cae10c922b7c0d582b2823b157c2718371019a1af4316823d07f5044601c8049252601fc49d868110761e5c2488937091624d449e88411416038451f83c715be04441ee893082230b1481a40a7809224ec4a18b5500fd017e024807f168645847ba404980fe24f443d80390222011402489370f9e124434388411072210c6338aa315961fa411182251f4a08042da867104b2017a024c11100fe029c0248045127a0474101893102020f7426e4111828e029e03f868710722b2c2c6893d0072051449b87cf1f4a0f3405384f1159e2462053c93709221f3c03f868710861fa441c8acb126a029c7fc8bf918be3a3414f81110e4235ca0a2c07f0d0e2114372884118ce00e40a2887b09d6052407d891920ce2dcc3db829b1265051e01c807f028a051c340893d1082319c505814908fe10041e383db07ae305449f802b007238ac29f8115039e154a0a4c6770cea181c31e8eeb1685051e01c807f028a24dc3e786831072210c56587e91f4a0f1c6c18400828b01fc1d283c11f3624d20a0cef91829041e2c4858714e61e545e08bbf020e3b7c09ac09f01d504ae338843b0ce9012e33c804a825314dc10c40a589c60292043c663010d049e27c8530824713e4296401b89f2006a08cc4f9085d045627c842a8003147c000402380461ba2001c0030a9d044e1058a76814b00dc052410b81e6078a083c48b0245021e043819c804b009415a4103871612fa014c029075103f6014879e81d700a43b040df89c6130a06ecac30161036e2938ee8802300440a640d3802220aa020c011008103460088e4a8193004492f40c780220ff205ec01119f902de00882ea8163004444f40a7802213da04ac0111351024e0088954811f00444d7408b80222612042c01112ed01fe008894080d7004449540678022268a02cc0111335015e00885da80ab0044110404b8afa15fc0874031907616b413587910f2d00be03c845e80570044363401f8022227c4b389a9027604dc0c440178166034c54e86a7095e042a009c6c50023004402c86bf00d500460188013022a2a3c0458011002e007c20e8972803f004400f90a1003e005c0188013022a24f40cc8315005e249c0d98387159a3ec200fc0170026036c00f8ccf005e00c400990f10f1a1d8c02484631f61007e0088235009200aa00bc01f006202142358013002e472c00884e50d32215c372802f211e15e45de83a51e2d00f637887f2805f00442e7804b07ea303200fc5ad0062004c89186bf0062004c00b8095030a040a008c03100260154008801f02fa015c0178b8f105d00be02a80110062004c08a802f03962a3a017c02f00ae044400980550022007c0be8031050620c2017c02f002e0154008801f0002004c08a808f0cfa09e401e8d030d3a0a1a02bc05500260454008801f000205f4047867d00ae036c68f80931a06019c42f886303b21d543f486e10af20cfc1a1405780aa023c045896d00ae247a008c07f0002004402c4093909a25b203fc055084e13e40478013022a01fc695891f062a06cc2b88c330fd901fe2138055014e005c27c817d002604542eb808f00621afc06d8d1f04e62c541a780b710ee1abc03f8fef0d761152047c055006224d4017808e80cf004c08a8981124e333c05e40558062004c08a806700aa173c02c801100021afc00b8093127a066445289968127005c058803105c6024c73e80c88127004c08a8aa510961df44298c6710a21fd42488e410a0613fc3fb81390276024c3aa85830b0a16f42e3873505be40441ff40938062176449d900f05a210d41c686da811f005c042c6bf00b101560188013011e33bc0428031011e24640d982790a96004c08a805516e5023e0428279011e004c08a80db1a0635ac152408f810a019c0098115002200042488fdf00ae)))) (q (q (ReplayFast.packedGroup 6 0x4ec3b3401b805e0004009803b0072127400d804e80f700743f9404f8d0620ec5648a5710861fa441c8acb12fe25844cc8537009a12445b08315170203bc15581c10e4215cc3838104803700040178013007600e4027868310762b2452b88450dca25746e2898316c21dac18a879706ae0efc00d404f800200bc009803b0d0620e456580391f4a14dc41d8ac910861fa42d6849d009e34844b2404f9e5a0efc081402f8026013c017407980f22834084404f89c6013c06686b509b20f5c151404f81b6157c01c8119029900c629e8539012100be01880d30026022c02c8001007600e4027806700fa01ec05284910f8e131c1e685471a461ffc3f1876d0af202c424e866717f604240a180f10216037c017806b03c21e7431e84f1098a03b410782be80f7004c018808b009e016403380d300f6029614d809280f7000401d8579007201ec03584f11b2501f603380390922001c04a8ec1103e3092027c0590002013c04a803901161244783803a8063004c000803b0d0620ec420884318ce1fa403e803112fe02940278981111600e41fb80fb8d0620ec564880310861fa441c89dd021203562b8856f0d7612140a440a592fe2b2456388031116260c86580fb077e43f40ae818c809f193c0274031802600e4341883915963e2441d8ac7014a2c1406a8997053620e456585470922277441d894f02122fec07880310df61e5a06ac013014a1a0c41d8ac7160a01f401c883915963e2424884c7053600e424887950f2e15e44a880f108ba13fa052c0010d0620e456580130072124403e84c7078e00ec7c488430fd2277441d82ef0b5a013c52980a51332013414d84910f2a253c5fd80f1016f099c6c5868f0b7a1424395813c814b1a0c41d8ac9100600e442187e909223bec41c8acb1f12294c2d6884118ce00b42be8144809f25ac01c804f053619640888e7e80fb0004009803b007214d429b853d0a7225fc445803900fa26043c883f701231a0c4208a0b107616bc0168499014e05d203ec039009e01f41fb404fa17a013c151407d92fe222c341883913ba2104633883b1b8a260c07d802d1ffa362c79d849903c21e1a027c167084a17b2026c1b116550116208840f008100fe14e804c803713540f08460801b409c13040018002003429380d50526006a01bce750121006e000833502aa0c4c51c8b832039000601b8293007e013c29481b91422000402282950f6a029400d8013021a00647ee825f016e0b02022c03f009e1a840d685290372149c0008155016612ac03e8013245604c414a801b014a275c086868713ba210c55f8413255600642fe83a119d601148c88af4826319641ec8fdd03a2174206bc9630262249a027c03f2446035c027403f806e0a4c01f8013007205540278527052a1ed41d9817d074631341e380a50d0e210441c8a0b13ba2b2c02b841282fb067401c40579f4a30544c1404f89720ecc3da403f8026013c01f8a110a4e0a4c0be8057002600fc29380b3009e05544eb89dd00de05f434388411086319c55f92530332182414a8c25082505f601c829700fa0a540ce8166807f05f435382930026013c01c815513ae2774343883b033e435414a803f0f2d067e0098039052a1ed40b38447033b0464239847521c5066649492471305064e14882c8831b05242b84175852232420aac29302a9035606a817482ab00dc0aa81a70072024c0358245014a022a0c2c3fb1a322f2435e417d89c60a5c10d404f83e2013c14a80d7153a454435383c304c905d61de84b2828316a40eb8bb4823f14f426d40df86a2077a055c8450dca204c0f540619596277429b837a80af157c06d828f00c2015c06f88c3015600ec02b80b30abe138c3d982a1023e0f1c0a0868102e220ec4b0866912c5050604a800700ce18fc0a0411f89c628fc08f844882e30c5470b416d9fe60252092c5dd000e02c42f481250bd5059e1d98c4c820743f40814159848e19842ff413581e603c4020408f83762574248904680930f941d14007812a181c09a805902aa069c0ac80670b020124047863f000e05b404983c100ce16a40eb816682db0254032c3c100ce160401c803d0116124403284f10bca12dc03f80b3053606ec18a8aa082cb1df43af40658072022c24880d300ce18fc2c0806b036630fc1e387f31abe102c0b2403d878200e42718065053a236c01e84e3181a0f5c16a415789d63632003c155034e04d401c809502b2019c2c0860f0c1a05b425e808500221ffc2c0848b0eaa20343ab875b17021ee431f80b11ff6128c0b5853d0a7205c4003800908220e2c28385f30b7e055c13786cc82e30ec43cd87a307a230520b5c48b09fe3b7c208816a82db021424580670162022c06980c71ff643e43ea8b811dbe1ee4251816b8762055c444416589fe399c2b84161807216943f981cf07760ee40f980610246437a0acc155034e0124047816100fe04d402c80390c0e03642ea8c5d010a16941d2848b03ae12843e1876905520c4c0ac86a682c304d402c86070f6a0ed462e41598b4a168c227821d0245049e189832b0d4e023a032c4e307823a1c0d788db03e2112c032812682ab1aa4009414f8c1e18341b0414d85460f5c0ba4149836206ac3ee41358b1a04d20a3c3cd07560f52096c3710cc633740964135812a182402c40fb930618244bf40498c16) (q (ReplayFast.packedGroup 6 0x136c26783cb056e0eb45b8403f8756017201ecc05043d00ce38884cf06a203d2010c48b0d022114372883b14e6006c1f887170706056c50a401b891634ba006c0a30306197a000c0130072003400d800100fe008431283c1115e17fc4398e2b03ae18f40bc803301260a6c0dd8315017e022c24880d310b2102c27f8ccd0fa900ce06c80670162080c10f873f0e7a1d0456489dd10420aa44f88109080a19d2010c0d900ce00e40588007012a160431f8c251042207c4148b0717b2202c372910d0bd6024c032863100fa28440358e8b1d5a022c13880e9182a3a9c021400d8002004c01d86a9003600341e080d90042189471588af03ae17fc340863d10e620ec420884502f22b246338aa30dca295c5b089630ce219d410f84830402080c03a88148043006c00980d9001a000401d802102c63a2c0598a110c6200f40b88f828043006c0008013007200ec00680d907821a0c41d8841108621145648c6714161fa43728a5700420c5415580b3096e13c44878d8b01ae18fc4f58581208e14447b78499004d00864b1808f12c9005e1a483150d06024441d884302fe02ac24c84970ef21fa4240802106b50036000801300360034312803b0d02210401f8c6710762b2431e85dd0b1a1a4c0198a110196094c8d883290cea19c42428450801b01bc00d801301b20bbc000803b0072020429486a5001a1a0c4208a0b0112260c956829b0b41003601d8163002e0032044c68110861fa441c8acb10822a8c41d87950a6e3e240268b2b0e7615bc5678d3f090a1c9c011408180360f040008013049a00ea037c01b0d423a2c34188411086282c55f806e80fb0f04278833c80df03641e08e05097213c4059829b00de06648868089130100fe2878a1100671894353831320860f0c25c80b3028100be05a80e3022d006e00d803301020004009803b005e06ec02c8039007e01f405fc29d09c604740e9891310e502be09c909080fb019c2bc83150162022c06984910f2e1d5c3a9878b0ffe1d6c500876b014e3904518869b00fa186415b83cb099e1cd41e78ae080fb15e43cb8f02807f006c019805900ce0004009803b005e06ec0038f988067006c0008013007600bc0dd807d0e7e016404090a1015e196401981e7043e07e401f8e7e815f05b402c40a786960e02040c01b0002004c01d802f037601f43c5831510b6024a03ec001002600ec00d802f0376085402c4071844e0d72027c0710c8a0202014c1bb026e04ec09c880b0162001c04a801f0462049434d864309b600a421f83ca803700bc0008013007600e424e8693003601f44b08997062a013c2ee86811c2e20ec42088391086211456487790b5e319c50589dd15961fa43728b610ed6029c05780bf16de1b2c12c8255069606cc09782fb08de1c3476940bf96c202cc18a8893007202fc3f980db1dda249427381011a35036e0e0800b0b8e205c39a86710256188a05fc1c1112625fc29b8fa50e421b4c1a58e34815f1dac18a8893005a105c24c80af08c2009c26a8259025d02be248897f037a06fc2dd82fb078e13f46068832804f171c01340a7831e27f44a7404f8002004c01d807d005e258418a801b132e224c01c849d21aa266402784bd015e26e434090471076210442183570932125c0508c6714161fa41a68511182a0f1c0538c0d0a723f9405f40af802612740008039007600bc03e801b21aa25844cb8893031e2a14050c31515921de42d7879716c20aac5ea82f7093213f409b81bf159e18a43869216812f118437a874d063e0ffa03ec01b000200bc009868110762b1c5648b05012e01f42bc8fb0812f00040098039007600bc00d86811076258c2bc87970922257404b81e109c6060204bc9630af21a0441d8797093216bc5638ac9160a15cc04b407d80760c5401c849d15921e5c4018b610556126424b81e108c218a4386807d0d020c5442188450fd21b943b583830696135429c80be80fb06c4050401b800200bc009803b007216b400d85dd00fa224c4b08315015e42844bf8683092214dc41d883915921e5c5658b61055607047d28721072e033632e858a815f0004009803b00fa00bc4b08315003600e424e8b1d031e253c06d889312fe1a0c29b884301561fa4726407d8026006c000802f00fa428401d86831076210441c8ac915462b2c690803912ba3e941e38e7f03f218d203ec01b000200bc0098b1d00fa03340578039092200ec340883b15922954690895c80fb006c000802f00262c7403e80db819a02bc52a407d803600040178013163a00ec066809b00f9033632c803903aa43ec7ee860500c611c408a407d8d0620ec3cb857d1df62b2440188430fd21de406e85dd00721274379865d0e0e1d4403e8315046e0aac37a818b1da501f6341883b0f2e15f406e8efb0c521cb442187e910722b2c4ee8795007225744a38fa5009a2fec22e844c8037000401780130076006c850807d12c2063c18a8a3881230c54341883b1072210c0bf80ab15921de41338d8b13ba1fa424082ab059602741ad407d807600e424e868300fa125c24c883b1592295c42286e510861fa44208c67014a259417c83150121029624b84991ffa0efc796860903c20574230857309aa1e6c29e80ec8123204c5d9876680fb1a0c41d8ac914ae211437287790f2e3ef42be896505f20c544098bb317aa) (ReplayFast.packedGroup 6 0xe4000808500c2122c02487b90f7e1f0c539880913ba29643be8c670dca1f8c21081bb069202ac04a80070162216c18b804f0b12014c5cb82f5003e0032027c0b1009e015634d8676803b0a4c00e4029937e1be200ec0130072000400a80850916007414a8054803b0054049801300720004042805900c2122c0588029052a19640dd834907be01740e681f903a2102c7ee85ff00c6181c00e90bd0a6a0fec27f826d0faa1f5c3ed874118ce1b947ce8626803b2ee4856801d022900a600a80d1012a001c0498013007200040428059091602c414a81bb06920d9c1678029062e0fc403280d50fce1f843f68c670dba1b94321874a80cb14e408f402983760d2404a885b1fae1e2c119822d0052384a030c293002a022c00980390002021424580b10126034c030829503760d24041862500ae019c87c80650dde1db43b988370b0a29cc3ca87e9062e142c37a8ede8107005400980390116018414a81bb0b1a0004042848b0126034c04180950b12161c00381070eda1f8c40f8b971e761aec09a40838eee3c7c3ab8ffb0e660e2c07887e921fa07ec0754061802a004c01c8001010a024c069805900c2019c101848b016201e4041861b01aa1f944df87410942164c10f408380ce04fc324808b00ce051c2bc848b0162031c377879701ca3fec3f283530e7e03c41d68e8d0dad018600a801300c2016401c8001010a022c0698093091602c432c829503760d2424d878d0faa1f9442d80ab16d61cec27f8bf9062e1a6c09d843306c207fc379873280c3004c01c8015012a0344003808b00b20004042848b0126034c058879717021d5c07287e3103e1fc43ad80f31d1a057404487cb09fd00561498014806f128425185371f4a3e245fc85b3006d00861e386710c7a17542e44015802600542c680390042189402b80610916023414a867f1076210441c879518ce2a8c4ee8ff918be0e940568e2b0816075c3da838907423d3c27f85070f2e14d404f83070106061431e8e9501d616140e28c7f12a10236009803900c2122c00a80210c4a015c14a867f107620e43ca89dd18be0e94056840b16f246ba030c00100260054010862500ae25cc340883913ba0a5491f40578cb205442ff81d11cfe0e843da40218d060a5402b80130072008441d8839108621144ee87e90dca122c53984a309422904030895312ca0be44d084210d7631fc07c838f052101862458a731482018476089631eb602ac04e405780ae008400a8a8900930a540098039091612841d287b5009205f4317844503221a9a02bc295011a004c01c8021002a16341538683091620ec02b895300c33b044a8405790861fa441d8a73148221143728839159627744208a0b016602d44c1896500ae018463f40b584fa20ea046c013002a008414a803900022a142d6848b0b1a0a9c539879509421a0c41c8843108a277456587e90dca108405981ed011a252c567856f006e348a059c48b14e6128c2508a4101660d2463f80ab01f21e5c1c781c5013a0332059c95d0a6e1aec73a80be8043004c01c86a9000225d44a48683108220e450589dd004202cc05a40b992e625d44438e270d7627ac28882910a7a035205ac001221a25ca059c0130002252414a895b18fe2e5c0fc80e1216a13842e8866507f502766c5880b0f2a1de4133879710b60c5c029813b02721bd417a81890c1a197a029c5070bce0bf2010c683108a1b9442187e910722b2c41d87951572221c1cd896d04ce14dc02d8fa51f12013439d856f09fe03c422c84110312171c31484db01be40f45b782290e5a1c0c18b813c802b0a4c00980150bba00e400082950042224c4b8894f031e19fc245883b1072210c7fc879714e627743f480f909420b2421086bb01660e3c0e280cc80430a540098015054e000405a80130072122c33f883b108220e44218a730f2a2a8c56587e90036290425084a3075600842018053013a05cc4a8409d8072251c1ef81cd1cfe102c0fc85071f3a1bd2029c1ed12962b3c746872100a500860098039091619fc41d8a730942210c3f484a3108a1b9441c89dd1082319c010809d0af2031204ec9dd0916258c5cb83490156100c42d809d062e03f2010c013007210842458a73094612845208ac70bba1aa42d686bb018a163c2c88f3b0042133c32b80b902ed03162458796817f050c7d28f89009a03c406240b5807225244ad867f107246444ee8acb12e631fc0fc8e7f078e3e9485a896c81670e440c940218b2e1b3c05f40158526004c01c8001002a224c4b88999129e19fc245883b1072210c4228a151016099c4ee87e90dca108435d8295031e258405580f91b16216c2e38573062e136c0a781890c8a08c42f74015802600e433f88430fd220e44ee884118ce20ec53980150916290405982ef0d7602d44a982f9084200847ae80bf9e76136a05ac48b1f7902ce059829512c902ce00980390cfe20ec00a848b158e20e47fe812116ed02060ae842109a90056000867f108a1b944208c6710762b1c4438975002a25242bd83bf02ba0a544ad834901021d2a055c1b106320e0a047c48b14e6023a048c29b12b502262bd86150111023e3ca84a3032e3b7a044c1e50b2d01f6309807c810318545b7859680ff037443d407d91ee0d8203ac48b207501be208804080cb06ec08d85d5019101761ef85d08087))) (q (q (ReplayFast.packedGroup 6 0x122c42187e91082319c001858d0d523fe421080bb09420e9400e801712a61aec6c587970b12171c2b984db029e1914339848501d5005e7fc80bb0d0620ec42187e910722b2c4ee858d002a005a00ec003001a004c312865919ca38aa00bc683107629cc24584a110861fa4210883913ba210463385ad0d7601241d285610ce100562108a731f2a29042458d8b04ce1e5c2e385bd02521c4c39580f7172e3bbc032808e801f000400680130d0620e4565884118ce000c01c800f214200544b6853700f6131c2ea8d7b02c2181c010400f80020034009803b0d0620ec56480031292003c00d8975002e054c1948a9d0552075c0ca401b8006004c32c8e30802f00ec4a488870072005c4ad801b0546021c1f285ed003a05e42ea8916803b00e434188430fd21aec4438683108a1b9441c89dd1082319c41d880b003a2b3c034891e803b19e401c853509f6007435e84cf0c7a053c2f4401b92921a0c42286e516d6221c341884118ce12b4341883b0f2e21046338795003613fc2f185e10ce1006e34188450dca20e44ee884118ce20ec564801d00360c9c5ab82a8803b37dc66382d28037133c34d814f0ca900460d9802f1bee16f42e384d500ca120c2ba400f80260004443868310861fa441c8acb13ba20ec3ca80030b5a00e4354839b12da14dc0268bfb1f12131c07883c70baa17242e6865903f225d463f80b6800700040098039001a00ec0018059001e021424580110e7e00cc01c8067003602c4011801d07fe1bb402381e70449006e30c83ad0952006a00ec1e70151004600980010072003401d800300b2003c0088085091629cc56480751bfa128436c82a9062a0072008c067010a122c058809300f200cc00887e308421aec267802306c2010c53d801a804728c4537880280230214245803300f215e40588ac714e600440898633146237f42508315056e03f436c8749041208e40e4400f8026000c000800d007600e40428059001e1cfc3b6878b0f8e1f8c40f80252142022c0698aff0d761084058808b01a63d4c5fc848503ce0894011821f008e133c7b886eb064e0f2a012c039010a122c012803381860ca453b4025812600e404286bb084200942d68059016200e435480330bba19640248177099e01741a88b268067122c02c80b1000e02540688f3b099e2e043f8807c804b024c01c80850d7610842d6805901621aa404580d31ed63e2473280f1078e00942ee8e7f009207e40bb80330591009604286bb00b2001c04a80bd007e0202007c039091629cc03a8dfd001e128200ec29b0375003e02c8ac90072122c4018efb01f9000e009800d001e000c01d801d004a1a0a018c6bb0916128429b8f891cea142c3c2820701d500964208c67007220ec5398a41132e210c3f484211b96122c25080250017160c2c285c700161cd43d08bb6804b031401c401d80060034009803b003a00e2001c001001e1a0c42187e91082319c41d8003002625c43fd8973004a00c42108038806300040098039110e003401d80a51592200c24b87790536256c5b080a1069607840f7809709021352012c001001e1a0c41d87fb0f2d003e00182c3002600e400085ad002a003c0128683107620e44218a730f2a2b2c3f48421006e42844bf4025801e00040098003001a005401d8039004a00b2007c0010006003c4b840158d5242841cd400f80020034009868310722b2c4208aa30072003c01e8e7f078e3e944b6812d19ba42f2007c975180a3ff2001c00d00260004007803b00721a0c03f883b1072210c4ee87e9000600542458031129e265c21086bb0212372c26a85af02961e5a018c015091600d200ac683107625244b887fb12e61e5c07d84910061000e34188450dca210c3f4884118ce20ec5648ac7107201fc01d80390d5216b432c8015091625244b880030362204c03685708007125c24c848b0cf227742ee86bb000612146d4856f0a7a0122001c80313ba0d841e585730daa037c00181e101ce013c0cd4015807600e4354804b0029014e35d84a10a6e3e9473a850b0ee9013e30385ff0d76089c26782050e01012e2d68683107629cc03a88450dca210c3f4883913ba1e54420807f0bba00d44a784210f2e372c25086bb00920e446338e95038619d4075805f038a071c1a8827a8093331c32b40358d0620ec5648efb100600d2012c68310762b24539801b10063bec2be8025019e0ab200ac07f129225c4341883b0f2e00e401d86831072277456588430fd220ec5648803002a25b432c88411546017401ec1f90079005629b8bfb009a3934025400f802600e400a800f097a003401d807f0d06210c3f4883913ba20ec539848b003a26644a78ff91f2a10846c582670d76372c2de85c709aa1c4c7428eee803b1a0c41d848b0f2e2b24539857f0afa006c40180251ff1003e0068013007600e4000888712ea25c400786831082210c63387e9014900560068013007600e435480010736003c0168dc50d0601fc41d8839108629cc56489dd15961fa403a81290af6006c4a9805b1006012a007c9751f7a25c2006c293002600e40008015010a00742458093052a06ec1a4800d00ce003c4fe82030eda1dc45398aa30942087c00fc3a502bd003e00a800d00ce004c01c809300020214245800f0129003600e8013001a189402b400d802a004c00e82950126) (ReplayFast.packedGroup 6 0x2c042848b0162003401d8007012a003c0dd8315002a004411680170f161f8c35d8a77014e136c05d801b0b8e00760ee90990551006e01c8095000e161c20890dd0be1005e1168315016229cc3bc880b0e5e37f417b81dd0696011432f4015884202bc52c87e08023004c006803b0016003c0dd8315012a001c01c8001010a001424580b100221e2c3f18a77014e030406a806b0a6a055c06940118072122c0588a730f2a202c03a8dfd002a0d2c3e58d0109fe019c85080d2801f0a6c002c00b0026003401d8093001e00140dd8315069200446384005801e000c009800d007600e4000800b010a122c049803301620bbc0028a77018202ec008876d0f161f1c3f1881f08421aec00b805103860e041a880df09aa1ca43cc8715027a007425e801b01ee30dc033401d80a200e435d85dd091602c404580d317f2399400e806715e60f340ee841505520594280401d8baa0a0200bc00b002600e400080850d7610842ee800d0076122c01980030b1a1a4c00e84bd0036019c08484d50e2a008c07b82090599004600980390002002c042848b0006003401d800994e62b24250801f05510016007800b0126005c3b6878b0fc6207c00580130072000404286bb0842003401d83270bba122c01980b1000616343498025000a002400e84bd0036004403384850522068a012c00b002600e400080850d761084001800d00761894193848b006602c40118dfd0f861da445f81d7004e38ac24282a10cea00dc04d40238016004c01c8001010a1aec21080030bba003401d848b00661634349801d0036019c15181090712010200ec0b10116034c5fc80d5090a331c2288670802f000c009800d0076002c0078625024e00e40008085091629cc25083a500061894006801300720004457853f0e4a11142f688c70245003e009800d007600e4000800b010a122c04980330162025400781bb062a0d2453b80bb18e2005618a848b14e61de43ca80af05ee08b41198231053214e4366400f8016004c006803b00720004042809300060bbc0074011800a0f2c0e1871301be136c0d980f7040a0b1a007c095091600cc058858d001e29dc06080bb0022161c2c485bd0b8e1cac00b876d0fc6108435d8197003a12f400a401781622b244f88024802b02c404580d30e76005c3ea87c70fc626fc0944011891602540078a770176001c05887530eaa19ec00a880f0f1a1f943b484210d760aa47ab825503ba0d44037865e801f122c01980b1064e00542c38589004612f4012871d0eda1e2c3f184210d7600440078dfd0f721df40138485081a15dc283837f01460b2a013c3cb01be01cc26d4025891629cc3ca8dfd094616f40c4872b030d008e24580330162022c0698023084230e402d40238916005c3b687c70fc6043c2428bf8802f29cc0478dfd10310056245803301621d543ab867b1ff62dec3ea87e514fa31dc21086bb1bfa128c00a84bd003a1ca41e5840d030d005624584a30162034c285816a801f171c00e400b80020034009803b0d06210c3f4883915962104505883b159229cc001858d0072005c2458ff91f2a108405d84a1074a0054161800b0c4a38ac0eb8b6105520c4c717800f00620a6c4ae80ad123a0404222812302d205bc00c8ce4801f004c006803b0d0620ec564800314e600e400b848b09420e940058e2b03ae2d8400a800f0536258a005c013001a00ec341883b14e600e400b848b09423fe405d88430fd2108456491b11082319c001858d00160034009803b0d06210c3f48039002e003c41d848b0d763fe405d8ac916ca46c44208c670046268200ac00d002600ec341883b14e600e400b848b09420e947fc80bb10861fa42108ac916ca46c44208c67001e000c2c686a9002a177471581d705520c9c005868310861fa435d883b14e6122c2508ff901763e5441c8acb13ba2104633895100a6012400e8e9507950056341883b14e6122c2508ff90176210c3f4842110722b2c4ee884118ce0054005c00b0f2d00564d0801512a1005e006801300761a0c41d8ac9108a1b944208a0b18ce003c0018017004a009c15481d71c560ed43f940278026003401d8001062a0242012c00112e600345648013007646c401c8e2712ea43bc2dc85111d82362c24c829b12b60c547b78026802f003c0008973001a004c01d868310762b248d888450dca210c3f48abf10722b2c4ee88411416319c00180391292042400b89750c4a009470b82a902fe075c2d5802d038238ac2c18011123e00bc03b8035069205644ad402f809a00ba01ac94912da01dc1fd83470d7a21cc07f83ed07f21372016c0030002004c01c800d0076003c341883b1082319c50588430fd22b244a4883913ba25cc084801712ea00940bf8e170c4a2114372802d0922282403b834912b600d415180378c7a26ea01ac2bd0b7100be29b854702861c8404c40258002004c01c800d0076003c341883b10861fa456491b1107227744b9810906520c9c06a853d0d3615dc1bf9034802f25cc2ee8ec11b16126405c400f802e008400990a1058600e4006803b0d0620ec539800f148201d424588430fd220e4565884118ce1e542d68ff9084200dc05d89830d76008e3cb8d8b0b1216f42b9814f01010086001800d0026196474f401d8e2605ea00bc0130072003401d8683107629cc0078a4100ea)) (q (ReplayFast.packedGroup 3 0x8414d80090f161f8c40f800f002e096401c86bb0376005418a8067091629dc05382a901761d7c3ec8010802f002c349800100260034001858d000a001c312829b00121e2c3f1881f001e00e4042803b03761aec00a8315091629dc05380bb002208ac00e401180820e243f9400f807200ec04281bb001e0c542ee848b016200442288485087a10dc8028bf90ade12840d281b3011614d43dc806b020229643be8507026600642ff80710d79004604281bb001e005418a80b1014e0152007c315036201d4061813700510026009800d0076002c0028007053606ec18a803900060004042848b0011001e00980390002) (ReplayFast.packedGroup 0 0x560004005808500061634009800d00761a4c00280070c4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2209013 : (runProg 6 (evenMask 217) (s2209013,get4 s2209013 0) p2209013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  intro h20 h28 h32 h44 h46 h48 h52 h56 h58 h59 h61 h84 h100 h105 h113 h120 h122 h123 h125 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u24 := (R u56 (R u32 (R u20 Z1181 20) 32) 56)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u20 Z905 20),(R u100 Z1847 100),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z310 71),Z3910,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1148 71),(R u48 Z2013 48),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z510,Z4001,Z510,Z510⟩,Z1457,(R Z2298 u46 46),Z3386⟩,⟨⟨(R u7 Z695 7),Z4126,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R u32 (R (R Z1609 u24 24) u28 28) 32) u64 64),(R u57 Z2499 57),Z3602⟩⟩,⟨⟨⟨Z35,Z3828,Z35,Z35⟩,(R (R (R u20 Z975 20) u28 28) u52 52),Z1886,Z2771⟩,⟨⟨(R u1 Z377 1),Z3934,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u121 (R u89 Z1260 89) 121),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u128 Z3198 128)⟩,⟨⟨Z561,Z4022,Z561,Z561⟩,Z1488,Z2362,Z3436⟩,⟨⟨(R u71 Z732 71),Z4153,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u65 Z1679 65),Z2583,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1039,(R u70 Z1935 70),(R u56 Z2808 56)⟩,⟨⟨Z437,Z3957,Z437,Z437⟩,(R Z1321 u122 122),Z2183,(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨⟨Z610,Z4060,Z610,Z610⟩,(R Z1529 u96 96),(R u48 Z2388 48),Z3510⟩,⟨(R u1 Z802 1),(R u100 Z1733 100),Z2626,Z3713⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3884,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1091 70),(R u7 Z1974 7),Z2847⟩,⟨⟨Z474,Z3977,Z474,Z474⟩,Z1405,(R (R Z2222 u105 105) u123 123),Z3335⟩,⟨⟨(R Z656 u46 46),Z4083,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1552,Z2427,Z3564⟩,⟨Z854,Z1783,Z2706,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3801,(R u1 Z17 1),(R u1 Z17 1)⟩,Z913,(R u100 Z1851 100),(R u56 Z2754 56)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3918,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1155 71),(R u57 Z2067 57),(R u128 Z3095 128)⟩,⟨⟨Z521,Z4005,Z521,Z521⟩,(R u89 Z1465 89),(R Z2302 u61 61),Z3413⟩,⟨⟨(R u7 Z703 7),Z4131,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1640,(R u57 Z2506 57),Z3614⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3832,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1008,Z1895,Z2786⟩,⟨⟨(R u65 Z399 65),Z3938,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),Z2154,Z3211⟩,⟨⟨Z575,Z4027,Z575,Z575⟩,(R u32 Z1493 32),Z2374,Z3443⟩,⟨⟨(R u48 Z746 48),Z4159,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1699,(R (R Z2592 u113 113) u122 122),Z3651⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3868,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1048,(R u70 Z1944 70),(R u56 Z2812 56)⟩,⟨⟨Z446,Z3961,Z446,Z446⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),(R Z2192 u44 44),Z3317⟩,⟨⟨Z622,Z4066,Z622,Z622⟩,(R u32 Z1535 32),Z2394,Z3517⟩,⟨(R Z814 u25 25),Z1757,(R (R Z2641 u113 113) u123 123),Z3719⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3896,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1103 70),(R u71 Z1988 71),(R Z2856 u120 120)⟩,⟨⟨Z481,Z3983,Z481,Z481⟩,(R (R Z1423 u84 84) u96 96),(R u100 Z2257 100),Z3351⟩,⟨⟨(R u70 Z668 70),Z4088,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1572,(R Z2432 u112 112),Z3570⟩,⟨Z863,Z1798,(R Z2721 u61 61),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3808,(R u65 Z23 65),(R u65 Z23 65)⟩,Z937,Z1869,Z2758⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3922,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R (R Z1215 u84 84) u96 96) u120 120),(R u57 Z2076 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z527,Z4011,Z527,Z527⟩,(R Z1478 u125 125),Z2317,Z3422⟩,⟨⟨(R u71 Z717 71),Z4137,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u1 Z1650 1),Z2551,Z3618⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3839,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1019,Z1905,Z2797⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z3943,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,(R (R Z1295 u28 28) u58 58),(R (R Z2164 u105 105) u122 122),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z579,Z4048,Z579,Z579⟩,Z1499,(R Z2379 u112 112),Z3454⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4166,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R Z1716 u36 36),Z2607,Z3670⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3876,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1056 u69 69),(R u70 Z1950 70),Z2817⟩,⟨⟨Z459,Z3967,Z459,Z459⟩,(R u89 Z1350 89),(R Z2196 u59 59),Z3321⟩,⟨⟨(R Z631 u69 69),Z4071,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1539 32),Z2401,Z3524⟩,⟨(R u65 Z830 65),(R Z1768 u36 36),(R (R Z2646 u113 113) u123 123),Z3733⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3900,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1124 7),(R u71 Z1997 71),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64)⟩,⟨⟨Z490,Z3987,Z490,Z490⟩,Z1430,(R u100 Z2264 100),Z3373⟩,⟨⟨(R u70 Z676 70),Z4116,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1578,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3577⟩,⟨Z889,(R u100 Z1831 100),(R Z2725 u61 61),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z948 u84 84),Z1879,(R u56 Z2765 56)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3928,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 (R u89 Z1252 89) 121),(R u57 Z2083 57),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4016,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u32 Z1484 32),(R (R Z2327 u105 105) u125 125),Z3430⟩,⟨⟨(R u71 Z726 71),Z4148,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u1 Z1659 1),(R (R Z2565 u52 52) u58 58),Z3629⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1028 u5 5),(R u6 Z1918 6),(R Z2803 u120 120)⟩,⟨⟨Z428,Z3949,Z428,Z428⟩,(R u89 Z1300 89),(R (R Z2168 u105 105) u122 122),(R u128 Z3247 128)⟩,⟨⟨Z596,Z4054,Z596,Z596⟩,Z1517,(R u48 Z2384 48),Z3489⟩,⟨(R (R Z791 u96 96) u112 112),Z1725,(R (R Z2616 u52 52) u59 59),Z3707⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3880,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1076 6),(R u7 Z1965 7),Z2843⟩,⟨⟨Z468,Z3973,Z468,Z468⟩,(R u89 Z1362 89),(R (R Z2217 u105 105) u123 123),Z3327⟩,⟨⟨(R u6 Z641 6),Z4076,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1544 32),Z2421,Z3539⟩,⟨(R u20 Z847 20),(R u100 Z1775 100),(R u100 Z2687 100),Z3739⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3904,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1130 7),(R u71 Z2003 71),(R u57 Z2926 57)⟩,⟨⟨Z501,Z3995,Z501,Z501⟩,(R (R Z1451 u25 25) u61 61),Z2276,Z3380⟩,⟨⟨Z686,Z4121,Z686,Z686⟩,(R Z1583 u96 96),(R u57 Z2490 57),Z3591⟩,⟨Z898,(R u100 Z1839 100),Z2736,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u20 Z907 20),(R u100 Z1848 100),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z311 71),Z3911,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),(R u56 (R u48 Z2019 48) 56),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z513,Z4002,Z513,Z513⟩,(R u89 Z1459 89),(R (R Z2299 u46 46) u61 61),Z3388⟩,⟨⟨(R u7 Z697 7),Z4127,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u57 Z2502 57),Z3610⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3829,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R (R (R u20 Z976 20) u24 24) u28 28) u52 52),Z1889,Z2778⟩,⟨⟨(R u1 Z379 1),Z3935,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 (R u89 Z1261 89) 121),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u128 Z3199 128)⟩,⟨⟨Z563,Z4023,Z563,Z563⟩,Z1490,Z2363,Z3437⟩,⟨⟨Z735,Z4155,Z735,Z735⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2588 u113 113) u122 122),Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3863,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1041,(R u70 Z1938 70),(R u56 Z2809 56)⟩,⟨⟨Z440,Z3958,Z440,Z440⟩,Z1322,Z2185,(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩,⟨⟨Z613,Z4061,Z613,Z613⟩,(R Z1530 u96 96),(R u48 Z2389 48),Z3512⟩,⟨(R u1 Z804 1),Z1736,Z2627,Z3715⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3885,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1093 70),(R u7 Z1976 7),Z2849⟩,⟨⟨Z477,Z3978,Z477,Z477⟩,Z1411,(R u100 Z2251 100),Z3337⟩,⟨⟨(R u70 Z661 70),Z4084,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1553,(R Z2429 u112 112),Z3566⟩,⟨(R u20 Z856 20),Z1784,Z2712,Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3803,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z916,Z1852,(R u56 Z2755 56)⟩,⟨⟨Z315,Z3919,Z315,Z315⟩,(R u71 Z1156 71),(R u57 Z2070 57),(R u128 Z3096 128)⟩,⟨⟨Z522,Z4006,Z522,Z522⟩,(R u89 Z1466 89),Z2304,Z3415⟩,⟨⟨(R u7 Z706 7),Z4133,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u1 Z1644 1),Z2511,Z3615⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3833,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1009,(R Z1900 u69 69),Z2787⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z3940,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),Z2156,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z576,Z4029,Z576,Z576⟩,(R u32 Z1494 32),(R Z2376 u112 112),Z3445⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4160,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1701,(R Z2593 u122 122),Z3661⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3873,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1051 u69 69),(R u70 Z1946 70),(R u56 Z2813 56)⟩,⟨⟨Z451,Z3962,Z451,Z451⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),(R (R Z2193 u44 44) u59 59),Z3318⟩,⟨⟨Z625,Z4067,Z625,Z625⟩,(R u32 Z1536 32),Z2395,Z3519⟩,⟨(R u65 Z821 65),Z1758,(R (R Z2642 u113 113) u123 123),Z3721⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3897,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1105,(R u71 Z1991 71),(R Z2857 u120 120)⟩,⟨⟨Z484,Z3984,Z484,Z484⟩,(R (R Z1426 u84 84) u96 96),(R u100 Z2258 100),Z3352⟩,⟨⟨(R u70 Z670 70),Z4089,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1573,(R Z2433 u112 112),Z3572⟩,⟨Z870,(R u100 Z1827 100),(R Z2722 u61 61),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3809,(R u65 Z25 65),(R u65 Z25 65)⟩,Z939,(R Z1874 u5 5),Z2759⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3925,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 (R u89 Z1246 89) 121),(R u57 Z2078 57),Z3158⟩,⟨⟨Z528,Z4012,Z528,Z528⟩,Z1481,(R (R Z2323 u105 105) u125 125),Z3424⟩,⟨⟨(R u71 Z720 71),Z4138,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u1 Z1653 1),Z2560,Z3619⟩⟩,⟨⟨⟨Z88,Z3840,Z88,Z88⟩,Z1022,(R u6 Z1909 6),(R Z2800 u120 120)⟩,⟨⟨Z421,Z3944,Z421,Z421⟩,(R u89 Z1296 89),(R Z2165 u105 105),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z580,Z4049,Z580,Z580⟩,Z1506,(R Z2381 u112 112),Z3467⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4167,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u100 Z1721 100),Z2610,Z3672⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3877,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1057,(R u70 Z1951 70),Z2823⟩,⟨⟨Z460,Z3968,Z460,Z460⟩,(R u89 Z1351 89),Z2201,Z3322⟩,⟨⟨Z633,Z4072,Z633,Z633⟩,(R u32 Z1540 32),Z2408,Z3528⟩,⟨(R u89 (R u65 Z832 65) 89),(R Z1769 u36 36),Z2675,Z3735⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3901,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1126 7),(R u71 Z1999 71),(R (R u56 (R Z2883 u24 24) 56) u64 64)⟩,⟨⟨Z493,Z3988,Z493,Z493⟩,Z1431,Z2265,Z3375⟩,⟨⟨(R u70 Z677 70),Z4117,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1579,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3578⟩,⟨(R Z892 u84 84),(R u100 Z1833 100),(R Z2726 u61 61),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u20 Z954 20),Z1880,(R u56 Z2766 56)⟩,⟨⟨Z368,Z3929,Z368,Z368⟩,(R u121 (R u89 Z1255 89) 121),Z2086,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4017,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u32 Z1485 32),(R (R Z2328 u105 105) u125 125),Z3432⟩,⟨⟨(R u71 Z727 71),Z4150,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1661,(R Z2566 u58 58),Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1032,(R u6 Z1921 6),(R Z2805 u120 120)⟩,⟨⟨Z431,Z3950,Z431,Z431⟩,(R u89 Z1301 89),(R Z2169 u122 122),Z3257⟩,⟨⟨Z599,Z4056,Z599,Z599⟩,Z1525,(R u48 Z2385 48),Z3501⟩,⟨Z792,Z1727,(R (R Z2618 u52 52) u59 59),Z3708⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3881,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1077 6),(R u7 Z1967 7),Z2844⟩,⟨⟨Z469,Z3974,Z469,Z469⟩,Z1365,(R (R Z2219 u105 105) u123 123),Z3328⟩,⟨⟨(R u6 Z644 6),Z4079,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1545,Z2422,Z3540⟩,⟨(R u20 Z849 20),(R u100 Z1777 100),(R (R Z2695 u84 84) u120 120),Z3741⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3907,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1132 u24 24),(R u71 Z2004 71),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z504,Z3996,Z504,Z504⟩,(R (R Z1453 u25 25) u61 61),Z2287,Z3382⟩,⟨⟨(R u7 Z688 7),Z4122,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1584 u96 96),(R u57 Z2493 57),Z3593⟩,⟨(R u20 Z900 20),(R u100 Z1841 100),Z2742,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3791,(R u1 Z15 1),(R u1 Z15 1)⟩,Z909,(R u100 Z1849 100),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z312 71),Z3912,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),(R u56 (R u48 Z2025 48) 56),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z516,Z4003,Z516,Z516⟩,(R u89 Z1460 89),(R (R Z2300 u46 46) u61 61),Z3390⟩,⟨⟨(R u7 Z700 7),Z4129,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R u32 (R (R Z1612 u24 24) u28 28) 32) u64 64),(R u57 Z2503 57),Z3611⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3830,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R (R (R u20 Z977 20) u24 24) u28 28) u52 52),Z1890,Z2784⟩,⟨⟨(R u1 Z383 1),Z3936,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u89 Z1263 89),(R (R Z2141 u44 44) u58 58),(R u128 Z3200 128)⟩,⟨⟨Z567,Z4025,Z567,Z567⟩,Z1491,Z2365,Z3439⟩,⟨⟨Z739,Z4156,Z739,Z739⟩,Z1693,(R (R Z2589 u113 113) u122 122),Z3644⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,Z1043,(R u70 Z1940 70),(R u56 Z2810 56)⟩,⟨⟨Z442,Z3959,Z442,Z442⟩,Z1339,Z2188,(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩,⟨⟨Z616,Z4062,Z616,Z616⟩,(R Z1533 u96 96),(R u48 Z2392 48),Z3514⟩,⟨(R u1 Z808 1),Z1744,Z2630,Z3716⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3886,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),(R u7 Z1977 7),Z2850⟩,⟨⟨Z478,Z3979,Z478,Z478⟩,Z1417,Z2252,Z3339⟩,⟨⟨(R u70 Z664 70),Z4085,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1560,(R Z2430 u112 112),Z3568⟩,⟨(R u20 Z858 20),Z1786,Z2713,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,Z1860,(R u56 Z2756 56)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3920,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1158,(R u57 Z2072 57),(R u128 Z3097 128)⟩,⟨⟨Z524,Z4009,Z524,Z524⟩,Z1468,Z2306,Z3417⟩,⟨⟨Z709,Z4134,Z709,Z709⟩,(R u1 Z1647 1),Z2541,Z3616⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3835,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1013,(R Z1901 u69 69),Z2788⟩,⟨⟨(R u65 Z405 65),Z3941,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),Z2158,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z577,Z4030,Z577,Z577⟩,(R u32 Z1496 32),(R Z2377 u112 112),Z3446⟩,⟨⟨(R u32 Z751 32),Z4161,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1710,Z2594,Z3663⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3874,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1053 u69 69),(R u70 Z1947 70),(R u56 Z2814 56)⟩,⟨⟨Z454,Z3965,Z454,Z454⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),(R (R Z2194 u44 44) u59 59),Z3319⟩,⟨⟨(R Z627 u69 69),Z4068,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1537 32),Z2398,Z3521⟩,⟨(R u65 Z824 65),Z1760,(R (R Z2644 u113 113) u123 123),Z3722⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3898,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1110,(R u71 Z1993 71),(R u56 Z2862 56)⟩,⟨⟨Z486,Z3985,Z486,Z486⟩,(R (R Z1427 u84 84) u96 96),Z2259,Z3353⟩,⟨⟨(R u70 Z673 70),Z4113,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1575,(R u48 Z2444 48),Z3574⟩,⟨Z878,(R u100 Z1828 100),Z2723,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,Z942,(R Z1875 u5 5),Z2760⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3926,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 (R u89 Z1249 89) 121),(R u57 Z2080 57),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z529,Z4013,Z529,Z529⟩,(R u32 Z1482 32),(R (R Z2325 u105 105) u125 125),Z3425⟩,⟨⟨(R u71 Z721 71),Z4139,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u1 Z1655 1),(R (R Z2562 u52 52) u58 58),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3841,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1025 u5 5),(R u6 Z1912 6),(R Z2801 u120 120)⟩,⟨⟨Z424,Z3947,Z424,Z424⟩,(R u89 Z1297 89),(R (R Z2166 u105 105) u122 122),(R u128 Z3245 128)⟩,⟨⟨Z583,Z4052,Z583,Z583⟩,Z1514,Z2382,Z3477⟩,⟨(R (R Z789 u96 96) u112 112),(R u100 Z1722 100),Z2613,Z3697⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3878,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1063 6),Z1952,Z2824⟩,⟨⟨Z463,Z3969,Z463,Z463⟩,Z1353,Z2205,Z3323⟩,⟨⟨(R u6 Z635 6),Z4074,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1541 32),Z2419,Z3530⟩,⟨(R u89 (R u65 Z835 65) 89),(R u100 Z1773 100),(R u100 Z2676 100),Z3737⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3902,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1127 7),(R u71 Z2000 71),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64)⟩,⟨⟨Z495,Z3993,Z495,Z495⟩,Z1436,(R u100 Z2269 100),Z3376⟩,⟨⟨(R u70 Z679 70),Z4118,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1581 u96 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3579⟩,⟨(R Z894 u84 84),(R u100 Z1835 100),Z2729,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3826,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R u20 Z972 20) u24 24) u28 28),Z1883,(R u56 Z2767 56)⟩,⟨⟨(R u1 Z370 1),Z3930,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 (R u89 Z1257 89) 121),Z2117,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4018,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1486,Z2360,Z3433⟩,⟨⟨(R u71 Z729 71),Z4151,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u65 Z1670 65),(R (R Z2567 u52 52) u58 58),Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1034,(R u6 Z1924 6),Z2806⟩,⟨⟨Z433,Z3951,Z433,Z433⟩,(R u89 Z1303 89),Z2170,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z601 u5 5),Z4057,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1526,(R u48 Z2386 48),Z3508⟩,⟨(R u1 Z795 1),(R u100 Z1730 100),(R (R Z2619 u52 52) u59 59),Z3710⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3882,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1079 u24 24),(R u7 Z1968 7),Z2845⟩,⟨⟨Z472,Z3975,Z472,Z472⟩,(R Z1373 u123 123),(R (R Z2220 u105 105) u123 123),Z3331⟩,⟨⟨(R u6 Z647 6),Z4080,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1546,Z2424,Z3543⟩,⟨Z850,(R u100 Z1778 100),Z2700,Z3756⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3908,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1144 71),Z2005,Z3052⟩,⟨⟨Z506,Z3997,Z506,Z506⟩,(R (R Z1454 u25 25) u61 61),Z2289,Z3384⟩,⟨⟨(R u7 Z691 7),Z4123,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1585 u96 96),(R u57 Z2496 57),Z3596⟩,⟨(R u20 Z902 20),(R u100 Z1845 100),(R (R Z2747 u113 113) u125 125),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3792,(R u1 Z16 1),(R u1 Z16 1)⟩,Z911,(R u100 Z1850 100),Z2753⟩,⟨⟨(R u71 Z313 71),Z3917,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),(R (R Z2061 u112 112) u120 120),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z519,Z4004,Z519,Z519⟩,Z1462,(R (R Z2301 u46 46) u61 61),Z3412⟩,⟨⟨(R u7 Z701 7),Z4130,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R u32 (R (R Z1613 u24 24) u28 28) 32) u64 64),(R u57 Z2505 57),Z3613⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3831,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1004,Z1892,Z2785⟩,⟨⟨(R u65 Z396 65),Z3937,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1269,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z574,Z4026,Z574,Z574⟩,(R u32 Z1492 32),Z2372,Z3441⟩,⟨⟨(R u32 Z745 32),Z4157,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1698,(R (R Z2591 u113 113) u122 122),Z3645⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3866,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1045,(R u70 Z1941 70),(R u56 Z2811 56)⟩,⟨⟨Z443,Z3960,Z443,Z443⟩,(R (R Z1343 u25 25) u28 28),(R (R Z2191 u44 44) u59 59),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩,⟨⟨Z619,Z4063,Z619,Z619⟩,Z1534,Z2393,Z3515⟩,⟨(R u1 Z811 1),Z1746,Z2639,Z3718⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3895,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1102 70),(R u7 Z1978 7),(R Z2855 u120 120)⟩,⟨⟨Z480,Z3980,Z480,Z480⟩,(R (R Z1422 u84 84) u96 96),Z2253,Z3341⟩,⟨⟨(R u70 Z667 70),Z4087,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1571,(R Z2431 u112 112),Z3569⟩,⟨(R u20 Z860 20),Z1789,Z2719,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,Z935,Z1866,(R u56 Z2757 56)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3921,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R (R Z1214 u84 84) u96 96) u120 120),(R u57 Z2074 57),Z3098⟩,⟨⟨Z526,Z4010,Z526,Z526⟩,(R u89 Z1471 89),Z2311,Z3420⟩,⟨⟨(R u71 Z714 71),Z4135,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u1 Z1649 1),Z2547,Z3617⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3837,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1015,(R Z1902 u69 69),Z2796⟩,⟨⟨(R u89 (R u65 Z408 65) 89),Z3942,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,(R (R Z1294 u25 25) u58 58),Z2161,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z578,Z4031,Z578,Z578⟩,(R u32 Z1497 32),(R Z2378 u112 112),Z3452⟩,⟨⟨(R u48 Z752 48),Z4165,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1715 u36 36),Z2606,Z3665⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3875,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1055 u69 69),(R u70 Z1949 70),(R u56 Z2815 56)⟩,⟨⟨Z457,Z3966,Z457,Z457⟩,(R u89 Z1349 89),(R (R Z2195 u44 44) u59 59),Z3320⟩,⟨⟨(R Z628 u69 69),Z4070,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1538 32),Z2399,Z3522⟩,⟨(R u89 (R u65 Z826 65) 89),Z1763,(R Z2645 u123 123),Z3724⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3899,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1122 7),(R u71 Z1994 71),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z487,Z3986,Z487,Z487⟩,Z1428,(R u100 Z2263 100),Z3372⟩,⟨⟨(R u70 Z674 70),Z4114,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1576,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3575⟩,⟨Z880,(R u100 Z1829 100),(R Z2724 u61 61),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z945 u84 84),(R Z1876 u5 5),(R u56 Z2764 56)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3927,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 (R u89 Z1251 89) 121),(R u57 Z2081 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4014,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u32 Z1483 32),(R Z2326 u125 125),Z3427⟩,⟨⟨(R u71 Z723 71),Z4147,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u1 Z1656 1),(R (R Z2563 u52 52) u58 58),Z3625⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1027 u5 5),(R u6 Z1915 6),(R Z2802 u120 120)⟩,⟨⟨Z425,Z3948,Z425,Z425⟩,(R u89 Z1298 89),(R (R Z2167 u105 105) u122 122),(R u128 Z3246 128)⟩,⟨⟨Z590,Z4053,Z590,Z590⟩,Z1516,(R u48 Z2383 48),Z3479⟩,⟨(R (R Z790 u96 96) u112 112),Z1724,(R (R Z2615 u52 52) u59 59),Z3706⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3879,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1074 6),Z1958,Z2832⟩,⟨⟨Z466,Z3970,Z466,Z466⟩,(R u89 Z1360 89),Z2214,Z3325⟩,⟨⟨(R u6 Z638 6),Z4075,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1543 32),Z2420,Z3531⟩,⟨Z845,(R u100 Z1774 100),(R u100 Z2681 100),Z3738⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3903,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1129 7),(R u71 Z2002 71),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64)⟩,⟨⟨Z496,Z3994,Z496,Z496⟩,(R (R Z1450 u25 25) u61 61),(R Z2272 u112 112),Z3378⟩,⟨⟨Z682,Z4120,Z682,Z682⟩,(R Z1582 u96 96),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3589⟩,⟨(R Z895 u84 84),(R u100 Z1837 100),Z2730,Z3780⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3827,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R (R u20 Z973 20) u24 24) u28 28) u52 52),Z1884,(R u56 Z2768 56)⟩,⟨⟨(R u1 Z373 1),Z3933,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 (R u89 Z1258 89) 121),Z2126,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z555,Z4021,Z555,Z555⟩,Z1487,Z2361,Z3434⟩,⟨⟨(R u71 Z730 71),Z4152,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u65 Z1673 65),Z2579,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1037,(R Z1926 u46 46),(R u56 Z2807 56)⟩,⟨⟨Z434,Z3952,Z434,Z434⟩,Z1312,Z2181,(R u128 Z3291 128)⟩,⟨⟨(R Z602 u5 5),Z4058,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1528 u96 96),(R u48 Z2387 48),Z3509⟩,⟨(R u1 Z798 1),(R u100 Z1731 100),(R Z2620 u59 59),Z3712⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3883,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1089 70),(R u7 Z1971 7),Z2846⟩,⟨⟨Z473,Z3976,Z473,Z473⟩,Z1404,(R Z2221 u123 123),Z3333⟩,⟨⟨(R u6 Z650 6),Z4081,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1547,Z2425,Z3563⟩,⟨Z852,(R u100 Z1780 100),Z2701,Z3757⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3909,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1146 71),Z2011,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z507,Z3998,Z507,Z507⟩,(R u89 Z1455 89),(R (R Z2297 u46 46) u61 61),Z3385⟩,⟨⟨(R u7 Z694 7),Z4125,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1590 32),(R u57 Z2497 57),Z3601⟩,⟨(R u20 Z903 20),(R u100 Z1846 100),(R (R Z2748 u113 113) u125 125),Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
