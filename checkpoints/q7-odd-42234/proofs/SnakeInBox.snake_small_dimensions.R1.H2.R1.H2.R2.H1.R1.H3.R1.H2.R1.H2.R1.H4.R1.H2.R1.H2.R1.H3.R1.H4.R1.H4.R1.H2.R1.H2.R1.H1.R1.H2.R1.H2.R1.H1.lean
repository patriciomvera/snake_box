import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2440934 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424597) (lf 286739) (lf 286739)) (lf 11879686315) (lf 99135754527527676485877828) (lf 13134568226422340206628)) (node (node (lf 30238650343447) (lf 117657945423896) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163456660) (lf 13893198023) (lf 9150666052578913616040)) (node (node (lf 10805813403) (lf 119859653066816) (lf 10805813403) (lf 10805813403)) (lf 104466155389082) (lf 66526426882133) (lf 811091)) (node (lf 125905692565667) (lf 106115288670369) (lf 123709890977997) (lf 3293453))) (node (node (node (lf 368669) (lf 3342687) (lf 368669) (lf 368669)) (lf 7449468967) (lf 8560262142083443769480) (lf 13208364209916567371814)) (node (node (lf 1253401) (lf 119858042454056) (lf 1253401) (lf 1253401)) (lf 31339772813353) (lf 132506252353741) (lf 16980517101)) (node (node (lf 4228112407) (lf 138551887888456) (lf 4228112407) (lf 4228112407)) (lf 106115557187741) (lf 123709622509781) (lf 136904835801273)) (node (lf 56628540203047) (lf 46734143692867) (lf 8265136760400524181660) (lf 3440925))) (node (node (node (lf 1812127763) (lf 3309935) (lf 1812127763) (lf 1812127763)) (lf 11216124835161333678124) (lf 981897982156300482) (lf 66527500754985)) (node (node (lf 119309428007061) (lf 125356405981236) (lf 119309428007061) (lf 119309428007061)) (lf 66524279021593) (lf 51132995625029) (lf 1957999)) (node (node (lf 53330676293657) (lf 136353804124246) (lf 53330676293657) (lf 53330676293657)) (lf 9298010295745849426076) (lf 136904298930329) (lf 8389599345)) (node (lf 89464347826477860678582308) (lf 125908377215173) (lf 122610245099727) (lf 3473717))) (node (node (node (lf 99516071190675) (lf 3187075) (lf 99516071190675) (lf 99516071190675)) (lf 3691405331) (lf 14832738501) (lf 136904835915945)) (node (node (lf 120409073885339) (lf 138550679928886) (lf 120409073885339) (lf 120409073885339)) (lf 136901614182553) (lf 990910679573102740) (lf 132507192107217)) (node (node (lf 11476967587) (lf 138553766936676) (lf 11476967587) (lf 11476967587)) (lf 864796144299327662) (lf 999920078253801626) (lf 3293443)) (node (lf 102816082665643) (lf 113812943986883) (lf 1013431976714764496) (lf 3359043)))) (node (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (lf 11879686309) (lf 119310502125765) (lf 130307766132933)) (node (node (lf 47832447049751) (lf 126454038577176) (lf 47832447049751) (lf 47832447049751)) (lf 34638307581975) (lf 16040714439) (lf 15973843146)) (node (node (lf 10805813397) (lf 131954281152576) (lf 10805813397) (lf 10805813397)) (lf 33539064504349) (lf 53332287348761) (lf 2040039)) (node (lf 125906229469349) (lf 869299194305052832) (lf 139103053766869) (lf 3244303))) (node (node (node (lf 1679517) (lf 3424613) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 50033081278531) (lf 16040927463)) (node (node (lf 48929945346057) (lf 131952670539816) (lf 48929945346057) (lf 48929945346057)) (lf 35737953558553) (lf 1080987069898670284) (lf 15906676941)) (node (node (lf 10805829783) (lf 123159530176596) (lf 10805829783) (lf 10805829783)) (lf 139100906021045) (lf 123709622509721) (lf 8255135803)) (node (lf 100616656707747) (lf 46734412161093) (lf 1826911) (lf 3227943))) (node (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 6241787981) (lf 66527500738601)) (node (node (lf 7969822190145161576596) (lf 138550545711156) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719529) (lf 12544200349672429731908) (lf 16175194343)) (node (node (lf 123705863954585) (lf 125358956118106) (lf 123705863954585) (lf 123705863954585)) (lf 35738356211759) (lf 9150593986187843141784) (lf 8389533761)) (node (lf 97318121824421) (lf 1026937276696404162) (lf 1004422578034032798) (lf 3408183))) (node (node (node (lf 117110136283283) (lf 3416479) (lf 117110136283283) (lf 117110136283283)) (lf 29140480991253) (lf 1695823) (lf 132506789388457)) (node (node (lf 120409073868947) (lf 116560715481146) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 47834326425623) (lf 132507057856689)) (node (node (lf 29139809902627) (lf 138553901154406) (lf 29139809902627) (lf 29139809902627)) (lf 1581121) (lf 53332555817045) (lf 3449251)) (node (lf 12550774955) (lf 127007486189767) (lf 1013431976446263456) (lf 3227975)))) (node (node (node (node (lf 40134926082057) (lf 3490135) (lf 40134926082057) (lf 40134926082057)) (lf 15906218149) (lf 128107132035269) (lf 129757943210148)) (node (node (lf 118207768879251) (lf 1245208) (lf 118207768879251) (lf 118207768879251)) (lf 11437260579666835849238) (lf 62128917192777) (lf 15973564586)) (node (node (lf 14832345237) (lf 116561655005256) (lf 14832345237) (lf 14832345237)) (lf 35738221977645) (lf 53332287332425) (lf 1892535)) (node (lf 1026919682631049378) (lf 5033730115) (lf 123709890928845) (lf 3227925))) (node (node (node (lf 148439304618014) (lf 3359079) (lf 148439304618014) (lf 148439304618014)) (lf 16040452267) (lf 13893214411) (lf 1071984270166769830)) (node (node (lf 84628054252200188107210760) (lf 100067638165556) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953542185) (lf 5704933395) (lf 139104396091621)) (node (node (lf 12819095707) (lf 136353669906516) (lf 12819095707) (lf 12819095707)) (lf 106115557138589) (lf 123709622493385) (lf 8389369917)) (node (lf 127005338427555) (lf 112713432342723) (lf 52232909938767) (lf 3522857))) (node (node (node (lf 46730922074131) (lf 3539315) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607913) (lf 7315628109) (lf 132506789404901)) (node (node (lf 1269787) (lf 109963377180726) (lf 1269787) (lf 1269787)) (lf 106115288703129) (lf 12544200349672429617172) (lf 132507192058031)) (node (node (lf 123708011454621) (lf 125359358771296) (lf 123708011454621) (lf 123708011454621)) (lf 11732417495893935505438) (lf 104576584816600607743361050) (lf 8120967233)) (node (lf 8560118009301034123428) (lf 47833655337027) (lf 123710025212065) (lf 3522871))) (node (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (lf 11363464594523139899412) (lf 7449731147) (lf 136905372803273)) (node (node (lf 2214830107) (lf 125356808634426) (lf 2214830107) (lf 2214830107)) (lf 94905178115550791936065562) (lf 12617996333166656798742) (lf 1085498367919587504)) (node (node (lf 55528357437477) (lf 1966192) (lf 55528357437477) (lf 55528357437477)) (lf 35738356162593) (lf 68725718605901) (lf 3383707)) (node (lf 12550758563) (lf 1035941177416278210) (lf 6778806307) (lf 3457353)))) (node (node (node (node (lf 110512261243017) (lf 3490139) (lf 110512261243017) (lf 110512261243017)) (lf 4228259887) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 819742003801809042) (lf 105564391079976) (lf 819742003801809042) (lf 819742003801809042)) (lf 12282290327) (lf 132505178595529) (lf 68726792429613)) (node (node (lf 2214846487) (lf 125357748158536) (lf 2214846487) (lf 2214846487)) (lf 68723570810909) (lf 48933972287513) (lf 1693419987324829752)) (node (lf 30239724216359) (lf 13624713411) (lf 139103322218653) (lf 3490073))) (node (node (node (lf 13825851550) (lf 3539303) (lf 13825851550) (lf 13825851550)) (lf 8781505959783715651750) (lf 120410416439491) (lf 57731273498697)) (node (node (lf 101715094462601) (lf 116560312827956) (lf 101715094462601) (lf 101715094462601)) (lf 66524279119913) (lf 6107586627) (lf 139104396091565)) (node (node (lf 14966841503) (lf 123159664394326) (lf 14966841503) (lf 14966841503)) (lf 139100905971885) (lf 119311307448473) (lf 16980476092)) (node (lf 1035927981531652258) (lf 125907840311491) (lf 123710025195727) (lf 3244337))) (node (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (lf 3959857203) (lf 15906480331) (lf 136905372803303)) (node (node (lf 102815008792731) (lf 123157516910646) (lf 102815008792731) (lf 102815008792731)) (lf 136901614280857) (lf 990910679573102740) (lf 1974385)) (node (node (lf 2885984291) (lf 138553498501216) (lf 2885984291) (lf 2885984291)) (lf 106115691372719) (lf 122610245001371) (lf 3195139)) (node (lf 8560118009301034107016) (lf 56630687883331) (lf 123709890961617) (lf 3277119))) (node (node (node (lf 954862087519248530) (lf 102264782405656) (lf 954862087519248530) (lf 954862087519248530)) (lf 103366442524836) (lf 14027448523) (lf 9150666052579048063176)) (node (node (lf 4093878293) (lf 1523770) (lf 4093878293) (lf 4093878293)) (lf 104466222637226) (lf 999917878962077846) (lf 1085497268139327664)) (node (lf 10773348923201055662114) (lf 106115691323553) (lf 68725718556749) (lf 3178765)) (node (lf 7315234859) (lf 1646665) (lf 59930162520133) (lf 3211601))))) (node (node (node (node (node (lf 548899) (lf 3473749) (lf 548899) (lf 548899)) (lf 11611234469) (lf 99135754527523827993837576) (lf 13134550210374361710628)) (node (node (lf 47830836387863) (lf 119856968712216) (lf 47830836387863) (lf 47830836387863)) (lf 1499191) (lf 14966972619) (lf 16040960203)) (node (node (lf 10537361557) (lf 123158187999296) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 48934106603545) (lf 811059)) (node (lf 125906229436579) (lf 7121298999747529801888) (lf 139103322218715) (lf 3326221))) (node (node (node (lf 630829) (lf 3514795) (lf 630829) (lf 630829)) (lf 7449600047) (lf 8560262142083443753096) (lf 13208337187768711561254)) (node (node (lf 13745439023113) (lf 123156577386536) (lf 13745439023113) (lf 13745439023113)) (lf 31339772813337) (lf 132506252353737) (lf 16175177933)) (node (node (lf 6375596055) (lf 1638472) (lf 6375596055) (lf 6375596055)) (lf 139101174472891) (lf 119311441764505) (lf 136904768684216)) (node (lf 10846928735012546469922) (lf 55530236715075) (lf 9298167940976811344028) (lf 3178785))) (node (node (node (lf 3422740499) (lf 3342703) (lf 3422740499) (lf 3422740499)) (lf 106114751783085) (lf 1679437) (lf 57731273269289)) (node (node (lf 101715631349897) (lf 126455917625396) (lf 101715631349897) (lf 101715631349897)) (lf 106115288719541) (lf 46734814781461) (lf 62129856897103)) (node (node (lf 10625756950164884652056) (lf 138552827412566) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 9298023808193998979228) (lf 136903761928345) (lf 8389599329)) (node (lf 89464347826474012186542088) (lf 125908377247941) (lf 122610245099679) (lf 3506485))) (node (node (node (lf 117108257235091) (lf 3219847) (lf 117108257235091) (lf 117108257235091)) (lf 3959840803) (lf 15906480325) (lf 128108608430249)) (node (node (lf 102815008776339) (lf 1490998) (lf 102815008776339) (lf 102815008776339)) (lf 7084382990303170461848) (lf 1761367) (lf 132507192074449)) (node (node (lf 11476983971) (lf 1867876) (lf 11476983971) (lf 11476983971)) (lf 864796144299327646) (lf 120960977551514) (lf 3326211)) (node (lf 11745468587) (lf 118210990497987) (lf 8302034753247350751392) (lf 3457347)))) (node (node (node (node (lf 1597603) (lf 3408215) (lf 1597603) (lf 1597603)) (lf 12685025453) (lf 128107132035271) (lf 130307766132901)) (node (node (lf 10256632915856673923090) (lf 131951596797976) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11437260579666835947558) (lf 16040845519) (lf 15973843114)) (node (node (lf 12684894365) (lf 136352327729216) (lf 12684894365) (lf 12684894365)) (lf 68723570860085) (lf 66526426882121) (lf 2040023)) (node (lf 125906229502117) (lf 869299194036617376) (lf 121510733455517) (lf 3260687))) (node (node (node (lf 1679533) (lf 3457381) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 1486237360290627659) (lf 15638257863)) (node (node (lf 84626873552489231146975240) (lf 136350717116456) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 31339772715033) (lf 5839167571) (lf 15906676909)) (node (node (lf 12819112095) (lf 125358553464916) (lf 12819112095) (lf 12819112095)) (lf 139100906021037) (lf 136903762043081) (lf 2072701)) (node (lf 127004935774371) (lf 55530505183301) (lf 53332690034775) (lf 3375401))) (node (node (node (lf 84672462880915) (lf 3424627) (lf 84672462880915) (lf 84672462880915)) (lf 106114751766697) (lf 7315529805) (lf 57731139051561)) (node (node (lf 7969822186296669536392) (lf 1474612) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719513) (lf 12544200349672429731860) (lf 16175194319)) (node (node (lf 123708011454623) (lf 126458467762266) (lf 123708011454623) (lf 123708011454623)) (lf 35738356211743) (lf 1794139) (lf 8389402689)) (node (lf 128104984289445) (lf 1026937276964839618) (lf 1843297) (lf 3424567))) (node (node (node (lf 99516339658901) (lf 3441021) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608782372) (lf 7449747535) (lf 136904835899593)) (node (node (lf 837756402579759250) (lf 117660227125306) (lf 837756402579759250) (lf 837756402579759250)) (lf 94902964506261946789871642) (lf 12617996333166656897094) (lf 132507057660081)) (node (node (lf 55528088969251) (lf 1884262) (lf 55528088969251) (lf 55528088969251)) (lf 35738356260913) (lf 68725987057755) (lf 3482023)) (node (lf 102816082649251) (lf 127007486173379) (lf 1013430876934635680) (lf 3342663)))) (node (node (node (node (lf 145138219417609) (lf 3539287) (lf 145138219417609) (lf 145138219417609)) (lf 15906349229) (lf 128107668906181) (lf 127558718357668)) (node (node (lf 100615985504407) (lf 98967321215016) (lf 100615985504407) (lf 100615985504407)) (lf 12416639127) (lf 12396716473473078771788) (lf 1941613)) (node (node (lf 14832607389) (lf 117661166649416) (lf 14832607389) (lf 14832607389)) (lf 35738221977629) (lf 66526963769429) (lf 1761463)) (node (lf 1368103) (lf 6644342851) (lf 139103322218709) (lf 3277079))) (node (node (node (lf 1433759) (lf 3408231) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 120410282221763) (lf 1908841)) (node (node (lf 84628054252200188107194376) (lf 102266661453876) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953542169) (lf 6107619411) (lf 132507057823949)) (node (node (lf 14966579355) (lf 138552693194836) (lf 14966579355) (lf 14966579355)) (lf 139101174472885) (lf 136904298930389) (lf 14020088513050138345532)) (node (lf 819750800968704162) (lf 117111478853827) (lf 52232909938719) (lf 3244331))) (node (node (node (lf 29139004465171) (lf 3252619) (lf 29139004465171) (lf 29139004465171)) (lf 864788446912544936) (lf 14027432139) (lf 136904835916005)) (node (node (lf 50031738724379) (lf 116560447045686) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184565) (lf 119311307415701) (lf 16040911055)) (node (node (lf 123708011454617) (lf 126458870415456) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405495) (lf 122610379350219) (lf 7584096321)) (node (lf 8560081976655523119240) (lf 56629748359235) (lf 123710025179345) (lf 3359035))) (node (node (node (lf 810733705035423890) (lf 92369177608216) (lf 810733705035423890) (lf 810733705035423890)) (lf 11363464596172608667668) (lf 6375989319) (lf 136905372803241)) (node (node (lf 1946378261) (lf 126456320278586) (lf 1946378261) (lf 1946378261)) (lf 105016045559979) (lf 12617996332616565440534) (lf 8892402629997261095088)) (node (node (lf 55528894308389) (lf 138555109113976) (lf 55528894308389) (lf 55528894308389)) (lf 96716463925156082222497824) (lf 53332555767885) (lf 3178761)) (node (lf 837765199746654370) (lf 1035945575462789314) (lf 6913024067) (lf 3490121)))) (node (node (node (node (lf 11275534473) (lf 3342685) (lf 11275534473) (lf 11275534473)) (lf 7449485359) (lf 7969930299079227113608) (lf 57731273252903)) (node (node (lf 963857191877664914) (lf 109962437656616) (lf 963857191877664914) (lf 963857191877664914)) (lf 855785096552431766) (lf 132506252353743) (lf 13429734148748914294828)) (node (node (lf 6375612447) (lf 126457259802696) (lf 6375612447) (lf 6375612447)) (lf 95509714830349899919622172) (lf 66526426865689) (lf 16712016089)) (node (lf 56628003282983) (lf 13624729795) (lf 139103053717709) (lf 3522841))) (node (node (node (lf 1543675923) (lf 3309933) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 13893198019) (lf 57731273498665)) (node (node (lf 101715631349909) (lf 117659824472116) (lf 101715631349909) (lf 101715631349909)) (lf 66524279119897) (lf 6107586579) (lf 139104127590605)) (node (node (lf 8191210140627843104918) (lf 125358687682646) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971869) (lf 136903762026649) (lf 16980345020)) (node (lf 1384489) (lf 125908377182403) (lf 123710025195679) (lf 3375413))) (node (node (node (lf 46732801155093) (lf 3473785) (lf 46732801155093) (lf 46732801155093)) (lf 3557187619) (lf 14027432133) (lf 132506789404873)) (node (node (lf 120407194837147) (lf 125356540198966) (lf 120407194837147) (lf 120407194837147)) (lf 106115288604825) (lf 120960776315028) (lf 62129856946257)) (node (node (lf 3422871587) (lf 1835104) (lf 3422871587) (lf 3422871587)) (lf 106115691372703) (lf 122060556427466) (lf 3219847)) (node (lf 1400875) (lf 56630687948871) (lf 123709890961569) (lf 3350935))) (node (node (node (lf 1237015) (lf 105563317338136) (lf 1237015) (lf 1237015)) (lf 103366442524820) (lf 14027448519) (lf 9150666052579048063144)) (node (node (lf 6241361941) (lf 109964048269376) (lf 6241361941) (lf 6241361941)) (lf 104466222637210) (lf 1777753) (lf 1007715)) (node (lf 99517145063587) (lf 106115557171377) (lf 68725718556701) (lf 3195149)) (node (lf 3288703013) (lf 40136939708425) (lf 59930430971941) (lf 3342673))))) (node (node (node (node (node (lf 141841429446674) (lf 3490133) (lf 141841429446674) (lf 141841429446674)) (lf 12684992683) (lf 99135754527527676485877768) (lf 13134568224772871192612)) (node (node (lf 47832447000599) (lf 123155503644696) (lf 47832447000599) (lf 47832447000599)) (lf 31339772698647) (lf 16040714443) (lf 15906463915)) (node (node (lf 12684861595) (lf 125357211287616) (lf 12684861595) (lf 12684861595)) (lf 35738222026805) (lf 53332287348809) (lf 679987)) (node (lf 99517413531813) (lf 869299194305118384) (lf 123709890977949) (lf 3162383))) (node (node (node (lf 147339658756124) (lf 3375461) (lf 147339658756124) (lf 147339658756124)) (lf 11879702699) (lf 1663051) (lf 13208364209916567142438)) (node (node (lf 31337759301653) (lf 125355600674856) (lf 31337759301653) (lf 31337759301653)) (lf 66524279136309) (lf 1008921229322191048) (lf 16175177901)) (node (node (lf 6375858207) (lf 117661971955796) (lf 6375858207) (lf 6375858207)) (lf 103916399665325) (lf 123709622509769) (lf 8389615707)) (node (lf 10847144907794660253730) (lf 55530505150531) (lf 9298154428528259072156) (lf 3178789))) (node (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 7315497035) (lf 62129454227529)) (node (node (lf 6789122479188201341064) (lf 131953475846196) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974313) (lf 51133264076821) (lf 62129856897071)) (node (node (lf 10625756967207516225564) (lf 1753174) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1564735) (lf 8265118743802991411352) (lf 8389599297)) (node (lf 89464347826477860678582280) (lf 954875284611965122) (lf 1008928926708908190) (lf 3522869))) (node (node (node (lf 99516339626131) (lf 3375485) (lf 99516339626131) (lf 99516339626131)) (lf 3959840787) (lf 15906611405) (lf 136905372803301)) (node (node (lf 120407194820755) (lf 105565599039546) (lf 120407194820755) (lf 120407194820755)) (lf 9150418326558640242840) (lf 48934106488855) (lf 132507192074417)) (node (node (lf 93469629776035) (lf 131956831289446) (lf 93469629776035) (lf 93469629776035)) (lf 864796144030826654) (lf 122060489179290) (lf 3350935)) (node (lf 102815948431523) (lf 127007083520195) (lf 1013431976714764448) (lf 3490115)))) (node (node (node (node (lf 13020446866) (lf 3424599) (lf 13020446866) (lf 13020446866)) (lf 15906250925) (lf 119310502125705) (lf 128108474179749)) (node (node (lf 87421443301523) (lf 136349643374616) (lf 87421443301523) (lf 87421443301523)) (lf 11437260579666835947542) (lf 8781650092566125297862) (lf 130857723052202)) (node (node (lf 14832378013) (lf 138551351017536) (lf 14832378013) (lf 14832378013)) (lf 68723570860077) (lf 48934106505241) (lf 2039991)) (node (lf 810742502202319010) (lf 869298094524989600) (lf 139103053766861) (lf 3293455))) (node (node (node (lf 13691617436) (lf 3506533) (lf 13691617436) (lf 13691617436)) (lf 11745452199) (lf 113813212455107) (lf 131407143297191)) (node (node (lf 84628054252200188107210772) (lf 138549740404776) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279136297) (lf 6107603027) (lf 16980484301)) (node (node (lf 14966595743) (lf 126458065109076) (lf 14966595743) (lf 14966595743)) (lf 139100906021021) (lf 119311441666201) (lf 8389501021)) (node (lf 100617059377319) (lf 55531042054213) (lf 53332690001999) (lf 3408169))) (node (node (node (lf 1220629) (lf 3473779) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 6241755205) (lf 62129453998121)) (node (node (lf 7969822190145161576584) (lf 102266795671606) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184567) (lf 12544182333624451366932) (lf 16175194287)) (node (node (lf 106113677893785) (lf 138553095848026) (lf 106113677893785) (lf 106113677893785)) (lf 34638576148527) (lf 104576584825608357357961290) (lf 8121098337)) (node (lf 101716705222793) (lf 1026937276964864197) (lf 53332690051153) (lf 3473719))) (node (node (node (lf 117108525703317) (lf 3473789) (lf 117108525703317) (lf 117108525703317)) (lf 11363464596172608782356) (lf 5302214727) (lf 136904835899561)) (node (node (lf 981871590655615122) (lf 119859250413626) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124558541550665770) (lf 12617996333166656897046) (lf 132506789224625)) (node (node (lf 55528894275619) (lf 136355548954736) (lf 55528894275619) (lf 55528894275619)) (lf 35738356260897) (lf 68725718605909) (lf 3514795)) (node (lf 11745452195) (lf 127008023044291) (lf 6913040483) (lf 3375433)))) (node (node (node (node (lf 145140366901257) (lf 3359067) (lf 145140366901257) (lf 145140366901257)) (lf 8707709976289488486564) (lf 128107668971721) (lf 129757741613220)) (node (node (lf 118208171548823) (lf 100066832859176) (lf 118208171548823) (lf 118208171548823)) (lf 105015642742935) (lf 114912858317001) (lf 68727060930661)) (node (node (lf 8117414157133615939732) (lf 119860189937736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311925) (lf 53332287332377) (lf 136354878636214)) (node (lf 30239321546787) (lf 97322144410151951708749891) (lf 123709890928797) (lf 3375385))) (node (node (node (lf 1695903) (lf 3457383) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 13758980291) (lf 62129454243941)) (node (node (lf 88520954929301) (lf 105565196386356) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023605) (lf 5839151171) (lf 132507057823917)) (node (node (lf 12819095703) (lf 1736788) (lf 12819095703) (lf 12819095703)) (lf 139101174472877) (lf 123709622493337) (lf 139104127525053)) (node (lf 1035923583082487970) (lf 125907571876035) (lf 12913153249393756454942) (lf 3309867))) (node (node (node (lf 46732801122323) (lf 3375481) (lf 46732801122323) (lf 46732801122323)) (lf 1080961229026328744) (lf 13758980293) (lf 128108608659657)) (node (node (lf 50031738707987) (lf 117659958689846) (lf 50031738707987) (lf 50031738707987)) (lf 101716973658265) (lf 121510330671253) (lf 16040911023)) (node (node (lf 864779649745649816) (lf 131956428636256) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115691405487) (lf 122610379350171) (lf 3162371)) (node (lf 8560118005452542083208) (lf 56630151028807) (lf 123710025179297) (lf 3391803))) (node (node (node (lf 954848893111279762) (lf 98966247473176) (lf 954848893111279762) (lf 954848893111279762)) (lf 103916265447573) (lf 7449731143) (lf 132506789159081)) (node (node (lf 2214830101) (lf 131953878499386) (lf 2214830101) (lf 2214830101)) (lf 103916399583387) (lf 14967054551) (lf 1085498367919390896)) (node (node (lf 55528894341157) (lf 2031736) (lf 55528894341157) (lf 55528894341157)) (lf 106115691421857) (lf 68725987057749) (lf 3211529)) (node (lf 1417261) (lf 1035945575865450695) (lf 6913024035) (lf 3162443)))) (node (node (node (node (lf 13423018121) (lf 3277151) (lf 13423018121) (lf 13423018121)) (lf 4228243499) (lf 8560226109437932765320) (lf 56631493189671)) (node (node (lf 963870386419859607) (lf 116559507521576) (lf 963870386419859607) (lf 963870386419859607)) (lf 1515577) (lf 123709085556937) (lf 13429788193594314162220)) (node (node (lf 2080595991) (lf 131954818023496) (lf 2080595991) (lf 2080595991)) (lf 106115557187765) (lf 66526963769417) (lf 16712016057)) (node (lf 56628540153895) (lf 111063963566275) (lf 139103053717661) (lf 3244315))) (node (node (node (lf 1812111379) (lf 3342701) (lf 1812111379) (lf 1812111379)) (lf 35737416605737) (lf 14698537163) (lf 62129454243913)) (node (node (lf 119307817394325) (lf 119858847760436) (lf 119307817394325) (lf 119307817394325)) (lf 35737953443865) (lf 1744981) (lf 139104127590573)) (node (node (lf 1318945) (lf 126458199326806) (lf 1318945) (lf 1318945)) (lf 7084401006900703232156) (lf 136904298930377) (lf 139104060407996)) (node (lf 31338833174537) (lf 117111747322053) (lf 123710025162959) (lf 3391797))) (node (node (node (lf 46732801187861) (lf 3506553) (lf 46732801187861) (lf 46732801187861)) (lf 3557187603) (lf 14832771277) (lf 132506789404841)) (node (node (lf 102814874558611) (lf 126456051843126) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184553) (lf 118761551593620) (lf 62129856946225)) (node (node (lf 6644129827) (lf 126459138850916) (lf 6644129827) (lf 6644129827)) (lf 105015911309487) (lf 999920078253801626) (lf 3227907)) (node (lf 1342097980676988962) (lf 12027664488512367419458) (lf 123709890896033) (lf 3408193))) (node (node (node (lf 30238247673875) (lf 109961363914776) (lf 30238247673875) (lf 30238247673875)) (lf 101167217803412) (lf 14966989007) (lf 8855486620552901755048)) (node (node (lf 6241624093) (lf 116561118134336) (lf 6241624093) (lf 6241624093)) (lf 855787295844155546) (lf 53332287348821) (lf 1007699)) (node (lf 125905424130211) (lf 106115557171361) (lf 105181121531399715726917660) (lf 3244301)) (node (lf 4094042157) (lf 48933166964745) (lf 57731139018789) (lf 3375445))))) (node (node (node (node (node (lf 1335443) (lf 3539285) (lf 1335443) (lf 1335443)) (lf 15906218155) (lf 99135754527527676485861384) (lf 13134568226422339960868)) (node (node (lf 47832446984211) (lf 125354526933016) (lf 47832446984211) (lf 47832446984211)) (lf 30239992635415) (lf 14966972615) (lf 16040681643)) (node (node (lf 14832345243) (lf 126456722931776) (lf 14832345243) (lf 14832345243)) (lf 33539064504365) (lf 66526963769431) (lf 1666398938913718322)) (node (lf 125905692598437) (lf 869299194305118368) (lf 121510733455565) (lf 3211535))) (node (node (node (lf 1417373) (lf 3391845) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 50032947060803) (lf 13208364209366475784230)) (node (node (lf 31337759301641) (lf 126455112319016) (lf 31337759301641) (lf 31337759301641)) (lf 35737953558569) (lf 1080978823360118984) (lf 16980484325)) (node (node (lf 10805829787) (lf 119860995244116) (lf 10805829787) (lf 10805829787)) (lf 103916399665309) (lf 136904298930391) (lf 8389615675)) (node (lf 96218610196643) (lf 55531042021443) (lf 9298167940976408625308) (lf 3309861))) (node (node (node (lf 10403094675) (lf 3359091) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 5436448837) (lf 66527500738633)) (node (node (lf 7969714099905612644488) (lf 136351522422836) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107974297) (lf 51132995510293) (lf 1648379043718479918)) (node (node (lf 106113677910169) (lf 123159932829786) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244535) (lf 9150562459341049888920) (lf 8389533793)) (node (lf 89464347826477860678565896) (lf 1026932878649893058) (lf 1008928926440472734) (lf 3359031))) (node (node (node (lf 117108525670547) (lf 3391869) (lf 117108525670547) (lf 117108525670547)) (lf 1482805) (lf 8707854109071898132676) (lf 132506789388489)) (node (node (lf 120409073901723) (lf 109963645616186) (lf 120409073901723) (lf 120409073901723)) (lf 9150449853405433495704) (lf 52232641470535) (lf 132507057856721)) (node (node (lf 1351717) (lf 136354877866086) (lf 1351717) (lf 1351717)) (lf 860289795624386718) (lf 1810525) (lf 3416479)) (node (lf 11611234467) (lf 118211393167559) (lf 1013431976714698912) (lf 3162439)))) (node (node (node (node (lf 1122313) (lf 3473751) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 119311039013061) (lf 129757943210180)) (node (node (lf 100615582834835) (lf 138548666662936) (lf 100615582834835) (lf 100615582834835)) (lf 11437233557518980268054) (lf 1712209) (lf 15839346858)) (node (node (lf 12684861589) (lf 1572928) (lf 12684861589) (lf 12684861589)) (lf 68723570860061) (lf 66526426882073) (lf 1892567)) (node (lf 1026915284316102818) (lf 4765294659) (lf 139103053766813) (lf 3326223))) (node (node (node (lf 385055) (lf 3539301) (lf 385055) (lf 385055)) (lf 12819226795) (lf 120410416455883) (lf 15503777959)) (node (node (lf 84628054252196339615170568) (lf 1376296) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524279136281) (lf 5704933443) (lf 16980484269)) (node (node (lf 10671579287) (lf 131955623329876) (lf 10671579287) (lf 10671579287)) (lf 106115557138605) (lf 136903762043033) (lf 8389500989)) (node (lf 127005338443943) (lf 55531042086981) (lf 53332690001951) (lf 3457321))) (node (node (node (lf 29138736029715) (lf 3506547) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607917) (lf 7315497029) (lf 66527500509225)) (node (node (lf 7969822190145161560200) (lf 105565330604086) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288703145) (lf 12544200348022960848916) (lf 132507192058063)) (node (node (lf 123705863938201) (lf 1785946) (lf 123705863938201) (lf 123705863938201)) (lf 34638576148511) (lf 104576584825608357357961242) (lf 8121098305)) (node (lf 6789194545579406164104) (lf 1630279) (lf 123710025212113) (lf 3506487))) (node (node (node (lf 117110136316053) (lf 3506557) (lf 117110136316053) (lf 117110136316053)) (lf 11363446580124630417428) (lf 6375989323) (lf 128108474212521)) (node (node (lf 1286173) (lf 123157785346106) (lf 1286173) (lf 1286173)) (lf 94905178124558541550665754) (lf 12617969311018801217558) (lf 1085498367919587536)) (node (node (lf 29140078370853) (lf 138554572243056) (lf 29140078370853) (lf 29140078370853)) (lf 4362592317) (lf 51133398294557) (lf 3547567)) (node (lf 12550791339) (lf 963883583378350274) (lf 6778806339) (lf 3408201)))) (node (node (node (node (lf 145140367032329) (lf 3391835) (lf 145140367032329) (lf 145140367032329)) (lf 3288719399) (lf 119311039013001) (lf 1062977070777794724)) (node (node (lf 118209782161559) (lf 102265856147496) (lf 118209782161559) (lf 118209782161559)) (lf 12819292311) (lf 123709085573321) (lf 68726792429645)) (node (node (lf 1302559) (lf 123158724870216) (lf 1302559) (lf 1302559)) (lf 68723570810925) (lf 66526426865737) (lf 2039929)) (node (lf 56627600613411) (lf 13356277955) (lf 139103322218701) (lf 3408153))) (node (node (node (lf 1695919) (lf 3506535) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 14698520779) (lf 66527500755045)) (node (node (lf 119307280507029) (lf 109963242962996) (lf 119307280507029) (lf 119307280507029)) (lf 31339638497305) (lf 5839151123) (lf 139104396091597)) (node (node (lf 14966579351) (lf 119861129461846) (lf 14966579351) (lf 14966579351)) (lf 139101174472861) (lf 136903762026697) (lf 16980476124)) (node (lf 1035927981531660455) (lf 117111747289283) (lf 123710025195735) (lf 3178801))) (node (node (node (lf 29139004497941) (lf 3408249) (lf 29139004497941) (lf 29139004497941)) (lf 3691421747) (lf 14832738507) (lf 128108608659625)) (node (node (lf 10404224882845128286226) (lf 119858981978166) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614280873) (lf 120960776315076) (lf 1080995317645164718)) (node (node (lf 1008894837821505688) (lf 136354475212896) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115691405471) (lf 121510733373595) (lf 3187075)) (node (lf 8560118009301034123400) (lf 56630687899719) (lf 123710025113761) (lf 3178813))) (node (node (node (lf 954862087250813074) (lf 100065759117336) (lf 954862087250813074) (lf 954862087250813074)) (lf 103915996881045) (lf 7449862223) (lf 136904835670185)) (node (node (lf 4093911069) (lf 138550948364346) (lf 4093911069) (lf 4093911069)) (lf 105015911211163) (lf 14564384919) (lf 1085498367650955440)) (node (node (lf 10773132750418941878306) (lf 2064508) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115691389089) (lf 53332555767837) (lf 3227913)) (node (lf 3020251173) (lf 1035945575865442498) (lf 1876069) (lf 3342667)))) (node (node (node (node (lf 13423149193) (lf 3318163) (lf 13423149193) (lf 13423149193)) (lf 4228243495) (lf 8560262138234951729288) (lf 13208364209916567371846)) (node (node (lf 963870386419851410) (lf 117659019165736) (lf 963870386419851410) (lf 963870386419851410)) (lf 35737953558581) (lf 132505178579145) (lf 16175177957)) (node (node (lf 6375596059) (lf 136352864600136) (lf 6375596059) (lf 6375596059)) (lf 106115557187757) (lf 66526426767385) (lf 16711884985)) (node (lf 56628540137507) (lf 1613893) (lf 9298167940976811344076) (lf 3277083))) (node (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (lf 62126769446953) (lf 14698504387) (lf 66527500755017)) (node (node (lf 101715094446217) (lf 123157382692916) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023593) (lf 48933972369477) (lf 9298240007367613317292)) (node (node (lf 35736342732825) (lf 131955757547606) (lf 35736342732825) (lf 35736342732825)) (lf 9298023808194401632412) (lf 123709622395033) (lf 139104060407996)) (node (lf 89462576903014139050622984) (lf 125907840344261) (lf 123710025162911) (lf 3424565))) (node (node (node (lf 10182981046451145187346) (lf 3539321) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3959873587) (lf 15906513101) (lf 136904835915977)) (node (node (lf 120407060603027) (lf 131953610063926) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184537) (lf 120960574849172) (lf 132507192107241)) (node (node (lf 11208532131) (lf 131956697071716) (lf 11208532131) (lf 11208532131)) (lf 105015911309471) (lf 122060556427418) (lf 3260675)) (node (lf 96218878664867) (lf 12027736546106405347394) (lf 123709622460577) (lf 3547567))) (node (node (node (lf 47830433718291) (lf 116558433779736) (lf 47830433718291) (lf 47830433718291)) (lf 103366241058964) (lf 16040730831) (lf 9150634525732254580904)) (node (node (lf 85837127663781805736280084) (lf 117660629778496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103366643761306) (lf 48934106603593) (lf 1007667)) (node (lf 99517413499043) (lf 106115557105825) (lf 123709890978005) (lf 3260685)) (node (lf 7315365933) (lf 57729259986953) (lf 13134568226422340206660) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p2440934 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c362835180621f641a84b1583e20be2589c3b50c1d2c460c4878e961f058c0dc4b0d8326073a585c70b1249055e093810102ad2c1e583861e961312cc4934b078e0213ba582c4a30ded2c0e1df860e96030c0417c81051331289635a8a248fcf21843f34aff8b121cec57ec55f0ab6084c1b1c105137200b21b0c36300660d8257dc0850a1a13ba57cc59d0b3600b257bc5970b3200b257ac02900560cf2579c4fd153d2bc613e8279021e01d2577c45f094929d62f68a7495db0a9c12f834705152126424870695d705f43084aa18a2212b45504ae984b2095c4664ae582e62b9455f4ae7820a158a3c2c8610f092b964f1826a947b187c51e85fe95c7043c4004aad8e0e2ab42754ae18062022c3c5883f0f252b7e12c826a95bb1324415860293cf18d41d6840113ce1322557c6350bfd20a642c88288fe72abc3f947d18fbe1f4253ec5ed0d2a29f256dc2db07052b66275861f15af20d440749e9879e13aa402c80513d209b23ffc7ff10d22b5642b871895a7262c3fe4ad18cce1be2567c3030e710a2614486248f131e240184acd87ae13ba565c6510c1d277636086f48f8f27743e349bb8e0e070c4dd884695931b0434986f4958f1b5c3444ac580de033a561c25704d52b06026839f09b92afe0b989c49487290c3e34abd8d2617fa55dc4c910621ff255cc05b04dd2ade0ce86208ecf067438386210ece21223e5c8590f952ad60b9826b13c6271a559c0970596033253cc51b00b629e438c4ab190222abe41187ce955b202c4348848955712ac1eb83ad09d6267c2644a4194822a6a554c17304e52a961608aa4954f202442a4aa58c9e1c62551c08509d92a7654e826c95430eb42644a9f8956132254ec8090f752a6e25584ca953326dc300497f8e0e25fc38c4a978b061cea54ac5c90bcd1da63b4873295270f5c3114a9185860e321d5c3ab0bfd2a3e1a3828c951b067431147958f8e21c43ca4a8b89de0fec0574863827e015c056475990c61d623bdc77b00612a2612b828c950f015c13647af80b61eba3bcc77900492a162d485e6950712ac540c05b099529fe3238a7d875a17fa4cac9ef0bfd1d5e3ab899494f70f5c2754a7990ba1db42654a7780b609b253ac3ad0bfe20ac26447f590c21fd2539c39908aa0f2a4ffca7113e21adc4ff4a718e761ce42ce8800943b128450e49f1866e27c2537c45f08b6183a536ca6d0b2e1aec39b4a6d94021cdc39c859913e129ae4dc844094d311841e24a6788c20f2a532c70b1289298652e86bb0d7a2982531ca5d0d721adc530c99d005a297e19b873a94bb1cdc39c83351339296e15b80110165296652c891b0c96229a52cc6390c76226a4cec58f1339295e24284790ded295616d81530199294e29f85e894a30ccc13d4a4f8b7a17824fcc15313f1284e08684651425293637c822b0ddd292e0d381d48fe321143f84a4993ca215a523c20f005929164f284d0948721c4412480d90b22032520c99f09d520264388808947f08fc0e34a3d906220923ecc78b107e1f6251dc6b906721ce251cc3d70c3d28de34f8610946b135413f4a33859e27ea518c2cf13f11e3e18e82788ecb00c43b2878e945f0c2c1774a2d872e0fc2515c3290e7928a60748300944f0c8c39d4a258d6600b23d8c3330e751dbe3b787b0944727bc4e34a218782183a50fc6b70df1287635986f894370d4c17d48018d6e284a3b4c769100128662f686228faf08cc01c431b8fae0c6a3dec8690f79285e31f8718942b128c33a82510ded209e434882694271ae40164a1193161eaa3ccc8230f31283e1de84d6941b1a5431a89c494170ca417d4a0989361bd2503c3c300591ebe25584cc8ed71dac3d74a058e0e1eec438884694070edc26b4a018d7a00b24ffc59b0e6d219e434886693fb262c3dd47678ece20ca4fdc251071527664ec81c293f309441c649f7887e15924fac57f0abd1f163b787c493e70b7412881d693e30cd4016476d8eda20124f7c4cd105720ac422880293db09bc4f5c80513d3208c3e149e78fde279643487fe93c726ac3e049e1906221524efc9b70e311f4e3f8884510b51ea642987a88ee31dc43e949dd8ee2215438c49d993b21eba4edc76d0fe527663b589d790b61c624eac6a70e71274e1ed84eb08ee187a3f4c8530fd1274625985b107b613aa4dac9b50f79273e1998738939b0964185826a9397095c150819d04de188c3dd883190e220c24e4c4610059271e1d68602938b17b430049b988ae26e24e1c6130c22118c35a802c9383184c3088463078926fe0f88690937b1b2434849bb90e21eaa4dcc4590e6d26de41389b590d2215a4d9c7cd106b211441a49b1809a132a4d7c2fb0272157a4d6c0e90abd26ae3b5882a9353021414649a78dfa0eb427f84c8934b0674145499f933e20224d1c4650d1126863b387bd04d9267e3b887fc931b00140ba898c933b1634016499b865a26224ccc68b0d22084c22c802c932f262439c4787846605923bdc7870eb700943ad877a932b1d540024993887e1a3a4c8c05d131f00144c6c0250eaa21843bc498b90e21f1a4c4c6af0d5a00b24c3c31d05f526160cf81a113070014018875910c61e1a4c0c78700611da63b4886a92ff211c438885492fb0e64344497b80de13724bcc97912f62494283892892f7144c280893892f324c44a084fd12ad) (q (ReplayFast.packedGroup 6 0x16dc60c4c31936a09b2617c501176530b602d80ae8d371e0434d4ba182a60b2c5d04c2b8eda1f8a53bc1530bc90ace1598a76985315fc26d4c278bca17ac23e84a6984b27ac2664c1788da166460b4c2393561e32610c1730385280635d8a00983f0ea42004c1d8b26136a60dc1530a522aca60cc58315f9305e2368997066a2bda60ac78518271dcc00a4217838e070c10b82409823160c2db85e494db275419b8a6c981f21244a44c0d80b61332605c61f0e0213aa10dc21b04420712604c5f5032e18825f9cbf30d15301e1cc8455078d301632a8a208fdb1fb42004c0392fa0f1210cc219038930062c484da82bb05740ee49e9895627a25ffc6110c2a19ac1e2483b856e29da34dc83b0d351fb640487ec97fb12ac2754307856e2a1c183875a97f714dc5ed4bef97de156a5fcc69f0c1d2fde30a8bf590461a3a5f9c8230c212fc6008840297df04cc2b14bed8206011c03940fb84b20c2407d4a8784b20c245434beb8d32207a5f4c45309492f9e2838944966315d45984be5824a16b44c04be38bda18ec3014be1843a07725efc24f0df12f761e0861697b70f0426b4bd982d2263a020c4b7008213b25ebc3bb09ad2c8e59184da97ab12c402a84ca97a720d43c64bd18bda2ad25e7c47509d52f362b383030e752f2e39d87390d7a26725e4c5f10bde1d625e3c16303e52f1602e80550ef21df43ab87778eee065c00a81c297872754353866b0e6e1844107899c976f2edc4c48a5c978312ac4a24bbf921e0d1c4714bbd900a2a6a5ddc7a1104a18025dcc21b044207025dbc58f14bd2ed60f3868a976712ac2764bb184b20c245d7c05d04d92eb60968388975700440e24ba98d3e2d925d3c011080d2d96328861095ff05cc3034afd8e762bf439b4ae78b121cdc35385890e761cdc1098aff15ce043c01689b90ac6011c5b24ae78426162426d84df0a6e118c1e3802d07322b9a5d2c2b9060f096418344c384de1c04261860293db016c4f68a80974712bc25887569743025c0644a818a2a2a0241ec4bb0eb91a7634e802510792e7e32789189583209c3de8603158209ba5cec4b9102d2e6e29184d69733184c3078211031929be53784a4860f0c1c5cbc16f04d529ae3538a6b172b2be439b4a6b8d7a1ce410782050c2a1a2c34783bb090a29aa5c9c4cd04de0e7c0b3861297231a9c39b87390c1e11845c7c1130b412e365c6892909fe245a5c6c4fd0a0a24425c5c6a70c221cdc39c820f15f12b661eb8ad897130b7c3914b8781aa263a5c2c59d121d1e761a3890e8b3b11b42ce859b131204764f88738800b20542a7854d09d613b4002811d102e035c12d875d0f3900162f685f100091fae394894e88db1cdc39d83371311001623683df000a1faa2b9c573075e13225c1c5ed102d2e0625984ec857f2e0415f82b511252e0644c82b911692126182884896ff256c4a285ab129d2df612f828a96f711f4243842096f301c4198827a96ef02142784b7596ea2254160887696eb0abc15688728ad7256c2b5894e96e7258c32488ae96e3289401683c30c292dbe0f88b410d152db65a0868896d700dc2418691107e07ca5b4c13701392d9e24383f696cb04cc0754a8d92c622bc4b588e30bda2a325b1c72711f11bfe37e86ff09da2d86558828e95cb0ef420d4aab8766106a438c8db109a22c2434c4dd0222135a42cc255041a214e100868a90a30e641db884e9097001c42544e989d20a3a427c689107e1afa411c161104521360b989cc909701a413e827b041e063a424c2590562211e0b9826a908b10fc1ce483f8d12081c34848238406063240fc1711389206631d8ae48fb713fc55540258fb60092002c7db000900c640f80308ec3207c3b0477f907e1dfa3b1c83f0ec51d7e41f875e8ebb214c3ae479190a61e423bbc8530eed1f8642c87e0902f21a4424481590d2205a3eac8690fa91e8643887a08f0721c43c147df90e220523cdc7df0f351e2e411878a9023208c40c47e5904620421cac84507291c1e42887068fc7213c38347e190961c1a3d0c8470e0d1e364268706872b1f8c1ca478b8fca0e523c1c7e1072903fe3d080fe80631e34018477f8f1600c2012c78300491df63be80248ec71dfc01240058ec600123b0c76100091d7e3af80048ebb1d740024ab58c962ad251ec5ed147929d631c8a7494fb18f453e4a79857629e2431c2b310c52c7e1708b1e957f18ec55f4b1b84062c6a588c2d30f1d21861678b108eab17b42f985f5000a05e43aa88610f492d7e00c80cc96bb10f42ad4b5b892a106a5acc323152d2d5e2f385e102a6151a5aac6a10e712d4e0a6838c96a3122c23e86f6969f1bc423f86f8969b10f4369868896970a8c4d44b498032033a3dfc8590f7d2d1e354868908aa183a5a2c13305f52d0e259892494271ce4509873a96831a8c352802c967f07a417c47858f0a00c259ec4310d112c1e1eb8b069677088c110828a9673015c18c826c81f703ec1364b3782c20be23c0c025103e1e0259ac4b309d52cce38085fe966315ac4934b2f8bbe1be2596c6f108be1bda595c12d07152ca61c28387041a1194593c10d00591d663ac8004964b07bc17c4b23809a09b2590c3230e712c7e33b85430e452c360b38b0c963b011c0818078963705840c84b198032031258bc08510fd1f6610182f88d8b067c2fa86208d87) (ReplayFast.packedGroup 6 0x22bc0ce813f009a017451b8167104609ac3e087bb06921dac4c581f5047a0a3c145802d037e01ec1a28347001e23e4063810106010d2625587c10f761f0c3df8835131620243b6886b051e0a2c0448349072a13242b385790aea1d6c4ad898109460f6c2f085a909d50e5627284c509fa1ccc4ad86fb0946189c36081418d3e1bba09fc29d128a034444884ab04da1f0c3b684cd099e13f42b3895b094617ac2f080c316ce1082068c4ab0a06016c40284cc815725dc19b839f0e1a238c12b870912d61c2c4a2871d0e3e0a742f6879d05ba0b844878891062a02143028175072a09b43e087bb1356262c404828f027e25c406885ff0c72186c49180ab0282003c3b98c5908d21dfc07f895b0697128c21040d192ee0a7438687090e16251419b839f0f3a0b7448788e305c222440428257062a1c7c4b5871d0c0a0e5413687bb13160a341a388f9068a1f0c3cc88090f7e05d40b6869701a2050449183d70a1a2bec43184b708dd050614e870d0e121c2c4a28337073e1e740dd83f9002e02aa09fc69518bd03fe1cb83f681571c34471829d0e121c2c4a28337073e1e7416e890f05c222440428257062a09b43dd898b051a0d2c10f87bf10d61f0c3cc871d0e3e03fc05580af027a0504281895b126a11c434986950d2e25c43ad813f08d22602238c29d0e1a1c243858945066e0e7c3ce82dd121e0c5438f8c5f105a25c4213c4a30bd50e560ba816d010a0c542f68257009a016c02b804f126a136c213886f0f9e20dc416821f051a1a5c2fd834b0efa1d6c3ae8981096a0f6430f847108ee0e5440784f2884f02142f687e508de20b4435886d10521f2c2ff828f043e0a3430d834b084e1dfc4ad8c29129e1c943f0c4b30fc11dfe28485ad16ed109e3f280850fee1dfc4c2881d096a0e5427984ef084e14242da482d8ace1ccc392874b129e15fc4ad47f7804a1df43bc87f70eba316425a83d90f921e2c40b8725085511be3f285ed0d2e00943be87790fee1d7425a83d909e61e2c2378c5908561f2439288168c0b25140428977121e0c540dd896b0bda0e7c12b829d04d61f043dd87c30f7e26ac4c588090f321814301828f043e0a3434986950d321a5c31c861b033e0d141a3834b12e2248c47c80d1002e03fc3ad8779130211a409f804f0eae12d41ca846f09e504fe4a2829d015602bc0a0850312b624d425183b30df20fdc0e6842081ff015c09f80aa81a30c5413387750eb603bc02b813f18de034439680fe8f3b25ac2f685f711c6095c457819d02e618ec5f18825105e20c44c5876f151a188414781c307ae0f6c59d8089010a305219bc70d11c6095c133870912d61c7414e833712ee31b417082df115e243c0ce8c63062a09ac3e087bb0ed620d44c5828b068a0d1c47c879d12c617b440c863b0d261a540e0862112e208ec36086f08f3b184c5cc818110460be41808797820a0d0a19bc70d11c6095c384896b0e16251438e871f053a1e5c457819d18c620b447c89a70d260cdc4ea896310322afc1828825121e262c16f828f010a224219bc693033a095c181826b10321eec4b1898b14020a2c19b879c934f22bc631896b11c6067412b87390c1e0c0c4b1826b0c761f043b58835038631a4546482d8e3a1e5c4578c630e1225ac38688e3033a095c133870b128a0a7441687390e6e2c84307830306560cb42b3890f05c6258c135899d15ee2be401680a10c761f043e1895b16fe24d4221876b0eda13f457987db03822a6c1d3823d178920b63cb88af0e1a238c12b870912d60a74349882d06060cb440c8a0112c520b63cb871f0e3a1c2438589450e1a0a7439d882d126a21a44cb47978e1225ac38688e30e16251438e871f053a0b741708797121d20b62b386930956238c12b826712d622bc0ce8c6318d6258c2f6863b157e2094416882f10621e843b6876f151a269c0e183cf18cd31ae3098a011046319608382fe98c7059c0b98c708f2f095c1338891010a318c63988f918ea1e5c3e4828d068a319449a850318d602b41b6826c98eb2244631826713ca1ef413683030e721cec2b38c75126a31de2818a8298eb137457c8bed040e0bfa639c257068e0c144d0c28d13421f22638c61312c531b638f889118c61c2c4a2870d11c6021412b82670e1225ac38e829d12ee31b43dd8c6b131624d4147828d09ba21a40ce834517da22bc16e8c6f121e0d1c47c4c6f85f60c04102834298db1c3447182570e3a0a74137826d02ce0c54309890f12c60b740b988ae98d7140c25587bb0f8620243cc84ef015e31a61e783d718cf003c20f892298cb137426b8bed15f2318617d82050601317e38688e30e1225ac14e8c610d86317a631c04d00b6137449a46c384ae18d42f68abf1032067441283151062262c310828f051604843614c6198c2232c1698c5c98c31c34471825f0e1225ac14e830b1032317e45782dd18bb1d244874c5b8312184262cc28d043e0d2c3c24c578c023156381826a98a704b40aa4c51875a12b4627cc230bfd26360b6898c989b17c412d881698970c2c2b689eb84da27ac2654c4985a21e3a04cc12f0131087e146821f051d311e25a83d109dd3116027825d04d9310e26d84dd0226281a620c153019d293e24d8a4e987f147c2868940987b0f0c5654c3b894217aa61cc1530596033a61bc4ad0a9d30d612786f49867))) (q (q (ReplayFast.packedGroup 6 0x320e0048074990307c4347478784fa09e4087878698ff09e4193c325064e00b263ec27d04f21844309810f08c61e1e109802c8d071a0c1088787160131ee17d8301022608140164c0b906220246054c7985ae0b6400d4ad98a1a2b6263ac465022600b241ec4b9107931ce636859915ee2004638c32b0e7131b639d8737065a200219dc98906761cea635c4a30a6217821d5c697075531a612886f898cf25dc631c745121d296e034807101d9231612b8a5a80e7043c03948b5918a22d43a988be932b0eb44ca4c5f8226041c17e46c385421b0a62cc463078d310622a8440984b080c0f94c1582120e22606c10701d9300e0888bf384f609fc16b818e931b0ebc1d3898c8f171b24318442b93a60f64215878a88e713bc23984ec903f271440f8bf29773066c5dc8620815b020c276811b01592a162768a85015905c60b88bf382d6263a524ca4909992f9602d864a93df19cc391471f8daa1f2a370c6e10bcd192e32583ad13de1c7a5ecc0830b662eca11ec23d02e2070218cc30504b2206202bc31900ae09ca38fc1730e3e1c0c4e34bc5874617bc3014bc3896616ac2764baf89161a22130c2610962205a5cbc3a1131d2a1609e8a849717140c5514b23895a15b4265431186222e5a56bc1ef06012b4e11b836482df05bc5ec431386262eba545c129013d2a0e255850300b6034413687bb0f8620243cc8a8a900b016c281880515051e560578795051d2a7633887228e3f05cc325871e81af00f406b45fd8fc61c1c40b876d0f8a215c266826f0bfa1c6252dc5ed155928de2a08c4093bb1f441474985895a26124e4c3770bc9269e04484ec930b016c625486f8f422152436c31d05f1218e1158254905b140454d481d888e112454f47f7835a0d6414d47f382ea0c4413547cb83de1a2a2fcc9e5102e17e426447bf827204cc17e479d84a207623cbc23b091e27723bfc5ef0be21d5a38fc3ad138e09bc3808c248df717bc2f8898e8c4f0f5c008863300b6140c25587c10f761f0c3f888090eda1e642028a7b0996296c24785a90ace04f42f3461b8fc61f9457d46058956140c02d8a9d154517ee35086888b9b0eb40b98adc89e70174275c3af074e263a272c4fd09562a8c4cf8a80898b148426d446f8d561aa40164371833a17cc14780870eb90db6037827a867313bc56b86228523067404283d70c86004457d880f10261dac3cd87d1038a02c41b88290866f19c4211428d87b20f6c4c141bf86720cec016413f8e721cdc19c833b1391003e384896b0e1a238c38589450e3a1c7c14e8337073e003c09f889105c222bc0ce81bf0f3a258c146836d124511a639c87370c22044c523436d97861a9c4ea8b910e6e18441078af6851b24d41cf83f907ae190c14686250d822d1c3538c02851b13fc2558833106e27944ed87e5153e10042758567091e173423441bf873e1e745c58962827f003c19b870912d61c34471870b128a1c7414e813f121e02141cf8257037e11bc49a84ab0a06016c06884cd0ffa201c4c5879b051a0db4056446f92c617b41ca894f0966131447c846f099f1ce439d86af15f111be195832d08dd13161a387eb051a11c63e8870688df2be401684630e6d0e5657385890e761cdc195832d08c600b20dfc39f037e2e2c49a41bf810a095c255850300b603442668303060a1ff439c873b11f2262c5008107051a0d1417d413f8e16251438688e3010a003c19b839f04ae1c244b5829d05ba04fc4578923033a0a3c3e489e50f3a258c5308a6d0782253c4ad8935015712b42b48a80801f0cdc1cf870d11c6095c384896b0e16251438e871f053a25dc0558963001e1a4c30881bf112202141ca82dd027e22bc491819d07820a3c49a87c90956140c02d89e509990e564488167073e238c12b8267053a243c171831502fa061c068826b126a1eec1e083c307762024491802d001a0f5c57d80670966136c1a4c58b129d06fe05589630e3a003c349861102ce25dc38688e304ae099c384896b053a0b8416f88af1046243c0ce831504d61eec4c5828b068a0d1c47c830105f2083c3cb400f92ee003c4b88395037e1f24055896312ee0cdc1cf870d11c6095c384896b0e16251438f829d11220214147819d115e0b7448783150692034449183c1126906fe055896312ee0cdc1cf870d11c6095c38589450e3e0a744f2846f112206fc487813f12460f0449a84ab0a0630320dfc315037e034449a446f801e25c44bb839585be3172007c0ab12c625dc19b839f0e1a238c12b82670e1225ac38589450e3a1c7c14e800f12460f5c09f890f06920b84457819d0c860e54419883713ca06fc4ed87e5126a12ac27f8a9f080213ac2b38575091e11a62d485e112b50e5631286c10d3e2fca1a4c31507ae095c1338891010a14340688935037e1f24405828f043e0a342778c4716ee067c25984b70eb216a44a78be512b630a42bf8bed0abd06fe18a88670f7a20b4591413f8e162514384896b07ae0cdc1cf870d11c6095c14e82df05ba224445780850a1a06743218011051e1fcc201400f8156258c19b839f0e1a238c12b870912d61c2c4a2829d078224d4255800f121e0b7c16e8891115e0214281805b033a0a3c56984cc801f1c2c4a283370156258c1e08935076a0efc4bb839f0e1a238c12b82670e1225ac38e871f053a0c54068889105c2) (ReplayFast.packedGroup 6 0x23a26d8ca631ad536be168836c9a0f360c683475192e625643a8890c9ad7256c6b589749b5b0b5c69f4dab92c225a445688e1119207f612b81fc8d8722bc4b1896b11961b0c4714da992ca0f5c48e4da78e8e25c26d2c95b126a13f44a247478e8e256a579c94512b62bcc49a4be792b62f9c4ba4da384f209fc16a80749b431d243a389029b3f367c6d0887f0a1224a26d0c4fd0a0622126cfc939124a1454440436b86d625bc4b9874d12b12db6016843716d933ee34586a316820c9c67d412f84660d92024c12f0092027a6cec3d7095610044ed87e29b3700a401583409b3305cc15881c29b2f199c5104d958a2614044ad85b71289364e14e871918ce146c16888909b230d341a78980942f0aec50b4d8f8b7e16f401c4d8d88b611842f54d8b848a36261ac838a9b0f094432e81d69ac31cdc6b0873a89d3202c3e484e89b0b162435387368e9f1d3c3a0890f14c225da6b0c7b1037e243c35b8d609b07318c4ba4d81953e1324256893688a70ec420e84530739351e0168d451a8d33960bd8ce49aff11846a24a538946294a6bbc5311aed35f613287a09af706141404d7980de347a5c3c0d3170d35de32a8d029aeb0b2c14d4d73848a073a1f6c3ed001935c625385ea9adf27c439f4d6d8e8225c26a7cd4f121d35ae3a189769ad310942a64d67891604e46b2c2370071358e4878d618e9e25c26afc6f70dde08341294d5d887e343a6a9cd5311fd356e00d84209ab300b41e184d69aaf082412a447b88f60fba6aac5351a26136a6a9c751127135460c587870c29353e3a8895a99ff16ec67f4d4d85b6054c0644d4b8c6e0a9438c4c1f88ca307c1c4810d005a352610382f8983f1194106802d020e0bea593c2dd070a0e1c1258b26903b207460f4d4780d609ea6a2c331065e00b26a1c55f0ab6038421b802c98a717ac62985e09a7729c469d87390e6e166c0df4d418b2a2d0269fc17b04f134f639d87371a771adc0df4d39909217b45024d3783da00e269ac321063e00b2699c32d065600b2698c3d7155934be3658d2d8d9a00e2695cd2b114a19044ae4d2b8c6e19244534d2992c219244564c0d85fe0be40988c0c9a4f18dc0ba89c503fe09aa692c5ed0c6e17fa691c58b0b0e00b2690c4b30b5629ea68fc52309b93476085836c959b142c5664d1b841e064262dc18918b6184c23187869a3320c44c58d010e060a3a68bc5e50bd211742534ccb841e044c19f4ca1842608441404b4580d60b4413d482f820e332a1b5c36b0e821d0c4aa436b92ae1d1c4b6431b82722d120fec2a1033a18ec2f681730c062094417883113161dbc3e28ca10c460a2c1478bb9038209ac1378475024207f41b580f90f0a0c6a68ac4db09be14c41e34d138b2216540164d118a0a29ea392c9770e4a253a687c68f0d1208c40f94d0d845e07ca685c58d0b1e06fc4cb433b86761cda684c11104f5341e63389729a0b19dc3914d0387822f6c307861310d21194108802c9a030674321862293df0b744f74cff886e00b42c280db0abd332e0978cca99fb145c32383ad080133ee07082fe99f319d465f44bf897e180a67bc2af116105de0ce819f02ed047e0a985e881af15442a6811f01ad33d633a86f899e7093c1c6486f84be21ba678c135009533be349848f0ddd328e65181cd003533b61708b4897d311e45f44ceb811a0032674c5d702a2339e5a086f499cb06ac0ea4ce3890e1f5a670c20f05f1337e21f843701c203a40168683001933761d684ff095617b453d880b19b7209c4f285ff0e5a132266cc671094614f454e85e105be0b7400d833708420e5c5334cd7875a28f61eb863914790dde1bb85e899ab12ac27f8a7499a722cc12f88b0951f0a7c5474cd191e205cc44b487190e22252667c29f05622252666c0270b4d332e02480ea966318e431a891c955f17b45574947966224a42b68946999311e422984a8998f29cc2b2855b020e11842d347ed89fa12ac31a83d7075a12443f68a7a998b0fdc661c41f0842116c1e54cc18032076265fc01903ad322611a80388d871a5436142918a1a0a42625c4ad1895181612b86048b47040c016459f8b3e00a42d1400589660012148c2a70521312e12c8c4a987b10b4644498584b22612302c2a30c090c66158831897b3140c5ec431185620c4260ec6b318792dae2458b6a97d718ec5f547f785921fda0fcc521183905760fc815c978f08b45e3485189022142612c161184902660248098997b15d44f64cbb84be0a3a579c57515e532e6003818315e12b0e18a829f1585013e027826e996f208c17c4cb580b60a8c1364cb380de0b5413e44e989d22a8a658c257195f277441c49e3854205cc57f89e315bd32b60b0818e995707c43454b3393ca209c5994ca9800e01e2653c2d50a7201bc5a44c57904e1ef462b4b3396661322652c257051d28461478a1103852d2e12b8b4a99470cdc07f8420994317b43104c9f82ce09e25e7c1d903ae057c0c8485187360fc2410c6a10e6d15e61dd8850875315e41d484c88b6b1d9441085b4947f11dc5e742bd8c9a004415e8a3e993b10fc2ad4c9b856e034264cc0e905fd325e0748562992b16a44048a7a99270a8440c4c91904e202a647c0cf019a011404f4c8d80de136a645c42101fe108a644c6a907721a24244839c990f0b0c13d4c8584a21bc2274c70509d1)) (q (ReplayFast.packedGroup 6 0x38024f1c1e317c214cc614879512ae278c700cc071c6d278e0f18795073e18cc33b8e010e1a258c47c897712e222bc46589e311c538065f083bd03c614cc61482bf00e200b46ed82d31a8a0e14104827897c31e540f183c90ce2373c0f187950792197c3388a7314ce0e7c319870d12c623e44bb896b12e2238c2f6869516c6097c61f85d7189d1e563ca8d8517c11e560f1866517c2380c3ca4ddd8e3a09f23cacbe10786078c335866d0ca619947008ddd0f2a14cc6e747958e1a2ba46de84a709b60134720855f1b9e17ac2db8153128a25ac45789231196238c448819d00220a84042850d0f2938065f083c303c618346ee82d31a8a09e2563ce491b7a2b1a6eecddd03c52f860f1866b0ca619945348be093c71a544f14dd192ba229c483884911852376483834711b92e365c689131ba22492696ce4f1285242e13f827905b201d20f1c90b03c634b42c485831c3537de4f28a9e9a5b078c4858d6b1bc615fc3338a6895db067457641e38e6e078a61fc5b70ab51bb6376838a9783380461f850f12252e9e29a8c8c8fa71f4c5d34bbf977e23e25b8c8f711de15d447445d7978224d20f1c90b1bee0f0c6f1860d057e39846b58dbd1a0e34b43458e3d03c6157c5b88c35040a093c2eb838896e307cc71c82491b42136a0f1ce5116e2078c01c4e61921637dc1e18de31ad603962dd855f01ca049c37185e69bef242c6f186671bca0f146fb86890d1e116c3658d371ad616ec2b081270bcd397e12583889cbb01b46aa4e5b83c6090c10a4baf887a2eba72cc8cb1c970ad44874e419c8225ba5f0cde5078a37dc344868f1c9200a40038e4b006a1b5a4b6c43d0b72156a498c96d128224c4281888c92db25b4492850f10fd0bc61788be105dd37be3938dee9caf0f5c6804e5591a229ec46e4e53925a24944948d11122130560878c149ca3037c0064e4f927215d44924045808a0032485ce2d12153936167827c9c9703ac69b848b0ac1242e4858de29c931a24118868e9c8f0a9415d88769c8b078c00681a702c9390e14e838a9c8300cc36b80e49c7f078c3454e33830a09e2485c90b1c562082485ce331a0e242c5f78c07082635ac71dc14b084d334e2dd8d6a9217341c669890b0cea094422a83c91c6238dc26d8d2f1b4235aa6f7c30b05e1334e6978cd3082638ec1de8dbb0d16136c71b843d1c7a38e40f18dee9c7b34dc3454e3b94e61a225dac1e70d1d039606d80e5176a00b271cc02d00cf019c0064e378ab638d42b14cd3980e19fc3648688976b2ed40064ae995d2334a71ac13312dd3806440850b10f92a2e3688e009097033c4258a8b019538ce4ab8d6a9c63301c1e384610ab538be0b988c89c5b1cdc715c58914cd380612486f492af15fc53342bf857e0bdc4ab4dcb85a609ea4abcdcb08c2255c6fd8e2b0c1a3802715cdcb08c2255c6fd8e05079537ee3328671078d255e15f895705ef0e643478dc112fa0bdc2b281391bf538a652e8e169c4f07a43474c7198e22672712c935128a25b46fa4e1f8d9600e24abcdcb1c16387a485c6690cea0f1a04cc09909f11d463a88e2512161d2c4ab4e258e861d144814e1f9b96387c5334e239b8207a4345868f1c4310f436b4df9826a00e25b5c99d06562f2a15fcdcb08c22dac3068dc11bf20afc3328e019c0a2ffa6fcc00b1bf2380270fca690cce386c2c18de29c3b154c344848b0dad386e53486671c3335ac5308e169c03002421f8e009c2f256c4b88753121d385645788cb107622421b0c58500590afe6e58e0b1b962dac30684610ace18cc5348bff0cde199c6f1858306c21c4c15f436194c20d82709c9330956250a708c27f04f20b1c03a4c3191f225ac44888cb124624d402d82bb1862285a707c111022609fa702c5891c0715fc6e7490d806a24324b6c51b0a02220215fca6112f20e7c09f892f057e255c4b6875312150afe6a982bf1be924be49789290ea623f26fac7ff153d2dae6e58e030272154c6fa8b6b1bf625f25b5cdcb1c06154c6fa813916d616242bf8461078e373c09c86711bdd2dae533800b16d5380e6e58e031c0a15fc2c48dcf0b1215fc3388d6a9c1b351413d4e0388c2301c70183c69c171624704c57f1ad5243601b8366921324244864e0784be313a702ca7314ce380e0048e018aca041c09880ea9bff0c9c13f46c38d8625c26fec9ad001937ee24580389bf304e45b5cb6b00712d765ae80389bef37946fb83c49b77156c2af8c0712de36ea618c259186137de0158d0e9beb08dc3444df3986a00b26f8c6671bc537be6b58ded8b7200e26f5c6511bc537a628585011221379e6ec89349bcb11541cc83c49bc735b44bb4de19a8a09fa6efcc2b153d37763328ddb92ee317662e89709bb3248c27f894499a333444594dd791c60a944654dd592c623e444888af056e21326d0c5d30de925561cb83ee92133684484874b12a9374e16a827a9ba3144449c4dbf92e2256c3a6897492df011c6df490d92de24343a989589b9f369c4bb4d6d9ada25d26e6c41108b60f326e5cdbd1b8e370401c4dc99ada25da6e3c1390262157a6e2c229046e1bd26e1c1eb02c9370611b822f0d1536566ca89349b7f040c0754dbd96ba120c5d74a93928a25ac54989229b77104c26d4a2f84b228ba4f1c30b13c536e649784ab127d36de6a28db5858609e26d9c8eb0956) (ReplayFast.packedGroup 6 0x286e69a8a1a9c330c7c6a4418d8d3e06325d7c3611ad506365d7818d1c3239962c187369cc70d7c1ae8038975f06346398bae9cc310fc1ce8689091238b272fcc8103e2059421e868b046a1b5a0c6c18d1bc5395669184de9c17157c2ad80e1086600b2669c0e9135a318417d85651a460d8408984570b4d10561b082bf8bce10542f2418d836219a46e687cb0072334c6e687cb0072039c0c686150316060c2af8565086e10fc0168c7b1c1600320c6cdcd0f9600e407382bf03ca063430a42bf86ae341a0c6c823057e0632714c2d11a8d382e09a8111009538262558acc8f971b343e54b259b822c921b0c58106c137c6294811e99c333840c64dcd887a1b2c3444d7586a635d2666c35518dd2dae2bf84d694e7135c26f806f0a911ede3c287b70481278e1078d228ab300ac666451d8a3a144c2ac47958a5229da32fc20f06850afe10782fc8363078c15f81b108c2197c2bf858913c5104e01c80e70ac90afe0f181b108c20afc2c1858908260f3432d8e28882706c415f858303c6194470c42bf857e38240d842bf9cce06c423081e3079a196c6f141e38826078c5b581b108c2395470541e396d61e5453981b108c20f2c0f184130aca160c2c7899d00120afc6e680eb024e37c433d87d913e2397a6f8cb6b0f2a29cc0d884610796078c20985650012163c6e680eb024e160c4ce82bf12fa264c37282051be137360d88c71082706c42308b6b0f2a0f2c0f18cc70b0a29cc2b28009079a104c6e68e6101d6049c2f44e61836211845b5879514e6078c66385851cc51e560d887950b062dac73684611caa39823cac1b108c2078c5b58e650f2a0e641da8e6d1caa002415f8565020e03ac01685a7006a049c6ed8d170e420e1c105838a9cdf1c6c68b4e6d9cca1e5400481b11cce163c1cc81e30aca03ac01a85830fb2298c7164e679bc639943ca839903c6159400481b1020e03ac0938461005a0afc4be89930dca08141c48d069ccb2dac0f181b108c2399c3358de51cc939ae2eb860c9cd30c9c4854e679cce06c473485831c3139a66f18e6796d606c423086671bca078c732c565020e398e713802c9ca322740ce88d29bf7061413e4b6b836215fc7308b6b0cca19c460381e30aca06c42308dfb0afe162469182bf12fa264c72486cb0dca081401c81270712314a2a9c5ed1471078e0d8846103c639442a9865f8ca6197c1e6455383c606c42308e511caa154c730ce291b9d154e2a985b91c5939563328671079939460f1870b036215fc2c48d230aa60afc6298dcf049e1a042e3812d0712393e102868e9c9b34d417e4e2f91ce226c48d88d115da23ea705c5831c512ebe53187d896d7382c0d841e383c6002c0d88553057e264c5d78e491bfe00e40968b6b1a1e08141008df09c4b38944ba4df187121f625b5c1e9133a35aa0f1c1b1057e078c6f88b6b1c5537c62308e2f079637c41e24e2f8aaa31846914e1b8a6617926ffc5b90b7600e26fec1531121370e18e82d31b7b0be4112838498df09241c44c5392ee256c3a5890e97c313fc281887c8a3b244428e8928969b358c4ba47d99a9e25d23a8c8b902e622720d8c1b107320bd2314c3151569156628b891688ab12ac53d42f597de36f472480388363078c5a68737036226b42ad862903c611546fd82bf1bb6003418f8b1483631cdc15f81e30ea21f6415f81e30ea228ac17a82bf03c606c422a855914e6301c69a841309b6043c63742f5857e078c5a681b10cd60bd46f284550ab20c0469a81e90e3631bc0878c42969b0afc0f18b4d0e6e0bd468384551a692d3658a8dfd162a1f663ec8a2b992e00323ecc55905f51d46640855903c90bd62b182f50d1d1a0623e848b0de918a62ad855f08aa0384016460d92d622bc491894511c6243c148889089eb38bc45643c79caa23520f2c1f1060106c60f182bf0c5206c423084d51a460c9c3ec8dfe836306c438d862909b601a400681b103c618a41e382bf09b607946038c8083cb01a403881e4878f18341e1871d18fd06c60f18a2b0c5206c420984d30d02301c7188c97078e13d43a84a8b863a36ba27acbef169a13d42e347518cfe1d440bd800c8ea319fc7268750878f18a40d8841303c6134c3408e31078e116c6038bef14562f846f185b900722a2c6834be18c52078c0d8841309a61a046038c97145619fc006817b1c9a341a340c60d078637fa0d8c1e3145635ac31484db00d201c464681e3057e386c0f586810cb6301c1e38e3117de116c00685b9036200e41248c528d030afc0f1862903d6136c70d806917c2301c3408e3117de16e4006817b0356370a0f5c4db1c3601a46468e4f17c2301c33f801d1c622fbc2dc800d02f600e40f581a7048e0be413a81ce97c3136c03883bd17c1393e70d806900e219e40f2c3bd064e00b417c81e50019386e03883c317c30c9c59f802c8c53078c15f8e1b14ce2f8453444f589ea156a060c27f018209e20d8c039036207ac31482389c37078c15f8e1b192e38e2720c0e70b7615726e1cdc3007138e6640800c9c5b1a2472486d697c318341df832717c1386e22a8a73064e18345f0c2f905f637fc0f485a283c71e5471681e293c719646e741e383c62f843ca89e30ce2301c6fd84610e36380e71b84da93c7278c6e74e018e3a3774107827a93c7078c5f0853318521e544ab89e30ce2)))) (q (q (ReplayFast.packedGroup 6 0x238c16285da83d725dc072818d12ea19fc45781eb16c623e46838d6b12c625ac2f686330b6e16e42dd84a3128a00e412484d9098210ac298857f0bd6054c448850f0e32215c41381e3157910ae4a2896b0a9624d46ca85d708561c62260c2c1055a2244471815306b2390a215c5ed10ae216c42a885d104e219c40b883510122fac7428d2504ca10ac1d38733061e207a0f5cd6b1a0e22bc0c6867f01ca258c4ba896b0c6616dc2dc85bb0946251401c824906aa136426085310afe07ac21388cb02a60ae455f88911356143c4eb44c1915e258c4b586331b2a130446582b913be2afa26cc2490d261b3437a44c19b2a24d42dc85bb00720d544b1896b0bda18cc18e8dbd136e364c16183cf10b620d454640e581ca298c76440e581ca35aa25fc5391919039625f8ecd11f225dc5b18ec9031a258c4ba857f1cf219fc49180e5119612d453b8890896b0964185857f12d617b431982bb0a3e1c6442b88270f7a205c0f183ab1a4e311454389cd04da1de40b6804d0eae136425a85211289039607284c08bb725ac2f6885710b6209c41a8601161a2a4a260ce79124639b4448851f059e09442bf86331d4a28c41c28151098226ac42d8719055e238c1ac8e3304f600e4016896f085e1572260c57f12c625ac2f681e31cea03ac4fa44bf9ad612fc49a8ecd11f225dc5b18ec9031a258c4b585ed12ea18cc2a584c10cea248c28b83ad0bb6232c12c87f50f2a251475e8b568feb23e4465830b126a248c28b8c308bb724d40c689630a963b244bb8ecd16c623e425f84c10cea248c4ba851712d617b431985db1356216c38c87f51d1e35123facec9059e09444ba8ea51d520e1444882af11c60d644b680388bb724d44b18675124629fc3498e8f16ba351401681511461130649a896312d617b44ba86330cfe22bc15f84a302a6178473988910a4a0b044a285d70e32215c42d885510ba209c4f28817106a20247428beb04c610ac712882d074e01644378778885717b440b826304ca209c742857b0ef21fd4260842b0ead12fe49a8ecd11f225dc5b18ec9031a258c4b585ed12ea18cc2b385db11960c2c12c84bf115e19d44918517075a29144488a911ad609441b08ea9040a084c75c4a91926a25142eb8dde8bb7176c6b5486f974635f43ab45db9d9216046a28ec31d920d8412785811a8a159c49a8ecd11f225dc5b1818d12c625ac2f689750c6619fc45784a31ce621bc0a985db1122006c160871910ae216c41389e5106a078c20d83cf151a187c16187130d82251437a882d009a3282437c9350bd22a441c6852511c6364c2eb886e9d9b3b2472d8ec91ad63b341b04e5b935a396c64e8d35001a3a7e3518e9e9d9b0c7c35281e91d363b3417f4e7389f6146c7394ec99a0e3b2476744c1874e130440b826504c61d5a767cd07152e1f62766c55701d22ed40064e5b935a327400681f1162a0bfc09880e11682396a765c58318d93b263ec8ea18b061cdc373c6e71d4220025d6c13917593b1e11782fa891b10bc24684669d8b09243668ce8891b1b7c246482b90562afa0f0c1e105f13b0e128858516823ab45184ec18b12208253bc53514ed039674789f51a6a351408283411682039225fc173057209ac26187c10f76215c4d587a1097e1c624dbc63307120e142ea8153053a006c38c89b708353afe082855e9d7b123c6ce4ebb9a6a0d541c44eb98a52047c371868a8987209c3de84c3102d291650b805b148a215a757c2cf030a073a3bac7751d5d3a2669a8e8899fb11d42358cfc84d309a42664eb79d1e3ad2759c24d1d653ad612882cf1a8a0e12747c4a11d1d3ace167832f07093ac61928e329cb7373471ece3d007135760058d5c9c7b1b3471e40e5805615fc4fa8c9d01ca25bc68a4b5d830a00ac6a28ea51cb62d72757c013080d3ab60a585dd1d5734bc37a4ea985b63a9e0a9838c907f10fc41f4ea5829628c2751c3611a853a8608585e69d3f10dc6404e9d822200b2678ccd319e200e274dc43f1b9a1f2c2094e8789423a1a74cc1bf0e753a5e6408b15086e34d24dbc9b703c53a561938e889d2705ac0e34e918d9a09241aa8ce907113a2617d82f901c23a22747c6a303623a1a746c4510bfd3a2e3528c34882b00b40a884149d1307a40164e878d4610dc2c0846696d710dc2334abd8a622daa0f1c633073e2af40f141eb8a6215fc26b83b303d532b61018cac9d0b0ebc34b85fe9d07160c69e4e8182a6294a73fc1271cfb04040aa4e7b894614942f04e798afe31aa73bc3e3001935460158d50960f1284016418d831a25d43a78a6112e22c1c3ec4e7580d2137a732c5bb0abd2c1e3588e6492f710fc7308c9d0aca041c237460b8a7225ea149c60b0d521e1a0c6c18d1bc50a2628583d705122c1a0c6c18d1cce18cc33486670d3e23e445789231cea18540b3818b0306343c21b843f005a003406f806500960a4c03d897512d6238c38a825f033a0ab40488a110022224273ac97711f2199c49186690d3e399c4658d6b04b20c2c30a8975115e232c15c8dcd0c66059c411826b0d161ef437186cd10ae00e438c85bb09f6147c6838e73823e2242149c29304f60cc46834e5580e23952223c7650ff6111a08dc123023539c6185825905d908660cd82188237046c05844478806101422384929cdb15fc5d34e678c12078a0c6c18d1bc5) (q (ReplayFast.packedGroup 6 0x251449188af0c4e2242208c54102a60b7c68b8035191d0cfe5e98a38824f1e5c4bd833f1b9e15fc55e84110bce27d409385da9523154c491497b8f2e0cfc0728dcf0afe080c2ed8c0717dd0cfe14980e5067e19dc4bd49df91f2258c457823711c5272e12c89630bda1a5445785d718462afa4bdc0090f2e0394385897715d218cc4b888c996c6258c2f68695126a248c2eb83ad189d0cfe004879705260cfa38ec8c9111d136623286be867f0cfc4bb43b782e6016c4e5433f91f225c44b188af11c6232c11bc695186105fe49a8945100a224204ec23706cd00263cb8009013a399c30580e4801305fc04e80e505ae19dc3cb8009180e38c40d8855b076e1afc26a8ca08013039433b870b05ae1e5c26c80090e3a00340bd8dad0e36135c2c38d231a8a1e1c7228bb51c420cfa38ece7500d237ec6914009908a00241fa417f82fe0272305c2031b9d05fe3cb867d01ca05fc0d883bd0d7e084438e878682ff1e5c47a80e50cfa14dc101860b09ae137400d85871a4601a438e817f04f21e1c10289df1cc21a3c20d843d07ed05fe108817f1cc20032149c70d01c9080e2bf80df8a66135a04ec0e504061e5c38580e50e1a19b4335801f1cce1c7438d897b1aa20a4c30a81831a1e10f421b8a91005a00cc006823900ca037c647809d00952a4636b8c32840723d41014a23875a248a47ac70b01c9080e4bb820312c5206647a893f1b7224746d4888b11be1c9c57d8c0b1015080e3cb88f901ca080c33b86330e1a2d8c2f689710d2a24d42eb892311c60eb47034415886e16042ad420381ca20643cb867d1bb614f416981eb082a351413c820304220824345868f070a0e3411b843d13bb052c01c48199b9e1e5e4b580e50ce219cc00f86650c6622bc49188f912ee258c2f68a2319921c2c4ad894507ae14144ee88cb04b205cc3cb853b0e1a238c54682a11c6d1e5e4b188af02e623e4185825907ae22446ea8011056e1f0440c876b0fe220d434981c7080a1e5c2a949dd928a22bc38688e310962a3412f819d112220e4155808513b9288e072866512c617b44bb8b6311f219c44918673115e18cc49a8a911d1e1c2c6f385d71446386c4654a23928a0f5c2eb893512c617b4457870d144637f272ac2a11c871c344714a9181ca24d44bb895b0aea19c449185110cca258c1d685ed16c623e4385870d11c6097c548484b80de0b6429d884a9c6f2b0441946278c4e20ea30dc25f0c3538963f287e294470b4c6a28a228ddb19c4339801f05be054c2a080cd0bd2323c09a86ec9c3709640b987a1104a271a511c3ad04f609e40268167144538360af800c9bfb243c4d988e2999315fc4fa85331c36332426d4ddf8412083c1c447ff8a021ffc4164dbd8d76163439b4dbb92861d0c49c4da189423512417c55b105e15924d0c08505560a3a0a1c05d028510e60438055134103ae0c58614801300d4004843901d615926cac3471351364e2268e8c89131224242839d001935fe1b0855e9afb0d8467f855a9ae710f4427433f9332081419f4d6f859e3832605cdb91816237a4d1c4371345358612583828bb736ec2ed48c99266250c63b88c893672bb44d98d009a17049c01c4cc9824e25ba649c7271ce130ce3458c250c2930c612f830b192530465a08dcc9817097c40b4c018572213240dc81b12312dae31182870f41206e4ae892b08aa24ea33dc1510bcd19e616d838a8bb7157c4b784de85eb10fc17a44d9804e39520c6c09100190396319818d01ca19ec33c84d912d625d44b189710bda36fc6b1874d0b06206c6b088911866232c15d89450a1e1c6442b882713ca078c55e89350f5e31dc1d785da96bb0c0c191826d04b223e22edc72b0c66152c2ed869313121804077817508552c3e0f489d7132600320a1c0551319046608c8142961b162439d8737065206fc23184591c6e137a2edc5830362176c6b74aa78bda2a9a571c9890b1e266c39d4aa7938a26342ff4a8986061cfa4efccc9095211fc34449d783d232624dbc22d161d206e16d80190b06054c29f82bf182216e42dd8c8f1b1600e23fac06d18511e5611983848bb712745b5457d9a160cea278c185005913660728de2898335e425f8d7f1b5d12d60d38d728857009440d857c858b0a9454442398212042c13d41eb8b0212742f040e583d6298c0f58ec112d608e433a892312ea18cc07281eb0fb2365449a85a91d0616dc72c89450e322a9c22a423983d6298c0c6897501ca07ac3ec88af12c618cc74188cb05720b1438c88570472298c48742c58b0613ec6ca8c0114e22b8c39b42399d06232c3de88491d9623e20f5cd6b03d619d4491897701ca16a40c6896312ea25ac31985b70b7216ec4a280390a16337449a823916c623e468382c50e320a7421588cb1bae12d46fe8d8a885715fc2dc85bb00722e9c44882af11c60d6475b42c58afe16e42dd8039048e19d4491896b0b6e25141eb850b0b5217b4319885710aa209c3de88091816078c53d84f10d821c1403d82c50fee232c6eb830b096a09b4448804d0a6a353211cc1eb01ca16e42dd8039048e19d449189750b6e251428585a9031a258c4b585ed0c66341c1aa82390e320a741c5838502a60c7444882bb119508e61aa892312d625141eb885b10aa20d46058a930d82064c0f78238858b25145d384d7112200746d080850d26) (ReplayFast.packedGroup 6 0x344448839f0a06016c15180850c1e2ef4541846f0ace248c0a8853d0bc903fe15f869f06823734307853d094603fc4448d5a90ef25dc43b8dce9153150c6764877882a0414004882f95d21a7c3078611073e059c1a08877111220bc43c88e911de2dc46d988b3119a0a8c4f6482f95d20344696882e911327bc128840f0df1034649a88cb11c6034444848778a862e221a0c3410c51186e2a0861a882b041462984151bb6002410488190e1a39ac438c18905ae31f240cc54105b21c8a20ac4151bb51ebe2f38e7d0ab910566298415020918a634f860f0c2237945fa44158012082420a461b85c21c8a2efc55f0aca0d846f286b50c1d105634f8341082a183c30883c51046264a104c53d09461c8c2f485e114ae053c1b089c3144a082437c45598d3e183c3088de50316060c68743418d3e183c3088de5030e05f468743379c9230943474105820a25da0abc4ff095617b40ab43078a7a1c8c19b8a56820b1c2c4b188f9020a25aa15fc5411711034612f830b05460342082c70d0bda041418382bf00120d04598861b0e460b4c16f8ae9119220621a0c5ed0e4e041418382bf001214f4391829d05a60b7457485d711961c1c4ef87c5109a22a2154c25f05523652183cddb057f041400485df053a24d41a082cd19b20b4c16e82df0e162ba415f88f111b624ec4608887123202141858a82857f2ba415f812711d636cc459889710f2239c5f089a2857f24f45f08628824f17b409389131176156444f41278bda1c9c52c84ab17c21e8440b82bf104a1eec405883310ee3a1443889d3024e364444d8307116d18a649e88c3114e22244d8891a86831c2c38681050bbe24d414e8009068223cc4788db311ca23342f687af0a820b64170833711662ba444b862911cd1ebe47288eb11e6002443c87af11ce14f452b47af8a060eb41eb829115f6225c40582d713ca1ebc459434192d6258c08285df13ce25142f68727126a0024255834105b20b8457488170f9220cc19b8e2f09fe049a19bc4a314a61784061833708420e5c4ab43418bda1c9c004834114af128c2f485e1021a0d840aa8035194627d635286f893cf17b439381050a7a15041a0461b8e4e150430d4877895617b440b87c9106626a409388d08bbf041400487230a7a149c2a0801d10ee23cc47488f110f223ac6d988e70bda0f5c31c89e711ca1c3447984fb0bbe233444b8085033a0ce24f3c7230a7a239c29388eb0a8221e400e84fb13ce1c3446649e78c720f5c2f6808515f60a4419c880b112e04c60c988270262075243bc10500121c3443b49b18956268e15b8be491030c2c12c872709f624d415f89450bda12ac3d088170f7620cc41d8127113521de39185270a8214f44b589630e4e186a3c6c25103ae07640af8d1b03220e341088b2e8bbf09440eb81d902be06e411a82330dee177c1c5461b8bda0d062eb8923128a224447183d70c350afe2f6887d110212ac0abcbd3024d04c60b389c6820b373c62982bf00ea041414e82dd059a0b7c4ad870b126a25dc2ba8876820b04144ad4127895617b43c689ab075a18e42a98d9d0bfe1b0467741058e1625ac00482bf00ea1c342af855b020a040e0818976820b1c8c27d89a3024e150c128815714ae0e341c5810502620d043eb820f03a1268e4bb8ae916c624d44b185d70c4f189c49141038aea24d203ac00905a61c8c2af855b020601d44d14103808e09ec03ac4371a89011e023810300e9268e13d80bd12de04c41c3497b8e0a26c413d43b78bda18ec1db42bf857e314a313c5ed075a189a47ac46511e90afe00482bf04a20b744acc959022604341c649599682169c47ac45d0df10afe38582be8ab30c2c55a42bf80121c3415f8ae90ace1564093829d05be21dc4ac892911de22fc49c88850616201243bcae9126a25dc4178db3116633444f68878824f1c3457487230a8621dc4ac892911de22fc4518939110a0c2c093880490ef2ba449a88771b66225c4598cd110f2049c4f6487795d225dc417c8cb105e238c45782a102fd20be18588ca8ab30afc004801f0ab21e5e00788ca8ab31c342ac87230a8a1e5c2d38c1116da115c3668565105e342c58e80c48f2f05340898111070e0e34062890d049237e215fc0090ab20b4c3858723198e0afc2a1801b0dce2d042d38c111aba127c1fb841c8dcf0cc468442bf89f61c2c16985590ace007c2a28d4700521a8c22b89a3182239242b2882f0d82342c062804d12d624d415f8a591232190c45242bf928a2a6c3fe88311522258a004c0e500122b9c15f449187ae12444f3460b920a23fc46788fd1132240c43d817309560a844f645618ea6241a15fc009057e15842c18a970e6e3afc50045618012039415f8a610cca385a208cbcb1b7a06fa15fc0090822182c2c18a970e6e1b9c109879715ea0cf4082810b0ac2179c21e82bf094d1e5e54b858313e226e42ad460b81ca1c2c00480e50c1619cc3cb460b8012039430586710f2d182e305896a8f2f2edc70b462798561322305c0090cfa182c7508a968c170024208863315fa258c2edc567171a17b449a85cd9196248c45785d70b9910462be8008852728ec4ce8d3c801300244b5412785420adc43b400991ea03940938e670f2e182c4bb800901ca049c336866b003e1e5c6e782930bb610446ed45db95d2232c47c830b126a))) (q (q (ReplayFast.packedGroup 6 0x324e5c0750afb16e416985bb007209243668ec5071a35147478b2c8ab3258c6f3892311c617b42be44118a82323a0bfc8f9119605fc2088ddb00ea16e43328559110314f4251872318f2322a0bfc96b119605fc2c1833a82ff2514149817f0bda258a149c72712ed05fe6ed89350e1a12ac48788e302fe097c40c88170ce61f2457688ae81ff03fc4ba42278312169c096c1d903aa089c0dc40ff92d60a4c5db8dcf0e1a03fc149812d119617b4381870100ea258c3328b2b14ca0b4c332872309f601d42d4888118821562440c8e3115e22445e6819d055602145b0412d92d6232c5db8dcf11f21c344a28bb712ee24d439384ab00ea16a40968671171a238c12f8c74825b24d409680750b8e0b4c2d4872311022d14608488189f612ac440412d926a2edc1698075027204b4386838707160cc46a2832f13ce25144e5897693cf1994512860f077e37942308bee939701d42d489cb0dca2db24e5c72709561c8c27d88811882238c4b1892304be055a440c72711c60acc448457d84be34c2149c0ff052622042be88b491032424149cc530526232a159c25f1c4a2a8a07fc07912e902e6124869f0d9a1bc203ccbd3017203fc47c85b90b7616a4159807912d520ee16e8d0480f3099c5db89350bea17cc2f687030e0225144bb803912c60c2c03c83411246379c22a880b13ca1ef41d48be510761aa423784a702a217ac2a088911c2a18144f388e290770d0438182671c920bd421b8de517fe183c0b3866d18aa007c70a829d02a615043868c8e868314f4335800e80f301e41a042b38566160c39b896b0bda1e363538962856725ac13385ed05660d046ed42b38b7216ec6ed85ed05650c6643b8038856700e44b1869f10ed03fe4b588f917a602e42dc85a901fe2edc2c187370e76084c181825904ce2bd419e810b0f1a24d418c84a70bd615044a28923183e0aca18cc53d0d26243c3538963063222bc33b800e85c71c8c38682e28f1b160c41041278a7a109a07fcbd3017203fc4bb407980f219c461540ff8b7616e42d48bf5126a096439380ff128a12ac3f187e508aa248c3938259061614f4093866b0cee272c4b84127857e1c8c13382dd140903fe393826717ea24d412c807901fe19943398671024e1e3449d41278e4e0c2c12c894509562ef43d0887d11361eec41d40ff8e4e09641338c2b024e1e3407f893a8f1b12ac5f087e3155a1f941eb8bb310fa1c3404288d0824f007412c82670bee1e344408723053a0b340934a058bae281470a4c2b8a7a128c4f7801b191501e615f815305be15046208673003e323c06780cd011e00e403c824906b230523c6c2dd0f1a27ba5fac935128a376c4bb84ab04b20c2c39387e30f421f943dd8455056615044918a4d8ce2003e00787228567243c159889090ef19c42518a4c905f091c5fa40b9817225ac43b8bb70bda21dc4178dce8683258c3328340905f298c13389630e1a1994417897696570b741288b510b8e04e459548779c2e17b4629887712c5257e3a9895e95df1bdc57786f0817325ac5e980b9185631f65db8dce985723e453185a9185624d46208b8d128a25dc25582590e4e31d655683d71245310616f8543153930ae53185a9126a1c346154c3398ee2242615cd9f128a25dc25582590e4e205c4058bcd91222a8c4714a5991fe1d4c49f49fd909227f457640b98172385a2edc605179a139205ccc53185621dc2ed86730171176e1338963104229642ed4c2b90ee19c405c4c238ace208260fc7bb1012115243bc66510ed30665ea8aa69817117c2544bf58ce61bc25f2c56706c2132c5ea81f513212f4e03a8974979714fc0a485e4943f127c50f457780ba15dc2654bc180ba132a4e5c7271395207e31d881e86e317d41b842898c7e0a22248c4ab0921291628b8a44977b18e466e47358e6a2c825a2c3311689154e31c855294d736145354bb594762bdc69e4ba189fe3672288c0e919e1124628884909723009c751481d89fe2072376c6ed057d2dc62808df48e6b1cd460f4b318d0a337a597c19d1a311a0e0f88682962f0d546e149a38a32268a50bc51f142d2a3e12b8a8e957b29ac5c847f58a6a1fd222ac4ff08a92ad61258eae952309646f74a2f8e4e28ba4f3c2c91b15277e31b8718936314a45d049938a0a34824abc58909ad23961618a5091931c5c5e048b387323102305c21318e9105e16d8cc0855301742bb882c836f1a7c6e640bf807a0bc203ac075017e2edc60c8e1682ff251447c8891121e175c471825f08e20aa205fc075001221dc05cc70d0d421ce4410899d040a264c2c188b30e16082c5a783f70de21b341078e2b02fe2c7c2a181b70e46107c05c80bf0d1e05942ab804b001905fe41086a10e7226741498ae90b0622cc385820b041e0c0c2b38a63082e232c0bf8ccf0c15105e37c8417053a05fa20bc723082e07620bfc17f119522ce2c6858f133a200439c820b094b1be45a784a490ef36f43588468882b2c5c49240758e1601d2082c5a7031207640ea8245037103463a5895a80eb0414004841501a20b4c03a82bf0e4614f443b8d450b02156c6f284590c1d21de13c827b0316011c6bf407580ea373a2d3c18318f901d60048105082a034416980750dce28942d3850388c2183a068c70d082a041443b8977128a23e44658009126a2ba418582bf11c6) (ReplayFast.packedGroup 6 0x1bba07fc22704862ecc07f412b83de1a2c5a080e1060103fe097822b044e012c6398dff034e090c38682f70dc604ac1b28cd3046216042c2832701fe39a2095c6df03621b8c01a89cb07ea04ac18d8e8f108a179c193800d13ae0d8217bc04b044e04bc121870d1bfe069c17b84a1062a0d9474a4315864e039c4f382ff03d20d8217bc31b1d1e078419386f51d36094c4eb800c8487012c1138c73045604bc174870d121225ac49a8923121e258c47188cb115e0c5414f825717a108c612185410bc107865c88b40834f08ac113804b034e1c340f0836510b20c6c1e48dc7001a3a1c1b0832713ad07860258227034e04bc63981e10462091e4e58e1e84632cb474a41a7825e089c0258c7304620b8c38681a706ca039c2af856506c217646af89f50d0e082c17f41a783c2272c01c849b169e069c12142318096150436b41e18ba2094a0d3c3610c163522097c227009619cc30d801d034e16e42dd8039048e04bc16b872303ae174c11a86f6825f089c025870d0ce6186c0d385a90b7216ec01c8247003a0784569812f045e20bc59681d3042200b407082ff060618120f0cc73048e19cc118882f165a078456b41a78096089c339861b003a1c34639884f0066091c17b82d703ae076409781a7030a334c1964a0586c2382a17bc227109e091c019804b0ce6186c00e870d05ee2b4c097882f03a6084475142f7844e213c02586730c36007463982470ce608c44178b2d0cbe0786070802d05ee078232fcc7b0abd08c601980370462322418082f903a6038432f484f8096089c339861b0e1a31cc42782d70e4628141b28cd315e206140bd832d86c20cb2502c0e70abe0d842ec824d13e9213e02582270ce6186c3868c73109e0d9401c849b048616141b0824d169e081c17b82f8909f012c11380e70ce6157c6be824d13ea1ebe2ec86d78f2e1c8a2efc2290ded08ae113804b045616ec2dc85df0071181649a894511c6232c30288908bbf1a7c3e545d18402082c17c42438bce39fc2af422b8096089c1158242865b382c006424394ca1a7c6f28e9b14d20f1425085e10a821eba115c6650096039c2ef422780961c5c121807902fe232c386822703db07b447c422780961c5c03c817f11960b4c03a85bb0b72298400e8cb9044e0cb436b822b045237041c6815108dd08ae1c3838502a208ac112846f0d150cb66a2832f086e1aa4687424380960cb42dc85bb0a22213c2e8858106c200e41218eba909f0cb428885a9144e281449a884f12ed298615f82df02a61504647866d003d104616f815308212906084838c940b14441968ac7009616ec2dc8e8906aa00e24d6c1e908de1a3a427c96b128a175c6ec892312e2258c53d8c9114f914465028dda891300740ec43cd85be054c2a080c8865b2984025832d0a220f342af80e709110f362c083611a6a0f341ab8355007224d47118d730d261b0455c43cd86c2275c58a83cc8e37095c65a4511809629845638683193a0f14288843d094e179c2f081510e3629040164511993a26b471c85110ab91a0e563858506c211bc0f48e231c4e155c7264489935a156c4b68d43079a00e43418b25041e397a1e6c00d087e32742c083cd109e211424483f4957325ac4a2892319ae258a530c04b065a376a520c6130422183a4f3c0e71cc9272e42c80e719a607940064859806600d44f3432d8b062a5c4e58a27065a34cc22f89b90bce1784720854102a91b5e1b386d710b20e124f6c2a315711cd639a8a26920706b40eb48ef91de240c46c8aed114522264b489610bda2222025c70b0095256676382fe92671be4377822b04a52426499896112420eb46d548898c72271a314ca250c1d12a6210841f08b612a227ec90511b62bb445242a78f4a05e2113c66d05ae089a14fc29f054e224a1a1c58f133a28040c3861085ef084c1a1404b8096251207fccad05f1012e27e89090e2e03fc17b804b063a2c4418d8629031e1a9458744fd92d624d44ad84ab05ee1c34025890914c61c5c07f84fd12ee15d431489630bda232c45788e302e618ec15082570b9a27b462088908c53298c128867305ba2cac4ac8e5a85ef31f4484404b92121c5c07f8a610c522c441698a410e1a2c5c0c58183036e299434f82f7001a012c01c46299212290438b80ff0cca06dc532869f0f961844444862910462c0c1da8d35193200e400683571d2d22263328251111229bc37c4a41921229846e7451181c211ba17bc3b905ee3a5218dc1f1176633ec365803901ce0bfc74f832685e712ac520404b81d200d45db804b04ee326418d82f2809703a40258b690a212ede030808d00952ece36681ef19f50bce0748d4319a6159417984371d3a09ea581c6b316052db6013818b13852b1e35484371c9238b45638e1d187a15940748e3896c319b44384ae3864e31fc13d818b00d600b2556c61503621842532c66517f12426484871701fe281657189cb98e21cda484c9cb1211279e21f841293971c5c07f8c5318da16342c78d3310021ce24ccc14304d518d629e866b0e4507b603a85bb0b721c342d489cb007207b44b54559871a08a41c341ed976e24d414982d3128a175c4bb896311c625c42ac85ed04be1a5431a853d1076205c3d08c4f0e4622bc4058833104a0e7c5c58a8d156e283444883cf0d82059c4228b451bba09e44cc806103da)) (q (ReplayFast.packedGroup 6 0xb6c00c808f048a08cc0e78ab502f600b400683b1086a0f8c1ce408f80720d9c1f3831d05fe07a40f8802d001a0ec45ad408d85b601ac0a68b48808b102c049400985b6024c004808f008a023403580b5052e102e33b86751bc50a5e1998e1103960a5c1c142958cee255a046c009012619dc33a80b705b62d24472815306d5011605b8044801302dc004804580de137425f84611add002604986770cea02dc16d80190012323c0a980b509ed00260498677009219d41bf80b705b6006401a8033011a04d40a38137169201ac022840b07ee0e6c337811f0012104c505859e8013002414a859e8cdf04d409b85e306d60a561998386808b04d44e486770cea0a5402283b10836127422e845f06d60ccc39e4295826a272409b86770cde19d40058105052a0daa255c2991152132a14cc4ad095624da14ac49d0836299c2f1410582f60ccc6d1409386fe02dc16d8019052a00d404a8093028e041465382990016331214cc0b705b60a540a38b4906fe024c00c8135025a09dc1c3429585320dfc05b82db003201bc030806b016a07540228295083e0f841f18039013e091448141d5801605ec2d38a4b007207541f38cc2852b01141d88d45005a092c14a437f816e0b6c00c8663134e272c01c83e906fe0184388870f013d272e33182db0032339405b808d026a051c0068b4907ca01ac210841f08b627266a28d610059269e0d7824503ad268e1f48999892a10724abc67506d525361998d6a928f0b6c52840b7816e14fc2a182db121329446b548a9928e15a44a642958c5e075c1c18295037118be01b8033048a075c3eb838286ff0b6c00c8b490842107c0a6845b1a8a35ec01641d5801a027c0bd81a903a90a6616d827b00320a641bf81d689ef29441b5429985b609f40bd827b063a35bc00c81c91152031414c84f7035e18bc229800d12120d9c1c548a985b6054c5288b1f1ad513de16d8019115203145a484f705321c521bfca5104a20dfc58f8b49121714fc1b54909811a051c58c404f8576097402748ef8a66003a462c47f091617a2440cc67176a358a306cb6110e218341698b7890e319ac42cc5371a0518363868291003e033e03882d90a76347406742919246243c44888e3115e1c24385896b0c1a25143808290881f183c5a786f9081e29ba429c4ad129d213e39c87370df7165c0df464b82e62b74325805500ba1bea422c72310830b5c3cb482f8cee21c2415c46f0c2a062c0c18d0f08ae00b233cc34502a619e23bdc9351446258a2d7c6a510a61bc22b9c18b0c210f6e2c283610553061c4e142a589560a946a5885710aa209c4f287bd1012349c154857307b616bc3bd471d828e19e2371ce0f12151b7e3f284ee85d7096418282ea8d9b23bc4a9468393ca1ef44cc84c882c7058c0d9465f882e19160af81b88b5b062416a827887b70f6c2d68bfc8c5b20d450c461390821b1a304c9c3030e00b22d7c5af134d0e561ca891b0c8e25722efc24f0de1176631b81d303b2064c14e862113c2277a2e9c26d112502ee1c480bb070917465128d968afb006464545119c8e33dc43a448d85b62d7a1fac1830c290fce1f2839c879b006c20e43c9849a06140ec4181830218421cac6370c7e24620d8c60903610de60a38ada86ef191c324889a865b17b412b8d0102e638da18dc06309b90c66305821114690c566038690860f0b5c758429184621c1414842f7920e21ec47f88fb113208c446742e19ba223ca123c39512ad01ce2c48b0d0e760e5403984de848708c41eb870115f508c61eb819d055602146578d0084571b5434842279372325a104c97112c6191449141ed8e1201d20f5c9451196238c5a5889083c324d46198944839b07a4352868a836f18b4379417f9182095c46d412f9246232c45788911346258a095c67705c232fa093c3d7118903fe69a83868187243c3a4897680eb1c2c03a40799a5e2d04346407580961c5c03a80c300f205fc46582d30c6a07b2061c04b00ea14f40618127153a310433884a305a630ac2dc8cd906ee03fa093c04b018601d429e883b024e2c4418e82d3162e355c31a838d04f632b40a9804705fd049e02580c316b201d429e870d10760ba4095835706aa04bc01c85b9092e17842f4856706c2054c09386931c45049e09388ca825f0d541ab853d0c6a37b434189c88257030c02587350e1a04ac09785a90b7200e40f78a29013e0be41808303163a0f34302412f809601d4061853d03d63a22093c6c312d22584456882b0e3903fe29e866b107607ac69a865f01fe0be407083b5104600b470c8bfe8187012c03a853d0a2219c439180c3110220642dc8a568187012c03a85110ce21c3425180c3024e0c1c2dd8ad30bbe0d92093c671041216ec09740c3809601d429e85110ce21c8c63984a3025604bc18385b9191606dc17180c3024e16042aa8c7a836f19c40e680390d9a1bda097c1b70d3e0c62095c5bb139503fe65b861280eb012c38b822701fe01e403a817f0afa232a07fc0ff044e012c095835706aa00e46ff86cb03c208ac24d85b90dee093c1bc83610bcd04ae113812f0d9a089c095812f844e012c639812f1bfe091a0d3c93b1232257446d8e57114904be113804b01fe069c097422b893630d40d883611c16179c1f98151091a00b20d3ce8f1d1104be0258c731bfe272c01c849b03c2) (ReplayFast.packedGroup 6 0x19be4648941111a143448f465f9a263562322c6110c1e062c503462b80e2165426d45c78e1e24c22ccc211031d0fce591856d0ed10fb61ab82f8845f343411783eb86ae00e2157c891055e238a0d5c19108ca1ec40c8846308ca39d416783eb035605ec1f687091bc50fb632e825103a10fae1f5819108c61164167800d07e616640378277003a1c246f1865d0f390fae0c8846308b20b3c13d827900d205ec006839d0c561c240c88463059e0db422c83f308ca135c13d806904f205ec1ce83ed003a269c1f580390b8e378a317c7a30289171e3848ea50a9106461678b791a8a06422ccc2cf04f635bc305846309bd0fbe3bd8af287371a8c25086ee820b16646b58de31a0e1b2432e8251142a321459686f70d3e2d04352849b02a2171c082870f07de002c1cd89bd0c5e00e411784bf1466007458d81d28c5f00cc2e281f28b8f16646f18d071ad61b2450a892312ea1974642869f12c6191c5a0815104a21bdc24d86a5165a1c444bb8193035e00e42e288f9178e171c198860b021e375c38783150d22251426f8cff126a1dec2698b708b8f238c1288ea51d520e246eb8891068a147c3e38b7c8b8b34d41ab83888b3325d42cc86c90cba1a842d78c851a9e2bdc410459992ea358c60b8dbe8ad70ccc24a43838ce614ec386801d0706075a27bc6930d2a2c844bb44f18bae25140f0899f1799134e49a856d129d102636886cf007106ce29f80190811057e0af81b281230f8c04844bf85b627ea25ac819174e01bc7008d1289531a9c24fc7370c1e11a62308468892b1cec2cc8996891b240460788a088b71c2c0e4432988c6135a0b0c3290e76116c0b0845f8b1207b222dc3290e76114c0038997040f009c601416186521ce439d846508a630341038af9005a1b8c088816117e5114e19489d4888f0044223441b8d3e1a2a144c6a717ed048642a898b033a0ab442d88350c821884381828f051604842f98625181220243b58289010a021c146875718260862209c9890e79102e50b805b1491102625186750841041632e878a816b02d44cd810487cb096469c43d58ce627ca121c19d0542095c0428243156232921a5c53d06950f162c98820869719c41a5414f80da053c06343b1893a2b921ccc2d30e450e0e32281d883ab044c2d240918a5a006416a809501220754006437f8e0a0aec1364379859e316a0aac70b0e1a0afc0a986ed082200d4737410d991600d45bd85e10bd204340aa436b8a7a20ea18dc60b0226185423083991c9e00b214cc53b05be1c2c62087090e4627bc4a2892312d618cc33288af07ae0cb44b1429785ea28aa09bc13701990a5615f87090cf9092e2998c28848b15ac4bb41c983920a6449241cb92420eb44b041c985322c220dbc5b9092e17820c8ce330059051e0428509178504b629d831a8257253c39287e0820b1cec3578af681db264c4a740c191c625ac0ce8ca4817b062c01640b787a60f544c140b58e721cdc1958af6811b10241e283ef09a61312030c9350bae1332022c01905b6269c12884170072051c022820f0719011600c800904a20b6c6c38417035601140a3802d0e3a0e3409a810f01890116014802b093e06441df8a25036e1072004c2db0032002405b80b50cc6269c67280bd005a01141288d87082e030401c8147018a018404683e51c19030624f89a30d9e118c3794045808a150c48580b7017a00b405a82db0032198c6728295128e018400683e50762107205ec0b50cc603b205ac045025602d416d8a51017a0ccc16d827903960e3205ac12b066602dc022852d0a72150c00482db003202d41258245005a251c0308105001a04b406081c90e2a0d6c14d40b582560ccc16d801903ae02d44728795012502d605b8417030a00b40bd82db0032075c0958333008a018405e8e0d0c5e02d409642958666117422f873c825b0ec401c83e1133104ae022853f0a8635aa05ac1c9016a06e205bc00905b601ac0a68b18816b0d6c1bc409385b6006432f81d6811b0b6c00c83c9005a006424f841d07620032022c00905b600640658a55011a12340308147008a024c05a80b7025604b414a80b5001212340a3801905b6198c4d38038852b0a54645841f0952116c1e4802c825b002400c804514aa0a54004848d00320b6c0658061011a024c05a8147016e04ac00683e5073600e43fb8245191604b40eb8185191208b4016845f0d1904ae73b84f881db06141258416816b2c7c022800900320b6c065806114aa255c1b582db0032094424c81d7082e10840af83e10019024e022800900322954049829516f5024e004848d028e006416d80cb00c229542e380b71cee006416d8009091a051c05b8a55011a024c05a40b782f612d401c40b580320b6c00480cb012f018400640938b8e002c01c87f70e1e1c2c2e280e5025a114c2784045808a002400c82db01960184037808d020a0034246814707c200e43fb824507c60f9404987d702561c52049c009091a006416d80cb00c201bc0468105001a051c1f08039048a0ccc05d404580320b6c00480cb00c201bc0468105001a0ccc52a8045005a061455a824b1b6e105c33181b9046602ea022c3b1083e106c33a84951816117439e400985b6024c022833314a209e405a81cb00120e0a047c4650b410026004809501220dfc049867701ca02dc04680ed012e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce40fe8736825f127c089867102fe08f4339812e847b044c14f8126834f1adc37489f114260e32093c1130ce2248c09381a70ac2044c32c870b176a2dfc11e41278e1a05fc2b081130cb219cc24f81270e162dfc6398596853f0b4c199882b0e7105fe2b0845b0e1a12942b081130ce219cc00f86590c66127c4ff829f0a761c2c0bf884b0966049c4a48915114222f446b894b09ce0a84196429f93fe12942b081130ce219643398633093e0a7c385817f91fe24ec48988d5113e24f44758aed02fe34ec45d429f8e0a1c0425989151142220c46b823112950a464a284b3129d08f64a285a112d5082e3508b2083fb159c181820a834f127c4b141278e16049a0bfc7cd106a1dac3e488270bda067468081731b320fec5f141278ac2044c33886590ce6127c0bf84a515d2049c48c891311ce245448d8e2f09661ca42f68470824f05fc252856102261964339849f024e23c449d894912ba13f43e787e5132620842c98950824f05fc25281130cb219cc09388eb117623fc46a889f13fa24f2093c17f094a2ba408986590ac219cc24f8127118623cc4a5890705c223742598729060a1eec3b887df05da076c41086a10d1e159c6b4412782fe129408985610ce6049c46788b1112a233446b84b30e520f92093c49f022619cc32c8561052205fc29d84a5034e0f5c2f68ae91a02228444b8899112612cc3948347053e0c1409387a10e0e14143dd87d11146174c2c9804d09b5069e41987bd034e12cc45e848d11d9069e41c87d1106e1f9468883c50d9905fe08986590ac219c43398633093e07242cd8c7302fe24944958911113a24b44698e53033a0f5c316880e82ff166c6368567022619c46398b8d05d215840e48291014219643398633093e1b64395817f123222dc489889b11f6234448d891704ae0a840ce81fd075e069c3e087c313561dac3b68abf047a15dc34e41a7875e05cc188831304de20ec02a87ad0eed05fe2cd8c6d0ace044c3388c73171a19643398633093e0cec460817f114a24ec46d890512ba206c15083d71016203c40982f313ca1ef43f888350fa2017440e8311034e0dc43be433b8b3631b42b381130ce231cc5c682e90ac2072432c86730e560eb46c087fd1006201c40489ab0f8a0f1c19d8a7b0f2a07f444f433b82260eb42b086590ce618cc4618907114e095c57f8311053e1a4c32584430675168661187da8b37127c08986730cb215840e485979196258c47c890f115e25ac3f583e48ac3044c32c8ec100e90a4608986730ce20a42252c79d14e1117647c8259119506fe429893482271a84385870d0e121cdc39c8567093e06fc01588f50b2e16342cd845d0392044c4e7816112660b5c39184fb09490cde19b827c894b23e42ed8963126a25ac47187eb04be189a089c70b16fe1c3438483030ace127c089837b04a21c8c27d820b915e258c49a896b0c0a18ec2f68c410b99044e08989330ac20cf20dfc7370e72044c01681bf04161be43d784a511ca168429b86d68ba72ba41708847134a174a423c8b111b6211c44a48e58e123b04025449f8d62199424f48df8cce2c0a19acaf7066a33ca45fc2491b111b9e0a9853f0bd5056e2fa881702b6188a047c73b011e1ce2236c33308da1b9c4cb46ad8d5a22fa46cc00b138120ae19988010dd2290413d44538d42273a19dc737171e1ce209fc4530d4e0cec4ea813f022620aa032c065001923261c3838d04520952373c2d30dcd22fe35389d50e6e044c016820f06362ffa356c6ad0e6e0a264dc8461051122d64c989288dbf1b7c3f148a9820a25aa445c2bb0546390c4ba47778c761df43bb84ea910b1c3415f86048d77275419189f10d761cdc4dc8461066e18523f0c96312d6238c45782a10fc10e963ac83a50eb51f8612b8abf14862692242c68b090a1a3a1aec35d15ad1ec6036811309b51e76699859b18d91e3629d82d900de032a3a9c569129d176e33b87531196176c49a8537001d1bee0f68b7e8bb712f40f684bd0e1619dc3a988cb0df6176c4ad894f16fe15a43868b1f09e11d4e33b82d702c21c2c47c89450e122c7c386872312d6224447184fb0a6e14f42eb8075105e2dfc3f589630bda0aca37dc53d001d176e3858da48b3f0cec37d84948ac31e74385870d0ac207b42cf81611196367c2b384f08ac324d40f685670b3e1e742b0870b0ce62c7c3848923128a25ac3ed84a912c515862b085db0e1a23622edc5610f1a1c3446f8753119d15863d8879d0f1a07b42cf85670e12176c58f870b171a072458f870b0fc2158448e875311f520ee4f287f710762a6a2b0c87b110a0eb46c087fd1012296453d856112c922164af890490f719b425447e192a624e448b87db0fc225422edc70b0bb51f863368abc8bb71ec43ce878d03da167c0b0856703921f842ed888b0ea621ea41dc693159e1a0a3fbc82713ca30622edca590bb622d23f0c8bf1272221463b899f17151ec63c6892e8f3b07b43ce478d92b607b43c6879d8e162dfa3c6c9350f1a145405081ed0ace167c0b08b2108ca0c8c593835311961c2c278478d912224d40f685670b3e1c24590896b163e1c2c5bf894512461f6c3c64795916e115445d40678a66197c26d8bd700cd1e2e69a82fa8ed30c8c17c46ed84ae27b2371c4ad0a322c8c26483a900b201445cb46d183e20bfa357c5f31739) (q (ReplayFast.packedGroup 6 0x25144d088e2897b2ac44d444ab8e1a378a253c6530c1d0f462fb871716e618dc4544393872625642af8563090600e21c9c0e7135d04de199813704f109f6160851f0022276205fc27d0316310c13d405f80be000405f40a387a20e4c62380a3080512962d885b30f11127e1dd8614891b164c6ed40cb896616cc04184ec81230f8c1f3801909f6024406580cd012e05240bd8a4b0071088631182210c3d11fe12884a319e911f661a8d1288e312b453c445f8966142c4bf445b849e344a224c53f084d0d661ac835b007107f64f281fc887335141c3838502a21056127802c85b3196c24c86ee8047008c228844905b22bfc3ba44118cba3212205c53509c10fee0a984be878f20b42648bd509e50b361668722874b1c2c2a243718a762e221b6c56909210d1e381861d051d0cee0b682df18990cb60a982cb071507e60fc84950e6e043c4c4432b84ba015413742df8dfa1c0438284c285b32f2430085ff02da0e92152c53509b62f5c03142938a020a9212acde70b9908962f685d883fb12f425541d58a36102a0e4c257087103a64408d4e80d31c5c6df400d80d2003206ec0dd0019038e071800c80c7018c006409b81d20032003c007013505fe036859507821382085c69f0d4e042411c814d02161c2c6e7866d0e1a186c0e48ddb12d60dac4a78977126a25142b688cb11c6248c44881e107ae1ff44048afa82170534196866d10b1040608581010da1053638686a704721a7c0a68dcf0f2e18d20a6c14d05b21a9c084872504721aac23786a90d3e1a4c1498151065625ac4bb88cb129e22bc47181bf126a248c2b68257054226943e489e510ce205c39985f506060c5c46486e305be22420a6c6a70d3e373c0bf814d068e0cec1a282d90472042423786a702a207f449a82250c16075459442258d3e042411c833b05b205fc3858345068e11bc0a881fd0d561aa412a8303044a0db42d485e7094e11e423f8691184a23640f9436d8e16221212ac38904aa089601b8033094e2a520fec6ab0d521a7c69a8b1507122e6412a8863044a3794348417f829a0d1c19d834505b208e408486ab08de1aa4353869f02fe34d46e7815111920e243908255044a00dc62f8d7082ff0d1449a817f1b9e054446481d5853a25dc0fe894e82ff0754085836d07161c846e7817f0bd611f42f2436d84aa00dc01984a71b9e17ac2f385270b91053634f8347003e0d1416c846f0d4e053416f8387021e28dc6e743478d4e1a7c1a3866b04721b5a1a3c53d1b9d0cee438832d85b21a9c23786a90d3e373c195c5950a66054461342d98d4e0b620b2c18302c90b6634f8dda847311bc35486a70d3e0b643c3823916c2376c6a28137871a04dc1c342d98d4e1a7c1698dda85271a9c34f8dce8207040c4ad42878aea2a02084c6a70d3e04246e7424b8b4e0196032827a84530a4c5b188f682131a9c34f8de300ef1aac1b08077000e019c0f6407788de01dc384807500e2092a03bc46f0e1201d43fa824b08de0424355836112da1aa434f807717f614cc6b8415583ca359c4df41378452355a044c2ad10b621540908835131620245978d0101121c043818371147e2cec3c4412d8e0613fc1eb84ad101620cc22a89d109de28e431185b300860a1c1108ae082531b0451e40cf8e160b7c0a98411026e055204fc06f05b2007c067809f0e16212c1e1836d148e09f204fc78d05b214ec5628129025a35e404f4311980e15e462c868885ef0674150863b18410bce18e878f162e355c1c642ed8a9e15340798391131d0b86267832b13362e5216bc25702e62eea14fc67305ba27bc1288537070600dc577423d85ae14ec0378c8d1ba6278c13e4227881218c2039c1ed15ce117c0f682470e7614ec699822700e507f64488923119623e428c898482ff366c1be81d51ae105863a98934827f044c70b412f94d604fc3564127826a13e2089c70d03fa049c0898673093e19c400f812f0e16212c32c84a502fe15842cb412783fa05840938561022619c4339849f12562444493889d11a623f42f68b0b07ae34044d9883711d21f9463988b483fb05840938561022619c4339849f0e1627fc4958911124e227446989250bda0f5c68088370fca264c60b892882c3044c32c896a825f05840898659025e049c69d892c82c304bc69d8160834f2514118889082c304bc0b08127022619c4339849f1256244444e88d310fe23a42f6825f04622c2a097c127022619c432c86730c6604bc0d384a51222227449688d310fe22e43a88e51056e004412b8a110e1610520d3c1130cb225ac574812f024e05fc2b081130ce219cc31985ed034e2444493889d10fe22e447487511ca20adc00887291375069e09785ed15d205fc2b081130ce21964339870b034e225446b88cd03fa22c20d3c1130ce21c2c09785ed15d205fc2b08673034e228444d889f10e6225c1eb850d010a1ca436f41a7822619c4385812f0bda2ba40bf8561033a069c48a891311ce22dc43e80850e520a84238828e834f1c2c09785ed15d2069c43a82311175069e08986590ce21c2c09785ed15d205fc2b08673034e220c43c81fd8e520f944ff82f6834f08c44a2412f822619c432c8673093e2304452891912ba236c443870b048624ea093c127182e08f408986590e1a049c25e85610ce219cc24f812f0e160b7c5bf8b8d034e) (ReplayFast.packedGroup 6 0x9ea0b0c8e3055a22ba025c04b12ea29746a7413f8362267435e8468827b194407241198cba039207cc30905e103de2f880d784c61e82068c7630efa1e7c3ae839101ad02ae07b80f90165027e24e83bf0845011e04f80ab0cd612a408c8047013e02ac06888cb025e1c24089895b0e1a3104385887111c622444a28da5126a01d446f8085129e35145e18dcb101601340fe40d18226027c023895b01a2243c526870d18821c2c29b88e31122251449a81030df61392068c11312ee011c06840ab808e02ac097410d86ba0d7c01c40ab815604342ce8976821b027c08688cb015614dc52680471b4d02ae4b1870912d617b4457863b021a232c0b9809f008e256c49a8075129e05840df812f027a25dc6e78c4111220adc65e85150156097412d8add1006201c1d783a713561f143ae8beb00ae1df209ec047025e1c2403a81bf126a22bc4b1810d1196044c72a89710e1a04f43f588f9022625c4384810d1196258c386873509ee0d143f0413d92d617b431d817311c6020c12b819d09860b5c3d581c110661b7455b4119808e373a086c7090232011c629810d02331c2c04f80470232310409e411985a6258c4b585ed115e18ec04f804711221c3447182ab033a046429b8a9d027b25c4236874712ed04664a2808512b61424169896b126a175c03a816106722dfc27486ff13ca205c159897b063a23e204fc8af0e16027c448811912450436023813e81db167470b40c38c86030a04fc047115e1c3447180ed013e232c150810d02260a6462940ed8e16011c4ad8923128a141449a813d0226040c07686650e1225ac03a83d716fe133c1cf8bf881db044c4bb8945124603b44ad413d926a256c491894512e2385c6e786bb00e6258c0b0849101e103b61f787fd10121c244b5807501d902fe03780be825f13f470b410d9c2e033e2ce8dce808f22bc0868923025e1c244b58643008e1c3404f88910e16030a023c10d124622bc0238971025e1c244b58643022625dc00f88cb11de19944b181730e1625141eb811911221c3447180cf151a243c41987bd158504be384812f126a011c4b8811312ee04344b58075129e15b409e88cb0e1606544b18665001d065649188af0c8624d42f682548107020c471413d8e16011c4b8870d126a044c4bb8075129e15b40df810d124622bc4b58643128a379c06183d711222064332877b15762a32097c10d124622bc293854111220466384896b0c861c34061408792c6194c36b40478e1a0434491804712c6021c384896b0e161b6409788af0c9a007c06188911bb6033e29980ce8187238c4a2850d01861c043828230810f1c2c38685d7021a248c49a808711221464457864d018603c6384896a81872514471808507ae067457d833910261c0c3e884be810f011c4b1812f021a007c2a0870d019e030a023c10d124622bc326801f0b96011c4bb80b5182e12542cf88f9121e0c0c465823f02e60ac442487c10f761ef44d5876b13161dc43ee8bc5057a0704448870d0a821c2c4718bbf128a2a3c0ca819906e601ec043813d018e1d5c3b0810f0f461ed419e811903ea03c40ee82ea808f1c2c36c8c5d0bee043414a86d918ba17dc0d381f905a62c4418e8dcb05e632b417f814b008e296c0db820283f31b640d382e90e5617dc25587090d85069e47c810d124622bc384896b0bda1c34471825f034d04a61cf85f712461c24188812912d506de1cf86d9021a248c457864d0d2a1cac2fb85330e162514384896b0cfa2abc1eb882510620b84546414d82961712095c39f0bee248c0f783150d821b5451e896a821b1c244b588af05c6258c31d85ed021a19c44b8814d11961c34471819d0b3e25dc34a81f905a61c2c4a281b711f208a412f820700ea24d40df894f025615b43d0886b0e6620941818c9f1419081e25a8891097e1f2441388170bfe0a441cf8202836f14f41698b11162e0c741798cad1b960bfc1f68153008e296c01c857f036d07e60868671029a232c2cf8dda829b043433882e30e1214f413381f91bb6081c05a814d047107e60868671182e1c34471897105c6258c384896b115e25dc11b8242821b1c244b5853d021a0e6415f82cd03f2232a171c53d0cd60d04276810c85c30b346ed41f99122006c47188af0c3207e417480b5048619c4477834b068224d41e783b712c5090e4bb826706821b0a0fcc6190a7a099c47c824312ee044c10383410fd6305c0fc823884871cac2b088f911c622bc121834112c630c411b869312e221dc33888ef1b1e3362121c94511c60a840ce826708ba23e425f82430f92248c3de8341109a258a0a6c4ff1196091c0fc866b0782053430742478fd61c9417088f883f3258c4b588af121e376c2c982e103f223e414883e4847306fc2cb410d8a7a1c8c0868561109e1e5a086c5450219081e1238074821b043424e853d09fe081c1718e991bb5081e00d810d092e14f427f870905c61c2c11c841f07ee0534005860b040e166413f848d190508e6305849d076608e424a83cb063213621d9c60b00160ed41d982070b32320c13f410d8a7a04342a2c53d0a8a1c8a2b0cddb09ff14f4338872309fe151640c879689ff128c338853d021b006c384870b021913f60898c5289e707b4392408384ae1e8203fc08300fe260a276c3991195139e01b8954899f2ff46fb880a897f))) (q (q (ReplayFast.packedGroup 6 0x740db88e30cd209440e98193124614844a28085194a1f4442f8a17115102060e08971007a258c334830b0e4e209c43381d702ce012c4ba87bd04b209b41128923009a094406981bb0faa27940a982db07f608f40e883450fae324c09a815903ee03240bc84fb0a6a14a43d389350bae0ea43c0403d86161c9c413886703ae059c0258975038225c43de825904da089449181db007a013412880d302ea05b43238255010222440a982db07f608f40e883450fae0d640c9813511c6032414584fb0f8d020612c87270096075c0e0897101a605b43de830b04da076c01e817504aa209c433816712ea0894491864704a2028428f801d0e3207640e988550592064c4c588e3194a0a2c1228081069a09c44a24225809a094423f8675142a1a4c20b87331122159c02d8935034e14c44b184e11c760e7c2048d2512d5076e3de830b04b209b402680d3038225c4025897503ae1f5443388270e4e0bbc548834503b6056410e81f707f62244622805b126a08940a58255052a11fc50a81a70a621a4c20489630e6625ac2b38d25073e138214ac151068a0fec448825102ce248c00e851f03b2074c164837d11c60d3c12289450a4209c44b1865f144a0852138c1930c8e1c6442d883504e21c3c4b54271816e286212ac1bb104e18cc08c86690cea19744a78963052a248a112c7bd04da0fec448805b126a311402682510376209c1c583890592238c12a894f04e2248c11286330cd219744b1829592d61d5435783ab131d0896138825112ea059c1128245128909c623f860b04990896290822508fe182c213422584a222444ba8923003a147c26285950c16321436082251386258a112c975044a22a212ac25112ea04642bf824d048a25142db85210bc909362988426848b2244042850f0376059c491801d03a6064c65287cf0fa21f9442f8c470e321d5c32382a681a707044b8804b0faa1ef4393830b0e5609646c18d6b04a2034c1368a8701e6224433c82ee81a707044b8804b1b0609443958d6b12ea1f54133829d0576375c4488231068a0d64517823d01a604644a742398d3e2ab20ebc04b0f7a1c9c185825915be09c402681d7047225d2121c6c9083508fe06280c90a7e007a11ec153046e3a9a11cc72b1ad6360c14e826705720aec4578dd7112209444d8823102a63a9c1ac8237023219a432e829112c62e0c4b5423789362d3c37b8b510c161b82118c2510659081e697868a83af012c6b641c180961cac36c8de2836f19a412882c903b1012e0eb804b03821c9c12c81b7008e258c00786610e1625ac1488b8283af012c0e088670e4e0c2c0eb8963008e253c49a856d0e661a544b881e38ce621120ebc04b0382279427d894f126a06fc0eb856d12b62a0426488910a861dea025c7090382258c025882712d601d42f681b709ae078c00741b78f7a1cac2998dcf0a762244299895b036e011a0e0c7bd0382081c3848230836f222c4e6874b02ce06dc487423180ea14ec448830b02162ab4386816711c60a8c56f420783821c9c185886713ca1cac023894f0cda075c12287331b4e314c34981fd84a2103a0ebc5330a4e150449a856d03c10706023866d001d06de4f7867305ba094429d85370911069e1e0853109b90666227844d0e65043612481531d4e0e2c3058dc4821300ac01385a48097012c70281ec809707b4384857f0226011c025853713de314a025c04b12c625ac2f6870d008e348c126857f022619cc47189230e1618e40728109119604341b88c52821b2514448801d054602140eb819319622a4a084c673047a00741e440e59082011a025c04b0e1a04246f1819906c204344ba80e5021225dc02586b5049a318c5a786f905920d642ee838a833304246b5410d821204346b5413f8c82193c4918c0512d504360848585021a28946f1410d8afe24d41b080e5021225dc025810d11f204fc465845d0616360c6f1824f169e0d64457897512ee360c6f1824f065a1be44488e150946146c3de892310ae2a9209fc1090b020d844bb804b031636dc6c1410d809616141b089ad03d2155c21e810d0601039608480e50ca637aa084c5830b1e04fc500810901ca129c3288dbe821326742c78a010332083c39c404b8362039408489770b0616242c78a010095039607281a7008d04f628d8890821304f40d881b71ada01d40848d22836f1cac0238de2827b1cac0d881c1027a232c5b68bae827b06c40e089750e5625ac471813d04ae06dc6b583610afe093c35a89350df2128c49185170c7e1c6442a898b06c21ad412786f90bba16140d8896b11c604f41ed89c3115e377c1a289a48383011c0e0807483f33aec01c41b78e5606c40db80751b05077632088ae836f15fc62941b1836e06c44ba8d4f036e06c42c18d068363011c0d880470cda0d0c62941c19a46162c15441b7838219440db81c10e1236c20e0c9710e9e1c244ba41b786c2093c35a86c90de106c61b08109830e042455641a78cda03920ccc13f1402185a09ec109027a232c0ca8aad030e26741b08d2303da35aa0cac047115e0ae44ba413d853a06c40d3818b031226741b080471b7e04f40ca81990c16140a0d3c1a7050106c60d8897516c2011a0d8c1110e2e06c40c5802d06c211942308dbf027a183a0d8c29d04f2069e3058aac83330654193860b1a8a332c5564195853a) (ReplayFast.packedGroup 6 0x4c4034ca6300d101be084871700de04bc6b5808f968a023a098c7171ad504be38b894c80df0b4438b806f1211042604187171bc6020c084849d025e1b9c22b84650a7e054c6c685e9005604c437784190d922d9c0058d0e82630b440418109093a1b9c0a9853f0bd2115c23286891a5e1b9409c838a825f0b440988083021212740a9853f0bd21b9c2328717063a0e1c1ab803909160b6438a41098a7e35146d7812f02a6372421381091c5104be29f81530e2e04dc0978e811a8a2a5c6f1413785a21c5c2dc85bb007204c42b58de2826314fc0a984a3021a109a041c53f010504be24e85810bc5044e0a982d10bca044c37385bd093a00e46a28558823f128c08f810d1b1d020e0a9800905a2020c09b412b82a61122094cbad0bd1046625186670281044e2df8bca81db0b3c076866903120cc44e1410b9bd2244c28b892481b307c40f480e301b210d40164103822625d207dc675190903c62c88c3a81cb094407240ed831209e2072c2db19f1037e06e802c81a715b454f40cf8a6a3554036865e816b191c38c40a38666284c51840878cd22872041c335084d02062d48e8080f3192438c407793e22d5203ac20515ed01ce6048197143211d41ee406785a23a9a02fc95b0a2624d2029c1e905fd011e0168d13141d003e0298047001e0dac2ed853d00f2376a029c05f00ee25dc02980470cda019c49a8923001e01cc30d870d09f6149c44888e3128a1c245b0896b00ea232c1eb894f00b62bec4cf8b2280ef21ec0234067801e011c2eb85271089017e029877b12c624d4491800f008e1c2c38489450bae25ac03a86390bda253c02f867312e2019c4bb80b50b3e23e422e87eb17420cfc36d8c5080cf15b434a8cd480bf258c384896b00a61c2c6f385d7128a1c3447180e5126a003c023861b0bda248c31c83d7112200740428afb067204c4405405380a6003c040824700be25c42998923008e1c34385870901ca238c4a2829112d61c8c1eb863d0cda258c2f680771196095c19f87e30d821f94344868b15f6301c44884d70b26344c4bb82050402019a03bc70912d6258c2f6808112e2248c31e870b128a0f5c02982910e1a238c007824700be14cc023884f12ee1a5403b812904be135c47c83071a250206007853300f3078c023407381ca1c8a02fc053048e1c24491805312e2017c2fb82090e1625141488073119625ac721805f0bda0f5c2fb8693001e011c03b825f11f202d418384d90d7e118c06f40778f421f8c41287e50c022bec0b38cb3112101ce02f896b0bda0f5c349800f008e1c344718257189e1f8c1cf87e501be2bec2c98d130c1622444bb820d00cf1d24754890e80bf003c299896308de042c306808680a7003c029896300ee011c007857f155a05f40c3806680a7003c101857f0a6617dc603896d1c062fbc61f8039128a04ac3498c81052d003e007805301da014c6e7400f926a1c2c4a28047001e017c5bf884500a625c44ad80470cda19dc330896312461fb44b5405f80ea19844224053801e011c4f7812e801f1c2400785370a760074023812f05ba014c12883d5053e08d41c14053825e033c007c12f008e014c2ed84f312ee150c448852b0bae24d427d895b001e258c02f88cb050e1ff438485d712d617b4386808280bf011c16e85db020613cc44885d7128a24d44ad87090e1a25ac03a88e30bda253c5bf81470566202c47c89e5102e0c744bd400f808e014c2ed8977001e20bc4654053808e04bc02986bb12ee003c5b088ca80a70e942978945124624d44b18053022607b40818b7f0fb603c2029c945124624d44ad89711b9e01cc384894f06da25aa007c66d001e017c02987090215017e38688e304ae19b4007872b0682186c29985271246224449a84f3128a175c151808515061cc40f087fd0e12262c40487a112d60d1c57d40538e5619b46d381fd18a5012e51286b51cb900f6393830b0e56096443387bd0faa012c0e081d702ce25d44b8803d115e06546b58c0102d209b44b1804d0102017c07780fb150e2ec40798053144a1ccc448893505de2a4409f81530a6a069c10e8c291246007c5b2894f018e30e44b5807b11c61abc060819d069e1d743e680b70f6620d40ae862280bf02043de830b04b200f40ca826d009a012c4ba88af1802258c0eb8169174a1cac6b581c112e2059c40a87d510ce279439380d300f21e043be87b50f2220f440b869b0e66159c2b68935034e248c262864f128a142c38c885b10aa1fc440482f100be028c5c340798a960654136804d04ce06642b887330d26112c2228079126a06fc70a854d099216a428b8e81124501e60ca88af034e04fc491801f0c2a2d941dd80d51122054c29a80c7187201ec06087d110be1c64285894509b6063404a8d550b2a079c697824f00f21bd423c88b281ab147c3e98aa481a71ef401e804b12ea22bc6008963038225c40eb81670472253a040c04b1b0500f60258081007a360a040c04b0e5635aa01ec1c112e20944069804b12ea075c3ea872704b2099c01e829d0576375c448823106b20d1411e8c93145e04640ac81f7129e035412a403d838225c40eb81670f7a0c2c12c826d009a00f44b180811122016c49a817909b619a42ca89c282f300f44b187bd0616096413680811122016c49a81c112e2075c0b38727104e219c0258975044a)) (q (ReplayFast.packedGroup 6 0x333401c437389462b421b8c66904a2052c50e85c486df35142508df086db095c0b381531736347c689804d1bbe09bc1a287bb131626920afc8df16da351a0a4c0b1183a19441b587111a6a2d940a4835706aa10240af822708f61bba0a4c65116ca2cdc1b5814905f60374322436b8776183a179c33d05e50ca61618b79017a0f0c26b8d970e260a1a179c3330059088619482f3007106e639c8737066627c20c3c3471c6a0d2a0bfc3d9074e133a09fc815102e30dc1318b8681eb03d40bf85d081eb061c0dc86b5027d032616d838d021e0322000c623044203d40008ae08527095c14940038c76000a044c3d70111036665580d886cb009c4d643618a9617221aec54b0b490d462a584408697158c4a743478ab6253a1a1c55f129d026e04d894e8683161c4a7433d8b1e253a19cc557129d036e06d894e81c303844a740e781ce253a19ac433129d0cce2c6894e8653170c4a743198b76253a188c5b9129d0c262db894e860f16144a743018b06253a17fc581129d0bf62bf894e85eb10f44a742f38b82253a178c42f129d0b5621f894e82fb10dc4a74023889a008a039c63902f9000e001807281230b5404842ad8d0627aa0bcc2ad02f10226285808885df0a8c2784007859e001a046c39701190bae1638a8c808f14c402342e98cd218220ebc64f03ad035632780d48107020c20c427d8c9e09f2022c663008905a632d816885cf147c552417f8a7205fa172c5310761053e29a814e85c715a455042e18d5615ca16ec3d103f90b666eb81fc85a739640fe42cd9a520a52163cb7303f90afe2ae894e857b15944a7400f801e2d32082c00f02090ade007866e856b003c2e342b3801e29ca158c00f0fb10aae0078b568553003c6f142a7801e36fa151c00f12610a860078be6853f003c683429b801e0b9a14cc00f11550a5e00782e4852b003c4b94291801e247a143c00f0a910a16007894084f3003c2a34275801e231a138c00f111909560078714848f003c4b34245801e19fa021c00f1ad501065c084b3008601043f188110a9d08f63af8792847319d42be417d8bda12cc22f850b07ae05f2118c03d10ad04be28583d7025d05f640b817c845b1d743dc415582aa1c9206cc68b01b21a22114c6c70eca210a0aac22902aa039c118809b03e208b43488b0119562cc421e81c11cc60d92116c00f045208b40aa4231845205540738231001e35ac6f18a051a5e0732118c00f04520554070855505ea2d046f141558452055411c89f7087e08c211cc00f02aa10fc5d7856282ab003c114815505fe07a45d7839282ab003c11481551a0e003c69a84371ad626fc2c08a2a82ab003c1148155087a1a1c18081c11a0d05562b2800f045208e40aa8baf145508e60f482ff04261a3a118c83f091607a4713821305fa1efc6b2422d81ce34bc6f142258a361324265805909d5087601e87c884131194194420388ca115c3464201967a00b20fec00f12e907de15a87f283db09743ae41e793162df20f1c31d04fe09ec167818e810f094404340df80f219240b98a9881b307bc0f480d9007210c421d80de83830d541f5412f825e1c620dfc251059e0e120cac6970eb5001e0c88591034e049461d85e1029606541ba814103521c4c003829a8283280c0a041a584ee136a0cac19104a20e141ac83290d0104960a9853501e235146d740ad8162195449a80ad0e1e175c2a588911196238c4a2819512ee06c409281a50f9104964718891128a021400789750a22232c0f581c1024906c640581a593ca1ef463b87310e3504964718891001e25d4042851b179a11cc09287430b6906564718891128a06c4465805b001e25d428d82570a2206544048bcd0b522bf2056c8cb016224d4448805b001e25d428d88e304ae144432a861907f2253c0df81e3015a0654404870f128a07ac0428bcd051e070423984ef16fe12943d487e907be000c1c78a6d034a326c1b7890e815b19540588935119606fc00789751122146c28888e304ae016c4a781e312ee134c3a28b2318961ff440388090f361c3c46589351122016c00789750a361444471894503d613c404280ad0b6207041a841e393160652058c6551a0602c429b8d771b7d02c632a8d030a6e35dc51086b11ad5018e03180b083b717b450c822101e9075e1608baa83a7054c163831d06a60e1a0e0c257043d061e33383c10a62128c0dc8423030e006a0dcc5311a262f6a0dbc2db16a5069e16184a109360d6421c41a384a23aa2088c1110bd5066601c849b0b7a37c20cbc1730dd906563fe87bb1725038e07182fa82c708b40b141938d66140a0c4c055132105f636f8833050a28620bcc64102421c620aec15d0a0e256a0b4c3e9093210820aec71712f205746dd89ff1aa5057649c874d127d053637a849b0942053401c41499046338207ac7890f52068a058c14919d6031a057c0af01621e1407a862e82b31adc39f4033806a00cc1f8800b0371051e09c8ce28283003426d40bd817a36da075c07101d600b209fc66717b904560368114826f0c9c4ac413183063122097c8551012216c41a8b6b09dd047e0f3802c822709dc13a81d882130ddc5cf88a4810714fc1e6406f9a261312034c06f00d21c5c041408f82a614b408f84268107020c29682d10226047c6f14069826201a403784c10666023a037c10900de) (ReplayFast.packedGroup 6 0x1dec457871916e205cc42b872d0e62315a002c015119603ec0828963001e0064251865b07f20554364829f0dde04ac740810305ba251445786931682159c2d487190ffe037c077885710aa01542f7803d1012001200ac00f0032232c0aa80fb0142250c4b08e130e22238412b80151242072c32380b516e2215c42d882713ca1ef462688170fe213342f7805d00aa008c0c4817518aa07fc3034015801e232c0aa871111c21b2407d80a107f2196c2518045001e006412b8961059a22b427a871910ae216c3de88170ed60cac3bf8773002a071c11d86f682ab1c4416c4045801e06cc1f48045053d03ee38780fb03f90476190823c81f724d44b188cb0e220b641518891020a22bc47180fb00f1040e364865b09462c141cd85af049200b41c881510cf60e0c1d940fb936a065a073c0e7071e31841c8401982aa003e0078c170031028e28d805b0bf9024e0e0803902960e1a03bc2cb011d017e1a7834d1b221edc74987588033003c00c845304550066153805f001e00644ea8821051227c202fc2a7001e082c00782a713fe01dc00c809311960ae44b1895b115e0b1c47c845d126a017c3948569095a01e442b89e50f7a31342fc8b3303922f545d284ea812703ec153407782060a9a00cc00f003229b4007822b00321ac43348c6904a2056450f811c8033081c03b8945014608ac00c800f00ee27fc22981050d4224d4465896312b625ac2b483d105de1f6c04989228033028c115801912c6238c16c800f045627fc49a80191196256c03b82a103fa04140f482dd12d623e438c829310aa06841a681e6814701dc4a2822b036e12cc0078251020627fc22980a3126a232c4b1895b1a5e15a416e835b0e3a0f7a0dbc22b01f7096400740a3840e1a8400782510dea03ec5f485fa80ef08ac05180770cd212a20acc6b1169e29ba051c0a3001d01de0078369170a0564103870f0456040c03b851d072a06dc4ad8963124624d417189e510ae0b4e38c81b98e260b620dbc00f036e06e20acc22b02b201de00782510cea287c03b41598e1e08ac00781fd1196258c49189350ef622444b58395142e075452282bb00b617b442b84b10ace209c3de815916ba1cfa158ca0900710ab60a5835b071509660dc86b910020bcc52f423d83820e22115c207054d08a615d8c2c841f0ce417a836481330d1c1a18851013107a6107800f067a0ccc4c4802d03d208aa107c00f06461cf4209839305ea1a140e0876881fb03f42154207982e003a102c4ad168507de25e8aa2801f003c158408b847a022a0a1c477045101d625884af10b620d442b88270ef205c43f38ba3138e000a00ccd3d14760bca007c1fd0032096449a8205001e01d44b182dd176a232c1698259126a243c35080190db21cac38c885713ca1ef41f588f908ba2ec40fb87110e2625ac4a2814307ba1a720a1c5ed0f7a209c30085ff154e1fdc0a1825d0ace2a2413640758d4201d2102c50103e31c4c4a241c9895a15bc5e041598d26200430085ff01de263200cc01903f901d639b80750601024618c82068033003c12c81c9176a0b6404881f100ea243c49a88e312d6232c4b184ad04ae17b463988f90e520f9440b88af10ae006203acbb50d4231cc4ea873700ea2bd41078af68123003c35086c90d1601d641080750929006612c8935001e258c05a89df124613ec28d84a30cea22440d9801907c6024421183cb14ce05620f8c301061207c205ac5170169056657a81588393003c3508bb5039231cc4ea873715ea2bdc1808205041f083c242868f06360d420e4c00f176a0b6436c82590e560fac5df8ae9121e24d44b185d7128a238c47c88cb060a0b7428081c90e32215c41387bd055a0c4c0fb8849115e04144b585ed154e364c34e43eb98e6003a1efca7911210f762278451153d0f162d489e884d3209c4f2881704d2271a1d9c3190071096600783c5056100c63c480310c260eca0f6c25b03d903e612c883d170e1ecc07c877c87b712041a843d982fa0d2c04dc09b01ce34ba1eac63712c50f462d58944850f0a1c26d4141828200b21e6c33500190f260a9853501e10cb61a98153065a14d461c80f1049e168c50d43638256116c19641f18e6e1cec109834706c60d0a080c49b16de26fc0f881010642120c63285e683a3002c5b789bf00520d42088c02d1c5209ec13c8110839f0bfc1c88d45049e1a94756838c803b073c0e8867500390f0669f800c81b303644c34399863a0e6438f81c10072039c17d409b81c20b545b7809a85ab0b5434443bf8d3205d430043bb918a0532115c485067104ce1cc817d1a1e0d2c1a3813304550ce60f48e2703820ce472643b785ea07021d9c6c5016e17cc3ae40b78d8a188430f81a1016d0ec636280b70c490e5e17a8365072d0e9638f8cab0d120bd416a817d038200e469a80e287331b4c1cc42118d1207340be802c8127024c07d41b784a206da0ecc0190cea2f3c10881d8845700e469b822a81b7036c1a1439985ea1a221cbc39100df0bd4188834680db197c036806e846b0c7c190865e8127039433a8251046a024c3678044836f1adc40089f1036d0e4e070834a85730ae445741df83820bea0b2c00d0c5605940ef865e81af035c437439185fe0c1c01642f185e200e21c7c0e706320d0a1c1c49b0622179a1bec297070d0dde328822686eb)))) (q (q (q (ReplayFast.packedGroup 6 0x21c17e80f301b60ba20bac38306b20e2a079c69f01e505ce12188231751038e00281e50d161a2410882d503de0bd419080e282db001415e82f503bd05360a68254829f148c4348628829b19a434f8bf915d60dac1e182e901ba286a08ac1cd0401004e00981fc8093344c0a983c91a6a00b40a78049022903fe1a9815307920b2c07f40d78a62128c1268e3b025631ac0a8801b06c2121c5a08aab01ad00de01b86cb029905a61a982f8804b0bf401240d78a6231ac251824d1c7604ac5b381511a5e006c1728df28033006406b413f803204fa007c00f06b9010600c804080e70064039412f803204ba07bc01901ed056e00c82ec82af006435741478032056a094c01902ad048e00c833e81fb006443740f9801e0aa2077c01904c1034600c8816819300642a64057801e0a52027c0190e65010e34c8194804b001401283b70695004e0098962804b0094002878a8027003c0098042804b0d0435183d88047001417d89590382088417a82bc8027003c154800f053e0174068804f000209440a388cb00260bf407789230132251428589df10ae216c01e883511f2154c1c780050d8204a2009c0191196051c2f6863701a2094402e800100261f2442b89df09f600944a280fd1246285c44887130346054c1e483fb023a238c5748303068a23e4162828b00f6067c6a680c9009a00b413681f50f821eec4d587710f420eac25c80f8802717b431b88270f7a00f447c811d112205a44a2852101fa03944918a170756147c42d88550fe2008c1df80128047224459c805704ae059c01188e2802700642f686d90b961df40918c4d102e09740f6801307460f4c214878282d3143c0b489de82471c14091416980322154404885b106a17b431b8251037612cc28787a1189a274c065825711c6076c16483d7055a056649181559a5e28520a3c04f12d504a61a1834b19d20c440be81f881cb14845a0859502a20c8407285e4824720f40b68ac0804b143c2858891004a248a08ec1a3079234d204cc52105fa0c2453b8c6b0e26026207ec0551a8211fa077c531142a38ec69740d1801e013c0008d2b00ba232c154829f12d622bc2f680d10f5a20cc42b89df01de251407e80e1003e248c50b88911836238c17583fd05ed03f63608ab70e26238a077c50b0a1e248c44884a31d0204ac68986a5186a1b046978ab702720d8c47140d1801e0064457817312d60a7c15488270f7a205401e8abf17d62f8c47c86930e5a1cbc34b80ef04d62aa4382825704b6097447180d105da015c2d488911d02007c19640ef85fa03bc1c780fb848a03ce69786ef0de2126c05140ef85fa0e3c635824d06223b1401c40df80aa344c2c886a5049e037c75685c51a5d038602a8d4101bf128c23e805480ef1ee4120404f92c6003c0218105001e0aa414f80010156042402e88cb115e248c07780e1001e0aa436488f9039a344c0b9829f06d21b64285807910ae216c41387bd0ed62f1403b87030be2315413783170e5e01340278aff11220e7c2054077801e0064285807910ae20543de882711f205cc15486c9053e037c30183ab0d261cb4397869900ee1a2413582730966109412d825d0aa203cc06840ef807a215c03c850b01c31c3c4a2404f8022013c1168216815714c432d84a3015603846898213041a1bdc204814b025101de349807681c7038c01c40e59d22363a070c65b0156128c5ef8d1281b70c6406d40b582a20472055c65b0a6204ac71d801b081205a458280a3849200e204dc4a30cb61bba000c00f0552003c000804280ef1b241d2405b801e010a012c02508fd000600081fc808b00641f9402584a20b6c0ec4013804a1de43fd875709260e8c1e98400800324d40008962800b03845a0809a8003232c0028045072a0004009896b0bda248c3bd851700b6215c0dc89de80b7145c41389e500ee3a1453f89c7095e1a64396816d03121342009c00f072a24840e58517053e0b4c00789690bda145c2e5885710b6209c3de80770fe2222453f84ad096212bc0b9816d02ea0c243ab877300b6223c0098df1091e101a02dc4ad00b629141bf845101f900061ca810b00ba25ac2f689450bae248c3bd83d7177a075403b87ef101620cc42b84031c12274c50c87191a96048c0de800080ef00641344045800a028c0078019000a232c02280ab094625ac2f6829f1d02023c03b83091b1e0b6c47184ad049222bc12b82d715921d9a055c8cb008a02d4002805d014602aa05ace4b05723a040d980e5028e0fea055c019001e25ac4a285d70bda14044ef8857104e279401e833b102e23e412b829f11c604ac1a9856707f60f1c5f588ae80bb003c4bb404591960014022871305b20174051c63712d5017600c83f900ba25ac44888e30bda146c02d825713be17f442b84b1095e0b7c41387bd06761d740ba8e8516721df202ec00f0032223c4b488e10a36016c31b85ed1a96095c42b885d0146130c41389e50f7a0cec1308799095e0dfc5d1817302ea1d743b9801701561df44c68d9309a1015629284a31cf617ac7628d8e808b003c00c82a312ee25ac44885d70c6e17b415d805b14f2028c4ef857b04ba215c3988cdb0f7a2634139402384a20b24156801d1a5e06b41584005800a07f200ac00f053d001649a870f000a14044a240058e1e258c00280151196055408282dd128a) (ReplayFast.packedGroup 6 0xc2427180471cf6159c1c8804f03ea3acc1878075115d011e00083090a4a128c0a780550bd2011c1c081ce80bf00040d382c3055a011e3498eaa8067017400080331a56016c290862b09c6005407c87450e82018c092896b11f2258c45788910e26238c12f805f13be0b9c491804703ea02340ce85ed106620e4068876f0fa20a3c05481c5038605ac41e89a5043201da046c8e312d6258c2f688af156e1b04070405f91c6097c4b589630bda22bc42b885b10aa209c0ab80d10ed620d44c58beb09760bac55b89a5044611d41a7805f13021e24008875900071fa400140338002016c290862b011e1c4c00a80f9059e0494128808d121a007411987d71b1e053c0198126811f00040c2817b1a260502046c00104a2049416785211d6a06fc51984a10b2208240d2814b149e1bd4644801c810f0f544b54063802a026407c405784ce0002025c31f167d000600080f880270e3c0378038800307f4465805b00260aec15c8e4b1122094400982d907f6068c0a98359046e126c33480010a6a23142f5860b0de9012631f812e806b0f5c0364013802a021c02b80490096081401a801300ba07f44658945126a238c280856d00c602b444881e1124602140d88a79100e13bc3cd83ff0451018e0318013006a016c0d0817280c7018c00a40878e2200d2025c015006a004c60e805b010e052c025871100c60dc41ab8d3506f9018e00980b90069012e60e85350096068c3d882e8809714d40588651003e012c067836b0302018a043c05b002600d40588c1d0092015c04382b7011a02d469a8149144a16540a88ccd011e00e4375867b0b52121c1bb871102c60be41a288cb128a238c44884b304ae07da05ac08d002600d4058805b010e07f402e88cb124622bc44888f904620b9a046c013006a012402d8057010e102460e86510e22094417486f70b2a054424d803906c202d40d785e5044e023426f8c15068a017446581eb043a23e2043c4090ca2033c02585de80931c3c01a403d884a032201ac1fd002a00d402b805b0b96004c36c896b119600f44a284b30092045c1b888af0c82021c491801f07ae142c38c885b10aa02243b587f1106a202447189d1159a01ec036889101fe043a043c4b300ba128c33380f5126a15b42808b7114f21c641cf889110aa020c7408809078901264a284b300ba25ac07389230c7e142c38c885710b621544f2876b0fe220d440489d1159a29ec03d85b3009224d42b687ff03c201340a981a1047e22bc165808911c501264b5894512460f5c2e586d90092053444888af00db111c008819b0436189201ec8cb00ba25ac01a805700b6004c01e89230c7e01b41ab809f017624d4448856d08e101b64b5801300b6015c01a803d124618fc465805d00da24d42b684ad032e145c53c8857112227943de871302a606840cc81c907522f5426488e3115e33341d08257060605bc135406d80da031c04340498a6a03fc08e81530792007c69a8049199a1ad412783bb007102ee2df814b0a5202546f885e502761284083800e813f16fc0a5852101e2179422d85c4811f0e341c48353052d021e2908235149e136c01c81c1049202ec1c28713052d01b633480f2807b053c33380e3007a021c00d808f00da34d41bd88f4810f038c29280f50cce128c210809f07ce003c01c8249016901b67408153199a363a01ec0e30a4a03d40438251142a003c0a888c5016900d60fe8015018200d402b805b002625ac02e88cb11f2117401e830b10ae0624491863f032e285c38c8935112213ec28583c9128a16fc04a871300da012c27c88e3004e0fc451682e9093e0db4457418980ba25ac01a84a301ea053c49a89450ada140440287191122190429f8239115d053e0a584a30b7e14942f440c1818207f2063c595144a344c6978c35093638fc01c40c180ba232c0d9818900b6004c4b588f908ba248c01e863f0f92215c3a28719142e065c48784fb0a16224449a8153128a344c025824f029e19a400f88af15660304471807b134a031c1a284d51bbe18520a7cd13029e06041b586f9169e06342e78a2d09f106260d981b5119625ac0c4805c836b0054465805b0366015c009896b00ba23e4491803d0c7e215c38c8a17032e13ec448893517ae293c1e4835100721a7c72441b3802a016c00980e78cce03ca071c5250946109c2f081511b1e2894124837280af004c02b805b01c600540d9835701cd06ce3288409036605440da41b38ca210240d981b5944a1bbc37884a1082906ce183832107060dd20d0c0871a6a068a071c0150026015c05cc65104861a7c05c8c2516c9015e02b805b0026038c00a410f86a6054c1658d75117e03141c381b5021e32a2071c69f072e07040718d2f071e0bfc107839080af015c02d801312d6232c47c8015126a07f402e803d10ae065c0cac1951245065e31f85170e31065633384a30d3e03cc1b9814b0632093c1c885e681b70c2473d80db060e289206dc3091cf60dcc127839080af015c00a40918c8218fc44d405780b60bf400980f5013200940ca88f900ae09d41238291050a00f41eb87ef01b60a64321869f00de024453b82a5063238f2048c69f053203d414882fd04e20adc5f8839f09be18545f6882301220d0a0cac05d0026016c012809901ea25ac46581899246251447c863f0a1600f456a40db8cd2)) (q (ReplayFast.packedGroup 6 0x116401484de803b002c14e86371a4a27141cf816709be00744b781ad05e20afa032c00104a2054c4fc817505fe351202bc00b00ae1c4c0b04061915e0b04448405780b6002c14e8713055e0004294815307f627e402b813906ce3514250810d1875015e000836f13f101562b68a74801b00040c8834104a219d41de84df09ae015413b8113003a10340d4800d066a0e7202ac00103220d041de84df07820cd40c340498cce2c4a01dc4990d961bca01ac0010cae0de2005c05d001603e200bc8af0c9e248a005c017001600d4328803b0d92090c5d48bf9178e309438784e70c61004600082d100ce054c124824f07060e1c01c813506320314155806b160d002e00a80f9001600d400b80570022042c08281090e32215c4f28031926a1dec06989448023000402b801706d2002c01a80650062016c3a1812511f2248c457894511c6224415b82e70966097c042801110aa21744c588090f32087c0658473015d002e07c800101d200d400b8057001601240308b4100da09e402d8151060e17ac49188af0ef60154448406d968a0002030c00100ae00d400b800b02160124084871910ae279436486890d1605f46568d4504fe01343bd80608093041400b400b80021b2403280490d462d043528d4500e20d245a2828700de137c68a8151062a002c0f9822f18dd012600080490d160b546568de100e2047c006406580021b240d5841080af1c3c00b4055891e035201ac03501f101260158341026500d601a801480772db400040358002016c00b803b006201a415a870f11f225142eb8891006a02e44b14035807624d4364810305ba026c2b687190ffe1a4c5b8885710aa0164028886701ee00d4275403b800202ac0d5847e80631c4400b4021800201540344017802a017400b80f8803700042b68c87009a20b40f840178002008447c896b002e03b44578641009224d42b6801b11c6016c01889450a021c640bc80890d8204644914031915e238c0ce8935095a00c4491801f032e145c42b885513ca262c2648cbb0d3e0e7c30a807b02ce018c13e8890803700040108049126a12b42b6896b002e03b445786410db20a0c02d85cb0e26006c4a289231bce2dc43ff819707ae0e8442b885b10aa1dac3f888351012051c4e88b351c1216cc01d806d01150126000801701da22bc4b5804911c6015c4a2805b01ea0494491889101120b9a02bc02f00b5012600b807500b5008607c800111f225ac00b80ed115e190401088e3009224d402d8057128a140438c80890329015e457819d04be190436c836901b6248c00f81970a2e216c42a876b0fe220d44c589a519760d341a7807b00c6224402b827c80c700040a982d10a52033202bc1d700fa00440fd87b7076211d423584048093016c01782548043000400b896b004224d402d871300ae069c03289450bae248c6f380bd032e0bfc42a8c95055500860318021009100a64b782be804f0004014802702a20cc4088401b8002069c16180ed0cce015400d807700520cc41258439076a0d641f0841c80ef00043338b03017901d600082c3034e2de451280bd078616441fa84df08ce0034216861506b209dc1c383850296028a032c001058600a40a8830708720e0c1ac40638002069c1618b7905fa289405e83c307ea119c1e684de80af000416186670b4e0b845fc88df005a0ed46a2806480ab0004161866702bd012600082c316f2289405e83c30682365c15940338122246c32788a68063199c0a780f2805f0004290862b0cbe00ac05e832f03162894127849f042a26dc6f0816501d6363c26a8a4f13ba1792010c00100420b0c5bc8a25017a0d04194402180020b4429180be802f005402e80010062016c07c874112d6251447c89630bda18dc00b88e30042224409280690bae0124491402184be143c042871910ae216c42a80d1106a262c40484b7135232ec10f834f033e0a3430f814316ed005e000896312d618dc2f688f9006225143a180f900b60b0c0d380330bae24d4280871910ae2154413886719b603dc74283a70ef6005c2b38021005e1a6401ac30d009d00be068826513ca089409f8081112100860e78000802f18dc280871910aa17b407b83a701fa1e8c3b9885701a209943ac880910b620d44e983ad104e3a1442e879910ce27941b4812b112200d4017805500422fac34c830d028a005c02784c7016501563bc857b044900d61d683a70a0201fc4c08c2f150a046c02c801717d613aa019c00101f2016c4b1896b0c6e00c44a281251122143c38c885b10aa1dac3f88835101200d407c803300b500d600082c316f225140d381251682224428780cb13a200d4023c2ad1d5500d6000812511221b642e5894504a2093c4578d1301ae00d4491403380020bf4037835905862de45a0843900020d040be8187066d00c602e80150e2600cc4b5893511f2258c47185ed04be011c42b8031095a0342023c00113be065c28d892300d22242018c05711f21c4c471825f12c625ac31b85ed006624d407c801500b6215c42a882701a2262c0188b7d134a067c4578ba30f4a011c4918a7f138e1a640bb404792c617b447c88e304be215c068814f008e027450a403190b620d43f8896312d617b449a885701de097c06886370db20d141a7834d008e248c05b8cfd0061011e00089630bda215c4138e8510ce) (ReplayFast.packedGroup 5 0xe1c0498357085a06642338567128a24d40b087fe801703e400080070016003c02d81d302c1003e02e8001000e002c54582d1063a003c00f810900321c6442b89e500b6054c0338ccd070e0d5c0cc803100210066000800715160c7428e810b02a6018c66680950331003e000800700d2074c02d400b8002001c168831d13f2016a004c001063a008a003c0f9002a001c00781610015001e00c800f000e002c14e805b055e0004128865d001204941fd89f91a8a128459688f5081204e415540198e1e001a007c711000f005402e800b000e0584003800b00c2000402d81a7003a001c02b800b053a02840928153040a22fc007810b0032009c51280bd005625ac4a28923126a15b4014846103260fd40f9803d0dca080a01ec001034e011a014c3d70bce16a422a84cf10160e7c40a803d08cd00660858033048a25ac4a28963124624d4018812913ca04b2007c001003a015c02d8125040a054c003800b053a294c010812b0b5234ac2b3896b11f222bc4a28963126a17b4280817f0052003c2218045061e0c3409f8779101600640208825103d011628085ed009e01144358865105220343ef80f717d63494020815a801f00040a98d45001e01ac11f828100f6059c5c08c910c0100a6000800b053a0154280812b0ace054c52985a90a7e00840d386930d321a5c014813f1b1a115c4058bfd079e020c372868880ab04ac0a98a53117e0ab475380390c161a02014c001024a351421c800f06b201ac2428cad05010076003800b003a0582008c001024a0924127800d072200446d082aa803b001c02d800b053a018400081a702a622fc00685e705fe0e446a2824f00cd003618883b2800f002c00382af0002003400380ed00ae01a44b588f911c625144b1892304be01ca006c00700160abc000800700ae016c005829d00d204941fd89f90662351417f84a105560c641b38b411b89001e00080ed04a2015c02d800b053a017c156800d003a25ac47c894512c62244259850f000e24d42b68a7502b1001e00088910a1e25ac07689630c6e12cc2f681a70b961b6414e800716f20644298844312460f5c0148553147a2b640918837074616c4132826313b61f943ac8acd0ff2029c2498404805309443608ce6803b000400680ed00b6094402f805700120494085820512d6258c49180551269003600080ed00b6094402f805700160a74032896b128a258c44885ed0c6e143c00685d7126a0074491877b132a336c052880b1c11007602d825100160a741568154801b000431b85ed00160a740328251055a069c17e8007001a06440ba85d512460f5c00e88251062187c36086f508c6))) (q (q (ReplayFast.packedGroup 4 0x3402080211681008e08081d0801b07340228cab0382010401081148013002c004400381f2008c001800d00160a8c0088935115e258c4b5889100c225142b68b710ffe01e42f683af074e0164028885710b621540b888270ed620d4404860117722f644e880431301003600a8007003200f40b6800d00b5000e0018014801304f449a400389c6008c008800b000e002449a88af12c625ac4488061095a17b428d871910ae216c41389e519b6034441a8beb1d0a2c8c1d68059007e13ac001877c8047005400380110016008c5ba805b115e25ac44888e3004a00c401b894501861c6409089230d82128c06b8e8b1a2500c60728030806f001c00582b702ba009406b8d13049e1a940258037038100c604f80df01f5008e00c8169195a00c2008c0150022001c00c803d01f2016c0118251012605445a08036807b0d540f7803c80030e64000404581b20002020c1e3000100f643680008067092c00040319b6a0002015c2e1000100a61938000804f2184000402394620002010c0710001007e13f8000803b0c940004019863a0002009c183000100461678000801f0e44007400b80160052007c001000a0d2c009817d026d002e07c800100160b440038ae3063a09ec0988097077201342d68a8b0d660084565803300b6054c0e984a1199a) (ReplayFast.packedGroup 3 0xcc01c82fb06be0a6a002c0050006001c01381dd12d50016043800380ba000c003801501f200144b58711000100160058003000e0054013806101f2016c00680090e32215c4f28935115e006444880050ada12b4591801b09920134471839f003e06740b3827d1246199c5fc4005800e03e4002805a801b001c01388af0016224403a800101ea248c03a896b005e030a000c0350486194434f86c902c62fe400086890c622d1c4be83da800b003c00e80048007000c02e4005800a014c0074003800e005400c805b01f2000c00586c9020a0734030800f0046063c00682b5126a1c6442b89e51646013400f400d839a)) (q (ReplayFast.packedGroup 1 0x44002800700020022006c7110009002e00882c70005001600280148013000c319800b000e00ac34f88df00921f2c3088253005200b4009803b01ba) (ReplayFast.packedGroup 0 0x3fa03e40008011002e000a000c00d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2440934 : (runProg 6 (evenMask 217) (s2440934,get4 s2440934 0) p2440934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h53 h58 h63 h64 h122 h123 h127
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u117 := (R (R (R Z4161 u53 53) u63 63) u127 127)
  have good : Claims4 f s2440934 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1086 70),Z1820,(R Z2563 u58 58)⟩,⟨⟨Z480,Z4022,Z480,Z480⟩,(R Z1321 u122 122),(R u71 Z1997 71),Z2699⟩,⟨⟨(R u70 Z661 70),Z4093,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1480 u89 89) u125 125),Z2226,(R u57 Z2926 57)⟩,⟨Z878,Z1630,Z2357,Z3378⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3757,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1129 7),Z1850,(R Z2616 u59 59)⟩,⟨⟨Z527,Z4039,Z527,Z527⟩,Z1377,Z2051,(R u117 Z2781 117)⟩,⟨⟨(R u7 Z703 7),Z4111,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1510,Z2250,Z3098⟩,⟨Z916,Z1695,Z2377,Z3454⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3824,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1187 u8 8),(R Z1900 u69 69),Z2656⟩,⟨⟨Z569,Z4056,Z569,Z569⟩,Z1395,Z2122,Z2806⟩,⟨⟨Z758,Z4129,Z758,Z758⟩,Z1532,Z2268,(R u64 Z3275 64)⟩,⟨Z973,Z1733,Z2419,Z3568⟩⟩,⟨⟨⟨Z450,Z3866,Z450,Z450⟩,(R u57 Z1232 57),(R u70 Z1949 70),Z2682⟩,⟨⟨Z616,Z4075,Z616,Z616⟩,Z1421,(R Z2169 u122 122),Z2888⟩,⟨⟨(R u65 Z824 65),Z4151,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1582 u127 127),(R Z2326 u125 125),Z3325⟩,⟨Z1032,Z1773,(R Z2482 u128 128),Z3621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1095 70),Z1827,Z2579⟩,⟨⟨Z493,Z4026,Z493,Z493⟩,Z1339,(R u71 Z2003 71),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4098,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1487,Z2230,(R u123 (R u121 Z3027 121) 123)⟩,⟨Z886,(R Z1637 u128 128),Z2361,Z3385⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3778,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),Z1863,(R u123 Z2625 123)⟩,⟨⟨Z536,Z4044,Z536,Z536⟩,Z1381,(R Z2061 u72 72),(R u117 Z2785 117)⟩,⟨⟨(R u71 Z717 71),Z4115,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1514,Z2256,(R u57 Z3124 57)⟩,⟨Z926,Z1704,Z2382,Z3501⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3835,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1198,(R u6 Z1920 6),Z2662⟩,⟨⟨Z576,Z4061,Z576,Z576⟩,Z1406,(R Z2138 u58 58),(R u117 Z2833 117)⟩,⟨⟨Z772,Z4133,Z772,Z772⟩,Z1539,Z2274,(R u64 Z3279 64)⟩,⟨Z978,(R Z1743 u66 66),(R Z2434 u127 127),Z3574⟩⟩,⟨⟨⟨Z457,Z3875,Z457,Z457⟩,Z1277,Z1958,Z2686⟩,⟨⟨Z625,Z4079,Z625,Z625⟩,Z1428,Z2185,Z2898⟩,⟨⟨Z847,Z4156,Z847,Z847⟩,Z1587,Z2330,Z3333⟩,⟨(R u117 Z1039 117),Z1778,(R Z2486 u128 128),Z3645⟩⟩⟩,⟨⟨⟨⟨Z161,Z3722,Z161,Z161⟩,(R u70 Z1102 70),Z1837,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z504,(R (R Z4031 u63 63) u127 127),Z504,Z504⟩,(R Z1347 u59 59),Z2028,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u70 Z677 70),Z4102,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1492,Z2234,(R u123 (R u121 Z3040 121) 123)⟩,⟨(R Z896 u66 66),(R u1 Z1647 1),Z2366,Z3415⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3784,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1152 71),(R u117 Z1881 117),(R Z2643 u113 113)⟩,⟨⟨Z552,Z4048,Z552,Z552⟩,Z1386,(R u57 Z2074 57),Z2790⟩,⟨⟨(R u71 Z726 71),Z4120,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1519,Z2260,(R u64 Z3174 64)⟩,⟨Z937,Z1720,Z2393,Z3515⟩⟩,⟨⟨⟨Z425,Z3841,Z425,Z425⟩,Z1207,(R u6 Z1925 6),Z2674⟩,⟨⟨Z580,Z4065,Z580,Z580⟩,Z1413,(R Z2143 u58 58),Z2839⟩,⟨⟨Z781,Z4140,Z781,Z781⟩,(R Z1558 u63 63),Z2301,(R u64 Z3283 64)⟩,⟨Z999,Z1748,Z2465,Z3579⟩⟩,⟨⟨⟨Z466,Z3881,Z466,Z466⟩,(R Z1294 u58 58),(R u7 Z1974 7),Z2690⟩,⟨⟨(R u6 Z635 6),Z4083,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1453,(R Z2195 u59 59),(R Z2907 u128 128)⟩,⟨⟨Z858,(R (R Z4164 u63 63) u127 127),Z858,Z858⟩,Z1595,Z2337,Z3341⟩,⟨(R u117 Z1048 117),(R Z1795 u67 67),(R u57 Z2497 57),Z3656⟩⟩⟩,⟨⟨⟨⟨Z187,Z3739,Z187,Z187⟩,(R u7 Z1118 7),Z1846,Z2594⟩,⟨⟨(R Z521 u67 67),Z4035,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u123 Z1368 123),Z2043,Z2771⟩,⟨⟨(R u7 Z691 7),Z4106,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1500,Z2238,(R (R Z3076 u58 58) u59 59)⟩,⟨Z903,(R u65 Z1673 65),Z2371,Z3437⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3792,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1158,Z1889,Z2650⟩,⟨⟨Z561,Z4052,Z561,Z561⟩,Z1390,(R u57 Z2081 57),Z2794⟩,⟨⟨(R u71 Z732 71),Z4124,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1525,Z2264,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R Z950 u67 67),Z1725,Z2410,Z3547⟩⟩,⟨⟨⟨Z434,Z3861,Z434,Z434⟩,(R u57 Z1223 57),(R u70 Z1941 70),Z2678⟩,⟨⟨Z609,Z4069,Z609,Z609⟩,Z1417,(R Z2165 u105 105),Z2859⟩,⟨⟨(R u1 Z798 1),Z4145,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1565,Z2317,Z3319⟩,⟨Z1003,Z1760,Z2472,Z3610⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4018,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1988 71),Z2694⟩,⟨⟨(R u6 Z650 6),(R (R Z4089 u63 63) u127 127),(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1476 u89 89) u125 125),(R Z2218 u105 105),(R Z2911 u128 128)⟩,⟨(R Z868 u2 2),Z1621,Z2346,Z3372⟩,⟨(R u6 Z1067 6),Z1799,Z2547,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3712,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1089 70),Z1823,(R Z2565 u58 58)⟩,⟨⟨Z481,Z4023,Z481,Z481⟩,Z1322,(R u71 Z1999 71),(R u117 Z2729 117)⟩,⟨⟨(R u70 Z664 70),Z4094,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1481,Z2227,(R u57 Z2927 57)⟩,⟨Z880,Z1634,Z2358,Z3380⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3763,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1130 7),Z1851,(R Z2618 u59 59)⟩,⟨⟨Z529,Z4040,Z529,Z529⟩,Z1378,Z2054,(R u117 Z2782 117)⟩,⟨⟨(R u7 Z704 7),(R (R Z4112 u63 63) u127 127),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1511,Z2253,(R (R Z3104 u122 122) u128 128)⟩,⟨(R Z919 u3 3),Z1696,Z2378,Z3469⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3825,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1191,Z1905,Z2657⟩,⟨⟨Z570,Z4057,Z570,Z570⟩,Z1402,Z2126,Z2812⟩,⟨⟨(R Z761 u8 8),Z4130,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1533,Z2269,(R u64 Z3276 64)⟩,⟨Z975,Z1736,Z2421,Z3569⟩⟩,⟨⟨⟨Z451,Z3868,Z451,Z451⟩,(R u57 Z1234 57),(R u70 Z1950 70),Z2683⟩,⟨⟨Z618,(R (R Z4076 u63 63) u127 127),Z618,Z618⟩,Z1422,Z2170,Z2891⟩,⟨⟨(R u65 Z830 65),(R (R Z4152 u63 63) u127 127),(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1583 u127 127),(R (R Z2327 u105 105) u125 125),Z3327⟩,⟨(R u117 Z1034 117),Z1774,Z2483,Z3627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3718,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1097 70),Z1831,Z2580⟩,⟨⟨(R Z495 u3 3),Z4028,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1344 u59 59),(R u71 Z2004 71),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u70 Z673 70),Z4099,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1488,Z2231,(R u123 (R u121 Z3028 121) 123)⟩,⟨Z889,(R Z1638 u128 128),Z2362,Z3386⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3780,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),(R (R Z1876 u5 5) u53 53),(R u123 Z2628 123)⟩,⟨⟨Z548,Z4045,Z548,Z548⟩,Z1383,(R u57 Z2067 57),(R u117 Z2786 117)⟩,⟨⟨(R u71 Z720 71),Z4116,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1516,Z2257,Z3158⟩,⟨Z928,Z1705,Z2383,Z3508⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3837,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1200,(R u6 Z1921 6),Z2663⟩,⟨⟨Z577,(R (R Z4062 u63 63) u127 127),Z577,Z577⟩,Z1407,(R Z2140 u58 58),(R u117 Z2835 117)⟩,⟨⟨Z775,Z4134,Z775,Z775⟩,Z1540,Z2276,(R u64 Z3280 64)⟩,⟨Z990,(R Z1744 u66 66),Z2435,Z3575⟩⟩,⟨⟨⟨Z459,Z3876,Z459,Z459⟩,(R Z1291 u58 58),(R u7 Z1968 7),Z2687⟩,⟨⟨(R Z627 u69 69),Z4080,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1449,(R Z2191 u59 59),Z2901⟩,⟨⟨Z849,(R (R Z4157 u63 63) u127 127),Z849,Z849⟩,Z1589,Z2332,Z3335⟩,⟨Z1041,Z1784,(R Z2487 u128 128),Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3724,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1103 70),Z1839,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z506,Z4032,Z506,Z506⟩,(R u123 Z1358 123),(R Z2035 u8 8),Z2753⟩,⟨⟨(R u70 Z679 70),Z4103,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1493,Z2235,(R u123 (R u121 Z3041 121) 123)⟩,⟨Z898,(R u1 Z1650 1),Z2367,Z3427⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3786,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1153 71),Z1883,Z2647⟩,⟨⟨Z553,Z4049,Z553,Z553⟩,Z1387,(R u57 Z2076 57),Z2791⟩,⟨⟨(R u71 Z727 71),Z4121,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1520,Z2261,(R Z3183 u58 58)⟩,⟨(R Z945 u67 67),Z1721,Z2395,Z3521⟩⟩,⟨⟨⟨Z427,Z3854,Z427,Z427⟩,(R Z1210 u72 72),(R u70 Z1935 70),Z2675⟩,⟨⟨Z590,Z4066,Z590,Z590⟩,Z1414,Z2158,(R u117 Z2844 117)⟩,⟨⟨Z784,Z4141,Z784,Z784⟩,Z1561,Z2304,(R u64 Z3284 64)⟩,⟨Z1000,Z1749,Z2466,Z3589⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4015,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1295 u58 58),(R u7 Z1976 7),Z2691⟩,⟨⟨(R u6 Z638 6),Z4084,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1456,(R Z2196 u59 59),Z2908⟩,⟨⟨Z860,Z4165,Z860,Z860⟩,Z1608,Z2340,Z3351⟩,⟨(R Z1051 u69 69),(R Z1796 u67 67),(R u57 Z2502 57),Z3658⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3749,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1120 7),Z1847,Z2604⟩,⟨⟨(R Z522 u67 67),Z4036,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1369 u89 89),Z2045,(R Z2776 u53 53)⟩,⟨⟨(R u7 Z695 7),Z4107,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1505,Z2239,(R u123 Z3086 123)⟩,⟨Z905,(R u65 Z1679 65),Z2372,Z3439⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3816,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1163,(R u117 Z1890 117),Z2651⟩,⟨⟨Z565,Z4053,Z565,Z565⟩,Z1391,(R u57 Z2083 57),Z2796⟩,⟨⟨Z735,Z4125,Z735,Z735⟩,Z1526,Z2265,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z951,Z1727,Z2412,Z3563⟩⟩,⟨⟨⟨Z437,Z3862,Z437,Z437⟩,(R u57 Z1225 57),(R u70 Z1944 70),Z2679⟩,⟨⟨Z610,Z4070,Z610,Z610⟩,Z1418,(R (R Z2166 u105 105) u122 122),Z2862⟩,⟨⟨(R u1 Z806 1),(R (R Z4146 u63 63) u127 127),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1566,(R (R Z2323 u105 105) u125 125),Z3320⟩,⟨Z1004,Z1763,Z2474,Z3613⟩⟩,⟨⟨⟨Z474,Z4019,Z474,Z474⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1991 71),Z2695⟩,⟨⟨(R u6 Z651 6),Z4090,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1477 u89 89) u125 125),Z2223,(R u57 Z2923 57)⟩,⟨Z873,Z1624,Z2348,Z3373⟩,⟨(R u6 Z1069 6),Z1803,Z2554,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3713,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1091 70),Z1824,(R Z2566 u58 58)⟩,⟨⟨Z484,Z4024,Z484,Z484⟩,Z1330,(R u71 Z2000 71),(R u117 Z2736 117)⟩,⟨⟨(R u70 Z667 70),Z4095,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1482,Z2228,(R u57 Z2928 57)⟩,⟨Z882,(R Z1635 u128 128),Z2359,Z3382⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3775,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1139 71),Z1852,(R Z2619 u59 59)⟩,⟨⟨Z530,Z4041,Z530,Z530⟩,Z1379,(R Z2059 u72 72),(R u117 Z2783 117)⟩,⟨⟨(R u7 Z706 7),Z4113,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1512,Z2254,(R u57 Z3111 57)⟩,⟨(R Z921 u3 3),Z1699,Z2380,Z3488⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3830,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1194,(R u6 Z1915 6),Z2659⟩,⟨⟨Z574,Z4059,Z574,Z574⟩,Z1403,Z2130,Z2813⟩,⟨⟨(R Z763 u8 8),(R (R Z4131 u63 63) u127 127),(R Z763 u8 8),(R Z763 u8 8)⟩,Z1534,Z2271,(R u64 Z3277 64)⟩,⟨Z976,(R Z1741 u66 66),(R Z2432 u127 127),Z3570⟩⟩,⟨⟨⟨Z453,Z3873,Z453,Z453⟩,(R u57 Z1235 57),(R u70 Z1951 70),Z2684⟩,⟨⟨Z619,Z4077,Z619,Z619⟩,Z1425,Z2179,Z2892⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4154,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1585 u127 127),(R (R Z2328 u105 105) u125 125),Z3328⟩,⟨Z1035,Z1775,(R Z2484 u128 128),Z3629⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3719,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1099 70),Z1834,Z2583⟩,⟨⟨Z501,Z4029,Z501,Z501⟩,(R Z1345 u59 59),Z2005,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u70 Z674 70),Z4100,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1490,Z2232,(R u123 (R u121 Z3029 121) 123)⟩,⟨(R Z892 u66 66),(R Z1639 u128 128),Z2363,Z3388⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3782,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1148 71),Z1879,Z2639⟩,⟨⟨Z550,Z4046,Z550,Z550⟩,Z1384,(R u57 Z2070 57),(R u117 Z2787 117)⟩,⟨⟨(R u71 Z721 71),Z4117,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1517,Z2258,(R u64 Z3172 64)⟩,⟨Z929,Z1707,Z2387,Z3509⟩⟩,⟨⟨⟨Z421,Z3839,Z421,Z421⟩,Z1202,(R u6 Z1923 6),Z2666⟩,⟨⟨Z578,Z4063,Z578,Z578⟩,Z1408,(R Z2141 u58 58),(R u117 Z2836 117)⟩,⟨⟨Z777,Z4138,Z777,Z777⟩,Z1545,Z2297,(R u64 Z3281 64)⟩,⟨Z994,(R Z1745 u66 66),Z2437,Z3577⟩⟩,⟨⟨⟨Z460,Z3877,Z460,Z460⟩,(R Z1292 u58 58),(R u7 Z1971 7),Z2688⟩,⟨⟨(R Z628 u69 69),Z4081,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1450,(R Z2193 u59 59),Z2904⟩,⟨⟨Z854,Z4162,Z854,Z854⟩,Z1590,Z2335,Z3337⟩,⟨(R u117 Z1043 117),Z1786,(R u57 Z2490 57),Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3733,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1105,Z1842,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z507,Z4033,Z507,Z507⟩,Z1365,Z2038,Z2764⟩,⟨⟨Z682,Z4104,Z682,Z682⟩,Z1494,Z2236,(R (R u123 Z3050 123) u127 127)⟩,⟨Z900,Z1661,Z2368,Z3432⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3789,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),(R u117 Z1884 117),Z2648⟩,⟨⟨Z554,Z4050,Z554,Z554⟩,Z1388,(R u57 Z2078 57),Z2792⟩,⟨⟨(R u71 Z729 71),(R (R Z4122 u63 63) u127 127),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1522,Z2262,Z3204⟩,⟨(R Z947 u67 67),Z1722,(R Z2406 u63 63),Z3524⟩⟩,⟨⟨⟨Z431,Z3858,Z431,Z431⟩,(R Z1212 u72 72),(R u70 Z1938 70),Z2676⟩,⟨⟨Z599,Z4067,Z599,Z599⟩,Z1415,Z2161,(R u117 Z2845 117)⟩,⟨⟨(R Z786 u72 72),Z4143,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1562,Z2306,Z3317⟩,⟨Z1001,Z1752,Z2468,Z3591⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4016,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1307,(R u7 Z1977 7),Z2692⟩,⟨⟨(R u6 Z644 6),Z4086,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1462,(R u123 Z2202 123),(R Z2909 u128 128)⟩,⟨⟨Z863,(R (R Z4166 u63 63) u127 127),Z863,Z863⟩,Z1616,Z2341,Z3352⟩,⟨Z1057,(R Z1797 u67 67),(R u57 Z2503 57),Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3754,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1124 7),Z1848,Z2610⟩,⟨⟨(R Z525 u67 67),Z4037,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1375,Z2048,(R Z2777 u53 53)⟩,⟨⟨(R u7 Z697 7),Z4109,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1508,Z2240,(R u123 Z3087 123)⟩,⟨Z907,(R (R Z1687 u105 105) u113 113),Z2374,Z3445⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3817,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1174,(R u117 Z1892 117),Z2653⟩,⟨⟨Z566,Z4054,Z566,Z566⟩,Z1392,Z2117,Z2797⟩,⟨⟨Z739,Z4126,Z739,Z739⟩,Z1528,Z2266,(R (R Z3209 u122 122) u125 125)⟩,⟨Z959,Z1730,Z2413,Z3564⟩⟩,⟨⟨⟨Z440,Z3863,Z440,Z440⟩,(R u57 Z1226 57),(R u70 Z1946 70),Z2680⟩,⟨⟨Z612,Z4071,Z612,Z612⟩,Z1419,(R (R Z2167 u105 105) u122 122),Z2863⟩,⟨⟨(R u1 Z811 1),Z4147,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1571,(R Z2324 u105 105),Z3321⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z1768 u3 3),Z2476,Z3615⟩⟩,⟨⟨⟨Z477,Z4020,Z477,Z477⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1993 71),Z2696⟩,⟨⟨(R u6 Z653 6),Z4091,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1478 u125 125),Z2224,(R u57 Z2924 57)⟩,⟨Z875,Z1625,Z2353,Z3375⟩,⟨(R u6 Z1071 6),Z1808,Z2557,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3715,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1093 70),Z1825,(R Z2567 u58 58)⟩,⟨⟨Z490,Z4025,Z490,Z490⟩,Z1336,(R u71 Z2002 71),(R u117 Z2742 117)⟩,⟨⟨(R u70 Z668 70),Z4096,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1486,Z2229,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z884,(R Z1636 u128 128),Z2360,Z3384⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3776,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),Z1857,(R Z2620 u59 59)⟩,⟨⟨Z535,Z4042,Z535,Z535⟩,Z1380,(R Z2060 u72 72),(R u117 Z2784 117)⟩,⟨⟨(R u71 Z714 71),Z4114,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1513,Z2255,(R u57 Z3112 57)⟩,⟨Z925,Z1701,Z2381,Z3495⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3833,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1196,(R u6 Z1918 6),Z2661⟩,⟨⟨Z575,Z4060,Z575,Z575⟩,Z1404,Z2135,(R (R Z2830 u53 53) u63 63)⟩,⟨⟨Z771,Z4132,Z771,Z771⟩,Z1535,Z2273,(R u64 Z3278 64)⟩,⟨Z977,(R Z1742 u66 66),(R Z2433 u127 127),Z3572⟩⟩,⟨⟨⟨Z454,Z3874,Z454,Z454⟩,Z1269,Z1952,Z2685⟩,⟨⟨Z622,Z4078,Z622,Z622⟩,Z1426,Z2181,Z2897⟩,⟨⟨Z845,Z4155,Z845,Z845⟩,(R Z1586 u127 127),Z2329,Z3331⟩,⟨(R u117 Z1037 117),Z1777,(R Z2485 u128 128),Z3642⟩⟩⟩,⟨⟨⟨⟨Z141,Z3721,Z141,Z141⟩,(R u70 Z1100 70),Z1836,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z503,Z4030,Z503,Z503⟩,(R Z1346 u59 59),Z2011,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u70 Z676 70),(R (R Z4101 u63 63) u127 127),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1491,Z2233,(R u123 (R u121 Z3039 121) 123)⟩,⟨(R Z894 u66 66),(R u1 Z1644 1),Z2365,Z3390⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3783,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1150 71),Z1880,(R u123 Z2640 123)⟩,⟨⟨Z551,(R (R Z4047 u63 63) u127 127),Z551,Z551⟩,Z1385,(R u57 Z2072 57),(R u117 Z2788 117)⟩,⟨⟨(R u71 Z723 71),Z4119,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1518,Z2259,(R u64 Z3173 64)⟩,⟨Z931,Z1710,Z2389,Z3512⟩⟩,⟨⟨⟨Z424,Z3840,Z424,Z424⟩,Z1204,(R u6 Z1924 6),Z2667⟩,⟨⟨Z579,Z4064,Z579,Z579⟩,Z1412,(R Z2142 u58 58),Z2838⟩,⟨⟨Z778,(R (R Z4139 u63 63) u127 127),Z778,Z778⟩,Z1546,Z2299,(R u64 Z3282 64)⟩,⟨Z998,Z1746,Z2463,Z3578⟩⟩,⟨⟨⟨Z463,Z3878,Z463,Z463⟩,(R Z1293 u58 58),(R u7 Z1973 7),Z2689⟩,⟨⟨Z633,Z4082,Z633,Z633⟩,Z1451,(R Z2194 u59 59),(R Z2906 u128 128)⟩,⟨⟨Z856,Z4163,Z856,Z856⟩,(R u64 Z1591 64),Z2336,Z3339⟩,⟨(R u117 Z1045 117),(R Z1794 u67 67),(R u57 Z2496 57),Z3653⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3735,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u7 Z1116 7),Z1843,(R Z2593 u122 122)⟩,⟨⟨Z510,Z4034,Z510,Z510⟩,(R u123 Z1367 123),Z2042,Z2770⟩,⟨⟨Z686,Z4105,Z686,Z686⟩,Z1499,Z2237,Z3052⟩,⟨Z902,(R u65 Z1670 65),Z2369,Z3433⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3791,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1156 71),(R u117 Z1886 117),Z2649⟩,⟨⟨Z557,Z4051,Z557,Z557⟩,Z1389,(R u57 Z2080 57),Z2793⟩,⟨⟨(R u71 Z730 71),Z4123,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1523,Z2263,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R Z949 u67 67),Z1724,Z2409,Z3545⟩⟩,⟨⟨⟨Z433,Z3859,Z433,Z433⟩,(R u57 Z1220 57),(R u70 Z1940 70),Z2677⟩,⟨⟨(R Z601 u5 5),Z4068,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1416,(R (R Z2164 u105 105) u122 122),(R Z2857 u127 127)⟩,⟨⟨(R Z787 u72 72),Z4144,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1563,Z2311,Z3318⟩,⟨Z1002,Z1754,Z2470,Z3598⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4017,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1312,(R u7 Z1978 7),Z2693⟩,⟨⟨(R u6 Z647 6),Z4088,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1468,(R u123 Z2206 123),(R Z2910 u128 128)⟩,⟨⟨(R Z866 u2 2),(R (R Z4167 u63 63) u127 127),(R Z866 u2 2),(R Z866 u2 2)⟩,Z1619,Z2342,Z3353⟩,⟨(R u6 Z1063 6),(R Z1798 u67 67),Z2541,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3756,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1127 7),Z1849,(R Z2615 u59 59)⟩,⟨⟨(R Z526 u67 67),Z4038,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1376,Z2049,(R u117 Z2780 117)⟩,⟨⟨(R u7 Z701 7),Z4110,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1509,Z2243,(R u123 Z3088 123)⟩,⟨Z913,Z1693,Z2376,Z3446⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3823,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1181,(R u117 Z1895 117),Z2655⟩,⟨⟨Z567,Z4055,Z567,Z567⟩,Z1393,Z2119,Z2805⟩,⟨⟨Z751,Z4128,Z751,Z751⟩,Z1531,Z2267,(R (R Z3210 u122 122) u128 128)⟩,⟨Z972,Z1731,Z2415,Z3566⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3864,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1229 57),(R u70 Z1947 70),Z2681⟩,⟨⟨Z613,Z4073,Z613,Z613⟩,Z1420,(R (R Z2168 u105 105) u122 122),Z2886⟩,⟨⟨(R u65 Z821 65),Z4149,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1572,(R (R Z2325 u105 105) u125 125),Z3323⟩,⟨Z1031,(R Z1769 u3 3),Z2479,Z3620⟩⟩,⟨⟨⟨Z478,Z4021,Z478,Z478⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1994 71),Z2697⟩,⟨⟨Z656,Z4092,Z656,Z656⟩,(R (R Z1479 u89 89) u125 125),Z2225,(R u57 Z2925 57)⟩,⟨Z876,Z1627,Z2356,Z3376⟩,⟨(R u6 Z1077 6),Z1809,(R Z2562 u58 58),Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2440934 ok2440934)
