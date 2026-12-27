import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2195390 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3522871) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 129205167038635) (lf 12885737536) (lf 129205167038635) (lf 129205167038635)) (lf 58829979639883) (lf 136904835670185)) (node (node (lf 1319057) (lf 3285391) (lf 1319057) (lf 1319057)) (node (lf 8855301943827497287824) (lf 139653681234026) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 132505178595533) (lf 140203907735759)) (node (node (lf 10404368998033204142098) (lf 17046683653) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1548349) (lf 123709622395033) (lf 8658067565)) (node (node (lf 8265006124671624773776) (lf 17046839422) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 141300197728433) (lf 69825364418591) (lf 9482770504547611443392))) (node (node (node (lf 1122437) (lf 3178821) (lf 1122437) (lf 1122437)) (node (lf 15906218155) (lf 117661971955796) (lf 15906218155) (lf 15906218155)) (lf 1053962173398212802) (lf 130857723322570)) (node (node (lf 14295408787) (lf 3539321) (lf 14295408787) (lf 14295408787)) (lf 1396149973036613654) (lf 119311307415701) (lf 111225898279995991730552880)) (node (node (lf 6241361947) (lf 14630469639) (lf 6241361947) (lf 6241361947)) (lf 12953559197) (lf 122060556427418) (lf 1720445434923302974)) (node (node (lf 1368103) (lf 100066832859176) (lf 1368103) (lf 1368103)) (lf 1613893) (lf 9371950412022486253726) (lf 3227913))) (node (node (node (lf 79791760605864921497911300) (lf 3391829) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 91277957943850287122169894) (lf 136353804124246) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14832738501) (lf 110016824868412175078228012)) (node (node (lf 100615582834835) (lf 1187845) (lf 100615582834835) (lf 100615582834835)) (lf 11511308765289750265880) (lf 53332287348821) (lf 8892402629997261095088)) (node (node (lf 2214846487) (lf 17046757502) (lf 2214846487) (lf 2214846487)) (lf 69823216705591) (lf 123709890977949) (lf 70927023808609)) (node (node (lf 819750800968704134) (lf 105565330604086) (lf 819750800968704134) (lf 819750800968704134)) (lf 47833655337027) (lf 7047258149) (lf 3375385))) (node (node (node (lf 9961593105864873607174) (lf 3490145) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 62126769446957) (lf 138553498501216) (lf 62126769446957) (lf 62126769446957)) (lf 14966972619) (lf 69826572574827)) (node (node (lf 101715631349909) (lf 14228168788) (lf 101715631349909) (lf 101715631349909)) (lf 9150449853405433495704) (lf 66526963769369) (lf 139654621479094)) (node (node (lf 35736342749209) (lf 14630469649) (lf 35736342749209) (lf 35736342749209)) (lf 9371810785588751483038) (lf 9298167940976811278492) (lf 141304359002353)) (node (node (lf 8560118009301034123428) (lf 117660227125306) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 99135754527527676485877828) (lf 66527500755017) (lf 3457321)))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1204359) (lf 1204359)) (node (lf 837765199746654370) (lf 138551351017536) (lf 837765199746654370) (lf 837765199746654370)) (lf 120410416455883) (lf 136355079848104)) (node (node (lf 1543675923) (lf 3408241) (lf 1543675923) (lf 1543675923)) (node (lf 12617973924) (lf 138555109113976) (lf 12617973924) (lf 12617973924)) (lf 132505178579145) (lf 1080995317913600174)) (node (node (lf 120407060603027) (lf 10201653272) (lf 120407060603027) (lf 120407060603027)) (lf 11658900734477227884572) (lf 9150593986187843141784) (lf 141304224522429)) (node (node (lf 11208532131) (lf 105563317338136) (lf 11208532131) (lf 11208532131)) (lf 9445602264933595545760) (lf 123710025195679) (lf 3195139))) (node (node (node (lf 73735) (lf 3227975) (lf 73735) (lf 73735)) (node (lf 12684992677) (lf 14227914836) (lf 12684992677) (lf 12684992677)) (lf 6241755211) (lf 130857655943338)) (node (node (lf 14295474325) (lf 3391869) (lf 14295474325) (lf 14295474325)) (lf 855785096552431766) (lf 118761551593620) (lf 141303419363561)) (node (node (lf 10537361557) (lf 819207) (lf 10537361557) (lf 10537361557)) (lf 16980091053) (lf 1810525) (lf 17249067247)) (node (node (lf 56628003282983) (lf 116559507521576) (lf 56628003282983) (lf 56628003282983)) (lf 97926090784102505085681668) (lf 106390194929471084095537184) (lf 3260685))) (node (node (node (lf 7379454313395251101828) (lf 3473751) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040468655) (lf 14630551642) (lf 16040468655) (lf 16040468655)) (lf 1695823) (lf 132507057873069)) (node (node (lf 6715326495144419672198) (lf 10201636888) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16711622839) (lf 53332287348809) (lf 1024121)) (node (node (lf 86441664369572614550798358) (lf 11275477032) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691405495) (lf 139103053766861) (lf 70927023611969)) (node (node (lf 89464347826477860678582308) (lf 119858981978166) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 47834057990211) (lf 1612349146718330950) (lf 3162395))) (node (node (node (lf 1302663) (lf 3539301) (lf 1302663) (lf 1302663)) (node (lf 91882494649641645356941328) (lf 16107044964) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 16040845519) (lf 62129856897103)) (node (node (lf 6789122479188201341064) (lf 15033171973) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1414164371881812010) (lf 136903762043093) (lf 13872528070709319761976)) (node (node (lf 53328528777241) (lf 819217) (lf 53328528777241) (lf 53328528777241)) (lf 35738356162593) (lf 53332690034767) (lf 141304224751857)) (node (node (lf 8560118009301034107016) (lf 12483084346) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 110514274869385) (lf 62129454227529) (lf 3326251)))) (node (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (node (lf 3288703019) (lf 123158724870216) (lf 3288703019) (lf 3288703019)) (lf 120410416439491) (lf 61030076604459)) (node (node (lf 10403094675) (lf 3506545) (lf 10403094675) (lf 10403094675)) (lf 103366442385556) (lf 8855378520966094717072) (lf 70926084202605)) (node (node (lf 120409073901723) (lf 12482723847) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187741) (lf 52232909840411) (lf 140754468700348)) (node (node (lf 1351717) (lf 123155503644696) (lf 1351717) (lf 1351717)) (lf 1597507) (lf 122610245099679) (lf 3416479))) (node (node (node (lf 1122439) (lf 3490121) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 138552693194836) (lf 3288719403) (lf 3288719403)) (lf 7315628109) (lf 62129722712141)) (node (node (lf 47830433718291) (lf 3359103) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023607) (lf 1540282755513507910) (lf 141303419347153)) (node (node (lf 12684894365) (lf 15704342535) (lf 12684894365) (lf 12684894365)) (lf 35738356244535) (lf 53332555816989) (lf 17114587327)) (node (node (lf 56628540137507) (lf 11275108392) (lf 56628540137507) (lf 56628540137507)) (lf 117111747322053) (lf 141302345490653) (lf 3211535))) (node (node (node (lf 9887797121271134814212) (lf 3391835) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12819226791) (lf 136354072559706) (lf 12819226791) (lf 12819226791)) (lf 6375989323) (lf 139104396091565)) (node (node (lf 31338296188951) (lf 12214902838) (lf 31338296188951) (lf 31338296188951)) (lf 16711688377) (lf 48934106505241) (lf 1024085)) (node (node (lf 14966595743) (lf 12885426193) (lf 14966595743) (lf 14966595743)) (lf 140200686117047) (lf 123709890928797) (lf 70926889525345)) (node (node (lf 92919941079177) (lf 128655075131446) (lf 92919941079177) (lf 92919941079177)) (lf 98531217785703672605851654) (lf 1908841) (lf 3490079))) (node (node (node (lf 1695903) (lf 3506535) (lf 1695903) (lf 1695903)) (node (lf 132503030849705) (lf 15704342630) (lf 132503030849705) (lf 132503030849705)) (lf 62128917192783) (lf 69826438324303)) (node (node (lf 7969822190145161560200) (lf 835589) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105016045559979) (lf 136903762043081) (lf 16712016089)) (node (node (lf 106113677910169) (lf 15704662122) (lf 106113677910169) (lf 106113677910169)) (lf 96718788228421268288241696) (lf 69825498701911) (lf 141304224686273)) (node (node (lf 58827831894059) (lf 138550948364346) (lf 58827831894059) (lf 58827831894059)) (lf 8560262142083443769540) (lf 57731139051561) (lf 3211569)))) (node (node (node (node (lf 73733) (lf 3506497) (lf 73733) (lf 73733)) (node (lf 90673421238059478307651620) (lf 131954818023496) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 981897982156300482) (lf 1630363545428901930)) (node (node (lf 10182981046451145187332) (lf 3424633) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 1396149973103861798) (lf 1744981) (lf 62129454063665)) (node (node (lf 981886983952629915) (lf 14227767303) (lf 981886983952629915) (lf 981886983952629915)) (lf 16980091067) (lf 1558297154224209946) (lf 70927023595583)) (node (node (lf 11342749859) (lf 131951596797976) (lf 11342749859) (lf 11342749859)) (lf 13356277955) (lf 8265145767599913156766) (lf 3547567))) (node (node (node (lf 1122313) (lf 3342667) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 14362116182) (lf 3154468903) (lf 3154468903)) (lf 15906480331) (lf 59930565189677)) (node (node (lf 47830836371475) (lf 3473791) (lf 47830836371475) (lf 47830836371475)) (lf 35737953443865) (lf 1540282755446259734) (lf 132506789224625)) (node (node (lf 14832607389) (lf 16644104312) (lf 14832607389) (lf 14832607389)) (lf 35738356211743) (lf 105181121517887267174711324) (lf 70927023841393)) (node (node (lf 100616656707747) (lf 136350717116456) (lf 100616656707747) (lf 100616656707747)) (lf 954875284410613892) (lf 8302034753247350751392) (lf 3326223))) (node (node (node (lf 918828892453732484) (lf 3318163) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1450033) (lf 15033221216) (lf 1450033) (lf 1450033)) (lf 14027448523) (lf 1135037413930401964)) (node (node (lf 84628054252200188107210760) (lf 12885991488) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288604825) (lf 53332287332377) (lf 2039991)) (node (node (lf 12819095703) (lf 14227767313) (lf 12819095703) (lf 12819095703)) (lf 140200551866543) (lf 139103053717661) (lf 70926621089857)) (node (node (lf 128104984289445) (lf 139650191573046) (lf 128104984289445) (lf 128104984289445)) (lf 963883583378350214) (lf 57731273498665) (lf 3227943))) (node (node (node (lf 270353) (lf 3441003) (lf 270353) (lf 270353)) (node (lf 132504104607913) (lf 17046683750) (lf 132504104607913) (lf 132504104607913)) (lf 62128917192777) (lf 110620845065368920025317422)) (node (node (lf 50031738724379) (lf 16643981317) (lf 50031738724379) (lf 50031738724379)) (lf 104466222637226) (lf 136903762026697) (lf 141303956185273)) (node (node (lf 123705863938201) (lf 16644186232) (lf 123705863938201) (lf 123705863938201)) (lf 141300197744829) (lf 69825364451415) (lf 141303956119745)) (node (node (lf 102816082665643) (lf 117660629778496) (lf 102816082665643) (lf 102816082665643)) (lf 8560262142083443769480) (lf 66527500509225) (lf 3408183))))) (node (node (node (node (node (lf 1204357) (lf 3178809) (lf 1204357) (lf 1204357)) (node (lf 102816082649251) (lf 128655746220096) (lf 102816082649251) (lf 102816082649251)) (lf 58829979607107) (lf 136355549880520)) (node (node (lf 1450129) (lf 3309935) (lf 1450129) (lf 1450129)) (node (lf 12685090965) (lf 136355548954736) (lf 12685090965) (lf 12685090965)) (lf 123709085573321) (lf 140203773485231)) (node (node (lf 102815008792731) (lf 17046741118) (lf 102815008792731) (lf 102815008792731)) (lf 35738222026797) (lf 136904298930329) (lf 14020102025498287898684)) (node (node (lf 8265006124671624741008) (lf 92369177608216) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 141300197728417) (lf 123710025195735) (lf 9482761497348356702400))) (node (node (node (lf 1220741) (lf 3342661) (lf 1220741) (lf 1220741)) (node (lf 11879686309) (lf 119860995244116) (lf 11879686309) (lf 11879686309)) (lf 1679437) (lf 130857723322538)) (node (node (lf 10537345173) (lf 3187075) (lf 10537345173) (lf 10537345173)) (lf 12819308727) (lf 121510330671253) (lf 111225898279994892218925104)) (node (node (lf 6241394717) (lf 14630838362) (lf 6241394717) (lf 6241394717)) (lf 16980123837) (lf 999920078253801626) (lf 14093889002892771967038)) (node (node (lf 30239321546787) (lf 102265856147496) (lf 30239321546787) (lf 30239321546787)) (lf 55530236715075) (lf 1843297) (lf 3178765))) (node (node (node (lf 110512261243017) (lf 3359063) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702699) (lf 138552827412566) (lf 11879702699) (lf 11879702699)) (lf 15906480325) (lf 110016824881924623227781164)) (node (node (lf 118207768879251) (lf 1089553) (lf 118207768879251) (lf 118207768879251)) (lf 12953526455) (lf 48934106603593) (lf 9445818464107209818288)) (node (node (lf 4228128799) (lf 10200743953) (lf 4228128799) (lf 4228128799)) (lf 69823216705583) (lf 121510733455565) (lf 70927023808577)) (node (node (lf 819750800901554310) (lf 109963377180726) (lf 819750800901554310) (lf 819750800901554310)) (lf 47834058006599) (lf 7315693605) (lf 3424537))) (node (node (node (lf 1302673) (lf 3514795) (lf 1302673) (lf 1302673)) (node (lf 62126769446953) (lf 139653010145376) (lf 62126769446953) (lf 62126769446953)) (lf 16040714443) (lf 62129856929871)) (node (node (lf 101715094446217) (lf 14362001413) (lf 101715094446217) (lf 101715094446217)) (lf 1531963) (lf 66526426767385) (lf 2039929)) (node (node (lf 53328528793625) (lf 14630920282) (lf 53328528793625) (lf 53328528793625)) (lf 9371810785588483047582) (lf 9298167940976408625308) (lf 141304359002337)) (node (node (lf 8560081976655523119240) (lf 119859250413626) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 99135754527527676485877768) (lf 66527500754985) (lf 3522857)))) (node (node (node (node (lf 1335431) (lf 3277117) (lf 1335431) (lf 1335431)) (node (lf 1053937981860438178) (lf 139650862661696) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 120410282221763) (lf 1925227)) (node (node (lf 1812127763) (lf 3441009) (lf 1812127763) (lf 1812127763)) (node (lf 12617973908) (lf 139654620758136) (lf 12617973908) (lf 12617973908)) (lf 132506252353741) (lf 1144046262788145326)) (node (node (lf 120409073885339) (lf 11275395112) (lf 120409073885339) (lf 120409073885339)) (lf 11658900736126696652828) (lf 1794139) (lf 139104127525053)) (node (node (lf 11476967587) (lf 109961363914776) (lf 11476967587) (lf 11476967587)) (lf 9445602264933595480224) (lf 123710025162959) (lf 3219847))) (node (node (node (lf 188423) (lf 3375433) (lf 188423) (lf 188423)) (node (lf 15906218149) (lf 128657088397396) (lf 15906218149) (lf 15906218149)) (lf 6241787981) (lf 1941613)) (node (node (lf 7822122132367603810436) (lf 3416479) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1515577) (lf 120960574849172) (lf 132507192074449)) (node (node (lf 12684861595) (lf 1106020) (lf 12684861595) (lf 12684861595)) (lf 16980091037) (lf 53332555817045) (lf 17249067231)) (node (node (lf 56628540153895) (lf 117659019165736) (lf 56628540153895) (lf 56628540153895)) (lf 112713432342723) (lf 106390194929471084095471648) (lf 3293453))) (node (node (node (lf 237585) (lf 3490135) (lf 237585) (lf 237585)) (node (lf 11745452199) (lf 14630568026) (lf 11745452199) (lf 11745452199)) (lf 5436465227) (lf 139104127639757)) (node (node (lf 7896026205551489900678) (lf 11274616837) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106115288719529) (lf 66526963769431) (lf 991333)) (node (node (lf 10805829787) (lf 12214255633) (lf 10805829787) (lf 10805829787)) (lf 106115691405487) (lf 139103053766813) (lf 70926889590897)) (node (node (lf 89464347826474012186542088) (lf 123157516910646) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56630687883331) (lf 1612349146718330918) (lf 3195163))) (node (node (node (lf 1433735) (lf 3359079) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 16643981412) (lf 106114751783085) (lf 106114751783085)) (lf 8781650092566125297862) (lf 62129856897071)) (node (node (lf 7969714099905612644488) (lf 15033475168) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1414164371881811994) (lf 119311441764505) (lf 17249018089)) (node (node (lf 53330676293661) (lf 1187940) (lf 53330676293661) (lf 53330676293661)) (lf 35738222010417) (lf 69825498701915) (lf 141304224751841)) (node (node (lf 1400875) (lf 128655343566906) (lf 1400875) (lf 1400875)) (lf 128107132035269) (lf 62129454227497) (lf 3457325)))) (node (node (node (node (lf 1597603) (lf 3408193) (lf 1597603) (lf 1597603)) (node (lf 4094009387) (lf 13422592072) (lf 4094009387) (lf 4094009387)) (lf 129206509461699) (lf 1630363545496281162)) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 8855446076609906966672) (lf 62129856946225)) (node (node (lf 120409073868947) (lf 12483354682) (lf 120409073868947) (lf 120409073868947)) (lf 139101174472891) (lf 1558297154291458122) (lf 139104060407996)) (node (node (lf 55528357437477) (lf 10201366552) (lf 55528357437477) (lf 55528357437477)) (lf 5033730115) (lf 140202699612367) (lf 3449251))) (node (node (node (lf 1237127) (lf 3162443) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 139652204838996) (lf 3288719399) (lf 3288719399)) (lf 14027432139) (lf 62129722712109)) (node (node (lf 30238650343447) (lf 3383707) (lf 30238650343447) (lf 30238650343447)) (lf 31339772715033) (lf 1540282755513507862) (lf 141303419347121)) (node (node (lf 14832378013) (lf 16107044871) (lf 14832378013) (lf 14832378013)) (lf 35738356244527) (lf 53332555767885) (lf 140203773386943)) (node (node (lf 56628540203047) (lf 11275124776) (lf 56628540203047) (lf 56628540203047)) (lf 7822338331541218279556) (lf 141302345490649) (lf 3244303))) (node (node (node (lf 1417373) (lf 3440987) (lf 1417373) (lf 1417373)) (node (lf 16040452263) (lf 138553095848026) (lf 16040452263) (lf 16040452263)) (lf 7449731147) (lf 1135039063399416012)) (node (node (lf 48932092846103) (lf 12482723845) (lf 48932092846103) (lf 48932092846103)) (lf 12416524441) (lf 66526426882073) (lf 827477)) (node (node (lf 10671579287) (lf 12886089792) (lf 10671579287) (lf 10671579287)) (lf 105015911309487) (lf 139103322218701) (lf 70926889525313)) (node (node (lf 128104447402149) (lf 131953610063926) (lf 128104447402149) (lf 128104447402149)) (lf 113812943986883) (lf 62129454243941) (lf 3522847))) (node (node (node (lf 1695919) (lf 3539303) (lf 1695919) (lf 1695919)) (node (lf 106114751766697) (lf 16107044966) (lf 106114751766697) (lf 106114751766697)) (lf 53331750395977) (lf 69826438324271)) (node (node (lf 1269787) (lf 1089638) (lf 1269787) (lf 1269787)) (lf 105016045559963) (lf 123709622493385) (lf 16712016057)) (node (node (lf 123705863954585) (lf 16107044881) (lf 123705863954585) (lf 123705863954585)) (lf 96718788228421268288176160) (lf 53332690001951) (lf 141304224555201)) (node (node (lf 58827831861283) (lf 139650460008506) (lf 58827831861283) (lf 58827831861283)) (lf 7969930299079227113608) (lf 66528037642313) (lf 3244337)))) (node (node (node (node (lf 172037) (lf 3522881) (lf 172037) (lf 172037)) (node (lf 11879686315) (lf 136352864600136) (lf 11879686315) (lf 11879686315)) (lf 1053955576194228418) (lf 131407546245323)) (node (node (lf 10268876947) (lf 3449251) (lf 10268876947) (lf 10268876947)) (lf 1396149973103861782) (lf 12544200349672429617172) (lf 111225898279995991999184976)) (node (node (lf 981886983818403986) (lf 14228185172) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100906021037) (lf 122610379350219) (lf 69826438225983)) (node (node (lf 11611185315) (lf 136349643374616) (lf 11611185315) (lf 11611185315)) (lf 13624713411) (lf 9371954918371161194654) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 3178833) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228243495) (lf 14362132566) (lf 4228243495) (lf 4228243495)) (lf 14027432133) (lf 68727060930661)) (node (node (lf 47832446984211) (lf 3506559) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023593) (lf 14967054551) (lf 141303419117745)) (node (node (lf 8117414157133615939732) (lf 16912449543) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823350956087) (lf 123709890978005) (lf 70927023841377)) (node (node (lf 100617059377319) (lf 138549740404776) (lf 100617059377319) (lf 100617059377319)) (lf 954875284611965060) (lf 9445746397716005191840) (lf 3424531))) (node (node (node (lf 253969) (lf 3375457) (lf 253969) (lf 253969)) (node (lf 62125695688749) (lf 128657893703776) (lf 62125695688749) (lf 62125695688749)) (lf 14966989007) (lf 1135039063399170220)) (node (node (lf 84628054252200188107194376) (lf 13422362629) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136902151184553) (lf 66526426865689) (lf 2089175)) (node (node (lf 14966579351) (lf 14228267092) (lf 14966579351) (lf 14966579351)) (lf 140200551866527) (lf 9298167940976811344076) (lf 70926620958785)) (node (node (lf 101716705222793) (lf 105565599039546) (lf 101716705222793) (lf 101716705222793)) (lf 963883583311200390) (lf 66528037642343) (lf 3375401))) (node (node (node (lf 401425) (lf 3457387) (lf 401425) (lf 401425)) (node (lf 7084346957107568115856) (lf 131957099724906) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 101553310987325458780586000) (lf 110621361574202983892762670)) (node (node (lf 50031738740763) (lf 16644087928) (lf 50031738740763) (lf 50031738740763)) (lf 104466222637210) (lf 119311307448473) (lf 141303956054201)) (node (node (lf 123708011454617) (lf 16912449553) (lf 123708011454617) (lf 123708011454617)) (lf 141300197744825) (lf 52232909938719) (lf 141303419248833)) (node (node (lf 129204361732267) (lf 119859653066816) (lf 129204361732267) (lf 129204361732267)) (lf 8560262142083443753096) (lf 136905372803273) (lf 3424567))))) (node (node (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 129205167055019) (lf 131954281152576) (lf 129205167055019) (lf 129205167055019)) (lf 12175256455500821782594) (lf 136355549880488)) (node (node (lf 1712273) (lf 3342703) (lf 1712273) (lf 1712273)) (node (lf 12416491669) (lf 138554572243056) (lf 12416491669) (lf 12416491669)) (lf 132505178595529) (lf 1144046262788374734)) (node (node (lf 120407194837147) (lf 1105937) (lf 120407194837147) (lf 120407194837147)) (lf 35738222026781) (lf 136903761928345) (lf 141304224653533)) (node (node (lf 1335331) (lf 100065759117336) (lf 1335331) (lf 1335331)) (lf 7121298999747529801888) (lf 123710025195727) (lf 3162371))) (node (node (node (lf 1351813) (lf 3162439) (lf 1351813) (lf 1351813)) (node (lf 12685025453) (lf 123159530176596) (lf 12685025453) (lf 12685025453)) (lf 5436448843) (lf 1071986469458493610)) (node (node (lf 117108525703317) (lf 3219847) (lf 117108525703317) (lf 117108525703317)) (lf 105015642742935) (lf 120960776315076) (lf 141303419363565)) (node (node (lf 6241624093) (lf 15033171975) (lf 6241624093) (lf 6241624093)) (lf 139101174472877) (lf 120960977551514) (lf 14093889002892771967038)) (node (node (lf 56627600613411) (lf 105564391079976) (lf 56627600613411) (lf 56627600613411)) (lf 55530505183301) (lf 53332555800657) (lf 3195149))) (node (node (node (lf 6198790635083801870468) (lf 3408215) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879702695) (lf 139652339056726) (lf 11879702695) (lf 11879702695)) (lf 15906611405) (lf 139104396091627)) (node (node (lf 100615985504407) (lf 1187973) (lf 100615985504407) (lf 100615985504407)) (lf 12416639145) (lf 66526426882133) (lf 9445818464106941382832)) (node (node (lf 6375612447) (lf 10201735192) (lf 6375612447) (lf 6375612447)) (lf 69823216705567) (lf 139103053766869) (lf 70927023743073)) (node (node (lf 1384489) (lf 116560447045686) (lf 1384489) (lf 1384489)) (lf 56630151028807) (lf 13134568226422339960868) (lf 3490073))) (node (node (node (lf 1433745) (lf 3391845) (lf 1433745) (lf 1433745)) (node (lf 91880723694654925561987088) (lf 835684) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14966972615) (lf 62129856929839)) (node (node (lf 119309428007061) (lf 14362386518) (lf 119309428007061) (lf 119309428007061)) (lf 33539064422427) (lf 123709622509781) (lf 8121032793)) (node (node (lf 53330676293663) (lf 15033171985) (lf 53330676293663) (lf 53330676293663)) (lf 9371806279240076607646) (lf 1826911) (lf 141304359002305)) (node (node (lf 8560118005452542083208) (lf 123157785346106) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 99135754527527676485861384) (lf 57731273269289) (lf 3162411)))) (node (node (node (node (lf 1597575) (lf 3309885) (lf 1597575) (lf 1597575)) (node (lf 1053944578930204834) (lf 116561655005256) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 129206375243971) (lf 61030211084363)) (node (node (lf 1234000593027235859) (lf 3457393) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 12349374612) (lf 139654889193596) (lf 12349374612) (lf 12349374612)) (lf 132506252353737) (lf 1144045712696787118)) (node (node (lf 102815008776339) (lf 12214255623) (lf 102815008776339) (lf 102815008776339)) (lf 12953559227) (lf 52233044189259) (lf 140754468831452)) (node (node (lf 11476983971) (lf 116558433779736) (lf 11476983971) (lf 11476983971)) (lf 9445602264933327044768) (lf 122610245099727) (lf 3227907))) (node (node (node (lf 319495) (lf 3408201) (lf 319495) (lf 319495)) (node (lf 15906349229) (lf 131955623329876) (lf 15906349229) (lf 15906349229)) (lf 7315529805) (lf 62129722712165)) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (lf 35737953558569) (lf 990910679573102740) (lf 132507192074417)) (node (node (lf 14832345243) (lf 835591) (lf 14832345243) (lf 14832345243)) (lf 9298023808194401632412) (lf 53332555817037) (lf 141304358887615)) (node (node (lf 30239724199971) (lf 119858042454056) (lf 30239724199971) (lf 30239724199971)) (lf 117111478853827) (lf 106390194929471083827036192) (lf 3326221))) (node (node (node (lf 368657) (lf 3539287) (lf 368657) (lf 368657)) (node (lf 12819226795) (lf 128657491050586) (lf 12819226795) (lf 12819226795)) (lf 5436465223) (lf 139104127639725)) (node (node (lf 7896026205551422750854) (lf 11275378728) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953526441) (lf 53332287348761) (lf 991317)) (node (node (lf 10805829783) (lf 12215001142) (lf 10805829783) (lf 10805829783)) (lf 106115691405471) (lf 123709890928845) (lf 70926889590881)) (node (node (lf 89464347826477860678582280) (lf 12214632502) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 56630687948871) (lf 1612345848116068390) (lf 3244315))) (node (node (node (lf 1695879) (lf 3424615) (lf 1695879) (lf 1695879)) (node (lf 132503030849709) (lf 16912449636) (lf 132503030849709) (lf 132503030849709)) (lf 1712209) (lf 69826572574767)) (node (node (lf 7969822186296669536392) (lf 819205) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11584834534455803985946) (lf 123709622509769) (lf 17249018073)) (node (node (lf 53330676293657) (lf 835601) (lf 53330676293657) (lf 53330676293657)) (lf 35738221944865) (lf 53332690034719) (lf 141304224751809)) (node (node (lf 32438613270563) (lf 131953878499386) (lf 32438613270563) (lf 32438613270563)) (lf 128107668906181) (lf 66527500738633) (lf 3522863)))) (node (node (node (node (lf 873787397950718084) (lf 3440961) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4094042157) (lf 13422608456) (lf 4094042157) (lf 4094042157)) (lf 129207314800843) (lf 1630363545496281130)) (node (node (lf 84672462880915) (lf 3375481) (lf 84672462880915) (lf 84672462880915)) (lf 31339772698647) (lf 8855446076609906933904) (lf 62129856716849)) (node (node (lf 837756402579759250) (lf 12886007872) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685107373) (lf 1558297154291458074) (lf 1153060608667254972)) (node (node (lf 10773096719422698307588) (lf 10201382936) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 5033746499) (lf 140202699612319) (lf 3482023))) (node (node (node (lf 1368199) (lf 3195211) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 119861129461846) (lf 4228259887) (lf 4228259887)) (lf 13758980293) (lf 68726792478821)) (node (node (lf 47830836387863) (lf 3408255) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136297) (lf 1540279456911376406) (lf 141303419314385)) (node (node (lf 12684861589) (lf 16107233392) (lf 12684861589) (lf 12684861589)) (lf 35738356244511) (lf 68725987057749) (lf 2105473)) (node (node (lf 88858040197222780681601030) (lf 128654135607336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 918844288368394372) (lf 141302345441441) (lf 3260687))) (node (node (node (lf 1679517) (lf 3490139) (lf 1679517) (lf 1679517)) (node (lf 16040583343) (lf 139652607492186) (lf 16040583343) (lf 16040583343)) (lf 7449731143) (lf 1135039063399415980)) (node (node (lf 84628054252200188107210772) (lf 12483338298) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16711622825) (lf 53332287332425) (lf 2089209)) (node (node (lf 12819095707) (lf 13422362641) (lf 12819095707) (lf 12819095707)) (lf 105015911309471) (lf 139103322218653) (lf 70926889394241)) (node (node (lf 101716705222823) (lf 136351656640566) (lf 101716705222823) (lf 101716705222823)) (lf 118210990497987) (lf 66527500755045) (lf 3277089))) (node (node (node (lf 927837191354318982) (lf 3359083) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132503030833321) (lf 16643981414) (lf 132503030833321) (lf 132503030833321)) (lf 62127843418185) (lf 69826438291535)) (node (node (lf 32437673631771) (lf 16107044869) (lf 32437673631771) (lf 32437673631771)) (lf 103916399583387) (lf 136904298930389) (lf 16711884985)) (node (node (lf 123708011454623) (lf 16107315312) (lf 123708011454623) (lf 123708011454623)) (lf 96718788228421268019740704) (lf 69825498701903) (lf 141303956250849)) (node (node (lf 10994520702001000833058) (lf 109964048269376) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8560226109437932765320) (lf 66528037642281) (lf 3309873)))) (node (node (node (node (lf 303109) (lf 3547567) (lf 303109) (lf 303109)) (node (lf 11611234469) (lf 138551887888456) (lf 11611234469) (lf 11611234469)) (lf 1053962173398221003) (lf 130307900137643)) (node (node (lf 117108257235091) (lf 3473785) (lf 117108257235091) (lf 117108257235091)) (lf 1396146674501730326) (lf 121510599237829) (lf 111225898279995991999184944)) (node (node (lf 1286173) (lf 14362001415) (lf 1286173) (lf 1286173)) (lf 139100906021021) (lf 122610379350171) (lf 1720445434923434078)) (node (node (lf 11611218085) (lf 138548666662936) (lf 11611218085) (lf 11611218085)) (lf 13624729795) (lf 9371954918371161129118) (lf 3178761))) (node (node (node (lf 79790579942186610048679940) (lf 3211601) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449468967) (lf 128657222615126) (lf 7449468967) (lf 7449468967)) (lf 14832771277) (lf 62129722662989)) (node (node (lf 47832447049751) (lf 3539327) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023577) (lf 999917878962077846) (lf 9445818464107210014928)) (node (node (lf 1302559) (lf 16912539772) (lf 1302559) (lf 1302559)) (lf 69823350956079) (lf 123709890977997) (lf 70927023841345)) (node (node (lf 783718705347707014) (lf 139649252048936) (lf 783718705347707014) (lf 783718705347707014)) (lf 1630279) (lf 9445746397715736690848) (lf 3227925))) (node (node (node (lf 385041) (lf 3408225) (lf 385041) (lf 385041)) (node (lf 62126769446959) (lf 131956428636256) (lf 62126769446959) (lf 62126769446959)) (lf 16040730831) (lf 1957999)) (node (node (lf 88520954929301) (lf 13422862408) (lf 88520954929301) (lf 88520954929301)) (lf 136902151184537) (lf 66526963769417) (lf 2089143)) (node (node (lf 14966841503) (lf 14362001425) (lf 14966841503) (lf 14966841503)) (lf 9371810785588751548590) (lf 8265136760400524181660) (lf 70926084087873)) (node (node (lf 128105521225897) (lf 109963645616186) (lf 128105521225897) (lf 128105521225897)) (lf 1646665) (lf 62129454243913) (lf 3408169))) (node (node (node (lf 663569) (lf 3539307) (lf 663569) (lf 663569)) (node (lf 8855234388183685070992) (lf 136355146301546) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 101553901283135817486237712) (lf 132507192090831)) (node (node (lf 50031738707987) (lf 16912449541) (lf 50031738707987) (lf 50031738707987)) (lf 103366643761306) (lf 136903762026649) (lf 1153058409375531192)) (node (node (lf 7084274890716363292816) (lf 16912621692) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557171361) (lf 69825364451359) (lf 9482770506747171569856)) (node (node (lf 102815948431523) (lf 123158187999296) (lf 102815948431523) (lf 102815948431523)) (lf 1663051) (lf 136905372803241) (lf 3473719))))) (node (node (node (node (node (lf 1597573) (lf 3440955) (lf 1597573) (lf 1597573)) (node (lf 129205167022243) (lf 136352327729216) (lf 129205167022243) (lf 129205167022243)) (lf 12175328513094859710530) (lf 131957033337000)) (node (node (lf 1204243) (lf 3375473) (lf 1204243) (lf 1204243)) (node (lf 12684927125) (lf 139654083887216) (lf 12684927125) (lf 12684927125)) (lf 123709085556937) (lf 1144046262788374702)) (node (node (lf 102814874558611) (lf 1187975) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311931) (lf 8265118743802991411352) (lf 141304224653501)) (node (node (lf 2886000675) (lf 102264782405656) (lf 2886000675) (lf 2886000675)) (lf 9445602264933595545776) (lf 140202833862875) (lf 3187075))) (node (node (node (lf 1613957) (lf 3211591) (lf 1613957) (lf 1613957)) (node (lf 15906250925) (lf 14227898452) (lf 15906250925) (lf 15906250925)) (lf 5167996997) (lf 129758144315562)) (node (node (lf 14295441557) (lf 3375485) (lf 14295441557) (lf 14295441557)) (lf 12819292311) (lf 120960776315028) (lf 132507192107185)) (node (node (lf 10805813403) (lf 15033491552) (lf 10805813403) (lf 10805813403)) (lf 139101174472861) (lf 122060489179290) (lf 1720444884026638398)) (node (node (lf 30239724216359) (lf 109962437656616) (lf 30239724216359) (lf 30239724216359)) (lf 55531042054213) (lf 106390194929471084095537232) (lf 3244301))) (node (node (node (lf 7379382255801213173892) (lf 3424599) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819243183) (lf 123159932829786) (lf 12819243183) (lf 12819243183)) (lf 8707854109071898132676) (lf 132507057873101)) (node (node (lf 118208171548823) (lf 10200743941) (lf 118208171548823) (lf 118208171548823)) (lf 12416639129) (lf 48934106603545) (lf 9445818463007429755056)) (node (node (lf 4228112411) (lf 11274616849) (lf 4228112411) (lf 4228112411)) (lf 69823216672799) (lf 121510733455517) (lf 70927023743041)) (node (node (lf 57727112241161) (lf 117659958689846) (lf 57727112241161) (lf 57727112241161)) (lf 56630687899719) (lf 61029942616103) (lf 3522841))) (node (node (node (lf 1695889) (lf 3424613) (lf 1695889) (lf 1695889)) (node (lf 91882494582086001678942224) (lf 15704342628) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 16040714439) (lf 69826572574823)) (node (node (lf 101715631349897) (lf 14630821978) (lf 101715631349897) (lf 101715631349897)) (lf 11584834534455803985946) (lf 119311441764553) (lf 8120901689)) (node (node (lf 35736342732825) (lf 15033573472) (lf 35736342732825) (lf 35736342732825)) (lf 1581121) (lf 53332690034775) (lf 141304358772929)) (node (node (lf 8560118009301034123400) (lf 12483067962) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 128106595147973) (lf 66528037642341) (lf 3260715)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 117661166649416) (lf 1417261) (lf 1417261)) (lf 129207314784459) (lf 59930564976683)) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (lf 12617810068) (lf 8265082710607389065360) (lf 1974385)) (node (node (lf 120407194820755) (lf 12214919222) (lf 120407194820755) (lf 120407194820755)) (lf 106115557187757) (lf 51133398212635) (lf 140754468831420)) (node (node (lf 93469629776035) (lf 117657945423896) (lf 93469629776035) (lf 93469629776035)) (lf 9445602263833815416992) (lf 140202699612375) (lf 3350935))) (node (node (node (lf 581639) (lf 3457353) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 136353669906516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315497029) (lf 68727060930667)) (node (node (lf 30238247673875) (lf 3539325) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558553) (lf 1761367) (lf 141303419347177)) (node (node (lf 10805813397) (lf 1106022) (lf 10805813397) (lf 10805813397)) (lf 1564735) (lf 68725987057755) (lf 141304358756543)) (node (node (lf 56628003266595) (lf 123156577386536) (lf 56628003266595) (lf 56628003266595)) (lf 117111747289283) (lf 106390194929469984315408416) (lf 3162383))) (node (node (node (lf 630801) (lf 3359067) (lf 630801) (lf 630801)) (node (lf 16040452267) (lf 131956025983066) (lf 16040452267) (lf 16040452267)) (lf 5302214727) (lf 139104396091597)) (node (node (lf 1253401) (lf 12214255621) (lf 1253401) (lf 1253401)) (lf 12953526425) (lf 66526426882121) (lf 1024101)) (node (node (lf 12819112095) (lf 12482723857) (lf 12819112095) (lf 12819112095)) (lf 140200686117051) (lf 139103322218709) (lf 70926889590849)) (node (node (lf 89464347826477860678565896) (lf 12214648886) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 98530627489893313900199942) (lf 1612349146650951718) (lf 3277083))) (node (node (node (lf 1433759) (lf 3457383) (lf 1433759) (lf 1433759)) (node (lf 106114751783081) (lf 17046683748) (lf 106114751783081) (lf 106114751783081)) (lf 53331750412361) (lf 69826438324327)) (node (node (lf 7969822190145161576584) (lf 1089636) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1414164371814563866) (lf 136904298930391) (lf 17249018041)) (node (node (lf 87045020344130017658339344) (lf 1187942) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 96718788228421268288241712) (lf 53332690001999) (lf 141304224686305)) (node (node (lf 58827831877675) (lf 136351925076026) (lf 58827831877675) (lf 58827831877675)) (lf 128106595131529) (lf 66527500738601) (lf 3178801)))) (node (node (node (node (lf 1089541) (lf 3473729) (lf 1089541) (lf 1089541)) (node (lf 7315267629) (lf 128656283091016) (lf 7315267629) (lf 7315267629)) (lf 129207314768067) (lf 1630362445917274154)) (node (node (lf 1220629) (lf 3408249) (lf 1220629) (lf 1220629)) (lf 34638307581975) (lf 8855446076609772716176) (lf 62129722695729)) (node (node (lf 981871590655615122) (lf 13422878792) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685107357) (lf 12765570287955624935450) (lf 2089087)) (node (node (lf 95119098552483) (lf 128653061865496) (lf 95119098552483) (lf 95119098552483)) (lf 1450199766641705027) (lf 9371954918371161194702) (lf 3514795))) (node (node (node (lf 1630343) (lf 3293515) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 123159664394326) (lf 7449485359) (lf 7449485359)) (lf 14832738507) (lf 59930565189709)) (node (node (lf 47832447000599) (lf 3441023) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136281) (lf 12617996333166656798742) (lf 141303419314353)) (node (node (lf 14832345237) (lf 16643981319) (lf 14832345237) (lf 14832345237)) (lf 69823350956091) (lf 53332555767837) (lf 70927023841401)) (node (node (lf 96218610196643) (lf 131952670539816) (lf 96218610196643) (lf 96218610196643)) (lf 954873085387358340) (lf 9445746397716005191888) (lf 3293455))) (node (node (node (lf 1679533) (lf 3342685) (lf 1679533) (lf 1679533)) (node (lf 8781505959783715651750) (lf 15033204832) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7449862223) (lf 1080994218401956012)) (node (node (lf 84628054252196339615170568) (lf 12885426181) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 16711622809) (lf 66526963769429) (lf 2040023)) (node (node (lf 14966579355) (lf 13422960712) (lf 14966579355) (lf 14966579355)) (lf 140200551866551) (lf 139103053717709) (lf 70926621089889)) (node (node (lf 128104984289447) (lf 138550679928886) (lf 128104984289447) (lf 128104984289447)) (lf 118211393167559) (lf 57731273498697) (lf 3227941))) (node (node (node (lf 139273) (lf 3391851) (lf 139273) (lf 139273)) (node (lf 132504104607917) (lf 16912449638) (lf 132504104607917) (lf 132504104607917)) (lf 62128917192781) (lf 69826438291503)) (node (node (lf 50029859676187) (lf 16107217008) (lf 50029859676187) (lf 50029859676187)) (lf 105015911211163) (lf 123709622493337) (lf 141303956185305)) (node (node (lf 106113677893785) (lf 16643981329) (lf 106113677893785) (lf 106113677893785)) (lf 96718788228420168508112928) (lf 69825498701855) (lf 141303956250817)) (node (node (lf 10994736874783114616866) (lf 116561118134336) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8560262138234951729288) (lf 62129453998121) (lf 3359031)))) (node (node (node (node (lf 565253) (lf 3424579) (lf 565253) (lf 565253)) (node (lf 12684992683) (lf 139651399532616) (lf 12684992683) (lf 12684992683)) (lf 1053962173263995074) (lf 131407411765419)) (node (node (lf 10537312403) (lf 3506553) (lf 10537312403) (lf 10537312403)) (lf 11437260579666835849238) (lf 121510599237781) (lf 111225898279995991998988336)) (node (node (lf 4093878299) (lf 14362402902) (lf 4093878299) (lf 4093878299)) (lf 12953559213) (lf 122060556427466) (lf 1720445434923434046)) (node (node (lf 774711505958748292) (lf 139648178307096) (lf 774711505958748292) (lf 774711505958748292)) (lf 111063963566275) (lf 9371954918370892693662) (lf 3211529))) (node (node (node (lf 79791760533807327459983364) (lf 3375445) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449600047) (lf 131955757547606) (lf 7449600047) (lf 7449600047)) (lf 15906513101) (lf 62129722662957)) (node (node (lf 84022336846697872777953286) (lf 1105925) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524279021593) (lf 1777753) (lf 9445818464107210014896)) (node (node (lf 2214846491) (lf 17046683655) (lf 2214846491) (lf 2214846491)) (lf 69823350956063) (lf 139103322218715) (lf 70927023808625)) (node (node (lf 819747502366670982) (lf 102266795671606) (lf 819747502366670982) (lf 819747502366670982)) (lf 43435608825923) (lf 9445746396616225063072) (lf 3162391))) (node (node (node (lf 647185) (lf 3440993) (lf 647185) (lf 647185)) (node (lf 35737416605737) (lf 136354475212896) (lf 35737416605737) (lf 35737416605737)) (lf 13893198023) (lf 62129856929895)) (node (node (lf 88520954912905) (lf 14227767301) (lf 88520954912905) (lf 88520954912905)) (lf 136901614182553) (lf 53332287234073) (lf 1761463)) (node (node (lf 1318945) (lf 14362484822) (lf 1318945) (lf 1318945)) (lf 9371810785588751548574) (lf 9298167940976811344028) (lf 141304359002361)) (node (node (lf 6789194545579406164104) (lf 116560715481146) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 48933703852103) (lf 62129454243881) (lf 3424553))) (node (node (node (lf 1187977) (lf 3342701) (lf 1187977) (lf 1187977)) (node (lf 8855301943827497320592) (lf 138554169589866) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 114912858317001) (lf 132507192090799)) (node (node (lf 10404224882845128286226) (lf 16912523388) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104466155389082) (lf 136904298930377) (lf 2072701)) (node (node (lf 8264866511433774596240) (lf 17046683665) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557105825) (lf 69825364418639) (lf 9482770506746634698944)) (node (node (lf 129204227498147) (lf 12885721152) (lf 129204227498147) (lf 129204227498147)) (lf 58829979623499) (lf 132506789159081) (lf 3506487))))))
set_option maxRecDepth 524288 in
private def p2195390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4c45b871c975b1a2c3104bab82da16a25d4c1ab0b952e7623c85a697232e445ce8ba78dae25e25d2c74706762ce43ee4ba3916e1fee44d87fa974322dc5cfc89b10d92e76366895a97370d043934b978cce25ba5c8c95b00ce018c5cb895b0daa2e425ccc84b10c61ffa59fc6cb12d5226659f8898972f167c2d0853f0da225f25cac79111292e4e05b84b297231b344bc4b8f84c61a725c6c6610e3920b63a4882c9717151428f4b898a7e1c425c3c7350e392e163b48b70962b0cdc58a4b838ec21c325b5c4f516d5206e45e83710f331e6440d4b81878e2dfe33785c896fb15c438e4b7b8d9e25f25bcc4790d352dde3ae84790d452dd633785ca96e70afc3744b718d9625e25b7c0b716db0cc414d4ac195820a6a5b5c6d312b51fde3fb88b30f812da60b587a58f4a01825b3c0b705392d961e38479157b1a6c443888391662af23d1c16506720dd23c3c7a300a11e163c387848cf3018433c87b710b2220a5b1c1ef03e6145428980f901fa100c1ff8ac48e471d1c19b87229067228c4194b61873610d41dc4b1b8ee22d54588864f16352d56388870f0ab22d42588c32716212cf63478a94876711041d945f788820ee22f8c5f10bee269c2f58a128bef17dc2f489b08be317c45344b19960a19443278acf00b22c3e1938710960b1c343878325159d17c650c85f1136d2bd657a8a150be226ca57ac5d70bb2269a567c54b159d23f616c817b01dd23d6191828a91d304cc2228b3c91c7094c0f348db836e0792417c88f105d23061a08b468a6b0cec38f449b8e221c3c14581371575072e47c8831118e072c15588fd11821b5448088f10dae238c00f801b097e13f4282850311be236c47488f5078e15c446b84b10a6a2114587849a8f371e6c42184b091fb072c47c86ed055620c446088c68397072c47c482d8ae21f7619d8720839720c44638b190fba20b457a85050a06072c46d88e911ae23d636c86d5119e23c4480833b078e1d24423c571168e210658084b0907f226c423482d85ae12fc46047dd963220c446387350fba20fc27e85050a06237c46d88e90da223f43b4875f0eda23d4480882d11ad20fe4208831107e231a57ac2d711832304420cb6111bd1f7641888c7097e1f7446f883f85ae23023eec4c116a9072e41888c705ae20fc27e85050a06237c46d88e903961f7241fc6fd0daa13f4282850311e2240446f88db11d20f1c3ee8571107e12c23c8c8b31085072e420879103962c12460c8c1002e029c57a828b16b308a4146482d91e22d644164b618da623b25afc65106521c3a595c32b06522caa5aec3c70b912d6e251828e96070b345814b2b8c9e01623dcc30d05111e3e030878f0f712c9623c85ac961b21ac459882a9197159c28a482d803e006423c85dd0cce2c341f247dd803e006c5ad41cb905a1f7400f801d0032174459581cb07ca232c23c8b2496b7126c29ac5290a6a2c8c47e4b5986762c125abc6750e392d56474876b0da223f25a9c5650e411f8e3cc87e28b9f199c2e747df91361f7a5a8c64f16792d3e33385c8969b0f1c2e64b0d961a1c7a5a5c6670ba6172a5a4c3c709612d1e2b88720968b1c745a1cb0710b52d061288074967f1e4c42f4b2b803e00642e88b2b07ca11e447a48659156219259ec65100b11f1643187c4967719bc2e74b39916e1e4c3fd8298966f153459ac3b109492cce3fb8b3191662042597c79311311f2645187c8965b226444d8814965717f447881ab1195115e39084570e3d2ca619d82988f9722943e54b2786260bea592c5fd11e92c8e1918710964312c422a871c963f1e6c45887208fc30c6417d47958f2a1f8258ec3af09492c6e2ab870c915322ac4544b198dae238a58bc741162b15ac3904b0384f20e3a418c83116052c4e29d852096230c9402c4b0391c62c0c36b88f8961f22ac4204b0d960e20aa585c73f0cce1ba438f8b09912a2c1e45988b08fb3224c3ec4b058db2233a418c0b716091e5e3cb8830960b233c36c88f916071b2c4764b01908e226c45b4829912620a257fc66f0e3d2bf63b7870c95f70c8c1c74af98eca2bde191870e8fcf1f3c44087e695eb129c254828b02722bce220805895e302842534aef863e0162570c43715c12bb611881f495d720cc451882095d3081c3144ae78c5a185243ac8b310e92b9621c822100b12b8e21c85248fb7072443588b30fb52b8621c870c95bf02f405d8aae95bb1ff456dc88f10dd2b6617d815d0a412b5e089852095ab0ef42354ad3816e0a6a568c1ab053120fe421879b107d2b3e2a48058959b0c7455d4acb8c4618a4116843900b11ec6128818e8f4b1ec43c5c0510f161e92564c65f0b951e163c28000958f105c3134ac5800201443c288a30f452b0e14c8ac1912a2afe45987f6957b21ac2e44abb8c9a192c02c4ab9882a2ade2c9851e956b0c3417d4ab386821c7a558c411073d2abe0d881b30f1300040308789114a1ec2556c7b100c12aae1cd8620955302842544aa783320a32552c0a709512a8e36589fe95430ac454fc6cb13992a764e08a9b8576268254cca99146e13745074a998996133c5084a9785560a2254aca9314d629d42e98a8295272a4c53285db14d12a4e2ea85e714e5135e51c84cb14ad131654984c51442132c51244c589ae131451b4a93945e29042608a5e95231b2c547c6cd144d) (ReplayFast.packedGroup 6 0x2c2a452c73b16f9228e2e98b4e802b23dc00a489b91ca2292449c8e11145223e46c889a91032344449486391fe223a42cc8eb1101215647d886290a3240c42c484f91ba2152425c8c910a120de479884e906b23bc425481f919a20da40ec8d51069203e473881e90130d245934077918a2072018c8c3101d00860108030802f005c404407584862ff2024c021009101160108044808f0084023403f80ee00fa01ec0770079010603b8040807f00a401f403d805200f2020c0290081003600680748017002c03a4009801201d200ac9350029229648f80149147246c00a489b922a0052449c90f0029223e49e80149103249c00a48639272005242cc9410029215648b801490a3242400a484f925e0052425c92b002920de4858014906b244c00a481f9246005240ec9070029203e482801480d701ac00a406980d2005201bc037002900d601a8014806300c400a4809917e0052036c06d002900ce019801480a3203c02847e9901e1fa2030c85900c1201642c88368f5322043d4478d91021e32000c89300011f5e44987d68f7b224c3de47a191261e823f6c8a510691f9645187e48f7f228c3df439791360e5a046c89b01191fae45588508fa722ac40247d19166213a120c81d0481052640e81488f8f207440447bb903a1f1a3d6c8630f591ede43188548f6b218c4254219911e08621cbc81f072d09063f6824084331fac10c41498fa605223d6c7d1029102363dd808c80c31edc03047a98f6a0182028c7ad00a11e9e3d380508f1b1ea402840018f1a000256fc02b15bd2abe0168aae91d302044744b198ee22c6261bc2df186d30ae16f8c2a84cf01ec133426980f609a20b7c07902dd099603d8264832b00740ca40bf805602fa0dac02d03690f3e01783ce87a300bc1e843a9803e0ea223dc07d08f500fe00c803e807b006401e40998036026223ec07d08f9010600c8040987b0b443dc4bfd810630f21d9c08517f9009e01383b28bef009c2fb4495810a12521edc03707b50f6601b83d8876f009c1db40498062012224bc085092d123e042848e892702142494491810a1242055c023015509f6041827c84f7020c13d428181060a020bec08102f9060e0408182808b00c402240478062011a576c21115d905fe040817e819300cc06440cb8066032a0e0c0350381033601980cc84ff020c13f4181810206020dfc035037d070e01a81c2837b00d40de43b9804e0ee21dac02707690eee01383ba833f00940cf4c1d810230725f5c43517d52d860138b60987f06640ce820a987b086c13f4c238a0a26324adc04301dd126e60c895b11c20b6c24d82790eee30f224dcc3f18460b6c4ad88e10626126c38787110f723034222819d00b1316e458871e987b30f4518831311d20e3a62cc46908b61b1262bc6bf08ba1b1a43dc88f10f53156583871c98a7010c0784c518c3a149243bc8ab10ed313e51385d3145131360938388989707e412b4c4982ae0bea474c70f11d21c42623c6470c920162622c20105f11ebe3d7806098870884105423d847e08f414c47ab80a221643d54c418af212c261fca31187b1b3c5134c3b8e7211e45de8b7c9873081417c4c378c0230d628286fc986718b45154c239846289a618c46d077a0fe2617c18d05f130b6458869c9857010c28280ee985302dc4c64c2796022e4a612c21d05f1308e36586cf145e1db451841b18362172a610c66f0e39307e186838898370ef460d4c1d8296049c0bf4c19983228ba60dc46d07e52eee34d886b977621aa436c8b70cce174c4364c198d96289a32ac2ff05f204ac56546538ca6015c32a48259146209260bc667145121b644d886d0b9530562f58b8e98270d041754c1195661c7c607c3371381303602a80530cad2f162a287111663148428f822d02562b8402c435f816e2f14603435d86be01bc1ae4843855e05b45c983711662210a605c5810e4130265de8ab2980f02dc26884b4980b21b444d88b70e3d300e2ac855700b130062a9855500b115be2b785ad089a12c25ffc15d06c12ff621f848e97f70ab45fcc33105312d0601a8b4097ef008c01384a897eb13a42534bf386321c425f8c93900e92fbe36a86db14812fb609585248f5f228c3d74beb8736106a5f4c023026a2d42595c8ef16552f9e011802709552f9613186a290cf226c43347c391361f0a437c86f11712bee3b68afa900320744004be395b621224b8c0850106197433786c30c8a25c25f0cb630c292f7e2e98b4f17421c825cec4c917392f765bd896a97b7138c3744b95972a1ba25ecc66117af2ef45c64bd591721a84446c88f11192f4e2ee84c917a30f1c23c83e0979f1bac3874bcd9766019c2584bcb866e1c7a4c0c6d513012f2633383c710821c725e3c0b7055e2e4c19d8bc597320a6a57dc08301020b4457d4bc385362b7c14c47b38f6601825e0c3c7177f12c4424886f911e21bc2e44bb9968616a25dbc16d0eb616a444cc8990dd121864318860974f0eb43014b9182da2e4c2d480678f22216a031c06312fa2ee436a8bb680c72e9c5c8806700c615142a78598976f2e9c5c8806700c6167c29d85a0974f2edc5d34bbd8d3622c64588bbb9166221a5dbc6db176e1b244be4bb98d9225e25dbcb9100ce018c2a2854f0b392ed632f85c897671d5c23c84dd0b4d2ec605382e0975f199c38e479390da)) (q (ReplayFast.packedGroup 6 0x5222bdc57b096523be0d081e491c315e425947f38af21c823ecc567096512d628f814588d21882011c143028a1c82003cbe309690016162828c800723bc00380050006008c69340258fb21fca011c8e10046009437a828c97ef0c6414748e197ee345c4704d4386b20be26a0c4eb0951332e665803c9a7f09541b14d3d840a0d6417f4b2d965a0dc269dc6610e3d05360a680cc9a731ddc2fd86fc868f19c43d740b3868e02cc14d4d378a8a12aa69ac56b0e4234ce28a832f01e60bea405c78d101534c61c984049a5f200414e4d2d817a12ca695c5671a2534a63b987109a4f1b2c42a4d258d9a2152670c2630391035e67080d69a470f1c5da4d2181e203b40a681809a3f19143104d1d82be16a268dc4610a4934660a881809a2f1b4c4774d158e9215c44834d138eba2e72688c4e5094d343e16b8d0d814e0a2a685c4b51a132f8c2e64b0d878e179401d85cd161a0f8a1b4c1ab016e0f1c2f2803b180e212442687950f7620040e680d906d20a7a683c5fb07f53416194832b00b12bce387870d06520cac5794d0386360c74601805908861c32680cbc50a8a1c44386831b063a110c02c4cff8216149267ec48d07f133ee1cc83da99f30bec10f82fe99eb0c1c43a41f58472061c0fa4c4385f60bf41268c428673098c2fa86a084770a6c11d83390f5d0df62a7870d0e2208b467a8059087e16dc2df837d19ef05440be4cf5826a33621d4c427075133ce4b3800b00122162064c153019108ee14d823b05392bbe5858aee99e30ec46624cef801600340194ced89c613445204ceb8af228e2674c48b0b7d339e13b86c299cb1dbc3884ce38bce26c2670c7bb1099337e29d84a699bb2e7c5ae4cdb8e3a2e343338a70864b31742aa832499af01f403d86a0810319b438f406399ae020404280630b7d33662a784a6864b317464383251801335e04080850b7932b615c8cac97ab2f5438f4cd5857205b41ba4cd38c7e1a72668c1a50b95333e1cd8ccd886a0ed2653c337194d332e3d087a6999332fc1f0442f88ee10bc34d4cc7878212c2662c4e70949330e27584a6998315142534b57886a1492437c675078a21bc5ab4b2780fa2c9a65fc791105532f636c89ce997713f44ca4c7991e231e265cc7d110b532de19b87208f531ea428f4cb18a6232c265ac4750c621a6a659c1ab14b132c607c85148fab145421485188f53055c292416f82de1ea43ea442b8b5a10ac2d44caf807a0f8a1a2c34506862ab2656c337195132ae219848e99530c1c653c16d06e1329609980f09947002c40f4ca180162152044c0890965327e13b838c8433086453e446f88de16b200dc01b003220c406b4b21811612ca2bfc57f164132762bf884116ad0c9e2a2870d0e220c9c5984c9b8ae212ca64cca59192f19bc52d4c9594ba198452d4c8b99162aec5824c9394160cc44ec4c91965e201a3f3ca050cce28020fbc1010fce07da647ca690cc2299a646ca030cc22812645c54b161d32260ff8622990b0034004803490af19bc53b463d8c7a11dc34d4327864e2c4457084430a4a3214255453980a2215c29c4b318e222cc43864c8795761c3a5f6c46117d52f9e64082ea978b1514388870d045a2f9c5e28bed026a01645708525190b02444844bed845a15145f384a7095613e422183b500b20e6c5f64c838cc22aca640c7c7117931fe52c866714b931f623c84df0b4d2f66316847917b131ee2ec8a7498f325b449687a498ef178c5324c758bf2284a639c1a9034a1e22239c52d08e6169a638c1ab16e931be53d8479142d31b643085a698d731ac51284c3142131ae26084c9141931a6580871c98cf1e6445e4c6585ba1bf2631c34105353186533866f14c9097e1a283430f4908663378a748327064c181825f03de0862562c0fd1589317e03e80790b592f8662e85590aae2aec588870e92c7295c51c8567149122ae4b1800d0012002c407487584c622aa3e5c7d110ea2f8207fc7cb01fd086631c821898bb1c3438883271575291e0b7878d0fa91f2e3e58aac946b317451a8a470af228da51ac56b0ae228d262eca63148a159c52a4c0f88b611941fc4bfd934a17ac5024b4f840e1952593c47708e21e92585c0a906420a2a4a0c0b7096d24f649e89a1057e261249ec2b7056a260a49cc9d10c6a273249ac15102fd094e1278253031d24be6238620925701cc230862911660822493c5ef176d248e2328461073d247e22d8494923705b42d54907922a241a48bc3370682270248ac721120a303a489ca810c6a29ba487c90513a62e344e8490b8cbe184a484c1570229241e4ed87dd137d18be3178a7b0c6a29a2482c3410e41240e23c803b07c523fe037868a91f711a4345859b80de167a2cbc59b00e2165a47bc06d00d2167a479c8f311ee1374271899091ef2844270898a91e7297c4cd84df143523961d683f291b3239446c48eb8bd617d4535404980fe012231dc63b13420abc4c1463b85720ab44c2462f8c5e18ec53348e794ae13844c948e591ca28dc2698990919b018c2a188cc91cb132c270898e91bb0e6c1d788d09193003c46448d994be2904266899a91ab015408a48d18c4222cc32d48cd8a36151c459805891930284462c28d051608a40cf48c3882e103c28d83b5094922fe20b839e91671884110862891570cc415681ab05322ccc1b745db8bb6) (ReplayFast.packedGroup 6 0x114c33c4dc18982159c2d34dbf812604526dec2af066232a26ddc5d70ba62862677c063001233ba6dcc5c90bb2174c4db4db7834209640f04db588b210cc2494cc996c2149c28f812d0882158a1d3c4c10ba60f1c1d3847919922d226d9c0630016003400488629b630f6c6d7c3f707f210ec1dc4d15808607a2642c04303cd2ede0318c8486d313441b44b9786ce3452493c2bb124d1a4e1578da289c313845db46878e8a2e5a342c063025201622afc68500e61a1a2adc55b00aa157a348c6910d25210e266884286d30ab41b4492789c2249a639c02d18e536b632f8d96961b13445864cad8e9232b2653c749194d32a63aa8ca882df01e40b74bb7857a2eda19cc759067124ae234892a9a47177469143a989ca33621c9c393075121660c588588193024c064483780c6002c004800d106d223e031800b001200344474b4180c62d02642c00b1909326e189871096d305945b44c5b9686353a5cbc57117192e162648b4896f715c425b8b01168d2dc6008811495f7029c169828c92d70b34144406380c625aa4c0c77718c925f626587d892f3062c0cf480b86321c4a184c80b061125d627d84a692e3029c255496f814e0a3a4a9c2d309f6029c62940638d9625e403189808cf71d94591461b8c3619ea031cb7100c6254c3678afb12f9259e5d08724886310c421685ae88df15d4237479f8f3e00fa4abc56b0e39018e03186cb0db225e24a6c4c1193525260c4819e80c72534031894912ae25bc4afc2ad0bb206ac2e5887310022ca24abc96f16f6199c4ba8b8512e1020e3308c5b182901fe3a4856b0fb9018e0318b7080cb1914386406380c625d42fe808300fe019416a808583d2079c0cc81c280c7253419d806312ce1d24042808300fe2e5c36589790dae257c4b785710ba61c9445b8b9f16ba228c5a58957077a068430083f90dea079a58fc16d163e216c2d64bdd8ae213345698b991281018e0318bdc99bb337445b4dab957e2b4a6d4c5791691369e007811495e70974579479b878e1e6c4154da58db20d8a2c0c0b50b0212ca2bfc791160e15fa59fc6611795018e031876b167d368e19d8ad296d7105c28f406380c62cfe59f897880c7018c5b5896a9b431d8c38846938c561a4c389830106dd367e08982fc9b3b20f423e4d9b95b622e44524bb982da2ee26ccc1130a49365e2ee8d789b2b03c4077808f0199364e19787209b23029c2534d8f87f233ec1fd4d8d87b60e743104d8b8692362c0948ab49b170b0c1454d8986320be26c3c62d0c25361639f871c999b2aac6664d83937e27cc63889ea804f04dc0138d81802202aa6bfc2070c4d1ec61468289026a1ec26bec289110b0c5418b80588f6308b402c461b8f1e221211ac61b04561ec432a4081846a020217fc2fb05fe04e410f80589af70b5416b80448f6f1edc45d4d7989a22f02274c4e9094935de222813900b1051e6ba855518022d4418d870e81ff14642898147024203fa6bac7110e1a0c745a84d7395760cac3884d718c620ffc3094237929a002c004800d1101008e38f8457004608dc5564d6f803e28243a18a8c803f1cdc3a78a0a803b007c00e85c49a3702840548116928b346c290484b928a002c0068009109514ce23b85331a9d14de0b585370b5135b65688a3a95e709843d2400380062bca680c0031a01340e0018d0295df000c5774d0580063412677c00319dd321e0018c8697c3000c5f0437d80060df2598c0031661322e0018c8a960b000c5824c8580063212193c003064d31760018c5c969f000c5a7406b800601aa47bc00311ed24be001892e919b000c4664069800601a2019c003006501b6001806c806f000c01b48e9800623a2601c003180530060018c008cab000c32a4c478006311a5aac00316a92d460018b509637000c58d4b1180062c4258cc00316312b3e0018ace95cb000c572405980060162565c00315952aee0018aba959b000c5664d6b88860ed26b4c5790e39359e27d80ea9acb10d420c4d63844a09fa6b0c12b0229355e2a78afc80ef01dc3b6881c90b30874104407780ee355c1918b230e1e00d41138855888a195a03bc3230e22000c191885900ee21546438d570e1e111432b822b05113496692889290b30b4440e485580060c8c03b80531ac20e3c168885510b22c8a6b0c32302661c426abc3230ee2355c328870e9abf1b4c41a4d578ee20c8c38880031aae0b4442a807710b1356e099817e9ab304b408b4859980621626abc0770ee20c8c38780031aae2d4242cc6cd112500d601a881d9aa6215201ac00300ee2aec1958835006a1d7c38885591ab5205e145828f05aa067a01ac003006a1b64440807715760cac32280150c961934315806900d600844288d5906c6223c13f87470676205c1458289026e04a40cf87110fc2079c3b5881d0ba2180442c8837109e199c23c8c08902f000c1958015106a00dc010806d05ae0b54425881f033e098c2f5828f015204dc1dc87110ed61bec42c849307e633544278817111a2dda6aec57109822f1a6adc6d3112535661958d5310aa0b443b68d578e22355609b828a9aa71b2c41a432580060c926a8c2c5033d353e2b885a69a9b1d8c3864d4b890e111a192c7730649352616582a881ab02dc06a4d4789fe34e26a2c5fd0df9349e2bc8b8c9a2f159c258457b816a15ea0a4c0fb066a))) (q (q (ReplayFast.packedGroup 6 0x2a2c755c6cb14dd3a9e03987131d4e0d243704ea784f61df43614e9594ea1b3451441d783ae379c4a282f302160bdc753860107623a5402c4ea983561e4a753c6071d4b0b5470f4e91943a3a445424ea385aa0a22750c6cf14dd3a7e3678a689d2b066c74a4e9d8cc2184a74dca8d148615c45304e7d9cfa28e274cca590ae228ea74bca87147e15c452e4e9580e608bc61e82809ceb39d45224e9394f2280452c8a3b136629c44ca868718ce3352748ca8d148629fc5308a771ba6348a747c66f177d3a3653983c7143139d650f8a87150229e46d6899e9bcf39d44058de69d17299c3c98a649d1314941798e878e2639da3a8c751150e1cec52e47518e721d445314e85950e1cf450241dd948215c452f41d783ae2514179810b05ee180c1d880590c0a065c11781dd1af939fe26b8a6a83af075c73f85850f063a0e389870d06261e02740c6cf14ad39fe5b0851e9cfb15c452b47839cea1e0a73dc289051e0b4c0554e79948211663658a3883af164c22c86d503ad39de73a8de79bce29b273ac6cf0da2289a739ce731cea26342668a249ceb130426389909ce728dc51084d9131d383e5348ded8da628b222cc4590812383a22cc52305e61c4a0ebc1d705e625120ebc59308b2181430183eb03ae0fb42db8cc883af25141d882f7021601640cb822f03ae063a6e6cded150a2a243ab8a608f0739c454444598b26147c1a787830b2601c4009840908b22d841da84f319be16e40538dcc9ce31b2c5364e6f94d639b63678a889cd70c7402c4e699b66399e36788349ccb11143104e6380b2103c4974dc98c46191c6238ce9910a37220a9c15301260332428c00b10a11dee3bd8ce89cc325145f585249cbf25142928beb095510ce4978c471999007e00f8a070e7a2a2a1fac3ab07ea10cc1cf4e3380b238bc719468980de01c43444e5d888238ba72dc567099612c272cc4eb1b21395e2758e53014e129c2208c031a0a39560ce8290999705ac0b68cca9ca7029c6a04ac581f22b12728c7611c49393e5978bda8b6316cc2d884a49c8f05b45314e459c8a391a726c8610b59392e1a482fa8e971d2c5434e49848e1b0a70dc6d3146533963868e1b19c9391e0ae846904aa2146004800d10a13916234815d04aa002a721ca0b0eb22a1a720c6c50d7a089c13d47d78fae1e9a6e1cdc305f1226e00680090016226a71fc9f90eb628da71ec305164d38ee3ce804084ff079c0f2822304fd38e63658a1284fb088c13e4e3789ee37a42534e3587ae12f2138c67f04e21b02718cb450b550d1e33983468e171c2c7184e3381460a2a718c28b01462d42717c321063e0162716c44300b138ae290851f0216103c02c4c45863631126d0c54f1b4138a616287b09c4f389c4c482b11309389e15e82b71381210e520899b14a22a0c50389ef13aa297c19885670eba210a67bc5bf19ee16da712cb551c36388e387870d0aae341242ac32305121c3c591822b10a933563ae8cd49bc7378c38e47938cde1e4c5ba4e218eda2f8266ac26319a9387e0cc82889c3b1c443868e1b8c9e34126b6c9c71ada26aa70cc54f1a99385e35a85ba9c2b0bf40aa81169c2714bc69a4e1182fa16e2188c311061e0162707c7131c1b0c74705c31b00b138261ff87a49c0f01c447f4bb185122ec414741478ede051a702c11700b2055418d8e0383fa0be26bbc67d0cfe00224bac09d12e931de6bb8c77136135de2ea85ef1365018e0318d769af7018c6bd42ff80c60bfa3d8c0630f6135f60318d7c9ae7018c6b9414780c6051a6bac0631ae90c9603183248007018c0014d0180c63402681c0631a0534160318d04990f018c6434be180c62f821bec06306f92cc60318b30978b018c5e24b0580c62c12193c063064d31760318c5c969f018c5a7492f80c624ba005c063001500260318008801b018c0064c0380c6300a600c063180119560318654988f018c6234b2b80c62caa5f4c06317d12d560318b5496a3018c5a84b1b80c62c6a588c06316212c660318b18959f018c5674ae580c62b92022c0630089011e031804680b3018c02c4acb80c62b2a55dc06315752b360318acc9ab30bf417c81551ab1380632286249bff018c2a3854300b137f62b38b489bf70af426986e895df029c5774df980c634143878ca184560a3a5f8c063001a32822cac0630b2616545f84df7950e0cec5024cb39966272a6fac33b053537ce2dd85bd087a1242442c06311092bbe0318d0d051a2bbc1148139065937c6116822b052137be0318abb0c45328e031800d194537b66f6874b0e9a29726f6ca5f0ea22a0a624c15d189137ae25384ab09e60ed26f4c0630a9a154402c4de78da628c26f2c7251bc72e842e549678cce259c5a54de18a8614926efc7471bbb0cec3924ddb80c6002400680348413189c310824f0411376603185490a9634146434dd780c635cc3864d6f9ade2a226eac9db0e8627ba645c0630eda322a6e9c8710f6a13242b88b489ba306ac2f285cc9a8b0b6c3bb8d449b9f0f1c2688d2317c72f8c25b4dbf82a636fa6e6c12f02f9372e0ae81550a41372608582fc88eb17fc64243a588ea0e941f041db80c6076c0224dc785be314a655c45919550a861a082a09b8b0ef45df4dc383d6185211ac063082e103c085811300b208d403547d18cde257a33ccb070fa21c8438e8513047e) (ReplayFast.packedGroup 6 0x297c541875d140d3c065168a250eba27da76ac2c70519399e234800c9c931b3c4f34af182b2055404a806884ab095472442f395e2007c17984a30882399c76a82d11dfb38bc1454ed58db20d7275ecebd14c21d245044ebd8e7a1cec4fe4e67803e0bcc6e7c5451d5d339e3bb8ce69b671b2c7684d25801a00246d9800b1ccd3336038815517d6149a578c01f05e623562a283798daa3aba179c01f08822d842fb801105e639dc29f852702ba0de460c86d70b3e01cc36c836486f31cbc18ecd050e1d0bce09681550229075e442828e803f0de418e88d51b960de41798af11daa007c0eb8ccd075a3baa666cccf0a4a0bdc3134af19d8a007a179cdcb06f2007c0eb8b6b15ae1484035883500da0bcc38986cf1b6523561bc801f03ae2d8475e8d990a3e2354310873308d200341db806d1a4a17ec34548d584aa2aac0354379803e075c46a8dcb15e23334389870d16ae0de43978360999b2bc40eb801f11aa372c5ab8dcf001225142348ec91d7e33326e7caf103ae007c46a8dcb1b9e0d9477e83ad00da1b647804efd999e149408a80530411373e57881d7003e372c55c8dce999b33343104b578a3e14846678ec91d7d2bc60eb801f11aa09545ab8aab199a01ac1f68af09df7273415b899291ab2d8475e8b5711aa24ac28f48d596c223542924b5784aa188218ec71305e60c6c18e8b5700b13b665d08afe9dab00242308d989d832b5c5facbf50a3d3ade53f89d714ee31c44dd4d8393d2360c4d147378e6e2a34544873f15093a264f4866713d93a16717828e9cd30bac4f74b0d9d0a3b543a98a0a918f2a2c53e8a1b148229d457f83c717422dfa00dc01b118d1df64fc89f51402348c502473194062bfc500401f83ae3a246e587311cc2044c179810b0e262fd428f801f06960d3c3be8eaf1db2167c47b846908b60eb41d780590dd6339c3038ab7833a3a8a3bec58d1cd1007e744873103ae39840898bf50a3e1594179871302160bdc6e5832f1dfa2adc1b18d3f00e6091c03583ad075e0164117877d003e1bac586819d0c0d2c362e885fd0d8611b46878ea11d823adc52189d7143a29dc4dd899d03562c3275bceb70e7a22dc77d4ef78cde1c9a760c721116e1fec75b8a091486275c349899c803f15942e8801f1d8239ba3bec5831de21b5c3be86c30c052ade1ac8ab71cd13b662c28e69801a39a25facbeb073601b2398ce891b961cc43898e610e1a3b241bc8cc107da333c28f872f0b660d8477b835c8e633a246e587311dfa0d9476c8bf51d5e13d47834bf59b963bf41b280730b3e3abc7828bf49e0f129c782cec91cc13c0e0048f019b661b245f84eff999e147a77bc0731ded3bf636c8eae9df71c9c77cca030cde280277bc6df0b3d32b636789e713fe29bc4d88a57132632b465b4ed980e62fac28f485790ae29fa398c7311db1373e00680091cd11d2e3a58e9f0d9e284c4e68a6714ca28e46e789929deb279c36589ee9de70b4c1454ef187d610ec2474ed99d1239840aa8ec90a3e10d41cd8ed89ddf002400a4eed89aa28da775ce6710c53b6e0d58ac89d133b6c5b08e889dd31d0452e4ee7950e298c3ab8a8a91ab003400488d507713b6e73b8edb160a0de43894edb96c2147c73b8edb06ba1b6460c4d619ac21c4a60ccc191dc71b4c3668a6a9db71cbc38647378e6e2a2c39c8a829d93024476447518ea22a34542874514c13ac61f5843b07751e0e02a80570659075e0eb8dcb00163b1476d81d70f06372c0058e6105e6042c123824d04aa3b8c7584ee5951a2a143a38a089dc7004c3758ee11d4a181c1d88059033608ba770c5fb0d8610ec1da4eb19db63ac47304edb83ae372c76d800a8e97287453f8a7714862a144ce8dcf13ad1cde39b874a9b9f02dc6e74edf84c627fa656cc6719593b763678a8c9d833aac76087209da718bc7698a6c9db73b1403787830026003c73081151d92015476ccebf07693b5e1288203031d1e0e6f387829dab1ce47424ed394fe18b45424ed19362299453389cd15fe3b3e5d08c709d9b28ac4e289f7144e28b451489a90cc2257a765c7210e3e3a5c3338e989d8b095412686228f07004c1dc8b6100aa1e0c75ec15d02aa148a3c1c00f022a14920ebc1d70f063af476283ed076201c4039836506c2129c753cea70152066c02c4ec98252045254cca99143629042648a5e9d8f2c1c57f4ec580e2075c009800f076a015408a89449d872a3453f879314ed3b0645b8b9f0d962e0275ec78303ae01c400785930a3e2514204811502523af475fc3ed094d3af600983b49d77063c36e81c09d7334143894cb3996626ba759cb110e253a9e7178c9985860a223c1c1d700e601c4009800f07722d8402a811519320d9436c81d700e601c45b0800f00260ee402a811519320d843c1871306f21c3264cc5930a45075e753894505e61c4c0eb8013065e174475985fb0bfa0ed421a8d7f156e147c2b2858d0b0a343c36c8ea11932287452189bb13ae267453b83c705660d7a64ccc991d6f2e7c75ac6cf17013a867508a8c993322dc39087270e7632625c0ca67147229945c08a129d672514758c2f30e263abe7378e718d9239c26b7c2cf1a19007e00f8d6e9d4f075c0098ea70bf60eda753c1d700260ee45b083b700ae10ec2ff8ea69d2b172c74a4ea78a4a147c179858d0b0a164c2348ea69d5b)) (q (ReplayFast.packedGroup 6 0x3d7e2518f5d87da37fa7aaca7714da2a144dd8a0913ae3bb6333895e87db1bcc7aa822905150ede1f68e77094e3d4c73b83b1000a0fb425380a900b202847ad8eed076e1b5c47b88fb191133d667a8a8c9eb7001473b84f519be126c7ad8ccf1e3d3d6e73b83b1000a13d466f801f015201647ad82d11c5e1de41c3822305113d6e0028e7709ea337c054849b1b220fac3758cf69e3322dc78c8b9f1b061b3c4e683411da13d66375870c9eaf27cc53c8a87137a282c43a89d89eab1bcc1464f539e3e39845f58f5180e23b227a7c34117bb0acc5ee4f4d849e12d45d64cf593e629e454389bd141633d44ec4f4b8d9e29927a4c38707160b740bf4f4793ce1b4c4ef4eed8daa0012635cc6b141e3bb45104f45851e0a2416b80aa9e871b744ea4f4194be286c5458a99148207745a38b0116913cfe3338bca97f706ac5fd4bd194ee290c5428a6117a2287279ec5830a3d3cee65b8f398fce1c7278cceb717423c62666ca5913ca33344fe4f378d720e32267c4cf19da134c5074f3589ee3642795c721179e19bc799496b9c5e25aa487c90f1e5627aa649cc9313e5231e4f788c7066e281a799c9e9066e28020eec1dd15153cc6354871c9e572e344f64f0f8d9229da5becb7d179627c478789e4896b105425a426b83f609ac1174145882a0512790c33713ca3c6e2b889e09dbf0b141444e9591f6147a6bbc4150b0a147a6b6ca3b17262652173c9e513fa272c19882e6842f1a8410b869a989b04ac6264d4993c2271c4fc83311ad91f5e5148a21144a2e1450641958fae0652462ca050662274a340c6811389083676f89b0800b3abc35b80050f5201c45f5840f1d7108267908eaa800b083475786b7000a180c1048f2f0e25023e047803284131adc5b082090a3d1a0619889f6841b3abc35b8ee3041a306479285b30e190e0617088c4841b3abc35b8ee30aca001400f85d10c0618141f68f2507722d8402a80570a4a04546df800f041a3c6c1c0870d0e6a1e043708ead1a92095438e81a1116e2e7c74a43818abe03cc2b2858d0dbe1a0438687130e6a1e04180838104ae3ab40d082551aee1c7445b88b5173e1f4c2e58c1313d13c6e395870c9aef273468cc6cb13a92426166828c849f1884127862691ff279c55989cc8d531aa433389d3120a27b2354c9e9120a273a0dbc1fb036e01aa104c5f707722d8402a80570a4a24240078208836f06dc0c74197832e063a1dbc51f082a129c5ab88ff1a31043e08780688733067414441bd8d9e2732049c3991cc23c8c2534005803e06f475786b717061aa478d85ff00aa10d41db8db30a4a3c7c3d48713163615940798909012601941808d77000a1cd431281eb1d5a3bd4176c917122a320417646a9837a182475786b700ca1c4c3548f2b1e5f0ec46824f2d93b60cec4df4f2b96c21882794c1ff0c4d2e9e082810f174e01625beca0b13f22df44fe4f1f8a3e3c8c2924d198a422d5c3428091174f32240344afd948629dc5a48a1c87df28f452d8bcf168d06f675786b715fa06f217bc341138906f675786b71dc63c7c1f68f250772015c5b0852500aa2424007820d174e17fc1f7801f037a06fc37081570b1a1a0438686a905ed06f635b8f2516c214941dc80551212024400781571b7e159475686df0b3e01cc0de82a905561c3458c87130e6a34641808a9101d627bc52f8a07133632dc793cc67194d3c967308cc11e47055c7644f218d96399a78fceaf0d6e3b8c5d3801f199e0ed41db852500aa24246df80911982001425d86e083a7304c4ea40058c120b1400281d305513c765d08726899f263c267898a829b27c41a089d681e303c4464814d01d93c664f88a7714fe275c3378ab29dc7147c1cc8b609ccf279c19b89fe9b67333c1da84410a3d33363378bca979f27ac19b8a02974f3abc5c186b78a8a17da340c0090229126e29d85f68733147c5ab807117d50bde35b825685e70cc44ff425584aa199c3308a7084ab29cc3378a7a803f0bcc1cc801f0882126c2518dff075a0954303819d03ad095617982550732007c24d86d91bfe128c29d82f7199a1b543408363061e1d3e168828a8d031bac78c449b85e6095400f849b1cee164e18d8bce89372b3c73b4399803e110412a82f30772128c44286f305150a9e2fd83b484ab0bcc3a782f704aa2e9c15342f78736189c7628aab05ee149c0ae8e66854f007c75882550e9e0e641cd82f3199a3abc567853f0636181415385931dc6126a2c9c7810e1d0a9e1ac800d0b2611ac396870e84ab007c6e7874f07360bcc00f8eaf159e0954151c2010c4d095675782f3003e2b3c2a5853f08820eec2ff83ef07da3ac43a783990736333458c831b0d02174412a836300220d540c082a3054e03bc055828a84ab0cbc1a982550e6a36cc5358a8b14fa26e453a89d50fa2281a6d9cdb31d551a061ac835b001a164c340846a9e3717fc1da4ccd82ba333278cc0731de209523a6c74d14c22a243ad8a088e9f007c6e78f188e9b1d34503875514bd1d363a6874f13f93c662fb801e9e2f3b1410086230c4e3c5620a868a9e2701b43454f118a361884234868a9e1f22944f04f0d9e1a3c3c52e874713f93c3e3a2874914093c365318a870eba282a785ca830e8a297a772c7430e7e28122a0c54100b12c365868ee49e1304dc09c828e9e0f278405b89869e0b) (ReplayFast.packedGroup 6 0x339629f876f19c93e763b787149f37052c093817c9f330aec15e89829f2f27a433789ea9f2b02842554f93912e227443b888d0c263e4653d8a5b18de1a6a7c7c9ed1566274a7c4c87b11713e1e2c184ed09792a9627d8aa4818303040194f79897e131455288d8995f1e846574c39815230e27afc53b1e693bc6390871d1bce199c6124ed189761292719c2550e3d37ce187822105f135867bc8a8a99f328741e38a4299cf0c6c5674cdd99ba1c72656c417073e188423381d8987337fc25545638a42147c085840b00b115060898ad719f20bec2938dff0a8204e421b856297e30c3c6178ee0960b0b3c7194aab80122fc249acec51871150629e85408d6f105433e86208d5b14ec2524593894a12ac0538508877708a46ff41bf85f60bf4126820a800b29d45bf8a7c8007358436a86ad1ac22c140018005037e11041dd83b90c023e1c5b085270a7e152c00885d11f12164c08a807103b21b642cd86d30d6e28ca2cdc59b14dd164e0df8d610d5a164c56746ad800a39da28ec6f10dd637ca24ec9171925039668280e4871b26ac51d8ba9138d0a9e5128479141909ee4d481ab1389001613d86d50009007e0ce828c800b09ec00181bf0dae14ec15385450a8e174400f800500220e6c1d68527022a01c40ec8f5e803f06fc2208dff0946007c3a542a784f6000c0df84410dae0a9c00885fb0bfa333c29d85451bfe128c2a3801f0ba2149c24e874b022a01c40378ef10d1a339c1c6449d84f617ec66780030a4e06fc22086d70bfa0124153853b0a8a37fc2518547093a14a400f85d115562b1c12782a30cba19f4356821f043a00346df814b0a3a03ac62586d905220aac49a8cad0d9e39f47684935989629845218a8d0ae224d27c6c63513fd3e2e01b803309793e263a88b051e193e1e2fd83ba8007358436b80029f0b29e44de8a81141627644f98edb15ba2fea5f1ce9f15092df63698a688a372d741e38be28007000c36a8d608007358428d86eb00052c163b68b048a37146c73b451d87161be41c2451b9f0a06fc6ff851d075a2df42e888fb0a363d7e74886258d9e3dc4532451d837e147400f8f5e8a3706fc28d8aab0c4a08040024f85837e14ec73b4f5f99f200125bec1bf1ac211042fd8f5f077524d65be88b711761fec5cf88611a923e0c49a8e819d0229827c1c9dd134e28544e18bfb13e924d62648b5d0b5224d45004ee98e7e3ba27acc7571409358660c827b9b9e06fe13d839b1ac23d640df851e9f0313f46c84e1789ea385a0dfc1bf04f60e6c25a8d611cee1bc40494ab78b0a1624006477d8efa280a0dfc27b037e35841cd8525021639dc1d683af00b2181c4428ab69ee71b3c5094f19861a0b4475ec2f904860e1a0dfcd611d7a39dc6b086f1037d0e3675086d9071906fe13d839b096a024c6b081bf1d7b1da438641bf837e39da625cebd151a298c3aa8a0a837f09ec1cd852502160ebc02c8d610f521b540df801f0dae167c44286eb05f2086c7ba41bf9ac21dd4386827b1ac206fc6254eb18d9e27fa625c39b1cee13d47b041bf84f616242c2800d1ac20e6c292810b003e06fc73b83af00b207e46258f3502f9312e18882f8837f0e6c292810b0b1216140068775037e3ac437885be8d731c743378f72837f1dd42fe801309ea0ebc36c85bf00b206fc35c86ab1895385e70b85b89ac309ec1cd80111e323abc29287a91ac12d9e4e28b6713190bce17989e69e573cac38e4ee59c862a2c5418747140d390e7728e429eff3dfc5458a070e92297a7bfcf7f0e861d044fe4f7f94c61d6c5054f7d878e130c5df4e0b8e260ebc7054f7b8e423dcc5c68de69ef3275419d8a069eef27fc3ee89cc953b2a7415882b513493dd622d84690d853dce50187dd13a112d63d484b5049e00325bac73b14b632cc5ba8a589ee328e45098a6f1702374c52b4f6f94e22a0450b8a3d14b609547b6cdd316b93dae39b85871b993da612a871c9ecf147c2908435021601627adc9d10676280a79ec31b0e2530b65c6866118593b860fe818e9d2729e45398c251d253b4653c89bd143e29144ec8a0b06d2267a701ca730e7229e26f3cdf713a53096500833b139d24d60b6899484f7001400f8de704f611042518dff0e97221461281d684f73d6c3788de7094e028479e80051eb6202c00f8e031b661b5436b88f71eb600146f3880b1e7a364400f84a71c0636cc2b28ccf0daa35fc3a580a9126a0ed402b87a90b3e01cc234827a983f27344ff833b1da109ee2fe86eb0de63b8460f827a8e971b6436b874a9c0702840548e029e7b379c7ad84f519be0284054801f1e6a00144058e03199e0ed46d987a91e7a10ec2b285850db23bac4058d7f0016080c17c830d19ee1dd43a54e038762221402c8e031dd53d961868d6e9ec727fc31a8a029eb7001478cc80b1d5d379e2fb8de681cb0a3c07282889bcf379c00249098d9629f23c1ca3b135627e451e87d1138d1ade51489a913ee28ac3e889c483b31884127868a800b076435b8f590009166e7338ed0876f386c53741d9800a39dc1db81d887df01cc2cd43b78bf6333c15384410de23d821c6cebd1e322df41f789070cde3a620eccf5b000a39dc00f83b7199e0ed402a84410c0e0b543c18f6109421bdc27e890903b20e3449a8c1d0a451e0e2208783051612847b0cf1f094d0ede0028e77076e)))) (q (q (q (ReplayFast.packedGroup 6 0x3aba118c005118e08c44f785d115062e9c5038eaf0e523f7452f8a6b14fa18b453a865f12ee24dc47c8fa30a42147c07983fd121621e443e88770ff62e7c3e388890d361a7423886db0dba29044ea8bb507960bac1b58bc29f473e8c7574fdd940e0cc47a14ba79d5e2e9c60c4fdb93da268c5c789da9fb329cc7ebca0513a62fec4db4fd593a22b0651e8ad3132d08c675780050e5208c2193c765064e306225ac4b5183108c646386030c0a08c475780050ba2306436585451da2279c4c98fd50db61b744738e2713fe28e44e686e9016e0cc45604fd58eca0b3442a4fd380e2004420881150a4d3f46095805884633abc11880048e5314fc3b18b30846330645d381f78e52376209fc36f06e208c409f81f69f9f067476f4ba78a8a148425a8b6b0a3e04142078abb174d3f36198877c91a310544684acb87962b7a196cacb043e0cb27e5c14f02b203ba77ec2cd1df939962078e649f9309cc1c24fc78b9a21c43da8b489f833f0453a46b58ec21ad27e2c8cd0b253f0e0a58ec88d6f311c35b4fc197f627527dac00b001a20d240ec9ff14ae28e44e6881d132530e629f8b30918f30e44634f8794ca2d2451c4ee393d227845a489dc9bb728a45108b5d141930e600287611d5d2d5e4d889ff17f6273240ec16d01a914061ac8b4f00d512d65ab83e78a423b24255424d882e12d20e9c053187106d60518ef28187030c0194005800a3ab2049cadb111a19ac2e582330d3900160e98005012629a439f8a6a8127001439a8eaf03a61b2c54187470e8a281c52f853f1645009664d8326800b3abc0e98605038a180c2e88c190a8a00145348a6514d6199c7688ebf1326024c4738ddb0f02299c1b383230e2618ac606824d116e22d445c8b9f165e21dc4468ac90dd2185434e82b70462061c1088265004a06d2126ca670a8a308457f85651dc639f2049c0051832074c3018eaf0a8a29ac76889931d7e2994534860509e6337c356824d0ee6024c050800308860eb473089ff103a195c1f382bd03fa28e46c484d3065e176a002ceaf183215140e98605038a180c2e8850b0d9629d454186670a02297c6ed8a7d0c5a3afc3c0836706461c4c6068f87116e22d445c8b9f10ee22340028d8715ce18f434e869b08960e54118821104ca201640284049f0f29f42a28c2115fe15940ee8ee3865e147c6628ae51b123b8a75fc5450e221c3418c8d05088610e4714cf1f0955376e2a28dd70f020c8c3898abb0c9a3afa280c6cb1832074c3018eaf0a8a3b444cd8a750c0a13cc66f86ad0152000c2218f871a0a195c53e8e610126376c0ce8fb507ce281c7148aff1482275426dc8b70ff61a4a126cf87064a014c280824d13fe3afc4c98e67057a136c5134805900a1fd240dc81b15fd3efe55d854b159a1c427decdb5092611743104f9f8402367a0c6c24b031a070a78dc1eb15cd33a6231868a98a3042c6288ce89cd70b341918399159d376e3b98b888b133c6c666424d8a7e015475c80531cd633a4715824d040e16142c48dda9f0f14fc55d80031f0e1c4a280c50105a6028c0bc8c529f0f14fc6eb8d050e0e121c7cf4dd99bb2375a1f3cf5f0d5a0f9c7c386df01913eee0ce80589f730f946ff4fb79ca63b4472e8d6e9b0b2c246c24f3f950a282479f89f089b7136c2ed453d8a7a121c2db4faf8d9e290a0e9c1d31d593b4627d8d909aff191c6bf4e5f833e062c7d84cf3849a0bea5c0c1f905f1074e0e98735118f306475786b58a8a2d54032870d16a22fa40958e5e8d5f00346794489859a06740ef41d38ba212242ff8eaf0d6a2e0453a8a1b14fa19bc60c854503a6159461088b7173e2d7452086af1da212ec79246af8a8a3ee20e9ceaf18322c6c2a286b5170229f453a84890bfe17442908b3101e61abc38983011f5e27bc4638fb7116a1f4c36f81d29f6f27bc3378bcb1f6d2e0635a8eaf091217fc2e88fbb0aca1b2c5328a1314ce308445b8b9f165e2e0454885830a8a2c6c52b89ff09ba1ba415e8e5913253eee35a8eaf1f461b2c6308fb913ce2a4458d852113fe399c59880f317961abc45a87130fa60c041754fb99aea1abc4054fb79632281a35aceaf0c8a000c7d1870d0d6a3e7c75c4fa38a8a3062188c3111f453ed602b8315033a25ac76f8d609f4f19247d34659888619621f2c315073100f601e83e49aff103c6bf4fb3826e01627d8cce9081e189a674cce900b13e9e18a827504020674117448989121abc75786510c9e2b3c304cd050e21122624489b914ea18240018eaf1f4e29f43378fb113de3ecc38e88bd0f3230642a28b1b0e26129450386ad060213ec52f899b0572329a7d9cc190a8a1ab466281dc9f633abc60c8faf8a8a202a2d5c83d0b553e9e75780030c123e9c7d78c188ceb19d41e685c899cb0d541a98aaa8b572ab423e81650b55122667284890c8a3aba244c60919ca30642448eaf1f5f151475c4fad9bfe38aa75fcdff187202a475f4fab910a3e8a244c647081e12241d88543088d328e0048ca29f5311342e44fa78c8a103c2448549088d3e9624484469cd73e8c6228e6a9f470bec17c810b1f4506a60d486770b953e8e10080589f4300bc01685cc9f3f103c22346ad89e61ab24bcc21d12f133963048e7118321b2c58c8ce50a8a389463089b113fe295c35782bb00061c4c4058aa50602279c4c98f271795) (ReplayFast.packedGroup 6 0x12c40e583cd130a2dbc29e41b78daa0eda05ec6d70db202f2072ca5d13da28fc5028fe3143102f636a88ef1cee03943b5876d0e6a3fcc1db8255036e27a4478892d12da28a452c8a01147629cc7998e9914e2273c60884c1116e22d445d883f0fa621844a684b10a6614dc05e80bb0a4203cc17582ef060607c40f987a718f20f2400041b7800a39dc7f986d501ca1db43b58dd3076e383c47781b716c3141428f8db516c13e1653c8f850bbe26f2766cb6f016e25344fe4dd38dae1b6473b80e50ed61b543b687351fe60edc12a8dd3182222dc3fd8d2f0da627fc4e6899316de28e26e9ce7313ca27844f68987137e27ac2b88c270d0d34be51089f7131a2dbc4e24acb8872195a477ce7701ca1dac3b687351fe61b540028acf0e122b2c36c86d71e8e0b5c1db8e0f04aa304445b8b9f11de3f4c16b83b71c1e095460888b7173e23bc144819d122d06de0db85d31ba506de70d81b691df28a45138d2f1d9a2d2c0ce804311dd2b2e0728e771fe61b5436b8aca9d2f1b4c52b4b318da6264a565c5290ed61db439a86e3076e1b647fa82551ce62cc474b8acb1ff31b4c51c4acb982222ec43088b7173e20fc3fd8acb13fa3dbe7b789ca959715c44a68d4f18be16a425881cb08e226140b68b93138126164ca89851326174c56585ca9d2f39cc5128a2113ee2634515857117721a1a598ca5d140a266474b8bb91795039673b8c390db203945988e7681cb39dc2a480051ff20b5c2c480e50df93fee3698a6e9a5f28a45198729144e36ec6974ff99cee15247f986d50b1234147518fc30dae3fe279bca8714e6095479b4ff99fee3a4c48bc6d313fe26c448b8a689fef3b345194c578d8e315c2474ff593be27944f089db13e6261c6ae89be9fe7231c73b47c98f920402614cc2914413fc6512873b14653fbe4eb8bfb13753fb64e58bfb135d385e33385dd1c2d371e2828dc69fd7140c7f34fe98a060b5c37e4fe785be1bf27f2cc4b18d6289451089f7146628347f1c337108d3f865f282611995216612788590c4d3f7e6338b469edf2dbc4c84ca98d0227144fb898d055e289451089f7138a26346548b3396662dba632c7790a0631925b7c2af16dd33d65868cf496c32d841f8839d08be0f6a7aec6c70d8a19243464e6b8356342a6e9c5dd14253556048812901551f4652b8a63135e27f452d87d1139514f636989cc86430c846aa401f8bca26c2002c005003e14f45e285450dee129c29084a50252000c55d8f528a7b001436a853c8b1315245678d0504561c3a0dbc2551e1a3dbc0db88b71ef630442c44d2f941a28845128dd31bb51f9e5198a250e9227da29ec01f000a174461c8f5d0fce14f43008d2f1fba386e4638f551cd6386a29ec53d1fbb28a47e9c6d314c9386e7b88f0d1c3539ae3b68e6b16453d567aa8dd919161cd43b58c6b1c36284c5378e7d179228e270dce1b0cce2e244f089dd1eda27925c4c667171230427aac8c71c1d30e63b58c389bdb15c41d34b89916e2e7c3698dda8fcf001400f88c714d2001400f88c71bd914f6002801f118e181c7aa8f5d1c1e3f0c29e8f0d0dae1f9a29ec76b09fe2e2429e8d049f87231c3b68fbd85a22152041c62d01053ed64ff8f8f8da627da7aac005003e231c6978dd919161cd43b58e0f0db21f9e3f389f313ce268c4df8eed13b51f9e7aa85d10fce3e3c4d486d313613e3e48b86d314663bb44e24f5594ae298c4d789cb1dda27f248bca6f1cfa27340d582ad17491f9e50589f9138226943f389170ae23c560d58de4918f1da45af8acf1c39007e00f86888b372a143338a8c896b29a43338a6e871b111432d41b7973e12d41c6401f800a1b54002859b0c0239dc46385d1003e194c0018f590dae3dc43678e90803f001416a8601118e007c6678db30006147c1d7865b094637c200fc0050c021b5c16a88c703a63d5400f8eeb03323a9437884a50a8637fc71787b1036e3ca478a832c803f3e54050801f1bfd3d5645f8fd307b1166e00286d51cee0014463860709f23d742e88f8f0ca6000c0e98f59154a12943a885431bfe166c1688e2f0dd60a241118387071e053c0bf48ff91fe29ba2cdcea10b361b3c7aa4fa384aa197c5404f8f918e181c0028f8f00060ec432d822b0de61ec27c7c8c71a5e001430384f91eb22a9425284a9008a150c6ff80a10de63e3c14487b1043e3ef4656862707e610541ed4f8f8456066c6568eea9ebb1b640024f598a763d3e27a84a49ddf002c7774f3794f626dc4e98ecf1f1d032e06580949c2f2e7c5ae8a209a5f1b5c0024bdd80123ed2463c8c70d112ed643982b3016e34ba463c0050daa3a8400285fd0bf6385c50e8e77118e1b5c5308a43078e26ec36c8bb513ae05345ee899c81e3029c16b84fd01e1385e00285fb1cee1b5c46385fd0d9e284c4f389b114ae28e41e386d9176a27347a7899297872e8c14f4bb5814e13f47ae8d9082b31dd42fd85fd00920b740bd850301de16f46ca81591e6d211e1e38846974f0f1c2648bbe918f14ec58984f51c2e3f0c25342f785ee277a43eca170cde287a3e3cc6114dd1ca6515866f14651a2653286cf14ed12d63fd8b9f16ba3e0a002c0050e6a3abc60c83278a8a2cc2118c7590eb629720fbcf5913f90016463800504621a247d184b4800b3abc11881f70009043e5b5810f0a4108c60028231064e)) (q (ReplayFast.packedGroup 6 0x3aa621c80589d471b3c4c9453584aa14d21b4ca4314ee28744ce89bb06d2275a0a6ca77151a26ec4eb859b029a3c52732ca771376275c0d58ec29cbf23b449489690f4939160dd81e69b9706ac4d24dc993ca3fb44fe4dc393e23fbc5044cf399e60bf26dccdb914252ee65dc87209b73285443e89a712be270a35cc6b9184a1c826cfc5ad0d320dd26bfc3f907ee10ec2494cc99fb227b248ac9db1346279c4af89be8d531aa448a8f2d0e4931465db827e813f1b5c04f48f7867623da61fc2551aca22dc45c8b9f111a36e45008c3f14e1312631587071b852dfe76c8b7e987f29cc4d98b438c5a305259cc9cd13a218b44e94ae386c60be2567c5ad16863082491ca01134a3aa450146299f7e18a247bcb390e3d162661f8978813f1b4404f452794de12d445241cb9ff2288204fcff3013e1b8c0e585271cee0c643af870f0e22303456785890442367c7a245279cee149c37181cb06323a9436c8f0d013e23da293ce770dc6072c18c809f0a4e044c6cf81bf1886087472b870e8a4f3c3404f85270db223de7fb86d30a8329945348a6f1362177c60f45278dc6072c18c8ea3033a2b3c70d81bf1016110c21c81110a3e248c47b4205840e08146e4867d0016044417e8d7f1109027e7f9809e840b19fc1028dc8849f282c0b6899e813f027c1278e7685e30b54300827e849f1d7c6ec4145863231447cf8c4500d601a46d2409f8dc6072c04f8e77040e003c18c8d891d4a0bf40858abb1e8a3c5c72f409f8dc6072c36c8e4505e20514144828f05ae355417e82fb040208141b1824f00e201a46e5868b013e399402c4145910a0c54207824f1dd6044c2a08527028a0762178c6e303960bc40cf8979045608a478b82f885e31b8c0e582d5033a093c77581130a823ec417881450b3e0764624840f1109150632d838d15c50bc60898e2b0a82149c178840f1f660a2a127c417049e196c1c6844316d61ea4491c9230b3d093e20b8f4d195a093c7888cc89c8b0c646ec8e451caf1bbc1444e459c8a067c1158f17188939160ce8c51959e202c3258c509c772eec4fa4e1b910a016408581be9c2f0f1c6e84c3585ae30d2657c82f195e1eca6fcc4791bf137762b88ddc9bf32bcc3504d3d8db227621e5c3cb0b91240e1e3890299cf38ec06c4ca9817200020b4c1690b512eee32f84791a4617745dd4c8b84ba1a72314c70d19ce1c3a280c501022634f2280c683040a140420b8628969f1c8438e832f0cba2d3a615cfaf14712f1e0de89d696fb140c6ca40bd817a3d1a4a6c2ad1651245e72489f0817b02f42c385651cee231c29f876b0e22375c1808d0515c20edc12a86d9093a1c9c45a87d305d603cc29248ef83d2079412281c28397072c60c47f782da0abc5b787f701a9072e0e586d19cee0f266458fc283973f740e586d913c2277c4f284c113b6253c46980bd0aca26fc1e489ed0eba1b544f9866706761c9445b883f173e25345c98ee30962261c1e683cb18562b7c4d185df0b950f264ef88c71bf1072e36c81cb07921b4436a8916839702f41e486d10daa39dc7868b7d0396386c2ee88ef143d072e61581cb1ff528c64c989cd12cf2e4c5cc8b6e8da302f436a88c70db2312c2b28967146230ac3688a8d1412275c4dd891517462fea518c49d18961b445218a61151a211c50e49679ce61b445218a8d1412275c5e3899c879302f436a8a31118e289c36c89f714660cdc51685650fce259c65b88b71c2e28341e48c2b04f528c605e86d9146227dc51985650fce32dc45b87fb195227145fd89a918563f92435c5d3182a21ac5d44e0585b637f630086fc8d8b042409d46bf8bfa3f9a1d9c6c507661afa6fcc6d113e137b616e85051a7130ae28280430c02303c2cf815b02a230aa427c009001a002c4274abd8ba6197c3168abc9bbf197c5154dd3887e124a6b6c75d1ad934c638b8eca9997003c698437d8ed60df230ec545199501e603c861c9b83175c5ae4dbb8bbe3b6a6dac2d31cad362e3478fa2862f0c5c6c54b5f8ede2d7c6008e1c9adb00647f04c5198a201626b2c7171ef5008e03d8022908f13244234d319c0a046a1bec4f506f932761e68c9c8127174c049415982b23192697c34b1d79332e79282308c3b006466542358c3a08d268ac0571bf1317e1a58f18835317640d4474b80ae1d2a61cc4a31ea50e962f483a4972f14ac6e04b8985c62e5a5b0c4c3169114063418500891309cc2444ac7899237f224ec2e3093908c62a284a483ef08c40fb4985858623d2267c6e3099d109e2138d30804f128c01347338e6639124b6c39b1ac9018e11680628a671e2c3c38aad0a661e12478c2d91a2914de2b981650b5114ce33581af0b9506de0d985ca81cb15c461040bd9cee30e436b8fdd1fe639dc05e86d5036e14cc36c8c8b1e1a039429b88ef0bba3d52477ca131b762e2229bc9df13ca27844ee8ded13cd039663580e514e514ce05e8ff30daa39dc0028dd90a660b5c5b08acf0e121c141458289013608740cd8ac70c4601ac78945339cee02f40db86d519163fcc3718e731c1e1b641e489e913ca27844ed8987137e199c2b88c271bbd0f267398f0d093a072c7658e99139e22dc41f8d6c8397199c7398c11116e1fec6978ff90cce304445d8861116e20fc3fd81cb13123b344e041cb8ff63dbc41f8b9f0ff6199c2b8894d18be) (ReplayFast.packedGroup 6 0x160c29f8a950aca18744b58d031d5a16cc6b286cb1b2222dc4ff8a3913262cbc6fd496b8b623afa4adcc19006a1e0475f461d806a187475f85b30f0123ae157899a91ab1b2c53447f7801a3bba3e0c9a5057e26223b3cf091e891cae6e48a588d8b172451441898312070a35ac2610c661a72314c0b901190bce17989cc8bdf05b44c541d58bd22a0c0ea8a688bd323ac67189b88bcf163c5418a690bda28622c7c58f0bd2286a2f0c9e513960cc44fe458f8bce3ec22c3c2b113fd15ce2b98d2c8a030ac454d445f996a37e21f3c3030f150de67ec8a150bda299201ac035013e0de21c5cbfd13fd0de601a8c1886af11e41e18b771f7e16b2153cfa313c9043e1538a2c81bf29645128a1116c228da05ec38b01c20e1a01ac6d50d6a00d42c38e6e806b02f42c786d501be0ec41ab80351d5e003c2a2810f06f100d636a858f01be0d5c1d883ad017a3abc2c786d50a8a3f0c75c8d051da22aec01a80a90dba0a3c145819905c10de6050858f0a8a165475c8d0512ea060c3628aba86af02f436a8eaf0e563762140cb5714c907562f789b6824f018c65040df91aa037a08acbdd0d962aaa06fc0df017a163c36a8ab916d6147c290840f1da2074c7ca84a5198a12ac02c84bf012e045414083e700d2066c0ff86dd1d7625ac0ea86cb024d0a0605e86d502221784781411580de140408a40df86f202f42a28d3701be3c7c20781d315763ae2093ca5f13de281c4ea8a410fee266a06fc72b0c5102f62c786d5017a1cd475f8f6b1b9a14ec279851f0b6e120c5f586ac817b163c05e853b0b0e13cc5898faf0a3e194c1408beb000601c4241845f0b6e16e41fc8767024e05f406f8cde850302f4356858e817b163c36a80bd05021f041d88a6b06ae39b23e0c6dd0daa0a0405e8f0513de275475786d50b1e2a944cd8a5f0a8a3f0c6628d37140e29047bc80970fed0a0636a858f050202f41d88eaf06af30e42a28f0e85031b541408eae869f29fc542890b14ed0a062c78aa51e0a1b542a28fc3198a34dc7bc80970dba389c5e841d59e6627fa0cbc2d912b502f678286d5017a29ac0cb8e6d0b1e0ec444286d514be15147e1880b1da23d9c503822104561ec44cd83571b9e0be415586db13aa025c1978a4111b203546d587c0832f1b5405e8f051d5e1b542c78aa51336297c2a28fc30632202c6628d3706ae147c5038acb044229047bc809713aa0abc06a82f90f820cbc6d540bd9e0a163c0ea83ad07622a5c32980bd1bfe128c18a81d70226066c6a940bd8b1e0ec44428ec11ece02f40fe819b05f208bc6be834f032e0a0254bc58f03aa0ec44428f050daa15147e1880b1da23d9c11583571b9e2a5c36d809711b22f4654a8bcc97030d645c041d597a239c20cbc1d5032d02f605e8d4297a31b547828a950b1e2a942a28fc3198a34dc1ab8e271ef22f4206ac16d055e0352787ceb915d7373c32b416382c62c9a213c39315d6109a6e7ceb91a0a32825e8c097179b1ba444f87c50d9620722c7c6d51b9e163c7d78eae969b28745a68a4295fb27744f38dc113c11e5e78b8fac8d0728dc6e08a568bc315143268f3c8b2b1d945f0458f8daa1ad436a858f0b0e2a642b287970bc2286c2ca8a5f14ea29045418683078e177423c879b07c20e847e245e18daa163c2c38a990aca3f842f085291799178636a858f0b0e2a647f08f0f1fc617842b2859307421b2457e8cbf17a13f8e3648a1c9fc31e5c2a2872b0e1a1c4455d812b026a14946678d369fbb1b2c5324fd3833a078a3cbcf050f2e39be7d783788f2f3f4c36a8e6f1fa63c1436a83270ec21b6c3cb43578a8a147c290810b05ea0d5c6c44797943629d454185dd14fa297c23c8545153229041e38d2310e21e5c1f083a10b2509d613a819d03d13f4e7e985451ce1373e36a8dcf1fa53f662ea85e114253f4e36d86d51e0a147c667859285eb0bd457287129f871d941934fbf82ca2bca35ac6b51d5d3ece0538290979b1b2453b8a43143a0f1c5e64f058daa3abc3958ebe83ef07dc7824d039a061c427d8c5f3142517a62f48a6a9f5f1d8c1934fa393962fe44fe4bcd950a29845218bcd14393e7e05083149f1b29f4535863515113e262f685ef134d0c560eb8315043a0bf27bdc9fd13fe27d42f48b789edf05b44c94d959d6236527aac16d130d3d4e67d8d7e9d6306040978133094d027604e84a89b7b3ac45044b33966636f25adc06304562d6a71dc2d507c92d965028e3b140529ee5b2899914f62eec4e98bb5136d3cce52b8993139a279c3fb8a389e4b34041184e3b940227f471d89f89e33103c66781d300b1240e26685df12052ed61e38dd103562ed25b3cb6714413c5e10086490c453c566478a6e908327fc4208a569e2719846ee4f1183fa0bf2771c6610c5a37763098f890e3d325664a8a62908328e453789cd0ae221046ee4c858c020b7c642487d90fa285276dc7750bfa3faa76cc2d11a713b36751899c8a6b14d436785409d97177c5c74535961a29dc5468a85141226ec4eb8a7f0a6a2e846dd4ebd8816111a57ac9c10e8e274a00fcaf5003e284a70bca39142629944e68e171361007e00f8a648da327fc39e8c1e840724e47ad833b1f1902f656b820303f2158c035409f813e3af436880bc9d871b3c4f84b7d85ba05ec5be4ebd813e3af429f8e769d7b39dc04f876b17e5))) (q (q (ReplayFast.packedGroup 6 0x1a3c1b38c11181e328a440c6d91101303e36c86d5181e08da608c00d00160024010860118a1303e776885097e3045425f800b001a002401b802119de2edc4498bf11136130426184c70d5e213c4258bfd002a303c077815f02f61b64178888f046e027c36a8ca304c622ac42882ad0af21d1c19d87dd18ce0dd2607c00b0012003408a889317e2226c2638bdc97fb17ec67e4bf18dae04525eec2d7109505e6052817901d52f466d0854f045a35325e4c779175f0b4437e44758c02062627e8043186e0b7c6ca807100de363c35d8475031207a24adca431896256a2e6cadf0b992dae5a880a907512d864088b070e423ab228ece5d0951056636b86d918ca05ec0ac8b7d00e214725aacd8f00e2303c2db85bd026605f25a0c77909fe381259cc2cd07c92c4e4b0803512fd2b8e2b8856713b200d44e44ac982d6047c1bb4ab98a021374374495798da22ea481c7450cce255a1c1c38312052aae33385dd15112a96252870d0e22110c5884a9b8af22f2254bc15b01dd2a266cd8b5c949b11042b04a1989ea337a4e8c7db006a18a21f3c30507cd256e4ad899c92eb1b3c2598993016e27324b5c9fd139626445b789e492b728244ad89d689b7136c416495b951a3a6c26d87dc927320b45d18b6e922714ac5c848fd85fa0be40aa8d3e91e30cbc17c849d99261274796482b93b61cf44f848059272275a3edc913151918a65248a530c6a29322d2c9c9067627ea2cfc98f146e2eac4fc4599893a0a622c5c3070e0511fe2c284830b6d04c6098814b030111364f689e7114627a221ecc111e5a1c7a1f9c39900b10f5e3c98bcf1bc90eae05b84cd0fb1027627e809c870720ac3c88ac685b3259c4ec41698a6205a2044c479089a169441f85310a5a2b9c485818704220e54287878b0f4e2c9c4138001079e022431442a594ba29645d78a6284e7289c524852b14ad09be2c58e34832f34346c8817780c6388a066cd0f014e1c2468280c5876212b2047cf1511fd00ce3ed803300860b6407680a7011e39da05ec599006a167a047c0c50066010c16c80ed0136029c066808f00ee065c0b883d3001a09bc05e8b41190a306205ec04305b200cc076809b014e03340478077032e05c41e9800d04de0c8c05e876d1831031602182d9006603b404d80a7019a023c03b832311fa05dc02c819d04e60314478417787560fdc1f985ff08fe374c21e871281bb11142ae40cd85b2028c0bb8c52818f2a0c53a8ac914f900ce3ed8033014e12a476884411df900ce01980c58c023062047c199064639ea019c7db008600cc03880c702e2254c04780131b61023e3ed82d9006605c462980a312a6031c062804300e2363c477819d050e016421e843f1d0d00ce1c187db05b2010c053809b01460374019808f054a0fdc1e983d519de03341378e448067004c0cc88db001600cc1eb8dae854b023c1d58e2f00b209cc15247db8a0a13ec60c42a58fb6079c1c282a503851f6e039806f04de079c5a08384806700cc0668199037207921c1c7db05b20a2c47a8383186e3aba3edcdc712a6306239bc45d08d216f2356c1d3015201546808d050df60a2a352c2d11615187615681ab0fb62ea22c7c3230eda1c3a2c3c76b0aa71c3c38684278aa63412202c28b1afa02a41158058869f168c2578a55146a14bc5c8432796aa1a943894025804a3aba091c427069d009646a80f50246009454f41238a8a147c19385210b0e12fc1188cc1086a30e47b38eb3045637cc1bd8d7c804b00943658a66804b187407a83270a8a148428f8587152a151428f86cb004a1484091858f1cfa10142738cc5198210d41d68c3914ca04a40488eb300b23e2c2ed822b065e2fc22c7c661004a151428f83fd199e08c43658e7d142613ac4c98323056e2f6c389862b1f25048e33084990a162e3445b88b911762cbc44688610d961ba466b88ed14ae10140918a128b0f00d43c086ad199e08c427b84e51c4e161c50c8999150e28144e98a69147e17b45ed8895157e1a4a2c3cccf046213dc71384bf07fa00d42c786e9112e21dc2c389d913a22ce474e4587999e08c425f84f71c4e1ba444a8abf09ca0ff401a858715023d6c39b46ad8a8a00d427986ad19822fac21a8c39025201c40398e0d05ea2b8a39bcccf046213dc56045878b0e2254583889710ee1874330871f1b0e0cec4ff45878d96161c374461d806a3aaa07ac03501ea1cdc30e8a8b15061d143a38a5f12b6281a30ec03501ea1cdc721895b0a733ba477341439b1629e20a0c14302820a6a091c4dd08f22ecc34d85ad024618c4319853881eb03d430e8a89100a256e0128c18900b29f401a8a8b0aca27541b3850b14be2a0c3308a6b171a22d443b8ae71b0e22e444688b7173e18b454a8a75185a18f434d8093114636ec108826508e20e54402461d9d5e256c60c88d50a8a2a542b2803512d61b2c53389cd171a22dc41f8b2f0c3a39644738993056e1ba230eca65139a18747b8496b806a3ab24adc0f50a7e1fa63b98b22804b1dcc29f80248c3b135c51c8b9303e910164e682b703eb3b444c940f58aca00d42858a950c3a23e449b897714fa2a2c4ea8a831ac2281c5358a750cbe18b46b28b7f1bca30b478988b5117206cc130844f072a1f4c43b888d15ce1a6c212840510721fa43c7805103ea03d41828c128c3b3abc60c803512b6) (ReplayFast.packedGroup 6 0x1c408c80ca80eb0c641c5876b0eda1d7c3b48075001e0044103809b01421b5c1458817059235ec37c86fb00ae12a47cf83b5021a3d4c055c07306c5026e1c58237028a1da43af876b0e6a026c36c80aa828b01d4008800f07161d7c3b6809f0b762b5c6cc8f95028a2fb2103c075001e0c643f080910e96205a03ac38b0ed21d7c3b5809b00ea08dc36c809f0e6a02ae36b81cb015628d473983f9040e27645198a551226267a103c20706f90fe64c889cb184e0a921beca23145a27146148667006d081e29e8d5d166102ae4ca8a79147628a44e78d5d14b101d62ce80ab10160e2c3b483190d5a01d4357837d00b2195c0548207102d0df61c5809b088610fc118837d008a0fe437c83fa8d5f0e2c11b880b0c561da43af876d0ed61cd404d86af0cae110c274823106fa28d42f886d91cea150474982550f0636e453d87d08d5f2aec125c0a9094d079e0548aba80eb0e2c3b4876d00ea026c18c86fb0dee13e41448405008e062c4bc864b0416092c0f346ad87161674055880b0ebe1db43b583191b120bf40aa86ad0516101468d84390886147c27483ef1b491ab617e86fb0bc7129425384430d091676055880b07160c6402b86ef080902ae1c5809b063216ec6ac80ab1806087472b40ab8ece062c10e80ab026e1bbc14540ab8156205a1c5c3190e2216741c585bb8a8a027a2cec3190e1e1c44222800f084e321c02c8c4301223452213c053026e205a1c5c3190e1e1c442228d590442300c02c8767026e062c40b409b86320b5c68682890516027c051809b05e2087402c838b0e1e1114388438b86320b5c14580a31a1a027c04d82f10512062c10e876d0ebe1b641c5806f04162aec004805900e21da42068bac8717045c679836305f50026036806b00d20022178c319071508de3b6831913fe08dc16b8d0d1f1d08de3b6823705e227ea1fcc31905120a2c464897901520e2e70a8d8886fb0c6416a8ea507320a2c20280a10152192c621811700de05541058d88846f0c643b6876b0ed23ed439a8545101618ac11b82d50dae10143258443094a13e45b242378eda1dac4fe875f14161da47da8545101618ac39a838b0dae27e42b882370d5a13e455d8b64846f1514405876d0ebe282c39a8319198208c4054844315761014491823685e31db43b589fd0ebe282c4c4856b06fa0bc436b89f886fb1db43af8a0b0ed21cd479c42f1916e20fc1d586d9138108de16489c0822b05b426f85ae81ff30cc51340e18c561c4a03bc65f1d9500c63b18d4d084e1c3a010c1ab113a2b6c2f185ca802f15e407f84b1072a101a00ac0090229003655d871280171d5c592400980160024006837d002a005c36a88510e72218c3a38076802f00340058009106a005c35780e110c61dac36c82370daa21442dd888f06fa00540108bb7106e199c4af881f05e200c442740e18dfe349201bc8e10af231a2018c83710a21b5c44d800b001200341be801501c200c454d880f1d7e3baa018c8370dae226c0058009001a0df400a80e1013e2a6c45540178daa002c004800d06fa005442888370cce1b5c2d188510012002c006837d07f2213c41b889b0ae2038401b8021002e1c742e888b71afe20fc28286d910962e4c11b40178dae226c42885710e3a22dc5cf86d711360f2c2b8800b001200340708031002e1c7464e88b7107e12cc2e58adf11010fe636b889b00160024006837d002a20dc2ee86d510a2199c7b6407780ee223a1bec6d700160034004803700420df442780ed0d5e17ec2dd888f0db208dc44d80bd07f213e436a83f710a20d8c1d8859d101e3ac435f86bb17e91afe006800b0012008467784a31ace136c42546bb8a42129c7d58ec88b3b0034005800907f20df44278021006e03b435785bb111e1b54428889b0b3a1b6411b807f116e20fc1d580f110950fe636c82371136002c0068009006e00841be884f01da16ec44786af11260fe42828b1f10950fe6005800d0012224c01b802106fa213c07686af0bf616ec44786d9046e03841fc846d013e1b5445588510a561d2462d807e8b3b0df442785fb00160034004803700422edc35f859d11361fdc4258505186e321435d83f88b3b0df4427800b001a002401b802101da33bc278809f097a1b542ce4b1f9aba1b5442846bf80160034004803700420df442780ed0d5e17ec2dd888f0db208dc07084f90daa1b5c1fc8851113611b419d87490ae211d458f884a86fb1b5c44d86d9046e1afc42587f706fa328a3fbc5fd0daa21443fb85bb111e1b6411b84db0d5e2f763ba84f505aa1bf235fc7f70b761b64006800b0012008427e86d70d7e1dd45ee82df1b292f76004800b001a1fdc36b86d9004203c235fc009001600343fb84fd0dae1b6401086bf01e11fde006800b0012357c44945bb801a002c0048c1086fb2ed441b40ed89fe2ff2070c11501c2212c16b80ec80cb153c03240ed81da038607087f70012002c00684bf022a1b5c44d803700421344266884f17fa1aba070c1150dae226c070884f06fa1344076c84b17e212fc006800b0012008467780a701d90df6070884f022a1b5c44d84d117b903863478c0f17e2045425f800b001a002401b80210de61b5436b86ef1afe3494792854f19b20df42d080e10b75303e006800b0012303c4478c1180ee3492607c00d0016002408a8835106e)) (q (ReplayFast.packedGroup 6 0x32c51680ff05ee28944d485df0daa1b5c36c8a33146a09ec3a2879285ef032c0a48e77021f1de47de40ff945e032c5168089135228a40a48a2b13ee0bdc4e28dbb10e6200408780fe85ef1b6451741b588d202f2087c9a9138a09ec4a640cb9cee032c36c8089021e0b4469c8912821f27dc04489a9138a0ab4514827b0dae288404f8a23029201d44ef868117f21fec45b86d514661ca42bc872681971b5c0a48a2b013e288c25f8a21011226a451480cb141a17941e3838b01ff1b5451940cb8112027c5118a2909fe14142788a250db226340da89a88113027c5118a29029239dc16a80750db2271404485fd0ed21b5437e8a330e521b5c17b8b5f144228d45128727116e20fc3eb83ab1845022636c82d5144e39dc514809f029228b404480ff0ba61b5451983d7019612fc08786d70a0a0df451040cb829228a406586d9138a39dc03a89df01121b5451982d507ae2acc45b8b9f144e28b42e986fd0dae18046ed43d7945a1d1c42a89f6839b04540b6850d0b59043e50681491452032c516809f144628ac4728a2109de2894087856b17ad02265148a27145a174c0a480ff019639dc03a89df013e288c51588df12b2246439a875f0eda1dac4498a3313ee3cec51283d7185a0cdc2ad88b7116a09745bf87eb10ee2b9c0448b628293052473b41b584f6271415989c5131a28845b38b99075505260a481cd1a0a1c3c3228dd91bae321c103813705923c040da42c985a20c820dac9f70dae28942948a231442159c14582c905ae2714428898c82931d7c3b48a33145a305c1fa876b144a1db44fb8769145a1d7c519873511be256448c81b50c562aec08e8a2700ea277c5e588b7117222f45cf888d182a027c51489a914462d2c2e988ab1126068434e863d0dae09645798a21190a05940a480b5131906d60da8769189e28b20dac76b144a1db44fb8769145a1d7c5198735039a237c4ac8919036a11c423b80751d72277c2948bcb116e22d445c8b9f0fd62234513809f14521b145118893196214542ae80fd01f60e545798cd30a6515764498512836b1db44fb8769145a1d7c519876b0e6a073451280751a0a3ae44ef8529179622e445d888d10c21a8413189a90dae28846a78e73036a027c2ae455b977a2f2a1fac769141a28b43af8a330e6a027c5148a230cce177447286d71441073604f8a29144639dc0e68a0d0daa1b5c5198a2107ea1cd43b4876b145a31ac54d43f58daa28cc04f8a230dae28842bc86d9039a39dc32580570e1a2b843878c010ab6189c18087d713be0bdc0f588450fa60ba20e6ce770c9628a404f8a2700ea163c2c389df13ee28940e686d50dae1b6451987e7039628d44e28681120e24e445b898d0ff6141416b8bfb0dfa26a43b48043145a2f7c1de83f51b5d07363258587144a01d44ef858f07ba28a421185d10c0217ec5168f010db227dc4d4826311be25644e2827b0d022fec15688750ffa1fec18183050f2a20543c581cd19aa1e7a489c049141a26a404f8a2314521b5436b86d9146628844e2827b078e15e45da8dd1131a21c443982d70f6a20046d484b90fae12fc05680ef02f625344fb48e596ba2e846b4434f8eaa13341a748c98cfa19fc00a48ab8ba619a47d4869a815701c4055489b888212a209cc0a50272129a2f5c2630bd607221b0c07100e60d821dbc60105aa226c37e84f9076d226e36b876b0ed23fec51986d909f229e40048709166a3412449c76b0ebe28942b58a32800f29a45098a651326299c4e683c71a4602dc00343639ee628720aac2fd05f205541b1488f8cce35a2440c8b700fd218e606870e86b30d6c1ac801490a339cc5c841158eba11e408a455b813e01d42ad484f8a8e027a425ca79141627644de8bfb13e520de4e5890513c90fc61d683f0906b0ed45548068899f133c520899b09a2286a2a8c0a90aa2129a40fcc010b6e375c386843f0cad205e115819e901f29bc52b856b1491007600e88ec8fef0d3417c476780de162237dca8b148200dc52843f38cc22a0a035c6cb149101a6034806a80db0b345858e2f07e501ae036806b00291be622184aa810b17f427e86d9008e0212263c09b1326131c51c46f793d228044e78b6f13291afe2f589ba8d7702a402c46af814e13dc66c46ad8fe62c0447046a99bfe3b422ddc2c507ca300c405459d830e2b9a2aaca0b006a27ea29ecdff1c51124e2a7871087f31c7411f872087db132c2d443d38af23df21c5c5791d1d08de7f48f35014e0fb46f442078e22155464340cb9bbe28b204dca3913fe28c44f340098daa01d404d80cb00e23b2400440cb813602a410380571a1e124c0658289073208ac022870f0dd6363a065c09b0152081c02b84931af61bcc6c74009813602a410380a11a1e01d406580091d4a01140cd828905a23c341e98545094628d411b86ef0e1d08de315864d0a820e2c61f8c1b046d0f4e78687110e26251437c862b0c9a28d42a0838b187e30c411b438b9f0a2a1a11bc6a904aa22dc45c89150ff622347eb85d30d35081e60180590e26043622184a48197026c0548d0f075a0f4c2528c0301960a241cc822b008a1c3c37583f681970eb403a82d105aa35ec78683f711ca174437c846d0e1e321c3158f371b163e145de843c8137343c03a828b051e330425384a91af6300c2ac83ad1a2a066c37c80091ea6) (ReplayFast.packedGroup 6 0x1a2048c09100d1021e04380688023004408d41178022045a007c00f0235221e007811690eb0ae46704863949e294c39c8a54906b134454d47e78e3a3cec744459b94ee294c2cd8a1d11ca290a04ec09d13310da61b48a08835f13340d7463b8c7626244d282b313811b4e2ef8be48d4b1a9406544ed8ad6292a1c3ca771b862e8c36942f18b3629da084c10900d109be276826e826f04dc6018545014208741784133888a0e241c38133044e01623c6c67b088a1c3a2a3c0a70cf60b3c7118df11805027604e80ca814b02942a384a682b31b5c16e817b16fa2a5c0ac409d89fa029c25487e70db2215404e80a705ae13f457d8d0d0f1a067403483af0272016204ec4fd001e004404e8d91088220d242ac0490dae03c2428c0a71da9208e66788dd1ad61882410c2c910a909f618687b918be09f41c747e79d3e2a1428287e7019a383a3f3c2d70a0a065c707431b8fca0c6c5668c030e191f963888559190d1f5e41088230fca1ebc0288aed0ada32c23e7cdff094a129c73083b10d091f360538d208eff051401a8ea089d300d43e3814509d23b722b1c56314b11da600285fd17ba027a2b1cc9714c50ece2fe82db1a8a1ddc13c84f9010a01cc1d9452782d616b2274c035028a12521ddc2d509fa029c6c88ef307760a3224ac8570d9e1f1a002c09f028a00d476986530f9a12542e8860100063d647408be305aa3a8412a836316f2221c58387cf19b630ac2b284e91f720012291ced30a4609541b18a89187629ca24ac2d50929148e5408769150d12560a2809f0fae149c75285230dfa1b6427e84f90929148e2938035028a027c3eb87e70efd1256023865311de06746ff88511f2a12ac0e9806900b2102c75e891f092a158c7a8852290a3128414547e79d4a1bb4145806d0142150c58e80688faf149c04f8a191eb214ec61c8e6101220e647528e1b075e01a23e6c0350e6a1d4458684f51eb20b6c00186fc8a4f0514329809f0a4e3d640018a190a7630e4730811101223d7c16a828707ca22147b383b1075e1614023806911b60052293c7cd028a00d43a88e8106023b4c04f82d50dae30ac3678a6914de299c3e38a650a4e2aac45a8a13115221dc27c86010e06184c37e852907fa1dfc1868f608f9f15c47b447cd828a00d43a88ed3151a29fc5368a8514ee174c3e6819105aa1b5c7488e9b0c021e4c6db8c2c8f9b051401a809f0932142c36b8123950a29b453b85d314fe2a347408ed31d2230ac1ee8687116e22d44338b9f10ee171433a81228f6f272c57189c6829f0e3c1c3814f1ab505160a2809e8f3f01546068eb88f1b0b545534769943e2eec53c41458ed208c40a286ed17891da60a28bc518721bb4660475f8b5a019c5c9425184a20702394c66711ed1c2e7018a768da73cfc53b46cd94ae296c3168a5c8d8b15ac610469788023822340c3c71f8d17be58d80ca8b1f3894065455d8932032a16cc9f3133e0b64505454186822b4a278c07100de1a3218ec769063a387204ac09500d1136627c80ca863b0c7432884d59806032a261c3411ded0c763b4870d063a155c065431d8ed20c72260c54f01950fd66758a4881071d1c04143d786322fdc17e809102520bc217bc9b50c6a26c2139c579196d09062a78f9c83db0ccc19a83031c79072e4308114835f159c26a41638b52058c2d341498cba188453e40cb983239dc06581490ed614aa0a4c1490da6130c4ff81ed142639dc03a89e705ee295c3ae8a65013e292413986d514de203c58a88b711761fec41f8861035e264c28286d916ae180436b8043039613046208c31172d06be36984d907ad032e73b81af0ed6032a0d7c2f702921b4c26189ff0daa29bc3a381ed14261a3c06586d909fe150416a8dfc819705243698a5705ee1a3c36a8f151cee01d44f38a67098627fc53783f5116a21dc07e87eb116e2e7c45e8e670e8e25a449488ed14ca027c524880f04e635c42788cb116c614543c384030802032c30a80fb158a1ebc34b81af0481037638880dd0e1d156e1958862898739dc26182c98eda0c8c62e82c9190d130e73b876d05a20bdc347885483db05243698e7705ee1a3c261873503da27fc16886d514de1d1452b832510a907b60a486d305ee130c3a381ec8987052436984c303db1b54537410185d60ba459081010f9a1f3c00081ed0f19130e0a486d70396130c36982f7013e292454d8a648a57375c10380630b0d141e4ab8cb68147028c65244f18a5615ac79587b70a2513be2f789f489ab1d745c844c7878e0e2a1fac74717950bde0a486d305ee29a21bec6d5150d0bde0a486d30d9a29ac73b88c70ed20bdc52b837d0bf61b5c0e5896307ea30d44c943f58da61b3453586d9139a01d44f388c71492033c1d584c7107e1b541fa88b714de1f1c5cd43f58c8a163a1ebc9ff1cce1d245dc437d86fa05243698a1305ee295c73b86cd14d601d44f387690daa1b5c36c86f51c3a29bc0e5850714ca27343858341108e163c3a489fe86fb052436982f714ae284c26a8e770d9a29ac03a89e7118e1b644e68a650daa1b5c537880f03960d047c3884710921d2456d89ff1a8a385a17bcb5f1ced09ee56e8ad082932a4404440fd8c6607bc30a40cb9ae2172428a851316c603ec07e844f0806032a07fc0a3058e0a2a065c6150c6614ca044ca2f029228ac04f8a290112))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d3c249858708863412410c55d1d42298c5438143028a29e44568821137a0edc36b8a1f148a28d42ee8ba6904329e4540814310d61db416e882090d72a1c5058f0d14de18b44358d3c915b29e451988ad0dae2912456c143150e05144cf88ad137a295453184af0706159c50f84f900ea22bc36c8323001122be53186d905b122b61db86d7143e291451a8d968f1302d4058878885b3267c26682d890db02b407980948b03231c58085809033300c0318227029d201672688188fcf2994533865f14d11f6e05b837d89a21ab20a1c25506fa1b540a1437d84aa0df23e6c9cb14c6325455947558eaa33cc290852508c200523aac11115b117c63308d868a4717c429145558ace15c42aa475390da223a380c3c709a22502323c3c713e908167d58205081e191c2a18525049a044a31aca6d0e7229a2317cb0d1de222dc3fd829d05360cec6e58c248b6f01646f485b708761292183c307115a22bc3fd879919921d4c1b7826313422b4c4c14629971e11d64588d6883b71dd427a86fc82b31bfc3648f8d0e021bfc3648f8d0dae1bfc3648f8d0c5e1b540ac8775122611d47b187db0c5223ba0acc6ff0d923e34317815912221b543ed80cf08ea3d8c31586d703b623bc48986298db2136c40241db8bf6123427f86c70dfa076c5aa449585a61f321f8c3d507e1056637f81591d5d122e1638d0c82b3056448c42f780aa122c2208cf68407000c7ac415987ba11d47b186350dfe0f1c36c8805092a18a401a87db04061d5445b8b9f1ba20bdc3b4891309b613a43f38dc102b11d5623a8f630dfe00d43ed873d013e20b439089130aca3d6429d8efe892b1bfc36c88050c6a125417b8bb50e031f9c3678158892b125448986ff0db2201431a83c70c5e3b6c3f38c07107e22dc38084751ec6080c39e87f2892b1bfc36c88050c6a0f1c23a8f6309921d5424a8d17107e22dc3ee87018daa1f6a24ac5710ace274223ac0cb0dfe1b247c6862f05a211d448884f91a7111d631786ff0d923e3406586d711de0f7448f87e709a21bfc3648f8d08ea1c0448a883f116e1b543ed84950e39247e36c844d0bfa215248ac6ff0d923e3436b88ef08ea2d2431a44758dfe1b247c6891508ea244a48ac6ff0d923e3448a87db0ae2246636b88ee922b1bfc36486d51f1911d636784749057027c3b483b28f8f16442c680148c6b299431a8a708da32e8c4604475819605643f38a650c5e1bfc36c84f5100a351417b86d705a223bc6a38bb51221056637186ff1f1a0b5c37f8f8d019618bc37f84fd0db21b543ed84750eea3b6c0ac86fd0ba21b4223ac6d711de18bc36a87c70dfe1f6c36c8a6509fa244c39d88a5116e1fec5cf882b1a8a11d41018847122120ae37f880514ca18bc41582f71c2e06ac69c8b2913fd244e4898a56905720ac75749138c6a296a477ca3d0c6a28e2415c8ef10563b4c6f688f78db223da488ca170c6a284a47bc855019523be47b89bb11de282247bc2f70d9e27fc477c2bb055a3e3436c8804905720ac40288f70fce23bc17b48f7905620144dd899d11df0afc36c8f8c905720ac4dd82b3133920ae17b82b30fcf265c31a8992885b169c2d4842d16d101963b780648fcb13dc25646018afa0cfc390444d89fa260213fc6d504fd05de3f281771bad056627a8d451bda01240ac427f93ce18044f989e913da392433389f104fe278c36c8f47178a1dac4f283c913b627a44df891511be1b5c4c384db13c109fe4f48e4913e227cc4f6866713ce174c7a3827f097e23bc4f2856b089a1d1438e876d0db22f8445b88b913d62e7c446862d1b062de470289dc889b27cc72489f104fe12fc47789e513b620ac4f487e7116e20fc4f686670db21b5c4df891513c211341d5898691df3d1c2a7876b19b21294388870d026a08b4716427f93e627a472489f113da199c13f89e5021e276c41588ef0db21b5c4df89e11e0e00da477c9e90db223bc48a410f864a043a31fc76b0a9e13d4552427f93e627a472489f113da199c4f385d31e8e15ac3a2871d116e22e45cf888d04fe1db45f089eb0c5a2de44ee84f90db238146c1427f93e615ac4f489ed0cce1d1438e88b70ff6276c13f89870dae278434986d9137d09fe4f389ed13d239244f889f30ad6199c3a2871d116e2e7c45c888d1176218447b853113b6174c31e883f11a6253c488827f134624547ed82630352334436f863f0d42278459387a70fb20f2c65448f793b627a44f986670ba61d1431e88d3129e24442d485a702da05ac0b28471130e2bcc13f869d134618fc0d48b268c030c74761444d922e1b5413fc9e913b627cc41588df13c623bc4f2831d0fce22dc5cf89ed0cce279c2268b4b077a068436b88ef05be27a457e80430a0a18041fb8f5300e609fa477c9db13d23b6c4f686d513e620ac3338e4913e21b643b5843d0dae30dc45b8b9f15f9237e1dd809e8fcf15ac3f348dd8daa3bd246dc69d0d3e17cc23d48c7867e302a415c367105637543a3831d13d914ce7d0853288bf1d7422f479b89921e6a455c75d1bf106266f6818890430c74410475f8e2e3bc23a4c4cd0ebd1ca63a387288a0f1d2428344759db611d2454c0351959224e01a8f4c869f136c1a745998eb62ae229cc2930b31046e3a48b148017137400540d5899a0352050c6e30a7101a60508068820f041c03441138226) (ReplayFast.packedGroup 6 0xe0c4a3804b12c2013446f8942809b0edc4ae838712ee012c4b080cb028a0c6c3b589650792254458984db0881012e1c38977063a25cc02d805d009a017c025804f18f20eec4bf807b0ba625a203dc3b712ba076c02d805d009a017c025804f18f201ec03e855e876f0e1c36b897683b70e1c4bb83b700b60174026805f0096013c63c838712ee076c4bd831d12e60ee44a883bb12fe1d144b28383128e2d044aa85dd0cce0f244b083d30c7e25621ddc3870daa25da0edc38712ee076c4b2873b0b49076e1c389770706251c1dd89510bee25cc2fe82db03b6032a2c3c54d0ef515860538afb033a38da27fc32319310e1e3658968870725a41c186cb12ed0e0e065855312f60e0c4b2863f0aa625ec1c189650ed613d41a9896100b60174026805f0096013c63c831d12e61b544bf86670bbe01ec03e895107720e1c1db43838aa625ec18e897307061584589438389fe255402d805d009a017c025804f18f2154c4bd831d12e607142c3894307060eda2c3c6d910a913fe2d284ff12ca154c4bd831d12e615863a2805b00ba013402f804b009e31e42a9897b063a25cc33385df19ae222c5cf8ba9088113fe27f83b70daa25fc2a9897b0ed60d4c4b0805b00ba013402f804b009e31e418e89730cce177c03d807d070e1d1c08789508abf199c1c34553809a013c02d805d00be012c3678e5e88831b644a543f7875a12921ddc73d0b490ee63a385a4876f1b5c4ae42658102099216fc0c101290b6616687b8831313cc59b40e780b237a459a40678196039c03388210312161c75040e780ce13d407387750bfa157c37e418980ce3a843b5854f1ae5019e53786d714f2032c0c48821150e194c07381c50ba63b741db8e21143e019c2a98231199e147c2928f6111f6042c57483f70225019e52283c7150e298c23c84c9141624fc4bf8a55146a019c5638bbf02ca05b4424866b0cd232ba0c4c0cb01ce194c18e818905be029c6868d91077604e62548139149906260c4877f05b106260c482d903120ee418e80e70ca60b7c25384a90882158409c828a8773029c16cc0e70ca6351436b86d905b1062607386530aa6129c1dc8f61081e02a402c82d50db2062413a43b98aa6194c25380e7015238ec1028fad0e66398a18dc31b1789019e5318a55146a2b1c03383b88ca7032c750831d10421bb40bb462f83f600522fbc7390b4b1b544bf458b8ee62f820c4c035063a039c27c8d451416298c54685fd13b21b5c5228189133e2ccc71d89f284eb17f41dd804704e9157e16a80e68aa7027c01a8a6f0a8a3b72299c169016214ca012c6ff0646326400680248a57030c04a44b58f5202f428f42078026081a24dc5450e25123633f862303f6398a23fc1a90cee0cf4602447598560fd42bc86cf14a5119e27f8bc8884f293c2b58a5c87d3266450289d316de28fa1cec3e901d5039e36b8ea101ce032a1a7c0a71a1a12a41d8888485930b5c04f86a9014e2d6468640e7873a13e436c82c914f2039c18e80751e1a00241808f5685b3267c52289d91416298c51a834f05b201d454642c985a20e7406584f91a7220841648ea0873b23dc4cf8a1f0dae26f453c85e50db20e721fbcabb1c150f6e625831d1e190ee65318a871e1a2c92073c9bd01ce287c0658a790bca1b6442a899f0dae0e7652284d1148a276405b83c71cd5039e073876b1d41039e07385fb104214ac750427d89fe0b4461e8c5f061a09f44bc874f05fa1fdc0bd8d551a36005429d847e81cf13fc5e480e6840f188c31384630831039e103855309fe1b6410380e70906121c37e80e30daa0e7404f8f5914320eb42a88283050a01a402c8253191230e47708251185d094e129868a873b13fc36b86d9040e039c24184870dfa038c36a839d104233d44428d7b126a1a2c6c6862112da0fda1cec0e30daa2c3427f86d70db21bf4155839d013a379c4e989b714e6293c51f80b70fe606ac5e1439d81c613fc36b820701ce120c37e839d0cba09546c6862112da35ec1fb439d8daa038c58686d901ce11b41ce89fb135a292c2d282630bbe2f521cec0e30daa2c3436b80e708da0e7450489bb14ee290c13185df070d0e7627f86d70db21bf415582d701c61b546158bc71d4615e405b862e871b1b3c4d8438788ea1a821aac4b514c9081e7f4820686a73c9404f420781ce121c23684ff0dfa0aac07186d5040e1b6436b8609046b18ac329865b1856014c1158221045a0a3c1a982f911fa055417e8ed7116601bc0488235022d0d4e7668bc7161a09fc67a83870a8236f43fe86cf111a2f8c53286d313610c1e17c835506a60052103c04501ce120c24384ff0dfa0aac07186d90dae081c1fb83db073a004c03185290c561b54213881700b20a3c1108d8111e2153c5868653185622cc47e827f19ea0e1c6de83070b15081e03184870daa1234233855f040e0ee45ad838c891b018c00983ad084e205c6c0828e88cf119c43585f688cf120c2438653071a126c20c88b281cf13fc7f488ac81c7032c45784ff0bf61dd437e848d01ce12a40718d0681cf1dd42fd86d7115e13fc37e848d0daa0eb41d8846701da038c0738a191c6e16f4353807300de1682353ce410e6e10647ae868d0d4e086c313446799f601cc2338e40915f12343ba85fb09fe22b602286d716a9208675088210aba28cc435c54f0ed6)) (q (ReplayFast.packedGroup 6 0x1b3c60f4159813e00147ac815b029a13d40ed86d500ce1b641018bc90ed205640718ccf003e147c60f85650d9e39920acc14d000a076c36a86d90ed214d20a6c005029a027c27a8f590aa20b540ac84431f761ec20acc2d5013e13d42a880ed02b635dc50c81db0daa080c1268893179201a420781991d4a35f4129832c829b0014076815b1aee027c27a8f591432076c36a85511ebe03c4126889300d2103c02c819b04a63222078c6d50dae1b642218059045a08ac14482ab0dde0b4411a846d19ed03b604f80ed01df17f45ee40ed813e13d47ac80ed014a05cc077843281db1b5c04f8f5902b635dc67d84f5008a03b466785510f5223244974005821e1b5c36a8067013e03c40a682c909f200140ac81e71d0236f40de8c2a83cf151475c81e7198106f626d8ecc829b027c07884f902b201b40a641598a862cd20a6c6d500ce0f2436b809f01e213e41688d3918563a042b882c91d9a001436c81bd04fe05640a68a6d0d7e2a120acc10f0daa019c0ac88b70ff61504159838c837b027c27c82d11a720f241868c3d06221d3c4bc8dff09460bf4115819b1152044a0acc6d500ce15c436b86d91a623cc4452832f187a19744bc8654800b027c07884f9000a3b6407882c90dae027c0de815909f21f3c0a2810f0daa019c36c821f0a52088c16a8e3b07320c0438188a7160e13a421e42238c76088c45b87fb0d9e30ac4ff8da31325088e35c8e991cfa074c3e8882d0f05087e04f84f90f9e015c25284a71cc20eb461c8091110a07f40cd83b883a727f42aa89f8837b03c400281450dae027c27c86d50db2048e1648ed912b500160a286d7013e126428586d500ce1b646158e81000a15c47b488b7173e06f453681230b823ada0dec14501e23a0436a80670dae051461585711ed222dc41f86d905923b342668974831f3e4453885dd142d03c636b809f0db208c40de81d30cfa0f6413c80570c92123c0c784b50546189c7948859031a087c10d8223009203c41478027117e01a2111c5fd0d8e1bbc0f041c1974237020c7c1bd03a6187c6678417046219f413c8057091e192433f809f044612a404f86d900d2066c0c781c105aa09d2111c6ed0de21bd43638223044a0a2213cc231037a074c464809f1bfe3c643d441d3837a08c436b809f04f20a5c6ff81d3096a147c310853d077624aa0e9c1bd04620a5c731809f199e074a14bc6491166188c655821b0d861bac3604279813e1e5c78b88cd1cc6042c2928755026a0f4a0dec1bd052e09e474042978dae06f46154279837a043c36a80670dae15c413c8a7714da287442b8a7f19f213242eb851b0f260a5c5bf42798daa019c2b88231013e043c36c8279003e021435c88b7107e237c20a84c9069a0d4a20ac9f509b6262a1cdcb9f107e1c046e0899286a726542eb8992869b15c426d89410c8e280213cc6d50dae1892042c5fd1a8a20ac16d8279089a021402388e2846306f436a86d718563a0411880050a463a42118c1bd0daa3a0436b8c2b00ce0d8c264809f021e0d4c11884fd1d9a136c05b8dbd0622245c1a08b7b078e1a22188c6d7013e1b541888057081e37847158893096a23ec232844315d212ac558809086231b5436b831106960d3400a88d1082a3a521a9c6d500ce15c404f810f0db214a42a18353118209fc7788d9306210d4e45b88bb107e21845ce8a730e020272118c1bd0dae027c36a84a51046333c74a41bd813e0c740a2854506361bb41188ccf1126149432685e2821f1b640de89d70882043c04f814503b6151418d86ed04623d841cd84d5118636ca087c6d500ce1b640de89d7063a274c1a98af50e8a043c4e543538db206f44eb850306a6272a281c6d9037a275c18e86d7138e1b5403389c90af2110479888b7107e32f42d18ac71386032c26ac6d9037a275c18e8cbd0dae002600484f9065234146018b34801313e400444418db206f403a89d6837b1b640de43b38766351416d82790cfe13e404243d38956129c27c8cce8777004c6b540ef81de23221dcc6d50db2055476b82f882e73b6c6f680e281df0124077415b8a76027a077c1730eea140c16b8fe901de1aac0ad85bc876f12fc2628d9111b10e1e7c48c7513610e0e6f486bb1bd50d4e43580ca85430a8436a83da85431cd40fb858f0e99090e77a8a95040a1ba444a8b071e623ab2102ca95150629d44dc8a8b13aa199c0d583411bc9040e1868d2e80bf040c18f805e8207032c27d80a7160a0ec4254407d86960be4121838480bf35bc065402f8be62de2016c3191b4100ae496835300561b5c48e402b805624fc36a8937054200b2015c02d00560a8449b402b805e01f4490802b0af212e44248adb020624cc18e8204805b01f4490802d005600bc02f89370706342425c43838af21b54033407d80fa0d4e02f893685431754494407d80fa076c102c93b0d9e24a20edc09f09ea1dac1a9407d813e00d449f802d005e249403e8849109a20fc56d8801116e2cec498810312660c7449d873b168e0cbc0ed86d91219076e01a893f005a00ac150820504fd040e016802f0b9d01f601a893f124a15c4015802f097101ee3a2871c80bf1b2c494405d86b60bec17c81031576080426a871280b701bc038830702a9013e3b8804d97c2032a014c839080d0066025801900521e92025c04b0aa625ea025c38712ee) (ReplayFast.packedGroup 6 0x8dc077801f14ee28ec5258995016e014c0718a01184a285439e837c80a70014077801f1366043c3ba8237132a0acc36b8a3b016e000c52584f50daa019c5e480530bf61d3c50a809709a200ec06b88e0803f0014077831d09ea018c5e485fb06c600140778063003e13d45e485d10eea08dc18e86d7013e30aa029c4f50aa200143ba80030daa1b5c717831f0b0e16dc029817506fe3dd42d0409f821e3b341e381ab016e1344685401f800a03bc18e801e80c700143ba8237063a000c08786d500ce1b5c0718063134a26ac4d689bb134e260c19d873d0fb5018e00280e30eea08dc08786d700c628e44c98bb51425018e00280e30db21dd411b831d0dae1b3c1b44005800a1b544358b0d00ce1b6436b800308ea3bc445b87fb021e36f4615809f1f02018a04fc0050daa21ac58680670db21b5c00184751de222dc3fd8dbd1856043c031854d09ea1b642b082d710aa0d3c57740638d263b32029cde9021a0162002c2d109ea1de437e800500a607142e8863f0daa019c30386350daa18fc00186d700ce11d4087870b0356018c04f86cf05e1027e78e85ca80c7043c36a81c50ef2019c1a0827d04fd014e00284f50ef21bf403186d500ce18fc029863f0dae1b5408781ab00ce000c23a85d11bc5018e31f8688800b18fc002801f871a26ea002c4f50ef21bf42e886d5000618fc03386d71c0a00142cd84751e961b54033863f003e014e3338be2803f1b5403384f50ef2381431f86fd06c61b5c61585d119b9001636a806706c61b5c615800310c61c2c2bc8be30e72199c6bc85611339000e36a8067013e001439a801f0636000c27a80ed161a014c0528e0505b6018c37e40a5936e1ce44dd4063800a1cd404f801f06361b5400180ed161a056c6bb84f51eb2080c3798823199e110c32d868b1ec208b46974053803e000c07681c500a6181c00f800301da001439a809f06361b5458684f51791014e04f80050e6a000c00f80ed06361b5458684670daa027c00287350006056c00f80ed06362c340e28063031213d47ac82030cb6014c078406389ea3d64632817b0c0e0fac2df4003800a1cd404f801f06361b54033875107b60ecc03e806309fa0b742268ded014a012435b8c47091a000c00a84a502e23f2c64f8dfe80fb26ec39d89ae80c7027c0028735003e0c6c36a875107b6019c031873b132201f450884f91db101f608786d7146e2ed452c40638daa001439a86d7013e007c18d810f14ee290c74d899d0356018c50e85e50e02212456d8b4c80c7001439a86d7013e007c18d86d50ea21b6427c8122803f001436b809f021e1b5403386d9028a007c0ad875107b6018c6a2807d1486298474d89bb02222674266812314ee28742f2812a8223351436c8ded10a901f60a280050daa1b5c00f815b0ea20f6c0318d45013e043c03386d90e7628dc4d78cb300fa21cc40081110e320a7c4c88ded123d0a7e05b82b3053d044603e8adb1172007c0ad80050daa019c39d8a5b0ac629640a28751013e37fc1ed82770a86213c39a810f0e4e130c197827f05fe04441878f4880fb001436a80670e76007c0ad81450ea20f6c0318d45135e296436c8b750bb2295a031c145000a1b5400f815b0ea2027c6ff83db04ee150c39a86f10dea13f427c8c5700c6053a00fc145000a1cd436b809f0daa019c36c807d18962c3450c8f5909ea1da461c8e6101c60444667801f0a3e15942c280151ebe0bdc34281f9110a23c41c78727116e2e7c75a8eb6871f215c39e8ef88097012c29943658096291a015c02b00961e221abc02b009610b21a9c02b00961f5a1a6c04b00561a5a1a5c04b07cd07b601581ec82c700ac0b141018056012c0804347809600ac30d4017809600ac00b4345809617320cac04b03290cb6025802b06ad0c46015804b08bd0c260258d6c85ab00ac02588aa859300ac0258af2852f00ac02585aa84f300ac0258ac484eb00ac025834684bf00ac025867884a3012c184424d8056012c3e540238056008a11dc04b005608ea123c02b00960d1211ac04b0056097a0b7c02b02dd08c60158b26800300ac000422580561e12111c02b00962ab210fc02b00961eca0edc04b00561eba0dec02b00961e3a030c02b009601820b9c04b0f550146025805082bb012c3d3415980961e2a0a8c04b0f0d044e0258c72820b00ac0258b62810b012c557407d800a1cd404f807d094a02140018bae810b027c03e84a5094e30e473085e3045630f203ec145000a1cd436b809f0daa13d437886f509f21d4408984ab00fa2514290852507de02f40a8815d19561a341c486bd026a08b4754407d8dae027c0028735028a13d437884f90daa1d4408984fd0dea1b6460e8105010a0564088830d00fa00541c7827700b21024240844682b31b5c04f80050e6a051427a86f109f21b543a8811309563c7c7648cab09e21af2042c6f5010a053602b822b0f61021636b809f09fa001439a814509ea13e436a87510db21bd460e8105010a007c25f810f00ce016421c851f0aca1894095ca771486287442b899d016e146a089cccf096a1ea428f845b036a316435e82270cb10416095810b020a31341c7824706c9001604f86d50db200140ad8a191eb213d40a68e61187205642f1822d0456088417c8f5903b6019c3b482511dc2044c76083ad156e159400f834b1cca))) (q (q (ReplayFast.packedGroup 6 0xdd4287830306961a6417787f1107a07c413385f908f9003e40580250a161b2c37180cb0e1a1c4c75c873506020c8c4ff800f0a1a14440958e5919e2264c50984e3057a043c52b880f170629a42f388990229043e36589e70dc6032c70c8b5f14de179c733810e8257032c1fa89631c323ab2007c6cb0e260c8c40586e3001e0bcc73386dd1d59048e27d84ac80231b8c5978a950dd1003e01286cb0e260c8c4ff83010e1a1cd440589e711da0ff40078a6f196e040c45a850f0fa61fac17481eb020a189c533400f804a142c00786cb0e260c8c4ff83010e1a1cd475c880b13ce1d8c5c18a570d9629a437183fd019600441d783b11426179c26e81111326029c09186e905560aec158828d136227340cc82de8247009444b889f0fa62184175850f176504460b682bd165a2f6a008c6cb019612942558447097e029c236899302da0af44028370801f1b2c0658713064627fc19583010e1a1cd475c880b13ce1b8c079800f002201a425384ab097e0ec40818ead1706179c36e89cd05e60ac4087c2eb19221ba2012c6cb07fa032c738802500d600d42a2849b0a3e1c3429283010aca1cd40798a6f10160c8c081c9e713fe399c1758c81196d03be19b8be6804b39c436580ef1492032c1fe85450a4a03cc28f85650f5200d436588ed14de3afc38380250ca2193c58c8b510ede191419386b30bc61a144ff810b14ae299c25f89e71cce32dc45b88b50ff620fc59787d305de07ac30881f103e6040c4e6835d05622ca46fa81a104ae1f1c00a8a39108211242b980bb072a0002081c4bf05160aac16280f198ee1ba2012c0cb1d7e1b2c01a8a6f07fa151428f85650d921b8c534802500ae192c22180f514ce3c5429e85b1171a1e0445a834910ee3122012c6cb14d2032c75f8707006a29bc47683fd0a8a1494079851f0aca1b2437180f114ae1e041b38025045601642f18685023a042c25f898513ce27341a08905116a22ec3e9886105de0bac109830b101a05cc23b84290b4d00962b28545006a1b8c27f802501ea02a408581e7052212fc15582cd048503c60658ebf0e0e15143d485250a3e1b2437185850b6600547b085e303ce07e418380f481df032c39a8ebf00d501f60a1807c81c7066416c40df9326134c51c40a58ba23f4c1c3409f8bae29d2048c0031d5d01f61f98a7c80c7297c52081dd0ace00d45284009948223e44cd88d900561bea002c16b02ca1f240a840038196018c27e8009000a000c04840638db2001436a80630dae00244ad807d0db2001436a80630dae0024751895a80fb01f436a810f000a018c03386cf013b27fc26d8a568123343c05381391f0101f636b807c80c71b5c031807d801230aa03ac667168a31f2031c0630012000c52986cf1491018e0048005021e1b54033806300ea0bc4065807d18fe0eac04e80910cce32ea03ec00500121b543a880030dae28d403386d9108a20fc3f588b71e620a941868e1280eb001400486d500c61d4416880030dae28d408780670e3a22dc41f807514ee29845c283ab143a2674282807d019501d636a80030012019c00280630ea21b5c51a871d116e20fc0878075097e032c04883ab1d01024600482d11d4601f66c88f65014e226c57740758daa000c0048067000a018c3a886d7146a1c7445b883f00ea032c68780a709fa14747c0402980a200a203ac10f0daa1b5c0018005146a2e4c751406385a2018c26c8d3880c71b5400180090dae001451a806700c601d439d8a77143a2e144248adb00fa3704536407d8daa1b5c0018005146a002403380750e7629dc50e8b8510922b6c0878857012201f42f281ab1699024600283b3019501d600486d50dae000c0028a35021e019c5308a1100ea212456d80910ac6027c1d98e971fe1027e52c83c71ba201f2000c001043d02460028a590dae1a0a03aca1101222962031c6d500061b5c0028a35021e019c0318a59142201d438e88b7107e024638080df123e264203ac77705a21b5400186d7000a28d408780670db219742b18075107e22dc41b8721061a3c5c5a7832f0e9e0bec1c4812f0d0a0244206892e80eb284452c870101be26441d9885480c7018c004868880c71b5400186d7000a28d4087806700c61c7445b883f170a0eac4c5891f0195018e3bb82d10daa000c00486d7000a28d408780670cba018c50e887d0a5e01d4422885d116a0eac4608b47131609fc1978f65061a0e246358d1c80eb14bc36a80030dae001451a87eb0a260ff4352892e80c71ddc16886d500061b5c0028a35021e019c5c28847108a0cbc1a087eb04fe2ad408187b9061a03cc62682f90a32062c10e820b07fa24ba004c0cb0db20c7403186d50dae000c0028a3500ce0f6c3af88b70ff601d4052809f001203364b58a36813f1bdc51d4009916e20fc04f831d0ff601d413f86d90dae02941f488bd0f3222e44468b9f0daa00141ed8003146a043c03380090cce03342ee8b7901c62d74315898f0e260abc1808ca681db0a1c14181e881c722ec43088b70a520e6c06bc115131d033620a8a0e814b13f416b8f811a1e1c240cb4009863a001436b86d90011027e001810f0dae27e44fd8a01158e0eac4fa898909f2033416b819680c7032c3b68e21063a3ef2002c0050195014e1128150803f076c0a84005800a1dd418e8003021e1b5403386d70db2) (ReplayFast.packedGroup 6 0xc1445a815100a21fac43b887f0a2a041432180fb04ea1852000c0250a16032c007800700022c6c365867b0646032c72c8099008234a447340999a52203a020c3231a521b2c33d8a6f14d21cfc191862b0196295c02089cd130a3264054822b157601645338f1519e22e3450988b9111a00ba020c6cb0cf629bc53480cb1cb2264c15b8041011b176c53240418d96032c72c8993056e295c33d8a6f14d21cfc31586e3065e0d044f387e11be6178c2738a130bce1ba444e888d06aa00ba000c0070db61b2c4ff809914d21d6404689cd0082032c0038e5913260af4007862b11da0094537833b0fba2e9445b88b5117622f43fd8b2f10ee21843cc829b016602bc05c84e50aa22aec5338f150806100430a8239030e000205cc75913260af452b88e702da367c37440998d9602344e680410196001c72c899313fe0af400788ed004a1b243718b510c8a2dac728811d14ce295c4738f7f14de0ffc0b6810f06760b8c5b0837106ea0854128408d8dbe001a020c0070dbe009428886cb13fe001c0078041004a142c3658711011a1d845af880e811b1c4439a86cb139a0094288850d08a2032c0038e5913260af400788ed0a1629a404c80b9198a139c1d684a714ca2a4c03480970152332c55d805914ce1f9c788840301b21ba44738da114de023c2be8729116e0214057808c81b3225458386db11fd02e63658a69019639644c982bd0dc6284c2f38bdb112a227c5838861022a295c6888da1015229bc55d833b191e1c7a04cc6cb14d2032c72c8993057a1b8c2218cf1094a284c2f384e517b6295c0e5889e80831b2c0658e59132627fc15e86e306022cac18c8d0514d2279c1798cf10eb20bac50985e71c9e201a003c0250a161b2c37180cb147201042b283f512c63ab45e88b5f0ec6207c0bb84bf09ee13cc36e800680831b2c51c800f004a142c065809906321c4439a80410ee62c6c33d8d6f09ae29bc4c980b9139a02dc1aa803681730c6418b89851c960d2464c8abb1a361d9c6c4404181320c6438887350d9628e4007862b004a1b8c1fe80cb13fe040c53481251d5a368452b84d70172050c4c980410dba2732020c16d056202dc1d58749109a1ed423c87bb1002227c06c823b053a37ec3ce81c70081050e18c812e824b040c36589ff06321c4439a812f0d9628e43718993024a1c7445b8b2f152a37ea092c71706a9040e18c87110e6a1b2c51c850b0196193c5a887610c8a0c9c5af86b1080a02a45378a6709ae165c0eb8103132602744e682c512f20c1c23583bd14ca31dc1c541038d96032c779848b18ee307a04cc6cb0dc6032c04c8ead0cf627fc08187350eb2389453441038d961b8c04c8ead0cf6003c01280cb02061c440bb8e250c12156c1808a670846110c21f840112e21b2c53489ff13ce28e4476899301be0af40a28a57024a050a0a2c993019633dc2798a131b5a29920a1c853102a05b4658837106ee0cd416441038d961b8c04c8ead0cf6003c31587630ec2295c26b8103024b1b2c4ff8a39019620fc0928ed113260af4008412594262d2453241038d9628e453480b913fe279c47680250dc6032c40a885310be222c6588125084a11e45098143020622543c881f50af60af40b682c90289050e3658479142627fc47686950286264c15e816d028b0dd40f6837682873b44065413989160a02092ca6911da169c2d6852d02be05b40b2899305921a8c2f389530bd1040e36589e7004a214c658888b10be201c51c8a69017227fc47686e3020610940928a950d39049634c82c90dd20cd407d836b05d5040e2d385ad0d3e14b407fc165059102e636589ff0196114c227844b0962212441f888d10be00bc34f85ad142608340af816d12a6264a04cc6cb13ce28e4007862b11da04e404c8a671bae191455d87350e0e29a407e88b711721f7c41f888d01fe040c05c8453089e112c25886e50d35040e3658a3901960e5425884b9051e0a2c25f86e70dca135c06f80ad03220b4c0bc83251362083401c81ce81ff1b2c00789e7027202645338dd70e6a03f445d8861116a1fac3838abb1472009406584290faa03cc09d815f07da295c2da855081fb279c39089051cce26144e640b9823a0094203883910661fb4028883b048e1fcc45a88b911761f4c446886101720bbc10982ea817303cc07d850f027606f40af866d04b60fb446d40998e2e1b2c4f38a39001e23b401286e30196100c20083ff01322cac5a88b1b16be04747bf89ff1cce04ac52b84d702360c0c08786ad116e22d40a889930ff61f4c07f80b9139a03ec13c82b10a7206b40ed4099804a0ffc20084030c161c5c36589e71472003c31588ed019612645348f150e7e2e3445b88b50fa61fac43b80fd0c2a04140f881f30a1e050c067810302a2057405c82250f7a026404641038a62049452b87e90205050e51c88ed1326037c015803682731c5c3658a390c5623b401280cb014e02a44c980df15762d445338a691e2a100c200873f171a00dc45a88770c2a07c40f9802a825f032c0538ed109560a3c7798d6b0456004c0cf40b982a208d417781f103e6076c05c822482571b2c4f389ff0e8632dc45a87eb0fa6399c476802502060ba42878104821f1d0401283ff08021b2c4f388ed13fe399c15e816d023622dc45a88bb117a2cbc3e988610f321ba42d485ad06e2)) (q (ReplayFast.packedGroup 6 0x32c7688d91143612fc2758a4100c61a0207ac2e1051503be7578001006a2a2c06583fd0dfe151428f85651d7e1cd4077880b19fe2aec5a88a7d04aa03d47b488b510ee31241a48ce50b0a1e02077c0cb00023afc39a83fd0a8a147c2b2852501e600d454589ef024e1c4c1808323140e03bc65b4127819615141fe8f1f09560e840008ebf0a3e058c2d98a5f13de1cd453585650a4a03cc01a8a8b14ea23e404f862b0e0e05d4322800d15061e0408e8667130a1c744ea8205116e22d445c8341024e07144338b9f0fa6223417584250b8a06c434e8215032905d606580011d7e1c1c315854507fa3c7c25583a10a3e1cd45358565006a2a2c53a809f14fa308445b88670b8a0644147417385a639520b8c069094d058e06585451ec10576389822f1805049e3a28c08824300044cd89d514820cc45b787f90ffe1f4c3da82eb0602048403188d91725048600080cb0a9e2d7c79a8da10fd2266c00089d515160ff45038d610d261fec45b8ee50fba1fcc2b2851f14a1047e0658127180504560f98278813f024400080cb0006027c5458e51152904060008a41133602dc50382af14be018c0fb88d902da0eac3a4884d08961eec400823b19cd027e001800114d6027c08f40fd8aae193c1d88fa4813f00040488003022a03f41fe80cb013e0c0418c8d05065627bc211855702ba040409085e7076213cc2438cf70e0e111a090cb5f01210406000899b140e0cdc38b8a4111f2297c7bf806311b205b45a38581116e22d445d883f0fa6218425882eb0b520e5428781210201057606580a7140e0cdc2ab871714821abc1db84ab14be3dfc03183af168e22dc45a8afb107e1f4c0cc84b310da0baa04fc0010006045450380fd14d6050c09c8001148202444cd809f02b700041fe80cb02b613cc52f84db13aa0b141cc828b180602a42508b511f4a01620adc0cb028a090452f84db13aa053e162839918061c4a0a2c0cb0ca22d44601824a8287000c54a4139819604ae0538ef2822b0454048412596a21c546018277029d045600180cb16362a5207ec001000629ac07e809f813e286a07ec0910006032c00080fd150639447568a6b022a047e63d89b8822b032c273809100022a0c72883fd038a36d44cd8a7516be297c08786df1c4a2c6c4ea8d610e6a041450382af0fba02a40b688b7117a2d443fd879901660a641ba83710b8e06cc10a830104ce1c4c3f7852903b6112c718410f94be15942b58b8b14a1026604c811f06e1041606584a718061c240ce828e81fb000c59e409d813a273204cc16d123616a4212844b09be056414b405180fe2e8c5944041847a06da014c0a91d09000636486cb000229b2012c4790be622e445d888d10c21a6c10b8bb308e61904298805110fd00462b58f2a801f114c2278bbe800f222c42f85f3001603fc5bb4001804a142c36586e3019623b400085290aae300c2a78d05041e295c04c8a3912c6135c08289ff0eb6003c053800714d20044429885f0a2a344c1f685370b4e03cc509815f02d608c44a9848b136217a42808315139a069c37482f315850046365800714d2003c06580010a9e295c08289ff0eb6026426b80250a16258c51c85571a0a14a43718b2f00221fac42e8d1307da284c0af8953091617a428086e880231b2c04c80cb0002153c012850b12c61fec00780a7020a300c2ab8d050a521454079831513ce3bcc09c40078196003c05386cb0002153c52b810513fe1d6c04c84d7004a142c4b18a391806083c2ab8d050a5223b43478e5114de001c533804113ce03f428388b7116a1094225883f0fd612c465883950051003e36580cb0002153c52b810513fe1d6c04c84d7004a142c4b185571a0a14a44c9800f057a217c42e885b0fd62c1c0088e5114de34d408d89e6820b032c000854f0d96026426b80250a16258c51c8a571806083c2ab8d050a5223b437185ef14d21d5c0828993021e0454537410f9326295c3ab86e30eca2bdc113822b029e13fc15582cd139a17a45ca83aa820b032c00085571a0a35ba04cc6cb019600042a78a571806083c2ab8529004a142c371809914d2041406c810f14de04940538fb71b6a261450985e71362273415a8102824b1b2c52b8a690eae23b437180cb1326239c08ac11500da26c42f48b72822b225444f8b0710c20fe40b48162821f032c365850b01b2153c52b8a690eae155c6828c030a5223b437187650b2a2a5457b854714ce18ac11382210456239c0a783d70556279c37488950fce093206cc54f01b104163658099019600042a78c030aae341429480250a1602e406cc6db101d02e636589ff14d21b8c05c80d90db63ab2081c7571766137444c40d98d96295c53487570dc6032c38b8b8d0f0205dc53340b98d96295c3ab80cb116a22ec3f588610a2a2ecc00780f31426029c6a083ad051e066c29540998d96032c000854f14ae155c6828c030a520094285868f1ca229bc40787410bde27fc0038a670082279c65b88b711761fec430800f0196029c4f386df1de60a02007c00f14ad01063658a570e8201046c98c44800f1b2c4ff8a570e82083c01280cb08020ffc00380411eee0fe469a860109161fac72f899311ce21740b440418d96295c06588b511761fac430851501e60c54053800f9326239c5d54007804a0ffc36589ff11da1b244f3812b196e) (ReplayFast.packedGroup 6 0xc0418c87090e0e27bc07a8337196e36d445a88bb133623cc3e9886102da0bac28785a88083032c007812b013e00040778a5101963abc0048a831ca22a2c5af8a5f0ad6389439a8a75143621bc58d8a07001e266c47980c713aa010444040c781960b147e7828b180602a4049cb510e2501065cf87fb0002281c0b68a8b0ad623e404f89d51ac201fc1578041117622f405988610f32088c215816906e20dd410a81588013003c757800101de294406580090126297c0768e2315f2281c08f899b018e14a460187091f9e2754090c1af17dd031e0008eaf001203b457c8093023e1a3c07780cb0e263ae44058301018e286c67886dd1085031e000800901de29440498a5f14ea048475780ed15f2281c08f899b09be031a08fc0cb1d5e03b471180010126297c090800f14d629d404f83fd1b6a290403181011da2286c54c8479078e2f0455e81488203029c601870902e503b60498009001e3abc06580ed059a19ec3b2812681db18ac000809314be04840078a6b1d5e03bc5288a75013e032c50380ed014e0b4c6da8df11482018c6018ed114362a6423c83c7158e212441f879b111a217c1f183a516ee0c242d640ed8002281c07683dd0126002400780ef14a21b6c000868f038a04047a140ed8002266c0498a5f001204840778a5114ea286c47980c7816a217c41f8ac717dd02d623c81cc8127002475780010196368470c80c71a0a047c503400982421a3c0078eaf000203bc5288a75013e032c54586670012153c0638a0701260f74472860314820ea42728db5094a15444cd8047016a1c4c141828701da07941228d62816b110c6828059033a3f3c11389d503c60abc0d08728812700047578009018e281c065854f0b4629d454586670242003c53580ef14a223e404f83fd143613cc768899b016a18ac0978d0502c60eb40498a4107520e0c034820f033a3f3c3268221030a27546b08a7d07ae1c7c5bf840308020ffc4f788b5079e09e43e988270696304a049c6670af235a445b88b911762e7c04988a282c71294065412f8196153c279810c816b153c75c83b11a95024e1ca844f111a199c34e80930d360984212847b107620f441281db02b20f3c07b8161067e02d43d64009800229d4545866702421a3c00781c514d63abc0778a5111f2027c065849914be15ac38e88b7116a22e44338b9f0fd621dc4468b4b114618f42278009140e1e040bb8e2314fa18ac6168ae70d6a2de404981eb030e0d4c1c985c5032206541eb8cb113dd00260078eaf064604e47578323000229d45458a6b0cce04840778a5114be15ac38e88b7173e228c1ca844f169622e444688b510ee003c04f80cb025e1c4c3158b790126286c036864b19e229f42ce8008825f032c2ab806c82431a3c757800102422a2c7728745018e297a090c0cb1d5e1cd4711800f0002048450382cd018e2c8c093c547103104860658eaf0e6a1a3c711836703ee153c304811f8886000475780cb1b420c644f7854f0dba1abc25284bf09ca00044cd89d51d5e03bc5288a41024214444b340c7819601ee2a787e8801f00044dc8eaf01de2944065807b0dba2a2c36f8a410af2003c29485570a9e341452f848b133623640638a071efe05b42d4811390ba216c3f58b071a6a32dc4f740c78dbe032c757854f0aae341424588d900021b7454580ef14a229042bc8a75013e0ff458d89851d4e2a0c25180690cce37141cf400f80022a2c0778a51148215e45358eaf14ea23e404f80cb018e2c6c19187e9164635bc54183b70e6a266c333800f0df62efc3a980b501620e5408940c7800229045458eaf01de294453a809f0196281c0638a831dca199c4728629143618ac7118eb903121e02063c001140e2a2c0778a51148215e45358eaf14ea027c0658b5f1c4a0edc7bf800f08fe031c0d280f50e0e19140978a7d080619bc00440f59d5e2d7c0008a8b14ea0ff40658eb9101603f44f783371e81031e00080ef14a215e47578a75013e0ff406586810f26286c53e80fd0c8a3ae203dc00113723abc0778a5114ea032c4ea81ab00f6300c0638a831ca22d7c58d8a8b14be049c503863b00a1031e0658eaf00f6300c0008a75137227540d583fd018e2a2c33d8a07023e197432f8a7d02ee18843b187071576049c05480f4823f098c00089d514d63abc53a809f175218744398b9f0b8620044458ecb1f821cd45f989ee818f000453a81ab14d6199c5a5887315b6200445c80c7129a281a063ceaf00020ff406587e91646043c5c3407b800227544dc8a6b1d5e03bc5288a75019605d452f807b02c6281c58d8a83018e2b6c45c811f12062a2a08fc67b023e2be20b1c00114ea3abc53589d502ea297c0d580ef14a2032c15680511516394454180c710e61f8c40085eb1f8206445fb89ee818f000453a81ab013e0ff4063407b800229d47578a6b137227540ba8a5f00ae06ac04f83fd0196029c4cd82b300f62a2c7288a8302c6281c170817910e6031e5d480c70cba22ca0bcca7513aa06ac3f1880110ea3f040c88d7d13dd058e0658eaf1ca20004053899b14be03bc528809f0b2a031c43886db0f6a0eac520407b800229d40d580ef14a2027c1fe80cb0ad6058c0288adb140e22e458d8a830cce01ea0bac0cb0a9e2d7c3f48bd11506281c7768a8a82c72ea4638865d116629f2093c09f0002)))) (q (q (q (ReplayFast.packedGroup 6 0x3ec13c822307460efc1cb417f916a046a081c07904f61d842ae8e250111003e03c8e5b12fa159c0a187e714ce29944c983cb0c6618c41e6800e81ff139c2534079842a082c31681e8800f13743ad84790a4e001c331802e801318cc318816b001205640bf403d89ba1d6c2f986e9113e21840058165020614a423c8527006a11cc4508799112a1e4444e888d0e2e396c1e1832d05aa0d1c11f8690803311e426e875906721a6c350825d00320f14156856d043e1e8403c80ff02da10bc01e40798b5e10c429882c8803311e43ac86a104ba085c19c84dd07c60f842178079001616bc2b685690a620062156c4790b5a11cc07f42698a02084c156823684cb099413440df8396037a05ac75d01690a7611d829c859f153c167431780ae373a18ac56100650a963b282a48623142c44341178a16045a187c50b083d0c36285841c8617142c20c43098a16108208cc50b02310c16285859680d7149403543038a3e01aa17fc52100d50426084806a85f3104403542f78a9601aa085c10b00d50bc62a2806a85df102c03542e38a9201aa170c59100d50b7e2c2806a85bb160c03542db8a7e01aa16bc58d00d50b4620b806a84cf103c035418f8d1e063a06fc267103902d626f80b48137037c04d429d853a167a167c705103104463ad8110856f02843e640e789e6039a017c757005d040e2f9810280b71fdc02d402b906200aa159c05706290abe27383f0854b0c8c3c641ff8eca151a0f2c1e503fd037e06f81e8805300a4105429f8aae33c214ece3f04050a6e47381e8852f050c3658e8a843302a40ee4003800608620eac00303a9018e0018062821f000c087404180060102148c0030701049e0018126850b000c1db428380063b92140c0030bcd09fe00184ce84fb000c5b041f7800607da13dc0031f1909de0018fc084eb000c6b0426b8006164a133c0031cfd096e0018e688143000c050425780063ab2128c0031de9093600189088497000c5d84249800639e2123c003153109160018e828487000c6764241800623ca11dc00311b108e600182e0846f000c4dc42358006297a118c00311f108be0018a06844b000c3c04215800629f2109c00313a9082e0018a82840f000c50d420580061422101c003148107fe00184c483f7000c4cd41f980061b820fac00314e907b6001860283d3000c53541e7800618120f2c00311b200cc54c41dd894e12ac2738d6a839b0ff428b41cb8006389c4ea88eb140d071e0018aa3140d06f62eb8680836f09e428c4035806a01aa0d9cf6f13fd03fe0b580fe83630f1c0a4411583de04520d7c179116906b62d385a908f213ba0d5c46908ba16e2086c4450219069e4428404829305243f941a59e1a0cec7bd8df6832f09fc4f7406780ce2a2a029c40307fe014a0cac6651915022e0ac8d9c80470cdc011836d02b2084417440058662225c44a88a10fa62afc3cc8b6d05d20bac1b8836f0422022c002418b8bea073a0c4c30d051e0a2c166819e80a301441e841058ab204120b8c3f702e102be3c88cc7078e220c25b86690689021663180b3015e0212035c00300d62942021cb1d02e100ce01984fb00863b420bfc665044505ee4e680031a3105e63f581758002144a0b4c7351c49058e7cc87c082b70004309406180c21fd20a4cb01188105163688c62825f000448540d781ae283a06cc33700eb00046ee4029940a0ac44e9402597c200943828abb0c9602a401484ab076a004c0368816804b04cc1918be10e6a04bc2ca858b1c422c6c305849b0e2603d46018075043a07ec27f81c3028a23cc02384891d5a009479888b7165e049c49e86e8804b28d406c8024828b0b3c7d9413994221a0c52c4127840a27ba06ccc7f024e109a03acb1b0b16165419187130ab2300c6b78139028a261424d813317c21cd4710860b0c461b8432e8ead004b00940518a5e804b23cc29480251506286c53a899b14a215ac03a40258dfe1b2c53480d9149223b4509802511fd051631186271c0e118c0bf801504d6092414283848273165458d86230c4e3b146744133864616542c58be11c422c6c09981391d06300c1008c4507ae0dec09b88f482732f8455d864b161602a4036837b17ee25e46c441338a8a00340858754825f388458d85e6824f199c276411f8d96037a089c55916a104162ab8c030a8a38346658f1081eb155c601854503fe081a077c4590996028e3658a568087010c16980a3092903b63d0821e81bb01cc03780bc80831d94387804d01de00d40208c0d0a8e0372020c7650e221c3c02680ed01de0d444ea832f14fa29d401a8a83181a037440c82ab00820b344dc40ed81da03be6d080ca81db1d940998a7d150629d432f803514a2297c16782c3059a266c4ea89b90bbe2ea443887b507562fba026c7650099028677380a11e15031e15985411746320a04fcb6b0481026676784c280a320a410f400180060002025c1ab0d01010613d8dba801f15ec025400982d605941884001800203bc5288a7511f20ff40658eaf001e00245418e5116be389458d8a8b14be1cd4503856b008203f468281391336056c0b68a4109ce1b7c082814513aa3584054871300fe0abc02c8529116a22f4028820f02261fac3cc81b301321452020c00101de29440658eaf00122a0c7288a8b16be297c2b58b1b140e389439a800f0082) (ReplayFast.packedGroup 6 0x1d460180d10512066402180b501ce1c4c02a8b5101fb1b74069c2250e2102d6014822f03f60ae411b80751806003410a81f503d20aac10385d701a62d4407e8711016a019c11282db03c903f60fd81f503d2081c2eb8197018a02d601a8da10169034e014822f0572053c11b40d1805207ec18c819701a603441d886dd0189034e18c819700aa00a411781f50c562fa455d820b042a197c36e80d900cd034618c8197050e0c0402a82ab005208bc0fd82b9046e00dc03a8c0301a2034c36e8067018a0cdc14f820301ce08d40318b47117622f443087990b5a0dcc2368259088e1c3411285ff03be1b040dd81b908c601a4206868c818b08bc0338337018a07dc10140c580ce081c01b81f501a606c40da4037845e00a40948037046e0ae40fd8851014e122c27d82291a0a300c0624037825207a41178029055601d46018ed10dba019c36f824d040602a40738059047600dc13482250c9e03f438985bb04ce08fa134c71115c20c6410f424d85163cbc255412980521b74014812905c907de36f80288397096c08b407586523f3a001c215003e000c03a412980ce07a41178029055612bc0da8579006e12fc123827f0a9e158442880a7036e122c256823712f2065c6828ccf196e110c5af88b90c4e082c446824d00fa2d0a01bc0370d5a0cbc19b819706320bec1458289025204dc0068002836b019c25781e9045e0aac17881b50152029c0fd82b9046e072c5af820b03ca065c10f833707fa3b8c10a800d04ce34120f2c0a905e20c641f2826d0e220ce402c8439075e16c418141cb814e0bc4102826b199e087c03583e50bc6202a0dac2f1095e019c10381e905560a2c25384ab1a0a333c221806b06061c340ab85b3036a08d431080e480530aac0e580a704d236d418a86af06aa07940b98c030956333c0b4835d045e084c1018197052a0cc4014806706ae1ab40a9806a80530d7414a81cb04d236d418a820704061abc11a80a702e6300c25583a103ca0ac472884b3005221244178bd303e905a60b481f6852b072c1348db5062a1abc0f282b106ba07a41098203040e0a540de81f482e70ca40b9435d9542071a158c06303a60ac43db43578e2e0aac0e5835504d21abc6da8315014e071c55081e9042608d40318203040e1f7445a87d3032e0a340b98c030e221c4c112864501c90a361808d051826155c07984ab075e0a340cc809486ab0c64686426984d22a74117435185e21abc768822504d6388c22186088593000c6e081f482cf059c164412f894e12ac2d984350605006600c81430dd2225c43b86cb14d2299c532812f0c563b4c70c8a8e803300d40518e3911aa3f7412081430dd22274417889f0f8a006c430888d00321b2c3f340b5846a08bc1058215003e07d40fd82070cbe2de4444889110ee218405a890a826b195c02c8c03094e04d4389434785e2168c38b8565068e0c8c112434f9dd22c5c178834f06a22c44390871f0aca0c0c133825486a33ba43908b170aca0d421a9cccf09550d46178871305fe0c0c7748351001a0b4409481dd1a610d467748e32869f0bc47748717044a2d4c1a3c70d0e2208b418182ff15c23f421a2c735092602820f0c437061d077e0ef81e10bfe011a19cce1f00d10cd63a28bd8865b159418142df821a2c42132c43f0921020616f830280c315dc2ba871b0d42085c040806104c90c7e1338302863b042c035415b916a21dc0ad42db897e139416d431b8dba019a16dc4c7040509ee16f85b884db0b6c4054079843609b40aa401f8196007c315827b1aae01e200fc01f03d10c2636d806685ef144c65c85a884f3081c11a82310406091c663847304f10b9636f820285ab0bdc16a42e18dbe081216bc3fd06050b561718058855b0bf4679858884b701bc2c4805a802b0b8416b801482ff1c3c38682e31621007e2ae827b00f2022458d801e8207055c08c401f84f6022410a810300ce01e4315822f0542007c1788713060205fc0cb833703ea2bfc45a87d3047e12ac0e0806b01e6096a11fc067045e065c19b82a1042a07d457f88b50fa60c0410f81f3094a08fc17f84610976159425f8067066e08540fa8aff117a1e6411a820301ba0394346820709f607ec0b68ca706e62b3c15c825908da08dc2ff86c0847f065c18080f305d5087e1818f2300d507ce5f68beb1ea20bfa0e0c4351d7105fe178880a81cb08540fa8003038203920acc4fb166903de40d81f4803f0a8413d8089020608d4315815902fe007c033856b045e0cf439288b50fd603dc0ba41b78632122a07bc1b7032d007e0bf827b011205640cb82350206019c150862b003e06dc10a856b0e3a22d43f584010a25007e0bf808902b2065c11a810300ce15ac150822f04f6085431c86370c5a08c431581f5184222dc45a88bb173e1fac43081b706ae007c71881f3011611f441d81db01ee145200fc16b02ca007a0f9c5d707be17220dbc529101505fe081800300cd056611a810300ce08bc0bf80010206019c1178337046a15ac1508231042a18dc31c823f0e4a22dc43b87eb0fa609ec03c862b0c32144c0f881f30a5214c40db85190e2605641c880fb05ca088c10f84491a0a081c18480fc847f1fac2b586710ce6183411f853102b2088c07d8518847f19c4339860d0a2e03ec07c801e843f18dc31c815905d20bac30781f103e6)) (q (ReplayFast.packedGroup 6 0x5dc03382250c8a1c4c29482f10ad61b7c11d804a8077000c01f822f005200ec028854f0e260034326864b01520a3c14582c5033e020e0098dea80a305dc36e82248077081c24581fb00ca394432282350482019c389816d0a520bc4601856b1f9e16a411b885f10b600ec3e18b0701b6046c3908097032e0cbc3a5403f80061b74117801f007e153c11a800318060ca4028820b1f9e075411b826305e20854033856b1859014601f854f046a08bc0018c030652122c0fd816d042a0bc42948e5100ce15ac04183dd016e080c11d85810b520bdc42f885b0806100441f8b0718821b141fc8050816f1b7c0014083846a0904025c5a902f2217201fc03f000608bc025808306520cac073822f000600fc025808303d20c640cb82070dbe1b74101822f00ce01f45e588b7173e0b22045c1991dbd020e6d0806700fa007c10a80b703d23684033807d042a082c3cf8075046e2d0c0418889065e21dc78d8d8880eb368416280751dbe06641458339037e096c08b81e480972d7c01fc01f042a000c11a803f014e122c6618d050406048c103804b0252082a025c04b03d100fe014822f046a07ec01f80d90632022c03386dd00050366001803f01f902de06c81968117065c180820b00fa329c4088b070e4615ac1a3403f83f608d411780291ca2019c01f808b06020c646828197053e0cdc6538fdf0405022e01f81e907ba3944033868f046a08bc0fd816d042a000c11887130ca22d44327811d01520a3c14582c5046e067c4bc801303ba080c031823b0116065c6ba83270d6202da045ccb7116e22e445d883f0326218421585ad0ade022a05bc30705fa3624085832f061e0c1456a8148807f08547288067046a08bc0fd816d005200fc1808319032e0cdc07b403f840e07a401f82030097394403380e5046900fe00187130ca22d440548219051e0a2c0098d508007012c35780030096153c01f84f302e202dc062c3290656039a05bc00d01520a3c1458199047100fe0fd800302ee012c3b1827500ce153c01f8213040e0314054800d15760c646828287020e080c12180b70d5a0456133821e820f13942528043199e18841298e0702fa06aa062c2070ec6019c2a783a90406090c05b86ad19b212ac2d98ccf0605012e01f820b000605dc109822f044a03140258c030ab21c24080823703aa098c4b78191043a07d430e865d1bdd012e05382350416330c101804b1a0a048c103803509560e840fa8ac7197e2f4a025ced1014e330c03182130502091c10380a71986080c09581f5009608da062c03f000605dc1128035046a082c109822f03f603142948120818b00fc0018177044a084c117807f032e1b6c0fd82030476018c4b340bb801a02a425386db040901fe18c880b00ba0034326864b034e060c05482390276075c0cc81070bc612ac36d83ad040900fe00181770c16084c117802900ca3944322823500ce09d401f80a7017614a41788c030e12040403f856b046e22dc45a87fb0fd6031413b8196818b080415988fd01e6073470040bb814e08d4109880b1d721c4c661819702460c0410180631712051445b88b5117622f405d87fb107e1f4c43087990532304c174837106de061c0b5821104f204fa01fce5104ea019c0018065046a1914109822f005207ec062803e81db191407a81770e12300c7d3824b026e0a4201fc21310163ae438981970602329c40988110fa62c1c175807f01e6099c0354003842600a410a801f0006019c01a8e51007e153c70c8da1005a1d8c46e879f060234142118443087e035405387e481ab08bc198823103f633dc27284f30406081c5b787f900020d7c3e988770c2e0f0408a82ea807f000c0338e510416007c10a81e9042608bc014823501aa300c194813d019e029c0b9823703aa098c0a783dd09f625bc25481910742171443488650fc61e6444481cf0f462f940ca803f08e203b20a7c20b046e098c0ea8213040e2ddc4458b9f1b7607d209ec0d50a5208d400180671ca2082c01a8213045e04840fd40d58006019c728801f042a1e7c06a80a7027a048c18b8058827b396410182351ca2082c1038129977607d206ac00300ce39443cf8235041600d4109822f03f605b4094820300c60eac3a4884d08f21eec10380d5012e0c5c02c83b1095504a60018308818b14a4178807f0ad606ba060c5d903e9000e109822f0676000a05ec8c91c0100de5a88224805300dc09480c50aae04f402a80290556214405381b7091639640a78199095610d41d780c1012a04c407481d105521b745788361023202f4181414f806e071c15d86cb1361048e1d88122827b1abc01b813d057a2a8a09ec0d1006d04a655182bd01a31b2c4c940c5806e00a41558d0509160a2c14480a900b206740b140bf81522d4201bc0290dba00dc15080b596be0a0a01bc029055600dc05680b510a2029c24582291a0a300c6618203017e252415486dd065e3cd40ac81f500ce08d44238206817f02d40538029091621441148c031986080c1958d05036e033c01b80ad052607147688199058212ac40183af0f7e021c04a80bf027a046401a81b4816b08bc01482ab03f60ae411b8075016a341402c80a9051502d61558029045e07ec15c823700ea300c05a828b049a12ac25383190886065c0628e1905c102d602a82ab005208bc0fd82b9046e) (ReplayFast.packedGroup 6 0x3c4402d83071f360c44241827a802700a4001854f028e006427981710152039c009805703fa3c4402d8155062201cc20d83030286159408f8eab0dd22c246b24019806e300c0138019000600a472882810a9e1b6c12386e9113a2b6c053817309160202013c0190dba009c0388036804f006436e86db008d006601b8c03003219340bb85570ab20bc42a780030052089401380a7091605cc1c38055010a394c667885912dd021624e824701f9015662282010566016c0558117061602f2013c019006e009c02a86df006e009c038c0bf18050156601864d0a9e08142548ccf054621641474027803200dc01386df006e0064601864d01ea01a41c8854f048205dc11282f10a52000c01480ed093a00fc44a889f160e2afc3e288610036015408d8b17049e16a202ac49d14c626444e589e5054e296422b8084804f300c2ac81770a9e089432680f500d202dc038802704821a3c30582f10a52000c014805500de00fc1ec8897073e1fac1fe8512816f23244978def082618ba02ac24114c628444fe8a371322295c2f68dfb0af2160444a87911b52097a00cc0550db600dc02a8e510032029c60181730916155c2a78497050215641788529000600a412386e9113a225444f8adb157e1e4443080a3016e1df46648d491a563e0a05bc2b30e9634541ac835b0e5a1cbc08b81e108d60ef472d8458803300dc2a7824100aa394400180290032071a023c003005200dc72882810a9e0904374889f10c2225455f804705e214a405b8121019a06b42b380d703a502de728855918060bc40828b81026e01a412581ed0386078c10d82fd1b120d6c08b4055806e155c2ac8c0305e2153c294800300520154053848b02e60e1c05b8e53076a02ec05180d9038e166471c40d9893a22545838abf162e212a05dc1d703960aca05bc387048e1ba444b88950fd62c1c05b849d01c902de159874b01e60cbc06d8a6300de1452052c6cb036501e63908a6280ab00dc2a78c0300f23f3c17880550dbe01e202ac0290482000c1c386e9112a1e4444e8adb0176015203cc0370a9e0bc4001802900f2029405b40bf851e066c05f40a58aae300c08280d880f300a400180370a9e0bc405b80370052000c2a782f1048204340898047180614a403c813702ba00fc0c68895014a2c1c051811b0d72282c270899e823715ac755410d8502095c374889d112a22345838d650ad6325436689cb034a1c7a05fc0bf051d037e53180b313f903660eb80bf833a0a42037c5670ad6291202ac563027100de01b805500de00dc38986450502000c01480551b42396412386e9112a1e4401a80a301771b2c041ca1314722b1c532406f9b4202ea02ac0370e26191400680a900aa05dc112806f051e0a2c1628083102d01be01b871302ee1914112800d01520ea40fc4037806e1b7401b86db006e39441408da1000600a412386e9113a2b6c037812b01031b2c70b406f8502091c374889f0f8a01bc04b86cb01bd01de1288077116e2cbc06c4077996e323438e403b8102043201bc0370dbe1c4c3888037091600ec03780bf044900ee12b8003005200dc245827f16be0a043748895160e00ec03b810d940627e46938a0480ef00dc01d80030052122c13f8b5f05021ba444a8b07113a223403b8081810228f451f8b3f13c102062bc87f3196e2f3c69389ec80ef1c4c5af879f0c5601d412a8d69147a28fc51d8077135500ee0018029091609fc3898b5f05021ba444a8b07112e21dc3cf862b0e2200ec0408d6b095616c410f806905fe10e46d3807108350206040830300d6055c5b8408187fa09547198613179d00ee3898b5f0f3e1c4401d8d6b0b620c0c5728d89065e38ca01dc71316be1e7c3888013188600ec18382f504420c0c2d985e280770be40404037807600dc0e3800300521c4c5af879f0d5e095c140827f0dd222545838abf021a35942b2811b06062b9408e412187d227b208ec10d11e2047469d8fd4823b266434989d2823715e46b2410d947a271c51f833b1a7503f637480f7912a2c1c072ceab01b72c5c3f98a368077000c01d8eaa80971b2c60f403b806e1c4c388822516a219441238003005209ac6678d6b014600fc009803b112a2c1c025832d1e5501be10284a6806f000c01b806f1d55036637486cb1326138c509406f8006396427284a5075202a404f80470e2604346b58135002608ac113824b03da078c0d081c3052e01cc037856504ca3842059c2410146127458b856b116e22d445d827d0f861fec3f5886100361b2c0ba8993142627340d989e70a5a11bc5fc80b306e20dd41a58233044502de120803f112a2c1c12b804b893a2c5c2b1843c806f000c72c824100521c443898225006e2d443278651199e0ed400980a31d5600ec24e803f112a2c1c7958b17065900fe1bc86e8807706fc18e80f30ad61ae445a87eb0002146201bc4ab094a02a42728036800700a41178003007e05dc01d83191a0a1c24383804b0dba34140bb870902b207ec14f82030632065c19583290602019c02880e70469014619b8f27168d012e36e817700ce012c03286df00a2214405384f7095a333c42c40518406082c10381fb03ea20d4133821f025d012e0cb8067066e08d436f8203040e211c0fa403b807e00ec025854f09e61544006404b80061b74001848b03f608bc11a816d007e))) (q (q (ReplayFast.packedGroup 6 0x25f466383c30055008e44a88a1160e1e6400e80db1c8e0dc200dc557006e0454253401980260cac19480e716be004c18c80030036082400c401d931e261c139899e802f0cfc19e8337044627843f688e10162005a00dc6df002900660098d050502108c1808003005209fc3748895113e228458387c50f32006c00c801d007200ec0118a0b0fe627e2011c36f00460dc201dc6e9112a2c1c22b82568073263c3f9899e804705840b3401d950e1fcc51f4019803238cc12b4015803a005472880131a0a0c64001802900460a7c01a80a30d9628e42b3809a80470c040138022806723144f64023838e090414086e911421e6401180a2804f1b2c1794023814a0dc200ec0151ca200d40098d050aae108c19583190602000c0148763006205dc315843f018a237467b817b050212fc27286e9112e227444a88650fa621dc56d8abf003a04847e682e905d62b040f781f101f603e41a6815103b6198c30940158026341400180270076009c0098319093a0c0400180290072009c120802302ee08940098d050c960c6424e855706560c04001802904ce087c181806b0956129c2b2815701e610ec10280bd1b4e00540f5829104e2174401f889711421f4c3cc82e70096071c1768f5506e1009e009832b0652039c009802300320194682864b0aae0cac18c800300520a0401383a9050e041a013c49d04fe1ba444a8b07157e048401387f30bb628ea013ca0b133e00cc4ec40199a0a155c18c8267043e0062011c0131a0a000c013802300770a7c01d403981be014c01c80b3038d014e12086e901a222545838b17143e044450540238052000c00983191a0a009c211830106f2090401f889f0f8a006c4508799112a2c1c44b87d3093a028c011804b943e282c088899e80471c7c3988f9706de0dc40b580228073287c2f68a6e806f00dc2534027802603145af8026806727cc5b78a44804f004c18c849d1a0a155c180800300520a0401384e5094a10ec12b80771c66159445e85b90f32057c1b881c6804f0a0413f80570dd100662ab84ab025e110c7114013800600a400c8013004e029c24584fb051e04ac0c88979009639446d080330a52300c2ac819b09520eb436d81d5006a03bc3748897112a1fac55f879100721cac6a4897d015a025407988ca8073075407786e9113a1e5402e82fd0302054c07586cb007229a44d8820d0315012e01380190256004c053828f12f213ec2458177000600a402d80330a9e0bc460185590aae08940cd84a900aa0eb463b804b018602540818119097a052c1ce404b81de1ba444a8b07157e036c425403380323b44013c0330dba00a400180270a9e004c0198c031f9e021444f8861112a2c1c44b87eb02ee0bc429482250dbe0204045857900e6144c32e83fd1a3d00ce0138c03017e009c2a780030052025c0198e510db6012a019c013004e05dc178854f0a52000c11280ed093a1b2c52b8a6f013e2c5a013c0270dba009c6d080130e261914001802900fe1b6c142817b02861b2c374899314720bcc6d58894804f004c00680a90e2619140bb8019004e0892009c019000600a400980351ca2368403880a7091613ec019896f0322024c2948c03041e066c25483ad010e1b6c05181d501de1ba43658897113a228447689ff14ce28e44e68a69136208343f587950f32232c2b381c91592144c0d180528127029c0ac8aeb0e2501c600986dd0126004c728801900e21c4c25583b1017e195a049c0130db6004c36e80131b42000c7288029012e012e11d81431799004e0018013091604ac12b8c770095016e1978d890939004e009805b1806024c36f80be8127016c60182f10a52006400980270006024c7e7808b047600043658a571cfa06cc17b40938076000a02dc013003203fc02d40739ad21c742b58a3680b70064009802700b6000c01481f905160b1404280a31d561b2c44a806f18c2315202dc0190026009c001802900e612ac1d6828f008a042c0848199010a3aac365889514ce399c7638a64808b01ac5f682fe804f153c27984a68027004c36f8019004e004c022852905e2024c001809d04ae016c04fc8b50fd61b2c0ba856b14ad027625182f1053e041409b824b00d217fc1ea82af090a0c341cf4093803202a414f80590006095c051856b0171021663b86e900eb1b2c14d405b8022333452d4045815201cc013c0a90032004c14f805909ce153c0b88027008a1b7c04f80030a9e3aac24e825500021b2c53380e11bb901160fe8f1100b60c42013c54f198a0a7c02c84e705ba00dc0138f11060603241378bea802700640018029002608ec0fc80750a520bc460184a3093e3f3c022808b010a024c37485d10d96071c1fd8a571cfa279c2368506812722545838046810b000c00980750a520bc40fc8c031f9e022c11d802901e2225c44a889f0fd62c1c43080850101022e5318a0b14de267c4de806f124d021606d85791a65020651b806f053901d6054801300e7024c06940479e56036c79081d280771b2c12b8993013a28e2009c019000600a42a784f302e2004c01b811f008e2d7c04581d50dd22254583803b04ad015e44a8b070d96023a023c0190a9e13cc0018013006e3aac12485790d96026a01bc21f03e61292009c0190a9e13cc0b880a91016051c0098075008a009c32b8443087e079c1fd402783fa) (ReplayFast.packedGroup 6 0x3f3c036887910f606646018b9f1172010c6e08687040e13cc11a40078196003c38b81e9002e000c00a800d000e192c036400785e2000c3898b1104ce001c1d8844708b60762006c017001e000c065858b00c62f8439a820b03ea002c1658203111e22d43f5817506462c2c006400b801e002c033801b801e000c19180408017003c10581f5003608540f480170406032c0058235003a1a1a005c00f0416084c00187730016153c2bc8c9b032e130c00ec001004e22d200dc00f0006006c02680668037005c00781e9002a032c38b801c802b003c0fa82030416000c10380250112005411a8063074d005e00b80030ee20c8c4748b02803305fc3288b5105aa2c3a00bc003001e0c8c02080170142019c00c801f042a01f406581430036008600781e9046a082c103802116f2043c44483fd004f21dc2f8402183d2082c10382810669006600180cb0036009200bc0cb09ca005a007c003001e19ec26080cb004e000c007859503fe006415582c311aa1b2c52b8a65139a1f9c4d8875700420212013c003001e0a9457c82cd004e053402c40278006003c33d82cd064100660018af90cf607fc1674015864a000a007c00f04ad0036294800c801f23540018323002a003c24580ca801f009c00a80110142003c0ea86cb0536264c53389b1057e1ba444a8b07171a1b7c73e400f804e005400182c3130a0c8c00880a11f9e1b2c4768a5705363c5453381430dbe39f451c8b8d116e22d445c88bb0196000441f8b9f10ee2234430806d0672300c309800f00320bbc10f4027802a004405080270d960a6c4c9802903aa26c436f82bf14ca39f437486671b0900a600a8003130a0c8c7e780cb0152300c006402780060c8c00a848b1521008e001832301520bc4006401980060b2c18983491012307408583851f92016412c82e301c21a7200ac8d50046005400880a100061b2c52b89cd00323c5404788b711722cbc446832300be0a045098a9109ba00bc374862b056a2bdc38981011361006600a800300be00645484023800600547b28a90802b23540118015127a004436589cd0536279c1a0808c8047235454f8023002a24f40ea801101421b2c533829b13621ba444e8adb1b762992011c0cb0266000a00ac0cb002201d400a801d83f2006e001829f00d900560018025002900660128002802b0a0400880a111aa00543658efb0dd1005614081c5002202840018367112e227444a8877111a2c1c00c890f011e006c1a7856b00c231bc178801480370adc4f24019912a2c1c44e888d00060b3419180a116720b640718c03055a096c0c480691616091408b862b04aa004c0c740178a9e000c3b9849305be1c32008c011019500565c685f10aca0b5a009cb8d1a76159419783031be62b2a008c07b0005002e00187730a9e326c2c5817f092608b45658b11043e1be2001c0030195001670e8319000a2d44784812d055900262b2800785c60c7a002c3190e1d000e00186dd0009000e00181690a9e1cd40bb8029000a00d47288da1005a1abc01886090ab60c0446e862b087e108c0bd800701aa0852003c1c70eb22352002c003016a05a2001c0050dba000c01480131a0a155c00a8159000a39441408e590d5e091c374889f10c222543c88abf113a223444b87eb006a033c2118319000e235c4ed89f913ea28144fe81d31382396c23c8cb1001605041e1816f06ca08f410b4007800600a40098d050aae00540ac80051ca20a0472c86af048e1ba444e8adb112a0c6418080070c1600442f080330012271c19889e080131e4401a856700120cc446789c3158e00f2008c003002634142ab80151cb2116401480130602000c6828557002a05640028e510502396435782470dd222843cc837106de22543c880350846028c0b581651cb63a3412e82610d96397c1e18a12801300d42b388d313da26fc4ee80af0079001e0138e5908b205641408e59048e1ba4450879906e2227c43088950f2222744468b2f006a108c05185671cb6059436588ed142629a453383c30012001a002c1c7002634142ab801502b2029c18c800510a20044325835310b100460148003002634142ab801502b2396400b8247000a00fc44a8791160e0b1c18c801901ee0cbc00d806f0022291465b89e0802301bc3ec80ad05520684008808314f206f450f401b94c60cdc4f24019802a00141638851002e004c68285571cb20564053832b06320d44255864f0382011418181311b7e03745ff80e905520744024400580260c6424e8d050aae00540ac80031cb2005c12380a70052001412b80db116e22d441f8b2f0fa61ba41c386cb05a6295c51c89cd13ce1f64056828c800b004c6828557002a05640018e59002e091c053842306320c0401483510956193c0e083030aca00fc24e8895160e01e4483890113b200144f940178d5e005600a86dd0032004c6828017053e0c6418080030052071c36582571326295c51c805113cd005e00a86df003209040098d050aae108c18c8301000600a41028043030a006c01f8895160e1e4401d860b002e27d4505898913fa276c4fc81d301b60d0c4be857f198e00aa00bc8950f222c1c44b87eb0482008c00e803900e60cdc00b84551882278201dc895160e00ec0238a0a807722543c88b07030a0904011801d008e00e64f98a1f148a298c19985671cb6)) (q (ReplayFast.packedGroup 3 0x31c2738202801b000c58d801a800b003410a81e9046a019c2b580050416028400e8b8c800b002c1098001046e00140cb82350ad6030404c81f4801b032c0018b1b001d0016001804f0ee20012005c00300160b0c065800306461dc46b78b0b0249002e00d800f03d208d410580670016085400e868705c9002e00780670002000c4c280a103d2075410581f50cce0b940018323046a000411b84af0ae21c7445b883f173e06a466883cb0cea032c6b78023047607ec01588e0800f000c3b880188003032c0008b1b00050006007800b0636002c00781f503d2005c101820b0006199c0658007042a00042f8832309fe) (q (ReplayFast.packedGroup 2 0x4400180cb001a001458d800f046a019c00080630ad60024087802305e23ae416881dc8003032c0068003000a2c6c00780a10266002c0008126800b032c00680030646002c0008005000e0bc41a2800f041607543898213003e085403386611ade00840fd801502b6004a00ac215000208dc1788197006e) (ReplayFast.packedGroup 0 0x122)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2195390 : (runProg 6 (evenMask 217) (s2195390,get4 s2195390 0) p2195390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h58 h90 h114 h115 h123 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2195390 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3579,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1039,(R Z4096 u115 115),Z1039,Z1039⟩,Z1866,Z2693⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3823,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1214,Z4161,Z1214,Z1214⟩,Z2040,Z2840⟩,⟨⟨(R Z602 u5 5),Z3937,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1481,Z2267,(R u58 Z3169 58)⟩,⟨⟨Z789,Z4014,Z789,Z789⟩,Z1628,Z2401,Z3315⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3632,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1093 70),Z4113,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1904 u69 69),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u90 Z457 90),Z3864,(R u90 Z457 90),(R u90 Z457 90)⟩,(R (R Z1348 u25 25) u59 59),Z2158,Z2884⟩,⟨⟨(R u6 Z642 6),Z3961,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u90 Z1519 90),(R (R Z2325 u105 105) u125 125),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z898,Z4033,Z898,Z898⟩,Z1693,Z2434,Z3353⟩⟩,⟨⟨⟨Z164,Z3708,Z164,Z164⟩,⟨Z1132,Z4129,Z1132,Z1132⟩,(R u70 Z1949 70),Z2778⟩,⟨⟨Z503,Z3900,Z503,Z503⟩,(R Z1399 u26 26),Z2224,Z2908⟩,⟨⟨(R u7 Z691 7),Z3978,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1547,Z2359,Z3270⟩,⟨⟨(R Z949 u115 115),Z4064,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1748,(R u58 Z2556 58),Z3432⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3762,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1178,Z4145,Z1178,Z1178⟩,(R u71 Z1999 71),Z2808⟩,⟨⟨Z565,Z3918,Z565,Z565⟩,Z1426,Z2242,(R u123 (R Z3050 u115 115) 123)⟩,⟨⟨Z745,Z3997,Z745,Z745⟩,Z1584,Z2379,Z3292⟩,⟨⟨Z999,Z4080,Z999,Z999⟩,Z1820,Z2655,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1051 u69 69),Z4100,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1880,(R (R Z2697 u114 114) u115 115)⟩,⟨⟨(R u1 Z370 1),Z3827,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),Z4165,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩,Z2049,(R Z2855 u115 115)⟩,⟨⟨Z613,Z3944,Z613,Z613⟩,(R Z1506 u26 26),Z2274,Z3200⟩,⟨⟨(R u65 Z821 65),Z4019,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1636,Z2412,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3645,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1100 70),(R Z4117 u115 115),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1914 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u90 Z466 90),Z3874,(R u90 Z466 90),(R u90 Z466 90)⟩,(R Z1369 u89 89),(R (R Z2167 u105 105) u122 122),Z2890⟩,⟨⟨(R u70 Z664 70),(R Z3965 u114 114),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u90 Z1525 90),Z2329,(R u123 Z3242 123)⟩,⟨⟨Z905,Z4037,Z905,Z905⟩,Z1715,Z2458,Z3376⟩⟩,⟨⟨⟨Z190,Z3721,Z190,Z190⟩,⟨(R u71 Z1146 71),(R Z4133 u114 114),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1958,Z2783⟩,⟨⟨Z521,Z3904,Z521,Z521⟩,(R u90 Z1405 90),Z2228,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z709,Z3982,Z709,Z709⟩,Z1561,Z2363,Z3274⟩,⟨⟨Z973,Z4068,Z973,Z973⟩,Z1757,(R (R Z2615 u49 49) u59 59),Z3441⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3783,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1189,(R Z4149 u114 114),Z1189,Z1189⟩,(R u71 Z2004 71),Z2812⟩,⟨⟨Z574,Z3923,Z574,Z574⟩,(R (R Z1450 u25 25) u61 61),Z2252,(R Z3077 u59 59)⟩,⟨⟨Z752,(R Z4001 u114 114),Z752,Z752⟩,Z1595,Z2384,Z3301⟩,⟨⟨Z1003,(R Z4084 u115 115),Z1003,Z1003⟩,Z1829,Z2659,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1060 6),Z4105,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1889,Z2716⟩,⟨⟨(R u65 Z399 65),Z3831,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u90 Z1321 90) u122 122),Z2060,Z2861⟩,⟨⟨Z622,Z3951,Z622,Z622⟩,Z1510,Z2291,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z845,Z4024,Z845,Z845⟩,Z1640,Z2421,Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3658,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1113 7),Z4121,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1925 6),Z2756⟩,⟨⟨Z478,Z3880,Z478,Z478⟩,Z1382,(R (R Z2191 u41 41) u59 59),Z2899⟩,⟨⟨(R u70 Z673 70),Z3969,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1535,Z2333,(R u123 Z3256 123)⟩,⟨⟨Z913,(R Z4041 u114 114),Z913,Z913⟩,Z1730,Z2464,Z3384⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3735,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1153 71),Z4137,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1973 7),Z2794⟩,⟨⟨Z533,Z3910,Z533,Z533⟩,(R u90 Z1414 90),Z2232,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u71 Z721 71),Z3989,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1567,Z2368,Z3278⟩,⟨⟨Z980,Z4072,Z980,Z980⟩,Z1769,Z2647,Z3465⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3791,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1196,(R Z4153 u115 115),Z1196,Z1196⟩,Z2019,Z2820⟩,⟨⟨Z579,(R Z3927 u115 115),Z579,Z579⟩,Z1456,Z2257,(R u123 Z3086 123)⟩,⟨⟨Z771,Z4006,Z771,Z771⟩,Z1610,Z2388,Z3305⟩,⟨⟨Z1019,Z4088,Z1019,Z1019⟩,Z1846,Z2663,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3618,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1079,Z4109,Z1079,Z1079⟩,(R Z1900 u69 69),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R Z447 u26 26),Z3860,(R Z447 u26 26),(R Z447 u26 26)⟩,(R (R Z1344 u25 25) u59 59),Z2117,Z2878⟩,⟨⟨(R Z630 u69 69),Z3957,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u90 Z1514 90),(R (R Z2302 u41 41) u61 61),Z3221⟩,⟨⟨(R u90 Z873 90),Z4028,(R u90 Z873 90),(R u90 Z873 90)⟩,(R u65 Z1670 65),Z2430,Z3339⟩⟩,⟨⟨⟨Z141,Z3670,Z141,Z141⟩,⟨(R u7 Z1122 7),(R Z4125 u114 114),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1941 70),Z2760⟩,⟨⟨Z487,Z3884,Z487,Z487⟩,Z1392,(R (R Z2196 u41 41) u59 59),Z2904⟩,⟨⟨(R u70 Z679 70),Z3974,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1540,Z2354,Z3266⟩,⟨⟨Z926,Z4045,Z926,Z926⟩,(R Z1744 u114 114),Z2483,Z3390⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3756,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1163,(R Z4141 u115 115),Z1163,Z1163⟩,(R u71 Z1988 71),(R Z2804 u114 114)⟩,⟨⟨Z552,Z3914,Z552,Z552⟩,Z1418,Z2236,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u71 Z729 71),Z3993,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1575,Z2374,Z3282⟩,⟨⟨Z990,Z4076,Z990,Z990⟩,(R Z1797 u115 115),Z2651,Z3501⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3805,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1207,(R Z4157 u115 115),Z1207,Z1207⟩,Z2028,Z2829⟩,⟨⟨Z590,Z3933,Z590,Z590⟩,(R (R Z1476 u89 89) u125 125),Z2263,Z3096⟩,⟨⟨Z778,Z4010,Z778,Z778⟩,Z1617,Z2394,Z3309⟩,⟨⟨Z1032,Z4092,Z1032,Z1032⟩,Z1850,Z2667,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3581,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1041,Z4097,Z1041,Z1041⟩,Z1869,(R (R Z2694 u114 114) u115 115)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3824,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u90 Z1307 90),Z4162,(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z2042,Z2847⟩,⟨⟨Z609,Z3938,Z609,Z609⟩,Z1483,Z2268,(R Z3182 u61 61)⟩,⟨⟨Z790,Z4015,Z790,Z790⟩,Z1629,Z2409,Z3316⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3641,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1095 70),Z4114,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1905,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u90 Z459 90),Z3866,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u123 Z1355 123),Z2161,Z2885⟩,⟨⟨(R u6 Z648 6),Z3962,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u90 Z1520 90),(R Z2326 u125 125),(R Z3235 u61 61)⟩,⟨⟨Z900,Z4034,Z900,Z900⟩,Z1696,Z2435,Z3372⟩⟩,⟨⟨⟨Z187,Z3716,Z187,Z187⟩,⟨(R u71 Z1139 71),Z4130,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1950 70),Z2779⟩,⟨⟨Z504,Z3901,Z504,Z504⟩,(R u90 Z1402 90),Z2225,Z2909⟩,⟨⟨(R u7 Z694 7),Z3979,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1549,Z2360,Z3271⟩,⟨⟨(R Z950 u115 115),Z4065,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1751,(R u58 Z2559 58),Z3434⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3763,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1181,Z4146,Z1181,Z1181⟩,(R u71 Z2000 71),Z2809⟩,⟨⟨Z567,Z3919,Z567,Z567⟩,Z1428,Z2243,Z3052⟩,⟨⟨Z746,Z3998,Z746,Z746⟩,Z1585,Z2381,Z3293⟩,⟨⟨Z1000,Z4081,Z1000,Z1000⟩,Z1824,Z2656,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3602,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1053 u69 69),Z4101,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1883,Z2700⟩,⟨⟨(R u1 Z379 1),Z3828,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),Z4166,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩,Z2051,(R Z2857 u115 115)⟩,⟨⟨Z616,Z3946,Z616,Z616⟩,(R Z1507 u26 26),Z2276,Z3204⟩,⟨⟨(R u65 Z824 65),Z4020,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1637,Z2413,Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3652,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1102 70),Z4118,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1920 6),Z2753⟩,⟨⟨Z469,Z3875,Z469,Z469⟩,Z1375,(R (R Z2168 u105 105) u122 122),Z2891⟩,⟨⟨(R u70 Z667 70),(R Z3966 u114 114),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u90 Z1526 90),Z2330,(R u123 Z3243 123)⟩,⟨⟨Z907,Z4038,Z907,Z907⟩,Z1720,Z2459,Z3378⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3722,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u71 Z1148 71),(R Z4134 u115 115),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1962 7),Z2787⟩,⟨⟨Z525,Z3905,Z525,Z525⟩,Z1406,Z2229,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u71 Z714 71),Z3985,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1562,Z2365,Z3275⟩,⟨⟨Z975,Z4069,Z975,Z975⟩,Z1760,(R (R Z2616 u49 49) u59 59),Z3443⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3784,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1191,(R Z4150 u114 114),Z1191,Z1191⟩,Z2005,Z2813⟩,⟨⟨Z575,Z3924,Z575,Z575⟩,(R (R Z1451 u25 25) u61 61),Z2253,(R u123 Z3083 123)⟩,⟨⟨Z755,(R Z4002 u114 114),Z755,Z755⟩,Z1598,Z2385,Z3302⟩,⟨⟨Z1004,Z4085,Z1004,Z1004⟩,Z1837,Z2660,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3615,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1065 6),(R Z4106 u114 114),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1890,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u65 Z405 65),Z3854,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1322,Z2061,Z2863⟩,⟨⟨Z625,Z3952,Z625,Z625⟩,Z1511,(R (R Z2297 u41 41) u61 61),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z858,(R Z4025 u114 114),Z858,Z858⟩,(R u1 Z1647 1),Z2422,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3661,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1116 7),Z4122,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1935 70),Z2757⟩,⟨⟨Z480,Z3881,Z480,Z480⟩,Z1383,(R (R Z2193 u41 41) u59 59),Z2900⟩,⟨⟨(R u70 Z674 70),Z3971,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1536,Z2340,Z3257⟩,⟨⟨Z916,(R Z4042 u115 115),Z916,Z916⟩,Z1741,Z2467,Z3385⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3737,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1155 71),Z4138,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1974 7),(R Z2800 u114 114)⟩,⟨⟨Z537,Z3911,Z537,Z537⟩,(R u90 Z1415 90),Z2233,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u71 Z723 71),Z3990,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1571,Z2369,Z3279⟩,⟨⟨Z981,Z4073,Z981,Z981⟩,Z1773,Z2648,Z3467⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3792,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1200,(R Z4154 u115 115),Z1200,Z1200⟩,Z2022,Z2821⟩,⟨⟨Z580,(R Z3928 u115 115),Z580,Z580⟩,Z1457,Z2260,(R u123 Z3087 123)⟩,⟨⟨Z772,Z4007,Z772,Z772⟩,Z1611,Z2389,Z3306⟩,⟨⟨Z1022,Z4089,Z1022,Z1022⟩,Z1847,Z2664,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3619,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1086 70),Z4110,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1901 u69 69),Z2729⟩,⟨⟨(R u90 Z450 90),Z3861,(R u90 Z450 90),(R u90 Z450 90)⟩,(R (R Z1345 u25 25) u59 59),(R Z2139 u41 41),Z2880⟩,⟨⟨(R Z631 u69 69),Z3958,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1516,Z2304,Z3231⟩,⟨⟨(R u90 Z876 90),Z4029,(R u90 Z876 90),(R u90 Z876 90)⟩,(R u65 Z1673 65),Z2431,Z3341⟩⟩,⟨⟨⟨Z161,Z3689,Z161,Z161⟩,⟨(R u7 Z1127 7),(R Z4126 u115 115),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1944 70),Z2764⟩,⟨⟨Z490,Z3885,Z490,Z490⟩,Z1393,(R u123 Z2202 123),Z2905⟩,⟨⟨Z682,Z3975,Z682,Z682⟩,Z1541,Z2356,Z3267⟩,⟨⟨Z929,Z4046,Z929,Z929⟩,(R Z1745 u114 114),Z2484,Z3405⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3758,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1167,Z4142,Z1167,Z1167⟩,(R u71 Z1993 71),(R Z2805 u114 114)⟩,⟨⟨Z553,Z3915,Z553,Z553⟩,Z1419,Z2239,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u71 Z730 71),Z3994,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1576,Z2376,Z3283⟩,⟨⟨Z994,Z4077,Z994,Z994⟩,(R Z1798 u115 115),Z2652,Z3508⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3806,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1210,Z4158,Z1210,Z1210⟩,Z2033,Z2832⟩,⟨⟨Z596,Z3934,Z596,Z596⟩,(R (R Z1477 u89 89) u125 125),Z2264,Z3097⟩,⟨⟨Z784,Z4011,Z784,Z784⟩,Z1620,Z2395,Z3310⟩,⟨⟨Z1034,Z4093,Z1034,Z1034⟩,Z1851,Z2690,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1045,Z4098,Z1045,Z1045⟩,(R Z1874 u5 5),(R (R Z2695 u114 114) u115 115)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3825,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u90 Z1309 90),Z4163,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z2043,(R Z2853 u115 115)⟩,⟨⟨Z610,Z3941,Z610,Z610⟩,Z1484,Z2269,Z3198⟩,⟨⟨Z792,Z4017,Z792,Z792⟩,Z1634,Z2410,Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3642,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1097 70),Z4115,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1909 6),(R Z2750 u125 125)⟩,⟨⟨Z460,Z3868,Z460,Z460⟩,Z1365,(R (R Z2164 u105 105) u122 122),Z2887⟩,⟨⟨(R u6 Z653 6),Z3963,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1522,(R (R Z2327 u105 105) u125 125),(R Z3236 u59 59)⟩,⟨⟨Z902,Z4035,Z902,Z902⟩,Z1705,Z2446,Z3373⟩⟩,⟨⟨⟨Z188,Z3718,Z188,Z188⟩,⟨(R u71 Z1142 71),Z4131,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1951 70),Z2781⟩,⟨⟨Z506,Z3902,Z506,Z506⟩,(R u90 Z1403 90),Z2226,Z2910⟩,⟨⟨(R u7 Z695 7),Z3980,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1550,Z2361,Z3272⟩,⟨⟨Z951,Z4066,Z951,Z951⟩,Z1752,(R Z2564 u49 49),Z3437⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3776,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1184,(R (R Z4147 u114 114) u115 115),Z1184,Z1184⟩,(R u71 Z2002 71),Z2810⟩,⟨⟨Z569,Z3920,Z569,Z569⟩,Z1436,Z2250,(R u58 Z3066 58)⟩,⟨⟨Z749,Z3999,Z749,Z749⟩,Z1586,Z2382,Z3294⟩,⟨⟨Z1001,Z4082,Z1001,Z1001⟩,Z1825,Z2657,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3603,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1055 u69 69),Z4102,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1884,Z2703⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3829,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z4167,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩,Z2054,(R Z2858 u115 115)⟩,⟨⟨Z618,Z3949,Z618,Z618⟩,(R u90 Z1508 90),Z2278,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4021,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1638,Z2419,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3653,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1103 70),Z4119,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1921 6),Z2754⟩,⟨⟨Z474,Z3876,Z474,Z474⟩,Z1380,(R Z2169 u122 122),Z2892⟩,⟨⟨(R u70 Z668 70),(R Z3967 u115 115),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1531,Z2331,Z3246⟩,⟨⟨Z909,Z4039,Z909,Z909⟩,Z1721,Z2460,Z3380⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3724,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u71 Z1150 71),Z4135,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1965 7),Z2788⟩,⟨⟨Z526,Z3906,Z526,Z526⟩,(R u90 Z1412 90),Z2230,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u71 Z717 71),Z3986,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1563,Z2366,Z3276⟩,⟨⟨Z976,(R Z4070 u114 114),Z976,Z976⟩,Z1763,(R (R Z2618 u49 49) u59 59),Z3445⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3787,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1193,(R Z4151 u114 114),Z1193,Z1193⟩,Z2011,Z2815⟩,⟨⟨Z577,(R Z3925 u114 114),Z577,Z577⟩,(R Z1452 u61 61),Z2254,(R u123 Z3084 123)⟩,⟨⟨Z758,(R Z4003 u115 115),Z758,Z758⟩,Z1601,Z2386,Z3303⟩,⟨⟨Z1009,Z4086,Z1009,Z1009⟩,Z1839,Z2661,Z3543⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3616,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u6 Z1071 6),(R Z4107 u115 115),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1892,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3858,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1330,Z2062,Z2869⟩,⟨⟨(R Z627 u69 69),Z3954,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u90 Z1512 90),(R (R Z2299 u41 41) u61 61),(R Z3210 u122 122)⟩,⟨⟨(R Z866 u26 26),(R Z4026 u115 115),(R Z866 u26 26),(R Z866 u26 26)⟩,(R u1 Z1653 1),Z2424,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3663,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1118 7),Z4123,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1938 70),Z2758⟩,⟨⟨Z481,Z3882,Z481,Z481⟩,Z1384,(R (R Z2194 u41 41) u59 59),Z2902⟩,⟨⟨(R u70 Z676 70),Z3972,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1537,Z2341,Z3264⟩,⟨⟨Z919,Z4043,Z919,Z919⟩,(R Z1742 u114 114),Z2480,Z3386⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3739,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1156 71),Z4139,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1977 7),(R Z2801 u114 114)⟩,⟨⟨Z550,Z3912,Z550,Z550⟩,(R u90 Z1416 90),Z2234,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u71 Z726 71),Z3991,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1572,Z2371,Z3280⟩,⟨⟨Z982,Z4074,Z982,Z982⟩,Z1774,Z2649,Z3472⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3801,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1202,(R Z4155 u115 115),Z1202,Z1202⟩,Z2023,Z2823⟩,⟨⟨Z583,Z3931,Z583,Z583⟩,Z1462,Z2261,(R u123 Z3088 123)⟩,⟨⟨Z775,Z4008,Z775,Z775⟩,Z1612,Z2390,Z3307⟩,⟨⟨(R Z1025 u5 5),Z4090,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1848,Z2665,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3620,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u70 Z1089 70),Z4111,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1902 u69 69),Z2736⟩,⟨⟨Z451,Z3862,Z451,Z451⟩,(R (R Z1346 u25 25) u59 59),Z2154,Z2881⟩,⟨⟨Z633,Z3959,Z633,Z633⟩,Z1517,Z2306,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨(R u90 Z882 90),Z4030,(R u90 Z882 90),(R u90 Z882 90)⟩,(R u65 Z1679 65),Z2432,Z3351⟩⟩,⟨⟨⟨Z162,Z3690,Z162,Z162⟩,⟨(R u7 Z1129 7),Z4127,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1946 70),Z2765⟩,⟨⟨Z493,Z3886,Z493,Z493⟩,Z1394,(R Z2218 u105 105),Z2906⟩,⟨⟨Z686,Z3976,Z686,Z686⟩,Z1543,Z2357,Z3268⟩,⟨⟨(R Z947 u115 115),Z4047,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1746,Z2486,Z3415⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3759,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1172,Z4143,Z1172,Z1172⟩,(R u71 Z1994 71),Z2806⟩,⟨⟨Z554,Z3916,Z554,Z554⟩,Z1420,Z2240,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u71 Z732 71),Z3995,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1582,Z2377,Z3284⟩,⟨⟨Z995,Z4078,Z995,Z995⟩,Z1799,Z2653,Z3509⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3809,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1212,Z4159,Z1212,Z1212⟩,Z2034,Z2835⟩,⟨⟨Z599,Z3935,Z599,Z599⟩,(R (R Z1479 u89 89) u125 125),Z2265,(R Z3104 u122 122)⟩,⟨⟨Z786,Z4012,Z786,Z786⟩,Z1625,Z2398,Z3313⟩,⟨⟨Z1035,Z4094,Z1035,Z1035⟩,Z1852,Z2691,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1048,Z4099,Z1048,Z1048⟩,(R Z1875 u5 5),(R (R Z2696 u114 114) u115 115)⟩,⟨⟨Z368,Z3826,Z368,Z368⟩,⟨(R u90 Z1312 90),Z4164,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z2048,(R Z2854 u115 115)⟩,⟨⟨Z612,Z3942,Z612,Z612⟩,Z1485,Z2271,Z3199⟩,⟨⟨(R u1 Z804 1),Z4018,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1635,Z2411,Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3644,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1099 70),(R Z4116 u114 114),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1912 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u90 Z463 90),Z3873,(R u90 Z463 90),(R u90 Z463 90)⟩,(R u123 Z1367 123),(R (R Z2166 u105 105) u122 122),Z2889⟩,⟨⟨(R u70 Z661 70),Z3964,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1523,(R (R Z2328 u105 105) u125 125),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z903,Z4036,Z903,Z903⟩,Z1707,Z2456,Z3375⟩⟩,⟨⟨⟨Z189,Z3719,Z189,Z189⟩,⟨(R u71 Z1144 71),Z4132,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1952,Z2782⟩,⟨⟨Z507,Z3903,Z507,Z507⟩,(R u90 Z1404 90),Z2227,Z2911⟩,⟨⟨(R u7 Z700 7),Z3981,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1553,Z2362,Z3273⟩,⟨⟨Z961,Z4067,Z961,Z961⟩,Z1754,Z2601,Z3439⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3778,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1186,(R Z4148 u114 114),Z1186,Z1186⟩,(R u71 Z2003 71),Z2811⟩,⟨⟨Z570,Z3922,Z570,Z570⟩,(R Z1449 u25 25),Z2251,(R u58 Z3068 58)⟩,⟨⟨Z751,Z4000,Z751,Z751⟩,Z1587,Z2383,Z3300⟩,⟨⟨Z1002,(R Z4083 u114 114),Z1002,Z1002⟩,Z1828,Z2658,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1057,Z4103,Z1057,Z1057⟩,Z1886,Z2710⟩,⟨⟨(R u65 Z396 65),Z3830,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2059,Z2859⟩,⟨⟨Z619,Z3950,Z619,Z619⟩,Z1509,Z2285,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4022,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1639,Z2420,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3656,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z4120,Z1105,Z1105⟩,(R u6 Z1924 6),Z2755⟩,⟨⟨Z477,Z3879,Z477,Z477⟩,Z1381,Z2170,Z2896⟩,⟨⟨(R u70 Z670 70),(R Z3968 u115 115),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1534,Z2332,Z3247⟩,⟨⟨Z911,Z4040,Z911,Z911⟩,Z1724,Z2461,Z3382⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3733,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u71 Z1152 71),Z4136,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1971 7),Z2793⟩,⟨⟨Z527,Z3909,Z527,Z527⟩,(R u90 Z1413 90),Z2231,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u71 Z720 71),Z3987,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1564,Z2367,Z3277⟩,⟨⟨Z977,(R Z4071 u115 115),Z977,Z977⟩,Z1768,(R (R Z2620 u49 49) u59 59),Z3446⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3789,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1194,(R Z4152 u114 114),Z1194,Z1194⟩,Z2016,Z2817⟩,⟨⟨Z578,(R Z3926 u114 114),Z578,Z578⟩,(R (R Z1454 u25 25) u61 61),Z2255,(R u123 Z3085 123)⟩,⟨⟨Z760,(R Z4004 u115 115),Z760,Z760⟩,Z1609,Z2387,Z3304⟩,⟨⟨Z1013,Z4087,Z1013,Z1013⟩,Z1841,Z2662,Z3545⟩⟩⟩,⟨⟨⟨⟨Z35,Z3617,Z35,Z35⟩,⟨(R u6 Z1073 6),Z4108,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1895,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z421,Z3859,Z421,Z421⟩,Z1339,Z2063,Z2872⟩,⟨⟨(R Z628 u69 69),Z3956,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u90 Z1513 90),(R Z2300 u61 61),Z3211⟩,⟨⟨Z872,Z4027,Z872,Z872⟩,(R (R Z1661 u41 41) u49 49),Z2429,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3668,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1120 7),Z4124,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1940 70),Z2759⟩,⟨⟨Z484,Z3883,Z484,Z484⟩,Z1385,(R Z2195 u59 59),Z2903⟩,⟨⟨(R u70 Z677 70),Z3973,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1538,Z2342,Z3265⟩,⟨⟨Z925,Z4044,Z925,Z925⟩,(R Z1743 u114 114),Z2482,Z3388⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3749,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1158,(R Z4140 u114 114),Z1158,Z1158⟩,(R u7 Z1978 7),(R Z2802 u114 114)⟩,⟨⟨Z551,Z3913,Z551,Z551⟩,(R u90 Z1417 90),Z2235,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u71 Z727 71),Z3992,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1573,Z2372,Z3281⟩,⟨⟨Z984,Z4075,Z984,Z984⟩,Z1777,Z2650,Z3491⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3803,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1204,(R Z4156 u115 115),Z1204,Z1204⟩,Z2025,Z2824⟩,⟨⟨Z584,Z3932,Z584,Z584⟩,Z1468,Z2262,Z3095⟩,⟨⟨Z777,Z4009,Z777,Z777⟩,Z1613,Z2392,Z3308⟩,⟨⟨(R Z1027 u5 5),Z4091,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1849,Z2666,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3625,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1091 70),Z4112,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1903 u69 69),Z2742⟩,⟨⟨(R u90 Z453 90),Z3863,(R u90 Z453 90),(R u90 Z453 90)⟩,(R Z1347 u59 59),Z2156,Z2883⟩,⟨⟨(R u6 Z641 6),Z3960,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u90 Z1518 90),(R (R Z2323 u105 105) u125 125),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R Z894 u114 114),Z4031,(R Z894 u114 114),(R Z894 u114 114)⟩,(R (R Z1687 u105 105) u113 113),Z2433,Z3352⟩⟩,⟨⟨⟨Z163,Z3707,Z163,Z163⟩,⟨(R u7 Z1130 7),Z4128,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1947 70),Z2766⟩,⟨⟨Z495,Z3896,Z495,Z495⟩,Z1395,Z2223,Z2907⟩,⟨⟨(R u7 Z688 7),Z3977,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1544,Z2358,Z3269⟩,⟨⟨(R Z948 u115 115),Z4063,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1747,Z2487,Z3422⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3760,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1174,Z4144,Z1174,Z1174⟩,(R u71 Z1997 71),Z2807⟩,⟨⟨Z564,Z3917,Z564,Z564⟩,Z1421,Z2241,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z739,Z3996,Z739,Z739⟩,Z1583,Z2378,Z3291⟩,⟨⟨Z998,Z4079,Z998,Z998⟩,Z1804,Z2654,Z3510⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3817,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1213,Z4160,Z1213,Z1213⟩,Z2038,Z2836⟩,⟨⟨(R Z601 u5 5),Z3936,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1480 u89 89) u125 125),Z2266,Z3158⟩,⟨⟨Z787,Z4013,Z787,Z787⟩,Z1627,Z2399,Z3314⟩,⟨⟨Z1037,(R Z4095 u114 114),Z1037,Z1037⟩,Z1860,Z2692,Z3578⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2195390 ok2195390)
