import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2439461 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 10201653272) (lf 548899) (lf 548899)) (lf 129204361715875) (lf 129206509478091) (lf 9298226494919463764140)) (node (node (lf 84672462880915) (lf 136351522422836) (lf 84672462880915) (lf 84672462880915)) (lf 103915996881045) (lf 122609976533143) (lf 8523849851)) (node (node (lf 120407194837147) (lf 126459138850916) (lf 120407194837147) (lf 120407194837147)) (lf 103366643761306) (lf 139103053717661) (lf 3195157)) (node (lf 93469629776035) (lf 13624713411) (lf 127558852591782) (lf 3277149))) (node (node (node (lf 1122437) (lf 16912449543) (lf 1122437) (lf 1122437)) (lf 15906218155) (lf 14027432133) (lf 1974385)) (node (node (lf 30238247673875) (lf 14228602938) (lf 30238247673875) (lf 30238247673875)) (lf 104465886920854) (lf 136904298930391) (lf 69826438225983)) (node (node (lf 6241361941) (lf 138555109113976) (lf 6241361941) (lf 6241361941)) (lf 106115557138589) (lf 123710025162911) (lf 3408169)) (node (lf 1368103) (lf 8412634141899923931268) (lf 136904835916005) (lf 3285391))) (node (node (node (lf 7379382255801213173892) (lf 1187966) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819226795) (lf 14966972619) (lf 811091)) (node (node (lf 118209782210711) (lf 138551351017536) (lf 118209782210711) (lf 118209782210711)) (lf 66524279119897) (lf 104576584825608357357961290) (lf 8389533761)) (node (lf 4228112407) (lf 106115691405487) (lf 8302034753247350751392) (lf 3359031)) (node (lf 100617059360931) (lf 127007486189767) (lf 9150666052579048063176) (lf 3187075))) (node (node (node (lf 927837191354318982) (lf 123156577386536) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030833321) (lf 8855446076609906966672) (lf 8121147495)) (node (node (lf 6789122479188201341064) (lf 16644735096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184537) (lf 12839492374438441746460) (lf 3547567)) (node (lf 123708011454623) (lf 106115557171361) (lf 15638241477) (lf 3195205)) (node (lf 128104984289445) (lf 99135754527523827993837576) (lf 13429788193594314162220) (lf 1736709)))) (node (node (node (node (lf 1597573) (lf 12886007872) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 129206509461699) (lf 13503521126143398363182)) (node (node (lf 10182728842672787832836) (lf 105565330604086) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 31339772698647) (lf 999917878962077846) (lf 8523833403)) (node (node (lf 120407194820755) (lf 15301853284) (lf 120407194820755) (lf 120407194820755)) (lf 33539064504365) (lf 52232909938767) (lf 3490073)) (node (lf 29140078370853) (lf 55530236715075) (lf 57731273498697) (lf 3514795))) (node (node (node (lf 73735) (lf 10201735192) (lf 73735) (lf 73735)) (lf 15906349229) (lf 15906611405) (lf 132507191877809)) (node (node (lf 47832447000599) (lf 15704997946) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813337) (lf 136903762043033) (lf 8523849825)) (node (lf 12684861595) (lf 9298010295745849426076) (lf 1004422578034032798) (lf 3244331)) (node (lf 56628003282983) (lf 1630279) (lf 132506789404841) (lf 3424627))) (node (node (node (lf 1417373) (lf 102264782405656) (lf 1417373) (lf 1417373)) (lf 16040583343) (lf 16040845519) (lf 2072825)) (node (node (lf 1253401) (lf 125357748158536) (lf 1253401) (lf 1253401)) (lf 94300641436780481776779288) (lf 122610379350171) (lf 8120967233)) (node (lf 12819112095) (lf 105015911309487) (lf 1013430876934635680) (lf 3506487)) (node (lf 6715398561535624495238) (lf 127008023044291) (lf 131407546245323) (lf 3416479))) (node (node (node (lf 663569) (lf 131952670539816) (lf 663569) (lf 663569)) (lf 8855234388183685070992) (lf 6107586627) (lf 8523800663)) (node (node (lf 7969822190145161576584) (lf 136353804124246) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 123709890977949) (lf 3195149)) (node (lf 123708011454617) (lf 869299194305118384) (lf 1892455) (lf 3457353)) (node (lf 8560081976655523119240) (lf 128107668906181) (lf 132507057873069) (lf 15033475168)))) (node (node (node (node (lf 1335443) (lf 14362402902) (lf 1335443) (lf 1335443)) (lf 7315234859) (lf 1053955576194228418) (lf 132507192058063)) (node (node (lf 99516339658901) (lf 125356540198966) (lf 99516339658901) (lf 99516339658901)) (lf 93696104730988573316399126) (lf 66526426882121) (lf 8389500989)) (node (node (lf 981871590655615122) (lf 15436071014) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570810909) (lf 69825364418639) (lf 3277083)) (node (lf 88255274378863047984037892) (lf 117111478853827) (lf 57731273269289) (lf 3539301))) (node (node (node (lf 1237127) (lf 1736849) (lf 1237127) (lf 1237127)) (lf 7449485359) (lf 6375989323) (lf 1085498367919587536)) (node (node (lf 87421443301523) (lf 12483280954) (lf 87421443301523) (lf 87421443301523)) (lf 31339772715033) (lf 136904298930377) (lf 8523817025)) (node (lf 12684861589) (lf 69823350956087) (lf 123710025179345) (lf 3244337)) (node (lf 88858040197222780681601030) (lf 56630151028807) (lf 132506789388489) (lf 3252619))) (node (node (node (lf 385055) (lf 136349643374616) (lf 385055) (lf 385055)) (lf 91882494649641645491191824) (lf 132505178595529) (lf 2072805)) (node (node (lf 84628054252200188107194376) (lf 13422805064) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101717107875993) (lf 999920078253801626) (lf 3195139)) (node (lf 14966579355) (lf 860289795624386718) (lf 6913024067) (lf 3391803)) (node (lf 1384489) (lf 8486466157489704943750) (lf 130857723322538) (lf 3408255))) (node (node (node (lf 1712273) (lf 100067638165556) (lf 1712273) (lf 1712273)) (lf 3557187603) (lf 121510330671253) (lf 7986667575)) (node (node (lf 32437539397651) (lf 138553095848026) (lf 32437539397651) (lf 32437539397651)) (lf 94905178124557991190806554) (lf 139103053766861) (lf 3326221)) (node (lf 1335331) (lf 869298094524989600) (lf 108203214755541699262988326) (lf 3473751)) (node (lf 1400875) (lf 7969930299079227113608) (lf 139104396091621) (lf 1917061)))) (node (node (node (node (lf 73733) (lf 1917063) (lf 73733) (lf 73733)) (lf 7315365933) (lf 7315628109) (lf 1080995317913796814)) (node (node (lf 7822122132367603810436) (lf 136351656640566) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 104465954168998) (lf 123709622509781) (lf 139104060407996)) (node (node (lf 4093878299) (lf 1917054) (lf 4093878299) (lf 4093878299)) (lf 106115557187741) (lf 123710025195735) (lf 3227941)) (node (lf 8412490009117514285188) (lf 125907840344261) (lf 66527500738601) (lf 3539303))) (node (node (node (lf 40134926082057) (lf 16644186232) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 14027448519) (lf 1085498367650955440)) (node (node (lf 118208171548823) (lf 126456722931776) (lf 118208171548823) (lf 118208171548823)) (lf 35737953542169) (lf 9150562459341049888920) (lf 8389599345)) (node (lf 1302559) (lf 69823216705583) (lf 123709890961569) (lf 3424565)) (node (lf 127004935774371) (lf 113812943986883) (lf 136905372803273) (lf 3449251))) (node (node (node (lf 1695879) (lf 100066832859176) (lf 1695879) (lf 1695879)) (lf 106114751783081) (lf 132506252353741) (lf 1876149)) (node (node (lf 101715094462601) (lf 15302557796) (lf 101715094462601) (lf 101715094462601)) (lf 101716973658265) (lf 1810525) (lf 3326211)) (node (lf 1318945) (lf 106115691421873) (lf 13134568226422340206660) (lf 3277117)) (node (lf 89464347826477860678565896) (lf 48933166964745) (lf 1941613) (lf 12214902838))) (node (node (node (lf 1812127763) (lf 125356405981236) (lf 1812127763) (lf 1812127763)) (lf 11363464596172608782356) (lf 103367511432038939215151126) (lf 8121147449)) (node (node (lf 10404224882845128286226) (lf 131956428636256) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911211163) (lf 123709890928797) (lf 3260687)) (node (lf 6644129827) (lf 5033746499) (lf 131407143297191) (lf 3391835)) (node (lf 102815948431523) (lf 8560262142083443753096) (lf 139104396091565) (lf 16912449541))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080701492) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167055019) (lf 120410282221763) (lf 1957999)) (node (node (lf 1220629) (lf 138550545711156) (lf 1220629) (lf 1220629)) (lf 12148056213) (lf 122060287959238) (lf 8389615707)) (node (node (lf 102814874558611) (lf 15705342052) (lf 102814874558611) (lf 102814874558611)) (lf 104466155389082) (lf 9298154428528259072156) (lf 3227925)) (node (lf 1351717) (lf 13624729795) (lf 130857387475110) (lf 3277151))) (node (node (node (lf 1220741) (lf 16912539772) (lf 1220741) (lf 1220741)) (lf 15906250925) (lf 15906513101) (lf 132507192107217)) (node (node (lf 47830433718291) (lf 119859250413626) (lf 47830433718291) (lf 47830433718291)) (lf 1515577) (lf 123709622509721) (lf 115457101795695841518534718)) (node (node (lf 6241624093) (lf 16644030584) (lf 6241624093) (lf 6241624093)) (lf 139101174472877) (lf 122610245099727) (lf 3457321)) (node (lf 30239321546787) (lf 8412670170696942895236) (lf 128108608659657) (lf 3482023))) (node (node (node (lf 7379454313395251101828) (lf 92369177608216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452267) (lf 16040714443) (lf 811059)) (node (node (lf 6715326495144419672198) (lf 12885934144) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524816023593) (lf 104576584825608357357961242) (lf 8389402689)) (node (lf 6375596055) (lf 106115691405471) (lf 1013431976714764448) (lf 3408183)) (node (lf 127005338427555) (lf 127008023060679) (lf 9150666052579048063144) (lf 3219847))) (node (node (node (lf 139273) (lf 125355600674856) (lf 139273) (lf 139273)) (lf 132504104607917) (lf 6107619411) (lf 8121147479)) (node (node (lf 7969714099905612644488) (lf 16913170556) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614182553) (lf 123709890978005) (lf 3383707)) (node (lf 106113677893785) (lf 106115557105825) (lf 128108474179749) (lf 3342661)) (node (lf 128105521160357) (lf 99135754527527676485877768) (lf 132507057873125) (lf 1736837)))) (node (node (node (node (lf 1204359) (lf 13422878792) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 129207314800843) (lf 132507192090855)) (node (node (lf 86321931657363) (lf 14228570166) (lf 86321931657363) (lf 86321931657363)) (lf 93696104730989123407855654) (lf 122060220711062) (lf 8255135803)) (node (node (lf 120409073901723) (lf 15705358438) (lf 120409073901723) (lf 120409073901723)) (lf 33539064504349) (lf 69825364451415) (lf 3522841)) (node (lf 55528357437477) (lf 55530505183301) (lf 57731273498665) (lf 3375461))) (node (node (node (lf 188423) (lf 12080783412) (lf 188423) (lf 188423)) (lf 8707709976289488486564) (lf 8707854109071898132676) (lf 132507057856721)) (node (node (lf 47832446984211) (lf 131953878499386) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136309) (lf 123709622493385) (lf 8523849793)) (node (lf 14832345243) (lf 1564735) (lf 1843297) (lf 3309867)) (node (lf 56628540153895) (lf 47833655337027) (lf 136904835915977) (lf 3473779))) (node (node (node (lf 1679517) (lf 109961363914776) (lf 1679517) (lf 1679517)) (lf 8781505959783715651750) (lf 8781650092566125297862) (lf 2040037)) (node (node (lf 13745439023113) (lf 126457259802696) (lf 13745439023113) (lf 13745439023113)) (lf 106115288719529) (lf 121510733373595) (lf 7584096321)) (node (lf 14966595743) (lf 105015911309471) (lf 6913040483) (lf 3522871)) (node (lf 8486285992611741450374) (lf 127008023109831) (lf 130307900137643) (lf 3441021))) (node (node (node (lf 1187977) (lf 136350717116456) (lf 1187977) (lf 1187977)) (lf 3691421747) (lf 6107586579) (lf 8523800631)) (node (node (lf 7969822190145161560200) (lf 138552827412566) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 94905178124558541550665770) (lf 121510733455565) (lf 3244301)) (node (lf 7084274890716363292816) (lf 869299194305118368) (lf 61029808136231) (lf 3342673)) (node (lf 8560118005452542083208) (lf 128106595131529) (lf 139104127639781) (lf 15301640197)))) (node (node (node (node (lf 1597587) (lf 14630838362) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 7315497035) (lf 132507192058031)) (node (node (lf 117108525703317) (lf 126456051843126) (lf 117108525703317) (lf 117108525703317)) (lf 105015777091751) (lf 48934106505241) (lf 14020088513050138345532)) (node (node (lf 981886983952629915) (lf 16108044400) (lf 981886983952629915) (lf 981886983952629915)) (lf 95509714830349899919622172) (lf 69825364418591) (lf 3178785)) (node (lf 95119098552483) (lf 125907840311491) (lf 66528037642341) (lf 3359079))) (node (node (node (lf 1368199) (lf 14630920282) (lf 1368199) (lf 1368199)) (lf 4228243499) (lf 7449731143) (lf 1085498367919587504)) (node (node (lf 100615582834835) (lf 14228652096) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136297) (lf 123709622395033) (lf 8523751521)) (node (lf 14832345237) (lf 34638576148527) (lf 123710025179297) (lf 3309873)) (node (lf 88859811120685952352403462) (lf 56630687899719) (lf 132506789388457) (lf 3375481))) (node (node (node (lf 9961593105864873607174) (lf 138548666662936) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318524526761) (lf 132506252353743) (lf 2072789)) (node (node (lf 88520954929301) (lf 14363033686) (lf 88520954929301) (lf 88520954929301)) (lf 136901614297241) (lf 122060556427418) (lf 3219847)) (node (lf 12819095703) (lf 1581121) (lf 6913024035) (lf 3440955)) (node (lf 89464347826477860678582308) (lf 1646665) (lf 1071986469458493610) (lf 3441023))) (node (node (node (lf 1543675923) (lf 102266661453876) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 990910679573102740) (lf 2039929)) (node (node (lf 50031738724379) (lf 14630764634) (lf 50031738724379) (lf 50031738724379)) (lf 105016045559979) (lf 139103053766813) (lf 3162383)) (node (lf 2885984291) (lf 1597507) (lf 108203214782563847118569510) (lf 3490135)) (node (lf 1342097980676988962) (lf 8560226109437932765320) (lf 132507057823949) (lf 16107217008)))) (node (node (node (node (lf 172037) (lf 16107233392) (lf 172037) (lf 172037)) (lf 11879686315) (lf 14027432139) (lf 1080995317913796782)) (node (node (lf 7822230220957683957892) (lf 138550679928886) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465954168982) (lf 119311441764553) (lf 8523735135)) (node (node (lf 2214830101) (lf 136355548954736) (lf 2214830101) (lf 2214830101)) (lf 139101174472891) (lf 123710025195727) (lf 3211559)) (node (lf 8412526037914533249156) (lf 125908377215173) (lf 57731139051561) (lf 3309933))) (node (node (node (lf 79790579942186610048679940) (lf 16912449553) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819243183) (lf 14966989007) (lf 1085497268139327664)) (node (node (lf 118209782161559) (lf 15705047104) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023605) (lf 9150593986187708924056) (lf 8389599329)) (node (lf 6375612447) (lf 69823216705567) (lf 123709890896033) (lf 3473717)) (node (lf 100617059377319) (lf 118210990497987) (lf 136905372803241) (lf 3473785))) (node (node (node (lf 1433759) (lf 105564391079976) (lf 1433759) (lf 1433759)) (lf 132503030849705) (lf 132506252353737) (lf 1745077)) (node (node (lf 101715094446217) (lf 15436775526) (lf 101715094446217) (lf 101715094446217)) (lf 136901614280857) (lf 68725718605901) (lf 3350935)) (node (lf 87046201075363972919820304) (lf 106115691421857) (lf 13134568226422340206628) (lf 3350935)) (node (lf 128104447402149) (lf 48933166948361) (lf 68726792429645) (lf 12483338298))) (node (node (node (lf 5570256915) (lf 126455917625396) (lf 5570256915) (lf 5570256915)) (lf 11363446580124630417428) (lf 103367511405016791359471638) (lf 13872496543862660726840)) (node (node (lf 10404368998033204142098) (lf 136354475212896) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104466222637226) (lf 139103322218701) (lf 3293455)) (node (lf 11208532131) (lf 6644392003) (lf 130857454854342) (lf 3440987)) (node (lf 129204227498147) (lf 1663051) (lf 9298240007368016167116) (lf 16912523388))))) (node (node (node (node (node (lf 1204357) (lf 12214919222) (lf 1204357) (lf 1204357)) (lf 129205167022243) (lf 129206375243971) (lf 69826438291535)) (node (node (lf 29138736029715) (lf 12080627764) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163456660) (lf 122060287959190) (lf 8389615675)) (node (node (lf 120409073885339) (lf 136354743648356) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 9298167940976408625308) (lf 3211543)) (node (lf 29139809902627) (lf 111063963566275) (lf 1908841) (lf 3318163))) (node (node (node (lf 1351813) (lf 1032199) (lf 1351813) (lf 1351813)) (lf 12684992677) (lf 14832738501) (lf 132507192074449)) (node (node (lf 30238650343447) (lf 125356808634426) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558581) (lf 136903762043081) (lf 8523849849)) (node (node (lf 10805813403) (lf 16912466044) (lf 10805813403) (lf 10805813403)) (lf 139101174472861) (lf 122610245099679) (lf 3522857)) (node (lf 56627600613411) (lf 8412670172895966150788) (lf 136905372803303) (lf 3359091))) (node (node (node (lf 630813) (lf 98966247473176) (lf 630813) (lf 630813)) (lf 12819226791) (lf 14966972615) (lf 679987)) (node (node (lf 7895918115861830975622) (lf 14228717640) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524816023577) (lf 104576584816600607743361050) (lf 8121098337)) (node (lf 10805829787) (lf 106115691372719) (lf 1013431976714698912) (lf 3424567)) (node (lf 127005875298467) (lf 118211393151171) (lf 8855486620552901755048) (lf 3375485))) (node (node (node (lf 270353) (lf 126455112319016) (lf 270353) (lf 270353)) (lf 132504104607913) (lf 5839151171) (lf 8121147447)) (node (node (lf 7969822190145161576596) (lf 1736830) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9150418326558640242840) (lf 123709890977997) (lf 3178761)) (node (lf 123705863938201) (lf 106115288670369) (lf 15369543845) (lf 3375433)) (node (lf 6789194545579406164104) (lf 128106595147973) (lf 139104396091627) (lf 14362386518)))) (node (node (node (node (lf 1335431) (lf 1736711) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 129207314768067) (lf 132507192090831)) (node (node (lf 99516071190675) (lf 117659958689846) (lf 99516071190675) (lf 99516071190675)) (lf 93696104730989123407855638) (lf 1777753) (lf 2072701)) (node (node (lf 120409073868947) (lf 136354877866086) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860085) (lf 52232909938719) (lf 3162395)) (node (lf 55528894308389) (lf 11953832472922519257092) (lf 66527500755017) (lf 3391845))) (node (node (node (lf 319495) (lf 12215001142) (lf 319495) (lf 319495)) (lf 1433647) (lf 1695823) (lf 132507057856689)) (node (node (lf 47832447049751) (lf 136351925076026) (lf 47832447049751) (lf 47832447049751)) (lf 35737953558569) (lf 123709622493337) (lf 8523817073)) (node (lf 10805813397) (lf 35738356244535) (lf 123710025212113) (lf 3178801)) (node (lf 56628540137507) (lf 56629748359235) (lf 128108608430249) (lf 3506547))) (node (node (node (lf 1679533) (lf 14228324376) (lf 1679533) (lf 1679533)) (lf 1450033) (lf 1712209) (lf 2040021)) (node (node (lf 84628054252196339615170568) (lf 136352864600136) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115288719513) (lf 122610245001371) (lf 3162371)) (node (lf 10671579287) (lf 864796144299262110) (lf 6778806339) (lf 3211577)) (node (lf 8486322024707362447494) (lf 7896134315035445444742) (lf 131407411765419) (lf 3359103))) (node (node (node (lf 1319057) (lf 138549740404776) (lf 1319057) (lf 1319057)) (lf 3959857203) (lf 14564368581) (lf 7986798679)) (node (node (lf 1269787) (lf 14362329174) (lf 1269787) (lf 1269787)) (lf 94905178124558541550665754) (lf 139103053766869) (lf 3260685)) (node (lf 8264866511433774596240) (lf 869299194305052832) (lf 108203214782563847118798918) (lf 3359063)) (node (lf 8560118009301034123400) (lf 128107668971721) (lf 139104127639757) (lf 15435874309)))) (node (node (node (node (lf 1597603) (lf 15033491552) (lf 1597603) (lf 1597603)) (lf 7315267629) (lf 5436448837) (lf 131407411994831)) (node (node (lf 117110136316053) (lf 15704965174) (lf 117110136316053) (lf 117110136316053)) (lf 105015777091735) (lf 66526426882073) (lf 16980484317)) (node (node (lf 1286173) (lf 16644915320) (lf 1286173) (lf 1286173)) (lf 106115557187765) (lf 105784551419033653416149022) (lf 3211553)) (node (lf 99517145063587) (lf 125908377182403) (lf 62129454227529) (lf 3408231))) (node (node (node (lf 1630343) (lf 15033573472) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 7449862223) (lf 8892402629997261095088)) (node (node (lf 118207768879251) (lf 123158187999296) (lf 118207768879251) (lf 118207768879251)) (lf 66524279136281) (lf 136904298930329) (lf 8523751489)) (node (lf 14832607389) (lf 34638576148511) (lf 123710025113761) (lf 3375413)) (node (lf 96218610196643) (lf 56630687883331) (lf 136904835899593) (lf 3408249))) (node (node (node (lf 1302663) (lf 10201579544) (lf 1302663) (lf 1302663)) (lf 106114751783085) (lf 123709085556937) (lf 2072757)) (node (node (lf 101715631349911) (lf 14631469146) (lf 101715631349911) (lf 101715631349911)) (lf 106115288703145) (lf 120960977551514) (lf 3227907)) (node (lf 14966579351) (lf 35738356260913) (lf 1876069) (lf 3522875)) (node (lf 89464347826474012186542088) (lf 48933166964805) (lf 129758144315562) (lf 10201636888))) (node (node (node (lf 1812111379) (lf 105565196386356) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 1761367) (lf 8121147497)) (node (node (lf 50031738740763) (lf 125359358771296) (lf 50031738740763) (lf 50031738740763)) (lf 105016045559963) (lf 123709890928845) (lf 3211535)) (node (lf 6644080675) (lf 4765294659) (lf 131407277777095) (lf 3539287)) (node (lf 102816082665643) (lf 8560262138234951729288) (lf 132507057823917) (lf 16643981317)))) (node (node (node (node (lf 303109) (lf 16643981319) (lf 303109) (lf 303109)) (lf 11611234469) (lf 13758980293) (lf 1080995317645164718)) (node (node (lf 7822230220957885309060) (lf 12214845494) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101167352037526) (lf 119311441764505) (lf 8523735103)) (node (node (lf 4093911069) (lf 138554572243056) (lf 4093911069) (lf 4093911069)) (lf 139100906021037) (lf 123710025195679) (lf 3227943)) (node (lf 8412526040113556504708) (lf 125908377247941) (lf 66527500509225) (lf 3342701))) (node (node (node (lf 110512261243017) (lf 16912621692) (lf 110512261243017) (lf 110512261243017)) (lf 16040468655) (lf 16040730831) (lf 974947)) (node (node (lf 118208171532435) (lf 131954281152576) (lf 118208171532435) (lf 118208171532435)) (lf 31339638497305) (lf 1794139) (lf 8389599297)) (node (lf 2080595991) (lf 69823216672799) (lf 123709622460577) (lf 3506485)) (node (lf 127005338443943) (lf 127007083520195) (lf 132506789159081) (lf 3506553))) (node (node (node (lf 1695903) (lf 109962437656616) (lf 1695903) (lf 1695903)) (lf 132504104607919) (lf 8265082710607389065360) (lf 1135043460841767092)) (node (node (lf 119307280490633) (lf 1917140) (lf 119307280490633) (lf 119307280490633)) (lf 106115288604825) (lf 68725718605853) (lf 3449251)) (node (lf 106113677910169) (lf 106115691323553) (lf 13134550210374361710628) (lf 3547567)) (node (lf 128105521160359) (lf 99135754527527676485877828) (lf 68726792429613) (lf 12885991488))) (node (node (node (lf 10134659219) (lf 15704948788) (lf 10134659219) (lf 10134659219)) (lf 11363464594523139899412) (lf 103367511432038939215052822) (lf 16712016057)) (node (node (lf 87421711769747) (lf 138553498501216) (lf 87421711769747) (lf 87421711769747)) (lf 104466222637210) (lf 139103322218653) (lf 3326223)) (node (lf 11476967587) (lf 97322144410151951708749891) (lf 130857454854310) (lf 3490139)) (node (lf 129205167038635) (lf 50033081278531) (lf 9298240007368016167084) (lf 1032197))))) (node (node (node (node (node (lf 1335429) (lf 12483354682) (lf 1335429) (lf 1335429)) (lf 837765199746654370) (lf 129207314784459) (lf 69826438291503)) (node (node (lf 29139004497941) (lf 102266795671606) (lf 29139004497941) (lf 29139004497941)) (lf 1499191) (lf 118761685827734) (lf 8523833435)) (node (node (lf 102815008776339) (lf 138553766936676) (lf 102815008776339) (lf 102815008776339)) (lf 35738222026805) (lf 1826911) (lf 3227927)) (node (lf 55528894275619) (lf 1613893) (lf 66527500755045) (lf 3342687))) (node (node (node (lf 1613957) (lf 1106046) (lf 1613957) (lf 1613957)) (lf 15906218149) (lf 15906480325) (lf 132507192074417)) (node (node (lf 47830836387863) (lf 126456320278586) (lf 47830836387863) (lf 47830836387863)) (lf 31339772813353) (lf 119311441666201) (lf 8523849841)) (node (lf 10537361557) (lf 7084401006900703232156) (lf 1008928926440472734) (lf 3162411)) (node (lf 30239724216359) (lf 8412670172896167501956) (lf 132506789404873) (lf 3391859))) (node (node (node (lf 9887797121271134814212) (lf 100065759117336) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452263) (lf 16040714439) (lf 13651140118577370775602)) (node (node (lf 7896026205551422750854) (lf 117661166649416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279021593) (lf 122610379350219) (lf 8121098305)) (node (lf 10805829783) (lf 106115691372703) (lf 1013431976446263456) (lf 3473719)) (node (lf 127005875364007) (lf 127007486173379) (lf 9150634525732254580904) (lf 3391869))) (node (node (node (lf 401425) (lf 15704850472) (lf 401425) (lf 401425)) (lf 7084346957107568115856) (lf 5839151123) (lf 8523800679)) (node (node (lf 7969822186296669536392) (lf 126458199326806) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9150449853405299277976) (lf 139103322218715) (lf 3178765)) (node (lf 123708011454621) (lf 7121298999747529801888) (lf 1062977070777794724) (lf 3408201)) (node (lf 8560118009301034123428) (lf 128107132035269) (lf 132507057873101) (lf 14630821978)))) (node (node (node (node (lf 1597575) (lf 1736839) (lf 1597575) (lf 1597575)) (lf 3020251173) (lf 981897982156300482) (lf 132507192090799)) (node (node (lf 117108257235091) (lf 123157516910646) (lf 117108257235091) (lf 117108257235091)) (lf 93696104703966975552176150) (lf 66526963769431) (lf 8389501021)) (node (node (lf 837756402579759250) (lf 138553901154406) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570810925) (lf 69825364451359) (lf 3244315)) (node (lf 55528894341157) (lf 112713432342723) (lf 66527500754985) (lf 3457381))) (node (node (node (lf 1122439) (lf 1736721) (lf 1122439) (lf 1122439)) (lf 3288719399) (lf 6376005711) (lf 132506789224625)) (node (node (lf 84023517438318590189256710) (lf 138550948364346) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 66524816023607) (lf 119311307448473) (lf 8523817057)) (node (lf 12684894365) (lf 69823350956091) (lf 123710025212065) (lf 3211569)) (node (lf 56628540203047) (lf 47834058006599) (lf 136905372803301) (lf 3539315))) (node (node (node (lf 918828892453732484) (lf 117657945423896) (lf 918828892453732484) (lf 918828892453732484)) (lf 26941189365801) (lf 101553901350691461298487312) (lf 2039989)) (node (node (lf 84628054252200188107210760) (lf 138551887888456) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136902151184567) (lf 122060556427466) (lf 3187075)) (node (lf 12819095707) (lf 864796144030826654) (lf 6778806307) (lf 3359035)) (node (lf 8486322024707295297670) (lf 8486430125394151096454) (lf 130857723322570) (lf 3383707))) (node (node (node (lf 1450129) (lf 11275321384) (lf 1450129) (lf 1450129)) (lf 3557187619) (lf 14832804037) (lf 7986798647)) (node (node (lf 32437673631771) (lf 136354072559706) (lf 32437673631771) (lf 32437673631771)) (lf 94905178115550791936065562) (lf 121510733455517) (lf 3293453)) (node (lf 8265006124671624773776) (lf 869299194036617376) (lf 108203214782563847118798886) (lf 3408215)) (node (lf 8560118009301034107016) (lf 8560262142083443769540) (lf 139104127639725) (lf 15436128358)))) (node (node (node (node (lf 873787397950718084) (lf 15436144742) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234853) (lf 7315497029) (lf 131407411994799)) (node (node (lf 6641530511650192507012) (lf 131953610063926) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 105015642742935) (lf 66526426767385) (lf 16980484285)) (node (node (lf 1946378261) (lf 16913350780) (lf 1946378261) (lf 1946378261)) (lf 106115557187757) (lf 105785658228184424395685918) (lf 3178789)) (node (lf 99517413531813) (lf 117111747322053) (lf 66527500738633) (lf 3457383))) (node (node (node (lf 1122313) (lf 16643981329) (lf 1122313) (lf 1122313)) (lf 11879702699) (lf 14027448523) (lf 1085498367919390896)) (node (node (lf 100615985504407) (lf 125357211287616) (lf 100615985504407) (lf 100615985504407)) (lf 35737953542185) (lf 136903761928345) (lf 8523620417)) (node (lf 8117414157133615939732) (lf 69823216705591) (lf 123709890961617) (lf 3391797)) (node (lf 100616656707747) (lf 56630687948871) (lf 128108474212521) (lf 3424633))) (node (node (node (lf 1433735) (lf 98967321215016) (lf 1433735) (lf 1433735)) (lf 132503030849709) (lf 132505178579145) (lf 1876181)) (node (node (lf 119307817394327) (lf 15034122336) (lf 119307817394327) (lf 119307817394327)) (lf 136902151184565) (lf 122060489179290) (lf 3293443)) (node (lf 14966841503) (lf 106115691421881) (lf 59930162520101) (lf 3178813)) (node (lf 89464347826477860678582280) (lf 40136939708425) (lf 130857655943338) (lf 12080685108))) (node (node (node (lf 3422724115) (lf 14228553780) (lf 3422724115) (lf 3422724115)) (lf 11363464596172608782372) (lf 103367511432038939215151174) (lf 8121147481)) (node (node (lf 50031738707987) (lf 15705309280) (lf 50031738707987) (lf 50031738707987)) (lf 103916399583387) (lf 139103322218709) (lf 3244303)) (node (lf 2886000675) (lf 5033730115) (lf 128108608413863) (lf 3359067)) (node (lf 129204361732267) (lf 8560262142083443769480) (lf 139104396091597) (lf 16644087928)))) (node (node (node (node (lf 565253) (lf 16644104312) (lf 565253) (lf 565253)) (lf 12684992683) (lf 15906480331) (lf 1076488969238724782)) (node (node (lf 1237015) (lf 105565599039546) (lf 1237015) (lf 1237015)) (lf 855785096552431766) (lf 123709622509769) (lf 8523604031)) (node (node (lf 4093878293) (lf 16107159664) (lf 4093878293) (lf 4093878293)) (lf 106115557138605) (lf 123710025162959) (lf 3375401)) (node (lf 8412526040113757855876) (lf 7822338331541218279556) (lf 132506789404901) (lf 3211631))) (node (node (node (lf 6198790635083801870468) (lf 1032209) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11745452199) (lf 13893198023) (lf 974899)) (node (node (lf 118209782145171) (lf 136352327729216) (lf 118209782145171) (lf 118209782145171)) (lf 66524279119913) (lf 51133398278171) (lf 8389533793)) (node (lf 6375596059) (lf 106115691405495) (lf 1013431976714764496) (lf 3522869)) (node (lf 127005875314855) (lf 118211393167559) (lf 136904835670185) (lf 3539321))) (node (node (node (lf 1695919) (lf 14228455464) (lf 1695919) (lf 1695919)) (lf 106114751766697) (lf 8855378520966094717072) (lf 8523817079)) (node (node (lf 101715631349897) (lf 16107864176) (lf 101715631349897) (lf 101715631349897)) (lf 136902151184553) (lf 12839366271999406604316) (lf 3482023)) (node (lf 123705863954585) (lf 106115557171377) (lf 13134568226422339960868) (lf 3359043)) (node (lf 128104447402121) (lf 99135754491495030974873608) (lf 13429734148748914294828) (lf 13422862408))) (node (node (node (lf 10403111059) (lf 131953475846196) (lf 10403111059) (lf 10403111059)) (lf 11363464596172608667668) (lf 103367511432038389123694614) (lf 136904768684216)) (node (node (lf 102815008792731) (lf 15033417824) (lf 102815008792731) (lf 102815008792731)) (lf 855787295844155546) (lf 139103053717709) (lf 3178773)) (node (lf 11476983971) (lf 13356277955) (lf 1071984270166769830) (lf 3539291)) (node (lf 102816082649251) (lf 120410416455883) (lf 8855504637150434525356) (lf 1089662))))))
set_option maxRecDepth 524288 in
private def p2439461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ec4c88a448e131f8c3a088d7007a035c44585fd0cb221dc13585b7146619c423a864b11c21c24155867b0f6a1f2439b8a1f04ca1b1446f4a23860a020c13c4a1f86d228ec0f747618f861d823a0c03d144628b2384c03d0fc6249c5118a1e8bfb1c242fe826511be16fc33f86490962238c35f88d68e13035c4458a33149a2134054867106d20dbc182831502b221dc13582a9144e238424a867b0f6a1ecc3de87c90f9e1e2439b87410e1209dc1478a45030628d2513c0d7111621341b4831510ee0aa4135836f02b20c5c18280a90ce220c43f185bf144e19fc4c384b1006e28bc06783030e1229243c481e70e922902526ca4b0bf9288e259816901d6288c1b54a4b8b7e12dc33f4a4982fa0672523c17f05f5261e13581ef03da060c0d08277130e0a3a522c037007a213405482b5019d288e03e8a22944f1f8c513864f109a00f40f781ed02f60674112821d05f5290e35788d6948306841474a3f8cde06b42a9856e947b081417d4a3b860a060c13b4a33946617f62fe88e09473116c31d4a3782f6067251ac1a103c928ce51488d28bfb17f44724a2f828a04940b64a2d807a05a425980e8943f2384469848d124e1254426803d1391287650e856c81af28bc16589a9143e2384418880f053206dc3f18a2d0c9628cc46f85bb04ca19fc1b480d70c9e04bc18b816d033a12c402081ee9467287c4708a3191ca19245154a2f859626a40a38a2d859623941b7836b04ca237c18d8a2b8d4e238a514c5bf094a19fa513c48d09262314512c5bf0cfd288e18a83190135287e50f88e49443118c46a4a1f859617f250ec64108f5286e22d86388bfb1ab435288df11c6099418d8368883f0c0c17d8129083d17ce2fa85f28bf717ec02685fc943306fc14c4a1784e60cdc176488d911a19ac33888ec911b2234334889c91cf244433488e692a70714150450192a609da27fc50109fe013a27ec4fb09fa013a193c04b009a0c9a156c2ad04e60cb414547a78f4e191a50ac5e510cd268601989a0942709b4135888692eb06344ba8a069423054c245490b8a96242a379c7c10de525d64ba827688230e0420849f98c8e27e423b4a0f84da09da3b8c66d0ee1283613589469417126c49b474b8eba1d2a3b8c4770ada1e5c3b84a09837215f24a8c28d12a20a2a37bc6f700a521060bf8208907b18742e748399082282441e88390c9a20c2504c6531061281e0c68956940b06342ae4a038b421872500c5d90ab127fe0d5856e8e8b1ee43a249fd81760b3407448398d4a20e24fdc7730f121d224fcc76f0f921e9a4fbc18d04fd27d633880a908f127ce4aa855a93e307142c049ef876615c21c5c38b0ab127b623286ce93d706ac2b8471b80061c6c368c7c30da11ba6374805293d302a414749e784d60a324a0c08704f11b9e37380468d9f1b3c4a049e5876611da4f1c381083a0e924f0c54b121a182c48a49af88b226ba4efc2cb037e07b24bbc32512ed277630981c30af9276e165829893b3059c27e854292df0f2c4b749d78852013c27e8600937f058429e89be93ab10941d249d38c2618e24e8c2bd139f00e406849cd9396232c2cd8864939716242c5885c928713cc4a149c985ba05a407449c78966151a4e2c3c10af5270e24e84869383147c29f49bf8c7226f6309895a930305a44c049bb8c7608f431847a3836a07aa3b4c7a30ed125be308857a8fdb1c7c3b6c7cf0ed91fae3f6896f0fd526e61d9856c8f0f0b544c046fd8f0e1b6e02986db0df926de18682ec936b0dfc1e749b384d609ea2f9c5f3009d1c963df81d50dc31b8439249b18786121a4b7c01f003a25ba4d7c5f30c7526562fb8994935b152c2b649ab8a9615c24d4c33f0535269e0df857c934b15743c6872093470f0c2bd49a1848a01824cfc757062526763e487369337163433d49978a3212123a7c7fd0e9e1fd44cb87e09333116c2de82650c711e363e4878c932f1a9432987f8932b17e4027499392721c7a4c8c7bd0f6f1e2438446dd8dba1eda386c7c10e191c8e22986368dbf1b7c391498f8c8e1cd43e787a4931b0c6c17e498b8792122a3e3c7c90f8d26260df829c930f24e439a498584ca0dba4c1c52509152606132837092ff1264242497d881a135a4bdc4e309a51cfe370873e92f30b7c13281ec92ef0c8c02749758f1e1cea3e6c7cf0f9925ce3c987b292e30ec42b6496f8a9615724b6c7f50e9f19343f0471d8f621c72371c6e30e9d25ae1e1896292d31eec33d49678cc219ea21ac3b708ee10d42b6496587861602284c66d08c614241db847692c7126c24349618cf6254e4a9873692bf09b418682768f271f3c3c949578a96156a223c44712ad257610285d692b7184403049598c16175a4abc24900c125563c689538f921ed24a8c0ad015624ca3a3c7470f2f1e8c3cb494f81fe0bf24a6c08304f5252e17e815709a5252608684d28f1f1b7c3c7494781520a324a2c1ab0515250e278804e883f17442eb8229083e013a37ac24503011ba637a86d3808e1b4c37449418d9a000a49fc40d0ba924f600180470d9a1f04373493b8f6624e63e787408bdb17bc2f6804e926f0f0c24149358d4e1ab447e864911f524ce0d681af1263000c02986d10f861bd2497c6f500a524b61c085ce92570aec4444929855e222415d8870855f0aac1578874924f2384469848f11ad) (ReplayFast.packedGroup 6 0x1fc64c885ce8fdf017c22085d70f72081a3f4c44508820e123f3c0350062121a3f2c44507a10cbe197833711111f7e0a8810e8fbb24244378911113a152c33789ea8fb71a1434088b08fb30e5c1f8406b87220fc2020c06b00811f5e05f829a8fab086c2e8448f8f4a123c3d747cf8096043a3e4c0350066160a3e1c18d12bd1f0613682b7031a09da3dcc5cf0442175a0c5c18b12ad1ec62c58974802f1fcc00b47af8fca1f0a3d6c7e30f811eae3ee87b88f531f643d847a78ff61eba3d2c7e90f591e863fb87aa8f131ffc3d447858fe21e9a3bec7df0f491d6e3eb87a088bf1f543c440638fde1e12030c7db0ef9010e3f3875a805f0cfc4c64021804200ba012c02508bd01060108042807f008401f40298042010200cc06300520062007c00f00c1003600680608017002c03040179036005a3e1c811002d1f0640780168f73202400b47b1900a005a3d7c823002d1eb640a80168f57207c00b47a9904e005a3d3c819002d1e9640580168f43200c00b47899002005a3c2c817002d1df640380168eb7204c00b405780ae005a02ac055002d00d601a8016806700cc00b402f805e005a02cc059002d00c60188016808f1d6c02340038eb6000a029c78500a51b563c286d48dd71e8437546d78f421b5a366c7b10d991c663d887188e0f1ec438347038f621c0a380c7c30e011c9e3e087268df31ee437c47798f921e9a3bbc7c90ef11d463e487508de31f3c378437d8f9e0df23aec7cf0eed1d563ae87548e171d7438547738f121df23afc7890ee5191e3d786468df71eb432346f98f52191a378c7a50c8d1bb63d5864686fb1d7c1be40538df6014a375c6f900a5011e37880468db31bac02346d78dda011a001c6d900051b5636b80028d9b1b5400144618cde2542227c66d143910d63368434871b00b44994251803a1b320d9c2e3149502be2c58a06805700ac057415b80ce0942032c06502b5022600d8088832300740c841b1805a06c201dc02d0365007e00f838c8033006401d406980d2113a22fc21d1491117601a89b4804f009c4ea43d1806a0f421e6c03507990f3e01a83ce8747009c1d14043805e010a038c07108b909a60388460812f01c422f40238046025a04cc0230131026e011809a80df01bc134426780de099a0b5c6b3126901b6036816a807f00bc01f4041805e01020b6c06d02d9111e01a8446818700c406140c5806203120e6c0330399072601981c8818f00c4063439f804e0e7a04ec0230139067e012819e82df01b40b741cf8066073a0e5c03303950e9601383a48743009c1d043a7804e0e9a0cec025033906660128198833700940cd49e380da28ba208c41d082126f601389e28d9b152c2a885530006064436687c10e2d20c601e80e88b6f102c26745398816175206bc0d7101e20c41a0834300c214e42db8265137a16a431c84390af528a61e58582943f05a42a445958a8a14fc0b484b88a73035c472880f10620d041a180610b6e099429c82df11c21abc46b84530d4a238c2ca880f1062287c31b45958bca237229cc5b704ca236c06b88e5101e20c41a0834300c21f8c2ca88d708a628a451b88e1145a28e435288e3063626541b8863b0c6e1a640b485bd0b66111c22484e70a72213446288d911aa120c24b854b11a60ecc28584630ee1165635786a90b2928e641887e30b0a161c36885f311b128b641887e30c0628b431b4a378632059c1b84a2984ca0b7c32585bb0cfe1b4432784b5096201040f781ed044e28da513c16306e126fe224843b0c711b46319843d0c7516de47288df0d5a1a9c2cac8e10c92238a2c9c40b0c2a173a06bc0d70da2099446f85930b2a23822c9c5930d7216dc46c45958da2099446f80d70b0a0b7c324867f0c96238c46c86bf0b2a235c25888c48da31b4451488d88da3289c06b8585101e20c44df88e10b2e164c46288df0da223924dfca2701ae1614407883105be28e4324867f06de2314471859511ca237c35489bf11ad291635488d6944f236c5138a298c96238447286a50b6d289e52288c501ae23642c388e105be28a45134a4581ae16342c488e11483192c46c4a3b807a03aa51cc2df1452192c513ca4b144e234a39cc7b90e7128d6092836a930f054417e40d790621f8c06b88e111ca1ab435286af11be238c46b82650636261c1b64a3388c6234a4c3c167130e2372518c4590a8928b64c888dc943f2374307860d00c126462f385e9009d261e2f6869909fa1d060fe82fa8de71bcc02946ef810e0c4413c44a9808e1e1437741598a16118c23b40d782b2035c445880f10621f8c16f84a911a619c432488e30e82239451888df04ca0da41b78305062a21dc35488d702d2213402080a90552261a29ec53d0c75256e31984230c711d0632488e30b761cde39b88de89530b7c0ac880f10621f8c3258a3111be16ec132867f06d20dbc25084a90c9e0c5c5178041060629240f747378d4e2392368c6a50d5e238c46b831b06da116c50d816113a6256a0acc15905be238447288310fc61b4446f82650b7a1a9435788e311ae28e418d899502ce0db2384c54b11b11b460ac82df11c21ab447245fd8da2000a0acc5fd0c9623840ac826511be1ae42dbc65111c5056606b888b0bfa196443b8709109a0aa451980a90b6e19c41b4836f060a05644c387370c96238239bc671092a)) (q (ReplayFast.packedGroup 6 0x275230dc2a90ce1049e41c8127009d186630c805f0c3500b6016882694cb19b45324a0d8cd22c12338c67114190ebe33483ae8fdf11243f748038b3a200a402c6711009062e2c5818a8dcb19a43724a178d12285a557c2cb155d28be11f8a2e951310fc58549c580fe2a22031c839001a002c00780628f5720e4006800b001e1eaa3e4c9c51072002c007800d0f912c8e43581bf1219268641c89a093ab00344ea4b21866e202a58fc08504f52c76009810e963708142e84b19836e0a62257c01101350b6616c84af012a28ea547c78d133a2a3a58bc26b051d264e147899303a92c560098022962703145654b118a9615ba587c19f03012c360f781ed02f60672585c383079d2c26231850b13c92c1e1d9844e960b029c289847894330b2c50c4b03881a133a580c10d06012bfe08684d495fb03ac074807d018d2bee2ae864304f52a561fb8a9507f12be6132863295ef0c942f64acb853a2b2c14d46f5840a17522e4c5c9044e1bd420f4a9f8f261db4532847708fa1814320846508ce2a7a532c7930eda29923b8c4930ee12bd62148135009d24d6234893495e7116c255853e905b06f42be438b8bb60e2a3d4c82d001a002c00787a895e32a7446086b112492a7635286bd118520a654e84d288bf20a4006800f0016117a55bc26b0ce22ada536c13100451a2e3458778800b00145364a85800a2a1250ec0051439275600289d4936300144d847f3800a1fca403c005100d015e00280568fe300143f84055800a0152018c0050061016600280588067001401947e7800a1f9a01ac00500691f2600287c889ff001427f45f3800a17ca27ec00509f9107e002841e932300144c849d7800a275a4cac005132925de0028976928700144a1404f800a013a2f6c0050bd92bbe21383a095db04a40874aeb8ef21ed433d4ae98c1615fa573c1a9046215ba572c18704de09ea571c2cb053d2b862dd867e955b185c5564adf8c46151256ec5a9134d2b6e1e7848a95b30c44043827e8dcb118c3724ad7871215342ae46e58a1611e200cc6e500312b5635c801695a7133c568c4490b9d2b3e16680bb13512b3605d84a3132d2b2e12281ca95930b340b48366958f072c1504ac582c21502561c20306052b062518484957f1ab43d04abd84920d3a0c4c4d90a8506160c48184875f14441d784768fff16e455147e38b7219fa07cc07501f11d66335833d014a0a32004c3130dae1d62002c7ff0009001e32987ac800b002400380050fc61e9a55dc6ad002d1f8e32987e2956f152c4fc47ff8ffe00240038005156e2ae635287a0956f002400380050c9a1eb2541c4b515052ad608584d70b9a0c0a559c31b05f52ac611e806e955f06ec1a2829e955b080c2e84aab82ae054417f4aa98d4a1e9a553c57b0b02184c0e44aa58a9a153c3674aa38d4e005a066c0cd04f5251e3388946954317942e74a9f8ae2029c4134a9d888213524f2c66d13c92a6e02580490c012a662dc83f8952f116c1fb4a9586fe0f42549c45b0a912a4617e821f06051b0636088c2951f156c546c64304ed20d60a5806c8ddb1bb42ac47a5906a003400587a49517153c13787789513053406143ab88ca0eac23d4a87810a09c413c4a85801a003c0184a8382d203aa540c60b0af9270622989c094ff125c24988e894fb11642a44a7b82d20b340754a7980fa008a53bc2630c6d1dd64758a6910a505d60ba81908e17033c385877494eb193452045df82ee074a254c4a90bbd25460b482cd12a129ce0b485428dfb0f941bf83a08a2b1bf428a4a71870610fc1e64a6f8a86152421d809694db148428f89d48ddb1e3c3764a6b831a0752534c169094627f2533c1d903aa08bc0ad4a5b8e5601e452d42b7857e0adc45f4937893e24da532c56d0c8211da2a9c553034a15ba531c381083a0e823cdc3ab08ca11da2efc79b0bbd298615e894106121b4a52fc4cf02a2135252ec1c70b052506136830b1281296e0f982f094b30cec19c892e94af052c293418b8bba062a40dc273103520ae20d80708eb720ac005800f001a1d6a52ac54b0b161572529c23303e5137e26f86d70f01294600687a0949f05cc10781f2949b01cc2338478949717745204a4984c618ea39ec64d1019033639e87b7019906160c2893c9473169c4d14a378a9e15342fe4a2f82fe081a196c8c3065a2272516c6f10f16156a253c0bb094d26c650e81c50916148c4ea44a7894e26c250ec1c507962752118c231046a074a252c4a507f1281e0fd85d093d7052c1b649d5801e002c0194933831a152c05786071265157e0c6855e936b1104208498d8c1615ea4bac2bf061309b418449518176039249ac46b0d9924ce2ae892f082e1b4a451c5e1008e1e7243ac59d1191127624e885b81761212419c4690ef1209e0d481a51261208e226863686130c240c48276903f11ac23480f512611dc61d9877090370cdc1464819872a0e1221cc43900e11ba619d83390dd1205e07b893c808720cc007800b001a010a40ac26d0ef1204e344868b11e520462a587788587204416182bb10ad204642d82bf10e91f063e082b3057e21c23e0c85705562162183c3070f81203e34486871145202e139828a901310ec22283f6900f081420f4805815211f2401c2c700720762400c9090b3221ba3fdc14b02d91fde121824703011fce10289910ba1) (q (ReplayFast.packedGroup 6 0x121c401855b075215d412685d910460f8a002c49912de00142be860b123100160e381c50ce2001441346c78cbe247c35c85778ca6249229ac9770d3101be1e1896b1416030405f851f150a29b401181c7068a25942c08583009204b41b685a7156100ee32f86611222198c476803b10de06fc03781130ca6249435d86b911fe247c24c85a904ca277c4a88965005113fe1aa8a188227194c578406f8cbe239201dc6790cea2e2c32f88850cc2244433188ed03a201bc05d80c1017e215401f803b0342071c0e28671143a1e24089849b9212102632b88e482e31ae448f41138c7a0634089878d0aba0e1c1c284091231044e39081d5007223444728a0b093610ec035403b8cbe198c476806f0176215405f86611222030404f86790cee19d44128b8b110a1ff4089891f1712160c2be8a3907520f2c1e4859f11a22a143c48909007208b40b8818d11ca0a4c042835f0e421d9c0ea83e100760e2438d435f8c7e18f43c6899d0ab609dc329869112490a4e31f80cc8227197c35c892501fb194c472406f83a2197c33089110cc623b45c5867300de03f408988c305ce1b2414e88ff038e0714002898b0f11044e32f86611222198c4768113038a254c1a38345001a0f2c5c9848a8227197c0e8806f01fa1984488866311da1e241e4848b090e044c15081c7000a0a4c4b588e48527197c47f86bb124a19cc32984ba8227198c32f88ed0cc224441e488550cf219d45c588850ce618f41a38345172e003c2bd85830fd2147c22081a1070e0fa425d88d1103200e4484818d134a075207ec65f0cc2244433188ed094e010407e82cd053a2dfc5c640fd91862bc436386c9123e23fc2518485090e038c28f85210792059429a8789132a254c0068b91047618da037c1d10cbe1984488866311da004404080fd094e010403788c30d9223fc2518acd090a121c0718151170605940e3811306922d72037c2cd00de0a7207ec01103a2197c33089110cc623b45c58b9b01fa2d740a7834517062e3c5cb858281fb197c5c5866311da198448881d100222e6c03782931362122c2428b81078615e42bb80fd06be25fc472435f8ce623fc25d86c50d76247c49289950c66098c1af84ff0d3126c60e380110ce60544002800b143a23fc4f1843b0892121c36286bb123e24944d889950c62194c2d384ba936304ac0948699173a0db2037c1c7053626a40a789a113622e0450e844902260014024812b0252049447f83710d7601bc4928699173b18b42bd4b9b8ce6230c17386c905360a7447f814f038e00145c04b7d96fa230a5ccc6bb12492e5e0ab844904922e56005800f0f112e4e2c18b918892055c124800c971f02fc2454b8d838a1e225c5c65f0cb623925c4c6110c262a125c3c6390c62088c1334b858e321b625c1c3c90796002c01a47af801e002c00687ae9703071c50e848a96ff197c33089110cc623b405d83c9138623925bec6c911fd2d7e28e8b5e86430b740b480e480df08e4037431f86420c7c0274b7b89a6133c0828407009d1d0618e8740906b152441a853e96f313e44c8498f860e152c4c74b77807e0fc2100c20100192dd618c8317009d2dce19f829896e31834307800a8b1f2dc4431858f12012dc62c3859910c92bde483859910d920e641c8af695eb20e457a40059072001250ec839143926c641c89b08fe720e43f948079072201a3f8c8390fe1003641c800c801720e4005400f9072003a27fc83909fd17ce41c85f289fb20e427e441f9072107a4c8c8391321275e41c89d6932b20e44ca4977907225da4a1c839128500fe41c803e805320e401444479072111a027c839009d17b641c85ec964b161c0c78957043209da528c54b0b0e15624cfc83909de13ac027403b8cc2199401d4987844a0672219c839001e29421aac839053a1604592857c851f04ac599421384261ae435d88f8842723ec35f891a83a7055c4c34141854e06ac337858b0a9606342ae878b0f221e4c49c86e10e7e2c442b8828b051e2b9c0e9827704f610cc0a0821306aa047c379899e96df20e427a84f9009d2db628d892516d71acc47e4b6996d2249434188f296d31a0434388f0840f17542e78243040d018641c800d0016003c0304b678482081a45dc8bb0d6224525b2caf112412d8e44f86b111592b860d585910ae110fe16f8ae0870710fc1c1840e96c313a42694209802a10241044b5f9072101c02784e90202134a4b2c5ad12c92d7605f82a0966705345994b5b8d4a220a5acc15716af053c2694b058b7a2c1215ac2b510e104fe0b4854681f31314260813f01f12d565a8888496a716f431d4b51969222043528b4d11052d3e1318370969b194c43b4b4b90721a5453b84fc9693193c3268876817b02f402a482b886e20aa148c33704e60a425a3c15502ae0a6a5a2c67d06dd2d0e41c853502ce264431b4b418376276a59fc1b903d52cf625084828b9320e42068407020a043402785c900ad2cee1678298967320e42dc845b09621f8c29f82e105be00fc54c83f706fe009a59bc5b909620fba59ac87304e621c2599c07f021d2a1641c800b15092cc64de84d7099e04ac2128504965f20e4101841e965b0efc2414b2b90720034007800b0f4d2ca61e88b2787ea0fdc21083a4964b054c2234b0b807a07ba582c03d03d927561238670904f030424246719072) (ReplayFast.packedGroup 6 0x5c449284a7124125be456888104da0bb2360cb8112de2cfc360429581c60a540754acb88220e0402c42af855e194c56547e989321fa2565c2af0c9a0d5a558c6a5122d2a8e44e82ab1109225615588949257148c00788e780161f9a3f4c48509062a1405f83c5006914c629886368d8b01fc06243579232245c352891485eb0f9c2108070855f26f41ab8ab1055e0d5c4de882903c60bd436287e911ce24ac1748387074616ac2df864f12321afc485851b0d4e002c00b48e785ea1fa44de882911ce24ae007851b0d7d239e4de83a30b5616fc26a810d0cfa00c456547cf8f4e2a8c3c446c583c60d5c15782f505d226f44148541070e16e42dd85a507460e9c007804d099e146c224863704ce0cfc327890b148a246217ac9bd10522db426742af86ae26f412483410476135417a86990d890a961578899054a22fa157c2af12551b162a0863716b90d5e4de88290a820d5c5c6834d11ce2d943e783e91712133c2248b950c9205ae362816b12361abc47c46c5923e23fc3628922972b18dc1ac869897271f3c26a4b8d937a20a44738b650f9e133c5c5c51b104616e435f47cf801e002c3e783a496db208c00789b780161e121abc54107fe26f40f1805b0492091411d84d516ca0fac4db8b6d0c6e19241ab4b898d320d6c2a443578b06170c32a8699130e0d5c0f24b6d80b626f426a8327136d2dae48c868911512476002891d12452c76002890d0cce248a193c6990caa0c9c0948b1d074926de5b68952923b19a44744755936e1d5432346bf8d7e24945b5891c82e305c44918b7f8d4e246a5b6c2490476150431b4b6587460e9c00987ce8a830f9c21083a687ff0f941bf83a283c70ffc5ac800d03c62d944c4854096cb158c5b2454183c60ffc2a08b59001a194c1a0823b049200545b68b7f16b92e06492891d0d6a2302449c893113a19bc4884b7f8b7218dc21083a096db078c2a0865307fe2d6400683411315078e1ff8b59001a09044d081e30ac606020b8c6a502e1129e356891c83c726242a0864d0a82016c12282410302004411d84a7021e04a409280490ca6196c0cf81e306e2262a578c167009d187611d82490c6d168e002866b113115061ff80150a822bc42b18b65001a042c0ab84d10822101c102839f0ba2168c2d8861c96cb0914587c1ff03012bc62a083ff002a0e944de83a3009a1bd42678157001a26840ff834115e216fc2dc8b5d0caa2c3a5aec919122e2cfe353896e95e3055c006834113162ac626a82f50d31254e48c8913922e1a9c489443792a610da2a0c5610a81271e3ed8689115d2626124897f848217422a0c015074a26f40258540886f10dc49248938cce19ac44945418a8220a60ab814f09a11506008898887ff0ffc4e38ab107d20f9c2a0840b0b9e2e44267454180ba0044414810f024a194c32688230a8225fa558c56100ba0ffc00a80110742012c0878828953b1a04476891113de2342536c26d136d271e2b089c69417001450588e89473146c4d24a0b800a19b448649c787fe01744de8011002a0e940258989821e1352473c9bd09a9208e28d897e87ff262432683fe902f1aa447b46819046239c47643ff9312194c1ff84410a361bd44bf44378d02245a1ffc817131220a408284cf07fe110c21b804f0ca629dc4c5c57716c9262640b8015131216e42d783a2931315844c4497f931625fc48b4989902e00541d289bd0746013421085a70b7a017c26a84cf05f2146c22489890302067c4d8c655134b262c4cdc97f12421abc47e498b91fe2e644914989839a0cfc40c497f8d4a1aa447d481984ce18da40bc8170c9a2062485c907104220ec487886d1136220c0a0c26b0281206640b864b102e00541d289bd0746013421083e50b5616fc4bf881891cf199c47349039216240a4bfc51b0dea135417c897f033e195435f8b6d123925fe02f897e8d7f1afc48f86a911f125fe0c081cd067e192448b896f0d7f05ac35f88fe92df247c35588bc92a71a0448c48178ac2205a411c66d11cd206637a86190895205e00a882910320ffc266843707420fa429f88170ca6084a40cc8170ca6133c28d8212902f26f426784d50a360bd434c82128fd326f4267471b84d60a2a109c213123a248436288fc8d93194c2b083a48d8f0a8c155829d0f511aee1c6828a8cf3013c20387f08cef053403f80c6852319ac1484675809601341944665800a0b044cd46638a42147c330c00d1729197e21084250a9118fe12c863d868a0dba0b6c2650b5207b2017c943064613cc273802f067e042c1b4836d059a05b2253c82908221352002c0050cca129a2bbca9d117e1aac4914575832a2cfa27fc45b138d129e32f889c86bf065c142429381e6205a096c25903c9044e05b829e812f0f2401a406f8792160a01dc33f05f9001632f88e50226197c00288ff0d7615da011c1bf059616a427f40058cbe1984488866311da001405d84a7059a29a44c48040800b198c32f88ed093200ec3308911171601bc00281bf0596025c1498a19053a00440a983450046003409681330a3e150a04bc0130792008c2418581009604b4099851f0b52025c2a44293853a02fc3c440058cbe21545c5866311da1984488803b00de234443780390932020c33c86770cea221431f863d0d8e00142cf8909031a09ec149835f0e76027c39087670f1e)))) (q (q (ReplayFast.packedGroup 6 0x8e431b40998ac20e9402680270caa0e8c0b78b0f0b7a02640cc817d05f60c544c54099804e05bc0a8865515fe15841d28b0f074615045b3804b13162a4c18a81690a0a0bec04c851b050a0d9431b82430c3d2d9e37a8aa8961f19542534913961e00320a8c5611379009e0a88649004d22e62d286be804f05443268026907b071c14c402782a215841d185ab0b7226f401388e51226221c569883c90f716842d588658c9a0e8a183c90110ca22e4183887a82a315840a842ad83560ab25a8c0b715092cd628c84ce918f18bc1b7484b909629fc24a88c680ff01fc018432d865a22c2268c51d166a1342084c51d09a604240a286250a892cd60a285449627097c1b64ad388162b4a578c25504552b56100818095a300c40198ae2958f102c5684ab98816146c2674a5391c2234c24a884c946b0bbc52982ec92571a144954a13825228d20a8c15105f2284c4278a5e9427284c0a88653157101f603e803095730be41d289bd0096013426a810f0022081a509c1511207194c46e48878b9e090c2ea484785560b0442341e383ee17420a8c4a703c60be40a88653074a26f402584cf09aa297c2e78b710fbd0cc644f8331110d078e0f1898b1206297c53183e9134a281e0b08a92924f14744d2490382a2249c4c581510b9e101c4de8a6308da0f9c48189a4940b1a94458492b861a0bba493c60f16e218340068ab90cc1240e5498a7715e123d610085d090b307ec2ea41098202042442c804e9153298c2e3860b0b9d2166503805487cb23ac48789e5119d0c9e5098b3482a305bc1ab82f91256141c56a83e907ce169c2de8b1d0ca60e944de804b09aa2ccc076815107ca152434c832706c6195418283610c6e0a6c30188e5169a23845b587c110b21f4445486a3066e222a42cc99d0ea222a45078a171122063442c43e586ae0be44958ad507d2194c1d289bd09aa012c2d38b1d120616f41f2816f070e161456388e51626249c32a88e10f8219ec3da878d0d5e2d4447a8a0510c12c4e5998486958f0be432989bd09aa0e9402587df0022054459984870a4e017c5634ad586ae194c1d1492b899e213e32989bc9097213c248884a917b00345b64879915e0cdc44d41e383c62692282c3e907ce14fa237ca6307421094267434d831a220a17cc4ed004d0abe005810e83c7138c013416f8ac2078c23782af10f20be41a6837f070205bc0f18425074e15042dc85ab0c3222f402486490a0a1b041a0800f0a36112a45ec943009e13a435f48798ac2078c3f7c42508de0e921f5c5af0b720e820b7c56102dd0be61c085d5131224b417c84d702ae1fba0b7c1e302de0fac411c4e702d50fae0b784a685cf2244155887882df078c4db88bd07020abc0f18823128605bc14ac1fd0ba905be41182af03c6250c18e84f309ce10941d385bd0b4e0fac1f48541117a0dfc1c08015069a05bc1a08a77001e1954224819b09ae0be456a416f8c3a24ac1a7801500260d2c0b7865501360a541738b1290470abc45e83811046135c17c893f122a2d5e4728b3f8d4a238a56ac22b0c3a189c225800e904722f42a0815710462624496860d001d208e0ab88231726003a45ec1e3136e22f21a6c157069924ae495834f02a6055c244492b8696120c291800d125523e647588831136186c42948bd83c61b2e2b080268d6b054c54242af8ac20aba359c6cb0d6623e435a88b48d671acc35b88bc8d9723fc48f86cb118516d6274804e8a731a94472439580ba16d2157c1e3055e0e540ab84c7172e14e449687ef8892003a29cc2af03c60e542638b9702ae1fbc4cf84ed09c610941d086bf02ae14e42dc8b6c8fdf009c00a87ef001d14e60fd853900190e560f1846f0729280e4c48350855f078c23782ae91fb2464460ca0311fa1adc4604a038d561aa445a49b789da20a627189a48b6b017c1a84411801a26da1a6c05d029e104426b42af83c626f42a0802700260abc2da84d70c92055c27389431052003c1a6844914ee05aa414c4e7049208ec31b816a8b6b078c21283a7004e15042da815710522e2c0074829972616e448c89170fff1a9c46f45b583c60e564de80270026135c157c12b029e043a0f1c5611052194c4148b59072a280c5cd8b95055e078c2da83910f121e9c3ff8b6c8b6b298c2da4a0390522d641ca82af03c62c0c4a484cf00ae0164531865316561e2435380170b722e82414c395055e26f42dac5d505f213521cac8290ca220a42da839503c62d641578989173a262426984cf0b6e043c205804916ce194c2e887a70f121a943d085af140516d615788291312078c56a81570fde003c0058b3f0b6a16c400b8b570ca22caa5abc15700161ae42194ad5855e20a44c481e316062cfc2da85b116ae16dc3288ad48b6f16dc0054ad58f4e2b543d04b3f967e2e641cf4829855e078c41486531736078c157882916b219345cf84cf0816002c595866117431a942194b9f9736078c157882916b22e763268b6c973726241574b938476092431b84a696ff248c5bf8920905326f44148b9717261fbc2674b93937a2e4a5ccc04d040d2e5e12485ce855f15841574acb92922b2c2674b958016110457f4b8d95fe1e125c4ca77009d2e0600285a312452db64d2851b0cc2003c0058ab995722caa554c78915521e825b2c59f094d2d7624888c4967f10741c0839e894f) (ReplayFast.packedGroup 6 0x238a142c00d001e002c3d784910ef9095e27285b484a7128c09f420783f208dc103810b09ae2a24241848b017212ea11bc9890435087610d820702162ad45b08a910cf1086e3078b2e840f003c5428ada83f3102c30685ce83b70d0432f419b8de61cb40ad416f894629ca06ac45314ed02661318b7505ea0db4564816115220bec36281f9043a0354150402f804e00bc04c842504ae138c27688b88283003c08584d6805f009c04c8425005e139c2768561074e169c0b5402f805e20a404c402f805e02642128027074e169c253402f96ca009e0cd8027040e026421282f705f1009e1038561137a026421283a5004e066c26b84e709e6250c009816f005e043c0a281410b8610744bb8b128283081c2b089bd013210941d280270336135c00984f3005e043c0a2805b00ba139c4a1816f028224b449f8627043e0d320a0c5410c3e29dc20e402f840e15844de8099084a0e94013819b09ae250c2a086fd02de0c7414a810b005e170c30c844b001e094c0ed402f840e158404c84250336250c18e82e909ce1a341d3816f070e16f432a82fb043610740178b550282290c14289108283207441b890d10d60504482419b8336081c04c84250ac20e9c1d2801307d215044de80271662135c27484c68337081c04c84250ac20e9c1f585bf05ee0e942a089bd0dfa009c0b78b3109ae13a4085804f052a1864225800f0d8208dc0cd44c7821e05142a343eb840e2d5c47040d581aa072a197c32f06590be627382f88727217c0d5888a85eb098c5ba836d06d205a41724207840e026427182f9040e009c04c84250b5e0fac00985b914c6138c276899f09de05bc26b8393098e043c02e805b05ea187c53b88fc898f17041318b7506da0da417089e28727081c2d785b914c6009c26b8099084a0fac27184ed133e05bc496893f110e1834313821f001e05141b685c08703152c4dc4365806a00c424442578b4216ac1d3402781321094013825705ee05bc17c84e709d214bc360804f0ac20e940ff825516890be632486be85ef16bc2dc83a684af1934013414b96ea0bfa013c0270132208c0a540d5847e0bda013c0990296139c2798943040e009c1bf842502de0be41c98257083a194406a83e9074d03564bb836d06d21fec06a848685f302640a584e7128610940b7841d12ee098c1b6843b14ad05060a088988297052c1ab4207936e02620a5c027002a0264263816f127e2b1c44381ff001e052c17c8207043e086c1a6c36d08390be60fe89431349009e04c816f004e0d342b082f8869b10941a683a5073e16c4253434d89922a444cf409981320e041a6864906ca133a1c9c5230a4a003a0ffc51b0a3a003a0cdc393002a066c2e2838f03fd0d9604c838106ca05444a944d182d2215211bc31505ae0bec11b83688727158c1c981ff96ea07fc027436586ca0d342dc85af01320e04009864d09a20e9a32fc25d06d9134602587df09a90d961a6864909a20d942e0c8c1124a23fc36188c286cb02641c0815112320d342dd85af013200542e0864f0a820e0452f815105d213442d2816f070e197c291800f04ba19f431b89d505320d9232fc2e90a4e017c0e58a451676242a2e0c64d0699134604c83810a3a146c0078887069a133632688dc87cf1aac459434d81320e0400983e7069a135452f8aed0d3111be44589e9109907760ee824a87cf02641c08151069a194c34c831b07cd107620e8923117e1adc47d441d96fa1ac435788b487cf22ec47243a390ee0e5e0c6885e869b02641c0815106ad0bde11c822a83ff07d457841e1912a21f20edc1f503b608aa0e0c18d10d5054652f8ad3110e003a04cc1510c920264267841d07d61afc282856114c5026601381510c920bdc4da8a5f15fe0ba404c816f070e1e1443d834d0d821afc30c851b001a07fc17d8b750ac207842e283e9072e197c1b1824b0382242c3ff891883c309640f0434d869a05421b2c81712150bde0a882f7069b16bc2dc886485ef05bc01382f7069a2bfc3e7434d8ac2054432689bc82a305bc0138151069a0d940be841d137a194c5ba898a86cb05bc0138151069a19440be898b083a2dd21a6ca3d0d320d344a48aa8869b28f41a68aff14be015c5b6434d899a0bf217bc6f5099a06620bec4d505ee17520a8c027013215841a6817d06ca26d452f83570d320c7418d8653074615042de819f02a2017c224881886cb158423784cf0a0a107436489a483c306d4125417d804e0d342b0817d02de170c2e0861907ce129c34c831d0636194c1b286b3137a134428d84d5001a0bdc0da824b03c2060221dc43b089218da1b2c4cf09a61074082804e869b009c56589b5171905f6013816f069a164c556856106ca05f4102800d02160c0a1b2c5a70b5222a20bec561004e129c0be884f15fd0d362b083650b4e0e8c3298561004e0d942d3846f14c6297c04c85a915fe1e141d0804d033e28e41a643ff854e00e4054899286cb0d9432984a686cb1584013809902de0e941d189bd07fe01342d68aff14be133c0cf8785069a146c22482130b06291c18d86b2869b244c0e1800c850b20fc412890910de22140a0889c83b7076c1254243869a21b20ccc2050605026632d809882fb005c55f878881331b2c04c83e90ac20e8a04cc64f0ac202641d185a7161d026632a80991349054600689130fee)) (q (ReplayFast.packedGroup 6 0xdb42a282cb029e18ac501419383ea0bea0bec06d11c105be132814504561e1c27989a102ce158c0274125824a2c0c5bd85e903f504962748257132205040fd406d80da194c03686a5005a2c744d2898b121e241c09285c702fa0abc48b851d0a362cac28c88eb0a0e233c0b7826509c616140a2860f063e2d0c441819310a60d6e25682dd0a920dbc315898883270ecc33281930f660dbc31f89390656186c44d42af82fa262c35289a500da07fc48b421d895a29ca0ffc14512f62dd418f812906522644084417d93161a944d28b1d00da00b44838125119e05bc2e38265121e161428a885302fa141c28c851b0a3a23ac59583b303260dc41b482491686245a0c9c2a3059619ec44d87b30eda20120bec6a5131626940168b1d00da241c09285c7122e1a94132851510a6241c09288cf02de243c2a584e3107620843fc85850a8223ac1d9817d138e22bc32d88830582199413687b50f761ecc3bc879712721db4232856d076e26ac34e869b0342118423e889b013e0b2c14e417d84ca25240c98b7a824b243c2a584e3107620843fc85850b7a0f8c22d84ab10da141c28c854911d605a442982c7092a19ec3da87b30f1a2a7c01383a90a6501b63578573167e01b420e88f70bca07e4092869909aa297c0be8887064a0aba036cb3f00da15cc0168b1d0b0a195428c851b0a3a081c5aa821d03fe0c1418d89770d2e1164017842b08060d6c2ca85c70822099430e863713aa276c19384b902d20d84014884703ca060c280867a8973099453e836f05ba12e22cac51906b60c140168b1d0b0a16f446c885f11420e8c15f8961141d14ce299816916ed0d6e2468a5302d229f20ffc573167e081c10e806d0a32195401686990c5a18ac4ca81670a920dc41b681ff06b6171c28a84b886b716f425982e483ff147428d834503fe104210ec1450bca14d2103c6b1116501b62b986af167e01b420e84cf11ee04962f284070a6901b659f8573163a01b426984cf05ee081c0928a890d320c6c4bb8325166611642458594840f0bdc26980ed0caa16142de845b040e087429f816902c217dc246849f0d321b14182831b06c20d6c14d87c10cf61ed43a888a1142e222a17bc5f906461a62036cb3f0ae601b417b88ba824b18ac092899485ef05142f2804f05ee1a62036c8bb0bf21a6418e804909a62ccc10f8b0300da07e42e883cf0c4a183c24585450a7e0abc0af84b885ef04a42694193809226440c982f68b6b003c3d245a196ea0d041b645738d5e2cfc27388d68ac70b540cb81e48ac30b2c58c87d715a1154e2ae84170bc11506271851909322cd4544848288672dd4219422b828a099416a831f06d1051622c814483f707f458081930f41049612b8545024a134a087c1f9001a183c47a410980920134271897b160604240878b7103c616da0c9c19303f608aa28ac2dd0a2305a41b844ff881a1ee2279c1610f0d13be20386f4828310340fc8237028113b608284d6876f18141db856c898f26445c4444b8c1e09741a08b4306d910ce17e82fb020a10ca0a2c5e7005e051210ec04f02ce0872219c1fd009d05162f3840709ca10aa036c5e509ce116c34c82070a7e04bc25984d3099e0514203897700d9009e2c283871402009a217c16909fd105618d86988813116c24f853e87db1d8c00f43e389c62bca1f0c60512650d5e1dd80348613213424b88c485e31164027402d8ca200b20ebc2510ef106a60598030828715442b6402d805a129a067c8770556222a016c4090cb200b402940998db61dac1f640538cae2382016c099138e0d5c2f181f90b6216cc3108b1d0b0a26944c58b550d5e1ac435287f9104220ec48788af10da233c13682bf02de19ec3da87bb0f6626743a8879712721db418484c7019e23ac1d980530c061a7434d86050ba20f9423e879b03e2190423382f10ae204f4016405387661db4532855313722c1c2b9869f0a2614442a881a900a6296c01640cf857e19ec3da899d0612233c487883b10421fe428c8acd10a6250406786030c0a181c2e781d7081a2a2409c848b171e112a067c03908ea0afc33d87bd0f6e1ecc3e687bb0f2e1da441d88210ff212f41f086a3082a033c28a83b1085e0f8a067c143019d105611681a9165615cc06083a913050f8615f867b0f761e5c2a987b5133a250401c83090f7a1edc3b483390676075c1d883e107c615b420a855114c21b643668715010a019406841d780720afc33d87bd0f6e1eec36f86db00a61bcc3b587330e2610cc0ad8065075a075c4e880850059131e44d8879128905be24b849110a623ac471851909c605ba25dc30d04da0baa225c8f5006104ee15f82c71089033e09d80ce88670b1c01c867b0f761da41f6c3e107c6105403440998132129a1f5cb750075088618b822105f5026604c85e306ad0fa612b89a4869b233c1d988ea86970d2c1a4800c8133194404c84a685eb134c26781050806013a10ec257040f15141f6854281330d5c0fc82370132198449381f9046e19840858207156a134c17e8a91026a19e2103c3431315026604c835703f208dc49388bc81330d5c2d885b305ea19640fc823705f2042c10384d309ae101c4d2898b04ae0d0c04c420783f208dc17c810b09ae2a2432b82071422087217cc00b08650bde58187a685eb0d5c11b81f9134a1a94595810b12f6) (q (ReplayFast.packedGroup 6 0xa220ec41d12011aee113819c85eb095c17a423b847618e212ac2550b41197e17081690cbd1ade0b381368d67095c5bd467d848e175a33dc0350062122a12dc25b0cf306ec0f6410982120c02133c63b0c6208f4133466581822a12134c3f707ea108413442ad916e2244156886289db1c5c0c843b5844a067a0a1c66d076a050a0fcc40b09da07e232fc4b515f918fe3428689124918b60f781eb0472073a315c25d0bc6183c319462785be28921b0c8db06c2228230dc89f0d5622ba1b0c64906c116de2588a9286c316dc208851b0a3a09d41b085c88c3300fc54a436191c6170452088e50d4e237c12e86190c4e155447286a711be00a430d83608c4f087c0b482e1096a16ec1b78041068a2bf230dc5bb08c30b7c230843e8c3309742dc8a1b0c1e23722f0c5b908b626ea2e4c8b311ca1aac47145c585c212dc3f144118c9210422e0c00b001e17022e1c00b001e00343be45c1801a1eb22dbc0b311c10f862c583e08b2b2a142ca43818b120e02056c66d051a02b405586ba8b5f19b454f45958ce21b1a0cdc6551699019e033819a8ae7172c2e443b78cd20eda1c0c66d0701158e33789fe8a8319b44dc453d892e1992299c66f15c1043e002810e8a6317e453b450184da24aa156c66f055913ce3428a6c89df0b2c31f44d18b0e259a265c4a312a1131e22d8b36897719ac40d41c7838e287225cc0050cf50cbe174832e854b09d4152446f8ce6212a104c05f041110ae1148af4862b0b7458540718c761b4403840b38c92192c05942e388ce27b216bc4b505ad0b6e25a82db0cfd0b5e171867e816702cc471421f896a0b8433f40b38e6e104405988db11b210ac1678b3905ae0b7c170888b064e23144e5866f062a087c46940b391421044059867f096a12c401484a10856193c23088db11b20d864e588c511a60d84472446184ca07b40f7817b130e06741b882270a7910ae1f388e4883b1644431441191c6100e46b83ff8d522392059c0270c92009c32680b287c71cdc47140b391c602cc39b42af848a073a059c0270c9a236c013864d11ca009c32688e3004e193452286ab1166009c2d788d9004e16e410f88a10b7616e42c282af0c9e02cc46288d306c3199c1d9828f0fc220bc406885f10ee213415e87c30e761cd43cb8a9f0d360e02157c5bb0b720abc46288d30a96199c1d9885f11160e4c426827315c20ac43a3846e86b71d7c37d431590be222c1c9887707460ffc42642af8b7216ec02082e102d212d4074854715fa054c46340b3859e16e42dd804102d212d407480eb0a8602cc274809a851f124c42640c38026030a10fc4a1132e120c544821e84570a9c440421f899e0a3c26b41498292054c07441ff84be0d9a0fdc685097507e64c881f883eb0afc3e141dd82ce15120dac2dd06dd05462068150828302d40184027828203f40138141025205f6356865311bd05be43982c11091051634488148283009c253412d836a04b2087c2ab13cd00be15d8844805b28ac46f4027805e03f44d2802f028216f44688925021e00b44848923163a161428c851b0a3a23b4330849111ca05143ed88b1131605bc33d82a30cb62214551802709a218fa0b7c51b0a3a19842de88d11222146447683b30922141c3da87b3133a1db44f2847d0c8a027c32d8aaf110a2a8c186802704f2215404184ad064105160a0802f021e146c28e866104b616f446889230a3223b42488507005a2424488854b163a16144c58341028a19ec151836f06d205a418a8855058222120a2c34111a2244447683b30f761ecc3cb8a65153a180c0d0824b040624620a0c9a5131600bc437802d0b8e043c484892312222c742c285190a36147422d88ed0cc2050447284ab09c6196c549888502d20afc05788550f1e12544b4414184ba176448c860f0c6d043e01780fd134a0504017810f116224943ed816f005a24244918b1d09c60f8c468865b110a009c10e8854804f09b418684e31222152c41287fd107e161416084970cf61ed43c6899d0ef2009c1c58b25150e25044af82790dce061c04186cf08e6119424c88ec828300bc472410f805e05bc087802f02de26940a08256821f24644a4810f16062dd43c485e709dd050648c83170bd207f40a08145060105be01780fd13150516265810d10b21e22087c94916061e241028a3d0602053c0828991021d01b60ab89ea805f00bc03681298ca62382084c24105f900be016806d120a24344d2898b021205bc28c88e902fa171c46683b311c2245427188cd0a3a146c17c825d0a3223a428381450c1e049418f888103ea214453f802f132204a426a85cb03f607741b741fb86560d140fd402f89c600bc29884730262174410f867883eb0494271825d06b505f648689150b7a21ac22d851d0a360be412e8305028a183c0928b75063e131c31b88ad110213a42ec826d15261ec425982bd10a105be036891500da26944c5810903fe2382084c98b134a00b4036890d02fa042428c851b0a3a23a417c825d03ea171c4668515076600a44288a7f122a147428d82f904ba1454428851911d2141c0b7812511020dc41b682cb065607ee44c861b13f620120fac51d0a360be4271845b0956152448a812584ba183c5a14109934a05f4036898b005a0f8c2e3891504ca138c0a2812509a607d40b389910212013a0fac26506e2) (ReplayFast.packedGroup 6 0x16402b80068433182c2f386350836173a109c5e708b218c20f5c0fd094e182c2d4857d01fa129c4c589a50c1616a457c89910bd209944ad863908a606f400381eb0af5084649d84b883db2dd41a1836c83d707ac4ac8a2f16ea0d0c4a741eb96be0e0a0bcc1bf0b522a0209ac6130c22001a031c97706d5010e39284b8806b1a0c3a9877b0f960bb417584c10d2605e41bd841304220a4a006c2dd1309002e3a286f90a960ab2004c27b04ee047c10c8008800f002c007800d000e0a143304021800a0acc0d58b20802f084c17c80170b6a1abc3304017802e1ebc007800d0016008424c87ac8043005c0f587ae802f198410982f9000a04d4007800d0016008433882830b8600d403180170b1a0ecc132804303da0a8c16a82cb05ba12e43ad87a908be1eec3d980a90f2e24e43b6810f089e1a8423e40438506170c10982f9006a018c2c68135001e0034005802700862c243af87bd09721a942ca819b0f4d00d610982f9001a003c00580350ce216042d48aba85070034007800b006a0084338801704ca116c2de81e907ee0fcc31d84ab0aca0a0a00bc00f001a002c00b82130d5a0be2142c2130d4a0be2141c42707490a062d48ae884d309b44c74239884e0134133421b8b7625e20ffc4b103fd04d609a82138c9a17020ffc5b9152d07ae007800d11cd06ce049816501c5065e22a87d8826b0034005800f026a005c17c86b9000f001c3d34135801a003c00587ad05f21234006800f001600d45428197090e04d20cbc19705f21234007800d0016009c0d987e7091d06ce246800d001e002c01a8021036606dc3f38284836f116c1f841b3891a0034007800b0366117c24a87e70f5d06ce0d9848d001a003c0058021150a13dc2388b2b01c605a435e87aa836706cc14285290a0906ce006800f001600d454289c2832f0be4006800f001600d454281970b860a1424b87ad1386117a0cbc2f9091a0034007800b006a008454283f708b6123c4b187ac826b0034007800b006a0084142848f08b6169c1fb40b5826a140a018c0b9016a1afc01841958902055410d416d8fa61a8a0b1c4b10c4d04b61bf8aa681cf288446940d3865a0cbc19840cb8472274a058c3ad076224c204ac26b0f161e4449c86e10e7e2c5c0ea80cb04f5024649a86f6811b28bc33e4033807a0b743d2826502da0c54338815d006608941b84033807a00cc13282dd02da0c540dc808d02ba013c3c2837102a604c4070408d8096013422b819d073217cc22383f28067195401984b3096e269203ec2dd007a1df40f6403380fa0b7401e80e713920244399808d02ba19540698033025a058c0ca80b1032a00cc03e873302ba00f416e80e7012a16b432c87a5001e2c9a058c0b1152a0fd41348421032e013a0cac07d007a19544e480b100fa1ccc01e82dd01ce0234019815d025a00d41de800f155e0a0c316416389120eec1b240338366195403e803d05ba039c04689c90f42084c16e803d04ca11440f6831507ee05ec1dc803281a7195403e803d1392034c058880881a701f4399815d007a0b74073808d1392149c0968357007a01f4399815d1392034a096c195025a0032069c4870a4d024616e809102c628ea03ec07d0caa16fc2de84a6816316fc3d0407d81620d9c01e807d00ba02e40ae865905b2034c00a8b2881a70d9c16e807d02ba28ec05880b7007a054c316828106d501f61b382dd00fa28ec0b4864f136101f6058836705ba00f404a808d0122034c0db807d03d60fd41dc83bb150a031c12c8678836f00540ca86590f4600340db83bf164d07ae03e838f063e013c12f835e81630d9c16e803d0b5a1e940588a85078207ac1fb808d087a269c4d180c6816316b416e803d0aea0d9c058815302ba015451d83bd01220fdc1fa8421063e07fc02747a5837a09640f647a18b7a084a1b3c4b3096e26c21afc35f03da0d9c14b81ce86bf017c02d825903da26841b341eb85ba00f451d83f707ea058c210831f06be013a0dbc031018e06540db81ea8f37004c0634789858209c458f4583887a11242a34097816a025c2c141c9890a02e40e441b5865605a40da47878bd21f54319478582ba06d21b0c59f0af50726005836082ff05fc0e4477d862a05ec0e74763912e0aac43f412f86d20dbc5ba831f045204bc19447158e2a232c2cb89008aff16b42bf46fd8b0e07a40f781a1054615bc4b984d0855b0ab44524433934210cc37e85828e8f241c4d6890e8e6f0a944948880856b211c15a88448e670b7441842618bb2174a0cbc261032e07ba38ac5870b1a232237ac5970b3221722bfc1bd0afd1b2e53185d6860f0c1c45346c98c2e20b2363c6170bad1afe4ee800c874f10941d3423d888a11242bd4239847a08e42be46b387962cf233dc21f09620fdc313803e8af307f42f485d0888f15e431a443384362684223857c86c3003c006867a843716044ea857a816710443398b4903f20d8428c80b283f310442e481f90a36147410d83410b810f8e1d98ab6843719241f185c1043623720fcc5c908221b1446e81f90d6617a4219823706861702219c6bf08651b1632483e28d87035c2e446c196ea0daa2e4c6490b910b5e2dd82d68d7f01342728b7a8c3312c4313821f0c3108ee55e823b069d0d76229851b0c72098c1ae82570a8910764e6841d119111862dd846105ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1e342c2812d0b5223bc58e890d122a255c2a585d90ef21574231838711d212642c6847306922dbc31b85d108a607dc0034287847215dc0b881d1050e09b4342830d133a283c13e808306ce0d4c34689a50ea203241cb82c906561d342798701022e01d404443678d1a26942bb82a304ea001415f82c10d4a018c551885504ca132c1cb81690a2201fc1de812d0b6616a41b38909102224421dec4530da218e44df842b15bd0e9613a82bf00c60aac4478889088e211a1cbc265064505c611c817086ff08e43468621094d0dde1b48675025d0b6e4868a0b122a1de42f1854b12090b4e40e87f5126109a62d98af882eb085c5c2817484730234326823884cf293c02880fa8473291453a83e7047202cc4ce82750aaa1a9c46f85a5043e160411dc84d04760af442f42398472100a11dc39712bd08e611c82e90d4e237c2d288dd0c16263422f85d704260e0a11cca7511b61aac342826d0d4e199c2a587791166039c4ce830d04da09d446f8403094210fc1d1885f141e09f415382bd0106222c265884c83ff20bc0ff864d106d08963948a3483ff1a9441f41758aae05d20e9c04d0092140a0cfc5a1000d027604e801303520a6a0b6c08d10de0afc49141658b3e009a096c5a9004d04ae1858a3481bf1b5c36c87110d9a0ddc07c40db907a2d4414d40d1823a047c06840d9844a04c402740d387661cec4ce8797046a0fca065c16103d902d62d584b10016116c2e2864b0cf600fc21e83bd07f21fbc503408d8c9a2392040c4b107f20fdc1bf860e801716e422d8081047202043268425096216e433f845b001616dc29f80df02be059440481ff000e0dfc2f085f30749002e040864d096216e433f842505a60b6c22d86490c961fbc096837f016607fc5b480b501b2037c24385470016017c2c18b868103193421284b10b7219fc22d8649098e2a6406f85490a8e111432580d30102032c5c380070c16147428180491536099a040c5b908b612c433f84251532037c2a480d30c96131c2a3844501b2036c32682d305b619240598b69070602d428180490256099c0cf8a9b00160eec2908081000e08ec0cc808d15a9002e449850701ce14a402d81d3170e09a4301800a81a7013421482668017034c005816c884b116c2dc84b1007e07fc1fc837f084a183e325864d0749029e05380a3126117e638586e48be327ec4a345c383d62442084c5c30212134c26a8441000d170e085894a893b02ec2c6849d155e16fe28f80068b6b167416384b880870b1c24b80390085124e1d984931009165612486b48a1b118c28680a708f116362908826846b15c411a856c884b012c22c8425106916060b184608aeb099422d8b528acb29dc5b7455196de0872298c00508c6124457545278b1609ac0c682770e761cd43cb89390207158c34e81028a130584314845903d905663348158899b147c29080068903133424045058c661b4430f44fb84c62dba27bc51f0a4212de09a800707970974319403187920f2c018448f826a18d2240c91508f71a9448c414d89662a4a088c4cd122901fe1a28347000d004603f814d002101fe03f814d022111c624c83cb090511be302897088bf182c5408787145d115e2d48af8889f12b423940178d2e005a223c1690019110e2ee86d8884322843298420887b116c06581350f9110864578399140a22b21aac1bf14320b2c1aa441b859e19fa1fac16716650fce24983b308c619b43b3876f08f61424053809887331934450432382d20b341b7406187e22dac458839907e622c440784e715721a644bb8323080e095c443806087e7179432488ad11621ab4455401784ca116c2de89990c7617942f885f9132a275c0ee8167089201b41b68249002d0e6630d864916c50c1e251885a8563006c1cc42738a961bf204ac2b1012904b600a812c821b09cc18341038cde251202ac10300a9041e0838054817f02fc02a408b81160152047c08f00a9026e08680548027004c04d411180260442008c0110221031600880c4818f0044063433182ce29ba12bc25706610fc631f87db115d0f8e0cc8b9112b90ee623183e28763193405941ab83560a9c2c58a6a8733130c260811706ee24f21c8c26b031a28b2038c6bb033a013403841cd848a07321c7c1b912c90dee13686fa86d713ec4bb436791da118c479435f869218da134c885121222c4461886f1222204c1344307866e251a040c08100a9002e193873900160c1a031c06306bd0886214842b04410d661b584fc80c7215c1608843058605a43e082a310de1a94356886d10d20d941b3800708a6018c1b584fd06b215121b5c323169d0d6622984490a6213f450a869906b210ea031c2a30f820b0c42b82c1108621bc356886902d20d94352886d06ce001c229806309f617dc2a284410892173c433436782d20d1c03184fb08b22d1c2a2436584ba18f21afc8610d5e21ba1abc16909661522089c2d102250d26306860f000d0cc65af8a5e865f174422185d4865b1854514431f82ae001a184c2cb13510be61a48ac284430bf4110812b009d0b662a8883284970ef41c883ee8387001c0e182010c2e092a16ac521158906561e484830a3e121c0ca8482856711bc474885109262332156c4fd0a910a1618488e08507055457e40658686001a02bc5a904ca079a02ac05500ad0166389806480af) (ReplayFast.packedGroup 6 0x227406388f301ce234406e85850b6616a448480fb9222094416c838b1279037607382651246060c06e805311d9039e2ba842b0121037624c80dd0aea10ac54940dd84ca215449188d10052125c0f480dd08562be430180e701e3195c48440e79246001413985c30901037624c854308e6195c33182470d962462063c265124604b4271809100a623b428c84990a8502462558a9280a72154054849503a20014412801d0306234401481e903422c5c3a4874b0ebe1efc1d584b90d9e165c276402786fe003448f82390ea22674342830d0d1a09b42bb89a504ca009c13c8941022e21540da82ec804f0dfc006891f047215dc132868d134a248c3a8827505460b045518855072e0cac03f84f3050e03cc09688f2801b08e42bb8031003a060c1bf82390ea21a3413a82e9004e1a9448d89a502d205c4435826505ba0034288832b0cea07ec2798173041e014c48281910b661c5c14381e7062a26840ab8091018e03dc47788e109c60872063c169001a099416e85b303ce0a1c4d0815702721c340f785110d1a031c07d813101ba12f42a186570a05024640e811501e203cc2f986cf11de159c1b9839f09c62d62029c75104720dfc48d816910d6003419584f301da0b7413285110062060c346827505d20244029811501e60ca44778229122a059414381e70c660fcc03f89a10b2a182c1908157055e25ec25740918ea20cac0fd81f109e608e4018818306fe246c04882650d0a09b403d80f70ef223bc4f08165122a0d742e881e7134208a412b405380621d4411c837f123605a4435800d065607ec107817309e6060c048881d03fe1f1c342830d04da0ba402980e70272055c0ba869309b2087447041758bb605d2073c16910d6003412282dd03060244132881d13420d441438b23052e05940ef825101d229a43bc84ad01cd014e11c886b05ba00c40c1837f12360244132881d03fe1f1c3c68685061a09b458281e700ae23342c28165121a23bc12880f500a60e2c0ba869282e308e401886a502e1009e11c868d094e08e43468027133502465c08b1d059606fc02b4027806208e4352817104721a944288185004e1a3413a82e910d6067444c82a90121067616582c881231a9411c8851133a0c3413688e1150e1bbc40e8185004e14ac018801d03fe1d443e386850b46226450b833703f605cc10780910d26067436c84df0e321b3425f81910a9a1de20cec7c7061a1a1413681ff047200c401381850d4a267442886ef150e23842d187511132285c19b81fb02e6083c048869301da136c477819d0e1e1ca4133419d903a007438c86cd032215343bc897b08ca1464474409190d6099440e81830bb22be42ba802903d2275409c81750bb602420bac01d0dae1b640ba87110d9a1de423480fa830b1a942c28031003a08e40ff87510f1a1a14186826d103a0594477818510d616cc2de85a9120a233458e890d031e061c16c854b0ef20e2c49a82930449061611c803102e323840c680918cae2412013c03104721f1c342830d085a05c435280270d260244477816582ca04b40e08904812308e440e8031003a07fc3a88685061a09b426e84db00a60bb4280820f0dd1014e26d84dd0472207401881ff0d0a09b425f80f700a621ac2d985a9120a2c74486818f03ad014e40e801d031a0614482859f163a0b64486402788a605c43528239103a10b402e868f004e23bc04880f3033a176c0298904812300c400e81ff0eee1d44342830d04da0bb4280869f06760ce40b980910985067601882170bb208e400e837f03fe24542548349031a18dc132886a804f17640138593090105c6352823911c208e4018868504da114c0c1817110d60634482819d0a36112428f88ef0c6223a4231823d05b5067622981f70da2159c131839d16de0774027417188a609941bb403184722674342830d0d1a09b413a82e9141e09f4151808302e215dc4d283670062067442882a9057a2264470886b04ca16cc16486d1137e114c0fbc5f50be62dbc0ee419d806208e41368685061a2674507827d010605c41b3868d134a15dc1518169033a21ac07082a711320d9405b800711c2114c2568a7b027e0104222839b0b620fba0cec68d047226942bb803104da1a14186899d141e09f4041817106ce0a8c13285b3050e031c003862b1229031e0b480c7001900c611c826d0d0a0c344ce8a0f04fa020c0b8836712461a344d28577054607fc3a8878d04ea0ba40fb8899142e0a9c154811700ea21ac428826502d20dbc1ca8031018f054c1f98320806321440b4826506de14444828083000e26841248b05018e152c0188915121a0c8414085a9096e015c25183cd002a1aea063c851160a233448280830036238425680890e06031c2c2855b0716110a063c1e70c661aec215801515de11ca018c9050a96245448682810b5212dc02b80310452031c0ce41f784da1a1411c830d133a283c13e808302e20d9c482868d134a15dc15187c703ee21ac15e885102d20d9407080b7000e114c1fc84d90d2624542ec834914ee2dbc47040e181c20394259804087f305a42a483f3895a2382143c169077a14420fbc23904da1a14186899d141e09f4041817106ce1a344d28577054609d41748265050e23840fb82c908a60dde31c860d12290b26132807f06de0ddc0b08575000e00a412d41f784ca)) (q (ReplayFast.packedGroup 6 0x2063988a6680232374325808d05da193400880d707cd004604e82ed0c9a02340fc8011012a236c3ff860b0b4a084c2bd80810af90256176864d011a0f9c04e82ed0c920234326802d11b2217c2c58011072615a43f0815f0cd6193c005887701660e8c462826b054e0b5c4268311061e00e404a81ab13261c7c0528793047a2c4204ec64905c61934201408182fe0e0c2eb403b88c60d6c23c40118c9a07e40e586c30c92193c5a4885f14ea0e8c008814111660b3c19f8b73135220f404681a1038a027c04088d30822066402088c50076166c18c809d1506213414782bd00721b943f681d48183100c171408185c603042e08081080500462e486c303f2004411f4209873222b203bc08d124501ce03b807283eb09c410841d7837e0cb403f8a188133075c3c1401983ea006404c41d3892e273a06dc2cd01b5073e518853481cf099407340a189761d64050819c839b03742cc818d13e505ce5a5869903ba2652078c20303fa05cc0038401041203c20e5c2d311de23cc0e5865311a901961a0806483971a9447841b98bb606e20c0c4ad0939058e30586348237080c00340a38a9626ac11a811a810b09c405180850199057e326888a81f703ec13f41558fc2095a0a4c49f0786169c4f88195017e121a0a0c29705d904fe39f895e82670b7451340b584ca1452059c4b5016601041708a8302d203a40998155027e02d42df407380e60a32099c0eb0a86151c0e9813305e102de0af80b701d104fe25a821f02d20b84074814102c605240aa836f0c5e04fa0b1c2e102d2073c32f4141896a05a417080e915060174229865f027e15242208445074e04cc1c284af035102d60b480bb04ba14441b783b502620734120818100260502040c51f0d65002e2dc845b0016058c59c80b5007e147c2908081094906660b184b1083608fc2d58010816b16e422d80b5167219ec22286188103020400384270bc10046167833f00760a6c14c83190022066417c81ca847f0b3c19f803b05360a6418b831900220c0c11f884085db192417140b582c602d2083c10705f90b8e32688e282ff08fc0bf42df929a11ca07dc08301f5000e321826f04e2157400183ec85b70f0422883f685af152c065c2a70a4d01c631b845308b2032c003403b859e26a419f807100750b4e32688d4823707dc38e81b080b3046c02c41cf86ca001a0a3c1470535005602e805b079e00540e742c98dc21dfa09bc093026d07860f089148563026c26a422b8f8221ac1158898855f1c2446d42978d5602320bdcb7506d1014e02982d281bf05ec02980de81a7014c0bd80d2814f05ec02980a6852705ec02982b0816305ec02980b0806b05ec02980348013014c00440ad80a602b2140c17b05c509f602988a280cf05ec033409980a605ec04c427382f6014c149426782f62a9212bc17b12690946029817b0b5d09160bd8a36847b014c0bd83e0847305ec0298a588467014c0bd86e8844b05ec36a400382f6000a10dc17b0bf9085e0bd8053103d08460bd86cc841f05ec36741ff82f6014c49741f782f6014c37b41f580a605ec37941df82f6014c36d41d782f6014c37541c180a61b5a023c053008d06f602986d88373014c36941b580a61b9a0cec0530719002e16b85c5001506462c8854083131bd443a886282bb16f41f740b982ba02e4072414d82d205320c2c06d0a8d05ee39e881d101a20943528653104105d65ae88d282e708140fe810701fe101402741298c9204a20b8c5bd15f1059632686c4803b118400e41538c92193404683e711c504b627a8a7c822b099408a4017802e15d208ac2dd160903c602a804e81cf16cc4d740dd8b3212e2063c3c7000d01c6509801080a7014c329882e80a707fc41d40318d4e0232013c1610a760d7a00ec2df04ca16ec10d864f03de05ec038400d801a267411c8923003a21bc0fa849a803b08e4013801d0aed009e11c868d134900761bf800d123e09940138239124600c40ff87510d0a09b413a801d05460b045518855072e01fc195828703f613cc0968173041e23cc07b80dc803b003424d800d061a1a143c687c70062060c11c892306fe247c4ce826d04f203c446880c700ea020c1328027000a07fc0c781870b2e037400e885502d20b74223828703ce0cac4d0807f0342054c44e80e505161234108401d84da1a140ff8239006200341bf891f004e061c4ce830d04f2031c03a818f01ba1e343e38183124603c4468859704ca07440028825003a032424b802911ca12e40f781e90f660b2c0d08939113a2c5c1458053014a0ccc47681750932039c34981610a420622078c0830aea26642ec869309b2239432b84ab121211cc5038387026a294448840c7933a0c3413682790106009c1bf800d123e08e4491803103fe1d443e3878d0d0a0bb4280832b03e205cc119820f088e215454388e5018e058406e80f10aea266432b84ab0bb204d448486931222136452880fb870e11ca078c1610656111c42a8265003a060c4688029092e07bc0f482cb113a0cd402988ed093203c4073c1a1000a20942cb84b90f761ecc3cb8939162e027c0738911037206f45c1848681cf02c44d540dd83a2248c0028825003a1e342c2812d0b6616f42d488f3121203ec46840c7933a09e4223885511ca2a1c041826503a2248c0028825003a1e341b7836d0596) (q (ReplayFast.packedGroup 6 0x11ac07b8754802b128c223898104ca0d2430685950a420d0c05c848904a619d406c80150c4a079a009c4a3088e05a40b182650b6609a432b862b050e0d242ca84cd017212240728013079d0dde155812901190d5e16385ce843317740c7855a82c709942d48357131a086421c816286af16a4132844715f20a1c09a85950a422b0203ec22b054a0ad4025807d02d50cbe197811084bf097c1b5835708aa25da15fc2ed00c90ad61558129052902c651f856f0ada06bc05841c989460722083caad1636173c17682c701be01940038b75020d0ab615685ce806700cc02e837684bf145434c825f09f90ab606f804e839313340e4407d80fa05c2154c2f90d3104565ad888480970a94115816b009608fc046816b05460a941158115009609940f7823f088e14441c180cf048310ac0b484ad025a15442a4804f0c022dd40ab862301260d4423982410d9509664c88110847f099415f41ef807a16f4586822703dd05ae12382b50552035a099c00704021b1a025c13304560a9414a816b070605a402584ad019d04ce115803d0556045415282a302d612cc156823f01d305a42f6883902661a544ec8259099a03a2156c169055a17ea155c2ab048d0ab61c185ff08460ab2025c4fd055a012c211804e85570aac5aa411586fe045414a438384be08a428a437f8bc6002a141c2ed06060cca123c155048e22740aa82b505460a0c152822b04ca1444357888e85cb037c199428382aa21c415a82a50506225c1c1888f05ca05a4159831f06fd0e363528154863f25dc192831b132a0dac22c83950c3a0c7c0e7438382aa1abc44e437f8d4a226a141c1550d5a2272123c7630d5a0aca074c0e90506150a08ac5eb001501f608a85bd04ca091c03e861100650dde2de826500be1144247807c857f17dc4ca8977026509d613a82bf00c50d9e17c833286bf001c09a8a5c85ff0bd417f804e84b715d4014825b0a090d7634c84fd0a5e14b45a58263089201fc1b6435b891a287c14d435582160c44198434f88a60c0c2a240958916025424142a98552030204ac4a3013e0304154828c80af099404a8056862b0c54173800685df0af4060429785de0bac07982328263035c14b81f915ba0662072c2dd06e204c4072434b9166194c1024307899a0c1a01ac6430069004658d8010868b147c238433b897a14a219cc4bd081d072e26a81ca8667133c0e5433189a6072a04dc09b03950cb627581ca820304040e54105820a072a085c10b03950ca627881ca862b14940e543118a3a072a181c51b03950c0628c81ca85ff13a40e542f989ce072a17ac4e503950bc627181ca85db102c0e542e78a46072a163c40d0395037e20381ca8037006c06f40d38cda034a025c04b06610a9e15387dc83a70b1c0e942e585760e92053c74f014d0b8e333846e8087167402140338b5a00ca170c4cd0fd10b6e1a28b4081b701fc06d42d38b4e0b6a168c5ad06a90b3e3358b2084ab125c2da41978956065a0d9c4ad03650136026825482df05bc10442b785ce0292067c0cf01e10ace551807685632bdc0a842a7900201da031c06303310a7609a8adc83c3135c0e540bb860e13340dd80bb05a20a72005c00b03c10a9600587368457002c11540538016014a0f5c00b03d50a6e00582b2850b002c142429980162e0214bc00b05490a5600584a6851f002c58e423f80162dfa11ec00b123908ee005896e82d7002c0b5421f8016294a102c00b131507e600582b683d3002c4f04199801621aa0bfc00b11f5059600588be82bf002c1724155801622620a9c00b0cb9054600589208283002c4664109801623a2078c00b11c1035e00588808183002c42840b380162432052c00b1209027600585c6812b07a416e8028811b002c4d240818e4e083c5278ad68063002c47488cd11020ee4482402d84221cc2007c437001e2da200ecb7505f900462e880f10b9d003e1f8800f0216007404d82050022175c20f8b1b0ae6102c032834b069d004600583f10022003a00ec3f1001e042c00e800b134a129c17a83490af1007600583f1001e041426481511322129a007c3f1003a00b44be840d001d00b6005801d081a0fa426a401d80160fc400e830103fa0fa4084401d80160fc400e898b00162dd420389a512ba1394158401d80160fc400e840b0b9a0c0c032898a803b135c00583f1003a0f8c1f482b0803b07f418082290ba9003e27f844903fa0a5411482ff15560924007401182160d24253400b8c9e0594326864905c6100c325864d0c920b8c0a9802d0b4a087c426800b003a217c01c8877057a00441cc800d0e4223641d1859b03aa068454088dc803b002c1e98153005a169410f80290c960072016c3b10c92193417183ff005a025405282ed0d1a12840a9800b07a6193401888df0c9610fc059841d010100c601882ec81032134008839905da21dc0068721061a09b4046866702a6072c0058353013a237c325843f055e236442f823b074600e415e873503aa1ec437881a514960554040402d812a19245a4802d014b193446d402d83960234052850b08c600441cc82ed001a1dbc340800b07a6054c1d98b09091a11fc04f864d051e05a417080e90c960104230802c814b1934469400b8c9a2314325864d02a61b14324800b0181027600883990ce61a2403b40958c9a235a008c64d0021) (ReplayFast.packedGroup 6 0x131438780750421025600b87f90242025208cc00f002e1ef43db87b50eee2674043827f04f6046408e86450986074c2858774810f005c041808710a612b453d41238b4e01a422d8a4916dd0486090812304fd025604a84e0837725ac05e8134833b114c0b3812882270b340b484ad06ca0d3c05b800680d3169c255814d140e00fc09a82d31436018612e800680670b4403480328053018401481bf053a0d1c089419b802e0232083c60b020d05fe13289990596030c00c81bb13aa1334596417d8aea01a613282dd03dd011e02381b50ed6083c0348389075a0f72009c1051322004a0bac16906ca0c1a0b9c6a5122105c624f845b0812152409284cc82d7099416580c300320d240dd81ce806b0c343e183370e7200d20afc0170409054e180848482a3005c0a94145860224da094c31903f1045648386a51211040630585a708b6286c109878704ba013c17f816703ba0d3c0ce40fd802e245a064c2650596030c14e409b802e0452036c6a51109018613285a913bd00f648c80171561003e0078017802e001409440178ca219543298151002e217c09480fd11b2237447281e3025200f404d84210202179400b8b55031a1f84030836b09fa098c013837106da0cac4c4816b11160e541a8815f039201b4064842f146601cc0ba80dc80e709b43da87b3133a24e4507827b061601cc04486ff04ce05120b5c1e309fa098c1b585e5004e0db40b8835d068e14dc1a4817280c3026c210826d031a04a42f2869902d60c14246806104ed026e0f185e5013505c60f1835d0a8e114c03f416b8bca078c34c853508b229f429f8161024a0d8c21d8006828f009c1b640fd802e09d40cd4061933a1ed406e403d8ca604a452188e4802f018411e865101fa240c0a381e302fe1954005865303ca1794094806102e2005c01e8715097204040b5809b81361054229860d169505ae51987b5064e079a080c1e30bca0be415482f702020c941a4816a82e304a43298a42828f194c46e817f03c60b2c132817106920d1c0a3836e82e3081c2f281e304ca18dc0b8882b154105460be80f080771a1c285803a80c3018400281e3051e0a640eb811080c31954328865311ca04a4521817f02a2194c030415183c605a411f82dd09460d6453e853480c323740bf81e3002e07f4132820702a20184472420783c6179413282cb05b6030c1a481cf8e46001a061c161068e0dba030c1e302521c542f28285001612e43da878d0fd60abc03083490c6e173c22c845306722a2429a80c30a6e121a030c28503c604a400584b90f6624e43dd87970f6a01842f2805d02c2148404d81cf064e10841b5877906da11a419588c51116236c426880b05c602820fec65302fe079446e41f980ca0db20f2c1e30c16179422b417f82fa04a20a5c1050295046e18a804b02fd03a654483328137078c0328741156613f404d403d83c6194c2468175043e00f412f82dd01d1026e0f2811a80c31a1c04d806082db05b4160885502d213bc18341018202078a0f2c1e306360d0c34c82fd01fe17b2080c31103ca0cc429a81010bd905f6329817d11c907d62f889f483cf0abc34588a083cb0ca417241e383c604a20a8c2f90602054419884091512070424584a31389078e329820711c902ee0b282b903f2030405d8198805f00bc05d82c283830c04241409b838217bc04d410b878615fc266893681370be40a881c106020cc402582c7063a07f4085800701360bec12488f4838313f418081510662037c082804e833b0c44003417f800e042c19840618d1201820b5c5ed0559058e0f1804e82a30c041b3414f84de07d2095c26d04ae09cc394812b0379026604c85168273037c0e580138026042c1a4402f86960b14017412785760d2a067c169095a04b205cc33f02d20c8c2568a7b025a098c09383ea8163053427d8322812b07043c0404b85da0cca00cc1e503ce16f40144013820a0d5c3f9809a80170ddc009800b05e2033a005c2ab054a0ad4151822b02d626040b48013088e0c7c0a880d7012a2dd4104800d0f2a1dbc3b38395009615d40a0852b0566002c44681090c42032412381d10162115c57c82690166161415b83b31356152c11a828905c604441ab83a1003212342a180f1062211cc47a808e80330064289847c81630aac15282b5054608ac0b5898102d2004c223831f02a2035c04a8b75041200343e88395001e0cac159800b111a180c12486a3000e141c0a78330812b0bd433a834f00c9004e155801300fb04a40a840138556004c104807d056a0aac025816b04560a941518981088e0bcc197806480fb1a3404640138556002c08482a50456012c12380d7056a223434182b30a16118c006876f0f2a1f4419b86a90d4605fc301899908ae2be413481410166161415b83b30a9615c4144847e801701f411582a5056a099412382ab01ae09ac025816b05460acc14c800b0252003c0a8816301660ddc4c08447060a0cac00982b7002a18dc22c845316ea0824006874300a20d5c18083cf012901460a085890a96035c104800d0f2a0b8c3a1832b08ea09ac4b680c90172094c3a986f90272014430380b0827311a423a80c9033a04e44bf8006833b06740fb82910e0e00aa129c0d7041200343ca82e30e8625b411d81fb01ea07c405885d30c0e0ce40fb83730e0e067401582908173)))) (q (q (ReplayFast.packedGroup 6 0x243c2a5858702a223ac1a684ab08b615d40be815d0bb2214c1c384950ab22554268401b82e22de42ba40098956266450383488007005c01681510b1e000c0048043052a0814352891110de152c00d87210f2a1ed4268848d004223b402d806f0082234429e885514d2227415383d90355016e30183490ac6163444e402189221254468885508b610bc0a68b6f0bd229dc30183490ac6055c058889c8037005c00786a510de06344888205052a1e344ce8777001a02bc0c58a551162176434786910bb6008413b89f70c8a09ac1378271113a006c1498ad90a0e2154217804101710086178802106aa0274025c3490c6218cc2298060808701b4001402185e20d54579809106060494003400988f6000e00b802d0b1e0544441890f10da090c492854b052a081435886ad01fa0084457800300121e543da84d1007a233c033889b12160f54299403d82e22dbc27a85e904c6016c013c02703da0d22004c017093222bc436890f0ff21e344ce80af14aa176420b800904d6226c2c683491636016c170809d0795000e00b890f0a9621b447580030e861e543da84d10096226c13581028007005c475890f0d5a008445786b110da1fe43c6899d015e295420b80090c8a09ac44d833f009613443dd87b30f2e1db4001803d0d360f92010c01710da010c3a187b50042134444d848d009623ac2c6834900ce01be0b88b7900b5019e00b8041119e29a429e885280b7116c2b281708097005c2488495119e214c022c42f029a02c45b7807f0bd2098c21d4043802e1fe43c6899d015e29544ba8a0f082e0c2c13e40038a9606440a18002807b005c475826b11360e1c3fc83d3095602c4001803f10a60dcc1ba81b7092a05641e887e505e2012a016c017022a005c0468017007a054414a82050c1600b40bc85a904ca115c4cc81eb0c7226442f486a5017a114c0b38129119e21e44758597092212e43d9893911f202d41208446805b005c01e82950c1608140a880690312010402186a5110a21bc4688045116215e45b7805b11da0d14016849700ce2152016c0170932063435287fd040a0d4c14a862101ba1ed43dd878d133a1b7c56b806f0a9e2a34182830f01f200b442a406f81ba1ed44ce878d031a07342ae869101f5016e00b82950c161a94458857916de06343fe820506a6188424880dd0f6a1eec3c6899d0dbe2b5c02d86430a9e2a3413d830f0d22020c016855f10aa0e1c227405b802e003c24880dd0f6a1ddc4ce878d0d4a22c40c682950c1608140e6855d0716176434786910bba052c2e7827704fe118c1fd826f04e2131408b801a808b005c35287fd040a0d4c14a8621000a00343da80dd04aa1234248885511da05a44fe8345113a072411680450c82153c02d82f10602087202dc017001e23b41a28295040a033c0c687c30e761e3c56b848d0e721f2c39a875d0dc60034390830d0ffa182c295805b0abe1a4c1c383db09b2075423981a1012601bc19c87f080b7003c34785dd0bb609cc27984c3098a0cd42188098808b003c0c687c30e761e3c56b87350dc60034390830d04da156c2ae86f10bba0f6c0ea8a6703461cb4393820f00f628d2021c017007a05444418243002e0ac44368295040a2494310860b00d2233c0208043068a126402d88af0af22dbc08d804504aa214c033c0cf012901163da87bb0f1a26743bb86df15ae01142ad855f0c860e1c16f4045802e22bc1a987f902420114004405b802e12641a2860b04da019c24b885302d2033c4fe81c91136016c12e80730e862674507827b060a020c1b680e308662684239806f012e0bc419c813280e70d140e4805b0932182c16784bb0342027c037815301c606cc19c808f132208042e94067802e0ba424c83530c421fe400280dd0f6a1eec3c6899d0dbe2b5c4ba80870c82153c016885302d227f444d887900e500b601c8789005a299a021c017119e0d4c30588eb092203743da87bb0f661e344ce86df0eda2b5c02188af0af22dbc0338643151a09ec18280830112041c4c881050d6d022600b811f092219041d7854f0ff2001428586e5149a099c37f875701120c4c401824f014d019e24880dd0f661db43dd86df0f6a1e340e6855d010e176410a810703b20f5c0ac4043802e233c475849101ba1ecc3b687bb0dbe1ed44ce83530c421fe42b4826d12ea09ec041811305e2021c320804310a612b40b480cf043a29ec23980e306221e6c1d0404389220ebc0218803141a08bc033408781ba1ed43c681cd0aba105c0434113801e124406e87b30eda1f343dd86df000a142c2318531149a0ebc12282390f3e1a8c118860880d312ac034409596ea03e2034c5a708b601a40918b6f0452088c31c813502c20612043c0170ff2188429587b50f7a26743db809504fa06ec44d811905e2021c089849710a506ee13589b3023e09da0cac4cd090502f624c80bc8297176408384808237041c08d85e713220d04101814a8243005c3fc835304d6053c44d8731159e214c01c8803042a299a068c53f043a150c1e4845902ce0e8453c8472810f005c1788113010e214c4fb803901a102f62d481950c1626343648a091706133405e8484823b16a42ec84810c162be2085c5a90956116c125838f0376042a07cc16903b6072203ac44b099901160078045082e1064209855d15f619042a7854d01f2) (ReplayFast.packedGroup 6 0x940c1813f0f21000e00080030221007613585a904ca01f400683370e860a2c14689470342027c0608057095a033c28a80d90641005e0a880d10039000e0a8819b05e2000406b80a500fa000c01382830212082400687210ede007c059860b0202050401b8017033206343e1873b0f1e156c2af8ad70c82153c1c38053095a033c10e84730622024c003899102c5014e0a0810901820a6c01c83af141a07540ec8085045e014a00bc60b000201f406b800d0e86066c0a882650b52008c22b878702aa043400b40378202182c14180a500fa176408e85d10b9e06640f88a710f861cd437181fb0a020cdc076815506620c441af401f800201f406b8209001a1e543b7830d04da04240cd80a502a2152c00f87b1033209940048037028217a41d983810ae21a6c0d080c502aa124c00bc0c10a2a005c223401f800202942a5807d01ae0824006879502120edc390826d0d4e0d4c4b685d90bb600dc0cc818d0f862b9c39d87350f1e1b8c0468a5508ca119c05680ef0ec2086c00f81a513dd03be03e80d704120c3411c81ff01de0262056c7c30e6a1b8c0c685db0bba00343908043046606d439781fb0502056c2ef4037800202942a5807d01ae00343ca8109076e1dbc3b3874304da066c4b6815104ca00240a083b3070215c4301869d0d36068431b844d018a055425d8493015a027c0608389095a272401b83de818b0994165807f0646006414f8369018603144c340e98c1609942d484570c7206744c8402785e2009a071cb6f04c60c5c0a340df8002042423180a50a96066c0a8802104ca15d4060829b02821dc4018860302aa0cfc04440dd89562bcc22d8091140e05343f28167069200fc0cb8b8881a3054424c82f1060205140e080d102a5000e24c82f10602000c2a1833107ea121205ec30905b6199200bc0170481003e007829680a3003c0284015802e0052018c00f006102c60078390815f003c1bd40a7802e04ba051c01705290266007823a812f003c3764095801e1be2047c00f0c8d023600786f0810f003c4fc4083801e130a03dc00f098101ce00b885280c3005c471405b801e0baa009c0170c010016007869280070014009806505ce000a021c5dd037100b62ba8b790011009e0098005057e072a00ec2f10932016c18085430a7e0874579816708a611741e78b1508e5000600b80010229001600280130039000600b80010119001619685e70271000e17681e08003005c14a8017040a0004001802d02a209940398087011e221400282f10012234402188ed092213443da87bb001a1e5c458838106aa004c301807a800b003c04788850ffa021c2a5858700e6000c1328001000a054401387430f6a1344246806111da006c468853d10aa060405a8169019e111c010889d064e0c1419588b1021e0a2c04f81ad06420394041804f04f2082c39d87350f1e1b8c378838b08d204aa013c7fd0a96161c13280050f1a267400688b10042215404a88ed0932006c03a88d10a7a0e2c24b87bb0f661da404b8219004d025e42a86ef15b209ac0c1816b1139009e007854b0c4214ac0de802715161de4138814f008e0e241d683fd06f9025624a809509a1009e4ce878d004d025600787b30eda1eec3cb854b0b0e09940e8800508c612543788a8b086a1434135889d01460b2c1d980c311a20d244cc408f8d4a0002044c63700e211641018b7505f5021e000802d02e501ee19881cb16860c0c06f819e80eb12644c884f902ce0c6403a8542804f095c0c38ae50aba020c1c3823708e601c427a802680e711ec000406d89320b6c0ca4061892a124442a817d11a1008605a80cf16e9000600b8003005a0544441890f124a0a5410280fd0042126400d88cf00021e543cc8797133a1d2c3dd853d10a6060405a844711360c14195826b021e09e404f80830641000600b8151005a008400d8043121e152c2c380050002181c11a8b11075206bc033889a80870bc418080e900b5000600b81510042006c467802d121e161c2a582e30d5a220c0e8800500da1d4402187d30e8a1b74030853d1622214c0008181016a033c223889b060a2dd4195810f115e04f450b406d802e003c24c854b0ff200143a187b50a7a214c0c080b5019e111c44d830516ea0cac135810f115e0a2c04f81ad0642020c13c87350dc601b43784043802e003c0a880210036233c016890f0b0e152c17186ad11061fe4002899d0ea2010c030874b0f7e14f44298181016a033c44d830516ea09ac13b88af0ef2061c036c217142d010e2c381d1000a2c440d080430001018600b899d0f1a0544010801b119e00b448785870a960b8c24c86ad1106074400286030d3a01b44d581a10002009444d826b0eb2043c429809f016a288c190402582a2006c13282cb0302019c00c8a890306009413089568003003c00281f700c21c7400082d904d606c2036c017075215ac033871b1135019e24c8483099a04942774061802e003c4ce878d0a96161c3fc800503be07dc3ce814f0ef22c9412b81870aa6255a010c017005a243c2a585870ff200140a888eb0042018426887bb0f661e5c49c876d0e8e0edc4d581590d361a740d082f108fa11dc04f864508ca02b444d8ae3050601fa030c017092a1244429817d119d016e24c81c08087003c00b850f0d460cac19e89db1135008600b83a9005a)) (q (ReplayFast.packedGroup 6 0xaf40cc8009016601dc147800502820a6c08880a500020a8c00582650186042406b807d0692004c0068209067e005c2f3808880270ecc2c481510002002c3b78795161226ac17881a105060312002c15101ae000406082b902ca0af400281988007057c00a819b0002002c15180130032000c02080f102d20d9425680cf016e03ac003809308a6160c2f98b888007000400582a30336006400a81110b6210bc5a380028033066c0b48013002a000400582a302a212b400c8041013a044405b80eb0096024c4c84019808a044200ac09b033600041608275024e004c00a8854802f0cfc0bd401580020b0413a8127003a004e13280010016111c05a816900fe0ef422985b302a212b42c18549085618da004c28f0002002c0cd801501ae01dc05d80d70002002c151817501820af40cc800900220442004c1110002002c151817501ae030415e819902a2004c0a080b3014a16242a5807d001205bc006879505c60c34136801704ca030c4b6834900ce0ea411a89ad13561a740d080250f161b8c046809903f605dc10b40158032026a009c49908b6006c2ba801502fe057421382270025006600082a3033600640058175058205b400ec6a500e50066017800a802b0eec1df807f0ac1003e0648169059a0d94007805d01b5003e2cf8135000e15f41b08453038a0f1c31881a90be6022c070400180022394000800f01e100462d982650186000a007c0010d4a0182000c6570001000e2f1804a8003057c001829903360a3c11e8149000201dc052815101a200a400880148007000c0008077033602940a8800f02be004400f80010046055400e8019021100460cc80690b360502007c0030002066c0528151016616242c581410332057c002c02d0221000e0af800100ee066c29580d7014a05441a980a30006001400a800f041200440aa801f033201a4020802702d2033c010804904c601340f6813504b201c2013c141031a09ac08484630a1625b4060829b007202a40fa8085007617e4066833d04ce0162010cb6f02d2033c5ba804f036619dc09b401f841203a40884011800201dc0518003000a003c10480150212118c285819b01ae029403e815101920cfc0cc8069031a050400f80c100720444305841f0042201c101846d004e00444c885e70b960fac02a80ff018e0e12008c18d0112004412682fd03b20c145478720804f176434780890b9e09341fd81d9059201ea010c60b0af22dbc01089910bce059c1f585430a9203fc229833a80430cfc044801107d60bf41b1812c803f0cfc0b480cf059a1b02007c001002a0424231850b0336035c052807d12da05440068743003e055408684bb0182027c05580cf003a0664034800f008200d413381b309b61374027820b03690076000807d01ae00343a1810d0182066c0a880330039007e000807d01ae00343b78721033602940a880c9033201a40c6800f008204440f4854f0a9a014c2568169019e29ec1668093016e0d944c8804f01aa001a00ac19b0002054400f8209022212641a2806500ea038c55684cd0029007e0a8819b068a126423a800101ae029403e896d04da003418687210e8600640cc8069031a1f0c0a0873b0e6a1e3c3718ad70222007c0aa833709760b3c50b805b00f2068c0d380f504360894382872b005607cc01c820d03b1007e2c6807f06be001c1e481c704ba0a840e180be8033000403e80d7001a1d0c0a8819b093216a4011810b02aa12ec167809f0342121402b84cd09ee277435d40058002001408840159382150c29f816702c211640038b750326013a004c06d067e02f41e28560800b000405280b30a9601dc051800300fa1a9c0cd80d702a200140cc80090212118c0078209003e055419f8019002a0884071401980fa152c0cc810908c6003c104852b008202e400c401f8a960b5c34880b0803304240a083b308c6142c0c6854b00fa25b4060829b00721dc4128808701a60214302878b0eca09bc56c818b0716011a00ac4ab08b60244503814d15e6059c01f833b088a264403580dc801f09b43e1873f011d002624c8009041201d401e809d00960584290834301c6150a004c49903320294059854b00fa09b418680cb0f6205542ec858d0692012c037809c800b000405980770146000c0cd807d02a2099400a81090a16001401080df132213e40b3831900120dc414d82cb00620e32002c00300020424231850b014a152c0cd80d700fa25b40a8820904da003418680af011a02543ca87730f161f1439a8753076e257c0c78187003213645b78005010601ec2f485db01e603dc13983790aea003c0da82350102050200cc00100fa035c104800d0ede0424001819b02a2002400f814108a60d6c5844015814609940cd81510932005403a801900ca02241a4850901c60b5200cc05f0c1a01c200ac00102a2066c051801b0282099405980770006035c052807d12da0824186801902aa00dc06080cf05ba14542238027002a0e542158050806f00343a182cf035e152c3ca82e304da1d6405081ff08d20e2404680970e6a1bbc02140278002082403e80d7001a1d0c0aa84bb013e0c340a8819b0036126413280b3014a05a406782dd043a111c07280150a3e26440284019800201f406b800d0f2a05440cd849904ca0294059854b0302019c165858d07520d242b881a10032) (q (ReplayFast.packedGroup 2 0x4005800303360324151800f02d205441b28069095a033c02080eb016e024c09a8007009e114c1318a770a9210ac28840058262182c08840038002002c151819b002a035c00180c1057a0ae40cc816504ca001400880e70b66096c2f980a702ce01fc1de8370800b066c00a80d70002000c06082b902ca) (ReplayFast.packedGroup 1 0x1800101e1000e00080610a72000632d80a30002000c00380150009001e0cd80030002002c0648063000e04ec17780d6800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2439461 : (runProg 6 (evenMask 217) (s2439461,get4 s2439461 0) p2439461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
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
  intro h42 h53 h58 h64 h122 h127
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2439461 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3944,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1043,Z1881,Z2804⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4060,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1312,Z2214,(R u57 Z3106 57)⟩,⟨⟨Z610,Z4147,Z610,Z610⟩,(R (R Z1479 u89 89) u125 125),Z2374,Z3413⟩,⟨(R (R Z840 u89 89) u113 113),(R u65 Z1673 65),(R (R Z2644 u113 113) u123 123),Z3746⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3975,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1093 70),(R u70 Z1944 70),Z2859⟩,⟨⟨Z477,(R Z4079 u42 42),Z477,Z477⟩,(R (R Z1374 u89 89) u123 123),Z2255,Z3231⟩,⟨⟨(R u6 Z651 6),Z4165,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1519,Z2415,Z3509⟩,⟨Z898,Z1742,Z2675,Z3823⟩⟩,⟨⟨⟨Z189,(R Z4014 u127 127),Z189,Z189⟩,(R u71 Z1150 71),(R u71 Z1999 71),(R u57 Z2926 57)⟩,⟨⟨Z519,Z4100,Z519,Z519⟩,Z1391,Z2297,(R u64 Z3279 64)⟩,⟨(R u7 Z703 7),Z1562,Z2483,Z3572⟩,⟨Z935,Z1778,Z2694,Z3866⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4040,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1202,Z2061,(R u57 Z3001 57)⟩,⟨⟨Z574,(R Z4120 u42 42),Z574,Z574⟩,Z1420,(R Z2355 u42 42),Z3339⟩,⟨Z775,Z1625,(R u122 Z2581 122),Z3633⟩,⟨Z990,Z1823,(R Z2777 u53 53),(R Z3917 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3954,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1053 u69 69),Z1890,(R Z2829 u53 53)⟩,⟨⟨(R Z443 u42 42),Z4064,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1330,(R Z2221 u123 123),(R u57 Z3118 57)⟩,⟨⟨Z619,(R Z4152 u127 127),Z619,Z619⟩,Z1486,Z2393,Z3437⟩,⟨Z856,Z1696,Z2650,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3980,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1103 70),(R u70 Z1951 70),Z2895⟩,⟨⟨Z484,(R Z4085 u53 53),Z484,Z484⟩,Z1378,Z2259,(R u64 Z3267 64)⟩,⟨(R u70 Z667 70),Z1532,(R Z2434 u127 127),Z3521⟩,⟨Z905,Z1746,Z2680,Z3837⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4018,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1156 71),(R u71 Z2004 71),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z527,Z4106,Z527,Z527⟩,Z1400,Z2306,(R u64 Z3283 64)⟩,⟨(R u71 Z720 71),Z1571,(R Z2487 u128 128),Z3578⟩,⟨Z945,Z1786,Z2729,Z3875⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4044,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1212,(R u57 Z2081 57),(R u57 Z3011 57)⟩,⟨⟨Z578,Z4129,Z578,Z578⟩,Z1428,Z2359,Z3373⟩,⟨Z784,(R Z1635 u128 128),Z2594,Z3656⟩,⟨Z1000,Z1839,Z2783,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3960,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1067 6),(R Z1901 u69 69),Z2838⟩,⟨⟨Z459,Z4070,Z459,Z459⟩,Z1348,Z2231,(R u64 Z3173 64)⟩,⟨⟨(R Z628 u69 69),(R Z4157 u127 127),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1500,Z2399,Z3446⟩,⟨Z868,Z1721,Z2657,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3994 u42 42),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1120 7),(R u7 Z1973 7),(R Z2906 u128 128)⟩,⟨⟨Z501,(R Z4089 u127 127),Z501,Z501⟩,Z1383,Z2266,(R u64 Z3271 64)⟩,⟨(R u70 Z676 70),Z1541,Z2466,Z3547⟩,⟨Z919,Z1752,Z2685,Z3854⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4029,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1187,Z2043,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z553,(R Z4112 u127 127),Z553,Z553⟩,Z1409,(R Z2324 u105 105),Z3319⟩,⟨(R u71 Z727 71),(R Z1586 u127 127),(R u57 Z2502 57),Z3591⟩,⟨Z951,Z1798,(R (R Z2748 u113 113) u125 125),Z3882⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4048,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1226 57),Z2161,(R u57 Z3015 57)⟩,⟨⟨Z586,Z4138,Z586,Z586⟩,Z1454,Z2363,Z3380⟩,⟨Z792,(R Z1639 u128 128),Z2618,Z3721⟩,⟨Z1004,Z1847,Z2790,(R Z3930 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3970 u53 53),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1077 6),(R u6 Z1925 6),(R Z2853 u127 127)⟩,⟨⟨Z469,Z4074,Z469,Z469⟩,(R (R Z1370 u89 89) u123 123),Z2250,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u6 Z641 6),(R (R Z4161 u53 53) u127 127),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1510,Z2409,Z3491⟩,⟨Z894,Z1731,Z2662,Z3792⟩⟩,⟨⟨⟨Z161,Z4010,Z161,Z161⟩,(R u71 Z1142 71),(R u71 Z1991 71),(R Z2910 u128 128)⟩,⟨⟨Z507,Z4096,Z507,Z507⟩,Z1387,Z2273,(R u64 Z3275 64)⟩,⟨Z686,Z1549,Z2474,Z3566⟩,⟨Z928,Z1773,Z2690,Z3861⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4033,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1194,Z2051,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z561,(R Z4116 u42 42),Z561,Z561⟩,Z1415,Z2329,Z3327⟩,⟨Z739,Z1615,(R Z2562 u58 58),Z3602⟩,⟨Z977,Z1808,Z2753,Z3910⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4056,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1292 u58 58),Z2193,(R u64 Z3059 64)⟩,⟨⟨(R Z601 u5 5),Z4143,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1468,Z2368,Z3386⟩,⟨(R u1 Z811 1),(R u1 Z1653 1),Z2639,Z3735⟩,⟨Z1035,Z1851,Z2794,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3948,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1045,Z1883,Z2806⟩,⟨⟨Z421,Z4061,Z421,Z421⟩,(R u122 Z1315 122),(R (R Z2217 u105 105) u123 123),(R u57 Z3111 57)⟩,⟨⟨Z612,(R Z4148 u53 53),Z612,Z612⟩,(R (R Z1480 u89 89) u125 125),Z2380,Z3415⟩,⟨Z845,(R u65 Z1679 65),(R (R Z2646 u113 113) u123 123),Z3754⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3976,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1099 70),(R u70 Z1947 70),Z2888⟩,⟨⟨Z478,Z4081,Z478,Z478⟩,Z1375,Z2256,Z3237⟩,⟨⟨(R u6 Z653 6),(R Z4166 u127 127),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1522,Z2419,Z3512⟩,⟨Z900,Z1743,Z2676,Z3830⟩⟩,⟨⟨⟨Z190,Z4015,Z190,Z190⟩,(R u71 Z1152 71),(R u71 Z2000 71),(R u57 Z2927 57)⟩,⟨⟨Z521,(R Z4101 u127 127),Z521,Z521⟩,Z1393,Z2299,(R u64 Z3280 64)⟩,⟨(R u7 Z704 7),Z1563,(R Z2484 u128 128),Z3574⟩,⟨Z937,Z1780,Z2695,Z3868⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4041,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1204,(R u57 Z2076 57),(R u57 Z3002 57)⟩,⟨⟨Z575,(R Z4121 u42 42),Z575,Z575⟩,Z1421,Z2356,Z3341⟩,⟨Z777,Z1627,Z2583,Z3641⟩,⟨Z992,Z1824,Z2780,(R Z3918 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3956,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,Z1892,Z2833⟩,⟨⟨Z448,(R Z4066 u42 42),Z448,Z448⟩,Z1344,(R (R Z2222 u105 105) u123 123),(R u57 Z3124 57)⟩,⟨⟨Z622,(R Z4153 u53 53),Z622,Z622⟩,Z1487,Z2394,Z3439⟩,⟨Z858,Z1705,Z2651,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3984,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1105,Z1952,Z2897⟩,⟨⟨Z490,Z4086,Z490,Z490⟩,Z1379,Z2260,(R u64 Z3268 64)⟩,⟨(R u70 Z668 70),Z1534,Z2435,Z3524⟩,⟨Z907,Z1748,Z2681,Z3839⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4020,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1158,Z2005,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z529,Z4107,Z529,Z529⟩,Z1406,Z2311,(R u64 Z3284 64)⟩,⟨(R u71 Z721 71),Z1572,(R u57 Z2490 57),Z3579⟩,⟨Z947,Z1789,Z2736,Z3876⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4045,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1220 57),(R u57 Z2083 57),(R u57 Z3012 57)⟩,⟨⟨Z579,Z4130,Z579,Z579⟩,Z1450,Z2360,Z3375⟩,⟨Z786,(R Z1636 u128 128),Z2613,Z3696⟩,⟨Z1001,Z1841,Z2784,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3962,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1071 6),(R u6 Z1915 6),Z2839⟩,⟨⟨Z460,Z4071,Z460,Z460⟩,Z1353,Z2232,(R Z3183 u58 58)⟩,⟨⟨(R Z630 u69 69),(R Z4158 u53 53),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1505,Z2401,Z3469⟩,⟨Z872,Z1725,Z2658,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3998,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1124 7),(R u7 Z1977 7),(R Z2907 u128 128)⟩,⟨⟨Z503,(R Z4091 u42 42),Z503,Z503⟩,Z1384,Z2267,(R u64 Z3272 64)⟩,⟨(R u70 Z677 70),Z1545,Z2468,Z3550⟩,⟨Z924,Z1754,Z2686,Z3858⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4030,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1190,Z2045,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z554,(R Z4113 u42 42),Z554,Z554⟩,Z1411,(R (R Z2325 u105 105) u125 125),Z3320⟩,⟨(R u71 Z729 71),Z1587,(R u57 Z2503 57),Z3593⟩,⟨Z973,Z1799,(R Z2750 u125 125),Z3883⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4049,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1229 57),(R Z2165 u105 105),Z3052⟩,⟨⟨Z590,(R Z4139 u127 127),Z590,Z590⟩,Z1456,Z2365,Z3382⟩,⟨(R u1 Z798 1),Z1640,Z2619,Z3722⟩,⟨(R (R Z1027 u5 5) u53 53),Z1848,Z2791,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3972,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1086 70),(R u70 Z1935 70),(R Z2854 u127 127)⟩,⟨⟨Z472,Z4075,Z472,Z472⟩,(R (R Z1371 u89 89) u123 123),Z2251,(R u64 Z3219 64)⟩,⟨⟨(R u6 Z644 6),Z4162,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1511,Z2410,Z3500⟩,⟨Z895,Z1733,Z2663,Z3816⟩⟩,⟨⟨⟨Z162,Z4011,Z162,Z162⟩,(R u71 Z1144 71),(R u71 Z1993 71),(R Z2911 u128 128)⟩,⟨⟨Z510,(R Z4097 u53 53),Z510,Z510⟩,Z1388,Z2275,(R u64 Z3276 64)⟩,⟨(R u7 Z695 7),Z1550,Z2476,Z3568⟩,⟨Z929,Z1774,Z2691,Z3862⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4035,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1196,Z2054,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z567,(R Z4117 u42 42),Z567,Z567⟩,Z1417,Z2337,Z3328⟩,⟨Z763,Z1616,(R Z2563 u58 58),Z3613⟩,⟨Z981,Z1814,Z2770,Z3912⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4057,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1293 u58 58),Z2194,(R Z3076 u58 58)⟩,⟨⟨(R Z602 u5 5),Z4144,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1476 u89 89) u125 125),Z2369,Z3388⟩,⟨(R u65 Z821 65),(R u1 Z1659 1),(R (R Z2641 u113 113) u123 123),Z3737⟩,⟨Z1037,Z1852,Z2800,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3950,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1048,Z1884,Z2823⟩,⟨⟨Z424,(R Z4062 u127 127),Z424,Z424⟩,(R Z1316 u89 89),(R (R Z2219 u105 105) u123 123),(R u57 Z3112 57)⟩,⟨⟨Z616,Z4150,Z616,Z616⟩,Z1481,Z2381,Z3424⟩,⟨Z847,(R (R Z1687 u105 105) u113 113),Z2647,Z3756⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3977 u127 127),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1100 70),(R u70 Z1949 70),Z2891⟩,⟨⟨Z480,Z4083,Z480,Z480⟩,Z1376,Z2257,(R u64 Z3265 64)⟩,⟨⟨(R u70 Z661 70),(R Z4167 u127 127),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1523,Z2421,Z3515⟩,⟨Z902,Z1744,Z2678,Z3833⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4016,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1153 71),(R u71 Z2002 71),(R u57 Z2928 57)⟩,⟨⟨Z522,(R Z4102 u42 42),Z522,Z522⟩,Z1394,Z2301,(R u64 Z3281 64)⟩,⟨(R u71 Z714 71),Z1565,(R Z2485 u128 128),Z3575⟩,⟨Z939,Z1783,Z2696,Z3873⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4042,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1207,(R u57 Z2078 57),(R u57 Z3003 57)⟩,⟨⟨Z576,(R (R Z4122 u42 42) u127 127),Z576,Z576⟩,Z1425,Z2357,Z3351⟩,⟨Z778,Z1630,(R u122 Z2587 122),Z3652⟩,⟨Z998,Z1828,Z2781,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3957 u42 42),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1060 6),Z1895,Z2835⟩,⟨⟨Z450,Z4067,Z450,Z450⟩,Z1345,Z2223,Z3158⟩,⟨⟨Z625,Z4155,Z625,Z625⟩,Z1488,Z2395,Z3441⟩,⟨Z860,(R Z1715 u42 42),Z2655,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3986,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1110,Z1958,Z2898⟩,⟨⟨Z493,Z4087,Z493,Z493⟩,Z1380,Z2262,(R u64 Z3269 64)⟩,⟨(R u70 Z670 70),Z1535,Z2463,Z3545⟩,⟨Z913,Z1749,Z2683,Z3840⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4021 u42 42),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1163,Z2011,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z551,Z4110,Z551,Z551⟩,Z1407,Z2317,Z3317⟩,⟨(R u71 Z723 71),(R Z1584 u127 127),(R u57 Z2496 57),Z3582⟩,⟨Z949,Z1794,Z2742,Z3880⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4046,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1223 57),(R u122 Z2157 122),(R u57 Z3013 57)⟩,⟨⟨Z580,(R Z4131 u127 127),Z580,Z580⟩,Z1451,Z2361,Z3376⟩,⟨Z787,(R Z1637 u128 128),Z2615,Z3716⟩,⟨Z1002,Z1842,Z2787,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3964,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1073 6),(R u6 Z1918 6),Z2844⟩,⟨⟨Z463,(R Z4072 u53 53),Z463,Z463⟩,Z1354,Z2233,(R u122 Z3201 122)⟩,⟨⟨Z633,(R Z4159 u53 53),Z633,Z633⟩,Z1508,Z2404,Z3470⟩,⟨Z873,Z1727,Z2659,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4000,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1129 7),(R u7 Z1978 7),Z2908⟩,⟨⟨Z504,Z4094,Z504,Z504⟩,Z1385,Z2268,(R u64 Z3273 64)⟩,⟨(R u70 Z679 70),Z1546,Z2470,Z3563⟩,⟨Z925,Z1760,Z2687,Z3859⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4031 u127 127),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1191,Z2048,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z559,(R Z4114 u42 42),Z559,Z559⟩,Z1412,(R (R Z2327 u105 105) u125 125),Z3321⟩,⟨(R u71 Z730 71),Z1589,Z2541,Z3596⟩,⟨Z975,Z1801,(R (R Z2751 u113 113) u125 125),Z3904⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4050,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1269,Z2170,(R u64 Z3057 64)⟩,⟨⟨Z596,Z4140,Z596,Z596⟩,Z1457,Z2366,Z3384⟩,⟨(R u1 Z802 1),(R u1 Z1644 1),Z2626,Z3724⟩,⟨Z1032,Z1849,Z2792,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3973,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1089 70),(R u70 Z1938 70),(R Z2857 u127 127)⟩,⟨⟨Z473,(R Z4076 u127 127),Z473,Z473⟩,(R (R Z1372 u89 89) u123 123),Z2253,(R u64 Z3220 64)⟩,⟨⟨(R u6 Z647 6),Z4163,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1516,Z2412,Z3501⟩,⟨Z896,Z1736,Z2667,Z3817⟩⟩,⟨⟨⟨Z187,Z4012,Z187,Z187⟩,(R u71 Z1146 71),(R u71 Z1994 71),(R u57 Z2920 57)⟩,⟨⟨Z513,Z4098,Z513,Z513⟩,Z1389,Z2276,(R u64 Z3277 64)⟩,⟨(R u7 Z697 7),Z1553,Z2479,Z3569⟩,⟨Z931,Z1775,Z2692,Z3863⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4036,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1198,Z2059,(R u122 Z2998 122)⟩,⟨⟨Z568,(R (R Z4118 u42 42) u53 53),Z568,Z568⟩,Z1418,Z2339,Z3333⟩,⟨Z771,Z1621,(R Z2565 u58 58),Z3620⟩,⟨Z986,Z1820,Z2771,Z3914⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z4058 u53 53),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1294 u58 58),Z2195,(R u122 Z3093 122)⟩,⟨⟨Z607,Z4145,Z607,Z607⟩,(R (R Z1477 u89 89) u125 125),Z2371,Z3390⟩,⟨(R u65 Z824 65),Z1661,(R (R Z2642 u113 113) u123 123),Z3739⟩,⟨Z1039,Z1863,Z2801,(R Z3937 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3952,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1051 u69 69),Z1886,Z2824⟩,⟨⟨Z433,Z4063,Z433,Z433⟩,Z1322,(R (R Z2220 u105 105) u123 123),(R u57 Z3117 57)⟩,⟨⟨Z618,Z4151,Z618,Z618⟩,Z1482,Z2382,Z3425⟩,⟨Z854,Z1693,Z2649,Z3757⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3978 u127 127),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1102 70),(R u70 Z1950 70),Z2892⟩,⟨⟨Z481,Z4084,Z481,Z481⟩,Z1377,Z2258,(R u64 Z3266 64)⟩,⟨(R u70 Z664 70),Z1528,(R Z2433 u127 127),Z3517⟩,⟨Z903,Z1745,Z2679,Z3835⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4017,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1155 71),(R u71 Z2003 71),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z526,Z4103,Z526,Z526⟩,Z1395,Z2304,(R u64 Z3282 64)⟩,⟨(R u71 Z717 71),Z1566,(R Z2486 u128 128),Z3577⟩,⟨Z942,Z1784,Z2697,Z3874⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4043 u53 53),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1210,(R u57 Z2080 57),(R u57 Z3010 57)⟩,⟨⟨Z577,Z4126,Z577,Z577⟩,Z1427,Z2358,Z3372⟩,⟨Z781,Z1634,(R Z2590 u113 113),Z3653⟩,⟨Z999,Z1837,Z2782,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3958 u42 42),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1063 6),(R Z1900 u69 69),Z2836⟩,⟨⟨Z451,Z4069,Z451,Z451⟩,Z1346,Z2229,(R u64 Z3172 64)⟩,⟨⟨(R Z627 u69 69),Z4156,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1499,Z2398,Z3445⟩,⟨Z863,Z1720,Z2656,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3993 u42 42),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1116 7),(R u7 Z1967 7),Z2904⟩,⟨⟨Z496,Z4088,Z496,Z496⟩,Z1382,Z2264,(R u64 Z3270 64)⟩,⟨(R u70 Z673 70),Z1538,Z2465,Z3546⟩,⟨Z916,Z1751,Z2684,Z3841⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4022,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1164,Z2035,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z552,Z4111,Z552,Z552⟩,Z1408,(R (R Z2323 u105 105) u125 125),Z3318⟩,⟨(R u71 Z726 71),(R Z1585 u127 127),(R u57 Z2497 57),Z3589⟩,⟨Z950,Z1795,(R (R Z2747 u113 113) u125 125),Z3881⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4047 u127 127),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1225 57),(R u122 Z2160 122),(R u57 Z3014 57)⟩,⟨⟨Z583,Z4137,Z583,Z583⟩,Z1453,Z2362,Z3378⟩,⟨Z789,(R Z1638 u128 128),Z2616,Z3718⟩,⟨Z1003,Z1846,Z2788,Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3968,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1076 6),(R u6 Z1924 6),Z2845⟩,⟨⟨Z468,Z4073,Z468,Z468⟩,Z1365,Z2243,(R u122 Z3202 122)⟩,⟨⟨(R u6 Z638 6),(R Z4160 u53 53),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1509,Z2407,Z3488⟩,⟨Z882,Z1730,Z2661,Z3789⟩⟩,⟨⟨⟨Z141,Z4009,Z141,Z141⟩,(R u71 Z1139 71),(R u71 Z1988 71),(R Z2909 u128 128)⟩,⟨⟨Z506,Z4095,Z506,Z506⟩,Z1386,Z2269,(R u64 Z3274 64)⟩,⟨Z682,Z1547,Z2472,Z3564⟩,⟨Z926,Z1763,Z2689,Z3860⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4032,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1193,Z2049,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z560,(R Z4115 u42 42),Z560,Z560⟩,Z1414,(R (R Z2328 u105 105) u125 125),Z3325⟩,⟨(R u71 Z732 71),Z1614,Z2548,Z3598⟩,⟨Z976,Z1803,(R (R Z2752 u113 113) u125 125),Z3908⟩⟩,⟨⟨⟨(R u1 Z376 1),(R Z4052 u42 42),(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1291 u58 58),Z2191,(R u64 Z3058 64)⟩,⟨⟨Z599,(R Z4142 u53 53),Z599,Z599⟩,Z1462,Z2367,Z3385⟩,⟨(R u1 Z804 1),(R u1 Z1647 1),Z2630,Z3733⟩,⟨Z1034,Z1850,Z2793,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3974,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1091 70),(R u70 Z1941 70),(R Z2858 u127 127)⟩,⟨⟨Z474,Z4077,Z474,Z474⟩,(R Z1373 u123 123),Z2254,(R u64 Z3221 64)⟩,⟨⟨(R u6 Z650 6),(R Z4164 u127 127),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1518,Z2413,Z3508⟩,⟨Z897,Z1741,Z2674,Z3820⟩⟩,⟨⟨⟨Z188,(R Z4013 u127 127),Z188,Z188⟩,(R u71 Z1148 71),(R u71 Z1997 71),(R u57 Z2922 57)⟩,⟨⟨Z516,Z4099,Z516,Z516⟩,Z1390,Z2283,(R u64 Z3278 64)⟩,⟨(R u7 Z701 7),Z1561,(R Z2482 u128 128),Z3570⟩,⟨Z933,Z1777,Z2693,Z3864⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4037 u42 42),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1200,Z2060,(R u57 Z3000 57)⟩,⟨⟨Z570,(R Z4119 u42 42),Z570,Z570⟩,Z1419,(R Z2351 u42 42),Z3335⟩,⟨Z772,Z1624,(R Z2567 u58 58),Z3621⟩,⟨Z987,Z1822,(R Z2776 u53 53),Z3916⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4059,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1295 u58 58),Z2196,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z609,(R Z4146 u127 127),Z609,Z609⟩,(R Z1478 u125 125),Z2372,Z3412⟩,⟨(R u65 Z830 65),(R u65 Z1670 65),(R Z2643 u113 113),Z3741⟩,⟨Z1041,Z1880,Z2802,(R Z3938 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2439461 ok2439461)
