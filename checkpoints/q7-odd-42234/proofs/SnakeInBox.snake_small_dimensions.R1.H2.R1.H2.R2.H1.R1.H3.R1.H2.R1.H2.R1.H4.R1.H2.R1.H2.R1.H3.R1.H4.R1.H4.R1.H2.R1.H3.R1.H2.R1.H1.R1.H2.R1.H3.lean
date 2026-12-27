import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s1781423 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 70926621089857) (lf 286725) (lf 286725)) (node (lf 8560081976655523119240) (lf 15436226662) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 98531217785703672605851654) (lf 123709890961617)) (node (node (lf 401425) (lf 3277083) (lf 401425) (lf 401425)) (node (lf 8855234388183685070992) (lf 136351925076026) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14832738501) (lf 128108608659625)) (node (node (lf 7969822186296669536392) (lf 3375461) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105016045559979) (lf 138553766936676) (lf 105016045559979) (lf 105016045559979)) (lf 52232641372183) (lf 9298240007367613317292)) (node (node (lf 123705863938201) (lf 1785989) (lf 123705863938201) (lf 123705863938201)) (lf 9371810785588751548590) (lf 68725987057749) (lf 991317))) (node (node (node (lf 565253) (lf 141304224555201) (lf 565253) (lf 565253)) (node (lf 129204361715875) (lf 14630977560) (lf 129204361715875) (lf 129204361715875)) (lf 57729259986953) (lf 128108474179749)) (node (node (lf 46730922074131) (lf 3359031) (lf 46730922074131) (lf 46730922074131)) (node (lf 11437260579666835849238) (lf 117661166649416) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 13893198023) (lf 9150666052579048063144)) (node (node (lf 981871590655615122) (lf 3482023) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11658900736126696652828) (lf 139654889193596) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 48934106603545) (lf 140203907735787)) (node (node (lf 11342749859) (lf 1187847) (lf 11342749859) (lf 11342749859)) (lf 106115691421881) (lf 139103322218653) (lf 1153058409375531192))) (node (node (node (lf 79791760533807327459983364) (lf 3326211) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15906250925) (lf 123156577386536) (lf 15906250925) (lf 15906250925)) (lf 119310502109321) (lf 131407277777095)) (node (node (lf 47832447000599) (lf 3473729) (lf 47832447000599) (lf 47832447000599)) (node (lf 66524279136297) (lf 131955623329876) (lf 66524279136297) (lf 66524279136297)) (lf 123709085573321) (lf 130857655943338)) (node (node (lf 14832607389) (lf 3359103) (lf 14832607389) (lf 14832607389)) (lf 16980091037) (lf 66526426767385) (lf 9372026984762366017710)) (node (node (lf 56628540137507) (lf 15033491552) (lf 56628540137507) (lf 56628540137507)) (lf 9445602263833815416992) (lf 123710025195735) (lf 1720445434923434046))) (node (node (node (lf 918828892453732484) (lf 3162383) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 16040452263) (lf 126456051843126) (lf 16040452263) (lf 16040452263)) (lf 981897982156300482) (lf 62129454243881)) (node (node (lf 31338296188951) (lf 3424597) (lf 31338296188951) (lf 31338296188951)) (node (lf 12953526441) (lf 15705260138) (lf 12953526441) (lf 12953526441)) (lf 1794243) (lf 139104127639781)) (node (node (lf 14966841503) (lf 10201636888) (lf 14966841503) (lf 14966841503)) (lf 106115691405487) (lf 136904298930329) (lf 141303419363565)) (node (node (lf 8486322024707295297670) (lf 12482723857) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 117111747322053) (lf 9371950412022486253726) (lf 70927023841393)))) (node (node (node (node (lf 1597573) (lf 141304359002353) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 16644186232) (lf 1400875) (lf 1400875)) (lf 127008023060679) (lf 123709622460577)) (node (node (lf 1450129) (lf 3227941) (lf 1450129) (lf 1450129)) (node (lf 12416491669) (lf 116561118134336) (lf 12416491669) (lf 12416491669)) (lf 1695823) (lf 136904835915977)) (node (node (lf 32437673615379) (lf 3424615) (lf 32437673615379) (lf 32437673615379)) (node (lf 855787295844155546) (lf 136354877866086) (lf 855787295844155546) (lf 855787295844155546)) (lf 12617996333166656798742) (lf 62129856929871)) (node (node (lf 8264866511433774596240) (lf 15301910628) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9371806279240076607646) (lf 12839492372788570325020) (lf 1675407239156629588))) (node (node (node (lf 1613957) (lf 9482770506747171700960) (lf 1613957) (lf 1613957)) (node (lf 1053937981860438178) (lf 128653061865496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 99135754527527676485877768) (lf 127558718357668)) (node (node (lf 10268876947) (lf 3506487) (lf 10268876947) (lf 10268876947)) (node (lf 101717107859607) (lf 126457259802696) (lf 101717107859607) (lf 101717107859607)) (lf 16040714439) (lf 1630363545496281162)) (node (node (lf 4093911069) (lf 3252619) (lf 4093911069) (lf 4093911069)) (lf 139101174472891) (lf 66526426882121) (lf 132507192058063)) (node (node (lf 15369281699) (lf 10201653272) (lf 15369281699) (lf 15369281699)) (lf 141300197744825) (lf 8265136760400524181660) (lf 14020102025498287898684))) (node (node (node (lf 7379382255801213173892) (lf 3482023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709976289488486564) (lf 131952670539816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560226109437932765320) (lf 130857454854342)) (node (node (lf 100615985504407) (lf 3342663) (lf 100615985504407) (lf 100615985504407)) (node (lf 66524816023577) (lf 14631485526) (lf 66524816023577) (lf 66524816023577)) (lf 132506252353737) (lf 62129722712141)) (node (node (lf 6375596055) (lf 3473791) (lf 6375596055) (lf 6375596055)) (lf 35738356244511) (lf 123709622509769) (lf 9372022478413690945710)) (node (node (lf 100616656707747) (lf 15436144742) (lf 100616656707747) (lf 100616656707747)) (lf 13356277955) (lf 140202833862871) (lf 1720444884026638398))) (node (node (node (lf 1433745) (lf 3293455) (lf 1433745) (lf 1433745)) (node (lf 62126769446959) (lf 138550679928886) (lf 62126769446959) (lf 62126769446959)) (lf 7315497035) (lf 66528037642341)) (node (node (lf 84628054252196339615170568) (lf 3424599) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16711622825) (lf 17047437438) (lf 16711622825) (lf 16711622825)) (lf 51132995510293) (lf 139104127639725)) (node (node (lf 53328528793625) (lf 12214902838) (lf 53328528793625) (lf 53328528793625)) (lf 106115691372703) (lf 9150593986187843240088) (lf 141303419363505)) (node (node (lf 57727649128457) (lf 13422960712) (lf 57727649128457) (lf 57727649128457)) (lf 7822338331541218279556) (lf 106390194929471084095537232) (lf 70927023808609)))) (node (node (node (node (lf 1335443) (lf 141304358969569) (lf 1335443) (lf 1335443)) (node (lf 58827831861283) (lf 17046839422) (lf 58827831861283) (lf 58827831861283)) (lf 8486430125394151096454) (lf 9445746397716005191840)) (node (node (lf 1234000593027235859) (lf 3375401) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 12349374612) (lf 125357211287616) (lf 12349374612) (lf 12349374612)) (lf 7449747535) (lf 132506789388457)) (node (node (lf 120407194837147) (lf 3391851) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366643761306) (lf 136355146301546) (lf 103366643761306) (lf 103366643761306)) (lf 14967038151) (lf 62129856897071)) (node (node (lf 1335331) (lf 16107044869) (lf 1335331) (lf 1335331)) (lf 35737953509409) (lf 123709890977949) (lf 141303956185305))) (node (node (node (lf 581639) (lf 9482770504547611443392) (lf 581639) (lf 581639)) (node (lf 7315267629) (lf 139648178307096) (lf 7315267629) (lf 7315267629)) (lf 128106595147973) (lf 61029942616135)) (node (node (lf 14295441557) (lf 3522875) (lf 14295441557) (lf 14295441557)) (node (lf 101167352037526) (lf 138551887888456) (lf 101167352037526) (lf 101167352037526)) (lf 53331750412361) (lf 131407546245323)) (node (node (lf 10537361557) (lf 3449251) (lf 10537361557) (lf 10537361557)) (lf 139100906021037) (lf 66526963769429) (lf 140203773485287)) (node (node (lf 15369347237) (lf 12886007872) (lf 15369347237) (lf 15369347237)) (lf 106115557171361) (lf 1826911) (lf 139104127525053))) (node (node (node (lf 1417361) (lf 3178761) (lf 1417361) (lf 1417361)) (node (lf 11879702699) (lf 102266795671606) (lf 11879702699) (lf 11879702699)) (lf 1663051) (lf 130857387475110)) (node (node (lf 118209782210711) (lf 3457353) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 128657222615126) (lf 12416639129) (lf 12416639129)) (lf 8855446076609906933904) (lf 62129722662957)) (node (node (lf 10805829783) (lf 1105925) (lf 10805829783) (lf 10805829783)) (lf 69823350956087) (lf 136903762043033) (lf 62129722499121)) (node (node (lf 127005875314855) (lf 16644104312) (lf 127005875314855) (lf 127005875314855)) (lf 1630403) (lf 140202699612375) (lf 140203773386943))) (node (node (node (lf 1695879) (lf 3375385) (lf 1695879) (lf 1695879)) (node (lf 62126769446953) (lf 116560715481146) (lf 62126769446953) (lf 62126769446953)) (lf 7315628109) (lf 57731139051561)) (node (node (lf 119307280507029) (lf 3277149) (lf 119307280507029) (lf 119307280507029)) (node (lf 136902151184537) (lf 131956428636256) (lf 136902151184537) (lf 136902151184537)) (lf 14564368581) (lf 139104396091597)) (node (node (lf 53330676293661) (lf 12885991488) (lf 53330676293661) (lf 53330676293661)) (lf 105015911309487) (lf 14832853195) (lf 9445818464107210014928)) (node (node (lf 89464347826474012186542088) (lf 14362484822) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1630279) (lf 106390194929469984315408416) (lf 70927023611969)))) (node (node (node (node (lf 1089541) (lf 141304224751841) (lf 1089541) (lf 1089541)) (node (lf 102815948431523) (lf 105563317338136) (lf 102815948431523) (lf 102815948431523)) (lf 44535120453701) (lf 1876069)) (node (node (lf 10403111059) (lf 3506473) (lf 10403111059) (lf 10403111059)) (node (lf 31339772698647) (lf 136352327729216) (lf 31339772698647) (lf 31339772698647)) (lf 14027448523) (lf 136905372803273)) (node (node (lf 120407194820755) (lf 3375473) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723839311931) (lf 138554572243056) (lf 68723839311931) (lf 68723839311931)) (lf 1777753) (lf 61030076833839)) (node (node (lf 11476983971) (lf 16912449541) (lf 11476983971) (lf 11476983971)) (lf 96718788228421268288241696) (lf 123709890928845) (lf 140754200363224))) (node (node (node (lf 1630343) (lf 3195139) (lf 1630343) (lf 1630343)) (node (lf 12684992683) (lf 109962437656616) (lf 12684992683) (lf 12684992683)) (lf 128106595147913) (lf 1612349146718330918)) (node (node (lf 30238247673875) (lf 3350935) (lf 30238247673875) (lf 30238247673875)) (node (lf 35737953558569) (lf 123159530176596) (lf 35737953558569) (lf 35737953558569)) (lf 62128917192781) (lf 130857723322570)) (node (node (lf 12684894365) (lf 3187075) (lf 12684894365) (lf 12684894365)) (lf 16980123837) (lf 66526426865689) (lf 140203773485231)) (node (node (lf 56627600613411) (lf 14362001415) (lf 56627600613411) (lf 56627600613411)) (lf 9445602264933595545776) (lf 69825498701903) (lf 139104060407996))) (node (node (node (lf 1679493) (lf 3244301) (lf 1679493) (lf 1679493)) (node (lf 11745452199) (lf 117659958689846) (lf 11745452199) (lf 11745452199)) (lf 129206375243971) (lf 57731273498697)) (node (node (lf 7896026205551422750854) (lf 3342667) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136902151184567) (lf 139652339056726) (lf 136902151184567) (lf 136902151184567)) (lf 1745043) (lf 132507057873125)) (node (node (lf 12819095707) (lf 1187845) (lf 12819095707) (lf 12819095707)) (lf 69823216705567) (lf 136903762026697) (lf 111225344864161882050265136)) (node (node (lf 127005875364007) (lf 17046757502) (lf 127005875364007) (lf 127005875364007)) (lf 55531042054213) (lf 140202699579599) (lf 1153061708313116862))) (node (node (node (lf 927837191354318982) (lf 3490073) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132503030849705) (lf 125356808634426) (lf 132503030849705) (lf 132503030849705)) (lf 15906480331) (lf 66527500509225)) (node (node (lf 101715631349897) (lf 3473761) (lf 101715631349897) (lf 101715631349897)) (node (lf 11584834534455803985946) (lf 126459138850916) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 121510330671253) (lf 9298240007368016167116)) (node (node (lf 123705863954589) (lf 14228168788) (lf 123705863954589) (lf 123705863954589)) (lf 140200551866527) (lf 14698504347) (lf 9445818464106941382832)) (node (node (lf 128105521160359) (lf 15033573472) (lf 128105521160359) (lf 128105521160359)) (lf 56630687899719) (lf 141302345490649) (lf 70926889525345))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 70926620958785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560118005452542083208) (lf 15704662122) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 98531217821735768159698950) (lf 141302345474265)) (node (node (lf 663569) (lf 3440927) (lf 663569) (lf 663569)) (node (lf 8855301943827497320592) (lf 138550948364346) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15906480325) (lf 136905372803303)) (node (node (lf 7969822190145161576584) (lf 3391845) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105016045559963) (lf 139653278580836) (lf 105016045559963) (lf 105016045559963)) (lf 1540282755513507910) (lf 1957999)) (node (node (lf 123708011454621) (lf 15033171973) (lf 123708011454621) (lf 123708011454621)) (lf 9371810785588751548574) (lf 53332555767837) (lf 1024101))) (node (node (node (lf 1122437) (lf 141303956250849) (lf 1122437) (lf 1122437)) (node (lf 129205167055019) (lf 123155503644696) (lf 129205167055019) (lf 129205167055019)) (lf 99135754527527676485877828) (lf 130307497435301)) (node (node (lf 46731190542357) (lf 3408183) (lf 46731190542357) (lf 46731190542357)) (node (lf 1396149973036613654) (lf 14631370824) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 14966972619) (lf 8855486620552901755048)) (node (node (lf 981886983818403986) (lf 3506545) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953559227) (lf 53332287348809) (lf 132507192090831)) (node (node (lf 125905424130211) (lf 1105937) (lf 125905424130211) (lf 125905424130211)) (lf 106115691421857) (lf 139103053717709) (lf 1153058409375531192))) (node (node (node (lf 79791760605864921497911300) (lf 3350935) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12684992677) (lf 125355600674856) (lf 12684992677) (lf 12684992677)) (lf 128106595131529) (lf 131407277777063)) (node (node (lf 47832446984211) (lf 3506497) (lf 47832446984211) (lf 47832446984211)) (node (lf 66524279136281) (lf 136353669906516) (lf 66524279136281) (lf 66524279136281)) (lf 132506252353743) (lf 1941613)) (node (node (lf 8117414157133615939732) (lf 3383707) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9298023808194401632412) (lf 123709622509781) (lf 8855513644349823500462)) (node (node (lf 56628540203047) (lf 15301640199) (lf 56628540203047) (lf 56628540203047)) (lf 1597507) (lf 123710025195727) (lf 1720445434923302974))) (node (node (node (lf 647215) (lf 3211535) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 128655075131446) (lf 16040583343) (lf 16040583343)) (lf 1053955576194228418) (lf 66527500755017)) (node (node (lf 48930482233367) (lf 3473749) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953526425) (lf 16107913328) (lf 12953526425) (lf 12953526425)) (lf 1794195) (lf 130307900350669)) (node (node (lf 8191210140627843104918) (lf 11274616837) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405471) (lf 136903761928345) (lf 132507192107217)) (node (node (lf 1384489) (lf 12483436602) (lf 1384489) (lf 1384489)) (lf 125907840344261) (lf 1843297) (lf 70927023841377)))) (node (node (node (node (lf 1204359) (lf 141304359002337) (lf 1204359) (lf 1204359)) (node (lf 32438613270563) (lf 16912449553) (lf 32438613270563) (lf 32438613270563)) (lf 127007486173379) (lf 141302345441441)) (node (node (lf 1712273) (lf 3309861) (lf 1712273) (lf 1712273)) (node (lf 12684927125) (lf 117660629778496) (lf 12684927125) (lf 12684927125)) (lf 5436465227) (lf 136904835915945)) (node (node (lf 1270031589472165906) (lf 3457383) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 104466222637226) (lf 138553901154406) (lf 104466222637226) (lf 104466222637226)) (lf 14564384919) (lf 62129856929839)) (node (node (lf 8265006124671624773776) (lf 15435874309) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1581121) (lf 123709890978005) (lf 2039929))) (node (node (node (lf 73735) (lf 9482770506747171700928) (lf 73735) (lf 73735)) (node (lf 1053944579064430763) (lf 131951596797976) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 99135754527527676485861384) (lf 129757741613220)) (node (node (lf 10537312403) (lf 3522871) (lf 10537312403) (lf 10537312403)) (node (lf 105015642742935) (lf 128656283091016) (lf 105015642742935) (lf 105015642742935)) (lf 16040845519) (lf 1630363545496281130)) (node (node (lf 6241394717) (lf 3375481) (lf 6241394717) (lf 6241394717)) (lf 12685107373) (lf 48934106505241) (lf 132507192058031)) (node (node (lf 11611218085) (lf 11275395112) (lf 11611218085) (lf 11611218085)) (lf 141300197744817) (lf 9298167940976811344028) (lf 141304224653533))) (node (node (node (lf 7379454313395251101828) (lf 3514795) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1433647) (lf 136350717116456) (lf 1433647) (lf 1433647)) (lf 8560262138234951729288) (lf 130857454854310)) (node (node (lf 118209782161559) (lf 3375433) (lf 118209782161559) (lf 118209782161559)) (node (lf 66524279021593) (lf 123159664394326) (lf 66524279021593) (lf 66524279021593)) (lf 8265082710607389065360) (lf 62129722712109)) (node (node (lf 6375858207) (lf 3506559) (lf 6375858207) (lf 6375858207)) (lf 69823350956091) (lf 136904298930391) (lf 1974385)) (node (node (lf 127004935774371) (lf 15704580202) (lf 127004935774371) (lf 127004935774371)) (lf 13624713411) (lf 140202833862863) (lf 141304358887647))) (node (node (node (lf 1695889) (lf 3326223) (lf 1695889) (lf 1695889)) (node (lf 35737416605737) (lf 139650191573046) (lf 35737416605737) (lf 35737416605737)) (lf 6241787981) (lf 62129454227529)) (node (node (lf 84628054252200188107210760) (lf 3473751) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622809) (lf 125359358771296) (lf 16711622809) (lf 16711622809)) (lf 6241820693) (lf 139104396091621)) (node (node (lf 53330676293663) (lf 12482723845) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117047) (lf 14967087323) (lf 141303419347177)) (node (node (lf 89462576903014139050622984) (lf 14227767313) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8412634141899923931268) (lf 106389051217826615441096736) (lf 70927023808577)))) (node (node (node (node (lf 1597587) (lf 141304358969537) (lf 1597587) (lf 1597587)) (node (lf 10994520702001000833058) (lf 92369177608216) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8486466154191170060422) (lf 9445746397716005126304)) (node (node (lf 10134659219) (lf 3408169) (lf 10134659219) (lf 10134659219)) (node (lf 12617810068) (lf 126456722931776) (lf 12617810068) (lf 12617810068)) (lf 5302214727) (lf 136904835899593)) (node (node (lf 102814874558611) (lf 3457387) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155389082) (lf 138554169589866) (lf 104466155389082) (lf 104466155389082)) (lf 14967038103) (lf 69826572574799)) (node (node (lf 2886000675) (lf 16107217008) (lf 2886000675) (lf 2886000675)) (lf 70922862469153) (lf 139103053766869) (lf 141303956185273))) (node (node (node (lf 1122439) (lf 9482761497348356702400) (lf 1122439) (lf 1122439)) (node (lf 4094009381) (lf 100066832859176) (lf 4094009381) (lf 4094009381)) (lf 119311039013063) (lf 57731273252903)) (node (node (lf 14295474325) (lf 3277117) (lf 14295474325) (lf 14295474325)) (node (lf 855785096552431766) (lf 139651399532616) (lf 855785096552431766) (lf 855785096552431766)) (lf 62128917192783) (lf 131407546245291)) (node (node (lf 12684861595) (lf 3473785) (lf 12684861595) (lf 12684861595)) (lf 139100906021021) (lf 53332287332377) (lf 131407411994831)) (node (node (lf 8412490009117514285188) (lf 13422878792) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197728417) (lf 53332690001999) (lf 140754468831452))) (node (node (node (lf 1679505) (lf 3227913) (lf 1679505) (lf 1679505)) (node (lf 11879702695) (lf 105565330604086) (lf 11879702695) (lf 11879702695)) (lf 1486230763086635074) (lf 1908841)) (node (node (lf 6715326495144419672198) (lf 3490121) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711622839) (lf 131955757547606) (lf 16711622839) (lf 16711622839)) (lf 1761493) (lf 68727060930637)) (node (node (lf 12819112095) (lf 1089543) (lf 12819112095) (lf 12819112095)) (lf 69823350956079) (lf 123709622493385) (lf 62129454063665)) (node (node (lf 100617059360931) (lf 16912449543) (lf 100617059360931) (lf 100617059360931)) (lf 1663171) (lf 122610245099679) (lf 140754603065566))) (node (node (node (lf 1433759) (lf 3408153) (lf 1433759) (lf 1433759)) (node (lf 91880723694654925561987088) (lf 117660227125306) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14027432139) (lf 66528037642313)) (node (node (lf 101715631349911) (lf 3318163) (lf 101715631349911) (lf 101715631349911)) (node (lf 136901614182553) (lf 136354475212896) (lf 136901614182553) (lf 136901614182553)) (lf 14832803989) (lf 139104396091565)) (node (node (lf 53330676293657) (lf 13422362629) (lf 53330676293657) (lf 53330676293657)) (lf 105015911309471) (lf 14832853147) (lf 9445818464107210014896)) (node (node (lf 89464347826477860678582280) (lf 1785873) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 47833655337027) (lf 123710025212121) (lf 70926889590897)))) (node (node (node (node (lf 73733) (lf 141304224751809) (lf 73733) (lf 73733)) (node (lf 129204227498147) (lf 109961363914776) (lf 129204227498147) (lf 129204227498147)) (lf 48933166964805) (lf 13134568226422339960868)) (node (node (lf 1237139) (lf 3522857) (lf 1237139) (lf 1237139)) (node (lf 1396149973103861798) (lf 138551351017536) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 14027448519) (lf 136905372803241)) (node (node (lf 120409073901723) (lf 3408241) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311917) (lf 139654083887216) (lf 68723839311917) (lf 68723839311917)) (lf 53332287348821) (lf 69826438291535)) (node (node (lf 93469629776035) (lf 16912523388) (lf 93469629776035) (lf 93469629776035)) (lf 96718788228421268288176160) (lf 139103322218709) (lf 140754200363192))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 15906218155) (lf 116559507521576) (lf 15906218155) (lf 15906218155)) (lf 119311039013061) (lf 1612345848116068390)) (node (node (lf 47830433718291) (lf 3375425) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737953558553) (lf 125358553464916) (lf 35737953558553) (lf 35737953558553)) (lf 62128917192777) (lf 130857723322538)) (node (node (lf 14832378013) (lf 3219847) (lf 14832378013) (lf 14832378013)) (lf 139101174472877) (lf 66526963769417) (lf 140203773452495)) (node (node (lf 30239724216359) (lf 14362402902) (lf 30239724216359) (lf 30239724216359)) (lf 9445602264933595545760) (lf 69825498701855) (lf 1153060608667254972))) (node (node (node (lf 1417373) (lf 3260685) (lf 1417373) (lf 1417373)) (node (lf 12819226795) (lf 14631223350) (lf 12819226795) (lf 12819226795)) (lf 129207314784459) (lf 57731273498665)) (node (node (lf 1253401) (lf 3342673) (lf 1253401) (lf 1253401)) (node (lf 101717107875993) (lf 15034171488) (lf 101717107875993) (lf 101717107875993)) (lf 1794263) (lf 139104396091627)) (node (node (lf 14966579355) (lf 1089553) (lf 14966579355) (lf 14966579355)) (lf 69823216672799) (lf 136903762026649) (lf 111225898279995991998988336)) (node (node (lf 6715398561535624495238) (lf 10201735192) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 117111478853827) (lf 140202699579551) (lf 140203706269886))) (node (node (node (lf 1187857) (lf 3522841) (lf 1187857) (lf 1187857)) (node (lf 132504104607917) (lf 126456320278586) (lf 132504104607917) (lf 132504104607917)) (lf 14027432133) (lf 132506789404901)) (node (node (lf 6789122479188201341064) (lf 3490145) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1414164371881812010) (lf 128658162139236) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 990910679573102740) (lf 9298240007368016167084)) (node (node (lf 123705863954585) (lf 14362001413) (lf 123705863954585) (lf 123705863954585)) (lf 140200551833775) (lf 999920078253801626) (lf 9445818463007429755056)) (node (node (lf 128104447402121) (lf 15301640209) (lf 128104447402121) (lf 128104447402121)) (lf 47834057990211) (lf 123710025179297) (lf 70926889525313))))) (node (node (node (node (node (lf 1204357) (lf 70926084087873) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123400) (lf 16107315312) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007083520195) (lf 123709890961569)) (node (node (lf 1187977) (lf 3211553) (lf 1187977) (lf 1187977)) (node (lf 8855301943827497287824) (lf 139650460008506) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 15906611405) (lf 132506789404873)) (node (node (lf 7969822190145161560200) (lf 3359079) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916399583387) (lf 128658296356966) (lf 103916399583387) (lf 103916399583387)) (lf 1540282755513507862) (lf 62129856929895)) (node (node (lf 123708011454617) (lf 15033475168) (lf 123708011454617) (lf 123708011454617)) (lf 9371810785588751483038) (lf 68725987057741) (lf 1024085))) (node (node (node (lf 1220741) (lf 141303956250817) (lf 1220741) (lf 1220741)) (node (lf 129205167022243) (lf 125354526933016) (lf 129205167022243) (lf 129205167022243)) (lf 99135164195684672269221896) (lf 129757943210180)) (node (node (lf 10182981046451145187332) (lf 3424567) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 105015777091751) (lf 123158724870216) (lf 105015777091751) (lf 105015777091751)) (lf 16040714443) (lf 9150666052579047833768)) (node (node (lf 1286173) (lf 3539313) (lf 1286173) (lf 1286173)) (lf 106115557187757) (lf 66526963769431) (lf 132507192090799)) (node (node (lf 11611185315) (lf 1187975) (lf 11611185315) (lf 11611185315)) (lf 141300197744829) (lf 139103053717661) (lf 2072701))) (node (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906218149) (lf 126455112319016) (lf 15906218149) (lf 15906218149)) (lf 8560262142083443769540) (lf 128108608413863)) (node (node (lf 47832447049751) (lf 3522881) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953443865) (lf 138552693194836) (lf 35737953443865) (lf 35737953443865)) (lf 123709085556937) (lf 62129722712165)) (node (node (lf 1302559) (lf 3408255) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 136903762043093) (lf 9372026984762365821102)) (node (node (lf 88858040197222780681601030) (lf 15301927012) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4765294659) (lf 140202833862875) (lf 14093889002892771967038))) (node (node (node (lf 9961593105864873607174) (lf 3244303) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1450033) (lf 131953610063926) (lf 1450033) (lf 1450033)) (lf 1679437) (lf 66527500754985)) (node (node (lf 48932092846103) (lf 3359063) (lf 48932092846103) (lf 48932092846103)) (node (lf 16711688377) (lf 16644784248) (lf 16711688377) (lf 16711688377)) (lf 981902380739608722) (lf 130307900350637)) (node (node (lf 1318945) (lf 11275378728) (lf 1318945) (lf 1318945)) (lf 140200686117051) (lf 9150593986187843240136) (lf 141303419363561)) (node (node (lf 31338833174537) (lf 12886089792) (lf 31338833174537) (lf 31338833174537)) (lf 125908377215173) (lf 70925010329693) (lf 70927023841345)))) (node (node (node (node (lf 1335431) (lf 141304359002305) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 16912621692) (lf 58827831877675) (lf 58827831877675)) (lf 127008023044291) (lf 9445746397716005191888)) (node (node (lf 1204243) (lf 3162407) (lf 1204243) (lf 1204243)) (node (lf 12617973924) (lf 14631305280) (lf 12617973924) (lf 12617973924)) (lf 5436465223) (lf 136905372803301)) (node (node (lf 87421711769747) (lf 3506535) (lf 87421711769747) (lf 87421711769747)) (node (lf 104466222637210) (lf 139653412798566) (lf 104466222637210) (lf 104466222637210)) (lf 122610110881991) (lf 69826572574823)) (node (node (lf 8265006124671624741008) (lf 15436128358) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356162593) (lf 123709890977997) (lf 8121032793))) (node (node (node (lf 188423) (lf 9482770506747171569856) (lf 188423) (lf 188423)) (node (lf 3288703019) (lf 136349643374616) (lf 3288703019) (lf 3288703019)) (lf 114912455614661) (lf 1062977070777794724)) (node (node (lf 14295408787) (lf 3359035) (lf 14295408787) (lf 14295408787)) (node (lf 104465954168998) (lf 131954818023496) (lf 104465954168998) (lf 104465954168998)) (lf 8781650092566125297862) (lf 13355938164705535279146)) (node (node (lf 4093878293) (lf 3408249) (lf 4093878293) (lf 4093878293)) (lf 12685107357) (lf 66526426882073) (lf 140203907735759)) (node (node (lf 125905692598437) (lf 12214919222) (lf 125905692598437) (lf 125905692598437)) (lf 141300197744801) (lf 9298167940976811278492) (lf 141304224653501))) (node (node (node (lf 9887797121271134814212) (lf 3547567) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3154468903) (lf 138549740404776) (lf 3154468903) (lf 3154468903)) (lf 8560262142083443769480) (lf 127558852591782)) (node (node (lf 100615985488019) (lf 3408201) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526455) (lf 125358687682646) (lf 12953526455) (lf 12953526455)) (lf 8855378520966094717072) (lf 68727060930661)) (node (node (lf 86441664369572614550798358) (lf 3539327) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356211759) (lf 136903762043081) (lf 62129856716849)) (node (node (lf 100617059377319) (lf 16107233392) (lf 100617059377319) (lf 100617059377319)) (lf 1614019) (lf 140202833862815) (lf 141304358887615))) (node (node (node (lf 1302663) (lf 3424531) (lf 1302663) (lf 1302663)) (node (lf 62125695672361) (lf 105565599039546) (lf 62125695672361) (lf 62125695672361)) (lf 7315529805) (lf 62129454227497)) (node (node (lf 84628054252200188107194376) (lf 3490135) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106115288604825) (lf 126458870415456) (lf 106115288604825) (lf 106115288604825)) (lf 12544200349672429617172) (lf 132507057823949)) (node (node (lf 35736342732825) (lf 12483338298) (lf 35736342732825) (lf 35736342732825)) (lf 140200686117039) (lf 122610379350219) (lf 132507057856721)) (node (node (lf 89464347826477860678582308) (lf 14228267092) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8412670170696942895236) (lf 106390194929471084095537184) (lf 70927023743073)))) (node (node (node (node (lf 1597603) (lf 141304358772929) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 100065759117336) (lf 102816082665643) (lf 102816082665643)) (lf 8486466157489704943750) (lf 9445746397715736690848)) (node (node (lf 10403094675) (lf 3424553) (lf 10403094675) (lf 10403094675)) (node (lf 103366442385556) (lf 128655746220096) (lf 103366442385556) (lf 103366442385556)) (lf 6375989319) (lf 136904835899561)) (node (node (lf 120407060603027) (lf 3178861) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548349) (lf 139653681234026) (lf 1548349) (lf 1548349)) (lf 14430036119) (lf 69826572574767)) (node (node (lf 11208532131) (lf 16643981317) (lf 11208532131) (lf 11208532131)) (lf 96716463925156082222497824) (lf 139103053766861) (lf 141303956054201))) (node (node (node (lf 1237127) (lf 3162371) (lf 1237127) (lf 1237127)) (node (lf 11879686315) (lf 102265856147496) (lf 11879686315) (lf 11879686315)) (lf 128107132035271) (lf 61029808136231)) (node (node (lf 7822122132367603810436) (lf 3309885) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 104465886920854) (lf 117661971955796) (lf 104465886920854) (lf 104465886920854)) (lf 53331750395977) (lf 130307900137643)) (node (node (lf 14832345243) (lf 3506553) (lf 14832345243) (lf 14832345243)) (lf 12953559213) (lf 66526426865737) (lf 131407411994799)) (node (node (lf 1368103) (lf 14227767303) (lf 1368103) (lf 1368103)) (lf 106115288670369) (lf 69825498701911) (lf 140754468831420))) (node (node (node (lf 1286277) (lf 3178765) (lf 1286277) (lf 1286277)) (node (lf 12819243183) (lf 109963377180726) (lf 12819243183) (lf 12819243183)) (lf 120410416455883) (lf 62129454243941)) (node (node (lf 7895918115861830975622) (lf 3539273) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719529) (lf 136353804124246) (lf 106115288719529) (lf 106115288719529)) (lf 1794261) (lf 68727060930605)) (node (node (lf 14966595743) (lf 1106053) (lf 14966595743) (lf 14966595743)) (lf 69823216705591) (lf 136904298930389) (lf 111225898279995991999184976)) (node (node (lf 127005338427555) (lf 16912539772) (lf 127005338427555) (lf 127005338427555)) (lf 1613893) (lf 140202699612367) (lf 140754603065534))) (node (node (node (lf 1695903) (lf 3424537) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 14631256122) (lf 106114751783085) (lf 106114751783085)) (lf 13758980293) (lf 66528037642281)) (node (node (lf 119307817394325) (lf 3375457) (lf 119307817394325) (lf 119307817394325)) (node (lf 9150449853405433495704) (lf 138553498501216) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 121510599237829) (lf 139104127590605)) (node (node (lf 87046200935750735069642768) (lf 13422862408) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551866551) (lf 121510733373595) (lf 8892402629997261095088)) (node (node (lf 89464347826477860678565896) (lf 1786001) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 47834058006599) (lf 141302345490653) (lf 70926889590881)))) (node (node (node (node (lf 172037) (lf 141304224686305) (lf 172037) (lf 172037)) (node (lf 129205167038635) (lf 116558433779736) (lf 129205167038635) (lf 129205167038635)) (lf 40136939708425) (lf 130307766132933)) (node (node (lf 1269907) (lf 3309867) (lf 1269907) (lf 1269907)) (node (lf 1396149973103861782) (lf 139650862661696) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14966989007) (lf 132506789159081)) (node (node (lf 120409073868947) (lf 3441009) (lf 120409073868947) (lf 120409073868947)) (node (lf 68723839311901) (lf 138555109113976) (lf 68723839311901) (lf 68723839311901)) (lf 48934106603593) (lf 69826438291503)) (node (node (lf 1351717) (lf 17046683653) (lf 1351717) (lf 1351717)) (lf 96718788228421268019740704) (lf 123709890928797) (lf 140754200232120))) (node (node (node (lf 40134926082057) (lf 3227907) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686309) (lf 117659019165736) (lf 11879686309) (lf 11879686309)) (lf 128107132035269) (lf 13208364209916567142438)) (node (node (lf 30238650343447) (lf 3408193) (lf 30238650343447) (lf 30238650343447)) (node (lf 66524816023607) (lf 126458065109076) (lf 66524816023607) (lf 66524816023607)) (lf 101553310987325458780586000) (lf 1071986469458493610)) (node (node (lf 12684861589) (lf 3391869) (lf 12684861589) (lf 12684861589)) (lf 139101174472861) (lf 53332287234073) (lf 140203773452463)) (node (node (lf 56628003282983) (lf 1785863) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595480224) (lf 69825364418639) (lf 2089087))) (node (node (node (lf 1679517) (lf 3293453) (lf 1679517) (lf 1679517)) (node (lf 16040452267) (lf 123157516910646) (lf 16040452267) (lf 16040452267)) (lf 129207314800843) (lf 66528037642343)) (node (node (lf 18143619768341) (lf 3375445) (lf 18143619768341) (lf 18143619768341)) (node (lf 136901614297257) (lf 15302606948) (lf 136901614297257) (lf 136901614297257)) (lf 1761475) (lf 132507057873101)) (node (node (lf 12819095703) (lf 1187973) (lf 12819095703) (lf 12819095703)) (lf 96114251527134608856825886) (lf 136904298930377) (lf 111225898279995991730552880)) (node (node (lf 8486285992611741450374) (lf 11275477032) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 125907571876035) (lf 8265145767599913156766) (lf 2105473))) (node (node (node (lf 139273) (lf 3195163) (lf 139273) (lf 139273)) (node (lf 132504104607913) (lf 128655343566906) (lf 132504104607913) (lf 132504104607913)) (lf 14832771277) (lf 136904835916005)) (node (node (lf 7969714099905612644488) (lf 3514795) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1414164371881811994) (lf 131956697071716) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 1761367) (lf 8855504637150434525356)) (node (node (lf 123708011454623) (lf 14362386518) (lf 123708011454623) (lf 123708011454623)) (lf 140200551833759) (lf 1810525) (lf 1024121)) (node (node (lf 6789194545579406164104) (lf 15302008932) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687883331) (lf 141302345490641) (lf 70926889394241))))) (node (node (node (node (node (lf 1335429) (lf 141304359002361) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034107016) (lf 16643981329) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127007486189767) (lf 141302345474257)) (node (node (lf 1319057) (lf 3277089) (lf 1319057) (lf 1319057)) (node (lf 12685090981) (lf 109964048269376) (lf 12685090981) (lf 12685090981)) (lf 8707854109071898132676) (lf 132506789404841)) (node (node (lf 1269787) (lf 3408231) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 131956831289446) (lf 105015911211163) (lf 105015911211163)) (lf 1540279456911376406) (lf 69826572574827)) (node (node (lf 7084274890716363292816) (lf 15301640197) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9371810785588483047582) (lf 68725987057693) (lf 827477))) (node (node (node (lf 1351813) (lf 141303956119745) (lf 1351813) (lf 1351813)) (node (lf 837765199746654370) (lf 126454038577176) (lf 837765199746654370) (lf 837765199746654370)) (lf 99135754527523827993837576) (lf 129757943210148)) (node (node (lf 86321931657363) (lf 3473719) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015777091735) (lf 125357748158536) (lf 105015777091735) (lf 105015777091735)) (lf 14966972615) (lf 61030211084331)) (node (node (lf 2214830107) (lf 3342709) (lf 2214830107) (lf 2214830107)) (lf 106115557187741) (lf 53332287348761) (lf 140203907735783)) (node (node (lf 125905692565667) (lf 10200743943) (lf 125905692565667) (lf 125905692565667)) (lf 106115691389089) (lf 9298167940976811344076) (lf 8389500989))) (node (node (node (lf 6198790635083801870468) (lf 3449251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15906349229) (lf 128654135607336) (lf 15906349229) (lf 15906349229)) (lf 7969930299079227113608) (lf 131407143297191)) (node (node (lf 100615582834835) (lf 3547567) (lf 100615582834835) (lf 100615582834835)) (node (lf 66524816023593) (lf 139652204838996) (lf 66524816023593) (lf 66524816023593)) (lf 132506252353741) (lf 68727060930667)) (node (node (lf 2214846491) (lf 3441023) (lf 2214846491) (lf 2214846491)) (lf 35738356244535) (lf 119311441764505) (lf 9372026984762097385646)) (node (node (lf 88859811120685952352403462) (lf 15435874311) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5033746499) (lf 123710025195679) (lf 14093889002892771967038))) (node (node (node (lf 1302673) (lf 3260687) (lf 1302673) (lf 1302673)) (node (lf 62125695688745) (lf 136351656640566) (lf 62125695688745) (lf 62125695688745)) (lf 5436448843) (lf 57731273269289)) (node (node (lf 84628054252200188107210772) (lf 3408215) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416524441) (lf 16913219708) (lf 12416524441) (lf 12416524441)) (lf 1744981) (lf 139104127639757)) (node (node (lf 35736342749209) (lf 12214255621) (lf 35736342749209) (lf 35736342749209)) (lf 106115691372719) (lf 8265118743802991411352) (lf 132507192074449)) (node (node (lf 31339370061833) (lf 13422362641) (lf 31339370061833) (lf 31339370061833)) (lf 125908377247941) (lf 53332555735073) (lf 70927023808625)))) (node (node (node (node (lf 1597575) (lf 141304358969585) (lf 1597575) (lf 1597575)) (node (lf 58827831894059) (lf 17046683665) (lf 58827831894059) (lf 58827831894059)) (lf 7896134315035445444742) (lf 8302034753247350751392)) (node (node (lf 1812127763) (lf 3227943) (lf 1812127763) (lf 1812127763)) (node (lf 12617973908) (lf 123158187999296) (lf 12617973908) (lf 12617973908)) (lf 6376005711) (lf 132506789388489)) (node (node (lf 102815008792731) (lf 3539303) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844155546) (lf 131957099724906) (lf 855787295844155546) (lf 855787295844155546)) (lf 122610110881943) (lf 62129856897103)) (node (node (lf 8265006124671490523280) (lf 15704563818) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738222010401) (lf 139103322218715) (lf 13872528070709319761976))) (node (node (node (lf 319495) (lf 9482770506746634698944) (lf 319495) (lf 319495)) (node (lf 7315234859) (lf 138548666662936) (lf 7315234859) (lf 7315234859)) (lf 119310502125765) (lf 1892455)) (node (node (lf 10537345173) (lf 3391803) (lf 10537345173) (lf 10537345173)) (node (lf 104465954168982) (lf 136352864600136) (lf 104465954168982) (lf 104465954168982)) (lf 1712209) (lf 1630363545428901930)) (node (node (lf 10805813403) (lf 3424633) (lf 10805813403) (lf 10805813403)) (lf 16980091067) (lf 53332287332425) (lf 140203907735727)) (node (node (lf 15369314469) (lf 12483354682) (lf 15369314469) (lf 15369314469)) (lf 106115557171377) (lf 9298167940976408625308) (lf 141304224522429))) (node (node (node (lf 1286289) (lf 3383707) (lf 1286289) (lf 1286289)) (node (lf 4228243495) (lf 139649252048936) (lf 4228243495) (lf 4228243495)) (lf 8560262142083443753096) (lf 1071984270166769830)) (node (node (lf 118209782145171) (lf 3424585) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639145) (lf 126458199326806) (lf 12416639145) (lf 12416639145)) (lf 8855446076609906966672) (lf 62129722662989)) (node (node (lf 10805829787) (lf 57349) (lf 10805829787) (lf 10805829787)) (lf 35738356211743) (lf 119311441666201) (lf 62129722695761)) (node (node (lf 127005338443943) (lf 16643981319) (lf 127005338443943) (lf 127005338443943)) (lf 13624729795) (lf 122610245099727) (lf 141304358756543))) (node (node (node (lf 1433735) (lf 3227925) (lf 1433735) (lf 1433735)) (node (lf 62126769446957) (lf 109963645616186) (lf 62126769446957) (lf 62126769446957)) (lf 6241755205) (lf 66527500738601)) (node (node (lf 84122774184073) (lf 3539287) (lf 84122774184073) (lf 84122774184073)) (node (lf 136902151184553) (lf 128657893703776) (lf 136902151184553) (lf 136902151184553)) (lf 14832836821) (lf 132507057823917)) (node (node (lf 53328528777241) (lf 12885426181) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117023) (lf 122610379350171) (lf 141303419314385)) (node (node (lf 89464347790445215167578120) (lf 14362001425) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 8412670172895966150788) (lf 106390194929471083827036192) (lf 70927023743041)))) (node (node (node (node (lf 873787397950718084) (lf 141304224751857) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129204361732267) (lf 102264782405656) (lf 129204361732267) (lf 129204361732267)) (lf 1646665) (lf 9445746396616225063072)) (node (node (lf 1220755) (lf 3457321) (lf 1220755) (lf 1220755)) (node (lf 1499191) (lf 131954281152576) (lf 1499191) (lf 1499191)) (lf 7449862223) (lf 128108474212521)) (node (node (lf 120409073885339) (lf 3285391) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738222026797) (lf 136355548954736) (lf 35738222026797) (lf 35738222026797)) (lf 999917878962077846) (lf 69826438324327)) (node (node (lf 11476967587) (lf 16644087928) (lf 11476967587) (lf 11476967587)) (lf 96718788228421268288241712) (lf 139103053766813) (lf 136904835801273))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 11611234469) (lf 105564391079976) (lf 11611234469) (lf 11611234469)) (lf 119310502125705) (lf 1612349146718330950)) (node (node (lf 1237015) (lf 3277119) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 14631469140) (lf 1515577) (lf 1515577)) (lf 62127843418185) (lf 131407411765419)) (node (node (lf 10805813397) (lf 3539321) (lf 10805813397) (lf 10805813397)) (lf 12953559197) (lf 48933972287513) (lf 140203773485263)) (node (node (lf 30239321546787) (lf 14228185172) (lf 30239321546787) (lf 30239321546787)) (lf 7121298999747529801888) (lf 53332690001951) (lf 140754468700348))) (node (node (node (lf 1417349) (lf 3195149) (lf 1417349) (lf 1417349)) (node (lf 16040468655) (lf 116560447045686) (lf 16040468655) (lf 16040468655)) (lf 120410282221763) (lf 66527500755045)) (node (node (lf 7896026202252887867526) (lf 3195211) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719513) (lf 138552827412566) (lf 106115288719513) (lf 106115288719513)) (lf 1745091) (lf 110016824881924623227781164)) (node (node (lf 10671579287) (lf 139269) (lf 10671579287) (lf 10671579287)) (lf 69823216705583) (lf 123709622493337) (lf 111225898279995991999184944)) (node (node (lf 127005875298467) (lf 17046683655) (lf 127005875298467) (lf 127005875298467)) (lf 46734143692867) (lf 140202699612319) (lf 140754602934462))) (node (node (node (lf 1695919) (lf 3473689) (lf 1695919) (lf 1695919)) (node (lf 106114751783081) (lf 123157785346106) (lf 106114751783081) (lf 106114751783081)) (lf 14832738507) (lf 62129453998121)) (node (node (lf 119307280490633) (lf 3440993) (lf 119307280490633) (lf 119307280490633)) (node (lf 1531963) (lf 139653010145376) (lf 1531963) (lf 1531963)) (lf 119311307415701) (lf 139104127590573)) (node (node (lf 88521357631641) (lf 14227767301) (lf 88521357631641) (lf 88521357631641)) (lf 140200551866543) (lf 14967070875) (lf 9445818464107209818288)) (node (node (lf 128104447402149) (lf 15033171985) (lf 128104447402149) (lf 128104447402149)) (lf 56630151028807) (lf 123710025212065) (lf 70926889590849)))) (node (node (node (node (lf 303109) (lf 141304224686273) (lf 303109) (lf 303109)) (node (lf 102816082649251) (lf 117657945423896) (lf 102816082649251) (lf 102816082649251)) (lf 48933703852103) (lf 130307766132901)) (node (node (lf 1220629) (lf 3211569) (lf 1220629) (lf 1220629)) (node (lf 1396146674501730326) (lf 116561655005256) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 16040730831) (lf 136904835670185)) (node (node (lf 837756402579759250) (lf 3457393) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11658900734477227884572) (lf 139654620758136) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 66526426882133) (lf 132507192090855)) (node (node (lf 10773348923200854310916) (lf 17046741118) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 96718788228420168508112928) (lf 139103322218701) (lf 136904768684216))) (node (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12685025453) (lf 14631108648) (lf 12685025453) (lf 12685025453)) (lf 128107668906181) (lf 1612349146650951718)) (node (node (lf 47830836387863) (lf 3440961) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772715033) (lf 128657088397396) (lf 31339772715033) (lf 31339772715033)) (lf 123709085573325) (lf 129758144315562)) (node (node (lf 14832345237) (lf 3416479) (lf 14832345237) (lf 14832345237)) (lf 16980091053) (lf 66526963769369) (lf 9372026984762366017742)) (node (node (lf 56628540153895) (lf 1785991) (lf 56628540153895) (lf 56628540153895)) (lf 9445602264933327044768) (lf 69825364418591) (lf 1720445434923434078))) (node (node (node (lf 1679533) (lf 3326221) (lf 1679533) (lf 1679533)) (node (lf 12819226791) (lf 125356540198966) (lf 12819226791) (lf 12819226791)) (lf 129207314768067) (lf 62129454243913)) (node (node (lf 13745439023113) (lf 3391829) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297241) (lf 15436824678) (lf 136901614297241) (lf 136901614297241)) (lf 1761427) (lf 132507057873069)) (node (node (lf 14966579351) (lf 10200743941) (lf 14966579351) (lf 14966579351)) (lf 106115691405495) (lf 123709622395033) (lf 111225898279994892218925104)) (node (node (lf 8486322024707362447494) (lf 12215001142) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 125907840311491) (lf 9371954918370892693662) (lf 70927023841401))) (node (node (node (lf 270353) (lf 3244315) (lf 270353) (lf 270353)) (node (lf 7084346957107568115856) (lf 131953878499386) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15906513101) (lf 128108608659657)) (node (node (lf 7969822190145161576596) (lf 3539297) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1414164371814563866) (lf 136354743648356) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 52232775720983) (lf 9298240007368015970476)) (node (node (lf 106113677893785) (lf 1785861) (lf 106113677893785) (lf 106113677893785)) (lf 7084410014100092207262) (lf 53332555767885) (lf 991333)) (node (node (lf 8560118009301034123428) (lf 15435874321) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687948871) (lf 141302345490593) (lf 70926621089889))))))
set_option maxRecDepth 524288 in
private def p1781423 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xadc06d87519202232c4488021003e006c5c98bfb181206d41b3879b0ca6318c4b181ef1732262c344867d0d0625cc4c3899108561d4430d4b9992a2008400d80190c5e07740088195051a0a4419b80b50ab22e62631c6530042006c5f9869f1732262a5dfcbbf0f812f9e2aa8be698c31c3432a863898bf0fe42814c5d86be0aba603c1d10c952ffe010801f00362e4c16981b50f36194c60381f117fe25ca62dc375061930066008bfa986316d43e144ff8182259c05b85190a5a149c29584ff01ca26544c18973181230c462cc34517f530c63ee8827104620444b78991133a1f0c4a0884f117630c41ce4c578bb2315639d87d298a710243244c51929e23d25e3c7d5178e1f5a627c25f00f13136341879889231fa42dc85ef09221efa603c01f0036194c34f8c06984f008400d8653184e10ac25d899098970ce43dd4c4985ca1e72620c51909a63102481c93f1205311e3798060988b23f443c4baf975e14e42998983104e2652621c25d062531064bb85330a6e260c4b985c9187530fe3cc86990d1230e44c8898b0e1a1f0260dc99d09a625dc2998c1a980707c4138889718060e7261ec6990f312f663ee8bd90f86262c2d88c3b8812145a61cc947108e229414d4c37914230d64a188ba985314643cc8c29186725cc29b8bae985306d45c68c28925f211c4974bef97de25ea618c271184930be269881112ee14cc4c14c2d8a662eba615c92f126222fa613c6830d36309c4c54c2993161a7c613c1bf12c530964b18c238d3e2ef2610c539175d307e14d8966892f1f0c24b87c0983b0d4414d4c1b930630662e487d698270b644a88019074a1e0c3c28987182625da60bc69b132107de16c881b0f36256400c833917260a341e0819503ee08f4140868d036530564a880190efe1e043be898712ee266419c82cd18270a3c14680ad0352135c00b4c118efa2662607c84f12821f0a606c339059a0eea605c32f06193026169879c9803254400c8b9305a6097c3ce879b0aaa25dc3c389870cfa1a540ee8011032a0a34148834101692f864088819133a26643c18785130e25dc2aa8b9305a61e7c600867d12c62f844c54c0783e2258a602c897072e300e42488c09803194c408899d03a21a7c4c5897317b20fe44a48b610c752ffe213896307f207444c54bfd8dea1eca5fdc2d3055d2fe6424889697ef256400c877f0f021df44c389771332166c4058bc98f6e1ecc19f834117912fd637b806097e71a2c177879a97e31c9c3ea4bef89b625fa49ec93f12792fb633e864897d7152c5f4c8270f312f9e3c2897697cb15143cf4be38a8a1e725f0c01f00360b4c3cf879d0ca62f640f88b7196e225025efc2d906d60aba5eec54b1022172430a851709ba126c3cc843508212f6e0e882b097b31f7441187c10e1a26425ebc67d0f3d2f564098bb497a7194c3308667132225cc4078bd18a9a1e625e7c2cd055d2f364ac80190efe1e043be898712ee266416781af051a0cfc1a0806107ce1bd43154bcb8e06192a5e4c6f500c12f1e2ed872f00f12f1619d806097870b3c1584bc1927e237a5dfc94f11952ef6174879e97372e6c4bd4bbb85c22ee60d781fe92af1f9c386878f0f8224ac4a7c9431281223e0d7828c838f1dfc4c3400192ae00044a78065038e2194494888e976f0b643cd4bb585ca1e6a456c84f11592ece40d8bb185b21e725d7c4d312ed2eb61f2844e90c72e9c44c483b80ca20ec4314bab8cfa1e625d4c427174f212c4694ba58dc21ed25cdc4d317352e8e2ac879890fb0ffc28184970c6d20ee41d887d02152e863e48b9f91d224c44a34b9d85ca20943cd4b9b8f0225da5ccc97307f2109a5cbc2cd172b0ce41e04b9385a60ac25c8c683171f208c3cc4b8d88121a243264b8b928624125c4c48100c12e1e05882eb0f5e0a3a5c2c8110ac21e725b7c47716dd2e0e314862709061bbc0304b818c52189c24183e896f712a45bd4b7f8e7a12a403c4b7d844a1b025bdc26300f12de640787d296ef06d40cd4b758e0a2bb25b9c90516e3250c4484b6f88f21eca10ac215061d2db61bc837700f12dae3968b6990121f4a5b3c0c501862d7a5b2c29b0c722d8e4538b619242242a5afc1c1038620e641c800296bb030414e4b5b837e0a6a5acc4e309c2005a5abc59500c12d561998b40910b1aec360824708f2018242bc04d02ea215c49d888496a7218c5a8c04d169f20ec42b4b4d8e0a18e241ac83500052d2e22f86be969324ac5a3c94311412d1640387d49687241431b4b418dd21b9c0304b3f86460c3259ec3550f8120e603288391276218a59dc86300c92ce61e586b8966f137426f8016966b07443264b338f022ae2596c4d709b202c400b81a10521195e32b8a9714a62cb416082c3056e28dc50c877f0f022a445998a888caf2cd45328b07057a1e3c32986570cc61e043128aad07ca2cba59acb2d056e0af416382c9146628543bf878114be295c599c1af01620a42596c78f0ca6195c32e86730f02189455e83e515512ca65948b2d035e294c598c2c714652cbe55e865d15812cb659482c1057a06bc51b4b2b96562b2c29d8aa0965714942948aa496530adc1464b278cae2bfc5848655162d195e32b8af90cba2bf232bc6570cd22c1a592cb25164e2ad42928ab8964f14c428f8aca964b2b0c56a851b15e52c8e3bf87811575) (ReplayFast.packedGroup 6 0x44af82eb016e25644a8801910f1224e175879e90d700044af82eb016e25644a880190a3221ac4bb88798162040443c8b2d009521e6175879f01621a4c221898709f61e0c5c3899890d7146c61048458002257c175879b016e156c2b1856112ee25cc4c18845182d21264a188e4908b237c47188451092224c5ff896690972e4c4b341c7803e006c330863081c300044af82eb016e25ec2a8879d0f3e1f740e380e11332205c40388191036134c4c8899d130625bc4bb8787130e1a4c33e874d92e6262c4668bbe8c6309c40fa41c792f600044af82eb0aa21e7c3ce80e1133220644c184d312ee14bc3c389730d26261a070c00112be0bac2a8879f016e25644a880190f0a1e0c4bb898701621a54349804b020100060708995038e0002248c867122e22da071c1af0d22189a000c74d0182259c0708995182a1d340608967017e03844ca80e3003a006c3bf87810efa2f344c389771332258c000899d17ee260c401817301da21d443b8879108e212442588f7112e24d43c7867518da20244c8400192b2006400089830b362f2440e886b0cea2642000c7eb003a006c0b985b501da21c443a887710f2213c4238849109623944a088f7112e24d42818c310f7e12443c7835318de18c40004b9b8de62e6619f87b490870d0419f884291a70fe431b486b8592007c00e801b0fba1e3c49989351092212c44b887903ea03b41388173132220744c148438de201823a9c32305191d360708b9b13291406032884310d507de3e3839d0e9a17ba070c0b717de03044b38501056e038c070875318ca25bc631884f0f3a250448280db00322fec5c9879b06ce0dac4ce8c6b11a6260c5cc8999067207dc1468605032a1eec30f8c66973302dc5f780c112ce140415b80e301c21d4c632896f18c6213c3ce80db1282234c5f3898291a72fec1b5899d06d20d9c1a289590bc630c43f18999067207dc14781370311226625d85ee8ea722643ee8bfb17260d143a9896f104e206c4098825130626644ce89910b6a30c44a0884f11ea17bc2f684bb0b0225cc2ac89768ea7097c0da8791056e036c1c582c512c607444c587531306206446989988ea70e2c1a287910fba234c4cc8817100e26444ce870d0b6a30c45df8941128e25cc42788470ab222ec47a890912ee17bc31c87870ea6261c1cd8315111d234e4ac895100321e143c18977130e15640d7804905220a3410384f7016608fc31680610dda0a0a44cc2b70f3e194c3ee89510042006c5fd8b93068a097c44c8963058a25bc4138813104a0e944c1899d13220a346188195128207744278689119630a244cc6530042006c611868b12e62ea44c54751920a250c465450197de03044b380b701c62f846198c0112de0b643cd86530036007460980ed02ca036c00f8bcf17261d441a2836b06ce06d4427899d03ee2414635899912c607c444c884b11a62e644c586830d1226444b987e10a01300606d8c2f02e6260c2aa89771802306a617c01d003603b4609c87710922ffe44b88d117fd1406010801b11222264427884b1282234c3e18501084d2f864b38c1313062fec5c98345036a2f82609c967185e05cc4b7881b1332304c5e74c2f8fba007400d80ed10e2213c4a08c2f12de204c4ce8c59186130be00d801d01da21d442388bf10e2213c4a08bfb0fba0d141cc8c31133a201c1ba8999063225aa613c89103e12efe010801b0976197c3868bbf0855305e010801d187d23361a28c2e912723344498021003e006c3298c2703e210ac4b184bb182d30fe276857d0b022ebc4cc4c339812259a617c35117f6259a616c71b0f7d30a64b98c25897610aa610c9831032306e3c2899889ff0b4c3cf40e5981e21c2071c0e309fe0392601c11d06252f663768060975f0ce43db4b7396e624da072c0e5132a30844bd4b7383e207be426889a81cb25ec28c80e512de2ebc62440e583de259c0728b72912b24c444a4b738a323022072c1ef12ce25ec07280e3016e31645b94bd382c2097c1c24b7397260b4c28c879f0ca606d43ee8951003e006c00c8c7112c607c444a8847117e0e6418a828d032a2cda0f7c97b16e607bc1a28351183507be28c80b717a626746148c4109a6262c4bb85330a6e260c4b987990b921a6434f85171322258c1f881ee97a714643cc8bd30fde264434c8c3297a703946148519187e30ca5b9c97b01ca038c05b8bd906a230bc4ce41ef803e006c5e9827103de2dcc31d4bd98fba14645ec899d18822044407898b1306264429e8973184a007c00d8bd3037e300a5ecc7dd0a32007c00d8c7112c630b44c18823132209c41ce88bb117e213c4238941112a2f640fa867712e531c628c8bbd18461a544b989870a7a260c40c87831331071e16582c912c625bc15b81c698df007c00d81f10ca619e433a866f12e626444c3877d0f0226644bb86eb07ca1892623c6ed0ef5305660a896e98231bc462341c7838e0ce460841c7851a06bc0e34c6d8ca625644a8801f0036199433c8675131625cc4c887270c9619240da81d9080e07ac03c826506fa1de43ec84af099216c44c188030bdd319615b802100360b144b18b9303a21e6c4c586530d3e25cc5d4cc6507f22ea44864c6b8f362fcc329869f0d36262c4b9899107f231a6386863698cf09140d94c658ca606d40e8869f131625cc1fc863a98c7)) (q (ReplayFast.packedGroup 6 0x1e6c3c389fd05d62d6431387b109c602d41494b5983522d626a6c67d196121d649888749a7734ec4a44d4b90362e526a4cc6f13e1351e3c289ec9a8b162c6a1ccb513d93506346879e9a7f24c44674d3d914a0a72455c8c7115534ee5b086369a7306bc3154d378e621f4a69ac705140534ce40487270fa534c628186371a5f2d8447543db811602144d2806b089a113c1ed84149a5b0cbc1bf4d2b9a3e2302694c2b707320e5c0b9827113b60bcc4ee4d278caa31a465e87c29987148c6614d25925e1e3a691c67d0c9534863498bad811602145d64d1f9242247a652c8070f6a32943eb4d1d80d201ac3d586e117561d0a68dcceb0a053466375808b0112205c346877a9a2f0f944f44d15835e1a043144d1386961f02688c70d07f2343e46f87be9a1b030415d8ca906a2342e65c829c972b022404382e517293426008801509c9341e14e8b670535219643280649a0b19ec3124b9785920b0c4f28b9713bd340e3be8781141a166c4f64d018cf21e3a67fcc510bd933f6406896e99f723f447d4cf993ea28346788053009e33de26a85ae99eb111c4f44cf38f0227b2678c81119b933be043808505d6156c66f4ced82e632a467585ec996f204c044808706d60b641df4caf857a0b2465b89df13b6031c0588cae99d7212447a4ce985ca2792673c75519cb2504671c943123133863be8a0c99bf02c40824cdd8efa282266dc78313f9336616f810299af1c1431b4cd58ffe12ec29d85e89827201c3af875d0d861c0c3828c13140522864508905053618e41a287030fa9151e0438085056e0af416489df13b6032c2a3810299a7154444b4cd18d061de2423c909108e333e4a387be91bb2e2c46e4ccd88121a242a6844c999715343cf4cc982e617b2663c1bf0c7133162978cc3897617a2660c7ef06a230e40e34cbf928e229649888a4997b251c65dc93112112e5e0448087172d32e647688fd115132de0438085056e0b2408189da996b1e145064cb384e207ca658c78713f932be043808500ce269406a80d905a20412656c781141115ae2b589f499570b4c4ef4ca981821412653c44d13d1304e0358c130d7132963ce83a100d2019c1978c0906fd328e1388756994317143094c9f8e0e1efa64ec4e3023d1d363f8874c9937164c5064c99862a1ee264bc2e90f3532560eb86509927075c3264c918b1e1eda44cc1731131323e40487b4991b20243d94c8b8aaa31b2462c94d0732213642688c499131e1c643c9ed190b13544fa4c839726277a640c3f918ff1c5c31b4c7d8b6a1efa63dc173007a0b140764c798f06283263bc4bb0ff21d7a63ac2d3051931ce40284bb0ebd23c638b8638907f0b2c3c74589809a216c41f88f10b1131c60608347053931be26d89f498db1e1c4f64c6b8d06205c3cd4c679142250c4384b5396a60192632c3f909762d0e3aa891908d3250c5a144538d5e1aac234845298c71c5c14c4c5982d60d3c1ce4c4785d2081a620c59313e921562c789f4906f21540264835906e20d261fc44913d1304e1e98c130ae21eca619c7ef06961f12617c3cb08ea0fba154c19505520a42614c7b70f6a16946084c21898e311a60fc1d104092f1619e8bc4983711fc23d8624982f1cac0ea864a982b30545fec59f17f930565fa87b30f6a16845e24c1396de1182600c7d30fae0dbc5bd4bff89020fa25fbc48107dd26464c88bf7147219b45534bf78cee19ac5214bef8e561de25f3cacd0caa2b3a338cab30ce22c0a4c8c99115f92ea65ab86f50dee2ea25f0ca050fda28425e6c653004e00a44ba8671179318a44c44bbf96ae1bcc3788ba992e601845c3c33d0f6d2d5e3d987b5067625ca596cad90a8a2b1a4c8caad0ce229224c1c983155219c452249838cb2196c51c49738b2e2d5a4b7c36b0fad259e19c828e92c7101c32448d18d0a192a466c2570ee1226e0e482b0909f2484468484b86aa30c21c8c24300c10a661a887c081c30bac3cd4021932a03841c882b70002257c05b802100361e6c3ce86530a32156c2b185610aa225dc4b9898312f61e1c4c3868d0cfa26444c584bb07f210ac465884f120a18ec0da8299109521e60da82b0884b213c4728502872303844ca83910f221f7405b887912ee1e143c38999130e205c403881910361a4c33e8991133a260c4b78973131623342978bbe87231f7415b800112be02dc010801b0f3e14642ad85630ac215444bb8973130625ec3c287871332261c40b8807103626444ce896f097623345df85b51862262c4a0884f119623d448c842b084a17bc33b83f10722258c32481af0e06211431340e181c22652435c72116f12116361875a8e9b16d40e3c3510f850386000895f0042006c17580e10e9a21ac44b855b0ac61584422897712e6260c4b78787130e1e6c34a868d0cfa258c4c8898b038e12ec1fc889b084a213446a48e38b6a30c446fcb9f0a0522de49888e8912f0bac3ce486b85d614643ce474d81c200044af80b70042006c3ee886b0e9a156c2b185610f2225dc4b989830f0a266440b8807103626444ce896f097616d446687c3177e25044a3898b109e211c46588a50856109433b83f112c619340da81d1183d1d363a68983103226643c2887912ed1d36070886b0fba00044af80b7112621e44bb87850f0e26644c38817100e206c349867d132226743a6896e90f3) (q (ReplayFast.packedGroup 6 0x24c448486389a5b19b46514d29967a1f04690c34b14a5342e0eb82b4986b017402d86fc870703046858c8287030e0c039838091cb0aec0b98ca9073230d44724d1b99ce2cf2641c0c10a56141a613cd3b0f812f7631e8bc7921224c44a387c0970303a40738173148200f45524b6d881e126c2548774966f16942d180609307167c2d08060928716cc2f7848d0a0524060b08384914312ec382865f0d8e1d52448c291051a04f405a476d86d203241574763970200a4314460388fe132a1c9c4db137e0e4a2f5c3391a59143615c8411868e0a6a1c9cd1b18de203c5e38d1b101e33e463784110e5e09543e985c919061a6c26d850d15be136c208837b14b6203c6378cf91a36136c208872f04aa1f4c2e48c830ec628fc208836d101e0e4c15b82b9057e1e742a88a18872706fc20882550e5e203c63787d30b92346c67c8c830eda1ddc32985b106da0d1427e829b1142229c4a18921120223d4448890b0c761e1c30184d3151225e43618c110282194c67c87b7185215f409f8a9f15720e4c30d819d05250e4e20d8419083a17ac2f4839303e51d8e3468adc882331bc68d8b6d068a14344078cf900f2176c1b7837d02a605743e98bdd0e061d8c26e84110a2e15444c18d49166e194c3468a9114be2be45128d2914852cde286880f1a92077c68d8c6f00f2176c4358cf90f360adc69086eb0de6262452f8af9154e2894521822b166e06fc01e8667033622840ce8943184d260e40789831a931a6c64b49839a3631bc03c85db0a1a05744078cf909ba104428b85510fa61c0c269837d06de0d144c1878715122af452b8a1d147634a616281bf16c93486647877b067e09fa286cd1b18de203c3938d33189a1a0c3ea85db0a1a193c627c037189d347639783770fa9346e2ec8b6a99f3153461e4cb1937e01e2652c68d0c5931e61be87d68ec71d8c63c4c838ee61de437884ca8edb1db463cc4cb08fa1eca609c32f0f6d2e561be85db0fad2ce64e88078928315ec1e9846290c324e443048fb8796118a470cae50ab22a8a421c9891085180e64687b70c06134c4be88428c0725e442144f5941213be3bf89fc87af0dd415a404f93ea33e42c989ed009e32c206ecd2f0a05013e06e8d211a9227d467c859313da163c4fc851b009e280427e808b010a2694035857d09ea27a41fc83d7142231e42da8d1a87af03746908cf90ad6351468e8ca481bb33e406e880707ae2e544f243d799f2037440389f50ad61f5c1a2804f14023484502857d1a92163c4fc859313da353c1eb89091262180a1ebcd21140a27d467c858f13f2201406e88070ad61f5c1a2804f140215f46a4859313da353c28d8603126223a41eb850307f227a42b189db02e617b447d88fd118613bc18a87b50dc232c2301ccb1123a22fc40288070dc21ed418a8d290f36194c349869513d2277425d827118250f5e4fa8cf90b1e27e46a485b30ad6013c5008d21140a037440386030afa164c4f68d4f07ae27a43c389fd0dc21a4c3da8627050e1e6a1ebc8e9119e146c4d0807b12b212ec1fc865f0846141c31e83d7016e06d45b38c8289df05cc69483990f360b1434f89dc81bb15f42b58d49009e33e44fa858f13f2164c4f68d211a9e281428d806912ba01ac0298a1117c21d1c2da8d510f561e446a98947128213bc498894307aa2ce41f488e111d223d427685630a0a17b406e89da9aa7013c5008d21140a1c344fa8cf90b1e27e463e8d489aa3013c5008d21140a284438689f519f2163c4fc8d490b6a01ac034874717c215f42b5859313da353c3c387bf13fa25143708b95127e1ed435d89e5115e0c54197820913c60d2c17d4d4f940a146c500806900d6280c3a187051a8a28445f085b50f7e25044a188f518f217b44f4856313b605cc6a589e49a8b201c3e94d2193ea33e42c98d5113d933e64fa84d51a8533de407879899eb09c43af4c3f811602141f883f919e92d6614486288c071c0c38687d3142113d6349844f089a0f7420a44ef811602144a389411262250c47488f50a06330c1f88c3e809f27d42778593009e31b44fe44ef8c06013e65384f509de27d4027805316b233dc4fa895d00a6164c370862509c20fa25accca709ea13bc4fa804f12ba26940298cdb0b5e1b845ac862699b715646904ca793ea163c6a24c9b9262238227ac67d09e931e65028a1117c216d466244ef93ea13bc33e89fd193631e2277c4ef140627d40278053194e1e6466d882319ed336e50184ef194e27d466d89ed0b161e7c67c8d4d85ca20ba66dca0309de32d4653cd4913ea022c042857d0b1e164c4fc89ed0f32146c3ee8807102e284450287070b6a1efc4a389411262250c47488f50a06330c1f88ca69937164c636460398f227f227ac9fd13ea35344f68783193513be6a78a0d09de19f466d44ef9a9e013c02984f50c0613bc2d744f59a9e354c02980511a9e1bfc506804f1aaa16bc27a862519b535566aa89f49aa71e6c50689f5011602243bc87271422354c4fc8d558b16351a6a9cd490112022c3bc8703141a146402780530bc616d43f185af0f7e156c4a389db12620b4c4748ca913bd353e4fa859313da353c6a8cd191961353e6a489f50b2627b46a6858f13f21464501806900d628146a787dd100e28443a285b50e0e19243df83f111bd353e4fa859313da3534027895d134a) (ReplayFast.packedGroup 6 0x2c3c25d8aaa9c0319f43468df309762c1a6ffccfb0bd137f61ea819d0c5137ee6fd8ab90a3a2a926fdc51b0a462a7a6fcc84d129937de1fc8d309beb1a343134df38cfa1a4c5544df185e21e8a6f7c355053937b61fc8aa29bd712a42074de9995229926f3c27118e53796375862486b30d641ab8b529bc71a0c3cd4de18ab6377e16f879c9bab156c6ea4ddd8d121e626edc08300fe17ba6ecc33d0b4a168c5a08bc50f6932c64fa8cb09baf09c44d64dd585e21e7219ec7b30f6e0cf45a044018062124c2008003800623226e9cae915b637462da8ac8842f085c35e4dcf893a129c2264dcd868e372e18c83969b9328dc3368a969aa308946a844b3897212cc5a94dc781660cdc1474dc5818214226e1c15b024137060aa81889b7f0f9c3154dbd84ba09840cd4dbb83aa19426dcc6df0d7136de24e84d09b6b129c20a4daf9a4236ba6d3c34b06aa294a690c7c31b4e34826d9cda714ca327c5314db18e0a1aa26d7ca6d038e29426d3c3550f8535f625d803d085132be255874718fb01cc2ef4c69804e0094148476b80e201b42ef47658eca1dac35c4c1582be03525bacb7515dd0126042804896cf2d9c51982bb14252d9e16282b91429276651080c114b527561408241046a1aea4e8c9390a4a266a4e4c0111391273602e811e939700e401b8650939302b44e2c291051e090c0d949c18ab226fe344879e93770d1c15c8396936f15644d9c6930f3d26c635c823b0d8126be0b982c5073d26b61a382b9037e0a6c61b839693570ae40df81f30056149c65449a9904230524abc65d12ad26963f18c7c9347195463440179326005a4cdc97d134925564bc89a292a325c44a8493f92d224fa49dc99b127524e64c289389263265c4984929933e24a2493c98f124d245e4ba891691fb258447e48f3931a23ca476c98911d9235e4b288d6918f25b446348b9930222e203cc95d00f122c64ae88b0915f256c4574033804600ca446c0191119012e1288da68093008c02540478046011a021c023009100ae03e802a807f01f401f404180fa010a015c02b008100fe015803e808700ac021407992aa01e2007c00f00f1003600680788017002c03c4017939a005a4d2c9bb002d268e4db801692a326c400b493f935a005a49dc9d5002d24e64e080169263274400b492993b2005a493c9cb002d245e4d9801691fb26a400b48f39392005a476c9c5002d235e4d58016918f26bc00b48b9937e005a458c9a5002d22be4d1801680df01bc00b406d80da005a01cc039002d00de01b8016806700cc00b488d92a2005a038c071002d00d601a8016809b22e402640039172000a032c8f300c9216e48b885a9083245c420483d925220f2444c929111121be494886e90a724a442948839276235a43dc93911190246498809090db24fc4574869918e22c2433c8c710f5217e47e88ec8f13249c3c4414d91060532048c86d01210196434806490b7219c032404d90be013242cc8590099210642d804c80072104001483d907a000a1aec70d06b92d7e0168b66805f00bc5af4b6d80722db2600c03918012efe40f8bbe91431fe445045478a8e32ba421c6eb1085318e3f58c629adf0bcc6be4b7f85e635ba3b6c2d70ed9067e01c8b7e82eb01fc0ba401f803e067a0e2c02f0389100e0188402880300c420044bd810612f2020c01b008100fe00d803e814b007405240438036010a665c693199535fe40d8d7e9b5b0b943a94da78112369a6abc2e11aad180e045860297ff00a45ff4bf780522fda268c08b09a1105601c8414881f00e420744138072104a1f6c02907d9012e019804a8997022c26544cf8116133a266c08b099902d601280b485030224140427f811209fa142c0890509061e0438186831b021c0c640478066011a0c7c087031d012601980488313021c0c44b7b80722dea069c03501a5035601a80d481af00d406b41df806e077a0edc03703b5036601a80d887d300a41f4428381120a0a0c5c0870315078601b81e083bb00dc0ee43ef80520fba1f5c02907d506ce01381b291f711d447d4c2f805230ba6d5c6950f3d36a60d081ab0451369e11a82829b4b2aec3bf8ac29b4733943e0417f82fe0f026d0c2410781367e1a287c09b3b117439986b8924332a450e49139242244a6cdc1b507e219326ccc2ef1ab9365e495894f193d36560d68626922324fc4884d9387c618b26c8c6e30d7211d43124d8f82b60c326c6c58f156d1b7e36e86df00c1362e10e830a90c321840324d89847608a26c3c4750c5536163be8ac49b07065c185485d809a23cc42e4d818fc212ec6738c7c969f00ec48fc265040d233e2f7891f124223e244fc931119e10a2139c273009a2d3c44f4d7f86521ed26bec69f1af7158c3d14d798d3e1e6a6bbc6c5157d35d60cc830a9ae70fc43244d7199ca1d5a6b7c0450ac6040a6b6c0c1143935ae5cf8ca89ad31c3455e4d678ac61e7a6b2c237061512460e0863886bb1c3c388806509220d726b1c7170f7d3586112830a9abf21c4075417d82fa046c0b14d5d8d2a1e6a474c93111d21412671c755120b338c4824d5b8d3e332a3d0c69f0f41356634f879e92172484381890b0c79355e0d787529aab0f8c3124d5388b62ada6a8c313061604cc4424bd980ca218442846fb8dde2f6237cc6f900be1bea6a7c783158934ee0e882ac9213)))) (q (q (ReplayFast.packedGroup 6 0x1c780cf0113353c6e0048007000a3c6a7a7c9311e371df43c08f1a97233c4c4b88969004a00240038005004e0a4414982e9062a235c1cb81bf04e226345c889929e9b251c3a64f4b87f206fc3868bdc9e9309c47a3c4bb0eb93d161bb830a9cf739ec01f4f4384b21aea7a0c263070d310e789897112d201540048007000a0d141a387d70faa231c2e585cd0b8a310a79fc22306ee0c4a79ec22906213cee38387c09e7316c43e94f378d161e7a79accb919513ca64c28009000e001479488b89e6716cc00e4c439b86310c03c45ad80aa01644fa84d50b593cc62ae87989e5f209434c87a29e5b076c328435b8052009c329862882930d6c14e81490f8502f61ad80bd05393c6601480270d2218b2459c84111653bd601480230ca63bd45e64f13800a001c0048f131e313cae4b683550b6a3c92742c009000e00144aa85551d093ca60048007000a160426a89549e4f22ac14f4f258a4e3afa791c2f117092f2606285048cd3194c01480270cd22f22790c3f919053c7e0048007000a3c763be8f199e3224ea78dce8512752d960df8f1516c93c66012802706720a4a78bc5190a6a14ec74289849e2b0adc6344f13804a009c3be899705ca0a42788c78312753c3e191830a9e1b095c1404f0b901a3002094c39d02520e5a784c80b0fa53c1e3618c989e0b1dfc4c447138e061f1a2dec5bd0e253c0e2e287d69e03136c45c4eff8efe24c2766c009000e001433f86971d9a23ca77ec78112f13bee3be893a9df31e044984ef784461aea769ced30f653bbe01180271ddd3bd6264844e9de7172c5b54ef18b9a01e2777c27d040d3bb6397872d00f13bae2a58ee9904e3122773c6491dcb193439581da9dc7080c103825305053b86179879c9dbf184c3c8860e9dbb09c44dd4edb8aaa3b663c289789daf0fe466b4ed58a423432769c58f11713b46082810102a2062a675cc5f19d63312767c59311713b360df88d69d97192c3288ec98d12103a763c36510261f5a762c78512753b0e36680169d8305641bf4ebf81820a74454885f0a0923fe47f83989d1f05cc6a287030576194c0048007000a030414e88a7114a2d8445f8399100a264c69986991d1e23ca661c80519853af637286e300c13aee1758eb981620a3a75bc31505253ad62838d2f0c751d463a88428871b06fc06083f90cce00f464188eb11de2fe443388ab03e603ac1c682a09d671a642274e7187f214ac01e8c831ce210a2758c3d109361052757c3fd07fe20e2756c33f068201825c4c7b50f660cfc1a08b8887231ed43d9862702820e42755c3c908293aa60608a30849b0c3411c831284270c646eb4193849a064c1094ea7861a0c4412d8d889d4b06bc313431d84e219d43ae416d863a05b41cf4c338fde30cc6728d2c9d23166c3d987b7048e3a44030847f0c1a185c1d88ea382aa061a748c139027a3a42750c2d317260ab4049837301a93a7e4fc800d001624e274ec2d305593a660188b511d313a6e48287568ea70b8c3a94e99892a052e0a58b3a87e70fcc28344b1904a12c274bc61f0c42121a74ac00d001e00d24fac025005213ea4c0c58f13ea26044c14d0f8b1e2b92389c71307ea343a749c82717613a4640c859b09f6185c308849d08f61e6421e84cc9d1f234c4ba4e8d8b421eda745c4db15b93a263df8c9f0e1a2c12716c8270aba38b219dc33d0b420cea743c08301021d721abc3570e2a1f025fac6f517e9236e3708027005218aa2b5c56b11b53a16012802912f2166c27d456b810e022c2b5861686770cf470f833b1305236e043808b0c2912f64be89f117522b22026c4bd009a236a735c6830f3d396e1628e5a880714f42014e13897614f470984b50bde161c7354e83858a05cc1ce4e8186aa255a0dcc1b90c7139fe1a58e569cfb0fe42114e7b90a6216247fc84d11fd39e6738842290b70fcc281417590b605d273bc563136539d6313862b0d260fa2739c4d309aa374a36ac26d0daa1d5a259c083096539c642488ca9cdf1a2462949bf8ac626fa66cc0cb0aa23362736c34b0f8539ae0b48b529cd31b643124e678a4612ec661812b0bdd12de25b86c90ea9221e33b8e2290b7216c443446b8bde11ac2f64e6583a60ab2731c86d1179100e01e8429080610aa730c67f18a5397e37087b89c33386459d4e5d8dc218aa72dc34b1cb30c6472bc173073139562c08ab69ca704ec0824e51801a235a727c84f0845393600689309c9733ec2f644b58b0a12d2258c68d176d007625885ee8003007400d800101d1023e04785049c931e743498566985b16f446f8c2c9c8f1edc3da86f712e539162da85049c872bc43838aee9c832fb42068762987330e43e04e3f8332089a71ecb8716822d5a71dc5631c5938e654e834714d538de2a88dde9c6b0f543154e338a9a3772718c70d152538be57e870715f538b63498798970f165c5c34e2b8ac63772714c54d089d389e0b583989c4b003c00580369c4700f42154e218cf6189a367c6cf09721d5270fcb410f6938760df8cc09c371c7c324486990d2253270cc5830afe2d4270bc57f09693856548867d1525384e25d853d0bd1100e1e284029c2312ec38387549c1f15143cc441b93fe271c5a94419883610642f444b5896a17a2706c70715c5132e60d84ca9c1709c41cb4e0981960aba703c271135d38160df88f09c07) (ReplayFast.packedGroup 6 0xa401382d50d8618aa16ac009000e001407488d706b63c5421589331a3e3c7c4b882d5002e09c43ab8705124e125646d8efa8857002400380050f1e14643c08f1b12aa134c4e84395804a009c75b42d58012001c0028029004e18ac3758efa83d3006400387d50fae3bb4397815f03ba0ad20b3c01905aa1a4477740e98032009401380a1859e0a42011c6eb1e3100664ae80250012001c0028027003224c4074899302ce2624149802312ca3c644218efa804700240028007072a23cc0b38989014225a400c89310046146478a835b03d21e3c49583f3968e2d6a1cac167131203a44c98029004e0e4e33d862883d300240038005003224c40b3898906b603a44c980a100463c4c4b88969004e1f743fb88030fd624ec4c2899f0dd6388464688f30be62d943e941678012001c00280191dfd052665c850681d3008c28c8f150012001c002801912623c4c4b888010cd21e3c074898512d202844958b47053a0094013829105260c5449b884d072e09c44b282e711fa03044cd854312f20024003800500323be2074c009000e001400c89311e2625c440080a10046146478a8025004e19a414882930f1e0c5449b884d072e0e64138817312ca0b9c4b040a18012001c002801912623c4c4b88969068e231c5c88efa8033008c28c8f151e2625c44b480250012001c002802705220a4c17482eb0f2a0c5446b88fd0292005c1388019068a0d1c1a8866f118e267c4c28b9102e6201449d87d7073e3ca42d88e4b118500660048007000a052400b8025004e0a4417588fd05d2235c14983150046146478a8f1312e200644cd84d30a9615344bc898512ea2f340b98805007a12ec1cc88bf118621d469f8cfb01da3d4421540199e2625c40048007000a0094013829105d2235c0a4801704e20bac47e8293062a008c28c8f1512d2256c4a9801901820a7445388a9114a2fe4622885f117e0e541cb817302ce1fec4c2893b0aba3a1475f8975179a00f41f98c8303e603a424a81b70376028441c4149801200140038025004e0a4417588fd00461e541498f1512d225740f4899f072624ec197814912fa3cac4c28e851172163c3d98787108505260128027052600140038009072624ec197896d12d23c4c4b8835105220bac47e82e911ae0c5401185191e2a256c4a984d30a9615344bc898512ea1fc40b9803d1cfe22fc45e88bb10ea2294436894f01d603b414d814905fa125c05c80a3037620ea1c9c009000a001c1c9899b09a63b621c9c393004616d476d898487273c4c4b887e512d20d440048005000e0094013829105d623f414983150046146478a81c7128e253445b884d073205cc4c2854b195225f20f4c023004a009c14887951e2625c44b480570012001c00281e9068a0d1c46387d51a3a1f5c77687210452056c18941e98012001400381e90726266a0f4c009000a001c76688f3004a009c14882eb11fa0ba446b80230a323c54789897112d207a44c2855d071a25d20f4c009000a001c76688f312d20094013829105d2235c0df8f1505d623f406082a1114a22fc4548c4505260c5401185191e2625c40b98395073203ac3fe81e912763c942d88d4516cb1c0c5b24ecd804a009c14880230f2e00a431489891d9a26142aa878712f13b364b48f150046009401382911da625f40048005000e0bac47e80c10f2a3bc469e88bf05260c54789897102e60e643fe893b1d9a34ca778c34517e13b4e0048005000e0e4e26983931d8a25e2621c947018222941504b91804a009c2d6c32f0525008e789897112d200940048007000a009c0118347118e2e44149832f127616b476c4b918012001c00280231e9e19be4b48f1312e20d444cf88111885008e78a8f1312e225a402b8055004a00240038005004e008c3ee8291052619bc4cb82e911ae2e4449d83430ffa1fec3f289851326267c6268ef51a3a23cc5b2870316f23a3e2e58ef0972300240028007004a009c78a8023052219bc4cb82eb11fa0a4c18a8f1312e225a45c889850fe220144cf8993072633dc4be8e8f1d9b16c47924b91804a009c78a80230012001400382910cde265c17587dd1e2625c402a8b91002e1fbc4cf88b90b1e171430887d702a6061a5c8c66f132e3a1401280271e2a008c0048005000e0a4417588fd05d2235c3ee8969189a3bd447981bf05362d9445388a90e062d8442f8b91133e23c449386db1da52e461c98d4512fa16c44fac521195119be78a80231e2625c44018f1b1309008e7898971004a00240038005004e008c45388a516c222fc337899705220a4c17482eb062a235c47e8399072e09c40b98993130a2e444118ef5001200140038c4d11e60094013829312ba00a431d89f512f21e143c3893b1312210c65249f5801200140038c4d11e6134c4be83f90f321a6448b466f805200940048007000a009c149877d0efe1e0449d898912aa27d43d8862a804725a40048007000a0a7414d8023117e24bc780893112d200a40128009000e001401382910efa24ec7a9896105ce235c337878f0efe3c5c4c489171d9a18a2337c66f06b626227a9c9690012001c00280c10f02266c26989549e0325a414e80250012001c002802705220bac47e80c11e013d4627485f0804725a414e80b71e2625c401280230012001c002802705260c541cc816501fa23f406080050012)) (q (ReplayFast.packedGroup 6 0x138c270893e9d6312140a0806093073a542d08983131a3ab619887b49d2b1edc3d9833313193a464b883410f6d3a3e0e7864a9d0b176c725c36f0fad391e4068e3d8e7a0db43ea4e2590262fca70fc9df001a002c007893e9bcf192c324840503ae00e26ecc0ad016604826e1c09b182936e64ed800d001e002c47e4d51897215fc24a4ca182e2160c2f64c69855a0ac40ae80d49853113c758844a98231f5c60a82b497eb2f3414d829d037e030451349ad84e220144d64bcd96b62b3a5e2c43f17fd25a64058968977f09bc5a94b8989aa32c2002c00517112ea60028eac9723001474a4b87800a2fd25c1c0051d792d960028e1e96af00146ec4391800a0e425aac0051d212d060028e46966f001471e49d1800a2d5a4e5c0051c490cf6002833c935300146a8406f800a01ba3b5c0050ed5267e0028db880db00140364035800a00d2038c00500e100de00280368073001401c4997800a272a4c9c005166d1bee00286fa930700144c146df800a1b7a448c0051121263e0028c28931b00146084989800a2ea24c2c005135125f60028bc492f300145df4973800a25ca4bac005170501860028060910b00144424971800a2d024b6c00516a925a60458087194125960a08135061d258624183ea92bb1c146fb48b988ea118243cc23f05051fde099811e8b3720743d943b7800a00dc01a8879056200142cd880d103624c419c806d00de1fdc1c483b711721ee2334c237044d123e0028668876f21e419c828d000a21e42cd881b1262123c19c806f11620914147877f11da06bc5fa8281026e0eda3fbc00510f2166c40d8931067222c414788b90f72150c75381310fed22e645c859312a71e044aa4879800a166c4108939101a24a440d89310fba123c00b833900de0adc17082e3059a0ea446b88fd127e19d429f878f1256253c4a988c710f20c2c3dc85431b1121e60028c0b00da22c443c813502420c2c4b982370525254e002803700720d5459e89570e0619444794879827e3b3c05a459b800a123c19c806f0b3621e4170828104821ed243cc0050b36123c19c806f11622ebc3da85430482121414080610dfa04fc0d782948b370ce43db80050672254c1e088b110f2387c247806d0f6a2fd424286fd048a0a542cd80f5016231244adcef912a9166e0c4859b0169254e0028339116221e417289310fee1ed246dc33902761eda43ccb871171210e09d8188907704d4090448f800a22c45df88b88297123c0a547f797ea14522a1c54312621b8428a46698e061c344e588f28a8700144588b4106821ba42a188070cd119be147829305d206ca2a1c005006a00dc5c9893f11622d041a086db002e1b9c37486e10d8601b403780331252150c1c3895105061fbc1a8866f051e0a3409f813103661edc60582051032231c329868b0d3e24e447989170e1a12ec68d466f800a0d0400b88ed007200cc03882eb05d223f446b81b304e219b414980b3027e0fbc3db88190f2a24e426784471d06245c4608d1f18e519a63db8973117117ce2da851b1a19150e1a0851512620b9440d87b7027e0a3a28ac77f11d9125e1d48c0a8677001419d44958b6a17a2215c80b0f650e560c386128677208419d40e78182039a1c9c6991e610d6e2ae8ddc85af1a6c3d140238e6a3bda00cc7310fa9002640487d4800f055c06a40058012001c0028c6900320b4c011416782ce077216ac253077d07a611386ba82cf09847a14079816e21e202ac8090fad008e49880231e0900a640d879a804f1cdc2ea87da804b09541414023805200240038005004e01540128931004624ec3f98993072600240038005004a24c402a802312761fcc4c987f712a2059c00c87df133e0dac3ee81e8804700240038005004a24c402a802705aa264c01186eb1c4201e478e895080f30b544c987dd0032200c3f58985133e3bcc0f4837b06fa01e216ac7dd00320024003800510021f9c3ff8951133e261467e836b1d1e17342e487d504c20ab415a82d701a9048e697850681d3097c0ee405987f23ad202ac055132e009600c8025004e0b4c14840558012001c00280551df5015e49e88bc80ab01541a2839505aa263401380290c5219fc4ba8009000e001433d801701d2235c78a835b00323c5c3c78937109a015c4cf836b1c1625c202bc009000e001478a835b05aa263401380290c5219fc4ba8f170f1e24ac4a788db131e01541a2867b1e76005a02ac029004e0b544c6862b0d8618a433f89750012001c002867b002e03a446b835b00aa1c0c77d8f150012001c0028f170f1e24cc68f875704e23c4c4a840558012001c0028efb05aa263401380290c5219fc02b805512da18ac36189750012001c002867b002e03a446b8f1506b6009446d8f17131e1e3c499892b1a3e253c09180590521048e3ed87d51d1e20344c28de712e101660048007000a005c00c899f0e0e0b342f940578032002403b81d90ca20ad428a840e80ab0154014802705aa263431586290cf6015c02c830d02460cbc37f41238012001c002849480ab00a401382d5131a18ac314867b0012001c00280e911ae3c541ad84970a861f6c4cf842b1266347c02a84950d8600240038005002e015c02c898f0dfe1c1c194875704e225c202ac00500aa048c26a8efc8be7344c4b84543804a009c149449780aa00142bb8dc285ab) (q (ReplayFast.packedGroup 6 0x93c5eb82df1eb1093e12781d704cf135c5d6424f8a8a156c64489fd19b6019c035864d081e004c06a8b92846701ec32989dd03ea280464489fd19b627a433b8a0519a2284414b826700d201ac127870317da192c0ed8015081e1514119426789ea27e42da856a849f277403d81f5140232244fe8cdb13d219dc5028cd1142213d44fc87e30f7e251c45b82330a32156c2a289db195227c2119c9dd00f607d45008c8913fa336c4f48677140a194c5eb82eb1eb107d664489fd0cca199c5048cdb13d101ee66e81f509e232244fe89dd03ea01ec500867d04660fc432487030c9a15144f88cdb13d21e9427a89f900d2014402986250c5206540ed8267140a1bfc6c08731142108ce4ee81f500f6280464489fd0cfa15144f884f513f2336c4f48cef13b614f401e8233140a334450885b5049e109c1ea8629033a099c4ef82bf1b8a23ac45b8bf9128e07c44d281b51795099e64489fd0cfa1894133876104db0b4c3cd4267991227f466d806b1e4a2fb2127c4f513f216d4636423393ba07d403d8a01191227f433e854513e213d44fc8cdb13d233bc4ed853d007a01a4033806b0ff212ec21488cb1a7e253c48e8cf50eaa27943818bed0c96103c009801501aa076c5fd8cb7068a30c4508407b8a8a27c427a89f9191227f466d89e919de276c29e803d07f208cc50284bb113e01ea119cc8913fa336c4f4854513e20fe467789db01160224346823313ca2094258879b0ef2277c15b8703037e030431e8f27121d08ce64489fd0d1a336c4f483f919de276c01e84f513f2022c0448173058a08cc508880f0f361de43818637121a31147ab8caa846713d44fc87fd02e60fe429e85b5084a23d464385ec83eb32244fe89dd03ea2f5c50082331a822812119c4f513f232244fe8cdb13d233bc4ed853d007a12ec03d8d3f1c4610a41ea8c3f0ad501ee27a89f909761fe447b891d19ea31dc3aa89e504ce09b438184f513f21fe44d0807b12b21c343878a111c26204c79c41f593ba33bc4ed8c8913fa336c4f482b704661a345028ce909ea27e425d87f90a7a00f403d895903e908ce15b84f513f232244fe8cdb13d2277467789db0a7a00f403d89591eb228143fc84bb05ca27940fac17304e233d448e8923124a225469f8cfb109a07cc0fa8e23085217c42f7839f073a05b4127823308de3a627accc8913fa022c044806900d633dc7ac89e5104a2eac3bd87790db21d227acca1109ea27e43f182b713ba32244fe8cdb13d2276c01e817305a6277c7ab8871129e39cc0e34f5789ea27e464489fd19b627a429e80eb018215aa7aac8251be13d4e0cb81b291670cbc3dc431f91660c7a7a8cbd9007d149627a89f90a6214942b589ec9e9f07241564ca7994e32c27a6c2c70f1d321e27a8c8713f13d0e4068bae9e57137c26e88b084e7161c1394cd1901e3342468c72711a10fae27d84d707d53ca665e87c69e4b135c2074f1f8ab639aa238c47108da17c200ec5b900393c7626d8cb09c8b146c7224f1b832a06ca782c2b90cb606fc31c890f115630726d1c8e9128d33c63838da31a59329e27184e11161215636d87b283ef0d443f888ef116e213447b894703ed20ae45b8f4c8bc31564611456b89a627c227ac5e10ad6208c50484f519c1178678d838b0ad613d450685e119e228422f0c56b194e21544f684f50116021c033806b0f7a20ac2aa860f1e0a13542f04f0590aa3c1278dc56b13ca13d4506882719b915ae42a89ed09ea28342b5855519b93c6633a89dc9e2f0b7c3cf4bbf84d22efa668c08b01121c9c6684c8b8cfa1e6a636c42511952e5e1c38199062516fe05f85bf0a0925a633b8631807a0b14318485589ea32d22abc0b505250c6e18d839689eb13d440c855389de282227ac56b18da282427a8b9713b6155c67944f589ea31b4504896914223c5c045808710aa184c2d8856b0a321bac3708a0514061f9c64f8947125e154a27acc6d09e92cd63408b3498db3c5c045808710aa184c2d8856b0a32152c2aa855d13e227a43db8c6d1402317c4758b611e32322c4fe4f1987f234643708a051406197c66b4c6d98da27f433e879b050e18a41e6876292d32154034806700d625a278bc8550f653c561a88b5c9e27134c6794f0589a627b22a9c7810f1e27b4339855313d13c06148809311213bfe40587b69dfb0ad40fc82ae9df304741884ebf8a5237da68bcb611292269267fc17319fd340e32f8ebe92d325a46584c878b02321a5d6c4d91161151e082810301260362277c06900ce01ac3c08b8913d90f6e27783db140219fc5d68cf287b713f477e8d030a8e24ac68b84ef1df227a41ed8cf29df3212462f43db8c5e13f41ed868f07ca281461f870d08d1151e2a38d178a3e321a2a3cd0309fa3bf477c8089010e1dfc3c7878113fa1df415b89ed141a151c4f283390782207c502870d1a620fe468b8c3e9dfb18bc045808500d6194c3318efb13d1340e2da89f9010e16c40458d030c1d3bee2268eab089d3be63ee87e90ad627e277ac69b1de70b743cd4ef1865e0c2a777c6c50d513bb65288a851c0a29f2731c2b101d20aba4ddc3471376398c17d4ed3844a1afa09ec291051a04f47694edb851a0cae195832d00c13b66148828d0c4e18a409e84831da7091c0304ecf8d162ef2766c2e905d6011a75fc52b1bed3af63c18a5e9d6f) (ReplayFast.packedGroup 6 0x13c158864d134a192a75fcebf0fe61fd45784ebf95e61fe458b4eb38f02299a6c7c1611b1d3abe1a88355153636b4541459d84c2076a2ccc04f0b3216740304e998f0e2b12748c01117260b4c04989c49cff148c62f4e798f8e396e65e863898c31c347948c609cb31fbc720c3510f8d38fe35f86b904ba089a70bc0d702c5231e027800d0016003c4634e13868e0af46834e11809e16542cb8ba916c9365e0278e910f65352e027881b166d351e486885f0a4616d462f4d438b6a344269ac1bf0cce18ea16bc2ef104a0b5a697c3f90a560e846978508879f12841e784609a331a2c32540cf819e0ad2681c1a31b7933ce39e87da9413055c5044ce18cf6192a66ec67f0c95336e08b8310996f1cb43e942a386aa0a8a65ac4cd0c1932b668f8756994f05ac2594c8984121aaa637c1cb0405313e38b8f04988f117c2074c41809e1a64264855d1e5e183417882ef008e3acc22683c917ed28460ae837e941b016c2d74a098132047a502c2bb068e154a501c6590caa2ab2500c04f00162e424fec6370cb6195452449f99caa2b6a4f8c49908e6133a4f6c1cd055927a616e8313033207724f2c37b13b9278e2ec89df8e6e1f4a4eec7390fa90f6628d865507f20f6425d8e7918bd276e13187429397013c006800f001624ea4d2c15d16f526861308069809e01a21c6c52b0719258e15d8f148a4b19f429247418fda337239fc04f026201822d5c73f00ee1d022d3c5a700ba16aa1c6c2b9071925660188eae8cc7198c75f48e58e0a340a458c7f11cb519a63f88e7e8aa71ff472c45259cc2390220dc98b083511be3fd846e89eb148c799431d90020c72200c52f1c2d0f6e1e384008743197c76b439f8e2e1f020a5c0830295099e398865083ef096471f408b832e19a2044c04f001a002c00788f2810f013c006800b001e2542042c96300f5001e04c800680f7013c005800f001a265a035c04f189d01a600689ca80cf2b145908e4515ad014e16f8e7680a30ca43db404f8aa632244fe83a113d21a4c02789e51a9601ea027c39f13ba013c65382b913bd013e64489fd074227a4028804f13ca352c69a4051941233cc02789e500a22824329852509ea27e464489fd074227a43478a050ffe1e3c495894f00a633846208f4280a7282464489fd074227a433f8a0109ea27e43478a050ffe01a40358a110e8e1c340298cb709a627c466e89a514062834620895880a70e844f48a1100d601a4033843f07b63c744f8405194120e844f48c8913fa014450881f709ea27e478989f10b6a1fa42928c8913fa18944588c4713421e3c5028d97140501465048f13009e279464489fd074227a427a808b0112021c042805100a6099c2278625188e268437f8f4306723104406856905c60f0203dc07b141922c664489fd0c4a18a462381af1e322812133c3a113d232240fb89fc809f013c29288b104ce27b2458c04f195907de1f28cf280f701ec36183a113d232244fe86250f0a0f944f6404f916232244fe83a113d2336c4f68c6f13e207dc73b804f13b507de4f882eb13b632244fe83a113d2336c4f6804f996a32244fe83a113d2336c4f6804f13be149427a89f900d2019c68c8a05100a07dc50888070f6e0c5419785eb13c61f5c1a385b111c907de06081730b6a07dc7224d3599b6350a292c3a113d232244fe84f513f214945048cdb13da146c29989f113b60bac66548b1874227a464489fd116214642928a0905a626ca458cca71a8e099e64489fd074227a41f28a091162099c31548b1991227f41d089e907ca13d44fc8803188e281426c84d7116206a431486530d2e19fc3c789dd140224cc1388d1f1a69351e6538cb69a6b1b0c4d08d350ead329e64489fd074227a466d82d31cee329c0f8c0110352224203cc875112a03ac03c81f0990b076c3264bad87f2108c23488ca87430e8420b8053175a005464283e8975b0e8420b8053079a2eb41f44d418d023a92677c3cd07d130fe40d87b289df19f45da43a1991227f42778629074230fc4f84be18aa2224a1d0c4ef082e32244fe84f513f2014402984fd0742280431286c3188e26845028a030dfe12ec6a08d1513ba19dc5f0880719de1e64673c0e10acd2f8650284f513f228445f08ce69a8313bc1d08a0109fa105c6778cb699cf1c1c6738cdc99df32244fe862900d6136426b840f116206543264cb799e628221d0c62f09de32244fe84f513f201a4028806b00a618943618c471342281450186ff0e8612ec32f87051dae32ec48e87550fba1ffc4028be114122794027879b0faa0e843db44ef991227f43298c6f13e213bc504868d0d2a19f44ee8a0119de32da653c06900ce01ac6534cef89ea27e450284bb00a2014c36189a114061bfc76b8d4b1976279448e880519e9099e64489fd0352099a674c3d308c133762da8c9e934332244fe86c30dc22682668c375055932de034806700d618ac0d48ca699572e7c6184c8781960b441584c47991227f436186eb134130fe0d48f2a9797224478080111cc5268603d8a0c92b332244fe806900a21b8435d8e5f0c56065c194822680f701ec6a3489f8d1a2e722b5c6771c2111be18c8edc80f71df4504807b073f32244fe869501120214127c1af188d08ce0d781f585c20a3203dccdd13ba01ec0fa8a010ca632244fe8cdb13d219dc502823313be))))) (q (q (q (ReplayFast.packedGroup 6 0x2bdc5598ac7161a1604675502396362c1c4238b0ea03f004405a901f0525408658383f9155923965598b1b162a2c344728a30a03f0c040cd81df054a2f2a74cd00111663a6280ed01516361f8c57850158fc2405280cc07700ea406480dcdad070d40661af882f1bbd405e57b8ac70a362b6280ac7f915ed402e58d87e5152d3da626a81f91ed2170c8058ff49ed33da47facff520271df4808c7851585403e5608781162d0c1e26d862103f200541f4864508ea3b4c2bd85ab060e190c0cd500d95aa16d4579500b8f721ecc19488309ff33da47fc50098b6a2baa803c28d05260b9c05a4ff9a0023fe20fcc077002a0dd42ea8f6903f2401c34986210cfa1a540ef84d503360fa418384750af5401e26a85d51ed240168008e999d322c02801c7fb0ff22a3a800c7830f0a2aea7ffcfff200228742938ab8a003146c2908a229fff2b2c55a8533143d3ff657e8ffb8f0e2b027fbc78515693da67f884551ed13fc62bd83030f7107e626a8ff10c4217541ba80771fee31540fc869703be066c1838ffb0af507e6310801507d21a9423a857b060e0c0c0fc4ff78c4217541b2837500ee1f3441984db0c8a10fc21e867f0d2e0f8c30781df03360c0410c8061026e0a4a7facb1d0f022b12322c621002a0fa423a847b0af612b418384130c8a066a7f8c5d51fea0c0c7f8857a9feb17547fa8c550d4213547fb4ffb894a1f4a75fcebf16322c743ff8af49ff33fbc58e4ff7834230bc2bd830703f30a340fc819a9feb175400a87cd1fe23fce26a83ef07da11ec21884ac9fe313546174fef8efe2c027f6caff0f062c727f5c33300c13fa62e381530c1d10ee21d8fe788f60fa27f2c02f05353f8e3c188ec933f018422d899e8dbf1aec36e86df19b70cac66d4fe182ba055c1894fdf84be0e1a7eec4d515d13f6e0828dab00913a364888906930b208474689849fb306f438c86389f8700347e14fd78eee1dc412882350d2209fa7eac0611f2a3e5a637c1a118dd3f4e26a8a5a9fa31cc43ed4fc983963f2273dc68103461d8a0b8c17102e639ea653cca707393f3e340864a9c1720041638e0a80131cbc0044fcd8a7214d450d4fcb934219327e4c6810c993f1e3bf8b028fe71fcc58d4fc58f0e2b1a7e1c00b001e24a21b3c36900d60b341b38a0105613f0654e880116353efe3bc8771048209fa7dec45f1c7d3226644830a9f770b3c69d4fb9801e002c006899a97b70b3c5ed4fb79006021a656c6c719590cde19b8188985714fc33a8c2b1f013ed609f80b49f670814101823d05053ec639b87da9f5f0b3c4f64fad912202d402d81b296e70b2c01e8b730f1d3eae11e82809f53126c2074fa783520a427d2c1d906f60ab27d1c0490aca04027d0c049020530ae615878e8c17012408080fb0c1615927cfcb0d149e34545814f9d86ea1f6a7cdc48510363e6c1de813b00c208ec1854f9b890a0904030813506193e661b787d48cc71c5c3314f97815e0a3a7cac337066a01827c9c6c1136207da7c8c4e109c623ca7c7c0e1112e158c3514d8b8662362a7c6c69f0ab20b743cf4ea3859e04f2161c2c314320af450a42c385920b0c52946178c2e3a8c3064f8b98d2072401b498f931e1bc42d1c7b50f66168c5d44f8983360a3411c822a9f0f1a240144f81900a3e027c2c1a30c51211e38b884711e12d5e40d8b569f071b8c33e8bed0c960f3c0cc86c09f0309c47414f7f83420a327bec7b70f661bc63788ba89bd7192c6f5864c9823011c2234221844200324d7c345068e296415682cf05a228f450f8c1104e2202c4d78aca9ef7069419f82929ef3066411580771b7a3dde328864b0cfe103a7bac73d0fa93dce0eb81c90d4936fe7b9833f068236fa7b9c2931eda13cc5c387b89ee3134c26a8ac89edf0c440ac81209edb02cc1494325864e0c940304f6b8cfe02127b4c7b91ecf0ccc19880609ecb1edc3d98333170d36fe0308b871b7d3d8e5be86bb12da091c23c87009ec3202474a4983903a260a758c2b9036e3072027c04f1d613b360278ecc827b013c09e4edb809e3b6a4c1c04f13053a560278e949db3013c76c4f0b809e3c2a19dc04f0675001602780049753013c5d44b91809e2e425c3c04f170d2e0e0278b8296cb013c5b24b57809e2d5a1c8c04f07212d560278b549683013c5a04b37809e2cda4e8c04f13a10cf6027833c9353013c4d4499f809e267a006c04f0019002e027800a801f013c0074993809e264a37dc04f0df51b7e02786de931f013c4c7498d809e26324c4c04f1311261602789849803013c600497d809e25f24bcc04f12f125ce0278972833f013c0cf4975809e25d2023c04f008d010e027804296f7013c5bd4061809e0182442c04f110925c6027897092db013c4b64f5f86220c2c41dc15910753d7602780690016003c00680390c9d1b6e36d86bc9eb704e475c4f59809e2ea43da8f57848a0a4a726c04f001e393259cc04f0baa175c59c4f398faa268415a4f33809e06bc7528629090604f2795cb1b06a22a5a794ca5d037e2bb2613c35105392846386865f184d1846308861508fa133221ac5c918321f4c131837f1422054c28b84350c29034e26f80d28657013c1954f25809e1a2422484450ac6011a78cc04f12e21aea78ac04f06660cc4181806112e6116c2bd4e51809e003c7284f13809e2ea43758d54934b) (ReplayFast.packedGroup 6 0xe3450b5069957e2ad452b8a9f157a287474c8ac0a0cf138427190659276418e3c28954a0bf07e482f506195162a1c54983a1152d417e27084e312b50a9e03a88fb206503f607e82a7020941763c28ac6a0b307e482c84e109c640ec036837ea0b701dc1bf50598a2a18840fc837d09c6415c7f7857a8a2b135428a505791f60f2c038443188624152416c82d1cd941561e4840e8133026406a504b96261c5c5855003a0062a5c3fe8af0939b0b9c147451583f230bc4e690051fe21ecc3e785151032415228ac9cd185e401482581f920ae145419487b88a2b3fc43d987cf206620c42e18514a0af273461790051fe21ecc3e781f9103a415627084db09c61daa796c68b1e59414e2978acaa0a300d47314515801e002c28a8e4ca09f06fc5a6504595120af452b49cd985e40cc0fc904b200a27341c28c3f209127366179033209a2734822857aa09b13842718070939b003c00589cd07dd412e0fc903aa0933694823c7870f022bfa822c7cf0f651f7e3ef8b1f0fc22c5a7f6c0951fd9410658c8a9b100a2bd281dc4e109c601ba80ed01d16422c643f68af4a04b017402f83429fd32c8458c87ef15351fce5588b1316162b5c58c8a2f1d3229a23efc7df0fe53a660608d2e916309c4548482d9bf222c21b4c783164107e626a81f9002a0da44168621133e3814006811b02c215ec47d845b044a0fa435d867f0d1e1d1a702c25f1b97087c0cd499f86ee0de4006482d9d320da235bc7e1201510f65218af915f6297c1cf8cbd1c090e0655f8a5715122aec5608abd14761c1c782436983f240ec21e8431087e194c82086210cfe1a5c1f186930d1e409447d9043001a3fa40b09043001a05741a28517164a1adc3a386bb03320da41c0903d1d7e20b44198947125e3e5414682b70f1e267c5614369964a05741a28369056220c415b87b31d7e20b44198947129a24bc426878f162e292c5408a99163a09c46e548338f861f04183870d1be51ade821800d1fe60dbc0ef819b0d6e1f4c1d18832a087098c12d86baa08307e481d8431087e00541f78c2f206601748128011001a047c131857b2082136c6dd85df20863ba41c08c0910324012821d0050f6620740d086a0a083004408f857b0f9e1ecc802503f94663e0450a503b802a0fb41f4862108ea4096812903382c205642bd5025801a01ac12d819a9fe70df41bd800c9fdb04c408f4f2980b608aa595cb2b155e2b542918af28c8b191458f9033164107e626a81f891430e84414c905114107e600a8fed0c4207e422a8e751051267e3c28b1c90533fd41d1cba90f710aae7948a4083f33fb431081f900ee01d400a80111fe60e241c2903b105239d416c805d00be047c2bd85b10b9e170c25586b90456066c0da82ab187e1a4c34a80490d1a194c146902b203a0e8c28c9023133e1e14808cabf108e2af24cfd02515b120a60fc8fed00ea01dc7f98389070a18841a2899f105212ac35c901107c63fd481ec97d0f7140e67ca9037859a0a32808c01507d23dcc81c4829a07601dc03a80150022136c2bd811f00ba016c099812f07d210fc21e86970c1e0a043dc8b25105220b41e09037056e404458e895716314046592900f12ae404281dc62100ee00546ce867f03ae0fa481cc19b00be08aa4cfc07503f201dc7f983851fda188400a8011068a194c347867b12f20fa402e805f023e15ec2d885cf0b8612ac592899f105a08ac32287c30336251c0da88b7206e211c5558c5f15a140ce3fa8af69ff31e0455f43a38746040c0f84ff39fda18840fc8075002232047f7c11f026204cc1494fed83f201dc03a801500220fbc61783ed00ba10fc08f8c8107120e147f68bb1103640127f6c1f900ee01d46178011002a0fbc02e811f19020e147fa8fc78f720e943d94c818baa15ea0fcc4d503f10e0e1fc82bf07051a7657d8acd15f2320455346859fda1df47f746458c8a40e458e46458fbe1fa457a41f983f2005432286990d1a0fb2322c1f9002a1a14347867b07d211d476986450d3a16c42e788b3105a40dc8098b1d15622b5c3318b12905b2c7c3bbc781158d1a760fc86850c8a005434783e908ea017431080110af60c0c81946458d1e175439684db0c891a160fc8077002a194c1f78c2f07da017402f847b1da61a1434e8ff31ff2170c25585770eee065c4598311064620b23bbc4ab00ee004481985b10602066c0da81df06be09fc3bb87dd1f8e2c8c588884716113fce2ea872d1fe53f1e7e38b1ea0731f8c579482d84fe20b43bb5037961240d63c08abca06701dc03a828d052602d43a982d1070d07e626a81f89eff0ba47bf502b956240ac58c503185d20a32817c783160540265908ad70b6a2bd27b4d009159937ce57685b5159d0c1e58d8ad30b6a2bc20fccf6903f2005474c86930c420fa4183805d08ea173c2e18ed3116637ca816c3f915a123964728ad8a03f2c345498aed159e29145828a270e8240666fc8f809be716c434986950cfa01dc329901f203214643cb90291be62ac4815cb2115ae2c4c57a8b0b202b351c1d04df38ca61a4c33e9029202a37ca814d02715a537ce03b8ff71be6066c180828ca04f2c6c5838b0f20421c5c6984df38d2a19f434983450ca606d40ef835f204640943e18947129622dc67d85031be60fe44238aaa9be719f45498aed157a37cc2c08cc2a04b)) (q (ReplayFast.packedGroup 6 0x213c424884d21be0b0c17381fd0f0200ec54f8c2515810b0e16190e114e62b4c5458a1f135e395a870d0e121c72ab45158a652042320a870ce7d0f022a7c55e8f211439437e53b8a8f14ba0d1c17c50dd8f723de61f18ba884631d7411887549c0f287451d8e071511237626a8ff48a5b14b456a8ac30a4228b2296c8dd156a14b450e46438bae01cc03a862109aa136c27187db00da1d0c33f864307d2066c02f8f789cfb295452e8a59097639f286dcb611a692f365398a5915160d1c5e650d994aa317c5304e7d94aa39f453050d783a60ad23fac7f51395435655e8ab5157239fc54f50d395de2d3457650d19b7a40ea867c0ab201527de6ed89f6a19b2b2c2c08ab4a19741e47e38b91001942fe85f8a56916322c452150c9859e42ba863c4d52091431603d8dbb132d430e22d8ba8a183024c01a50bf868e2a2285ec58115d9047e08f8221095615ea5c8c6b904ba1afa10bc739042d0b6e0398746839b15ec307814f023d02665c881cd055a0ad416d8098a17706ac14650b9894a23ea85bca6d06a22942434c86905f5086e10d86be8233055c08c82b5033201b285acad71616317c55850b3868e29a2858c2b5055a0b446e150af855e0ab401a81d3140142b61aa8a569723002c5c88069056942ae5798a2d0a662b0a854c35514cd429e541835514d1429653c834b1521428e541834b1535428638b8d12a13f29f41a58a94a133164c5fb50879fc61f0465e90869fc73f8c38687071609421e3e089491a3e1d745838aad11a62b4a7f1cb070e2e2c3a1f7c2e5051d03a627080e881fb170c25640e981d2120407e83ef0c4242621f7c0e9090213541f740fd89c203f279ec13f20b108e61b88f3c83f3087435f40fd81d207e427c80fd090208e43109058847303a47f181f981d203f45fb8bff0c421a3c0fc908704714276821821d21271aec35f845d0e8d421e2c78ff4a1072c7c5888a4b16122c5c8418a66847312046158edb0b5e00141d4883083f303a45fb8bff0d1e1a5c33f862101fa120432984db03f208e42c88061135b08742b886be83f30ddc1b28285090207e42c8806109c60cac124895b8432256a0fcc37506ca138c2b981f88b17086449841f9964a12041958c2b0622018410c9085210e24c207ec0e9090207e431084e12132162c07e81f920861884074848109aa15c45ff86b90d7e19fc3478747209a26b410d80610b22424a84dc7dd0c8a26248465093a07230ac41890928b1707e431080e9090213842c5909989aa39d284bcc371f0142564098c488b1703f4074848109c242542c8858b00c2138c2b886bf0436256a84ac4d501fa07e431080e9090208e24a9c00d12a6393211cc57118561ae435f85af00c21f3411c8ba4a12738442d7509190362622846d08d211e2bc43f78a8ea11f1fb43f88a96a11b2bdc58d880515391f9e3f587e7152d3fa62c8806081fb138407e46b78d6e3fa2844cabf21122b1a845c293051a0b4405a5089873e2af2615c13f02820a4a4d6c075135903f626a80fc978b2c4c5588ad716160e8458c444384c61f4a07ec1f90c4203a4240865317fe2f1473a84430cfe1a5c34780fd1fea163c615898912fa0ea414650778f0229c2615c8310009237629c851f143d03f62408e750afa0f5426d907712e6163c59280fd05924214615809f210e2b0c5888a4b1612299c58b84ed11ba413a615d085164a138c61590878cae1e044998abf15822af451d8a5716c2413a164c80d131103f62c7859712e612041be836b0316138c84280fd016a2ea4168828c81fb0d1407e82c8a10b3dec3c0907d95e62c5c4028a989ef72b0455c880515110b261648c2b9ef624c2164c78115822ae451d8a1d15120b246155077890239d47fa506585a20a420fcc4d503f1417e82f8af50fe22a6a82fc7e50fc62a3a7f1c5930d0926b603b83888a2b00347f1430195062bd45348a9b16162c644d68a4c83f303a42708bf681d303a40fc851520ee397c19883330602018423a86bea0b30cac1494f119e2223b2153c6990d121d1a0fcc4d501d20a9c0fc84e11f8e0f8c27190651752397a7f8c4e300d93f1e83c8fc707d10a9e0fc80e909aa30bc81982a7209a30bc00783ef1f8f017c71f42a784c61ae2074c1f90a2a0a9c7e3903b01d21ecc3dc833106660ca4030847507c60f7c2718ff1006e00d42d887cf070e0ac43c9905881d313540fc85150c423f1c81d82a70ca6417c346867d0d2a138c83e80e92035420e8279081997a0e7a074c0e909c241fe01a8b92a0fb138c1ba8365209a021c70f800f139602247288927002e413c74dc2710ff61c143638e9aa0b3136c271893100e2416433d907aa0b324a44cd8927122e198c4794fc7a0b23f1c83b505da0ba2c82776ca7b1dda28d283dc74500f541ce8398ac68fbf1f7c5908b1d0fce2c6283cc47507960fa27f6d039059a11d41488fed0af541de0fc84d520cd2f3652c8bcd147941d65788aed15de29748278a40a0173e5414946b7a0161adc3fd8a9ca0e72acc28e8ad8a0e32b1c54f8ac1156a2af41fc8a10a0df2c545598b1b15b225745865059a0b207e48374d858f023612837c2a720760e124afcb1f16222abc56a8b09073e0fe465e8c7e800300044af506d962a1b1c58d505989aa07e482c87cf0f66419a834c7f30f0a41a2835ca6d14e629445378a7b146a) (q (ReplayFast.packedGroup 6 0x1a2450486890d3e42f4329811f07021e1c808d0a5087928265fd8e9d016e28240da8f1b0af642a42d88caf1f26408c8658fe320223a244a388b7197618e48698e45159d432e7e28b0298fb01dc63e509b8f062b3283ac78315d539f63868f04987f13542119004823f2e4435c8e3f0d7e138c1538075023d22b652f835508791db6812828c88471db4211859321c1108e3b680270d261a5433e868d0c4224b407483d50ca639d45ff907900ba30fc45687b30f721f7440c831509b637ec84d90bd084629bc53b8a7b1dda351c53944239fc634a44a3894d109a108c5838a4515263b7453044239a7e32ec83a842318fe23c473e902115a539f665d8d3f1cfa41140df83f9147942f65428b0d1636293c54e8dd714d5426e5fd8e9d016e28240da857b0b6241bc7f187bf128e22dc65d85050c722b3a3b6c4d50ed942165428b0d1636293c54e821314d51db601386930cfa1a34310892d01d239d45ff88ad00be01743498bff0c42421434990790d2a012433e868d0c42194c17290530522136c27180b50eda426c3c880f5077e0a041288253033640ea84dc2e5112e0ecc2a3815702053fb62b08ee88edb0b941488bfb0eda02dc0788fed1dd216c480e905d205637ec8148ff71b463a22842c05d204a414e2718710925b24b4013880709aa1ecc3da848117ee25cc1218e74a08b2aac8278a38925b1354496504195260d1c530492d925a40127e3ca791ef31e1c538492d81d2009c34686211cea1a54271892c9e07400c8204dfb9bf62a848298ab49cb7433456b4e03963216045784d25a17a2c2a496c05f00ba1c44812881305ca31243ea8291112203d478683be8e230a4c14682eb0169195e4088f02804f194c8638621004e195c2c9858f17fe19fc34b868f0e22426c4968b17163e2c243868a4b1502163c2408005106240e453381bf1cb62cf2496c58f0b261204002883109b640e459290770f022b1c55e8ac11476380c52b4711a18e009c32b859317fe1a3c34b867f082e163c2cb89730c420f5432982c909b62c94842892d139e281c5408b09162e292c5798a9915aa1c445338851867e0732388c271037e0ae41a3850d114e22a44528bf916c2217c45f81f318b23a0c015887d0c7221443888860925b0b242cb89730b2615f469290771bf20cfc0e68293013e24b26fccf4d023124b6496892b17822d1c2768abd1476143452b4b9f95e62abc58f8b2b15aa3f5c6188b9f18bd195e01390c70cae13545ff4d258f022a225d6c50d21b6229a286c1bf0a190736271908a82331e0451d4027a18e009c46e87b30f72073433d9045218e0734013811911ba1ecc3dc8f790fba03a44108fc70d0219ec18a8621175a2a045888b1f162e292c54c870704e20d2c689894d109a3b741cb8a67056e0abc14882ad1ee643025d6d0770eee1e0455f8a89158228ec1a587071c1637e468941cd804e046486388dd0f661ee47bc87dd0ca607346928af309aa2c7c5888aaf07aa194c561852f175a25e43314bad96121c5c5578653162e12ec5d690c989b62b52692cb1f0fba2084331c4db21ad07360138119218e23743d987b9039a3f1c7bc87dd0ca6411434889790eee1e045388a9f14762ae4544834b058e14ec692908888632a2c5498663150d07360138119218e23743d987b91ef21f74074881d10421a947e385ab20f20fa423d84db082603f40e6878114e242fc83841cd859e138c8648efd01923e2a08cd0c711ba1ee47bc80e9086219ec34081cd14962c5c19c87b9062a1ecc3ee8a9904e21354540907902321afc53382091375073621890c70d0219ec01388dd0f661ee47bc80e90ca60734822c339106107363dc83150f661f7441081cd1f8f0f9c5d44d9d8696382a0e6cd9d20f20fa47e3811921961ae402e847b0022171c38181cd0a321ddc8728781208a1e3a872c92b126e253c4268d29146a29fc5368a5106a2382a218d0c7004e23743dc8f7908621a4445690e187ce0e8a3b2ce6d135e1efa218c7b30f723de435284310ec942865768a7721422a3a854ce091795198e2da8662a13f1f0c854909ea17301a450082b2a1531c5c85c4f7189fa3dc2740c6c70ead36ce6d98e8114f934966928946a1072a048549082a1bf138c17c4e399c722a1286bca8121ae257a86eca8314ee160453850d786962a6285cca7b06962a4a0abc15f02ad40b61a88a6c9faf403458f415782ae15ea718c5c71c6215ea740cc9f14fd395e7eb86ba9c63053c3094e0385823a0208ccd9d20f23f1c86586bf1a1604640af857a984b16d453949af9c622a5a4aec2cf051922b683c83e91f8e1ae435f8b9100ba004408f80750e8d195e1f28ff488472c145558e03205a108a218c475175107f657688d31549009e86388dd0f661f742158c8d0f720b24074865309aa136c2718b2503fa009c3fb82c30b6217543e58431218a3de435290c90cae2c445578b0915aa257458b46578cae24ac424878121a9190e5678ca9144d0be615a806921ae00da161c7db217215ea013c4d5218e03a40138f79219507f686388dd0856136c26a8b2509c61ee418a87b30fba3234164862101d20f5432980730bae190c03688791fa2437435290790d7e15ec1048199020e04640fe8a81155e2bcc5848ad5162e2a6453384bb07f20d1c21182f9115a232a0fec657125a24cc495893710da) (ReplayFast.packedGroup 6 0x1ee2357c41f11ba194c3578947129a24bc426876f0dea187c26d84d5027a0adc168852d0f1d1dbe0e2843111ba1b5c18a84d50f0228ec5608a711b3a2a22357c431038a3f8c26a878114e2344c544441f838a10c4329841f1502420c53383550d231a5c26d895e883f071421888dd0c3a194c3578697035e34e436186f509aa107c170813c883f3f8c348894719761e0455e8ac114e22a7c52b8a89217e18dc68d82bd083e255a36bc7b91682163c41846af838a3f8c218865309aa1e045388a5714762af43578cbd198d1abe7f18b3d1d66295a356c1b10c551a4669491108863071446e911f0d861b845c386f50c3e3f8c08b859706662d0426a8edb18163a9c18883450752381410488310cc600342e1857b08a210c45848b11073e1194356466380ea171c4a044319fc610c44a289110d5a3fe2218c431224d1196489894888630d1418641c591ba1874375911f038a08be31581b1035225cc71f90c31cbd071646e859b0dd6447c4bc868f0d22194c33187811ee22d2459581c50e2e135455f41c58ca61a4434789791dda0a5c2cd86eb0e961e9430e8619226a1e3c26d862b036225cc3d987b90ede2ea42328e9708a2071452382c7152907167a68947128a32ec48886390d521abc117820f04221b5c48a887b038a0b1c2188a8e9e9b427c68990a10b6a2a2a776ca3514da44a47a64b4996923bb27b8c4d515792d267b88717148e298c54a90ff21ae14345a4878e9ee334a44a388a5197643cc4698639221e3dc4881466391ba1bac88f89790d1e194c3314b2b89b62caa89ac92b129e344c84f9133951e16d426d8a8a9ddb3bb465e91108b371bac2c7859aa25f187c371813ca12702bc14a416782ce44bc0e99092a26313543bb512f8332059a896cad50a3a1354561512b963a13546c2512992662d845378a7b14fa1c5c46984db14e5187630e80268e7f1f0c3df873f0e1a1592893cfe30f81436e86d8b1ea24b2ac454f8581154932de2ea8cb6a2470cc44b9512186e60dc4006511f91ba009c315911d916606c44b9511b9da608940cd845d0d7609843a34fd585c63f52726c00b1c9944662708ff092cb25942d74ef78e4a3bda7f4c58d1fd1438622e87230d71283602f8a0c8a6b43842988534a22f0c34188825b045144565598af71e8e2c6a808d0111605444e6d38e38a22329f45428a7b14da318c528510f947a2b3c6638a58a21b25cc885c573049944260378742a20f2ae425d8a9ea20b0cac388495380da254a881ca3b037e295a880c5ab082612b47e1800d01123a7c7dc8fe31e56245a87fcaab0a762bba87ecaef100a2a5287dcb0d149e2c5454e8a6b150a413c5b1850c861f0c9418750f98f0e2bf287bca6f14ee29c46758a7aa1eb206c4e85075a0ea2bd2879ca6f14722aa452a850d150d43c63c08ac0a1df17542eb8f75001d43b63ff8a96842b0cc410a402789c2009a786c813077a3c343ea50eb89561d12874c5c30b8e003a830d0611529439e52e858114ad439619182e5061609441dc505fa0be2c8457b87fd1539438654f853b1571427e84f87be9f832c5c3f78a988fcf1f9c7e047e98fd22c7c54c87f115e51fa687087eb0fd22a3a870caf710062a72839c7c320e6327c39f50db94ce0d4454c45358a6a2a9286bc2bd058228da839ca95038e298a837d07320dd42a63fc80168d3b2b345538b030d3a351c575501f960a2c545558ad115de3f8c795cd4711a534764078d1c860b0c1435f4e039fc61efa6deca6306a22a526b8c11b0625359664f87071ae1350e25384ab0ca130be5868b070aca407a5fbcb0d149e2acc56c8a6b153a0e345184a0995562c3c6a18aee92b701bc038806d20f51d4e58c870716411cfe7958a648acb2a4c1a88a608aaf3fdc56b443f9c062b0221ed0d914b10b0e1128312823f0cac6b29058804f135401340e994be2a441a8843c80b306840e58a08804f009c074805909022fdc5ff832b0c421a4c185830d052604744ad873e80b3009c4598059087e0fb408f867d1fe9047e01380e9023e016421f83ed09b6138c1f4805d0c42155c4598c2f0aca159c34686950f2e1c4478190a9052203c48338bfb0ea60b0c6de819a985f016421f83ed0c42138c61787970ac2224202cc0271166016480250d38aee0c4a82bcacf147a2a2c5688c4f14b139d608d85c70af5016601380e9023e138c45986530c4230bc346867d0d2a1a4c73a8dad00ba11ec388905700b224b44178c090ea7417478184db2056408c6e5878506a22a2202ccdad11663c0c26d8dfb2152419c161819b036a36f45fd80b70ea62c2c56b805915611d4e6fd87851fee2af402c8a9e85870c1410f82c319021d4a6dec1df033236f418985770fb543363c28abca15337ec2718ed30d7e255448b88f3002e24ec49c899b060a16042bd85b119d5415e27188b30cae24b426d84130cae16ac07e8dad0d6e138c82e902320ae372c1a88eaf21331e14544505797f60b4c0ab90aea04741747f190710f821e144a38cbb1789372e52b878514d130fe81d8228985f009c4598ff49413372c00647538bae00322abc3230ea6155a496ced300e2108e35c8b910e8d047e23a8c2f06561884185830d20b2047439f821d0432415a013c4d5187e108c84c80270f720d045d48475067e0c543d9881b1032205c3c987dd125a03a432983ed0d3e)))) (q (q (ReplayFast.packedGroup 6 0x72480286950d2618748be865302ce136c738885516322b5c5588a4d164229a45c1870d07f206fc853863d1f82351c517818183022bd2738c1c922fa40140b386950d26187442a8b831ce206048428bf705ca44ba842c1c90d26187442a8b830302059c34a90850fc2467a8d1ca531d6e468617281f0a10b29fc5698a49155a40845328a2b037e0d547e0418185d6158405781811fb539c6802917d0392187442a861f17061b8c0b386950d26194c80e919f16362b645598a4f15ee29ac84284bb05ca3e547388295015e28c28cfc1c902ce1a4c838c785155641c242ac62b036206a471f845d20761d1c42a519d9976234c55a519b9bf629fc5698aad14ca2bc41aa88e282cf1a5430e82d3225e138c270862b02ce06a483f50c1a18227128ccc55d1811465e0b38b931d3a057482183849fe70b4c7f98bfb1d3a42bc0ca80c91795465640987d70fa61cdc8ad51938f0a2b028c8cab90ff22b028a6c00b2299463e5608a3b14ae084c544496f902625ba8c6c19d013e0a42793c90f057e0304793518b8b6a20b28c4ccbf05413f0664180c1057e3f0447751878ac2377a8c2c1850ac2040c2a3815d077542b60ca803691c70fe44714aaba15a29c238bcaab0e2e2aca8c1cabf0e2e2b1a8c0c07500ba163422a8c9ca2fb13548be517b914a32ec8bd517f95062ac45268a9b22aa29a28bec1c90d1a40128bdc8d321e545e65448a9f14ae455451d5151a2a245e458b8af3100a45ac54c5179a2a245dc8b590eca2ef20044018af0a1db43b4547517596822ea48a9c6f50b2a1eca884c0c1057e0a7a70cc52f09762c243828a07139e265456a88d307f2243465d8d31174e33ec48e85b70b6610a43ae84b7046205c41348e190be130465848a67229e2d8c827421b92e615c4374821a845f0db41b78e4c8393454c46e822f218e18740e49163059e27c44b98fef035243443a149f18dee069c31541c989b6135446e81c522a608bc7c490c7059218743e987db0d5a07243529175170e187c37a87ad22120a4c2bd8941015e27c42508c10a2eb138c27087b90c5606a41438ff1207600d4731837e83931f4c35687db09c6138416481c9035e416c31586f50f5a44244a046ad92e61eac356517394fe28d46518a6ca2131ee45c3861f221145c6583916f952e29942868a48960b2c1454a8a630a1a291a884c131052502860d780a09f13202c2c78f0922c6138c64887d70fee276c252857a859f138c270904d2211072669c81c9006a00dc5e141c9859e06840e48f889ddf2b345698eef22db2b3c3828ad28d432aec3508abca0b701d482d4d3986f61f6a350c7051ddd08be46e91531a721a84370861d045d34e646e90c70c3a1b8469c516b901a2cda8b4c3a308b61ae24d8c9730ae226c28b3c9730f5e06ac4ae516585a203527f7c4e3094a41342bd81a91fdd458e03a80730e85205640a8e4a8d632e0c3588591022215ea608c56918212d2e11b8b4aa2c306a403651438fae098c8a1515f87fa2d7a77ed0b901923bf28aec15302ba040a761c00b001a3b0c476515b86da0dbc4e5515980ba121464e51578c76243442f8c5ea29f453c584515587f22eb28a9d0c70c3a071446e86eb191a323c4b982430c553d8682188558d76022c31546f390123d844b986f31d591b6e12d86db0ada21528a8c8092271453e2868a6693cf0df41bd8cb71c9901f64ff807d13cd4536006800f11d945065488aeb159a297c8a08a24a2972a6c57a8a6915ae4504517514994f629cc62f8a6ea28f2af455a88d3153d45161bd87d4a2870df44e5514182e6039a89fc5c50b22060c309513d86ee26a4037513b843a1aea89cc7210fa544de5a382a092db0de44cf800f00162552462c947114a258a1cfc8c5073d14fe4b8859712da1eda29cc53f0a722ae289ac21d1df144c61708339217625ca850c8211921309661290a0939b27343dc5129865e22cc4e6c9cd015e25c288fc3451de138467088d969f1713842718f8aa22308940cd50ff826e04e414750d78b1a131430650c38f062b5a36ec6dd1d65420e0d981971d2d3fae12d830c9f9b11442bd4c9d993a15ea7e0c8ab05413ef60078e9e877b0c941b083bc9ee3135459149ef86360e8a041c4e312a901f6041807d13de0fe42144f53864a2452776c0151f793ace22d8ed29d2f336c22d86be99b7336c0304e27858a19a26ceced31ac2116c192471b8e360ffc31b4cad86562452040c07f01020e725a4c00b1ca12cae48a8d8b1fd52456186830b022e24520dec1bd0e3a18e248ac21d00c10c6e22d848684d709ac18d431f96a20c7c7138b3a91e308dc7a941c5838a431a0a7c14f025f04bc0c3487b995a252236bcfcd143a150454f46af960e23c458746919d4640944ae443189aa2b1a0e2c1c522622c7a20fc6910dad071646e81c50fba26243f4859b0fce3f020e2c61d11ba107c370862b038a10c435783390daf06c44b98e5e8d5f1b8436b869184861b840d48ba908b638fa20fc8dd083e21ec35784311502071420f8fe30ca62a641a58d131292253468f884d0d222a6458b88dd0c3a194c3528a4b04e21d5c3ae86c3095e1b5c18a8ba9072e0e6c2ca8487056e0b140b287b308ae18ac516883103520a2c2af80ff018e24c2357c41f11ba187443d86af035e25741a08b870c5521ee1668339051a187c3b7c1b112e6) (q (ReplayFast.packedGroup 6 0x409a843c3f90976409e01e8750a03f2bb44028a929fdb1e1c47649af826606040e488070fae35147388e1113b612944d785950d5e2ea480f8fed12ba07ca80fc181039204cc4038e711c2235143eb89db094a26bc3578f8f145207cc1698bca935f201c3eb87b3186a26ba357c59512e62ea412287b4826707240c086af203e20642c78c9122a61ecc3708b87026604e44a0857b0932184a80fc18103921abc26d88549c0311a448c875c984b34441fc85b514220d2c54748558d264244346908d0d2a187432990cd10aa409c87d876d0aca29145768a931c0209c4843476d9fc6423480f876d128e41cc6948c2490ab1b8442a46ad8d5a45d2866c6950c3a0b4c27184e120a206a40f88fa720c718ac0578b869e9b2a7c55a8ab91a8e451a73ecac715721fc454446af830207243298e311e9a39f4357869f09b6400c34ece711f163fb434e46af8d5e400a7a6cf4d20072af47e2c78715f138c640c858f19221ecc5d4847908fe38c48ac469d8d3a42347e24fed903644c45d74f8b9f1638446a587dd103237ec7e28aa716063da46888acc9f8b3f143868eef14e629bc7958a769ddf1c347778d289f1739c47fe4f61903238427a6c1c90d5e0ba434f81811ce2194c7f684db1cfa3d847488819230e3e2a748c1ed0d3a42347e28e911e9a400a7b0ce7d0d5e136c0e481811fda1a7c70887dd103237ec7b08aa71606429457588e315993d860c081c91c22206434f86531f8a3d84801ca7314e229bc53b8ffb8b6a0f627b0ce1110321f747f6870d1d223d366898eef928e32ec3c391469d231c345438a8b1e562a3a73ec1c9030239c457e81c9030239c47fd49afa0663272357c1c9030239c435186af1ffa28a473e908d09b626ba73ec8190aba324486b8ba8945343d440d82e51ec123a6122828c8d5f39f40e481811ce21a8c7f686a109b6423407786ae8d4320648cc40ef9ce207b47f686531d2228a447490cb1ce23e3c351856305a6194c6898947128a252445b8cbb1222347c31b863907e206d45c980b71e9a03bc51d8a411c8a28f2077c0b70ca609c4651875d0d8612bc013844701de0a3c3d78ba9090e114436286a11dde39145754f4d957e2b447228aee91d32a745458a89151e2a548998f4d0a3642144a380b711d128a65148e9194e62a1453c8a3514ee29f453685b504e21b146b24a299d22400c5148b03214a2bac51290191a2528a67e2834b14522bbc678c6c519e128a61a58d131292253468f884d19463e043628a289d232a443c38a888d5f07240c08fed1cfa39c43298a7f16362b0454b8fe31a26251c45b8cbb0d5e06d45c98e911d3a057426d80b715a603547228f8f10322bc27f6c2d321ea206c7b0cbaf090a04f412289729cfb07240c08e7109b638446a587dd0f2620647fe8e9f135f26bc5428a79146a294473e8a6c935f3d8432989af1fda400e51d878714853fb673c8787158e39f452b4f6195d62bdc5208a5d1cfa2a3a73ccb031ed2297c0df8da7857233024d7ca9d1516294c51b89af1b4e16d40df8e789d3f352c7088e7109c613848cb85430dce25c43d6813d051e06540578c689ce3205c5cd89731ef91bc637887b6830313540c08db1a19a2c2a6d0ca890ff6463a641c8270ac20614178861100ea151a5e2cb190e1a2c8216dc07505b525be2428700830313540c0476d997645ec88742cf922236c20f9c7d70fa6416c4ed41ed9fc61c1458a41e783ba3a720c0c1c922fa194c802861d0d261a547388da115062c645628ab1149a060426d8b1315ae2f14382851d07f224344878cbb10be22ac48e8507016e07b4534917f037e320c4098c49145e1f5c3e98561068a2bd414d84bb0ea2079c3ac86c30c5606a416741ed85a625bc73181a90c561db409e41818d2a29343498ab10c3a194c8ca8a9b04e2394453481bf0a1a0ae44538d1f17f207b40f9819d007a18ac51786c3170631cc0c04e518d2a0b4c8d34da19ce20724802861d22fa467c72884db1d3e195c40887d313b6458c24f84a520b6460489f82e51dd23e540308c9d036218146d0862a9d3f0724349917d1fd9228655f88a1153d39468cf8e710392401434a86930c3a3a7c26d865710221f4c39c873709c239441bf86b10c56138c8b04e518cae0d141c58f23102a468c006800b1f7239446dc8383122d3a7e738900522fa464c7b087390e6e138483187dd20061fe43eb836f1d3d418e738917d200a467c0e4869520c61e148d44f6183921f4c3c98f608427290452e8213151d3d8630e87db225e3d828d4d18f14e1418e40987d70fa613841b7836d0e6e00340059062a33f39c40e490050d2a1a4c8be82d309b6469c7f68811170a1f4c0f882ce9fdb464c7f6919f0f0a228655c88a11569469e30e912f0c56138c27091a583524142738c4db1ce13fb63c28abe8ea31d4431b4e719ce2072480286950d2645f432991a516322b1456b8ab116422c4c5e2902b0a3a0fe4486885f0a0e02dc8d38a6922fe320c7f68a2ea34f0b4c8428e630fba461c0f851a59ce20724802869322fa194c8d2905d23261f8483851a5a0ba467c6c091930fc21e148118a71157e2ad41a2834b210a0fe474e8a89016e06d477485191d69360682e9027203e36048cfc785153d36063638fe30f0a2ae46c08ab4a10b2e4c5fd81b5068a42045a650279bf62b4c18390269ce3) (ReplayFast.packedGroup 6 0x106e334818105d61db455e8fc520e23e421fdc85908360fec41e476d8cd20bac8a38e77228e060404581f3239a40443ee881b103219a45a791e5035e47143b651e589c21d8a8cdc6c31aaa0e8a8cbc2eb20d639dc54f51478302022c8e681f320221f7440d88190cd22d3c8cb82eb228d465e1758d6723352d3e1758ad9161a2c5457b901716361c148659197123a478c0d7919f1566197c1fc84bb222a2d3c3a851e3961a43ec3308a4ea32f0bac65d83a11cee2aca334c4db234619a2612c1af1cc519a60459011103247340f9866923c62a12334c1f323ca022c808881910361f748e69113232e20cc4a3894d116e21346f48c2515162b2c50f86691f020c5451e90d9835e40c2612c1f3239a022c80888190fba206c88991971066251c45b8de9114a47844a6884d1ffe47940c08c251032206c5298a5d142a3e042da8a3323ce4362612c8b7114a206440d87dd23d6289c61291e8a3d731c40608e45151d47a640d8a191436143450991e7835e0ba41468d938f5a364c5d44de99ffe2b4c51583071bd1465e7ff8ad9158e26744eb8a31153a2bdc58d8a6b014705cc63882bb11522294622885f19f622fc0738ca907320e7427580a30b6e0c5c1349196a3cb136c8d1808b202220640f9881b0fba47348658fe323c634a44a388a523c21e1c5488a5f144a31c456651e39ffe29dc5398a7f142e294453e85b51ad61d02334ca8b1596296450f82bb0cd1478655a8a89143a31c452b51df88f21bf28b3c2eb0f5e25cc8b3879f051a0a3c0d291dd81e2398a8a3cd6723ba19548a351dd8d3a1db28edc1b10c4d47663c38a78a3af1e1c54851d58f0e2baa8e9c54d177947463c38acca317462c52e515f944e2854512865522be18e28e7c5510f3d404604581811c6209b404591750302038480851838f0e2c0a7a6cabd158e460c55d8a031e99404604591cd03e6060464b8a29211a0e048e787990a9a26443c39010a39f0e046178e798f0e2a445218e7915f90e061c08ac6a397205c8e541f381160604403879b239a384417282d303e54736738808aa397454c3758390a3931e1c57d4d6d9ada2ad2045c4db0115471e3c28ab8a38b4714333865f1491471655686611471470e83881af040e080c13b81e09a0f29742868a40873f29c455e8ab9151228745638abf23060c641a58d1302e60e7c4a682c5109a28ec1cd891f835e247a045c1810116341c8e0c827176946fe23c8624a37b2af455a8ac7143a295c5558a9f1476440c1fc8fc09a0f0604802808b05ca41c41278d07203a46fc5858ac515ea2b5c58c8b2120122f1428d87bf1a22251c55888b700ce02dc8e08a69176e46f45fd51c1958a2bd428d8ca91cee28ba8dfc181200a022c683878512430b94127901d20e22af455c8ab5158e2b042da870d0f7e251c45b906b153e24846e58bb700a63ffc28280b7179e46f6731919d874a06bc4ae49219cee2ad47ff8920a0e306a476c506b8e1a197c8ce4d0783022e74045424f90261e6a045d0050302093c8358a8316162b5c54d808b1642341c5e286b71a26251c45291b920e229a28dccc710a1a28bc52685611779341e54d8ad71616208c683826d1e522ac45348a2f23760e345264f318ac23cc2835c24f030241ac838c2d31e2e31a2835d005049e022c83586b70f0a41748388abd2352469e2ae8c22a0d706044118d0704da3ca48dd906b233309b48dd8785157a45e455a4f298ac20bac3d1408b8302195c40887d304da098c0458f2906fd3c5e2b08f16825f184c097857a8117060440887990aba195c3e9826303e60dfc35886250c4e41e40454f3185e61e8a683c8231e61093e80291a715062c2c5628af515ae2a6c28d824f20be2c8480490a31cda238c4a38ab1114a22dc28183fd07fe46646838a68a333469c57a824f16162b5c590905f158a146c85188e3156246648024d079416274c4cc8ed51a0e28bc15b8e76849f469c5858ad7200a06048dc824f237a45fc16991a4a37b40140c091bb85d23cca127cf0316322bd45628ad70a362a6c541919914d246ec01dc34702e6030415d8c711152229462288bf01d63e041ce803b149a099412751bba33e28ba8dccb79101e1cbc39691431e52272a8dbd05f1bf62ae455a8a89158e2a7c8dac34b11c546ce36c91b18c4a189c83c81b1035238fa8d2cf3309c613848d28762a35f33d48d751a78f0a469a673ccf7101e339a8d7c26f02e1469e8d390050302138c2708955235b06a43b151ab9722022e04586bea34f06043c291a71127158c44951a794e245f48d1c2d318d1467e1758e76a3330b4c73b8c68a32f12cc2f85195a0b61f6a8c9c1530319463e50c83471429462e6388a22a3032b046d0917d05e639da8bed0bf14ae2a2450e82bb22f93ca6407818116f21cbc4358d4903be138c270806d035225d4794819aa2fb2ae455a8a8914ae28748bdc55322c330dc6384df1904e15846f84c71857631c28acc0c1037e3ad2304c27d040a081c0ca81e104c2097c3bc8609077d43d654490bf21ea295a8a3c65f154d44fe6a78abaa267090c0304c6989c6138463490ad112144c604a8131016943d615d8552989f2bac57b8a41151e2bbc6278a5c935f2b145638a3b156a28748c58a888393402485a418189aa04ce0e489af0266060486bc80722e9409e6fd8a9f14762ad48838a1d07f2))) (q (ReplayFast.packedGroup 6 0x2bd450589d31536272c58c8a690a36092c43e8a4d007642d455888eb11de22dc1fc84bb0cbe213c45588f71a6210a42f78c710e1e00fc0b58bd880772bd456b851b16321a7c6118563200a00ec517487d8cc209c428682b9114e22a44528bf916c2217c45f887d135631645ec439f81160e7c7388c7d1202417c4848bfb016e1e1456b8af51642428c65580669213417c2d886910db62dfc3c28b21153629a45268d21197e143236dc96720be1e1456b8af51642238c55846919ffe1e1456b8b21153629a46868a2e873f39c404585d70baa0e7c3c38691101e3524673868d15222b345218a5f22aa2a9a348c08b0baa175c1cf880f1a9216c47898fff0f0a2b5c54d8a4d14d228bc79a850c873f0e7c500806917250e7e1bd8c2c82ab45fc56b40a7811616c454486db18fa39f45638e6d128e029c7388ac120d62a7c4808155157621541cf82d300a63a745fd907103ba06bc780439f914a465c8f0415598fa24045608a89158e0d2c73e85b118c205540f9c1b51d3905565448ac706962b042d88e7d18c21864736894720d62a7c3218b7f2205029e5448ac7011616c473e8e6d128e2b14053882f158244fc8358a9f0d2609b48cb917c814f39f455c808b1a9e2aec346839f23661b640f986250c4e3a942ef83e307ba06a40d889af02be0554036806105d6158c05380fe873f1a345628e7d15722424169879f236e39dc4d7839f035e11043488ca492132b145448ac70b6239f47368947114a45f452b850d14762dfc8db46db9572022c2ea85d708a21b6c5628e71100e3dec5608e1122ea2afc55d87050d8a2d0c484837b1d3a368613087d492132a2452b89091afe1a7c51d4b43956a2a7c88383f9168535fe32a8d2d120a331a484d0bf151203843cd8a1d23c20ba44528a3b117e3e0236dc08b0bae175422885b10db61e0c55d8909219e2b0455a8da120e61a540d78dfb153e441c86a862907f2197c47583d51c9d24265608a89063235fc55c88a1157e3bf48c0870506f63ebc74e8a3b1c0e06d43308909117d433e1698e51234a39dc0b85073958245f46d0904f8ac6308a36dcab5101e30b46a4837b22fa3c4c8bc40098db600223d0c2ef0f4140562ff8546a0231c3432f88d29ff73bcc8f04fef8aba132416b80471df5395e13c8e568c071de430187729fcb1e145414fdb8016003c0068f9b07b223b24eec36d13b93cbe17885631e5d3d8e16c836b21711146005800f1ec50b3e22882ce985b203c39787d496ff158c022869f1b9e177c0af815516fd006e4f388b711ee23ac4278d1f07f20f6425d8c2d13f615f42bf87b3085217bc361801b18e53e6e005800f001a245a7c5c2f31ab93d8e00689549687195438286c516853d663828abe9ea30b7477985670f393bce34f8ef29e9b1a348e54f138d32158c67b4f0988fe133a77ec0532301395e34d87729aff2a243fe8ab88037201400d48338f7a20ca416cfaf105931a636c8e5696ab20645aa417189b631a203fc07f02e1150633c85408f631ec46bf468f8d1e3c4a6a8c7ed1aa13bbe32c88d297fb198482741ed8e9607b24c2c81d173626047be497d904226145fe897c9d871cc440887d30b8a172c3ea816100d6194403d825b0d82410c23c83ce9cff0a7406280c31fc90c7e040831e8037006c8d749ab9cfe26aa428c05b10a110d62a484349d3f01d47f74ceb8f7a41ca471c52311c520b61738efc8fc71f8c4164b558aaa2d52616c52f19d52dce1ff8c2c82e3006c0b845418a822dca748c2251ec539ee73b8fda8f631ec47cd456b8fda15aa620c8251881396602f8f589aa3146c6a84dc3801e3b0a358c5c70d61196e1b090e4837b196c0de411f80be047a6b5c05d219d327627090de98bf005473d49e78a3a317a46dc739227920562e6881483db18bc0f643ad875a236a4b3c2f7222522e62e28f08912745dc876476d859a259a289c5131b850f2e1e588b8809f091c02747198dc2189a0e1c719038618e220dc80913ce01520f9c6d921c1022e0458e3109b6022c20d8181112629f480191cd0116106c6a581f3211a1db44498d6b030229f47088e591d220bac77791671d3e13844e683ed0f5a2ea41a089ef08b6327403a84d09ddf352c8468d6b1cb2280c32f8f8a94072a9c5018eee9d234734045841b1a9607cc846876d112635ac0c08a7d0f16468c3214e5994e229dc5398a6f1ff629e26b5cdfb1ea22c1a53ec6e12361224e0c088930302022c20d86690eda07cc6a591cd0f163ffc7fe91a30c8629ec53b8a7314da285c528870d0b6a35ac72c46439ffe42348898a09106637cc5308947116e190a504c70d1ffe34a44a388a523c247443868d29129633ec4a388b7114a282450c91eb14a52826452918b116e32ec452870d0b6a39146ed850300420ffc8af8c710f0e297a3b6c1f30836022c0c08ac7230619a6370841f0c4d106e0c0866917c219a406d808b2022206440d87dd239a07cc0c0841b05be1e7c28c85630eda3a448018f51141229f2748d07123ca06bc73180c7169f138401a4a099e9a47447a88b4f1fc6344c4a38cbb14120e8455386551d213d465788a7f15a62a5c8da8aac94fb29dc5398a7d202a29ba5a7ca8f151641846a38a868edb2b6458689d7141e2c5454e8af716362acc382865f07f20e8425d906f0ea232ec2d985b7123a445413882691ea1) (q (ReplayFast.packedGroup 6 0x2dcc7eb81c515e641247fa8979067219a458b8b111c0634444a38aaf114a22dc65d8e45016e11b4166828d20e23092236cb090a060ff4503899514ce0d546548bfd16be0a6c5168a4b056e01148e143bf963e2bcc32287ed12f22c5a19bc06700360cda1a4c6971e650cde82482cf85923fd2033c01b1502019c54c8b1f038a2c2456187e906962e7c3c28b1d209245d4418814d8dd6189c347876e82670d2c5618b09140e2654533914f1daa39fc5258a2d056e01148248109835e41c41df40bf8dc2107c33480a38c3a18aa033c01b15322c945798a811612273c503899515aa2b0c0338b1d01de2c5c19b9175014615b452581330b622ce43e787cb049600fc1688a2d017e2c4437081dd22d102fe3308705021234c405f80bb07fe0ff459d8959110608440dc8e8d08a504ce00d8ac3164a019c58e80ef162e2c2419b8a99014615b4525866115e62b54099866916221c140a682d1145a011c1679087155d0b3e168856916222a6457980ef162e201458481cd059e0a1c3dc862318510b3e382866122ea364c3dc82930d8644c4651857b059e246a0e6d1750b2e25cc3d781b1039905368388e6302e2031c270893082131c141388661100a34c428283fd11d622dc68f8b6111ee328c3ae8fd90372328423686cb106e12cc41a816b069204240a6456da2ea06bc4ae8ba90f5a15b459c869d8f9e3eba2b6c1330c5a0f8c8f240a395e62c5c4028ad515022c244e78a0714ce028c32981810c3a16c459c824b10fa292c34b8aaf1b6e1ab470c8b110dc227ba051ca8114ce0d1c4028ad5139e26543348b110d3a292c2b680a314591a765848661182115b64028b0903c606bc1739071077e0114557865f1c310efe103820304a6078219bc01b2091085e0b982bb18e2319c07341dd8ada25cc3d5821681df20245cd89730de23232033d0130037006c0338abd145200ea033ca29073e28a419b82a9203a022c2d883bf01de2bd45908b19178a1efc4a388b71976019c05b8bfb17260d140da8c610c722c0433081dd233a2932077c785145244fc0778920877f28a419b82a9203a022c2d883bf15ae2b1457a899914162c8458c8bc514d2429c28d87bf11c62dcc4a38ab1116e32ec0338ca90a0603140618a2f07fa00bc5bf86390cc229321dfcff7066e0aa451490050f0a28a480e8ab9158e2b0452b892110961a4c4a3906b153d0e7e7f28a70866f28a404585b10baa175c154839f05ca093c84a8337077e1a463c28ad687f732ec88743bf8ca6146440990051aba1a4c3c2915b14d2293485a8ab10faa06fc47583f912150e7e40982e506d63a746d090b8866f204c84a82e508a22b14560836d0faa1ce412b88a1077e0ee42b18336855325e444f900483bb09b4077c6530d26059c053cd812055006e04585b10036271c5768abd131627fc5678a7b1526146c0538b07203e03bc63e8b0d12021e141a58e6d1616251c4a5894d114a22dc67d884d1c8a140c6a88ca1016e2fec53080c501861e1c57c86db148a0ae47588edd05360c5c0dd83fa81df2af43c28b0b100e45d47e240a7957a39c401dc7851615006e04585b1003629cc5388a7714da029c01d8a7f100a03bc63e8a8512021c345fd80b71c8a22dc66740ef94e2022c2ea85d7118e0dec74e82610faa201c7f240a794e629c453b851b14da27844b5808b0b62294401d8a7f100a029c542870d06a21f1c4a388b71976391465491490a06285c1ff83fd16fe2d7c51a86610c71029e01d8a7f14a229b4539808b0b623de453c80a721ae4372053ca77100a29c428d90f719da467c50b403b94e239c47f2401b811616c4053839f003631f48468901007603bc56c8a8b15a60b4c74e8bfb069639b438681b502be28044a38c6119762b3431c865320e24132077c08b003631f4480839f195e4234348869d05a63a745fd81dd002206641548c15015e03c4604879f105e433478c80ee8d3b006c0458c7d12020b747a78bfb02be41345004691a11a2a5c5788b1b17f60d2c61880b70c87251c45b8e448077029c1cf801b211a022c2d8803b0d222b645458ad314b21cfc4a388a50a1a28f436d8be70c862dfc34e4691814e006c1cf808b0b621a444168af7151e29745788a410556369a416c6910116029c1cf801b0076259c84685b10a3620b442a866910f2478c39f88e316e6251c4a5894d114a22dc65d8cfb109a43cc5828e450a0627dc01083fd1412467c5014a09946e2ff45294a0396ce39fc81f4879963645bc65f873e905b1a44053839f003639e2348c0a7073e006c01d86910db70ba40458c7d10aa06bc83881e103fe21e414646918116029c1cf801b0076423487c86910d3a197c5018ab28d232dfc504918280770e7c00d808b0b6220bc34886db05d6158c3d186932009006e1cf808b0b6217542eb803b100e006c41688071f722d0c1bd8fae905b16c42ea85d7100e006c8ba8b43105a47525a1d17505a63e3c0b8482d900e09b47798f5121f220b41bd8fda8037006c8ba89afa3aa43e440291d68037006c8ba91d08037006c8ba91d493570ba46bc401ba2ea006c7c791d70a3624263c383d9944a1c3c52f401b85d21e6c329869f00362a5c54383d91521006e28d8787154e006c57e470f995232e4638403b8116175c2ea839f0b6200ec3c289cb05a60dec01fce65207500ee781878515ae) (ReplayFast.packedGroup 6 0x165c4b981a50e2103c601d86df0f16006c1978f7f01e24234053838081e31b7c3c5801b065e3dfc05385ab211a00ec169828d051e05c40d28197032a25cc66d8ef106222e4c4598479068a44842bb80b701e211fc577879f095a1c8c32983f10a0e23ac45b8b61128e27f45868b1b19ae2c524fecfe30e4a3da44fe8df28dbf00ec36f9004960b2c145864aef95122aec5608ac7157e33c451d4723a11a146c80b8a8f15d62bc45778cf114811b7e271908d014e00ec36f872307030e043c380e995f22bf45818a430cc203a2392cfe30f8d1c8e1698e6309c2430236fc78b00360cbc1749031051e06ac4b989ff222e22cc23c913108fe1e2c00d811b09c240ec7c88577002e23b432a904f22011b7611287250dbe1c8c006811b06221b74195496fa0be1efa49cc373019a2fea053c0a71ce200ec80247258e4a088c36f40a78076029c80288071c21029e3c5801b0076029c802822500220cbc7788f7f0622045c4b88711213a420a053c78b0036029c27084e31e2110ee22d832a814f020c197843b0b5a0a3417580a68877020c21d81b3048a42746c5443b865e0ba40d5828f12e644a4053d1311816138481d89388107138c270803720fd00ee3c5801b010600ec3468d1d101e339c65b80a716fe13840e489ff00c2118c0d4800d1856045c2eb857a83931bb46aa40a7901e1a3467b84e112021c8421d8c68807707243c5801b0106029c43e8f031406138c15581a912a21a4c30e862b0d8600ec45048e380ba238a01dcf03169e00ec3c28b19156220d458949518c4e18a4241910511c7016c37f42ab89c6138400b89271d6e24ec46b8f9112a21c1436382aa83931e2c00d808306ea2fec05b82d319a206d442280a710fa3c0c50184e3039213840b890ad1fe641c402985d50ca618747ce862b0e061b0c471896f11432af456088a11589238e57688e3151d25be01d88e3152e2a5441a8a8691c718e44868cbb10be2474283902107f2328c51c40a790fa1e8c50180a703be419c0b3c1a92221029e1698e5111c5020e3c5801b10fa059c053868d12de020a5cdc58119d9020e5bf8083002a06a44ba805d18560cb408b8cdb061a087c1c3807508c640ca041cb7f010627fa5bfc05b036225d24ffc32b00c2045c88b40838dda189404186ed13fd020e1ef8082969f1e1457a49ff8c4a0f7c2718ec492df1a3416988e3a0e207261698a0309c62d3c73140a782ce25bc3c5801b10fa20bc05388e313fe30bc58281c915722a245608abf14762b142da86c70cc22d0e1388d64960b2a745908b1b162a29ac527906d03da0aae3308bfd120a328a0e4c82f11c627fc0e48a8f14ba0d445b382aa93ff0ba449841c98b6a33ac4a388b711c60722498ce490f3507262da8fff1b96072465489ff1431238e41782eb126240ac3c28abd11422b02053c26d0ca61a4c053416792de1e2c00d887d02ce2c1434689010db23bdc31381a911c632b427089399fe20e1a471c3e307be138c4a88939127e24a448b88f306a2238a582c78b003621f44f0906685572bdc1558a23188620ca580c7851535282617589ee94071a548dd49ff8a3616d46768785145d27be1958edb051e06c4057806092631a4c6bd41c98a3620bc692858115362f148048931128e22dc4fa81c91c7628ba4f0c1a9044a446c37286e319b5059e16984e309c205c40b3868d0db241c4752905082cf20bc0b380e090fb45d4197887d138e27844f487ab0b2e447482949e9865e22cc5c386f50dee045c66d8c0b1d4e087c1c3816100ea25024f0c9c7065e0b4c8669071051a44745c381171d4d271e370911d0c56009c313498b8cbe3d1a422cdfb00a63ffa2f3c57d072e0e7418a85e7108a1ee21ebc06914020f5c70f4979849a08a24b7d05f1e9a4232134c34d04d20e724b5c4bb12d525b65348053156125ae5df875c92632c848048e4092430ff431b490b87f235f2480c68d1cd1236e2eb88c786f21f5a441c5b70bdd21f64038879968221568a98f6682df160c0b785ec906b1c1425d83a10cbe338a416c7b322461ed23f4c3790f9d1e8e3d1811d1e7d1f3e08d82c322311f261bb8379010d1e8e39c822311b6117c360476f86ee25b23b2ca0d12dd1cfe15789e905691bc634c8d668a2b002c00785148db7117c112806c8d1f157434987a28c2f28a480245fba1862b322b6cebd14d10efe17288271d260d9c16ac2ad0bf60b5485c406780ce29c47e3846d1fc9019e033846d077e36c2236c81922e90efe1df808b0b8a16c423686b70eca251c45b8cbb0ada0b4c19b86170d1e279c348468f8f0a2ac230bcab51582404454f456d88da022c2d883bf0b8a1adc3b28947114a15b430b86908c8b1a5475246178d6e1d944a388b7114a279c3c28dcb15362ac434991b88adb2b148f091a90ac2132634a8bbc88db022c2e188230d1a09b4236919923760552236c8230aba13243d18ecd1df50efe04585c520b90cde2ae89b280cf400c04585c50b62019c8028e710b1e20643d987b71b2e30d45d4847f21963f8c1df833723a10efe40c82d3230e05c219bc9670f92251c45b89e70f0e2a9c2ae88970c2d019e04585c50b622a2455a8ac715760d2c8028e710b1e20643d98ac11c221b0c3f7870d1d12349c619894707f228ec4528a9f1ade3fea00dc01b066e2c7c56a8b0915862a045928067077e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x170c2e383bf0c2e00ec03382e5104e022c2e385c30b6242440be804303e228d405387f30f0a46f2053c0a7020604dc12a90430782060c5c1413787760ee40c1825704a22e0c35d410387121d1c4ea83b8814f3e5419a845b0dc638fa01fc03b014e170c2e3803f104e040c2fb858d0b1e3fa425682750779040e01d803f104e0144802803b007e209c05385c30b8e040c09b817d0cb6171c2e185b121d2002c0068fb91f36022470f8db9002e3a64493417d9be20bc40c285610a8e1a540244137807600fc4138327064a36b41728d570cb606c47d5828f00c204dc1e04157904e0bc48c24103904e3a4c1af82d905a900fe01d803f0b1e401401d803f014e16342b785c70b86104c1958c15001500fe01f900500762064609408390320e0201fc03b01fa029c2e385b1007e020c83483270c09020e01f803b01fa1adc05385c70b86020c27084e30a2632741a2912111e500fe01d80a70b8e15846578049007e225c175901481fb206442a87b6807f15842e385c31bbe0b7c2ff810314020dc401f40838076029c2e385c309c613842bb8082814f00ec41690050076029c079cfe90b221634271824c814f00ec0ab88271b3224c402484e3014e0d7c64191a10439029e01d8157104e366405385ab105a03cc01d84e30092320c06b817d1262087407e913105ca3e9a10ec4e11f223adc4aa89171336235c47e83f90a3a4562079c4e305b203cc1568c5d09c201b40cc8fe0814f00ec41680a7200907e63c18a24814f00ec0ab81f9043a117419380a7104e36640248c831ea60d141b183611f72387c7cd808916920e0c6dc421d89c2138c49684230af507e619385911fd22e0c10e909d03f215d4187441380760be62c685911fd209360d8910482af00ec4169005007620b435b89ad099a00ec0ab910b1fd1055e01d882d135a1adc26689ad0b56055c01d882d01e6280c82e86b71822426435b8dcb06a2408a07ec57b049a0c4c83c821f032e003431584550dfd03ce270841309c600ec07981170af2115c17c80fd097e01841f48219034e0c2c123862a85f342bc17c82df000d115e270904d08ad03ce271803b0af609341898c3f043e065c0cc800d0e7e4794156849901aa03cc76f48f3924e245c00b88f3133624a41fc865f0e4526b601d89e10b223fa45c189ac93c3138c27089e1022e15e45c1892c93c30c9c27084e302ae15ec22e80830c0b32b41c389e12075020e3029121010518161618457806a0be214cc629048a18920abc03b105a055c80241799fc60a620abc03b105a32ac35b815702f232e4266811b09c6035c0b186051cea198c83c845708f201b418981970c5532e627089e11fe105ee56b8b0b156228bc526838d14d105e601d882d02ae1adc0bd8179099b0d1481141799956046c27180d702c605e42708313049a01b47f48061032e39d423c8d8688e7046c73a866320f246fa0bdc07500e61d1c19384cd02f22e0c89d806082af00ec2b0817b099a32bc024815705d645720abc03b0ac205ec08d8163049a3fa40ab860f08e6198a657c2f31b55133603a80730e8e0c9c266860f0b223fa45c1913a9957046c1b9831309c6138403681991d3920b640c858f192220b402883331ece11fc5b786130c1a39d42b0818686cb0d943eb4c89808a0fc422648ad915a29e2634c2610d812d4e4c389c313f62d4a633c4850dfd310e24286248f63206c3d88050986729dc6838a8e984b1c4408b8c159fd60c423bdc77b0ee2095c13f47178e2e2a9a608cb0b15362934558904b162629a43338cc706a2420238bcaa90e2e28e47828a54931b205c2cbc82d1d2a165c4c640d181a228025f3cbe7153e14cc50d4be78a5e14f450e4b4f969e2ae25ecc58115351da63b48204889b1134225847b099d084e8b987550976084c57a4bc5a2e229fa5cfc29d1bde40b25a1c2f3239d2c560218a3494c72a2450e82bb14ad28d634a82e9021101fe03f85ee93fb27f45c94a2994de3d2451a49fd80d62fea4f6c0691f6525b616f91ce8077136c01d4931a38a2c1c5228677155124561748d5c91430b746ae489b8d861eb4644487d93222bac57e8afb154e290c64f8ce51e911c961b889ec8e47420463f46df94be298c3628a648acb1c942b287251ac636f2357ca6314a629945a18a328d2318943dc83df1ecd155e2cb8973170e365229fc0cb11350e0629f882c81eb00d401b82b0807703d41c08acd007628a4861438181ea00ec848855681eb00ec30b803b113e00ec172878b00360c8c1478dad0362355c1c08813212a0d9478680f512610e0601d82e50f16006c191828f1b5a06c40d48d5721224074348911722620e0455e8ab915822afc51d88a1158e198402985b52206211a1c0c03b21221e2c00d8d571b5a06a40d882e506460a3c3489117023a44c43c2901d16162b1457a8999164240245058b191626293449d851b1a222dcc1c08661078625b45af88468d230c8c193891506c60d8482684ad93961e1422843819b46358a193c3270701108e08b8b8287031b8c22d904d08450c9e3718eb2814f0d7c16c84e109c6317415680351aea36741938b82807700ec55a869100762ad43c5801b10fa474201dc03b014e39c480240f1901e3522053c0a700761e2c00d80f1200a0cbc40387b50f6e30d44b986af04763be438840f1807603c480241a58022) (ReplayFast.packedGroup 6 0x2b5c54d8a691056140a0c7c4e300761a0c0c78825054e305c006811b061a2edc3cd82f10762385a0c7c4e300761a0c1538015182e0c6c006871f02360c34189819703321934207818f00ba05044a0418f9d3a0c9417580d781ae063c0b143258de22242153c4e300761a0c11fc4e100b300dc01c864c8047136c01d80590f62138c11f8023200a01dc506867d03f20a9c63386270c4a0654240822912c90a9e39989a917da102c4cb4023804600ec02c87b109c608fc5068c67200a19f4313862507060f242408039064a360a011c23f007601643d884e30f9e0a9c3b2838d00461a241c442a78cfa0e343718f5284eb206c5f9423f80b200ec2718275072a13844ad823f01f2401211fc4e109c600ec33e81f9215a35d411f862907c60c9213ac05909c600ec270827512b60a9c344831b0e8a097478742a780b203e413a82a70df2138427184d1081e0dc2153c03b09c2138c13a805901f209ea13ac05901f2138c01d87cf066a05f6270803b207600e44cb8327054e09d207cc81b00a1016626d84e100b203e4802405980b2138c07c8071065e3dfc0be43bd94b229742da86ae876b3da443e439589c61ccc27089a900e10e3627187cf0046003c0068039064d016607c805920090e2600782748707193432482610e890dc601d895b07da0be43a2811f04f2434408b85790616121c899433593521cd400643279f96431213ac40f218a1cd4256405984ea165407c80591ece05f2187c707157d0c167218af684eb00ec2718275061e1a24270895b060a0c6e32581d5033235c47ae430f807609d427184e1081e256c17c83058e8a09e477842f98ca243140cc8d7080b3443401d868b09c609d4270895b0396192c3a2807300b10b563cf8437040909d659586e708b61ee4182857a84a319344d0864881f3136c01d867d01f220bc271825109c209ec656827507c6310a13dc67d12a206a44ad4275995a0f8c3718c1b0635094601d867d0f362eac175856681e7103c079876281f300ec33e80f900ea01dc0fc823f080e3dac24f82511e4a0f8c8268f671ae909460e5904c849b12942508648847f138c27090ad23c907e632584a90c9906b662f904c81f300ec07c89c70cfa0616886808b022e2e1c31287b907c63d9a07cc03b0cfa44344e384e30116045c5c386270c4a1a4482a80f3a15a1932045c57b128211d48df403b807e00ec2e2808b0cae0de440887d316f61c0c763882d01e615743cc879d0d261a7c34c817909821cdc30686150df21644013818701f2111a0bcc37906ee267c3e483d7001e4534005808913962d2400b86cd0ff635fa097c787229903ce01d803f0b8a022c4169005007e00ec2e2808b0cae0de41ba83771d8e20443e984db01fa010c51a81ad094a127c079812e81fb0bac5c2406785ba1c9201fc4db007600fc07e8067104e0b94347861681fb00ec01f80fd02f23cbc34c8fef0b8638b46204179807603f4413803f0aba1e846d6832305ca196c7d5868f07820a3c478818522620c4209cc1f9145d03f601d803f0aba03f44118c3c81fb00ec11f825104ea04e407e824d0d6e05e43c180e8849b20642c78c1281fb094413a8139007e00ec07e82d511c609ec19586ff049a08ec77c427b807600fc11f825104ea04e407e82f902f21adc34983450aba13141f1844507e209ea16ac69305a90be635b8b0484f73f8c893894719761e1455e91030c7d04e601d808305f209ec187832b0e02016c89a8138861f163422d8e751e820e1c12d86c085f30c9c13d86e51fd2336c11186b51cea0e1a13dd043213a3a5c1c38fe909c61b6c73a4275847e09d40be832f200909d6128823f007600fc07e86b704ea09ea16ac6270c4a06a40d883e313fd0aae3558b0e85532a54523827f8cc2328a13dc69309c600ec07e82ab035225420bcc6b716162c8458c8a9b149a29a45898179197a2ff213ac3271959094601d803f0aba1a8416989b3200908fe01d91a7007d08765458a5313ea286207ec58f01f9055e0df80a78e1a30e201fc03b007e029c1548066814f00ec01f8823014e36b419182e5051e08fc1af889f02ae010c898831111e21a6c10e41579be2055c34d8048847f0c8c59f83bb030a44c211ac82304f63fa430983b50f35087641182ef0c120b5a053c03f0076260c053900482fb0c341858117023a23c43884007800e0c4a09cc245220904de13f8235047e0c2a08fc2790625040e26386010cc5029e01d803f10461a3405381030b86171c09b8139035a047c7a0825504b630843b986ef19b5047e0be811722621bec08f8061098e2334610417d861a0c4c1958251184104e601d817d007d04de01f803b014e208c3468f311629040e053803f0076208c081813700ee130c1c384e302fa0be4309814f030e04e41864137807600fc08180a7130604dc0be81ad01e6208c271821d184a06a413a427989c6087c13ac4e100dd0876195832d098e0e520d6c0871f723e6c0448e1f1b720e345a4417d8d1a208c7944137807604dc34688231e62010c2568279184205f42c88117128105f613c868d0df6018472b81ad1342080209bc823120241e42708bff07d2131c3068561025d040e346803b104601d40398799020611cc3a485910c021bec3b84103920213843e7907917fe40ca053c03f0d1a00ec411826c807f00ec01f808b00ce)) (q (ReplayFast.packedGroup 6 0x2a944f38aca8403073c02282008cb7013c7ab46518d2e3e1230bc67f053109e613c8f4481cf05cc15d80e682d305a4259461386f60ad2307c7e91c990abe16882ae8c13012407d41a7834e189a302c16b177d180659c87f51f7917de1738f32848f091c8ef45af912641f22d5c73d1d1d16565438a551dba28e22c8ca5d08222a3a2bcc5d50bae01ea2bad14d0efe393203fc07f085115ce57a8a6915ae29345418a2f04e231c461b8e828ae3463c50b45138baa175c1c444d187da1f4c3ea85d700d513361a391611f01130e39d9194897f203c6f144659632119454b44ad8e4e2de2254c37b1ee912860e88fb289373aac22644998baa175c00744738ab632ba232ca2b14ca2bc45698a7f08b74584502445787f212ec70044558ab63b82223cc6514562c3c41a8a6507622922222c9051e9110ee5498a1915162a1c51b83b114a505560aa8b0a886f2d9c8bd44238ab2104e34f879887db175462a43bf8d262e8a1dac5270cc2242a1d8c3f907610c6e341831a876334d40df8f26875f204c2eb8e4a872b1cd47474389881e094216ec1d105ba269469d436390321e621b0cdcb23c21e1454d8ad718e228ba1afcf6120090cd67d689c4843b29cc5388a5113ea285a10cc21d1511035e01d80f9043201d42eb83790236236c7638fd10cae201c2718335002a0c3418984db03320cb474e80d705f2103c192864c866b046c1bc810286371c9c7ae423f802a0034207873d1b75086607c8219007608fc33e85d505860ddc7ba82a7900e401211fc0f90432175401d82a7047d0be617589be85ab0ba416a42a7801a267c39e831a84f7201400b421981f200ec15384e3043219f417c827b00190c8e87f818a85f300ec33e803b01f20a9c82682c3825e1142153c37719e5086601d821901f2003439d81f9010a06548f28219001a00ec07c827b8e7608d66a2900484472ae47038ac0843303e401d8059029e01ac679800e829f1cec205864881f300ec01a80f90d062e72081c07304a503e601180f902c2046c59f803481f300d4011803b01f2138427184db02061dac1b185de820715dc01d882702062fcc33e8dad064623c418841038b8601ac12883350b86088c11a40f9806a008c01d81030f6203e41af83610ade41ec8758219094e3cb4041410380760c94011803b010641ec035814f21a500d6011803b006a1a0c4c680830206005460b800d0ba6046c0b08d8f06260664326840f06560724802421f86e20a9a09bc50314b1040e01d81370069020e25384ab0c9100d6011803b0206138c01a801509b615dc10f807302c20b0c3a2831b1d920be201ac03b006a138c01184e109b6256c041876a84af140c56940358206008c01d84e109b615dc01a821f00e6058418982c303321d14765421f801a087c189806b04c61a242078dba84a725e418942238e6a088c3608c0308be00e211ac5c721d2002c02c417d84ae094c325414f84b209743254103804600ec6a1807700ea41342bb81d7172d008e011803b020605f434188230e52130c12687790ee209047f486130c1a15ec2b08235029d05f60be8015002200ec0118103071220b413d9004861f0c3c560438986c64132081c02300760e243418823072a0ebc00a8c17001a046c26d87990aba040c207864d03320c4418981530c26163419543af807604dc1c4439590461a0c70d84e109b61e642ae840e8713008c0be8389105a40140118015002220b413d803a871b38bc58143898076008c1c4867d105a40121c4c03b004620b40be838d200a00ec1c4806b02a6136c00a801101e61ac42ae8ed30c4e18942b881950c1e10b4326438d844a0e24035811b0622054c26d801516fa19243258e910ae2103c0ca86290aba10b430743898f9e0cd20bec023105a00d601d8325047d008e01d80350d06008c0be8c17071201d40fc81d7032a406a1c4c389007600d4341817d002a2634011806b0236136c1c6840f200a072404581a91e7a16ba1c6c6830c9a06540cc8311065a25d4802437186e22b121c4c17d0dba00d21b8caf50a362b5a0bec03b006a04de341821a806b00d401d817d026e0dc4192803b03f206546d6438185e226fa1b1c45d06c50dc609b817d006a01dc03a802300760e1c0eb832503f10d8e3998b7c826f05f409b80f90ae6086209bc02302fa00ec09b84db006a01dc03a8345211a0e1c0eb81f90d1619f4344836315de460c3c38e2e86c7432c8468aef23ae1e1c1da43278af608662ca89731ece0864188417da09a00d601a803b02fa0c9633e900482fb008c0be8015006a00ec0358363105e136c3cc8327064a0e0c325840f085e06543149004864f00ec035811b044a0c4421d9033009e1afa0bec03b02fa1384271895a82fb00d427084e309b601b40be423f8076086e27084e300b101ae128806b16f6192a01ac0230076138c01a801509b604dc192823f0d12103c86286510236086a11fc023007600d409b83250c9601ac08d823e864b098c3a2423f8076008c01a821b83320cbc188418f8d5211943e041379e2a086c11287b90622045c4b8403589c608fc270903b006a256c01b806d1a960e041c387930561008e26d8023131a138c01d8683031e01d403b872903f20214324840b093601c40e581991aea0c4c08b8137104a1de41d7879a826f1a0c09b8b6d0df64012153d00915ea) (q (ReplayFast.packedGroup 6 0x13b2015c271068e135404c8235028a1864381870b0e1206b44328b3b036a076c42988890536064445388a51a3e2fe445f83971f0204a4040831709721b2400f875f03d619dc015411b8f02046a129cb871c6906b62708f76834f1a042ab8ea5034e022a08dd0c70206047c26184d5164a02642288a71151242fc52b82bd02361e3c3298675147634542ab8ea511f615ec0d3c111170d046e26a8a89057a02644958b47053606d427084e312aa06a40cd822b0dee069c30e89f08207047c26a809902060a5c7ce83750e761f5c1eb811b18b60c4c1298f670f5a065c19384750c564122081c09909aa040c1bc90c710f21f3403d8f6b035a135419784e1209a06a43b185ad051a187483182f486e32efc1ce42b58b5a0a3404f82e7030b039c50e4103823e1f6c39d8103218e19fc0c2410389c6138408f87db0e761f5c04c84d5218e03cc30e82350236040c189830d032e1eb4315423584b6393204cc4db00ee135404c803b0e7a047c679825f09c23ddc11a4099856a026486442cf92e60e8a15ac4db01321354200409989aa02647fa41d38b6e2f22097c2bd1661026604c84fd025e13540e98781003509e615691650569077625b896a81331354561809915120b245914099823e02643978b68813313540e98a71025e047c0c08ab9013216cc55e89b513d625dc56184fd164a2cbc56081dd0cd22afc13c870506f6092c52b427989aa2b045618b2f14e2047c0c08abd136a27ac4bb84fd164a01cc03b8abf0e0a092c52b8d391f5e268415682d10ad2011c813849b1851092e15e878f126624ac5b08b471242384a0eec4d51b49074e19782788133135456181d3013204bc26a8abd158613f4592824b023e0e2c0778b2f1582077469c837b0e061ce455f8d311f5e0ffc1fe85911bf1026626a8ac30132074e1678a88813304bc26a8abd09fa2c94561811f06ee074c5978ac10f462afc3828d3107fa0ffc0398077071641242c8832f061a1e3c6fc80991651074e39788090fb104be26a84fd00ee047c679873d04be1384097408181022efc5a88317072d04be7bb9048823f13542ea85d7023e114424c800b001a00e40e9803b025e0ca633e825083a7047c0e9426789aa096e3c0845083a7175c2ea84d508a21e0459c411f8ba2135408f81d3007608fc00c880704ce0ca412d878506e10ca626a803b047e006439c81d90c961e4c7d2425b84ce1e1408f81d309aa00ec12d823f0032201c4098c2d0e721e8c2e885b116322b5c54d8a8314d229341a382b904e215cc19483f10a0623bc455884d05360a741ce81b5016e059432582f905d61e447d0432989aa00ec39c8dbb2075099e0e984d50076181426a81d30076047c11f801910262a246168ac104b628ec13887a314e2201c56283190e7217542e88a57054e26ec10486c12002117c5f6919f081d096e3458394847f135401d87390bae17542e8825f04b601ac13386c10d12311a0e9c4d5023e074c8b58ff483a713540e98ff483bb2ad459781c114e1074e08f8009023e1e8c2e884d5047e006c3c081d281471b84051871883a7047c3d185d109aa08fc00d8b25157a2cbc26a85b10496174455a87a314e207044f281dd06f61ce42e891692162138c27081d30a85070654489eb12ee295c85f82bd0f1e24ac5a3884905360a740e080c3018a256428140098e722024004411f89aa047c194803b102638f2194c11f0ba213541fa8329003608547fa4329859e047a10ac80d06da0ca410a87b6859f13541678b2287eb135408f8e471fe9047e2ea84d5023e1cbc1fa803b185a203c341825f04aa144e626864f0c0610cc5f743f589aa047c0778ff4854f29c40dbd17d1589047e26a811f03aa3ff42e8811f09aa00ec0ea81b707ea035c2d8860505f23ffc2bb91d9054e144c34e8acd0cda28f234ec5ab0cda0f622d5ca130e1e28ca153c4d5023e07540db8653054d15de3298a71157645f43368ac51476201c64b45139b922a421fac577132106de08f81d509aa3ff42d591c909aa047c01d85d1036e144c6fd41b7823e135401d85d101ae16ac30285b1036e0be48ec91d11212475a153c2a7192d06de302824b0aee47648e891d7200a1e1c403898713f6270c5758aa7148622c452f8347036e31cc7a486c30d4e1ed418a89ba836f0ae448e8925114a22dc426829d0536216c2818c59018606dc1fa88388b57135408f80d7007617442d88abf14e207542d5451385f23ffa0eac4d500761cf42e8867d03aa138428945ab8c0a2aec36285aa8c0b0b4c7d245ab95122ae452b90bf0b562a7c17c8a1d1ada298c8be8d3d158a22fc4038f81135628ea2d5cab5097615dc51d8cf51246249467d884d19863b742be8315200a201c3db45778d1616aa08fc23f0ba213542bb811f003515de2e884d50c0a10063c08ab487ef328425d840113160fdc2bb4605847e135430286138f022cba302c4d51ff2135487887811ee2174411f84d5164a16c45448abd0e0a34c41ff83fd0b2237e43c78ff5057a45d434e8a568b2327ac4bb8b25126624ac5b08849169a06d428280b716be184c52b423f8e7a175c2ea85d109aa41240ea823f207515de30285ee8833164453b41d599ba075481d411f86ee047a12bcaad0832095a2b7d107158108564b9856f0429047e2bb811e8d332ad45608a9f1dae2af2348caed1572) (ReplayFast.packedGroup 6 0x53e26a803b080e053a0a4c4d5005600ec0798731023e1f4c4098149038600ac0d284d5007603cc3988bed01ae047c27081eb081e067c3e98813095a05248cf8465054e1e140e641a38f0a0a9a0cfc4d5005600ec0798731034a19f432581cb043503ce26d84d5005600ec0d2867d013203cc0d184e31bce1cec0cf837d0436075c74e41a381e61354015803b034a19f406b8149023e12b404c81eb033e0ebc10d81a3045e08ac5448bd9151d08ae1158785233e0a9a117c4d5005600ec0d2867d043608bc36181a90c4d08be08f802b09aa00ec04c81a501e607ac0cf83af0292070c26a802b0076052408f84ad034a19f4079821b0346035c02b878504572c6417c81cc80af2b145388a57158228ec18c846f00ae1ea20d1c1cb03461944313819b090608ec37f419f8cfa02140cf832881e7069401580f3029f135401d867d029e07e43b184e3215903ce26a802b0076069433e84e109c603ca0f5c4d501ae00ec1f6881309850786007838883a71a2c64b41cd950642cc2b941c396022a220e0cc2b0e2106960a484d52009052626a802b0076047c4038d450fae3154398814902b206940d6c67d1682454c045804f072106960a484d5005600ec08f8d450e62201c3eb8d3309c2138c03681c112e60cfc0d2414982921354015803b023e201c62a8099034f0ca4161414989aa00ac01d811f1a8a1cc44038c550fae067c32084db02b21e64270840f085e052430b89730115052626a802b01ae0fc408f8f0b100e1f5c01d8d450e62067c26d837d0c821e6428c8c5509c2103c7158149068a1c0c69991d5035a069a0e0c7b30f6e091c81941a794a6299452f86df142a26ac0d38a32835b1e6c15b878713562bf45668a251522290c84b8b5c834f34b46958f8082932ad45388a571ada05248f0419390be141a0c0c445198d058e33d8648828b2a4c5548f49148904761ea84ec820714e450e8531144502fe6198aec8057136c26a802b1fe901ee7e8873106fa01ea015c02b020602fc863410380560264081811d0c1d040e01587810205047639b811c8207026426a81030e6e1dbc3e784508207047c04c84d50206114408ec45d16fa4132015c4d500563fd2046c19503c1019662a811d0fad00ae26a802b00c70b248244055901a0d92015c05509aa0264031802b0036047c7ce841b22c60dd4032405580c6023426a811f01321e04560805516d604761be8450811b13540468400823704a4653408d8f021354592802b00c60234073811f0132060408d8b33157e2a248249175023a1f6c1a28145058e28ec0d7811123c905168ba870509aa26d44bb865d0e961e3c499892b126e347c5b08849109a05145a68699036a058c0888a3b04e20c747ec81290965058e2db816b0a0a0e7405b8271178628ea08ec4d5039a3a7a08dc74b0e861f6c1be825a822306bc6c9895c81cf135481a408d89aa0264031837500561d2c08f8f9d22c601961978ef11816045c08e82792116066411b822880c700ac26a8063003601943798b1680cb00ac26a80630036299c54c8099023e1d2c0888065056e0ae4525832f051a06848264065823e0264015806309aa006c3a5811109122b545848a6715322c445798a07139e2654592806510e6228c47389071236074c5fe8a4b065e039c197870519ae070c248892102362564092808d200e39fc6d4911e82371c140a281c309662cec3aa86c916a10196244874b09aa006c5848a9915aa2bcc5928911065e058c47588ef116e2d84433884d11ee2ff4525806501cf2c9c0d785ad051a027c17380e71459019617b8a9909aa2b0c57989cf132a1e9403281c30b6e05ac1a78ca10235058e197874b09aa2c2454c8af303a601943308b27149606bc2d6828d013e0b9c51691310182039c605850710e20d14319913680cb1c1417b8a99140e273c0b188a71a3e2d840a28b4d03862484280806511b222740c9845282c70cbc3828a9909aa2b0c823887902c62d7414d8a2d037e292c0d782e70519058e50389cf068a0d347788c0b11361404104811d1166236422989730786162a088c74302063932031c0630f0213540778ac080c713547fc802b09aa2c9408884010f021d2c4bb89eb136a2ae455e8a711512295c59787050496018c2d981c0822313540888400828b09bc365875682231d2c01584d50c260cbc01584d5164a431c594878f126624d45b08c450f02044208dc46b073a09bc18f4111865e2ae455e8a8914ae2d3488181af0569040e1bc87da8057026408f802b101a1f5c62a836f04ce08ba015d0c70056138c081809909aa1384088904d12a5044626a81d70352066c428822a820f07447e7403181920aba016c031005a141c4dc402b823e34cc26a900f09aa047c04c81030986431c11a811b1532299c01582b9034e292a015c11b1622040c5408a9914ce0d1c26a8ac315e6281c4e78995023e026469984c3218e08d45929175034e0a1452582710056051448e891b124a2294436884d08220a741cb839d036a02dc18a8165035a1f340b1810702220bfc5c382090f7225cc0d88248828b292c1388a81028a064425d8aaf0cfe086c0d4819b0c4e1bdc11541918eba1d6c32986770d861894557862707c606c41674145949609c45338347036a076c0ca829b114622945e088bf072e3e042f38315145a0a4c04f80af04a6)))) (q (q (ReplayFast.packedGroup 6 0x3b6c059824500c104660458e3881cf035c57440c595d2022e26a80f880f72e0c31581b1035238fc23b806080cb2d2c776406380c6251c3bb8fe3167a41da031d03519761e045fe8a3a808b002402287df00c62c7c58b87ed0fde2bcc54c897d218d018e00480450fbe1f743f38989218d01162d8800900c6431c0328b11163e299c58e8b170e0e327c4be894715e632ec26a8ac300f6194c0628b250a6614bc2e985cf145a2abc726808b16122ff452582770089031603d8ac300122c7c58b85b11622327c4a38cbb116e25f453380e7018901162a7804505da113410283f1036a18fa062c653162e2abc33b80c5149501ee5618009163e2c5c2d88b11193e251c65d897d15e6299c03d8519164a14cc29785cf145a2abc04581c516122ff463f8c89149501ee0048b1f162e16c45888c9f129633ec4a48d1f128e32ec45b897d0e0e299c03d8aaf01cf0ce40738b0917fa08cc52540e794ce16c4004867f011631f456a90eb0a0627d41f88a2d0c9e0b8c0ba907103b501ee5798b17097633143aa857d0d860ce43dc406580ca431c031807b09aa25f47fa407b89aa431c031878100f6194c33a8a3b018b0b84799407b89aa002403190c70f022b1c2d88abf193e252c67d89491a3e251c497830f13d625dc55c807b153e03143c78b250ba6173c0458451038a2af442381b5220609dc5dd40c594ae0adc16083491475022e33f8009029101ee29d84bb19aa1d542f7812b0d921b2c2c440638b62002403181c5218e01ec5888b1f14ce2c7458b8b090aca251c45b8cbb17fa292c045865f155e06942e085c309aa2b5456189f5145a157c0228efb0bfa45d2045c0090b622c7c2b28947197622945888b091532436c0e28723034a17042c7895f15aa135438d83fd13d204cc540407b80ca431c03188dd00f61974073407b8b6206942e0878100f63f8c2b289471292229465d8d1f1d0e13544bb8a8914ae2af455a8351057a248438d8e7e80f70024218406380c62c5c032c4d521e1018e89590c70b62002426a806300ca06b44e78a0715862c4458f8a6721b62a643838db3128e25144a4894d114a22dc4888d1f109a45d441885ff0bf2178c2e085c30b8e2b544fa8a2d011630e414e80c50232292c1388129032201ec3a7848b0d5104660ba8d1520aa04620d6c0650ca6002426a85b10cea19cc0d285c10b86171c3c0878d158e2a2452b8ab51a1a28742288a3b153e073c02281af05ce080a0d2c009106245d20a4c5cf08120e0a032c0090b6201945888b1f14ce436c54c8a810e0e36cc4a38949129a229445b8d1f109a45d441885ff0bf217d42f185c10b86171c56a8963145a022c60e829d018a0524281912d155e05d45258ca31e0e3b720bac2e70691052650389cf07e20464525827102521d74246807a82331a04128408b9532299c15b82b90a8e292c34080451a2a4154128406589aa16c40049175106217d42e085c30b8e01946d98947129222944978d1f1ff21e045448a57156a114453882bd23c21e3c2948a9f0cfe466c33f87071aca328c1328119035e0802032c0090eed018e863800910f220c42fa89e880572a243fd8ac08013022c01580090b8a20443e984d500760fb402a80d71c62018c8a1878500c9022e01580090b8a204426a803b07da01541d78c01001600341948e251e460b9419a4063801200ac32b85c51022135401d805501ae3b041f68ec31c620c948028bab011615742c68fe909c20fa414c402b8056018c26a8e111fe9026639c8d3880c700ac0318099029232dc58b414980c600ac3a588dd07da00242e281491f1103ce0a3812702e9018e04c80631c9a00ac07988dc833f0dd43eb414f801e002c0068926813300ac46e80090b8a135404c814f1f12166c824414f89aa21e48244149801217143eb858f1172129464083031921026607980090b1e018c2e283ed0132002c64887f70af62dbc4a040f3801217143eb858f02b240cc5b78662813300242e283ed0fae13543c0876e80f709c40dd81750739018e26a802b1fea00242e288b904c61f5a02ac73d0fa500ae00484d510163fd2004c4d500561f7402a80090076006439887d3047e15e2004c00900aa00ac3ee807b1d7e018c89c407b80aa00ac3ee91510baa175c59b807a801313547fa8055005645448b580090b5d015601587dd09aa015404c803b07da03cc0a485d7075e12b478141498016003c0068fbd063642a44e540f38fba38f47ba873d04be095478186830a25026602a88dc80c700ac2ea85d70c01015601587dd09aa0154079806300760fb4254831b0016003c0068fbd002e20147b1808680c7015404c802b0fba03cc2d78cb700c601ea079c5d718f1018e397914480ab00ac3ee84d500c600ec1f68055075e391c077c00b001e00341db405580561f7426a806300760154341872709a1015601587dd09aa018c01d83ed00aa3dec07787d71a8a1cf476081ad135d03be26a802b00c600ec02a85d701de0dfc0ea80f2823f14646ee8dfa81e73dec8eb8f7b23aa201487c40ef8bae00ac3ee83ed1eea43bc043800b001a09ec7de40998592431a031c4d500c600ac07785ae80ab00ac3ee84d501ae21e404c80550baa175c10a85748133135406b802b0fba165c2d7407b9c9a3edc7de402b89aa047c04c802b007603cc39881a517da053c03d84db0291) (ReplayFast.packedGroup 6 0x35c011410f8d06208c3cc855501cb004c802409d9c72259c85b403593b22b22011cadd0f0e2ada009c683002600540d48e21006a058c3b08799004615742aa8762804700d40b187270d06004c83882d3002a06a47108761013a1e6428c86eb0db21c0c376823f12ea0bac15b8c2b0c52280c5ce82ed09e2417c011810f013e44c407281370b6215ec6e8413792de251c43a88b704321e1452b81851569039682f8a691d5e4024072914a821f0a4c82c8315054e0ad44a6884d0f0a063204ece0f19f21d8a01ac3f1013a208c01a409d8d06004c0d486291406305c00a8b9d0f3210bc3b18e0f1f52103c3948fbe806b004c0d48e210dda1bac341907105d60b4c15b8975182e00545ce87dd101e1d846708199006a134c2924035806a02cc7ee905909aa39cc6d78947114a296c56489d9173d00d631483d50ec63dac0118b4f1ffe027401a9059021e07346e9809f06060d143e189471296326c43a88b719f613b409b8219030a0c2204ec2a7073e0d8445289470f0a40246d740239642039c0d140138d060274009831b10460c7c01184ff05a60b740be8bed19c2379c20683c9081607642b380490c4a07840bb86fa82fb0c6c411809d0ec20bfa011c09d059e103404e82cf0792345418d86830c4a1d8467081db036a205c40783f1064a0c7c4118619173a18bc1648e6b05d631f414d8023043e068c534817d15ad0b3e3418163059e070a164c31b10461a0c04e8325063e159c3ca8dfb101e205c3ee8013173a345431281c300921bec376876107e202bc5048ce103b601cc06c80fb02ca13840e68dd3064e22dc09b82c90bda23d44a78daf20b90c9e47b89470bda36bc57b432587ba101468a81c2863f135c04e431b813a1a0c1368c9707a2070a184ca1f1596332454542c395ce1e1455b429b95d22b2452d8a3f151a2a8c51083511f81087e5598f9f14d62b645188e391f8105f65588a2f149a428c7e0410d92ce0a6a04ec68314060c2404e826d0f32070c0be85590aba10bc6f2810c82fb3ea4207817d03b607e2086c68300b2280c04e826d03860fc43cd879901c20c245bf8b9d0ace0724030842f080e10cc4808629050e05f400581db021a23442719117043d05f60be8bee83873b940b1409d86121a0c02c8a0316fe2e7440b882309b2025c04d809d0df6018431283e308f6070c16087290e56103c64241c389fe0b4c2b3828f063a24e41a1409d9046205c341805909b2138c0e68309101e374c04d80970fba280c5ce805d013a058c32682ed06261c0c395876103b61894169893917f621141f4828f068a467c18a8ae90f8a252c4a68cfb109a17b40c68785151205cc50e418d945e293454d8e271505027641188170d06016426c84e30b4e0c24407809d0136025c5018b9d07e2070c18d8647063a06340a1832d05860a44169821e863b0bac17c83230c110b0e2d3818d02860a1c5eb8567010a076410fc2a715d21e1410f41c387e2208c40b868300b2136427181cd0612203c6e9809d0136025c3ee8a0300ea01cc207919f1ffe0b0c0ed84ff05a62fec217828f068a070c18a86c315d21f0c4a38945116e24f428187a915ad0b0e411919f1ffe205c0e685a7101e374c3ee8683173a192c5c987611c42189421782c31cd60a1c0a181651b9617b447b88f5116e253c10c81c720b90c6e32581f90e56002a189c1630e520ca2184c68309be0162150c2b5128e229415082a320590c0e196830885ff1a0c312872b0e523a945bf83c907ba0f7c007864d009201840ed84ff05a643fc18184dd05fd0c0e064831285db058c3418acb05860bb452e82d304da31ac3b083030c4905de0648177062702bc07d430395ea13c48e342ff89ae0f742b342ed82c61c9c57b8683059e29045ce8a8f0c9a06d43958703052e0d4415c81db035241c471082eb0dd6288c82f80c123121f02167cd490ec23a92164c1b515960a5c3418b9d151e00541e484050816345431284cb1482076c37586ed057205f457a8bef0fba203c57b835105920a8420c80c11412288a164caf7114a251c0e38dd309aa471a161c799104613fc52e879f05d6288c5658cf715ee0b945478351056e1f7438187c1128e22945ae42c18c961dd40be81da856b34a485b87c0855f2a341a88a5a853342ec030428585d21e7213dc8b71e4109e60d8806084ef1c3c535426989ce156c7548b2c84cf1374856828c84bf2f9c55285371445096e21c804884a71ed43d983311301094602785a284971a2c3cd42499d7602c43d78ba907c213ea123cca319ca34a211fc24d08c507de0fb8c68846b057c10a4233890216a2117c40507ba1122115c061170e355210bc1cf15cd08562ee80090bbd080e0d79048840312142d441d583aa2ada0f5c009038907563c08ae4839f1e0c56e41cd93f22b9a0e1c67f0c4906ee24f84ab0c2904b626b812c835b02cc16984ff05220a3c310814109f505261728dc6826711cc0248104825b1364494410581660bac2ad8f5b020904ae40b800482330ce440d87b4810320643da87b30b3e2ea2020ca6b153a28c415d81730182178c50789d7133a39c458d908d0232022c5428c71042e1c3c45188a9114a027c2d985b71206311442f8cfb117e03ac28382691f020e644328b3b149e0c54096885305d20204020829508e2108420e819d035e186c5814129851e)) (q (ReplayFast.packedGroup 6 0x22400b80690caa0ca48a640598d120162034c1a71f723f0c2da87bf128e32ec0d38fb9124216d4006800b001e0cc4457888d140201a43df8b73128e22dc282863916be0d0a194c5e306260034007800b007200cc349844d0ab20cd2118c1a71f720034005800f0626005c11880890cbe0d247e1870d1e5508c61a48fc3034e3ee42da800d001e002c1bf803906520c4c00b848f0f7e0034005800f0626005c476866b0976069c7dc8331115e22344a4894b1a3e33ec11886cf0eaa399c2f48dc30b110dfe006800b001e00e416cc3291fd9069e26983350016003400784d30072069a159c2d906d60aca1b2c3491f850c4e5c4831286c3205c4c74313801a003c00589551fda0034007800b00720c4c19a434f8c5a1e6c14387b4869b02c40804349801232c2198cb8906610d0e5c9893e86630cc4006800f0016255478e8fb90a3a14847cd8db905f20cd601d8cb086633c74726800d0016003c7dc851f17122552196c06d00e201bc5c441e185d201e2062c3f91a8e268a01bcaf5006e030e0048ae6811b023410340378bc62b5c82f80c2803b152461d40038f022cbc3758d84800318bc86e832d1a7e21d427e80c520be19f40008be1105e38cc0e9912517ce000c21f84bb158a00dc5178a4d09d2221a001cbe70b0225dc4da8a89158207845318a1d118605cc2b78a3b19f6007433b8002865b2b1c2c08b20864f3d0c08c8c35040102461728e9d179e075c048432585d63364704815306450c7e4038ae886371e0c573430997da07e62ce864c81a306bc3118047089d033e59a840d03a21a040fc8107019e01646858d0301a10c0e19c86eb103e1ed217fc481052630ac27c85a885db0c0c17f82ed0a4228ec55e8e1d15810bb651382ed14250c0e51e8acf1c3a2b4a17fcd0d0b56289c176ce1d14550b765358ad9158e28c454e8a850a421c3a167c60d0c2a04ec0c342a799963b34714412f825e14ec3c7429b9bfe252a11fc2710cbe12ec01e81730be223dc47c88951a7e347c65984290c6a262a11ec70d0cbe071e68b88d2825b00245464079802631ac8028c6b021e004c83a8f1f1382010c341807918de39ac2a28c6b097e043c00981c72012426c2da812c838f08f473585451e3e1a0c3cd87dd0a3231ac25f8001021e004c5ce81c7018608fc81740c3818628ba11fc683173a043c00084bf1cd614643cd87dd1e3e151411e81c7002608fc4a388b70f06141451280c114bd08fe61884d5055d071e56c8a8b14b20c2462881c6847b08f403cc10f09aa2b6c3418b9d09aa2a343c58683173a004c08780011cd612fc3cd87dd1e3e27042a284d5047e374c28c8079053617b40b98a20853723dc47a8875129e1f0c1a28e9d17f6075c05b89c5013e0a6a03cca4f0ce228c455982c502e600f42f688f710ea01e48c680ec847f08fc56d426b951e29745118c7114ed030e54d80c314d104e604e8af7153a29ac5908ad9146210dc5424001827213540004037945e293457a8a9b18f62ac2000c00105a6004c09c826b13921a0c27f854513823c7c25f810f173a374c5648ae9054e26940eb84d7006d0a9e13687dd09fe14641698e9d17f6075c05b89c5013e0a6c438894f10921efc28482a38e0635ca14dca21151a28fc1628b8084d7000411ec68305b904e600082d318d60392049c4e10436075c6f54091938a024c19a400180261a0c00082e9177a31ac04885452009024600082e918d61a0c5de80130122156c80240c5a1ce29a2048c00105d231ac009856d0d062e74009810f000203c41748c6b20ea031404880d70399024617485e1008631bc11e826b02720242135ca2109c2138c47e423d95921384271899a827309a409640c39642402406140c58d062e74009810f000203c41748c6b20ea2ef428c80c51cb60a9c86e8581145e2a6c804870e818b1a0c5de85191a920ba463580f100262e742f08043018a04e45908ad91462116c5424139827208f45398269918a1d3211ec5fb030b1d3465f8c70818b1f7450c8a9d151629b42da80c11096251c45288b7054637140da83f10ed2193a061c8c5038d00062be8013053600040048ae7014b00240e740018afa000473582eb0d062e74087829b20be02940618dd315d2296c5648a21151a0abc46287c2818713540c240a589a60612000c683173a043c2be81850536417c00985190ab615142ac823d059e41d42ac855b0a32139c0008a9d14d6293c5968a31156609a45b38173007a03ac4388b4718e2031454240018002024626a8a8c8003156c5b38fd30b0a161c2ac85450ab6146427380012135000e01e817310ea229469f80eb1d6210a4711840301720f14001400186a21d342da89471296253443a88a5116e33ec42680011bb6258c50989a714363ac4135885b10b221bc41e80a50186023c04842cfa0be28bc5268af5153629a4590900915ae2ac47578173057600f40608c0f1abd08f60c285450ab21a0c00984d7047908fe6e9823e847b37ac78d8195047a09145b68ee6847f2ba452d8a21151a0abc15d823e85930f24773429b902e3df211fc51911c22ba45648a21151a28fc4ec803d0fe2303c0b98d5e830b03940098184843f1e1c56e41e18b0243d450e41a3959a1e1c55a418d8e1e296a087c0130d06208c3cc8555021e0616738802282fb2764283417786220c2c0ac8f40826f) (q (ReplayFast.packedGroup 6 0x19dc5fc884f1966366c21341378d2626dc1f283bf1d9a113c3038b5909f504d62a5836282430df400540f58f6e16845b240b59eb22b0204acacd15220f6453c408ba0b61f5425587d680cf478c58d404b8096137c0458ac9012a022c40d80b500ce2a3205ac4d90095019e197804b00ce025c147406780ce025440c880701162ba416980b481170254403808a816b05dc56d405b99e23e04512404b812a205c40388190fba019c19781211166012c06b805b026a03d4146828f016a44c461a8311061a08944788345026e065c26e8ea1036a074456f8dd315d22b8c6308adc832f035c26e8ac915b62ba40bbcab714b617cc51040f5812a016c09a804b01ae04844598817100e206c40c87dd00ce0cbc15b82e905a63b343c9879501ea0a4c388809f226230d41888c15061a1acc11281db068a192c09b84dd079a30a45fb8177144e2b3c55e8a610be62bb20bbcdd302ee1f1c3868ae282ef3ffc4a38875116e45043c390d481eb0cbc12288f103663bc4188817701ea00540ac805d186a0e1c360807708c1016e04a832f032e0a3c3ca805a832f048445986f70dc20cbc86c804b01ae1b0c04a8817100e206c3ee806722620c44186911704120d1400a81f1035206643c9876309ca2e3456f8ae902533f8c3e089451292244468f86ab05520aaa02dc067065e4364023812111661b8402580d70d86025440b8807103620643ee828f0b5a0b4c3c981a90c4604dc26e83d11ffe374c184844b126230bc4728fe30aca0ef4814894719764114469910e809704844598095065e012c5c386f5016604a42d687950c4613ea025c05b024222cc04a8817065e0704025819703f6069c03086fd0166089433741a7812a019c241847f09aa069c02382310f26113a0fdc095026a22cc3618817100e206c40c87dd00ce07ec26984d5034e374c26b82310f26264427f8deb11ca03a46178fe320ae1c5c2238c4e83f725c437380b307d5065e19782590332362433780b312e1012e04a88171036012c033832f0f2a1e442ac828d0252010c0cb88f10dce08a412c82048383025409088b3102e201c40d8819065e3bc4188815903820a3c26a8dd883830c440ac82d31d9a1e4c3ca8177070e3f7c03b8f0909ae134c26a864b1df637644b084fa80b70484459805b0476135407a4121812a201c033832f0f5608e47af8121132608dc2798292824307040cb8237026e048409f81fb051e1e4c12bc3cd0c49048605a8061051e19bc24087930c49025619787b7012a048400482398b2603e204ac32f0f6a1edc24280ef002207ec5b280611d4e025472c41fb80b604fc3374121865e1ed43db848501de3d7c11d899300c2070409f81970cdd019e19782eb1d720a3414780d7015e02a407a823700c2019c3da84850f6d019e19782eb051e02bc75c80d7015203d41468197046e206c4038067024201cc1148971026e0184459848100ea205c22c86b90e8e07ec3c88625004507ee79b8bd711e104860908c15070e0c3209bc07100de01b400b40f5865e07ea033c807065e0bac75c80d715d20cbc175828f015e0a3475c80d70152095c11b8061032e03d440c880704b6374c3ee8137047223c4033822912e2273422c86b90e06099c18683450f8d099e41d80310241095e1978ef106220dcc0904239865e0bac14780a9015e3ae406b828d13de43640d481b1170e03d445983df08ee189433e8e63019204841868239068a1c4c35c413785d60cbc75c80d710320a3414780a904b6201c6e988170fba02bc04f89471296326c45b8cfb026e27bc8cf90d903522e1c42280f511660f7c2be86250cfa1a4486a8e6309da02dc12b8505198a2a8209bc32f05d63ae409b425b85d6099c6434135903604d45464231865e0a3414789c911e202cc0fdcf6f1de1069e19782e91efe42ec1478129015a02cc3738ea7024201cc0ac82291de104d640d84d50269053e6e7844c826b035c54640ef865e1ed43db8ba5170e1bdc09a8c2b0352445a065cdeb07a21932043c80705ca046419c90951e86032c043897d0aba1a8a065c33902320b944038f8f01132e1c30f9092810f021c1dd87d702763702043c36f06da210c1e08241050101a60048ade80b3204c4ee89e31d0a0d2201cc1730a7a17c2007cbe10aa20c9464380cb03f6096c28b400d9aee2aea005c0171c9a0034007800b0f020cb44aa403393021eea00bc365001a003c00580330626005c3f787e1010e03bc49d4033801a002c0078313002e280402c8fbd0462021c1a48fc313fa387c1a880331276206401c88ed00d2074c5a48cf1029e150c0404069801e0034005803911da01647de80331276206450089fd1c3e0d247e18231010e0c4c00b808900d21c34782828511ad00e602c8fbd001a003c0058033127611b4658403386923f0c1188087140227f470f8351001a002c0078313002e00e43d2803316920ae428a81a706120b620d3c515140227f470f8231010e1e940198b4906923f0c1a881a71f720034005800f0626005c329867d0d2602247a58f9a806708c4189800f001a002c01982e913da1a5478842d982ae022206ec0dd0c7908c611880591dd23ef2118c0591f7a0034007800b007215544aa82d900d301647de8555066901661a482311f360034005800f0626005c7e1805901121c34005800d001e0c4c1188f9b00b2) (ReplayFast.packedGroup 6 0x2b045448ac5158e20bc1b28f17143900ae01c805f00ca3e545629005020e004c0158ac114762a241958a71057211bc45f88bb114a253c20881b51a461c0c3988d13158d000602f8039200a01947ca832b14e2025c51d869315122b148cf8a1d014e2ae40008ccb0f36044c009880f00762b1c6e987e2822720bc086c009156d000602f803900ca0cac5389005050e088c31386c30001029e01c805f00ca3e545449005065629c404b8a3b233e28741628693158a157413c84ff0f322b1c04e8a570fba208c560827108de029c086409785d219140d78ea302ea356c19b81b680cb00e480280650226025c2ae84c900ca00e48028113012e1a4c2ae82791476076c158c2b114e1029e52b9103014d09e6408879883b7019408980970aba00e4802869317d22a24562831909fe0bdc52b8a63158e1f943cc88231582375c138846f021b2af408688bb036a253c69187030569044e01c900500be0bac15482790519025e1588039200a436451d806502262b045628a7103b62b1c0048ec31022070455e8a8900560c646eb8dcb05a609b46048bcb051e187c2a581b1012e0cd427241db80ca044c5608a9f0072401486c8a3b0cee287402f836d033a33bc0ed436d958a4014083867d06ca470454443658fc219dc162827106320d2c602863083b700e456287e1200a436451d828d0c5618a416982e50d8619f45448d69048d044e087810680cb00e480280650026041a032c039200a0d9401c805f200a076c0d88061055201940d482b114e2000414780ab0226041c5eb814383a2159a089c039200a06a403681af008e017c08380d7845e1014267849f17d9019602f8039200a076c0d8806103522b1436187a706da189403280d70b4e044c1e6806c82270aa40558113051e0c340a182e5232501960d88061035218941549191158206bc51d8a7100ca0fa403680ab051e0b4c1728a57151245f46eb8abd08120c22032c065156d0db601c900506cb19f408342a985d63e5a0edc039200a088c0ed86c30c4e18ac0138ab684471b646fa41db9582076c1118a7084b71a540848dab0c52110402141db957200e4802805f01ae36b45048edb20b207345448a1d22620adc16982e9061a305412d8a5714760d140ed8f81117e230c4528cfb053a2d6c1548d6d157a0a065c68a9e844700e4802828d00030b4c172800080af0eec1e08255050100065628a890632295c17b919115822ae417482eb1476015c111917d1bae395445f8abd0012000201cc0391c222ada09fc13f07dd00e63ee8807102e206c40c8ac715822a2401c83650e061c3455e86891cde19241f88ab9156a16d402582f914e23ffc46f8e6c86cb00e440c8ab910362a2440b8ac1100e2b1c3ee804b14e2344c4a3894d114a2134083834d958e2a24538834b05f228747c08a3b05d200946ad91e0853303e4538403990322ae440d8a89102e2b044038ac70fba017c54f856f020e0a6455d866b009629c455b8365074600e44d88be71bf61c0c1a6836314750d9655b8807158e206c544805f1032041c14c804b14e20d2c5d4881715822a7c55d866b0ade2ae43ee86c306ca28ec67a8919129e30c426d8ab486cb1a2c7bf821a8073012c53888191572206c54488171582201c56387dd074615f44d887031a260d8c4a58a3b19f61a2c01c8495177a28742a88ab486c73d246728d12853319f453e86e11ece0a643dc434d8d162d0a02fc05f020d0d0e47f82a8866b00541e98e3e86671a4c11543318b9a002a083c03b156d017e02f90050dc619f432286250c4e0f8c23a83df035201b46c891ab1722137c399800b1bd624e4083405f9aa61b9c08c8a89009629c4040805f00ba38fc8d586bf0d72004438882090e061cc418a8ac71cfa0d2c43487c0801f0b7c7048c8717a6003a196c819230d0ca68488ae885ab2d8c66341ff89ba136c35d86c108f211820e8c4df03fd06ae2ad82eb069901e602082d302e22ba2020cad90096178c16e80411ba5009603c82f90d3e2f6c7dd81d11e0205740d58385004a098c16a864e8407080c55c431391d22e62188c03b0045072e2cf81ca82b30c441858159070d0bd64028a8c85b330d43da42ab98ae0aaa158c0d7156d0aae3eb8f750bb6002a154c805097600e214cc0d70096169a0f3c2d320e206bc0398e6309fe142c06a407385a6398c039815d03cd096e112831084b3189c31281b107ce0182129c52d04b2094c08184dd09be01b4824867f03e23f2464982f504b63fd2133c9810c1a365c3d9847f0df9096e19c8821175e1ed47da865b1301040e08190aa84b314b420482538dae28b45618537155d0816557851d2191080e2b785e880e30ce403882e1051a09d410141ff89ba01b20e5c8e90df901c617084d900e20ce4102828c8343206c5da407180e2120c26c8d1505c201bc0e581a1033607fc37c86b31a321a120ffc68704fa07fa102c1a100df135c036c06d00dd01c61708dc71f2a0a62037c07100de002a086cdcd186e0432046c69b0ab63bd4021808d040909163958729001508ee56c8009159108e653d8a9314c231c4513423780122b8a118cadd0cda28fa114c00915c9038e37580e2820f06540ed40cf820e033c0e88b3516f6057415841fb8bb6176400541c1902a20444ee81a78016172c4ef4199810e2ed20cbc253170e168419987b682ef))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd45c386f7038624cc68f884f0f16094c50e81dd008e35ac05586230eda080c2038ab70d5a045402289408407080c224421187ba1014117820388963c242b4849f18a5077654f9107007a1d54151842883b701c451d86e1157e2e1c361867f0c3e2a7c615856b1e862b1a0e1ca3b1faa070a0a0c0010f1641240a08d8501222a2419c87b90d5a2ada0a0c0010f1641246c2809102822a220e1c78b04a620fc50e414186721ee40a0867f036f03e40b1c973156d05061e68bfe81230504048414d81560a4a0a0c38b00620004071878b209236143de883122ea2ada097c0ef0dc2365c5d28005028201ea071c031158200043c590491b0a038c3408a3b025e0c541978339067e0d045388a8913022e1c400842b158e0d2c70588bd117621b44a782fb1a2608243818f19061d04be000878b2092038c3408a3b006236144be8a890226202c56380e51b1a1ee2089c7b50f6e1bdc4c040e380021e2c8248d8501f226040718a3b1a821bd45d48eff000236143c590491a8201c454486f5035e3a8c52b82bd00622b0440086e1157e1b0c563830f06a230e479d81b5128e25144528911184e1aac10481af0bee066c0e88d6c81c700046c2878b209203e44c080e312fa2a2207cc6f723b5038e01880010f1641246c280e30dea2ea40728eff158d03960008d850f1641243708abf0d862b044008675061e328c48d89191222253c3558d130f82082488f8a7081c700c4000878b20923614312842b11662b1c053ca710f720d2c56080011002361418a8ba91c1611d445e88bb10da253c17d8d1304121c0c35e830e806300043c590491b0a19ec37580e316fe00c440e89810f760ce45d48c1b0ef500c60008ab9014e2a244018d850f1641240718a3b058e19ec37586270352067431280e501f22a7c29a8d011256253c08981630c9a1c0c3938245036a2b1c2a087c1143a0d140184113800236143c5904901c628ec55c8803153e0b1c29a8d011266213c33c83d507e20f24213806d007a287416880a9018e3e8c26d8ab681f300043c590490cf6044c6c240e580022ae40538a8910061e2c824867b1b0a1bac31381a901c628ec3128b7f14ae070c16480e50ef60b044048703158e0d443e08947125e03e454f8113829a2ada07cc8030cf204ba072c42d1fcd029e000878b20920c0c6c240019586029c0008ac101ca2b0c0008ac11ce22ada05dc5cb066100060008091821a2b1a006c1d109ba46b42a68e6108121cec226400181222a240538ac300022afc38387ef0176252468f80f90cfa1a2c55d800d1a5a28ea07cc0f90176253442689491a3e251c452809115121fbc5618001157e1c1c3de80a7022604d455c81b715760034025834d153e441c3358754836f2b0c0538113036e076c8e98a9e83b7105c62f81d0836f2b0c07c80a7022604d455c80bb129a21344a48d1f01222a243f78001157e1c1c51d81b714ae0d4415c8c39036a2e3454f81cb8cee3d220dbc96d147604d455c8a89143a3e041a5804b14e1044e55a80f90f4a02ec4a6884d129633ec4a48d1f128a24444a388a501222a243f78ac300022afc38387bd014e25dc4f589b50096044c5388819157216d41a68a9f1bf6441c2de8e670bde05ac0ee866b0cee2aec3c48a3b0a02350410786c30d5503e605d89491a3e251c452809115121fbc5618001157e1c1c3a580a7158a4014363867d01f22ad40db81cb143a258c52b82d31e660cdc51d8a9f0cee328a0e5c2eb0ac22f5a0dbcab50f7a2a24417811381c209b450e896314ad03e656180a7200a19f40008abf158a1b1c05d89491a3e1ef4048874b01f2152c2a68ab9105e2a7c2b58c97147503e656180a7200a19f45f08001157e2b1436380bb1292347c4a388a501222a243f78707177a13fc51d8a5714c6328c60e8677036a0a0205dc09115121fbc5618001157e1c1c68982b081232b0c0538001157e04345638091156a03e433e80bb0e82470455c40bb9586029c07c867d01222ad40868ac70716000455f80bb07020bc46f88dfb00522ae456285b5156e06dc14c40bb943a25144888947116e2b0c05380f90cfa024455a8001157e043456387070c5e25dc1728bb517ae00a44138519158a2ae42b386c70b6a105c35586a90a0632a42828dcb016e02ec62e83db042229c207cc091156a2b0c0008abf021a2b1c0539005001a0b9419c82751f0e28ec54f80cf1572428455b40cf8e8233942b540919586000455f874b021a2b1c38380a7019e4014006881b00963bac66982751c6629c455c8a3b153e441c4c887ed0ad6346c48c8a57129e367c04840cf89fa2b0c0008abf021a2b1c383838b014e18bc4f589b50cfa2fac55c87ed02262b141728be10d8e332c50e804317ce2a7c8838ab701f229c40db85bb0b72072c48e89191a7e253c59e83571b96140406788c9147619dc20141cb8fda1c1c2b5875b123e28ea0dbd107153e1b1c55c87ed0e0e1d2c4bb89eb193e25144a4894b1222347c67d86ab0ad61d6c10184b5041e08b413941139586424455b41078012401419382e506723d0c0e58118814f041c5614097900e01963eb87d522c6017e255821480731a34136402b81ee0a52000c039200a280c0008a9f00be00e4032832b14e23e548028a3b020e19f4009802b1b960b4c1368ed9033a025c00487310c92192c1e78f92812f) (ReplayFast.packedGroup 6 0x345410384410acd00c601480410006012c0078fff00f2025c2da87bd0e96423404e8c31128e22dc10e82190076063450a803105d206bc12d40978f7a02743a5908d151e09ac53b80b9114a0fc44a388330056024e3818bec80f301040078fff00521ef402580030e96206c848812f1ba601e41828a2314ba29dc1aa8ba1195101e63de8dd300061d2c00087ed1b66251c45b89d91c89010652c8041103612f2020c0290006003c5658a1f1516010401d8ac88083012c53983550cfa010456886e10e3219a431291ab049a0f2a020c2bb02e61fb43838f3b187225340da884d1f020e7451e826505d22ee2014c23b001e025c33e804105a621141368029100e2bdc03c867d04da201c029809315d1010604b867d001e02d440d880715ee405c02082eb20e2086c57440e5835e35045c387ad212502d604b867d001e012c8ba80e1176a02d46e982dc816b19f407c8bab001e03842b3833306821e6c15b8bb503a6047c8ba804b00061edc2be8d0906120fc405c80b5068a1f5c2d88a5b0ae22a344028cec8173288c1358a5d115203040c940b5947e05f447788ab109a02d450c8b5d14a502d67c08a20812f003c02580030e9602d405c812f01ca025c48a81990116276c6a2810d82c20852072c04b15ee405c19480671f16010205cc03b063d02d601d800f00061d2c05c8695035e22840888719100e02d4559865f161902e6001874b0172206c0cc8328817300ec18f800f108a0b4c01d80030e9604bc13686530d2602d404b8051068a342418a8e63016e2a8c0868ae1147e039405c410d96ea2bb40fe83f90245039625d8adf07f21c143a881e51d6902e6546827115be0fe428388eb11de2d8442683a121fa0e5a05acdd320dd00c65b382ec80571fbc689400f903202040898341170d000e00087870f0a1e040018b1715fa2c640078af108da2b8a007c0030bc6003c571800909b60c1a007c00300021e0458b878715fa003c33e80b4801f00040018781162e02d4000878700062bf43c08b170062003c2f1802b03e2050c3cf402b80021e1c0018afd0f022c5c007803100862ab451585330bc61e1458c804b14fe0adc17282d305d22a5c5328a490e1e00f4569800d152e05cc29985e30f0a2c643c08b17009629fc58d908d005639b4275894710ea03b2018c0010006003c51585330bc61e1458c8781162e012c53f878715fa00c458d80b901c6423c54b8e6d02e6251c4a58ae3116e33ec2f784af01ca3b341698ccd1bd103960f8821a81c70b947c340b9800600043c08b17016b00ec5714031809629fc403879904da2ed42a68a65152e1c3c569402ba11e2a5c67f8e6c801f178c00180010f0a2c643c08b17009629fc3c38afd00621f7440d8807152e2c6c7368947114a22dc0078be115a6146c2828503016e467c1f88be115a60bac83888071036012c8108bd717da193407c8261050629f41c18075070a2fec1848d41035e081c3d6802a801f19f43498695160e2ab45e289e7001e2b4a018c00100061e1458c878715fa45d45714003800600043c390050f022bfc7388adc8007000c00087850f022c74009801b80762b9a001c6eb0006205c346812b069d000e37580010f02000c00d8d051611000e00186eb036206a40ea897307460f7c271806c803700043c086eb000606c44c2862f03aa25cc26d88b30035000e375862700021e0437580310256388400140318dd638840008781194a18b4001c1eb15c9000601880010f16000c0f58ab6814f1b2c10686aa80c720dc42e835910c222d4107832105f501463da87b7170e187c6154033821a0cfc1a08b8701c500be41082cd051a187c0d88032800700c455e80010f1641246c2897713d6014454480630d861b8437586f500062afc05a8ac117522004053810d158e039451d81af1d4604f452b8b2905ce287463183511872251c391818f114a0f1c249829d017a02e4017410d9016044a053c10d000236143c5904900c61bd45d486eb158201445448031157a2b1c41880e501de28ec53881af1d460d2c09e8b2912ae0b9c081406380a200043c590491b0a03e4053806314e2058c4594063800236140188abd15121e2c8248ea5147603e408a8131158e0b1c33286270352189417b834b00c619a453e91ab03920f7423084a500ee07a2031ca8900022b1c3f580310f1641246c2806321120e8c4a383e3125e14d43c74131903a26043bd87bb098e2ea2053c0010f1641247528a3b0c4a361407c8051021a2b1c54480011b0a1e2c0028831130222cc0534115991e32344048ba9090211f431681af0ef5038e4c0842a812302a4168828e80e30bfc3dc40638002058c6c2405180021e2c8248d8500a20ce40db87b880a300046c2878b209225f40008d850f16412437b86f51faa28743708031157a1bac05a8ac1157e000c5c386c31572040c3ff8051035e188c51d82cb0f1e24cc4958b8b008e335c1f88d1f0eaa12bc224856e80a32b043ff8abf067240e4805828d1856295c09882e11e86018c24b8050806300043c590491b0a1df40188ac101c62ae43ff809115120ce40a086c30dc201c437a8b870dee2afc51d8675038624cc4958d1f109e253c7ea8253143a011c0ed81dd0422045403681a920e240e48058c2b02621edc7a183a9158e302c5558f3a822b2b0455c87ff0d861b840388a3b0cea)) (q (ReplayFast.packedGroup 6 0x105c001874b020e425419d8b650552159a03dc00500021e1c001803f0fde01e201fc001000a1e1c01f8079803a2c0a01fc417000a401402580030e9600043c387bd00f22b7401f807b103238c41af808103a616c457d86c3132222c46b2407b800a40140008787009601e48528a91000601040d1851d0b7a29e44fd89c3130e2bac7b484bb186200ec4a389451292252c4a6857f0b0622dc4368d1f19f6213442d85ef02d62efc03d8317071e2d4c38a85e680f70bf417d808f021621fc440883d0416210203cc001000a01040d18787200a000c03acadd10360ce43de803f13a242846a582750d862bac57d80cf148501466cb80f5009e0202020c00500021e1c745403b853639b201bc03b15b900c600280010f0e00760048adc8037278c4f28b950015003e3218740800b00043c28005001e007417c801a803b00043c2800500ea29340078693000600c4665854d056e0b9416987991536372c3ee8037008241741a8801d016e309c45289470f821c0c3868e61161500761a8800300021e1402888a5128e1f0c3e085b10e1a0074585405186a230745ad81b5171a2c2a01bc00f0d2600c42a687990fba001466582d31b9600043c282e515360adc03a8047145e2934001874b15ea0144029853302e62c2c01d83f10cc206fc0e6863b120e24344878bc119f607bc45585f119660a7c25780df023a0a9a018c00500021e14517800f0d26000c3a58ad700f201ec01b803104d900de0008785006d01ee0008785000a2a6c290800f0d26000c3a5855d09fe09e46e5905d0d6e03041a889631152229442f894715ce141c3e0803f07e2024a03cc00500021e14517800f05ca07c403c88270d1d01e6002800f0d260b9412780010f0a2b5c001874b15ea40748048005001e1a4c172824f20ba0e2c00085210f0a01d452689d31416266400180791b9601ec4a38945129622dc436891119f6140c28285bf02de35441f880b71cc62fec62e8bed06ce2a0c38184890e662c4c053806280f7003c3498005000600043c28c310f7e0d14381870d1d3a2fec58581d91bce03340424079800214843c289d31416000c0608ca9057e23bc45b88ab128e37bc05e8b5d053e1efc1ae81b50e0633745854075801e1a4c8dd4031818620ba010c1d30086159c4138066801f00840078015043600c2010c0050041019e17481af1a82081c12080668083152c13c403180021e140028ae6804300ec161400f80021e14002867d00350016001804b001e010401886530cfa1a54002803b00920bac66985510fba206c40c8807064a008403a8e5f00f208cc03d4079815e394a03ac6e1013a1d2c18a8ba9217a01d423a8e5d0352074203ac6b90d7e1c0c10482b5128e25144a488a510da347c05f82fb145229b2018c00f008200c2033c1af1dc50106007804b00061d2c349919f1996153409a82e51d9a0b4c1748041100e136c028805307e202743ee80030e9607440d487190c4e019c3618fe3224e2b7c4a38129197608245bb863e80a7053c226851700ea034a028c54d0d2633342048e61093e1132020c00f000a1e642a68031802a0742014c67706c50086001874b1262008487d4015802a46b2002c029035207c43c9805106822e1c002862a80530744007402180061d2c3de908d013a000c3a58fe3224e251c4a488a51976347c05f8145147e331c52d400f80420b4c01481f1001e19f434a802d80e6398c04d80d4801f0084169802903e2003c001874b04da13fc2b381111db2011c0d8833300ba0d0414780ab00da035c0f34029801e008401882d3005241c401680af01522e1c03680f90c4a0f7c030402d85a641c4136805301420a3c02487ad005a398c5fd80fb02a60c72016c0c704ae01b2014c02100a600a43de800f00061d2c018908d108a0b4c02580010ca619f434a803b1ba601047d38e6300e602dc1918e7b0f2204bc84f8fe3128e25244a58d3f116e32ec68f8cfb00fa1a44016850520c205144bd8aa107ee18da020c04b001e00a401082d3108a00c433e8695007601041a08b8717520a2c054862b07be342403640418f7a374c001874b211a0a340488089036206a40368e63016e0cd484f8947116e1414564403185a60ce440d8bb70eda2ec46cc828d0cfa1a4c0d491dd0acd008601082eb00620ce440d81a101121ed2018c0310042467c01487bd001e000c3a5908d15162a3c54380010a3616d43de804b013a30c44a388b70a060fc417580030f0e34445498e15151a41c48ba80e5061100c601487bd0096027400780030e964234018803b1066374c4a388a5116e010434986951bf610f48a48a3f0a1a2b7a020c00f00521ef4001874b211a012c04e88331292347c4a38cbb116e229401d8dd300420bac020919f14fa1a447f18079035e3e2c657810901ee0a543d6864480f3000c3a5893121e605146fb910e80830bac28c879e8063008417580290f7a003c02580030cfa0be407090711bf629f4072830907e200c410d8dd280631ef43a5908d1b5e251c4a488b71a3e140c5658aa115a228f438381ca804300a43de800f0096000c3a580010f023ffc0208079211a027404b85b51862251c4a5894d116e33ec426802d1c8a08642818d51194227dc01083f1006219f45f6864d01f206d41308283016a330450a85bf02e6250c1b840b58cfa0adc5b38bd7035e) (q (ReplayFast.packedGroup 6 0xce436186f5170e1bdc81c814d0c520f740369071201630ac7ea9131008a014e24b80ee808b000c00280010f022c447fa803f1e862c7c383800f15e61fb4533874b0f0a2a041aa8ae5031e01147e6404d8e322c4419c8aaf002a12ec29786270d861bd45c3814d00da18a41e483d5207201345258a6703c619dc0298b090e0a2ff44868cbb174e247471187550eb228b43ee826505c605fa029c1f90c91013619c81f4807f00140008781001e3fd482480030e960694572403782e60aec1a14025800a00043c08229004900be04c81d1216100960128005209200043c08ff500062c7c0178707006d00be00280010f0200947fa9049005e00de588841f15c900be00280010f022c7c01780010f0200140078ff52092000c3a58831009900be00280010f02003c572802f09b64032017c005001e00043c0904903623fd419c802507162b944b987b90dea3f540818a2d170e0494361800315e61fb454089cf132a281c3c28c9f128e25144a588b710da244467d80a70d521aac107802f0afe00dc03185bf219100de002800f020600043c084930a064322017c5ed02d217a2012c005209200043c081a903623fd401286e10dea27fc572402580021e0400290491fea06c4459897315c9003e00280010f023fd40128a81001e343c459400f800a3fd400087812092009454080ef170e1f740078b1100662c7c001802f1226252479d83451816045c572402f800a3fd482480010f02009454086f70dea1b0c0018033163e003c58887070d56082466d8ae4804b009400180010f0200147fa904900662c7c0078b110e0e178c01f86250c56194c01781af0362292c4c08037128a25244a6886d1222347c42680a700a62a643f78ca30d923264001827100021e040028995140e0bf41cb839b058a049c0a3885680a70ce441087ba807f001400087811fea41240198b1f170e014c01f834506960d5454c8a671042060c606403f80021e040029049035e292c7fa8b87024a1b0c01f87dd009b45d4572403f800600043c080051fea41240198b1f001e2c4438385e3132a281c79d818f128a25244888d1f014e013465182710cee00fc3ad404d800a00043c08ff5009a4122029c0051fea41243618025000600043c08033163e003c58887070c52194c01780531a2a292c02d8f3b1292347c651804c80b700148248ff50dea2ea43ee811280a700043c0800520923fd401981c515c900960008781000a0094572404d92fa2a6201bc70700563cec54c87dd189500be0198b1f06960d5454c8a67067200ba012c0051fea000c0008781209200cc58f800f16221c1c2f18995140e45d44be861d0fba2a640158947128a252445289111a3e029c01286c3170e1eb431186a9024a00dc52582711946064433b803f88ce122c026403780021e040028ff509b62b54824897d153200cc58f895d14ce258c516817523c9009600180010f0200147fa904900662c7c0078b110e0e25f454c802b129a21344a2886d128e22541a591750fba187401289810bc6273c50383a30f723a9431383e3062a292c0ce8aaf040a136c17e82fb04e219dc3188ad5041e0e6c2de80f2804b00043c080051fea412437b80f9004e2b92007c0010f0200147fa9049001e343c72f400f800a00043c08ff506762a64824812f0fba00cc58f8003062a0cbc1a08a810696003c5168025149609c41628397117a22ec436894f05f6344c1048703110900960008781000a3fd41978a8106960c5482486e1000606bc6a08ea51cba2c2434b803e801f001400087811fea0cec54c904900662c7c1978a81069604bc3d78341062a1f743708003001e00945338037149606bc17380e51cba2c2401fd0790e1a1afc015820910d100de18a82711dba26ec45d8209129e22143818d12804b00148248ff500021e04197800300662c7c09787dd06762a643d7800f14fa0cfc370874b05a200945848d41066a00dc0e8806d0152031c305403783523dcc0518c871a1100960008781000a0b448248ff5065e000c0198b1f025e1f7419d8a990f5e003c53e8aaf15020d2c3a5862f14221a941fc8ad50a7e0742007c32f15020d2c5d48341067e0c54370855f04560f8c26281750cfe39742438a4b161206a4143828b08b209c46eb870d00da299c01580c7129a03fc4268165073500160029005004a003c018c81900a1003e00280010f0e00dc0008787000a01e400080050f0e00fc55382f9001e2a44001874b00620b4c0b88adc806328943448aeb14be17cc566854d0812308c0238052804b00140008787001e2a4401f8aa7200a012c53c80030e962bec0188b03071a1fbc852802b129a2134042881915d601ec17c8a2500b614cc52182e91ab6009403e4085800600140008787001e2a440188b030fde00fc55390050e960214350855d06b6104c0744085800a00043c380311606003c01f8aa7200a012c03d868905f23774719826d0a3201f67b4809480f7001418840758f6e08043da404186820b62007c0010f0e001480280030e960104083800f1605010640d8339067a04fc5b2400f800a00043c39005007e2a9c0718af91036012c0018afb1356068462486530aba153457581a30fda003c45680b7210900fe00280010f0e40140018041034601ec548803f00ea2c0a01fc005200a00043c3807b15220ce401f87dd0082) (ReplayFast.packedGroup 6 0x276c604905a826720443eb40df8f06029654d8a691616293416a850c80a3204402885c90fa501460048811000a302452d80051dd2002454680fd014a0144034c07115ad014607e80a51022048c084800518120144774801d04f21e74174813d00d2043c09985b101be01c6038800081bf2ac406f8a2e827b18bc351805d026b1e0c0aa4051902200143ce82e9056e09e460480fd1dd2048c084801d07261a2409a878300a202145a28a9b1616293458c8a69068e04f2028c811000a30240048a5b000a09e4344801d00122b7c408839300122b8c40880051dd2302413c879d05d21a2407e8135056e1e0c1a28009027e01445734141833601ba09fc009147e04f60048bf5114e2d845fe8ae0826b2044091843482671f6482d800282471f543e983770175030e3c18b12800f20441ba80c3033e1f5460c82df0b9a02ec2e5825d000d02060258811000a3ba4604808b0102017407e80bb0fa6000c13381230dd21d0a098d0e315a504ae004806915c6288401a8ae11a5e2a8a003c0071e7103e64088d1d01f104a62ae869f04f1049e3458c06812b1cb404a87d6821720946f0810b0d360332092c00915c1048e40c835a821b128c086410185f20332064c555051206c4311859909f5031e07f862680c30b4c4e080a30ab6378405880c71d7601240808243020a337c06480610766062c40c9024823f01bc16981d7055a2e4c0ae8010823b15646ee411b85ca270208bc0a301990456162803d17f205dc6fe89688227158444b405780ae0212088c68d171d042e2ad8f5480e3204403840bd817a09446cb4109812e29d2083c55b0f3d040e6df80ff835201ba07dc71506a61f0207cc0bb0fad03de5c1825881e7201408d40ef852e0a8201dc7f1007500de4028036817f201405f40e98cbe319206cc7fd173503561348ae8810f017404340d18fde33c2056c805039501b6056806c8023004406a40bf858a08fa05ccae315d22b7c551823d159102ae51f815715bd02765f3825f1571005e0fd88c7002d026e40989dd0fa61f5c39b836f002d01ce4098bb080b705ec54d405793ca0df40d3402f85ca204c02b4015813a1b8c501802f002a0cac02d80e30352059c4d48e0503bd016e39c87370d66005c1bc830a804b2044042837906ee069a00ac02f1406027400a912f0f260b943718097011633a406880e30faa1f4c360816104410056039802f1406025c5c186e10db21b0c04d82b705ca00940558f0301c606a400a8f6d09a60c542328301017e22fc48e8ac9087602e402d8a7b144e2bb4820855281731654537405b87f2036402d80b881b312ec06c8a3e817f229445b80bf21e62f3411c852307f205f2068c7390d66077c07181a9033502ae04e800504f1021640887d70faa1ce405d4025813a00942ae8278804b026c1728a0300e600bc04e86e30db202ac042905b004a011c03c8efa810b1b64371809d005e026c17280ab140601cc02380d101ae1e546e7808481af0efc00040858f2a1f2c77d85db010903465018073008e00bc04e87d71f621f6c3ca87390d663bec06881df0336074204dca0300e6011c017809d0dc61b6409e879f049e41c43cd862303a220440378567015611241e884151b6a026a055c4cf093a026e82d8fb080e72e0c8cf8133000100be04e8a030dca1b8c169912f027a41c40398e630136079c0368a0907a602ac1bd81f7005d02ae11383490e6e1b0204ecb830dc602741958a0901ae0b4c63a912f051e02ac0f340d98cc233d206bc09d0dc60cac06b80d901c70004037c4d900dd036611281a91ac238140ac40d797060524000409d970600040a48001012e2e0c37086d9013a0b4c0d6912f0aaa20bc3cd409d8d6e3f74361809d01ae20bc48a83bf026624c456f84d3106611944a389490e1a229468f821321e5035e35b8fdd0d86155409b80d91262035a06fc52b0e1d036617481af04b615846d540d795be2b8c51f8a75151a1c3412340d387820eec12a8faa819b01240d582eb0ab6337c0a884d909a60362063c0b120c9030e668837510221f5c3ea85cd0b962682060c237163502f63db85a516c902d600084d515c502be33e80e080d7058403540a981623b42046c69b05de0b5c412827d0ab2023403b8602814f307c1d58fba8147156c1798f3681430cfc3cb8791062502661e083b902a6210a04bc4d5000101563eb8c5500aa02561bc800a81273d944c986f71d59024671d8a20811f20640cb4089900a0602001c00302a61842001c6110006061a042c1d1044207fa03ec4d300fa04bc3c981f103a101f6269807b809629f203cc4d3000101c602e855516aa1e72031c4d515bd01760268e7106c22ada02dc52b1445014e1fc9156809b139c00040459a6a28fa01fca85146209dc54e4027951a0d2c53a40258ab20002007c7d502c21f4a002c5550001000e308805d027632d2000c0051fea009401f8339206e00147fa80252092000437a862b000a41247fa80010dea000c01f8339004a003c30e8070800300147fa803f06720094007904920160a341719131004e014c00040278dc239740518070800300fc002802520163fd419c828d05c644c482480010d862e1c61580448003000c01f80010f0200147fa904915ca40f401386ac8007001401290490c4e00043c08003000a41247fa800f15e6009401f804d0e32)))) (q (q (ReplayFast.packedGroup 6 0x28841728c4900e22f8c28c8adb1592374c1fc8c6d076902ae1aa80aa81ff000c02e836b19fa2ec45a2806503f6143c13082b281e727943e980f30fad03f6407803881e703cc39b80d481f30b4c7d340f587ca30a201fc693007d02d605a800f011102c617580b081e70b6c1c24011903637540088baf0482264a058c0b11f4e01ba005c2150016110c3eb40e7a0e201ba071c1af1d9e0ba468a84f7052103561bd8120807f00041f2803f000102ee3bf80bb15b9023656d80d51519011656f8adb1546042c29183f90cb228846e281c711d61c0c5b0808d0089037e5648a3f0fde1c340df8ded17b9030606080f2815303040548bbe81a703040a540cd81522172020c0a916a100260048339101a0102061c7d50fa6410c0fd40c1812e26f202dcae300ba2b92024c0490ab6016c5d980cc8177040c00040a9812e27ca041c81901e901ae041806a814b1f545ef87370469028657187f915b5026654684b114b500ae0158b7112d1022e0de871d06a62f1a020c04100e902163498bd080f719f403d408182e60b1407540738cfa09b2036c819025d018e4118392809f0abc055403f81fe18a2019c3bf1a9a26da008c81b05ca0ce41dc83c102a60eb40c4400f8022003c0018024801f01e4008823b001e0ba40198073009d003e01f804f006600440078009153a046c000400f807e00440078ae917aa2a3201fc06d0102002401f804f0066003c3818001039e018c66e4081807e0e2c3d2804f00f200cc008800f105e04743cc856301ce04e2039c9c1000101b6019800f0e06192c0eb80e2807f00cc0078703012e00fc036808115cd00fe381800f006601e4573803f1a8a2d140b08083042900fe02780790066004400783051ba6068417c804b1462149c01f406387ca01bc0ca8628809f00cc039804f022e0002027c06300da0024546806300da002403980790e060214573804300c6003c019806d00122a8c56d8a21009e28fc03381ce810b35145a2880702c20854025808a80ef14644708a21151a201444c4073800201b40048aa300da002456d800f00da01cc004808500ee2882042c063025a01b2040cd45168a201c1bd81610f36002c15284a70c9d01de3818033024e002451f804f809e14f425d8033001e1c0c01e82c500a319dc324864b07e206d4028407385be041a036c0110049018e00080330022018c712802480c70b9400780330e0601dc031864b036a2fb41f88079009e00446458bd7049e146455983051462293c56c84bb0cee00f421488cb168e212403981d70a0e02dc5fd8367074a102c036828e80ef0bc408340638022003c0318bd503420da2039cad9221229aa031cbd51605015e707800080a310a44318cb2809f0304008c09700222b8a007c09715c2003c04b8e0c80231c1c570400f812e003c0088ade805f201c0018097010e0ba448a83271e86046422a804e8023025c0288ae2801f01cc38180251a8a003c0fd85111b760742007c02500061c0c0398807001e351410a86890cfa1a2c0088097005e012c0668327011500be03980250e062d14403800f1a8a0044345867d000600bc10a404f9326013c02b402f80ee201c001804b008217ac0458dc10f6e1ed401782e500af090404c4011804a01cc4038097002202d46f080570cfa008a02bc09700ad0046039880700223bcc34587031a8a201c8a281fb0102025c571809700a2018a008c0730e0600440428d45100e003c8a2800b094e07ec0018c090ace040c3518c9500dd0216344869315f22bec3828afc802301cc3818d45100e45140fd800f0c32021434482d3181215640508bcb03663c6c0088b92810b18646a28807001e451400584a703f61a8c64a806f0103201c0018567181101ce019867d00d200241c680730f061d4a039c0330cfa01a400480c3071901c62aa8ee880d300cc33e821680b70bac2ad8105015100ce7f1803300b6002402b405b83da2c3202bcadf00a31c1457040339fc60302012c09715d1007619c80d30519003633e84d30019001e2a28000800720440898811000a000c003801d03822eac2e4807304f21a4c08885b1001204ac564400783822044002801d0f3a2eac08887d30fae276c1d381ba8007007400282790d2620445d58111000e00940428057002a416c82180bb0005001e03c8811000a00745d5800915be0024546801d000a09e434a8009147e007400282790d2a194c4088bab0222001c5688ad322da09c403487fb1d0230241fd891c800f007400282790d2600245518125003a001413c86950d26194c4088bab022200cc08480070246023c381805b11a60144486885f026100ce1fc8125003a001413c86950d26194c4088bab02222eb40388c090066016a038c05118122992028ce9b074100764088051003a1cf405d80fd00e20014774873b021e000c3eb401d902200143ce82e904f23024774807100f2014400e86a300ba1cbc39687670176002c30a815301f204d2038c1330212204400282790ca604a406f8051010202ec39e8703003a03f4604878300e20292099c00100a2020405d825d04c21f4440880050f3a0c2c143814081bf00147744081800a3ba4028813304c602040028129102237741c9813300a21c0c06f817906f2130408982ce81bf204400282790ca604a46ee839300a204cc381801d021204f402b80de827b) (q (ReplayFast.packedGroup 6 0xb1408a805110ee1f3404084d3016e2fec01a40078016001c573878501622ada005ca03147e001c57380050fba25fc51082c50016208c571827100262b7c330870d002e03ec3e087bf00362fe444a88c1123a05b413f875d0daa1b4c02080d2803728845018a3f000a0e2c023800b0026006c551803d10462b8c56f870d0fba005c3e08345058a005433081f31965006e00086930ab2134c07a4017800a1f741c58007140628fc51082c50016208c5718013002a2b7c386866104e22b9c4bf89471292253444a8cbb1a3e21340dc827f0daa05b436980cd111600144118ae30c32007c1698969066e2a8a00ac04f14b5004e000867d018e002c2aa8bd70cfa280c51f800510462b8c1388a21058a001c573838b0fba004c52d82af026e032455186290cee0f9c00a80f7016601bc26980cb20b23e0c01a81b50e0603ba00acae315c2003c43d8f3a8027002c2aa82d317ad002e00387bd071600144178013000228841c58005000e1ef4417868d15b605cc5018a3f058a002c52d808d001b134c564400b95be28fc3de878b05a613fc5f290711cc614644708ac91ba602dc01e83f901d610944384007871600143ee881915b6012c0138079159230c44a38cbb000e1a5417481af0016364c447400b8d2a06bc38c8ae109920ba4564805d0f16016c0028aa307422b7c07280e30041001e00287dd0716012c013881915b601e45648c31129a2134084878b00b628fc7c08a21233e0124551802900ba1e2c02d800f0e1a01ec56f400580b2002c0128007000a2b7c00a8915001900560028adf002a2884003800b00b2005c571868d0f360ba451f801b159202341d880631545006e00b8ae30d1a015a00bc00b004a01645468ae70fca001456f8007002a288415d83510e1a1f044a388a516b6005a002c0151442001c005802500b22a345d5801b159209a40028ada803719f402b4015802a02bc56f40159c762a8c7c58a3f00b22a340058025000e0d4433380e119a61a3406f8ae2801b18bc5468a3f05721e2c02d87ef0156012c08440078016009402c8a8d0f16296c0038ae700b61fbc06b8aa300362b240068015065a02bc6e98d1115bd005652d801500e62b7a00ac00b004a006c5648a5b114228fc3c5800715ce016c06b8aa30cee016454687ef07f21c3400a8109004e00a43918adb00da2b8200dca5b1142002c0038ae700ba035c551878b00b628fc0128059151a38dc03e8a21001e0b4c0258c8b17c62f2c084819d005500565108a5b1142001c57380d715461e2c02d8a3f00b22a3404780931eca2b6c04e857d017d001e52d8015000e302200aca5b114200e400580d705a6302464580b915b6044c2aa81f10059003628c852b1bbe2882005c00b0d1a003402b8ac8801b0164546800b00ba2b9c00a801b00062b6c0068a2108b603f452d401b8212347404a87d2801b002c3468cf70ab6013455b400b80f2000c56d8059151a00340058a21002a1f5c56f834515c62b2400d8a5b002e0aec7c083f31175006e0068adf0016288400a87d7068a2b8c0018adb00b22a344508a3f1f0222fc69f83b5003300fc551400b80162b8456f800f15c6000c56d8059151a3e2c71d8a3f12622a8c05680b5123a296c65d8e3707422b22006c0af002a1f5c62a80d514b60154084800315b62b8c510801915920214021800c8033016454684cd002f245451f4015802a19f40358bf115c6005c00a8c8b0cfa01ac0018adb00b21f54155805f159202bc0ad89151442296c33e8a8d147e1334084830d050e0cac31484830c4d005e039801595be16c40018015002e1a3400c808503f617643978c2d04aa180a00cc00300ba2b9c3468cf714b6021c551801901e228fa00ccac90a3206fc3338052802f296c0058adf00062b6c02c8a8d15c6003c03c8065068a245451f82b90cc20fcc04488bb15463e0404840158b6203f44508a3f0016000c56d8059151a2b8c0078805002a021471b8aa3144212ec05681730a7a233a00ac8a1147e01645468ae304e22b7c330800315b62014005800f1592115c551869304d9002e001805900320054005801b002e01a402f87d102be2fea00bc19f10d603ca005c019002a2b7c0018adb00b22a340978ae70ffa296c00580c3010a278c39c8721154607ec00b8ae30fae134c0848345039a0c6401b8098803319f400c8d3680172b240018adb00b22a340978ae70ffa2b7c03f886b0fa61f5c571873700160de4084831908b602666eb8a211f1628fa03fc01515be2b240018adb00b22a340978ae70ffa16c403487030e422b8c0438aa30a46197c1fc84bb08ae11a4138826f11ea232c25a807e810f2b2456d8059151a0efc71d8ab714423ffc06c40698faa043435c40599b3228fc081800315b6035c551810515be199c04d8069002a0164564852307f2021c52d81bf01323e6435c84a3042902662d8870301b9021e02c800306d60292034c10515be035c551810300062b6c1c58ae100d2296c04c8bb101fe021a04dc10515be035c551810300062b6c1c5809b15c201a452d809919fa2ec4043cae315ce1fe43c286c7156e20d42a28ac880d32b8406b8aa31b3228fc0828adf0cce040c0018adb037e2f5444f808700d22b8c57388290c710416081867d17a9006603580188207040c44f8ae2820713bc56f8d99147e035c55180011baa) (ReplayFast.packedGroup 5 0x9c0688ae101060c6a00bc017067200540038adb004a004c51f800515ba1e2c5468027002e016c068803115c100560028add00960c6a003c00515ba1e2c003800d80b60c6a003c00515ba0c6c0038ab7004a004c51f800515ba1e2c006881b16ae2b843628c490a8a23840678ac8801b001c55b85e3151a003452d801b0096005200dc013147e0b14510855b1bc209240244015804a009c084800d14b6004c51f8a8d04e21fb4002823115ba25fc00a8adf0e1a022c6898949129a347c426827f0eba1b440604015804a1fb40038ab70bc601845108e730035003654680250fda001c55b8013147e0a5c15c8015009604040848a21099a003200ec05d10360b9419c801d1b2e04ec03a401b951a004c51f8109004e4064736401780162b9a009c013000e2ada009c00515ba005c51084550036004c56d401b802e288400f869b15c6028c56f82f30036001456e8021004a03140064021802e28840028add08aa201c18d4017802e15f40028add01b600840158423154600b456f82e91a922f8c3ce8ae3159200a4012802f0066003c05e831a80672b8c0028add0bc615f43c58eef01d224342f280a119f601dc7a18ae6805f001456e86c30d9a1ecc573402d83a600ae06d82e90bc2010c015802d03c21a2c7dd80a7183e0954250402d800a2b7456f84d3159200b418d402b801a001456e82e9003600ac56f865914b6008429e85e10fba005c4bf802d15ce16142c3802f102603c45468ae302e609ec25d86cd11ee247427a8c77110602a2017c4fd0bc6001456e80251ba6023402280b8805b1e2c02d880700520092015ca5b05d200843458be51592002c573804b100e206c0848025030a2a32014c021000a2b740628aa300363e341778a5b04d22a3200cc00500322b72010c00515ba2b6c00985550509007e179810680371e2c55188e11ab1005e0038ab709a6001456e80170033017418d4017802e001456e801315c62b2400b8007156e17845518adb0a4612ec0058ae70096201c40d8109004a374c01d8a8c802f001c55b85e115460ba40028add17c6092c3ce879b1a922b2456f855515c62b6c062802500162b9c05e8ae1001e00bc36282f501d1004e40c831a801700140e74007843e00160008005000e2a344138adb104a206c409803315ce002c33e84d30171002e002800b0f2a039a005c007151a0b943cf40078032280c0028007004a203c571800b15be000c56d80010162288429e8173147e00f4162801314b6134c56483b511aa219c03780ed013e03e2009c3b10019002e003802500062b6c00080b1144214f420b8043000a203c57184bb071619f40338a3f007a))) (q (ReplayFast.packedGroup 2 0x247465d88070022296c5fe834715be3e040808a20802330241368de10ab2151408f86a28003001c0058ae7100e02f4000400980260014003801900162b9c001811900220074004400d802600143c5823100b6085a003c00515ba1e2c006800715b600040388017002a001c56d8025002628fc0028add151a) (q (ReplayFast.packedGroup 1 0xe000877d15c90006002802300162b9c0008ae100322b8c0028add002628fc0048a8d000e000c56d8805001e012c084800d0d8a09c43ab8925109a) (ReplayFast.packedGroup 0 0x9700062b9c00080bb15c9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1781423 : (runProg 6 (evenMask 217) (s1781423,get4 s1781423 0) p1781423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  intro h45 h58 h90 h105 h123 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1781423 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3282,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1000,Z4004,Z1000,Z1000⟩,Z1769,Z2472⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3446,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1212,Z4087,Z1212,Z1212⟩,(R u70 Z1949 70),Z2677⟩,⟨⟨Z577,Z3775,Z577,Z577⟩,⟨Z1456,Z4151,Z1456,Z1456⟩,Z2188,Z2805⟩,⟨⟨Z778,(R Z3922 u45 45),Z778,Z778⟩,Z1582,Z2341,(R u58 (R u57 Z2949 57) 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3306,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1043,(R Z4023 u45 45),Z1043,Z1043⟩,Z1809,Z2583⟩,⟨⟨Z425,Z3572,Z425,Z425⟩,⟨(R Z1347 u59 59),Z4103,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1997 71),Z2695⟩,⟨⟨(R Z628 u69 69),Z3830,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1507 u26 26),Z4167,(R Z1507 u26 26),(R Z1507 u26 26)⟩,Z2227,Z2834⟩,⟨⟨(R u90 Z873 90),Z3940,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1614,Z2371,(R Z3103 u123 123)⟩⟩,⟨⟨⟨Z163,Z3327,Z163,Z163⟩,⟨(R u70 Z1099 70),Z4040,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1840,Z2626⟩,⟨⟨Z484,Z3617,Z484,Z484⟩,⟨Z1384,Z4119,Z1384,Z1384⟩,Z2042,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z679 70),Z3880,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u90 Z1526 90),Z2243,Z2854⟩,⟨⟨Z913,Z3964,Z913,Z913⟩,Z1639,Z2409,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3382,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1155 71),Z4071,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1900 u69 69),Z2654⟩,⟨⟨Z533,Z3710,Z533,Z533⟩,⟨(R u90 Z1412 90),(R Z4135 u45 45),(R u90 Z1412 90),(R u90 Z1412 90)⟩,(R u121 (R u105 Z2107 105) 121),Z2784⟩,⟨⟨(R u71 Z732 71),Z3904,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1562,Z2268,Z2887⟩,⟨⟨Z950,Z3987,Z950,Z950⟩,Z1730,Z2434,Z3266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3292,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,Z4010,Z1004,Z1004⟩,Z1780,Z2479⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3491,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u90 Z1309 90),Z4091,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1958,Z2681⟩,⟨⟨Z592,Z3787,Z592,Z592⟩,⟨(R Z1475 u89 89),Z4155,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R Z2195 u59 59),Z2809⟩,⟨⟨Z787,Z3926,Z787,Z787⟩,Z1586,(R Z2354 u45 45),(R u58 (R Z2972 u26 26) 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3311,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1053 u69 69),Z4027,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1824,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u90 Z450 90),Z3578,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨Z1356,Z4107,Z1356,Z1356⟩,(R u71 Z2003 71),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u6 Z647 6),Z3854,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1511,Z2231,Z2838⟩,⟨⟨(R u90 Z880 90),Z3944,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1620,Z2377,(R Z3182 u61 61)⟩⟩,⟨⟨⟨Z189,Z3335,Z189,Z189⟩,⟨Z1105,Z4044,Z1105,Z1105⟩,Z1848,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z506,Z3651,Z506,Z506⟩,⟨Z1394,(R Z4123 u45 45),Z1394,Z1394⟩,Z2054,Z2756⟩,⟨⟨(R u7 Z704 7),Z3884,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1537,Z2254,Z2858⟩,⟨⟨Z926,Z3968,Z926,Z926⟩,(R u65 Z1670 65),Z2414,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3388,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1172,Z4075,Z1172,Z1172⟩,(R u6 Z1915 6),Z2658⟩,⟨⟨Z551,Z3719,Z551,Z551⟩,⟨(R u90 Z1416 90),(R Z4139 u45 45),(R u90 Z1416 90),(R u90 Z1416 90)⟩,Z2135,Z2788⟩,⟨⟨Z746,Z3910,Z746,Z746⟩,Z1566,Z2272,Z2894⟩,⟨⟨Z970,Z3992,Z970,Z970⟩,Z1741,Z2456,Z3270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3296,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1022,Z4014,Z1022,Z1022⟩,Z1795,Z2484⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3508,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z4095,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩,(R u7 Z1968 7),Z2686⟩,⟨⟨Z610,Z3803,Z610,Z610⟩,⟨(R (R Z1479 u89 89) u125 125),Z4159,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u105 Z2207 105),Z2813⟩,⟨⟨Z792,Z3931,Z792,Z792⟩,Z1604,Z2359,Z3095⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3315,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1073 6),Z4031,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1828,Z2600⟩,⟨⟨(R u90 Z463 90),Z3596,(R u90 Z463 90),(R u90 Z463 90)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4111,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2016,Z2729⟩,⟨⟨(R u70 Z664 70),Z3861,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1516,Z2235,Z2843⟩,⟨⟨(R u90 Z889 90),Z3954,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1625,Z2382,Z3204⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3351,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1139 71),Z4063,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1852,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z519,Z3656,Z519,Z519⟩,⟨(R u90 Z1404 90),Z4127,(R u90 Z1404 90),(R u90 Z1404 90)⟩,Z2062,Z2766⟩,⟨⟨(R u71 Z717 71),Z3896,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1541,Z2259,Z2875⟩,⟨⟨Z933,Z3974,Z933,Z933⟩,(R u105 (R u65 Z1681 65) 105),Z2420,Z3257⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3432,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1181,Z4079,Z1181,Z1181⟩,(R u6 Z1925 6),Z2663⟩,⟨⟨Z557,Z3746,Z557,Z557⟩,⟨Z1420,Z4143,Z1420,Z1420⟩,(R u105 Z2145 105),Z2793⟩,⟨⟨Z755,Z3914,Z755,Z755⟩,Z1571,(R u105 Z2307 105),Z2906⟩,⟨⟨Z975,Z3996,Z975,Z975⟩,Z1746,Z2461,Z3274⟩⟩⟩,⟨⟨⟨⟨Z35,Z3302,Z35,Z35⟩,⟨Z1035,Z4019,Z1035,Z1035⟩,Z1800,Z2541⟩,⟨⟨(R u65 Z405 65),Z3514,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1330,Z4099,Z1330,Z1330⟩,(R u71 Z1988 71),Z2690⟩,⟨⟨Z619,Z3826,Z619,Z619⟩,⟨Z1485,Z4163,Z1485,Z1485⟩,Z2223,Z2819⟩,⟨⟨(R u65 Z830 65),Z3935,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1610,Z2366,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3319,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1091 70),Z4036,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1835,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z477,Z3613,Z477,Z477⟩,⟨Z1380,Z4115,Z1380,Z1380⟩,Z2025,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z673 70),Z3866,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u90 Z1520 90),Z2239,Z2847⟩,⟨⟨Z902,Z3959,Z902,Z902⟩,Z1635,Z2390,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3375,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1148 71),Z4067,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1884,Z2650⟩,⟨⟨Z526,Z3670,Z526,Z526⟩,⟨Z1408,Z4131,Z1408,Z1408⟩,(R u121 (R u105 Z2100 105) 121),Z2780⟩,⟨⟨(R u71 Z726 71),Z3900,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1550,Z2263,Z2882⟩,⟨⟨Z942,Z3978,Z942,Z942⟩,Z1707,Z2425,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3437,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1196,Z4083,Z1196,Z1196⟩,(R u70 Z1941 70),Z2667⟩,⟨⟨Z570,Z3761,Z570,Z570⟩,⟨(R Z1449 u25 25),Z4147,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2161,Z2800⟩,⟨⟨Z769,Z3918,Z769,Z769⟩,Z1576,(R u105 Z2320 105),Z2910⟩,⟨⟨Z986,Z4000,Z986,Z986⟩,Z1754,Z2467,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3283,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1001,Z4006,Z1001,Z1001⟩,Z1772,Z2473⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3463,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1213,Z4088,Z1213,Z1213⟩,(R u70 Z1950 70),Z2678⟩,⟨⟨Z578,Z3776,Z578,Z578⟩,⟨Z1457,Z4152,Z1457,Z1457⟩,(R (R Z2191 u41 41) u59 59),Z2806⟩,⟨⟨Z781,Z3923,Z781,Z781⟩,Z1583,Z2342,(R u58 (R u57 Z2951 57) 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3307,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1045,Z4024,Z1045,Z1045⟩,Z1820,Z2586⟩,⟨⟨Z434,Z3574,Z434,Z434⟩,⟨(R (R Z1348 u25 25) u59 59),(R Z4104 u45 45),(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u71 Z1999 71),Z2696⟩,⟨⟨(R Z631 u69 69),Z3831,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u90 Z1508 90),Z2228,Z2835⟩,⟨⟨Z875,Z3941,Z875,Z875⟩,Z1616,Z2372,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z164,Z3328,Z164,Z164⟩,⟨(R u70 Z1100 70),Z4041,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1841,Z2627⟩,⟨⟨Z490,Z3618,Z490,Z490⟩,⟨Z1385,Z4120,Z1385,Z1385⟩,Z2045,Z2753⟩,⟨⟨Z682,Z3881,Z682,Z682⟩,Z1531,Z2250,Z2855⟩,⟨⟨Z916,Z3965,Z916,Z916⟩,Z1640,Z2410,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3384,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1156 71),Z4072,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1901 u69 69),Z2655⟩,⟨⟨Z534,Z3712,Z534,Z534⟩,⟨(R u90 Z1413 90),(R Z4136 u45 45),(R u90 Z1413 90),(R u90 Z1413 90)⟩,(R u121 (R u105 Z2109 105) 121),Z2785⟩,⟨⟨Z735,Z3905,Z735,Z735⟩,Z1563,Z2269,Z2888⟩,⟨⟨Z951,Z3988,Z951,Z951⟩,Z1731,Z2435,Z3267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3293,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1009,Z4011,Z1009,Z1009⟩,Z1784,Z2480⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3495,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u90 Z1312 90),Z4092,(R u90 Z1312 90),(R u90 Z1312 90)⟩,(R u7 Z1962 7),Z2682⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3789,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4156,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u105 Z2200 105),Z2810⟩,⟨⟨Z789,Z3927,Z789,Z789⟩,Z1587,Z2356,Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3312,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1054 u69 69),Z4028,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1825,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u90 Z453 90),Z3579,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨Z1365,Z4108,Z1365,Z1365⟩,(R u71 Z2004 71),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u6 Z648 6),Z3858,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u90 Z1512 90),Z2232,Z2839⟩,⟨⟨(R u90 Z882 90),Z3946,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1622,Z2378,Z3198⟩⟩,⟨⟨⟨Z190,Z3337,Z190,Z190⟩,⟨Z1110,Z4045,Z1110,Z1110⟩,Z1849,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z510,Z3652,Z510,Z510⟩,⟨Z1395,Z4124,Z1395,Z1395⟩,Z2059,Z2757⟩,⟨⟨(R u7 Z706 7),Z3885,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1538,Z2255,Z2859⟩,⟨⟨Z928,Z3970,Z928,Z928⟩,(R u65 Z1673 65),Z2416,Z3245⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3390,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1174,Z4076,Z1174,Z1174⟩,(R u6 Z1920 6),Z2659⟩,⟨⟨Z552,Z3721,Z552,Z552⟩,⟨(R u90 Z1417 90),Z4140,(R u90 Z1417 90),(R u90 Z1417 90)⟩,(R u58 Z2136 58),Z2790⟩,⟨⟨Z749,Z3911,Z749,Z749⟩,Z1567,(R u105 Z2303 105),Z2896⟩,⟨⟨Z972,Z3993,Z972,Z972⟩,Z1742,Z2457,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3297,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1025 u5 5),Z4015,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1796,Z2485⟩,⟨⟨(R u65 Z396 65),Z3509,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),Z4096,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩,(R u7 Z1971 7),Z2687⟩,⟨⟨Z612,Z3806,Z612,Z612⟩,⟨(R (R Z1480 u89 89) u125 125),Z4160,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u105 Z2209 105),Z2814⟩,⟨⟨(R u1 Z804 1),Z3932,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1607,Z2361,Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3316,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1074 6),Z4033,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1830,Z2604⟩,⟨⟨(R u90 Z466 90),Z3602,(R u90 Z466 90),(R u90 Z466 90)⟩,⟨(R Z1373 u123 123),Z4112,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2019,Z2730⟩,⟨⟨(R u70 Z667 70),Z3862,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1517,Z2236,Z2844⟩,⟨⟨Z894,Z3956,Z894,Z894⟩,Z1629,Z2387,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3353,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1142 71),Z4064,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1874 u5 5) u45 45),Z2647⟩,⟨⟨Z521,Z3658,Z521,Z521⟩,⟨(R u90 Z1405 90),Z4128,(R u90 Z1405 90),(R u90 Z1405 90)⟩,(R u121 (R u105 Z2093 105) 121),Z2767⟩,⟨⟨(R u71 Z720 71),Z3897,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1543,Z2260,Z2878⟩,⟨⟨Z935,Z3975,Z935,Z935⟩,(R u105 (R u65 Z1684 65) 105),Z2421,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3433,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1184,Z4080,Z1184,Z1184⟩,(R u70 Z1935 70),Z2664⟩,⟨⟨Z559,Z3756,Z559,Z559⟩,⟨Z1421,Z4144,Z1421,Z1421⟩,(R u105 Z2150 105),Z2794⟩,⟨⟨Z758,Z3915,Z758,Z758⟩,Z1572,(R u105 Z2309 105),Z2907⟩,⟨⟨Z976,(R Z3997 u45 45),Z976,Z976⟩,Z1748,Z2462,Z3275⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3303,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1037,Z4020,Z1037,Z1037⟩,Z1801,(R Z2564 u49 49)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3515,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4100,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u71 Z1991 71),Z2691⟩,⟨⟨Z622,Z3827,Z622,Z622⟩,⟨Z1496,Z4164,Z1496,Z1496⟩,Z2224,Z2823⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3936,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1611,Z2367,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z141,Z3320,Z141,Z141⟩,⟨(R u70 Z1093 70),Z4037,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1836,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z478,Z3614,Z478,Z478⟩,⟨Z1381,Z4116,Z1381,Z1381⟩,Z2028,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z674 70),Z3868,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1522,Z2240,Z2849⟩,⟨⟨Z903,Z3960,Z903,Z903⟩,Z1636,Z2392,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3376,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1150 71),(R Z4068 u45 45),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1886,Z2651⟩,⟨⟨Z527,Z3696,Z527,Z527⟩,⟨Z1409,(R Z4132 u45 45),Z1409,Z1409⟩,(R u121 (R u105 Z2102 105) 121),Z2781⟩,⟨⟨(R u71 Z727 71),Z3901,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1553,Z2265,Z2883⟩,⟨⟨Z945,Z3980,Z945,Z945⟩,Z1721,Z2427,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z315,Z3439,Z315,Z315⟩,⟨Z1204,Z4084,Z1204,Z1204⟩,(R u70 Z1944 70),Z2674⟩,⟨⟨Z574,Z3762,Z574,Z574⟩,⟨(R (R Z1450 u25 25) u61 61),Z4148,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R Z2169 u122 122),Z2801⟩,⟨⟨Z772,Z3919,Z772,Z772⟩,Z1578,(R Z2326 u125 125),Z2911⟩,⟨⟨Z987,Z4001,Z987,Z987⟩,Z1757,Z2468,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3284,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,Z4008,Z1002,Z1002⟩,Z1775,Z2474⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3470,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1214,Z4089,Z1214,Z1214⟩,(R u70 Z1951 70),Z2679⟩,⟨⟨Z579,Z3784,Z579,Z579⟩,⟨Z1462,Z4153,Z1462,Z1462⟩,(R (R Z2193 u41 41) u59 59),Z2807⟩,⟨⟨Z784,Z3924,Z784,Z784⟩,Z1584,Z2343,(R u58 (R u57 Z2952 57) 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3308,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1048,Z4025,Z1048,Z1048⟩,Z1821,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z447 u26 26),Z3575,(R Z447 u26 26),(R Z447 u26 26)⟩,⟨Z1353,Z4105,Z1353,Z1353⟩,(R u71 Z2000 71),Z2698⟩,⟨⟨Z633,Z3832,Z633,Z633⟩,Z1509,Z2229,Z2836⟩,⟨⟨(R u90 Z876 90),Z3942,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1617,Z2374,Z3158⟩⟩,⟨⟨⟨Z187,Z3331,Z187,Z187⟩,⟨(R u70 Z1102 70),Z4042,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1846,Z2630⟩,⟨⟨Z493,Z3619,Z493,Z493⟩,⟨Z1392,Z4121,Z1392,Z1392⟩,Z2048,Z2754⟩,⟨⟨Z686,Z3882,Z686,Z686⟩,Z1534,Z2252,Z2856⟩,⟨⟨Z919,Z3966,Z919,Z919⟩,(R u1 Z1644 1),Z2411,(R Z3235 u61 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3385,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1163,Z4073,Z1163,Z1163⟩,Z1905,Z2656⟩,⟨⟨Z537,Z3716,Z537,Z537⟩,⟨(R u90 Z1414 90),(R Z4137 u45 45),(R u90 Z1414 90),(R u90 Z1414 90)⟩,(R u105 Z2112 105),Z2786⟩,⟨⟨Z739,Z3906,Z739,Z739⟩,Z1564,Z2270,Z2890⟩,⟨⟨Z959,Z3990,Z959,Z959⟩,Z1733,Z2438,Z3268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3294,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1013,Z4012,Z1013,Z1013⟩,Z1786,Z2482⟩,⟨⟨Z368,Z3498,Z368,Z368⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),(R Z4093 u45 45),(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩,(R u7 Z1965 7),Z2684⟩,⟨⟨Z607,Z3791,Z607,Z607⟩,⟨(R (R Z1477 u89 89) u125 125),Z4157,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2201,Z2811⟩,⟨⟨Z790,Z3928,Z790,Z790⟩,Z1595,Z2357,(R u58 Z3066 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3313,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1060 6),Z4029,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1826,(R Z2593 u122 122)⟩,⟨⟨(R u90 Z457 90),Z3589,(R u90 Z457 90),(R u90 Z457 90)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4109,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2005,(R Z2724 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3859,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u90 Z1513 90),Z2233,Z2840⟩,⟨⟨Z884,Z3950,Z884,Z884⟩,Z1623,Z2379,Z3199⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3339,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1122 7),Z4046,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1850,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z512,Z3653,Z512,Z512⟩,⟨(R u90 Z1402 90),Z4125,(R u90 Z1402 90),(R u90 Z1402 90)⟩,Z2060,Z2764⟩,⟨⟨Z709,Z3886,Z709,Z709⟩,Z1539,Z2257,Z2869⟩,⟨⟨Z929,Z3972,Z929,Z929⟩,(R u105 (R u65 Z1675 65) 105),Z2418,Z3246⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3405,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1176,Z4077,Z1176,Z1176⟩,(R u6 Z1921 6),Z2660⟩,⟨⟨Z553,Z3722,Z553,Z553⟩,⟨Z1418,Z4141,Z1418,Z1418⟩,(R Z2139 u41 41),Z2791⟩,⟨⟨Z751,Z3912,Z751,Z751⟩,Z1569,Z2304,Z2897⟩,⟨⟨Z973,Z3994,Z973,Z973⟩,Z1743,Z2458,Z3272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3300,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z4017,Z1032,Z1032⟩,Z1798,Z2486⟩,⟨⟨(R u65 Z399 65),Z3510,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R (R u90 Z1321 90) u122 122),Z4097,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R u7 Z1976 7),Z2688⟩,⟨⟨Z613,Z3810,Z613,Z613⟩,⟨Z1481,Z4161,Z1481,Z1481⟩,(R u105 Z2211 105),Z2815⟩,⟨⟨(R u65 Z821 65),Z3933,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1608,Z2363,Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3317,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1086 70),Z4034,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1831,Z2613⟩,⟨⟨Z469,Z3603,Z469,Z469⟩,⟨(R (R Z1374 u89 89) u123 123),Z4113,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2022,Z2736⟩,⟨⟨(R u70 Z668 70),Z3863,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u90 Z1518 90),Z2237,Z2845⟩,⟨⟨Z898,Z3957,Z898,Z898⟩,Z1630,Z2388,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3372,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1144 71),Z4065,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1880,Z2648⟩,⟨⟨Z522,Z3660,Z522,Z522⟩,⟨Z1406,Z4129,Z1406,Z1406⟩,(R u121 (R u105 Z2096 105) 121),Z2768⟩,⟨⟨(R u71 Z721 71),Z3898,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1547,Z2261,Z2880⟩,⟨⟨Z937,Z3976,Z937,Z937⟩,Z1693,Z2422,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3434,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1191,(R Z4081 u45 45),Z1191,Z1191⟩,(R u70 Z1938 70),Z2665⟩,⟨⟨Z566,Z3758,Z566,Z566⟩,⟨Z1426,Z4145,Z1426,Z1426⟩,Z2154,Z2796⟩,⟨⟨Z761,Z3916,Z761,Z761⟩,Z1573,Z2311,Z2908⟩,⟨⟨Z977,(R Z3998 u45 45),Z977,Z977⟩,Z1751,Z2464,Z3276⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3304,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1039,Z4021,Z1039,Z1039⟩,Z1803,Z2579⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3524,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R (R Z1345 u25 25) u59 59),Z4101,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u71 Z1993 71),Z2692⟩,⟨⟨Z625,Z3828,Z625,Z625⟩,⟨Z1497,Z4165,Z1497,Z1497⟩,Z2225,Z2824⟩,⟨⟨Z845,Z3937,Z845,Z845⟩,Z1612,Z2368,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨Z161,Z3321,Z161,Z161⟩,⟨(R u70 Z1095 70),Z4038,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1837,(R Z2619 u59 59)⟩,⟨⟨Z480,Z3615,Z480,Z480⟩,⟨Z1382,Z4117,Z1382,Z1382⟩,Z2033,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3874,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1523,Z2241,Z2850⟩,⟨⟨Z905,(R Z3961 u45 45),Z905,Z905⟩,Z1637,Z2399,Z3211⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3378,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1152 71),Z4069,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1892,Z2652⟩,⟨⟨Z528,Z3707,Z528,Z528⟩,⟨Z1410,(R Z4133 u45 45),Z1410,Z1410⟩,(R u121 (R u105 Z2104 105) 121),Z2782⟩,⟨⟨(R u71 Z729 71),Z3902,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1558,Z2266,Z2884⟩,⟨⟨Z947,Z3982,Z947,Z947⟩,Z1722,Z2430,Z3264⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3443,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1207,Z4085,Z1207,Z1207⟩,(R u70 Z1946 70),Z2675⟩,⟨⟨Z575,Z3763,Z575,Z575⟩,⟨(R (R Z1451 u25 25) u61 61),Z4149,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2170,Z2802⟩,⟨⟨Z775,Z3920,Z775,Z775⟩,Z1579,Z2329,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z998,Z4002,Z998,Z998⟩,Z1760,Z2469,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3291,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,Z4009,Z1003,Z1003⟩,Z1778,Z2475⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3472,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u90 Z1306 90),Z4090,(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z1952,Z2680⟩,⟨⟨Z580,Z3786,Z580,Z580⟩,⟨Z1468,Z4154,Z1468,Z1468⟩,(R (R Z2194 u41 41) u59 59),Z2808⟩,⟨⟨Z786,Z3925,Z786,Z786⟩,Z1585,Z2345,(R u58 (R u57 Z2954 57) 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3309,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1051 u69 69),Z4026,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1823,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z448,Z3577,Z448,Z448⟩,⟨Z1354,Z4106,Z1354,Z1354⟩,(R u71 Z2002 71),Z2704⟩,⟨⟨(R u6 Z635 6),Z3849,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1510,Z2230,Z2837⟩,⟨⟨Z878,Z3943,Z878,Z878⟩,Z1619,Z2376,(R u58 Z3176 58)⟩⟩,⟨⟨⟨Z188,Z3333,Z188,Z188⟩,⟨(R u70 Z1103 70),Z4043,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1847,Z2639⟩,⟨⟨Z503,Z3620,Z503,Z503⟩,⟨Z1393,Z4122,Z1393,Z1393⟩,Z2051,Z2755⟩,⟨⟨(R u7 Z688 7),Z3883,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1535,Z2253,Z2857⟩,⟨⟨Z924,Z3967,Z924,Z924⟩,(R u1 Z1653 1),Z2412,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3386,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1170,Z4074,Z1170,Z1170⟩,(R u6 Z1909 6),Z2657⟩,⟨⟨Z550,Z3718,Z550,Z550⟩,⟨(R u90 Z1415 90),(R Z4138 u45 45),(R u90 Z1415 90),(R u90 Z1415 90)⟩,Z2117,Z2787⟩,⟨⟨Z745,Z3909,Z745,Z745⟩,Z1565,Z2271,Z2891⟩,⟨⟨Z968,Z3991,Z968,Z968⟩,Z1736,Z2450,Z3269⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3295,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1019,Z4013,Z1019,Z1019⟩,Z1794,Z2483⟩,⟨⟨(R u1 Z379 1),Z3501,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),Z4094,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩,(R u7 Z1967 7),Z2685⟩,⟨⟨Z609,Z3792,Z609,Z609⟩,⟨(R Z1478 u125 125),Z4158,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2203,Z2812⟩,⟨⟨Z791,Z3930,Z791,Z791⟩,Z1599,Z2358,(R Z3077 u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3314,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1067 6),Z4030,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1827,Z2594⟩,⟨⟨(R u90 Z459 90),Z3591,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4110,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2011,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u70 Z661 70),Z3860,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u90 Z1514 90),Z2234,Z2841⟩,⟨⟨(R u90 Z886 90),Z3952,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1624,Z2381,Z3200⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3341,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1127 7),Z4047,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1851,(R Z2645 u123 123)⟩,⟨⟨Z516,Z3654,Z516,Z516⟩,⟨(R u90 Z1403 90),Z4126,(R u90 Z1403 90),(R u90 Z1403 90)⟩,Z2061,Z2765⟩,⟨⟨(R u71 Z714 71),Z3895,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1540,Z2258,Z2871⟩,⟨⟨Z931,Z3973,Z931,Z931⟩,(R u65 Z1679 65),Z2419,Z3247⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3415,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1178,Z4078,Z1178,Z1178⟩,(R u6 Z1923 6),Z2662⟩,⟨⟨Z555,Z3724,Z555,Z555⟩,⟨Z1419,Z4142,Z1419,Z1419⟩,(R u105 Z2144 105),Z2792⟩,⟨⟨Z752,Z3913,Z752,Z752⟩,Z1570,Z2306,Z2902⟩,⟨⟨Z974,Z3995,Z974,Z974⟩,Z1744,Z2460,Z3273⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3301,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1034,Z4018,Z1034,Z1034⟩,Z1799,Z2487⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3512,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1322,Z4098,Z1322,Z1322⟩,(R u7 Z1978 7),Z2689⟩,⟨⟨Z616,Z3823,Z616,Z616⟩,⟨Z1483,Z4162,Z1483,Z1483⟩,(R Z2221 u123 123),Z2817⟩,⟨⟨(R u65 Z824 65),Z3934,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1609,Z2365,Z3098⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3318,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1089 70),Z4035,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1834,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z474,Z3610,Z474,Z474⟩,⟨Z1375,(R Z4114 u45 45),Z1375,Z1375⟩,Z2023,Z2742⟩,⟨⟨(R u70 Z670 70),Z3864,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u90 Z1519 90),Z2238,Z2846⟩,⟨⟨Z900,Z3958,Z900,Z900⟩,Z1634,Z2389,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3373,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1146 71),Z4066,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1883,Z2649⟩,⟨⟨Z524,Z3663,Z524,Z524⟩,⟨Z1407,Z4130,Z1407,Z1407⟩,(R u121 (R u105 Z2098 105) 121),Z2779⟩,⟨⟨(R u71 Z723 71),Z3899,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1549,Z2262,Z2881⟩,⟨⟨Z939,Z3977,Z939,Z939⟩,Z1695,Z2424,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3436,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1194,Z4082,Z1194,Z1194⟩,(R u70 Z1940 70),Z2666⟩,⟨⟨Z568,Z3760,Z568,Z568⟩,⟨Z1428,Z4146,Z1428,Z1428⟩,Z2158,Z2797⟩,⟨⟨Z766,Z3917,Z766,Z766⟩,Z1575,(R u105 Z2315 105),Z2909⟩,⟨⟨Z981,Z3999,Z981,Z981⟩,Z1752,Z2465,Z3277⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3305,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1041,Z4022,Z1041,Z1041⟩,Z1804,Z2580⟩,⟨⟨Z421,Z3546,Z421,Z421⟩,⟨(R (R Z1346 u25 25) u59 59),Z4102,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u71 Z1994 71),Z2693⟩,⟨⟨(R Z627 u69 69),Z3829,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1506 u26 26),Z4166,(R Z1506 u26 26),(R Z1506 u26 26)⟩,Z2226,Z2833⟩,⟨⟨(R Z870 u26 26),Z3938,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1613,Z2369,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z162,Z3324,Z162,Z162⟩,⟨(R u70 Z1097 70),(R Z4039 u45 45),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1839,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z481,Z3616,Z481,Z481⟩,⟨Z1383,Z4118,Z1383,Z1383⟩,Z2039,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z677 70),Z3875,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u90 Z1525 90),Z2242,Z2853⟩,⟨⟨Z907,(R Z3962 u45 45),Z907,Z907⟩,Z1638,Z2401,(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3380,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1153 71),Z4070,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1895,Z2653⟩,⟨⟨Z529,Z3708,Z529,Z529⟩,⟨Z1411,(R Z4134 u45 45),Z1411,Z1411⟩,(R u121 (R u105 Z2106 105) 121),Z2783⟩,⟨⟨(R u71 Z730 71),Z3903,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1561,Z2267,Z2885⟩,⟨⟨Z949,Z3986,Z949,Z949⟩,Z1725,Z2433,Z3265⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3445,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1210,Z4086,Z1210,Z1210⟩,(R u70 Z1947 70),Z2676⟩,⟨⟨Z576,Z3764,Z576,Z576⟩,⟨(R (R Z1454 u25 25) u61 61),Z4150,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2177,Z2803⟩,⟨⟨Z777,(R Z3921 u45 45),Z777,Z777⟩,Z1581,Z2340,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z999,Z4003,Z999,Z999⟩,Z1763,Z2471,Z3281⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1781423 ok1781423)
