import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2175752 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 130307900334283) (lf 155653) (lf 155653)) (node (lf 774711505958748292) (lf 3375425) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216672799) (lf 125356808634426) (lf 69823216672799) (lf 69823216672799)) (lf 999917878962077846)) (node (node (lf 1302663) (lf 9372022478413690945710) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 3408249) (lf 129204227498147) (lf 129204227498147)) (node (lf 13624729795) (lf 136354877866086) (lf 13624729795) (lf 13624729795)) (lf 999920078253867210)) (node (node (lf 1253401) (lf 1720445434923434078) (lf 1253401) (lf 1253401)) (node (lf 106114751766697) (lf 11275395112) (lf 106114751766697) (lf 106114751766697)) (lf 128107668906183) (lf 9371954918371161194654)) (node (node (lf 2214846491) (lf 3293453) (lf 2214846491) (lf 2214846491)) (node (lf 101717107875993) (lf 92369177608216) (lf 101717107875993) (lf 101717107875993)) (lf 14966972615) (lf 13208364209916567142438))) (node (node (node (lf 172037) (lf 132507057873125) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 3490121) (lf 96218610196643) (lf 96218610196643)) (node (lf 140200551833775) (lf 139650862661696) (lf 140200551833775) (lf 140200551833775)) (lf 48933972287513)) (node (node (lf 1543675923) (lf 141303419363561) (lf 1543675923) (lf 1543675923)) (node (lf 7315234853) (lf 57349) (lf 7315234853) (lf 7315234853)) (lf 117111747322053) (lf 121510733455565)) (node (node (lf 101715631349909) (lf 70927023808625) (lf 101715631349909) (lf 101715631349909)) (node (lf 4094074917) (lf 14630838362) (lf 4094074917) (lf 4094074917)) (lf 120410416455883) (lf 106390194929471084095471648)) (node (node (lf 8191210140627843104918) (lf 3490073) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1414164371881812010) (lf 11274715176) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 8265082710607389065360) (lf 62129454243941))) (node (node (node (lf 1122313) (lf 8855504637150434525356) (lf 1122313) (lf 1122313)) (node (lf 89462576903014139050622984) (lf 3473755) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 96716463925156082222497824) (lf 15705210964) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 123709622493385)) (node (node (lf 117108257235091) (lf 15168323762) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 12482723845) (lf 4228259887) (lf 4228259887)) (lf 56630687883331) (lf 69825498701915)) (node (node (lf 10404224882845128286226) (lf 141304358969537) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101717107859607) (lf 10201735192) (lf 101717107859607) (lf 101717107859607)) (lf 5436448837) (lf 9445746396616225063072)) (node (node (lf 123708011454623) (lf 3309863) (lf 123708011454623) (lf 123708011454623)) (node (lf 855787295844155546) (lf 12482723892) (lf 855787295844155546) (lf 855787295844155546)) (lf 12544200349672429617172) (lf 66528037642313))) (node (node (node (lf 1286289) (lf 132507192058063) (lf 1286289) (lf 1286289)) (node (lf 101716705222793) (lf 3457383) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197728441) (lf 131956025983066) (lf 141300197728441) (lf 141300197728441)) (lf 52233044189211)) (node (node (lf 47832447049751) (lf 140754200363224) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959783715651750) (lf 15435874309) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486430125394151096454) (lf 140202833862875)) (node (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (node (lf 66524816023607) (lf 14630469649) (lf 66524816023607) (lf 66524816023607)) (lf 1695823) (lf 125909316706469)) (node (node (lf 12013854883) (lf 3506485) (lf 12013854883) (lf 12013854883)) (node (lf 12685107357) (lf 116560447045686) (lf 12685107357) (lf 12685107357)) (lf 990910679573102740) (lf 132506789388457)))) (node (node (node (node (lf 1204357) (lf 131407411962027) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 3506497) (lf 1368103) (lf 1368103)) (node (lf 106115691405471) (lf 136351925076026) (lf 106115691405471) (lf 106115691405471)) (lf 48934106603593)) (node (node (lf 1695903) (lf 62129856946225) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 3506553) (lf 129205167055019) (lf 129205167055019)) (node (lf 15235375299) (lf 17047568510) (lf 15235375299) (lf 15235375299)) (lf 999919527894007962)) (node (node (lf 84628054252200188107210772) (lf 14093889002892771967038) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 7084346957107568115856) (lf 12214919222) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107132035269) (lf 1843297)) (node (node (lf 4228112407) (lf 3244303) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184553) (lf 105563317338136) (lf 136902151184553) (lf 136902151184553)) (lf 1712209) (lf 128108608643239))) (node (node (node (lf 1220741) (lf 15906726117) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 3391829) (lf 127005338443943) (lf 127005338443943)) (node (lf 9371810785588751548574) (lf 123158724870216) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 66526963769369)) (node (node (lf 12013707411) (lf 132507057856721) (lf 12013707411) (lf 12013707411)) (node (lf 12684992683) (lf 139269) (lf 12684992683) (lf 12684992683)) (lf 7822338331541218279556) (lf 14832853149)) (node (node (lf 119309428007049) (lf 70927023743041) (lf 119309428007049) (lf 119309428007049)) (node (lf 34638441930775) (lf 15301927012) (lf 34638441930775) (lf 34638441930775)) (lf 129207314784459) (lf 123710025179345)) (node (node (lf 53328528793625) (lf 3277083) (lf 53328528793625) (lf 53328528793625)) (node (lf 105016045559987) (lf 109962437656616) (lf 105016045559987) (lf 105016045559987)) (lf 8855446076609772716176) (lf 66528037642343))) (node (node (node (lf 79791760605864921497911300) (lf 62129856897071) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826477860678582280) (lf 3277149) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 96718788228421268019740704) (lf 119861129461846) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 119311307448473)) (node (node (lf 7822122132367603810436) (lf 827477) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468967) (lf 13422362629) (lf 7449468967) (lf 7449468967)) (lf 98531217821735768159698950) (lf 53332690001951)) (node (node (lf 120407194837147) (lf 17249018049) (lf 120407194837147) (lf 120407194837147)) (node (lf 855785096552530086) (lf 1187892) (lf 855785096552530086) (lf 855785096552530086)) (lf 7315628109) (lf 15369789603)) (node (node (lf 7084274890716363292816) (lf 3457321) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738222026805) (lf 14362001460) (lf 35738222026805) (lf 35738222026805)) (lf 121510330785989) (lf 132506789404901))) (node (node (node (lf 1679517) (lf 140203773485287) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 3342701) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9445602264933595545776) (lf 126458870415456) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 12765570287955624935450)) (node (node (lf 118207768879251) (lf 1153058409375531192) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695688745) (lf 16107044869) (lf 62125695688745) (lf 62125695688745)) (lf 1646665) (lf 123710025162911)) (node (node (lf 10805813403) (lf 3416479) (lf 10805813403) (lf 10805813403)) (node (lf 35737953542185) (lf 15301640209) (lf 35737953542185) (lf 35737953542185)) (lf 5302214727) (lf 130307497435301)) (node (node (lf 8338730055520019054755) (lf 3473719) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564735) (lf 125356540198966) (lf 1564735) (lf 1564735)) (lf 1540282755513507862) (lf 136905372803273)))) (node (node (node (node (lf 1335431) (lf 1071986469458690218) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 3342661) (lf 56628003282983) (lf 56628003282983)) (node (lf 140200686117047) (lf 117660629778496) (lf 140200686117047) (lf 140200686117047)) (lf 66526963769431)) (node (node (lf 139273) (lf 111225898279995991999184976) (lf 139273) (lf 139273)) (node (lf 1053944579064430763) (lf 3416479) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530505183301) (lf 53332555816989)) (node (node (lf 88520954929301) (lf 141304358756543) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827363070096) (lf 12886007872) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 7969930299079227113608) (lf 70925010329633)) (node (node (lf 12819112095) (lf 3162391) (lf 12819112095) (lf 12819112095)) (node (lf 1116998273120780456) (lf 119856968712216) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 62127843418185) (lf 127008828350631))) (node (node (node (lf 73735) (lf 15906726061) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 3408215) (lf 127005875298467) (lf 127005875298467)) (node (lf 1581121) (lf 131954818023496) (lf 1581121) (lf 1581121)) (lf 136903762043093)) (node (node (lf 12013756563) (lf 9445818464107210014896) (lf 12013756563) (lf 12013756563)) (node (lf 15906250925) (lf 10200743941) (lf 15906250925) (lf 15906250925)) (lf 8412670172896167501956) (lf 15101305037)) (node (node (lf 7969822186296669536392) (lf 70926620958785) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1396149973103861782) (lf 1917063) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 129207314768067) (lf 123709890961569)) (node (node (lf 53330676293661) (lf 3211553) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399648923) (lf 123156577386536) (lf 103916399648923) (lf 103916399648923)) (lf 14295916691) (lf 66527500754985))) (node (node (node (lf 7379454313395251101828) (lf 69826438291503) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 3440993) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691421857) (lf 15705227350) (lf 106115691421857) (lf 106115691421857)) (lf 136904298930329)) (node (node (lf 1237015) (lf 8658034777) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 14362001413) (lf 12819243183) (lf 12819243183)) (lf 118211393167559) (lf 69825364451415)) (node (node (lf 102815008776339) (lf 141303956250849) (lf 102815008776339) (lf 102815008776339)) (node (lf 855784546461073558) (lf 12885426193) (lf 855784546461073558) (lf 855784546461073558)) (lf 15906480331) (lf 15772442819)) (node (node (lf 8265006124671490523280) (lf 3195179) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 35738221977645) (lf 15435874356) (lf 35738221977645) (lf 35738221977645)) (lf 121510599237781) (lf 136905372803303))) (node (node (node (lf 385041) (lf 140203773485231) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 3375473) (lf 1400875) (lf 1400875)) (node (lf 9445602263833815416992) (lf 139653010145376) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 122610379350227)) (node (node (lf 100615985488019) (lf 15906611389) (lf 100615985488019) (lf 100615985488019)) (node (lf 62126769446953) (lf 17046683653) (lf 62126769446953) (lf 62126769446953)) (lf 99135754527527676485877768) (lf 140202699612375)) (node (node (lf 10805813397) (lf 3547567) (lf 10805813397) (lf 10805813397)) (node (lf 66524279119913) (lf 1916945) (lf 66524279119913) (lf 66524279119913)) (lf 7449862223) (lf 1062975421309026468)) (node (node (lf 55528357437477) (lf 3391803) (lf 55528357437477) (lf 55528357437477)) (node (lf 69823350956091) (lf 136351656640566) (lf 69823350956091) (lf 69823350956091)) (lf 119311441748119) (lf 9150666052579048063176)))) (node (node (node (node (lf 1597603) (lf 1941613) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 3375433) (lf 56628540203047) (lf 56628540203047)) (node (lf 105015911309471) (lf 126456722931776) (lf 105015911309471) (lf 105015911309471)) (lf 66526426882073)) (node (node (lf 1187977) (lf 111225898279994892218925104) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 3441023) (lf 3288703013) (lf 3288703013)) (lf 125907571876035) (lf 123709890978005)) (node (node (lf 101715094462601) (lf 140754602934462) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550824099) (lf 14228185172) (lf 12550824099) (lf 12550824099)) (lf 8560262142083443753096) (lf 53332287299617)) (node (node (lf 14966579355) (lf 3375385) (lf 14966579355) (lf 14966579355)) (node (lf 1531963) (lf 15704719384) (lf 1531963) (lf 1531963)) (lf 132506252353743) (lf 1044962122311188646))) (node (node (node (lf 1122439) (lf 16175177933) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 3539287) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738221944865) (lf 119860995244116) (lf 35738221944865) (lf 35738221944865)) (lf 123709622509721)) (node (node (lf 29138736029715) (lf 9445818463007429755056) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 425989) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834058006599) (lf 8265136760400524181660)) (node (node (lf 17044376608787) (lf 17249067233) (lf 17044376608787) (lf 17044376608787)) (node (lf 101717107957927) (lf 16644104312) (lf 101717107957927) (lf 101717107957927)) (lf 1679437) (lf 8302034753247350751392)) (node (node (lf 87046201075363972919820304) (lf 3162407) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105015911211163) (lf 131952670539816) (lf 105015911211163) (lf 105015911211163)) (lf 14698569923) (lf 62129454227497))) (node (node (node (lf 237573) (lf 140203907735787) (lf 237573) (lf 237573)) (node (lf 101716705222821) (lf 3539297) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197744817) (lf 123159932829786) (lf 141300197744817) (lf 141300197744817)) (lf 9150593986187843141784)) (node (node (lf 47830836387863) (lf 141303956185305) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452267) (lf 15033171973) (lf 16040452267) (lf 16040452267)) (lf 127007486173379) (lf 69825364418639)) (node (node (lf 837756402579759250) (lf 3162371) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772813337) (lf 14227767313) (lf 31339772813337) (lf 31339772813337)) (lf 14832738501) (lf 59930162274341)) (node (node (lf 11476967587) (lf 3375413) (lf 11476967587) (lf 11476967587)) (node (lf 106115557187757) (lf 17046683700) (lf 106115557187757) (lf 106115557187757)) (lf 8117540287063797563540) (lf 136904835915945))) (node (node (node (lf 9961593105864873607174) (lf 9372026984762366017710) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 96218878664867) (lf 3506545) (lf 96218878664867) (lf 96218878664867)) (node (lf 13356277955) (lf 136354743648356) (lf 13356277955) (lf 13356277955)) (lf 121510733439131)) (node (node (lf 6715326495144419672198) (lf 15839494332) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751783085) (lf 1187975) (lf 106114751783085) (lf 106114751783085)) (lf 128106595147973) (lf 140202699579599)) (node (node (lf 14832345237) (lf 3178765) (lf 14832345237) (lf 14832345237)) (node (lf 66524816023577) (lf 16643981329) (lf 66524816023577) (lf 66524816023577)) (lf 16040730831) (lf 61029808136231)) (node (node (lf 95119098552483) (lf 3178813) (lf 95119098552483) (lf 95119098552483)) (node (lf 69823350956079) (lf 116560715481146) (lf 69823350956079) (lf 69823350956079)) (lf 122609976533143) (lf 9150666052579047833768))))) (node (node (node (node (node (lf 286725) (lf 130307900334251) (lf 286725) (lf 286725)) (node (lf 1026913085091496068) (lf 3408193) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 96114251522628260181950494) (lf 126456320278586) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 999917328870719638)) (node (node (lf 1433735) (lf 1974385) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 3424633) (lf 129205167038635) (lf 129205167038635)) (node (lf 14161600707) (lf 139653412798566) (lf 14161600707) (lf 14161600707)) (lf 999920078253867162)) (node (node (lf 31338296188951) (lf 1720445434923434046) (lf 31338296188951) (lf 31338296188951)) (node (lf 132503030833321) (lf 425991) (lf 132503030833321) (lf 132503030833321)) (lf 119310502125705) (lf 9371954918371161129118)) (node (node (lf 2214846487) (lf 3326221) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297257) (lf 10200973336) (lf 136901614297257) (lf 136901614297257)) (lf 16040714439) (lf 1612349146650951718))) (node (node (node (lf 303109) (lf 16175177963) (lf 303109) (lf 303109)) (node (lf 100616656707747) (lf 3539273) (lf 100616656707747) (lf 100616656707747)) (node (lf 140200551833759) (lf 116561655005256) (lf 140200551833759) (lf 140200551833759)) (lf 66526426865689)) (node (node (lf 1812127763) (lf 132507192074449) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 1105925) (lf 7315365933) (lf 7315365933)) (lf 125907840344261) (lf 14832853205)) (node (node (lf 101715094446217) (lf 70927023808609) (lf 101715094446217) (lf 101715094446217)) (node (lf 3557072917) (lf 15033171975) (lf 3557072917) (lf 3557072917)) (lf 129206509478091) (lf 106390194929471083827036192)) (node (node (lf 1318945) (lf 3522841) (lf 1318945) (lf 1318945)) (node (lf 1414164371881811994) (lf 100066832859176) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 8855378520966094717072) (lf 66527500755045))) (node (node (node (lf 40134926082057) (lf 1957999) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678582308) (lf 3490139) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 96718788228421268288241712) (lf 131955623329876) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 136904298930389)) (node (node (lf 117108525670547) (lf 991333) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 12483338298) (lf 7449485359) (lf 7449485359)) (lf 56630687948871) (lf 53332690034719)) (node (node (lf 10404368998033204142098) (lf 141304358904001) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015642841239) (lf 11274616849) (lf 105015642841239) (lf 105015642841239)) (lf 6241787981) (lf 15504023779)) (node (node (lf 106113677893785) (lf 3375401) (lf 106113677893785) (lf 106113677893785)) (node (lf 846779546229620890) (lf 12885426228) (lf 846779546229620890) (lf 846779546229620890)) (lf 121510599237843) (lf 66528037642281))) (node (node (node (lf 1417361) (lf 132507192058031) (lf 1417361) (lf 1417361)) (node (lf 128104984289417) (lf 3506535) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197728433) (lf 136354072559706) (lf 141300197728433) (lf 141300197728433)) (lf 51133398212635)) (node (node (lf 84023517546408279781031942) (lf 140754200363192) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1450033) (lf 15436128358) (lf 1450033) (lf 1450033)) (lf 8486466154191170060422) (lf 123710025195679)) (node (node (lf 2214830107) (lf 3285391) (lf 2214830107) (lf 2214830107)) (node (lf 31339772715033) (lf 14630920282) (lf 31339772715033) (lf 31339772715033)) (lf 5436465227) (lf 130307766132933)) (node (node (lf 15235080355) (lf 3359031) (lf 15235080355) (lf 15235080355)) (node (lf 12953559213) (lf 117659958689846) (lf 12953559213) (lf 12953559213)) (lf 1761367) (lf 136904835899593)))) (node (node (node (node (lf 1335429) (lf 131407411765419) (lf 1335429) (lf 1335429)) (node (lf 30239321546787) (lf 3522881) (lf 30239321546787) (lf 30239321546787)) (node (lf 140200686117051) (lf 139650460008506) (lf 140200686117051) (lf 140200686117051)) (lf 66526426882133)) (node (node (lf 1695919) (lf 62129856913457) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 3539321) (lf 129205167022243) (lf 129205167022243)) (node (lf 8338874188302428700867) (lf 136355548954736) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1810525)) (node (node (lf 84628054252196339615170568) (lf 1720444884026638398) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8855234388183685070992) (lf 12482723847) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668906181) (lf 70925010329693)) (node (node (lf 86441664369572614550798358) (lf 3260687) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136902151184537) (lf 109961363914776) (lf 136902151184537) (lf 136902151184537)) (lf 53331750412361) (lf 131407277777095))) (node (node (node (lf 1351813) (lf 130307900350669) (lf 1351813) (lf 1351813)) (node (lf 127005875314855) (lf 3424597) (lf 127005875314855) (lf 127005875314855)) (node (lf 9371810785588751483038) (lf 125357748158536) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 66526426767385)) (node (node (lf 10403111059) (lf 141303419314385) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 1187845) (lf 15906218155) (lf 15906218155)) (lf 8412634141899923931268) (lf 123709890928845)) (node (node (lf 6789122479188201341064) (lf 70927023611969) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339772698647) (lf 15435874311) (lf 31339772698647) (lf 31339772698647)) (lf 120410416439491) (lf 141302345490649)) (node (node (lf 53330676293663) (lf 3408159) (lf 53330676293663) (lf 53330676293663)) (node (lf 105016045559979) (lf 116559507521576) (lf 105016045559979) (lf 105016045559979)) (lf 14430150867) (lf 62129454243913))) (node (node (node (lf 110512261243017) (lf 69826572574799) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678565896) (lf 3318163) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 96718788228420168508112928) (lf 123159664394326) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 136903762026649)) (node (node (lf 954846693886673028) (lf 827445) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7449600047) (lf 13422862408) (lf 7449600047) (lf 7449600047)) (lf 113812943986883) (lf 69825498701903)) (node (node (lf 102814874558611) (lf 17248952545) (lf 102814874558611) (lf 102814874558611)) (node (lf 855785096552530070) (lf 12214255633) (lf 855785096552530070) (lf 855785096552530070)) (lf 14027432139) (lf 15772475619)) (node (node (lf 8264866511433774596240) (lf 3506473) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35738222026797) (lf 14630469684) (lf 35738222026797) (lf 35738222026797)) (lf 121510330785941) (lf 136904835916005))) (node (node (node (lf 1679533) (lf 131407411994831) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 3285391) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9445602264933595545760) (lf 15705309280) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1558297154291458074)) (node (node (lf 100615985504407) (lf 17248919773) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446959) (lf 16107217008) (lf 62126769446959) (lf 62126769446959)) (lf 99135754527527676485877828) (lf 140202833862863)) (node (node (lf 10537361557) (lf 3449251) (lf 10537361557) (lf 10537361557)) (node (lf 35737953542169) (lf 15302008932) (lf 35737953542169) (lf 35737953542169)) (lf 6375989323) (lf 1062977070778040516)) (node (node (lf 1351717) (lf 3506487) (lf 1351717) (lf 1351717)) (node (lf 35738356244535) (lf 126456051843126) (lf 35738356244535) (lf 35738356244535)) (lf 1540279456911376406) (lf 136905372803241)))) (node (node (node (node (lf 1597575) (lf 1071986469458493610) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 3227975) (lf 56628540153895) (lf 56628540153895)) (node (lf 140200686117039) (lf 119859653066816) (lf 140200686117039) (lf 140200686117039)) (lf 53332287348761)) (node (node (lf 270353) (lf 111225898279995991999184944) (lf 270353) (lf 270353)) (node (lf 1053944579064422562) (lf 3359103) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042054213) (lf 53332555767885)) (node (node (lf 84122774184073) (lf 140203773386943) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550856883) (lf 13422362631) (lf 12550856883) (lf 12550856883)) (lf 8560226109437932765320) (lf 53332555800657)) (node (node (lf 14966595743) (lf 3211543) (lf 14966595743) (lf 14966595743)) (node (lf 1116998273120780440) (lf 123155503644696) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 62128917192781) (lf 131407143297191))) (node (node (node (lf 188423) (lf 16175177957) (lf 188423) (lf 188423)) (node (lf 127005875364007) (lf 3424599) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356260913) (lf 136352864600136) (lf 35738356260913) (lf 35738356260913)) (lf 119311441764505)) (node (node (lf 14161240211) (lf 8892402629997261095088) (lf 14161240211) (lf 14161240211)) (node (lf 12684992677) (lf 10201636888) (lf 12684992677) (lf 12684992677)) (lf 1630279) (lf 15101304989)) (node (node (lf 7969822190145161576584) (lf 70926084087873) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1396146674501730326) (lf 16107044871) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 981897982156300482) (lf 141302345441489)) (node (node (lf 53330676293657) (lf 3277089) (lf 53330676293657) (lf 53330676293657)) (node (lf 103916399583387) (lf 125355600674856) (lf 103916399583387) (lf 103916399583387)) (lf 14698602707) (lf 57731273269289))) (node (node (node (lf 237585) (lf 13503521126143398363182) (lf 237585) (lf 237585)) (node (lf 128104984289447) (lf 3473761) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197744829) (lf 131955757547606) (lf 141300197744829) (lf 141300197744829)) (lf 136903761928345)) (node (node (lf 30238247673875) (lf 8121032761) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040468655) (lf 14362386518) (lf 16040468655) (lf 16040468655)) (lf 127007486189767) (lf 52232909938719)) (node (node (lf 120407194820755) (lf 141303956250817) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515577) (lf 12886089792) (lf 1515577) (lf 1515577)) (lf 14027432133) (lf 15772442787)) (node (node (lf 2617548835) (lf 3260715) (lf 2617548835) (lf 2617548835)) (node (lf 35738221977629) (lf 1916980) (lf 35738221977629) (lf 35738221977629)) (lf 119311307415701) (lf 132506789404873))) (node (node (node (lf 647185) (lf 140203773452495) (lf 647185) (lf 647185)) (node (lf 32438747504683) (lf 3441009) (lf 32438747504683) (lf 32438747504683)) (node (lf 1597507) (lf 126459138850916) (lf 1597507) (lf 1597507)) (lf 122610379350219)) (node (node (lf 118208171532435) (lf 17181802716) (lf 118208171532435) (lf 118208171532435)) (node (lf 91880723694654925561987088) (lf 17046741118) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 99135754527527676485861384) (lf 122610245099679)) (node (node (lf 12684894365) (lf 3383707) (lf 12684894365) (lf 12684894365)) (node (lf 66524279119897) (lf 1917073) (lf 66524279119897) (lf 66524279119897)) (lf 14027448523) (lf 1062977070777794724)) (node (node (lf 55528894308389) (lf 3440955) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356211759) (lf 139650191573046) (lf 35738356211759) (lf 35738356211759)) (lf 122610110881991) (lf 9150666052579048063144)))) (node (node (node (node (lf 873787397950718084) (lf 62129722662989) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88858040197222780681601030) (lf 3408201) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200551866551) (lf 15705047104) (lf 140200551866551) (lf 140200551866551)) (lf 53332287332425)) (node (node (lf 1319057) (lf 132507192107241) (lf 1319057) (lf 1319057)) (node (lf 4094042157) (lf 3473791) (lf 4094042157) (lf 4094042157)) (lf 117111747289283) (lf 123709890977997)) (node (node (lf 119307280507017) (lf 1153061708313116862) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550824083) (lf 14362001415) (lf 12550824083) (lf 12550824083)) (lf 1663051) (lf 106390194929471084095537232)) (node (node (lf 12819095703) (lf 3408153) (lf 12819095703) (lf 12819095703)) (node (lf 34638710399003) (lf 131951596797976) (lf 34638710399003) (lf 34638710399003)) (lf 123709085556937) (lf 1071984270166769830))) (node (node (node (lf 1237127) (lf 16175177901) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 3359067) (lf 1384489) (lf 1384489)) (node (lf 70922862567457) (lf 123159530176596) (lf 70922862567457) (lf 70922862567457)) (lf 136903762043081)) (node (node (lf 29139004465171) (lf 1859795) (lf 29139004465171) (lf 29139004465171)) (node (lf 1433647) (lf 1089588) (lf 1433647) (lf 1433647)) (lf 56630151028807) (lf 1826911)) (node (node (lf 50031738724379) (lf 17249067201) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107957911) (lf 17046683655) (lf 101717107957911) (lf 101717107957911)) (lf 5436448843) (lf 9445746397716005191840)) (node (node (lf 88521357631641) (lf 3211559) (lf 88521357631641) (lf 88521357631641)) (node (lf 102816351084699) (lf 136350717116456) (lf 102816351084699) (lf 102816351084699)) (lf 14698569875) (lf 66527500738633))) (node (node (node (lf 368645) (lf 132507192090831) (lf 368645) (lf 368645)) (node (lf 101716168319113) (lf 3375461) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197744801) (lf 125358956118106) (lf 141300197744801) (lf 141300197744801)) (lf 9150593986187708924056)) (node (node (lf 47832447000599) (lf 141303956185273) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226791) (lf 15033475168) (lf 12819226791) (lf 12819226791)) (lf 127008023044291) (lf 69825364418591)) (node (node (lf 981871590655615122) (lf 3187075) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136309) (lf 14228267092) (lf 66524279136309) (lf 66524279136309)) (lf 15906480325) (lf 13134568226422339960868)) (node (node (lf 12013838499) (lf 3391797) (lf 12013838499) (lf 12013838499)) (node (lf 106115557187741) (lf 102266795671606) (lf 106115557187741) (lf 106115557187741)) (lf 990910679573217428) (lf 128108608430249))) (node (node (node (lf 1302673) (lf 8855513644349823500462) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 3539313) (lf 102816082665643) (lf 102816082665643)) (node (lf 13624713411) (lf 139653278580836) (lf 13624713411) (lf 13624713411)) (lf 121510733373595)) (node (node (lf 7895918115861830975622) (lf 140753327849660) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849709) (lf 10200743943) (lf 132503030849709) (lf 132503030849709)) (lf 110514274869385) (lf 140202699579551)) (node (node (lf 14832607389) (lf 3195149) (lf 14832607389) (lf 14832607389)) (node (lf 66524279021593) (lf 16644186232) (lf 66524279021593) (lf 66524279021593)) (lf 13893198023) (lf 1612349146718330950)) (node (node (lf 125905424130211) (lf 3277117) (lf 125905424130211) (lf 125905424130211)) (node (lf 69823350956063) (lf 117660227125306) (lf 69823350956063) (lf 69823350956063)) (lf 999917878962176198) (lf 9150666052578913616040))))) (node (node (node (node (node (lf 548869) (lf 130307900137643) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 3440961) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691405495) (lf 15704997946) (lf 106115691405495) (lf 106115691405495)) (lf 1777753)) (node (node (lf 1695879) (lf 70926084202605) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 3449251) (lf 102816082649251) (lf 102816082649251)) (node (lf 15235342531) (lf 16108044400) (lf 15235342531) (lf 15235342531)) (lf 999920078253801626)) (node (node (lf 48930482233367) (lf 1720445434923302974) (lf 48930482233367) (lf 48930482233367)) (node (lf 132504104607917) (lf 1105972) (lf 132504104607917) (lf 132504104607917)) (lf 128106595147913) (lf 9371954918370892693662)) (node (node (lf 4228128799) (lf 3162383) (lf 4228128799) (lf 4228128799)) (node (lf 136901614297241) (lf 100065759117336) (lf 136901614297241) (lf 136901614297241)) (lf 16040845519) (lf 131407277777123))) (node (node (node (lf 565253) (lf 132507057873101) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 3195211) (lf 127004935774371) (lf 127004935774371)) (node (lf 7084410014100092207262) (lf 117661166649416) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 66526963769417)) (node (node (lf 10134659219) (lf 141303419363537) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 1089543) (lf 11879686315) (lf 11879686315)) (lf 125908377215173) (lf 121510733455517)) (node (node (lf 119307280490633) (lf 70927023808577) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363464596172608667668) (lf 15033491552) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410282221763) (lf 106390194929469984315408416)) (node (node (lf 53328528793629) (lf 3162395) (lf 53328528793629) (lf 53328528793629)) (node (lf 1414163272302936090) (lf 102265856147496) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 8855446076609906966672) (lf 57731273498697))) (node (node (node (lf 79790579942186610048679940) (lf 69826572574823) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347790445215167578120) (lf 3539291) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 96718788228421268288241696) (lf 136353669906516) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 123709622493337)) (node (node (lf 117108525703317) (lf 991317) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 12885426181) (lf 3154468903) (lf 3154468903)) (lf 98530627489893313900199942) (lf 53332690001999)) (node (node (lf 87421711769747) (lf 17249018097) (lf 87421711769747) (lf 87421711769747)) (node (lf 100617327796375) (lf 11275477032) (lf 100617327796375) (lf 100617327796375)) (lf 7315529805) (lf 15772459235)) (node (node (lf 123705863938201) (lf 3408169) (lf 123705863938201) (lf 123705863938201)) (node (lf 855786745484361882) (lf 13422362676) (lf 855786745484361882) (lf 855786745484361882)) (lf 119311307530437) (lf 62129453998121))) (node (node (node (lf 1679505) (lf 140203907735759) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 3539303) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197728417) (lf 139652607492186) (lf 141300197728417) (lf 141300197728417)) (lf 52232909840411)) (node (node (lf 87421443301523) (lf 140754200232120) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695688749) (lf 1916933) (lf 62125695688749) (lf 62125695688749)) (lf 8486466157489772093574) (lf 123710025162959)) (node (node (lf 4093911069) (lf 3326211) (lf 4093911069) (lf 4093911069)) (node (lf 66524279136297) (lf 15033171985) (lf 66524279136297) (lf 66524279136297)) (lf 5436465223) (lf 130307766132901)) (node (node (lf 12013887651) (lf 3408183) (lf 12013887651) (lf 12013887651)) (node (lf 12953559197) (lf 119858981978166) (lf 12953559197) (lf 12953559197)) (lf 1540282755513507910) (lf 136904835899561)))) (node (node (node (node (lf 1597573) (lf 129207851638955) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 3547567) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115691372719) (lf 109964048269376) (lf 106115691372719) (lf 106115691372719)) (lf 48934106603545)) (node (node (lf 927837191354318982) (lf 62129722499121) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 3187075) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1613893) (lf 139654083887216) (lf 1613893) (lf 1613893)) (lf 53332555817045)) (node (node (lf 84628054252200188107210760) (lf 141304358887647) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8855301943827497320592) (lf 12483354682) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107668971721) (lf 53332690051105)) (node (node (lf 10805829787) (lf 3293455) (lf 10805829787) (lf 10805829787)) (node (lf 136901614182553) (lf 116558433779736) (lf 136901614182553) (lf 136901614182553)) (lf 62128917192783) (lf 131407277777063))) (node (node (node (lf 1613957) (lf 130307900350637) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 3490133) (lf 100617059360931) (lf 100617059360931)) (node (lf 9371810785588483047582) (lf 126457259802696) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 123709622509781)) (node (node (lf 12013723795) (lf 141303419314353) (lf 12013723795) (lf 12013723795)) (node (lf 11879686309) (lf 1089553) (lf 11879686309) (lf 11879686309)) (lf 8412670170696942895236) (lf 15101305045)) (node (node (lf 7969714099905612644488) (lf 70926621089889) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638307581975) (lf 15436144742) (lf 34638307581975) (lf 34638307581975)) (lf 129206509461699) (lf 141302345490641)) (node (node (lf 35736342732825) (lf 3522847) (lf 35736342732825) (lf 35736342732825)) (node (lf 105016045559963) (lf 117659019165736) (lf 105016045559963) (lf 105016045559963)) (lf 14698586323) (lf 62129454243881))) (node (node (node (lf 6198790635083801870468) (lf 69826572574767) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 3375457) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115691421881) (lf 125358687682646) (lf 106115691421881) (lf 106115691421881)) (lf 136904298930377)) (node (node (lf 954848892909928580) (lf 696373) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11879702699) (lf 14227767301) (lf 11879702699) (lf 11879702699)) (lf 118210990497987) (lf 69825498701855)) (node (node (lf 120407060603027) (lf 17248952513) (lf 120407060603027) (lf 120407060603027)) (node (lf 828762948696850582) (lf 12215001142) (lf 828762948696850582) (lf 828762948696850582)) (lf 13758980293) (lf 15504007363)) (node (node (lf 8265006124671624773776) (lf 3522857) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738222026781) (lf 15033172020) (lf 35738222026781) (lf 35738222026781)) (lf 117112149942421) (lf 128108608659657))) (node (node (node (lf 918828892453732484) (lf 131407411994799) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123400) (lf 3309935) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9445602264933595480224) (lf 131956428636256) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 12765570287955624935450)) (node (node (lf 118208171548823) (lf 17248919741) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737416605737) (lf 16643981317) (lf 35737416605737) (lf 35737416605737)) (lf 99135164195684672269221896) (lf 140202833862815)) (node (node (lf 12684861595) (lf 3482023) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023605) (lf 15435874321) (lf 66524816023605) (lf 66524816023605)) (lf 7449731147) (lf 1062977070778040484)) (node (node (lf 29139809902627) (lf 3522871) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738356244527) (lf 15704965174) (lf 35738356244527) (lf 35738356244527)) (lf 12617996333166656798742) (lf 132506789159081)))) (node (node (node (node (lf 1335443) (lf 1062978719843958954) (lf 1335443) (lf 1335443)) (node (lf 56628003266595) (lf 3260743) (lf 56628003266595) (lf 56628003266595)) (node (lf 140200686117023) (lf 123158187999296) (lf 140200686117023) (lf 140200686117023)) (lf 66526426882121)) (node (node (lf 401425) (lf 111225898279995991998988336) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 3383707) (lf 1417261) (lf 1417261)) (lf 97926681115943859833552900) (lf 53332555767837)) (node (node (lf 101715094462613) (lf 140754603065566) (lf 101715094462613) (lf 101715094462613)) (node (lf 12282388643) (lf 13422878792) (lf 12282388643) (lf 12282388643)) (lf 8560262138234951729288) (lf 53332555800609)) (node (node (lf 10671579287) (lf 3227927) (lf 10671579287) (lf 10671579287)) (node (lf 1116994424628641944) (lf 125354526933016) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 62128917192777) (lf 1071984270166999238))) (node (node (node (lf 319495) (lf 132507057823949) (lf 319495) (lf 319495)) (node (lf 6715398561535624495238) (lf 3473751) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738356260897) (lf 139651399532616) (lf 35738356260897) (lf 35738356260897)) (lf 123709622509769)) (node (node (lf 7748434236364146507923) (lf 9445818464107209818288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906218149) (lf 11274616837) (lf 15906218149) (lf 15906218149)) (lf 47833655337027) (lf 14832804045)) (node (node (lf 7969822190145161560200) (lf 17249067257) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11437260579666835849238) (lf 16107233392) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1053955576194228418) (lf 141302345441441)) (node (node (lf 87045020344130017658339344) (lf 3178789) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105015911276715) (lf 126455112319016) (lf 105015911276715) (lf 105015911276715)) (lf 14430134467) (lf 66528037642341))) (node (node (node (lf 368657) (lf 13503584176538181550126) (lf 368657) (lf 368657)) (node (lf 101716168335497) (lf 3490145) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115691389089) (lf 136353804124246) (lf 106115691389089) (lf 106115691389089)) (lf 8265118743802991411352)) (node (node (lf 47830433718291) (lf 8120901689) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 14630469637) (lf 11745452199) (lf 11745452199)) (lf 127008023060679) (lf 69825364451407)) (node (node (lf 120409073901723) (lf 141303956119745) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953558581) (lf 13422362641) (lf 35737953558581) (lf 35737953558581)) (lf 14832771277) (lf 8634112179769926238370)) (node (node (lf 2886000675) (lf 3178801) (lf 2886000675) (lf 2886000675)) (node (lf 11658630518499585654812) (lf 16107044916) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 121510330671253) (lf 132506789404841))) (node (node (node (lf 647199) (lf 140203773452463) (lf 647199) (lf 647199)) (node (lf 10994520702001000833058) (lf 3457393) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 4765294659) (lf 15705342052) (lf 4765294659) (lf 4765294659)) (lf 122610379350171)) (node (node (lf 118209782145171) (lf 17181802684) (lf 118209782145171) (lf 118209782145171)) (node (lf 91882494649641645491191824) (lf 1187847) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 114912455614661) (lf 140202699612367)) (node (node (lf 14832378013) (lf 3178761) (lf 14832378013) (lf 14832378013)) (node (lf 35737953443865) (lf 16107044881) (lf 35737953443865) (lf 35737953443865)) (lf 14027448519) (lf 1892455)) (node (node (lf 88255274378863047984037892) (lf 3506491) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356211743) (lf 105565599039546) (lf 35738356211743) (lf 35738356211743)) (lf 122610110881943) (lf 8855486620552901755048)))) (node (node (node (node (lf 1089541) (lf 62129722662957) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 3424585) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551866543) (lf 131954281152576) (lf 140200551866543) (lf 140200551866543)) (lf 66526963769429)) (node (node (lf 1450129) (lf 141303419363565) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 3506559) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 15101305051)) (node (node (lf 119309428007063) (lf 140203706269886) (lf 119309428007063) (lf 119309428007063)) (node (lf 837769598262853778) (lf 14362402902) (lf 837769598262853778) (lf 837769598262853778)) (lf 1486230763086635074) (lf 106389051217826615441096736)) (node (node (lf 14966579351) (lf 3424537) (lf 14966579351) (lf 14966579351)) (node (lf 33539064422427) (lf 136349643374616) (lf 33539064422427) (lf 33539064422427)) (lf 132505178579145) (lf 1071983720075411622))) (node (node (node (lf 1368199) (lf 15906676941) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 3391835) (lf 26940786663433) (lf 26940786663433)) (node (lf 35737953509409) (lf 125358553464916) (lf 35737953509409) (lf 35737953509409)) (lf 119311441666201)) (node (node (lf 29139004497941) (lf 1859763) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 12214255621) (lf 3288719403) (lf 3288719403)) (lf 56630687899719) (lf 53332690034775)) (node (node (lf 50031738740763) (lf 141304358969585) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091751) (lf 17046757502) (lf 105015777091751) (lf 105015777091751)) (lf 6241755211) (lf 9445746397716005126304)) (node (node (lf 106113677910169) (lf 3227943) (lf 106113677910169) (lf 106113677910169)) (node (lf 855787295844221098) (lf 139649252048936) (lf 855787295844221098) (lf 855787295844221098)) (lf 8043744303020015894674) (lf 66527500738601))) (node (node (node (lf 630789) (lf 132507192090799) (lf 630789) (lf 630789)) (node (lf 128105521160357) (lf 3359079) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115557171377) (lf 126458467762266) (lf 106115557171377) (lf 106115557171377)) (lf 1794139)) (node (node (lf 47830836371475) (lf 141303956054201) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040452263) (lf 15301640197) (lf 16040452263) (lf 16040452263)) (lf 127008023109831) (lf 123710025195735)) (node (node (lf 981886983818403986) (lf 3195139) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35737953558569) (lf 14362001425) (lf 35737953558569) (lf 35737953558569)) (lf 15906611405) (lf 128108474425541)) (node (node (lf 15235063971) (lf 3424565) (lf 15235063971) (lf 15235063971)) (node (lf 12953559227) (lf 105565330604086) (lf 12953559227) (lf 12953559227)) (lf 972894631594852500) (lf 136905372803301))) (node (node (node (lf 1433745) (lf 9372026984762365821102) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 3252619) (lf 129204361732267) (lf 129204361732267)) (node (lf 14161584323) (lf 15705358438) (lf 14161584323) (lf 14161584323)) (lf 122610245066907)) (node (node (lf 7896026202252887867526) (lf 2089087) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106114751783081) (lf 10201653272) (lf 106114751783081) (lf 106114751783081)) (lf 119311039013063) (lf 9371954918371161194702)) (node (node (lf 8117414157133615939732) (lf 3244301) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288719513) (lf 17046683665) (lf 106115288719513) (lf 106115288719513)) (lf 14966972619) (lf 1612349146718330918)) (node (node (lf 125905692565667) (lf 3309887) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823216705591) (lf 119859250413626) (lf 69823216705591) (lf 69823216705591)) (lf 999917878962176150) (lf 131407546245323))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131407411962059) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1026915284316102788) (lf 3473729) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 106115691405487) (lf 131953878499386) (lf 106115691405487) (lf 106115691405487)) (lf 53332287348821)) (node (node (lf 1433759) (lf 62129856946257) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 3473785) (lf 129204361715875) (lf 129204361715875)) (node (lf 14161633475) (lf 16644915320) (lf 14161633475) (lf 14161633475)) (lf 990912328639266970)) (node (node (lf 48932092846103) (lf 14093889002892771967038) (lf 48932092846103) (lf 48932092846103)) (node (lf 132504104607913) (lf 12214255623) (lf 132504104607913) (lf 132504104607913)) (lf 119311039013061) (lf 9371950412022486253726)) (node (node (lf 2080595991) (lf 3211535) (lf 2080595991) (lf 2080595991)) (node (lf 106115288604825) (lf 102264782405656) (lf 106115288604825) (lf 106115288604825)) (lf 8781650092566125297862) (lf 128108608643271))) (node (node (node (lf 1122437) (lf 132507057873069) (lf 1122437) (lf 1122437)) (node (lf 100617059377319) (lf 3342667) (lf 100617059377319) (lf 100617059377319)) (node (lf 9371810785588751548590) (lf 119860189937736) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 53332287234073)) (node (node (lf 10403094675) (lf 141303419347177) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 1106053) (lf 11611234469) (lf 11611234469)) (lf 125908377247941) (lf 14832853197)) (node (node (lf 101715631349897) (lf 70927023743073) (lf 101715631349897) (lf 101715631349897)) (node (lf 1499191) (lf 15301640199) (lf 1499191) (lf 1499191)) (lf 129206375243971) (lf 141302345490653)) (node (node (lf 35736342749209) (lf 3195163) (lf 35736342749209) (lf 35736342749209)) (node (lf 1414164371814563866) (lf 105564391079976) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 8855446076609906933904) (lf 57731273498665))) (node (node (node (lf 79791760533807327459983364) (lf 62129856897103) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826474012186542088) (lf 3178845) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 96718788228421268288176160) (lf 139652204838996) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 136903762026697)) (node (node (lf 702645114753925252) (lf 991285) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4228243495) (lf 12885991488) (lf 4228243495) (lf 4228243495)) (lf 98531217785703672605851654) (lf 69825498701911)) (node (node (lf 102815008792731) (lf 17249018081) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642742935) (lf 426001) (lf 105015642742935) (lf 105015642742935)) (lf 7315497029) (lf 15369789635)) (node (node (lf 123708011454617) (lf 3424553) (lf 123708011454617) (lf 123708011454617)) (node (lf 1548349) (lf 14227767348) (lf 1548349) (lf 1548349)) (lf 119311307530389) (lf 66527500509225))) (node (node (node (lf 1417373) (lf 140203907735727) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 3309933) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7121298999747529801888) (lf 125359358771296) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1558297154291458122)) (node (node (lf 100615582834835) (lf 136904768684216) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737416622121) (lf 1917061) (lf 35737416622121) (lf 35737416622121)) (lf 8486466157489704943750) (lf 140202833862871)) (node (node (lf 6241394717) (lf 3350935) (lf 6241394717) (lf 6241394717)) (node (lf 66524279136281) (lf 15033573472) (lf 66524279136281) (lf 66524279136281)) (lf 7449747535) (lf 128108474179749)) (node (node (lf 15235113123) (lf 3424567) (lf 15235113123) (lf 15235113123)) (node (lf 864795044787617948) (lf 123157516910646) (lf 864795044787617948) (lf 864795044787617948)) (lf 12617996333166656798742) (lf 128108474212521)))) (node (node (node (node (lf 1204359) (lf 1071986469458690250) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 3178821) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691372703) (lf 116561118134336) (lf 106115691372703) (lf 106115691372703)) (lf 53332287348809)) (node (node (lf 1187857) (lf 62129454063665) (lf 1187857) (lf 1187857)) (node (lf 1053937981860438178) (lf 3219847) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 55530236715075) (lf 139654620758136) (lf 55530236715075) (lf 55530236715075)) (lf 53332555817037)) (node (node (lf 84628054252200188107194376) (lf 141304358887615) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8855301943827497287824) (lf 12885426183) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560262142083443769540) (lf 53332690018385)) (node (node (lf 10805829783) (lf 3326223) (lf 10805829783) (lf 10805829783)) (node (lf 864792845495894168) (lf 117657945423896) (lf 864792845495894168) (lf 864792845495894168)) (lf 53331750395977) (lf 128108608413863))) (node (node (node (lf 1105927) (lf 15906726093) (lf 1105927) (lf 1105927)) (node (lf 127005338427555) (lf 3359063) (lf 127005338427555) (lf 127005338427555)) (node (lf 9371806279240076607646) (lf 15705112648) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 119311441764553)) (node (node (lf 14161207443) (lf 9445818464107210014928) (lf 14161207443) (lf 14161207443)) (node (lf 12685025453) (lf 1187973) (lf 12685025453) (lf 12685025453)) (lf 8412670172895966150788) (lf 123709890928797)) (node (node (lf 7969822190145161576596) (lf 70926621089857) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1396149973103861798) (lf 1916935) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 129207314800843) (lf 123709890961617)) (node (node (lf 53328528777241) (lf 3178785) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399648939) (lf 119858042454056) (lf 103916399648939) (lf 103916399648939)) (lf 14295916739) (lf 66527500755017))) (node (node (node (lf 7379382255801213173892) (lf 69826438291535) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 3408225) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691421873) (lf 126458199326806) (lf 106115691421873) (lf 106115691421873)) (lf 123709622395033)) (node (node (lf 954848893111279748) (lf 2039929) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11879702695) (lf 14228168788) (lf 11879702695) (lf 11879702695)) (lf 127007083520195) (lf 52232909938767)) (node (node (lf 120409073885339) (lf 17248821441) (lf 120409073885339) (lf 120409073885339)) (node (lf 855785096552431766) (lf 12482723857) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738507) (lf 15504007331)) (node (node (lf 8265006124671624741008) (lf 3162411) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 33539064504365) (lf 15301640244) (lf 33539064504365) (lf 33539064504365)) (lf 121510599237829) (lf 128108608659625))) (node (node (node (lf 253969) (lf 140203773485263) (lf 253969) (lf 253969)) (node (lf 8560118009301034107016) (lf 3342703) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9445602264933327044768) (lf 136354475212896) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1558297154224209946)) (node (node (lf 118209782161559) (lf 17248788669) (lf 118209782161559) (lf 118209782161559)) (node (lf 62126769446957) (lf 16644087928) (lf 62126769446957) (lf 62126769446957)) (lf 99135754527523827993837576) (lf 122610245099727)) (node (node (lf 14832345243) (lf 3514795) (lf 14832345243) (lf 14832345243)) (node (lf 31339638497305) (lf 15436226662) (lf 31339638497305) (lf 31339638497305)) (lf 7449731143) (lf 1044961022799544484)) (node (node (lf 29140078370853) (lf 3359035) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738356244511) (lf 131953610063926) (lf 35738356244511) (lf 35738356244511)) (lf 1540282755446259734) (lf 136904835670185)))) (node (node (node (node (lf 1597587) (lf 1071985919098699946) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 3342663) (lf 56628540137507) (lf 56628540137507)) (node (lf 105015911309487) (lf 125357211287616) (lf 105015911309487) (lf 105015911309487)) (lf 48934106505241)) (node (node (lf 663569) (lf 111225898279995991730552880) (lf 663569) (lf 663569)) (node (lf 3020251173) (lf 3408255) (lf 3020251173) (lf 3020251173)) (lf 117111478853827) (lf 12839352759550854397980)) (node (node (lf 101715631349911) (lf 140754603065534) (lf 101715631349911) (lf 101715631349911)) (node (lf 12282388627) (lf 14227767303) (lf 12282388627) (lf 12282388627)) (lf 8560262142083443769480) (lf 70925010313297)) (node (node (lf 12819095707) (lf 3277079) (lf 12819095707) (lf 12819095707)) (node (lf 1116998273120665752) (lf 126454038577176) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 123709085573321) (lf 1071984270166999206))) (node (node (node (lf 581639) (lf 132507057823917) (lf 581639) (lf 581639)) (node (lf 8486285992611741450374) (lf 3490135) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738356162593) (lf 117661971955796) (lf 35738356162593) (lf 35738356162593)) (lf 136904298930391)) (node (node (lf 1220629) (lf 9445818464106941382832) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 11275378728) (lf 15906349229) (lf 15906349229)) (lf 56629748359235) (lf 14832803997)) (node (node (lf 1269787) (lf 17249067249) (lf 1269787) (lf 1269787)) (node (lf 1396149973036613654) (lf 16643981319) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 1053962173263995074) (lf 9445746397716005191888)) (node (node (lf 87046200935750735069642768) (lf 3309861) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015911276699) (lf 15704850472) (lf 105015911276699) (lf 105015911276699)) (lf 14430134419) (lf 62129454227529))) (node (node (node (lf 630801) (lf 132507192090855) (lf 630801) (lf 630801)) (node (lf 128104447402121) (lf 3514795) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197744825) (lf 139652339056726) (lf 141300197744825) (lf 141300197744825)) (lf 9150593986187843240088)) (node (node (lf 30238650343447) (lf 13872528070709319761976) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226795) (lf 14630821978) (lf 12819226795) (lf 12819226795)) (lf 118211393151171) (lf 69825364451359)) (node (node (lf 120409073868947) (lf 9482770504547611443392) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772813353) (lf 13422960712) (lf 31339772813353) (lf 31339772813353)) (lf 15906513101) (lf 1876069)) (node (node (lf 11208532131) (lf 3211569) (lf 11208532131) (lf 11208532131)) (node (lf 11658617006051033448476) (lf 16643981364) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 990910679573217476) (lf 136904835915977))) (node (node (node (lf 647215) (lf 9372026984762366017742) (lf 647215) (lf 647215)) (node (lf 1342097980676988962) (lf 3482023) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 5033746499) (lf 131956697071716) (lf 5033746499) (lf 5033746499)) (lf 121510733439179)) (node (node (lf 118209782210711) (lf 17181671612) (lf 118209782210711) (lf 118209782210711)) (node (lf 97318524526761) (lf 1105937) (lf 97318524526761) (lf 97318524526761)) (lf 119310502125765) (lf 140202699612319)) (node (node (lf 12684861589) (lf 3227913) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023593) (lf 16107315312) (lf 66524816023593) (lf 66524816023593)) (lf 14966989007) (lf 61029942616103)) (node (node (lf 88255274414894044026257412) (lf 3522875) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 69823350956087) (lf 109963645616186) (lf 69823350956087) (lf 69823350956087)) (lf 119311441649815) (lf 9150634525732254580904)))) (node (node (node (node (lf 73733) (lf 1639370194458083372) (lf 73733) (lf 73733)) (node (lf 88859811120685952352403462) (lf 3457353) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140200551866527) (lf 136352327729216) (lf 140200551866527) (lf 140200551866527)) (lf 53332287332377)) (node (node (lf 1712273) (lf 132507192107217) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 3539327) (lf 4094009381) (lf 4094009381)) (lf 125908377182403) (lf 123709890977949)) (node (node (lf 88520954912905) (lf 2105473) (lf 88520954912905) (lf 88520954912905)) (node (lf 33538661720085) (lf 14630469639) (lf 33538661720085) (lf 33538661720085)) (lf 113813212455107) (lf 106390194929471084095537184)) (node (node (lf 14966841503) (lf 3473689) (lf 14966841503) (lf 14966841503)) (node (lf 34638576050203) (lf 139648178307096) (lf 34638576050203) (lf 34638576050203)) (lf 132506252353737) (lf 1908841))) (node (node (node (lf 1630343) (lf 15906676909) (lf 1630343) (lf 1630343)) (node (lf 57727649128487) (lf 3440987) (lf 57727649128487) (lf 57727649128487)) (node (lf 70922862469153) (lf 126458065109076) (lf 70922862469153) (lf 70922862469153)) (lf 136903762043033)) (node (node (lf 46732801155093) (lf 1728691) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 12214902838) (lf 3288719399) (lf 3288719399)) (lf 47834057990211) (lf 53332690034767)) (node (node (lf 50031738707987) (lf 141304358969569) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015777091735) (lf 10200743953) (lf 105015777091735) (lf 105015777091735)) (lf 7315497035) (lf 9445746397715736690848)) (node (node (lf 123705863954585) (lf 3260711) (lf 123705863954585) (lf 123705863954585)) (node (lf 855787295844221082) (lf 12214255668) (lf 855787295844221082) (lf 855787295844221082)) (lf 1744981) (lf 57731139051561))) (node (node (node (lf 9887797121271134814212) (lf 140203907735783) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447385737) (lf 3424615) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115557171361) (lf 15705260122) (lf 106115557171361) (lf 106115557171361)) (lf 52233044189259)) (node (node (lf 47832446984211) (lf 136904835801273) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040583343) (lf 15301910628) (lf 16040583343) (lf 16040583343)) (lf 7896134315035445444742) (lf 123710025195727)) (node (node (lf 981886983952621714) (lf 3219847) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35737953558553) (lf 14362484822) (lf 35737953558553) (lf 35737953558553)) (lf 8707854109071898132676) (lf 130307497681093)) (node (node (lf 11476983971) (lf 3473717) (lf 11476983971) (lf 11476983971)) (node (lf 12685107373) (lf 109963377180726) (lf 12685107373) (lf 12685107373)) (lf 990909030104334484) (lf 132506789388489))) (node (node (node (lf 1695889) (lf 9372026984762097385646) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 3375481) (lf 102815948431523) (lf 102815948431523)) (node (lf 15235326147) (lf 131956831289446) (lf 15235326147) (lf 15235326147)) (lf 122610245001371)) (node (node (lf 7896026205551422750854) (lf 69826438225983) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030849705) (lf 11274616839) (lf 132503030849705) (lf 132503030849705)) (lf 128107132035271) (lf 8265145767599913156766)) (node (node (lf 1302559) (lf 3260685) (lf 1302559) (lf 1302559)) (node (lf 136902151184567) (lf 17046839422) (lf 136902151184567) (lf 136902151184567)) (lf 16040714443) (lf 1612345848116068390)) (node (node (lf 125905692598437) (lf 3350935) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216705583) (lf 123157785346106) (lf 69823216705583) (lf 69823216705583)) (lf 972895731106496662) (lf 131407546245291))))))
set_option maxRecDepth 524288 in
private def p2175752 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ecc5628ae9159206cc31d843f15b1356e104843915da1e7c068821315c2346456487bf0f8a2b745748d558e861e5c42b8ae49a93238469dc631139f2ae421dc8cd159910e63d889cf15c10bd611f823b0412040c0d1818701a2016455480230042007c0008aa105ea036c55e839f15da2ae421c824b138627144b989691526276c6998ac102820c4c6ab89a7069a0d442b0895f06fe0fa420d8987158a2bc403c82c9064a10ec4814d3395722aac0118021064a0f1c1e488cb158a2b741bf8d591292238c04584710fba23d441f830a8873082455e8d49057e01645548001154234ec03c898712be269c0a084391aaa34ca69dc5611aae34ec5604d578626355c1a84d5995562a8c1bf834f081e10340464d5795562a8c20c8417011935564b989ef0741352e49d88f285eb08fc081818701a20164011801f00022a8456882f5157a038c4c9899512be25844d3898902820e7c5768ab91aa6276c4b489c51a96092a6a9c02300420c9446683c9159a2b146a8c6311a9f25246a6c37f11c9352e1048aa915420afc03c8d3b887234cc4b98d3b1a930fa421b834f06fe2b1221cc2e303460f1c21c8ac506fe25242384d3b85c6068c4f78a9307420f1c21c8ac506fe34ec2384d47959a35165648d4389aa348a6a0c4a50a3134fe2778a139a6e272a17acad1047e08240828103030e03441968213041e2b8417a839f15da34645648ad115c201645548025003e00140008aa11a8201e44c3898912be25844d38a13028213242778a1912e627bc1d08439158a2ae446688cb129234fa6a0c0230042274c50c8a1b12e625a454989db1a3610e45628d3b157223344658d3f959a2b743188d3d8f96238269dc91f1282254c5788ae91096240a69cc4ef1a6f25bc510439f918e2ae213ac82911e908fe162823f073e09d43cf87ad0f661ec45748ac915da2ae44668acd1a3f191c4a288e0873b191c4704275830e09d41ce81030046008400f824b1a3e2712696c83311e534a626185e50ae21dea1cfc23f030e0b1413a839d073e016c0018aa11a5234b2698cac503662b62697ca33150a2a62694cae10412041408180d10046008406d8ad105ea1e7c4e78aed1a322b243df87c515ba2ba43a187971086217c5788711152625cc69847119206242c48f871111c218dc56c49cf8f3e1ef43e38add15921d0c4d4c4d50f310bd65688ae115520094011801f000a2a8412589cb12de288417a8ac913a613bc03c84c9131229f450942f589aa34646918d2915d908fe0c382c504ea0e74082810300b60164554800300022a844d48143047e273c5688d2f1a6625cc51786cf00f20bd44c34d35959212f427746cf8d9e130c2f24d3380460084698c9d91a3534be162805b00062a84696c21f05ea26ea695c5e509661e643a18d2191962b724e7c2c500b6000c0008aa10bc6038c4c982f592be274413b423f80b2061c00082c504ea26a40a1823f073e0824082810301a22aa4012801f000a2a8406d821315a22b846908aed139e01e44c2898912b6258417a8a1311ae1324543896d143e13bc56484d51a4634a64628acc9a4716ac31785fe939f036c568821315c208fc1628209020a040c068805b00062b9413b874b139e256c17a88d714fe2a1c4b9896d1526287c4e98ac909aa348c3ce890510d22bc2691c6bb0d7e180431a8ad89a432b445708275073a2aa401280230042007c0028aa11a322b2469180791312258450984c91a4213ba693c02500421aec3868d131a4b17045664d23804600844e98d219436347e4b489db1a370c9455c49d3804a007c68d49a9858a016c00189a912c6274c13b4d1d83660bc456c8ae913ab18dc3e8843f92a2238217ac9d5135e016c02c8aa9087e06e449682f49a3713bc2b284f29a3313543eb863b0f3222ec2ff427580b601640018001028209d44d48a6b13a5345e54a8a5c9a2b24fc32888e499f7153c67d4d138b5618c42fe4d118ede1db42ad883700d9343e3b7876d0ab612a2683c5831a0d343643a85830119342e14588169a1308943ec87989a0f0b7c0464d05927a2452681c2ab00d934061218cff94ba33f654a89c299f715444794cf9917e0ec43414cf784f60f0267ac41f083a0232679c749118133c64328937122933be07080df196933b64f48ceb94ee2982674c41f0df62472673c3bf033e1a0a672c1570d05338e06d833099c3084c1974cdf8e96230266ec7710ed61f941004cdb8d4e01b266cc3e11981335e18c831b003533564088817056e15440364cd3926a2462668c87110de0232667c987199b017c4bdc95f12f525664ac800699971d4429888149993001c02f8959151a25e2663ca7f198b2a544f14cc394ba1dea660c831105e01b265fc52f0dea1a0265ec8bd194d32ee1fe8902997313542fd44cb899632de295848a996b085c10c8cb3800e01e44ae8a8f130d32c64c38078995f2a5453f4cad88fe11ec4074cab8b6a16dc00d4ca981de17fa653c22b0f3132964628c3a99472f443d48bd499430db45ee4c9f86ee2e8a64ecc9d189618946124c9d8c2218546144c9b99322f741b68bbe99330d6c1b08bc2992f325c63c8c810f42322a64bcc9718e61ea463b4c978f461ed463f4c95992a325c61b86111875325e30e860b189532566228c550c0e31ba649c8c3118a30f2648c029014e05ac0ac807b00d9) (ReplayFast.packedGroup 6 0x1f2c27086b50936175a6becaab003a24ec6bac8f711ea1ad435b8d73907e01b2698c7d90712238a68ec91f12a624044258ae8942b2b440d180d115562a8c0d98ad9132e2bc46d284fe932f061c02c800115420fc41fb814101c6269c54789928e23217c48b41b98d6a23ca002cad100ee040c0c3805900022a841cf8aed000a2b840dc8ab50e220cbc55e80e31326257c4d38141132e2b141bf8ab9119623346d149af8e861f2c3ca49978046007c68e8241138a258e55c896913b6354a388c1b9156a008c00f89e313ce25cc4b589c31532090412382e31a3a1e7c562896315e21c44421888b15722ba44658953132322c44198adc92c706e455a8023003e090468e8ac5048e1e7c4a08d488eb718dc262c95511c106e63ec8d7115b206cc56283891ac900161cf8aed15a201dc0828103030e034402c800115421dd43ad8abd01c6364c4c88993132a265c578895b12be25844b189af134e262450a8141028606e455a84c515b206cc3608ac506fe001252dcd6313b11316011801f0c6e2ae46a989db12d2251c4e288e10f3e091a0dccad10eea364c578805915520e0c52d8ac503721b04002c005109e242c549897313b2354c55c400595520014550807910a2242c54c896b14be1df43c1879f098a238c3d58d9c94b70e0c0d98ad90c6e361447348878fca34823adc023003e0cbc4f1897313861d6c55a8d31048d1d6e19789e912da29844f1897314b628640128023003e35f43be8d73158a0e246ba87ef0fca1fac5648add15d213cc443875a9ae736146b94dad8c62239a6c9cd931b5936be31888e499fb33f45494dad83462a8c27f8ad903662b141bf894108220d2c1a7846f062a0b3c11b44ff8c6e24fc373873f0bfa18042da857511c213fc2704dab923e25444818da9908a2ba26d3ccab0dd217f26c9c38303462a8c6c98ad903662b144a08411069e11bc12988e29b4b18dc49f86e70e7e180439d857509aa155447087d10b45368e5668add1b4318c46cfc7cb11cd36764a98ae89a631e7c3d687b315d22b2431d88e112a2254c6984d9b8c6236662d585fe9b2f1e7c3d687b315d22b2449e8d958c7623826c9c637127e1b9c39f85fd0c0215d42da88e10fde13826c8c9231b1f1b044824d8d8d7617f26c5c5ab0c5a362637385fc9aef091c4e182fd92e6278c197421b8de6180a03bc0d100ee0bf406d8d77043526fe2d689be9aef2af455a820907d20d3c1c189bd873e2bb210dc0d1030e040c082807705fa036c6bb879f157a178c55a8209034604040118021073e2bb41c1834f069a2ae445e831311c62b0448f89bd064a086c4ec8ae112e61e5c5498843121e240c5784d77957a178c55a8209034604040118021073e2bb41c1834d069e2ae418983e9158226f419289db12d2286c6bb821b15c135de21c8025003e1f6465e84b3099e13bc56449bd955600741e383c9158a252447288e311ea23dc23887ef0aba0c0403686b30d6e195210dc0591552008c010800300022a8419289d912e627bc51783a1058a086c4dd89bd12be25844d3898902861b3c03c49bf8d321a0a17ec9bf15a201dc55a813701a20e7c576879f041204045558aa3003a35f45708d19009e2b2417e8add0f6e2ba46bb8ad903662b146c3c389060e09b26bbc637087d0bf60808aa31556007468c804f034635cc562838904da0bf46bb4d7d8f3e35cc562838911c6239c4a9863b15d21eac5644d278df6219c0464a2d87c601b24dfcad100ee2ad410481050206061c06880591552000c0008aa11afa2af407189911326265c4ad895f12c626bc4d389bf0282086c16382c51572231c57683831aa60d3c4ec89e112e625bc4f78a93145a0e841e48ac50372357c2088d270fd62bc45748927120935f65688077156a0824082813701a20cb41cf8aed1afa36163f28d7a9b072b346c0c6311aff25244724d7d834604045558aa3003a35cc56283891aea2b8468c804f04da0bf46bb8d7b95ba232c55c4d7991922b326bbcaab15461d0c47388e30f32116426e85f3034202326bac025003e239c47186370c7625044a98ad915922bc45748595108a13cc3888d63143135ce0d98ad91ae318dc6b7c94711c135b624f85d69ad712946b4c6ad0bad359e53f8d63952a2a4a6b0ca83150a29ca6aac6f10c050bd625d877a847f230c56e40778412040c0c380d1047608fc17a879f00ee036c55e8d5515da358c2b082091572068c09b8aab00b22aa40118021003a00045508d611582050418989a7069a0d444af837f07d2106c4c38ac515e201e40d982c915b2359c549897313b20c941e389471a0723dc1e188f50d6615746814d679216240c35d86d1123e24a456a8ae90d3a166439e4d619572068c69989d912e627bc6af8ac503660f246b08ad89acb25244714d639572068c6ac8d57158a2b040d983c91a662b644ec897313de35861d08ab907e22bc449f88e11ab7190c21d4d558f3e08243e187b10f7a2ba45708d5515b910e6551801d062e0c5400d421f9552000c5508079043e262453e89bc80ef0bd43cf823f0412040c0c380d100b22aa40008aa115a210e45768d5b157a038c4c98995132e2ae44af896112c6269c4c489bf0282354c4ec897313de01dc03c82c707420f245628d5f929235761bf88e280ef2af4104843915da1e7c0018aa100ee158410f8d590f5a)) (q (ReplayFast.packedGroup 6 0x37c44828ad90d7618dc3ad86010f3e12cc2774ddd8c7637726edcddb047e2bb26edc6051b732394470838915722ad41098ae10f9634826d4c6051b5218142d58d8b0bfe2b6426a8dda85fb37b40028db905fa0d4c1b18367156a2bb46bcc8e311ca1f943188d7915b936e66f680d10c0a041c6bb8aed0c462b346ef8db915e1377e3028d7715da23446ef4df3907601b26efc5ab1bbd35de011801f11ca23841c4879f1aee2ad26f7ccc5138537b6002818701a2008400f891f1bde0cac6f6810f133225cc549894f15b237cc6f8c05915520004550890512061b2c36082c91b8137b627a8acd1b7e2b243028ded1b93348c26a8ae104262ad46e4838911cd37be0028def1be137ce49d8af09343295c4d04df185fa0d6455c4d39920a2b2469c8a9c85fb008400f810f05fa26626f7c0d1020e37bc57889411b722bb26f7c4f5159a16ac302891f1bbd13d6311861f09e937b65768629129e2b626efcddf0bf936fe313862b09eb2b644aa8aec80ef2af45688005030e04dc0688aab15460164554801d00022a8403b8dbf09ea0fa44cb83f307d62bc45608141134e257c4c380790ac2222c48b89190dce1bec56c808d0c4e187c16c8ac9159a0f1469184cd19ad378668b8a4c89eb2af45688de109e936a6566861f0c422b6456486e71bc513d6302835f15562a8c6d484f515e236e46d18aed159a187c31088e115b22b243eb86e709fe18040c88d071229371e47087e90fae37645748ae1108a240a6d4c35f09ea2bc46d18acd0c3e371a6d1cdb915da1814011801f1b16238456c879f0c4e2b243f487ef15d22ad4499824705e227246d1844889eb10c46d484f515d936a6302835f1bd22b343108ac91b5224a45748deb8fd223826d4cdd9120a240c35d860109aa238457087e91b5137a65518d130b56238435d85ff0b0237644828de7925224ac5748ad90fd21f4435684e108f2175a6f0cabd1bc22b426f2c4a50edd351e313861f1a8d378e26a86009bc30d7c11f8aed123e222c4a38af115b2187c5668d131bbf1aec4828dd9953225ac4f3832e9b9b12842eb4dcb93c62a545004dbf95a201dc55e800501a20cb46df8dcb1bb237345764d859a26238435d8db71b0936ce3028db29bbb37244704ddb8c4e2b226e6c6051b9a2bc46d9c8e11b922b2431386211b6537261048d191b91376621884f49baf25ac5414dcb95a204dc6e54dd5885a0b5c1e14dd3951a26926e5c91f157a0d7c2188aa3003a222c578823f15da251c56c86270c3e2b245668d231a26133435d819f120a10a42168a9319ae0b5c4b983c314020f1c2224dbf9b7e372c6e68af09ba32a0c6e7ca8514093736104860506be10c427a8aed11c236144b98a931b862ba4494890512061aec4228d1315c22b3468c86211591370e3e887eb1b862b826c2c9c31b0913d630281011556188c314862b159a2b6456485ab0d5a175c2ed85ab1a4617f427a86e90e8205c40e44dcb9b722bb43028aab1546245c48c88e10b0a1b9c37d8ad9011a189c43a8ac91b932b843f78dc384262ad26dfc137047e2bb44458af1123e0d7c551801d128e2b64313861f15922b346918d13099a1aec4828a9312e6280455c844507920f1c5608cd7077d08fe30286230c5218ac5668ad9159216ac35685d7094a08fa6dcc6230c5236ce5668d8b15b1222e49c893515b218a45764077957a0d7c0028021003e043c4cc897313c601dc1f4832f07d2061c4454571920a15c4481488b934225bc544899d12d628144cd8969145226644b98a93026e00940108db31b722bc44458aed1b7e18dc3188ad9159a24ac2e084450d160f1c47b4db9933625a4514802500420e7c5768dbf0c6e18c456c8acd0b821a2c3468ad50b661bc43414077934225bc544899d12d628144cc89731526278c0c38dc300ee36e45788d9387ee0cba03bc91f1b262bc41fb890308920b0c03b4dc3830e0cb46e14dc795b2371637389189b8726844b78a89133a25ac502899912e62a4c02c8aa900022a846d98db915e2222c5768dbf0c6e2b644958449120a240c15f85710d82370603c8143130e2a3c4d34dbf933e25b44e488e11b0b26446c28ab493231e7c011801f0426092c57082f10fa22ba2445c9250892240c46b82e310861e7c44588c313222ba26dccaab1546285648b89190df628526d9c91f08920afc03b8af11b2724d44de4077923e0164554800115422414481857100f2261c4af89a702861b0456c894712962bb4574888b11ad0016081810500ee001406d8d93158a2af46dc8ad9073e2bb41bf80250046007c4a488e311ca1e7c55c88cd11962b3456e86470fca1f745648ab515d216541238a1309e5094e1298db29b7b14c43434dbb9ace24126dccac5157a0e7c576837f12aa2ae46ad88e49b6f25cc54989049b6b0e0c6d9c241156936c6189834a9b4b091c55a4da392da281a6cecceb0efd340e555801d1a05364e0d98ad903462aac1cf8aed1572232c4668add159a251c32186ad11c21cec3a087e30fba15dc2d18d83907a23ca6bac4a700d933464b689c8942b3344572400595a20344002839f15da28545628d9315e235d456083fd157a0dfc55c88cd1b0535d6555801d1572232c4668add159a25241ee8d749b272aac551801d12822ae446588cd15ba2b346be8d130c6216ac1f283e30df223842ff806d0fc6) (ReplayFast.packedGroup 6 0x1b5456c8d5315e228541f4818907f20fc40718ac1132a0c4c4b08351131201e42b089d915562a8c00e82330462269a6a9cda913b128563028a1512522ba447087d113b1285630288e507062ad44ec860511c2008c00f879f0fa22ba417884491aa6092a4e3ca85138d276636a8ad90c0a0404551801d1af62b243108acd0b56344c2ff86e509c2005c23c85dd0bae1abc06346d58c0a189c1eacd7b159109de1228abd15a2041c082800301a2000455083d50312038c4ca8961131209dc1f48ab9123e18145548aa107f20fc403c8ac10ac20c4c6ab834b04120e0c55a895f12e62a4c15e86d51201269e6d3808c8dab213c4258ae115d2351c4a88ad8857b1aec36a82bd0bf9257e0118021003e270c4ec824108660c921eac2771572269c55a83d515c2351c4c943d59572247c1ea895f15b1269e3028383110e239a122cad115562a8c4d3824507d20fdc50a8af0848b041c082860501a236145788db31b52368c5708acd0c3e188456c8ac911c21b9c3f487ef0c022ba455a84b304893616083860501a223846c2892915d2370c3f48daa9b0b041c30280d11b8237746c28d969b8318146e38dab9bd2365e56486211599269e568800301a2269c1fb8276848b008c00f8d9705e2091467f877e934f269c13b4d539b9e271a4d3c91f1572257c4c9c94715b1257e30286270c3e2b2456685ab1a261aec4828a9712d228f44658add094a175c34586a30cd62b521eac91f1b5625445498ae912e60bc4500844887371b2c48442bd8b662b52001c00313790166252876a800b20e46f94003800a000c51580db157a034402c83e915720af4562837f05860d3c56089490736238c445836f13262ad44b98a5d134d0af61f4813706d6222c1e3839b15820c4c1df40598006036c55e80051456061c068805906a6257c57883d5057a2b142088993069e25cc55c8a5d06de238c4d38ab487ab01644a083d492bf03440c380050006036c55e8a2b00b20d4c4af82bd158a264c4b98a5d15720dbc55a88e31a621e7c3f787eb15c22b2457484bd1a6b21143bd49a78f3e082411587ef15c22b2425e877e93270d4c50c8ab906de2ad4471879f004a007c69887ef1a6a2b824afc95f130f2524562495f857a0162129c8450f421df203bc4bd0bc901660118021003e043c4cc899d133e25cc4b5896d152628144e48d531572222c1e3805915e201dc562837f082211a41a782e30412094c4714059803e0084087899f12da27244cc8973152626744b58a051aa62ae44c98ac506fe016447188e5119a232c5668add0c861f7456c892715d10b0e2028db080b301645548023003e000455089050586240c36c86d11086050c4d3895f130e01e41648851109a09045708ae915ca2ad43e8874b1a0708ac3cb4077826e0f1c68180771581340e189841b077d264e00f8021021e26644b98a93133a25ac5028d53026e37044958ad913262b0455c83c91115264e1898d03078e264a6e0c2c30891354e48f8d53158a25544a08ad915e235e636389049aa7247c22482c31a4f24d457842c380b22aa40008aa1120a240c36c86d105863702515c6050c32184c30b8aed15b22b244a38d7a93f31be41cfc8731229000e1cf80029327222c55c423f89aa1e5203bc3c91571016e11f8ad0800701640c38001154201dc19380e31326257c4d3814115a20014576800307362ae402d888b06a60dbc1b58ab5158a25246bc49ef9202265e6b18a4c9117008c010801f021e0c94195899a80b7034403b8aed00060fa455c800100b2061c550832701c6264c4af89a702820e6c4ca896113122b445558aa31552008c010801f0c0a041c19289db12d2271402d88e507060dfc55a8ac507da265c03c8af10ac236a45708d9704960bc4574870b922e349c48c405b800201640c38aa100ee0c9c071899312be269c00180d115da050c32e8ad100b62b144cb827791162bc2001caed00b2061c0008aa100ee0c9c071899312be269c0a08ad1000a000c13b83530e1634ec47249d185b602324d2ca2b0e4a258e4b58a508e1709dc21cc94907ab2b1415ec36b157109de010801f021e258c4cd400395da01640c38001154201dc19380e31326257c4d381430cba05044e88ad1000a0344302810700060dfc472805b86fe25544a08dbf09ea2b245668d23099a344c2c084390e06103c1a5400395da2b4402d8003158a2ae46a983c913b2276c4b9896913de280c1d08441057a09da17ec7d111c101de5688005030e2af403b8ac505fa0ca4196870b137a2b1401280230042007c1ea810f133e25b44e48a1f1a921e7c6ef824715922ad427983890fd6239457486370b2a2b621eacac50046008455c8da5138a25a44ed83250736016c02c8001028226944ad89f907a936963028023003e37b4564862715b21d6c472879f071236926f6c8e11bbf008c00f879f0fde36926bdc8e10fc635ea385c94913790cae54889da85fb00140c380d10042007c6f682fd0656376c08789991336267c4b9896912da2a4c5148a1f0e162bc44de8025003e37745648d490f3e377c2778ad909661b9c31b86009bbf009400f879f1b861dde279859515d11c2e38589bc8e2f1b742fe470b84120094010801f1bba2b246ef8db90c6e18c456c8acd124e170457487170e16370c27984ed12161ddc25988430f362b826efc025003e))) (q (q (ReplayFast.packedGroup 6 0x2af45d487b918552af63e287b717652ad643188b6955700ec01f860316392aa661a87bf18f5277e4ef8c769453287c41e883f14512a865bb892716fd28be3a1876e9457287c41d8839145327640368a2187ca23da50fc8f311ea0f8c4ec4a1598ae18c462349df98621efc5dc49db93b630b43df8bb493b71e943d38ba893b31aa466d49d3882224624e7c4d30f2927363198d98939305d42ae8df2937b088c1a649a594ee287a4cdc8190ed52656118834c932712942f0499184120cba4c3c3fd1af125ae159806c84831d2c3ca421f95da087c4b5835300022ac412088e492df25cc51785e492d7087c576896b1572232c56e87e512922ad41b48ac492d70d4c0008ab111ce090632589ce843f2bb40008ab11572087c46688cb159a2b7432588e500022ac432580d1070a0e2c1c68abd158a2ad44b78ad111c21e7c3f187cb04822b2457089c3097a25aa4b7c5ab11c217fc3cf87cb048212cc57089c312d7084c38cc97314ba1dfa2e0c8591a090906011801f0f3e170210fcaed15720004558891f119a232c5668add0c96251449a894712922ba45788ad9158a087c56886c704821c6447349698ed623ac2eb47198fc61f943e58ac9156a2b8430784bd09da179438b89c284831b1c48f8023003e0e141c688db157a2ad44b383f705e22a4c54c897312d6270c5008a711466092c276824108921f14570820915921d0c6958797094a1c64421876b1032225210fcac500022ac432580d115562a8c00e8d13043e239c3f187e500a204cc09881710326073210fc0d11a261aec0008ab10046007c1c2838d157a2ad44b082f1152625cc4e1824b09da1f1410f49678d8e25861fb890492bf1b1c6bc88879a5e17923bbca8514651c5e54a8a2e8b83264412344ed8046007c3d6843b85e2092a21cc1a3026510d625e877a87ff1d144604001800226f210fcd4515c1016e03c8967131d0006000835308722ae41b78ab5110e238a012c5950e45000e52e8a951431000600f802100b6034400080db157a000c06c83ff043e10d4562837f0876043c55c80251ab62b62012c37f11c61e7c0d182c31582009400f88cd11962b3456e86470fba1f943e58ac915d22b842ca84bd09e6286450d897312d229744ed877f041234ca21dc025003e267c4b68a1f1572238c46688cb0f3e2b3456e86470c861f74564877715b110d621a81b315b2190c4e74435804a008400f810f1332266c4b98969147628a455c888b078e23dc34585c1159a190c3518ad915aa1af4335421f957a087c21a81b315b2068c55c80250046008400f88e511c235ec1c1879f15922ad421d824b138a272c4b4896f1452288427985890e821a2c3568d2488770bc457487dd1a41087e55e821f086b3534562421f803e0084087899f12da287c4e48abd004a008c47288e11af60e0c3cf8ac9156a274c277824704960b9c25e821e87ff264c55e83ff11ba10d44c3801f0042043c4cc8973152610ec1a58ab90626222c1e48ac08877247c1f48d791a4d0ffe1ff84358366261a219c8bd10210ffe00f8021021e267c4b689c9133a25ac528899912e62a4c48f8abd08662b144a0895306fe2bc457488e705861b1c56089050e46240468e83ff0b2a211410f8ddf159110ce00f8021021e267c4b689c9133a25ac528899912e62a4c48f8abd00462ae444583c91582251449a831315d22bc436389050e4624041f483f908661634422834b043e36d21eac5b30e2d00065688001087234ec1a988e481c726942e0400195a234ec0008ad100b603440718ac51a9a2ae455e83d5065a10ec0128023003e16ac6bd85ff11ca238456484b307121e7c55a8d3f048d0f566a68abd1b7235da071c0d100b62b4400089cf0046008400f85ab1a2617fc35d858107aa25b44cf89df021e06cc56c8d8b15e2038c21a8d1a87ab23843cf85ab0bfe12cc012801f143e13bc1ea40e3896623845518de701c50af623c84e081c723843cf8025003e35ec69c400181a213b400088dd130e0fa449a8af107e20fdc5608db1157900064c38d2709da06241f4891f15a203445518aa9003a000455083f107ee0fe45608abd01c60c4c1a5899506a22ae41c1896104122ad44c4895f00f225cc15e8a9309ea2b841188cab0bfe1e463c888c089eb213c48044ed930e247c568805b01a20094010801f09ea18dc318863b15b22b3456481b3021e266c4ce899f12d225ac4b68a2914a2287c2e0868d15aa25142d98ae90b2a1c8c27686bb0966180a27acd2715a2016c06884f5159a247c4c980250042007c0d9810f1332266c4b98969152628a42e0868d15aa16cc2fe89a78d76241227acad100b6034468986bb123e008400f8905152625cc4cc810f0366264a02dca2b00b509de0ab83c4820f20d4036405b820e016c576424592e22732083cad1020e181406880230042091456282771572353455e84f5065a36944e189c512e625a452e89db1a920c941e388cd11962b3456e85ab0f961f746be85ff15c22ba457884b30dab21143c144f58c0a034408382771bb635da13bc605123e25544a089531b7e13d456c8af115d22b245668d471a4613446898ae109661aec422890115262a644b9896b1386297c13b8abd1b921e046ef87ad11ce0e2455a427786fe356447382091bbd09165688107020a18140688aa900022a841228abd04ee) (ReplayFast.packedGroup 6 0x2dea73bc93710be245273acceb146939ce2708017003239c62428e6f863a2302736ce4b140d023e0478dc69cd71e8469a8e091209383e3078e0e9c03210c7004e699bae235a733c843101d39961f483489cc71f2c3cb4e618c56235a6a0c7e31a8137766ee88d6811f023c7214d41813e02646a0446f89661792047c08f08de2dca72fca9b1ca3225c725ca7714e938fe3d58d3f8c1e335e25e8a838b2a13aa237c063155e01fc03288290e8a203c299801908f63372047c46f064601f40318061155e2be403f8065011e38fc7158b7b1c96394469f887f0f961dac3b688e11506251c35c849f0b9214cc460881519ae0a3269fc06300c201fc49a88f511ca246422683e707560ea469f88149ca301f403f887d10f624d469e4e4b80fa01fc47588291a7a21ea71fc07d00fe1d143a1887a950701fc032801903b214cc40a408f908611bc5b18323013e026c03080650d1620cc5b9885910ae1d145bf8b6f131e2dec5418b670d72023c3128b5715eb1f7c02c4a8392961cfa4c7c833013e02744a287dd1171023e3608af5013a0264047892312022a6454b8a93150a2a4454a8a5f150628f4526871b0e3e38fc46b83530efa1dec333866b0412159423b853b0302147451389ff131e01e41088b450fc209b271fc79f0f5e1dac2528b569c7316ac2fd4a3387e2240a237ca3316f611bc3218dc89c4320a45b94e1d908a12f470dc887120137f606d835f1b9e0fdc6fb8330995f005400c85bc946728cc2374aa18f9e1daa4c4c98900f129563e4876a946723143568b5a88df2d8c03080650d72392c23745c3952632bc46b446f96ce170c30283230d162d047158b7b0c8e18c45ab8b5f0d7a38e45198a55128a181404f809d16de12f42f28a3714ae2a742378dfd116911be4a28b7f013e027404d807d00fe210c44089011216208c49583e911722d4c46f846e94ab388442b8b7294672dfc35e807d00c62abc57c8b771542165438d8a51149e29545428a9114ae28cc51e8a9d1b9e17943338901169a12f428d884316e62dbc3a58e1d1182205c66b8e1a9c7318c45af864716ae181449a8915108638e45bb8e3f1ca22dbc72ec4bd1cb7179451a8a6194ee29843bd4e3f8c622d7c3238b570c0a1e7c3d587c511c62dbc5a28d3107062d4c5a689331c7d39664198d989caf1f1c46b4e058e8a381272ac9970e3d394e1fe89051c160cc2728c86916e5393e52887249c9b06cc498871f12c7258c46b49d39276274a725c64b1c85392652b8a549c8f16ac65c4e45802e055c6d14e439c562dea720c8bf0a62332c1dd86889c7f192c3218b4116ce38f60d98dcf0e3e38ee38b8a4c9c7321645b943238646372403f807b0d461ab437f4e37952638d654a8a709c6321fc4074323864638c2719c385026538c66e4807f00f61a8c35687029c5b24b42ca86250e3538a609b866a92db25b440c8a751b090c8e7148b770dce37245b385ab0d761a2c7158b7b126a18c447288e10646371e5b589e391962d224b9c3e91c5a224a191c79f06a624d43e587e30fca2dbc5ab8b450b2a2d246e38b5306fe0e2c5a68b410426189c02189e312e626644e18a19048e13c419184b3021603442ff4dc78b2a0d4c49a893305e2371c5388a7512e625b4529871b0c4e2d041c28b4d0426278a6e3c9351132225c40c88431b8e2dca4f1c9e314ba0cbc3be8e2f87d238b642189169c57231c5a44e29926e370a713c0ef139938966f988c09c4720241e24e21813e02744a287d1116d387e42189009c3b01f403180190ea2205c46083130519386e18a828c9c3313543eb863b0a2d385e31d88e69c2b187c0d9871e9c27084c3be4e118c36383e2ca871a9c1b24a41fb8dd912c1382e54c89e7950a279a704ca991c0f2a1452f4e059052203a701c3fd121538064228b6f16e637fe3a5880e9bfb208c5b94dfb81de04ca6fcc063155e076c1004df7946e295c4f54df58e8a2dca6f9c015002e1d526e1cdc316e5258e4b18a829be307cc1924ded85e209226f4c8c916d5379e25985109bbf23345ad4ddd8e2e29fa6e4cdc916b5376e059815a9b9f036c2f44dc9919a2d226e3c07f00fa018c48b891511ea23cc6e383ab051a07940f38d3f101d371e03f80651026204433984890a65370e04f809d10b2208c45a4dc185e2224a6dfc8430ef536e61c18d249b6b16ec0ac49679256259a6d9c6a30d0136c61c1834c9b5708c43ce4da984621e626d3c69d11ed36960d980249b4714d43444d8f87e2363a6ccc93711e9282e49b88f292e325c45054d978d8e24026c5c5951121361649985951131123e24784b509dd360e06d8d7d87d60cc26bdc68b091a177a6bbc2130efd331e66383309ab7278c54a89989ab324d447940bd835a02f4084495d951e25726abc1b1199f333c03c4d53853e0a642254d49800613aa661ca951985351e0d583f5089135160d9872294db0f24222497984121df24adc97900bd25664ad895890a701e4429898d149629b269fc8c1090e2ba433b88f29a7724a41f889069a7311ec2a684ae9a6716b434141b9929a34ac5168839037134ae47b88f50d6e0012693c0ad01f13496115826c945b0f945164d1d8aae154c3b54d1b845e1e5a655ccab19b71ac46c14cab9ae623cc47a86b314592ba667d853295ab245448c84151a0d2b462ac84a89593156425749df93be)) (q (ReplayFast.packedGroup 6 0xf411b44af805a12ba255c02d095512c601684b0840b00ac10242038056080a100c02b04013b8e04d8ee29e0300a47804ea38a9a3a8a69cc02d1a713cce3f288e69e6318646e74f2f854a0c32796c3131da13bf60d9836b08893b8629786808e631cc477049c989ba1e72398c7311dfa34c24bdc82318811cc64bd8731060e3bf45ad8acf07ba27242384f038a5e203a549c5850aee22da4ebc8b10af222e2398cefd13ae102c6238b5b159e310c5498921124e311461d83890e612a4e61f8c431dc23bf41c48a931e06308a549cefd07123b7c61e89d716b62b3c5498c3b0e630f7478488e511ee370c39882b108e12a4e79787a10816311c4228595112229c454a8a931e593cbe40c8f089e5b102c62383e912053cae297874b10d6203a794c74b0f393c9e1ac8ce29e4b11e43cc4f23932e1c8a790c82918813c7e02581349e3b08242598798950b0e2476f49dd950a277278dc16908d53c66415880f0a9a1daa78bc199077d272647a89c911ed2096412882700d93c5666088f49e270a0c1de4985930a01e2788c2ab051d125627884f308ea1252787c2cb05920cba786c6cd1209275e4eb8ee09303017c525898094ef1b442f24a7594ea29dc5294f0b81b60d641998df70bd9275e1c48949159e2d6c1ee88f511ee11a423582b10aba05d4036497b87123b824aec95d000d0bce179805f12f6275a219c43307793c261ee88f49e0f1fbc782c65311d13c0e3f788e29e03029c0b580cc9dff07641024efd92923b8277dc4b30a2d3be60f081df07793bde14783bc9deb12cc3ca4ef38096194c0994ef18d161c7a777c0db17193bb66978dce9dd7194c4734ee985160ef273dc31b1cf53b9e378891c9dcb16cc4604ee3831a05a40e54ee19dae311276fc7e511c538d67578bc694bb224471a8a5c9dbb1fbc70b4a5f953221143d08a5e9db71fbc4734ed98a5a122a76bc8c7178d3b56251876a9da70f141de816d19a9389603c898512e920de4148810820f20dc08340b381663892768c22b0691297e5428a5f0ef93b3e3dc8dc09d9b32ec4818ecb87e22f72764c23106a13b1e034806710813b162d686a311ee34cc761c681056e05b467d806c9d831d0c26987988853066c0cf8d12884f10a404384269b531d3c6d44ebf81b6185c2f54ebd94c2240a75dca5f150a2a644814ddb862623041de83c30832376a75ac4df0aea160c4594e738d6e1ad40364dc38d621acc036425b84ba096c28c4d0f88c2114c1a44cf580d201ac1f34ced833e10aa553cd0f005a1dba385c5570b41113e2278b050e1522a61ae883987d60cba385ceb51b8624f4385893d1b863a6c75a844f154e219c16889150dce20e445488b510462f4a555c1fb0ed92a9e75a8dc3011a1bec2e0844f17a513fe1098ced0ef5113e75d8eb5127a3a6c6e185e3089e1bc42d98919122a2aac67a8867011a108c0cd8e72889f24f474d88cb089e00440098aa716521f7441988e311c223cc6cc86310c6e05ec56884ff07be1ae475985550402096445c444f9d6a370c49e870b089e232c75a8dc319ea13fc6cc883318e93aee75a8dc3127a217c73b82fd0fa2245c37d85f30f36274601e89d0889f3ad46e1893d104621646cc8917089e0eac67a881300262ba275cc8671d6f107448b4eb58df233c2758c2ff10ce22da74dc63b1bd513fe227886710ca21646e1893d0bc63a6c27f86f10b661a9c48c8aab011a065c0cd86890c06120429a44ff9d3605ec49e8dc3089e2194433885910be3ac40358b31011a1bec48c8191033613fc68986b89d633a6c0bd844f10ce219442c8dc307ce3ac437d8b3101193ace3ee87729d6324f46e1886510ce2464226841511ca238c04686310fba2c644648b289d37370c22788cf141620cc74d4d9b88462462227cdc3127a245448b86e70df21bec2278d9b11c62384318863f0c763ac41c1842505a220e645888b710721682758c38f084202344668b189b3724f46e18917122a1be437d844f0dce1f743f488a91d621084046803b007e2ca44648d9b16313ac621282d1116a23c474e8ead1d5f23344658c3c9d5b16ac31885da915322a42d0855511e5113e20983e307ca113c0468aa7000a01b447985551169370e49e8dc29d57108c37d89189d532ce40464ea78336180a739ce730c05121e3418685090e14d2752c16d0d0d261654689849d4711ec29a4ea198c6191c6134e9d805205dc0024e9b926e217c4218a0b11ee226c41c8e9d119a232c63c8adf18e63a6c61e88e111c60014516864b0c8e190c302835307c205b460b8b951856319c60084bd1d42179472d8a370f66295c5d989eb0706360c5f44ea18d761af46998c5a9d3b2f5c5e788c91d3a2f1c505889b11ee217c42188e10c0a191c3218abb17a22f3c5e28bcd000a12f43d2816d1cb61aec35e8d3317953a7650588f7178e2f242d58e9d000a3a7e014802d0bbd3a762d581770bb618c45eb4e9b989a31e449b8a0b113623843188e99979e233461e4e9788360d4274ace750bc933b6676832e9d2724d448a4e91927a2382747c2f1113135063238d409d1b0c4c460499d950a2672530ca6115353a2e04786a31b913a264a088e49d0f254c17e4a1d950a2872723c62f1c8d27b650689ec9d0b005c0558da29d0720341e24e818162056273fc869122939f61c384669cf702ac1df4e799186) (ReplayFast.packedGroup 6 0x1ae27e0c2351f7f00640eb8aa69f7b17947ddce3b1c1d3ee67dc8c3b0c1230a27dcc6070c1e308a7dbcd2f12013ed66bc8efd1f6725c454f4fb186ba0cba7d7c7dd0ed93eb61fe8ce09f570bc41b484429f530e2c4744fa787fa0cc27d2ca9712013e8e2c184de9f430dfc60e4acb985e2b2c5ab8f8a9f3f16bc24f848a9f3b1d0c3b54f9b917a0d2a577caef16f63e2c6434f998fa2238a7cbc64b1f2b0e144724f93827e33227c0c64b1f013e462ca84f09f1f1f5c4704f8d812e024c3914f8b9ef61adc35a8cc11f1328b447a4f8798ce313435e8c5a96c72d8c009800f002228927c2c2f1157d3e0e4348bd29f030e2c4724f7f8306028c0b181409efb0e144714f7b91e623dc1f28cc09ef320644794f77836a25944d944c7806e15a42638a17800e285a7bacbcb0d7a2f227b9cf7306ee0db45d04f73974e0dc45e143659ee60d941b88bbe9ee72e841ad8ba29edf3dbc7b88c590da2312a7b8c6c10d8e31227b7cc7118ae1af46324f6d84fa204a7b5c6f90df6004a7b4c5770b02145a7b3cf53090a17fa7b2cba70f723072769c28b1da53d8e2c9858d199d3d860cc815a9ebf041c03684a70ee13d7616c82dd03d13d6e117879c9eb30a2c41288109eaf022c2be8f55902e2b3c1464f53807e00ec2ff4f518aee169a7a7c1b30e413d365cd8e8f17013d2e2c084e69e8b3b2c7a24f4987e20ff45ee4ecb920a3d047654f47833205627a2cbf512c22f6a7a1c0870e052cf6006874515fa2cf27a0c3fd12093cfe2ca804309e135de5de8c831aee2fca79ec6fd0b0a1c0c043819d10fe1e2c2ff4f3b8b0a21fc380c0870e091bf638080890df93ce604280810e093cde45088a7101d3cd62d7875111813cbe0ce80fa9dff37dc1994d359a6a3bfc312862b17253bfe6148629171534d66378b9d0c4e30ca592c4a10a212c765928b1c99571d343ca405181320142648cc9117460d7c5c04c9186ea0d745c2415f818a176c0be85b102bd2cf62d68745093e14c42ef880f159e1a1c4158c9096732e4406d8be4964b2c94625861917252cd600c81e50a66205a598c7510ea6006a596c5dd02f2175a57ec3230d422bf2594c0f506952c963088629171d2c86548861115592c766378c550c262e7258ccbcd179218445eb4b15863a00ec01e834e962301a40ac4b0d807e00f43ce4ac383b22b0a584cb83070a2efa582c7a117692c065f4838517292bf633986a5159e01b257cc5ad0a6214a433984ab0bad2bde3238af38fae239a575c3eb06ba110a571cbdf062a0c5c5354adb8a62122a56bc64715a71f8c4734acf901e0aac40b4ac783660dd42254ac3854e080255fc3eb06ba084c1978abb9b96110a023c35d0426092402386131b9d2ade3908a7511312ace4a78caa955f1e8469a401b95d6006a556cad316012a965678afc95472b1c57c4a95957e2bda548cadb15452a3e5778a94951b2bcc5484a7d95ce2a3a535cacb1519295e55d8a7c94972acc5354a4395c6295a51ecadf149528ee55b8a42946f2b0c51e4a2595ae28ea4ffcaaf146d00e65568a24804f009c01c402f954a00ba00ec01d13fd02760158efe811b0b3404e4051804e0142026c0270099013e013804e808f0244023404581220112024c0910091011e0188046808b00c4022404980620122009c01301190046008808c801f003c046401b966a006a580cb1d00352bf658c801a95f32c4400d4af79612006a551cb2500352a5659c801a95232cf400d4a8f9662006a546cb15003529f6582801a94d72bf400d4a57965a006a525cb290035290e580801a947b2c3400d4a3b9642006a51bcaf90035289657b801a8107020c00d40818102006a01fc03f003500f601e801a807300e400d402f805e006a4ffcaa300350216042801a807700ec00d405f93fe017a003c9ff000d01e6525807892ff29ac4bf496594d625924bbca7d12ed28365478a2493732a344dc49f7952228f24f8ca9113e126b654a8a3a831728340c549ab941a27da4d1ca0d1345263652b8a429317295c51b418b935a062a4c1c9ab031501e64c6807892ff262c03c405f9306017a4bec97d00bd25964bf805e800f25940034d0b8ea6342a677c03319dd32d601a8cb4994b32946374eb5807e3ad2059c0b101653a162dd8e849c8b16ec7224ad5807e2b52515c94d14553c663a28f18817b0dac05e4f07871a3c1a760c7cd1d813b2618a8ec89de70e347794d0d807e34320dac093036906de04981b683ef008c0fb41f5804607d210ec0350439132601b84c8898f00dc2634d098e9e3422023c01f008d011600f80448093007c0244f098fc6385a77fc2a71dfd349e4a48f08813b0274797470b813e1c2a15ec03f05792b460168ad0959300b456445a98076349a2d3c09f0b4d139e01f84e689bf00fc26f44e3807e138a272c03f09c9138601f84e0895b00b42564051807201422d2c09f0b51168604f85a08b47027c2d240c7813e168a014c029018d032e01480ca819300a406440cd80520332185c09d06150c2604e8308861f02741874311813a0c420e4c09b0391073e04d81ce809b00e402641d181360742027c039009d072e04d81ca9a0f00fc68340f9807603e207dc03b01f503f601d80fc846b00f411a40ff807603fa254c02d0951033e01480ce861b027418642078056081a0e6c09b039908e601e8238846f)))) (q (q (q (ReplayFast.packedGroup 6 0x13c28a6c21301b612f43d980431d7e28d451c8cd1134627b4124810d086e0cd28a5c4830aea139a8a4c4c1098632ca8a3c8cd188d25ae47a88f30eda05ec4b5514587be0f84739806d2287156c47951419d3e1a8c47b88f307be0f842ad806ca27f232c4668c7b094a311a89ec14f0d0d44ee2cf8516a27311e42735137877e0aa41e2513585e21f0c44b51338b5a43dc34c90630d062be434351018d5a23cc47b82b7220201b42ab87370e82117c898c193039144060b98177220144be20d83bca25b2d9c008800f15213fee3a58ffaa2571be4439891ca253065407c51278e9a1d3c53e512586620b1c199512384560e0c135504592a641126bac5db0bba05ec6ba51218fce447e02585149eab22f47aa511d8942430a88dc6ad0e6d446600880130075445e252903b0bc222fc0918113069544562ff85810579444e315861718a944462c182bca21f190c6a6510d894e2952885c097012213cc5aa51098da23132883c0a50051386e42584b91c3544164aa8f80a20725546a65101928e1ab42f087410e7615dc2a988e10a12031a86dc3f121b543fe15b83e6a1fb3ab42ee86ab21f713e487cc479095543de2d686990bb543d6240857b09bd43ce35988f6a1e31cec3a08577018d43861b490e0a1df381c21a50138c9a404a873cf7b0d66439a876c5890e7d43960188035164e07cc12350e3812e025444b4d73907a35ca80ed01d03e62da2016d0e300571d14414802b005a1dc204fd0e50136027c1918740a1d71ab4874c5ab0bb5439e7bd8f1507c6370a872c09b013e1cfa871c27507ca2aca82dc74320b543861f890db21bf3ecc48250dd86e20da460f50db87923f5286cc6410d3216b481d50d78fa2239a264c6270991419618a9064a1ab0dd40d98448841b08343be50898e9620a43e690891021434e23d90d18a9a12aa867d0630bbd43361f89050a19741645e9504f8f9a413a4bec97712f943264b88a58a18f42b427545478b26151c448501b83d6406a25ac4b50bc9431625290c38b5618bc2eb50c18e861fe285fc6330bb542f62d686a30bb525fe2d686a3207506de4bf81b6a177194c56950b98a9a1a1a85bc76d0ee21f8c2544a618b5616b47b744f5909e12ec53084f4a16b12942ee50b38f3e239a858c7770bdd3d8e04b8f62a15f17b4856c717143142ae098813302e20732854c7d7047d2bce3298af29c6703bc31f8e32a14f0c5c18a8aa2997318ec65c50a581a210e24d6c9ad1499428e1f88fab87923eaa850c8430f2e1d2c60d509f88de1e6284ec3f1120906a60d48ccea13715d42d150998b2a401284bcf470d0d4256323903aa1273ab48318d32a12315ec29a5069a0d21a02847c8210ed542363b8908b95862052844cac30ed9421e2dd9085862e2302841c7c90e8620cc3b650738d2241ca840d0790ed541fe1f8907d87923bf283dc5810e05059e30785951c1e059c39150799052321a83bc31520eb1d4c4605073827619aa838c9f70cdd41be02184eea0db066405a506ba0c61a1a834c1990d0d26ce0da897f92fe26ca2a1c7230a861c7a833c2330f3941961168348a0c705ac0538028a0c305ac2ef505f874641764f88a028993010c27884c909e53e4601b80311f222c4a82dc7cd047d416641488f8a0af20a43b8423d847a1e0282ac04509e1162e2c584b909e11ef63cf87bd0f621f1c5e78bd1209e2f12829c54b0b4141460d9844496932d2400780130022295a827c74300b141362d585dca097004451d504980222a3a823c9f1074541163ee8d5ca087162c39150418c62192c5c740018042007c000810aa07f22f43cb503d894a1dca81dc4a50bad33260f68cc8a07316cc31f8fe29d871a8c47988f70b5a3b0c752503797aa21145e8503591ee23d441f89d8a0671f4c11f50318d8e17a2817c7450ed940b63a189af09b62a9a6eccdd9120540ae0ef828c9b1b279454b8331120a03446c65029a022330450f50278ca6404a812cc2107d62fca811c63f1f29408631e84d50bfd407e11884dd2011407604880950495406e2468770a03318ec7c75017908a306280ace2116d5404e3f188e0a0231aa45104ff987163fe2807c6531f1d403631d8518a0171d4c1408810a013004c007803ca00f1d144168770a00b010c2794fff8e861f243b64ec59036164c4484ec387ca28b467d855b0d0e3ffc2ef4ea591ee23cc76186829d3f1a8c47b88f3056e16b474f8ec51d4a20a441e806d02da05dc34385df200715f4751500193560e8a752c6a311ee23cc15b85ad1d3e3b14752817700da33ec3438fff814e3d1a752c2b70b5a1a8c74f85db0bbe191c2ad84ab00da11ec7524ffd856608027fdc8570f2926ae4d58a9e9ff318fc4724ff798d221146364ff5905232227f9c84519753f6e3498fda9fe3305c3e58c189fdf1654313871a9fdb1aec0688d12899311d42644feb8c6223827f4cb6d1656333a7f3c1b302193f962d586331fc703bc2fe4fe1842208346594fdf8c66175a7eec68f1fb7163c38d4fd98ede1dac15a82009faf20cc4574fd585e2110a7e9c1930e053f46077834a9f9f0bc45634fcb90523f2c73988f29f433f3c2ca8fa117dd3f3e606837f17bd3f366428595185d3f2e41f874511ea0acc15487711022205424f857f15d13f26724871a9f8f12340f58a2e9f8b1d1441488f311ea1dac2ac8fc382f6) (ReplayFast.packedGroup 6 0x29407f524d8e2e01da925c82b093a203c2c1848aa4931fac923c38311c549164908900a1a332b48685243953e25c42214ae7869a2b9c1a540c982f22b4400b80c8a4830fac575905d074148fe145881494df016c537523d86320c6c54a523b829e05f291cc98d153948de30b8e5ca46716ac91952358e921dc2919c6310bad48c62dd85b9152948be2ae817b00d948b691486b31b860014915c3df11e948a647b88f307c200123eac7d5244f08a43cb5225927627e49108b4d0df6488e20a8918a44324ec90fc8750826245a90ec9411a612d365a68011001e004c54a521b9c8e350c0ce80f8a433149c40a52178f2e1e542678231007d45662d691591a65292e5a080110026003c525521586aa0cba349c5930d2647aa909c1b10d2a1c7a908c8bf06920d340cd80faa29714648a58514a41f314c5fd8c4b182224cc7d54abf97422f445df8bd517862f045e682f112662afa906c50b15a1482e13488df04c945061778cce801300248a051458012451288cc009223135ce0048d72905b00244164f1580123c527c5c0091f1525ae004896a9aeb00246ba510180124402752c0091d4940d60049034a05300248144a1f8012287a80fc009203d402600490089d8700247614f5f80123d7a7bdc0091ef53f2e0048fca9eb300247ac4ed380123b4a041c00901053ce60048f3895fb002457e40818012020201dc00900752c560048b14810b0024042403d801200f27a9c0091ea500fe004803e961b00245864f6780123d9a739c0091ce5041e00481069b8700246e1482580122092695c0091a5500160048004837300240dc4a29801228a2559c009156528b60048a2c9457002451549d980122762688c0091a2133760048cdc80db00240364cd580123352660c009198133660048cd8864722fc34383230d1148160bd816f0781480e2ef91ed82ee00a28c4c55b095533e68b091ed19f145d636889009f13154429a4cf9a32e33e43568a910d6a462400d89ff1f122a8c8ff893322ea2ab28ffc009117e480a8bac00919f21adc04086ad13fe1ad47c481cd15462a4404291890b461a8c512868b003600ec01f80270d7a47fc53585d10c8e145c3f78a3b05e204b452581b30c260dd438f8a5912e2112c86a83c722ea23d449a8a8c9f1300244a48f88a3ff002467c86a3144a1ab454886bd0d16462400d88bd007a00fc4ff860f0b2a383c5288a530eee392c03b8a430f321e743cf87d91086225c51d82f114fa2a8c4a48f8a99f300248c4801b117e22f401d803f11e623e448f91ff154633e45129197126a251c5469205152247cc8ba86030d82241c5568a99153a1ddc724920d14d6183c90585e4a41b22fc84a9161a2c228f2905c009123e22f401e803b007e009c25e859514861c8c3cc81a30366236446d8133149548262a68532a3070aa48c15207855e0c3267cc8f319f2251c8cb4cf98012020447c8cf911e647fc8c49205126a465a902c009117e020404289570e0a480e3188f52a3ff0024229846107ba2c528c4d18923fe23ca67cc8bf0d0633e4900c16d02b145d61fb9174a31300244ff91891a5647fe4a29196a313002404286b50d4614cc4ff8e73117a0aa48c451fd8d5a47ee4a588f28ba305e435c85d50ba214428fcc2a7051947ce00491f2839705d40e551f7918a2a928fac74b10d21e728f9c843108a2c3452151f19c9636128f7c6c70c0e37f2873c00921cd47b64148a7ca3d71b1c38d51e9927223ca873c94f21cd042606d8108a3cf1fa48f2c64d11c1478e3268f8ea3c31fac474510f92aa443a8b9c74b10da45ca8efc869122d477649b8916a3b7065407d51d9913e1cf256fc7d51a0507c635e85e480571384301400d81b21b4c2f4400b85da07c4121400980120034005802b22c22b7a8ebc0f706a1475615d8236a3a71b442f451d1836604228e7c643127e23928e6c6d11209472e49b8918a3931af42f451238fb2448a8e3c681238b161440751c385a20c328e0c91d11422462573c2db046d0b1e16382bf088500ae0158ae6a0af1d1482b51bf81a2082419a51bd928a0bf28ddc9e71532259a8dcc2f1236f165444b42998532110a826c633209946d614483c492fb25f402251b385be10b28d8c289083a0f128d7c28f078533261aa83f501c20cc20f7c1ef199146b66e884448db31b6425c85e494db0d541f58a6ca3571f6447351a9934228228d3c8e511c21f941c751a58216356c19951a38426468625e8f0aa33f08d43ce44018802035c198519d8d46466e2d685dea3331b04482866b07d204dc1df49fb92ca27ea8cbd179151d46561048efea32727b41995191871634528c7c0e10bd146366628332a31712f475f5189902a29f21cdc84b0735461e35e8e0e82cb11240b28442a30b24e448a5183875e0a328c0c93b11e9386e36c8e1aa2ff1b8448c517d8d7a45428bdc94f11ed45e64638a56a2ef23145475175952a0fc41898a36a2e70a244085171833e06641e0516f8dd633c28b6cd37141145ae31f9169871a23928b3c2f1048545961788aea831f04d4098818f0399458e03b8e3b1c2145864658a56a137145484d8518a2bf1f5c26f515d832e1a228adc8bf039a06348a98682a2b315f43435157919a295a8aad0c90889454e0c981cca2a324cc70750e98c5a43a2416c82d105601b28a7c5eb1ceb39d43bf40038006)) (q (ReplayFast.packedGroup 6 0x6548fc52dd82e2072296bc19f25ad4b6e3e48796a5b31f343cb52d7832e1a0a96ac4d10bf50d9e1b38bbea5a7265c6bc49b98d1a2f1a4dac9b913694b46211842116914b3e5e28615179116462c8849109d54b36432891484c30184130804ca5970e3478f52c98ae6414a19bc3fd066d03960728080a58f031c39b52c587e22f0a961c1ab1ec54afe31b85faa57b0acc1de528790e22f4a93ac53109bd49a62a78534a4cb181c35e871a9afb0d546be525991963002925c35506d22e8a91fc6890d0205bc0ac51f9815605628edc0611232402448a4a838f6e124c30d8a82a3a31e943d08c30a23301840079118a3070b5c40b514d987e45264668bd0a26b15cc2a585a2a25f068c7795129844e0d22893c0bf06d6474288bc1cd039e05c40258130a21b108483f50eb8df243364378914a0ff21c448b502d8c0e1e8425e84930b2a431c03b502b85be21ea80ac5150a2e154c25750098336341a7f4c2dd01353f8607b85fc8137018404d4fdb8c2e3f6a28fc7510a3d3a2e1af92749c871f2c7454b298c52390a444c317165121e6030816b00d921de43b808b10f1221644288889fb70d748a64f9f806e45227b3c0351fc13d6e3d792648a3f147c9254f578c92445a77dc92b219926ce04989b29d17416c8164b35917a2cd2726cae11fd1390e1bc8e4c8737249c1cd4835906a4432715c92f22693806495907e9bf3186c7ed458b8c1e162a263c477098d377e2c28f569b8f22ec7b347d590c61f526acc74f1eb535063a9923e96ff18b48754b7b862644ba5bbc7471f3d2dce16a902a96df15ec9434b6b8ebe49625b3c1e523052d7e0ec91f896b702ac8944b578e96449a5a0c0610022003c0098a4293ff21a45f649e380c2004400780131545273e4e7898e93a302ac8ed498f80c2003c0098011161911f603089d081370044804407f84021dc203ecefb0bc901ee1c290ba80c301fc03e807b1692278c5b5806116ae38ac5bd8d411bbd02661ee88f6811f12942ef406587fa0cba030c9e316d601844c78e4280c711f42d584a880c3278c5b5809900ca127c6ac92bd1bf213a40478dc700c6018493488f911e6255c5a087cb0eda026c46081db07ce0c6c4ff409b8b56026a5a0c0651ab22dfc0478b6716ee165404c848d16de1eac4228b410b562d7c5a9c60f16b52d065bb8d5916fe2dbc42287ab00fe13a404c82bd011e37e44f18b6b257a019493488f312ae23e424f8b670b2a12345a08b5b16be18c45a98eac96b712f42758cc314312d4e6e3806300c217fc46080a5202a0f9a5a0c9e316d6026424f8df9011e2d9c6e3806300c2181431385db168203044ff83e706470c64460406596e601ec03e807f011e2d9c04c8b770b2a37e45a989331ab22dfc5ad861b257a019427484a908f638047458b6308fa00646e38063102a0a3446083bb06453a2e360868d13de1c6a6acd2bd1c5635645bd4d578356355a6acce8b1ab137e695e8e431d1637264a488f29b7f265c8f54d618b8a23025a2c5ab11811d966b088d6847b010c1ba824a8137371c03f85b10b5e137c4ff81d70f31026604c89e316d6371c95e876a813338ac5bd8dc916be278c5b58dc7257e1e7c4f18b6b0fca1f2c5b784bd1b8e1d9456180991a2e2dcc6df88108133023c5b3860f13c62dac3e58b6f097a1e7c3ee8b770fca2d1403f807d00f637e43b28e8b2542018c1008015158616546e3809b0132018450c84f100862d0411e8a63131617942f586bd01a22d8c46085ad019a04ac46f812c847b023c5b3860f097a165450c84f114e2371c5b98811108608f444b52c19586204295ed2bd16e54afe5b98771257b278c4148b6aa5770c4c20d8348a573183c03b52b7802a00a26e4ce8b1c562dec9198dc8a56b1b2c4259244a567133428852b19d5a029468952af87ee485214dc29f0536090a956c1e104694aae0f088c0a553127c7ec49fb92823e021ebc9fb07ad4a9e32485daa54b0a2c4084d558b663552951c223069129be4f5833290ab29bc42a52a1923e23ca94fc84b112d4a762f085db0b5e12aa6f7c3331bde091a94dc01700514a6670489088eb31efc021837503660bc42ca872314a2294c4e38a1d1c96092c80287591b094a5e14e82a3089515262a485450e49410e3659042a52b081c0f452938d822402948c5b31d1940c63039030a51f20744ad528d86ba1e9c109877d14ca27b46c9528b84de09b40eb8204a51324ac3608960a50f120427052858b6e2302941c82311e536de0d98db725032934391527f8da201da93ec87f102145061759140a4f71f2c471496f897a25bc50c5279885a077c1e252778b72230236dc0d90db617a2672c5bb19c910ee3e2804306ea10ea4cdc48d1335405618c89fe811f023c4a38e429cf314c43404e21851a205a653c7cf194d25ce4b98442813f0bc4225408f811e405404f8e789bd323345a4409f813e190c5ad808f1c4237a2047c08f11e549d61fb8ce2811f1a74047443d887a3612939c48509c149c624284e6a4df0a74221526d927223da444c819111223e41e38442a4d7082413452698d46023a933c1570785499630a8e5c9beb194c32380ce9b8f37d46e3526383663952930c47f095d497e0ab8686a4bb11fc255525b91962d2292cc47f2311495e77c8234a4ab02bc05688c0a4a7231c5a452518e2e1b62927c1350266) (ReplayFast.packedGroup 6 0x10842118012a79b17745968028a79703bc7f2838127933dac113834ea78b1cac9e253c78fb6133c65e53c187024f029e2c7270bad4f0e3759184a66321cc99853c1884603ac1a753bf89b600fa974c0f725d14ef60098a7ca777475c1a892e525d24e1c9d8803aa3af108c8eb53b9872e0d32653c743194d4ede3e78798a76b1d3c3ce886110c600429d9ce490e454ec626d879ca75f1d0437280c6a75b10141df53ab85a222d29d4c00f00262a329d3c585033e0b7c008429985320bb412553a590da21ac88c53a3984224bc64653a1916e22bc15883089dc71bec07b8423010e3b243c98ee30c0616dc040539f8a624bfa9cec86914f94e6e26d84dd001e00fa9ccc013001e00445565397a65e263c3c388bb0c054e5649889e2a72724b400d53918466407c301538f879a3d8a459c6290f8622cc86f538d84da09ac156830ca71721bc48e538980da129c2eb53878e9e1d3401d53858fb61e6a9c1c57509bd4e0632293070bb54dfe119842106914ba6439887522313b8e7b585b50c0522ce6e888d685ff106c48e42978dc64ba20fac85d05fe22ca0e9c1d3058a0a5c0fa472193de1c82236c1e103b609a2185c55d12920c2c236846902ea0e2c03682ab07820ef4771818d06361a740ad430b8aba0ac4036816f240a0efc16683190616208c147446b871211a4235830102ea01b29bec415122d4dee115834c915b22b445382b8a6f33ab491981770ab601b24dac9b50d054dde2d68d33136b1a040a7852900d907d610e89b503e94dd62dc85bb14853a6e4a98e9aa6e70e141c1804ca6e318c471c4f1387be3c4a936c6ad24d94dbe49c8dc4a6db1fbc323838311cd44c63a091310e6d4dae908822300794da66b9876302ee17829b3c6470fd23a429b2c2a905214d8e21092dea1bf24cc86f536183f61dba94cd2991201436e2d58c510b56436c1f88c11268631549afc9491f154d6e41587cb135e1e5c97581df102d4d661d0920f84e2204286dc5ab26b2304447e85ad2686315486d86432082312c7b78905153e25c47008bc8a1b7436c2d5935911fa16b41cc934318aa239c4728945128e3dbc4828a9f12e22f24907935f1759437e17890d4a1b716ac5e483530b564d6460888fd0b5a4d0c62a83c921b64d6c321904118963dbc86f8efaa1b70f241a988fd128a251c6298c4b1ede241454f897121b63bec5d6838d171d4d6e2d5934318aa23849ad87dd26b94d6e1a985ab26b2304447e85ad26863154629935b17c60e0c1c28bad2202436c7b790dea6b716ac9a18c5511c24d64608935b26bf1f949aec8cb18994d6e62983c9175a3e144658c4f1a7a31329acc5ab26864d3462a4fa38f2e3e8c3cc534d92924d329abc04d0a214d561438010a6a71ab48f45351855623d29a7c27103d14d367c58c50a697077c148808b1eba4d263ce87970f9a137a9a3c875122d4d1611882230ff14d0e2d583db918e2f221ecc3db07b201b29a0c7cd139d4cfe45d8771094e172499ec8f926770f8499cc3df00d94cde47b88f307c235ca41bc8bb106d4cd61ef8e72a4df24dc914522d929648b2429c8bb10e624742c0879c8547240c2b88852853f0a8c9374299853e0a62999c35d0416364a953c15b00da065c1ef827f077948be06092a680c30184917522d80c248b2914c0612451439e03090e680130184004514580c245126b9c0611ae520b6030882c9e2b018478a4f8b80c23e2a016c061005925ae030896a9aeb01846ba510180c24402752c0611d4940d603090349d3f018474f502980c240a250fc061143d407e030901e9d8701847614f5f80c23d7a7bdc0611ef53f2e0308fca9eb301847ac4ed380c23b4a008c0610021003e030800e802701840094f6b80c23daa083c061020d370e0308dc2904b01844124e9d80c23a72695c0611a5500160308004837301840dc4a2980c228a2559c06115652b560308ad4945b01845164a2b80c228aa4ecc06113b134360308d0c9a230184688404d80c20132027c061009d341e0308d0680db01840364cd580c23352660c061198133660308cd8a663134c3cd532f80c2026c0078013002200fc3cd4dfb870237ea996c82310254cae03086a50d4201b2994c6bd00ed4c9e1bc861911ad4c961598204a6470e047e8504980c2004c8244ea980c21bd437b8ea8a6431aec48c531f922e3fa41a84e7380c239ca98ecc8d07ee307298dc3f706613af642287ab1d794c6639d873f0aaa031a98bc5b701f14c5603087d70a26143c329804ca62701846608810a3b301841f083df075a01b44ec85290d09227644e91d8a0970184009904aa01301841a6879920121e5a988c57f0b661a246aa8681261f05bc8fc530d814a03e278bc19f1e2d4c2e45e879919564c2616e82349b1318dc6c4530780c21aac357806ca53338243be4253908a4a6412953058d421a1a981c92926030fdc48452ff902a203c16c828ca5fb203c409875325f70b5c14652f997ea249460452f780c2252481452f580c2129481d876b0ede2cb42ae82b500d94bce1c48d7ea5e3298c4c5860f0d8e01da977c2130f661dfa8f0c38912a64782836c8bd1176067483652ed8ed61dcc28c874900960802975c57b090214ca974c0610a5201b434f81490d054b9e3ec879693531f6c4d452e581ea0d42971c1fb1eb94b8618d831914ad4b7e43a891ca3f3))) (q (q (ReplayFast.packedGroup 6 0x255c36f9490a953511469c941b11e62444148894b284f52a42dc9426a95334e4256850b294e16cc2dd8f38a94f1a1c0ab94a59ea63ce28cfc7d9233d528e007801aa943186c625549f8b7229f2a4ed4451a720a44a3d9426994332845f88355183d328664c8ca0a8db303c1b08be0a88b34e4a338291288a51b42158dc928a1526e4918c6ca9333234638892d191d51b669c9467292e2c44a3654978dea525634094938b7216ec0424b118026003c58884aea923004ca47c00f14f911462288740a88b34e4148947b0d0e021ca2294510fae02cca25548d82da47e26ddc0a71b7551ee2dc85bb0105511625684b1002e2c42a03c5090aa612c284bc4f908f212b2148c291212e520c0089407288a425ca32d41927f5511614890972906004416b82df28f61d243b388111d464feca229464a91731fc5dc8c3117de2e6c8d18c52a91317cc26f5483833e065c699547ba80e021c84b85ad002a520c285947aa90f0bc460b5485919631d2a41c087212e006400a84ab00d205649fd547f9186231c5e7547b8bb636ec9fd5471991e51be4638bd8a80f1d4ca3950978522006484b94070e921d9ca08946f002205540cf86851d4614a414584a910221f343ef887ea8df0c6416d9469850a07a2a08c41d083e0042a03d411212f006400a940711761d742578d3900d2425c3405407852251a4284850b28de1d9c3e687e709461f8c3ef94711d4651cc008940728e60044a3d947f28ae109aa40c36511ad51fe207947d92ae23caa1bc905120650b44229436a8f751cc0089463082a23e41e39479957e231ca3bc8cd188951d64668bf8a8e70b7c16b8810a8e35194a38819f002211f416b81e9117e511434354718d0a0524008847d05ae07a445f8680a8df0a4400c84af1a72519c034801502b21a14a3786870b661c1447c88f3129e33d2a37c01502b251b6342946b922223caa34c019095a12a43a4876700d21534a32d46528cf067c0cb8684a8cb0054008847d02b20b5c34388bf03d1518e2118421002136ee0b58158993b32746198c550c1e31ba148c2911b76022400a944b22b1518628585daa8634aac3ce4291803250c43a4876705221484297945fa16e5142a2ecbb5180630647d58bd0a8b704c40998171019951664668bd6a8ab31a46018c1917a241f45cb5453919a2f52a26c5b30bf50a466dd808b011251342158dc91b7650c4044808b289a10bc21587670e92514ca2a8585101e0a442519457945a23e2148c315003212a49a28290a8ab022400a944b0d090a460f4806b0521514e0448dbb01165134515842aa8a3321ca27c8c5188151366dd8089002a5074a25c159288b05b447c54319b76022c0448d39002a0064257806902b25074215942591f2114c479541d8dea1a126ddd4311b75505663a88c3190d36eea1280191b761fa43ee84ac9b77509400c83e90f3e51143ef87e1095215346a09415283a1aec37786df192a28ac479891f288e36ec64394499ee6235aa23cc8f286b231462354158fbe1bd443294352829511669c8d411926321aa1ccc8f118631eaa12d431284950a6a148c4ca86f31a43638c4ea85b323462986c718d95096a169425063200641f4879f28721d243f187670f9612a4a1b854d0d761bbc6a088f911e60eac48f81e90412321463e8c89108a242454c8e070f0230bca21c4bd18a151067d990dea87f31fc25e8c30a87350b4a12831900320fa42578d39095a01ac2a98d4109f21f5c3f794390d76509c45d88f911e6081c1d5891f03d20824a1e8c8518ea094c63e543d98f650ee4658bd8a873350443b8586a86f50d43b38749284a0c6400c84a9282a15346a0868510ee0ee43c681e8a86b1d2418c8ee4a86731543638c6ea86350648ac542f8e9e2302a16d425283a1b7ca15c8f911e60f744ab54298d8e319aa13d4190d0d509637a941ca847508ca128b8d0c2630eaa12c6070c1a2e4aa11cc4b186e187c5c7542198ee507e4648c42a83b506c290933ca8371a14a0cc3ad11f1505e2d688c0a82b1d9c3a48319003212a42a685530d0a161c1dc84e328271e3c0f454119a723504a07ceaf17a55036643940b918e2f4aa04c3e100d9501e37181910e7150162838553095147ce9a1903a948747cc4228b571485500e4668aa4a803066c0ca83c481ff065405580fea1e704d479980509cf316e473c4ab3929e43cc55953ff91761d0c2ff85fd0b0249ca9d4c01127514ff62a985590e814fee2d691591d461a1a9fcc6a30b5a40d447988291ae605b40bb91590d0e3a8c2ef53f7916a22bc16682a50fc20c229fac6bd0c2217929f9c64127b94fc6434891ca76f1d0c11293b6a7df1d0c3ca879d0f9e08d29f6c7430f9e07ec55343778f820ddc17887649337392c4d28891133613aa4fec5fb0bfa1374076911892fb06c40d9897c880727f420152c3a58611223b2c92f0c4a1d946c253eb8f3a1e6c3a187faa7d31d0c3e787969f2704ec7c953e7925e0ddc7ea538589aa4e129f2c2db04694f8e3738e76a6831d0c9a053e180be29a440f53df862e0c5467c53dd8e861f3497a53db83320c4c1e28f1705520a3a9ddc6fb0df24f6c11993bb117a0c549df879ca77708cc1a893bb0bf235629edc317001e08cc97253d9919628f29ebc31501014f563e38e60a7a70f946b951dd90ce47729e8c47f0bad4b5631792d4a79f) (ReplayFast.packedGroup 6 0x530c4ec8e8d1a4e0f7c21694fb29de2302a61c5b929f2530aa79d46705260a442ac94fd2a0a54043ae87670f961f9485b85ad265653cca76550585221564a3382932a021d743b390b70b5a2304a81c31b063229f2a79c41d08160c3ca795501852253fe2ac86a3095d53f63ee87e9095553ee16b82d1057146be20b8313235d520e23f847b0b722054a398cad07721a240cf9482a9f3107437a8012a987530c34454f785062052649cc9329a153d62c38012a9e74144460522f833e48baa78c8c106360c647a954ef8632080aa4ec8bd0ea65272a76d4730506204440a852f10fd53a60cd9118a3ef27641ef9034a0a30ed41d482b885270a442ac90510eba1d9c149947329d247dca3354eb97b22f545e88bc529b22f228d0cbff17b62e946058bc117ee300c5fd8b8704261b1c30791a0a9d300641a18ddf033e004aa73c5ad29a5536e339880f0b0a21fa906c5cf2419519e148945f8d46534a9d5c91f1452538a8fbc6a3216d0d0e2dc83429dc300448fb90488687005c2989466852741443b3875d0522156424694db28be11e424c849f1dc20a4c1a1869d033e1c14045842b085f252451443438fca1f740cf86710d761a2c1f486ef0dba004c4ec8343085e181431f840d2756538ea7194e518da24a460a54e5924e24ac60e54e398e232344998c20a7571e7c4cb890515322a7450e8e492756308c61d8c43284f3fbc5c653aba8a623345d08bc5179a42645c14997988e11664668bd885273b84828945f0032536c0cf82910ece15644cb89d90d3a1c14045842b052628a451684590571265e770905128be127c24c94db033e0a4435d87670ab21a2c1f486ef0dba004ca1382d705a2276421782b9081a23bc9d589972932537ca70cc8b124e31baa6fc925124230724cbd4cf188a323c6198c8b18de24144cb8e108d3f1a7c03654dd833e1bbc23e801305be1e72770d05128be006400b94db052219c43ae8ee0885f109c2178a29145a116416b82b8a9b70a44a2f80170b7211eca3354d9897a3af2a6bc47d0f39517e14886a328bd535616f8914a8bf41443b3875d28be0a42a69d4cf29a3516462254cf918e53364628bc6a997115422b873ea8bf1564a2f54c9927628a2a60cc6f191624cc60f54bb988630ec4998c0e91670de445954838b0a004a828d0510522520c3399085033e1a8c2ac8ac924c200646ef8012a9070a443519482a93b02d404054839a722b2400b85b928cd4eae16f93aaa0a30a443519050a8d7004c008948ea8cf1144344522f8112065c7518688a0a30a442ac8d39212e2b2493084b1002e16e428584510d3a1a240cf905128a20d0c382808b0856353c21743438bfe23041a185a9084e42e64a48ff8a0a316e400c80171dc31bd49e78e6e88a305bc0cb81588523414422882910eba2a8e82c83df07c20eac036854d10290a4622882910b5a23e41ef83e1075a42e4036429188a241441488d3928ce497c5518ee1245e244c2c28013095a02148bb944b8fd21f5c43f522f901e204c45d83b90d0d3b8616f8cad01052a8e340868511760ee440a4451a0a211443ae94731546520c253922f28e634cc770944a95474144228875d28e60a44551819f1bbe004c58887e328d548be4799457245d51ae0cf94c09ba316cca4e4aa3a0a211443ae947305220fa43cf8e791622142c27c87e709461f8c3ef94611dc22a9401d8a3b151e006c3008aad0c1641644799457078e247c55194491ba24f9a770c5bb1dc2003aa30c197010216ec3414b11a8ca52ec2544451a0a20a44588948308a223e447990d108a648be488842aa1a316b4340868321a636eca3044518522414458894830b5a022c16f82d705a2421465690d10a52020c28584f90a1248bc2ed8dbb014a030c6998d2300da51ac38294c70fde080c15c8451128e44c2228c95508a1531ea3f94c598f2232c5eb4b119a72519c8428b1129261a046ef858524c201ac97e4b119a722c440098687095e22eca5dc06b25fd421616f8f6d25f941461489051210a23e41d683df07c24fec03684a3093a52eaa61c3b71181527e672949f297d5306009800f22ed52fe67294ad0d0152f6007857d24bd52eea32942594fa497e2dd925ea10b509484254b998fa211464254b78c0617ec31f8b5aa96b16942c354b390fa263aa32c54d08f612a2a0dcc03108a301a842d4b320a21d74148941b084e10ac045947b1d4623e4343816d210a0562558c3a3181100060008ab0a83741443ae829128ca16b4a0d891127f15196a359464a2ef45dc55254b381123a8ca3354b187920e8aa32c29128ca52c42dc85bb28f6020421254b18d061a040cb8ea3295f022c2125465a0a21d9c3ae82910846506c45f85b90b7600f4013803b295a0d343428dbb02b201a40b484a9216e142c3f3812d072d506e46086830d0202c4a565051a836519482854ad9d4611ec0425051a836520c2d683e90f3e23e49fd88f3078e36ec0b6891f08a642f40ac91f90c0a142c46c80b121a61a0435d89110e5610ac213808b05b61c14319834d06a632244828a99153e375c4b888d7183e31bc8288b9ca9572fcc1ad8bd8a9530d6c5f6549d8dde004c0078f52a92313e4a22c47909bd509e28485530b41506e1488d39288a506c47989112922251ca135491a88a34e4a4e8291295252441ee88f8a923506c479891128ce)) (q (ReplayFast.packedGroup 6 0x3b3454c8a9f13ce25c4ac983371afa56447f85593ab1e2fbaac8c2131afa2e9aac7cba31f562f72ac6c3db0fc61d9c3ae90b715a201a40358dc907ce23e2ac5ca991933287464c55899816320c6468bbd18423e145f9548b9862314c5ea8b9b0c2e522aac3cba11c262efaac2c5ad2a2a4fec7519583811236eaac0c11511c955fe5d08bc311522efaabacc1b17da31f47c28bb69c6355048e38e30aab71d744604ac987b624d474f88f311ea156456489d905661d7485b5553a4b22f02a96cc732a47232c5e854d9986231b46298bd50c1e522aa50c673123a54a4438880b061e0ae2a36cc1907d62faaa2fcc0111922fe29efcfb9184a528461b517f927e45fa1edd45f07b54d2e35194cea5a725c47d5524198de327462a92d323d52c46454955b13d122a610988a894373ecc51943db87b6321ca0583dba98e0f6caba875d0522286c3e487cf16222eec645924128ae129ca685241991e302447c83c711e6247c60f82f1248216b474093df17e149066049465269620545f8827124812c4650d94c70f9e1f241ed88f32aea1d74148879f1622255ca2b84a7299d2c4647c83c711e6247c4a78b110b5a51c474088c717aa2f045e18ba1177e0bc49efd165248228041388d631022210c7664e81a7be2302588cf2b28ca12a4588934b2aa6203c0348553002a1b8c421952d0c0a50d474088c528da235a740ca7f1516358c4b88ecd174a301c5fa8bdb07ee4f9a50dd4c707b623cc47c9575123e1d74a9187e11d0216b425391c7145a13844ab8a1b2afe30246198c81191e322c60f8c5507e25362abfc5ad11e623e45168957238e138450d891f28de55f44638bc307e253aaabec8c7178155ee84e90171201548e47988f92aea0f1c48f87670eba1e7c3fc8a2b11423cdc408946504e20aa42d68f5f02da05dc34190bd0d7655ec6048c8f183e0fc4a91909caaf7181435d944914fe358c463957997b255de5e0909d178555d625294d2aa0b0d2408a8350a22754148898619184955ce5fb83f1181955c604d9119069d55be2fe956d8b02138264ccc9918d5550e055803aaa3734dc53c5025a04a302a10dc5b30435544660183f11831539e1fb8bf4a86750cc6475491832a180aa3cc6e328f21a12a46c43518a951e60c6873ca88703142ed51c78a5e471a17cc2f905714d2e79594651622554c40a83151d92546c0ce8684a38b14bc8e25017a02e3072863d5111b75286e36e862d14353a06a3284a91622203c40a954100d20054aa1808910fd37760b68e80943716cc341948d0c010f6ea63875d052223e450594e707b64d2c50d816d1d02230264ccc7d185e3f34a2184ea94371a0c34386f51d450f6ea7394c711f20f1c479891f23d2282ca64875d052212343cf8cbf14361aec37b86f1121a5244460951f102254bc5b38083062e51e464e83db18fe30c46458c5300ee32646ee43db993a0f6c6198c6f190231542ca84bd19af431c95c43db993a32641ed4a1ba9ce32fca6388f9078e23cc48f91e9141653243ae8291091a1e7c34193f10d0204dc0b6854d23f201b4a9a82a9245e4c4c42188c127ae51e42708d5519ae32746048c3318de320462a8c8b183e2fc42ca84bd07d613ac50d89f11561335e64e8c9911ae2a1c67583db18fe30c421a8c5287b7235c1ed8a87134a231c66b556b98d210d46144cd7978a2f3466b8bd0aad3013c1c98264a8f312943f39478aacf313c6e78b96aa9b55346285565923a54a4342556398622e6c5f7943f1d7d0a7644b829d112155865c68bab1f9e303aaafcc19013e2ed26a4cd490f014d2e37b808701121d9c3ae8ea30d0222fc2d685b30b762474040887b0f9a1e3425481e900d64d2aaaec00f029a54d40364f1b82da3c6aaadcceb25dd55665ef807717d5555e45f822d06a1555645f8f5d28f53e367c68b64aaa75194588954100210e560968394aaa351d45e0554f983a0fac5f75547aa8e2f82a43d487176555366e78b98aa97263c6ac8b0c8433086406f8f9eaa93029401d554787d6303aaa2c92d18d5550e0ac93550b0a1a12aa0c80f05b220521b9c35b06e62e12a9fcc0119762fa2a9ed53b108a2fbc7a08c06aa77300c7a08beaaa7321c47b65511810e21fca8855138d0214bc2ed90d12a2654de043887eaa6b21c413e8810aa67054c04053d7862e4f5aa97d52f27e154c6805806caa5f1d2c79591df0dee24348fa881105aa263aa96c6850e7206340ac552b90ea08a43ce429385264feca8485daaa5315fc7515527917616b49418d391e6d54965fa83f717b5548e4d583a0aa4317fc0528f52aa3f1d4c9aa8810aa3b1d4c1408814aa2305240a9951100d9546e0ca815306a2077c0405519a51a2d32a8bc5ff118203d43a9803aaa2b1a04a848686aa271a0c8688879014e54468058080aa1f358ca86cc5118d6520c6bc550b87fa2f82a84c1991b75541e704890aaa0b2e3c30a8b8aa0cb1bbc37985ff111244648328f52aa03520c4824c99993232845df54fd920a2fb41fe8c04a9e7142c2848736a9df30041f88c16a987434c25585590d01520e60283f11835519e37b946aa45f003c0ac42938d0243440448ea285230a44149946729e616e423d847f290648bca7787671d1a530c4ec94fd1a4e10b2a7ec3df29f553be14886a3052653cca4185b9245e11fc23d94670522156425887ef0b72) (ReplayFast.packedGroup 6 0x245c8bf85592b8657143ae8767216e004c4388a1f2ba7573c64255d1919a2f32ae7cc6b1266306aae6c67105260b8c2ac95c32b8a1a74ae5ca1f29c557163ee87e9096156e61548814852719c4ae182930fc6571a149d5c305261bcc37786f10dba19c4ae282e30cea19cc35d85590d160a4425884a90eba1f2c3f2801307b601444ec86a9143e32948a995b91c66265cad58a9d1c9212b4a1388cd179a2f147f78b82a84f30eca138c22ab733224642959f15322a744f38e492b7231ac7088c4095930f641e04293ab8a19c417186bb0d160a44149917f13b21a8c50f893511ea245c1ef82a910862b2466594471ca2503aae4c8c918ed529e4668bd29ca31f8c9ef879f0fca3944a538c849ca3314c61b8c4b184a2eb46088e110b2a0bc47288a52a94f30bc6358c7d22c63102149d5c50ce20b8c2ac89d90d3a1a8c149870108fe529c25887d729b6503aae3ceaf178e23245e74a1f9292287aa53c2e30d46571433887cb0d761f8c3cf869d13b20a4c23f870129b632249ef848d294d0a4e171867505220a4cae0913706363ce2ae2c2e30ce21f742ac87e90d4612c2adccbf7175230b45ef88a91819526e16c82d50f39511e37a86f7268e004a9d5c9212935471651494c118d624c467bc92d183919c6ae1867128a132961ef8cf68ce319c423f801905c619cc35d868b052232b466591c52a82210cadc95bd00261bdc0c995c32b8a4bfc15482a52b8e324c64a879f093209d49d5895708ce0d4ca23890115322a746eb8e4911ae329438d8c8b0b2a30caae3cf3711e9571614189d8ab871a8c17151779c92383a338c2e30cea19c4148829329fe2764351955b2b820c6c8bb55c1863209fc1e242e385c6005c2dc847b08fe56fe47c868720d223041d89200ab7b1bbc3798012ab77161443e55b98dbe1b8c00942f987b20be403655b79532567aadad3a3191e537e6458929183d4e8ea6f93a2ab6756cc6478c1f125631baad9d5b3124a248c60a55b398e224c461055b1897a182472d533991f2126c99c55a9aa561fea17cc27b05f152a65f883f7183d5296a548bd2a12f09ec84b82b8a54315dc2c288b4a38f16e483491c72a82004a171d2a105c5465e5e689b59196319a256cbd5119a310a171c4ad052623e417183df2b510b8e47c89b5232e12b414982910f3e1aec801925f0d0e41a40a783b10766349c1ef88f3126a23644a2894711825294a1781e310ee56c4377801105c20b8c18887ef191231ac7e68c852972397e72f8900ab630f7c036879f280e128463e8c89185e314463594b92b174bc421a4eb9927a3ae2a53d4b92b1624024dac9b511f2465c2568293052256c41f083df11e601b449a88d9128e1534a53544b90fe512c3e590d2ab5b0eec40a47198e322862a12c859122d465e47c829105265094ad695b1095a465aad8cd410cfe56928cbd5b11d06497c8cb4e83917a19fc7414ee986323ba293ec31b075e020c93e55b1ab5e153499d55af8d0e0ecc40a55a586325692ad6c9b5284b5094a0a422184420b82ad5d4b91201509614984ad0eba0c8ca1255a98d021a0c2a6814f00d95556ad18902a84b12b414994bf20065092a97c1550789549e18d88c0936b12b414989b528d30f7c47c53758b0216143ce523184fe07a26a4c3192ac912b614985ad0b7612b469c8d491a8245826a4c4ad155b31d43c6c8cb17a512b62d6878d095a16ec2d988bf11760a4c148848d0f3e1f743f287e328ca51a46a0880f20ca2a9401e8a6b00764dd4556801b1476210c8bf860906a212f454892310b2a084c6a44fdb99062ef461a8c5717e630847ed8b9ea8d316b4a03cbd310a7233462044ad8f961f5c256478d8b5a56a43c6952728a11e3614988f911e61e342d695a91a7216ec45d8853101e2054832890d28d1425e12882e090a716b4a28478d8b5a56a4257806b212e34e4a0384ad0b760a4c3e987db040e23e4429942b0f1a35048cb478dab3616ec45d95652aaa1b7c3c648538b5a12bc03584ad0fb6081c84b8d390b760a4c148952f10a629f2ab2c083010a0204a595513a63a2fbaa09cc1907ee2faa3c6c78d117e22ec34285870766504a3c6c8bf11761e342c281e928d30ecc3424853917e22ecab295131df2214ca345513917e22eca8983c503d219f43c6891cab3b22fc45d959cab5316b42dd91770b5a0a4cad494651a825142ad4c2932b4f128c99e409f990a306c04f8bb6ab4b0a2c1e255a397da0fdc60d55a19ac6567e5f6896118355676008822128d155960aa86f72ac9566e0aa86e30d09544e1d982852aca5074a895469a8d20042aaad54b2aaa52caa89c6f7002141966a0808507b7203caa0887e85270a441ed8ac9066e53fc47988f9123e236446d8945128e25241e38cf521f612bc25585ad217a0a4c3f787d72a2a05dca89857d00da1aec8329589157e49647a4957b11962a7c63b8bb325a6305a832d0651e761c1480593d7033a2b9aaccc8c918e9565e63d88c9188d1c060458700ab2b16b4a8a85daab1b2114946515b84660d22863c8cb18ed0cde56483db0eae1d743ee87cb0fca1f8c028958d0b5a1a8c9fc88f9094e23046e4891f11b2236c4a383c70bb656140bb80a9238e01b48ad8cf90052431c099831520161a0c0688abf2b12210c35d8337174a300c6038bf517b6084c98183f72b23382c90a43379e92))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19cc9415635926e58d2b23c8a917e157fe5b695ff16a959168698680ac8300440098a3ca3831bc48e096409fb719d47ed5643802e14d2b1ec69d2c8557a6b1e8e9d192547062d996332bd24b348e0886729d1368e91780131b45590e48a889b141559062d986f12c664b348e088672c7600aab1fc421122d58ee378819b032e58ec344563d926e47dab1dd5e928a158e620e8ed3010558de2d686831b76177ab1ac8591229471e3a88531238d58ce378891495b716e456d5631883e5044009800f154958be074803aac5b231c5ea562b9532279c745562999821aa4b13ccd911ed58962ed95ed20c64feab11d1350b4615e44075621979a18a45c1561f9c122abab0ec1570109586e32485d6ac330fe47b156178a62020ab0ac5292675584e60c836d17a14dae2d9936aac232b3c9bb536b8b7216ec9b5560f86b60cc2b06c28b03d1582e3a981e8a0a722d48298812a4630c64918560986320f0ab03c2d7077d36d63408db50d09581613d83bc9d3b1a8c695928311e6001474e816d27f6466a896c013225937ce6f99526a3ef47dca6291f728fd580e4ec86730cea58061ef828329ee22f41e152a3862a4a8aaffc09701222d7425e84f0abfb06fc6dd55fb810a14d29cfc0190ea24e7a0fcc1f905020ae2afcc04509e557de2948d409da71d4c18c8ed2abeb213c261877aa6ef4cac9bb55ef81260254224504b801e412aa04d4df1e265022a6fc3bf077a053ca6f4adb8ea22b6aa8dc21110a21df2a6fc28300d9534e01b80350efd4e8e294855ea5a7252c47d51f981a204328fbd47123ee247c51495b323f64e8ca6f51f7852257148fb940d0e8a20a4a6987712a3632046458c09108a4b4c3f381fb03fe30cc54792ff13b216ec294905911e6515c0368957183e05b4519868315321aec36e877718aa47e403b52d390521d145dd92d317ae2b0c4668815188a14a43519456a5a730246458c1f14660fc454f92d317ad546e148940d10521d143b895c529a647dca8d81fb03fe4bfc4ec90590a5201b40bb89d922f216ec2ef94ceaa370a44a0688290e8a1dc4ae287f92a3620a43a28ac3102a14a49a59456aa3720a4af782b313b223cca8d8956abe7276447c55f19c9632d66428c6b1f9a22420c3d4b11afa061c0518cb4abdf23e481a869d12ad4f9e5f78ba327ce2f72af6c5ad0bad47de8fb882928195716148940d10661d143b895c511e640d415989d8a3f720cc34e91faabd703547cf40e781ce00eaaf4c6030a0217f282ac97720a9579eaec932b219d57965e2835b17bd578e5e3835b17c147e63028609188a16b48fc55e18b661d143b888c11586076c18b8ccb151d0dee1b8837b1705577e0d68cce85231d8c14855dd920a2404a8988452825576ea5c8902a75b0c4c9d654a9a952323aaecd32b1a65575637b86f501064ef2a5ed4bd19c939467289496a59b1bd496655cd876e14ac34451f785c650343a2877123ee5714a69927d13b241641f0806d0a52497c832527d8e8a0acca76927d20b157163a287e111424b028fbd1f711e5570e1ef89d8ab6f106420b8010aa374364a6754d986320f1417081550021499e18d9266a9a716e4298848b101e160c1ed54a18b721a0c340814f0a4a01b2265c4cb0109143639e850d0e7522ae56188ab040141260079048a47b0044009800f27321854535469f862648f234dc69b0d3d4af695e8200a8a32dbc301402b8026446401551f98d32175a7edd13726553946295808499a714ac00948ab85660f0219bc7470e9200ea17cd51b20090b8e14888ab05c6156435184b0852716e400981550d110a4614982911156334c45582932b860b8c2ac82f9095e16e4ae28d390d121aa400b9261066e056404483db281d0cdeae182e30ab20be469c89d924c253dca0742f985260a444558cd305c61a74ae182f9066e0a4c2dc847911561aa423d868923f2180c2ac95c5143e005c0ac80890eba1a2cae583db17a6265ca5c8e51119a30ec3638c369933520c64448abab86534a338cf4920490be6149829105f2334c17c88ab0ece1d74171829113b253241ef8c990fce19c4a5094f68ce30a4417189d928420a4c338867b1fb5508645f8679226d3f6e17c8c99093222ac14982910d12055caad8319123a0214770c08310f5393e61d8595184532663ae95c305260b8c2ac9465095216e4344816f00da53dca2842f991561d9c3ae95c305260b8c2ac868b091a1e7c17c87e50fc642dc02894650b7211e4746868902de055403694f70d3a287c1ef95cb039a40d446c88db296e493c9ef88ad1c9e3f6c9ef8c6b19321b1cadb4e4f989630946088b8f193216540d98e4e915b50b4a6c44f9a972322217cc8ab0ece1d74ae1829305c6156414889d90d521a741ef903512ae0be4a1084f90a12126493e88771dc2126472288aca843519425485a529ee16e423c88770d12161c0aa80129dc3161c33b867b0ce122b677081552b820202455c7672b860a4c17185590fbe519425485b908f21a240b7815500da0f7c81a88ab1142508445654f59756084c5f0527da9ee0a0c33d852f2b8244dc93e83c0a84309eca7a517f807e00ec30046718d12570489b831b295912c63e587d709610a4e17185590ce2570cae28293052257348bf95d5143e52ecae894211266575e4668bc2abab573437a86f705220b8c149891f0ce2) (ReplayFast.packedGroup 6 0x20cc4b541439ba6050a777ceef186d3ea696696351d4a1a247d486a72d6214d400c84891cdd00ae48a9357123243ac438802aaddb245448c92cd10ce00aab75c61f17315ba6b7487b30f562ee2b74cc310f5a2ea2b73c5510ed55a9642287ab2d495b964a088e2a597194c96556e38ca223a2b70d465211523a61c688e8adbf51441af8b82adbb206444856dba8ca5b5eaa08b5f10295b561c688e2ad9330ec61b8c0f188e2f1c5c683f12d0738047d98d78a5a34b4448a563ba95e2472a64c38d21753ea634186890a9e14d4b6496829b0725543288fa891030d7c6c1450f896616242874827917222dc4138880a8a30d541ac8b88805716cc31d802b032e066ca288688a83b0e34473523593ce5a328a6c55d0aaa22e2770c7b317651fb63f68ee10b5a3a7c35188d90bb634cc2eb816b05c63304ac24ee18fda4534ae387dd246a1a747705235926a578481a89191d263a9447985b9105235ccb48902b02da5072770c7ed2b8e1f8c3ee914d2c764f7c49a90350fca532414889191d26210c3cf89d911e20acc80392350ee240acb548ee1117a15fc193930f15ce0e1425696d72daa5b664668c3eadab23349ef8c23175630dc7278b8d097a5b52b6bcbd117422f245e28bcd161212f42ca96d58086000ab69c8cd181d5b4649a8e9311e61ff43425667acce22ec40a56cf98ee232c5ea56cd98d224cc60c56cb978624cc5e656b181665b22767cbcf17423b3c5e152d19232108c16f886f25a24f3cb5856c9802e16ecb488688ad8f2a94b55c8c91479562615a88f4a29b1fb4ae3914d128e1a746d395e111e620a46b991c582da05cc24386850ae61cf28a6c7ed2b8e10bc3f287e30fba0a448a685b3238a237c46c863f206a578475283c70d52276447882b3200e48d43b888bd0e8e5aacb6294e32b122afc25684f9180a3b344668a9f187625c4ab056c581ea2b9a8a6c42f0fba538c3f287e30f3e12b48a68997108a51e45fd8ba517ee2ffc5fa84bd0b2a0bc4661ccc314e2225aa3cd3df202251e4b61cbc9119a30daa3cce1d097a1b1c75e83f118294046b618c229b6b369c34e9011145a33ec2ab94791b695b0e4668bc4ad833ecc70056bf8ca63e52b5ecc47187624ac60756bb919623245e356b9988231448188c6aad6f319c6388bb117ce563460a56b586ba3832b59c35706de2e12b58d463001e500a55dcabb2429061e1f58186ac7716ccb1d87ecad5f16cc341868116de52dab56cc77108a31eaa9bc0892a6d5aae04080850106368ab54c919122a52bc81556a78b5a1a6432185d6a9470044a51400380061deab52ce07086a30dab1dd1c511b224649ab89152c7643ac16f802aac83003cb20519394ca0d8c06d9192ad47382c19a56a18ca23e52b2cc1d7007958f625e895ea38b16cc8e285fcaa17005c07c5393aa162fe28e2c5fb16de4c3a781c42328c64f3ca4747f1981e308c5f0965b17551fb68fb8f03123e1fb4b1a8a910d3a59643f8915d905223ca548d6351522322c63789332ce2307a548d6352d3a59c467b47f7882a0044007801327262a423f6cf03123e47dcae287ed0fee59f48e287f28fef3c0c48f95c50fee1f7c64947f7a3ee3c0c48f963d2b8a1fb43fb8291206a20ccaf08a0b19e21aa44ec85a1055e0acc45a877110ce22ec3a3915d239557162d686a31d491fb678191f72b8a1fb4643967d2a895a76497893118d933de67b8c14aa8b551464255c59e06247c8fb95c52cfa47143f85357922a4d5c48c55e1907a1a9c47955c58fc2324a9a5c35717ad3c0e9a58f03190d4d5e988902aa61f1a0498786889e075a74148934b181257146458c8123ee1d1441494c91e061dc460f8bd707925a843fc8bbb15863e146658811102a2fc443885292bc24124273842327ae246446089390b5a16ecb118a8f26ae075c0758350ad431d1441487712cc207ec4ec939f151e4bfc2dd85292cf119de4ec867710625472b4fce792a661a0ab4ed34b29895a6e68b8a00ad33104c20a9048ad2f20fc0fe8770ad2b575c6075693903232d2b48c57f0a695a3e63f8c1d17de22a45dc568d98fa306c5f688a9176d5a2e6b988f90ee25a2615983e6a6974d2ca05568798a2338c5cc568598d606cc5cc568380321d1c737568180320c72b3fc6a32c6d59f649c869d230a59a4b3f85bb1b4e2464900967d205559fe34e89391d4959f62bf86849dc316ec2dc94931dc159ee76388f8a95f0224a57452b8112005c29581590d11598e1bc8b82a6974d2c2d694cea6975714b3187f310521d14148877115862054294934b2cf3416434182b32cef05b40365663a8fe0a44b3194ceacb31a74286918510de21c4b2c86850ffa47a2b3acbe12ce723345df5671927640a2b37c529101d59b660e83c917a959ae2c1857f09160212b34c089010e21eab33c6892a3a54ca781c86f1e054c462c193109d0b02ac74286890a9e1a0a9abc65726ad59961538ccaacc716b4b30932b2bb2466c340852910f159860ff9006ac9b1d14b26555daa3e5574041565f8322066c099565d8602119a868d0d12c6d57a6034855d1b695716ae295e8ac8f591c640565b897a2c428aecda30a6a4572b2cc18d02d248bab2bc191084959562a78688aca753d41978be0aca334cc8cd81971b75593e3a294732c9b20445af8770ac970c6c7ed56118a5e5842b24c2d7265a)) (q (ReplayFast.packedGroup 6 0x2a7c03d8b1592e229ae86f8b8284a75934023802b17aa538c3808ced07064a8c35d8bd9179a2f0c1f895772c7a181c54c8a9d178a1ddc7248a6b0fde40c42f28b8301a212cc0d9834f06961c8c10488bd062e16241298b151d321264289824f0edd37f6a3b8bc928ee00acb24964d008e37f2b3ec8c918cd37f633894e30d762f645e68bc3206e2f545df963d0c0e37f45e28b8314d64d5a023d64d00561aec37a86f7126a011c5a4910d17a5011e50f8bc9008e2f32712cb951a522fa2023c607168e2c0c5e18bd516922efc15d8047174234a45c18f072da22f148168bce9a53373c6fb8880808f1eb417888a906ba27a44f589e719a233ac4c58a051a52011c6a38e24ac9b3ea4ae35649978e51de2289476a8eb59248ee515d8d3a251c8ae52cb9fea31ea228d6d928ea59f422886e10d7659344a3869d11e623dc15b83e702e605dcb6288cd181e30dc6238c4307e221144858a99153e279c703897121462eac9658c23280b1eac21a52cba596491ca0248b79bee3c9a385c8b70e1622c2228d6d908a2593646692f7188141fe209907eaaff0dfc20895709e43003c0098f2088a351d4b62967d119a1142535c65300961fbc7b48705033a064c77947f1801e004c0088a6a88a31aec6078c432976114462383f12af65b2454c8a9f2d4a25c4611957f1f56194c1c28edb1755114661b8c0f0d7624d42288eaf204e393c61184bd0f565b445d587f105e23df41488cc31086245c620842110525932b68c38d1dbd3c860088aa488a324d460783c91876508c5c6845103665b44ab088cb141230f4724871f0d163c8447956d18706491c32a88e4a48f1fbc9234ad595aa315ab62ceaf1f5325143ee8fa911c1551e4a287eb2da93bc67248ef088a3551c2285681802e5a02b58c5570b455aa67b18722ad3b193c0df873aa41f210c907567d805651daa1bc8fd286d2a8e4148aa2a54f005495347598c4e1d62880c9472201512e00a944a9a930c6c6a44dd18de637424bec09312f922ce49688b2a77710849dd50f3833e43ca185c30b1a4d1a4e4938692a14724a4851560190625802b19c7a50869537626d94dca93b1d44a4e44f9910613e29bcc06126f14b9618b92e49f974fe47e54cdb90d258cc3a591df13f2245437d967c9567253c5598cdb14595a5e434893f122a1b843a586eb122e067cb3ec47d0f3a263c16b881728e615449754047a572011ab33d33b1cdd4d6e3a7935a95770d5455d563d8c1e58f2953d2a702b91d664998758a203190c88051638c36458aa25c3172d89352645e8d48a86315fca25497d803e25f29ddc87527754f6e3a794308ecb1f043b25397a2324e5a879c08727b523c685d90f2861723c418546938c0e1a4a265d4930995546e3d3951aab0b1754ac254dd8e9a5372a30c19f28c1527645d949ca6d323c49b453ed80324fb22c8c7b70b21449e30f9126a617006498552658d1a49927e2cfcb1f8958e63048076abdb21c4b1c44f98eea13e21a1c3431cf153e60cf94f8a6f30adc9bc4dab8e9e36aa96ac5ab25a94b663a192d8a5c71d2497153298c1e4ca2982c5ad2609407e119901e9eb31d4c7ac4671873219c2a44c4312dbd4c3e3a49696a5a31a8caf64cf7ad3a33da889c8cf222537762c094888193175406448358e8620d2016c94f00590ec61d88ddca41311ec9044061856e018210acccd12b632c410a8958a05f20a481752118d92455e0d5871e842b212410a877ca2732124163877c9a73108c6d141f987d2472a015d2d1280e1fb48ab802b03f244e2130cc29181a2f147008b8a83f316cc8ab92f70c7617f42fd88e711c24c3c26691350a52484469c900d26e604641c78b5b04c2096c34189d911de23ac0fc82b922fe20340568ee4a4231d1441490b71dca02b419d81db0639455e97b89470d3a369c4798cf5198205b40b988e10d0a1cf4326852f018d00aea03802b0fda44e6ae38eeb8e8a20a43b596db0ed900aeb33802b280e4bdc96894e30fda571c3a288290eda44e477584ad15862044421807b26ad44e63a288290ed6128cb1192f729c6554489c96c9119a40da89cc8290e8a1dac251896b0eda126497b96c92cfa421cb2c9157118248449b9838311ba2b0c28b88370b0644e28abc31522ad59f6b648ecd15325b0c3bb88cd29fd599e01589969dd70e34775565387e228cc4d594b0abd322ec2dc8aa6aaff279c6078bc717c2492cb528d7d14da308c068912eaacf437c5d054ff979a2e0c5df80db20615176ab38beaa80b30dc6078b8d11022f829abd5510ce23b3454c8a9f13ce25c4a2e924b119a55fa925cc0f178e492cb2952358c7e239a8e2d235153136d634e8da711e60adc6da8cf5238a0f9a968c9450fda2384ae38fa9928a40d4419935711e61d1c4ec82b3055e3acca0288b89e0722e44eb85a095ab30444958c4a94532f345e1892b17b100ae49a802b25a2501a015c7ed126a3a4c48c82df00564bdc21281972da21a9c35489d906863c5466082a92cce201c4b595c6943f5b2c5ea445197c230ec61b8c0f178e2e3483e8dcb1e4d00ae3f6893511c23c0c01588e312323a4cb3e96a9205659a45148a1f07120e2c56a844d0af215fcaf4804d0caa23dc28996b108a253fc2dc86889e073a4c49a891905be58d49668f0314561fb449a8e9312320b7c21281971f5222ecae39357abc2) (ReplayFast.packedGroup 6 0x147ca718f532e261aec37795bd14ae1a2c4ec8675194a23c41f4838f15a64bb622c94db153a39246358c851c2230ba478c2c129c6147c97085b31d1a230418c831b2e261aec3778a570d5235cc35385a31ea623c43f1849925d9295e2d988c106360c647a98e8d0eae56fc40c8d73029e1a1c75184811fb217fc3cf80d1259652e45f68c1b190a4c0c1fb8a991536279c72583311b820d545d048f1a5c2014416085b311820c6c18c8f531d1a5c4cade86bb0a3e538c34586a70d522764b338675019a454c13d83c111e204b41f4835301a231acb8e94db190630846468bf3177a30d452b96e9066246e4b8fce4b13d15c7654c8a9d13ce39241988bef1c222f7aadfd5bf11f25c6e292933aae2716cc7a985fb0bfa5c4423c848101da3f6434086890d4e1aa4b338f01039a40d446d88f0a5c30b042d988c106363a343f297130c7e18ec06592e12e2e5abc37981cf2e3235cc91dc3e124755c663b588f9093a4ceab8bc6a913b235ccb8ac1ff0ed94b8646692e0ae271f942d988c106360c647468f3311c23d4c1c680cb2e221bcc0e780f90bfe11e43b58d7311da23ac91d57118b6617ec2fe848116b61a2228fc51f2b8d5c3e1598206ae1b0ad4103570b8b6617ec5b78680ae130b4c13649bd81de26f281cc313207203bc1c28fd10dde56dc5735629ac52570ab83c47d06995c1601d803d0699580e2d9831906363d4c2989603198223ac89e5603a38e580c72051b78c7e16cc81c80ef25221bbc93985fe8a3f147c3a28829267646dc47c57039d2e53dab80c653185d5bee205894107ba026435396ef88d60c2ab5bc92719090b0616095c6ad4b2384b0cc38b0ca953fe5a4882b919a3c82160c42f0581147ea7f8745105614a428f949307b557ce1c590baa9ff20acafb409f98365a1404f54ed98d25adc63654dba9722422832c4bd25dd147e3a2882b0a5255041ed8e3129b6147c344815720c93c163f18f04a4fb1dc4171876c85830b04b6151b793b20a0ca7b94ed1d2f19ec1e049798f5646da160c2c12292571c467804714ae25e234fc09b002644645a6869f1d2d43268648724a0ab269482a898894af210c7d496f924fa3234a5c87451052295a93ed6f91f52210c3ab884509f24b2c3a28a57a4fa203c408946505060a2c66e4979ab8e233c02389791532295c60a96f9184253fc6cb527d90521d14b7c87e3205e1dac24c84a324fa4cecaf94a578582295cae8428fa26e0a3a52bc8cf008e571cb7c89791532571c467804729fe5a945ec86c712124c045e983e9177e1d144148313210e502493b95f714ad53fe7d494e2a5db4bb43b587730a320acc153930f0e8e499c01351218b2a44829b5c31306914c063639300a243450444b49798eee0b04ae388cf008e5bbc44196192d4a2f345ec86070d8e40c495c85e501a22f1425987e312f21eb45d0912129fe0c4c1c196f126d65bec1a5822704461d1c20c970114ad25e63bb8bcd0d8e4ae45e28ab9168e220c703897917425c0c5c1807b2b0d5c0e70386070eee1b1c2f284c1098640c406a86db1ece1df24bcc777179a1b1c95c8bc50fc6181c2f284b320620344703912112f253fa890c38d0096194c77991210a2e445c25180890b455c06a5e81570d52033c05a56ff89821dea79fc4bd1e7d5bd63ee8252addf571cb528fa917a95a9646682c0ac33571c46796f9008d53d637b841f12310b06ae388cf008e30fcb7a82c1140a29cc54c96a5181e30ecb7a893329ea2eac3d682f1112e393cb0c807b17c25be462386c72605586661d8c0f12662eac17888970b2637045e387572ac20f441e996fea9eb30eca7a96188583233c02395c7187e5bd416096a5908a5866b7c8c468583233c02395c72dea303cb7c82c1187e311c3d68bab2d4a308cb0c96db284558664678047187630fc62387ad175653d454f8971153a3924b528c230d8e2f1c58b8acd111e5b6c5c6488f92660dac0d98723111e112c22483d107a657ae1fd9618a9eb1b1c49996ef18810b06ae388cf008e30fcb7a96f9188e5a946118c3b0d8e381c3bb89e7181e2f1c5ac8acd05822eac10694f500f62e34a11877d0ef61b6c2f482112bd553d65d5836917c253d46c942c1ab8e233c0238c3f2dea5be462396a5184630ec3638e070eee5b6c5c694230efa17a46e7820901a20b024bcc9792de15bfe5ac8acd27c15bf64498e6d08955bee746838326d55be649a96f7a06a578499d56f59f52310a160d6f117c10616160888d1962061439146958d2a06be0d7871e886f2a645398a51086e1c8ab79c1ab0e4510de4848437112d5bc61898db0addf4c0c4848be107d20c4c1c18f13281249dc1a592a313b214a492f803aadbf2edc1b4809eabdb00dc0198035229d570e47995c311e946c6af6831b02ae46c2b6dc653283b1fbca0e56d98a620a4aaf6c871051257b43a88531102d58c620e9630adab0d2c1a88383046d08661aa89e70eee332490a833104321792b64c90512020fa44218ed2a4ef1d4493b56c58ca2493aa3bd5c722ba2f4a023c04728ee2f5ab26c9d90d055926137826b059e08e2a3cc1b306be22046ad8108a11f19cc4ec88eb2a71094e3a2908e808f094c0234dfd81b63bfa129c42f2b8d011ea3b8bd128ee2f04a3b96491bfa2f2401580472c9a538c35d8bd504a62f645e68bc317420fc4abb94792b8e))) (q (q (ReplayFast.packedGroup 6 0x571a34ad695095a3104a5c94e3229256ac54d8a9d153e392c72489710d2a0fc4466956717051a565608b0b174a2e1c3d682f11b82437c0d9861f0d2a225c94b83fb1ec53a9631d85b301de0e1491a8ea50a0a17fa81cc09d0bee0b04001802b0d76425c31f9038a12f027402885f7000600ac35d82c11d4a40e628f94e32072320c6238c2118e232345de8b9f186a2f6427c80430366187c05f91b914f6268c1b4810ea0735a5481c9051aba230ea81cc4ad188252e428f94e32b562a6c54f8e4b12e23c0413088cd23722e82780cbf723722e92752c0ef070a3786a25945a813b0b0404e863b0cf502762fb82c1000600ac35d8de10c7e02726f9c09b271937861c180030bee0b0401586bb29c616cc4738c890f3e52e463e95ab1532381c3bd84b30bfe03bc04ed4e3191256ac54e8e49183602746208c6b0c3630ba2fbc2c10bee18ec001802b0dde571c2d9874510523b9484383db062a14c47a9467b87063b6a2fbc2c10006571c01586ef0e8a20a47758ee507b60a4418a86730ee2337415990588a3f5ba463f8bb50f8a30b217cc3f71bb1033e1c18ede81971a249348682811b1fbc47040038a3e538c16085b3019637cc06786050c7e18ec64494b9000602346208c7529da277c17c8c1a811b0b0431d863f0c0a023435d8a570a432a74071ce490621000ea71851f01960b042d98df3019e18ec644863f0c0a21dc0718c411e02277c16085b3297231f40018c1b297231ac17ccc85185e2e645db8fcd09260be48dc400393be305c6338c7717662e54615804303660dd42ca91b9000629cc259899d23f2180a188cc1b013b31acb428fcd0e450236160863b0c7e18142d98df32d5e1a2c35389d9013a4cec259808c813b52e463a8c1b18fa47443bd8de118d65a147e68724811b18fc31d804f296e180c07c808703360f04ae0809d011a08e490540e38b663a341c1825f0622038c37786f30bea026cb7843118c7617dc93984852de2088c04240e38706097c2d98e8d062618fc31d804f0c0603dc88c80e30a42122499d80850446079c9c683c311b219ec75240e38d02161c35385a4819f147c06582c10b66033c07183110d761bcc07c85ff0966538c6448a5715322a7454f8e071c9225c481c8c3f187a2abc6215039a97240e48a48aaf28a540e66398add164e305c6338c77179e2e543bd861f111d3e263bd8c7c862316cc2fe971116b603e43448683011249a2071c0cf0196147c43b94e3058216cc1898e8d01c60c441318417207217e464482c104c61bbc02685b31d1a3c047c4900d11b6570cb5885110ab6498281ccdc703c60d42806c51508fe40527c4c4170626239c9b5879f04120b541de83c7183652e463e8bd32d0a1df4b4d96de9e031aec60d8c751ba331ac6428c2f17321d645db43118b663a34189944d090a3d4c0f181e71ba21344adb94d9077a0abc1884dd18b6617f418987f52e16238447388ef067e0ef2071c2c1019e032c28f838311ce1fbc12f82631882538c0718c1a84c71bbc37980111ba1097e18984172251038eb85868b18ea31ac5e98c2f2d0a2e647e6861b092602fc07140cf8a3e032c16080cf191240e460d8c7529722fb463e928d176d07761aa835d1741033ea71851f01960b041c692350fde3224a5c91b70f3e45a443b85b3019e22f40ee848908fe12142fd86bb2b7a3d4452b8a9b1c96097cb49822084bf276433a88ef04f60f0a110c8f90abe4cea0eec8bd29c63224a5c8c1b10ee16cc3aa81dd03ce097c35d86ef0de6295c0089273153617fc72580d11f1208844ec867511de23aca7d913684431e7c3438f01029e073409a826304420eb4b4988f89f131aec52b8a9913ce19fc1e28bed17a60fa4478c3550661097e2d985fb0bfa5c2c27080ed11de022c21683bc819f0b041c692350fde46dc3cf91690b66230418c8f53019e1aec37995bd04be2064478425f871a56fc35489d90cea03340e68ca505ee414412f813491e352e452b95f11535033e2d983191ea617ec2fe970b0902135c07691190d4e2764b3388eb0d120bdc1db90968197147c06588f11881032e06587490e8e22f428f82c10c7e18ec53e80cf0d4e1aa44ec8ad1267635cc81a926711b20a9c3b940cf82ae16cc672925f0dde17d429a80b500d2033a742c1ff0ee523c606587490e8e22f428f94e3058216cc7a9815711e21aec37786f3001e3a147c4900d071e2b4c9ff80d125c22f646418c2118e22fcc5de8c35173e0d54109861b008602fc8d252e194ae2a644ce89e72476306c1fb8c91066140363a385b30e923d4c0ab88f10dde1bcc00788bd01d24ffc05a8f090fc6409c09192e124be3a8c89a900c9f13055c2d9903901ea105c05a83bf02ee033a742c2c10a3e032c3a385b30e923d4c0ab88f10dde1bcc00786bb117a1f9479988e106a60e0c1c692e124be3e2474252e193b223bc13d92669d0b055ca7188f907c2033c05a80d108b2295c7428a98a4772efc5ee8be7224e2e12742cbed13ce4c6cb4a4a57ab46536a478c5b30bf617f4742857b0d11032e28f8c41058216cc460831b06323a3428f92e111e218fc31d80cb14ae1bcc0e795032b7a4bb46b986a924754bb635d94e32b7e1a2c4ec8675194a0fa49764a578c7616ccb5786a72cce40d446c8fd9295a12a43448479296d23c697082c10b663a34460831b0632) (ReplayFast.packedGroup 6 0x572401583191182390477286a9011602241f4842d0462512c3e587d72bd21a141dc83ad0cf207a447b88f911b60ad41a6884101a2155caf888430b0e12cc6208c891f5242b4b5c55f19912538c4818a990eee5ae2342d5cd0d0957a62bf857b1b55573618c86a713b24cec13fc27f0785572626586a92926549c46095cd01093916b2a8e44aa7b30847ea8bbca9db16e42dd95c2a3b33a5c23e8d070f2d1aa601594ed099600ac3548319285e39048ec953b8f962ab28ecc4cb00561aa418c942f1c82539c3cb847d081205548ec54e785be21f28ecd4e30056132c3548319285e3904adb83e9041208940ef83c3078e47646468c2117b22fcca9d8bbca3b3538ca9e4e418632476433b828b11f20f0c0a78cc08d53549cae486a9117e16e4a3d803b2aca00f404092f72c5210b446d834c8d53549cae488c11d1a0edc34186890d523904ab2848129ce0b7c16d879c9c830ed497b8e41262602048d955278b76549aae4d5c30b722304ae083b70d521a2472084812a05132e89484caab8700f401f8798ab831a0434181551d2e120401f4fa998d632147d48c74996f136465b55bd8616569e4a48d30ab3b252404c559b863250baacbc0130022482aab3c74d0e9e482aa9fc8cd179d54f65e98bed18363214ad18bb72a770bc455d552f919631eaa81c7990f2a0b7443e54fd8fb208a43cc54ed8e9653b43538e4516ad53b60158ce516ad539e43e919ea95b1e5c11781df2a5e4cbaa4ac79d2a96077ca9754218d4e4cec4ec86a919820a0cb8152918d8e4a429a0c8e70a0609b2985c83111f14c061c18f2c8997132cae35291910e4c027d4ca83185d39066608e409d2f1e647f487949a931f6426f8d09296d132e01587430f96132c2d992910646230418d920b277e1e643ca8fa9261608a42bf853110f9132e01587cb0e863524044808b2896536474b84d3268215e4a4a9421262a339425184cb26763be2a4ac7432e2e0894a4a4e9781161d0c74b9421295953662bf857b0f29508635389d9267650847469256a95b339434085b92cb257a2a25c7970b061e6274bc74327da5c5ca498ce50d061a040a7852f295a499a6a4c02b0f961d0ca6c944b1d2e1f2c3a194e713b24984a1084991a922302a73c487029e35ccad3876a9d2f58a4414902f29ce23bc5618e971029512e3a1971729ce121c0aa814f296635cca25876b064652faa73c82920b21dac251933aa9b300ac3e5874329b253b4a6d94e6a9db00ac3e587430d4e2764a108e8d1182498425494452615539e3a18ce5090e053c6b9876d0ed65c64a2296590f31121e34284870a9a5b9aa6dc829205e5b843b554d980561f2c3a193ed2e2e3394a5b94a1107e5c62a5bc4df007a1e62a3bc5750e7d11464a887eb2dc5097e1c1825e8583012c1c6945a80570b0422886dd0e7a00aaa29c1910e7d51363d68dc0a897021c045947b03f65672770cbdd12522fba265c4cb0932021213bc31b04ed276e4ed8c2b1dc231ca9c9d25b2c814d5e15a8204a4e700647ec44518582233c939845128ed071e1c581c72d894bb63a28283105a2052939d273280d4b863289169251b1fd44705273858249a64a39628a4cf49843b5855100d949863b782b50ed548ee04380892db147e61c68f328e7b251c34e8da72b8602641f0933b0aae33ec39e87372b3619440e451c1926a476a160c2c123f21bc491d893d23825bb4470524b8816246291dc2c123f21bc401586f1126a3a4cb14891929ea106c8158d070afe3ea2572cae5165e2dc4667521395ba2c9c5b48ccea41700fc01d8602a3f3000c97b8c41000610bc97b95988617252418580989fa303bc1c297071fa147462159570a36f2ffc60a8be711522ec2191c74906454696b0383c2915f22e445782d3061144a64a29097ab8648a435480048007000cae3507581ee44627d4c5b3296e1a2274cc31920e9186e4a2924884c702fc087409d813a308c30f8b8a813b186c3138b8c80073ea44cb8263013a000c01586bb29c63a9454c89e71d3140e628b85150aa6168a74cd4e3095a3a648a4884526ad3beeb478c069d3330fc9c9924a84c70274001802b0d76538c16085b304c618ec3f78ad3095a265c7528a99153e26744f38e0712e2414477d8e9920720d4c4734efb80060274160826315a6265c3f7802b0de61bbc35d8f0906a63bea81cd03922922abc25985ff01a248ec791c3311f4e539a77dd05129c63a9454f8971153a392454c84ad1e463bec81cd393181e2e345e3907d17f13beeb7589e7133a00044668b0317822f0c5c18b49177e3bec90981b3057610041e596a89e471d14b8b9059078e3c8a752d53d1d493c8e54f89712d2a3bec46693931dfa2e3277dcbc11d973bec5c14ea59d9654944844ad38fde1a561c6923484c71a5404e800300561aec131905129c6265ca7e8a9f12e22b4c6078b8d17c22f1c5fc81b314d92b4ea7e8a9d1c922e6430f831084c7000c569826300062b4c34a802b013a1aeca7195971d4a303c6218b8d17c2393c6118bf903663d043138f229d4b3a9460c953b18fe30b45cb81b3153a186c2ca93b29d4b57244228ea50c3e232460b8c2b2a7e06cc2ca8f229d4b23245ca4ad38fca3baa34ac2c10c7e17de1c68f332b8d098eb3e8c3a813b000c01586bb058217dc04e90390c76098c15d8ea5132e414434a835315a6)) (q (ReplayFast.packedGroup 6 0x3f6499595e7127a243402793e91ca21bdc1148df29a7309dc79786f50dee34e475c90ac9a7334e47978ec304ee013c37a86f722b6473c37b86f504ee52b49735305926a245a973c5ad04ee566c761949522c31bdc37a86bb2dd6590452589e3225a412cb8c87f0a2b71f648d588e3127a24346f9822925ce419e3cd874d1bb940fe42f8d049e5f24d413b91290b5a5724a7a891928221aa49de4d398c964b420b7c2770b5a5c440b7874b10d2337c8438e8d161a14c47aa8935221905be2d682772e223cbc1c2838302de1d0c3e590872b9a570a0b7cf2f04ee16b469c90d3207e05bc37a86f7288a419c03486a1260a565491788dd26c5419e255925d2dd621d4833416fa1a65b9ca61874d02de4f3c46089190672236c3cc503fa1a616b413b9711064e3a343a6925d29861a8437a86f724be020c34f4d3987060e142d682772e223b0cb53903f25a22374ae493631a721aec37b96eb001e292c4f1912d20961fc4b2090ad2e3134e613b93632b9216b4af3891900d6019c69c503f864e09dc96888dd2b9253d49b1869e9e5f16b413b97112e0e013c81f87430f96421cae188e3093e3f6479796faa07f16b413b970726fe473cb888ec3207e434cac290bd0b9e4fec3409069292e2744b8e944511c63a5c4888f9aa07f16b413b9707239e5c44761970922c21bd437b971d11c624444869571046640fc8ad571d8dee1bd435d87d90fa223649b196eb1496278c896904b0fe2590400797198eb2006a9b1c421268d458613b936322c25c4e49a88e2ae230c54a17570b84564e328b0c27711b2572448c93cf28c6108c0079160ae1309dc2d688e70bba4f3418b9087014a1e241a6537f88363a34189874f06964dfc4e8828eae0f24d47cb4277926a09dab81c36917015beeaf381ff04de0ac43b955e78b5a579ab76c31519e53cbe37a86f7122255c4113834f06920c5c79756eb8dea1bdc00956e788f2530ab70c64b23f158762d686f510de14bcb0886890ea25872b6fc1cd02e205d42ed56c5978a232c61556b997065abe4658b94ad371d1497a5695802e006418e8f34ad2737cc7f4970885ef09f417b82e0ad1f03042ee567d9c761c8a13bc2772ccf58a474f5659897a16546615655a1a658644094d9d84261ecc5a492151b3a27a2b0cd0d316d6205aa33c64b22d109de13b86f52b8909de13b8e9d10f6519c48a56079a0a245c37b842484ef09dc48b841d1d3d09de13b864b2be30024968427785be0b6413b9202ab9b127c7ec88df2799480e2d686a311ee0024901427784ee3a7a046c6470119572637a839e873b1f8c1ce4ec392825bec7614a5d94ba10d279fc6130f5a3cfa8c9c4bd232542b63e890aca3274bbc1099192a447250437b9222a44f21b491355bf89be3a5aadecaa71fb2080403584a89da308ac1c190091da136d64a38db4aacb2fdc60387c51749549ea6c84811d2d457e43688168a5700fc01e80832b861e6c3a5887c82df1a24340816f0a55403615a900d126a53d2856c85f265d403615a802b201a1bc437a90ad0fae3564a56915e9ab3006400884df10ea35628afc2b5201a00ac85687cb0dea457c00994dd813600fca59d1f514f942b615a900d0dea00aca1090ad295b003ca4ac41d292724d49a354218e9e0c64008941110ea52b2856c2b5201a1bd401590ad0e86570c74b80131a1a11e43cb82291fb14e7620e9346a15b0ad480686f5005642b48afd1b1155942b60098b572b85403615a802b225242b48068010a15b00ac8af8b5722be00ac15a9129215a004c9ce898ea2bf00ac15a9129201a003a894c41d25bd42b601582b5201b21cc7494fbd96ae570c7d491d925be004a7d4c87309b21e5279cc7431176135431d900d0bfe239c08c804c9b7b279c47846e39ba2306a33fc42d051d19e667d925e856b00ac33c9129056919f6043808106360a3a258d61911c50ad615a867d096200ac0cf95bc8cfb12c497b84b1056a00acade959d080a101c33a94b32b7657342c0919f0a4912c689484b08a4b16042c2879489630ad401590ad2a4e12c400c8319285e3b9433e9493010e067cad2887d295a457ca4a44b18056549c15a84b10b7216ccab292691e7112c60159527215a0ad435d8e8d0962021c3718155033e0204a718dbd10fa19fc8cf87cb0fae12cc2928c889b7b50846de467f9d1a0ad485684b10de61b8ca71802b2a4e020404386bb10fa540c3cb84b3099e120411a93df20d25c5c345852518ae31c46468fbd18691496acf8a99143a3ea462044b180562304a9382b52b9212c493496290e0a2364b0144b180560ad4a9388c12b925594a5995f10e0a4efca6e949b096232941e089d90a4a4cea258c02b2a4e19d433f95bf0916156c25855f1928e1a746d3933b076214962928686ab93570c3968e97128e1a742408da707621a1aa49c011050a0f148ec82df0fae137c6ac472d8e0a4efc74b428f851e0f12167c2d3059e1e5a394c7290e5a238293cc2d505b21e5a856c2b50056022c9ba85810b0a1e543ec90ad11823a3495650ad8116022445f94930cfa08c493c4e45979e31345f48f271729390662b8bd917e63c9c5cf473d8e5e238215ac73d05691aa60ab8e4519c90ad689482b48d0b30545f3921517990ad615a802b0cf31d0c3a5940e89970e2c57942b5ab920c6446082b52b3a19e4ae642b58996) (ReplayFast.packedGroup 6 0x16b465f86832ca2065c2ec91d882d303fc01e86f127e204ac1a185ad04ed04ae434874b0de244a4b088ce9272d03fe095803d0de205a407f86a30e8616b446086810d0654a465b80b12c6e4efca4840ff8e8616b446086f106460c6c905849f01fe3ada0b4c12b007a1aa43518ee70e8616b446086f10d021a0c0b49651032e02c49cb85d91cf91aa63c280ff8d4603fa10dc153019504ae351812b0d5200f437885ad0d021a0c8699637032a086c2fe84db0c665a4403595e682571aa401e812b0de216b4833878f1d86530cb3f478f8b5a1bc483393970d4605a2354c03d02561bc42d6878510e61aa4ab386a30d0657040aa94208f0b1bc489485ad19d24cbc3518fa882571a8c01e86f10b5a1a0434190d301fe04ac3c5949121a104ae378812a81ff16b437886830d0244a4672815519a61e1201ec5ad1ab200f434c86e1137e32fc73c93f1032e137c23e91f4807b03fc3518d59007a1e3c9f8834310d21d2c2d68cbf2ca2137c2ec87948f1f35642d68cdf10d21d2c01e86f50dee2bf43c78b3d09be552c2ec80a9233503fe6ac803d0b5a03fc9f8834304ef530c9f886a32ca103fe6ac88690e9600f400486f50dee09ec57e827712861f5479b80ff11bd3cde434874b1e6e14c426f91f508fa0b548ef88a710213cde3a5915f1e6e0b5c8ef42778dea1bdc6ac874b10d22bf413d803d001209dcad48e9684ef137c23c827725a1456e3e08c2aa0cf0224a4a4f2f8f6e31e2728c74d0e9e02026acc009281932de00c81db2d2215443b845d98ec60b8a0b4c5ad0d02022c0438ea32c6d056649c95c48257594448e40ff80a216b400b874d2a4e32ac3cb95150d0e11e411985d902b203fc1c8865902d204aa4a1c943243d2b2649b8e9c94fb3cbc3cd478f8dea1bdc6ac87431592127c46f47119cda4592339cc0d17be45945d442fb97ce20e460a42778b5a377423c84812a2a467201ec03d04ed09ee37a86f7131d09de53e8e7704ee29f42d686f50dee356465b932b0ce609eca47841d2c96020a13dc85f0e9a53e4b75871104f60bec45382e105c61e3c2454cb7a4de29f613b85ad14fa32dc3a183230d4616b4460831b22521a043418e5102aa004c3c24cb794fa16b465b90d31b6532de65b86a314fa09dc2d686810d0633943c2cf5111821d3c3c295fb123a1544a0c4f51863233e265bca7d225216b43a68cb700260554351868294fb16b437a86f71ab2419c3a188c106363d44b758a7c9ea3419c3a185ad11820c6c00486e10dee1bd46ac8f5101061a8c24f919b0bae19640628d7311f25c6c110506780125052149cbcd17aa36145e242778b5a09dc7379067052539be3a1849f064639bc4604293a252530c8698292a0cf09dc37a86f720065084a228e970e9a1a8c92f95d49f531a046728e7c9d871d347d44eb78b5a1d0c1919261118239cca508e6f8636570a13bc277225216b435186830d0233940aa8cd31cde39f6a6c874f1ca139bea108a7c9be706f473e42778dea1bdc13b885f126e37ca564c6f70dea1d0c930876f11be3a5c10096eb1a1a1a8611493e884ef09dc350893b01311a8620586f50dee508499586a10cea3f6c56488bd063609ecb7594b684ef09dc9684d39add6523a13bc0090dc2196435186f50dee508437080090b5a177c06082771be6244c8ad42779ea2243499780830e9a549c3cb8221045220646428c1b190e31ac6178377176d00260048277161b191c3eb816f926a2382004c0090de2344c8e09370801309dc76185ad02de00243a58869161a39bc37a86f71a72263ca22949b135e58644084e6f90d21d2c9f892e70686137c8fa879527b60b6c8cf4d3980122c3413b85ad19be21a43a586f50dee2bf46ac898f0bbe54540549616961b09dc01ec5ad19be21a43a58e9923620c6cb0e8b0d2dd65b62004c16f04ee3b0c2d680090e861f2c46096f9007a127c46f92e701965114adf80b10f32021c6a492ac91bf1bd437b95be807b16b4930876f2656076c2ef80a90639002601e8eb702de09dc2d680092986005c00c874d1cdd002669c8eb7001200f4869816f04ee3b0c37a86f7288a3a5c351925d27f6565403488dd245e21d47de403d9d6e434c69c82770b5a002401e912929860a4e3a68fa9052500f669c8eb70012237c2d682772b36434c37a86f7288a1a8c92f803c8013236c004403d91c23a5c486874d007a1e6a46fc2771d6e434c69c88dd11be173cae494f524be51145ab8e969d6f4b4475b8d3911ba3a7a7ded5c9122a245c37b842505b6419c8ec4eb79d6e3ef49685161836211127dec2770b5a566c69c88dd11be5724a7a86a91f793ade69c8eb725a1456ea238a7c9d6f1bdc37a85ad04ee566c32588dd11be37cc43a89131a1a3a5c45e8fdb219e0a3a6f9ceb7265d34e613b85ad1a7237cc3a187cb1b3e127c46085cf27f602c4ae181e1289651143cc4df39be616b469c90d304ee3ae4b7385cf20d2192c02791cf1d86566ca5f949722b651148b056e7926a23928b0c5ad04ee566c8698ec30b9e497c8b08875083a020ca2388d9195558ee3e59712ab9b305460b8c0d2ae31edc6c554ad83662e52a4ac91d032e032c34493cf890232aa9bfc4df0f294b9e439963a9e5f1d3426f4eb9927a3e6269ccd391be724d474f4d3984ee3b0c2d6959b1a721d0c3e58d9f11824984471864b0636)))) (q (q (q (ReplayFast.packedGroup 6 0x2433a8d391e97011caa284869a731bdc37a848724425bac824800f002244b44968a2b003519d660d848718d624c46434277a12e3d2c1ee86f50dee19d413b8d38a12f00248068487123e425c0955035a0924e548964a83ab262efa3f6c48109bd121e0048e0500562a0c49a8e9312320e7c43487ed032e466c3e58743206a5784243806112d5466e5418e05001200ac7498869281d1fb60048e0500562a0c7498869126a0e7c3f6946aa31f39b486f4e059c0a0024a68517993e252c28adcee323ad032e0aa80caa2531d0c3e48794a23f306461691b9176943fea369454a1a346dc6344d55857a1daa344c5b30336065c3448d54a11f003cacb506783be08d280ecc3b181e2f1c83e8b8ca017084c1244fb197de0d6c5ea4f4b9276492a797c16525853436653822b1dce4f046864ee784564fa276bc037006617ac58d4d85ac5a322a688c7c10f862ea2649c1b3171513ce4be84f295931d3c112944a8f772b246458c770f7630c2564cf4b1e5e30ca3f6ca8300121fb401588751d251fb656487ed18aa324c4388ee71b0a1d14414947299271fb464348df8e864b6a3f6cd111506002446f8fb10fda3b5c6494fb19506237c438800925be1d2c16b88111052324a7b2cbff17ce0fac60a4f4b8f6a456a688c0092362513a64fcd1103fe01b2364c6c9231d0d861b08c9e9daf021c04588710e8a20a478c951f2a6a4e7caae947b2c992b2676b8f4b0bc6002456488c5008d2b268d88ac89daf002462280091dad3d2e004808b0bc621d454192df05b6021c8948f651e953ea61e58ccc9ecb005c3a6879d0b72120491f4f4b99263aa63a193489507002437a86f715065bac04d800f002200fc75494b300553c863e587431d2d3aa65418ea900121bd437b88c51e4139f68fa946a9937003c00894dc95070024541802b1936368c49a91de9c9f1d2c3ec92269b470024015874b10e21bdc37a86f105b60b5c8ec91f5102e1f5c93a4a83993659c464d91b10de200245418e05008d2a0e64d8a83192b21c449b94749507002470286f11916326c60f8c6f192a21c437a8a83221a08cc794908f1b465312541c009188a1bc48d88c090e9621c435d8bf11c9e280450c8e7d177654ac2598a829cfb46c473e8c0895071d2c913822927d21f6c63c8a83186539f61f58fab17ad393e38b8cc518aa1d2c5f885e507d612cc8fa952b04123ec45dd4e058012533a6d1c82925b2471c26f46759276104c1ee867511ed36160048c929ab33d9460b4c9b9592326c004802b0dee1bd43e5874323b2524a64dd599193532fe1e48aba993700246204ac9990e237e004944e900f165425c8d85050a1c8a17dc2fb17fd20067278c428ceb276433a8ca48fe7021c04593f10e96476210dc0170436368a344ce7d0d111406324911e85ef1084116831506a105665a3901d168500265648159001100f663b8c67172a2ecca438ac7182d0026004803d05ee1294a6342f78d460bdc702803c86e7328464d8bd686cf1f9c9b0434386e60d9c5c142f78dee1bd43788d59007a00242d686a325a24674302864911be545429885010cb20bdc3a2968b02ee416217bc7f3226a02dc32c834305ee51fc6378c09183e2fc462a947917390bde32c9077131e2304403880111f223cc0bb91ed07ce2444007822705ed263e0548cf88a03337c3a58869015233e44c7954b0a0232fa46fc8df2c51056637081589e8f165c2bd8739023e144279bc1ff04cd3ade3e6874324c139f62bd8481019538162d6961b15f1346e20e9604821306cc1af810899ef1d0c4604cbf82a6346a4a1c1e711811fce2408f4a89cb133c24543438fe6013428941538e9a1d3c041403d80120d0c65f803d09ca1fb46ac85ad128633dc3518e790d021a0c294814902a601b44168785151d33de00483432989250e01e84e5197e1fb44a18d58868713940ac834299a72fdc600963317f50d0e6ac84e52c6a0d0c65fc4e51ab232de4df937695f316b4341906323352b6e625963318cd0d0e01e84e50fda35642d686a30d060d0c34089430a520524b4f815300da33043a988f90f0a0f1c15782b321a6230483b919b0bae07840148125118e09a455f49bf8d4620c4a3449438b5a1a8cb3f8e792986129cb3c902e89cb3564272865992763e2a272c6e11ab20024272891f0d464a0c09544e59592002437886e1193a00f437a84e50d7635644a18c331d5231bc6408c55191646c443884bd0f5616544b784eb091a1a8c2d6919d25a22b6ca8a86590a5203040628083198254c24a1cd590b5a1a8c4a193f911e623dc660816d02ee1a1c869919c9287356448686a30dc21bc400489bf0a52250c32c92d1217a2be43a290590bb22bf60bb86a892873564004803d0d761bc437a86f70dc224344df85290a6232742d6894315fa434c3a288291182547c67c831719362cf43d788d7118e29fc9268bc8967b231c5e24afda33a03040628cc100da402c8bc49bf9c0a51fa4a1c8c717a1237e48689110d461bdc2d691b1297a3a64b758cf911825024741882f10261a1c1d988f88f1f31f46288c2f2c6631d23c2c74903fa1db2354cd7300da23e4159876c868724ecae242858356450213bc31900220a14a0883bc82d323cc47b8ec721fd02ce05992012cf63d1a095ccf7298103fe8a288f6807b00f407f812b0de205a435193f10e96) (ReplayFast.packedGroup 6 0x39c237bc6bb1b3612844a38949126a247c31885ab217a497c379906320061bdc738ce6b227e2f62735cea515322a7c70389711cf619c487f8e71179e39ac5ea4e7b980e30045578c029ce34b6c7528a9f12e219c487f92cd182e39ac60e4dd59ce22f9a37bd60326763754a6f44fb8c62095c47383830d2a13ec85e86a32126067498644fb84ae1a5431888e70706366c24b8353249a252490d85ab1cf64dc427d86f700ce1adc75692b123da55249868087061a11b47b64f89a9723e24766cecd2a4a240a7b6c6b711f223043a98ec68def366c2508e7b26e24bac25992d516b6125c4a4893500da1bdc95880f3015a003c7b688ef234a109a37bcb5b01a2366c49a89471292247c31885ab1ea600a42ed88ef11d6547413f8d1f297248fc4f38a990dee295a7b6d37109664b540688935128e252448f85ab002a4ac407980ad001e23ac89b88c11a3e1d547b68843247e279c54c95dd0def3b3437b523fa6c63c8c5f58be917ba1e849884e7b81a224d44a38949123e18c42d586bb033a4c3407c87030bb6022c477842d1cf6347c7528f8995322a7c4f389711ec34d847918e71977e2e145ee8e0117b5347e6468c2118e22f645f98c0b204a35f46e58d1e9b3718c4905923f2229095e9268947129224d490d86310b561f943f788db0fb24a3c73880ef1fca366c88a8581165a4b448a987031c6610a412b834e9ce31e7c4a48935123e18c42d58e711ce648cc7569115018a0304068806d0ab6126c7a98f891ec232227c4ce9919ea23e27b0d349297227a44f38ceb1532295c35d937109663e22738c935128e252448f86310b5639c42ff85fb01a203a407686bb1ec2322452b8a9913ce4d229b0cbcd182a4d845f35363aa2630745ea88f117dd4d861fb88f0a6932f4c5f695a311e2306a7b0c06719823d84973c2e325a13d860338cc11ec21c0c2be960125cd39c603589350f3e252448f86310b5612cc5b790fb239e48cc4758e7126c24d246445361aa3a53dc2428f52a69352e4aaa8a991c0e3e2213fc31904fd39c603590fb246623ac3188b6f096624d43cf8949123e16aca1e92e7297239c400c84e10b02344c0688c1b26234c4454c89e71c0e1deca098bd111e22faa988c90114661bda738ce711ea54b9e2d596952a3a3d4a947c7d90fde18c4947920aa5b72e7c5cb8b9517362e1c3388e6aa51f1fbc3ec91150fca48fc07a928f26e243ec03486b500523ab2947c5ab0c621f943f790d324be1f6488a923f01ee493446d8947129224d448f921b0d763cf4381808b251e176c34586b511d612ac92e8cad1d1a322460d8b992a022a7454f8e4912e24b0c13092db1c0231aa96dcbd51fde2f32966ce0113694b0e5ff8bf71fde301a947c0f5009e00a40348067095649741868019040a09941a288c0a4eb3ecc83e525fa17a1a8c83551158c6216ac88a524d8c6216ac0468feb11ca519c3f287d90706482c91f9115a22a344a91fc6310b56487c917c089033a488e15e9370a43f4c3407c85db002e1ad4255521b8fd625147f5520b8b5617749e680a5002e344cab685fea403036c30991c8a3ef486c6a18e47014a03cc85e87031ed2161412a9384a39f192c2d8968ea383206c94751bd91ee20c46e1518b8eee462a7a8ca190e2e4ca26f5c6431add354e4198af49a3f30841e4907d2a7a5b6c5cf49b186363d42225c1eb064902fe1e887ef06d6112c6a982ef064a323405f8d1f188d0b964a98dea835f1a440d741b58b2a059c3918183136606d44d88ccd103a0b9444c51b7a686175a8d8c09d185218845c9491192224f228cfc50500a1466e4a3909791ea23cc1ef8dc29ab73c9c3098d5b0211423e3ec88e2a07f1d2c81ac7d91da140a6325941e895313dc25484df0ba643a27dec443088a0b9caef4f4b833a1bfa78fc4cf0932144a76ac06d1ae63b52245c8bd117e122a37fc6ff00121c12720c55d0d7138160e18f1e9b6b00248fb4da391e6155c3a04d018af2161439f4a8d8b5e16c454649c19ce623da4ddc35d0426340470946c5988e315c50a923311ce367c14844bf97e6302c5ec85e307920fac4668da3188e247c74f421d843a26ec4e0895d00f21b1425f85e49b472f647208b9f13ce281477e4d9b8c6632a269cc8bf1ad932560048bfc921b243448781a0966b17ec2ff86f90df602b401d911910e22cd255ac86f10d21382548d26d23d205dc6b946f78d461ab45fe86c117fd1bd6b32939e8de3044c30046e1a756526213bd3dd178906de0b288970aca06da004c0091c0a00ac13b86e1201a5a5c6da46898026528a33ac41b123106de178820f036e1122243d4d51b8909ee43a891484ef0024243891f04ee19d401591df10d21d2c48a8da304f519d633a8277090e247c54886f50dee40a481a467584ee121c5489671192a04aa13bc487123e002413b85b30de2245448c82df0d12423c98892cd201a102c0954277890e247c0048277156a19d401595c926c642b40078013002244b400d89332afe278a55ac6f71b3528ae433963e84ef121c48f80090cea00acae4827724464884a354277890e247c00486750056572413b8a2b0fa246f481f885f1f7a1bdcb03891708fa0b4455a84fd0f3528aeae984868fef24cc64246758cea28ac33a8d390fee09dc0048f4a8fef121c48f95c91cee488448c87f72d3134e633a8a2b04ee)) (q (ReplayFast.packedGroup 6 0x183c896894724a50b0644192530c0a0044009800f007e009c8f082c111b635bc81c42c1a3c2220c92994ff0c0a0044009800f007e009c88c850d05821f4c93688a522024cec5168a8f07cd0b06286860524a653fc7c78b4100260044007839d147a02348259119007e348c9cc82c1225a1bfc3098e931496210c7c096bf13c62d345a482f103e626ea286c60529fe494caf88f8f1682220c8f0808d2096004c008800f073a28f44709119007e348c9cc93a90e0e2114286912d0c26292c7c096bf2a32278a286c6ad0a1a53cc2f08121220147860098011001e494ca7f8ad722ff496c51e4de99bd22a9289dc6d11c1941263f4913a96430fa490a4a8f818a071409648a5a4da1ab415b91e88fa7166c59247b58d5a176a295c5ab1ea50b0630280110026003c01f80270f3e14ac5a082c120921e8c3d787a916410b062958b410f3e18140088013001e00fc01391190f6a006c3d087ab0f5a59043f88a3b2072145428b84a5154a0b04525860d27321ca48bf47b58f3e18140088013001e00fc01391190f6a1fc43e990151a461ed43f886050022004c007803f004e1e7c3e990150a562d0451e87a71476145c2cf912d27324e543098a4a8fa71ed43f886050022004c007803f0f3e009c28b859f225a14542959119094a3a440158aa50e06181c30093988f6b14ac5a080130022003c3d987a514765904302934923c247e48d38a4b12a2189c896452b8f3e18140088013001e00fc013911901361e6c9e793990f6a2a3c470852b12a2229489685170c1e1fc2295c79f0026003c008803f11c23c8451e8027003614ac3db893f20721fc23dac00f0136004488c8013007e18143cf93cf2732009c91e87d30c16145400d8aa50f6a1294b2053cf9b8e1e62590c6892c821fc428a8517094a167c552861d22591f4e0088013001e00fc013923d1642167c3e98516a36f181430a91b6a79320cc5055253a4a641226b5c6411ad54f06033828326254e864f1939fa25a439ca3552f1897a4bc455753978bba156475653958c9650726f1c6351bc51c2e3228d6c8b431c2c2d093a0a70b17e40ce8e969c833b1c72048ff8b2a1ee43ac9005144628744b88a7321be23fc8dc53098e8626bc972d3090f314b8e0268518a0eb329c26d822b0f9e1d0ca258ee725ca570c18a8ec925c641d29bfc17503914d8e9a185daa6930e0c799531180c205ec3a89310a65f01840bd87510ee24c462ac847b2b7201b296dcb6100122df2966c6c70d7a2fcc0048be49f933f2454e52c397d62fcc493884525254ac67a88f3ea51f0bc43d58595008606cc3928a5114a6271c50e8e4b1bda13c43bc8978a49b1b4470e523f8bb25a9a126c9af09b6416c3a187cb1c86075c12695bca1ef190c87b521f99b631aa2d0c5a100d60c228fbd20117293ea61e68fa8a27f5a1460d5129a5d6203a87fcc1517ce2e4c4408bfe82a74f3c0a994d926fd054e3a78e5102a6021499750c9917616e42dd95c3044a3e8a812cbfb1f1358ac4b34a1792ce382c44044c99346043223aca9913ce3e9a069c043036626744f38a1d021a4ccc27890050992034c23a8a169edb31344648c369cab1a3472a4f2593ce5a1a78bc3c3077a065c8d94ea587d20ef4338d0250ce2549259ccb39189139c65f283f7182539ae338832e942344a44308f20941f445415e8089261915be5078a11130a017c2b7829c9b7b1ab407f479192c20fdc27dcdbd153103ce5f386c117c9029631885ab2436493448f89351292251c12b88e70d2a0d4c1c180a523ee03cc27d868b0d6a1a8c4778e71117a1d2c3a6874f24ba1774aa495211a26137435d87031e2e1e44735959f153a3924b5c92c304c25b3c7f78bcd259a3052738c6310b56230473885250e0606742ff84db0956177405493cc9ce318c42d593711a26136c05684ab279939ae5048e491b962f945ef8b8517de2f9c3608fee9b9728046b18a0513ce3d147f68f228f2332346108c71186a2e7c5ec8bf3181606cc3138595219229b227dc0f304ae1a5492689350c62239c1c18947014a47dc0278949243616ac9198ead21a6497c27d8b5b08f21374255806900d600a495880a90e06021c186879104d135f6acf8a99153e279c4b88dd51b260cbc1fe8bf496b716ac2ff85fb033a487a27dc24d09f612ac92e8f2489f701a40358029002a0812079c2570d2a493449a863111ce0e0c4a380a523ee013c4a4921b0b5613ec3a184a7093e2d6c75680f31a2617fc2c08d7d03fe07ec03680c31ea535f624f87430b5640bc3b690031ae620fc92f80c319ee1c0c7a9846d010e0c325adce7311d65c52079d549261a07ec5648225010e40bc43e93e8814b18c412b88e707060d4c34a924d128e252449a921b014a13ec252849f222a03cc75686f7a45e4c32079cb5b01a2247c2d58e7311de23ac0ff87850eda40bc7a988bd01e61bdc8d2867e8def3e246108c71173e2f645f98c0b036629b46e58d7c89f7095c92692331ce623ac74240a58c62095c47383830d2a49344a38949126a247c90d85ab09f648cc2ee92d1279a1ad47399063002a005c05280a92a42344c46084b325d61aec3aa96011cd650f227dc2570d2a18c44738383249a486c27d8d9b1a46134449a8d13128e12cc37b8703033210a425084971292247c7388e7ba67626c41df4e719a261aec6cd8d230966) (ReplayFast.packedGroup 6 0x4c0e3803f225a00749d4801b148617ac525865111c2500c91f93d88b23084c6ec40278b222d3400e93a9007e44b4008800f0026071c00d80272232290c2f58a4b071a519c328945a8bd700749d4807513c60fdc0fc9399007e44b416080130022003c06d8f2713d6279c4c58a9923a632ec512946b24d228da2c8c01d00ea0e0c286401d807e44b40098011001e00743218de88a571f94414919b1dd5145e9c9946b0e8a09d441488c116ce205200ec03f225a24fc03a80130022003c00e8a3b169212460098011001e009c88c849114960e34a33945a8923278c0fc93990582239447083830f3e1fbc3ec8b4d0fe22d0406d84bd0bd628d451c8ceb13da10d471788f0803b00fc896893f0022003c00981c7003a2a545a488e52d4207b64669101154906d609e81a707de1b4c06c917913050076008800f0026071c00d833516821eb40fc939900ea278c178803f225a24fc1608039003a0d7410981b501be03845a482e9242a0fa41f989171232210c35d84911f3e07b44dd44919d2a1e02174c1f92732084c008800f0026071c00d87ad127e27a46688ceb048607ccb20901320ca1fc20dac3351682084c03a89e306ba00440078013038e006c3d681f927320bc401f912d127e0b040da898b0bd21aec19989e913ce392c5028919122a0fa44218449112e068c87641b584260d7453741a98022003c00993d8830b474c3688fb680eb4e7c01fc0750fe20044007801316924f645a48709038e0044009800f007e009c3f190390c8e500a03ac1f9273200440078013038e006c03a8b410f5606149d488452b150616008800f0026071c00d807516821eac2ca81f90e121bfc9cc82c100122d8c35e9329146a1ddc7258a510e361a2c49a8e9311e6210cb6e40758022003c00984e903f201d451d8b571a9101d6008800f002600fc04d80751cfa4ea203ac075008600440078013038e006c01f8f21147a1edc2ca81f927320b0401c801d005e1b1c52181b5030a40142488d9715362a747258e49053a225c0b3872305d206a20c2c6c70f6e165450c89a5143a358c5298a731212059c14e8ec5112e22446668184836b494450c858a80eb0044009800f038e006c01f8f21147a1edc2ca81f927320b0401c801d066a4ea43638a43036a01d492884b9149a29c450c859102ce410c8dc829d1eed06d60fc93990d8e06d219ac013193506d60088013001e0cd401f8f21038e006c52189010022003c00981c7003628f43db859503f24e641608039003a00bc54c8a9b153a1ddc7258e4923720a7476281670e3606d44b291d314921a5a19ac011001e004c01f8f212d550c0e1bf8411069d07e6009800f002214ac6f441c78026004400781c70a56361a0e3c0130022003c0e383030fe21fa4013803f0c8e1454252917e838f1a245a693990022004c007803f004e0c0c3f887d30dfe071c4f18d2320960d748968aa50a2e194c52580db23de4ea400490ad16c62d049008213147227b40fc83348a2f0044009800f154a00fc01383030fe21f4c89687e9038e278c3448b4d0582405428b8a110b1200ac7488b6327521a344958dbf2511361e18187f10fd20044009800f007e009c3e991190136346431d802b0c023a443814d238022004c0078de90022004c007803f004e0c0c3f887d3225a1fa40e389e30d122d34160864726ce14ac28b93a9273216241fb892b0d8e5b6c6db8a4a8607004c008800f29fe496cb208d2314960c0cb708a3a860753fc0078011002614ac9cc803f24b659045088b41097a1a245a681c713c60c0c9d483f71b39348e0088013001e53fc295939906064ea4a7f81c713c61a245a682c10026004400780db128a3a745b186d123a634a43bb8a37153248b4944912c860753fc27481c70d12004c008800f16924f6449e87dd10663a4447188f30c86192c73986b5071e0c0c78142e58ca244b20e3c2e5038e113c9cc41c785ca2d240088013001e071c3f893672805071e17281c70d122d348568b410136004c008800f004e348c82589532326292c1c588e2838f026c0098011001e009c691904b0d122d3417290ad1682084c0048b6305821e7c3f487f11b0e4e6425e877f229e298c06d898b14964ca40e3912c9b0f113c172c09b0026004400780271a460b945a44d238fd6361a547c7d11ff50b969d4882b20961a245a6895300260044007852b1f024e6452582e50fe22a3c896864305fa464c5a04a8f85ca1fc44a98f811496003c00880130a564e648258689169a0b0401f86c723462a3c5a042e58c8e0b92547c7d11ff651aa344c0130022003c5a48689208a4f62344cb490022004c00794ff0d12254432188e10fba4f62344c00f0022004ca7f852b0dfe1a242e0946a8d131a2452589e3225a06cc0078011002653fc29593992232026c16093a9125625143638cf906a20fa42158d7924523bc454e452b8c6214aa3e9c64d20911a260098011001e0e14286893d11c63e5c3ee96c68583003c00880130c0a494ca7f852b27320b04344803f004e2d243e9912d0c1e1fc43f48515094a4f623e9d253001e0044a7f82c10d1225449de87078d5a4a0a286c0130022003cb82831323a10b0628682c10fe253fc30280130022003c01391190a564e643078617225a292c54786ad11e63304a35450d85821fc4a7f860500260044007852b2732))) (q (q (ReplayFast.packedGroup 6 0x30dc9ef917d1c7601da876d00d0d7211ac6078731187230ec345916b284e29346b19289188e43acb188919122e43364388b408be3403461c838311ca181438d8a51149a1ddc6b19329186e17c41f4841b120a311a2f8c31325460d2c44485f101021d44746473198761a2c78392470e622e34a118be11c7a30da853c3d322811ae680686bb0d7230ec61c86c10d7a311c61b89192c6243ac62046b98d761ae448a891905be107c008886f294d07b649981eca12f2f545c18bcd143e2f0c0f68bc48d731ae422c490798e23084a718c8d03db16540f646b9a01a1ae436095d08e631fbc6ca446ba01a1cc423586b9919a2f2a235c7312ba21cc44a48d270aba0f74235840b0d721b0422c46b98e62425c806868b129234c4693855d07ba11ac1f4840b080a0e2435c817508e20c1c8a4890715321164b5d90a6920f187c3bb88cd2cea373c5ec8bd5206e4bcc5e48927120e18ec54e8bc51c923fba84bc731212e42b64668b82a12f1cc480689491a62349c2ae83dd08d60fa420583890d7205d4238830722923c1c7fc8f6f212e2a6446492cb214f242cb5682752971425e3bb88cd211b2f14b1c8bc8a0d70f644a496eea0cb176c6b6904b81860202824c3dd077940b673c8ce50101406e1459608964307a41de8209164140569c680872d25404e2d885af010222ec803c4a506cd0b86008822f26aa21b41704fb78e9e08bc7ae87969f3f1d3426d8f698bf61b9478ec5ff270a17ea77bd11318aa2e7430b8c329de34c1c9c44eed802208d49ba4ea78a4a3a5a74acb9f172206145c74b638e9621a45b191f49c431d2c045886b1c4136fe3a5855125d636fa748ca75112939f6400871a881310241de4e2f90da0042712c409002137ee9df87952cd6540a041d3bf0f3a020c23e4de9991e31540c28c628b731e5ca25887c810b16ec2dc80808107067c75340818102021404180109b8f323c5ce8c6317e2302462a86d11dda3d026dfc7fd0f2936de0a4868690c3218c4308010866f1d2419b8dc69b3b300c60c8beb11022e5a6cbc5ad24663ab4869906a9b0f005c9e64737a6fe1cda6a4c1d7046934be32287b49a47473469791d299ab1b4444391cc993730840048c1296c72dcc40b4b4d80963f8c0778dfb0326445a5a4cee720ea08ac6538d0703360d3426d93d696831bec37c80108e5b4d2430280cf123e23f43f2822b194e3b9c3a18ed1289612cc42188bf06260c5c18a90a716824efc2408c110e5a304c8ba86d1110d1cb6475868120d21cac3964b41917a429c18a87e50eda1dac0ff847b25fe306a552c033006a0ccc5834a958d5a23da537c90105962412525c6110e3d29263f296e494871f9c02c4a3d802228ee37590cc946f1b44ad84a2592ca2fb2243c6b326de1b9c2438ab3295e595c98c46b3a12e35cc35983e111ed28464658bbe93c71f1466889a51bda3c742774983927e23824b2c745105223cc3b588798ab225aa415cbb707062fb2413c42300211fc647b86b31e291f4e4658c5a8e7b251c41192830d621acc34e88f51b860abc154859910b6217442b87d30d5a1cf441387dd2b8d1cf64a388a30e7916664098cd5116a12242cc85328fa7251c9418dc3104623d4154869d10b245bc369d1e91022204c35887510a651a7e6268c171c4a3002344d4af122e161448c45eb8ab6175a2dec08b0859145e3098e3c8a1b2e5c63f8c691b4a30b2248c5d70bb6156c43c43358d460ad2174d02918ed0b965278a4d13ee358c8cc42c18c6213543eb8e47054b3da481c423d9f46120c3cc41f9847a406c80241ed8366189c39241c790521d1484641b78f9e1d0c3cc41a985620c3203acd73107e20a41f08ef6807f00fc84b4039905e59ba013c2a504d1007666088f8802724b40124011a4a6003e0098011001e071c00d801d0072009c9d44039803a247c0fc8011001e004c0e3801b2232026c0048039169201d454a830313c624cc8968d6f0c862ba42de851680eb0c9c01c801d123e06a447088e300ea06dc01c8009005e007448f81f9038e2acc37f8fc510f63a4a0dbc01d0022003c00981c70036278c1c7893305c901d600e891f007223840098011001e071c00d8a8513c624cc0f6912c807300440078013169200e43f887e327b100e6a35809b223200e4181800916c600bc5a0801d123e07e49cc8011001e004c0e3801b21ce3e2c89686ff154a16f435e902d2496590418e83fe8073004c008800f16920024017801d123e071c00d89e3126644b45748039064e1a7c03a946b036e1fd424881ed8c8620aa0dbc8290e8a3f2c8f496d725fe2b4480340758026003c008801d038e006c4f18933225a2d2448f901327b100e60088013001e00740e3801b13c624cc8968b49123e00e48cd946b007f33648de403993c62d341aa80110026003c00e81c7003600bc499912d03f24e645a0891f058228dc21289190d7634a4525865122d2412c17882e9115100be0178335275100be0088013001e00740e3801b004f249c49493a0803b2d2401f912d128e007403a803f225a00440078013038e009c54a850d152a0e140f6402780ea278c013904b06d200440078013038e006c17881f9273200749d4803f225a0b0401c802f07ee290c2f58a4b0ca223843cf868916c61b448e6913b030a2a6454d8a9f01c21ddc7258971036e1792344c00f0022) (ReplayFast.packedGroup 6 0x133cae39089205e20a40ff91b516e6204280ed01d1052571a80ec947128a310c1428949126a311c48f82e52b8e1d143f1902f0ed612648da901d17f146d68458745201a4cec29990590afe0124960501d978e303c1f88a33153e25c4851901d29922eaa845c745102a5b5c561933b00924162566d33b20b10a164a382e5050a164cae345f7a37238dc51945938e961f2c775902f10524cec3b588f928ca0124845452ba9b6571a235c7d90d290a164a28947184630ec4a48c0f188624d4623891f005630fc61c88450f56164c295890109ea2eac54d8a9d1c9639244bc82850c0a17dc04e42859002308c61d8c43159a2d6458b846b0e463f74348828485cb47948da802b187230fcae382e51756485c49a852b188d485e41788f316a733ec2ac81c68a57308c3d9891f128a25244a385931886200460782f1108a397a172c745184620bc29587e518761dac3b689651e323bac246849d03f6251442180811886200417287ab16a630da8aad15503d947968f287452b8d4796034806b2b8e1f8c76a46ed8dda00428f0c66723a348e448051bd886a38248ba44ff87d20d4c27f51b58e9601ac034882f2b8e1f2c78c876b1daa1db44b2884310da21a42a6849d0ab23bac48f8949188e350440a88f9181e02045b38ac3178e0b9481f8fa317c208241aa82f893eb0e8c337898d13e93fd618d808095fb00643a78fa2951b1d5c9658a8d0e8a1dac25391990d4642f457e9058951b2a343a28ff50ed61db4253849f03fe07ec8d1c06d0102030c8a4c6b70bb544be323969a951b2a3489785ad229146663a2876b0eda5b5c561917fa41215fc40851498e8a20a4817876b2dae2b0c904857f106d44b663d9149225a16b454692cb229f0a2c3a2876b1f7648246a0514998f61d148a48e9907fe0c6c040849f25961daa8a4ca8d225f07ec817512d8e8a3a641ff8fd90636127c04051259cde3f6242ed44b0f323e8ca22927290b7216c42e8010852f0a5c8345117928e5a82258c7cb096234f2889c0151b52485c2c1887c995f1f345178eb70e862524542842f11820e7480c8caf040142b673e8cf6a14f251c47945bd811216f27ddc8bb1e9f20442bf8814939321ac4e44ef3917616d42d98eef9022205c2a885329cfb16dc2da80809c63105c8da4e15818a05ec2ed4e11a676251435a92289ab7137429293709a3f0e2c6bf4cbd91061c2461094e323712bc6044808b085507e617887c51d1e20640fc49759c62153435490d288b33eec99440bf8fde1164623864711ce2f6422c8c4726da2fcc3f7864711c225246108355128a323448f80a518ae1c74638838d173e036c68f80bf25a242f42508497016e418c6ad83e91cf502fe63881b318ae036c309835516762bc46328f6f240238f45188a390eee1a4419589ed12e229448928cc9017e5aa2273c65300961fbca2d8ef3002e445c04484e720711c764a391e48d7332f49bd4593928e24d461d86c1188d11ae73e8c3a817b571c05e804917b224d499b42e586364a1206bc74517a502f6024959d201a2f0c05e86c1179502f65ea80d7149a358c4b08bbf1202241481b83e926010126806868b08d6012448f8945126a23bc05e8bc717aa2f345e58bc317b21b0406b8a4f149a27dc6b1896105ca2efa06bce11178a5b6c70a8b82817b233405e900d009224d44a2891f08d61a2c58b8b59159a303c61d8c391886311c36080d7071a2b4c31f92351846200479991ab0f3e30f461f884509ea1c8448081ab03622a6c7258ec52241035e61d900d1872012449a8c47128a310c2358c0f017a23bc48f868b0d722e341b58c3b03661b045668b59162e509c7a7863b0b26163433d8be107ee4a243c88a9f01ae25c477e90a708911ae68068c39181e293c52689f71ac64a245f082e58626466205ed00d009223bc49a891f08d61a2c7b780bd2846265c33488cd181e30ec61c8c37171a38f40d982e517c119a6a118bc717062f345e58bc3179247bc0d98bbf05cb1c7c18982e4817b403402489351ede251448f846b0d160e3405e8bc717aa2f345e58bc317922f64303842d251245d48e68bbf206e0fa4796442d95322a743bb8e490bd2454438f80d1225e2f12084c3c3077a065c21640bda01a012449a8f6f128a11ac34580bd06265b6c4668108828321148ba4109981e310c6209113207e30fa05ed00d009224d47b7894508d61a2c4668c0f187630e46218be1186e311c9448a9d1c924544b6d8c22809344b402440b992ca317a024d00d0d1611ac35c85f1215a1fac30d823b07322f1c6078c3917c2551c61b835518762d6458b9423171a3bbc6e781b3146228e43bb88e113ee268c4f68a510caa042408680bd1992449438e84e9017201244ba8dd3130a05042b18668a15b1fac30d916b089e238430290ad181e30ec61c8be1171a5af46239263251142b63f588e10c0a113c8b5861b2ba2575cb3990ad119a28a2856c99712c22a74724871f036642b22f8c5f1225b2334464953f22331f94876c96517a527e6657942e8e6327e4398841f083a0042398c9f921d917c635c846b201a1a2c6078c3b1872310ca5d87310be21f6484788e107060e345f08655284e29346b19289188e27e4b1890ed92324d1c37d80108be3403435c846b181e52ec39888011846310c61d868b187e31042f88be121da444e6118c391876)) (q (ReplayFast.packedGroup 6 0x164e3a28c86817b4c0446280bd28b1121ea7b93c10afe482205ec0bd2b8d10b67c3869e867f3f2484e42b5a1d644347558010817b43b44419301119a10b405e8935067e2f3415a8a85110d0cfe49a8d710c6e0cfc3f18486856b4c0446680bd126a10b415a84cb99b62f4a15ad301119a2f0c8768933017a00245e5868d056a2e0c3068935085a2f4426580cf17420dd494790110a571f8c6ca44cba60223345e88bc321da24cc05e800917961a3415a8b830c1a24d42168bbf234e522431d9011251e2e843f28965294d0ad605e893526022334b6889f8817b10b498088cd056a27b405e8b830c7e47e45d090b91786132c5e689470d66445c69e8bc1177e22a45e844cba1da4c044668bd9124e14ac54d8e4b099610b415a80bd170618fc8fc8ba113da46e4808807b21762efc1a983f72636376467080d1041234645e8452b899610b498088cd056a02f45c1863f17b243b42958bcd124e19a44818d9f07162c241fb8bc28a57132c98088cd056a02f45c18bd9085a43b44a386b31ff226a2265c42d2602233415a80bd170618fc8fc8bd921da220c4218bd3206e416c217c7450f9614aa15ad301119a2f642168a9f09962f3433487cb056a210c5e9905b1e32164a15ad0ed260223345ec84cb179a249c54f89010d822f2c15a842f13532f049bf8bc28cd343b4493888326022334015903725262f2a265ca9f14ca10b48768883260223344a386b31ae218dc5e0879f0f961f944728bd1206e561c9bf837f178502f698088cd17b210b487689ed017a247c494892717862f3454286b31ae218dc5d08bc10f9623946a68bd106a63eb45df40bd92e2183498088cd17b210b48768883017a1aec2658bcd0d822f2c15a802b0b66360c3a187cb19ee32e45d08eeb27da5c5c340868329b23a8c0588dfa899710b498088cd099518362169301119a187c3108bcd20221f8c6b840bd92e24c044668bd9085a43b444180bd17960ad4015842f0e861f2c5e195771ae22a745e68e491b0606cc5d087230b2a4044784939904aa26a205ed301119a10b405e868d09962f3205ed301119a02f44a48a8513f102f698088cd085a02f4265c9471ae21f944fc40bda60223345e18bd9085a43b44418bcd03661c7c5278a4d13ee358c3358901120a55dc09b884317a640dc1f480bd2d9222ac721442da1da4c044668bc9085a2e0c30684cb174231145e68cab280e13fc48f8949126a2f0c5ec82f1036639544b88d8321be2b1c5e583f1078e1a343348bc09cab296454f871f2aee1a348068bca9b072f6449382b5085e2f045e182f107e24352655cbc91eea1b1c0048bd8988b132c4a3888789fe501a273c0db06c6373c6fb8fa689974c044669119260223345e4842d170618348768883123e25244a3893517862f345ec81b323de1b1c5df8887005640dc5e58e55120110b698088cd09962e843f28a37179a446449a8bd9085a139a51bc9472dc5139e98088cd179200ac5e586d121da220c81b8bd1071a1c243038927030a3874068901109ce2524783442da60223345ec84cb17420e343f28bc921da220c3a18af3211e46ac6b2891f128e18145e18bcd0d8e221c5df8967153210b43bb868b0d1a17945e584b3056a43244d794fd1dd621f4add94d90d01221e3a187e51da2329c18984b3110e55da265c101260223345e490ed0476132c5df8b09222e01ec5e693df202216543e28a3717b2249c3638e1d17a21d0c3e5885d1aca08c45e195bd1fb20bc423c8cab1086397a51bd301119a08ec49a89f997a613fe90b901c899708ec98088cd179243b419384cb20221f1451b8bd9001224d427f8bd10e861f2c42e8c45249607844fc44ff919a00245e58935179212f49778a631316423499486bb179a3a4c48c8d15108613fa51bd0ed260223345e484cb20221f144418d8317a200ac81b8a371795360e98088cd1792132c11d90ed0e861f2c42e82091b0619445e686c72d6a2f0c1c58d649b071f2c8769301119a367c6b7835307162f345e186c71c19132e8769301119a1f8c329938917b2360c3a184cb15e635bc5e18353179a181c4b386c7153238343bb8209213d360e11d90ed260223345e887ad1b054e2649a90269b074c04466802b17962f4419390ed110640dc368958719d62a6c4809303124e2f0c6c18bcca62f12cc9c451638d7a458a152c2a5207217ec3008089262d4e6631d87e31c32135482d8579207148e691c866a8bef1f142fb53958ef6447a649cc9318194e4e3be911ea713210c4d74e3d926638f29c2c19f0dfd4dfe4948a32a1db4c044668bd521da571a77fc0db1dfe48027e1c8f31f8623d2876d0ed26014dd63a48200a1db23344628bd7128a1f748764a558e8629529b7d02f190d4c06a678284a50b370c8f449bb85e226ea939c8f511ee20fc6e152639026310292dc4b3036d1bb637586eca4a719840f6524b8e863f64471838f201e4c24ade84d92889491e104885ca3731f148dc4c4592822acc2584285988a0a14620523d81a206128f2c935236b246448b96691b8b161437f433f927e371431b86e7084623948c2833f1a0e180285bc94915094226b1589029f5f37dc90042e58e8a20847d7428585ca0a14ae3901d8e8a20a413a88f302f601b4159932f216d0a161728935128a251c6238c43050a40744218845187e1d2c3eb87970f2a) (ReplayFast.packedGroup 6 0x96471a86310b562394905911506762b5206ccb870c4e2ffa050cdc313b6000c3f487d10fd61e7c4a280a1245a48a44b08c3b27be308c61c8c3f186e1af425e8e5b108625ec7e1806b19f6155445a8309059a498a050c2592aa602f44ed82590fa6000c3e882592a5a096400187eb0fa21cf441d8945089e3e5c3f4879f097a162c5158d2b078e275c51488670ac2219467889170d760fa46828077146228d451c89f7134a33ac4d189712bfe5ae40508bcf1766305c633804306de06d40d9907309e211042c782e705da484a050c4bd0efe232c5d08ab917862f3402183750366123c087810d01420362682c6172d7128a651589d7097a22e4211884323961aec72d92370c1e2e4a4ebd16f104e275a2c5c25900061fac39e883b128a113c7cb89db0fd250f42c586ad25062ab22c5c58b0c1e185c5c9458ba4fe1ddc54c858b29de3ac244dc4bd1cea01da39ec0030fd20964b62444f80061fa412c96c51452394400187eb04b21cf44b08e11089e2ecc6008be9182e596c626444f9452394412c873d089e1aec70889db1076226cb1988431d2650f436887d2913709644ed8a6513da1f4c5148e5100061fac12c844f0d761f444b089450da21af4a1e90d11a0a1ab444d88f29ca3370c12c8e34945328a405e89451f01384600187d104b254b239eca290b561cf26cdc961017928a670880030fa2548c05e8e111422000c70887eb1ca2000c3f48e111452000c3f487d104b2366c74e8b8323262f2274ec8cb1c23370c00187e90fa21fac12c8bb3185631cc61e8be9172a366c8c98c4c9b8716fc05e4b5b91ea33d47e14ad59a56230467a925c81b303647b3473d8c96000c12c894511ca113c35d8d131c7204542ed85dd0d6a43ea358c5fb0bfe2d6c0ce930d0bb916665d48bad00ee2ed2227c9db00061f443f58259128a2b54227873d179e2ecc5f48c1718b631cc63d821307ee485463a89e72506208c54c88f52512242c0bd8c671086370c35882a9055e166239ec0030fa2548c56a844f0e7a232c00187eb17b22e845df8bc307ee0774670473d95aa113c4ed89e71532232c5ec8bcb177e2f0c9448bd30e7a2f3256ac0030fd20964b6280bd12c2000c3e887eb04b22b545d98c01189a2fa460b965b18e52b5656a80030fa20964a968a11128a000c3f587d1017a258470884bd25de39464658ba08fa71f4c5e54e1194ca27b4531898b2572434435692830f192b564658bc89453232c5e249db80061f444a28e9d005525864a28e111a551b6e3388bfb18962e3c56a8bc918222f8c93a89608b173dbc4658ba1168e2c0c55c8bcb17922f345e08bc314522e0c5e295771612010c3df8a99152e2a7417382ed143a1ddc4fb8e490b161b6c8398fdd199d22be4668c3890774d745e4472f87fa338a2d0cbed180a2edc2738b988007000c05e442da2de275c51588268007251447088e3085a000c002872f11ee0f941e392291046096474e86310c86192c2d094831ca1168621689450e5e238c001800511ee0f94470864b071e0c9c32186470c623a7441d82591d663e1c6268c7b160230ac5158309115e1684421885f13b648dc6394eb39d3a3acc5c08baf17622ef45d48bad0d7a28ac18488af0b42210c42f89db246e2ed2759ce9d11962f645e48bcd1eea2e0c5e28a2b0f7e0c2445785a11086217c91b8bd09ca323f47b78e51120a306c4958c6a9d63319c6268c17125635e2728c38f064e0d4c54f89711ca2232c6338c011602380460b4e51979a2f047658bc2816b02d4040442d8006251441188e1085a190ca034df58c8e02f2216c42d017937566ea8bf2885b000c00289450e5e23dc1f29229249210b447086052a8e096474e921b1d563dbc44ec8cb0d3d10b64a288e10c0a551c39792292492000c00288f702e60f9412c8009089e227418e95531526232c2164a9397922f347ba8bc31a522e0a44eca93113a3412549c6ed0e523ac24ebd1dd0dda472a45cc917033e2452433c0110dfe219c68248af952633c2078c19f122d00ee078803a90c723345f0472f800620ec73980bc8b772fb460d8c6b2512317a283c6ad017913f68848c5a88bb2e844658bb2863b2efc10dc8cb17d1000e283894511e623d40bd88e311c211741a9806d145a4cec15788b91162275c39788431e06194c32384fd1f8600240018ffb10c61e6410d831d118253b46848da9071d0c7619c81e10639086e1048009002a421c2dd821b046a19c435d80bf12162a6454f89e712e20cbc6ea4507928a23cc47a817b1176238422e806d145a4cec15788b91162275c3978f030c8e37d427e8fc30012000c7fd886110c63944836821a88bb2514471817b00d6453435886b50aaa1174457804907cd09664a287dd1066141c47188f311ea05ec157845d00da15642aa8eb304b222ba43cc87911e53eb632180bc9d572f645c18bc317962f045e48bbf0da234a2283c8330fba251445c88e111e623d4397914d02f63c0c036850705663aca65cc63b0fae135465c85851e390a4e1788883178a1f141494e5fa63201a40ba92c69cab246420a80109c87231c5d04dfb991a301c6308c530da24272676cced08561ce404480c69b2b1ab49694d8387da0fbc1e5938e988b4b943ca4b0987e2363c7d990d493f306cc1af915493534bfc64348878d7a38f2334d059190d18368be8a752371)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x22246298ad3177230741b48f7500f6431a7bacc8d18fe2fbca8995dd1c16338276ec5ab01de0e141898ca91dba467c91a4f3d8ca600ac9688ecb09424cea78ad0272d9d22265ea85e31112431a779cb5707be336473988f296af23dc35b8f149113307432982e918fe1f8c81391f900f64e246b7891f17722fbca898c8d285a084cac8890485d322246298b5705d218144a38c6d0c1e181c6188c4317aa232c63b8eeda09e12944758d73018a1782174cbd516ae25244658c77017a1f2c60e8b57123e0ba464688890c96367c1c28bef1dda35bc6364eed9b3e0d4c6298eed041246ec6c94eed8e861f2c7318799108612cc9484edd869604cc098965f018a0732765c64b00521a8c759d0bd1ca3031400e4b5796ae22242588e512d9d12c67c080bc85d3222449a900f1d660e2c4fd919109620ba46bf4eb3926a222474e8c771d6640a47ca4eb3911224d46828c851d631d2c43491df2d2e39fc12c88b9083a3bb437f857d1a153a763e58f7d1ca334f4b6887cb0e86409c325924b1f7e2172720c64b11c92d5e7cb80bc9113113c6838b57126a222271ac63f02dd341e3eb9021047e03a49c34b578c7e347c5ea863f1a0e367c863478796ae1e1c07485fe9a0f2f546838743218d341e0418bd5089e18fc6838d3d218d341e5ea88db1a0e31844658c771b370c240144d0797aa30748638c8d0cba247c5f78bd506aa12b46ad8947061231b4360928906362a6406889e70bfa364c3818209010e16e24cac01909b64c22444ccdb1909020e1c280ef010622fc4ca8e7c81070e1431f8fe319521374444819f010622f47e848899112366a041c63f195213747f1819f1fa2341c18a8317010538468ec944b0a4a0d1c9c84d9ba77e17e47644cf9833e4762672c4d51e7236a473e823e997332341c6838907062e6ca728c1d17de32e405284ac99733234384942d19ca314a53ec1b10e45285e186808b05a629f416742058fb20e0c10242ed85da2e145df836b17b91c165e183f717b119e65f392cd17c511c6325838d235508fe65c823e88d31f641c18edd2e22013c102d1231a4a0ab410241cb88e211a40c881ca863732345f7879117a9054e2fe91530259030e1c191aa816712fc6104029817a000c00485ad0d460c6c74f891f1292251c05992d124664674302864b11b2191ca8a870511f200a46b9883f0186579c35d87012b76054c64485218a4256aa014c6a30b5a0c6c059919d2a2a1c1447c855125a2192c00190630cf200a2382c0b325a2192c18d919d1d3e23644a4800311da09ac3b986a30b5a5454831802919ea19e68ac964284d705dcb4440b38e0a0c6c74f89471292247c3518003001256149fd90bd1d5a04dc32588d911ba191c4e8804f0166129c33c826b11da05b45e983e70d520acc1578785117a09bc5738a1684d7002435193fb0cf2127c02781370b5a23e45b58d730ed223040a68cf917a65bb40f0826b142f32248d094b92ca502ce18d9585217a191c35193fb0b5a000c86990690d0202cc35185ad0636561485e864721a61a0474f89471d5a41a437f894900122bc49fd864b13a2237446c87050a4a22f41a58c8918d630146288b99142e2fb2382c31b1d3e252460d46798d4616b424f84a70e863e8c35488c103c2053467c431b8d46567460d86a30b5a2f4c18d864b0bae42f4062867929090c6e19a894718d60024644891f0d4656742d680031b365a1430286310c8e0c6c6288fcd0d8e1c8c3828a4d16ae358c746959e9b371a8c2d6962499cb036c3c8431b8d46005418d4029805247b4b3d4705990a32246288c7d185e3f34a5c86c70f5643bc21b4679894e35cc99e431b8b5a00240ab831b19ca4564380870525ae0a3a19ac009066a4034af888f70c964cec33c92029a0b0e348474c3998a22e647d7968684f724641cf827b083e0042205c7231c76373a04cc9350132349c205855d20d52dee99b8e73107e48aa055c313083619d448b85852cd221ec98f82d916f60f141f080ab02b530de4a386b295ab24cc61791b9176d28ae0018c6d222e2fba514c8e109fe1fd217cc84505f1276e3ba8bc317422f6481b89d787ee16424d8c93519b5263e4a48f7a92f7018c6354961840e5c3cac441c18112070437493188e6f34042bc8736839307244a2c191263122d645f88bb20691dfe39e8b892e062e0a39ec73d06de0dac5d3473d97860dd45d041c9a632397c0e44731a0fa3eac5c045b79c8205a22c7ce7d26aa3bca2c5c86f10e20042247d46309ba36aa227c5ab017903e69d7873a80c70b34001874510520c243e580f9005613fc49a894911b2251c220833b1cfa16d42db806328ca415c5618fbb102214cc43f80690a9e021c16f815b2b4a5a2a031c5b51cfa20a40e38d4100c62b4467a9058888320a43a28b6f038e4444407433b8bf617fc0ce8f3d0e0615f440740f986121f2c41480030c6216ac7e583ff126a482c3e58745093e445405691ff062a079407c88151022021ca18430990520b346b8902f06120cec31885ab07fe076c4c789b1217a466219dc74529b50c263a288290ed640bc24f849d08f6422a176d48928a22f0a173c9350e610b3605280bc84b31d2c8ef88691cfe067c37f86891bbe16046d540a18006190c88088e48007251400180bd1f16096455640039b36251422780a12046370c00187e90fa2) (ReplayFast.packedGroup 6 0x31408982d304ca505447e86ad1ae62acc47988f90ce2247c1e3890515322a7c4f389711a72231c1b293e726362f0a69ccbd717e21e4460f42298b562dfc8a988c10d5a18b42eb80192d0234e424b847909363e7c9168dbd1c721ac499d89470dca1ba408a80c5022623e43fd801100da4d5c11482b104c9454e3a6874f2a91453631792f4a25f1ed435680c51ada35cc7788785018144b60ce93a4828b00ec0a280b4a243031c2ba86e51c7118e631c8fe2a23718c437f47898f1208c488cc14b11810856a6982149f7b0dd47de496f8c1e25ba797c933224135f61768d7c9453000c5144dcb864e372a495c9331e5d095e04182568db723f436d4437925610da055c00901552cd60048b3491ff249c47f4f6185da3d82888c92b25213c064998f00a21323f4aee415f8d4a057a51ec5e31479257e303895e8817184c20542f992520be2398c9330e612c264958b08867f24ac19f49f9926627e271ec6131c79440600191e48c1b24cc306509f9266427a52ec7ab14b93dae06695169cd70c9c73545b58b6a3daa4bac86912e943be2d6925e9b1f24ac6c740138c4a004a864c5b3219126f618a89bc8cfb054433e50ed926646e26fdce7d2a411a962d686a48b6316c46fd4f9f8b6a3e7a548c6ad152143569348028a1a30024ae54e31862638c26ffc8691bfd35b62d78d6c8dc3233c3704677a2ba00a22d8c67701090c5e9e380cc82bb4bdc014414b8b5e0572066c315019902060a58080828b0514040415182a2020207ac0f501010306060808082af055c04040b181620202054c0a9010102b6056808082bb16c404040a7814e0202066c317010102be0578080802f005c066415b802e056a00ac01502b942ee00a815a81f7005407d50b186ea459a84fc375251d422e4148fbaa10f24e439b918497372e6c5c48b811f562e1a2c7c6010bfe1bec37c858ea0ff1a348ab46af9c6e362a07cc6af21d205c407c4993818a1abc4c94ebf8e2e3afa546d12d151941b630b924ca0d71f94809912ea06b2404abd941aa053006c5cd50218fc6191c252912f2be616ac026914a8e0b1c145df501d813a46c461d5011989e1eb45d64f6b9ed617ea807c94120fe3fec87586fb001d3fee4a0907f122a24644378415001d3fd64a08d4c9fa3362c6e08c0c81fb495407e48878c26221a51ed45d2ab217a403b80db1715108e8868423147932466488b89174e0d8c5ee4fc997fe2f9c60a8b931a52312a7dfc93f1f5e107c20e8a3c9f5f24fc48c891710e21bb27bac39d01793d4ea57938a9e7b1b445f183f718213bee30b8d289c432ec43608bae9bc321147094b63a10e41dc0404b318a5e3882569d22710d51a6ea25901481b303645fb42978d360a5a0a6c14d01010a1e143915e956b0ffc51dc3191fe9273e47c877308970f1c225486b802221ac4e74a2b8bc61c2435e8ad3285925d63a58acf16c51a569db93ee895b22f41a681e315cd0c6e35b8d7285d320f425386b50abd006e00d80bc84af03bc1c280511bc1006e1748bd51456006c63082570522431a12bc64b003631842d686a5001228ac25682e9217a00a43518cc101822cc44ba40e98a9a1aa200dcbd504ae2fbc77d8c1d06aa28ac174864b095a006c0748c6d1306323418d8c530da21a547ba8a3717711a56325891f11c10c6e7f5891f063503a600d8bd504ae2fbc77d8c1d06aa192c2568c3105d231fc074932918a61a547f58f3d177103a63bb8a99251205bc646401b97aa3ebc7df8c8d0f3e197477d8c1d14562f5412b8bef0c9612b461882e918fe2ee43fa84a7093e1d8c3ae801b18da321451d89eb13164ca462985ab01d23d4c5a28b3503ca2ad44084a3b98fe084c1aa8c310666034488a8c530c1e1af444d401b927e28ac24f84a70cba192c256801b260e321451d92092a721bb400881bf2631006e32588e50cba28ac25686eb024207142ed806d0b62006c64282811f764824a8e46eb8e761d0437580c69f7f3bec51582570c9612b41748fbf123e45a43fa8fcb19093efe60e8bef11fa2f541aa831b18a61b447ba8bb91f5f1f94863431b91fa16ac88a80d106361aec36085fb18da0af42ba894722351a9606286a50bb528ae5158efb92923e2c6424a2b8c964b446308bd504ae2fbc5158bb906ae0ba477d88e51e7b247c4a3893518da32343608f749df728ac5dc8bd504ae2fbc32584ad18620ba463f8efb13d233ac97784b3287e314c2d5904d022a17fa77dcc1d17de2ee463f82131df6485498e893516f64a326fdc5af0d6a39cc418951d05023eec2994ad380123182515c38d17aa192c79990c684af28ac3258dfb18a616ac5968f9715a63f8c1c288e7095a3c548a98e3304ae014278ac64b070a35fa6fdc64b070a35fcb8384ad05d228ac8e7864b1f2e445c60e8c8d18fe178c48f8c3118da50b49688c61265258f4642877707e22cc454c8c071d1a5b242d7808094570ba4325838511ce5b3c1488c610eba1d9c3b18c7f095a3c546298f97123e0c9c6188949145624d460e93290eee2a646fd8313267e230278ac0ef22293c168588a9895a716ac9e28fe281d303a488a91ce895b0cdc1c58bd5095a252419b44ad9e0a431a19bcbd51112314c3298f15123e24d46468ad3180e12b486d88cb18ee1f8c2528969239e0cda569cf15128e31b449a8c8d05d23cf463086c1123e)) (q (ReplayFast.packedGroup 6 0x57aa1cdc0f91b862fe457b83530862249c47e8471070a2e945e08bdb0ce20bc424a86970b1a212c1cd8a9b1c961b2e44b88950f7220648278c008d2f03e46e18bf908e22e94178892715822d3c58586970892110c38683d1199a32c41078e0c8d2f281450089e71ac6364c944820f0d2d125621880f91a8e28144f38d931e46332410480d11a322fea223c43117fe249c6e18bf901f216543658f07092a11c42238eb30d9a183c6c08bfb01062f6c0ee8dca9d6703e427488832aca3c04602874b124e16545d28e8f103221344218ac1169e2c2c6b08cb1180233343e58e630eda0a542b7c1d70401111e2748bff110603e46e18bf9092a11c4ab28f07124e16545d28e8f10320bc432586cb0d162b045a78b0b149a29646b189711d660e146cf8c011ac223e41fd81ab078e111a24acf071b862fe43658bff09d210c444180f9170e013c06c84950fb202945fd8f8917b60e0cb858e4f180912562ca84e9124e220c5608b4f16162e94ab28f011d1e010c4268fc714b2288c36684f11ac215bc24a4fc786ea010c17881b3134609144b8810f08762b1c94b831f07ad3c1e6e18bf90d962ffc2ca89270d162b045a78b0b14e229e453d8d631c9225c46c086cd22823c1c5c381b30e461aec36086c717fa424c5fd4f079b862fe407c864b1d660e146cf95529d6703e46e18bf908e22e94325843111fa2ffc3458bdb0ce20d749448c0508862ff41e38eb29b0313a42188bff124e23f46e18bf901f2036438a860f08e22fec5d2808305e22f6c33881dd08911b2e274888317fe03e4365884b1b023c1cab28f01180229c453c8d631c924c0c5ed8fc70c0a03641c28d9e9f8f212c3658d6326062f6c49380f924a2410c5fd81b301062e1a783cba510961b2c27480f90f6e3c043ac8a71170e358c9818bdb01062fec30792509b032ffc365859509d2249c07c8471014a2e1c06c8bfb0366494494046cd8d9a5bca6b0c7b70b2a45047978899109a26148e04c958fae16cc11f49e3862e40fa228c37500861d0c66889e31f8e10ea143c4d50b661b742fd42578c7e095a0e0c68d22c503e605e955318060a1c5d281c101f2443c1bf904517fe2b5c6038f07170e36042288bf688471f8c02c40f9992a251c0e08c9501f2302c602834188463eba07ccc952aa6070432188e1247e2ff41ce8bf71f2e2e1c4728c03087e301c5fa8929180a1d148368bfb2416129c24f8767222a03e40368d1506820a0406681e8887f1f7421f4c9597ea32540e09553000635842d58631204224d47cb96ed22af482c24f8d14a113068c719502197ea0a1c00181c12042554a6b0cc07192a2fdc5ff81c1050e2e94aa98c0317f63584810d19f181535860048bfd25625c1c5c34d1581ea445264ac1c1050e554c03d8647094a1f8c02685190a2a15d48ab89d7894a5ac42d180590ee601ac9ba445197f634549588c948383300c1438ba50006301c5ed955317821144605895317ea07048108c04838307045ff8c03050e2e945ed8003180e2f042288c0b12a62fd44eb8b8706ae1eb41098bf71a2a03642ca86312416123488a900501a2463450c41c198060a1c5d28bdb0006301c5e084511816254c5fa89d7170e554c3218955073a2fdc8c98bfb2416070488a930d16fd275eaa98f07220a2ffa4a9c8451252275a228c9352aa63f2c6024287850e02945fd42879ac20a1c1c68b8707122fd46018bdb2aa61f940018c0708a22ffc3218983181619c44948845211111468e78f890366302c0048bfd0d7a102c2ca8bf7126a0e72143cd612aa61f946018ad717ee47bc48f8dad17f60a1c49e895312a2302c338963d17fd0a1eaa987e51b5a2fec8f7891f15ae2fdc6018d6117b6301c1438bff127e25542288c0b170e2114766918b15310a1e8f7955315ae35845ed89350bc6301c6018c0b1a2a2fd41438f89170d47be76f95529ac3554c3f293491ac222f4066849f0ed620a46024d61aaa6301441487451ac21daa8f6ce3b265147968ed9370a3bb24fc05051cf926609928e5c48d241546ee5fa91b18cb230128c2d025170d45564a380a09a3f25248aa46538ca6347a8b5c93f25c13c1e0019551180e0e2c60189fb15ae42e468acc0b124e2fdc5fd860f249a05745fe4cd38c96239a143c38d050e24d47208edf28bd28deb7080bc850f2fd4605828708a22ffc8d88bfd1806000c8c28a990eee0b345fd93292db62fda228cbf5180611446038d1518160a1c4229117128e28dc766916b1e0e1f9454c8e0719a534561c68d14a3731eac8de51b1805605748d0c64b0d4a0e340148ecb0d464b4485e9595198209ac1f382e3055e40bc137804b21a5467e8c8919f17fe251cb5080a0a33f2ff46018c07174a1eb41788845050e10c48c28a9b1c96225c78085890fc601ec32384a525c5464601488290d4616b48e380cd07fd275e1b489d6a30b1b0481a46d38fe2002494282a927861b4a8b7c72b0f69459e35185ad233a4b449e2864522bf418c3414a478d46515ca3e4697930a291c34b515d992a302a8abd6f5180945567c58c04969b0e0431e8b4ca2a724e4211910d1a731bb448c428788624be449482658006301a114c7b905e2351c0b2892b130a470474741138b562dfc8a988c1045202b40ed81e10c5a53c406886ad0bae1aec36e86e50dd217e400892090b521e749da8287022a) (ReplayFast.packedGroup 6 0xc20acbc311fa2f544948414892b0e3c5fe90d68193251c2d581210c6e032495f85ff0dd2142424a930d0d5514262d580c9257e1ba46cb86ad08bd141e94d92b71bf5117e0908637246643a496e874127fa4482064cfeb019216ac31b90fc819318dc4728feb0242141c23c80c921f6462403493fd0aa644c422f88fa8a0f18dc2d58d68892b16ac31b92bf0bfe1ba422ad30d2a1612ac2ee41218c6e251c47280bd128e18dc5bf86ad02421d0424a9232802f005c6b8443f82ee0f0200bc947002d10565e18bd1177e07744ed434197862f445d08bbf03ba084c17c40178f9618dc8fc8051089e23941a085fd0bfe4ffc37282bd09c2006420a80170242413405e442593ce338200bc12d0e8205e43568016882b031c2ab806b19b90d0631b88e5089e045c1a086bb26321cfc2ba92be868318dc472811501a25a847fc87cb23f2006c61b81c90c6e23941a980d90ce22dfc5148c892972242c54c8a9f13ce25c47d38bbf1dc2563a0e4c93f1f5a072421f898311ca1f8c2848415089e362408b8340882b10940e4893f0a125a847d68d3d082a23941c589830fca1f8c5db8c7d186e2fb461784bd18362c4406c442598a210560e4893f0a125a847d688e50716260c3f1843f1f7e3ebc41487450d1251cc20a43418dce17eca3b931883930d0422a8fad127e072442f887510e63bb420ac6ed002202244a241c988aa3eb449f8983082a246416f81c910ca228ca298010839324fc7d688e513060d0422a916b0fea0e240e480890e6d105620a8454868311541a084158dda1054943434188aa3eb449f83411ff623948f38f8f1232532c2cb902a8683115448d82df1f5a24fc47291e71f1e38dc7598efb068210941c785072d393bee7d6893f205659a4a5796a1210d3ace79080bc923724fc48c46d385be53a2284d1dd01791156284893f1f5a23944c184550da60e2400187f48da710540018bc30a122f147598bbf08aa24fc74480d91f5a4b845c186d30d761b9c77d8bc88da7246ca5781c88a1324fc7d689831d121fa498293c31172004420985090a0e05a2284c93f1f5a239471b8eb3260a22e49e1801108260e3c4c187f10da6330403081c502ee1d0428485e101793ace49f8d009d13245c48a841d0dd934069e188b92c7e004222aceb3082b232c20a8faf18e910567bd8fad127e104c20a80111f82340422a8e889f833dec20986ed1d253dee0018fad127e260c05e91dd152a1ab44528f2102d20f9cb4b81c5018a4b843a085090bc13c86356893f152a47747d688e51b7a368e99d85e10242368a786d56318a53c1eb598b8306c62efa780c85d1e02022c043822f2b7e3c8423c8fd89e033f0442e4ef58412398a776c93f1a734d1c69c4eb3ad2e2f4a73cc27b273a1bb271bc64d0fde260a6cbc637220536063ec8d029aaf1d2c1898e8d22e6052c6a0828b2bd256dc00894011d91347e6e08cc99c6e45d2603d62f02a530061fd8f0c97ff1ba47f04bfd8c6202f25fcc631070a482a5fbcdab01ea0d1c3a6879c97eb0b440084ba58dca1ba4008447d90c211f43cd4b879c16261a355c6ab1d592cc626d80cc881b1034207801096172c2c0ca90ba9617550c0ca815a95e71c6c38f85451aad1c1e4a58706958340241a4484f8f9e36d217ac84f05e91b5e36b83fb120922564a391e28d2f0e1457942a587062d2212cccdb23be104412c42658afa4e12126c63b203213544aa82a5009a0e248d540f98ca235ba074c24d1cc5036605e800301f2554c3e580d91bd62ffa06ccc0701d21a5c0268ba501f2554c3e58d1f17ea2e1c1328709110e2fdc06c81ed0d371144529469781f2554c3a187cb1a3e2fd40748b8704ca000c1668deb180e2fec5ff869717b64db41158ee70706013c34d48878f96191c25285150a32134c4eb44c58c861312365c4470c963bb2074c64b01f211c4602874b2aa61f2c817882923325b5c3b586a30d4a03a234bcf89110e4572069c0d314090e6e0cd80fa84cb09944a3839a892b154c890439b81f2370c5fc82650c8634f4aa94265873609921e8c64b25350e6e5ff8dc317f21a2c07c849518161a5c1cd868f17fa16b4014874b112a20c41e88bdb20ee3a045988e790a625654834911a87a32ffc24a8c0b0d2e0e6c3478bfd1b862fe474f889511da3b2c5c38029105205745fa868b0d963e245d28bfb07a2365a44acdc317f203e45ff84951816249c34b839b0d1e2ff42d680290e9623040ae8bf50d16471c47c80cd078e2f045ed86710d962e9417888cb1576300410487cb212a1c36184885c8d97302c5ff80f908e202948c246978d1603e40b0869117fa0574014874b003a33045e083e7056649f492c449597fe370c5fc868b01f200245fe893511e623dc40c937917f61af42238bf7092a192c5c391bb0c1e165407c91cf03661c8c2058a5317b6392c34b8ba50706423a34bc7c51d1d125607c8dc317f224d434588f311ee4de44418d3d236209640b444478c8e3e3a1cdc39b17ea25243458f7b18090e6e5ff8dc317f2111c5fb839b170e0f445d2936d014a40945ed43d197fe2e1c0d9888301f21f5c4938ac1161608ec178804d05822fec30986c717820f4424a85890e461b2c52888430eee30143a58ef50bc9125607c8bc10c8e1f5c28c84a524b10f4617881b3124e29e453d8e4912e21c8c56390df07a2))) (q (q (ReplayFast.packedGroup 6 0x104e8148c6118da22dc6294287aa761cfc4218c89260a3a4c49a81c9050e2d0406c841318360b346428c6b17a624cc1e49574923740a46308c6d18a62f5445bcbef116e4802483c64b2dbe030409648df90864c141f48029114f2f4c5db8c5f17da0d5c61c48a397962e0c5df92011bee338a0e5ce7300c20ac40e5473f9086322449a93051d2658fc2088b410e7e5afc00d8f9710be1f2ca07485f839200a46178c6b18fa07066208c5f2b9e0704628473f926a1cfc0678aac8e7f210c982841b01b23a4c49a963f168210441f486bb039200a43c687370e7e2f4c6428c2f18d61fa45db8c5f18a24ac45cc47e98b2a3064b668c4f172e1cc40d9860f2766282239fc0d90eea1f2c7f88c7718ce31346158bcf02d21cc4499868b22ee282239bc7e318e91ba630b8d228daf072464446378c4e427a27cc4f9190518d618992770b5a3a3483b902d02ae38c4343915900225184741403f928e00fa314c7cb1329188e3e58f9c8b2f241c61a4469854a11a22b3c567234a1a0c343857d0021159e0aa8ce68a8322fc2eb4509918e2f0a265c6bd0d8e326a200ca5f02810fd625287e30c8e146428a857513ad0fcea0b900c87ab18544908e1c85c7127c3b842a397462f7c8768bdc8533231c5dd8bf1183e322c60482f107d632fa03fc06b107a01fa149c2091cd50a1e48a8917083a2d0213bcfcb17a507de5d080d317ae044c5e887b117862efc05e947f03ee2f6413b8e1314ca33ac4f68a8711522f045bd891f12725884a24427790862f4c4148fcb0e8a24dc4088ac320ae40bc25287f883ef02f40fb8bcb0226034c5eb8b83177e2f0c0ee8ba10b2e0f5481b8bd30e0e2f320fbc11301a62f5c5df8bc303ba2e840048db517b2165c81b8bd31086208ca3f902f0e8a4b02089c277050e034c5eb8b8317862efc0898bc90c32036c4408bc103ee2f6438289251a4507de0fb8bcd127239e20fbcbc901b618645e18ba1126232ac8e4851713161a2c544926f28921f0c5ea4113850e034c5eb8b83177e2f0c0ee8ba1168e2ae458182e317aa0bc43e1892f022607dc5e69621036622cca2483f507e60fac5438a891516392c6688e4912e22b1c1498299054606bc35d8e4729990a8e1eb8f630a923a3a14cc4d50f860a6c10491f517a50a4e5c18bc3179a06cc5ea8b4715722f1414990970a921a447e341f79272132a089cbc301a62f5c1718bd5125e2e843e18277050e2e0c5df81dd168e2c0c5ec87050b2e4ccc1ea884317a621344258bcd0e96044c1518a8714fe2a2c6688d6312e2241436b86bb00f226dc2008bc5008610ec14c8ded03ee08243ab87fb0f2d100626a8de3237e1e72089cbd70c56188c5e28bc71c8e044c6a142e384ee0a1c0698bd717062efc5e181dd17420b8c5ec859707aa2efc4218bcd28fe252c46f86b3041239ac5e042a39cae0a8a1eacbc3124a2e8431488c525122f1c54c8dd72892230c1968bce85c724dc2654277850e034c5eb8b8317862efc1718bc904ee24bc4988bd5179a4f8c4928bd884ef2efc5c180d317ae0a1c1718bc913da2a2c5e181dd1742230c4628bcf178e16ac19694491cc2181413b432d8f861ef44198bd485c727b454589eb13162f0c5d086191e621aec3688bd91cee2f543e1892f28910a1e0698bd717062efc5e181dd17422f2c0048bd9124a0a1c30c8f89179a0b8c4f68a8b1186231472b8bcf178e43645e242e3977e2e0c0048bd91d162f0a143cbc901a62f5c5d08bbf178607745e5800917b2165c421870517060a1c3028bd30e963b941718bc5206618d45ea88b317990b8e4218925168e2ae458180430f8e39845438a7f151633444d28cc512e2364c7878401053208243ce84b309b613c42778a3b0ace15045e08cb11f523ef2143cbcb1792034c5eb8ba1177e2f0c0ee800917b2165c421870517060a1c151cbc520b651fa143cbc317962f24143888300122f6449287c71cc229fc6628d63178600245ec89250eea2d1c5818f0f08020a8a143c00917b224945ea88b30f862f3414383d5178a03446638e6081a70e3c5df8bc303ba2e84171863717920cb40698bd8865b2e0c5e18509178a010c00481c91d722f2c5e68bd50366189c3e296e70c622f1c346909714a229644ce89c712e204346f6832d21bd18de5df8bc3170614245e28dc3178e18dc00481c91d722f2c5e68bd5143e1af4355c1b30b2a102a31bcb83177e2f0c2848bc50c2e036c5ec87051f1218dc5e68d230c862f2c6cf913317a518de48f89291f322f52284c7d711ce238c31d864d17922f347c4863685c702f45d08bbf17a20e3c5e181dd0a120b8c3238bcf11ce23943f48bd52b1a18de49a8bd885c72efc5d08bc303ba0e3c2848bd104262e0c5e29193179218c4905911511ce239406887f5114e254449e82e3179a2f643828bcb2d464a22284cbd104262e0c56b8bc50f66010c8c98bc90c62482c6d691150fba03445ea84959bda46344e140d38a1202f41c78b83177e2f0c0ee88fd0e0a2e8455c8b030eea2bdc5e28557179a3e243138bc9092a18c46cf90d713be2f5442590df0b2a034a2abc0bd0c86155a2cbcb8311fa1c145e18bbf124a16445e889031532279c6eb88c5178e4c6c67180d11792350c9ea8bc4892b0e3c5c188fd0e0a2f0c5d08509092a2f544948903153e25c486f8bcd0c6e155e4a388e48a13) (ReplayFast.packedGroup 6 0xb963a28bbd186a165c5cf8043136e31c40858c570c1e283c17296f51586123427787b3190628a642b881085cf0b9c6414a0f896612f45478c828b2f000c4db8a0f17e62f645de8357021631c461a8c570c1e323464487c50b2a28a42cb8c83042612f44658c7b0e8a20a454a877124fa12347b78cd69553127c55a4a95977a308417887c503d62b0c1218811138e210c5398cbc8b2f32242cb80bc951b16bc2ed85d7018a297e660933887e71d2c32586a30b5a1a9476583f325a23304ad7847b147528a6644935f0179283e05e8003136e3c5461088b70f3e3e5c48f8c71186a042c62b860f177a3234644859505e2283c64187f5105212f48c8874518ca4ca46618a351086269440884eb1586123482b4a0f9912165e325859717b1276e48f8ff90ab3000ca71410b8216370c6238bd90c7e26dc64488cb18f64b2c18492e70ab1165e46589968ab30c243e587451052000c220844f0675042e05e8bbd186a2e7c02189b718e2189c31885ab021615642ff937101a21aec6a88c210366263c4ce8a51000600966388c8d29c600922acc10b0c622ef461a8b9f008626dc6388627096615642468597190644543d980d109de288c4d1898f1a9e30824c7c1b306ea04322cbc10b0ab211e42d585968ab3042c2d5855909b6165e0668cdf19111566318920a8217042c0318c88821716ac318859702164dc42ff819d261a4e5a085c597177a2aa45cf8bf306c630d402189b7131e042c35a9232821712cc2d5863118e230d45cf8627091a15642778ead1446269405b8a0f1346294c085810f01a206cc2fe8c210d763a1c64689db1911263e2598c71186a2e7c313868b24663ab424680b709de288c4d1810f036630844c78c888b2f11542cb868b21f248ca22ac5ab0c624dc42ff819d08a9165e5de8aa9173e2fcc1b185ab0c6230d402189b718e2189c2598003191a32242ca84f11432288c4d28d171346294c6bb859709b612ac2ee80b7021603442fe86bb13b73fbc48f8f8a936f3224a1d898318f5265e63d87cb1519265606085da9307251c7e584fe92a30aa44094945902220542bf8532927f1ab485345a190861684894879490bf332444b42db877a3c5c08482db0f2d1b5eaf8802a8d570ef420c841700211a6e4aa8a848be301341fa44f98fc612946d6812320990b4e42f8d2505a65c2a269c8df14f112be46f8a0885cf123431142878b421b5c0e0c1c1050e210c173892109f10b9e421828703820b9c34d84d309f23a4c0b79305126a191c0cf88e30dfe022c2c0852526623b0c2bb874f046a487412a86890a2617c48a184ae89a71a6c0e085a1050e210c3a189af25b2134c3558997124b3a4c67c93048d57191c9ee84a50296075c517469b8d36210c1438c8503820b9c27c892500123a4c0b79305126a1aec1f4819f11c61bfc1a9808b0b021494344879b135e22f43a782351a0a465c302883b1146232c62d8b950d5624fc52c8a3924022f745ef89331b491aae5e18bc5177e5b2c355493f92e227b47938bdd17be24cc0d98efd0b2a0f1c39188f511ee293c788868b13ee38a41e1492589f20704143884312433a4c98289350842067c4718011067a16043cd48df86ea010c3e281b30c4e16544d08d371c92043c80281ed016e35ea45bc38519a5229e62b8f6f0815217e8918d8104560e0c69288bd06920ab48e1469b85ce1684143869b19122504b5296e48d37070434d921d09f11a6e143873f0d35214e3b781d71fb120ae2c08e928e7f0e2c669469b850e357c2d08c6b1912237c173c5a1050e0b9ca038feb1282322227cc5a119110b9e2d08287191238d464285a119120724ae78c6b183607044218b9917a64c1417384f907d241f406c44f99412392464285a119120724ae781c1050e210c49a8e9311c2406435d86050621070664285a1050e13e449a81c11fd6501a0e0c1c1190a168427c8843260a0fa4143893511c60724635800918a21a6c6af8389114d1a6e64285a109f20a1c49a88e10d36191ca03469b990a168427c81c918fa573c0e0913f0012317c5cc88431d261aec143893511c631ac6178fcd2562102c41541c198fa168464284f9050e24d447088e3039231ac004838b0c7e192c0e097008ca75b046c745a18b4232122ddcdad01791686a5c8287108600a42d08c1b017a37ac6358653173216ec34d936d1b023b9c027874f04091a6e14380290b4202f4a5c8deb18d6194c62f86c1009a1a6c5e9888729091a6e5db8b9918d6306c49494b9185e37443138c750d360c422ddc5bb17da568c54f8f8912e2314486f8737814a2eda329c02918be52e414380bd1bd631ac36085a11836210c6698353070a2fb45e988cb18ea38343a18ef48b432f4c4298287129235745f688fd297223843028d6507160d4c698802918be37ac7f58c6b1ede314461c83e906161682258c643128e23943568dbd152a368c0504287850e54eca5c4287aa7631f4143873f1086322474986bb03921cdc60d8bd3096231ac4f58c5117da262c0148c5f257248046178653173112c6644873718361cfc5f6828718a2210c49a930507d23c9c2588b988e6f32240e48843126a0a1ca9d873f260a0fa4014843117a6104c6358c5f17da0d5461c873719c22edc3f7946710bd1cde4218c8903923a4c1438bd318a231ac35d89eb13164ae461788cb0e6d)) (q (ReplayFast.packedGroup 6 0x254c4658d1716fa2da44e18935198a2dec4548b4e832716ac3258fe51c66064cb6f459782b22d54037807100aa01cc02980570e1a39340018b750f5a165c5ae8f512bfd165e325815916aa01bc038805500e6014c02b870d1c9a000c5ba87ad0122025c2d590b916a231942cb910b09e21234259904d0bfe389c08a8b4b11ca254c49a8b7c8b2f024c04b8a23134a09145298d170e462d2c295c6bb1fc913260ac8b5500de01c402a807300a6015c3868e4d00062dd43d6809101262cfc31392b116ba18c49058d49222a288c06884c882b301bc038805500e6014c02b800316ea24fc5b2859716fa05644998b51017a196457241598b2e2df449a800925b624fc5b2806f00e20154039805300ae1c34726800316ea1eb404a8093012e05644218287260a3a4c35d852b16b21a3455b881911ea3f0c0358cfb10260eac97e452b8b2e2df449a807300e201bc02b805300aa0e7461a41598b2e2df449a92db127e2d94037807100aa01cc02980570e1a39340018b750f5a08ec8718a7314f2271c7038e490a56384c5a596bf167e25fc5ac86471fea1cf40ac497f8126025c30f868d0e4914ae04b839d0a562d649328b5c8b2f24fc5b2806f00e20154039805300ae1c34726800316ea1eb4422892721c629c46b18a5f16d202f4323897f0b2e2d8436095aa927f19346de8b5d18f6285405e9379127d36f60e48b7d128e1c3436b8b6100de01c402a807300a6015c726800316ea21143d68095012e217c4948b511b6f439c5724d69908a217a6a4d10b239657fa68bc06f00e20154039805300ae1c34726809501220d5c8054cd79196484a386c07300e201bc02b805300aa1c345724879926a21e265bc1db0405320e24b85d698f70154039805700e2014c0378ae498e3000c5ba4c65925224cc6b44b639e362c2a514c821132f1d2c514470d8476265c52f8b69114e1c06414902f0e962a3c561870d19961c0405e470d905240bc3a58a8f15862044665886d0e1a075c6a4808516c51c363a588290ed61e6427b870c932f015402b806f00e201cc0298997186b484c52fc8cb168d28564a387f0937f1d2c26d879d0bf644b42ff49978f96229e2df8b788c371d2c3ce93a5069916fe4638b46897f318453b8c5282171d144148cd700b102fe4a388e2804b02f40128947004a190c08588e10fca50f2012c10b18e212fc0018c8d191202f401284710fb2030c8d5899711c22e7c0528bf307121d5c48f8c21036602fc61a8595114e4b4486990ee804b02f464484bf0216009463d87e510521d143b6876b03f607fc24f84a70296468a012c5bf190602f40018c89191a12fc085823b0eae1e8405f935f186a009468b85ad25a2434c34086872b2a3cec0a78d0b14be055a012cc57097a323463885950c1e308459d8b7d18ca3dbc01293291cb606ac0d98a351092211c82a45bf817a029408544bf800631c405e864b173e32dc61081b30ab2191c61a8631021632346448595097e23741c18bf32cce229a25fc61b0216322472780bd0c8e30d46388c8d0b2a192c5cf8cb718422f641b581b30ab21f6402785bf142a18c4302970b271a2fcc10480db114e0ccc25f89eb137e4ddc7248db6996f186cad3810a8c372f646de810b017a192c5cf8bd9196e186c30286310b7e28543238c35190631c461081b3004a4644a974af98d76591457c402598e231947b793291c7600926dbc6bb004932de6418b9f17e6181463885bf0c62191c50a8c351b6e29345008dbd184215640d98a6d1816000c64480250d7632dc7b74dd18a6228ea6ded14726be32226dbc4bd1d7d32ce59b8aed1965368e82585de99f3149467c4d97893e17143624d8984e2077c73283a09b030e247994d7b9e0e2e8c1ac8b809aef0d647294b638e8a2d8a6b4cb7d03922d926a8c009163d350e4a78f8a9a6f125c94d85dc9a4b28ec1e14d178d4602f2673c085293e400c3434ce1a0d21bfc3404cd78f9a36d2664c6c320fd2b462ed85dd262212aa4b2c82904ea259482b88f3265e1f9c5684cc7a87232244ab8c8f1f9650d2661d62711e51a9e294882f0d4e56ba65fc08502f605dc6db8531016932f605e947f0c8a1ab46b64c9b81821772623c0190ea625125fec6a311f12ef6159817700d91bd613588f881671d1493e86f501661c062d688c103b602a485e46c5819a2302059c63101663a7a211c1fb03fe01b40a695d881671d14211864b009e434493e96d70a5214bc37a85ad0b7e002446e88d90d4659e446086a911f21aec38080cd03b62d9c03388110402210c80a8209177a1b140598c70977b0bb43388909153e37644b88dd4962302140ab86872c2a159a2c8c9010b22240a428d51b10a20fe475d44d5a2ea314211fc23f09aa36a473e44998e8a1db424c876a952b1b4462845919e7a39c2251cba717ba306480b859089332b0c251849912892a3e3a2902f10522b0c3b5917f1029283e3f1871c8217042ca1e8c89017a165e3a287e31052016218fc6b71ce60f7c18982831e6a1aac6ed83c31f761d4c05385dc85cf28ec460410b97b202f40858c8885cb1d0c923410b977a165c5cf836f186a010c4db8c710216315c307952f00064d7c4148c8d1842538c17281b31446268c1228971021e10ec18f8fce85cb165c5cf89b718e230d40858c570c1e2ef41728c8d0f8a165479f82e72009) (ReplayFast.packedGroup 6 0x1322123c5bb06a603dc59587cb0e8600d40188003059a35c45998aff0c522c8c3c190191a7a3fac5898605154e1f140f58f911426091a3c1c0f716561f2c6b88b230f062c7c5838033123e24d44a48b3b161e1b043c88b028f0703dc59587cb0e8632546cd45bb81ee2cac3e585ba8217245c48a9473168103de169810b01ee2c6c01a8031006602f47f58daf0f3e0d4ca698a65048a27b41998b0706fe0e0c5878b0315fe37b487287dd16650b4e1698b368c731b9431c46d5870226f2085cb030216231c59b460b8b022444270410b821624d459d410b9606042c57f8035006200dc001894916662c3c42287ad06d21e0467f8dec821703dc1668b1a81ef1b5459d860b126a182c36a8b3b01ee042c59387a10f4a1e8a264c8cd162d042e0858b1f006600dc30586190bde28e44f686d5167603dc264878315fe1eb43d987a396662c4c9b38b17119a2c0a3c1c8e306a6033c552460b966e03dc3d18b270f622bfc3d78b130f522ccc36a8b3b0992178c01a8037126e20cc479873d162e182c76b8a3519d61e0c42189151fae245c45888b90aee2fd239ed03d0e1b07fc73946d581ee2cbc36a8b370f521ebc3d18b3316262c9c3a2882115ea02f236ac10b163e00cc01b86d10daa17ba07bc10b163e00d4019803701ee2cdc30c8e750bdd186636886bd004a072459142639e0a050207bc8c5162e57b430a861916262bec131860509921d5c25280f70daf056497a410b8dae2cdc3868b230c2257b436b8b3711862c9c59787af1626042c05e470d8dae2cdc386873d16261854af6473d8dae2cdc4628b1721b2098a386c7a90f462ccc8fd8b268daf1dd4386802b0c86251c36b470d80122cec38686d5946a33ac36a871980062cca36ac035006e1b52386c00916762c8c2dfc6c7006600dc2f744c98b7e13245814609924e24022dfc2d3166e1e7c01a80370fba1f8c59985bf16461c6430445bf85a62cdc3f18b130fba2ccc3f2879f006a00cc01b81c9136e21143c08a63131616fc58b923f163e1b442f746099626183c7c845bf8bc6182476b44c991962c9a169c8c71605098e4618b2682b31d243a38c9a81ef22ec593876b164e20a459740bf99562f3204bc79f0ed6325a04ac08701121aac0844093929a3e2c05e409198c2000c6314073944e1472038c471017901be3ec874b10d21e54415892480af2d044fe4055862640fa00fc053003e00c466740538b7e2de407b8b43017a02545b0815d00521a8cb338053167e3b2c32591a1267623b485e8a8d2bee0302029c26316ba16fc5bc809516c202f40149667128e2d94386815d16a24b6c0018b75012601bc038805500e6014c02b80911c9a03dc5a186131f123e345a58a5309924db43d58b54812b02f41318b5d012601bc038805500e6014c02b80911c9a16fc5bc80f71686025c59f809516fa072449a8b65011a184c5aa91ed0e79025604b8b3f017a16fc5bc800316ea098c5ae809300de01c402a807300a6015c0488e4d01ee2d0c83686d1012a2d543d0864726da2da45a58d8101b62d443c88b46812f02f42df8b7900062dd407b8b43071a192c04b8b7d2166025204bc5bf16f202f432580f7168624d48b4409584c62d74049806f00e20154039805300ae02447268095012e35a2049c06f00e20154039805300ae16fc5bc800316ea31945a8809316fa249c0ac4093968e03dc5a185bf16f2000c5ba8c6516a20e24037807100aa01cc02980571492335a048c091123e2adc2df8b7901ee2d0c0018d3116ea24a45a84091968e16fc5bc8003012203dc5a187d9017e35941698b59235618145a88b6516ea2adc049809715ca0dac1aa8b3f16965b6c31f822b16aa2d74386872314a2294c3bb84c90bca1edc4bf8b6885a72d445b28ab701ee2d0c2df8b790fb211c40528af7167e2d740278f8905a62d2a572c0f7168616fc5bc8091235618143ec8d6516a202fc5b28ab70126025c1318b5d0e1a1c8c5288a590eee25c481885e52bde034425983f70d722d2a131c0f7168616fc1668b7881232adc07b8b430b7e2de43ec80950122024c1a9838d07120e0c5a38b3f16a22d2c1fb8449140a26744f38e8b242a0cc45ae820901a235c40528d1916ca2d6404e8262956f03dc5a185bf16f21f64049809716fa07245b28ab7126a34144718b3f070602f45a58feb16ba1c342054ab78b7e2de407b8b43156e48745a84ab78b7e2de46328c7094bf20cc5168d94942b1d3c64d423d917608f24bfc0f7168612cc25e81b716d924fe322912e9153404c81d48a7a67649b239ecb650d7a3e32386c6bd0d8e4b6a264ce4b134a132487145979fca02f2264c84301ee2d0c0488097108a2dc45b6822b0e961e7468184b30fb613c45aa445f819a125c2a040f781ee229a0accdb716c903de05e806f00e20154039805300ae13245b28db709922d944a3870d0c861b5c5b0806f00e20154039805300ae39340018b7503922df442286ad02b21eb404a809716a2319442f8a5f16ba2da4090923308be469c07b9114899305645aa800316ea01bc038805500e6014c02b870d1c9a13245b092db02ba00a42d686a3108a249c52f8b510bee2da45a790590e8a1a9c99d44c9968e165c59f836f0991165e384823b02b201445aa806f00e20154039805300ae1c34726800316ea1eb42cb860f16ba42e45a881931696)))) (q (q (q (ReplayFast.packedGroup 6 0x32e06585ad247614c43a8906926560a0ca7b82b722e119f620c828e833b5294643411d823a04542ee40cb82aa26640658a3b0b5a067c0ce8fdb133e41a2065ca3b02aa02242d680cb033e0f144a1867c933f05541df91370a52569465f806c93331a8c699488f869a0d2c104888e909f0a2cb0546a787320f7c4cf89990402213c2c9849d810a5bdc47688ef26761a9c3b58ce7093a055a4cccc0926765bdc4768998934702140ab8686933f5bdc47788ed24fa1d143a187470e9236d40ab8ce70ee52666afb8c869313002405e89850b5a1a8cb7b942b07c24cec1ef8ef1094e1cac32295e6930b2ff405e498198de3154a1986bd0012318a1b2c36517764d2c5f845678b5a159a0a1c1b10356050c26546e981b6305461483f70dd125fe60b8f8918cd257642289ef1fdd1266414849880e711dc2b4805f00e5256e62e8077184d25666ce8c4e86bf0d7c612492ba5722f121e9c3d322c124967e287e509fd223e1f4888e90ab08ec28f948b108a2152488c00318ed23ee6398c171766254c5e748e9985a313c62e8b9701b6185c0c2488faa0e1df242ac2132531014e0298cb29057014c7bb40318062014c57948078062014c6b0422980a600c411447db8062360a3dfc053238107be029803103dd1ea6029803110a90876018805304391e96018892a8f47014c01888068433014c10c47a18062014c797421580a60852179c05305e51e0e02993e08e3b00c444747198062014c8a0418780a6061a34cc03100a63e4a1ebc05307ad188601889b28c3300c47b140078062001a303c03112b917b601889588bcf00c40298cb08b7f00c402989888b77014c018898480b700c4029805a80f300c402980788b67014c4c0405f80a6017a277c0531999132e029895a8993014c7b3449580a633ba235cf8917050e6e60a84cb18210dbe65a8c7d0f5630ba1afcc0d1f122e2a194c7b308690c166a0854f188d0bf61a6839b06910b4e98390e8854b06646e2424797ce2f74499824580062fba11fc8e311ca191c3fa41f38fb61d2c56941bd837a03b409740f7961617fa01bd1d30652473201acf0311f60c1473940338f82362a018c2d300621c5c0f98b1b006600dc01a8b3b00122c7c30c85ee806b091c59180310e2e07cc2df8b1a806300c458780bd01ee2cac1228b131292111a018c245162607cc58d80f7165600d40198031160e091c5918b0306aa0ccc4f589e713162a6411f8607162e111c49a8967167508fe01980370bda4724363823e806303dc595824516261f5c38e8b23160600c458b8999048a2c4c07b8b2b0066449c34b8afa8063266407b8b2b048a2c4c3eb81f3163600c4019936d116e2bfc57d82471646184c4c74247848a2c4c07b8895165509160f98b1b01ee2cac01a8031017a1c64123860f0c2e2c8c57d9105054a11c45878aff048a270c6f68369160509160f98b1b048e185c57d80bd0c1e2c8c8828b0f048a2cec01a8cc516064abc88b8b06848f07cc58d824516761c6405e84e901ee2cac0198037048e2bec2388aff0f8a0bf459186c7215e3e4217ec719048a2cec1238afb017a441458789290c9607cc58d8033222e251c25895f10ce2348c58f4247848a2cec05e81f31636040412386bb0da21b1c58f8b230d3216b48af90f6854b02f43cf8dea848f2c0c01b81f3163600cc2f68a3519a21c6405e80f7165600d40188f0b160e091c591910f0c862c3c061836b15fe1f146f64247806e07cc58d8245167600cc2f68777153228d44d2871909d203dc59589271f221edc3e28b2715fe387c77342458e3202f427481f3163603dc5958031006600dc00481c9163e2c8c30c860f0bce28d451c89a513463e443db87c5164e2bfcb70921d16062bec587836b1fcd08fe6a88b3a83e703dc5958035006200cc01b8247164e08fc80c8b1303e62bec1528b0f059a2bfc3df837505fa2c5c310849309de288c4d18245131e37b459189d516650bf61528b0f03e62bec1668aff06ea03dc595823f20322c4c1238b270f7e00d401886310b560bf459980c91bda2c8c46f89ca854b03dc595823f1a622bfc11f8b03054a2c1c1bf8daf09910a9612380f7165608fc80c8b13164e1efc0f98afb06de43944e18cc5006a00cc19941f381ee2cac11f90191626091c5938035006200cc041863f160e2c0c1528aff06ae07ca152c7d911d107ce3df81f31bdd08fe1238b2701ee2cac01a80310066000c4a48b33161e08fc58f80290e96325458987b7054a020c2358b0715fe0d7424a42a580062ccc1238b2701ee2cac11f8b1f00521d2c64a8b130f6e16cc4a48b0f128e2c8c018803315f6189c0d98f911446268c4c7810d15fe0d7c2348b06847f252458789351676000c4a38b23123e03dc59580330d820a942dd8b130fae385c5818791160e030c11f937305823ce22ddc949161e24d459d80031666251c5918247164e03dc595803500621edc2dd8afb010611ac5838aff06ba4a2467e8dec8b7724d459d894716461b044a48b0f00062ccc1238b270eb2232457f80a5162d0a961238b270c62232458b424781ee2cac3a187cb0b76091c227878311ba0a945918bff1f3e3da4708901f019a1e5c1a893a5165d0a962dd824706fe2c3c07b8b2b01062bec1528aff0f961d0c11f8b13006200cc313898f133e114438c4783960603dc59587cb1fd6) (ReplayFast.packedGroup 6 0x232c5ea8bcd0f6e1ee45e28ba10c8e19ecb6d80a502de4bcc5df8b83107600947c48bc291ab31bc35d86c11b66318a3d3c7a70f722c123d3cbb90f4e31fa468ca0d0bcd209e0a585ab046208f23efc4db16ed1ef6277814a8f6730943d98c4e8c2330343e28c1c8b87048c026459d98522ec43e28c6c8aef4a247058d928ac72e845e287c517a9157e4438eb7009a39cc09185e089df089457e44218842209a1d2c77121821dca196c7452dae1dc2081c8c70a3602f4a3f8103065a12945e68d6b2026071c5e9432d918e51fc05e8103179a1ab486588c709de2f14196947f136e231c05e8103179a4d4c5ec8b830d5a51fc2bb88cf0a362acc8fe88f317862f54ada83790f82235c5408a7f13e2358c2af933b17820e94abb455f817a129c2af8733017a129c03580691de214062f092b702950e9633283a489df02f44638103179a1ab4a3f88cf0c8a32f4277814b26862acc280856326a647f4ada8577118e02f40818bcd26a62f64368851b15a633d46a08bd28ac735cc41e883311da07148784501817a1ab486544ef918e040c5e680bd0d5a51fc86580bd118e040c5e686ad28fe19142eb893f0ec6129c69780c500da1d7428d82a9102a502a1d2c3c7145a4b141d1432d817a18144638bc50c2a4d0c3158b8317922354468832d118e02f40818bcd28fe1ab42ed8a9117b2175c49f8763094e35b42bb8a3b019a23e4559957d177e0f1c56987050cca411c6c6432da8fe02f44638bc50c2a4d0c1ff8bd2820751fc463851b0e12040c3088625178a09de05e93430c0a231c252903b0bba39cc987962117920e940604103a8fe231c28d80bd02062f2413b832d218a23ac55243a5899a2dda196c8c70206146c2bb947f179202f49a189bd065a1b045ec8bd3057b02f43a29541101e20546ff83ff10de2d9c0f290591ce60a9c82b849f057a173c05685fe865b231c28d857728fe040c5e289bd04ee247c5e48bd30e8a5504407881510860cb45ea8937129a0e9442b8bd917a224043d785c2865b231c5e98745178a247c55c88c3017a1f0424a890117b229245a28b6720b21a2c1968962892b16543e08a9b153a392c7248891053a38b47ee881f0d22017c53443a5918e2f0c46780bd06a60de41b98f7316922e0c0778e270fc218cc7f293ff0b023552196cf731786233c1a9837906e62d245c180ef1c4e182c7f24277918e51fc13b80bc830709ac3b841038a3602f4a3f85770d7a0e943bb85e509662ddc23b85690bd2375c70388c7157226f45058bd912460cb45ea8501086212543a1904f0ac62f1429e86910f82235c27785950f82248c4808a9b153a392c724829d0026060c081882a892b231c55c80d117a2328c81b88d70efa0d4c1048495177e03341a645638d7a02f43a1904f178a461c5268d63120213be7338bd2865b02f40dc88c728fe15dc35e83a50eee375c4de8a0b17b2248c28d80bd0bca12cc5bb859d0ac639cc2778bd125722f143ef873d17420cb4a2444ef918e02f47ff84ef03fe1ef45d0459d918e2f6449185770d7a51fc28d80bd156e2b4c253855f106a16744958bd095a70f1c4638bc317b251fc2bb865d26762f04abc83f1152e27c41d0827117a61d144a24ab7817a23bc13b4a0b918e02f4524850117aa36645058e7305663ffc5e892b9178a29963ef903c949302f449d8d4b11ea27ce35a8a2c8a0324b42f284b3118e02f4280904f09de27be3e08bc48a03231c5e1892d1106179425980bd17a2328c95c9449264e2f1425287e70a022e0a277c8cf2892235c6538372874b51fc46389b70a3651fc2bb86bd153202f4277850914a227cc46389ef078e0f745168bc1094e1ad42af8d4b0b122f6449191eb1202198c42183a504e2204c5e949efa8fe15dc54c80bd09de142452888c713de2f54524892d178a413c5e8814123022f62524c8c717aa24b48c3868b219513be2bb84ef0d1624c454c86bd28fe231c28d89bd14ca282c5ec8a4912012996277853d0aee1a444de947f118e146c05e8bd514ca2f14552cbd314df12943a28a43038d15b62b685691cb5299654c85770d7a51fc463851b14ca15b495a8f5b17b22f4c6ff8bd094cb294400981ab0f822ae4539851b0f4229264218bd314471d144074563918e432a277c93114a215dc35e947f118e146c38f871b036614ec2b184ef17052126253883d0abd13be4988a510d7a1c6c2c48a3f0cd604dc46384ef109226dc05e8e7308622a645288a2317b255dc99d84a70441288e05e8e730862282c5ea9151178a129432482210bc2284e0bb83e690930adc1548bd30e8a2052277c8c714a224c438f81a315721c6c2c481b124222a6405e8a13052a20fc27785e714de2f646cc8bd522a22f14252904f0c924c3c5e88ca30296212464d8e5b09662dda509ce7313fa35cc03684a70abd27f6062817c92c724b4716862512c527be0dc80bc93ab23f405e88432d5a31d46858c730e96052c74649c383561c624d9c1b306f246b47304577918e146c4de89b328fe02f42d686a30d0e04dc34086bb20d223cc4e184a70abe467496893c50aee418c31986fe938700245ec80bd0d4623cc48f8bfd078e515c99d8bc32aee2f041f89000937b231ca3f89b790522f4a4d9c8c71795267e3a1927c93330a1c64349438fce1cf4047d013011d19f6189867d0021032e06580292819)) (q (ReplayFast.packedGroup 6 0x1d605e840b00ea39cc08180270d6e146c9768c8680eb247c081802717ae102c3cf851b017a01d447c83c726760f7435384a71092307c631876b0ee6162445d87470e9207ac2ef85d7016e03043028733173a31bc1b581b3064a278472487230cbe1c9203ac40b0f3e146c03a87452dae40ba03ac103190e009e205879f017a13e40138647073a404c81d88eb0e79009e20584f9216e02f4b7080a50f3e37ac001872d05f600942ac802701b201dc4148287005228cc7b78a99153e279c4b8826100ea18149a486db0c1e2bea03ac0bd0f3e37ac17d8025004e036420584f9216e5b842ac872d000601dc414828714662a7c4b88261153a392454b89f115321ddc4f380a500523dbc027866300ea0e0c28682398e8636e4167970a80ef009c06c80bd0f3e37ac20584f9216e0bec2ac80250e5a5b8405280030a360ec47b7909d15322a5c54e8a9f13ce1ddc4f88e4912e2098403b86db15f6183c3314077817a5b849a4860500ea14343a18d970c4501d63d5807718a5009e43d80bd0f3e37ac20584f9216e0bec2ac80250e5a5b8402780a50006146c1d88f6f15fa0a1c013890104be0e0c189934915322a74b85938d0c0a27743bb8e4917a6088c286814b22321d1c03a8ae511f24cec25385df016e273c1b58b93171641049948b9080eb0c4c6b9883f11da01d404091ae804f000c28d879f08162bf414382fb017a37ac27c80a507623dbc43d90b70ab2009439696e1009e0c4438e88e715322a6c4f38e4b15f611ac65c80271176052c3de81fb0eda20641b74027817a0c8c0138d7311d64192013c323017a2bfc01385d70e1a1dca013c743117a129c3b0933b11f239cc5808239004e0422580d4fb2c092bfe05e876b1182127c51d4afd817a1d14414876b1a82127c0a582e6876302f42d686a3005241a434383ff07624162188c0bd0f3e37ac20584f9216e0bec2ac80252dc202947b7871d15320c444f38afa86231e7c20584f905f6009405e8deb216e15640528f6f0e3a2a7c4b88a9d1c922a64b7082ed0e5a0c44235471da16e02f405280032212567c3a187bd105239bc3b54311817a102cb708605133a00043bb80030f3e37ac05290b715a63dbc01283110e3a1d1441490410ed628f42e28e6e88d72efc2358bc8862302f43cf8deb014a3dbc20590b70ab20c4257dcb9318962f9c06d936095a7544c2094311881642dc00180bd0f3e37ac30296e1062121ee05e879f1bd6102c27c90b705f61564012872d2dc2029400188e127f23f2c06786051ede567c54c8a97153a2a7c4f389f11c9225c45bd86639ede156401280d90ce21b6c7558fc91ec22af413094b11672198c8c342fb881613e439690b7017a5b84052879f1bd6000c004893502de3f2c47180cf16f618141a980d90d122af45498af3010e22e443d87430f7a2304b408fa304122b4c17d8f6518b23f24332c9e50cca45e2579c6ff0022535448c4ae59ce6173c7424ad38c0a2a4c5f6893307d62b4c89f8a6c95a73c945024a9395262efa55ecbd52a9e104a55bca6917d92a96748872294d3181441c89eb13165532396d0b7017a5b84052879f1bd6000c5c48c15183a30441cd8c0d0c4e1eac60c87430f7a1cb401289351182238c0678b7b2d020d4c5ee8fa301b646546e7472d817a5b845c494e50e5a0bb45ee80db1b9e28e43bb89ed15320ccc4808209214113e605e879f0006102c27c8949073a3fac470851f0e86217442984a70b9e167651688f689f302f43cf8deb0006102c27c804d07ea147c2ce85630e861c0414380290c2226f493d8dad11ce247c49a885d004a3dbc42989010b8a2a7c4b88e6f141703641f88e01173526f60018743017a37ac02683f5071e209c4de863110ba0ce446049bd8e8602f44708969093e3a02308c611174d13e605e879f1bd6000c205864b116e006c669816f06a600942ac84f90bc626dc28f859d0e861c04363885d050e567c1048a9b1c960a8c70689bd174d26de05e864b000612941fa812312cf17842ee8e73261e052a27cc40b136e02f43cf8deb0006259c27c801b18222e9c26389bd8f8a30324dbc79f017a192c0b780250006006c45b85630d960d024b3c01b0f3e22dc5d18be30f8a131c5ef44f9817a1e7c6f5864b02de15640128cd306a6000c00d840b07ee13e427487c50a3e2eb43a187011b36356c1438e211bb21e4410480d1124716e47a18d1289f302f420584f90006006c80886cb184913e6001879f017a37ac20584c7061230ba263c4f907e9102e3cf81030a3602f4a6280031bd6248c4888c67179e102c4ef8bb3157a191c3d6816f11c2239c6398025123e25241a98d59290e26dc0808b01041631342d58d0684170fdc4888add0a3602f436389670f22383454c8a97153e037c105877713ee25c426390a30892110c2f280d903460f1c38a8ecb18b619ac63a81372c0239cc4fe801c936f000c205879f017a277c32388e11292356448f816f004a248c4888bb30f5a31cc4738bcf1bd6319c56e804d172a43bc1c782c118b63e1c41d86530c2603644ea9175153a2a7c72489710e39102e05e879f1bd6248c6338911014a20ec4958c2b0f561654639847109de2e54027820517d2569c6338c1712fe24cc0d98025081600247c3492b817a37ac323867b2db602340b78be9172a25244bf8024924702f43cf8deb0006) (ReplayFast.packedGroup 6 0x247c05e8deb02de298401285ab0b5a16bc45d80030eea20ec1c7801b02c2316c5f48c1717662f3ca438c670aee082c10484e91f450586001801b004a02f40a588cb17861c145d0890505e22a7c5e989710b62110c2f083c71ca1054e470894902de009405e85ab029637ac23884ef107624ac4658bcd025311ac5e14127817a01d4473835311c2252448f8deb02de298401285ab029622ec05880030a36049c094823d0412077c40a82872b3e2a644f3831d1bb2364c38288cb182d04a605e85c911f20f1c473835311c2252448f816f004a16ac2d6814b117e22ec00184a10b424cecb87859101b219c47db8a99152e279c4f88109074209c440a4127817a1724470894902de16bc0a588bf1176000c8c4855b11da04a4b86812682530b6c14582ab1081049e05e814b117e3edc470894911ce0e3c00185ab10762224476881906a6247c6f5816f14c200942d685af117603643388f4515322a5c54d89e713e2392c0848cc110d602240dd89fd026e0e9c13881e91dde0824421832f1d9e594c5ee410997da0a4c2dc40b180ea000c28d80bd0e860ec405884a5093e05f409388bf029616ac2e2823d0f7a08bc0ef816f11c2239c10481d7151e009448f894906a61db4143859111da2a7c752810912e2376454180d8824f02f43a180b1094a127c0be84a700ea2304093864b0252510c3544129817a1294b7080510c96238439f849f0e8637ac35b8e730baa23ac3c280ad188a241c0a980892889049e05e87430162129424f817d00ea049c35b8e730b9e35cc47088e70eda25240ff838e824f02f405884a70e8601d4354812712922882093c0bd0e8602c4252849f02fa01d409380a5071e36b2093c51b017a1d0c05884a5093e05f417684a70d52058403a8e6f01b223041d88deb00063e8c55e820903c2412c2ed86051526070c40c8829024e091c0948fc914d20a645c48eff182504a61cd893307d620e43328c58824f000c14380d90c0a2a4c55e82ed004e04a449a88f70d122bcc1e3817f024e15ac1cd867907d620e455d89e913d60bac1778e4b134216ec44880010a76132a093c605004e3f2414c830d1712304c6068bdd1b16049c900430d85da2ada14cc2ed182229a45f141c3817a129c3548067076223cc97f8879123e04a60128f6f1af902c628d807507621d0c05e8deb0006009c3b592610ede20646b9883d105239cc14392330252070c84a88c10bbe2cb40588bbd018a18145bb968111ee12ccace891f126a00947b7890115322a6c4f387771c962bec2f284bf1b1630920e1c743117e052c2d781fb03ae3e8c56b86cb195e0e3a094c0bd1bd6000c45b8129104e22d42f841299abe02f445b874324c239cc00190951d025bb40278b771fb20c4426c83830456405203ac103298a1d0c03a9080824f392c51a4075820601d460f94c50e862f5c01380bd094a129c24f817d17e204a42ea85cd0d522304737806702ee412c604905911f223dc0f081db07922064419891f024e1e5c6458bbb10860bc45758e6d1b8105f64138e808253040ca6280bd094e1d0c09486a9094a30cc03a8c1f17ae009c5f88ca102fa22fc0a585ad0b56171411e87bd18c63154104822f03be075c5dd90830eda322c40c913b05e2323c0e1933b1642229c4f491f118dd070e14c891f02561a243768e5e82fb040c5f88129298a02f42528c33093e129c03a8c1f0e862f5c01388c11cde176c60483eb02fa07840ed879728961e647d190830eda210c254863319162064637812b173a362c736907c82fb040ca6280bd1cde4dbc08194c5017a129c3a186a900ce146c3b489a88253040ca6280bd094a30cc24f84a7091a01d460f874317ae009c35b8e730d5a17242e78d7318de23047378e810eda25ac3c28c0917e207fc48f80ad07d62eec1c88c4500a204c42598b9d1a6a41f48b6906e80eb040ca6287430a3602f455980750b56453467b87df1d0202c42538a2d02521a8c35b8e730baa173c6b9876d0f0a29240ff82ad015a01442fe8cf902fa14947e9417d872a119a094c1030cd102c605e876b24c21dbc6b98e7303b6368a03ac103298a1d0c05e80750162127c0948e808163040ca628743210101d6a62874317ae02f45f880b100ea1294253849f0b9a17547d186a92556412a03acab3130202f40dc876b24c235cc73980c507ca01d447b40b197e253145598981017a06e43a18bd70162052c094876b24c21dbc6b98e7303f6075c1f285e110ba23dc3248075923e24ec03a4129817a129c2e48a2d0cd102c65f894c50e862f5c05e88c1025202c40f081db1bca3e8a094c0bd093e5a043b585df11d62dea058c743118202f451d80b118120c342ef84a7145a0c3409488f91ae6070c0be430d956631bc05e81b919161d0c34586b50d6e35cc827896b149230cc48f8c8f0b2a057e1fe924082532acc4c08c550e8602f45ce8b1d06b2036c6e78a3913da0ccc3978209191e3e8c49d84a51d6e270203acc55191e2e7406d8d77181241e4a1540278206102c013907900e9049e1128019017a1adc2778ac90f2e16ac7408cf7061a21f404382cf08da099c02781270252057a186c5ab127621d4186956909f318cc02b4311817a052c77392a91d0101d60138103081601d417dc0bd00ef3f2c64340758206009c20585930206009c03a840b0f3e146c3b696d7190d))) (q (q (ReplayFast.packedGroup 6 0xac421c90590d161adc73986ad0b924bb46378e81067630242ca815f17e110e6516933b183e30241f9c3f114363eaa158c0bd241a171447c8b671181081603a80bd0f961f6423582b10c0a236432186310c96465c41d83950fa62ab435e82051de622740fb420580ea1f2c3e881610fae5b1405e82b10c86465c2ca877508d615ac49986311076192c46c87d908ba19745568ef304b2009421c8204856301d43e587d72d8a1f440b087d908ba1dd4235856b05e2009c28d80bd0956155c4729197123e24d401282b107e6020c41d859509b21f4c42f884303821d2c40788eb105e3304062929c89b302f42d686a3005256543a58e8c8873232c17880270a36217c4ea80d929de3eac7d98d8e87e711740b080bd21de08143e988cb0d8230ac5ca85950c4e194c0d980d90e4627545298e4b21d90ac64728935004a155c8cb816108ba0bc402880bd063a077415883f303ee43bc08a88cb0fa616ac6158b952512237c54e43f391ca24d401283f7123e155c8cb80bd08724a2448187d307e6070221cc3f715322a7c4f389712636429422442b191ca24d401283f7123e0bc406c82b10fa64a245848a99153e279c4b88f23214611240688439170512ae03a87cb0a3611ac46d84ab117a22fc3ec87d709b20e3c2868aac8ad73fc42afc8cb178514966158c171266459473690ec8a1b02f45ab8ef31c2a3304adc83e689b322fc05e8385019a0c4c5568b5719ea2b440bb929a895701d43e580bd11b611ac3ec87d709561e24556874b16ae3bcc66f91192e1e33d40f482810b62284c94e44ab80ea1f2c05e88db2be211ac3ec87d10fae0e3c25584d90b5e143447988f7231217840bb8cc11559143605e814b10761f4c22e81610d161ab42d89197050e30bc3068c1a89b302f4460942f0e9a285406084bfa4ba1ad42ed44ab817a16ac3c388c088d701d43e5846a895302f447a89f311e511b695b80a888d7078405e440b8cb2321a158c0bd0d4656520a9c15317cd034e3a180d30179049e04580872b7d034e42e80b1894a191c2af8ad680eb01d405e80b1024e034c08e81e1a6be2ab20b0cbd51196244208ec0bd1bd6465c084883b022a238c223804f023a0d4c18e8003071e13bc9ab81e111ee0adc158820902c20e56b3380288563285c13441e1863a02f43518e7302c20ac4935411d86a60c7405e88f311ea1ad43518e73145a058415982af24d60e3a08ac83b232e0c7449a8949004a04a4465897f172904267f580a51b5a03964a4838e81a702f403a8deb0162465c09380d30006146c325873f19a605bc4708353004a538c0848d070526045435a86a31ce61f4c36080e51182356c78e84db0956326c08e81e12a3a248a08acd07017a192c91985db11f204542ff84db018212aca17831919e90a4e68380bd0c9623ac91985db2312045426d85fe821302f403a8deb00061cfc325816f29c60094669835311c211c40589197024e034c013883b0d8e0394460829902120a4c186c8eb28863302149c02700ea02c409380d3017a1cfc325816f11c2334c1a98deb0006538c012919710761b1c07288c108e20a6428d829302121f4c37e801b0206203caa0881510864ab40088b670b221e6447c8a99152e2a6c54f84b30d1639cc3bb89f71c9625c4335829529ee17bc190813701b219c421380d1043e14fc83981a10b66068c5338721103e223446584491785042605e8471196e192c0b780251bd6465c41d86c700061cfca718cd306a6006c18e82872a06567c2598a9915362a7c4f387771c9625c42f2860f185e133c51d80d902120b3c93c832110322f4c18688cb078e305c8b28bb286433b3c44983119196521a186c8f9057239ca072c025017a11c4325831d117a1d3c3a6874b0182080c014959f0bb62a6454b868b1ce623bc47589e713ee0c3406c8b010fa619ac09b867f01ca02d2186cfa701a202d409b866b0fa50bbe5158c528533022c46092ad28950a4e3518ce084172e3c6088da51849049e06980752e22357c05e88b7016237ac001851b232e070c026812705823fac318893521de009410288cb1222305c5ca8bb3290e30ac62d88df161229e406c89d521d908165e78bd517862e0c5d08bc517961b043ac4127817a01d405888b701a65c440e18deb232e357c001851b024e2f3c5ea8bc319562e0c5d0875905e22f14323816f21de00945e58b0901b23a343a58bd2838708149b6804e824f02f46f59197119624446af8c17126622dc5ca8003176601f43238c2b11be272c504843b064200f203ecd5f1222521c5d980bd116e013441d8deb232e2e543098c171266000c013851b02de43bc0128f6f18b62c2406c89d510be24042c48595153230ac3bb807c81a702c405e80751bd6000c45d814b0b56034c45b8d5f104e22d41188da91076191c2238797289612cc0b7891f10860094530890115322a7c3bb89710bca17bc0688ec907d256dc8cb861317362e0a069c0bd0b5616b405880751bd6049c323864b047a0824069935f1aca0d4c41d831d18d605860b088cb17963bfc5c14161972a37f40dd40d3817a16ac03a81270c8e08f410487bd0c9616b40588deb19220e3c06988e3119624d44888f8717d2305c706802482a72fa45ee8bef170a2e8c33c875917bd049e058807502a6049c0b041bb98b647dc5f4416182a6239c1a988e11292) (ReplayFast.packedGroup 6 0x247c15f802500060bbc28d83b1017a10e47b7807522122a6c7258a991c0e239c1a9802708c2131a27ac7452a8220548178afd16bd131e03a8a990eee3c3403b82871836131c4748bea898f131c5f18bdf17ca41b45c244c79532279c1fb968688c323844a4891f017a10e400191f900362a3c1438c6b18a2447c21a8c2e889b02f49b488ed11c110e63568643128e37ac9399369214d0bbe03b800300ea02f4177831b065a048403b8003017a01d428d82ef065a006c85c831b0c6216ac05282bf004a0ec401389db0872071c91985dd165a0a1c7398d73261e03043a38b7709ae23043b884b32d022b0c15984411a2603440768b0b002232941f495db15322a6c4f38e071c964e549b04441a2e21c0a21cc2bf00ee02f403a851b05de0cb44ed800321720c6c31885ab014a00941d8849f222a03b4b17874919e60c640f280d90ce210e42208e390d76161481a8817238911060018441238a576a21cc70324450cb618d86310b56482c084955b222a48bc2d4431b814a000c50783f5098e0132177c0bd014a000c1778ad7141e4dcc1fa42ef817a16acb7686311a9e029402882bd11ca251c0c99156857f01dc05e81c9126a3f2c15f8c6a857b0af424f8bf8857f01dc49a8269000602f47e5828716f603641ce82050392146c1d88075057e20649bc910107d20bcc34480cf1f2e0c6c177832d18ba1af4627431b80ee0a1c03a802706360cb48148c53246e30c2196cc2f0b2a573c52e8c50863730b45e887e918fd0bce0e49101126a000c579902b11710afe03b893504d20f1c05e8fcb16f603641ce82050392146c1d88075004e23cc3458102857b16ac5fc96ed1a2909b61518bee82bf4794689410380060a1c62f8c2f190a31f4ae7810318a21af43078e5c8207306c63e8003190a02f405286312aea2edc7ca8637173101de03a81030a3602f4640815f18c6531403b826d14c6262c15e8c870e8a20a4aa08a6f20b220549a98c3316ce31bc99482be840b24ec10242bd8206321c0818077298a02f435b8d731492307c3568c6f1ce61a2c1368a631c92057c631851b1f9629bca8e89371866052c645917d057a3152136c26d02060bcc64342fbaa0a1782179c103298a146c05e8745105253dc73982f284db01dc08194c500ea3204013851b017a09b417d88eb190e1d141968a6f101e17246198843057a5232179c103298a20a4179905885f7040c13694c50cd2040c4768c8705e7040ca6280751902009c28d80bd0e8a5504537880f102a30cc4218b67086a0afe5a28c5484db040c17d94c484d302f447a831b11ed081605e8181949235cc35b8a20824b03341a840778206531405e8077123e04646b9883d10661adc2ce95b48233247c05e88f309521ab4ad940778206323c5eb94c502be318c03a8c81004e146c05e8077177604646198125040a46f462a85ab030209a46758a9b1202235435691fd0c5a322c2eb84a7087109a605e85ab02062eeca6280751902009c28d8e130ef61df45f884b304122ddc71396ed019a03d45738351089a0e5a0c0c0bd020601d464081191866323c013815f18c6146ca6280771776049410291bd18aa16ac5eb88f511f21a2c3568c6f03021b040dc8901183e437454c846b1c0e2fc43bd877d09660824b768b771c4e03d406693b8824b040c83c94c48233040c03b94c50a3602f425281c7190d01de08194c50a3602f483c807714de321a03bc103186613d46478bd7298a057c631807519022bb4013851b017a08148de8c550b5601dc55991fd16fe18b460f8c8b02ee3bc414a83df18120fc49bf9653027a04fc09d8ebd15322a6c2b484771c0e392c10a853f0a76224203bc103298a13d405e811911de01da08cc51b020601d464094c5191e0814013815f18c631bc36089011532381c3be8a9b1c9630cc27a823b15da23cc08c87e11916255c0c0859512f210c429e8691053a0afc1794119804e040c03a8c8102be318c36089011532381c3be8209017a30cc8de8c550b56531408c8c1f145a118423184a704da175c2ef8125009d0466081815f18c61b046198bd7298a01d464080270a3602f48de890118aa2a6454e85ab1c0e39243bd877d0966082408c8269094e21242eb85890c0a18cc39181b3173909a605e85ab267601b460481770ca635d43198b9c823302f415982af1e6e09a40278119139913d608194c502be318c03a8c81017a155c61985930d161adc73986ad1ae607fc47a81810fc24dba0c0c0270206323c63786c109ea322c4ab88450b2a257421889010e422a6454b8a9b1c0e27dc725877d0cd625e40c08163057e18822c9c1030cd253122abc103298a02f4334850d8fce1adc6b9873c879b0f3409d905f088913660a585de895b211468f44ab8df24b52235c2130aed102e20580bc867716ac85f42b18e8e039c2564205990e210c511415f8206531428d80bd0b5a1a8c34086bb0d0e040c0048c8f00ea36d401393f9123e057c2ed85df0e5612942538c6f1866081440c8829106656ac4cc86af1915081605e86a3130a05b42c986a882bf16b435186872a2a05ac3538d7317f901d6081851b00ea0814a6287cf02be318c2ec81c72819057e08182050cba321c081820500ea53143e48c8b0f9e2eec3e68c330e862f5c28d80bd10523f2c0e388151bfe203caa0891f094e127c64788430f16)) (q (ReplayFast.packedGroup 6 0xa7c3d240079266009c05e88cb15722f4481b8851058a2a6454d8a9f1c0e392c3bd820d1d8a3704259856908ee147440e8e27144e20ec655800700be016c06e81a50272062a190c31d082a232c47d42ef80ea01dc081805d0006006c05e864b014a50748b4883b2d8a247c49a8947004a465c03e94eb2c7a0afe4658c7280bb01dc081800302c202f403b915504da4d7c0818075004e01741f49197051a01f44998025126a4c1448c8ef316ae210c43886bb01b20f1c5a083ed07de20ec15f88cb17062f440d98613246e15b472d96c50bce11dc0468a0d08ba1dfc28e82f110365bf215fc07500ee040c13680bd22aa01748cb807d004a0fa449a8919260a21c45a0883b26be0a3477980d907de0fb45ab83c70d76210c4998027179e31cc5ca923706d606cc30996c50ada396c04685e708ee521c50696fd0a7e147203ec10300ee02f4136935f051a0fa40018075004e23f449380fb1de60fec1fc83f7063a0c4c79a8f131ce618d43e986c1057e31ccb5689011532381c3be877b041212cc1a488db11ba0e0c03e85ab1ed50afe493802711962f4481b890115322a6c7038e4b0ef63b142b4847711a21472146c55f182d03ee06c94ef07e2157a050c627041501ce3098a3c80bb02f403b9155020601d4a96807701420a3405e826d26be040c0018075004e146c8cb80fb072a3bcc5ab87d301b20f1c67a805d058a00949828919264221c44378b410022168c7a5883b057e066440c807311e6232c3458e7317862e0c50f8517055248dc18e88152d8a3e6c938949d26e61742162c927120501760138a99152e381c4f8877d0ef60e841d1856908ee0b140ea813f027a179c506860700ba1472146c843108a4c1401240fb8206465c03b80bd123e24d401280fb014a20ec08a963d26da5b1207dc077126a0094422891f12062a7c4b88a9b1c9602f4136935f0206009c22e8321089a232c03940a180ee02f4136935f0206009c17780a1123e24d44a38025232e21144818a9b1c960c846c580a52d8a4db408a40a185de01dc05e826d26be040c0018075004e0e5405080fb004a538c4228903057e2a6c0528e4b064103ee08180bd00ee02848cb826d16ae3bcc1ca935f000601d4013851b079a22e41e99379198220c40308af302ee022ca5780fb102e22ec3a885db0bbe191c8c440fb878e03641388b6716e60a341d080fb13e236c4501845d089a232c3988c16889b29ac5e143d392a24bf21e6c0bd1086244c0af82be85df01dc05e826d26be040c00180750a36206403988cb17862e0c17780a11de62d5c4799197210a1a2c73982a910260ec443789130842057c18e883b195638f21d8d53708550bbe5c18003017a247c49a8947004a465c4228903153e25c486f845d014a04549b694ea80e714fc03b80bd04da4d7c0818003004e2b745e78c17172a0dac177891f126a251c01296ad232e240c54c8a9f1c0e25c43bd83d3053e01ca177cbcf017a4d7c60b8b9506d62b7440c839501423bcc47987d3232e0364739893303660f3414a8782857f02f40b087d31076465c35e82ef119631cc60b8b95126648dc15f8c2a85df465c05e8a1f17862e0c5e892372d8a0afe046845d231e0c82136caad020701dc0018075004e146c05e83b1057e009417784391ede040c134891f1292113414384a92b562a6c725826d103223ac65a8329894a2b5c84a87e32296178480985c284db01dc15f8025020609a448f800305de01d428d83b1017a10e47b7844d2b562a7c4b88a9b1c962a6470389c7129212a447c868b1ce60a5413688e7065214341fa89b700990ca603b802500ea3dbcad58a9d1c922a647038287004e306c29e8c85185e4544628426d80ee0a1c48f8075004e1f8c3f288db17a614f41368bb918a630c41948c7e84db01d460d8077050e009c28d80bd223e1dec3be8bb709660824109836905e243b4276821116ee09b444b8ae306920fa43d2444d84d2252448f83b1017a10e47b7802500061d144148a6f20b20f6c407881509ea1adc73980891086160c14082830fca236446d81cd12022ddc0a580d900a22a6454f86c51e92279c4b8841515a6493c6bd8afb0e62128a081c2ef057e146c03b83b1017a10e47b7800300ea040c2268461095220a427a44a9a9c602f403b86470c9618147b7802500ea1482230c94908c1113605e86470c0a10e401280030fca23645bd8fcb01b22f4c642844d08c34f4c254444da9c640d454c8a9f0eee25c42cc90a31835040e1e382ef057e146c03b83b1017a10e47b78025089a11843f281030e8a3f2c9af9541038e203c40a891f11b6129c421827116ce240499d9119152e03644f88d890ce20e82081c07708c21f8c1e382ef057e146c1d880bd08723dbc012800300ea009c14384c70d161ad44778a2d2676538c06c90351532381c081853c898f000c3f180bd08722f4c14387e5089a0f1c0128dc911e6538c46d95ab15322a6c54f8e071c9625c460d853d098e006c88f877d176e0824109836921460bc413680d908860fa49b544c7800602f4505933b07c2129c28085d688c301dc22682ef057e146c1d880bd08723dbc012800300ea009c470891f129223bc27a8287098e56ac5e9846115322a7c9a488b71c0e25c460d853d14164cec25385d711761daa29ed56b1895131e84a88bb00b1118603b88e11292) (ReplayFast.packedGroup 6 0x2e4454c91f929921ddc302895a8173233c1348c13062a00941d2832707ee0dac05c8c5d01220f6c4948845059a240c59c84fb17950dae13483e506d631721f2d6d104d20c5401283a507b71dd46098baf064e233c048800312a610521d2c315004a09a460988cf17ca02444948f75184e0f9462483a507b6445c74e8f6f1c3a31721edcbe5019e09a41ed8c5d0f9626f493d43db862a00945f280cf175e233c0488f75184e09a46098929108a0f6c06c85f718b2260c62f43e597960f9462e87cb1fd622ba1f2c00317ca033c18a8f752046018c143802504d2304c467809112522ebc1ed83f301b10f6e5c88be5019e3dd461388cf01222ebc1348c13186e2dec99b8c59203a1a2c84f43a58c0a185c7ca8b9086d734f431f8e9c862b317c0e4810480fb19d42e0807c86130c2473f4265922e0994407430999f2477a134c8cf04d102e63e580b88607135c1ed426998c6118413442978392000c20889d31a9a4c148da8b410bea0b7418141d98b2a046203ed10d122a01f448c4119acfa4ae2082cfcb124900e62458a3a806b022c04386fe805b526437094e0802b00540168104802b00d47e5891f1052413c0828949002a231c01c8bd917962f34360836b117e052c41387891a1e16c482c4015991e31bc63186c1002900d6414904f0d463cac082803528ae169c25393a2820b20a48278743023204143e58623000613d4a6c8701061248242778bfd093a02ca08cc8290e861ab482c811900d6019c1ef82b305525a2c4cf849f1289046635690590e0e10e47e588290e860a5c3e781d9205e1dac46381fb094e127c08c814b177a45bc21142978d5a416438384391f96247c414904f0e860a5c3cf83ed074a267c253831526760464463850917b22f145e58bc917821b4430a83e521390fb63cf86ad20b21c1c21c8fcb123e20a43b38ac322ce204418a884307da231c08ccc631916046464743ed97ae2f645e28bcb179246dc8ba83e59ace512214bc8290e8640bc5478ac30b5a204479582971c5d076635690591052413c7e587430f9e40bc3b581fb094e127c0a5933b177a05f449f87b505a6181439584231d550416414904f1f961d0c4ab87c92106215c514880f03b22b0c15392c9029639cc0fa810516bd00e64638829209e2f145df8743006a439c5ea8bcd0f82189401c8a991bae52043e7902f0ed607fc2538e73079b28b482c4039918e233c8738bcd17aa2f644148039178250ac4c48e7317964f043608843248900e68738bcd07fa32ec6c8884317961a8c01c9456806b1d0c6a98034823341641e3865d11fa20a408c8745017a00b418a8c550da200546408141153227741d88c33094a190452190570bc22eec0f580b717ae437419243b1908a46e218ac745017a16ac874862d02ee175c6b68ef1094e0aa44a241058e8602f447c933b07be0f8425388350bae1dac3b885df28561f3c1008645256d00563a1865d11fa001c05e8015020a3024414811906d62fc41fe8f4115322a5c4ee89f113ee199c3459059078e0e841388811102a15fc904876b0ee2177c5eb87cf03d602dc1b28324820b00540828b9d0e8623f400380bd1052046418a868b1ce6199c9e089f710863e9218ac0bd20b20ec41ef83e10c8a3bc200ac105173a197447e80bd029600541458bd7105216c408c8c47267e41641d896c9094e07ac0fd83c707ba191454c8bbb21ba17844ee82fd816e0c9200ac0bd0b5620a482780150f7a2a3a00ac0bd029616c482c8bd71052413c47e81191f9630242d587430f921f3c6458bbb21c2307c55983e5145a11942298463193a1bf400a84a70ee2071c0ec8523106e0b8442181a101a237a2082c65d11fa02f408088291f9604648278105117e052c2d585b11dee416417e8dc70462209c03b8d0f0f9e0e5a17ec0bd029616c482c8829209e30cc99f914f2d920f740f581fb0f922a6460f8bbb1916271c21d410591fa197441481190e86001c05e8105062a31bc1d8868b0d6e39cc33392ed090e27dc9338a4f05f90ec641480bd2856416441a933a862b20a43a186ad20b233dc1d7933b243228ea082c8fd10520464080836b17e22f5c05e904f18120c546bb8f411a6a041454f802d12e229b460f436b90521d0c00380bd2dda3a0424f876b0ee21f3c1008ac300ce0acc408801d10861a2c8f04315981223f432e810117ae20a408c8743000e02f45f88dc706b20ff47a08cf715322a5cb4a89e713e227dc032866704121a2c4e49059078e0e841388815128a4824034846d0bbd0bf63e487cd19163fbc61942efa0e626b40d740359066253441a87c9145a297c01a42c592923e02136ce8b1c164dfa039c073147a183c5c541a59c9633ac9c9418b8dee445209ccf411fda3e9a081c45d232e5b1414685f702c103768f6918680fb0ec4437842080ef0c5417e4075893e361a02fc63122ad017606680f515cd016e25285150a3215d4938914b25e9001e03b8075017a000c081826d26be017400d82ef000e07244a396a1004f0c840124007820601d403b826d00ba0bbc22e80bd26be0a34001801b232e24cc00389351de62d5c7cb80d9078e0c7455f8f85057d001e03b800300ba006c08180bd04da4d7c03a828d12660bbc22e82f1004e009403e8321000e2b745e78c732d5a0da41628a9915362a7c7038e4b12e21df444b8dc10422))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a2090c33507ba0b0a01fc69b0f9613147804027804e121c4a3865111ca0e2c1d88121007e0a32090c9470ca223941c580030d3a00a486a8da7214e33d466081c50e761d0436f80c6807f000c00d81c9004a24a41d88495128e1944472838b06a6445c09080f90f3e45a402e84a9007e466c143881918a2347c5db44a9839201740128929128e19c44658ba117920bc45e987f1239a0f1c92143b1928e1944472838b222e0724001812122d2006c01286b30cee34f44c180d918a2017420a8c1b0da224a48708ba907622ed224ac9470ca223941c581c9000604848b4801b004a2ecc60b8bcf1252125406c90e1017a57c427e4495807e31d2013c947000622543268d6f11ca1f8c3f784870716445c00d80030392009a243d155017909064218241050d11de111884e841f21341078dd885830b047238e190fae1ca2236cb871f4d119e3238eda88cb3f8c65486bb0966587c48044638c421c8a230ca51149a1ddc6b18a77262e45d222dc99b15362402229c5ab094a1b5a194c64706511136299881285ab0b54833423783ae08da220c043131d10ee43a8feb16821e2c9b8428f810e107c14742ffab361d0c3e59124846b1d143e5886927e21fcc4d78e631e324bac4078acf102e4d6c97d82ff046910e60b68b0a881f31a41ea8c4e87b72ec41ea8bac816720a405943d58d8e1af4012800900b901f603e8c50870f3f446c58ba8860330a456d8c68826316b4351801d029e44f46e88566823f0e1c1808f8b123e4d7c08f8d4303720f541ed840f17aa230c098440f83724d7c7c58d43023e0c041c383d5118e0f6e48f8aed18de322c6198bd719022e7463186c10b2a21144ae89010d221a3c54d8e4b1b160a742d98a671196207a1ead35f037236d421194c6870f19649af9470860319649af81b91b0a51c40dc80b91a864d7c1808bd7179a2f145e88bc919560f52180c1b901720c049af88cb070e0f6c4638c3287b73e2c48f935f0372231c62a8c79249a108c6da8c62870f4d7c4638c808603350c9af81b91a6a02e464e4131918e2ae45e68bc5179640dc31286c1092a240208fd35f03721e7c21187ba82234bac2708583101d02e62d58f8b0cb2350c319830d0172047c0988e730d6a1a8c477838702220c021c3c28329ee2514975852d088238e205ccf8b0b5618cc18686591a864d7c05c942b07ba39cc35a86a307de0a0c1c38a3b018258bc1de845b08ae04ba1c3c6330b56125c2668751037a4134b1184410de2144205cc63301710c0632c935f298e00543fc842282633e2c2d5830d26be23e42eb8a2d094e531a088c5ab023e044447c85d70bb628b424d854d018220540f288c082230e1c2d5811f087219646a18f8b1ce61ad41f788ef060204c42ea80c1037a0f6c008870328e65504b2e92eb022218021edcdf3081e5a520dec4d71db104c61c385ab209a06f4098847919525a52098d62f128a09f40088ddf0bf9047e3a287510ea6030425f8c9a817310e46a180b9070e012c1ed8cc108760fbc08f8751018258bc098443b803a4474516411f8d6a0fbcb11811f209a04c424b962e823f030426685d081734d7c32c85ab1f16350ca6390c50e8a20a453784a527ba1adc73983ef11de1dc489a8967193602e41568ac30a5a14449898123023e21fca39846687b703141ed44398d461a94aca801d0a5228b2211c6591a864d7c3a28829205e1dac253849f145a291c4a29059054e39ca208c615185d0fee81b917487f31adc002427f8d6a39cc351933b254e09fa1f9c4a515ea056645d815887df1ad473986a30502311a1f6c91f1a550f9645d85da87b70e1c70243a5919e0e920c6c0cb03e504ce0c6819502650e964638b1886ff5afc3fa8f7c85870dfc161840516c64eb21b5c3130e96355c88c883104620a2c94a430398023ecc6a342b18c3e124c47f40458b2a183c25e872312de13c40d5804512ee16fa0c5d23303163ab20e1c8b52e22070a134c38d19a5017602e87d281731204181405d817201744a48c1284af01ec31f934900a2064c12b411ba6e6016a02ec0b900ba24d401240b18e921d0c158409195864af202ec0b9128e31644678091179602c41668baf02360c5c613844f21da29ec4b890a301b20c8c1348c5d12a62f94746874700ba03d446e93fe862f0c6c05e42698e8602c4166811b175e2f2c05c894718b2233c0488c27089e43b44608a7b12e2428c06c8e8d0c5228ea08dc003119e0244143884518ba1f2c54740b1800609a462e87430f9602c442182871e3220a42d040b184d231743e5874311fa02e44a38f6f18922f2c62c8003119e024421880b1062e0e348fc94c908e218141d28d03194e08ac1b58583023640521d2c43117ca39c41aa930322222a6425989e7132206da1b5c7cb0e86000c7688d03194e08ac1898583069e3baca7343178f961d0c05c894718b2000c2188b911f122f947688d03194e0e0c11583170b06013c80a40b184d2317447e80b9128e3dbc62c8003119e024448f8baf12022a6c72590ed184e02c405e42698172251c6248bcb18b2000c4678091123e21141348baf05e2254c3d6965917ca309c05e807b0be109a64678091108a312447e80b9128e3dbc62c826917ca4d241b58a990c110dae18a8ea1115d0c56703940484d3233c04888450eea23f405c89471ede312462c8f892606) (ReplayFast.packedGroup 6 0x5414416842129cd063645f87cd0e86016480984a51d6e28bc2b792d90b8e041c072818d0b963b040a5804d256e14640bb89d722aa45ec1cb4107894a041c44f80c525c503962e39013094a3adc3e68a2f0ade4b644218ac30b5622fc3a1805909ea20f4072804d20c6426c0ec83c515662a4408988c717e2323c62a8c8b173a30241368c1e83b3171c2e59013094a3adc3e68a2f0ade4b64760874300b233e48ec81d90a3213d402641d98322065c3698ac31a3a227c2d18bbd0e760f0c486917b084d06363e687431582129475b87cd145e08ac2b74159902a2044a9b857f1fd1054e3a490068263052c2eb85db0942412c03640f99de61a8c1238a3b162101e603c840281e72d1448e8811076a16ac408880f2c9e07945b7849f015a180a074c74b0611032634482f2806b0c7405e803517d603e4098804d17462e14001802717de2f9c0748bdf019200245f292b1065a2f8a074c02700060fd2064c02717ce03e45c28bdf0c4e000c5f78bf3124e02f401a8beb0192062c5f186791c3903260138be700062fbc5f98927006a02f45f580f9170a1a2c35180f312b900d60988ba301f22e140a980e917ba05645ef800317de06343e58be9006a2f84013821b17cd00d60c687cb17d205645ef81311746000c5f780e917ba054c01a80f9170a18c42d5842901922f9c46f875914122fb435d86b121be1d2c9f884db29e219c20c6c13101f203a40a98bbf071e36b4431415981d2054c09880f90fae0e3c70b40e982a603e407487d71d360932074c9490006054c01a8087011204c45088be90f961d0c314927b1fd62a9c074844f2b7a076c1ff922510f9054e01382451106056405e8153071606320a9c245110604c407c80e50716054a072caf701ca111a0acc24517ce249c5f9803502b2247c4ff937c806b000c5f78035123e056401381d917ce249c5f98af301320e7c2be858112ea2fb20ecc03502b2000c5f78027244a2f9c4938bf2806b02f41c58027026203e401a8be103b20e3c57b41d9806a2f840018bef02622e8c0ec8be917ce2f7407c8b8517be054c3ac86310b561aec2fe8bed0b52337a01ac1d917d2000c5f38bdd17de04c45d180f9170a00d45ef815304370ac45f689b117e500d63eb8bed0e9621ac045886d059e49e48ec8e9721520b8498988171022133c01a80671b7e2764042814d0d05076600180bd031b1f2c0988701050e2fbc07c804d110e1f2c5ee80f9170a2f9c0d9813117462f7c15186270b2a114453c8a5311be1c8c2d586788263091407c8b85004e2f9c1f98be30c2619e410d81d90fb2220cad3813117be02f4233808d0c8e24d45df8bf3052206345f28bed0e9607cc04482550966133c53b8a3b0eee446454c96c884ab40e412a8798831b0634014429197e62f745ed86712d0504c6b3a802707e619e407c8b8517ce2f8c309821b0b2a0764ad38bdd03661c8c52c89710fb213a4277831d0e860a4449a8bf31baa118402e8bed093a04c2148c1d9063a1f6451242478d4604c447691c68437009c0ec891f1a62091a0ecc1d9004e2f9a0ecc38d052259d41f981d9177e1a2c194821a83b303e45c283f317c6184c384867917ba06cc0ac8beb17be000c0ec8bee87e70294b3a429185220e36b3a838b92923e2c5f64291977e03e45c29675014a2f8c30987090cf2000c5ee815903661c7c5288a4d0eee358c51e808d126a2fcc52b906b043503e61c58bbf05222f7405e80f911b6192c6bf4291871603e446d80bd0c960a443f287eb08ce46ac5f48bef17be2fac0138be7126a02945f992f117c50a46218838b01f2236c05e864b04362b5c3ee8d9f17de2fac0138be7126a2fcc42282a314e2358c961805d05224b4207cc0bd0c9603e4473438b87162f7c813831c871702f4325946711c20e2c3e5831c8717000c27487f51f962fb20acc027048d03e632588e101f20e2c0ac831c87171a8c1f9415982b220a45f641598c960564325816f17e603cc0018bef0716091c5f3838d119e2a3c4cc82a32b4229c21fccd6d0bb6175c06080c5094e1d2435443f38c9616b42ed838b000600a418691c701823a64059831c82b302f402c84a502b10fb632483f28257247c09595b3017a0fb41e99283190d0f4e1e99425190d0f4e73982a9055e0fe435b85010012145ca578c8710b20f4c989848915d1145e2108515a54233c2280d33524dd13f620f841d002221944118cf10afa204c1d588f483db02f460c8c7f039231a427e8b97126a2dec7e5839d050e30b428081ed14a2294c4f38e4b21da2ed416680cf12b114060e48c69126a0e7461686270b2a2dec6018fcb0366002462e8ae10d161a3c34888f311ee20649bc840f189e0bcc5e88aa5036a158438c44fdadc22ed45e88c1918fe07246349389126a2dec7e5851f1f2e300c1438beb07921c4488f44fb8d7a292a27acd73018a259a276cb4d0daa39f226ec62f23e5135e1a983571e662e9a088c4a7093e12942d5800910521d1446081111669131ea6c87ec898b2a54acf403f8e861f2c3ad803f12aa357225fc1a904dd03c649e868901e2219a254c357174d06ee0dd8c4c81d31d0c0744499a7762d0224ac87310ea4ba421080111d923b8c73e91d71662180a247c421090f123c26e8e7d17ee180a234c07b18190ec645a808308d10cd663580090fc61262161c7f504b2)) (q (ReplayFast.packedGroup 6 0x2240a583ff22321d0c18e8121004e009402f8f6f02b256ac1c196e11e662a7430280e280bf095c02f4159817a0c4c04491190e86052c1ff831d0242009c7b7820681130c740908003004e02f4189801904da05640e0874919e629842d581e306520934103828b2116022441b42078006009c1438206849b0e0cb708076840f000c01295ab18362a6c7258c8515aa31aa0f1c0590f9605f20e0c159017a0c4c1368019063a0484001802700ba00940f180550e9e566c1438a610b5622d4635824d02fa070460e801b2052314c48080770366184c54e88db1c9209ec38f41c18006277c0e082071ef1093605e81e32b361d3c02a815900061f5c889944b082e49e41269556840f3144635802502fa236c617834d0c1e48f20f1c159017a0c4c18e8003004e017401281e3014a4db41c18f6f0dfa0d2411f95b715322a5c70389f7040e41dc14581231c5210e2103c003050e1e3a0f1c159017a0c4c1368027004a01740f38c6b0d82078a0f3c1072e1e4c2c10341e382b20c740908003004a08fc0f1970f020e306c0ac831d004a000c11f81e32e1e041c19e81e7176d041e3a9810683c72a6c72580bd062609b447c81e310621d4c1038106867b0c4c1f083ad16160d4211fd6c92b55079e0ac81e70ea6406cb87810683cf0c740018027004a0c4cad58c6b15362a7c725897103c60f1c1f081e7078a0fa45e98efd06d23f5481441e7817a0c4c0f38b45047d078e05e831304da04841c54159863a000c013805d004a02f418982090462078c0ef8223118229842d5848509121004b648159152e33644fb8ee920360d1c19e81370cde146c40b8843111e54b2200c003004a31d46428c51080231f2244c0030f4e244463987ad1765121601380bd0626078c46085ab0dfa077c0eb823104da00640019337090a0ca499f887709c623b441e86ab0b4a14dc2c34485817a0c4c414874522320a2c0ac4441800e199a1c3c62708810cb63a18e8c838307041c3832c8437017474a8185189630446268bad184a1d646294089843621fa043c089010e19f2230c9350ce9086e20b821a88733eec66c83c2880f0f7c903928a88072a8c3b543f3889e3a3474c875101ea55bc7b543a7926a330c055438d8fae0ec467241219292048218ec027123e04842ac40238c1e1eac72e40218042008c192423f863a247c4a48029004e02ac7b78003119e0b8cad58a9b1c960c44189836b047e0e2c1e38a9f12e2077c1d5834906a60e0c1c2809e8717000c143802711f2206460d8c8518fa51341b7936d176d0dae00c85af223211fc19bc5d707a2177a188c029004e02ac7b78003119e0b8c18e891f2b562a6c7258a9713ee252437e8877050e0c4c34588ef0d6e1ad4136814b22321d54242848906d6469433e85870b121694323867b1a6e22dc19b879f112e0c445e9436b9c52017218ec0ab00520c4c090831d1ce61adc13683df223223d43aa82ab078602540ad431d8052009c0558f6f0006233c171812129c656ac18e8f97062623cc07f88191d8e0e341c540ab800624d405541238d16233c09182e30006009cace94e30cba01541b58f6f073e0e9cb62952d12022a6418a883a874f211415f9036873f000cb67436b86263cd42d592331d32345202ac05506d50cb614388cf05c6538c26a427b919e0b8c00180270d165674a71865d198623cc47b80ff050e206476393791ede09ec01a83131f2e0c741c6839f07d232141968c51070e45d2196c1c307060cb495184d8873f0a1c46782e329c60e2c484438d8c8e111c19685e087172a6c725828729c632d21c3ca9b1c960e1c635431d8f3e238c47083830c8e277a13dc65d050e233c17194e3064e164454c8a9b13ce392c13d844705da246c65a89df1a0a391457d87b706bd0bb6a7183f72b9a4c7213dc8cf05c609ec1fb828c84f7233c171865d064e246c190865d064e246c46782e3050e538c2c88a9b1c9602341b7412380061a2cace8027126a3a4c99b8cc311e619d447b827b123240ac2bc803526760fa42c1855b063a057c635812328ce0bb461c432da56e4a6c11fc7552231048e49a800302460e3c11f4123926a000c720864b0bc205bc0918b250fe90c760138c6b0d1a3102184c0d918110bce1f58a6d20ba52c2171c025191d0b867398130849f093c9b140318e3617942b2803085bf20843a2881115ea203c96493f685bb1d4c95242d98c5e42d2125c7c30495050e40d881d0362050c3df83a703aa17b2167c74705c50a8e77988eb05450ac647c82a388660a461418e72851f216449b84fd122d09fe49d9221073e39520c0c93b030109b635b827e8333066414742558e863a343e788268263052c6418130849f2a34060424d86261aac21c83c480bb01745e5424785be067c2c28010848b101c712421b86260b6416e8e31077a10e41a841539272454c74480ab123221d4376405d80ba231c63141078632583202cc1d902a612943e687431d6e39cc047821b0f9a12940ec8107145e133c02c824f036d086e8258ed481cb05cc0d0405981ca4fcc25287cd0e86016478f84e50ae65ac20ecc7cd0e8612945178fd903b61d0c46080e5894a03944b387cd0e8601643238829190e1f343a18059031b20a4a0541078f9a1d0c419805881cb404c2528eb70f9a28bc2b792d91d8222fc3a180590b8e041c072818d018a) (ReplayFast.packedGroup 6 0x1b2044c05500d628ec45e803b1da60a0c0448cad19ba032a044c05500d60eec1d78a3b117a00ec769805f0512052c0178089001e03d423c84b1260a0a8c66086fd0bbe02d40b880fd034103d602a880500d628ec5bb80cb80aa01ac1d78a3b007600bc2588ef30546045405ac64b1519022602a880500d628ec01d8ed300be0a0c0a580890196122c24b849b0169032e23c8e730bbd02d60138003260a1bf4a5a4089805e12c477988291982031408a406b80763b4c88c874b005e022479a812300aa0a0c05a81310316138c0a585db2a92412c1ff85d724ba154c035880d00be0a24258930526be1bf40e885870342003a05ac03b1da63cd40448123005e052c1ff86310c860454779408985220152035c055050639cc01d8ed3223201541d9880311f1017e144828301964ddc99580110afa45644d183bb24ed015601d8ed300aa017c79a80a70789017e02f805500763b4c0a588bd1476205c23d85d70c964a6c831843e80bf00ec902806b19824cec219405580be0154035c55d0a9e204a02ac03b00be481402a405f80763b4c0a585db0bbe191c554965480ab4c4c01d806d117a3c4a01dc02f00760edc1dc81971e6a017c0a58157014e446404083ff26be015403580ab19821ad42de844c80d70f942ef86472ca9017e9af803b07723a642d683b71e6a1d4c0cb802f00aa3bbc05585bc80770fa401780350076022474c87530516406c2d580b501ea311c6a082dd28e63eec035854d0a96210c9d38011048a50440c8802500be000c7b7891b238621fc485862315322a6c4f38e4b01f2041c0f382090f264c5408d92af09520cba08dcbc3178a43b45d041079d3216ac00c8d09044a1f6426f9341020e191c12d40f99d3216ac0178afb0d0a11c410481e681eb022466c901a816b0a2c0308304811300ec017814b26be022479a8751076a03d4318842900aa205c23d84810a5a48cc59685dd26e217fc28380b50e061c9cac040f581123cd41da83a90ea24d7c0a5803b00ba0fa400184b11de602aca718f6f004a241454b89f701ea03e434588eb102a03fe28d866681f312c40178ef3003a41644fe811481eb0644b6f864b039d02d620f841d001d02260a58a3b05ce022440683c3016a052c55a802f09623bcc4778123022902d651d814b05ce022440683c31de64cec477854d2465022604480ab926a3bca044c08902960b9c51d935f005e16f4b008e73015600440cd949d2096330400e83ab102502ae16b91a519b2204a044c14b05ce1d2c9af802f00aa107c0019536810f18c49cb405f8c861ce202ac58b236500ee2d68e9901f100be05e802f00761a8c31a403b805200be01d841b017a0c4c02a805f126a4c142308e731de616140cc83df1a3600bc055405f80aa02f4189826c80ab00ec20d81c9017a24d49828461074e3bcc21d88731b8a3d2c76490f28077017405e8313004a000c18e80892232017c01d80550e9a0a1c07a80e318a2021c091811b030a034405a906301fe23e41e183bf055646ba07fc05f017a00ec071808701120c4c88c874d00ba000c02a8287004a0c7409080f518a2048c3bf9175153e25c401383c7013d02d605e83132232052c1f285df016a191c07f8b6b11ba23e41d6834a8247052c325899481c711c40e14087817a1adc345802701ea3dbc001805f007601541438313011244643a6831d024201740128c5122ea2a5c4fb866b026e021c0e680e3070a039c060864b025d038e0018121063a017c05e803b00aa0a1c07a8c51004e31ac73982950d16009402e839902361dfc07140f5817a0c4c044911900761d3402f80550296009c31880f48237017c05e803b00aa2e640138c6b0626022488c874d029618143098c5101eb03d468985ff21e641ea071c6c122ea2a744c686670cd6392454c899d030a000438f871b02c63dfc29d8dd3099500ee02f8089063a000c013805d004a02f418980e30c623dbc0918ef300761a2c4778e7305063c4c1e183e9026e48e4a1b403b817a0c4c044805f01c618c40918f35004e046c88c814b0076007447c904b16d6177a01dc0bd01c618c4013808900be046c18981231e6a138c77988d911ba192c02786fd1ede18140a5831d0242000c012933b02b22b9c06889d10076552410d8e310022177c42185230aa6161a0acc1210006097c2034123817a0c4c88c80030eaa0c441b583e12cf5038e02f80bd0626022488c814b01c60294091875506224f42091c0bd01c60e0c47280a5004e1bf4044805f02360c4c88c814b063a01740128f35024607042ed80c102b1070635a88eb24ba0c7a0acc0bd06263cd41c188e70f3e097c052811b0296048400185db0bae412caa4801d2daa5bc41e383e907560824a1b965515322a744218e071c920c043be90971832313c7da8b9681c7009c044805f023602f40a5831d0242000c02e80250626080c3fa88b70efe056479a80e307e639cc37e85db0bae048c05b906320965524718801d2daa0f1c1f483ab286e595454c8a9d153e210c4ee8e071c9225c41809097007a37c45d38bad1f6a2e020acc0bd062644640a5875508fe482c18885d6823702f4189911902960484001936d0c8e080c170806701c61d541b58d371dba0c42071c3df10620a0c15c8b01061d017e05e8313011244643a1805f06362b5c32387e30235017e0018313017a))) (q (q (ReplayFast.packedGroup 6 0xc61840ab9106147c004805d004e24d405596c5020a30ba055c93311061af430793290b2a116451a81190d16392c0d988f310323d32053c00900ba009c60a8ba7183230346089329146a000c49a89a5183a3e5c79f8b8880eb178c02a8017006a24d403a409f804e003c5ad4099804e027a03ac00300e9021e0018935017a01d66d78feb057a1fd202ac00300a231fc02a807517a2009cb668bb518d2306400780d907920da47e7955f21122e5a03ac055004e000c63f96cd18d2147c5038e4b223e0a1ca96825700c50156013800318fe5b34467805505c601a60f6952c80ab2ed460c803506ba003c06c800318fe009cb668c690092428c5e84049801e28046e58d6300564a2402e401780924d7c00b8327009201545d68009001e01a43a288290fca40bc3b596d7241215f47a94069864e012441d8055a01e029402a4049802e1cdc628402f801e24d4064401784760724193800f01b2005c017804900aa312c6088c5312663e141e3893516ad015600785ab0c6201543a2882902222d142ee877103b65a5405440558c6201243fa816e8093072400785c1127a216407890eb05be245c2d5863116820b5c168965520a62cb4412402fa6be005e6288003190a000c11d89351fd61fd40c082870392003c06c832718d6306cb468c2f2e3e43b2007c055005e009c00b800f000600a4ace809906160a1c02e868b004a3dbc1f48087121500be017800f1836009c03480492b3901a6034864b004e00bc0078c1b07122524ace81cb1a4d01a6017800f25e6306a02ac069005f10c403a8027005e000c50f402f800601d401384310ab2002400b802f123e015400791b507d2573c2094075801e1e3403a40898c8e1f8c02d4075919e01d417180bd001e24d45bd8c7480eb02f400b800f18a200bc01a8431004e029c1aa801700aa003c1fb8003286e2a6c7258a9713ee2a644f38029123623f47b7805d1e4e11043458075001e0a1c00b805518e62e5c63483292dc2147c88f4075805e00d4007802900ba015400b802707ee000ca1b8a9713ee23f47b7891b08821a2c54d8e4b050e01d463a832906dd01d60078bd31032003c014805d002e0154017803507ee000ca1b8a9f12e22a5c4fb8a9913ce23f47b788cf242a23c42208217043e1a2c10c88f9078e111438a8c6a802f005c007878c802f005c0078c74802f02f400785ab0c62022400c8747093e2cb403a96e11fb21f8c3ee8051002e00a45bd8d731a4e247c49a88db0ee200940558133085222aa055c055005e003c00d8341003200d40ad90ab115603441f495db1532279c19888f109ad01d631880890b5601d2044c5ab064616ac04495490c621774b178a3b005e556c08440a7801e2f4a044c6310b56015468985ff0b020c6c2704087952e02064fb844080d701440c7405580d61f2c05e80590e86015401782ff029616ac11e822f10a6129c2e288e111ce02041ec845724ad020603587cb017a015417f874300b216ac11e88530b8a2384253802f05aa22fc49a933b05b501ae0078aac80d3003c60d4055ab4e015202fc71b0e3e16546494055817a11c425880a500aa00bc01a8935004a247c0078003050e00a42c88a9913ce2bec3bb805d18a248045cc4055817a11c401787d916f6047201dce9d071e49ea007c00f017900e63e5874b1cc63c6416a92eb102d003e017803b00aa210c034800f0b5a01740a58ee92b4a05b409b84b11de64d7c0558cc1123e00945308d410b22146c8388a96801f015401d803914760b9c40483bd266a3a6401c8123001e029c17383e50c8e013c034815700aa05442c586431ede177c2468025007628ec40483bd005e1d2c42d8ab5108600d49928ef326be247c46e88d90b2223a4b248a9910aa5ba44568a1d17622eb469f8ba88073003c01d8f350ea20eec01c881508f6017c902906080bf003c79a83bb0ea200e440a847b0a363a6402f813709620cdc02e806900aa210c3458ef30156247c0128f6f23a219b201cc00f1e6a0eec01d8039240a330201cc00f0072177c2eb816b07a100e679a8497093e330402a87fd1032003c1dd8069108600ec0178035227a01ac0a386430c96162c42d80251ede3bcc9af891f12022a6454d89e70eee392c57d82ed03760d7cab8891a801f015401d800f0ffe33641e0400f807601540838f35001e020404385df00723bca043c49b01ea01b2040c03b00aa041c007929b0c96020202fc05f199502067798a8d007323bc73982830781003e007817702f223e2007c03b00aa041c007847b101648142ef400f815601a4017803b00aa041c3a891490c9603f43218e99102a017c79a83af2a821bf447c85cf02ea00e40d08583001d01a602a803b005e16ac74c8089010e01a4040810680d316ac3188b2d00ce01a43a88497093e11ec23c84552a8217fc2fd86a5018a4e042da80ed0b0a1c0a043c0890b563a6402a803b019601b404380f701f2041e51d8e2305cd03e6065806d093639cc91940f7814e3cd43a885272b5903d645e8a3b08f653da065c03b0b5618c404483df05060ef41e088bd147653dc665848101ed02262d5863100aa00ec3ff937907823304035c067240a124202ac03b005e3b4c0a58055050601ac45e8a3b011218c405a80cb00da2cb424b849f08f211540628e730675032e2ae85ea816b203c6568527165a) (ReplayFast.packedGroup 6 0x83440c881d01124b9c02e40898d3219ba021c0030036011c0138c1918220e6c49a8025108a008c234828c8017032402681030016010c05380890519010e0018c1d1832011c1ea804d004a03a4422808900463032005c04d0192000c013800f01b2045450f800b004a03a41f8808929d5002e0818047022a2e0c30981b300062f545d080c917a21eb40138a1f15720f543bf804d001e0364004805d00860bbc0448bcf023a281450489c70eee381c72486cf001a07c42f485430982035410a84c9001504761788047004e437c56383e9078e24d45ab9100822b011c08183d5009a032408e8043022a022422e411d8006011c013800f01b200942ac957b1f66282a08ac1030efe013406480030012017402180892d5e431c0238933001e03641e483d50366184c08a81b511160bbc5028a09138e1ddc724952d0d9e07c42448543098217a406a81ef099242c2081c04d0192000c00780d9119e313c5e48c11175a314c07a82e3008602249ae40c98006011c013800f019200942ac811d02061f2c3a188b7104e2174429848d02422f245c78c2518222eb462984af1415048602381050f96003c01280270ab2000c0908b89181a2e9c3088c1d0b2a401450c87012a1d048602383d50006009c00780d9213a2a6454f8a1d12e2282c1308ba10ac62e0c84c8bd48207047400780d90192009401385590eea000c02389df01d222dc00d883b07aa117407d81030ad65b1487082f1120a212c2ca860f15722f3c54d8a9d1c96392444c81670d9a206c403411d81921a5c0ec80e99076003c06c8025004e1564001804707aa117407d8161051a4384482944117050326586970701d21f2c0018027001e032445d88bf02961e2403b88db0586258473981e905524d42064c0e90f96009c00780c9126a0962064c047020a000c013800f126a0b0c3458c5107aa0322082c0f9020a2e3a074c93501d103e630780f881d322dc4138003001e03a4470860512425c444398421264204740b4868b0193306c0018287008e009c08881210192431a090c0030fee011a08ec7431b2e3f6208ac9331f9d04465d08bc517062f54269811a820f1a2c3608666820b189c61240fd8012017207cc613171503dea568c1681e3239415a86548143211481a8a99153a0c5472480a1171d032e0d889c28193030c53a805e8187277c6178595112e1b8ca4340999a52306a023c0270196000c63680471762305400780d9179a0264012855901ea438463480bd232e00540148f6e8133003c06c8027182a2f341e480c3008e0324080838f0196312c0018c6d17620dd402680f1232e03e43e5905107ea30a407b88270c2e114419c8a0719be026207cc027182a011c06480cb232e040419a804281e3009c0048bcd123e31ac08289b4819703240808027179a232c8288c67063625ea061c0cb0186009401380f1001e036460a83f10ab203240238bb106ea2b643ab80f918d2000c6368ff7286e0bc43d68a9b153e392c4b8944d112e059414f85450f0503e601380f9000631b207ccd9f0c0a1f2c0618025004e03c40078c150ab2011c5d880c91bea1c04614950d08a22a6a078c027008e032c78480f11b4210bc63540f1804e011c5d880c3004a305400780d918d2000c63680f51799030e06180f1126a36ba078c02701e258ec8cb40f78f961d0c42e40f1804e030c02380c9020230540658ad70085032e01391968187009c0648101126a238c47280c30caa1f8c8cb40c3804e011c001893511ca238c06481010c76030c49a921e818725ec3fa4047859a000c01380cb008e24d40679196808f030c00780d9004a009c60a83f10ab250dc54c8e071fee032c46780f100ba011c01480b326da0c02078c0c3004a009c2ac80cb18da31a462580c920da30a49b690508197030c0138c4b019204040078f6521fe279c54c80cb004a1564a1b40cb8186002401389350195030e01380c300de31aa061c0271896009400780d9182a0fc42ac87d90192040407880292a1a017454c89e721fe0e0c06186051a46335406884b30d7103c600180271896009400780d9182a0fc42ac87d9019204043a580f113c607cc21390ff01fa279c54c91cd1466427402e884304821aec3cb84cf044a54cc04281a10d0605d40e840f19c9e1d2c0018027189600942ac87d90192040460a800f01b2013c27780f7006a43fc37489e700ba2a648648a3301e2230207bc7d907065c2a078c74b0006003c4218241098e3d52064c027172603c4038802701ee2e4c07896db0006305400780d918d20324012855907e23fdca1b8a9918d6381c18087e52dc23baa07bc2cd01e302f40138b931762000c8148c15001e03644678bcd01e231a407a82e3126a03247cb85e3006a232c00b839d18cd03d685188451f664dfa078c027232e1f2c3808c6a8193009c5c98935019203b6a3380bc819324d43ba802700120324065c02f020a465a064c93500061dd47cb837f09fe31aa021c02700862f344658c67001231ac055c9350209010e0138043081e2ed46168b970156000c63f40ab910624cc3ac81ed18e5010e00780d900862eb45e48c25171e1ecc1e4800318a624cc17886371f9e24d43458a0712da23ca021c0270156032402180032051010e004805d265228d44d284bd0c1e000c49a851f17722f544658043122213c40828fcc8193)) (q (ReplayFast.packedGroup 6 0xf543458e0f185d00be01780030056003c06c800b004e00240348abc805f00f400580350eea003c06c8009000600ac0138abd017a24d401c802f16ae0f1c1468f8508b900f60058775001e036400480030056009c55e804712660a3401cc0090056002c01380ab005d00ae05e80a5007a00ac60c8bc30016012400488cb1836305c7f8874b046a21a437d80391d4d01260058035007a2f0c5d383570056003c2d58631008e009c01285590ce23634003828d0ad627dc031810907f2041c02e402b805600f46068003183a178c0058035008e009c00780d90eea1eac00b80250ab2405c7f980a515362e9c10981a4807b029400780d9001600d401e802b0bc61dd400b8025004e15641f585ab0c62000c02381dd082a01246c683c914160cac4f8801b00423fcc17c867315323af44f384bb096e061a01ec631005600f4028805523f201ea028c03d0b5618c4015800b004e34f43e587431ab63c7426d80a5021225a41fc80510baa39cc35b88eb0f0a301a031c02b1b3500f60318bd1014a00ac5e2800317aa009c50f800b006a003c06c83eb0b5618c402881dd02262e84178803d22ca11241e381a317a61d2c460969500ea04d40968b570bb658bc14983ee80eb0314660801d07de02a201ec00b006a000c023800f01b2233c5028a071402279c7258d6321da04e401e406380c6029422e40638056000c11d8055218e002c01a8355001e03641e483eb0056000c02388cf12663eac5028a0113ce358c46581390a4a00f617189b1050d00ae015863b02de00ac05e84ab0012002c00787e3126a057c5a08aad10e25a545ab930515d24de4842402b8016000c01282cd00561f5c3f1832102c100ae0058025059a02f42d580031b5a0e3c18b801b1a0e0c82005cdc30016000c0238027001e0364015803d00c62f1ca5d8c0f187e0f2404183b1071a2e3404e95611756308c4008a05140e271c50e8e4b1d5e1d0c0fc40638016018c03a8499092a123c48e407580c600f40158003004e01a6b66806880c700f4015800b0006009c031807b116e095c03a80a50fe901ee0018027014a013402a83f52a59018e00580030106022402682c1004e156401285ab0c620c9c023800f01b2018c03d828700fa1f2c3a18d9f1ab6540c259808102222f0a040c047004a017436080270ab2000c0408b89181a18447d0862708b502060138559004a000c023800f01b2282c7d98d3a80fb017436080c314e2358c69d8c1a80f716ac318874b19be1b1426d89bf068a17fa031c003004e003c01490ef25a202cc869403d8056002c0018047001e036400d8c1d18fe40a45ea8c43011218c402682c1007a009432988cb00ba31dc6cd85d925a100f60058499092a3a4a015c06300560294005402b805624d40058775007a13a42278063005601ec00483830006009c00780cf013e03c42db407b870603bc31f8ca91fc6182c472402b80c6002c22787750006011c013800f01b200942ac80a518862f1c607802b108a01743298b8d04ae18fc2328c3c80c7002c01e84e9089e1dd40018047004e003c06c805100f600942ac80bd0c62064c905911501a201f44228081051a018c60d408187e204445198fb30e6101f60018047001e036460e902917aa2ee470091a9070d01ee01e84e90eea021c005403d807a02f203ac00b004e22dc0c985051c4d00f63ba800b0006003c06c80a5007a0c6c03a8bc5181a30c45d480f5004900f600580a50b5618c401e800b0006011c013800f01b200942ac8161051a117407d884501ea240c5e78a9f08ca2c5201ec00b014a000c013800f0012017449a8f97056a057c0b486bb0d160e7cae78003001e03640138bd300f6232c60b83c9007901ee0408a02801702f40018047004e002c9b6808900f601f45e18bc917aa02fc5e2860f0f5616540538025206e0c5421b40a7808e000c5ea85951792183c01380bf143e2f0c08c81b3126a519c5c1407d8016011c03e891f019e0e7c499828c80fb002c0018047001e0364467807d183a40a4b368c5301420b8c49a80cf02c102861f88fb480fb003c06c807b001602249b68003008e01f413496e10f3e028401291a100ba3dc4abd8a9915361ddc7038e4b1a42029c99496c4814f21146088c25189a594c17a8ec5027a04ec40340a1801601f449a946680fb01ec005936d008e04140508935019e01f441d96c50b2a046446580f680fb002c04480470d760f5403e40a180f6002c044936d0006011c013800f004a029c02e80290d4616b405980c915f20282064c00f01b2011c5c58c0d184a55ccb4140a7801e03640128003008e1b040508b8b0ca6303203dc00b0112000c0138c7f17a25b3403d4089a6da11c4027808880f7002c9b68003119e010c027808900f60b8c0f682be81130e0c00187d90472038a03dc00f01b2011c60c8c4f172e5444b4140438006011c013800f01b2519c23896e118322b842078c4f185a31cc2ca860f126a00941f8957b067e468454d8a9d00ba392c7248cd50d1e1a4436684b9100d002e0058f97126a03240058f970086247c001801b116e192c0238027001e036401283f1286e2a7c4b8808900f653ac7d58bb517522eb41ed88450045022600780d90006009c1f894371536392c54b89f71532381c003879f008e20ec22e952d07aa0bc4870884511262ae45e78ec52dfe) (ReplayFast.packedGroup 6 0x392c54b89f71abe1e7c14389490036001c64286671b161a2c7bc4027801618c46a7800b058a00840138025006a01743608631003613a4905911501a2003c06c83fd0016000c9af8d7f050e0d4c23a890a804f18c42f1801b09d2002c8078ff5006a005c63e4021804e31ac0138dc300164d7c61d401b817a006c010802b00164d7c18d8aac80574d34005401b8036009c005935f18d5006e00d80210016191c6a7402180162524565401b80160b1401a87090bc6002c00780d9119e0084323815d26be25246bf844706a600ac1f483fd003500ae02e80350bc630e2010c0350042003c06c83d50016233c5d480f91716036c1b1802900ba47242738a3905c627b44a08ce306660fa41098c2d23be30ba014c15d00150086005838908ce2e2c5e2800b0e120084900815d00b900861ac85e30016003c06c88cf147227b4793872f26be569c1f4801ba2020b8a005c00f01b2233c013800b006a00ac00d8021178630441cd80291712036c0178c0d119a303c046891f1aee24d4171402f80422f0cb69802b0042304402380291712184c005803501b6009c1cd800f005e247c2ac839500ba47243448a3515e633ac45c88430086306401c96330d3d010e010800b005200d40158c111712011c30980270736006c00780d900de0262017c0030042307402384e9005630440148b890c26002c01a80db004e0e6c5e1801b001e03644678d7705c6002402e8935239228d43bb86891c962944579805f11721a2c42188f31032362c3db872d182d00a601580211822000c60e801b008e009c0078051004a1564b6d8c0d0c1e00a460791a10086493402e4029801600d4023802b0042304400780d9004e01442ac8025130e2a747248003183a006c5e18a972db630342ca839b0c1e1c8c0b389f115321ddc3388101158a1a4c3648e1b105618841e7827307410086467802f05c600840248021008e000c015800f01b2002c01388cf005e0b8c0048abd1266017401483c9006a0fac00d8b8f2d863bf40d98a0905e6392449a808d020a3094929820a8043002c01a802906aa003c06c83c900c62774010877713ce011c467802f05c60fac00d83d51e4e0cbc0348055172e01cc10b87ef043218140b74069803601c4467802f05c6006c037800f01b2002c01a83eb0052018c4f38f271731018e02380030056003c06c800b004e233c01782e300122af449980350052006c5028a6d126a018c0378d05227d018e467802f05c6003c023802901b20024001802b0016009c55e8933006a0fac502907d00725abc02ac8cf005e0b8c028c93501da006a024c02b003624d4a3396d11ed900be01488cb005e002c01a8047000653940148355001e03641e483eb003608ec0158027189a31dca148add12fe261c2368e0d172a2a6454b8a9f01c2037c3bb89f112e20e8416381d52db630ac307821d0077211418a402f805e00ec01588fd004e3dbc02496c28077002c007802f003600ac0138a370db500be0058035008e000ca72802906aa003c06c83c907d6006c11d802b004e233c1ea80a1130e11b48148a99152e2a7c10f80e101be38344f88971058e0e840ea8a37005e00ec30280f9007b1434454403b8eee00ea017c987153e25c41aa83c9058e2a643bb846d01be03841f59423007500a600d802b001600d40018047004e003c06c8bc917aa02fc0178353291200f4b6d8bcf178a1f9476f96e10b2a183c5e389351dd60094014833f0d1a0172017c00b006a00ac5e48027017e000c5ea8a1f001e03641f5801b008e00bc5e78051004a55e40948e0d15325b84b6d82090eee2f1c7dc908d0bca496c5e8405180562f2400d800b008e002445189352da100f6005803500562f2401380bf00062f5450f801b0476011c00794892db62f142ca87b70c1e00f4012957925e22a6454d8a9d17a228747258e4908e21c8c5e3843d092637e440e84f2807b006cb6d8bc5005600f2017c02b1792002c01a800f01b20fac00d8047119e00bc171800911465b6c5e2803d91922f1c23880a717a100be005803500562f2401380bf00062f5450f8ab9001e03641f5801b008e04a4abb8e0d08da5b6c54c8a9715362a7406f8bc50eee27c47258e490b2a4bc48a887b70c1e12d40b3872317a211c45e3868d12be37e40a187a2803700ac007800b006a000c023802701b200bc01285590ce200f4074883b08ba0a3400d83d5130e0d74178820f21c22a6c54f830315722f3c72589710f7245940b283cb0c324a7c114403d801e03640178025001600ac33880270ab200d40018047007a2f0c6088ba7130e0d5c54c84a313ce1f2c032820901a500f60178025017a00ac00580350006009c0ee803d17aa02fc20a8e0d00b21f2c172403d817a00ac0058003004e003c06c804900ba00f455e40498006009c00780b3005100f600780d90792002c01a81dd005e001c012802b0ce2009c2ac8047119e1b046c785770f2243844fa8a99152e2a7c10f80a3175a04f43bb89f113ee25c41d0866714da0b1c0ea87150077086410e402f8056002c017803d126a00ea01ec02f0056002c01e8c1b126a3ac201ec02f0056002c01e89351d622f4a01ec0030056003c06c800b004e002455e8047126600d41e4803d22ca117201ec02f001e036400480030056002c0138abd017a011c5048e49126a3ac42238c5102d2)))) (q (q (q (ReplayFast.packedGroup 6 0x6145e18bd5125e063c384800900fe181446b800d0fce01e431794cc80f32a247248a7f0e2e1814384805f179202fc9fa88c509662f1c28986490b1235145c1400d808a017c0c28bc317aa24bc38480090c0a235c54589711512392453f8717150e33445e88ab901fa2e841788079179202fc9fa91c90d9e13040c88649170606cc4598ac7001a06bc06a87230a861f6c264829b07ad0646a66805e80f306145e18bd517420bc4022805f125e1c24004860511ae2a2c4b88a891c922a1c72580fd031e2ae447e863d0c5e065c0fb8b8301322f1c2c6832711662b1c66483e90fb60f1c5e0807925763be48ea407f81fa011402f818517862f54497818f0e1200240c881930bc601fc46b80bd04ee12ac0889135256605c203fc04517a22a1c7258cd1032e162428884d1099a2f4c414818517862f545d082f100be00243a28ba101fa415c0e381eb158605c4121881100fe0824109858b03b6475c5df41979742017c0c28bc317aa24bc0228e8f1c5620644218bd30e8a20445619056832703f4022805f030a2f0c5ea892f031e06445d0870917920e94a248a8714fe2a2472587171c924fd425985110b1244d4747926510322f4c5378bc683231c243f3909b0a32155445480bc831f017c25294cc81ef2f3402f81030c3a189407b418b97aa061e0158bd2830b0814070418186c201cc1ae808c82f7224c2a2889682f32abc7048140816b1d4405a41518f5a05420a2c57d028904b6350812c824b106c092417580ce4bb20b8c65d0a650176343805c82df1a0402e41698d0601720abc15700b905360a6805c8293052402e414f829e01720aac15500b90596351805c82c71bcc02e41618dba01720afc52f00b90576377805c82b714c402e41598a520172042c08500b9054e2d6805c816b16bc05a4151925212b20a3c8bf166905163278f4682870d74235413b9252438209cc931136504d689085a482671f8464f4033925a00ca02dc05900b504c63e08962825f03340a2409588120252096cee70d2904ae2f184dc82530c6423b4125a45a054a091c751037904862d587bc802b005405e411d8c92264a08cc5af0e1504563a48366822716ac16c41118d6a4472085c31904d9042649c8d00820f16c40a54105926e10b2081d62100bd03eeaf2806e81e3578c142409ba9560b8a022cca300bd005e721808c8013231c7b98bc306f22e0c00480f91789002604d8bc901f602fc1d28bc306f22e0c5e689311ee608ec07380bd28fe234c00b8bd90012017468696131136397495c82c914621ddc4fb8a5108821a2c9e48bd5108e011200bcbc306f22e0c4988f7301ce0d4c07888431dce584c81b8bd32c7a1f841f48253205e0d3c24f801681e33d6c4808bd11532329c3bb846e81372f0c1bc8b83179a3dcc073835301de1b5473e84ed178a040cb0987af01e2082404d8843020a042467587810966041a04dc0e71ee62f0c1bc8b8306a603bc36a8e7d020603c404d93230626089c0838bd316de3d52084d323019a0c4c5e18931153602f49e58fe50d7655e204dcf7301ce089c5e183791706041c2cb819f0b02026a083c10901cd03c61a980e71ee62f0c1bc8b8301de03c41a78105020e042671380bc820f039c18988bd06a63dcc5e18379170603bc36a8e7d02062dbc5e991831ea904160738bc306f22e0c1238596820708ac9bd834f117a033426d93b1048e180a07dc5e3017e0e947b980e7041208acb0980fb178a1ebc44d40fb9ee62f0c1bc8b8301f302f4a3f8649007903de5e383ed178903c607783810699000e001812a81db000c1e940e980060672073c00306e5038e001836481c3000ca6340df8006260206cc0030815034e0018cc680a7000c02940978006025a067c0031ded032600196468187000ca5440b380062ac2016c003005902ae00193ea814f000c64e40a5800650aa051c0032689028600190dc813f000c69a409d80062bba04cc003072d02360018bba8113000c637408780062bb2041c003183d0206001895680fb000c32b407b80060e4a03ac003072101ce0018bf080e3000c645406f800630ca034c00318a9018e001865a80bf000c5eb405580062e72028c0030ff101260018c80808f000c63c404380061fea01fc4c70f2900e626884cd0842049201ac5db0bbe18bc8c4402b90b20a3c49b88232506366401a83e3005628b201ac9372506208c1478859001205ec1f382af05521454989875115d24cb2017c10b04c900ae48b854f25f900a667482dd0512004473e8b410a5a15ecb178602804f094412e92ba804b4e6c9f740218006321a00dc0030a12307a00bc1fb01cd003e324805a8017231cb318bc2800702f400181e10015000e0058949003613a400b800b007e1f2c7f58d5d006a00a400780030d7609fc7b7400f803613a400b800b0f963fac93d83531aba00d40078a850e86217410480d9119e01940c082e28007002c00780d913ce2a64001935f03020a1c7018024802f002c0ae80bd00421c2400d84e90016233c013802b05c625044fd810500064d7c8808297050e0fa401a891b005e005c3d583d51cb900be467802b05c6002c0c0952c8057003c06c802b006a0ff4013805d00421c2400d84e90016000c9af82c512360a1c082892711d24934628402b8042002c001935f2d6e002c9af800300ba008436095ab1536) (ReplayFast.packedGroup 6 0x64e0c980e082bb06441a1815d00bd02ee04385bb00a602ec26541a5830a039a0d1c70900d2029c364846281f30d0c07c80e2833f1b4425e8262833b41640b781591459066e77880c505a5066608f80e880b71924229805a832f02e40744193905203a20c8c073118e2efa0c7c14f00b9062e1b880168313502c010400f8fce0164025800e830f231c22086c1179906063a18e812dda3ff4167417d9dce539c83a41638e86329c3e794450ed505761ac805482631204848412782c204dc0b4411b8bc2175c05b88bb0ee223e402f80e70895045625280710092290c3b88097011a07ac4dd410f8b561dc474681ff1ce6043647c80f384d6177a076c937279203b472c40138062004a06ac1b320fa27e41798a090cc24eca001c08d11fa01cc061821300e6020c00181811bb1032e3a48aaa816b1d1c24f876a815f1d0c3e79714815b16ac7ef408f878e23e203fc14b267e006403ec1d703f6026400f40798e862dec04087c9104e3a32031c16302ba0042030c63320c501360b7950900b901168018ea32b0605a2020c6491b9900ce6888bb90f8e30c2018c42110e61264243402ba6ca07a200fc077015e0d32009c4992256247496f915b00210036018802f001a007c3a6801900262f3449c81091d1200ac69c40319f060032017c00d1f060034017812d01c100be0098bcd1272003401787cf01c100be0098bcd001a3a2400f84830e9a340cb4088c080575a049f288c109061e7200fc18b00be06140068013179a220c0188bcf003e1f3c49c87430d6649cc67a896b00c235cc0bb94cd0f9e1d0c02c8121127e43a40be85df00f6013c0938769097d007e0098bcd0056206400f402b830a2f0c5d082f100be1f0c7b98031179e004c5e6802b09d224bc44180bd26a649b43568939005e35cc41e817311ae1814375402f951625c45438e4b127249cc1e38972805700ac0064013801a004c015cbc5017a0164070401397a6017c31284e9030a1c240048bc3126200343ba80fd11fa00ac5ea87c111ae2a2472480130d761b0c35f8cab27e200cc40c94cd001a1d2ca398869005606142d58b45005e1a2c27c90968067189449887c111ae2a1c725876500660bac3d4402f902223e4a398b6680270614384802b005e017c3128bc3126200245ea87c111ae2a24724800d10d21d2c3ba8ab901fa04c4009868b0d1a06cc5e38b8300822f249a1833b168a18cc1868541102232b40f280c08083189449887c111ae2a247248013035604c4345859514fa03f47ee8a8b12e229fc38b8a871c9623f49fa84b90f461e843d482cb110900be02f8625030a2f0c4988709001200ac5ea87c111ae2a247248a7f0e2e2a1c725800d10d21d2c55c80fd19b639fc5e480bf005e059c9fa8fdd10321e8a01cc0fd09560444317842105c224744188b412a7209f40b88751102100c6461805e801b03840c3800d179a2f545e88bd3127249cc1e386b31782017c0c28bc3125e20a48a98fcb250a2efc1598f8512ca2e82014c76b0ee21f9c561401fa6a602f2006c05f030a2f0c5ea892f008a2f4455c80fd0e1200240068bc50c4a165446b8a8714fe2a2472589a50e2e39249948bc90062007c4218bd3105200a435d8e2d0e461a340d98bc70c662e0a014c7451022203c079891d00c65194014964e803f1654312892f1c56224444b82eb003e12ec02086c30b7e25dc01c80cb0366151cafc40398e4a15243488718803f1654497889705d60a74715862509e213ac2a3897d003d00c6022805f030a2f0c5ea892f0e1200240068bc50c4a235c5448e49150e2694725859501fa00e411d804d09e213ac018829d112e151c4be82eb003f004c39286c30d7e1a4400f4031801a2f4c4148745108600c45b7880e809b03f40068bc517a2011402f818517862f5449787090012189446b8a7f0e2e4ca45e48a891c922a1c72584b3097601345e98829006101362ca805f0c4a24bc55c889700821aec71c94cc808316543918fdd019500c601c80fd001a2f145e8804500be06145e18bd5125e1c24004862511ae29fc38b932917922a24724884317a61d142c780310ee259840fd8e7d0bf6230435d80ad1c5a02d44dc403981fa00345e28bd1008a017c0c28bc317aa24bc38480090c4a235c53f871726522f2454389a51c9616545d0819702360ddc246884317a620642758745096600c6656880f28ca15349a18147118100360c2805f0e1200245e18bd5125e01145e88ab901fa01e4020800d00fa2e84178803917920e9405f88d7150e29fc5448a8b1c96334438b8e4912e2092412593f5239208443bc8e2b1b820a8401887a50d22062430c403980f2011402f818517862f54497800d00fa01345d0804101fa063c384800917a200e46f689c519a2271c4fb8a8714e6235c0cb80070e261c3c33340398412084c5df80ef007217fc3008e7d05ee2d0203ec04101fa063c0c2805f0e1200245e1804b0fce2e0c08181b311ae29fc544871713423924086810f01a202dc03e8113178e1a3459486bb00fe17f203ec70900be2f2405f93f50a1e1c8a006c079008203f4022805f030a2f0c5ea892f031e1c2400486050a06003446b804b15122e0c4d08e490366043408780d1016e03545e4807d09f61a2c04740d5830a2f0c02f80fd0c5e2f1c3468b290d76180c03fc1151cf901e607e804500be)) (q (ReplayFast.packedGroup 6 0x3e0568001016e020c03982e300e2017c0708059001e01244a9808c816f51bc0568001016e0382020cef300820c3499e40b780b2003c4638414815b02b43838021015a1c1ca0540ad80021ab4063808301860b8c02f802101c60c2405b806921b60cec05680c5003a33041f38cf5055203e408c874510223d3c40a884302e2049cb2940b7818e017c041800101860b8c01180730042038c18483c900e201bc0708745016e22fc0a9814b239a44ec3688a97041204ec4f8808d074207ec9a740b78d5a416467a88290e8a04643ab83c90c8a008c69783f901ce02dc060879f050220444218ecd1bb22a6454b8a9f13ba381c4f88971064a0e84851843503a5038e32286ad151a038c03485ab06763a6406040e38c8a1ab407090591052013c99d8153094e473452d811a818f000432286ad01c6178c2d5833b015a0314a05801d198203c467a83e7055203e408c8745102a3d3c0b880c702c21ce4afe816881f3434c92e881481c751bc35680010c8a038c07080f90ce2008c0a481532686473454c8dd70116057630a8b3c82931ab482c8cf510521d1408c8645004634bc07380c10502231c4088bc51792210c30a8ecd0257359c04540f990521d1482c804f2676052c99f84a703f61dac00a805081e31ab432293431d32093a071c0010c8a1ab40708c890046038c0278045098a2a646eb808b118e4b3a071c02302a64d0c2628a991bae1044045404f8bae0fe425387632679000600086ad009e020c03980c305c6038c03490c501c1038e02a8e8b13ce2a648e6815301b735ac070409b82560382027c0010c82038401e819880031ab4000894b1a5a0382000c6ad0002030c171804f0b5618b40c885d701c235b4253802120b21d14414809b01cd013e02f807300aa020c35680cf00d23c9c06d89e513ce348c4f88a990042038482c874510520f1c0c983090742483c51940018d5a013ca0580010b562dfc31685d701c241643a288291ada129c0bb806d01370aa440a80619e9e05c2000d40b009e1ab4070905928de0f1c41487450046033c0458a7f1ac62a044f880010ce23b348e6884326b22fea000c3c70046033c0458a8913420004545897114fe358c99d8539118e1c140b591cd02ce15c407c8c10809f008c35681530322033c0458a7f1ac63314027806120b21d14414819302ba3d1476686bb108605a4408816d05520f9a030c0230322033c0458a7f198a358c0a986ad00c2064c0ae8f450d7605a40b790630135018602780230322033c0458a7f198a358c0a986ad11ee0074030815d1e8a1aec0b480e302dd01860a9818f029e434c9e28168809f008c0c880cf01162a044f88a7f0d5a038402783c7032619c403d8d7311e6065c09b818300c1022e46388d713de2f5203dc15302ee05b40a485de809f03840a9804f00f61ab447b88f901e220fc0cb90630922177c395849f0ec61da40b78535011606a41378199918e07da0cbc15302d205249e2419382a61ab499d80f119f64514867805c8323054c3568b7f02c2418c0b44183998a2f4c5cc8bed1912036cad1960e81f3110c07c844482d72e3c8e68b9e81f3069c07c4167991a4734629415d98422e7c0ae8bf2808b054c02285da82bb302c4408c5682af45d448086c11895052602e900302d100d601a80d2808b054c02680450bad03fe4fb80fe826b154c09a413198a2520c8e6412d8306177a01fcdff10d200fa080c5fd23b617ea07dc25502960264118807681f306b438c40f182a603c4831805d02d215349e240f182a6176c2ef872b0a9a05ba074c0f9015e129c7399456801b231c00640e780da39cc2ed817711f1021ea7394d680c30e8c5fd4035a75636440a98165010e00d451689051af21aec0b781690a9a05642eb85df00c2314201ad3ab120a36440b288f902a64eac35d86c702de05a401a855101c604c462880e71ae605ac2ef95db08f62dac75195290ec604b4740829881cf05940a9816902de434c2eb80610bbd038e0b28153003a41640b5809ba1a6177a01ac16511f2054c0b4816f2756026c00e90591062057c0ad87fd029205ac0a684910022177c01a84f70a1650dc117879a81374eacaed8e4718a1021e0b28153275623f404089a711e623dc15b816f02d233ecb3b405b82be05ba025c159102900de0a780371eb2055a011c0e70046024c074403782b61d44407402381c2008c071815d006e012c02f87e700b623340784037804600dc04480e721ce03a201bc0fb0046064c0ae80e70e12065c1428037010e054c47c8a2d004202e43a58159101e0174152816e810f069404d80230e12064c0cb8285006e0294184819102ba039c0748071124e1b047a08a9d1c922a5c4f88a990eee0ff403785950e12021c0808431017223e403480a7078e059c36486d90e463f741d081a304e620aa01bc023032e0a14038806f0b2a069404d89270e1205740c880e70d16059401080b900d2029c8f58a51149a1ddc6b18036832f008c466805e81f702f40cc80e681f31d0c550402f851221c4408402381c2008c071819106b600bc5ec80f90fc21f3c81b40f9817a06441ad80e701f2108c5e940f98326038c011884301ce0c1c4a688b0804702f407381b902ba039c0cb80f901f6038c0c8835b005e3ec40c980e7179203840d58bcd017e008c5e8801501d106ae4a786ad11e5) (ReplayFast.packedGroup 6 0x2a6454b8dd713ee235c0c387af0f621a2c5e28ba114ca1bd44a1403580660004070802b106603dc008816502a623e41e38035094a03cc532403582a62f645e083f117a22f340048bc50f5e235c09c8a7f1706358cabc86bb017e05a40b78633067636ec0ca8b6f0c0100ce00080e1005620cc07b8bcd002200240198035178a035c57a403597b22f443d788d714fe358c38b928926522efc5e993430e8a3a32019c00102a6002c5e9402b800203840408fcb281500464638010803f03843e48833016a420c41a8059000201e499d8a3b11f239cc08580af055a0a9c8568091012a3ad42de847c8023038402c801f0f9220cc05a8a55106a1d0c000800917b22f145e680f700562f041f880310d82364454c8a9713ce375c4fb8e57000e061c5d0866f0d16032c0998121026e412c0088adf025e2182008c7c900b2048441980cb016a1d0c41a81332096176c5e08bd9084e2efc7d3806501a208247d1944b0faa06dc47c80110be60392018c7c9106602d484188350e8601640b2815311f21aa4159807b02da039c4cb885702d237745b9879a8057038402c800100f24cec47c8e730d6e173c2ea80af03ee01d4035401f8002038406980811f962dec60283f1118e00040048bc5179a18940958034803316ac83b862f007243347f0858a8027004c24c8031019a247426d92e90c05003e482890107d2210c158400b82ca3bcc040882311f24cec0ac805d006e055442d4005a0c64a6c69240018d5a0004005810524da049445291e9021224e48a9800519ea01b4420817702e6003c00c8641094a259a00cc14b003222fc45d8cf50dd619142e2807d0ede3d74051802a801f177c24f875f0d89002e00587070311002e00086ad001e16ac5bf862d17fe175c0058ca90c7203bc23c8011019a0304116950505ae03846b5819b27fe07f40f4400b801e2dfc356862d0b56175c0008bff20c64b740708d6b1ada129c09a80cd0e720ffc35d8ba50dca007c019802128de40d454c8dd7118e002c5e2862b170500ce3a1823302fa02641a683490bf2021a00fc4171cf5003e00086ad001e190422f801f1176052c07084a50bc24c3c019811d09ea5a2c036933f0b36075c1749505028a56da019c00f0c821ab407084a50bc200f402c801f0296000422f809920c64adc03b817703be41641e1940b01060b8c038805f0092023407a8308803f036c007c001001e020c171807100be01a401d88bb117e054c0a586d1003e0c241e483f1213a04ec54b808d13e2088c1d0827103d207ec070401f8296054c45f88bb00d2017c038806f01060004356804115322a7c7038971003e00cc322807f011a02843e282f1008601240288845097a067c0a8878101a2008440c820908060d42021c14b117e209c118808b011e4cfc221876707d20bea019c06900de000407d80330091007e0a9806900e201bc023801f0086012425e81788087054c0a5804115321ddc36888bf104e08c402183811e5a4dec20c80d10bde12cc30d802080831b448ba96c91331007e0a5801900d2054c45f807100de033c9268049104e08c4021801f04ba04a4010403b801e017c171808300021ab4020830907920fc4070803b0c8a046469783f90bae033406080c50eba028c3b38ef103d209c414083a1008a26ac098403b86120fc4034805f00e201bc067805500761b448368cd5027601242598ca7011900ee18483f100be0f24034807100de013454c8a97153e27c44b880b3214604dc046805d21ea329c01d8048809b0fc4038937f120a266442286bb10524164024805b02c60602020c06900e20b8c03786ad01c20cb4024804f0067033c92680ac801f00040708041117622fc0a9814b2686003c026946f01362a646eb80330702088c0fd834d069207a40758af105ae004204dc09b0da204c442190351052203c87a8daa809b003c32280412686038400086ad00fe00cc53f8d63009a51ba045c76309e901fe0a588bf11760e0411181fb06924cfc91891c309ea1d8c133403380660574a24404d82a61b44322814b003222fc11f91cd22ea0954413878907d2210c0558ec906923aa49c18581022e1ce2007c04102a60384000800f117e063403f404181c200043568041009a191408c8d2f07f2175c06680c1018a1d9c3ae84a701463bc40f482792a0a10ac0df8cec809b0104026800fa8de033c0058a7f1ac603843568131013620a482c87451086203c40890f505522dcc79488c7001d002e005808a809b000407080b70e8a1ab40208fcb009a056c74040b7819e01040708001016e32240638a991bae306c5e9836d0115031e64c95da816f1ab43a18e81093e5a2c2ef807b20c6065c47b404181c21ab4020804f8c8a013a020c00101c21ab4a05882920b20f7c99d83e1094e3bc402085de815b2dec356819320b223e40cb814f1ae5026e8ba890318220fc45fd404d809a05bc39585da80833bcc35687350e661cac47c83e12676418c2e991071c620884291801108320682007cbd907f62f22002c5ab0c5a1b9c080400180021ab48f48005004220a40704005801a000635680010c8a02b4007894b0b3e1d040e2800511e5003e0568001001e010404d802080831ab419d90c3092e0304062811100da16ac322804119821d4c140881510223d3c0b881611c8e05a4a9b8dba81371ab4007809b0159))) (q (q (ReplayFast.packedGroup 5 0x2c2528059004220a47e5874520ae00a452188111086162c438890f046e00340398001117e0d241a880eb0131000600180fd00120004070808300be03b4005802110521d1425280291022162c7e58a4300b2415c4388237121e07ac421808d014205fc006807300360c241e4801900d2037c03882f114de146c04b804907fe5bb408680cd04021a2c23982950cce28fc5208a4513ba381c7258971064a1dec106913902f6130c05d400d80b20452005c0090002038400180ed00e2020c00688290e8a0044009801f168a00cc070800d0e8a000c00f8b450b560004004808301da01c4008801301fa0c24414805f00e65a540058633004a1ad41f781472c5e55ba012c01f00020024041805f000603f407080ed00e20034008830900e6002c31996950e8a2d142d580131052416419d8cf50182039c0a38b6f2a39007e004800101c2020c00180ed00e20034008801300921d14414806f01fa022403480df2572037451a868b134a416471f848d0ed61dc4096805103f6052a009c0fd06121d14414805f10d200ac40885ab002633dc0f280732d2a002c05486330676015c13e8e7280231d14414801f004a16ac173849f016a048c02885a70022088482c852726750096024806f00e203f4044805f00d2037c95c80dd146228d4345832b134a023c71f848d0ed61dc402881eb03f6009c0a5802305fa177a00fc745005e21a40158ce905ba16ac009802480170fac1e4808900de165402a809f01a9000e0708001000600344148fcb0e8a2bd4040400380120b8c000808900be020c070800d10523f2c3a2808100160c241e483f10006363c54b89f1074209c440a88111e9e228405a876b094e05c2001c00900be020c005830907920004070800d1f9602043a2882905c605940a9803120b2012467a812d093e007c01a86c5011a012404183f10192000c4f2884313e24d6201ac74510521f84099902f01960534b6b8169259207d4031401f85c60c241f8806f011258f4034400b800203840068fcb01021d14414800905c60224041801f0092002c01a85ab1d1a01cc0a1808d0fc240bc3b581ff094e39cc56640358002002404482e3001a002c36080e11f96020400f80490e8a20a40378069014e12f49948cd50eee0fa40618a990626055c00796c91e26210c99d83e11ebe08043f08f188017054c005400d8042002600680088067033424f80b5021e0142015c74510d220446ff803f21ea1f3c8fa8ac305aa0b3c066878880370c4ca00835080231d1441480fd1ce61ad414181752cc23d3c24f81708013006c46380e1005620cc008800100122f645e68bd101ee00cc5e080351b1e) (ReplayFast.packedGroup 4 0x614a3780bd01c2002ca05800d82ca00040099059145a129c0ac81c6801702f4a0580e100020034012837d002202c4005802d105202e4211801d074a1e7c5618767102a20447a791351086103400d8a99152e1ddc6eb89f711ae061c0c580150d162f345e4811f1eae07c43248de6804b502c008800d01c2002c016800110521d1405c8423074a1e7ca408a7f1ac6055c42188111586415c252801f802a047a00dc9010a56055a008c0e10026502a006c0bd2816006c070800110521d14009801d1586003402581650799003607088290e8a004c00d801d15862044421800108461e7c006800b005a00443608901118e2a640818e68803b20a40009057059e129c25280cd145a047c66f810720b1006e05e940b00320384005802d000220a43a284230f3e00741d2948114fe358c00d811f094a00a440888431e76055c0a981650339007607087451052000400d811f218a1294089811114de059435b80292536018200dc01501c100660c4801781c202f4009c7451052000452180e9023d004600588c71799000e0b2800107ba004400e80030109004600083dd11f200740c7815b02be201451d8245209100361bd8016801702f40008d43281500265598001800202f2001c14f20350006000891f03123f2c070400181c20024041800301da)) (q (ReplayFast.packedGroup 3 0x2c010800b05c600b402f80e100320234038800110521d14002806901be004c0088309017a001c00a8423003a01243cf8ac3108a05044088f4f15322a5c43f8e0713ee0aec10696ff2bea19bc09f813d00a5004600580e1105200041ee840506263c4c47c8e730021004e00680bc800b005c0708005017a00042d580b9003a5bb41ff8201019a019c94d8113003d001605e800b00e6008c0708017011a00b41718089001a1b04002830907fa3d0400a8a99084a0122002c00b05c60224070800d0d82000405c8055105200b403883dd014a003c3458e730d6e2a741418e49000a3fbc089806e80232334142400b8002) (q (ReplayFast.packedGroup 2 0xe05e800701120064046800500e6000417180e10312024c414874508460034038802d0f3e1b0400183091e82005454c80491c0e3782001c00300020f7447c800f0d1639cc54b80ff29ed001e008800a800b0014070800700420014008c0e12816001e000894d003209d49418b5314590016005800101b2) (ReplayFast.packedGroup 0 0x100120382000c001000e02f4001893b0139))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2175752 : (runProg 6 (evenMask 217) (s2175752,get4 s2175752 0) p2175752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h53 h58 h90 h123 h125 h126
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2175752 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2732,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z892 u90 90),Z3614,(R Z892 u90 90),(R Z892 u90 90)⟩,⟨Z1553,Z4083,Z1553,Z1553⟩,(R Z2221 u123 123)⟩,⟨⟨(R u71 Z308 71),Z2858,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1037,Z3859,Z1037,Z1037⟩,⟨(R u65 Z1679 65),Z4155,(R u65 Z1679 65),(R u65 Z1679 65)⟩,(R Z2323 u125 125)⟩,⟨⟨Z527,(R (R Z3232 u59 59) u61 61),Z527,Z527⟩,⟨Z1200,Z3946,Z1200,Z1200⟩,Z1833,Z2431⟩,⟨⟨(R u7 Z688 7),Z3378,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1409,Z4015,Z1409,Z1409⟩,(R u71 Z2002 71),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2780,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,Z3658,Z925,Z925⟩,⟨Z1578,Z4101,Z1578,Z1578⟩,Z2238⟩,⟨⟨(R u1 Z370 1),Z2890,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1076 6),Z3895,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1730,Z2360⟩,⟨⟨Z565,Z3269,Z565,Z565⟩,⟨(R u58 Z1287 58),Z3962,(R u58 Z1287 58),(R u58 Z1287 58)⟩,Z1880,Z2459⟩,⟨⟨Z735,Z3437,Z735,Z735⟩,⟨(R (R Z1450 u25 25) u61 61),(R Z4032 u90 90),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2059,Z2648⟩⟩,⟨⟨⟨Z141,Z2802,Z141,Z141⟩,⟨Z972,Z3738,Z972,Z972⟩,⟨Z1608,(R Z4118 u53 53),Z1608,Z1608⟩,Z2260⟩,⟨⟨Z451,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z451,Z451⟩,⟨(R u7 Z1118 7),Z3911,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1760,Z2385⟩,⟨⟨(R Z601 u5 5),Z3297,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1356,Z3980,Z1356,Z1356⟩,(R u6 Z1918 6),Z2487⟩,⟨⟨Z775,Z3505,Z775,Z775⟩,⟨(R Z1478 u125 125),(R Z4049 u90 90),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2139 u41 41),Z2664⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2838,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z994,Z3789,Z994,Z994⟩,⟨Z1626,Z4136,Z1626,Z1626⟩,Z2280⟩,⟨⟨Z493,(R (R Z3099 u122 122) u123 123),Z493,Z493⟩,⟨Z1158,Z3927,Z1158,Z1158⟩,Z1795,Z2411⟩,⟨⟨Z633,Z3322,Z633,Z633⟩,⟨Z1382,Z3997,Z1382,Z1382⟩,Z1958,Z2577⟩,⟨⟨(R u65 Z832 65),Z3569,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R u126 Z1517 126),Z4066,(R u126 Z1517 126),(R u126 Z1517 126)⟩,(R Z2169 u122 122),Z2686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z3618,Z898,Z898⟩,⟨Z1563,Z4087,Z1563,Z1563⟩,Z2225⟩,⟨⟨(R u71 Z312 71),Z2863,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1045,Z3863,Z1045,Z1045⟩,⟨(R u65 Z1685 65),(R Z4161 u53 53),(R u65 Z1685 65),(R u65 Z1685 65)⟩,(R Z2328 u125 125)⟩,⟨⟨Z550,(R Z3236 u59 59),Z550,Z550⟩,⟨Z1210,Z3950,Z1210,Z1210⟩,Z1837,Z2435⟩,⟨⟨(R u7 Z703 7),Z3385,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1419,Z4019,Z1419,Z1419⟩,Z2011,Z2624⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u126 Z2784 126),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z3708,Z931,Z931⟩,⟨Z1583,Z4105,Z1583,Z1583⟩,Z2242⟩,⟨⟨(R u65 Z402 65),Z2897,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1091 70),Z3899,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1741,(R u126 Z2365 126)⟩,⟨⟨Z573,Z3273,Z573,Z573⟩,⟨Z1328,Z3966,Z1328,Z1328⟩,Z1886,Z2466⟩,⟨⟨Z746,Z3446,Z746,Z746⟩,⟨Z1455,Z4036,Z1455,Z1455⟩,Z2063,Z2652⟩⟩,⟨⟨⟨Z164,Z2813,Z164,Z164⟩,⟨Z976,Z3746,Z976,Z976⟩,⟨Z1612,Z4123,Z1612,Z1612⟩,Z2264⟩,⟨⟨Z469,(R u58 (R u57 Z2954 57) 58),Z469,Z469⟩,⟨(R u7 Z1129 7),Z3915,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1772,Z2389⟩,⟨⟨Z610,(R u126 Z3303 126),Z610,Z610⟩,⟨(R Z1370 u123 123),(R Z3984 u90 90),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u6 Z1925 6),(R u121 Z2523 121)⟩,⟨⟨Z786,Z3512,Z786,Z786⟩,⟨Z1482,(R Z4053 u90 90),Z1482,Z1482⟩,Z2148,Z2674⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2843,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,Z3817,Z1000,Z1000⟩,⟨Z1635,Z4141,Z1635,Z1635⟩,(R Z2298 u41 41)⟩,⟨⟨Z504,(R Z3104 u122 122),Z504,Z504⟩,⟨Z1170,Z3931,Z1170,Z1170⟩,Z1799,Z2415⟩,⟨⟨(R u70 Z661 70),Z3331,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1386,Z4001,Z1386,Z1386⟩,(R u7 Z1971 7),Z2586⟩,⟨⟨Z840,Z3577,Z840,Z840⟩,⟨Z1534,Z4070,Z1534,Z1534⟩,(R (R Z2193 u41 41) u59 59),Z2690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2748 u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,Z3641,Z905,Z905⟩,⟨Z1567,Z4092,Z1567,Z1567⟩,Z2229⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2880,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1054 u69 69),Z3875,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1705,Z2333⟩,⟨⟨Z554,Z3247,Z554,Z554⟩,⟨Z1215,Z3954,Z1215,Z1215⟩,Z1847,Z2445⟩,⟨⟨(R u71 Z720 71),Z3422,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1423 u90 90),Z4023,(R Z1423 u90 90),(R Z1423 u90 90)⟩,Z2023,Z2636⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u126 Z2788 126),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z939,Z3718,Z939,Z939⟩,⟨Z1587,Z4109,Z1587,Z1587⟩,Z2252⟩,⟨⟨(R u65 Z411 65),Z2907,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1099 70),Z3903,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1745,(R u126 Z2369 126)⟩,⟨⟨Z577,Z3283,Z577,Z577⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z3970 u53 53),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1895,Z2474⟩,⟨⟨Z755,Z3470,Z755,Z755⟩,⟨Z1460,Z4040,Z1460,Z1460⟩,(R u121 Z2100 121),Z2656⟩⟩,⟨⟨⟨Z190,Z2824,Z190,Z190⟩,⟨Z981,Z3760,Z981,Z981⟩,⟨Z1616,(R Z4127 u53 53),Z1616,Z1616⟩,Z2268⟩,⟨⟨Z474,(R u58 Z3064 58),Z474,Z474⟩,⟨(R u71 Z1144 71),Z3919,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1777,Z2394⟩,⟨⟨Z618,Z3307,Z618,Z618⟩,⟨(R Z1374 u123 123),Z3989,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1941 70),(R u121 Z2531 121)⟩,⟨⟨Z791,Z3519,Z791,Z791⟩,⟨Z1492,(R Z4057 u90 90),Z1492,Z1492⟩,Z2156,Z2678⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2847,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1004,Z3826,Z1004,Z1004⟩,⟨Z1639,Z4146,Z1639,Z1639⟩,Z2303⟩,⟨⟨Z512,(R u126 Z3204 126),Z512,Z512⟩,⟨Z1181,Z3937,Z1181,Z1181⟩,Z1824,Z2420⟩,⟨⟨(R u70 Z670 70),Z3339,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1390,(R Z4005 u53 53),Z1390,Z1390⟩,(R u7 Z1978 7),(R Z2592 u122 122)⟩,⟨⟨Z858,Z3591,Z858,Z858⟩,⟨Z1538,Z4074,Z1538,Z1538⟩,Z2200,Z2694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2753,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z916,Z3652,Z916,Z916⟩,⟨Z1572,Z4096,Z1572,Z1572⟩,Z2233⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2885,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),Z3883,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1722,Z2356⟩,⟨⟨Z561,(R (R Z3260 u123 123) u125 125),Z561,Z561⟩,⟨(R u121 Z1260 121),Z3958,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1851,Z2453⟩,⟨⟨(R u71 Z727 71),Z3432,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1428,(R Z4027 u53 53),Z1428,Z1428⟩,Z2045,(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u126 Z2793 126),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z950,Z3724,Z950,Z950⟩,⟨Z1601,Z4114,Z1601,Z1601⟩,Z2256⟩,⟨⟨Z424,Z2911,Z424,Z424⟩,⟨Z1105,(R Z3907 u90 90),Z1105,Z1105⟩,Z1751,Z2377⟩,⟨⟨Z581,(R u126 Z3293 126),Z581,Z581⟩,⟨Z1350,Z3974,Z1350,Z1350⟩,Z1905,Z2483⟩,⟨⟨Z763,Z3498,Z763,Z763⟩,⟨Z1468,Z4044,Z1468,Z1468⟩,(R u121 Z2107 121),Z2660⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2834,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z988,Z3764,Z988,Z988⟩,⟨Z1622,Z4132,Z1622,Z1622⟩,Z2274⟩,⟨⟨Z481,Z3095,Z481,Z481⟩,⟨(R u71 Z1152 71),Z3923,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1784,Z2399⟩,⟨⟨(R Z627 u69 69),Z3317,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1378,Z3993,Z1378,Z1378⟩,(R u70 Z1949 70),Z2560⟩,⟨⟨(R u65 Z824 65),Z3563,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1509,(R Z4062 u90 90),Z1509,Z1509⟩,Z2165,Z2682⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2854,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1031,Z3831,Z1031,Z1031⟩,⟨(R u65 Z1670 65),Z4150,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2309⟩,⟨⟨Z521,(R u126 (R (R Z3209 u122 122) u125 125) 126),Z521,Z521⟩,⟨Z1191,Z3942,Z1191,Z1191⟩,Z1828,Z2425⟩,⟨⟨(R u70 Z677 70),Z3372,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1394,Z4009,Z1394,Z1394⟩,(R u71 Z1994 71),Z2613⟩,⟨⟨Z872,Z3598,Z872,Z872⟩,⟨Z1543,Z4079,Z1543,Z1543⟩,Z2214,Z2698⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2733,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z895 u90 90),Z3615,(R Z895 u90 90),(R Z895 u90 90)⟩,⟨Z1560,Z4084,Z1560,Z1560⟩,(R Z2222 u123 123)⟩,⟨⟨(R u71 Z309 71),Z2859,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1039,Z3860,Z1039,Z1039⟩,⟨(R u65 Z1681 65),Z4157,(R u65 Z1681 65),(R u65 Z1681 65)⟩,(R Z2325 u125 125)⟩,⟨⟨Z533,(R (R Z3233 u59 59) u61 61),Z533,Z533⟩,⟨Z1202,(R Z3947 u90 90),Z1202,Z1202⟩,Z1834,Z2432⟩,⟨⟨(R u7 Z691 7),Z3380,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1410,(R Z4016 u90 90),Z1410,Z1410⟩,(R u71 Z2003 71),(R (R Z2620 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u126 Z2781 126),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z926,Z3660,Z926,Z926⟩,⟨Z1579,Z4102,Z1579,Z1579⟩,Z2239⟩,⟨⟨(R u1 Z379 1),Z2891,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z3896,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1731,(R u126 Z2361 126)⟩,⟨⟨Z567,Z3270,Z567,Z567⟩,⟨(R u58 Z1289 58),Z3963,(R u58 Z1289 58),(R u58 Z1289 58)⟩,Z1881,Z2460⟩,⟨⟨Z739,Z3439,Z739,Z739⟩,⟨(R (R Z1451 u25 25) u61 61),Z4033,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2060,Z2649⟩⟩,⟨⟨⟨Z161,Z2806,Z161,Z161⟩,⟨Z973,Z3739,Z973,Z973⟩,⟨Z1609,Z4119,Z1609,Z1609⟩,Z2261⟩,⟨⟨Z454,(R u58 (R u57 Z2948 57) 58),Z454,Z454⟩,⟨(R u7 Z1120 7),Z3912,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1763,Z2386⟩,⟨⟨(R Z602 u5 5),Z3299,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1360,Z3981,Z1360,Z1360⟩,(R u6 Z1920 6),(R u121 Z2516 121)⟩,⟨⟨Z777,Z3508,Z777,Z777⟩,⟨(R Z1479 u125 125),(R Z4050 u90 90),(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2144,Z2665⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2839,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z996,Z3791,Z996,Z996⟩,⟨Z1628,Z4137,Z1628,Z1628⟩,Z2285⟩,⟨⟨Z500,(R (R Z3100 u122 122) u123 123),Z500,Z500⟩,⟨Z1163,Z3928,Z1163,Z1163⟩,Z1796,Z2412⟩,⟨⟨(R u6 Z635 6),Z3324,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1383,Z3998,Z1383,Z1383⟩,(R u7 Z1962 7),Z2579⟩,⟨⟨(R u65 Z834 65),Z3572,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R u126 Z1522 126),Z4067,(R u126 Z1522 126),(R u126 Z1522 126)⟩,Z2170,Z2687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2742,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z900,Z3619,Z900,Z900⟩,⟨Z1564,Z4089,Z1564,Z1564⟩,Z2226⟩,⟨⟨(R u71 Z313 71),Z2866,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1048,Z3864,Z1048,Z1048⟩,⟨Z1687,Z4162,Z1687,Z1687⟩,Z2329⟩,⟨⟨Z551,(R (R Z3237 u59 59) u61 61),Z551,Z551⟩,⟨Z1212,Z3951,Z1212,Z1212⟩,Z1839,Z2438⟩,⟨⟨Z709,Z3386,Z709,Z709⟩,⟨Z1420,Z4020,Z1420,Z1420⟩,Z2016,Z2626⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2785,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z933,Z3710,Z933,Z933⟩,⟨Z1584,Z4106,Z1584,Z1584⟩,Z2243⟩,⟨⟨(R u65 Z405 65),Z2902,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z3900,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1742,Z2366⟩,⟨⟨Z574,Z3274,Z574,Z574⟩,⟨Z1330,Z3967,Z1330,Z1330⟩,Z1889,Z2467⟩,⟨⟨Z749,Z3462,Z749,Z749⟩,⟨Z1456,Z4037,Z1456,Z1456⟩,(R u121 Z2093 121),Z2653⟩⟩,⟨⟨⟨Z187,Z2814,Z187,Z187⟩,⟨Z977,Z3756,Z977,Z977⟩,⟨Z1613,Z4124,Z1613,Z1613⟩,Z2265⟩,⟨⟨(R Z471 u90 90),(R u58 (R u57 Z2955 57) 58),(R Z471 u90 90),(R Z471 u90 90)⟩,⟨(R u7 Z1130 7),Z3916,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1773,Z2390⟩,⟨⟨Z612,(R u126 Z3304 126),Z612,Z612⟩,⟨(R Z1371 u123 123),Z3985,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1935 70),(R u121 Z2525 121)⟩,⟨⟨Z787,Z3514,Z787,Z787⟩,⟨Z1483,(R Z4054 u90 90),Z1483,Z1483⟩,Z2150,Z2675⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2844,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,Z3823,Z1001,Z1001⟩,⟨Z1636,(R Z4142 u53 53),Z1636,Z1636⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z506,(R u126 Z3198 126),Z506,Z506⟩,⟨Z1172,Z3932,Z1172,Z1172⟩,Z1820,Z2416⟩,⟨⟨(R u70 Z664 70),Z3333,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1387,Z4002,Z1387,Z1387⟩,(R u7 Z1973 7),(R Z2588 u122 122)⟩,⟨⟨Z845,Z3578,Z845,Z845⟩,⟨Z1535,Z4071,Z1535,Z1535⟩,(R (R Z2194 u41 41) u59 59),Z2691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2750 u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,Z3645,Z907,Z907⟩,⟨Z1569,Z4093,Z1569,Z1569⟩,Z2230⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2881,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1056 u69 69),Z3880,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1707,Z2340⟩,⟨⟨Z555,Z3257,Z555,Z555⟩,⟨(R u121 Z1255 121),Z3955,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1848,Z2446⟩,⟨⟨(R u71 Z721 71),Z3424,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1424 u90 90),Z4024,(R Z1424 u90 90),(R Z1424 u90 90)⟩,Z2025,Z2639⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u126 Z2790 126),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,Z3719,Z942,Z942⟩,⟨Z1589,Z4110,Z1589,Z1589⟩,Z2253⟩,⟨⟨(R u65 Z412 65),Z2908,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1100 70),Z3904,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1746,(R u126 Z2371 126)⟩,⟨⟨Z578,Z3284,Z578,Z578⟩,⟨(R (R Z1346 u25 25) u59 59),Z3971,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R Z1900 u69 69),Z2478⟩,⟨⟨Z758,Z3472,Z758,Z758⟩,⟨Z1462,Z4041,Z1462,Z1462⟩,(R u121 Z2102 121),Z2657⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2829 u53 53),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z984,Z3761,Z984,Z984⟩,⟨Z1617,Z4128,Z1617,Z1617⟩,Z2269⟩,⟨⟨Z477,(R u58 Z3067 58),Z477,Z477⟩,⟨(R u71 Z1146 71),Z3920,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1778,Z2395⟩,⟨⟨Z619,Z3308,Z619,Z619⟩,⟨Z1375,Z3990,Z1375,Z1375⟩,(R u70 Z1944 70),(R u121 Z2532 121)⟩,⟨⟨(R u1 Z795 1),Z3522,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1493,(R (R Z4058 u53 53) u90 90),Z1493,Z1493⟩,Z2158,Z2679⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2849,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1006,Z3828,Z1006,Z1006⟩,⟨Z1640,Z4147,Z1640,Z1640⟩,Z2304⟩,⟨⟨Z513,(R u126 (R (R Z3205 u122 122) u125 125) 126),Z513,Z513⟩,⟨Z1184,Z3938,Z1184,Z1184⟩,Z1825,Z2421⟩,⟨⟨(R u70 Z673 70),Z3341,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1391,(R Z4006 u53 53),Z1391,Z1391⟩,(R u71 Z1988 71),(R Z2593 u122 122)⟩,⟨⟨Z860,Z3593,Z860,Z860⟩,⟨Z1539,Z4076,Z1539,Z1539⟩,Z2201,Z2695⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2765,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z919,Z3653,Z919,Z919⟩,⟨Z1573,(R Z4097 u53 53),Z1573,Z1573⟩,Z2234⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2886,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1071 6),Z3884,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1724,Z2357⟩,⟨⟨Z562,(R Z3262 u123 123),Z562,Z562⟩,⟨(R u121 Z1261 121),Z3959,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1852,Z2456⟩,⟨⟨(R u71 Z729 71),Z3433,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1431,Z4028,Z1431,Z1431⟩,Z2048,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u126 Z2794 126),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,Z3733,Z951,Z951⟩,⟨Z1603,Z4115,Z1603,Z1603⟩,Z2257⟩,⟨⟨Z427,(R u121 Z2942 121),Z427,Z427⟩,⟨Z1110,(R Z3908 u90 90),Z1110,Z1110⟩,Z1752,Z2382⟩,⟨⟨Z590,(R u126 Z3294 126),Z590,Z590⟩,⟨Z1351,Z3977,Z1351,Z1351⟩,(R u6 Z1909 6),Z2484⟩,⟨⟨Z766,Z3500,Z766,Z766⟩,⟨Z1471,Z4045,Z1471,Z1471⟩,(R u121 Z2109 121),Z2661⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2835,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z991,Z3775,Z991,Z991⟩,⟨Z1623,Z4133,Z1623,Z1623⟩,Z2275⟩,⟨⟨Z484,Z3096,Z484,Z484⟩,⟨(R u71 Z1153 71),Z3924,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1786,Z2401⟩,⟨⟨(R Z628 u69 69),Z3318,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1379,Z3994,Z1379,Z1379⟩,(R u70 Z1950 70),(R Z2564 u49 49)⟩,⟨⟨(R u65 Z826 65),Z3564,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1510,Z4063,Z1510,Z1510⟩,(R Z2166 u122 122),Z2683⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2855,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1032,Z3832,Z1032,Z1032⟩,⟨(R u65 Z1673 65),Z4152,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2311⟩,⟨⟨Z522,(R u126 (R Z3210 u122 122) 126),Z522,Z522⟩,⟨Z1193,Z3943,Z1193,Z1193⟩,Z1829,Z2427⟩,⟨⟨(R u70 Z679 70),Z3373,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1395,Z4010,Z1395,Z1395⟩,(R u71 Z1997 71),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z875,Z3602,Z875,Z875⟩,⟨Z1544,Z4080,Z1544,Z1544⟩,(R Z2217 u123 123),Z2699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2736,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z896 u90 90),Z3616,(R Z896 u90 90),(R Z896 u90 90)⟩,⟨Z1561,(R Z4085 u53 53),Z1561,Z1561⟩,Z2223⟩,⟨⟨(R u71 Z310 71),Z2861,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z3861,Z1041,Z1041⟩,⟨(R u65 Z1682 65),(R Z4158 u53 53),(R u65 Z1682 65),(R u65 Z1682 65)⟩,(R Z2326 u125 125)⟩,⟨⟨Z534,(R (R Z3234 u59 59) u61 61),Z534,Z534⟩,⟨Z1204,(R Z3948 u90 90),Z1204,Z1204⟩,Z1835,Z2433⟩,⟨⟨(R u7 Z694 7),Z3382,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1411,Z4017,Z1411,Z1411⟩,(R u71 Z2004 71),Z2621⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2782,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z3663,Z928,Z928⟩,⟨Z1581,Z4103,Z1581,Z1581⟩,Z2240⟩,⟨⟨(R u65 Z396 65),Z2893,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z3897,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1733,Z2362⟩,⟨⟨Z568,Z3271,Z568,Z568⟩,⟨(R Z1290 u25 25),Z3964,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1883,Z2461⟩,⟨⟨Z743,Z3441,Z743,Z743⟩,⟨(R (R Z1453 u25 25) u61 61),Z4034,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2061,Z2650⟩⟩,⟨⟨⟨Z162,Z2811,Z162,Z162⟩,⟨Z974,Z3741,Z974,Z974⟩,⟨Z1610,Z4120,Z1610,Z1610⟩,Z2262⟩,⟨⟨Z460,(R u58 (R u57 Z2949 57) 58),Z460,Z460⟩,⟨(R u7 Z1122 7),Z3913,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1768,Z2387⟩,⟨⟨Z607,(R u126 Z3301 126),Z607,Z607⟩,⟨Z1362,Z3982,Z1362,Z1362⟩,(R u6 Z1921 6),(R u121 Z2519 121)⟩,⟨⟨Z778,Z3509,Z778,Z778⟩,⟨(R Z1480 u125 125),(R Z4051 u90 90),(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2145,Z2666⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2840,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,Z3792,Z998,Z998⟩,⟨Z1629,Z4139,Z1629,Z1629⟩,Z2291⟩,⟨⟨Z501,(R (R Z3101 u122 122) u123 123),Z501,Z501⟩,⟨Z1167,(R Z3929 u53 53),Z1167,Z1167⟩,Z1797,Z2413⟩,⟨⟨(R u6 Z647 6),Z3327,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1384,Z3999,Z1384,Z1384⟩,(R u7 Z1965 7),Z2580⟩,⟨⟨(R u65 Z835 65),Z3574,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R u126 Z1523 126),Z4068,(R u126 Z1523 126),(R u126 Z1523 126)⟩,(R (R Z2191 u41 41) u59 59),Z2688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2745,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z902,Z3620,Z902,Z902⟩,⟨Z1565,Z4090,Z1565,Z1565⟩,Z2227⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2875,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1051 u69 69),Z3866,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1693,Z4164,Z1693,Z1693⟩,Z2330⟩,⟨⟨Z552,Z3245,Z552,Z552⟩,⟨Z1213,Z3952,Z1213,Z1213⟩,Z1842,Z2439⟩,⟨⟨(R u71 Z714 71),Z3388,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1421,Z4021,Z1421,Z1421⟩,Z2019,Z2627⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2786,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z935,Z3713,Z935,Z935⟩,⟨Z1585,Z4107,Z1585,Z1585⟩,Z2250⟩,⟨⟨(R u65 Z408 65),Z2903,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1095 70),Z3901,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1743,(R u126 Z2367 126)⟩,⟨⟨Z575,Z3281,Z575,Z575⟩,⟨Z1339,Z3968,Z1339,Z1339⟩,Z1890,Z2469⟩,⟨⟨Z751,Z3467,Z751,Z751⟩,⟨Z1457,Z4038,Z1457,Z1457⟩,(R u121 Z2096 121),Z2654⟩⟩,⟨⟨⟨Z188,Z2815,Z188,Z188⟩,⟨Z979,Z3758,Z979,Z979⟩,⟨Z1614,Z4125,Z1614,Z1614⟩,Z2266⟩,⟨⟨(R Z472 u90 90),(R u58 (R u57 Z2956 57) 58),(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u71 Z1139 71),Z3917,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1774,Z2392⟩,⟨⟨Z613,(R u126 Z3305 126),Z613,Z613⟩,⟨(R Z1372 u123 123),Z3986,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1938 70),(R u121 Z2528 121)⟩,⟨⟨Z789,Z3515,Z789,Z789⟩,⟨Z1484,(R Z4055 u90 90),Z1484,Z1484⟩,Z2152,Z2676⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2845,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1002,Z3824,Z1002,Z1002⟩,⟨Z1637,Z4143,Z1637,Z1637⟩,(R Z2300 u61 61)⟩,⟨⟨Z507,(R u126 Z3199 126),Z507,Z507⟩,⟨Z1174,Z3933,Z1174,Z1174⟩,Z1821,Z2418⟩,⟨⟨(R u70 Z667 70),Z3335,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1388,Z4003,Z1388,Z1388⟩,(R u7 Z1974 7),(R Z2589 u122 122)⟩,⟨⟨Z847,Z3579,Z847,Z847⟩,⟨Z1536,(R Z4072 u53 53),Z1536,Z1536⟩,(R Z2195 u59 59),Z2692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2751 u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,Z3647,Z911,Z911⟩,⟨Z1570,Z4094,Z1570,Z1570⟩,Z2231⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2883,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z3881,Z1057,Z1057⟩,Z1718,Z2342⟩,⟨⟨Z556,(R (R Z3258 u123 123) u125 125),Z556,Z556⟩,⟨(R u121 Z1257 121),Z3956,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1849,Z2448⟩,⟨⟨(R u71 Z723 71),Z3425,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1425 u90 90),Z4025,(R Z1425 u90 90),(R Z1425 u90 90)⟩,Z2028,(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2791,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,Z3721,Z945,Z945⟩,⟨Z1590,Z4112,Z1590,Z1590⟩,Z2254⟩,⟨⟨Z417,Z2909,Z417,Z417⟩,⟨(R u70 Z1102 70),Z3905,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1748,(R u126 Z2372 126)⟩,⟨⟨Z579,(R u126 Z3291 126),Z579,Z579⟩,⟨(R Z1347 u59 59),Z3972,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z1901 u69 69),Z2480⟩,⟨⟨Z760,Z3488,Z760,Z760⟩,⟨Z1465,Z4042,Z1465,Z1465⟩,(R u121 Z2104 121),Z2658⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2832 u53 53),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z985,Z3762,Z985,Z985⟩,⟨Z1619,Z4129,Z1619,Z1619⟩,Z2271⟩,⟨⟨Z478,(R u58 Z3068 58),Z478,Z478⟩,⟨(R u71 Z1148 71),Z3921,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1780,Z2396⟩,⟨⟨Z622,Z3309,Z622,Z622⟩,⟨Z1376,Z3991,Z1376,Z1376⟩,(R u70 Z1946 70),Z2537⟩,⟨⟨(R u1 Z804 1),Z3545,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1505 u62 62),(R Z4059 u90 90),(R Z1505 u62 62),(R Z1505 u62 62)⟩,Z2161,Z2680⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2850,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1025 u5 5),Z3829,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨(R u1 Z1644 1),(R Z4148 u53 53),(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2306⟩,⟨⟨Z516,(R u126 (R (R Z3206 u122 122) u125 125) 126),Z516,Z516⟩,⟨Z1187,Z3940,Z1187,Z1187⟩,Z1826,Z2422⟩,⟨⟨(R u70 Z674 70),Z3351,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1392,Z4007,Z1392,Z1392⟩,(R u71 Z1991 71),Z2594⟩,⟨⟨Z868,Z3595,Z868,Z868⟩,⟨Z1540,Z4077,Z1540,Z1540⟩,Z2203,Z2696⟩⟩⟩,⟨⟨⟨⟨Z35,Z2766,Z35,Z35⟩,⟨Z921,Z3654,Z921,Z921⟩,⟨Z1575,Z4098,Z1575,Z1575⟩,Z2235⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2887,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z3885,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,(R u126 Z2358 126)⟩,⟨⟨Z563,(R (R Z3263 u123 123) u125 125),Z563,Z563⟩,⟨(R Z1263 u90 90),Z3960,(R Z1263 u90 90),(R Z1263 u90 90)⟩,(R (R Z1875 u5 5) u53 53),Z2457⟩,⟨⟨(R u71 Z730 71),Z3434,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1436,Z4029,Z1436,Z1436⟩,Z2049,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u126 Z2796 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z957,Z3735,Z957,Z957⟩,⟨Z1604,Z4116,Z1604,Z1604⟩,Z2258⟩,⟨⟨Z433,(R u121 Z2943 121),Z433,Z433⟩,⟨(R u7 Z1113 7),Z3909,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1754,Z2383⟩,⟨⟨Z596,Z3295,Z596,Z596⟩,⟨Z1353,Z3978,Z1353,Z1353⟩,(R u6 Z1914 6),Z2485⟩,⟨⟨Z771,Z3501,Z771,Z771⟩,⟨(R Z1476 u125 125),Z4047,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2112,Z2662⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2836,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z992,Z3784,Z992,Z992⟩,⟨Z1624,Z4134,Z1624,Z1624⟩,Z2276⟩,⟨⟨Z487,Z3097,Z487,Z487⟩,⟨(R u71 Z1155 71),Z3925,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1789,Z2409⟩,⟨⟨(R Z631 u69 69),Z3319,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1380,Z3995,Z1380,Z1380⟩,(R u70 Z1951 70),Z2570⟩,⟨⟨(R u65 Z828 65),Z3566,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R u126 Z1511 126),Z4064,(R u126 Z1511 126),(R u126 Z1511 126)⟩,(R Z2167 u122 122),Z2684⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2856,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1034,Z3854,Z1034,Z1034⟩,⟨(R u65 Z1675 65),(R Z4153 u53 53),(R u65 Z1675 65),(R u65 Z1675 65)⟩,Z2315⟩,⟨⟨Z524,Z3211,Z524,Z524⟩,⟨Z1194,Z3944,Z1194,Z1194⟩,Z1830,Z2429⟩,⟨⟨Z682,Z3375,Z682,Z682⟩,⟨Z1407,Z4013,Z1407,Z1407⟩,(R u71 Z1999 71),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z878,Z3611,Z878,Z878⟩,⟨Z1547,Z4081,Z1547,Z1547⟩,(R Z2219 u123 123),Z2729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2738,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z897 u90 90),Z3617,(R Z897 u90 90),(R Z897 u90 90)⟩,⟨Z1562,Z4086,Z1562,Z1562⟩,Z2224⟩,⟨⟨(R u71 Z311 71),Z2862,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,Z3862,Z1043,Z1043⟩,⟨(R u65 Z1684 65),(R Z4159 u53 53),(R u65 Z1684 65),(R u65 Z1684 65)⟩,(R Z2327 u125 125)⟩,⟨⟨Z537,(R Z3235 u61 61),Z537,Z537⟩,⟨Z1207,Z3949,Z1207,Z1207⟩,Z1836,Z2434⟩,⟨⟨(R u7 Z697 7),Z3384,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1418,Z4018,Z1418,Z1418⟩,Z2005,Z2623⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2783,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z929,Z3670,Z929,Z929⟩,⟨Z1582,Z4104,Z1582,Z1582⟩,Z2241⟩,⟨⟨(R u65 Z399 65),Z2896,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z3898,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1736,(R u126 Z2363 126)⟩,⟨⟨Z570,Z3272,Z570,Z570⟩,⟨Z1322,Z3965,Z1322,Z1322⟩,Z1884,Z2464⟩,⟨⟨Z745,Z3443,Z745,Z745⟩,⟨(R (R Z1454 u25 25) u61 61),Z4035,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2062,Z2651⟩⟩,⟨⟨⟨Z163,Z2812,Z163,Z163⟩,⟨Z975,Z3742,Z975,Z975⟩,⟨Z1611,Z4122,Z1611,Z1611⟩,Z2263⟩,⟨⟨(R Z468 u90 90),(R u58 (R u57 Z2950 57) 58),(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u7 Z1127 7),Z3914,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1769,Z2388⟩,⟨⟨Z609,(R u126 Z3302 126),Z609,Z609⟩,⟨Z1365,(R Z3983 u90 90),Z1365,Z1365⟩,(R u6 Z1924 6),(R u121 Z2522 121)⟩,⟨⟨Z784,Z3510,Z784,Z784⟩,⟨Z1481,(R Z4052 u90 90),Z1481,Z1481⟩,Z2147,Z2667⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2841,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z3816,Z999,Z999⟩,⟨Z1634,Z4140,Z1634,Z1634⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z503,(R (R Z3102 u122 122) u123 123),Z503,Z503⟩,⟨Z1168,(R Z3930 u53 53),Z1168,Z1168⟩,Z1798,Z2414⟩,⟨⟨(R u6 Z648 6),Z3328,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1385,Z4000,Z1385,Z1385⟩,(R u7 Z1968 7),Z2583⟩,⟨⟨(R u65 Z837 65),Z3575,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R Z1528 u90 90),Z4069,(R Z1528 u90 90),(R Z1528 u90 90)⟩,(R Z2192 u41 41),Z2689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2747 u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z903,Z3632,Z903,Z903⟩,⟨Z1566,Z4091,Z1566,Z1566⟩,Z2228⟩,⟨⟨Z315,Z2878,Z315,Z315⟩,⟨(R Z1053 u69 69),Z3868,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1696,Z4166,Z1696,Z1696⟩,Z2331⟩,⟨⟨Z553,Z3246,Z553,Z553⟩,⟨Z1214,Z3953,Z1214,Z1214⟩,Z1846,Z2440⟩,⟨⟨(R u71 Z717 71),Z3390,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1422 u90 90),Z4022,(R Z1422 u90 90),(R Z1422 u90 90)⟩,Z2022,Z2630⟩⟩,⟨⟨⟨Z88,(R u126 Z2787 126),Z88,Z88⟩,⟨Z937,Z3716,Z937,Z937⟩,⟨Z1586,(R Z4108 u53 53),Z1586,Z1586⟩,Z2251⟩,⟨⟨(R u65 Z409 65),Z2906,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1097 70),Z3902,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1744,Z2368⟩,⟨⟨Z576,Z3282,Z576,Z576⟩,⟨(R (R Z1344 u25 25) u59 59),(R Z3969 u53 53),(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1892,Z2472⟩,⟨⟨Z752,Z3469,Z752,Z752⟩,⟨Z1459,Z4039,Z1459,Z1459⟩,(R u121 Z2098 121),Z2655⟩⟩,⟨⟨⟨Z189,Z2823,Z189,Z189⟩,⟨Z980,Z3759,Z980,Z980⟩,⟨Z1615,Z4126,Z1615,Z1615⟩,Z2267⟩,⟨⟨(R Z473 u90 90),Z3052,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R u71 Z1142 71),Z3918,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1775,Z2393⟩,⟨⟨Z616,(R u126 Z3306 126),Z616,Z616⟩,⟨(R Z1373 u123 123),Z3987,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1940 70),(R u121 Z2529 121)⟩,⟨⟨Z790,Z3517,Z790,Z790⟩,⟨Z1486,(R Z4056 u90 90),Z1486,Z1486⟩,Z2154,Z2677⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2846,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1003,Z3825,Z1003,Z1003⟩,⟨Z1638,Z4144,Z1638,Z1638⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z510,(R u126 Z3200 126),Z510,Z510⟩,⟨Z1178,Z3934,Z1178,Z1178⟩,Z1823,Z2419⟩,⟨⟨(R u70 Z668 70),Z3337,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1389,Z4004,Z1389,Z1389⟩,(R u7 Z1977 7),(R Z2591 u122 122)⟩,⟨⟨Z856,Z3589,Z856,Z856⟩,⟨Z1537,Z4073,Z1537,Z1537⟩,(R (R Z2196 u41 41) u59 59),Z2693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2752 u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z913,Z3651,Z913,Z913⟩,⟨Z1571,Z4095,Z1571,Z1571⟩,Z2232⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2884,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1063 6),Z3882,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1721,(R Z2354 u62 62)⟩,⟨⟨Z559,(R (R Z3259 u123 123) u125 125),Z559,Z559⟩,⟨(R u121 Z1258 121),Z3957,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1850,Z2449⟩,⟨⟨(R u71 Z726 71),Z3427,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1427 u90 90),Z4026,(R Z1427 u90 90),(R Z1427 u90 90)⟩,Z2042,(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2792,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,Z3722,Z947,Z947⟩,⟨Z1595,Z4113,Z1595,Z1595⟩,Z2255⟩,⟨⟨Z421,Z2910,Z421,Z421⟩,⟨(R u70 Z1103 70),Z3906,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1749,(R u126 Z2374 126)⟩,⟨⟨Z580,(R u126 Z3292 126),Z580,Z580⟩,⟨(R (R Z1348 u25 25) u59 59),Z3973,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R Z1903 u69 69),Z2482⟩,⟨⟨Z761,Z3495,Z761,Z761⟩,⟨Z1466,(R Z4043 u53 53),Z1466,Z1466⟩,(R u121 Z2106 121),Z2659⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2833,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z987,Z3763,Z987,Z987⟩,⟨Z1620,Z4131,Z1620,Z1620⟩,Z2272⟩,⟨⟨Z480,(R Z3077 u59 59),Z480,Z480⟩,⟨(R u71 Z1150 71),Z3922,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1783,Z2398⟩,⟨⟨Z625,Z3315,Z625,Z625⟩,⟨Z1377,Z3992,Z1377,Z1377⟩,(R u70 Z1947 70),Z2541⟩,⟨⟨(R u65 Z821 65),Z3546,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1506 u62 62),(R Z4060 u90 90),(R Z1506 u62 62),(R Z1506 u62 62)⟩,(R Z2164 u122 122),Z2681⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2853,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3830,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,⟨(R u1 Z1653 1),Z4149,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2307⟩,⟨⟨Z519,(R u126 (R (R Z3207 u122 122) u125 125) 126),Z519,Z519⟩,⟨Z1190,Z3941,Z1190,Z1190⟩,Z1827,Z2424⟩,⟨⟨(R u70 Z676 70),Z3353,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1393,Z4008,Z1393,Z1393⟩,(R u71 Z1993 71),Z2601⟩,⟨⟨Z870,Z3596,Z870,Z870⟩,⟨Z1541,Z4078,Z1541,Z1541⟩,Z2205,Z2697⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z2778 u53 53) u62 62),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z924,Z3656,Z924,Z924⟩,⟨Z1576,Z4099,Z1576,Z1576⟩,Z2236⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2888,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),Z3886,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1727,Z2359⟩,⟨⟨Z564,Z3264,Z564,Z564⟩,⟨Z1286,Z3961,Z1286,Z1286⟩,Z1879,Z2458⟩,⟨⟨(R u71 Z732 71),Z3436,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1442,Z4031,Z1442,Z1442⟩,Z2054,Z2647⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u126 Z2797 126),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,Z3737,Z958,Z958⟩,⟨Z1607,Z4117,Z1607,Z1607⟩,Z2259⟩,⟨⟨Z437,(R u121 Z2944 121),Z437,Z437⟩,⟨(R u7 Z1116 7),Z3910,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1757,Z2384⟩,⟨⟨Z599,Z3296,Z599,Z599⟩,⟨Z1354,Z3979,Z1354,Z1354⟩,(R u6 Z1915 6),Z2486⟩,⟨⟨Z772,Z3503,Z772,Z772⟩,⟨(R Z1477 u125 125),(R Z4048 u90 90),(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2117,Z2663⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2837,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z993,Z3787,Z993,Z993⟩,⟨Z1625,(R Z4135 u53 53),Z1625,Z1625⟩,Z2278⟩,⟨⟨Z490,Z3098,Z490,Z490⟩,⟨(R u71 Z1156 71),Z3926,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1794,Z2410⟩,⟨⟨(R Z632 u69 69),Z3320,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1381,Z3996,Z1381,Z1381⟩,Z1952,Z2573⟩,⟨⟨(R u65 Z830 65),Z3568,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u126 Z1516 126),Z4065,(R u126 Z1516 126),(R u126 Z1516 126)⟩,(R Z2168 u122 122),Z2685⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2857,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1035,Z3858,Z1035,Z1035⟩,⟨(R u65 Z1676 65),Z4154,(R u65 Z1676 65),(R u65 Z1676 65)⟩,Z2317⟩,⟨⟨Z526,Z3231,Z526,Z526⟩,⟨Z1196,Z3945,Z1196,Z1196⟩,Z1831,Z2430⟩,⟨⟨Z686,Z3376,Z686,Z686⟩,⟨Z1408,Z4014,Z1408,Z1408⟩,(R u71 Z2000 71),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z884,Z3613,Z884,Z884⟩,⟨Z1549,Z4082,Z1549,Z1549⟩,(R Z2220 u123 123),Z2730⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2175752 ok2175752)
