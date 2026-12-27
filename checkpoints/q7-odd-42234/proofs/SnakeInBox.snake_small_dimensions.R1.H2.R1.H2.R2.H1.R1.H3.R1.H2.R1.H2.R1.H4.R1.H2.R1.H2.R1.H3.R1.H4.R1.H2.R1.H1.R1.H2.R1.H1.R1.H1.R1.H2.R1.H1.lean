import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2313253 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227993) (lf 155653) (lf 155653)) (node (lf 94905178124558541550665770) (lf 139652607492186) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 51133398278171) (lf 132507057660081)) (node (node (lf 117108525703317) (lf 3359103) (lf 117108525703317) (lf 117108525703317)) (lf 141300197744825) (lf 53332690034775) (lf 8389615723)) (node (node (lf 8117414157133615939732) (lf 15033171985) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 129206509478091) (lf 1108016365787996358) (lf 141304358969537)) (node (node (lf 7449468971) (lf 119858981978166) (lf 7449468971) (lf 7449468971)) (lf 8265082710607389065360) (lf 16980484331) (lf 3424553))) (node (node (node (lf 368657) (lf 3162467) (lf 368657) (lf 368657)) (node (lf 68723570860061) (lf 136355548954736) (lf 68723570860061) (lf 68723570860061)) (lf 122610245001371) (lf 811059)) (node (node (lf 1253401) (lf 14227767301) (lf 1253401) (lf 1253401)) (lf 9445602263833815416992) (lf 140202833862863) (lf 16846250203)) (node (node (lf 14966579355) (lf 100065759117336) (lf 14966579355) (lf 14966579355)) (lf 14832738507) (lf 66527500509225) (lf 9482770506746634698944)) (node (node (lf 131953275027600) (lf 131953878499386) (lf 131953275027600) (lf 131953275027600)) (lf 51132995624981) (lf 69826438324327) (lf 3424565))) (node (node (node (lf 9961593105864873607174) (lf 3309933) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 69823216672815) (lf 68725718605901) (lf 2023543)) (node (node (lf 1269787) (lf 1572871) (lf 1269787) (lf 1269787)) (lf 47834058006599) (lf 123710025212113) (lf 9445872513900345131228)) (node (node (lf 8265006124671624773776) (lf 12482723880) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 6375989319) (lf 61030211084331) (lf 3227913)) (node (node (lf 93696104730989123407855638) (lf 13422477384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 52232641470487) (lf 140203907735727) (lf 3506491))) (node (node (node (lf 1712273) (lf 3375481) (lf 1712273) (lf 1712273)) (lf 105015911309471) (lf 139103053766869) (lf 16577781943)) (node (node (lf 1946378261) (lf 426001) (lf 1946378261) (lf 1946378261)) (lf 128107132035269) (lf 2007273) (lf 140204578824415)) (node (node (lf 58827831877675) (lf 13422362676) (lf 58827831877675) (lf 58827831877675)) (lf 62127843434569) (lf 137454793089226) (lf 3195157)) (node (node (lf 66524279119913) (lf 138552693194836) (lf 66524279119913) (lf 66524279119913)) (lf 6510256153) (lf 62129856946225) (lf 3457353)))) (node (node (node (node (lf 73733) (lf 3391835) (lf 73733) (lf 73733)) (node (lf 105016045559963) (lf 136354475212896) (lf 105016045559963) (lf 105016045559963)) (lf 104576584825608357357961290) (lf 9445818464107210014928)) (node (node (lf 1237015) (lf 3473791) (lf 1237015) (lf 1237015)) (lf 106115557171377) (lf 69825498701855) (lf 8523833435)) (node (node (lf 2080595991) (lf 15704342545) (lf 2080595991) (lf 2080595991)) (lf 128656686547147) (lf 1108016365787996358) (lf 141304224751857)) (node (node (lf 91277957943850287122169894) (lf 131953610063926) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 5839167571) (lf 16175177933) (lf 3195179))) (node (node (node (lf 630829) (lf 3359079) (lf 630829) (lf 630829)) (node (lf 139101174472891) (lf 139654620758136) (lf 139101174472891) (lf 139101174472891)) (lf 9224371956933029675162) (lf 2056437)) (node (node (lf 101715094462613) (lf 15435874309) (lf 101715094462613) (lf 101715094462613)) (lf 6644359235) (lf 1144037465621479630) (lf 68726792364093)) (node (node (lf 8191210140627843104918) (lf 116558433779736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 15906513101) (lf 15638257865) (lf 3187075)) (node (node (lf 3557187603) (lf 13423345736) (lf 3557187603) (lf 3557187603)) (lf 121510330785941) (lf 69826438324271) (lf 3359031))) (node (node (node (lf 1433759) (lf 3375473) (lf 1433759) (lf 1433759)) (lf 11732696719070832476190) (lf 53332555767837) (lf 8121147447)) (node (node (lf 50031738707987) (lf 14630469639) (lf 50031738707987) (lf 50031738707987)) (lf 56630687948871) (lf 1153045214564942032) (lf 9335178535360133824700)) (node (node (lf 56628540153895) (lf 704552) (lf 56628540153895) (lf 56628540153895)) (lf 14027448523) (lf 61030076801099) (lf 3260685)) (node (node (lf 135252682408119) (lf 128656283091016) (lf 135252682408119) (lf 135252682408119)) (lf 6510272597) (lf 140203773485263) (lf 3244351))) (node (node (node (lf 5570207763) (lf 3473785) (lf 5570207763) (lf 5570207763)) (lf 140200551833775) (lf 123709890928845) (lf 1693419988264484920)) (node (node (lf 6241361941) (lf 12482723857) (lf 6241361941) (lf 6241361941)) (lf 1044945627757707400) (lf 134156258181316) (lf 9445881521099734106334)) (node (node (lf 1342130966965354539) (lf 15033172020) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 62128917192777) (lf 62129722712141) (lf 3277079)) (node (node (lf 106115288719513) (lf 15435874390) (lf 106115288719513) (lf 106115288719513)) (lf 8120967241) (lf 13577312605488510795824) (lf 3457359)))) (node (node (node (node (lf 188423) (lf 3277149) (lf 188423) (lf 188423)) (node (lf 1126004373065261210) (lf 131956831289446) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 104576584825607806998102042) (lf 9445818464106941382832)) (node (node (lf 47830836371475) (lf 1187845) (lf 47830836371475) (lf 47830836371475)) (lf 141300197728433) (lf 69825364451407) (lf 8255135803)) (node (node (lf 6375596055) (lf 16643981329) (lf 6375596055) (lf 6375596055)) (lf 6241755211) (lf 62129454243913) (lf 141304224686273)) (node (node (lf 130854635831471) (lf 12886425658) (lf 130854635831471) (lf 130854635831471)) (lf 6107619411) (lf 1957999) (lf 3522861))) (node (node (node (lf 1679517) (lf 3506535) (lf 1679517) (lf 1679517)) (lf 138551351550138) (lf 1810525) (lf 2056403)) (node (node (lf 101715094446217) (lf 16912449541) (lf 101715094446217) (lf 101715094446217)) (lf 117111747322053) (lf 1144036915530023070) (lf 14020088513050138345532)) (node (node (lf 106113677910169) (lf 126454038577176) (lf 106113677910169) (lf 106113677910169)) (lf 8707854109071898132676) (lf 16712081641) (lf 3350935)) (node (node (lf 1387141674337476658) (lf 15033958496) (lf 1387141674337476658) (lf 1387141674337476658)) (lf 1098999269653364932) (lf 132507192090855) (lf 3506487))) (node (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (lf 106115691405471) (lf 68725718556701) (lf 7986798679)) (node (node (lf 102815008792731) (lf 16107044871) (lf 102815008792731) (lf 102815008792731)) (lf 13826064583) (lf 1153045214564843680) (lf 14093884496544902529118)) (node (node (lf 31339370061863) (lf 15704342568) (lf 31339370061863) (lf 31339370061863)) (lf 13893198023) (lf 109412288176133265261609002) (lf 3211535)) (node (node (lf 1515577) (lf 139651399532616) (lf 1515577) (lf 1515577)) (lf 6510272585) (lf 9372026984762366017742) (lf 3547567))) (node (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 9371810785588751548574) (lf 139103322218653) (lf 1153058410315284712)) (node (node (lf 12684861595) (lf 13422362641) (lf 12684861595) (lf 12684861595)) (lf 58829040083011) (lf 61029808365607) (lf 9445881518900173848766)) (node (node (lf 7315365933) (lf 16643981364) (lf 7315365933) (lf 7315365933)) (lf 123709085573325) (lf 68727060930637) (lf 3244315)) (node (node (lf 105565532897432) (lf 16912449622) (lf 105565532897432) (lf 105565532897432)) (lf 12691792315561036808216) (lf 141303419363565) (lf 3391829)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 33539064504365) (lf 131957099724906) (lf 33539064504365) (lf 33539064504365)) (lf 121510733439131) (lf 974899)) (node (node (lf 84023517438318590189256710) (lf 12214255621) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 9445602264933595545776) (lf 105784551419033653416149022) (lf 16980598971)) (node (node (lf 12819112095) (lf 17046683665) (lf 12819112095) (lf 12819112095)) (lf 7315529805) (lf 57731273269289) (lf 141303956119745)) (node (node (lf 11215841098488869093392) (lf 119859250413626) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6107586579) (lf 62129856897103) (lf 3309873))) (node (node (node (lf 647185) (lf 3359083) (lf 647185) (lf 647185)) (lf 34638576148511) (lf 53332555816989) (lf 16712114389)) (node (node (lf 828750302635278484) (lf 327687) (lf 828750302635278484) (lf 828750302635278484)) (lf 116561924391109) (lf 6510338129) (lf 139105067049149)) (node (node (lf 123705863938201) (lf 138548666662936) (lf 123705863938201) (lf 123705863938201)) (lf 6376005711) (lf 1117024664621465800) (lf 3547567)) (node (node (lf 1387141674337476628) (lf 16644571256) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 9003002017000365523092) (lf 140203907735783) (lf 3227961))) (node (node (node (lf 663569) (lf 3473779) (lf 663569) (lf 663569)) (lf 140200686117047) (lf 123709890977997) (lf 16712130791)) (node (node (lf 102265185861787) (lf 10200743953) (lf 102265185861787) (lf 102265185861787)) (lf 5436416071) (lf 7181459523) (lf 141304358953199)) (node (node (lf 10920940892388331929608) (lf 17046683688) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 16040714439) (lf 131407546245323) (lf 3326223)) (node (node (lf 31339772715033) (lf 126458065109076) (lf 31339772715033) (lf 31339772715033)) (lf 5839069209) (lf 9372026984762097385646) (lf 3211591))) (node (node (node (lf 29139004497941) (lf 3441021) (lf 29139004497941) (lf 29139004497941)) (lf 106115691421873) (lf 9298167940976811278492) (lf 1153058410315186360)) (node (node (lf 14832378013) (lf 704529) (lf 14832378013) (lf 14832378013)) (lf 58829979607107) (lf 108203214782563847118798886) (lf 141304359002337)) (node (node (lf 3288719399) (lf 12886392886) (lf 3288719399) (lf 3288719399)) (lf 123709085556937) (lf 13429788193594314162220) (lf 3227943)) (node (node (lf 1531963) (lf 128657491050586) (lf 1531963) (lf 1531963)) (lf 1794139) (lf 132507192074449) (lf 3424599))))) (node (node (node (node (node (lf 548869) (lf 3277145) (lf 548869) (lf 548869)) (node (lf 94905178124558541550665754) (lf 126458870415456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 51133398212635) (lf 141303419314385)) (node (node (lf 10470228117) (lf 3383707) (lf 10470228117) (lf 10470228117)) (lf 106115691323553) (lf 69825498701915) (lf 8389615707)) (node (node (lf 1302559) (lf 15033573472) (lf 1302559) (lf 1302559)) (lf 129207314784459) (lf 135255904026855) (lf 141304358904033)) (node (node (lf 4228243495) (lf 123157516910646) (lf 4228243495) (lf 4228243495)) (lf 8855378520966094717072) (lf 15906726093) (lf 3457321))) (node (node (node (lf 630801) (lf 3195235) (lf 630801) (lf 630801)) (node (lf 68723570810925) (lf 138554572243056) (lf 68723570810925) (lf 68723570810925)) (lf 120410684874907) (lf 679987)) (node (node (lf 3825410069) (lf 704517) (lf 3825410069) (lf 3825410069)) (lf 6644342851) (lf 140202833862815) (lf 16846250171)) (node (node (lf 12819095703) (lf 102264782405656) (lf 12819095703) (lf 12819095703)) (lf 15906480331) (lf 13282196226605860044872) (lf 9482770504547611443392)) (node (node (lf 131954281685136) (lf 136351925076026) (lf 131954281685136) (lf 131954281685136)) (lf 6241820693) (lf 61030076833871) (lf 3473717))) (node (node (node (lf 1302673) (lf 3342701) (lf 1302673) (lf 1302673)) (lf 69823216672799) (lf 68725718605853) (lf 8523817079)) (node (node (lf 50031738724379) (lf 13422362631) (lf 50031738724379) (lf 50031738724379)) (lf 56630151028807) (lf 141302345490653) (lf 9445872513900345131196)) (node (node (lf 8265006124671624741008) (lf 1572904) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7449731143) (lf 59930565173323) (lf 3178765)) (node (node (lf 93696104703966975552176150) (lf 119860189937736) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 47834326425623) (lf 140203773485287) (lf 3522875))) (node (node (node (lf 1543675923) (lf 3408249) (lf 1543675923) (lf 1543675923)) (lf 140200551866551) (lf 121510733455517) (lf 1144050661371723958)) (node (node (lf 4093878299) (lf 1187892) (lf 4093878299) (lf 4093878299)) (lf 1044949476249747652) (lf 1908933) (lf 140204578693311)) (node (node (lf 58827831894059) (lf 14227767348) (lf 58827831894059) (lf 58827831894059)) (lf 62128917192783) (lf 137454927306954) (lf 3227925)) (node (node (lf 66524279119897) (lf 139652204838996) (lf 66524279119897) (lf 66524279119897)) (lf 8120868937) (lf 62129856913489) (lf 3162443)))) (node (node (node (node (lf 172037) (lf 3440987) (lf 172037) (lf 172037)) (node (lf 104466222637210) (lf 138553498501216) (lf 104466222637210) (lf 104466222637210)) (lf 104576584825608357357961242) (lf 9445818464107210014896)) (node (node (lf 30238247673875) (lf 3506559) (lf 30238247673875) (lf 30238247673875)) (lf 106115557171361) (lf 52232909938767) (lf 8523833403)) (node (node (lf 4228112411) (lf 15704662122) (lf 4228112411) (lf 4228112411)) (lf 128657491869899) (lf 135255904018630) (lf 141304224751841)) (node (node (lf 12819243183) (lf 136351656640566) (lf 12819243183) (lf 12819243183)) (lf 6107603027) (lf 139104396091597) (lf 3244331))) (node (node (node (lf 9887797121271134814212) (lf 3408231) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 139100906021021) (lf 139654889193596) (lf 139100906021021) (lf 139100906021021)) (lf 9224371956933029609626) (lf 2007251)) (node (node (lf 101715631349911) (lf 15704342533) (lf 101715631349911) (lf 101715631349911)) (lf 6644392003) (lf 1008928926708908190) (lf 1711436586065690716)) (node (node (lf 1318945) (lf 10201251864) (lf 1318945) (lf 1318945)) (lf 14832738501) (lf 136905372803303) (lf 3195139)) (node (node (lf 3959873587) (lf 14228652116) (lf 3959873587) (lf 3959873587)) (lf 117112149942421) (lf 69826438291535) (lf 3408183))) (node (node (node (lf 1695903) (lf 3408241) (lf 1695903) (lf 1695903)) (lf 11732696719070564040734) (lf 68725987057741) (lf 8523800679)) (node (node (lf 10404224882845128286226) (lf 15033171975) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 98530627489893313900199942) (lf 1013431976714698912) (lf 9445872510601273245884)) (node (node (lf 56628540203047) (lf 14630469672) (lf 56628540203047) (lf 56628540203047)) (lf 14027448519) (lf 61030076801067) (lf 3293453)) (node (node (lf 1107989974287310998) (lf 131954818023496) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 5839167561) (lf 140203773485231) (lf 3277119))) (node (node (node (lf 1812127763) (lf 3506553) (lf 1812127763) (lf 1812127763)) (lf 140200551833759) (lf 139103322218709) (lf 141303956300009)) (node (node (lf 6241624093) (lf 12483436602) (lf 6241624093) (lf 6241624093)) (lf 1044949476249747592) (lf 1892455) (lf 9445881521099734106302)) (node (node (lf 4094009387) (lf 15435874356) (lf 4094009387) (lf 4094009387)) (lf 101553310987325458780586000) (lf 62129722712109) (lf 3490073)) (node (node (lf 136902151184567) (lf 15704342614) (lf 136902151184567) (lf 136902151184567)) (lf 6510157849) (lf 13577312605488242360368) (lf 3178833)))) (node (node (node (node (lf 319495) (lf 3342685) (lf 319495) (lf 319495)) (node (lf 137451571470490) (lf 136354877866086) (lf 137451571470490) (lf 137451571470490)) (lf 122610379350219) (lf 9445818463007429755056)) (node (node (lf 47832446984211) (lf 10200743941) (lf 47832446984211) (lf 47832446984211)) (lf 141300197728417) (lf 69825364451359) (lf 17114833147)) (node (node (lf 6375858207) (lf 16644186232) (lf 6375858207) (lf 6375858207)) (lf 7315497035) (lf 62129454243881) (lf 141304224555201)) (node (node (lf 1450033) (lf 109963645616186) (lf 1450033) (lf 1450033)) (lf 5839151171) (lf 62129856929895) (lf 3457327))) (node (node (node (lf 13691486352) (lf 3539303) (lf 13691486352) (lf 13691486352)) (lf 138551150198940) (lf 53332555817045) (lf 137455464251602)) (node (node (lf 101715631349897) (lf 17046683653) (lf 101715631349897) (lf 101715631349897)) (lf 13758963909) (lf 1843297) (lf 1711436585126035516)) (node (node (lf 123705863954585) (lf 128653061865496) (lf 123705863954585) (lf 123705863954585)) (lf 1695823) (lf 16175145161) (lf 3416479)) (node (node (lf 11363464596172608782356) (lf 15436611686) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 990909030104334484) (lf 140203907735787) (lf 3522871))) (node (node (node (lf 139273) (lf 3359091) (lf 139273) (lf 139273)) (lf 140200686117051) (lf 105180088500219139439820828) (lf 7986798647)) (node (node (lf 120407194837147) (lf 16643981319) (lf 120407194837147) (lf 120407194837147)) (lf 15436677319) (lf 1153045214430625952) (lf 14093884496544902529086)) (node (node (lf 57728186064937) (lf 16107044904) (lf 57728186064937) (lf 57728186064937)) (lf 14966972619) (lf 109412288167125515646877738) (lf 3244303)) (node (node (lf 31339772813353) (lf 14227783764) (lf 31339772813353) (lf 31339772813353)) (lf 8120967255) (lf 9372026984762366017710) (lf 3195205))) (node (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (lf 9371810785588751483038) (lf 139103053717709) (lf 9445854497302812360888)) (node (node (lf 14832345243) (lf 13422960712) (lf 14832345243) (lf 14832345243)) (lf 58829979623499) (lf 56631493189671) (lf 9408965512754617893054)) (node (node (lf 11068532865974057410602) (lf 16912449588) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 132505178595533) (lf 68727060930605) (lf 3277083)) (node (node (lf 136352328261814) (lf 17046683734) (lf 136352328261814) (lf 136352328261814)) (lf 12691900401952093700120) (lf 132507192107217) (lf 3424597)))) (node (node (node (node (lf 10201727113) (lf 3342687) (lf 10201727113) (lf 10201727113)) (node (lf 33539064504349) (lf 136355146301546) (lf 33539064504349) (lf 33539064504349)) (lf 121510733373595) (lf 1007715)) (node (node (lf 100615985504407) (lf 12482723845) (lf 100615985504407) (lf 100615985504407)) (lf 9445602264933595545760) (lf 123710025195727) (lf 17114816747)) (node (node (lf 14966595743) (lf 17046839422) (lf 14966595743) (lf 14966595743)) (lf 7315628109) (lf 66528037642313) (lf 141303419248833)) (node (node (lf 11216124826914795126800) (lf 123157785346106) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14698586323) (lf 62129856897071) (lf 3326257))) (node (node (node (lf 385055) (lf 3391851) (lf 385055) (lf 385055)) (lf 69823216705591) (lf 51133398294605) (lf 2072821)) (node (node (lf 828746454143238280) (lf 425991) (lf 828746454143238280) (lf 828746454143238280)) (lf 1630279) (lf 6510321745) (lf 141304224653533)) (node (node (lf 123708011454621) (lf 139648178307096) (lf 123708011454621) (lf 123708011454621)) (lf 7449747535) (lf 1925227) (lf 3383707)) (node (node (lf 1499191) (lf 16913006716) (lf 1499191) (lf 1499191)) (lf 1098999269653250196) (lf 132507192058063) (lf 3359035))) (node (node (node (lf 1187977) (lf 3506547) (lf 1187977) (lf 1187977)) (lf 140200686117039) (lf 139103322218715) (lf 16712130743)) (node (node (lf 119857371906203) (lf 10201735192) (lf 119857371906203) (lf 119857371906203)) (lf 5436416009) (lf 1594332549051342914) (lf 141304358953151)) (node (node (lf 10920940896786378440712) (lf 12214255668) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 16040845519) (lf 1126030764565946570) (lf 3391763)) (node (node (lf 66524279136297) (lf 128657088397396) (lf 66524279136297) (lf 66524279136297)) (lf 8120885273) (lf 9372022478413690945710) (lf 3227975))) (node (node (node (lf 46732801155093) (lf 3473789) (lf 46732801155093) (lf 46732801155093)) (lf 106115691421857) (lf 9298154428528259072156) (lf 1153058410180968632)) (node (node (lf 12684861589) (lf 1187926) (lf 12684861589) (lf 12684861589)) (lf 12175256455500821782594) (lf 108203214755541699262988326) (lf 141304359002305)) (node (node (lf 4228259887) (lf 109963377180726) (lf 4228259887) (lf 4228259887)) (lf 132505178579145) (lf 16175177963) (lf 3309863)) (node (node (lf 34638710399019) (lf 131956025983066) (lf 34638710399019) (lf 34638710399019)) (lf 52233044189259) (lf 132507191877809) (lf 3473751))))) (node (node (node (node (node (lf 548883) (lf 3342681) (lf 548883) (lf 548883)) (node (lf 94905178115550791936065562) (lf 128657893703776) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 52232909905995) (lf 141303419314353)) (node (node (lf 14228324501) (lf 3408255) (lf 14228324501) (lf 14228324501)) (lf 141300197744817) (lf 69825498701911) (lf 8389615675)) (node (node (lf 2214846487) (lf 15435874321) (lf 2214846487) (lf 2214846487)) (lf 129207314800843) (lf 130857454854342) (lf 141304358904001)) (node (node (lf 7449468967) (lf 126456051843126) (lf 7449468967) (lf 7449468967)) (lf 8855446076609906966672) (lf 139104127639757) (lf 3522857))) (node (node (node (lf 368669) (lf 3260771) (lf 368669) (lf 368669)) (node (lf 68723570810909) (lf 139654083887216) (lf 68723570810909) (lf 68723570810909)) (lf 9224371956933029675210) (lf 13651140118577370775602)) (node (node (lf 84626873552489231146975240) (lf 14630469637) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 5033746499) (lf 140202699612367) (lf 16846119099)) (node (node (lf 14966579351) (lf 12886147096) (lf 14966579351) (lf 14966579351)) (lf 14027432133) (lf 16175145191) (lf 9482761497348356702400)) (node (node (lf 3691421747) (lf 138550948364346) (lf 3691421747) (lf 3691421747)) (lf 12544200348022960848916) (lf 61030076833839) (lf 3506485))) (node (node (node (lf 1433745) (lf 3285391) (lf 1433745) (lf 1433745)) (lf 11732412989545260630046) (lf 53332555767885) (lf 8121147495)) (node (node (lf 50029859659795) (lf 14227767303) (lf 50029859659795) (lf 50029859659795)) (lf 56630687899719) (lf 141302345490641) (lf 9445872513900345000124)) (node (node (lf 30239724216359) (lf 13422362664) (lf 30239724216359) (lf 30239724216359)) (lf 7449862223) (lf 59930565173291) (lf 3195149)) (node (node (lf 93696104730988573316399126) (lf 123158724870216) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 52232641372183) (lf 131407411994831) (lf 3162431))) (node (node (node (lf 1812111379) (lf 3424633) (lf 1812111379) (lf 1812111379)) (lf 140200551866543) (lf 139103053766861) (lf 2039929)) (node (node (lf 6241361947) (lf 12214255633) (lf 6241361947) (lf 6241361947)) (lf 936859236700815496) (lf 1941701) (lf 140204310388959)) (node (node (lf 1342104577880981547) (lf 704564) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 62127843418185) (lf 1941613) (lf 3277077)) (node (node (lf 66524279021593) (lf 14630469718) (lf 66524279021593) (lf 66524279021593)) (lf 5704851481) (lf 13577312605488510992464) (lf 3195211)))) (node (node (node (node (lf 565253) (lf 3490139) (lf 565253) (lf 565253)) (node (lf 137451705696443) (lf 139653010145376) (lf 137451705696443) (lf 137451705696443)) (lf 104576584825608357357895706) (lf 8892402629997261095088)) (node (node (lf 30238650343447) (lf 3539327) (lf 30238650343447) (lf 30238650343447)) (lf 141300197728441) (lf 69825364451415) (lf 8255266907)) (node (node (lf 6375596059) (lf 16107044881) (lf 6375596059) (lf 6375596059)) (lf 1679437) (lf 1908841) (lf 141304224751809)) (node (node (lf 16040468655) (lf 138550679928886) (lf 16040468655) (lf 16040468655)) (lf 5704933443) (lf 16980484301) (lf 3260715))) (node (node (node (lf 1286289) (lf 3424615) (lf 1286289) (lf 1286289)) (lf 139101174472861) (lf 9224362949183415074970) (lf 2056439)) (node (node (lf 88520954912905) (lf 16107044869) (lf 88520954912905) (lf 88520954912905)) (lf 1613893) (lf 1144037465621479582) (lf 1711436586065690684)) (node (node (lf 10625473221738958618640) (lf 119856968712216) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 15906480325) (lf 132506789404873) (lf 3219847)) (node (node (lf 3691405331) (lf 1572950) (lf 3691405331) (lf 3691405331)) (lf 121510330671253) (lf 69826438291503) (lf 3424567))) (node (node (node (lf 1695919) (lf 3441009) (lf 1695919) (lf 1695919)) (lf 106115691405495) (lf 68725987057693) (lf 8523800663)) (node (node (lf 10404368998033204142098) (lf 15435874311) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 98531217785703672605851654) (lf 1153045214564941984) (lf 2089087)) (node (node (lf 10846928735012546469894) (lf 15033172008) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 14966989007) (lf 58830516477995) (lf 3326221)) (node (node (lf 135252279746710) (lf 136352864600136) (lf 135252279746710) (lf 135252279746710)) (lf 8120885333) (lf 140203773452495) (lf 3309887))) (node (node (node (lf 3422773267) (lf 3539321) (lf 3422773267) (lf 3422773267)) (lf 7084410014100092207262) (lf 123709890928797) (lf 141303956299961)) (node (node (lf 10805813403) (lf 1572881) (lf 10805813403) (lf 10805813403)) (lf 1044949476249731208) (lf 61029942616163) (lf 9445881521099733975230)) (node (node (lf 7315234859) (lf 15704342580) (lf 7315234859) (lf 7315234859)) (lf 101553901283135817486237712) (lf 68726792478797) (lf 3162395)) (node (node (lf 136901614297241) (lf 16107044950) (lf 136901614297241) (lf 136901614297241)) (lf 8120967193) (lf 13577312604388730732592) (lf 3211601)))) (node (node (node (node (lf 581639) (lf 3211615) (lf 581639) (lf 581639)) (node (lf 137451705688218) (lf 138553901154406) (lf 137451705688218) (lf 137451705688218)) (lf 122610379350171) (lf 1007735)) (node (node (lf 47832447049751) (lf 327685) (lf 47832447049751) (lf 47832447049751)) (lf 106115288670369) (lf 69825364418639) (lf 16980599019)) (node (node (lf 10805829787) (lf 16912449553) (lf 10805829787) (lf 10805829787)) (lf 5436448837) (lf 66527500755017) (lf 141303956250849)) (node (node (lf 62125695688745) (lf 116560715481146) (lf 62125695688745) (lf 62125695688745)) (lf 5839151123) (lf 69826572574827) (lf 3178801))) (node (node (node (lf 253969) (lf 3228009) (lf 253969) (lf 253969)) (lf 138551351550108) (lf 53332555817037) (lf 16980582645)) (node (node (lf 6789122479188201341064) (lf 1187847) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 14295834821) (lf 6510338141) (lf 139105067180253)) (node (node (lf 123708011454623) (lf 131951596797976) (lf 123708011454623) (lf 123708011454623)) (lf 5436465227) (lf 16712016073) (lf 3449251)) (node (node (lf 1387139475112869908) (lf 15705047146) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1098999269653364884) (lf 132507192090831) (lf 3178809))) (node (node (node (lf 270353) (lf 3391859) (lf 270353) (lf 270353)) (lf 106115691372719) (lf 105181121517887267174711324) (lf 7986667575)) (node (node (lf 120409073885339) (lf 16912449543) (lf 120409073885339) (lf 120409073885339)) (lf 15436726471) (lf 7181492323) (lf 14093884496544902398014)) (node (node (lf 10920724719606218145800) (lf 16643981352) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 16040714443) (lf 109412288176132714901618730) (lf 3260687)) (node (node (lf 31339772813337) (lf 119860995244116) (lf 31339772813337) (lf 31339772813337)) (lf 6510272537) (lf 8855513644349823500462) (lf 3342661))) (node (node (node (lf 29138736029715) (lf 3391869) (lf 29138736029715) (lf 29138736029715)) (lf 9371810785588483047582) (lf 139103053717661) (lf 1153058410315284664)) (node (node (lf 10805813397) (lf 14227767313) (lf 10805813397) (lf 10805813397)) (lf 50033081278531) (lf 61029808136231) (lf 141304359002361)) (node (node (lf 1433647) (lf 17046683700) (lf 1433647) (lf 1433647)) (lf 123709085573321) (lf 13429734148749316948012) (lf 3178785)) (node (node (lf 136351858475160) (lf 123159932829786) (lf 136351858475160) (lf 136351858475160)) (lf 12691900407449786056728) (lf 132507192107185) (lf 3359063)))) (node (node (node (node (lf 13422952585) (lf 3490145) (lf 13422952585) (lf 13422952585)) (node (lf 68723570860085) (lf 138554169589866) (lf 68723570860085) (lf 68723570860085)) (lf 122610245066955) (lf 1007667)) (node (node (lf 10604445847) (lf 1572869) (lf 10604445847) (lf 10604445847)) (lf 9445602264933595480224) (lf 140202833862875) (lf 17114816731)) (node (node (lf 10671579287) (lf 10200875032) (lf 10671579287) (lf 10671579287)) (lf 14027432139) (lf 66528037642281) (lf 9482770506747171700960)) (node (node (lf 132504104607919) (lf 126456320278586) (lf 132504104607919) (lf 132504104607919)) (lf 14631469267) (lf 69826572574799) (lf 3375413))) (node (node (node (lf 647199) (lf 3441003) (lf 647199) (lf 647199)) (lf 69823216705583) (lf 68725718605909) (lf 16980549845)) (node (node (lf 828750302635278472) (lf 12214255623) (lf 828750302635278472) (lf 828750302635278472)) (lf 47833655337027) (lf 6510321697) (lf 141304224522429)) (node (node (lf 123708011454617) (lf 426024) (lf 123708011454617) (lf 123708011454617)) (lf 5302214727) (lf 61030211084387) (lf 3178761)) (node (node (lf 34638441930791) (lf 17047224446) (lf 34638441930791) (lf 34638441930791)) (lf 5839052823) (lf 132507192058031) (lf 3391803))) (node (node (node (lf 1319057) (lf 3539315) (lf 1319057) (lf 1319057)) (lf 140200686117023) (lf 123709890977949) (lf 17114783975)) (node (node (lf 119859250970779) (lf 327697) (lf 119859250970779) (lf 119859250970779)) (lf 99135754491495030974873608) (lf 15906709701) (lf 141304358887647)) (node (node (lf 89464347826477860678582280) (lf 12482723892) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 8781650092566125297862) (lf 137454927315179) (lf 3490067)) (node (node (lf 66524279136281) (lf 131955623329876) (lf 66524279136281) (lf 66524279136281)) (lf 6510256201) (lf 1974385) (lf 3342663))) (node (node (node (lf 46732801187861) (lf 3506557) (lf 46732801187861) (lf 46732801187861)) (lf 106115691389105) (lf 9298167940976408625308) (lf 2056315)) (node (node (lf 14832345237) (lf 14630469649) (lf 14832345237) (lf 14832345237)) (lf 12175328513094859710530) (lf 108203214782563847118569510) (lf 141304358969585)) (node (node (lf 3154468903) (lf 116560447045686) (lf 3154468903) (lf 3154468903)) (lf 132506252353741) (lf 139104396091627) (lf 3375401)) (node (node (lf 34638710399003) (lf 136354072559706) (lf 34638710399003) (lf 34638710399003)) (lf 52233044189211) (lf 141303419347177) (lf 3490135))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3359067) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 94905178124557991190806554) (lf 131956428636256) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 52232909840411) (lf 132506789224625)) (node (node (lf 14228357269) (lf 3441023) (lf 14228357269) (lf 14228357269)) (lf 141300197744801) (lf 69825498701903) (lf 8523833451)) (node (node (lf 4228128799) (lf 15436226662) (lf 4228128799) (lf 4228128799)) (lf 119860593524939) (lf 135255501365446) (lf 141304358772929)) (node (node (lf 7449600047) (lf 128655075131446) (lf 7449600047) (lf 7449600047)) (lf 1728595) (lf 16980517101) (lf 3162411))) (node (node (node (lf 630813) (lf 3309923) (lf 630813) (lf 630813)) (node (lf 106115557187741) (lf 138555109113976) (lf 106115557187741) (lf 106115557187741)) (lf 8191345281055680184474) (lf 2023669)) (node (node (lf 84122774184073) (lf 15033171973) (lf 84122774184073) (lf 84122774184073)) (lf 5570617411) (lf 140202699612319) (lf 2072701)) (node (node (lf 14966841503) (lf 109961363914776) (lf 14966841503) (lf 14966841503)) (lf 14832771277) (lf 16712016103) (lf 3162371)) (node (node (lf 3959857203) (lf 139650460008506) (lf 3959857203) (lf 3959857203)) (lf 121510330785989) (lf 69826438324303) (lf 3522869))) (node (node (node (lf 1695889) (lf 3342703) (lf 1695889) (lf 1695889)) (lf 11732696719070832541726) (lf 68725987057749) (lf 8121147479)) (node (node (lf 50031738740763) (lf 704519) (lf 50031738740763) (lf 50031738740763)) (lf 56630687883331) (lf 123709890896033) (lf 9445872513899808129212)) (node (node (lf 56628003282983) (lf 14227767336) (lf 56628003282983) (lf 56628003282983)) (lf 100949364644900102929465414) (lf 59930564976683) (lf 3244301)) (node (node (lf 104465954168982) (lf 126457259802696) (lf 104465954168982) (lf 104465954168982)) (lf 103367511432038389123694614) (lf 131407411994799) (lf 3211583))) (node (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (lf 140200551866527) (lf 139103053766813) (lf 8121032761)) (node (node (lf 2214830101) (lf 12215001142) (lf 2214830101) (lf 2214830101)) (lf 8560226109437932765320) (lf 2007237) (lf 140203773386943)) (node (node (lf 1342130966160048171) (lf 14630469684) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 62128917192781) (lf 68727060930667) (lf 3211543)) (node (node (lf 11511308765289750265880) (lf 15033172054) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 8120868889) (lf 13577312605488510992432) (lf 3342667)))) (node (node (node (node (lf 73735) (lf 3178845) (lf 73735) (lf 73735)) (node (lf 1126004373065261210) (lf 128658296356966) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 104576584816600607743361050) (lf 9445818464107209818288)) (node (node (lf 47832447000599) (lf 57349) (lf 47832447000599) (lf 47832447000599)) (lf 106115557105825) (lf 52232909938719) (lf 8255266875)) (node (node (lf 4228112407) (lf 16107315312) (lf 4228112407) (lf 4228112407)) (lf 5436448843) (lf 66528037642343) (lf 141304224686305)) (node (node (lf 16040583343) (lf 139650191573046) (lf 16040583343) (lf 16040583343)) (lf 5704933395) (lf 1135039063399416012) (lf 3309867))) (node (node (node (lf 1679505) (lf 3457383) (lf 1679505) (lf 1679505)) (lf 105565801365660) (lf 9224371956382669815962) (lf 2023635)) (node (node (lf 101715631349909) (lf 16643981317) (lf 101715631349909) (lf 101715631349909)) (lf 11953832472922519257092) (lf 1144037465621381278) (lf 1711436586065559612)) (node (node (lf 123705863954589) (lf 123155503644696) (lf 123705863954589) (lf 123705863954589)) (lf 15906611405) (lf 136904835915977) (lf 3227907)) (node (node (lf 33538661834773) (lf 14631305306) (lf 33538661834773) (lf 33538661834773)) (lf 134704470204565) (lf 110620845065368920025317422) (lf 3473719))) (node (node (node (lf 113261375897744) (lf 3457393) (lf 113261375897744) (lf 113261375897744)) (lf 106115691405487) (lf 68725718556749) (lf 8523800631)) (node (node (lf 10404369013426501156891) (lf 15704342535) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 127007486189767) (lf 9445746397716005126304) (lf 69826438225983)) (node (node (lf 10847144912193109417990) (lf 15435874344) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 16040730831) (lf 109412288176133265261609034) (lf 3162383)) (node (node (lf 135252682399894) (lf 138551887888456) (lf 135252682399894) (lf 135252682399894)) (lf 5839167513) (lf 140203773452463) (lf 3350935))) (node (node (node (lf 5570256915) (lf 3187075) (lf 5570256915) (lf 5570256915)) (lf 9371810785588751548590) (lf 139103322218701) (lf 141303956185273)) (node (node (lf 10537361557) (lf 1573009) (lf 10537361557) (lf 10537361557)) (lf 1663051) (lf 61029808365639) (lf 9445881521099197104318)) (node (node (lf 7315267629) (lf 16107044916) (lf 7315267629) (lf 7315267629)) (lf 114912858317001) (lf 68726792478765) (lf 3195163)) (node (node (lf 136902151184537) (lf 16643981398) (lf 136902151184537) (lf 136902151184537)) (lf 8120770585) (lf 132507192107241) (lf 3342673)))) (node (node (node (node (lf 40134926082057) (lf 3277151) (lf 40134926082057) (lf 40134926082057)) (node (lf 1548349) (lf 139653412798566) (lf 1548349) (lf 1548349)) (lf 121510733439179) (lf 974947)) (node (node (lf 84022336846697872777953286) (lf 425989) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7121298999747529801888) (lf 69825364418591) (lf 16980599003)) (node (node (lf 10805829783) (lf 16912621692) (lf 10805829783) (lf 10805829783)) (lf 6241787981) (lf 66527500754985) (lf 141303956250817)) (node (node (lf 62125695672361) (lf 12482953274) (lf 62125695672361) (lf 62125695672361)) (lf 6107586627) (lf 69826572574823) (lf 3211569))) (node (node (node (lf 385041) (lf 3309929) (lf 385041) (lf 385041)) (lf 1564735) (lf 68725987057755) (lf 2040053)) (node (node (lf 720660063086346376) (lf 10200743943) (lf 720660063086346376) (lf 720660063086346376)) (lf 14295867589) (lf 53332690051153) (lf 139105067180221)) (node (node (lf 106113677893785) (lf 136349643374616) (lf 106113677893785) (lf 106113677893785)) (lf 5436465223) (lf 136905372803273) (lf 3482023)) (node (node (lf 1387141674136125460) (lf 16107700336) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 1098995421161226388) (lf 132507192090799) (lf 3211577))) (node (node (node (lf 401425) (lf 3424627) (lf 401425) (lf 401425)) (lf 106115691372703) (lf 123709890978005) (lf 17114800375)) (node (node (lf 120409073901723) (lf 17046683655) (lf 120409073901723) (lf 120409073901723)) (lf 1646665) (lf 6913024067) (lf 115457101795695841518534718)) (node (node (lf 10920940896786848227366) (lf 16912449576) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 14966972615) (lf 138004750246123) (lf 3293455)) (node (node (lf 66524279136309) (lf 123159530176596) (lf 66524279136309) (lf 66524279136309)) (lf 8120885321) (lf 9372026984762365821102) (lf 3162439))) (node (node (node (lf 46732801122323) (lf 3416479) (lf 46732801122323) (lf 46732801122323)) (lf 9371806279240076607646) (lf 8265136760400524181660) (lf 1121531563521933496)) (node (node (lf 12684894365) (lf 14228267092) (lf 12684894365) (lf 12684894365)) (lf 58829979639883) (lf 108203214782563847118798918) (lf 141304359002353)) (node (node (lf 3288719403) (lf 102266795671606) (lf 3288719403) (lf 3288719403)) (lf 132506252353743) (lf 13429788191944845393964) (lf 3277089)) (node (node (lf 136352328261784) (lf 126458467762266) (lf 136352328261784) (lf 136352328261784)) (lf 12691900407449651839000) (lf 141303419363561) (lf 3408215)))) (node (node (node (node (lf 237585) (lf 3514795) (lf 237585) (lf 237585)) (node (lf 68723570860077) (lf 139653681234026) (lf 68723570860077) (lf 68723570860077)) (lf 122610245066907) (lf 811091)) (node (node (lf 12215107735) (lf 13422362629) (lf 12215107735) (lf 12215107735)) (lf 9445602264933327044768) (lf 123710025195679) (lf 17114816699)) (node (node (lf 12819095707) (lf 10200973336) (lf 12819095707) (lf 12819095707)) (lf 13758980293) (lf 62129453998121) (lf 9482770506747171700928)) (node (node (lf 105564995960976) (lf 128655343566906) (lf 105564995960976) (lf 105564995960976)) (lf 1744981) (lf 69826572574767) (lf 3391797))) (node (node (node (lf 647215) (lf 3457387) (lf 647215) (lf 647215)) (lf 69823216705567) (lf 51133398294557) (lf 2007253)) (node (node (lf 828750302635262088) (lf 12482723847) (lf 828750302635262088) (lf 828750302635262088)) (lf 56629748359235) (lf 12986944728738600452128) (lf 139104127525053)) (node (node (lf 7084274890716363292816) (lf 12214255656) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 7449731147) (lf 61030211084363) (lf 3211529)) (node (node (lf 93696104730989123407855654) (lf 116561655005256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 52232641470535) (lf 140203907735759) (lf 3440955))) (node (node (node (lf 1450129) (lf 3252619) (lf 1450129) (lf 1450129)) (lf 105015911309487) (lf 121510733455565) (lf 17114783927)) (node (node (lf 1286173) (lf 1187880) (lf 1286173) (lf 1286173)) (lf 114912455614661) (lf 1941737) (lf 141304358887615)) (node (node (lf 10920940896786848227336) (lf 1572916) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 1712209) (lf 130857723322570) (lf 3522835)) (node (node (lf 31339638497305) (lf 136353669906516) (lf 31339638497305) (lf 31339638497305)) (lf 8120967253) (lf 62129856946281) (lf 3408201))) (node (node (node (lf 83418980732527781374738436) (lf 3539325) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106115691389089) (lf 1826911) (lf 8523849851)) (node (node (lf 14832607389) (lf 14630920282) (lf 14832607389) (lf 14832607389)) (lf 120410416455883) (lf 108203214782563297027211302) (lf 141304358969569)) (node (node (lf 4228243499) (lf 12214517814) (lf 4228243499) (lf 4228243499)) (lf 132506252353737) (lf 132507057873101) (lf 3408169)) (node (node (lf 34638576050203) (lf 138553095848026) (lf 34638576050203) (lf 34638576050203)) (lf 51133398278219) (lf 141303419347121) (lf 3178841))))))
set_option maxRecDepth 524288 in
private def p2313253 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f8642887e08f3f0ad41dd4615912222bc3cf867d0c2a074455d8b630c4e195c459868b0cfe1a24343889b11622294455889d04521b1436184670b0918563cf861d0c3618544578b251126002c55d8b670c4e196432b88a3115222cc44b81b50f3a1cec4148b5d0cf614342988535115a227c2cb8b5095771e7c55d88ae8f3f22bc574879f16d2196c44c8b6b112d2da60e88b628fbf189c33d479f95d222bc44b879f0cb62dac44c479f83a20224006800b00122da4286889d0e321c3438b88a7116222b45b588991656226c0d3821d036e1e7c39987df0a6a227c1b482dd077a228a5b5c1d311292da60e886370ced2d7e3558b5b958221ca574c8af15d2225c592889300162d745af86270cb6196444c88a9034a06d43cf87330efe19ec29a889f16b622525b3cb5d16c52d7e5af8b638c6e19d2593c4e90d760ec2574c8af11462c9c5af8897113a1c0438b88b3115a19342428ae916c52d96399879f15392d8e1e483d111422cbc44f4ae98016196c32c8899115206942cb8ae896c31a743194b5f964a224c5aec1ef11392d6e0048b59829214640ad47f990ce1fe23fac8830fe92d5e020824516ab1d5442287ca96a7161c3604b51858a13da5a7c39b0c650cee19c833a8eb3206c398c0410e621d625a6c21d04052d2e197803296932acc44d4b27964e229a55dcabb11392d1e3528632968b192c2d586d096871a843194b41834a06d2592cb2511452cfe2c480328f0b056c39cc7390f091e064338780967b161c59dc2b509d12ce62c580f500652cde2c48612966b161c3614b338b1600ca598c5b90a05291652287a0965f18e4596c5350ced2cae12681ca95fb098c57e4b29890a193436a4b25811e22641ed83d507b20f3c45788a7113e228431c8b25164f1c6444e4b258cb62c5a591c3590c212c862e686e8963f14c43384b1d8a5619c258dc4910b4e1b5a19dc33b0da12c6631b8670962f14d43384b1590ee1e7a589cac10da52c46234846d00652c3e52e877c8ed7207c3b54aa39486165c4328aa314ed2c3634f8214961714dc3384b098b4213fa583c2b107612c165218b038e6a21923b6c86f0ed92b1631e8ac496030ad41d84aff8daa0d143694afd8d3e083a57dc041019a1d443b7c8710edd2bc61148af095f316743684af790d220bc27c4af5876218c43604af3856e00ca578c699041d1e0e3d1815b0e6f1cdc3c14aef8c4a1e74441885295db08a41084aeb88e611d40194ae9836a2b9e3ce8ae58e7622043684ae38b721baa570c4730d812b7e357886315bb21dc43a4adb8e3219c256ccac10f392b5e31c867695ab069c0da4ad394ba1e72568c69708512b3e399882a959b0dfc2684acb8736115c21447a78e721e9a564c86310ee1e7c0da4ac78e1a19d255dc7010e1a2aea3f8c8770fe12b1615a846b07612b0e4308ac19106220255fc86510ce213255ec4370d5d2aee459867f11611de642f8778957307ac3394ab784021eee39d87ba8a1316e42844ab58df61b02559c1a71563002c0da4aaf83d619d2556c53315570ad41764aa9801606d444b4aa78a4e19c2552c5810d2a1b0a551c867110d2a863a987db90be1f6a54fc5290a0d2a0e541879e8f1b21143c64a9d834e08740d84a9b834a074c0a481b509f61e7454cc88310512a5e07f847906420cbc2b04a958cae1bfc33a4a8d86422a32535c35914d52a4e2e78359009d2a2e32c863294ef190c3694a6b831e013a52dc6570dfa1ba252bc67d14d6281434689f5151629dc5498a5714d6281434689f5152603543408a0b0cfa2a2c53b862b14b61b22549c67d042629de5358a050d0229da548c59314052a3e2c686c0951b0c8c3604a8b94d628143408a0b0d1a27d44818a8988ca119c0194a878c7618ca542c5bf0dee1ba2541c87710c52a063d7882f90a220ba53ec14b149329240034a7b80e606d2537c08f038129b60a481be94d729b433e82130cfa240c5378a0d14f629ac2b1855d14da29e4505868313ea0c140278265042929ee5378a0d14da19f4133821494f308ac2c24a6f94da19f4481867f141629e4109867f141608ac5374a798ac21614115821294db19f44818a7b01e229e406b8a5514d6283433f8a6f141616145364a558aba29542b14a7994f229ee33e89031502035c06a820d14f615742b18585060a282c027867f14f92a0633e89f50d06282c1068a7b14ff16042ae4a7d84ca283253dc11f1206063c02785c906aa2834536867f0d12282c4fa80d50b0929e64fa868314ef282c11489b094eb19a4539c86314e31ccc3cf81b094df240c34489f5060600ca536c67d0ac129ae2e585c9009d29a63a88a6780561cb6396874494cb164c27c47278e4e001a531c00700561c9c437874294c321bc3934a5f837e218452ec8830f51296e4818a598b1a00ca52bc687141a035406b890314ae013c252842505fe00ca52bc687141a09941064a55864600ca529c0d5006516162c2803294a30c142528424949f18f43644a4d8c9e08ec3694a4b8ca213da524c0410e5621c43a84a478ea20102522c73510f1290e28786450cd1290615a89c4947f25ac287896e947b28cc1d882b5147728e44f383e9138128e61e983d7138928de4bd83d712fd28d64bc81d712bd28ce5178a3113a60f4c4eb4a3187be0f344f34a2f93be27bc1e48a08945b03bc06c80430065) (q (ReplayFast.packedGroup 6 0x219423e4bf78a6219da5eac24d04192f3e31f863297831a9410647b38fa21eca5ddc82f09ed2ede34386d2975716442ae441b8836083a5d4c6f70b7219745df4b9b85aa0baa5cbcac30da12aae02f805d046e2aac5d4829e963b196458e4b8b80c2017c2c8860f17aa15f448385a112152aae02f805d172d23ae5e286d090cb219426846bb8a4e140a022c41300c20174016802f008a11e426888fb0d76191c32689130dfe246a35dc41300c20174016802f008a11e42688b8b0826018402e802d005e011423c84d10d76244c432c71911dd1aee47d8045005e00b423d88ff122e1a0c2468bf715561aec28685350da2244c46f888710ce219433481e111c520b629a8aaa8d772aac2948533120e165c487404597360114475890e808b2e6c5fd8bab11e62edc48d86bb1226011447f802d005e10c4481847715561434294882d120d2ede5dd8b9a97571aec5cd8bab17f6240a5d5c3e912252e6e35d891308262e6a555c06100b62aaa416c59710592e6e030805d09a22da648183d311f520b6322806100b61a2424186d1110e22144338877105a20241f488f3056a0b9415d84f70c3e1354204890b05de2f0235dc0450c7623fc209806100ba2da4487875312161a345db86bb0a4e241c26a85931736240c5e78675177e246c3258baa977f1a4c3744bab8a4e241c48d84830da2221c433882d177e2eaa5f7c8890bd6213e428884e97371c2c26846bb976e18ec016802f0ce21aec385890308ee2fbc5cd88fa97df18ec2744bb7808a1d4c4858b69121e23fc209806100ba016c016802f0c82195c32c865b1236241c47388fb0b2a13542468bb709a2240c23b8baf110e219c4168b9b177e0bb4479851116a12efe2868bbf09f12ede47d863b005a00bc35d866b0e1613a4481847717370ad4553c3d111e51d4e34a8a7e808b2e6c3a9891317de011434a8bb6808b18ec02280470bae175432e86f5154d2fbe31d8045008e1aec2c085d70baa197455347539736104c030805d00b601140168047005e2fbc35d858109a2175448184770ea60fa4479852905d91d4e15a875297df104c030805d005a00bc5f7890717f211dc2688bfb8e2623ba5fcc63b08d6240c1f488f317eb14a459d4bef808e2e6c02284eb0bb217543498bb7808e00bc1838560973718ec209806100ba00b4017858716d2244c5cd890308ee0fa4479853316752e6e38784d096d3161c030805f0e1214c4309475387d223ca378c75300811bbe377862d0de1298629284e891d71c4447748758d2a18ca40ec5270ce51ea60208755108a1ddc096473b8df62da239ac81f10391cce34085670d55104e20988ee8dcb2f9c357441397ea1b94489873311ce1c0432b8a61122e23ec5db8431082608dc12988eb03561cd45c688e28e6b18e4439873b0f5219d432a81d103de2e6c0e0441397ea1b94489873311ce1c04530805f00ba00b414f829d03a2085c11988e3034a2f9c20946b38e6a1e840d8441397ea1a7c10b8bb70dca244c31c8a61122e10c435786b30d021a0c2b2890b082623fa399c70100be017412c81eb053d1b9647d88e317f223bc5fa843114c2245c37288630e6621d45c688eb04a62edc02f805d08ae130c47f829d0d06085c3574b8d8d0a087435746e591f62edc5c6864700c2016c33483d70a1a2fba209c39b082618cc372855a97f30f4c4814bf787ae23ca530cbb7008e010c230846b09551dd60038a610ee92fd65db8047008612bc22b84b097e718e433a4bf18b2e1b425f7caab11e52fb65e284fc97d72a644394be98c4213e25f3c87f0f4e06c25f2c5e5110322045f1c88310912f865ad86ae97bf2d6c3684b05960a21e25eec6a30c652f6e2c98bd989aa13da5ebc1a503612f56030805f0e1214ac3084baf8d0e2eba5e9c5810ac12f461658aa1954201025e7c70d11dd2f3603d81b49797052427c4acf8292189427c8acf10a92f260df8bc7910e1eb643387ac978b221c5e1c86710592f0634a85810ab52efe0a488de97771bec4774bb7976e23ec47b805d00b600b41e78bba977b240c1e488f69777236c04380b6976f23dc47d8bb7079a244a5dbc043013a017402d802d176e07b45dcc087017d2ede021809e976b1a6c2ae4bb38862133a5d8cad303812ebe2ca86d0975b11842124bab91de2ea60f588e6974f1a5c22d86c4974b1a4c37b86c097471a4c3604ba18b4213da5cfc4850da12e7634f86ea9737023c46d4b9986d217925cbc23704760a7411488ea972b168427c439387261c9a5c9c69904191cae438872a94d329a40204b91811e070a5c7c1a503811d0e3a1802a971b078446f4b8b92361ca638388ee8e4f1ca43934b8980f606ca5c3c1610816102406180c905f20bcc53147e390de1f8a5c2c39b08512b8631e8711170a2cd42c58ae0970b18f436286c308ea2cca5c1c67f0d5e21cc39d888114992cde1be8b3697030ca419284e896ff16f42814b7d80662a3e2378a8e96f704ec23884cc96f311c40194b778dd21bb412e8a6a96eb16f43084b7196d616345b84b7396d6162c5b8ca8916df00cc5b6c22d0d892dae54486c090731a4c34b8a29090627f2202c6b110e61cec41c88530a9e10143124b6984b21a4c3764b67859e14025aecb1109a52cd6116803295d318f459a4abb810211b41dd48ab8c861b4244fc52d0a052246309818d0c11) (ReplayFast.packedGroup 6 0x2592666c9d713aa12044e94ccb8ede291a664c94303c2257a663ccc703b607844ad4cc7927a075c49f4cc5993a330e3458689133132fe65f8cc113ea12344f34cc1890612144f24cbf941a27cc2408a00907320e45044cbd835606fa65dca09086e27f265cc34d06ae0baa65bc3d312910d8e1b3836314d132d64f589ed13d21a042c98550994f329c49d41dd83ba24fc0f2892083bb07740ed891c996725341f489449963048406d4caf941a10dc5004cad9316268c6488a28995715fc2ae4ca98d0a1a044cf4ca792463244490430b86a60c2a652c35705a9328e341868113f12e5626a864b17293286502843713f1327664e8990993f08ec4bc4c9d992225e264dcc9113122ebc4c34c99943e289450b8c978b26153a64ac12101b1324e0238043095d3246327823b0da9323e49d8a0d07d62742256c049095d12a6256804b09513236342867f134d2df6092809c96132c245b9cb7307d20fbc4974b73938a0fb44934b09941224dc1f589cc95e30ac4172485b90ba216a548ca911409220e02d801c90ef244c0194871925a023c4c0486793ca10dc4f3485d90ba279c1ed892e904f217c41388670d5521be1db80fd0761214622f885090cf1ab410e8969086e259a42fc6830d0a266242ec3d307da24aa42dca0913de0f5449b485992d225941e9897090af202427d83c38786070a42ac51d0c8e19a2429c91f03da256a428c4630065209e41389990d061aaa422c639106b14bc33b4827933610dc4cc48258e262df2411c69716e520863258b08903319840e747cf849a2bc200cc053001e0062015c7cf00551e6e3e7879a80832064020475b908a1d6a3a4c8450e911cbe422872e800f217c003481f90be20d2400c85f10011ee642f87b88ec7217c3b1474190be1d0226dc87109b51f9643887e48f1321c43c4476190e21d823aec86f0eb91f1643787c48f0f21bc3c3479390ce1e4a404c87710a901c643b8070900f21dc40447bd90ee1ef23c8c8830f211f46441880682e71f440b947558fa21d523e1c7d10f851d3640f874c901b207c40647fd903e1ff21a3c851068d062642881888c4b217431247e990b618923c9c8570c491e4642986248ebf216431244db9046136a3aec82109b51d6e41284da8eaf209c26d43478fd20d1a0c4c793031105ce3c8817280e31d6c03847558ebe01c23a6c75d00e101063ab80408e931d54020402b8e9a00aa3a3c74700551cbe3a4802a800f1cbc0034c8b8d46158a202c68108092e1e3478b869537194c54d4b558b2e2d52621c6a31885319e3268c66964f18ec5934a7d802629f25b9c71116e528f63328a3c99131a8c1064c2f8c9e30ba5cfc64d173d2c2626a8b08983f190c33442718a5209c25bdc1e9183d29363898b7a8133004404c419b80ae066a096c055025901fe005807e859b1a2c526419980ae066204bc011012d0536009814c829f004c0a742cb802a0b2a157c0150599003600682ae86d701641b54a858d262a12528c6a114a10066004801886db01641b64c5d8cfe29da39dc70d18b90e1632f873a870301841c0438380c20e120d0c0610705017e02f81a0833f017c0cf41a380be068a09fc05d027d050e02e8142828301740a04c1d863e0c2260dcc1d1835321e07f8234990b04f42694c8391021b4a640c3050ab531fe305834f0c25317634c863518b920fe428883e8f43219c3d04c7d891a275241dc87710751d46076829a8e8b19745ce41878cfe31d42d380410ea221c43a281870ade15b40154c7b8242083a63cc39113a531de1be84ce8aff15fc019474f8e9e01025ecc2c517b131d62268c73844a1aba0c3c6ad0d560894111844b005506160c38185037d31c603c8225036531be07481b28e9700ac40c874a98db1a04635c5670d5931a621b89d498cf0da45f28b9e98cb2ebc5ad873298c704ec14e4c618cfe1ab262fc63b16e11cae39580068e5b0664015872d0f2d2df631d8b7c8fa721c43e94c5d84521b0a62dc0ef010d316644085e698af1a0c62ac4370d55314e047892898a30de42654b558b32166c0208b550491313e2d086d097c71794414cbe3105131361c889d498971c6c1bf86109893179c3568c4795ba212a622c2b309d1310e10a820d01e22952620c3c503851f5e43787d6987f1a842ae4c3d835608ec1014c3b949a25e261ccc390c9e19544f94c3992fe19344c74c378c8e19244bf4c35942e19344f44c33873611843628b85186310940788a8d006509c6167850684df09c4024826e985f090c24b86d4985b19842834c2b841a084c13080da98530b441a583590c19309e1308a6a96f311bc5bc4c25806208ba611c6570dfa19c2610c3690b2614442b385e4983f095c04d81ca983b1a7435289a69837280434f899890ab21543124c0d8ca6052460684f69833170413286ea982f161c5d24c1584d2013a609c1a7034a25da608c30908551d3e437874e981f03ec59947698082025c3aa88450ed12ef60d381b088fb23ec0228bbd08f9303654081be98171bd432b8bbe981306945374b9f8cfe2e7a603c565180b19fc3554aa78d422d3a23ec8fb08fa011422b8903105a2a9a601c65b0c6511f6209847c9803196c0e747f390ce1fca5ffc5c30dd12ef622d846117792ff62c784e897f70b442834bbb977622225fcc7010ce9219638b8b1c88fb018402e802d005e))) (q (ReplayFast.packedGroup 6 0xbe0fc8697005e246c4f1839b08c218f436286c11862317c2c08d85045d00be0178d88986704b425f402f8d2e18f466f802f03c2244c5b889b8805f18f434b84610d820e6c0fc8ce51b2611fc6198b85084a00bc0238a2d1b220ee26c9c63d0d2e118436081f91b26317c2c0858712162ebc4874d938c7a1a5c23086c50d820e6c477822f186203c407d842d07720d4c6c8c5811839339631e869708c21b1410b8d0899bf18f434b84610d8a085c1cd81a703f2237c4aa8c3119be221c6c78cc9192b08b459a8a8d192a10b266fc63d08c20e6c46f8c3108fe250c66f882319ca25426c7c7a10366348603983b499270e046498a2b1a42363624289f09a43255c4f086391a4227c222ac02b10261152649cc931236361c4f14c93992636226c5c18115f530c634b86c5186210a26c4c8f70d2e317c4d54c93834e324c6c3c6350d2e118436286c1073630cc2c0858d0066361607880fb085a0ee46c1c3531839324e31a869708c21b1410b81f9005a23ec649822f170a2aac0608b291af735ec1014d81892612446a8872b148e08f42d48a769a4f161c6934d7f8b6214026bec595059935ee3e1888c9a5b34b43688d798a4e14c46bbca030b2e281a552c63b154935d61f0893a889301dc0034445889211145334d7383c235160d38d449abb156c6ae86c69ae3165c16642a3854600326b7c38d071e1c9a6b6c6710cea33ac6b581ef1242149c67089309ad735946b4cce112f1359e3ba812c9acb149c4d94d639aa220246b0c399000d357e31e8cde9abb0bbc6ab4d5b86d216542f24d59920a23345344d57886210326aac073076d354e03481b49aa313646a7c3971011353641781a709aa20241cc83971a9613e42d28a489a97051c5244d4987d227425cbcb970cd1340668089a89a8f07a40e34d45843206c26a1c149172935061cc8397018e292269fc9a903d625ea69ec7930812102c68684d7061e0cd406182fd0fc61d0a693c2170d950e061c08d2713c2282c69dc3c913e1349e6938a329a7325f469bc6610a05349e6938a0d13e60f244f14d3583de26f2699c7bf10162e1c1004d278c7632fc66a8d2713a627944b289e70716069c6998d2913d6343447389e89a6714d4697c3dd1381349e6938d2f1a63258c1e489689a5f34a431d8cbf19aa069c6928aa11a5e0e241e48a051a1a280a697c9d513b2276c1c88d0c9a5b32444c18ab9136134ae0f789ae9a5318ec34a85810d821b0c274832b08ef03fc23b4d278a6a349669189d707962712691c3c910ab0f444df4381997e335431f88550702282c4b989f112ae28ac690c3d1139e14d45508d21142a33844c64d21957226ea670cc910476074c0a48d1c870318fc1c08a0d123627cc1e88ce113a1214e31f86950b022bac36043818c7e32fc66a81f9070224f44b4896507a20f544b0891f0a6a2a8433d896b03a207bc0f688530292327464f8d1d978e32f21c0ccbf19aa069c1c089f513ce0e4468e89b09a3f342436a4d1d920618fc66f8a051a1a280c68dc52711cf19643384381834e32fc66a88e712920e0444387ad178626b447d863f19be27ac68d867b0ce22ae40e8865912fe27a411d8a6c9a371434293853513d227045ca83eb02923466675897e91cf18fc1e883d511ce23fc4e18ce1856a14d4338862f09d221bc52c48e7834e18fc66a839119c2239a68bc1d11779239e0d38ceb11ce221c3d689431352327c4bc8aa103a606fc0a489b299c318fc6708d0d1a2a19ec33881ef0cb224c268ac5270a6a271a670c63f1a02338429a8d1383de19ea688c1d314d92ae632d8ab89a1f08ec0e04d0d89aa16844048d0b910a1b42684c8871a0f1e845de4d0586b20b42681c1eb136d34064e488f319bd241e48389b319be283a67fc5270cb2140242ac85519fb282c67cca2719ef0f4c4f8485590b2215467aca29147328e44f94b3d856a274251cc3d31419215631f8cbf19aa21544f7894903c20e044438b030cd228ec286851d056a33d44f6438191f618fc64886d112fe16444d68cdf13d62ebc2d089ed070227a242accf9197e33dc59e8887160633f431f8a0903c219a442a8a3899fb0f4c489863f137233b426a8a1310b60f444e682b50a5213a42c6887715d633ce04083ba967b335459e8807162a18fc0fc8cf319fa0f4c4fa4cfd83c22acc36a823d047e1b4430f83d31196240448189b119be281426c85490b4e104467dc6f10192001a67bccf719f325341e9895499ef069c66a8b3d10120e444fa83d313f92cf631f81f910c6221467981e10cd221541e98a399472143459e8a0699eb161c2744cf38da2164431f8cad137233b45d785a11442284c1c0c5870a4a198427486090a020ad415b834b070133c632d867499df08fc11e8a6899db18f44898cdf143533164f6865b03d627a4653c52b0ce52a8632c8aa091cf18e466a81f90daa32443688cc511ce329c2d08ce30cb22612675c65b0cea07ac0f6892499d3196c0f6867499cf03245314ce5975e254a671c63919b5338649988db19bd239e11d8c9f130e239c66f4aa18a5e19c21a1c015047a1b441a18aa1055d337e34a8cd308ea11cc2c28b350d8533760d3880899b707bc33a4ccb9996032a66cc9e30c9a274a66bc1ed0ce5335634586911401334e34a86c10d8a08b42c24769847a1da2668c12d0e5e1dda667c9670902) (q (ReplayFast.packedGroup 6 0x1e843d68add0f7a07045c682030212112c6ef4e09890a274a5b1c65b135607ac5b14c7198ea29146384dff890e12240d3821d1bfa21e443987a10f762b040d9820304021b4c03a8d8a9bfb121c24481a7043a2e34356844b156e299c3a58a47108237f43698887110a1e843de8ddf040537f62d4859f0ae92ade0d38ab68013364c11d8009128e24fc4a18cb709e22552557c65b155d37862428948801308ec6c981f9005e323400481d103be37846fe86390cea33ac33d8659130a25fc6ff848507a221cc4bd8ac10a6e1b442cb89889c0f10c4702c7a5076937fe242823b0c720e6c0d3821d171a10c41da80731bfe380e36888871c031e840db4dff8b2e14c44c44dfd8012077c11d80a49bf718dc2988ab89bc300bc0fc8c8d1b2600240f089df164a078467889de964b0e6c5924cf192262142662c5a114252c964f783d11bc11e9603981b68ed712144f74009847628f400488ed11ea2394278c1eb09b718e46784009947a08746838008897b196c59740a59b9a25f2004c7bf10f2221c54e8b8d0f461e743d284b5097a1cdc3b584db07aa002446384f08013002c0048b25014913c6368823b07f205bc5a2859d09e218e46628dfa89b708ec6fe84db114137f611d84ed0da20fe40b78b450b3a13c431c8ceb1bf7262458e898485e308f411f81a7043a121c36786f1148e001c5338cdf05e215b426c854e9bf315140b34df78e9621042ba4cc5998a26b2278c97d1356196c0f584f082df08f411f8749148e1dcc0b744f1968a16744ec89dd0a5619e2276c8c1118a22f40c388b689b7224c44e8899030f196c671416f971a112c10e86ad18ea08f411f81a714ce061c0b6816f040a033403780050f22136c27684f102ad28f610e8a3d1beb341c43c4df393be0e6c6f8c63f076937ae050885a947b37ac51e4b7396022dca6f6c3d311a537ae5c6843114660f4c1e8839b1bc32734580c63f160128f65c6843113a627bc1cd863f1479377e0d38d4503661cbc03287730199364e6c98dd3941a0f244f94d93834e00bc10e81f9191a374c6f088a71202364c01d89e70712125c6f686d49b27364c4a6890307f2069c10e8deb02ea377c0e981df130626c4497865b13ce0e246f886d3110e22143c98add0f7a1ab410085650a8a28143508c3f0ac20d545bd804e9be3196c2c8859f0b5a281c501852b0a05377e48088a7034e08746f78ddf0da537be0d3821d0302080468387be9bd7364c4a68901114e0fe40d3821d13ce0e246f58ded910e22143c98add0f7a2e343568201089e11442a2816d0e961e3c0b34deb9196229c4808de51362074c4c186d30c6e35e455c4de9834e21e443987a10f261eec10182010a96059c0128de7819a01dc0db4de5834e08746f18aff1bbf221c44287a115ba1ef46498d45171a080c2278ddf0eda1d0a6f1c1a7043a1d243a787731bc62e34356844f08a21d0c55bcd4502da2adc3ce4de3834e21e443987a10f76377c1014de1888e2e344398ac11652364c1f0894910f2087468381d31b95377e0d38c930366377603b80cc9bb301f40db4dd3805e08ec6c98dd31bb2260a6edc82f0ebd37664d88da783d6369a6e9cdd31baf0f244a44dd580f606da6e9cdc103be08ec6e8c3c91b95373e4908dcd8c6e33aa6e5c6371a31372610e8dc790c6371658a8bbc9b87059c1024dc1888e36fe5c6890b90f20e063d08a9c805f0e04017890a992b18f434b84610d8a0e6c64a8c309b7b25bc2cb896a9b4b25b42ca896e98bf1a5c6d2490b92e61a5c4718c5f12bd00be1c0802f1416242c4d84dbb8b42281266bc65b19ad242e34b890318bd00be017890b1a7536e61c6838f0e5536de34585310a4e288c50a8d1d8b2e052468e86d28ed308fc3b44da78c6e33c2485c02f0702369c4854db580ee298a6d7cdab0b0a2daa6d3c68b137a1a2c6d7490b9216369a6d9c38913e536be48d8da89b4f246c34b8c5f1379364e1cf8a329217242c6c983df1b39368e029805702bd367e060842880a31a5c0288c5e9b3b1a5c4898c5e9b27242c1ef89b89217364c6ce81d303be367c0d38d931b4618d434b8da708fa242c3604da7834e364c6d1890b1b5d368e6d1848511f636a26d1c1df03a218d434b86d1110e1e846d186c5042e06dc0398da900b6017405f88da9b4711f46d44d9f8c6a33ac4bc4d9d9b3a368c4858d9e9b4736746d184851b6636da6d1c1f90d2e36d431a8db71b4e221c6d14da1966616146d04da78d2e1e846d34db78c6a1a5c0fc86c30d82119c1174db58c6a00b423e822f0d8936ce2c0858713da16544f54db18b2e26ca6d1c5810b0e366e4da8baf136d2e2e6b285310b2e26da485c6351b362e2c2c0890f0b2a242a6d0c9b50b2a26da6cecda3090a36843698d9d135936be31a8b6b8d2e2daa6d6c1ef03d624826d5c69708ce2db26cfc6350d2e367c3604d9d955636726d4c69718bd369e5de82171b4b2a243624da38da2368644387a11b42085c5de4da18c6a1a5c3628d9f88fa2a226cec6351b371a5c5b84d998bce17940ca83629b2f0e3426c87929b2b0e243c94d938c6a237c34b8b711285324e0d3821b00fa06ca017c381005e19f4345868f1456278c50f84610c7a1604360402f8702324c0178cf89b23046c14e4d89836603841014d8596862872672c5510626155266fc76f0f12059c10280650199) (ReplayFast.packedGroup 6 0x1042096ccf70d1637f43688591001204b44a1871112a62ebc3a989509c2f0484216486b8cc218ca254c6610d2a18f45a7412d946604b44358e17095130ce1b18c329c2f078428e866910c62c5431e81a71c2b0e6c559c46114f60ed2435ce17001104b66fe8a33001238541f68e1703c2386428e866910c621ac58a88070e6a35cc70d8ab30d161b442ce8baf0b221b5411e823f1a1e1d243bb83d311f627ac4f28695025a037c21c80c30b0a1034177855a825b0d8c533812d086a12fa70ec6951ba1386e1e988f89c2b07840d381f91c2a385a70ccded118d385e1e98dd29c2b14743348863162a37ba709ce0d0769383e4d487111395383607780829bfb121451989f11beb11fc65f863d03f20e6c34b8461145b2e1451684249bdf18f41cd869708c20ec41da8b85084a01cc07780d9063e06cc0258043042e0c242c28a4e945b0ec41da831f1459374e4f68711135931be0d38c6e9463282451889d69b17069c0d98203040201dc0868d8a9a5b343c696831714cd374631d85810d9131be10d8c6e9a5b1b3c68785e50636299a59ec78902cd290610d8dd88cf71c444dc4009801229044b189690cf62cf2691c21f0d5a05b41004d0f847e08f4523467b8cf60f544b2467b92be18e448f81ef12ca19ec1e8853512c133ee0d58d0e967b002442c4afb8c7e2cea520c30f12d1238e471804e8f6b12144b2430f87922592017c5250a0500260178009061e25646e989e314820874657881289b70f544f9430f801207e40178c8d15f60744187894d11ba22e44a5843716c62e3411f823b047a21cc49f87d115821ed44a38bf309b625523dac4830da20e2c1f08409067e0f7c3a787b503cd0c3e57d800903f200bc64681d303c2077c1878b3d13ea260c504892f021232fc4eb86d5087a33ea59ec1f9191a2d8c4fe8d23197e31a459e4cfb96b62e32187cafb03be07840e9800903f200bc646830f13ea260c504892f021232fc4eb843d171a21cc56086371a590c3e57d81df03c2074c0e88009005e0c3c67d863919d6346433d83d10a6a25ea691c981021224b267dcafb03a2074c0f081df005e00241878e0f047a08fc0d381f9191a27f465d88af11a624445c6887910e61f4456086d113de0e443c9840908160cfc1558cfa861f08dc0d381f9191a0c3c6348b8d10f221cc3fc8ac11bde120c3688dd112fa196c33c81cb0112274c1c88d23078e1e4c29784ef13b137be4ea8dc187922792634c44718d10c3e11e823f034e277c4fe8cbb11a624441c58483171a21e4439887d0f261f4456087350812102c368833f0a920aac06187310e921f9c3bb82fd025a0c3c25f4afb801200bc10e8afb129a37044a54bf3996e253257dc009034e00bc10e81f9191a2bec4fa8bf3153a1e743d387bb158221fc10186d507fa2e326e6c86310c21ef4560820307fa1b525f9c9f50476260c4d88d890cb607ac6e68bf313ad37360d3821d087a2e3443c87a1036601ec6e64d8983f22824519863f153a1e9c43f886d104e307c2b2850d0a422cec4e24afb801207e40178c8d15f636245b188a5119223f454e879d0f4e2b0443f8dfd0da92bee57d823b1b2618e454e87a710fe2e3421b8981155e26ba6c9c21d1b26370621b88129b2727f41e989e495f7069c10e8afb16c6229446488fd13aa111c5c688730f762b0410086d30daa2bfc0c084891bc52d8e21b8483167b2e345ad86d495f708ec5198dc113aa25f44d5843709062e344398ac10da218dc55c85270a6227642cb89dc902737d45c640099b2600244ac89e3102629060e981e103be263c514893b021318e4674406b821201ac06648139b260024506802f043a37d44f1839b171a10c44f18b01102327441e889f288a7278c0d3821d0c7e114c43c87a1036601cc1f48b3d076d114e4f18b8d08620fa458089d0830f01940348205101205fc6fc40099b260fe40fc802f191a00244a689d70736114c40781d303c2077c4c18a09030e26c2407c901114e232c0d3821d0eb621e443987a10f762b040d982030da61b5457f80e100ca37bc0868afa8eb7069c10e8b8d0d5a0c6c55b80a501ca03a410181b30f421efa229c9d70476260c4d8845303c2077c5048187830e24ba229c9b10476260c11f89d700de13c450440a588a61cbc408406f93ae069c10e863f00de21e43d08b030366307c039852114820eda037c9d7043a18fc48088a7034e2e3435684311b1e1efc03780e903661e9c4368c1f0a422c044e2406f8636069c10e8453101e204c408876d005635140b6856f0f3a1e9c102886d019a307c002806f0a2e1d6c3c840099b260fe40d3802f043a07e46468009014a251c46e889516c6378436a8887110a1e8456e87bd171a31d43568203040210c4225816d0e8e1d8c70689550c720e6c7024e0d83c6384268fc065036d2d8e10e8d1f1b1222e446e81a7043a12242438b6310f221cc3d087bb158206cc10182010da601946c540a583f232340528e0d03a607840ef8e0f0daa221c44287a115ba0e6c0d3821d171a10c459286391c0938460db806500fd383e242876b0c7234625d8c61515622ec444c4d89834e08746c44e0d843a37d4705c21d1a3e2d8e25a8b8c814b28cc5b181d303be02925b1c1a7043a2d8c4be8e0b1b1331d443c88730f421eec6c44e0b91ea22841fc81a7043a382436a8887110a)))) (q (q (ReplayFast.packedGroup 6 0x12a4594898499f327b467c83d1139533e63458c9116522622596c12b03be1e7c03780090e2e0f543458c9112fe1a2c3688b2d0b2e18e432d81eb18670fac68a8676965b1a2c64889890cb607ac59783eb139521163d081df153904ae03780090256255c3868942825701bc004812b108a34ec4f04b298cb62c9e31b8b2c94630da42cb85e4908b1c3425ec4bd13551dde0e981c0897b0f244d6444585520aba21cca470e9211143bb8c3285eb12144d6412d8a5e140a095c12b05ea26ec09582f5196601bc09582f5001227fc096893903de120c34584a9142a338421c44a98cb2211221cc4bd131904b621c888714621eb40ef81a7025a08ec593412d931a04b425e44398e2e288c241868b19221b444c6812d0b2e196c50a884514610bd6037800909522ca43868709110e1e844db81a7135e249467c897903a6351424188c111da22744428807110e1a2c4d683910f2610e417a4cf98e1a2c9431c865b03da2cb25c5cb8b0ced32de1e889ac96530024037870d0e1226dc254868b03f226bc49284830da232742cb865b03da26cc4228b25935a0f444d444a9801201bc384870d014223bc00d84a9145b18e429a82b505da13a417483290ed70d2c1c144558cb619bc281412b80de18e40d3812b08aa1dac44387ad13762c9449c81ef165226340e981bf0292285432c8a2c9653196c5978cb2964b069c0ef8b25131a2c9e0e0808f13e12c9632d81eb165e28c61f589ce945f1a841cd8639151528b66db86768ed71a2c59489f088ab04ac1cd806f0c721a2c0d380090e1a1a5c23084550da6221c3d0876b124a0ed41d88073145a25e40e981b4945b18e432d81ed0cee06dc10b84dd149d1dae31c81a703be385222ac4610d2e002403787090e1a0e6c31c868b034e07e43b58455145a221c3d088ef124a25e40e983b500e602040d98da1042e293a516c39b0c72118434b86d508fe28b23b5c00900de1c2438680a1136e11542cb81f11366196442284a987d626a222ac4a9136d04ae0378009046e08fc11d823d0ed6221c444888b0f42213c39a8a2f03a228c44dd898d0e2e196c5118b27196e36340e881a70256086c0db80e901ce2c9425f412b83a233e4458891511aa18e40d38455025533e60cb85eb164b0da4592412b83be24e44dd88b1122a23540e883630bd612fc0c9812b052e085c0db8b2f00e633c644180be88ab0e6c1fc839f086211541da8073156528c611f839b0c72069c38687090d2e118444e8c9f11da23044db8a31076a01cc2548ab3036e085c10d8a4f0aca3662559c1a7043206da517c00900de1dac44387a1047608dc5598a2f1375115622a8d98996f08ec4c6865b0b2e28544228cb393e20f444e74b279446147c592cb2f139d2ace1cd8639034e2aca518c51f160226a2254c59509511dae11d82370d1607e43b58485135a28be386812d131a196c0e4476b8da21dac4dd8c9d0e1226dc5d784a98b2e26d425489b28ed70e6c31c87170e1a288c4c68baf0cb6361238ece17084904b60f5870d131901be0378a2f00de04b400486a714121c7434581a70ed628c44fe8cbb171a21cc3e88ac113de1b441c883d10f2210244e68549143618fc15a8533147b15ec2744a3180de28246788b248cf70e6c580406f825a19ec4a681e11b1228c41cf81e10d160fe41cd880f047e01ba33dc67b03c232da3cfc381110d1dd659489488cf728cc096839f147a364a2bbc4371b7d04b6004812d110e2c0c2bb8a0b129a28240f086690a3a38a22bbca330aee1dac67b857719f237822bbc12d1112213c44387a1034e00246598dd312aa289c48989fd0c7a37ac33d8a1313721c4451085770a26165c10c819715d606dc2f5807306d21e7c4e645779222234c4578a271112213c44288070f7a1a2c51085130b2e2c9c686880908721dd450d84d7086210d434a87430e96374439388410aee085c0648d99047e080a593c39113dd1dd64458735110a201c443868b101210e42058d3d09ae03240638d67097d19ee004867b1bd625540048723144227bc49b83d1139a37d40e9898b0eea2c9a6fac68b110a201c4fe8391087224dc1e889cd034e202448888d3115e221c3d08d45164e1dd417a898a887310e471347759bea273217ac39111161cd44428807110e1eb4444868b047606fc0e08145077a024c04a836305ea10d42048c3305561dd217aca670e86291c393859d05ea0d1a6fac62f122607a45bd81c904aa09c40274b278a520ad45934dd399ee33e465b4cf38b1a33cc0194cf9825a221c581800903c219a41e9851d1ba532ce67c8009025a32cc2308b2488ab0c6c22a4cb388c20e6c6fa8b01196537d64438b03073618f423081e10cd20fa428e83b1056a383a096ca33025a282c7128df5141538b63d3852110da19a2715c3650ad21792714ca070e2226c2712ca09129a078448088a711960e7c345800919221b543688983047e08f44d88711140e14745d7859d0b2e19a45028d0f0de2280c43188610fb62c5440387f51ae637ac25489f513ce0e441eb8e2518de389e061840a9c4b0e443b081a714ce38840d981fd1bfb102c1888410825b1a2c00481f91bfa1b543688237025a289c65689b90e2228842cb8a130cc237ac49b8e2383d20722710c07f000a018c70fc2af078d386e0d38b15100e06dc03f800501920bf42084e19900e) (q (ReplayFast.packedGroup 6 0x1ddc33b89e710ce12546878789114e232c0d38b2f0a4e271450182c509ee135c26a872b02ce06dc0328204887315c42f244038fca18e411d89830cb6087434581a708620ed465f807302561ab470088788257159c5538a0481cf01bc31c8009004a0154390823b130607ac32d823d140e282c10e8901114e232c34581a701ce22144448add0f7a2e3435685710ae6159c5028b2f138a19dc6bc8aa713ea110c4f38cef0e860b041b08787068e100c6e140e78476260c32d868b0da2165c50185911af2140a02ac70d1361009601280551bae251a02ac025025601bc004805501ce254c38b894281cf1a2c5b180e70ee90bd656e87aa81cf225446e821d034e221c44287a115ba1ef45c68c750d5a080c1008d230896159c397874b0ee61e3c0738d1f0199039e01d816680ab01bc31c8025025608743458009047624fc4a1865b03d61c5c4a98de10cee01545c6887315821b442cb8527129d01564a9868b086e252c1cd80e7110a2b74356856700a9039e1cd8953175e01565a18950804b04ac037800901ce00943458b63043a0bd402a8489090e121421c8447171a21cc56086d3118e23e40c0c1a710e61eec100818110f21e8440180410e92291c3c787731b7237a221cc2f51c12015610e868b034e1b54443888511161e8456e87bd0e6a200c5c68c750406348c02a844b088e1d1c3b18e1085eb1a2c10e81a708aa1b5417a844705e229145c642f583be0bd434581a718e22d8c45088c51bfd009601284bc85e3077c5c440258e2e0094242836d13a623e4463848513da069c10e8b8d10f21e8443d884f0d9e06dc1788573032e12e42f442f1834e2e3443987bb0d16087403e848300ee21e43d0880310f620fc178436d888e274a1b1ca4503650bd61f088f4804b08ec17a8dad0d160d8c4398ac10da208ec422836310fa1cd402a868b10e62b0436888790ff21e843c0823d047608fc21c802500522acc3cf87d307920f7457287310de21ea43f787410ef212fc00c836d0b2e065c2f1814f02b12b962ce89ec8fa708f411f89dd0b3a165c68787310f521d843ee84bf00fe0da44e983951c411e7e11e823f088e27742ce85971a1e1cc43b087dd00fe274c1ca83d11c4110e61b1887d0e6a01544398ac1034e087443c87a115ca376421c42a38fe61f4c6dc879305460e9221cc68b0da2069c10e87a1100608f411d823f07ba1e7c21c89891652272a572c23b12fa196c4e983d1164e26fa422c8c511a222f42cb83dd0cb618dc46688351185015647a844700a91e7e2ce85ab1396359c5934363847a08ec11f821d0d162e3463a86ad0896111c45088f5118a25f44ee865b0ae60d8c677859d0c6e1b44443888917860e0442787770cee2c9c2f58527137e05444ec82c309f90bd60ef890b0d16069c0ef8c71043a2e34356844b088e228447a88c513ba15cc0b7ccef0b3a1e7c36840e782561a9c037800901ce1c8417a816e8fcb0e6c65f4577886236fa0b7c639043a1a2c0d3816f0aee2d8c36a8887110a1e8456e89af171a0e6c70345778c72327c492865b03da2fda25ac5ab05862eec5a2416f8d16077c0b786d5110a2b74705416f83be05bc2bb89ae889b0ad41db416f83be1a2c0b7844d0da211564228886889b327c32d8639171505be54e868b0f3a2b942c883f9118223b444e8c9f0d161e8c3ce87a70e6e1eec560887f02de2d1422a89b281cf01bc095800901ce32fc38b87e5089a2cb424284870912120c10e868b034e23e446384b5171a21e443987a10f762b0410182010da6167c2ca80410e921e3c3b98d3b019a00940b34d3b80ca2acc0b34b2d890a27b2226c485073618e411d86cf1b5a27b4463844d171a21ec4278b2d0ace33e61cd863912fe27ac619c65b16852cb631c84850eee17941b4897f16522702433c1970ae6179a401c00b036d1dde28685131ace19da25bc51f0bc9113624288a3096e113422588f90d9e121c6878cef0eee36123f2c1df096a36fa3bbc1970ae61e8c42785e881cf04ac10e806f0d16069c00481f9165a30cc67c8d3d01ce221c44287ad15ba1ef45c68c75104e112c21b8573114a23f43a1876d1006080c03587e50eee26023f2c4370fc9200e21b823b13021f9632d8b2f10cd039e0958b2d01ce005400888c9086e231c5c6839110f20fce3fc83c681cf33e434586d10b2e167436a823d047e2ebc648806f02562cb40048c331a7a0e7c10e8665034e362443c887310fa1e843e887351b1a34ec02a87491a1e200c3f283f301ce1ea21f9c4bf06d20d9c1f983910f26102415582fc80ab016402a84be86871a2c36a823f19220d0c3b483c69a7734ec6d0c9c31b270f444f24d8d886e34ec433c9c307a2219a6c4c68b03f22e3463a8827089610dc2b988a511fa33ba69ec68b1b5a07bc11d8b63125933e6004806f02562cb46198717126a27ec0f78437171a21cc5608cf898671c5c10e81df1a7a3624684868b0c72324436885971ace30ca6c4c1eb0f3e1a2c6488577130134f60ef857713f52cb60378009025608741cd8b2d1a7a221c44287a115ba18e45c684311b110d8e02c83629b13069c7024d3d8d1632446d686d10e2e33e42cb8d671a79039e0d380e7036d3616218844b076a228c0398ab314cd359e32c865b130934f63458c911b5a1c5c67c8baf0da2165c31c86770736149c5a18a0e9a77) (ReplayFast.packedGroup 6 0x104e68f805d00c2104c2694a6383c22d0c4308ac1175e38141eb89c8948327b44e583d71441024604889bb18e226e46c2868b136e2d0c4308ac10da22ebc2c88b2c81231cfc0488a4114c6289c5c4c9ef091a36744fe4a6380122eec0048b8914c5334e5bc8cd294c700240d3851d03c22d0c4318869109e21845608b15156235cc5318c9319da0e2c3458491100e23e446388fb1c0a27ac2ca8d810da603246968cef05e6103a68fc05d00c21342676c8fb1b522792656c46b1be9298e23f89d30c7611ac15a8a4d076223ec5314b8988fe12341e68b8880a3014447e473d8e7a00625c4c1e11686218c58a81a703f22e2447b8da913a92e262358def149a2c0447f8a638c622092520ca2305470a8c4f6475382be056c0bc819a8bc7135440442a3921e12346d489fa81231cfc34580091bae02445c4886115823244368898d0b22178a048c68b001207e47008d1f126e04f41518885012227ba151c9130daa1b445d78cad046e164450d81e905361a541168a548123002468f81f9034e1a2c67689df071224444698913115e0b5c2598b15100e20243a98887111222343fc884f1c0a367450d89fd0b2a365c68681730fb2150c17982f71482179c2f2819506d602443f6807d087e0a8a520c84f1a7a054c2f482af06d600ac3f747d98822102406480c30876298a0b9c219032e05842b58172855f069c520409194ce1d0c3ec8a470e4e0abc04883c69a7b069c6a28c931b6a06d23a9c68b0da22ebc2c887529a3f1a2c0f08b4310c22b043688baf0b22165c6ff8d1f079a34f2702c695154a08b44124e018012380434581a703f2381436888870f4227bc0ef8ced179a277a676c9130c7a11ac6768c9513fa0e446868a1316df2fd4580858d0c622dba702c5910b2a1d4a700c1df0d162d0c431886115821b445d785910b2e37fc0d381df162a2f3468f4dff8c7a11ac6f489069beb1b146f5c631076937a658085290c5e140a6ebc68b1442288c48781e11bae1b544438b030cd214346e98935167637864ee8cf3879a27b259dc63b08d60ad46798b3a9baf243c11b823b1312374c49a813d03d20a6c59a8b7906f2134a6e9c3db13d9363648783890722277464a89fa8e7f002439f8d8d1ba326e46e1c9a907ae26b26dcc6610a1536363898bee9b131a841cd8457084a132c182830303412fbe4f889cf07ae289a39fc0090e7e2fbc638871e9b0b07844dc4c7198e226da3a9c753143535e61e689aa98e326e40f0851d135a19a44318b1508fe069c0fc848d079a31c44d74d3d8ea627aa68fc75313b531c66f789aa97ef12341e689fb0cf627725f7c713144e2eee4f8848d13fe0f344f0867b88ae19ea39fc68b0e7e2eec36a473f8e7e2eee4438b0317121c4c4dc8cc9168626da5c4ca27144607845a1c51d0cd11cfe34586d10b221cfc4dd89b7175e2cb63a989b48e7f1a2c368859104761c4c511898d0bc7165c50a866108a714a428140098012114c2f1873f0e2e257a3dac6590a051cfe229897512d21ed439f480f8b3e0654407484583d6072239fc45312ea24f44b488450bc60024353872112de1cfc572c3d112c9087e10f8ad58ae61ab239fc68b11c222ec44b896115aa1b5444387810f5a2f0c5728b431566256c0d58b2d12d6052427e84f9197a071415481d912ca025404982c90e561cfc5238019032a0562596c1ab171207440f781c1165a247a5c4c4a9061f0c3c4b14b438d162b5436a88870f5a144c4b58659164e07440f781eb123e256c0d581c1165b023c4b24ae58b22165c4b5812d8cb204b256ac23b12b62ace32d81eb164d28e62998afa908b114c00489730bc61c344af480f97de1b4a3d4c1491979178e42c8453804a178c4ac845314521ea450681d3131e196c0e88b2710211ea64ac84531452246c5068637153a1e9c43f8b8d086232bc22389e307362c044e887a907d60ec449d808115e5114e0f08dbf141a07841ef89e3195e0e6c22945e3804a002451585e30fa71c344de47a9877627cc15a879f87a227423bbc4d9000d1dd60f08ad48bc700945148025147102660318098825705ec0ae40e78c7a0e6c23083b480df0e6c2308b0080ab20ec40384110c3e1552012c00900de009402a871713610156012800900de0154505821d129a2404465868b034e281c073812b13ae1dd436a8aff0da61ddc43987bb040604342f181808eef16545028591043a1a2c5c686ad087a159461f89f48eeb275c10e8901114e069c44388850f422b743de8b8d0d5a080c1008d2308ab10f422784510e5e1d2c3b9878f036e01dc1d080cd0f2600ec6fc412b8d1618e422a877503a2074c4c1865b0cee32fc0958873158235e4369412b843a04ac356477588aa0e7c345880f0bc70fe465f4455873e087448088a70d16069c36a8887110a1e8456e87bd171a1ab46918203040215c42b380e5014a1d1c3a5802b08021d8c3c787e702ce00fc54e81df1c35039e004806f004a0154390823b130607ac0738454897b08fc11e874f0fd6113c2288cef10ce15cc0cb851f06d617a222ac02500de08ec4c1865b164e112e69289e688070874345879d0f4e2b0443f86d1171a1ab42ce844f08a215cc67740e7801201bc01280550e4208ec4c181eb0cb608f45038a0b043a253448088cb0d1618e407386cf08062e3443c887b10e61e845e1884f0f76))) (q (ReplayFast.packedGroup 6 0xd5421e806b13de0e243c982a9078d0d0e10e81a7047635340e881e103be22bc48988d3122224dc09e89ef0c7e277c2018342830f288431f8de08123014404881871a9a07844f74d1d8b3a35140d38ab1043a1a2c28e8b4310c621a456e8737171a1ab463785710bc233bc0afc00f02bd061e00480510122087434581a7096635340f081df03a622bc4698911126e04f40c386d5110e22143fc8add0f7a2e34356821f0402080c2b285710ace0394533874314361d9c3b687871a3a27f4052806b0d4230fc1c483c70ac20d543c982a985521d740b384eb02ea176268ec7f90722031c0648793012e0f1c1548726830f35340f0891111a622bc10e868b030e1e743d38ac110fe1b445d78b8d0d5a087c2c8859d143615946b18d1c830f35340f081df126e24444698913115e074c0e8821d034e061c4ef83438686221456e8b8d0ed30e8c0db434387121a2c0d386d10b2e16746b4807300ee02fc3b4801d05ae200443c87f90f260f1c154834290031a2c5c6821f07ef11442278cee830f35340f081df126e24444698913115e074410e868b034e12cc1cf87a513fa0fdc4428add0f7a2e34356821f0882110c3a1872f0f0e1d940db818700fd0fde11e823f0d161b442ce86f1100235a403980bf003a0b5c1fb4d69843a069c0db4d638882110c67747a58f4a1d626a6cd2d1539350643987d1081134b610e868b0f3a1e9c560887f10da1b543688baf171a1ab410f8b430b22167450d85650ae222bc469891119de110c68ecc3f13f933ae06480c300fd0246510809113d90a8e0f08a9c812302441e689dc8123078454e81e10d161e743d38ac110fe21b43688b8d183e164421885210a2e272c6f48a1080a30024048805112ae254c151894308fe18d438588df0d16069c6698aaf12a224fc2ca823b0da6221c3d68ceb0382075448e813d12921334246845b129533ae3858635155e24fc4a4847f091a023c4a5891d08b60d1e09e84cc8547254c151894285c318d4385846b07760ed426984cd0c5e0d34192867105c20682151c70b0c6a1a2c0d381f9155e24fc11d89490e1618d4557893f11be334c4a88baf110e1eb415181c103a219d432c894f1a1a0e241c889471b0e252a151c70b0c6a2abc49f88df19a62544044808f123a04f40f78675017a196400e894f068e34340b9c389128d0146048800902e601444dd870b0c6a07e423f82a3101d32560ef81d31a31203e4d6848d135d0a8e22d8697099a1b1407b822e80a31c6402882a314451dde3458a471a1e203a3acc39b08ae0ed2151c6370d162abc68d898d142a08ec0e98d1c80a30144151447d8eb21262028c7190c6a2abc209805103be074c68c848d1929014638c86351a362abc20981a708fa221c3d087ad156201443bb823b197a05244f447778e3218d41e0caaf12fd01463d6868b092e125424680510fb2325411d81c1197a00441e08093028a1bc43bb879288fb11f438c8635155e104c675848d13d61654166897e99d71f642ca82cd192b36a44c042a38e320a8a5c4c9fb058312344f64173812200240b982c1137523fe1a882d091cf11c436244b5899a134c1a681a0858318d438582c10d1625e46b58ce10ce219644d942c18e1618d416081bb0cb619d46758d3f07b226b2160c68b154214d4338865b1ad226ca0b9c091001223fc0b987190c6e1a2c557898d0476074c6708db711ce28520b9c6350e3211f464a84130e3236a44438bc3111a2224442847d121e18d438c8d2d0582213c3de868b034e2abc5c4859502e627a467085131a1a13545ca88bd12f622644728981096a358c0a38e2b1a9a1d1c6a0823f0436080a160c887110a22246968bc30f5a11f448786350e321994557868b034e2e242ca8d8d0476074c67081c1197a2ec44e38905119a27dc0498095058136364bd89850a3e2f625c4c68b171134b631a8d218e32346a160c1451aa20b045244c958d16326c5b78bef8a4e2ae223ec6350e321a54702858108fa1b025c4ca0f19c2261a5b7c6d1175e165c507490f8e32104c31a85350ce218b4412847116d923fe51189ed034e07e438c8d8d0c6a243c3458e051432343468d8a10812302444a1809111fe25244aa8a4187ae251247fc09112ae0024389895511fe252446f8957091a36a44a548ff8012252434581a703f20d1c39fc3cd128d0d1e38988df0c7a11ac64a8d5f129625441c88d0d16de253a048c0911ba2024439f8a4117de00241a38b8911fe23ec0f08b4310c22b044318b151ae621a4427851d0d1634b42ca86d31a4236066c089c09b3b016402b85ea9b030f8c4e94d2188d6165431d88fb034e2ac46d488f9118e27044f28e2b092233bc06f821b104a06cc3188d209a5b11fc6968e051a7b27241f189da9a5b11ac696805d00c2133a696ce0513d5347e345823d19db167c3694c7192522cb609e81e9053523fe23f848d11fe36a42468a6387ae270a47fc05d00c223fc22d84ce8fb338146d489f8868f0024531834713dd15361c587d8868f002453189cd0a3e24444698913115e1a2c0d38e051b52286c4fe8baf0b2a0e444438885111222343c987bd100e354442781731c560b042a68cef0e861c9c0648347040d15360d3821b018608141a3c54d08210b061b082c105ee0d1a531ca63165a2eee2098e04965b07845a1886115822ebc4f54a6394c6) (q (ReplayFast.packedGroup 6 0x144c2f584fd058a0daa18ac68b07020cec47a831511da23646b387768703228444e889307ee226219dc4ed0d1612cc1a188850da6165c2ba863706760e021a1c21d0d16069c56e87bd171a1ab410f83fd040615c407280a48677165c6b387771715054e0a986370675054e485815306860f04201c79d15390f065c684510d16087c227874b0f1e08743568567034e1eec56082011a3e059a0a9c3430c6e0cec0a943438cca069c4468bb086771a2c18a89051a361c6447643158a26165c6418d9c82a712cc485868b0eb6123446383fc804f057c16083430966199420183c110f221ec42788730f762b0411d85e102de009c2b98571034e08743d0880303be054c24a8d4c82a708ec014c9ad0e32372a013c1a7043a1e8440181df0d9e08f411f868b02a60cec687874f0fd61ffc013848d00520dac28f8867055e299a014c36507e9009e11f823d0e62206c37881a7043a1e8440186cf097a343c3f9868b09320e240148315004e0e946cb8448805308f411f874f0fd6069c10e880306d6147c4338cde804f00a4013440392160f0611d816f0bc22c4c4008495135a18dc38c83c0868708ec160815f0806077c1a188ed11b223d41fb88e4868708ec0ef84ed043a069c31b8575096e0d0c43c87a110ee12343d28840868708ec31b84b7162611fc10e868b09662e34356821f086215c42b383430886210459e8719068d2cf664f89b5156f196c553440382be0b04485840290ef26b438c8d18908326bc68e8980880708ec31b84b702de1784589823d043a1a2c0d384b3171a1ab410f85710ace0d0c2218c6f01ca1e743dd82050806125459e8d0e8eef1c646714575924a1c646e744b7935634744be4403847633e44f24343814a124467742c182be21dc48688ad11a211fc10e868b0582100c0ef89b7126a1c6409e84cd08622e344f68873092e125424683428807242c10e868b171a1ab42278451156e1d2c4208575034e341c154c68b0f7e221c15442c193ba0b040ef81d3136e24d44c483f78e320422160c4b312162434456868b05821d6a1c0c637135625f44ec871917dd057e10e868b034e12cc25b815f0daa221c44287a117862b743de8803171a1ab410f8201040615c42b380e507ee1cbc3a58a670e860e043b9878f0fda074c2f08403087a33840b38d6f0076167c0be8793019a00143ae851309fa1ddc16c836a99c300f401f8d3b0199100e0e985e101ca0fdc3a1868b034e12cc696840301490fde3458035006e00e4476816f0e32338431b8d1b1ab1057e25b83f70d1621cc56086d10b2e057c11d8d2c89db230438c84ec9a5b18dc69643f782be08f411d821d0d16069c5c686ad043e15c42b385e1162605bc1fb84431ac61d2c3a1859d0c6e1e3c3688d2d110e22143de8167040a100e06484010e4e135c3c943f784761a2c10e86ad02de2c4c2f085670ae2087c5c6815f047a08fc6b5845107ee100c397874b0ee61e3c345859d0da222143de81a702ce35b66f382049ad705bc589868b034e12cc05280e90c6e34b42cb8e029a5b359c0ef81d10d1635b433b87191ac9057e11d816f1216057a0b7c8ed030e23920afc68b043a1ab42b38571171a087c11d8b130bc2057c0b74d1d8e322aba589c899111b061c44e45e19182061c45e415f847a08fc34581a718de03943d1879d0e6e1eec56082050da216742f085df02ce1e3c0af8040896f1a2c43b86d5110e0e040e984b690ef08ec25bc989136e061e38c8da681230144004818701210d0e0c08b12830f061c1a184b710ee223424689ee911b061c1a1891111a611fc10e868b034e27f44f78497092a223443987bb1582080c36980c10b2a060450d89df17ef1a84565488d93fa361448888d3115e087434581a7171a1ab410f84310ae2159c50d8bf708a21cbc5338773148e347c44388850f421ef40db8ddd040521de25b81870686244446988af10ee242c1fec4930922087434581a7171a087c1fe84410886080c53387c3148e223468f4877830e0d0c48888d3115e08740d389fd1a3a21e443987a110ee06cc4ef8073171134760c383431222234c457821d0d1612cc5c686ad0eb615c422888770f3a347424b89ee9a3b087434581a71bca377c6bd8d1e90ef087434581a70f762b041018d1f15fe04346f144b7830e0d0c6968d1d10f21e844f7848d030e0d0c0ef89371a3a21ec42789b9027a1b3c48888d3115e11fc4fe89ef092a12dc43b81530ae215cc6a6c2af19dd21de4fe835f0996117422c887699bf069c6ec8cee804f069c013831519be0e920a9c5e502a617a225bc9df08ae132c1af89df17ee19ec50d89cd0ace12da68ec91111a622bc10e868b1a3934b60c383431222234c457821d0d162a743d3887f1a3b2e34356821f0ace34744fe84911ac5347650d84311372244446988af08fe2fdc1fb849513dd2fde35089df1be62e1433d8e0d027a36225c4c63f0eb10d0e10e81a703c229cc5a142a9840215043694187944207840c387a710da307c29089cb17ee27b20c3cde103c2069c10e81b300e618fc3ac8b8881230144048868b1b0a26dc69689b911da2d0c4308ac10daa3474368409180a2087434581a700120244314818706861b5444388850f421fe456e87bd10062e34356821f0402080c2b285710ace039454e81e11222286c3a1863f0aba15843b6878713be) (ReplayFast.packedGroup 6 0x289c4dc870f03fa085c59a846f06fa162c26484d308fe0a3c09e860f126e164457382f083fb18ec4898166830308ec0fc818107ce07f448b898d137624e438d801d827a07a411980ff01f6134c05f837f0039086e1be84d283fb1c3c20981f903fa11bc07f8b35045d07f60d381e103f61c3c20981fd0cd2143459a837d166e0a3c26941fd842e29ca0fdc3cd1359060611d823703020f9c0fe41818c761c3c20981678b0e0b6a0acc38b0815014611b8029001201444898a2713be26e4387863d08d62b8431883b502b22cd4116837d09a604f404141598e1e1b2c1608b3280a300a4004805108fe05644f088f713561c3c5268b33104a059c35c8b3506fa13220b3c70f11ee18ec157415988fe07840d381810c7e05640fd83350cd2148410d8166866b07840d38863162a06cc0398b89062b27fc10dc48d13e107ee0f0870f08d6104c5a984c90c620dfc1be83b5166a01cc4d48e2d0365056631f847f047608dc0ac4181847608dc10b847f0c7e05660ac891703fa028400d815f07de273a0acc70f08d6056420984cd16721b2a028c1e100521a2c0d3800900a2245447a870f0c7a11ac0fd821b030107ee31e8d2680a308ec11b8029001201440fd89e111ee25f44d5870f0b0e18ec16d822d166a2de4412837d0c5a134c14581c885b71c3c157cb790d9507ee0f0823b00521a2c0d3800903f218fc0fd821b131a26ec38d82af127204f40f4823308da020426984cd0eb202e41bb809b09610abe0f08917034e028400d815f139e148453a421b8e1e11ac2098b530c621adc6c783b5110e01cc07d86d1036616443d3886d0cd21434304837d006507ee31f823b046e07ec19a81fd931a26ec49c871b165907ee1ed833a82bf0dfc55641598e1e32b2028c1e1047608dc10b821b043207f40fd8315066e056458186690a42145c02882db00ab0f6c4e94051846e0c5431f805107f201540af846b08da011450a89cf167e2fd20afc63f055e057a02ac68b0b221b44442834300aa0cfc1798cee868718fc19a8a150b62287219fc2f700a90cee31f89f1066b1c3c19a433791622284387863d066b11ac0c04315916a235446288c10e1e18f423586c50d9618c459983b5058303d414e860109a5056634588870da2202c0fe82190436085c0f0823d047608fc11b84b305820b6c0ac86690a42145c028831519de1cc46fe880507220fc216dc9e1125225f44d5870f16590b0634588870da2164441e880b03f607f410c821b042e078411e823b047e17740ac866907b60fbc286851705820cd418a8cef0e6237f4423861f05b50c562c885a7067e355c18a43359a72276218ac63f02be1c3c4838de91a010b064e9805180a2059c31f82ae82b31a2c40581fd0432086c4318b1502b20b046878cef1bfa0e641cb872a85b716bc179855306361032160c68b110e1b442c8880b03fa085c2d3833f082210341c384310eea01cc6f889e113b61c3c34a857d1ab90abe38781818b0e1b2a0b3c9ff0cf6273a0afca151bd2273a0acc21703c2069c564807302b2278447b89ab13aa18ec411415980a218fc3ac83b513fe053e31880918e1e1b12028c46b08ae27fa014c00900a2009c4a980291172237410e868b034e02440ac86d51a3e1b4c57f85910b2a25440af887910e61e843dd814f0405057e45c889511ba087434586ad07fa159461f894a82b3225446e821d034e221c44287a115ba1ef45c686ad043e080422a8202829f0434523876f036e0abc03b80cd091a2522051ca830365024645c889511ba1a2c2598947029e255431c80a30686221436985950b2e25444a78659012221e43d08a9d03a219d438c89428123196431c88b9112a23741fe80908147225446e821d0d16069c36a8887110a1e8456e87bd171a1ab410f820301ca15c4052872f0eca2a740db80a319d5053e4a3889511ba087434581a70966056436a86d308fe16544a8814f10e61eec10180c1129212345fb894a829f22e444a88dd07fa053c4a54159843a069c44388850f422b743de8b8d0d5a087c101857101ca1cbc0528765036206dc0f18cea805308ec49f8943030e25540148949091a252c0a9c73f029f19ec04b402992aa00a41e68948805325544a9868b128e00a44398ac10da216442cb894f11be2c446f4809794822522014c94712aa254c01481e3043a1a2c0d38b8d0d5a087c2b8856712a2053c36888871292025c3d08152812f1a2c3688889109e221440388870ff208f411d823f1172225446e844314ce1d9c3cb81991ac60e4433385eb066e0cd41e384110192025a0a9c89511ba12cc05280e9036d053e31f823b127e22e444a88dd0b2e16744a78d630cc20246553894a805308740d38be71172225446e821d0d16069c5c686ad043e00a436886b3110d00a62b8859d0bbe33bc60f8a8318dd009e02880090122057c160802702a6074c589816f02a607440ef81d3062a199410e868b034e12cc2f0802910f221ec4398781109e1eec56082010406347c3698aff021a16542cb8181148e1d3c378848d0f121ffc3bc8167029e15cc0cb83f50a3e056416d85ec8053054c0e985e103a2077c18a821d0d16069c2598b8d0d5a087c1fe844f08a2159c397802b14ce1d0c3b987ef0052125c24a8389148e167c0ca8d1f110e22144448bc30f261ef44278201040605f406680050eba))))) (q (q (q (ReplayFast.packedGroup 6 0x240c479867b09620114265477b80821dec0a643c38caa188c1e14e0392ee269c6a1899e9c03192c5db4dff8d4615826fec17b19d9088635586af0ae208843a14dfb901a222a6b0c215196303c4658475b865e1d6a1cbc3971ac1332e5bc8df481cb1044204810b01ca332a6fac6990d8a1b041158b329be70dfc26447c5843a088c12287c50e8537c612e86ec9bdf0dfc38d84d290370e6c40d8b849bd307240e6812301391e9617687a505d1379e3768b7d039d37963d48655037e07040a4808f12611ea64f489970ca61ea26f1c2170371377e07f80f304213776344848d0da1376618f83069baf03c406c4dd188d6373e38786c09b9703d414e4dc981e6036a324c1d70c92069453a438186720e026dbc65d0a152e8e37c8ba299a71c4c66944f18e3213c26dac6a30b8e15726d3c6f70dd5363e08e809c9b1b047406d4d8b891a2eba6c4c5f3099d01e61128079037135ee24a8b449adf0ddc3044d6b8b2230fa6aec689091a1b526abc6930dee1bb26a6c42506b6156a69dc6f30bee1bb269cc1cf03d20272696c0490139349e32580089a3307a409e82969a031a143564cf98b26179a675c1ad071e2022672c6810bc5338621e86830d5d2c7638a8b1c99bf0da42f5475580ee1d52656c34109ed32560c7827499071a643644c7b8b2a2eda638c0bb017e045c04f4bf78daa2bfc23e4bef8d321b125d8c6af042e2ce22a9c1490aa52e2e38b853700a12dde1b186ac96bb169c3a741118c9e090c0e081110da92d4e03280ca95ab088c56a408d8c9e090c04681c0967b0e6c1dc4b3989061a2436a840b046e03041074b2d889e1aaa589cd8b01492b4e56981b295ef1ecc0e14af38cae1baa54ac1ef15292b9e31786310dd12afe06b8214955b128c3764aab8cd22a9e3c88860950b194c0a481db15ee2d0a539c5e505b213da537c59309aa2b3a532c18d00bd292e37d8b7694831be45df4917893a1bb2483c7130d89237e120818514ed22d60938c7a91271284542488d8cfe165c6244877858a200e26a880290db19545374141822e0502423c2e90ed60bb2420c79110e5206e1a9842c900b047c13648038b26292a400c58300651ffe0a484d70386024c00347df8a6e0bb23d2c34b05a91e2616382c914911dd636186c10eb703fc01946b3905613ea333c22b15d600cc19686c0896f12dc32d89f31a6a24ec0f8866713a20ad41e789e28cf315ec2ae466793e607bc2f0c3d9127516be1bf82ea8aef0dfc26944b79a6a12da2bac0f10469154e41584f8897b03cc10944b78c4e18bc49d84b713e6196c4c7808f034a196450b864103a212f43ce8a5d038605244ac44ed8c5a085225ec65b131e06940e881b4896f01cc03d83b713c511560df810f16a911262f28abf0cd1103631c83ba82fb05f40b243fd8c4206c2170c46b0c721b0436282e100660ca426484d305160fde08d813e85c303dc07d82e087eb1a7c131820c87e3295c348899a87831a1452b899a8733240c02743818226291a19fc1c10306070a0ffc7171bf507f61da83b701fe2bca0afc4d514c9015626f84e3066101463ef8678803b00a400481f900a21a9c0fe82310e36104c11d805502be262c00e893682bf078402a800900a207f40af888303fd0a8e09e80be83ff07840fc86a7046208ec15187a710da0d0c4bd892703d204f405f80fb0465057e0fc86a7078208c202ac029001207e402886a703fa08c438d8413043a069c050801b00aa0f9c17887a710fe07fc19b40558052002402881fd00aa057a19dc4911689057e0fc86a704621c6c20980a10036277c0af82c1139901560fc80510d4e07f4118805507de0b6a02ac02900121c6c20980a10036057c02a41ff843a00a43458009171a1ab4218856503fd07f60fe823b046e00a4004833f067626e438d83808677014411d8237005200241f8839913521c6c19d439983c20e621f8c1fb03c201441e0c90b001200a438d841306fe08743458b8d0d5a10c42b284d3027a006c0ff433f83fa014410e80290d16069c00480a107ce0bc448989b90f4e006c43f8b8d0d5a10c42b281ff066f0f944e643358b62140a0fec051046e00a400481fd1b0a327c4dc89ab066e249419a815f0aee029e15a863f16020eec31780b1014e072a19bc9ab11de028400d815f066b0e644d441fd8052002438d8051047608dc0fe8337066a0cec19f8381073337241a1438193162cb449b43438a42307a19fc1d103c20a6c09e8936867725ec5968926866f31c44be433586fe1c6c209815f003604f45ae41fd801200a438d84130142006c02881fd0f4e21fc5c684310d160874356856503fe0b044e682db87b62702160c3ef07b227ba0ffc71b08260dfc29982eb09a6184c3048359026a067402741fd83be2a74028416787de26fa028c23b00520024028871502ce26346fd89ba82cf07fc0b381fd0c6a1c5411d84b705821c542098635166a2b841be862d09a60a2c33a416785b623bc0b342db8e2a2aac0b3c63502cd07fe31a871503fe0b0664f865b163d07fe31a8715163a104c11d868b034e2abc45e889911ca26144118cd31082261c1c584d50b4234343c88793092212343ce880b107a343c64a8d451926299c21d82f319ca07fc20742af856e29820fec46b08de116c0228b351355060622d804516f10146014868b034e002402881811226) (q (ReplayFast.packedGroup 6 0x36a763c22700653af64a489650a3a26b4129820d042a085c11380db0c92047475e4ec58a5223ca761c22b00653afe36286c10456296253fc63114fd35864f68c2710c22b044318add13e6190c6b089eb175e16543f28ebf176d3b061798a689d7f08dc1cd89e50d1218c41068215042e03c463589f1104a26b275ec1cf12fd35864f986430736279434489ed184e218456086310c5e18ac6b082370da616442cb8c8b0aba27a42c18e8b0a15358610682151886085c07880db1002012c024811d1bfe17646ec881909d225fc286864912c9332e3188ae1135930b63878cca984f35842868eb513d218bc283850306b20b446168c27186e3aac3188b69041a08544a480f116862cfc4f64c2d9ac23ad44f4850d0c5e140c2838a6b04a226b2613cd611d6a27a4286862f185a140c6138d611d6a27a41cd863110323aee1068eb9842a3ade0788d8c9d6b145c4a44d619d560e6c318862f0cd2190c3228c3713e627a413188191ac23ac40278eb3823a0852758c6310c5e173437983570a1535861318e871ac20fd26f3c1e910b61c1c6f34eaf92fe3ab60eb89649d5725940f08948957b09340e4475b87f2217c55e402d805a1d6a665c02d199537d60168df4949700b45254cd3805a334a333c02d0ccd29660168a588fb300b43ec4801805a20026afc02d1abd2cee0168b3a8eeb00b43ba41fd805a07f2170c02d05c130c60168c3098bf00b462f4d87805a361a6d7c02d1b5d2dae0168b6a90a700b44294cab805a32aa575c02d15d52cfe0168b3e984f00b46134da9805a36a22bfc02d0afd303e0168c0e966700b45994ae1805a2b825b8c02d16e120960168824966b00b459a4823805a208a549c02d152529ae0168a6a806700b40194a55805a29522c2c02d0b0929e60168a789d5318ec31b8a269d4f18dc4b84ea5871a0e3c53e4a5f8c8a145c0a48a5f0cd121460168850954f2a9c5214ea38d261a5c5004ea18d42156a74fc02d15d6163a74ec9830292280a74dc62f16953a6626684d1064e068271bc65317b62a040e04a89805a1a64115820900662a24181842a9b1317c46c441cd805a19840e685071c6e140a74bc269039d3a5628e894e988f311c2f24b11805a2c42749ce9114561a0c5004e918cfe1a244ff4e8f944619fc5124b4b805a0ad458084e910de2d2a5fcc65717f13a360a4851909f53a2e1a883069d1300b4181803308ba034c2144e878b9e1bca742c56712d939fe0938e7e9d0710f46024e818c52157273fc11f15a139f631480d5042539ee0168a889cf316844b64e778a3a24f273accc90cd139ce09e84d096a7103c204810d16a539c62df86e891c7097412d88e296f300b4304837d16f22cd4363401b805a006a737c23b03560712736c1a1099139ae33f8c050c9e2f7a0e5c627024a049c0e5406d80da032a734c8091ccf221436b4e658e3225a2731c4970daa043c1e34a53805a0c0c5294e618a6e0b8a72fc95d0356256a72ec3210611396e1c48e5990821aaa72bc62b0c5210bc21280f301b131a663489d7087a27d272ac349063a0e0a729cddb17b5310e0168c429ca309a47264e4f8b921ba2726c5cb0dd538f60c785d495a72b4c4364e37824629aa60ac02d04d630522a6c6910a9929be2898a6e80531b340144d0d8c963432604c1d518110abe31f82ae9743192c5d045d3805a03bc01945d18ba201342e947c5844a1f12537c65314dd009e36680269b9b1a2c6e64a858a2e2a123c4c0150f11348e3428d2296c71a145b140258d9a0092686c6871a19352e0098d4a99371a2c64d4d599152356261dc68b187538063268e3c9813195460442af8b120aba10fc685043d35463468d50974313545d04df98d0a38da43bc51110ed36de2d08e009abb19346ae438180b20e0219dc689067520d632c88349a3718dc58b4c918d16324261ec68b1879306634f8c1897eb170c6db4b698c7e2fd25b3c6371a3512de32b84b6922705b46fc48f396ce013e016804e905b263431a898a8087196c0f68b26805b010c4798b69122620b40164bef84522fba725c61b0da1392612c8e478cbe0722722c1ab0385390e11d8cbc9c8314342744e3f8d321b0a5f1c6a30ab9240e11a820c91f70da4288859317c621da021c04312060f4447d4e3d890a2eba6adc65f1c791e0e00b878317992ad631d86c091ef1a4c55a48db8a3e356a016c8f70086240c1f0802d11b513be2778b9e9c7b098c0e448ef873a18ca016c02d03de23ba485c685121638da71dc685043a2dda71cc07b03aa06ca71bc21d0d592da60218b689c6b149c3da4af795ee20ca719c5270cb219da718c6570e0219c2689c7171a2538be32b870119c538b631a86c09c5316cc34d87051c4f094c3754e25834a070a44fc65d0b72227a587c1c3161e056a710c4471809386e58a81b89c2f15f43604bb9842e083248dc4430882299a394c09d039d104e56a8a68808723bc394891b08261c64021891280bb1144357405b855a0e92016c05d00b600b45dc4e1583da19da394c7290825384620486ab05de15942ad4e0f8cbe09643764e0b8b3e090462e45ad8b5a3172365c339068a1792363c6cb0c521b1a704c2d10a15010e02188fa9c0f1be43624e05905e22245cf40618a222e62023cc21088e212c56e8732808b027c05e40438d9a018402e8043008e0f341e983d711ee) (ReplayFast.packedGroup 6 0x29f653e81be9d67048c7594f1d823a027a737c64f1cdd3c6e50a843d13ed1426316852b0a1132ae3518caa9e331c6c73948e7879a27ca412c71311ce2092729c1470b4a13e210dc71b0435339e192832b09a530de26a8e5290bb095414f481b8736206c60e842c8c8f16d42db804e8c8b170c322424b82261b2c02087cd04950fbe1f78c368c8b1a6c37946438186339a1f7c3ef0c8e19143328a3b1466292c5a543ef90ba191c320864307de3c6478d84a1009e09a478e86ea9e37190478e86e89e3309ac25186f290bb191c1f786450c8619042e685cf009e09ac78c86ed1e3a190c32285cf0b9a013c3208f1b16f621725a5c63f0a522d2a78dc6410c8619142e785cd009e09ac33288190392026c0fb4f198c8619142e785cd009e09ac370c12510311136250804e87df190c1f786e10c8a1904226852914761284704444d8dc2140a1f7c6470c861a6c4f5869f132e1a4c4f886310c5225244b281e10c8a18643208f190b9a173c2dc804f13da26b42b38b7b1c7624ac039807b13a60fbc22689c09e333c6432386430c8a1bbc78d852914763c7638389ac9e37191432085029e33191c321825913593c5e4a6851d140d1916322864713d13c5606b804e9da709ac02748f79da623da6d3c6930b82369a789c21d18d52dde2b38b76838f026c0e34f1187ce0f8c4934f0f84be09840274f0d833a0642321c6430c8e27ca785c25704aa013a784c24d041d3c1e07d822e9e0b2cd43634f038b7600ba780c2ef08113bfe1ad81271dfb063c02745bd8b8e171402745bb8b7616f40274efb833e184277cc5b90e0a1bba6cfc4311b3d3bde00d82ea9deb1a6c2e486f29de700cc778c2b707613bbe01880f50342132a776cadd18ad3bae1a582d09dd32c441da47258e4a1ba2773c2630d3e1bca744c49f1d113b9631f8b4a9bbf03e401946b5865e1ad46ef803296bb16a45ae4ee39832332c3754ee1887a103a76fc0810065294e52984289dbb0e6c5c28a5394a6109276dc1ed0035381e235863d0d26381a1fbc4d307ee132276bc68f0d1a266276ac53718453ab628e84489d5716844758b949bcf1c346af4b1f8e2a2c7a6e6c1a712c9341629384e89557140c682850694d31c6433a4a4b9bce2aac4f98643149627c41cd89e514d2265c332886315ba27cc4a48965043a069c5c6801d1b99379e6f389ed155627cc321839b13ca29a44cb86910c5e3aac60f850d1d6a27a42818b7f0a0e16442dd82d1009e3ab44398ac10da226b423f87e50e360dfc09a84d09d5b2aac4f98eab183e379c4f68eb513d218bc28685030b76141c1688a4b13e229a44cb8b690aca3b826b1c3771909246e321869110c6218456e8ac11a3e246c6b1859d092222aa6b1c23f043e1a446b1874f0441246e4308ac11a3e218c56e821f0d221b5457f84930e9e291c48d82209bcf177455589f30c8629a4598c99700522592555c6310c5e26b4555887916062cc44f68ed71d5a19943348c3704b2379c0e44b31935a2aac43c8b0316622ab476a89ad0c5e3ab60e88ead12fe3b2e12c81c8999716fc0274aab935a2aac66589ed1d5a25fc12c8eda999726b452589f114d2265c1cd8ccb13c92aae4d68a4b13e20e6c4f28a69132e2aac4f68ccb9dbe2ab638286310c5e3b2c2e085bf009e09745564aab935a0e6c4f28a69132e1a441c38aab04b6096412e897f009e06ac66589e70e0e3b2c2e685c913d22a9c4f54ccb949627c41cd89e514d23b744cb4aab9dae26b452589f10736279453489970d220e1c76d897f186e06ac5558edf0c6218bc3838ecb0dda0d6c251804f0b96332c4f584d513d13b6e4d68a4b13e20e6c4f28a69132e3b6c770cdf912c93b6e4cb856713d63b6c76fc9e71dbb10dc5c689649db718c431787071d961bb4728835b17ad3b6600d82e49daf14744a44ed58cd2191451d889f13d12cc6317850d1d6a2cc44f44ed38d8a3b461168a589d9718c43178ae70dd63b2609384a104b6013a525c39b13ca29a44cb86910c6218bc1c3862b15d6292c55a8ec913da2e9438789f30c860022764ca69132e25944a481e10c622bac31583870c5e0e6c4f2869114961b2410b8bbd162a218c28e8a43183e27a44f98b69174628ea525c965034e25240f086650b0e160426f89ed13d62a9c4f485030a0e3b243218c3713e62a4c13588190392049404d8a4b03ed3b264a489ed0a3a0784014866913e6218c58a8bbd042e26b437d86c4954f191426a8aa69d7b142c6b0c5030a520b42665c6310c5e309e2e786ea97af128c0274a698736279447c88c7114618c4613886310c22b745608d611d7a27cc34486431d96085c5eb82370da62bfc36a8ccb0b22124c4f886ad0d5e159418d84430aba27ac2b785a914d12f5e61388611582358475e89f30c863b2c3188ec9184e218c58a88611582358475e89f30c863b2c10b839b1d5618c4317821501b604740e7896517ae25fa767c60309993b2e1cd86311d9608341098ecd823e036a765c39b13ca27cc34486311d9608dc36a847f0fca2c44109811f01da3b34027824f13593b361bb84ca9d9718c41064ebd8c623af4765820c9d7b3af4765c25313593af66b08ebd0c6200cc764c0f104293af61cd86310c5e00c415789e91d6a3b244b282170c9225fc13181cf1b1a08526b0c39b0c6218bc4f68ebd1ac13b26106821304ce))) (q (ReplayFast.packedGroup 6 0x2fac39950639cbe269450a8a2312ae25cc4c6900d0292165c16681d317914186014896f12d624f448f895b0292165c0ec823b17920b3282fc9cb13da0f6449a505d927a2f2c4ad4c1d8736404440d8c1d00963da282dc6a10ac1416673d86c0a0af172c0274f9b9a4a27047cd89d2a04b40944ec436d86da27c2812d0251429245e32b869d0dfe245a82acc8d0d5d41466469050a0a72b747f950518d5e413e7eb89908e7f1cfc4a4504d8d16412e6d886d0a01726447e6c02912bd2f167e68bc52015403e7e78a2894bf267c4a88a5f130d205e303829e8e93168426a8ba1172a1b4400a81830682044c3a488170f9612641228b51128a00744b042db839202a40e742c1a01e0b0416d50498b4226ca823cdf912d540f62b385e69937326c81e899e9ea328945148a1f142e25647a8898ea08b2684014896ea087267c014896c9d0b3a144b750419f1e3fa47e083cd1fe940fe092903e9e673ccc514503f823a109a6d9cdb313c540ee24f903b084d408e81186d0a07b2ebc4d05039805240e281dc115099d40e6166895a9a9b1a846a6503781023ba26a6c3051a99297e0d581db14bd36c66d889b6a06b004c27e50338d420c1424d8424a06329bc48e502f9fba27bc4ef83cf126d3f767ee89d307b624a2816c99706da2e323a8c2c509f907ce0788750816b07cc05a502b858a3a32814c62f039d21564e9885513ad372e07d8dca86db0db44f350278356262a051c0a30cd140962238a02a047408c2cb898919222682811c99d19222612810cf79172d407e02485d8a03b26845c6896e8c8b1974322501b9bf225a280cc3ef172d405e09a8dee94bf08ec52f501581a600ca808c425202210b272fcc131cbd404e11d897ca02304847b4500f92560f5c493500d934a08ec4c6500b934a285450e898d0b420b32804c19d0c1d401e80385970b2a283a803ca110b422862606cc0d12e9401624d835c981b285c4e88a25131e27cc50f895909aa0b142c981a51819400e4308ac11f4540062b389b69ee3263c4ba81a51ee13ffe5f588769ffb27c44b9898d181224e27fdc123009d3f4e7c88a29143625545098a211fa6262a7fcc6db0c653fde4c983d1132d3fd659889f29fe7268c5c689709fe3076c52f4b718e1a2dc27f7c95912ea0bc449d4fed88ba00ca7f5c9c113ce27ac4f4804713d93ec67f38fb10d553fa64ca89e30052258a7f3cb8d1fcb25bc399896c84ef012c13b4fe38e66267a71bc08f1c6d3f860c786e89fbf09fc14084d09fbb0f9c1e6892a9fb71a7437d8b709ce71c1c7394fd9835629ba7ebc21d12bd09de026827699ef33dc5054fd58e1a2aba7e9cf991fa32f146db4f7f9346286c5138a211efe25c27e7c9d107ae27ca154cdb7133a069c10e82a91bf13f3650e898d142a350c4ab4fcb8d5e111c4ed8c6b13b930360e98c0c9f8f3f1c7e4cf8d12c93f1e6098029133e3d2c4bb899d128229bc4d04f8d92de25744ad896d12c624f47c6896a9f8b269c51589751f5e37e2701c99d1c0625027e1c3ef1efa28a27e0c9a314523dd67ba89549f7f0f5c1e689be9f6b3ed44f14fbd934a28ac01489729b4b36944ba42b9863e0ae27ddc99d0b2e26827dcc9a51456289c4ab897307de009a789c86310c22b7456086d3134e287c5128f1312e91ea64bf87a912913ede5038a03140a260c7cc894c9f6b27441e589f29f6728a450d89cd13de284c6db82c5178a2e827d8c99f0ace26827d7ca1f0ace28927d6c9d3137e3eae1ec89289f5326b44d489b310ee26da7d3c009134d3e96515864b14293e8e4da8db7136509b6026826c9f43168436b4e799cf225aa7cfc717155d3e764d08e3b12dd3e6e1ee89e69f3305240af4a35946a26e27cbc3cd07c627027cac3df13353e4e7c9868b0d0e267a7c9c9a70d1e287a7c7c3ef1f1e28a27c8c3ef1426192c5144f8f8c9a27ba654cca9134a1a3c50e4f8d83563e2e1c48a6e9f1327841e689f09f0f0f344ed4f859ede263c3298a169f07221c5818f729f03273c4f883d912713dfe2b38df89efb0fbc327898a9ef70994133804e9e872f146a14f379e6e3d0a7bccc8d0d16269279fc6d50da63cf42cb8f3e9eef063c2ae4f75804e25c27b9ccc70cd13dc64ac8a2912ea07844ac8a171452297c4c74f439e8628aa7b7c64b0c9e26127b6c71b0c1d239e47389e29ed7049c08f8427884e18c42154f6981de03627b3cf3500123d964c9899707a2266a7b1c96512d23d861e889609ebf28ec4e689ef07a22822610c1a7169920a643b882918413d764b5896512da21dc4b04f5b8ace31227acc4d509f13d261f78f4913dd3d5e4ee838913d93d564ed84d513b13d4e5138a23143a255c4c68a151ea3164c7a7c4d515093a7674e894c8e4b197c12c87249e9b1a5c59a86c89e97265c1c489949e930fbc3288a129e8f1a74252842a9e8b0b145d04f359e6a3ce44f94f438cfe1a1c50e4cc5998a286a7a0c70309913cfe501848513d13cf651289ed090a281a79dca2514223aac50c4f398c9630d279bc67f0d02287a79ac65118693cce4f7848514113cbe36486c104521c8a795cf2b1e5e3cc649483d513ad3cbe1e48f2d879e24ba795c9e713a60f844954f299e52195432989e89e5325fc32889849e4f111c4d84f2587de262c32a89ee964319745904f23862e0292790c0d501f6084a78fc1491721) (q (ReplayFast.packedGroup 6 0x744ad4bc58a1a1b6c2998f9107f22f1448c88b3142e28a44d38fa71456287c4ac8975034e087425981e1014619a44318add162a33945c68df91ae60e84637831b01492f166548f9107f2332c48a8a15144e1d2650e895712e6425c5e281e1096606ec3a4866899973e4404b895512e2268c64cc01d1f65025e04b8a5f92c20f5c4b2474990d242d443040978e92307c0f080968e930aa40dd8ca91f220fe4431886910c22c0c56e8b150f7a20bc5608c9900122e346fc84b30636297c66588dd0e922542665c21d034e00746b981e11b6e317436a8aff156231bc48488cf16253266434882f132626744cf85a117b2265a154cf911ee6218c434886116062b744178ac11c060aa44b6896b12b6350c49e42a99f220aa452fc94f1932283a154cf9114be168415482cd003a24fa64cc01d05511b6e26f8054882b3b1c7844373a09619fc4dd40b589c20dcc2998055016a10543818f5e8c0706944b0902b1279105620a826504a608247bd819f1e8e16fc1a4860e882b085406a80d7046a180c02784a50829180e2e08f0c816b138c05a820d0426180c36d80d50c6600cc211833086e713841b94419894a39c21b9c05506e61c146438213041a10647fc478f8b7e183a20ac5bf0ddd0dce02a80b501fe321c0198253064e0854804841501ae332c37740b58426083406a826504a63dec019819f0b7e0dcc307405580aa02d473d8e1d0456181601985f7860637fa0d1c5f7187d05de73d8ab4816b02d402a863b02ee181422d8ab50e2626f205ac0b500aa18ec0bb81a30c0b39ec79741a388b62ad438989b8816b0154271863b02ee17447c8850d0a7239ec55a8f2f0d921c4c1158cc9034600cc334837910c20cc456082ff016a08dc7d1417780aa18ec41189b909c6015431d8c2d0a6639ec55a86c90c0617dc302822b00660cc417f80b5041205dc09384ae82ef2e141ef40b5842a064478a4055816a01546ff8303060a30fc01985d901aa3ddc10a4055816a3e440fc8f3700aa28a45158975143e285c512859309aa3ebc45989190a1a3e0c56e883b0e6631ac56a8c990aa203ac188874b0f1e1e640be815f105e2f0c434884d0cd2179c0f0817703313e0e28688630cd207844ac4f7196be1b4a148c2910a9d1e5621886aa852310c4177842480ab143405a82910a72138c02a8abf0522085410680d5082a108411a8ec706620d341bc84ad009d015628680b505222afc02a4291a00e3cdc7c887951f0626e202ac4e3016a1384106821501e208d40198f710a72174402a804f03220a44147836f14653dc61cd885107610dbe7f684cc80ab138c1b782ff1ee2214402a4f83846e09347e9429389920a4c2654f7186de0bfc1988fed14651e5611b90030da609347c140b58f2a02d42da90b9009e035c10a823704c23dc205ac0b50f2a42e42da85610842013c859c127042902d63ca85330a1a42f42da90b9009e035c2b083030066430410a8f211dba3acc1308251023202d485950c1806603fc10950bd8f2a42e42da85331f22138c2868a3b217a18ac02780d7217f3fb421450bda1223e5c61f8591214608dc85dcabf009d428e4308ac110d220bc53b8c5d0c36428a85cc5b7187d42de7bb820c9d43094402745b5860a16d4750500f987e15841aa85b71d12013a6a3ce0d04291e563ca8533201d34f61268d4691d7093c84c47958f2a11fc79b85331f22143469e863f216e284c4e68a1b13de16844758bd8a16f138c2868f911e6e11fc69e90918736422c51d4d3da1223e5c4308d3d20cd3e5e39f86691f2e07844b14d3d95821b442d08d3c9d9f088c35747959d9e14cc7af419b8e9e1e540cd508f90a22e12845c457076141be10b8bd487bf423c1ef908aa007400c73a4ecf9fda3b3c837837d06ee41ec60850b5905e2b043a4c7491b6d42ce50989df12aa27344b8898b126e41b60e981a502921e0a824c2ff00653b3e7f685330a1a42d42869049046e3b3a824cf9121653b3e7c8900f1372143482481c9039e07dc0558ecea09339d44308ac119923e8c434882f209226cc36790ad20da26d285ac62f085203547c88235041a08dc859cfb3199219a44308ac11f4626f27f6c4591fd942c63358e98993f327c4de40b5910602d2857cb7b009d42b64a489e913d625fc0a48f58a1570fbc509865313153e2e4eb894d140a3e2c4c150a9943e25d46d99076a14f251c0a4897ca14b3d6427e82c51391428e4f889cf16a22852824d04913693cb679689e69e773e144a98a111312052479d42119d8e08425b5c6350e1a2daa5b8c63516e142864e383e313b1427e1ad85d69f533ea44da509d93ba27b41e78934a1373cd483f5099833a0a7284bc9a51f4a002284ac3cb21270f3c4934ecf9d9e132a848c9cd13be0f2c4f7508f937e0fa44eb4c278cba309a5c8c97d172224a2824c68720922e5a846c08f1c49422e1f189c4a113195c37650878cae1bf460c508593d60f3c49950838c6a1b22840c13b1bdd294e3528a52a0ff401c36850098b821c14804507d8d4a1094214831f20f7035401946678c7a199a62ccbaf0b2a316283cc35706b6142a5efd00717bd41de5128959131e41d60d28a6ea0e7069461b5071879a2282837c71b099141b65ec89a8a0d720ec2a8506981ae127c2135067938e0f5c4f44f41893a3d02832d03f013912b602684ac97d7) (ReplayFast.packedGroup 6 0x13c81085910b6642947898a1a8d67268c34e84190cbe19e44c58a1b0356052426a8ce50d652ba602a869d174a1bdc5744ba587be284c02a8ba5143613544d18533139a255434e8a271ce234ec855898b13de0b14746882b162a25c40e98a9ca073170412d86ee9a77197c81c8ed31a7540e632f82691a7539c61ef8a27142601542718ba51436135429989cd12aa1a7402585bf1cba106481c8f4913de197c21882c513163a34829882a9cbb01541ef870513710f7e02a85f907bd17be05a85ef1ef61bba1efc05507be1a7426f80b48bfb015434e85fd01690f7e02a83df093a14cc51d4cbd810208cc14d4ba58d3a19e21efc05507be17e631d858717490f7e29980550d3a0f7c69d8cbd0dde17e4317869d14763fb421484cf022a03b406c4cbd80aa14cc3818a3a967b06d44af43df967a3e2402a83df167a32f26e3c4d510ad32f634e84e30cf208dc1f785330a1a39c44308a5d1b8e383c72f8cc7197a39726e3ccc90a1a0fbc27185331ce208dc34e8679205626b472f8cbd997a253c4b58dc7133932f64308a5d10c60fbc6658cbd0712339265ec995214e32f44be4e5d9d5e1ea2217c4291cba10ba860c9d9214e2e4233cc5b30cf10f7e59e853300aa1c0c1ef4f0d8d0a3c3259ec05509c61a7431f8851170a2cf408f8f689ad72e147b48b3c8aff1a74182857f1ad629422bfc57f0b6940ae34e865f205542f620c804e9f471a3c7d150b58356202242bc86114ba21a4417886307de076c0a481ab10ad3b8e131865f1dc5425e13190969dcf197c77350a384d21baa84bc65f1a75424609d84cea097099462150438cbe3942680cfd71a0140e61cd869d0dd210a43138f6907712e9673d8ba4a057106460a502184ba129c3774e7d8b0a119c34b8a791cfa1b12801ce0d10353fe649983e713b53f4e3458d0b19bb1a2c66e4fb381021d625c7c1d7171d3ebe22c8379099136460938d909f47069c3c84c0f81b210aa574c4610c7a2ba470b86c11666303c078881b1679386e70d88629f2f3b1c127829c9eeb0e6c7ba4c4f8d0e313a6e6cdcd132d3e1e4cd81a712d13e0e4e0848513893dd631e83b0877f3b1c1df4f158b6a3c527a8c0fd00653b763508edc9e2b42e40274f1399ca20aa788c6a11bfe08341818ec69d43093c7504edd90a23b726d4c00913350dee1bd8330877f1a84106405d844a0172153c341077e0a9c1654c998e36208e09e8acc8e9308a436346db8e1e1b1a154c115012f03b409f4055812e256402a8697145628a41fc8c1b1f221434789409780aa1a947c8809713463dd402a86a5012e268c350850d0a6625547c88c9912e1059e78881671251025e04b80550d2e1a9435082a8812f14cc04b8054847b264c1f18994812f1a5c35286a10cfa3e4428683f9012e24543a48a1482ef26742d0899e80ab05dc11e8f911e2a36a438980550b021b6a02ac177047a3c546d487131f223e9c0bb823d0c763c54411805514b203543e78f509e2b05dc4de46db80aa3e9a0bbcf1502ee1b6c7a7cf911f8107ee0fd89aa9e2b05dc36d823d0a723e4478a8da90e2601bc7f480091f293c567c8900a9aa726841668988972f012c24f8c10834720fc4444177847a29d42c380550c76208c299850d02ee3e4c7c88009113622fc47489a3133a25744a08993133e266c6648e750b421354431886910c22e5c58a882f0912121c5d08e53148e0afc39581a91aa61e420bbc587034605da53ac58708b61c3c55a423d847a1b6c53a4f1392ea371e0f0821d1b8e19a21e2c451089e1d0a11ec3c5047a1b6c4d18f911ee9332e7c389ea97a3135c27b46cb8d960d044268bc317412f164ce89a11282267c7a78976878b1b6c11e8f9119963c4c7dc8bc507891f161e68b30878b14347bc9045133a25044ae859703c240843348861158229dc0899045133a165c4a0895d03c219a44308ac114ee21a4427886315ba23a445f889b05ae0f140dd8b31173e35ec4cd867b1fd22f442b28c61180a179c22781950f892f4661f8561060a17640ba8b56878b411472f8cc71ee621a4430882f158229741e280291b7a40e21e2c8bf11d226744a089770b2e2a140a48e0b02221b4426b81c309fa0f141a08bd09e2708f429c4e0390de20026b5c0f3085d332e36d823d05512c4e4b181d712f90aa67bc8f910a1a14e47dc82a903762c4c5e2c0090cf64102589d043208a159c803889b11d226744a0895d09aa07845218449172e218c4348f1315ba20bc0898c6b0e66394c18b87c4847b1b6c11e8a759456269c7c88975034e0874514895912ea07842868a74847b1b6c7bc8bc50af6177411e8b13144d31be5b287aa962725c44d189550a763e4400e877b0f4235ac4b889a3034e087448888af0da6221456e87bd036e3fcc6918c6101d20c6c6fb477b910e35ac369423d8db62f142bd853309c614347bc8f9107f235cc00484b3199639c4431886115ba2c543de8ac1047a241446688a9142a253c4b5821d171a37e400e81e11a8a0c6c85186d515fe31bc589423d9f2239c44308ac10376380c45c88dd128a25246bd8d6b058a21a441790a309fa08f411f877a9c073e447388d6b1c053c3610e81a7040139c67cb863f2121380e7c890a3003a297a665cf791f223dcc4308ac1199535ce4c983d7132d07960f081e5123d04ae0a3812a999735ac53b82cd127e)))) (q (q (ReplayFast.packedGroup 6 0x4bc4ec8c350d3a25ac31b894f13d238dc40989b3152a39461e789309027285410e9025102538de0e989851f5626ca61ac55312d63e342a98a17133a30d40144ca9909a17aa2a9c12f0c6e154c0c3869d186f195c5a745539f1a04bc29a81870c6e402c7288f291cbe245c34e86570dfe1ba42c882370a1a42946548ff90aa605cc54a8fc9204230dc79490ad15021ea261bd0210a1a38dc1e78c37124d38de4df892912fa276c1628e36a14b04bc29a89170d3a195c37f86e9031e172484bc04f02323a62810c1d303be2482728c6ff19d21a747d5909d1ca232a44af89ad0ca2264481089aa82e705cc4a28949212e2542810c1a7135a26a461bc50d07120f3c1628c371265394634e86ff1ca1402e09785351f35394632b90890dd239441358fb09f4b3e947de4c479f0a42920c3c12f0c6e14d427181871fc63d9a0c3cf35025e14d44418f8d1f36061c623908b201626f2623cf35214a311c7f490211fe9311e6238992a14b397c4ae906112e9422e38c813d03de3a640258044830f3e3409785351f36061c845509789aa376a845c95f13223cd4829c029137940b61e78922a04300a480fc3cf1275061e0c3812e9bb7376c5a8501da08a289280aca230b2e28aa809c04b203d3fe632b90890dd209b471e4fe7a00e164c50f4fe38736422a414c9db137e275c41489d29fb713247ebc349063a06822a9c9a1143213542a94c47932e0f6449145f9988e1aaa2a9c953131217e42a9457f8cae1c04844857f0dd13ec62e4804e9f571c047074f8d8a6204ba40bc7150a6e220c0f7813d017a13440228123102d3dce1e58faa9e2704f405e804502460a6a0b9c17312913b6680989949ce327cc2d089ea9be327242d089d09a77276c2d089e28aff172c2e4857e98d716342328ab495d317548104a5183a625c2392cddb1d1904be05a812f14a2138c02a87250baa288434e8ae90c7e34ea574c9ef12aa286c50989a30d1e277c4dc83891be228ca392c12f12aa02d429c8a5115d2015428689b91436284c4d18a210d3a3d244f78c6b0cf61c944c58f9910562b747bf4e5b811e39560ec81c298d7288451385670d1e13544ef838918d637c62708fd9131531ae4ef8a2714121c946354d95834e30da574c12f15d20152528c12f00aa2ba409780550d3a2944317839b1b2a17242e5804f13720f7c5194d9594a20e6c02a8d951be22b9a528c0550d3a39545288429084a0c0c78985cb202a013a72acd95025e289c4d180550d3a10c44aa8e5509c2262c4b881d31b7d39564288a329be31c1c5194d95825e26e2635c98b0356111c72d4ad19e9236544f7412f80aa2b441cd80b5025e31ac6b58a329b8f3e8c4af4bc586aa0c22568c12f00aa2f1431d869d15a23f6c6cf80f109be1b226cfc63b14b208bc3644d6b8d3a1be422d8a410baa35ac315862f174e1bb46eb8d9f1c7935ae520845b0df21a746b54d9f86aa109a6b5c42518620d543138e3d0dd932064f4859313d909b6025826c98d704bc02a863b0b0231ac22d8ba298d704bc05a858100aa1a74271863b0ac20c0c61f85cb1fb63324640853907de143472a8c6b0846105c16a8e1d0d8239d476c82170dbe218c0198b15009e03dc094809b1cbe06c44af4c6b825e160402a869d0ac20c0c5e28e1d15a203c40194bc59cf604ba520c45b0df22904573862718612d364c1897d07c22482097c0b500aa1a746b5812f169a3d4c27089ba969b2d346b580b50a7219ec0978ca907de015434e850d178a31ac6648e7510c62b745b28e851a0131ae286869d178a16441f7870709c23dcc6e3886310d22b744178fb1215a10c47c684cd043a04f46358ff8969b35ac05a8539025e32a402a83ef0d3a14345e28b4d15ce1c1c7eb8cc91cea218c56e8b651b3d2d36286869d178a19ec1f78b4d0cbe3dcc663886316ca3e347f14b4d87de1a7437486f30e0e08dc7eb8e7510c62b745a68d9f92da31ac4b74bc5978a13844c84b4d834e2b743de8fb11b3e2d322eac04b00921752270c7071c1d04be270812e87bf1c1c6f8412f80aa39c42e58d6b016a14e41ef869d025e18bc5b0ce89009d04be02a8e710b9635ac05a853907be3f9c0278b61025e2cf6400855908ba4072097c3ef0d3a14342b08fed0606108c019812f06de1c1c36f8cc91cea08c44318101162a01cc04282db1cbe2cf21efc3051fda0f7a640c69d0b923202744cfed1d12109280ec0d3084d3f9e33d85389fc7265c5b289649eaf40b44b24dc79b8e28426b5cd6b14652f165e2899d1342164c4cf4f1389be30fa738c0550d3a137c2ae4e5d860a158a6b5ce5d1ad5325e26a8c969b8f27b450c89891b8e254a72ec39b10a22c026b5c0b50a7134ee4288d6a8f2b3f9c7f1901c8e4b197c39286f285230a4435546b381da303a2fec65f0dda063c76945f99eae42d44c445ef84b615fe12e804e87bf0dd4025869d1e8e303c07684ca816b01542998ba500aa1acc2fc869d0bfa17bc29983df139a284c02a86b30bfa27bc16285f90d3a425c4c590ab144e25542df8ae70afe286c05a84d50d02159459f8e8d01aa20ac2148add0f2917f602a85f90bf91ace29980550d662e9624e8f5e8d670f7c02a86b315d318ec7ed89b88d670f7c57489df134614cc4e689551426015434e850d144e39747a489ef058a0e243598d3b131606ac0a489b92072) (q (ReplayFast.packedGroup 6 0x234c48888af07f21ab47f9805d1af61dec2278cef1a1e08fc0b6876f1ad93d0611789df1e92268c0d389ef07121a143c988870f2221cc50988d3122222bc50d8f411452087434286ad00ba36dc6bd856f0ada33ba7a0d0d30e5208bc4ef8f491346069c4f783890d0a1d7c417879110e608745098f4108621aba7a0c71b2056262c4f78f41139a0b147468954a1ab20fc3af4345856600ca19cc345067217a2815c69d0cbe40ac3764f4186fe3d02869c22f146543460e98954a16f165c7e94221843e088279fc6cd1e7d180e32a860285c31c2c1704ad3834a2b4a821c4b3216d3aae3438eaa8d6b1ad439d4b3b8a522cea7ccc5131f313b861c58ee08eab06a43aa4fe78bba3f9a547c69b2085209631d8713104a2a3c59a50c98b861a6c32b86ff0dd2127425086eb024e33fc02785631eee0c8c7454a7d8ca2070404a809314f936666ce8d989a671a34699477b8d161dea3ffc6550ffd41867b7906084431a141104ddb8ca2376a42bc51710ad418e7b790629e7f3cd479f50c38c96432284dc6cd2135180e3108602a15b3ca485650bd8d46084a797c6991e5d398e3268e628f07077c3c1444987de112200ec6cd0039205e40b8faa8337015c0cd4e7587de39d2051c3ef01453ab61f78eaca16f0fbc0124eef81fa3bba678cb2719e13aae3258eaa8eeb18ec3ba46bf8c9a1afa59ec49f16793b8e34f8ee297b319445ec4bcb8ca62f2a60ec6a3216d0eb61d68c1c9f33194c7cc4e5389aa394a5a8c65116a13b863418ee09d1b194c7464b798e362de271dc1a71c751d561c7875496870fbc5a141fd8c7e07f2694c8531a512e3e1f78b8e989f192c627504b8b96412a1efc4a307bd3f9e2758fe6a07319840e444198d3a1062610c6851841209631d88249c2f1a5470b4f218d4a3c8274fc32f1d3d3a1e32e8e869d37189c74d4e6186fe398267dc64f19f5199e34c86668fb31c4c3ec466987de19a27f1c7052071290624e8a409eeb11847ba4fc78c723f8a635c69718d529d634b8a7496e31a5c5b84f798d460852160c66505813ce631c8ed49c6718dc7194bbb8e262eea62fc63b18bd38de3668f78986b1b3479c484190822e32607c599148d1e9e6c289548e5308bc4dc46bf890a313a2dac57b0b6908be09787a7045e18d4385845b186218bc338422f8d7e1e9c1178c351c6d08be3d3822f0e1a264411787a70e161afc215cf35001108be35f87a70c6a1a5c097842b1f8e196c55c8cd71cf61b14612822f01e23044025804d04e61ca2215c6350d2e116c5d38e2d181e3094215822e9f8f1afc7c28f93217a3f1c7d350bd8f4e302e31a870921791afe3d386f50d2e18d48618c5f18d6302c35f8774a19f06cc7d1879ca1871e9c31a86f5217b1a5c63585870ee9314e62989d2a05b40b428c851112a540b64e5851312893c9e19184e8872b144c4a64393872a0e4a0e2c4f3038938c632b87010ce51e9e793812f0c6e1e9c32d81eb0ced35c638c80088f4f3c9c0978e311f561e9c5e3c9e113e20f3c49c47a7825e3eac72f87a7178e27a44e9899713da25fc4b2892b043a01ec0ea81b30f3a2b0452e902d1ae227ca816c917046e1ea25e3c7a7025e3eac79490bd178e40b40978fab1cbe41847d590c2978f32344ec89e312c625f44ee8ed91252165c6048bc70da531be63789e2a17b04bc38c86370cae19c23d3c12f1f56397c85e90cd0f4e274c4cb897f12ca27cc495823b043a01ec0ea81b30f3a29743d450cd9f5618dc2bd900b0b6a432e1bf8ef785aa3bda3d3c12f1f561e9c81689948f4f04bc7d590bd2186397c63787a712d62614498821d04762b4a3d3c12f1f5642f48618c6f191a397c3d383cf123d1e9e1c4812f1f563ca410e90cb1242261c03d84d50c4a1e9c0db50cb843a0e240978fab0e3208ec569893319ca1eac02881d11bca2472569c07b03aa2b4a864c5a119ca22145db4c6f92c625f476c89291812075463750bd8e32195c34e83df207242f2718ce31217f26547e5c99b1cdf0f244cb4e319c6242fa5c1c59704761b4c44287bd15ba221c10e8b8308a2113c7374e319e4e18dc0978e309b5b07bc0e88fcb07120f3c6d6891d126624d453789309f97275c86082f51f95431e4ec8a03079227a2862c3e11335430e80f89e2a17f3ca40044f279e4e26ea7fcc9ad124a0f644d44f2793223c9c79a8ff9216b414c4af4e158cb63852737cad51bf21d0c3b687871cdd3c9e7938637025e42ae32b86ff0ce1025e2678097084d3fe67938637025e3fe47c6900b135a26cc79a8c8d132226ac4d4895f137a26d44a183890a32069c26a85a11bb5402e350857b20154296316862f217d3c9e4dd8f271f3540ee5e18fa8a01713a415c85609e4f38dc4c8865713562c9c0e8895f1e4e36fa7fcc637025e308a7e4c65b0ced3eae38c81ef00a139be3d681ab187a1e4c100806b1226052c7374f8d8e2a0dfc72bcfed09912f160ea892481b318ac72b8bc500620c8406c84288aa73374442418783be24ea097c553025e061c2988f8d18171a5c37a8c6b0c6a317c8448c0b1c5a160452c8bc51c7a03c47a34f8d9cf6154a215c0f101ee30442158349099d38de79a8daf80122642607cba708b61a5c6d58b35151a0ca481d8c0e986f00244ce4c358c6a1c346d74a959ed6303a2a9c12f0aa630d4409c69d0c7230da2a9c553133a) (ReplayFast.packedGroup 6 0x344c49744138b6a15ec85c804f04a23c421cccff316e2199430d90e30826195c8128f29073225f44ec896313ba276c4a38829034a074c7cc90e110661ecc86043999eae199430d8ff30826438c3808ae90cae094c35286ed094a40941e4896914ae41541cc502583d6356a209d0e31fe62dc4332861b204a104c4eb89dd13b6251c4f18513090a3aac84390a6a04b3cdc5018a11142e283c50a90251c02159c5af44139fe62dc48718f371e6a0f244b488a7119624045038a0d140a282c20990e71305104e2b384d5071206948618d0d0f2639641218241092a21e422784510825439e7f98665210e186a872c0d51001438e332861b21be3fca870c1ef164d437e35285f71d8e41ee83d82128bef160c2fb50878cb62116126884497d327a40a489ed1e7e165c28988870f5a2f0c5f481bea0971a948434feba0963faa86ec5891889436e018858e905327644ee882913c1435e7cc894899bf144466f50d39f36010c7954e5d8b923972866c5931369432e1318c42a18f3c3c7bc4bd1931a010c4e742c78ca20b1c5e850b78c6e14c451e5087894e416613386eca0ab06944c14feb9ef639440274c5f98be31ae6358ec29f171a9432b90870dfa10647bd804f094e422278fc6a520b1394606b8f789b97172c6214d6d8daa1b4411b8d318b22310a637c53500a1311e4af822f093a18dc4b2896318de0f2c4b085351a3a3eac6234c6f92be258c4b2822f0936127c6e58feb21292ace342868b1455186e1b7861a8733281c7c58e4d07311da64158e8c8c3734c44b245b78792258a2a9c9431f3225e21b7c36f0856277c7a48a131346186c24f849b093a013c51480550aa61da426a8a1b00521c6c0ce857b0b6e182a3b4c49d14521a2c02a81a713de284c7a48ad110f235b424e8a29093e126c027838908fe289c3b490b714411da610e8389079627340d3868b0f221e7438d819d06fe184c2b287690d61186e2158a328aa726e4215c36f08fe10ac24e8f350aa6186c3108ab3132e26744ca89a709aa267c31b89910e3231bc4d085970da2221c3d683cb132614d468e8fab00a225dc4a0892303a23c7a637c53121992ace24e8f350936127c5598c6f142e00a44f489d91b963942637cb7109aa31bc82a90c721963cd401450cb9b9618dc298900b2109431e79a8feb005141565b88c6f0e3227cc7f79053879627427f7c6371b5b14d46804c0b8b02287a559c9b3093a3cd426a8ab31816414a677c3cb139d302e31b8531201626d2559c49d1e6a126c24f905309aa24142bd89b4920b2244027455386de10ac24e849b093e11fc2a989b31b5a27644f483891e6a267450b868b034e1e443ce821d120a372c49882f1129d24164ce821d142e1a2c0d3879110e633744428905115223345088df91fa6415402e8ad50daa0c6c2ce8cee8aa70dbc215849d1e6a126c24f847f0aa6269c4c88b71132a265c55983cb13252ace71b8f4b1fd626842cb86370da234744438c130f25154e1b7842b093a11fc2a98b710e161a5c22d8e2d1e6a302c4d58ab31fde26b2559c6350e16431c55980291b65431e2c08f929a0334043384ab3834e202444289bd218e33a464f8ab3136d431e29a90bf8ce22b66028865b03e12ace2cb86d68aa7069c1b7842b093a3cd424d849f08fe154c6378ad913e228ac1c4868b101222141e589cf1fd6405436b8ab320193fae6e5853721952b6624f849b093a11fc2a98c6f1e6a2b647f585351fea3fbe79a838907963ed485b89ca9fd73cd47d58685043a069c0148db315de3fba56cc21d0aa631bc6e58ad90a62432c84a4ad9834e27cc49581ff12fe324456c8e389b971c6409e81ef21b2220c02280bf009e021c0ce82551b9531be4f08f351fd2274c0ff85311f5631ba2a9c9ab0aa626b2680c4b700a1154e1c481a71e6a26ec342879110e60f2c680804f0aca26a444885531379224638a853706fe22427abc3c914053b2e4f58e4d009d10ae21590c69b5b2dc450a442b86de11fc7f990bf1b5a3cd4215899713e627b434585970da2221456e8f5716e227c2215cecb21b636b42154ecb9b5a3cd485f8fe89b5b195c6d68f2903d63b2a6d6d0bf094a129c6d687010d3a195c79581ef21a6013c12d86eb0b962dc44f88b271fd5434e0f7865707920f2c59389c49c9b096c7264dad8e021a7432b8995009e096c37585cb16e2276c34781a713a6277438089e1043a20a431b85351c622ae46d650bf8e2e42fc3208f3508321a7486950bfa1ae42fa86dc3c91335435e86b8008a1b307bc5c550d78d3a1294869c4a7009e195c12d86fd0b821baa2a9c55320993fce4d589ad079226c27bfc9ab135a0f3c4924f41870e18ca687c32907051dee028872983a22a721b7c22f1e92284c86987291a1e1dec7e0870706de40ba3bdc4d514361a8433c8a290af6268c7a087a10ef600744aa4f4189aa1c6c4d183f90fb2289c10e81a713de277c6ea893710460f2c4e64d0f8e52434c6878d6d8d2e2092687c22f0e52434c4d181a713de277c1c48a131e92289c342821d0f2218943c988730f3a1f0c6b68f7f1e8228a435685651a1d3d0635089a3034e0e2434287910f3a087438384e1131638e449b836f827a0dba6b6c22f13be3d244d181a713de0e2434286250f861e443ce88730f26284c7a086a10af619e45148d0f910e268c10e8685034e))) (q (ReplayFast.packedGroup 6 0x2dbe0218044968f1a94385845b0d8a08ac761837907ed16260238f1f077f116c1df4211a1b608d204bc1490b2e121a022c0470cca021c04b80450d4a1624128824f008e1c54298804f06ee126c59b8355042231fc59f8fed0276362259bc377093618441418fed099d162602280970b12067435280470e2a14c459b8ad28b13011404b85890d4a011c38a85312016176c1bb849b06aa084459b8c7f1d8e318c59f42118e2a3fb42678425052a08422c4c045012e1a9402387150a623eac2c4837d15a73b1c10645898c12162459f8fed1d8e04ec06a80850201240e33f86d516b63182336c1cf1b1e0852263c0d70d4a15745cb44b78712376a215c4b712e9027e0c58610812f011c04f849f0936025c02285310d4a1c54338900b0c5e013c2158c950316184459b860b09822cfc06a8309085910ae61686a5120613b20b9c0f7041d027e0238045013e025c0b985310e2a42fa0b9c8830a6230b435287150ce218bc85280d51e3a316c59f80b709d208d415c820d084a325413a818b098e184204fc531008e1c5406b90a50ce1025e02280470d4a1c5432d8ce9012e126c24f804f04be18cc5be9028812f011c022871519d214c474e809f009a0ddc77d83551fda025a04fc047008a3a7438a8ce91e1e196c3528633013a40a2022c0470cca0114043c42b188d01160238fed008e027c38c8bef010e127c843847f02e601147d68fb5200e3cdc79a8a5720be2dbc4438bc3212a42b2210c49b009d01160f7813d11060112153c1ef027a01120b9c09f010e05cc2fb8ec70d4a18bc1538421042505ce023809f0bee3b1c04390870d4a220c0b9866d083a18ca336c5f71d8e0a9c82d8085083e200409d810082e71c640f78f12813f011c7f6808708fe011c1df809f1f6a3cdc79a8b46813f05cc32d862f008e0efc043849f093611fc35285f7054e06842108f79046e09d47bb82130aca200410b8f2101ee31ac4f189f3131e25d404f8ad31275027e32d84d30cda027c05c4c6b9e6a0dcc4428add18c227c467789e0968f3f4483f4173810e11fc0b98fb51fa212221dfc6a50e1631ac3624173808e021c24f817317ba107c20e8c8b192a3de20b9c047010e126c3528c03083e431a043c047010e1c640b98fed0c5e1a947ed842482e7011c0438883077e39f4788824d211605cc5a34f11808e021c1df8e7d0d4a3c4431980471106422c0b9c3871e6e05cc50b8f8b943e41dc4ba41739e6a3e2c0b989e9212a27620b9d00714ae40140d2817313a63d546ed89bea00b258448f83d912c905ce0d28173200a27b450c89cb09aa376a802c1a514de42127c5c97f1eaf25ec1ec89209e231a9478886329c7319fc7b84c0d834a38e21dfc047010e3fb460683050bee3a841df4c0d9bfe43942134087808e39f4043862f0cb6303479b86a51e6a3e2c2129005142e27cc6d989d1144a287c4c78f5712e9401617789bb1e6e401c4d989b7136a13542b3854f207620f27c5cfed008d3d5e28882c520e530360238a539fda294a043c0471fda021a169d0070da5021e0238e7d010e3cdc79a8b471eae08dc1698a57200a30321b8c56713690b4e02382d30ba23c3c7c580d508460dc2802d0070da63f4681d88869f171a94213834905fe00cc26580f704253d5e0238e7d1e3f1a94091890381aa240a788cf1102450dc6802837100653c460e4902903da363a043c0471fda294c04380d5084620046ff4087808e17dc04386a5084e0c140d090c71ef209d47bb821310023bbe07b84ca9d4b035c3528f1120d1021e0438ff882471a9410a40878096011c0998ea511063c7c09180b71dde021a78fc0470266035c35281291fda40fc788c4cb063a2e5a752c04b0bee06847f684ca9d3b035c3528261042939f6385845b174e3c7c7618329099139c612986ec97bf2f7c6024d3b9a7627626fac32f0b1d2f360ea8bcc878718d438683c2996b05244a1419f8c2618240c6819e97d314646a14bc98e123c7c6fa8bc188ce2cca52bd02d1422253c28f89c690533f445d0461b8d920cc476145b58b1a1b22244c9b30827313c4da43999f0a1a9c33f8be106e50db673e8f1e854f1a9482d90e50859011e332861b0d4a3fcc1cc89e9008e195c38082531f161bb4209904b13da12941b689f11d964094399897f10f22f0c86b42118c5e19ca023c39913ce27cc7f98b7113e219fc4e9836d1e6a27a4332861b12ca011c2ee81ff12fe06941088e711292074c0a482a70a32270486c892b00f60d8c10b8487046e2f02243cbc90da50d8e1b186ae854f27a44bf89490292074c4f58e71034a27cc79a88c7215a3aac41588330912121c56e87390f6638840df856f0482066c0ab42118a6218dc35285b50af642e4805804f21ba094406b8210808f279c4f98b7113e219fc79a89e9118e23e445181f913da20a44f584d50ace011c399887910f621cc5e1883f158232d45d78f3f02fe122424386f100821f6c3e68245034a1e4475282a7104120a64f98b7113e219fc79a90870bee25fc1df82371292074c5f4441384a61c0431a83c38d6a2fba1ccc6650c360e647c58ff3073207fc5b886650c36104c41489d913ae258c4ed894713c625f485381a50d7e074c24288871a1a1eb45e183c3104120a60ff8f290a6218dc1c483c9140625a45028a0b129a3a744c181a519ca074c3d58e25011e) (q (ReplayFast.packedGroup 6 0x204c589c56707de397c5828b1310c6290c1e68eae96272b746728c6d07123d2c10e8964960b26544b18b13160a37e22fbc9d9079a27a2149ce5111e61274132869d0dda083431785f71d8e1164212831d052517de05a82650d3a085410680f10d4e08d205ac5f7016a289c793c8131f1109a602685fd04d13c7e32e85cf0dd102d6479849d148202d42e78d6a8bef3944479849d0d3a09942fb86ed0dde197c2e08c311ea53c4e1b581990f361fba618c62f0c4e23cc24e845b18613c465218b43129d0dbe1b789709caf204c0fd4e5191e61c1c4dc8e1d902623cc38381fa88073e8c2014bfb8b82395a549c6570b861aea479ce1d102605cc7288bfb11e6129c7f948f38a4e195c4798a930a0d2fee70e8bfb102605cc293865706d92fee4098e1d02e6149c32b8bfa9def0c142e4869d0ac50f1610f83c504413bbe0a4815c9d4b01dc0da4e9d81aa4122017c5b90cba00ba74bc56b032e179a746c3cd118d3a2628d851d12892ea67ca8994816b2ea405a4bc19fc626aa05ac69d0b8202d437b8e890dd22b9c0c586270c162f046184e898b821bdc3774d618b9e1974285804d1ac1141e29385069d0f0a6414f8ec701ee08ca73ec51712a52e4e1148b929caf197c8514dc79b8e2642728ce1d102605cc2e786570d7538764098a3298d731ac4e3851b1421384e59f8a389c13197c74b4c5b93e224e44b9898d03c64232623c37506a2132c05682e48de7175408f86f295932b243344be192e619244c6481390a218fc40982b517c12e964b6896f18da25ca5c4c25b0b961bba409cc47174a204c34e839b1d12204c34e8ba518b62b2c7b48b8884d3197c1344df18df6357a6c4c0e71c3a33be07d803298d7143c28a89ca988f214462d839b0d3a18fc62383ad0769316e4288ba518b6311a631c6270761316e1cd907c9793143c5e4481390263d7a623c63f17c30e6c1d84ba590262e925e4c51b138d199e31e86670d892e4680d899a94b716e452d426984d21bca5b7c39b211e21447094b47873640441da4b3d8c722d3a252c69d094a2c8258bc25b184d2bde31c8b16957f0b14328814903b2023c57b8e8c894f1c0434e84a704ba4222529c6350e1619c23dac5c70ac5131e352841f098e099c55f44c782e6149c20f84c7094a05cc32c804f0b9e140a263c41f0d4a05cc2fb8527098d17de1328e86898f05cc32c836d009d10be33f8be10da1107e217824f0d4a05cc263841f21661964027821514d6063c2978e088b130634281442f849e05cc32c9078849f05cc2938173168e093a20bc0b300350b4e16989dc877f2e444e942df93c6407c4f9424f849e1a940b9865905be14ac38a841716fe013c06b83bf085d105e38a852b0cb2294c1dfc62b0ce10b7e1278173098e18ac69081730a4e0efc35281730cb20b7c281890504190b7e263862b02e619641df850705a2093c2c4821109d208d416f8fed1ddd0efe0b9852702e6093c2fb87b502e619641df8a6b023218ac5fd8b3d1bfe13a420b84cb05be141a2fbca53049d162631a8e7c849f05cc2c4852b0cb20db412785890bee05cc32c852b14d6094406b8b6f0d4a084c6438c1116fb00c411a4b6f8b1205cc295865906692d1e32c836c8d7b07bc41a458982e619642c486bc95130d541a88db88d7b05cc293824f0d7a05cc32c8a6b04a21c840b986591a362fea535c50714d6140a35ec1730a4e093c31a81730d7a1ed4482c18f0bad068e343854f03462eda35ec6a5151239ec364821301aa1612127c24f02e614ac32c836d02e614ac352865916fe42ea2fbc6351791093e12781730cb21626293836c849f05cc32c824f0a4e2fec280d0e11e550efe72883be898f1a940b986371515108631a870d17dd106e6da804e877f310c2e3804e85a716544ed424f82e6149c32c836d02e6196416987211a36093a169c1730a4e19641b682d286e30d541a8850086db140c1ac850685a705cc2938637049e0db429386371cf61a9411780d514b213a416986c886db1a941b6858106e21af420d856086e3160470e84e905a70acc761424f82e6149c32c8bfa845f109c608831f1e4d05ce0238173093a08bc24e89170cae1a7437f86e91ef60d3c72b41738c6e011204fcec70535021e6f889c6808b011c3328087008e027c0228173049e094438c8c6f0842093c1288fdf06ea013a130cfab1ded05ce023809f008a1a9429a8fab003605cc24d8b9b06f22b4a0b9c7190d4a3ebc569409f808e011413087150a6e0dfc338865b02e6027c24f811909a105ce023804504c21c543528f8d0936127c4828b3f1fda03540b98576813f325404f8274855313542a8426184c2162411b8047008a3cd429a83bf137626f433f82a9098e0b4c2188885136e2d1c56e8275009a0dc4356821705aa0bac06a803306f20acc17142a9846e1a9433f82a91eee159440080d516de0baa154c67f0bee08dc13a804b01ae17641548565217a2dbe10b8c6110e62b046d886d2968f127c08c8ea4898f0b4c4428add136a400460242eb8d4a084a154cfed098d0986023804516de2d1c00d858904be098411b8f350a6a2df479b8c47137a006c169888515ba316c6028431009e126c1ba82eb09960d44154842698b7316c2b3909c98b742144ed4c47942a28ac5118a1d009e255c1ba851305d60aec4144b7d8f4a013c18284e51bfd) (ReplayFast.packedGroup 6 0x135c6a741179b1e027408b81009b6b374c49a4191809e171c0c842c1858227bc49b83d913990cde5888ef2860316f42ad8db50602013a0b3c167126e0cdc4ef4d539aa62892815c48313ad40a642f86aca04b0944106501f8b2a288280dc217116940464ef843d13f90ece1d9862b0775402e513842f145140063808ab8962f1c1c58b4feb932e06ac4bf4fdf87d226c27eec3d713513f6e2998ee49f6b0e2c72c473d9a862a0439e4faf8d161a447c6c9bd016a26ba7b5c54308113da600880131c4a22f27a9c46b0d893d2e1b484370bf13d1e32b83df0dfe3934727c04f0942393a238c69906e22964238822b0d893c9e4c7897f1872377278fc71900a13bde2c08695156a13a4195c32b0ee93abe13686eb06b61bb274ec0dd0286040213ac04d04e9390e230841e8e7b0fbc0ed81491c850d065a285ab068213f22f1c68d0bc504ae4308a5d07de05240ed8869105e145c27c8621038606fc08784d709fa1cdc1eb808f01261e24393873d025539fe34d86e89ce318e434e4e1788d6385a72ec419165d16be29b85ae9caf020409c80b695e30de45784e518c7a11ac1da4e1d83e219da702c0ff08f50c96192832b099d31462348c509baf278c2238a2a9b67006c17648178cb63eac09e8817054e012c8584d799736012c65c813f8992134407c813e958f18d45634adf95be19a26b5c8fd016a246267dc4850902263c05a898099e71a7c7384caf865a2cd264fc4e31f8d327609280bc98bf14c46894c4d9c0a2d42622ccaf145530ee4f389f1086e2792618c8870f5a33ea5ffcdb3016a129a5f8c213041a047c64a4b85846e08345d144a7970a129c4e94ba3993e26425cbc87113c92e2621e8f70970b129c6264b75937610f44d545898b122dd2283c6590a0d2d8671d89908ccf1a642358666966f1a945c24b139306120c4c04b05987626420a0c6870d1227e205dc0bf0176103407c814095d306043624ae787d624ea22aca170a26263c0a48f8503a6069448c88d70d5617e443c87ad08aa29d64c78a171f0a245e0a48e2491e708dc10548138c5a138c31c8671100b1c644de46dd8c5a2aaa359c58714710b0e15a8639077601cc0dc42bf857e0b0c524469d8e2e2c2a1f8ca07140627d41f88bf114191a0663489ff141610cc4f043718d320604360430986e20c222fec125095512be31d803314b23112255c4ab016a12ba02ac0b500a9129e1c5838913c901d60f181a900ea06d2252c6c10652134a24ec34f06b6134220cc5351d350eb664e8b5b20a10dbe4cc8df912cd0a4e4d18e3b12e10a4636e86df025109a631e8e071746082607d8a58820f1c3c6f941058d2e0eb206cc107020a070205ac2090d3a02d432b88f3093a1bfc374881302e612942fe80d884131a7405a88f3093a1bfc4098173094a3c7c253804e81b323cc05a89170d3a127437f881302e63c7c2638805094a432429386371fda08ba05ac0b51dee082434e88f3093a02d472880d910260dbc7f580b4841302d434e8e5d0d3a02d470e8813041218bc479849d03f62e245b042098d3a204c47981fb1c9a304206cc65d17fd02d6479849d01b202d414984a5041228842df902b0dde09a40978b3704d909a614980b501b2082420c8a208413036405a829310261294479849d0d3a08245d3836e841303644c5881301b2277c4f78389016a0a4c2528f49143617741048a270ace1a04509859309aa23cc24e8269134606ac3c98e59107a21e421882910d662b9a134c81301b2277c4f78389016a0a4c2528f49143617741048a270ace1a0450988f3093a1a744dc82530dda18bc1344209894a23cc24e82091ad502d606c80b5009e0a4c53a881306de036405a804f11e61a7432e83df13710a4e06c88f30e0e26e206cc81319960a4c479849d1c3a2ba4252812f1cae2e5c58288f30d3a127472b84e11c3a2ba425289e910260a4c06c8b1313d92c1614988f3093a387457484a5025e395c5828b978b7e2cdc3774b059cae387457484a501b20a4c5cb83cd11e61a7424e84e1102627742b38b04972f204c1e689d88d670d3c1aa804b11e6127434e8f470d66133a574ce1d102602d4479849d172e30c44e9804f135a2ba41f18fdd10462702618cb97016a38744098d79079a23cc24e8813009e2ba47ee83d7104626fa5cbc0b511e61a7432e8b97009e0f7c4d64b978d3a204c47980b50cba0f345cb4c1187be013a5cbc04f07be26aa20cc4190c5e23cc24e869d172d0a4e05a8e1d05252f062b6856f0e8d0a4634088f3093a1a7414842938d3a23cc24e8a751026013c14981fa974f197c13186ec965b27b45a18948948315c4596429384a61bb452086ee81b30a4c06c8f26972f3fb42128e9d085129d613380d709da412a520c62f06aa3fb421240d991e6127406c8c5f14ea35aa104c8f3093a1a7461886ed08b629041aa84251e8e18ac1048ba681b32e5c479845b1482127434e84a5178203645d38dd7084e2a346084b9791e6127434e8c310dda116c73f811f1ed618ac5468b96978323cc24e84a50d3a30c47bd86ec852723cc37c8707137509a626a88f3093a1a741068ec708b225c421281a505de1e4c41e8c96816b1a74479849d1ca209a478f881305260dbc40988f3093a02d45e081fb1fc633ca5e0cbc113b902d64098ccb1ca223cc24e869d1e3e02d440982930bee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196c0f68b05142219448018a25136e2af4822500383da18e45fc89b687e70fcc4434f758d46300a721c437209536ee4db81ef18de26dc0f787191cba281c4f683c913b936be44286d49b57289467dca8920892f161a98c8a903b196431b881c96d707bc7194b059c662a560f789b69513289432789890c9628441f78a211a0638ca47dc12714d520d65018dbb141912b650f88fb1449107e2dd850486472f144bc4309930633ec4bf42739f8e115c801422f95822c12082ce7b020a05cc1918105045e0c2425681ed065605cc32c80b5083e1a5c31a81c9106a2a2413990790e1a36ac54a483585a2241428544ad96e202d461c8105083e36ba184c10502e602d420f86350d7a20d40f68e42845f2dc408280b5083e1a5c1178a5900663094841422f820a05cc293865906da02d4082830902e62dac2938659083e1a5c31a9065095a08bc0698a6b1032390e61c8dae895b0cac082817316d602d4256909f1c692dae0b983238a4e19645294309820a05cc32c80b5083e1a5c191908316d6390c61283089c8704142938172864704140b986590646149c18448fb93a223ec50b41059c863dd408280e69c871a5c23091168283050405a8f371f26390c2109114a22f0e6c31a83b11036035415b8a591d86420a88ac9b50d0e26f2889cd87098d05060a090fd994643f450e4141828218dc76b86b5136a3b5c0a086370d6a1a344d75111842e082a35ac6f517de094c35a510f95d63afa886c2630dd617541fa82150456036a0a0c141143e1a34500510b8c6a1c2c238510792be069488351098966002427590ff07ba264a883c94314de26d22bacf790aea3222768c6c51da21b025b1c23b16c544161778560a20724944af81df128544063258028a1ff278c4ec864b1fd143f634689fea1ef43dc5024f4b8d063d2a83ac983129a281483a8a06a0af172482b506d925a27dc4ea89c312ce2604836894aa1ef43dc4ed5031926640c449850fb93ba251c4ed89d914de25f25e2cbc512bd43e62418c4e9d7f1a6475f50f787c224ca87ac93107c2280a879c99507c2248a571c65d15c53b0617b8ec0a1e326f432689ac85c30cac31a82e10ce943be49183eb133543b655f8964a05740ac4ea50eb93860e2c4df50dd93d23aac4f54f458c46187c1c889c3129624b44c08abf13ed3b664f9839114013b4e76c89e29aaf08ec4364bfb809601242ed48939126355c5fd8ed29b4f25444a28f451291355e6d38bd71aad2efe3758127177d412612e829c9daf3b5c4cf869113f13e8632c896b034a359a74cc23b1f411c264f4848d13ed0cae2c385310e1218d4274832b0c5a19c2195c32b1569389e34f86570e02389a736ce99006203e47364f5b8a664372723c19d04b60a7a0a9c15317e5358e3418add100e1abc20582170182082a12bc32f005a41220e3cd890dd5054e49e81e31992331c0e883ef038e1c4c38d870712ae254c12b8959005225044a4873f042e089c6b186270c5e19844a7859702a6252c246842f087a0cdc4a3415382a625226b1c3ef127a33240e88cc703c6071c38d825703911cfe0e4862d0419071e48e813d127a0fbc0e38257053e0a6c0c983ef04ae299439f8e4712b11cfe10b83ef04ae254c0148941045240e44ab894f188619fc28785971eb6254212bc259049a25640148940838f24740e38b110e7d071e09e885d1ac6013c12b81c690bb067442e444d8cbe383c1ef844c8db711ac36d47c1840e1f0420750e983b2439e0a48486999f1c4c3634ae792ca333c24280b512e9204e4098ae6a1cb1964871c527155537ee6fd840aa1af049c25544779c5a11dc3614bd789422f5a863c6931049423634986f520fb422437585d51b130d6c2554c0b891a1b5a3c2c78510650a8614d82a11647062c02f4ae78d2a16045528e2d01fe00ca409c695151a2f4a3e0c80d0f81136e1688eeb16450ebe1e88a0c830f423477289d1134e069c29d8639073e34044ac83af0aca302c2bd8801145608746fc88790f42061c1da8b11141a1c8483e8ae6830f01cc040818703650ebe31c84e9056e0ebc5158695217611846c443af873e0ebc49d907d13790ebe4d3821d191a18e44ac908d034e077c0d88dbf0f4210c443c83b50d5a18e427484db10260ebc85d508d934e0e6c66a86310c5e069c31b908d1456087485d8565218e21e43d081b12193074433b50c78d5a28aa85dc4e90ac237641aa855ca11b18c42c084e90ac237641aa8a7e9e2b18dc215908d137911561b484549de703c47bc4acb8c120ddc6ec855e875f0ebc1d583f90aca42ec35084b3063610c41cf891911660adc77985d301be2b2c052849f0ae63c5451250bb89660c6c1cf89191166287c2b780a501be0cda26dc4312176020449d84db141942ee1d583af1de542e631a870b19d1414e1e48a0d121e414a859c535095d42c60f78c6e9a8335043554275809609d2653c659194d429e43c8b030cd1429631890a38aba0d542b050918aba158c1918306a11b340433b8281051a3222845c6a304be0852842c08101fe0ed283ec9e31f5607bc5068e5d102141de1da80811de541ce15b8032a0d307bc563427380960134139505b8c6a1c2c68050558b2e37721cec39d1515412e2418e6aa093083c0798032979b06945e64b3788ae2cda81fcf3720fd40ee21b8d4118ad374e38d90909a9f) (q (ReplayFast.packedGroup 6 0x6940e990e6845f15ec4db857b0b0202ec4008565049e08c4117826b0d4608dc7798b8484d715942c0824f1f0a3a4c60189bc845f3e14117901c84630ad431b84191cba2bdc0f88abb0e4108be4de89bb209e2e8c7c28e931fd21ab45638f1b10e6165c117414393d2144c4a440bb8d3618dc32b824f017623ba08bd059009d037634d857e81771a6c32b86370c6636a42c0863704da3d3c32b824f1002159405d84dd074e0eac33b81ed135a3cf40a190cb0462045c0e7826b1d3902ee31b826d1e9e393c4418da91002037404081ed017503761368e4f09be03727a7c701155d050e2e585c9182a013c79f89b1209e440c0a14f3f81a23de206ecda90d36195c31b824f1002160c2c08565200219c488189ad1e7a03742e585c90dbe013c0e78eb3209e26c40a1c1431cdb0f5448f4143a05221e43d08bbd1321037634d8563060e012c1a981431dce08c406e8e6d086204040398f3f086e25a471d899a9e7f259c71d89989e7b282c1ea89389cdb26ec4af8dbf1565393e0218535056a0eee00d87a484db36a434d86570c6e093c40085830af6393c3808e6d0a6a397415a81f101020eec01680f3217a09b41718e8b05aa0d642b14e6d9c9e1c044d68da91c9e1c044d483d11361393e6d4869b0cae093c40085810af6159457b888314ae393c84486eb0b2217246c485fd023632cc05b905f1cda279c4f28f4b138139b64418e6d138a3bd61ea89269cdb0f441ec892f016f020405b4cb39966282a727c6570d36393c726825d009e172437483530ac5393e32b8af7164a36a632b86ff069a36a46ebc69b151e09ac7274da999fe0d3434d8f470dfe195c12788010b0615ec7578d1b1cda1b9c183856299ff1a6c32b86ff069a099c1328e4e964b2c944d8434d8dfe1a6c32b90890dd6172c5eb426d87060d341368ef4980726cc2cb86d3110a2b744dd89af1d0626aa5c8c94d0906252a5b9cf851456269450a8957127240344c681ab202a43a25afcf1b13b12b1e6d88f70945f3cfc3408b5e90d7205c84e43239bae2832127c86b049e28bc191486b849e0c8c31f839b03fa21ac05a80d31f8636a4191863f0736200456380b5049e0c8c31f839b03fa21ac7e1857b01a63e9c17583ed1f8121ae350886a8e3f077c4aa4323816a16042bd81fd0d7615942c081fd01a60c8c38f90f30aca02d40fe80d306462ea4004864d125602d40698581001215940fe83230e3e0f8466c4b6f96e62ea45c8897716de00225d4c9a713c624ec4ac897503be01ec71d4b918c9e00247f482eb12ba388443c87a117992dce5158fbd0c9e26325b7c64f16991c7e4cd896914163e1c49789d71bf2087443c87a11ba90c8e191824f0b0215ec06981fd0e3e2a2605a8a890c6e2c2655086bd0e412a2605a87b59f1e3f0238fc0d31f351aee5158fbd0c9a27c2191c0d303fa2ea405a80d307de0022127c0b50af6034c0fe8801049e0c8c1f780091f2a43fa191c851073618fc1918b72849f02d42bd80d303fa093c5448a25134200944b7424f816a15ec0fe8801049e1c7c31f832387362b1a127c0b50b0215ec06981fd083a1a842b287b50c7e0e6c42883b116de2c04271847f1612093c79a83232046221c44287ad15ba2acc35d900d1ff91aee35d9046956743bc4c947b5816a15ec0fe871f82e63d3a35dc64b0b2e0e6c58086bb110a222456e884f1bf22e4403089608d770e6c36882cd06460c22211c995079a265a20ecab3191a2692168c3cd1fd1034e2bd808503fa034c16842eb923e00a449142d1816a4102069cfed073618fc27283b0810b021431b86a11002160c2e980d30eb205cc32c85270c66108c1b682d0810b3fb4042862f073605cc17584270ab21aea175c6a1093e126c20e82d18f6a013a042c6371fda1a84400842d0852156423f83231c6a05cc7d98759100203d40398fed206607f405a85830b0215ec2b280851602327c0d082d109a633fc38c824f05d6257a191c63718050bae71b8f3520462e8c191888716c21eb47fe424f830e25d20fec24f03fa131a127c24f1002035405a857b1e7a127c24d804f05d6422c10b871f144a28a44ba898f2006192238fc24f100203542c182eb1d8e02d47c7858108fe1c7c4dd50038a3a256279ec1fd14653cee7bc8eff19151c7e3508565042a084c11b8217120507f640080d50d420e6c1098f2103f9093e40080d50d4202d4847824f1466200406a90bd01fe1a8405a85810af6423c12785831d8e1c7c07b84cc9c0709345c94dbb896612048258f3c993b299414f4c718b1a0adc2398330902f205c4ee8dbb13960f2c4f64817902e26da582d02d13951da616283910ca613542f18768952b133426984a10341205e6dd89cb13da205c7d58a94958f020423183b4902f138c40b42a783de0a9a40bc6391b76272c40b8a23136e07bc563862f13da0ec42358a9587a2281a40bcdbb1106400c40b8073152a31c240bcf3b16090a9e09e82a7193a205a582c6391c06400c4c48b051422194c4b78a25136e338c31783b1086218b43538e8f12a6074c6dd8883034a272c822906506c60a9c80d88169c0736ec4e58e030cd641943bb89b6a0cb281c816c3d113d9380e7018f3b9c5e26da701c6a71d1e36ec5828a11205a400c31c89b703de1c6433b8f3d0c5e3cec70184e89d1f288c3418e8f209702d44fd500393da) (ReplayFast.packedGroup 6 0x2e464c883bb174626445c88ab2974726445c889230e322bdc4c983d9132d2e460f78b471cba266c44182a70eed2bde20c8af6971343646718883054d2dbe385846b0c7218bc31683b10d8a32bc7164b47968e39bc4ca4b4783de39747fb44f38ca6188427981c2853f04f40f4829e96432f5c32e8b2118212ca65b78ed687db269420e80b510bd039e32f8b2881a71a2c3668f93198638dc33e839b0c7a1184073899b19a6034c3648f071ca1039e6618e370d161b347c9867d08c218f4259866507da2d1c0738923060602042c28f4d0e461b025bac537132e308c24689a691271a4c32f889296e7179c2f4851b06d52dbe05a8f9296c706a47524b298df2375c5478bd70dd92c4e09a84ce95e73944563c081066d2aee316845294db1bd43498af2875b32341d643998d9a0e62518c0b522191a3e3478d948fff18843ff4a2f8656423249ac6cd207d0d063258340924b0fbc62d48bf9ede408a243c64f090d226e3438e988de70484379488d8c964152413c64f16c506ae0d58d568e7b145c39e47cd8ca629b2367c64d1b15041e23581068cd719346ee426988d609a2022c0b5008917e65ba89ae8aff200485244b5875e4292236ca431cfa19a222ac88117310ebe2c0809713e2289c1d7844d87b624e21d7c581012e289c67b8581012e289c1d78800869f1a6c383834e875f27c47c483d705ea273a1a7ca8f08990bd6040846d051b0ad41d9426b891a39aa117c9c10ca2271a05dc4371375025e04b805b1c9e08bc2c089bb0af6160c400824f0176025c02d826b051a08bc2c081871d26159479a8ff505ea123419dc9670052266217ad04f1e6a0a8c4428add20510a8e368904d1f750a3623680ed051a132c0d08349069e322a146c6a3051a03c4068820d09623bfc5e2428d9ef23cec1a98f0e81db03dc07690bc84d708bc2bd85810176025c32d805b030e1594390810915ee0a8c52b89b7135a36c44d48c67136108be2c180bb012e016c27883bb045e3d9a02dc0970b0202ec2c1857b00b63e944dd822f83d60934763873e80b7061c04b8581049e02ec74985830af6159402d896f12ce25ac6de893d12c610f4741864b1ee2144c43d8873046e213c56085e70da2257c0c9848303d63994743405b830e025c32d80bb0af608bc021826b051a016c6818b26851b18dc17a90f480b718dc12785810af615943258029051a2ca40f5805b0a26250a02dc0430036016a146c38707163dd44cc405b8b2e14d40218e93165207ac49289af00f610f474185f910f20d7c3f9805b05d909ae04b822f0086196c05d85830af643fc35189ab03d610546c78b2a845f061c04b824f017620042c1857b0aca295c11789dd13b243fc4ea89bf0b2e3d2c4d589d703d61c6409d8ec7054108be2bd8a57030e025c2c0824f01763a4c31b856521a608bc135843d1d0621e443d88731786213c560833b0c960e9c2cb828d1bba25221d3c81712690a362cb828c8677271c1e589e8851b06ec6ce85e7032a0a3417acd1d13650a36325833b00523dc43688113048a1f340208015206909ae68e89ae845f025c8698637045d08c635188ee845f0f9468e89a8830f025c05d8975030e274431b89f3045e2abc4de422f900a0eba0c3c535045e397478a8186845f010c16f40978b02093c05d8e930af615947c2822f051a09ac11883bb05ea15942bd824f0b0202ec7498f85045e0a341358231145e14d431b87191f5631bc33881d1083221ac25a8097130225f422a8984812f069404b83a713a627a422ac43d0b2e3dc204bc94b012e27da1d3cd5d110e22143d68add1d064302135c28d045e02ec2c0824f1002160c2bd856504d60e9c7c28e930462115417aca1712ea28044ac898f13c610f40d281d30d560bd453644559d2608c41d3813b0e323e1425a802908aa27644e3899d1d8e0a840f783e5126112d64b38dbd1712258a22ace9304620e9c22a859710d5115638c8f851d263dc4218826c84633e14118426b851a02ec7c28581049e3a4c2bd826b046328ac4b98a15131a255c80a823084d702ec2c0857b14ae0a347c2824f1d261594004826b08aa1b54443888511121eb456e884f096a25a45018983129a069468844b598ae27ec4fb8a31138511561278cbe84d709ac515428d851a12d411b822f0176093c2c0857b0aca11547698f851d262dcc26f8ba885473cf44f8428d8af60a3452b8883096a08dc11780bb1f0a20042c185810aca205c09b81ef0afe19ac3678e870536064c10b80fb05463e9c61b888d1f791b3e38c8009186e44244cd466b83de3b1c150866b0416174c678457f845e0a3425a8fab1f350a3625a8237045e02ec7c2853508aa3b4c1468fab00123f2a146c535096a08dc11780bb1f0a15ec14684551da63cac38c80510856137e17583cf166111562c18454851b14d431b85810af615945938671051a1c640048c8916de266a25ac22f096a0eee29a8419056a43841dd44b5845e02ec7c28581049e3a4c40080df0b0615ec2b28a57074e12d47d39063104e21ec439884f1582408c58981130d9e2e4411d8d5310ce226c45f8d99133512d62c1822f046e11567638c88874f1c64236826d827612d2135ce93144a25d44ac89d1188a1154506422f817626f405d857b049e08bc52b89b71f0a26cc4d78597128625e44d48149135a37741628bec8463))) (q (ReplayFast.packedGroup 6 0x50425689f5138a0e2c0218aa10f3f41d450144ad895a14d41e489c0895b041431a84ad138634ac63744ad99ae0b7c548814109062d9c7b786d1110e2f0c1e48143828642b216fc97505be12b44e8853520b61e7a256c2df095a21e45e18a1f144a34d4647852716ea1e7a647ca25095a21e45e18c8f143d34d632c8c8e96eb294c16fc4ad10f22f0c50f8a251456159c4f98b7505be21dc50b8b5f0a4e0b5c55542df85be25d469a89d096eb0b7c4ba8b7513a218e44de87191b592dd616f89f3095a21e45e18a1f144a21dc50b8b75137939f64ba8d35937a1c647f74b9987ca24ea16fca1f144a28ac2b384ad10f6213c54882df13a22e6428f895885bf28ac50f8a250ace050439082df0cb642a45af42df8e4226f487082de8e43106457b8e2321c21c825ccca2517322832647c9f310ee285a3cfce870f3d12b673e89e3095a18e40a08975137a13c438c8d0116ce327c50b8ed91f1512b673e89e3095a388c64744ad944a39f43cf8a2b143e159c74e8d35141a38cc25689f29d3b39f43cf89e315ee14d420c8b050e411e7e4f18a0d13e61e7c4de870d15ed3a6634c88ee9cfb39f45158e87937a414c4f94e7d943e28942b386a7073e0504355843d1402131c7e24e6f8e322072732cf0b0391388e00d8a2c98ab159c62a4c8183da2b5a582c1ef15ad2a462c88a910cb22c142814a919cca12947168265152239bc5078e2312620f546404e239cca12947168b051c4539be73284a51c5a2c147378e239c4607bc31b8e309cdf39942c98933094a3994716826515220f544f54e65894a28941328e3697231c340f846678d4a2d3a252cb91200d0b8631a870b0cea11ac34c86671ea60b841d984a51d85393e4fd859513f138de1d38a0707aa27b2711ce37136d2c162938b04817702ec4d74b05960a388c71bd0cd136538b67f38a169c4714d45828e23200e38b450b8265152238dc71783eb126138de1ee89d89c5b388c2c98fe704ca2a4471683dd13b538b67f382651522164c7118e2f07d624ca711c9c70b262722582c535200e28941328b05140d385e80a8a149bbb18d47ea4ddb8ace236a6ebc64f0011371600483ac87fb088c1fe4d8f84b2197c7114d8b890212147c64ae98c762ba26a9c6890b3a124480c4cff858a26a2607c4371d9d2fae31d8c2c822f2f5c08b4a8195021f3237fc9b3136a2fac2a940ab8156132a1a6c3ad04ff3e1485a4265869a09fc31b86ff04ca33a432b867503de42ac29a80b51aca26a44d7894312f2257c0d28768869b18dc37f8265069a195c33a81ef13690d3631b86ff04ca33a432b867503de42ac29a8b67163e33fc1a6869b012e3abc7bb8d8a84ff18dc37f82650cae19d40f789ac84cb1bfc32b8b1f0c6e42ac29a8265181e3d3c34f8d8f218e19d42868b67016a354c13f8c8113d5354e72f8d53143a273c4f88957142a263449c84d5157d354e72f83ad028209fc4f289eb13da27a44a48965215a159c10e882b1bae354c1ffc83b07fe325a13fc27f1b330e9c1ec89ca84ff397c6cc814104fe27241ec893284ff164c6ed4265981e1bfc32b86370cea09fc5eb8dc504ca3774145820c9bbb303c13f8bd71b8a389c0c682650dfe195c1ef80b5053a089c06d8214881b020c206427f9b1e1bfc32b86370cea2d9c58f86e9211238f413f849c9b8b18dc6078f4f0cae0f7c6c790c70dfe19d485585350a1a2d9c58f8bd709423e0482f825b0dd616446d48e5f075a05040e88657016a377426a8d67043a376c8568dc51055376e26a8f451bb625145378d3e9bbb272449983d91d95375e79484d50ace1ac443c8bc30f263d148564da993d236664e38d9587b224c26c7c69b1e8d303e31b90ab0a6a3fe22cdc59b181d362e5eb90969af3085c10e820d075935be0c78ffa9acf256c4b0891f21da24f25cec69f173a1ba41328bd6894b02bc2524d57a042247c0ec895a988319440a48c4109fd354e7f58a6f12fd33ee3668cfa9a231b344af90f100512206440866a9a1f1c540284c4d8b423132681c53706fe006c6bc4cf1962237ca639c44318e51e3e1bb878e95df194c0d28aef181932be381869f18322f5c3744cad894632b23c7c7050f1d31fe3058c7f0bb5323638d85bb1ade3232656c25d1df132362dd804f033a182a633cbd70ddd2d7e32c81730cae359c50b8a1516be401c3848e6a98b704d48244b459e3240245eb45ab968a16ac6564c458e1e385a61bc69515c107360e681c897db075c0d2811091bf0fbc46f4b219d921ba258bc707162e2c82559c1eb1e3d0eb61d6852715652d1e1a990d695672acc4ca8b4717da248a559cab31321300e31c8b1c96d71c2c1704ab398060eb432c852718222dac00d8ab30a4e0ad417482ed059e2e8a608c63915b52ace5b58ab298070eb429386591ce22aaa5b5c3ad16d626425e5c6f516cd2f1631c8aa09723164471a4b758e322d9a57cc49515f1137e28987cd0c422f2a1d6c99116ea0eb42ee8bc50a6a2e444ca8637180642ac68e89a71f0a137a601cb91132a2dd4862892296eb2f1429a8b4793223eac5a3899a875b2f145c881731332265431b89a106562dd44d2843d1806010c76a90d9075a269a601c923172226545f6c3cf132d2f164c9899717220f2c4ca4b919722264427881eb133639745a38ab2975314d457d4b1f8c6e2c7a5d1cd0f15f5) (q (ReplayFast.packedGroup 6 0x35a403d88d90c6e149c58f8e15187200a23c6c8dd15ba10f46b58df907de199401b8035003e1ef458a8685043a069c0f0801d03663c3461080770742033440487730f1a244a3e9c7131abd1dd685386aa80ab02d40c380548e771cec57d471d8e3a12ac212473b8a52015237fcaeb0d8b1a8c3608a790d891af631d8ebe8aef3c2c68c4421901e1b42135ce93098e1072108c421046208440a082df0c6e061c1358173098e0eb437f86bb19f618643268cd912ca252449589eb043a077c03d8b7684d71084118821104d618dc16f8f2b094b1c64550426b884208c41088bc708420b7c13587190d0208c41088187028232fc84d888515ba43dc399886a84d710841188211030e129416f85350c6e2ae45e3857712c6259c742896512b610f4135457790d615dc4be8921079e25fa2bbc4a70282069487d9031079e25244f48a6f13d508c616f85350c6e061c1188173098e1af41d686ff0c9a30e466c892b15721c641f08f2c84630b7c29a86370aee1af41188ab90e323caa118c2df0c6e196461c86ff04620eb237fcd71154115de29a8637030e025c191862d0d4643841d685770bc3397c83045778a6a18dc55c8f351ae10b7e16f8f7e897b2d6c74144898e6627aa219c37905660bb21a6cc7d13a50b7e16f8421042218dc32c8433098e08c216fc4210422010c29a8637012e05cc1a684e90d460b7a215cec3041910860598f2b0166108431b8535085612f434c85e1030e205c25282d70aee26ac502848912d117862c090ba8aef010c61c8817085602cc65f8421030e366c4438bc313560f244b28b750285108625e80b30e1a1cec114842114b203e415081ef1e5512f605985350c6e0eb4219870d157212b661c800888670eb46888186816714d4385890f016510ae0c38b7117a10c8e27482df85660d520c3c4bd086614d431b82df030e1f4c77b4187886614d431b84bd05be061c27482b30856137c4ac8a2b064625d4256893b03be36fc1d684c70d460d52256c2df09be14d431b84e9056612b44de83550c5a43820c3c42b086612f416f84df13c618dc50681870b022c246ba44df8a6a1c842c08afa897b25d431b8433137a14dc38b8d00886710ac4088a0c885709fc512871512ea18dc2988d0084ff201413f440d887a36fa13fc5dd05be10ac21984bd12ea18dc6748d1d0cb619c464f8b67030e39f4206835509c609fa206c031056e11a420642d58d463dd41aa90a505a912f673e89d1086627cc44184df127626f44e882a70979137e1ec89f2897b338c2f044339cfa27444f18b990c6e39f44418ce9137a07bc1538674885718dc38588128733196458f427f8c7218c431686a3076219d41d6843103a209fc6df81091f010d562ae856106aa0c1a16acb7d027d02ce059837905aa18dc338862d0eea18dc550839915ee05ca1ccc6370ce20144132842b027226dc09c86370ce218b416a80b306ea0e642c884a50ab637642744399935e26ec13281390c6e19c432d862d154201440e88af7135a123433588870f5a2f0c2fc894312f226cc1cc84df042e2e1220bc43d091a10ba1b9c8810bd50b5631b843300a207b41328aa10ce20b54215432d9b0e05ca16ac2651f0a04e404b821112be442c01483ac827f3c3c10640b38166006c2bb813f0c6e012c0cf40b396ce04e4059826505aa025c10842d580a218d40c084c909a6105c19640b385aa02cc2648ddf09a102ce16a80510aee006c05984d31db62d9c1b98a530c5a1dd21b9c13904ca10c440b89bb06e60d4c24e8d1b0c5a156c37f43739f0a26ec218847f00a212f4338862d08560dcc33f888515ba414435786ff042e307445a804e897b18a431c834d02e6381425e847a8aef18dc196ccb9033d0b56028813904ca0acc176801b1db602cc40b84d3086211bc1908b67069a26ec6ff86fe833f2a845cd41398a6e1c541bf87df02720cb40cf4139951214dc38a805106fe0b542bb84c9016604cc09c8cb9009e2cfc44842d585aa14dc38a8a8906fe0cac1328637163a05cc23d8139033e13442bd8bdf1df6176e24e85da8fbf18dc730871506fe14dc0288a890fbe02cc2688b1d19490b5638a8639161618bc29b8c03151201441bf82d50b5e02c47744bdf809a012425842d585aa01341ac8efa95131c5429b84338c6e42fa108c2df04220e7c2198a89042210cc16f8bf1073e14d431b86bd1f5605cc63489f519822f7a5f8c2df04220e7c21989af17a3131c5afcd1107592a2616b8bd113fe193c2638fbc842314d45448b5f1f5626ac40b85351f56010c4bc82df0a6a0504327895f00520eb47728afb070e18c4108910717e238d44d94b5f8e42275a544c2df102e2a4402184b30e4212b44be89e113aa276c2b38e4288670b7c16b863707162d7c259848308662a245848bdf17a2287450a81a51a192f7e40b804302823dbc5ef8567079227aa5afc39f07160b7c40b8a91008605046478cd70ace10f4399887315821b3c6958f6f1a6a2d7c4b28f2709aa06943c84d358086205c87086fe9a5718dc35e89ac99af14d45058fab1375323e29a8a051f5626d2544ca91008625cc4ad8e851c8512b63328173098e2a22244c105095a1c344d784ad0e1a122402189a8891312b438689b105be2dd42418489110e2f0c2a989b296eb0b7c1cf81050c6a196461c80291d320eb2256c1050c6a) (ReplayFast.packedGroup 6 0xb3c02b80590a3a157c2d88781109a17b22d8cda303a2076c4728e6511d9157e3178b4a89cb0f345a588f4873323e42728911073224042ab83c911e9155e5e2812d0be22da2272c4e511f22da459f83db07a6236417a890089cf18dc31f891109cb23d41e688f887430e843344401825a170c26f41f383e636320f3c1e711d90db62bd85b10abe13920f3c8e10802079c1b6890d0af616c4272ce8114790db647081e70d0a2454200805700b21c7c48886370cb234142b2850306da16442e185c70aae061c02785e910962b7402a8c6111d2085c81241e789ce139434289150802157c486871f122219640f3878d0e75079e05a86a103ce15843b0839b04620ae23b0cc3317ba2394474864f00511cee47e873b0aba15842e28dd88e77243434d86a3030e23a40148a9d1b7e193c3d0843d11ca21e440288f48e3f078438f455f8b62157461f855f0c5a0c7c7458d7e8e3f14741d08b428d0b100431d8ef711da1c3438886fb1222243448c851d11c207841d08c1e888f0c842b044018a52149c478891107ae23e21d0c8690e6e368a18dc8c90cd6231a102cdfd0331079e86f89a7030e28a44ac8205144a14740f34205849e08142d88c3e840b256486f89a7030e28a450b851703cf25d40dbc06903c2218c33440ff849e1cea066c63f206e2cfa034cb15034e08740db800b177a17e422387bd15ba1a146fc86af063603a403483a10e5e37dc3b9876501fe0fbc0f188090a8a0804102810b00ca1e9c06640ff888e17e456e8685043a1abc6fc831b162a069c0db800b01d20e846fb806901fe01543de8a2903ce3df44c58809047610020f3c055043a2c545de81e70e3e24da0f3c0a1037603fc02a8a2915ba1a1410e86af1bf20c6c58a81a7036e002c07484470742299c3db85f91bee01a45de81e71f1e2b746fc80550f7a1a140d38809003a10062a28f0c87432c540d3821d036e2b7434286af01d237e45de80ff00aa1ef40b68d23040a042c03283a1087a375406687710f721d6c514823b08010e8658a821d177a1ca41d046e38e360a7a1d0cb15034e08740db86850f7a2b746fc816d040a019469186af01d22ef407f8055145208ec1d0807f0ec21edc200cf8f003a079a1d0c055162a087438f8bbc80d32c540d3821d036e2b7434286af01d237e45de8055088e1ef41d08069102205b469182050216100406687710ec61b8a408c069074203a418d800b0e5e1d94371c6e300fd1ed6323855c8f4f338403f477b8bf203fc0fc8daa8dc7078c38f45f98eb607e402a80ff0bba1ed207fcb1501fe17e46648a9c8bf32d9402a87a701ff1dec05a8055034e1d6c07f86270c522c5c2e48881143517263838e4d102103fe02a85f90eb628843bd870715ba1a1410e86a7034e07e45b286e314360d3c4c581d5126e03fc12d85ef17ae17245da85650d6210c41a340ff83a21c1c09e829b046603fc4898bd70999244e54790d113151b8e0e88707016a2b74353856711021ac458b8431202218c438f8937027a0d1c3718cbd076922d634d87070cba170c45a48118d361c1c45a83df1f6117e658a881115ba17e4342821d0d5e10c43bd8055162a2a7438181d11c92262c0ea8937027a0d1c7238bd68bf3244c56e8685043a1abc6fc831b0aca02d402a8447034e26e444e88c1135e0fbc40489290bf22ed44da45f98d0a15bc2fc49298b6616e44da8ce51365244e05a89af072226b2487c13b167d22067a489fd110227ba484c8d3115e292245acb210dd522466568c8c9103284c1c88ce490d7197c12c8fe30dde16fc85748118e522a722fcc7bd1aa215142fc477b816a2b74342821d0d5e015465d875b96ca1ca60f081528bf3190c10240bb8ca226ca02ac637162a1d6c02a87290ced01563bd85f915ba1a1410e86a70a4e061c02a86af04ca02ec4d8480f856e0d523bdcb150c6e17e40c3872917f11d6e2fc8657030d17e658a8a9d0eb61dec2fc87190c72074433a84f115ee220c15387de8ef71dec58a8a9d03a238cc88089b28ef71d6c58a87150a621dea3efcd57127e075448e475b8fbe1d6c4d885f90c722c5429881ff1a26260c407892e8eb71f7c2988add0d0a0874357843103f21d6c2fc86390d9a2c540d381b700e622044d789e5197e21ac0ff8d1310e2204449648818c720e6c1da486b935e07fc4c0481183aa30c464847df8fbe21ac4088a0290d71f7c4358f6f004921ae0fc8cfb043a07e456e875b0bf218e4636881113ee2adc50748118c9600923efc5f90d4e1b3439090e48bf317e410e8173162a2ef43c6c1d11c6517e656e86a70f1a17e45c6478d95ba1f7c58a87291cde111c58a8add043a069c3c689d513ee26bc3ef8811125a0bc44a548118e32192c31b88a513aa1a146748fab130214c42538b8313f51f7e353868117191e3658a81f90f1a26ac3ef853103fe25f441389d71f5624a4407c1d515391f7e36690fe8f1b2b7410e8ce0888f23b422388f50f1a244458a880f0fbe2a72407c78d1222111c47a8add121a20144728b15153a074c46e48058c7208740fc84f112021d6c63688fd156e24223efc1d10c7200e401b80350046007c0108717194e35643ef89190c96009438b84f111ca2e240ea88d88fbf38bc46c81df11b91e3658a8a9d03c22372223cadd171a0e7c58a8447087a240447e8d6b016a1e3448881730cb2)))) (q (q (ReplayFast.packedGroup 6 0x115c02243ed888e0d52190c6a31bfe0c841aa432da04e268a18dc56306a6424216ec32d07d909fe3828e46829705140a5894e82ab0c5c1b54015929214744f64013965a0f3433489470a3a2772008c13d1bdd003e00a88c7001e232c13f8dec801f13fc4308a5d10d21cdc4318add063609fc46984e711aa230416e83ef00222334009800f11722da429488c71d3619ec2b288c90d0605541ed88bb04e21ab40c988b71ed2085c2bb44ff917213fc286831b04fe234c16e851d11a22bec4638b3f0b120c6c46082dd1622420227fc27f0cd2234a18dc31b1185005613f801511a513ee38882af166a2bac36344e784fe234c27388cb07a6231a273c8c105ba004446688250e2611ac3188b4b09ce1b1c2c3858d04da2962273c2dd11822094318863d045a0cda18dc27f11a60f5c46342dd918a09fc74688d284ff0044466827f118614bc463865911820b746088fab118a0f3c45b42dd918e232c46082dd0792231216ec8c711960044466827f118614bc32c8b050a0d09fe4638011119a196413f83d107b2232c45b8777118109fe46383cb1189004600888c6802b22e40f088ba8023005400888d705ba18dc45c85130a32234476a88c2802b157c16e401185ba157c32884e711920e440088015091a0f1c3fc88870ff620bc13f88cb09fe234419588d5002620843fb880715ba223c2f4427f802a139c46483910ca2004424683c70ff2221c18d80150026139c46483910ca2004424683c70ff620bc41088cf04fe13ac2c8859711a2139638a8097159642da16ec4e711920e4413f865109d6004c0078011111e005427288d30afa23542d883c70fee1fec56e88070fc220bc27d84fd09aa164431b88cf012e13a415685c711ae165c46885e911961c54304835f06fe0b7446145e9803e1a0c21b8c570d5e102420581710626038c6fb45c78d06099434d88cb0ab610dc78045b1891a12040c38265119515f627288d309ce23241c8827f0ca2004400a832b0c6a23442e3857d119e16c45ed45c78656234427388c90722194400880150e161bd446b8cbf07e70fcc446457d84fe15f22d8c8310ffa19c41e38657091a235a2bec63b1ded139674688c507ae230c13f82b509ca3b92273c4e711a615f42c4c3d31195157e2af88d28afb139c46983d7118619ec1e688c48abf145c45c44e789d605cc1cd84e708ae15f445b8b010abd15f613f8fab1181157e1ec88c28a0f0f5445b44ff802600542cb8e4b09fd139e46584eb02e60f441ea88c3116e23040f78e5c84ff139c4698535118609fc1e888ca84ff139c4698535118614c4468850d0ca2004c008801504ca09fc2cb84fd10621ff41e588c5193e23241c8848d078d139e1eb88c30a66143445d88b90026003c0f0815b0e6e21a423644e58c5613ac3d284e90c5e18ac32884eb0026003c0088015117622e400d84e511a62c9c04b804303a2233c45e8f69034a1ebc587882f0a26208440b8c23030d1396009800f002a0f341e981e10a2e2314465815b05ea1df459f88011532234440188ce89bf14b432e8588874325f41e6897e87332b340b343738b4220a415281a2865b217c34889fe85873efc6c0416f95ce25a2096c6950afa1c4455a8aa5166a0c845e9401f803e237208bc65d006d016628785930891015e2c38b350db5014e234821a807318fc57940378d3e1c0c6578c190b7e045a01ac2290c5a189c5f782570d85008e3178627158e3ba2010c6870da9007e47080531222078401a8037004200e400f8023025a356428b83a080a7014c48a816f12021c2c096832d11fa00d401b80210072007c0118d590656243413289190b2e144c02b805906e623e20b7c2c302de23c2161c053122a0e6448c86f50586240457b88f5079223e21ccc2c3120200d401b80210072007c011812d1ab2014c48a832b121a144c366864b0b2e36744248ac1042201bc26f88fd0282120c83f42c380a602cc48a405391c20e644868035006e008401c801f004604b46ac851300ae016427288f100a621342f5859712320994480816f87a223e2029c4e511e2014c16188f480a70e644868637006a00dc0108039003e008c0968d590a261e0402988e50cb613940b781ed0cee23c447c84e707a22402273c05700b2099464f891911fa165c1b9416f806a00dc0108039003e008c0968d590732243428984e50f02014c47888d907d605bc48044e58732243429a8637006a00dc0108039003e008c0968d590a26015c02c84e50efe1e043bd884d11d217b42f585651522165c3518919016a0c8a272c0531b4623940e88fc8873318dc1cc88ec80a700d401b80210072007c011812d1ab2015c02981d31ddd0e6638b839921b2236447c83cf15ee23d21cccf9f11e223e438b83d907960f4446c88f517122402161c3cb11f1079e38b8ca6825b079c273812d11e20b0c48886590a4e0e644868a910a3e13948648da289cb015c02c878119510e66161891109ce219447642cf8b0e3c12161c12d11e214841d081e111c104b6096850712220b0c31784e511f10b0e54f812d91f20e6409688f505860f3448842c391ea23e4108826507922402096c399121a23e40f3805700b22da42b28e9f059e24445488bc5095204b458081d10c620e6c2f488fd109a212447087a115820b0c33589190dea1b7c6bc8914859f2da42b28399121a) (q (ReplayFast.packedGroup 6 0x187431081a51f4225944b48dbd0da2221c5e183d5123e0a9c38681ef00a2143482e42a78a5e00d40d2895e806b011432b8187006a1a240a08627135e1c344094035811600d41538ff2877b0f244d542a7806a26b404589b1052b0f4420c89a8838b1fe43d684d70d0a024c07cc1c5078d00d6022870d006a0a5425340358c4e1c34195803501f2204c54840358e1a14bc32b8187046e08ec01a83ac81f3195c022808b197e061c3208e69054e03e41e783e113cd0a9e38680450116196414a88551eaa14d4694429595d604e207cc70d011604e407c89e712560f740f78c6f138104e631686271da103e61cf870d008a022c316862701f211dc01890b30792112a07cc32b074e1c34297865914b2025c07c813903de40c209cc02d0541022e29784f30e4a04e40458883054e40140d283bd0a320a521ded09313810d361ec891e852b13cc392808b11060a9c09c8295212a24aa14ac52f02920f3c3c189c082b73a4c0ad818684c31dec4e083e51255056e52b83bc811f17841d6408b811e1c64858808f0116195c32c86270036084438c853706fe2e2c2d7815b04c20d5c14a84d082731c9432b8045011e1c6404584a70a5e061c32d86590c82274c1a68963027206940e990b118a6006c86087b10ffa0f1c15d85af04211c960458947011e1c643928949079e42c448e472592920f2c4a244f3811e022c32c89d913d20f3c4988fab07963452273c9e913da165c04642a7811e196c15341398116023c32d8883054e3eb2047c08f0116196427287150272340a272c657042108263428562833f17b42b1408f811626b44d483cb1355022e011808f011614c438a8ad8811f106404587150cb62e2480286570a5e011420c819f0cb6022c38a8b8906563e0404782bf0a62343c0e88e93030e196432081a50f9a1eac3d787ad00aa20bc44383ad0412139c4e089c3010e302a047c6590cae061c29780450832067c32d808b0e2a2e2411d83ad041213941958e930c82023c41984e7138227247a284d50c49139e0ec894917d227aa272c1a52009023e045852f0cae061c11d83ad0412196c38a8b89033e1064047896d09aa359a047c7b30e72022c32d87151712067c2988d0f03a21064297864109ca27044938945011e245a272c08b0a5e195c0c3823b075a082432d87151712067c2988d0f03a21064022832b1d26196432081d91256252400b8b5883b33d1416281d907b21c9426a89328413022c29880450cb2139404b84e6833f022c20c87150cb619644f489c713662e246ca415b8e2a14dc1bf85af18960d640cf408b8c5a18bc313808b1ca21c2c2358ae904121b02045c08b135a106432c8a570116195c0228e930a5e061c32089b302b6205c2cb8421110e2f0c65a8cff09f9056e20c865914ae195c0228e93030e0afc3bd84f2811719645b7808b03a207bc20c8da90cae061c20c815b0b2e36644f6415b8cb2195c0c3804508320afc297814914ae3a4c320862d1f0202343bd89c11256259400b81a5090e08dc0ad8d7914e21dfa3b8c91d07b2251215fc945129207661ec891c81171dc432b804516de3a4c38c865b0cb2106444182a71b521064028850d008a14bc32b81870c820524279877b114627944f689c11256124c2cb81d9002e1df43c284f90c42121c12082bf01162c3a3bec52f029219043c284fc8ef712344e183d9125913ce20c852f0cae061c32083bd811a165c82f408d82921b4444387ad178613e427e8621077a228c4e0892b03b2121c04684f30482022c15f43bd82920b1449383bd1ca91dc632d89490832220c4a283d9054e24723b1c62718bd1d8620c89c4803f007c484474f803e37da3a5c01f19a11d1e00f8f22801f003c00f8bf68b37003c00f859a8e87007c0078ec08e77003c00f8b56857f003c00f82be8257003c00f812a878b007c1e24731803e2f02397c01f14f90e4e00783928e5b007c396419b801e066a23ec01f001e11f2125c00f003e092a321c00f003e190a395c00f003e2d72393c01f001e246a072c00f003e03921cbc00f072d088600f82208703003c1c0471f801e1ffa2a6c00f003e153238ec01f0f11029600f80a48de3003c39546db803e003c6994007801e001a342c00f0e4d19ee007801f148d17c6007801f0de117b600f800f0e9d174e007801f0e610106007801f0081171e00f872e8b63007c3a5402b803e00aa2c4c01f0e8d15f600f8a668ac7007c3a1455f803e352a223c00f003e2d52042c00f003e2e1a022c6590c4e011431685631f8e111c042881b0eb203bc3178627066d02162b1855f0c4e1964223862f206601147e387590cae061c32d86410c5a106404282b7110633bc2ae85d9183a0eb472f802920c20a9c4af455f8cb2189c0228fc7010a0adc2af45779362362c4d645638ac6196431380450c5a18bc428857710360adc2e983b48aef18bc63145638cb2189c022862f049e21446a6862d0e3a0c0c01986570c82371476e80d521ae3de2273c62709d20adc2af87150cae19643178bfb16220cdc1da8f2101ea139a2afc62d0c5e403c1aa452f8a5e196c4bf841912f60f444c183d900462482297c6570cb614bc4bd855f042104e686c81388abf196c297897b0a6e25f44bf83c9079e260c4908fab12f114be32d897f079625f2283c51916a113fe1ad84b089cf127425884cc888f) (ReplayFast.packedGroup 6 0x1a8c07f83ec89132964400848913e114be74990fd173a14bc621464184761f320f9c03503d62cac12681f31e1118b62ce867a8c2b164473f8a908bfb090467645378a6e26bc38c85e113aa37044fa45e18a6e26bc38c89f50e1a1c0438b87211b41163e01a8bdc85d313a417682e91702163a174c4e905da0ba42c1876a85bf1c5416f85d38a6a11da16ac637012e0b5229bc537135d16de2fe88188b6b098c7718125180116be34d86eb168e156a29bc5af138614dc1328d9313e916be01a8d1a8a6f18dc01a853713f62c2c31b80350a6e27ec298867303de16ba29bc0350cca17742da853719c616ba2dacaf7042116be49689c307b2279229bc5af0a6e27da2d7c9fd0b5e00d431b8cda8b5f27f431b8aaf1386252c28c84eb20d914de5b389fc8a5f1a9c749885f0d06098c4c082370c3a00d432e89fd13ee3fc44a544fb95d63cba1b6c52506d90536018814c89eb2cd466744f39e86226a277c58709f513960b181610e8512fe4968481125d12ee3868ce2897308ec20c44ab80561f5223bc2b50f49115601a907c889700d45b5441995023e620bfc2b51cba14d43d2817f0765100601a8265145e1bd419582d91c7a2efa1bdc2f305f2190a1b9c45521f10cf62ab8aaa862336ec4f642fb856e2cd216cc0350956013c7f0908885972bac1d942b188e6162c158837a8553282423f848310722eb44fe41bd8cc22aaa0d1c035163d06664e0851913d105fe058801a82f32bec58884011d3d05ae321820682ab1a6c2b0414d856e020c1dc410195d62c02075c5171289036604081008007143c07584d50b2e192c06c814d175e000c41e883b1786212c539414d8a1e221c4448bc3109e29ca075c4d50d0e165c32586cb0da2221c4428bc3107613dc19e8c9681b31a1c28785970c9605e40cc8baf000620fc41d887b10961aac2f284b902a9000e28780d902fe044c2f887790ba61f9c33d86870b2e325c154800310f221ec5e18b03109e2e5460f85e7037a05440a6400398c21aac075816b06220fec2be800305f50666287888511122b7441d884f0d56325c2f2831109760daa0bcc50f01b21a1c2cb864b0fd61fbc0bc879b0da240647558c59110a054456e883b033231840b582a882ff143c06c84d50d0e165c32586d31c7220a455181a3110e22144448311067a2f0c56e883b109e2e5463082a90bce179425d816b02a20b64789417989aa192c3eb85ed0226125c41483730595036626a86870b2e192c0bc888918f637f40bf80d9207905e62cb884f105e179c0bc8b9487fb165c325886910c2213c5608dfd0bcd0c4e5488312877b088c32443a792620f6c4f4436981d60292189d01f1435048e06b83130245011631f839b0d4a011431943138d4a035c093908e852b07e44d18295134618ec35283131cf616d2189c6a520f50a5611489b8846315bc2b6856283b728244f78f33090202d44fe40d9a0d6212a045ccc712aa29444c540518c42218452e81db02561c7c0c285f0806b00d404589b100a200d41de8035052a01464d680358cae011401a808b00a2279c61d89f1062602841fe8add08960e9c06c89d30e660f744f582311381036632b8045006a3a4c0c3805113e2022c4f38641197e19644f483130142112c1d385970da2222c39a8889109e221c3d683fd15ba30ec4f288a30a5e10644e089650a220da466f81a518ea2b547a584bf0ae21d2c01d80d903a61cb2225c76306250ff601a80510cae061c04580450cb227a47498cbf0a5e19044428c910daa313c36883ad046e34c44f5431380a224ac04589e706260f8420c89d28627014404581c593ce24ac1f589c080a3022c01a8051141603e44e784190792278207cc3d1141501460288657008a022c65f84e50a5e06940c3844b072234342798477006a3a4c33286410c4e14dc07c8615012607144468313074e0f4420c85311a26249a189c657008a022c65f86590c82189c4978c5f07e107164428add100e353c35586af0812001c11282230626162207cc0510cae01140458cbf09ca14bc0d2818708960e446868537038a074c4a683910a5e069432b8045006a3a4c0c386410c5a209c1d680f910121fa43c98885101a21e45d840f98722195c022808b197e061c32080f90fee221427783c681f30e4432b8045006a3a4c0458cbf0a5e061c320862d15ba201c357840b042e030459c820f110e08dc3d687f901f107160288657008a022c65f84e50a5e06940c3844b0722343429b80351d26190431683fd104e0eb427a8add162a201c4048c7518ae1abc6078aa90816102418982170ac6030459c820f110e08dc0e244f58f561fdc44281c3078e13d45cf43fd80a2195c022808b197e139429781a5030e112c1c88d0d0a6e11dc04588a70cae011465f852f034a061c1c88d0d006a3a4c3208419138a0b141e387f70ff22b7458a88071012221c35586af07fa10244468313044a1d3a29bc477008a022c32c862d0c5e189c2188ca10762025c40744f388ee022c1ea83d90ec113960458659140611dc1e88419138d11de0458d2509ca436423b4323812e0c8a23bc08b1e55112e022808b13ea112c1e489d48897011404589f508323682153c72104210146045896900a23d8486c8e6c80a3022c32b803512d20f444b087210b6d00d632b8045011632fc29781870cb61964320832b006a))) (q (ReplayFast.packedGroup 6 0x1a9c6d88029090e0eb411b80450bc209ac04b86a319122df41aa426b936a36c44db89b304d612344d6426b8ace192c33f907f1a1a39ac1ff888484c307cc4d5406380c607020f9c63703e504ce099809b017907ce0f98035163e098424081f3006a19c438c848484c31224178848103e600d4286852704c20f2c84a89a903de29a2130c4810d4e0e7c0f9826504d6061c01a8949135a1c6466d897f18720984273448983e6120468e848593520f2c4d642f189020e7c1784481873e07cc1328035163e08421dbc97b138e25147ec89c882631c0401a80dd012e16bc6c486e702620eda0f9c485090226b40f9803521c234ba242c3c903e50036255800c89030e7c79543d3806a38721dbc1ef193902ee05d89ac866b1bf42da83ec86471dbc33d4315854e07c2188c0b50a6a18dc34d832283e73cb44d8803521c20e7c7cd40b381f2442c05940ef8d32444c11481f2816703e405983ad062a0edc72f826518722dc429b832b0c6a334c54881870d160c4487283c1091a417c7ab823b0dae221c5e180ef0fbe3d72077c8250c620c4431a87ad212a430423580ef06690f064b289eb13da25fc4a489e90fbe12e21dbc0f91bba0c521b5c54f0aa20be4179816104110c5619583ad062a257c1328029030d0cd63858ae90c6218d401a8a5308d61b1c26e83b0862b09940c380350c96359452943118e1618d401a867503de42e4132832b1872061c2388fcd075902ce05980f885f7001c3c542d98b3e0514243424b86d600ac3f740f993760b6465982fb142a092c51580f9062a27c432682d9006a255c1888531066a2784278877702b6263219ac2d9139e0f2c4f8431185b23eac7c042fb85b2439207cc2fb061227c416c80f9139d0c2601a8c9f18210bee16c82f1806a438c0b942d9849626ec153c6370a6a09f401a869d054d09f601a8ada8497092c13e42b98b86140a13ec27d006a2c6213ec53504fa26ec71789e1139e09941ee8a0a84fb099450589cf07d624e2125c701137505be0b7824b030e0ae465f84c7075a01a44258047076e09f41888567078200a4108864d1f06236c4f3424b8c6e09f418882b9008e0edc2bb803508fe02d43808cf30a6e31a466683ad07821ccc43c87a102de08740d382f1049607bc17d427d857215dc13e86cd197e131c1d681ff095909f62bb87170572011c1db814108fe061c5ff80b504fa0b6463483d3075a13540ff816f1cbe3ca442042fb897e24aa15cc16f0aee00d423f82b9197e1c0467983ad00aa20ac3d581a71c5e011c1db8af707820bec13e81ff07a63ca418487df09aa05243e682370dde1644620819909f10bee2bb82b9197e1c040b7803508fe33cc1d6821d0a6e18e402383b7062231b443c87a11a2e092e2bb803508fe1c0467983ad043a011c1db831118da21cc3dd887b107e159c17d83c100aa212c41586cd028238c440e850d07a631247cc8c97032a092c2038c20857302d415c804507590ae61e0818702de18e402383b70aee01a4004884b0c9a3cd461c89e703d612a40f38f831bb60c42023c577006a11fc06e8cbf0d422cf423f857701ba32fc01a8047066a11fc2bb80dd197e011c3508637049e149c274856104220ae2188c311140d0fee2b38683107a21e464b83fb0d5511d603b807d04110cd6295833487eb00d45e742d9806a0b621f8c5ed04610fb634f8ba687a7280c1d589e8878325341d58948876f28144f583ab890a12040c380b50a6d0bee01a861485b31a7c37686e904ce16fc16c427d9df2296c314852b0a12227c0f3827d09b50a3643188611a9e297439741b99bce37c461b87d30c7a13ea07fccd51986269a077c2fb0761009e037863d004e03ec19b8a5904d218f4318839b14960eac6e883d7010613a42868669020221844b0896712ea2b0459d80919b7a19aa013c06f08d6009c04886311496293c1ed8a5901022472048c06f0cca03fa013c06f04d218f423583ef0cca03fc3188a4b149e02441ed8a59010203bc48f893b0426009c49140ff958a00e4160406f8cca28ec519885b09120f4c42c8bf303c20a3478b8a07056a03fc165866910c6218458a8ac100dd040616580730c620ea452782171c3619a2037c06f13ea01cc0408a5916d2280c4468a0d0d2604041d48de3149d03fe3328a33147612241e982b5051a281c5f98f1710b2078442d83ef19ee0f040db86691336218c4308add162a2b041db83ed034a260c0dc843107522b7c3998b4b042e28141fa80ff07e106e60408073160218c41cd81b9042e30aa1f6c2b5076e01cc56443b78cd2218c56e83c10c7e0ecc1db84310c620e6c3ba87330aca0fb4502428d97e6199442c848907a6216c51d8a33051a196423a8cf70ce62cfc1e0802d0aca10c40f0808101e61b2c4cd821d17ce1ac2365c2b50c7e0edc31882128ce71994519828d0cb211d467b802d0aca10c442c8bf303c212241e98a3b0c3a06947c389830eea0ad431f8533167e145c74d80f310de280c31882711e1e083a23ac475166519663328a33147228ea146c6590519196e31e8af48cb3199442d8a330102384c51d428d8cca28cc1468a3a8caf18f46f58ae087e332fc1f846498b621e62244c6651466292c51d8fdb0cca27b44a48a33149628ec15a863f160221bc218885903c22d0c4318add09122bac56e843113e217e4399899713d6) (q (ReplayFast.packedGroup 6 0xdd44fd89c30a3619a44308ac118f61f62141c23704b2094c12e825b17ae266402790c7130214dc4fe896713fe1d6c3d58863171e0a0c15c8f19172d0ae629b89fd016e27ea141c53713fa0ddc1ba89fb1386146c3344269904a1a6419d418b84d22c8c0c589670a6e27f41bb837f0c0e18044a5804f13862de4128852113fe06dc4cc426984d22c8a13cc53713fa0fbc36a847f09a109a613c818b050a08dc4b3853713fa0fbc141847f17ae2804134824d133203fc13b89ff00d236ba13bc181091109a6141818b17ae049c25889e508fe08dc13b8a010a6e27f41f78beb1d261b54561826885070a0c14284d0842714dc4fe852104250a5e1bc8c848527347c2f683c4852314dc4fe896704df07844a542698a6e27f44a5826903c2259a134c53713fa0f3433483d713aa084e28b89c3010227da08dc53713fa279410986130c12063408d8bd700dd046e29b89fd0426184c304818d06b6013c08d812708fe16441f78a01085e085c4d7853713fa0a6c4a581d1079a0d0c4ea8a391385084e29b89fd0a66298a0f8c0930e39064629b89fd1486218c56e850f114a165c6028449062e0da20bcd08b041a3adc0e740e78d321be432f80e7173a28c437685cf17ad046628e894a816f2d0c4a540b18972217a057ca17016a27da056c5bb1d89020629480811dc902a67068cef0425020615a852915f618bc1cd84530b22020405480af05960ecc58881791d3e0cbc23c85c3015902be05480810c5e0ad429484530b222bec2c38b3f0aae227c1d980ad9e4a18c42b28431162200b407987e50012084c4d389a51cd625da054c0810c5e0ad429482710c622bec0548557113e3e3c1d98b11005a002409f806f134502a604080a9003618fc15a852905960ecc58882e881530fac040862f056a14a4229859104e218c457d8c8103d20b2c1d9843116223a7c01685c3027e3e3c7dc87e519ea413c21740818c5e14a4229827115f602b405480af01020b6c4008c15120902be2948afb0c5e18fc15a8453015a02a41f583a900e609c4318801b0106383417680fb04262e8c057844b120e07da057c1d10aca436c2e180af156603e41d68e3b12bd02be7c78fc11fea0f6c175893a815b0ad459f85f3010236ca054c62f056a14a43188afb015212142c684a900363834423808b1e4a046410a8269004e3f02054c0730a5218fc15a839b0c5e2bec05482e9003602c45938081100209ba054c52915f6064413282a71cba02b40f880b1015e02a405b8800832318bc294845314ca01cc138839b15f615940458f2502320a44056858310020644677808101ea3cfc0fa8fbd052e2d844af40ad8c5e18fc15a852908a609c41cd8afb0bae436c5fe8bdf010610cc0568c50852301cc294863f056a2bec15c8d6121b62ff40418b8105da02b41378bd718a109be87e808b19fa01bc4c58a2113fa282450d897118aa069452281b482330ea4039863f056a14a42298271011618c457d856511f629ac0c7811904de0bb4265801b090a020470988010bae097413389bb00de0a4a137c119023e35bc03985911e4a022c2b2835f170217cc1c18cef099a084c1488e5f04de241c7de8fc11f3a3ab44ac83e112810fae29481cd8cc207321f0c949127a193401443d38a2a2f6219ecc2717ad0c56757840083df0f840f7892107a60cf418a897b07b225fa18ac035062a2cba19ec3e1067a07bc00d83eb0ba625ea1f5c265130607bc1f5892087a70f840f7801b07a61a9c059832b14590f4e35380b307a50f864be81f303de0f8449043d3930607bc49083eb12f50cf626e833d1a420f4a19ec1ef067a263427384a921c9139e0f78b4c895312a45c88bc4867b0cf42ee81f312fa07bc71190e4867b00d44c4832b0a5626340f9833d12f90f8605983e113050f4e29381ef07a613763328639105a07cc4be41ef806a13744bc87771306139c0f7866f165e25ec1e8897e83df137431c803503de19da273c4dd006a338c4bc44dd83de00d4593897b12fa07cc05983dd130507be0f78978838f197c0e38e0e89b71a343c986da897f18f45758c16801b277c1c585e280030014000800c89731a9c7498ca30e0616cc29744ad8a6e27f41f3c3e713a90c2e43185f90e4e259a158c627006d041e1bf870f08d6134c083863d188a04ec019830b056112ae1bf900917ae33c2242ca5901020b2a21dc533056a0dfc6d943ff85e610ec20442cf859e060480382cf090a0ffc388900706561b347c8800902ee1a6431d86c2890b401c1958cc50d9a2cd41148e7908de05dc8218834859f401c3888485059d12262c386c6890b401c1958cc50e221b342c586c7045239e40bb9043106a04f410d4481827a11ac0298edf0cad104e14b85ff05350ffe2c3900687f7253c627895084d726b402281f313560b541358f391366061c32589b1075600241d6867f07f635b420943fb83e626ac79c8187110a2b740bf8a390862301a16ac9a9008a0b521fac39b07e90b7e31c858e85ab32dc4d8426b8d4e01144d881f3135626b41e889a902fe2ea404b8df4808b098413582d5008a26a216ac265006a2cbc57b8edb05bd011613281871366192c0d1826104d61a9c01483ad008a0b544da89b70bc20bc416b8fa885e3192c353882f178622241fd893484d7068c4bc894303a626cc0a481a504ca061c32582610cfe) (ReplayFast.packedGroup 6 0x60c39d413f86ce10e208dc2410b5903fe39582cc81c332246588f78801f003c29b806f13f9003e00789ae816f0ac461640a58c161314306406b9d7204fa007c00f014a3bfc03589fb0a6e27f40708a01001e029423f859112ce0fbc27f812101fe1b444438b0304d202da07fc67d01fe2bb474940e18a6e27f44f280e107b624b2070c00f014a2f5c2e789f70b9627e426a806b13f614dc4fe818d0dce1c1c2c8829f13022a144a540a58522003c0528a0112ce14dc4fe806b13f603844fb8a4310c6431c4ff80691332279445285910e0e0fb44c0812b129503860528a0100d627ec29b89fd12ce2c5c7518c1b13fe01a41488863016d02c60f4873e814b029407089ff1d2202c4007806b13f60a442b389f9023607840c5886315ba09ea08cc1e92071041e58881910995029608380e113fe3a4405880a5027a01ac4fd856713f2046c08c8431099606441aa418b852201ac15c40a58a6e27f44b3806b13f60a4408d85710ae612cc452892d0426085c763818b07ce0e7c31f82b7014a13a42868079150619a20c5c2910a6e27f40c58adf0c7e0adc7204213801e01ac4fd82910ace27e408d8c8903c314dc4fe82371d422a8c2e289f683230c746ff411b8a6e27f41f7833a823314dc4fe83ef0d460cea083c565016227fc070c06b01c102c603589fb0a6e27f4007859112ce12cc08c867f052214dc4fe87750cd2218c434886115ba213c5608ad50d5a08940c8406b801e01ac2f985f50e3602c4269849d09a200b46c88efd053902c6487806b8e36003c29b89fd04de270c4a581e10a2e084c4fb85bb026a01ac411839880d714dc4fe810713fe003c13789c31296078428b89f70b722804035843101620dfc38d859107de11fc3688ac30235078603581e11622062a0f0c10713fe02c429b89fd12ce09bc4e1894b03c20dfc007859119322d1423f9019140101ae13789c30e36003c03584ab1bde37cc09a84fe80d714dc03589fc820f14dc4fe826f13860dfc38d8181190a24b408383e685071c6c63b84f48503069446f427b8d5e016610b8c88801f01644fd871b001e09bc4e1827986fe14cc304420587de145c72984d50b56350c6db8c4f02261cea09cc0d10415003e4a5853713fa003c109806b93aa0f344f2400f8a6e27f403589ff001e01644fd871b040a2cfc09d829d0c021594058829102721dd213bc6dd0419081602c89fb040a0dfc4e1826f8a6e27f41eb89e4840b01644fd871b040a00b459f813b09a5081610b805913f601ac4ff80b105221c6c29b89fd0c12183c286828f15be04e621884d280d701644fd871b001e20943ec858717d62de44cc852500d62cd435c837d0c1e0a2409c8ea313ee252c29b89fd0e7a07244c0406b8e3609da02cc05913fe01ac10242698a6e09bc4fe4205933201644ff85dd0a6e27f44b383ef0052431c500405980b2003c29b89fd12ce09a462188630eb626620c8c6a71d2214dc4fe829107de22944558c5d032215f410287ed007e37f45b941918a6e27f4148844f062e27540c885e504f227da02cc6a712ce27e487e827b04d2218c56e8ad518da1ccc112843100b1081608983ef0ac615f42f6879707020ce4756820484f727e42b3853713fa003c4b3826910c62b743ad8c6d06de306c5dc405993f2159c29b89fd00b2177425983ef114a09a4727800310c621a443089f715ba213c5608733175e11fc265813d03160e7c3a385e504f3146c04089c2831712b449640598bba14dc4fe835f031627fc1488059140209e429b89fd031627fc02c8a0104d2003c452830b1886266213cc9f91c9e159c756894a80b314dc4fe818b13fe0a441af800f12ce1c1c13488630eb626643a28c4313ee27e42b3805884d30a4413c418ba18e28042ee80e18a6e27f41f7826880d71a64412400f8a6e27f44b3826f046e259c259853713fa0fbc1418a0100d627fc74980e1031627ec1bb837f1e163a844e189811332304c03487ab110a2fb446f800e8317038429b89fd0506280403589ff1d2608dc4b384b307de22942ee82b910c20c2c5608a5d133231741268ea10b3e26041ba81a50222270c007c3d7001d038613d828300d63a4c50080e113f6062c15c427b8a6e27f41418a0100d627fc749823712ce12cc1f788a505020a1c38d89fb0572218c430830b162a2b0452e899918ba09342cf8981034a04445c7800f011221c453d80b884f314dc05b89fc831714dc4fe89ff046e259c25983ef114a21841858ac114ba266462e824d0b3e26040d28111171e003c438813d04f1038629b89fd0506280403589ff1d26062c11b896709660fbc7b686110aca14343ba8c1f0862218c4308add158229741b78c5d0daa093423f8981099e06940888b8f030a04f4438800e80d7062c03580e113f6161c7b640e180d60a0c500823701c209ec33e882484f714dc4fe827b10c202da13dc53713fa0fbc5608c7b0daa27e423f81810e261b1c267813b0b0903863898b3504f611bc269406b8506280411b853713fa259c1f782e91e1626040d28ea1133203fc1758217166a0df41bc89fb1386146c0518c1f10c621843de8ac114ba30f40888d1f15fe2e3c070832300d50bae389832f05d627ec02b82ec865f11bc19486c685db275429b89fd06fe0f8c4e142eb8a6e27f42ee8aa3034227dc55d882485d314dc4fe83ef06ee))))) (q (q (q (ReplayFast.packedGroup 6 0x3be077808d01ba041407c81f300b200d408f89d91ce20f444e3411f81e201ac0f781d301ba041407c81f3011a069402c8f29008e05040a4811f098e129c00789db1eaa20243b487ab137e43641df411f81de023406e871701e2041407c806b03de069402c8f29008e050401a8e7119c6047c499892709aa14640ec80b5189a061a08fc3d501df023406e8717020a03e40f9804500d607bc07881a500b2011c01a89e7140628144eb894d09aa39c467189c5157e24ba06ec045020a03e40b7808d00b201ac794804702822a4407781872136221c5e180dd0286047c50183951f6d0376022810501f2011c0a08059011a03bc0c3816f2136221456e80dd102e388c82f411f808a041407c80470282016404680ef030e05bc84d888515ba037431c8035023e056e333800e823f011408280f9008e050402c808d01de061c0b7909b110a2b7462a82a707a22722082c08d008a01ac0f780f1034a01647948047028200d431a832b020a1c3435a83c31522003c0c38cbf046e38dc36b88870f5a2f0c0a18391181240c4734879f19c60f247aa408d808a01ac0f780f1034a01640238035135a26d44d9826b1362250c07c81d3065626dc2a98419105e08dc4448a2f1c02061a022c11f008e05e431c80450d4a09cc3ac404584ca061c02c815b0e1200d405980f1008a05e4608811f0e32011c0a0806b03de14c457b8a910119056e007803500b202cc078804502f230442868265030e011c03581ef02b60e444f589491a8614c417889ec82b7003c01a8059016603c402281791822143408f87190d4e09940c3806b03de06947948047028214c457b8a91057e056c567848d09aa27aa0bcc11f016607cc353805901e2011413282a71f59047e07880b303e60164022826500d607bc0d28f29008e050401a87771f56131c2538f551a7627644a3850d159d03c64af80f1016607cc13281870c6e0164023806b03de00d402d896512da25ac4b18c110a1a24f40a48eab08fe123400787591c1a2cda078c0f1065603e40f9803512be1c5c4b18e7119c64012078c95f006a03c44b2896920d239b2078c0ef01e103760f980470282131c4ed80dd13a9023679482bf1b52295c04640f181f207cc4b187211ec503be02c80470d3e1c04129845481db06644a440dd93ba31544eb40598562016204bc4831dda342a02cc05903e603e431a825e80b326ac87289d3006a18dc87084a51e61011e0238059016607cc31b826504c2068c1088fad00b71c6401a8cda80b3016427580470d46016c04b8187175603b204bc05909d6025c07c81f3008e037401a8e29062204c47d640ed812e03e40f9804700d601640f78653098e003c341853b20561b444428add100e07cc81586cd13ae228400784a710aa17a42ee821080b3025c07c81f3008e0374263868100d607bc4ec80ed030e193c8158e350b2217142178ea100b103b62e18e2681c30aac00340dd812e03e40f980471355025e02384c70d4618d4143404780d6025c076859105be0e1c1cd800f19123de407880c101de011c6f3817f0b0a061c61c87e51bfe1a2421082ef1c322212023c0ef012e0b7c7bc839b191203c406080e1001e0e1c076806b01f215d406e8c39100237fc0c380470d0616441778411100e342a077c09705be3de41cd8c8901e2036c08a81bd01c200d417084cd0e3215d2076cc43012f18e4351803501de18cc1cd8ecd00620d5408f8ea101da171404b40ed8c721a8c01a863300d6047c1298c390736379c749818701de3b3475080f301da003c1c380c119160c6c1778349099632fc2088807110a35b208fc0ef0c721a8c01a863307363b340188355023e01ac0bc9091046a09d2077c6390d4600d40778633217a06841aa8dff0aba3ddc852831f1d423dec5be832b1a0a17620d0d0bd0c721a8c01a863303423a84113857e834342f453c8565042e08dc0d081ed046b2a4c04b41ed81f2011c03581871872240a0d0d0bd14f208d40768b7d01de06f4351806b04ca09d418390911e7605e42bd84cb202602040d041bd805a0c820bfc6390dea1bfa0bcd057192903be31c86a301dd01ae03586a507ea0a22077c035169d01ae0bc80ef0d3e0cd4131908704ca0a2401a8aeb02fe01ac6438afd0de637220bfca97191105e60778263210e05e42ba80ef04c600d403581cf01de0cd46ad81ed013a17540928ee680d703bc34f8263051218e440c8a8b1d6201aa0bcc26304ca29b4147827b0b9a16da077c29101f203bc34c832b0166003c0c38689051200d45758a870fca06f40bf82d5096a05e453f42d581f20cac0c38fd1213506f6040852703790ae66b6907e852300d442286a705220ae414482e90e420b52174c2b905120ba42988e5d1db611da174c2b905ab0b544af429185220ae614482b1806a0a5604090e285230a24278804512bd05e60bc85d8851318dc14480f903e6421c4d5425f8d32097a147c6f507d9097e263839c82f3097c0bc42898d32131c143c03511dd09ee31a86f50d8a09ea077c70d01dd09ee34c832b006a1bd4518426f896618ec35e826f0412120c0078295006a131c08287e510e909be0c686f5137109a61d689a28413061c514406785f20bcc104406380ce018a109c1a9000d07863308f0282ab1bec349863b0b022a9459a8a8d02a90646575818d8c761a4c37d88f68317) (q (ReplayFast.packedGroup 6 0x452154c56718b10a9e34c861a83db07b464d429587160ffa148c64d15f10a3e00584748513020423b41198c7e0cda073cf0b023102de05b80e6850f1c14435427d8d36172213dc70718b509d631d910e84e70e9c05d4015802a0422135c3a10245099e37b889284cb18ec23841fb83f605ba130cf890229097e8388172847b08f4134424fa0ce02ea11aca37024508be51f80f082a7054c0bf42118a1e13e20ffc68b0da900d601a8cc4801b00d4006408b806a022a0edc03503b507f601a82a883ef00d4196401f806a007a0fac035201507ce01a82c082cf00d40b341ef806a2b420f6c0351ef907ae01a8a3483cf00d47c741d9806a40ba0eac0351f81074e01a8f24838b00d47a441bd806a3d7a0d1c0351b09007601a801c834300d442c4199806a216a0c3c03503ed05fe01a895482f300d45044173806a22ba0b7c0351371050e01a8722826300d450d412f806a07d2091c0351315047601a8a20822b00d4513410d806a2732084c03513dd041601a8a3281f300d44ef40f1806a25c2077c035126d037601a866281a300d429c40bb806a284a036c409081e043403640b592e610dc4b440b387223962047cbd709c101ae1bc82e680ab098c32f81cf04c61a7c05a8eba8087010c87e80b51e6d010e02a8e9300d60b7482b82671ef200d402a82dd001e1a0c749806b0b86415c1d78a270cfa048408e80d1022a010c1908dff063a023c36c84cf19ed023e01a80551d2601ac16e800f0d06170c82b82671912085c50a8a270b663a3c28781cf17c10236087844680d70154007868305ba3a4c645867d21220d442ae8bf5075d015602a80b5083a03540fe860480ab015433e824f0ab9015605a841d0cfa01541828559042a3ddc0278123006a02d40358f89144d01ae33f805b91ce082202ac0b5083a19f402a84270ac200b485e4055816a3cec20e40478d121042022c035115e268c1bd8a1a808720041aa4035806a023416b90e4806b01141d68047016a00d479a81a3001100d601a808f008d00d602380b51e6a00d40218b7101f202340b7805b15ca02d40218b7101f2061c0b9806b008a0eb402a8885117e18e455b405b808e02d40218b7101f2061c0358045075a35dc4b4805b0da100d602380b5030e00d4059808f82e60c2402140358086011c5b880f9016a061c04682d700d601141d684b3006a426c7b1805b80aa221201ac047016a061c0218173008a00d423f812f160a2b5c0f5808e808f016c2598047011a0b5c7cd404780b6199405d8209011a0b5c1e88046817730d402d86cd096603c2059ca030c961b34078405b801e0234021805b008601141d6870d0e321c5c38080f912d2280c4f38a07030e01a4442888c80b70374059863712ca016c1a640b3817603bc046804301663dcc31b805a816702341328187008a0eb405980690f56069c16b8043006a18e467184f10cea07bc0e8823b1bca0afa077c045075a02cc03487ab04ca061c021803513a6338c278892b03de08ec0ea87a881bb02ec0468043006a275c4f38ce307b224ba05dc00f011a010c02283ad03e60e2c07c80b30c6a0cac38680bb140e25a4501851113ce1944162868f020902ee1ee808d808a0eb404680bb137e07cc05980dd030e03bc69389c681df01141d680bb011a26fc0f980b301f203740c380430e1a00243278d3f1039037605d80dd124e02344df83cf1381037604680bb137e07cc07c80430e1a2d9c04680bb137e07cc07c80b300862dc402283ad01ba06ec875832b139601ac09883b681bb010c04680bb137e07cc07c8ddd03dd02ee02180bb04ca023401a8500817702340218045075a061c31b853504fa02ec6eb81ee8177010c0ff8210811b023405d808101ba061c01a80431ce203bc153804281df01146e68043075a00d46f384bb1bba0f0206ec0430e022bda05dc9c1011b18e40218045075a00d404680bb138a099405984f10e321ddc0c381ef0cea249c72f89610476074403487ab10d902ee04083bb008502360218035011a07ac597808d0c72037407781870c9a02ea077c0430a4e400205dc0dd0c72010c04681eb03ce011405d83ac81bb010c02283ad006a08bc0bf8e2f19c6061c38b80bb80522582046c3ab008601ac02283ad006a07bc32a808d1c5e12ec0c380f904761b54442806912c2010c01a90e0811b05fc00d80810ba501ae02283ad0cca1a44345808c808705e40358035052a26cc275814309d6010a035c17904c203e408480438c6e010c035408d801e02d4104404381ba023405d89d301de010c4df40ef87a203ba05dc1f301f218d40468199017633a2046c0dd011a3caa0ccc0dd021326ac0f980f9179605e206ec2b101ba042405dc08d008a0eb44af80bb04d603e437a800881bb0ac400d85d301b905fe1e88ef482f301141d6808d21e200220a1c0f904d6257a0a0c0b5001d047e2a884e50a9d04164098a0481e301146e2406b8dea01aa077c08d136101ae409806a81bb2c94046c1a304ca061c0228b5e80d7011401a86930dea0c52023c0471359016634d8678808f099471781c4808b00d4332806b03de011c02c8f2901e20114046810501f207cc0b780dd0e2e03bc4e989e913d625247388ce3029206640e989c11256005c86e82091c4e16443c28f5881df023406e8717020a03e40f9803501de251c7388ce30ee1) (ReplayFast.packedGroup 6 0x15140b540c7847615a42b5856519260cf406382170d8e10c41d087bf107a221c36b8493092217b40b18207080e155426c864287430e2c6cb87930a8a150c32187c0818f06cc03b80c71b2e1a12063c7bf110e080c10080c7018615040b185630dae12442f6418f82de18fc1428565031e077408a846b104a13d41cdc6311de1063e2b2818f073618fc530813101761354086812309d203c40bf850d034a0424162876915360bc46aa427b87b204320c7c2b7050a1c6c1cd85650742063c10483af0f1e09ec02784e30b82182a1d7c71b033a2c440198bd7027613320c7c3af021a138c36680bb0e36048c098817f0a3205246a188330e720edc3058c7f031e0a7414c813d025d0ede0c9808b02ad0ebe2928b11191a04d438d84cd09a636442fd8eeb0a090e86098828507360e8415b863f05e20c1467783b487430adc76381f7021a048c2b283a104120ea405d8109075b1da40bf43ab81de0f6408443a98a4a22421d0c2b700ae04540788ec704d201a4442812319221234084439b850a159405682b503ba0454235865b0e2605ba142c28504120e840ee8115073604121d0c3a102090e9e06180c707e10e862b2817902120e561e88394873706440b74285850a04121c1c2291c7d0c8e0bf80bb0246052401a81310d0e022c2434285850a09a436681e700110a161c1811503ba05bc2b2832304ef020415785251d8e09dc12885bb083e3bac61482850c1109de292808104ed0c8e1c18115064605e409880bb0212076c1cd439d8292396a1cdc6bf110a2b740b980f105ce34341c98230872b28e4086438382de18fc2b2839504520e0a1cac39501760e6604081bc872b09a43668d2687072bac641437b8d320c34215431f821a020405d431b863e0c6a1b9c1871bd10c8e191816e8457197c0a0863f04c62bac64181cf161a08ac04d80da86cf0694134805502450cf62b585690ac50cde01588430af10c8e08285650c7e0c8c19e833719060dca19bc33d01e2069409181db066e18640bc821704523b1c08a805503ba10dc10482af006a07d219bc33d064618fc2b282eb066e045411486c8866f15941b3432386460cf42b280f1034a048c19b87cf06e704541b3c1dd147206f219bc0f1034a048c0ed81090862188c30e81310182102c4038885066e064410486cf0d322b8408e433781e603042188179022a015419b81dd04120abc1b3436f834a03c21aac50d0a4a0d521b3c03506cd0c8e191832100650cf619e826886cf1864311861d090637ec368431b863600ca1aacd430175083e06b820e86a71c443a4434d85da1b0c360831b16690d2e0ef80ee867b069c078430f834605fa12dc25b13d90a363818c6684bb3a244a985211395096e4f5856713e106b637c81ac84af1bdc57141dd8262159c08e41ad8cba0cf437641a1809a257a056c43b05ea384a036c8070bc606b4033806c813b04ac49e408f887a0e2c56e88071c2101360d080f1013a0d3c4b6804d12de363c49e851d03ca023c334404d813a0134078865f16f6247c1ed8964809b1c1c04e8259009a03c40278965033a0a7c1ed891e813b24f407880ad03ba022c04e87070a42145c4b0896b06fe137c5eb8ef883bb095c4b78e7701e102b6078825b04ba238c14681dd013a02b44b7822f0a3619742e68ec512c102b612d825d01e224f4290851712c225ac32e80ac851b096c5eb88e301e202d44b0808b127a148404e42578116027205ac3751ce5027605a895b0e0e03c444b893d013a218c4348861105e29741468e5f0d3e045c129896b12ca04ac301859106fe319c804825707b6004448f428d828201644b6893d0e0e03c41f7828d046e25941c885e312d6149432e85b916fe319a146c7cd005e25aa05ac14112ca256c38380f107de225c4b7809d10c62184187834d15ba29740218973046e096c12988e317ae397c199886d051a247c4b5813d0cba22d42e6850b1fca0d2c5d9409d8cd203c2047c30f12e6218c56e81410e6610c421e80b512c6023c52f80f0811f197c58086311b1e023c1ef809d1c110c3e863830f12d10d465528581166a2a342b0430f83220c3a1a6d0c712ca17744b98869109e218c56e895b0e0e03c444b893d0a3a0d343778591025625ac32285cf0b9a25b45d2804f207a085c0c9827a869b24f4045895b17ae0d346b0896a869b010c4308a5d10d220bc07883ef112e3e640a4812b12da16442cc8c4312ba391442b8349812a0142026c2590e0a03c402685bf18ce01ba1a1c1a7219d0c662f383190bd501b6311806c81630934058433b86a6311a180c6a306010a5634682948007159c00140b784c602da19cc3f909610cde1fc8478866b0fe423d40db87f2036a007c42d001d0cb6212800e865710a4007432388be003a190c463001d0c7e233800e81ab035400740d781ae003a18ec461001d0c6e232800e862b127c00743118936003a185c45d001d0c2622d800e860f1164007430588ae003a181c305001d0bfe17f800e85e70c0c00742f18736003a176c697001d0bae352800e85d31a8400742e78d4e010c63a411f8d1a047a170c653159d014630b80508503164c1b9406d8c3a01b20ebc1d705010b6612082d885bf1a0c6a042dd8d0640ea16acfcf0411025e3418096858318f483b41f1812a07c20e3c259038d0afe32984f284db00c413642b1924a))) (q (ReplayFast.packedGroup 6 0x4f456680c6802f0a142b28017014a043408481f30902038e1e580f8814b18ec7ad816a802f0a1403280170a66220c08680a504aa067437183aa814b0434142871b00ca04241e580f9014a013c1bb8b1101b732140f940a583e607a40994017850a1c6c03281310aca036c05d80ff1e16005c2c885a1014a08240ce828c802f01942b282850e3603fc7858131022a036c05d84d501c6013c0ce86e30c260dfc260810d01e2005c134817f00d220ac283810881ff0ddc1ad860881c71c6c025804909462fec0848279021a0f2c0f980f9004642ba06dcc8d0cc223ec37040798e3607da035c3771ba600ca00bc28500ca04c42b2824d06a6045402a856f0ada082407f806b05d608340788353022a04c4763817f01b603bc0ef85dd02e6189c3308f5b0176042408684d50a32005c283882b10662c5439c80790c921d4a035c065050a01ac76380db0c4e3d6c0f940db9d8e2af4145821a80d70a14032824d0e3601ac14e813b026a036c105406b850a01942b2806b033a093407780e30272013a071c71b06ee374c1ad810904f209ea035c24d0e3600cc1be820b01b604845894065850a01ac0b6812301e201ac0a0820902de0a1403282eb104a045409881dd0d0e063c07c856501c608dc08b81bf01de30343d1882f040e058c64680bb09aa05c457742078e360c540fbc135099906fe38d813d032606fc027831502ba133c1be8ec6837f04f438d819d04363e5a0c9c3770622133a0aec2eb041d045e03581410412048c0718243048208dc078816f050a01941758825022a077438d813102e6085c11282310bda0ccc08b813d11d6083c02741178e36045c0278135040d045e0ce812f0531038e2b2828500ca05bc03582eb104a04540ee808b024603c40d28141041203fc098856f1872063c07c80e3176e221c3d68bc30382022408b8bcd01dd045e0a08209024604c409e817f06460d5464680d7062a045a094c4d9051d038e175814104121a1c0fc81730f461e7441f8ac114ba1b5c0df81c108fe0224071879109aa02ec2928c8d01ae04d408bc2510251038e1c3861f071e0e3419682ef0aaa0bec0be406b80d605ba061c28f036901ae032806b022a1a64412828480db23ac027406b831e03e41c5806503f2048c142813102e615940ee856f087a030c1048c3902fe05bc03582310eda045c071813b026a323405d814900da20ac5ca88210a320aec086837f068a0b8a071c1310246063c03281f901f20e2c0ee856f087a030c1048c3902fe01ac0b982310eda045c0b7868d050a15940fb8c8d0206038c4038109091a102c20480cb0a8633aa071c18f01f21dfc0718145821a0f2c08440e382de0a140ee81310246063c03281f901f20e2c2b7843d0186082461c817f00d605cc118876d022e159407f81f7191a040c2758731103e1d0438d85670d1a0b5c1bf808b0a46184c0c9828301de006464c815d021211fc0a2874301c61022141c0f9079e0422103c12f053507de098812303f20e2c21e8209187205fc08b871b02e602ec0fb814900da3b1c41588eb172a146408685db04f1045e0b9852506aa02ec036882a80d7030c104816f01fe0774142817f031e03e4098838b0d1a048c2b280df022e02ec26a803300d607dc286836f05c107de1be871b0c2618240ce8bfb009e0d6c1ac832505c6043478c83e501dd01ae1be871b026a04f400d81670a660acc13c861300d606741ac804e822f037c019816f050a07742928565191a04d438d80c31872063c07c843d02620e2c346806502460df408b8ea701160694112807d03661e7426887d10f2211fc7b541178a4a323412881350e3629847ad8325024213b455540ff83ba0a1438d813102e615942c880350a4a3234304810306fa1cac01980df0461038e40388850cd5030e0ee818f01f20a142b287030212030c2c88279018f0f2c08640c380ca0774142818f024604c42b2836f022e02ec26a868d024605bc08b80ff017501960c780f902460a1409881730aca2ca413481f702de031c061811500ca05041d4838b01763ca426a87e9101a038c07fc0f902820e2c0bf82e10a3204341bf900917ae32640ec40e38b46169429f83a71dc1019661c820901860454063816f03ee09a4594818f02460a14098856505060cdc2928c8d01fe136429e85450a4a08ec16680f902e6159444388850fe61ef4034820704023a9c07186a909d208c4156868500ca0e9207fc10302e618943c987c3110e0e8411d82070402038c07f823087431e4c443854105990cde14182690246082411d8131018604540fb90c301750a0e0c780f902e30e24084416d860e0c2c019416386aa05fa061c6a702de0a14063871b0bba07dc1348b29031e03e4091813102e6159475490c7069a082461c823b02c60e84077813d02da0cdc061416d8aca05c40b6818104020a0c3de847f1ccd0e86134812302de0a148638209047630e42b280c70e361a9c754834d0bba07dc594818f01f204c40b983a1018605c40b682010f7e03c43d08c0c87431594142816f066f0c340b5c18109e9058e86382090b2200d42928b7881870e2c19b843f01860e843df880b040e151c20740c784d2048c0b7828503ba0454863820904760c4c0c780f9104a0bb41c58c390e2604c408e85690ad607dc594817301e2058c3ce808b018d058e3dd8fa309b2) (q (ReplayFast.packedGroup 6 0x20943188038839335f479341a3a1aa15420c7c1a302a5063601d8cf90261062e6a78006830f0bcc6ff417d862a1ed2043c59104f2021a0b8c0d7062a0caa0afc55f042103ee1bc82b301f5009601281fa829f01cc5a04143910e2c0c009411f8226062a06fc31901bd03ee179833081ef035401940e5a116013a06fc24b0bd5009e4ed89dd0d9e274a012c16f004e332401281410d26068444e89b101ee020425f89b3136e290c287886310d22c54403882f01be16044298bd305de250c2ae85910db2415c36f80fb12f205ac4d6857713220e441638faf01c903ee04089b3113a04ac4d640df9992009407b84bf136e02044d98a4310d220bc430869307de18f44da84d50aa6197c06f8f411b8d037e664802501ee12fc4db80811366290c434884f136a143c2c989431d2e20bc1f7815f0aa613540a0868d10c620ec44e81f904c6356c1bd818701be08aa07bc02713620fa44d440df8aca29642a880df02fa1e1c2b14025804e0fbc4af89bd01ee00944c840f7804e09d40a1858701ee28e44d440f7804e3f7a07ac173007604c42c9811e81cb10442048d45086a190a069c0c11ef102de00282a501c902ae16680d70c8d003e06a800f0761009e23580270156099c70380b70df2309401980fb01ee034c15a82ca81a7309454a40ab815611ac0b880ab03e61c3c235863d01e902ae013846b0156034c3178631056a0ecc0a782f51b3e00cc1bc8c7105b60cec787414f8452034e56280ab82de079c013818f0c620bc452580ab137a034c4438b030391034e069814f091a06342c882a30b02156c47f8db881570a040c78a4b03ce009c23581c910c22b0405582d48393097473a40ab85e21234344862f0572357433582370b22142c40c81c91d7a3bac1ab80aa8503063c114c0270c5e0dca0c7c46b058207ca0a7c66b135904060c78d5d0d122a8c4f4409192ea02444b2402782de053c013808b0c7a2b1415a82f514b204020b8c58702e20b020a7c16f004e11ac1608fdd149503d61bf83f709a603d407b814f0769009e013816e82033904080895e804f07cc045846b056a009c1d941fd86ca11220c7ca251aba27b2007c00f1b060caa0c6c9b5135a1b3c4db407f82c2190a029c13d00a5018e031807e810b1a3429d803b02e60daa032c0f907161a3429d803b02e61d7c3c98e69107e202c11f8551023e10fc04240618a760b3c03080bb023a063409e80650e2611bc14b810d0a221a1c07c84d5065e08a40788269034e063a0c6c10500c314ec01d80bb0c7a11cc15382fb023a164c0c6814105e201841048f3510962124343883b1582325c5d782ef03f9063605d82a702f20bec08e84730c7a14ec01d84d50d1a06341048f3506062214140810d160e0c2407842818a220a02184c38719ba202413481a517260934091418d88e60632181c17921f20822030c11d02f20bc4583806102190bee2398ae10c7a0e6a153c4730e2604f40328329054d0b9612686611a720722170c43d1f690b3606a8caa857701a411d888503fd0a9e673865a85330c94274428d8bfa1b441c086d2851737fc1798ec7045a00ca144c3031bfd0a1601f84988507167c31641cf8b8a073a059c10903a602ca139c0950126007a138c3610b3a2f94148426f8eaa1bc212ac7db088a0f1a116c0d5217904de59f8137044e104a107c6871afa1b441378268841b123421e8c6483ef12341c882c507e5073e181855a83330c0c188832c8233089c08c4083845a12ba032c7130302134a018c5130a1e05fa00dc19900ca00c4394801b010202a4144825b0a1a19a44308ac10106287c803866b035b0c140b2c2f11601020e394866910c22b04434882f00863cd404181650ace1132041ca110ace2852032c0310036020415a819901520a24286808304e61ca43348861158221a4417884f00863cd426a806509ee0aec172835f0bca0596512895300520812041c9eb07b624ca032c5a100c900c60408f35056a00c404180a90331020e0b283b2806300c404140a9958a18c4412403181023cd401880fd03aa02a43188b0082cb10c4098811d022a0824084816518ca123418241658262047408a81db18c9045e4c68055134901967168a2480771594142811703ba0454754803b01f20834235863107620adc27a816e8077045c0ee8115050a00ec0e2820f00ca1a640ea4065850a045c0ee820d022900ee01d811703ba0454032828502ca1a4c60a81ac82cb045c032803b02de19847858ebd0392073c2eb81e91a5900ee032814500761984138403b822e095410483130262051408e81dd1d52045414280bb0ba20a0c343837502120e242b2826906e200ec2188309098612343358887110a2f0c403840905de0d7415d81f7174100ee13484d50d0e0e242b581730aca320c76180f105660a9c17782ff091a19ac68688850352201c41d84090822155421f833d0eda1e1c065803b02c90a0e09880bb022e0954104831303ce0a1408481dd022a083426a82ed01e2082424683891fa5095608b81dd022a0a14107d0c702dd0836412816e83ef144c0bf41bf8a0e0432000c0010749063e25b810882e318c43158dce82d73acc0e7411782de005e142811701f22c44142816b002e0a1438d84cc82d7005c38d84c90276058e1be8032827301ec0ef8342822f042400b8285022e0f3c07741178e36) (ReplayFast.packedGroup 6 0x3aa0bbc71b060a056e056857b05d207cc0be83468147218c4348069105e26744c9899702ee0f4c4cf40978af6028a007c1e700de05bc007806f06ca03e41c581790412120c08a843701e2056c1b68131002e0d9c71080971dda0b740d488730b4e16a444282f9003e1f44119810b02b10d9e1c58483022a04c400b809705c2152416e43658732056a190cd370245003e082806f02de01bc0ad800906da003c13441d783ae0d3439585ed09220a5a13bc2310ac606462208190801f18fc17882eb04ee2cfc190800e82b7056c082436185d62f521a0c217068106fe10380691329056e037815b02dd02ae0558f7882b701bc004826902fe02ec0bc8209022a04241b08131002e00d435f84d5012e221c0ad8bc3037d0d862bd83948393072449d415b82b60374299836082b718fc0ad43638cd221a4430882f158208120cdc33b0336055a1b0c2eb0c7e2bec7ad8b3f01aa105208fcdb7189e047c5ca419990e60602072c2f1060a02a4055819901c90366588813d00a63b1c0198e571e3a036204fc24d027a014c0f4809e86bf19ac152828286bb2b043fa82911c3d0666174819885031cac2f6824104d900e601c828086b700e458d41ed807207b20d1c03903450a3601c828c86b300e42fe42e180720b8205bc039016d09c601c8270816700e40594335807231ca047c039011d0096012833484b7009412d41d78072075a16cc03905b10a4601c8290840b00e4102435580720ff21a9c0390ee90d4601c8aa2869b00e45f64345804a385a1a0c0390dc90cf601c8d4e83eb00940fa433b80720d0219bc03914810ac601282b0866300e41b1432f8072121a194c0391ad909860128260864b00e442b41ef807207ba191c039192d017601c805c863f00e480c431d804a1aea18dc039154d0c6601c8e62861300e45a943038072396217dc0391bf9044601c811085db00e456a42db807229ba167c0391af5056601c8158859b00e46cb42cb80721fa2160c0390f250afe01c8624857300e43c842b380722022153c03918910a9601c8c2e854700e453b42a1804a22c214bc0390da109b601c86d284cf00e4205426580721022131c0390821095e0128a1c849700e436b423380721b52114c025131904560128114843700944b9420f804a24e2103c02513c1080e0128a228403009450a41d3804a28aa0e7c025139d071e01289f083730094119419180721aaa0c5c0390d59060601c86b082e300944ab4167804a26920aac6a302aa0bcc569415585e20c14174832c822f00940d38116829b10c400840a38e36191c304860b06ee028a0a1c039004a2874431886110123e8c08bc1a5022d04be175812e827300e42b884410ee904be0e7841a825b218c034899081d300944dd40a985d605c2024c13b0091029638d81e9027a21740c98133009d028e0ce804e81070dfc296860880ff00e40c5407d807200fc6fe80de80cb069c1b3406180720894228807d06c5015e01c822515be03a40514049844e071a021c16d040d00e602180258072079c0248039004a431c0aa81d2809300e402b804903cd015e0e28038809300e401281d30d26096412b4039804a04b4024803900ae02a201cc12d009200e42358025104a18c431d814c809304b40c080a5028603c4030808b00ca01fc52c8025025a209435b90c70e260bb4024826c80ff04b401281431776209433e871304ca09a417680610246431c10483130d8e085c11d8109091a342436b4065814a050c0788061025a0094097808314b204ec03f4061804a04b43898265028609a40d38bbb218e0824189813103b204f40f4807f09ea018481c823700c901fe012812d104a1c4c35b82a080cb0094096871304ca09a48638209177604c40b9882505da19f436384f5042e0c34084848d00ca136436b88850f7a080403f8202810703e4077817f004a04b441282ed07161c4c1328269177604c436382170272135405d8167004a14a404140a5832204b401280a5027a161c10d84f4814b00940968587014a059a0c8c181025901260128713190a0dd452683390092017c6c8412d804a04140c8810504ce0094107812d0b0206e40ea420f84ce0824082817902fe08a4091803b0262092c08e831304c62ebc10784830639098e44388891786213c7cc88db063d092e31e817f004a098c12584ef04d2120c05d86b3057e146408641b98372009213ac2970261098e31d80250e22161c1314267845200940a187110c76161c1338263020a064427786b305460a9413a8d48854b25d44b6895b127a257439e896a854725344c18a051336283439e8a02845308a408286b303790a5e05d803509aa0192140c4d500ce153a13ad0431ec9099e31d80250e221a541a8426387060092114c22902ab00941c286930cbe1bec12c86eb06b616dc0aa4229828608a40ea424b85da0094388834d16660c6c5b641c79d420a720a1c0250286431c0374155804a431c37d869304b2197c0e386eb02aa17520a1c14300dd08a670180248393022469e4143828602a447341438152092c0548025104a0bb43898265177637840e4808b028502a601288250c6218ec389846b01520ec413682b70451092e01283ef1c061f147f4421983ca054a0f6c5490a96153410c8200839307b424689eb0392265a115c38b18f107262ca81c88453296427a4039804a)))) (q (q (ReplayFast.packedGroup 6 0xdb404180f101f20424091801702fe04c41e58115034a0424246843d02e602842ee810d193200043bf87ab0fee221400c84d900ce092c0e0835b0b5209ca033c4d90212123408a823704860904033833305ee0ce41328121101a21f4888818080cf09cc12a85f08033045421e81730582202c43c82950302089411185b10b121e6441b87410a4600643a94001887a06943f88add100e0acc0c0829504ca089411181290002019a041c261027a1c6c11582c304d6332c6f78c99086211fc04183cd114625940d280a300c21eac442829703ae08c416f854905c1020e115896313a6069405188850cd61644041856505be152418140a395ba201c1598c050a86099204fc03503b207ec007801d06da012c021803500b6397c115809f058604540b980f104d203e408481230262087411d843d091a341c36d409f9cbe08ac64c801108fe10c404f811502e603c413480f90246005c098821d00d208ec0c086db110a136c43982cd04961eec3e881ec813f0984135809f079a265c15d8964813f258c15d8994810f14940e6404b809601b601a81fa80d706fc4b1404b803a012c01a81d88097078402580e6806b003c00e808103e60204292802315550076035816f00d60074021800f021201b407c80c7001b0764299837f0e3603c40088c99001a0944090803517f61824016820a806b09447bc400d99320044299837f02120e44104848d0e3602ec04b8339026200ec01a80ff06ae2cfc01682e301e60ab4006888511e6092a006c11501f210f43f88add001a0e940d7818080f312f414b406d803a003c056806c80d701ac6e1807900d7003c03580ea80f70f5c4e8406b80d60b0c035801d001e01b60f9871b013e220c06c406b801e02b4130800f015a0074021806b0bee003c128871b03f201b4051886315ba338474182170aca09e46448bfa80db02b438d89d30156251c246857b0a2e09e42c8831e80d702b42fb8533012e02b416b871b03f201ac051886310d2218456e882f15823a0c2b280870cd627ac102894880d707e4055401d80d605bc0358269022a03c403487f70f56069c05d8209003a010c007813500da0434084848d07220b141e381f3011201ea036c1350e3609a408a80f100d21eac0d380bb015a03e408483cf01de004464c8125024e05fc320812303d202e414d80fd037101ae035800f00da370a035c00f00d603ae7e780ad11cd01ae007806b033a02b452f406b803a003c03580eb04c204ec10e81a7026a1c6c1bf901709a210c40ec847f024a0cc415d807304d607a405c40eb815a03b405680bd80d2218c075406b884602b46b9401d803a09a40b7800f008603c4035810d022a01a43fb87ab034e02ec1048109091a0e4416283c703e6022409e807b82fe220c05e81e90c82048a035c115043a069c05d82090a6602b407c843d02de025c098803b006a09d426a8404803b00740b181cf00f6003c588806a82c70074035800f02c625841f18b1112c5058e00e806b001e10c46df8b110479007600780ad04c2003c056801d0339036e1e68962803b003c056801d11cd00861e689e2803b003c056806b0862010c0fd80ad0a661c6c04b81d9193211fc19c8ccb01fe159460288731582313c01083fb003a2672035c043001e01ac06d415b87ae073a06dcdc303e61c6c06d837706720d1a09dd0a100d2218c0be8c1e80f70f8c103406b80d601e6007806d815a07ea035c00f015a00440ec4043801e01ac03d806d008605ba036c07b001e01b40b6831500f205ba036c07b01e209a4035800f00da01ac2dd807b022a03c403487ab0412149409d80ef064206ac084413b80f60434035800f0466038c084406d8b76045413480690f56082429281091a6e048c0d580ef01ca05ba021c0430e3614942dd806d0276056a036c71b0a4a16ec036815b967e058c304406d8e360c2c113819300d901ee007806b00f6056c0f9808103b1056e0ad82c3046718fc15782f1060a3b7c1da415b810207ea03dc07b02b60b0a03dc08100f607ca0a6c0691ae501ee18282f10e3614941a380cd062a3232035c07b02de01ac03d80f9001e04240ad80c6828b06941ce407b80d6239c035807b03f5028e60f83cd1d6901ee03585f700f6028c0a281f901d621a4430882f15820534102817793920f5c4f5414d82ee369a0a2c06b02b6003a055c94713b6145c1b140a38af60a2475080aa80f701ac007823301e203e4134816f028a045410e81a70176028c0848131002e0e2426a81ef068621e403d8181029a03ba119c06b058601ac007815b03f506764b183cd12c9056e0ec80e582da0042051c71b0a660dfc04b8135062a05b4267406b80d605bc03589bd00d6003c05180e5015a03ac0fc89b302b605f628b81778a2a25120adc861158221a44178da7040a26d2096c0230c650396178863f01ca03745ee40a380d6003c05680eb12be04b4074406b801e0c14056871b00d6028c134811501e2082405d810d021201a4162882b02fe14645d0815b0261028e00780ad014603b60e783d7038d028e00780ad00d6028c52f40a987ae2582051c0ad01d6218c03489a702ee028a035c0ad11060bc431f82eb00d6029606e863280d71c6c175806b060a0bc4054804f033a0124052824d0c7e00cc15b8d47077101ae18282f106220cb417f806a81d719a4076824f07ae) (q (ReplayFast.packedGroup 6 0x253c43488610a3a213c560831f0522317424b873b02f605d42f3903d0aca283c021c2890ac2013c17980d7082900762c88c43200d004601a81f9002e01bc1f7850f1486218c434886115ba2c54403882f15822974176801102720cd402980430016158c2c480750fc601b41c882c7042601fc18d82b300b6007438f8f27130e09f4317826b04a60464644401d8016162410985c70eca15f43e383ef127e016400e809300c62d02036ca4310c62b74176850f02720cd458a800b0b1207e4029886114ba0fbc4f9897f034a0cf41cb831b00da27ac82b81030b12001c0d285c70eca15f43e3876707de00745a08b630132018e031833f0491002e0058b41113101d6008806f006a005c0fc80530b22164c03683910086290c4318add066a143c09c82ed10c229741f7857d0b12166c03a82531886261c4a881a50e3e0aca03ac98f12b2025453a406d93e627ac1298c42808712cc0fc80531486218c56e83350a1e04e417688610fea21a4417884f100e06ec126805513e622cc1c8857d0ac616243e387870fc6256402182c70426001c18d816900b6091c036848b0cf606540a3818880db0e44459850f07de0f5c03382c907b607241e340678cf6065406f405b872200f424780c505fa098a029ca4310c62b7419a850f02720bb44308ac110d220bc4038b1507de000c2cb8351111a354c14b8113114615f42b185890cf61db43f1835503060e5c108862109ae06c40da82fd0d520c22008c141002227cc0298020808716446218fe68023005c5218861158221a44178863162a2b7401a81f900de12cc1f780030b2e0d4414b823708fe010c0dd81a51562016c033812b0022274a02dc2f1060a055458081768087165c434882f10c62c5456e81f90966016c033804304be228a021c86115820fbc2cb8297022621a4417886315ba143c021805d00ae274c31081a9059e0b1c0af404390c22b042cb82970226218c56e82ed10d220bc4278043009615f44e98571059e0d5439d40438b2e0a5c08987c7008609140c1875100f9019e176850f128e22544a4805d066e0b1c02c405b805e0bc41828b0103e501662c482130185014e0a0806f05e20c1458082d480230d442878597063e044c521886315ba0bb44308ac110d220bc4278b15066e017402981a504822ac423e801102920cea029c8990086012e176833700ba15f2021c1130f8e20541428244806b005c03783ef000200d444b81a1045e25ac4ba895d183e36f41a8872710c6218418f823f15ba2b044b284950526258c01dc2f1060a2c040544035802e01bc1f78f1110c6218458a806914ba2d244ce8941132e00d472f8977006f05247f8812b011a389201ac997096606ec01a8d8f07b6248a01ac3ef0a1e290c431886910c22b7458a8069109e20bc56082ed1692265c4d382910b2e0d4418f84970e760bec0c1821109fa1884162805701bd004628783ef0b2e382c008403383f205d4621873b0b220a8a017c63f02820bc417581190162029200bc0011b6a0004508896f0e5211b44308a5d002e07e44a98863115a0fbc0178a250282363c4c481a502923fc44f6833d1c4a04ac049810f030a001c3e48248805f0004508896f0e5211b44308a5d158221a44178737002e07e44a9851700de081450c802f131205241de811b069a066a017c13d049a02c44f68de1044e3b1c1eb880108d2041c4e580a7194a2bc2016c497047e07fa00ec58900ea001a00bca111342254c28b81b6802315f4396828d0bd5003e1268c42801b03dc20a400983ca0d2c07840018002002404581d1010d002600080090342063c006800903420004045801702a61ca41a5400d8002022c004805900aa06840a08729022a019405d8179026200ec134843709aa08740c081c5021221e41c882c08013000400780f1003a003c0788001061e003c084800103a2002400688830022038c0864011827a014c76f80be801b000404581d10012003c08480bb01e2045479a80ad002203e42188389001a09a410e802d026200ec26a8fa3033100b62998c99002204f404b809b039602e47ad8f50801b0024056800f1e6a0034072400f801e259400480db015a02a2004c00100de03c400e806f01e2000418781bd00de3cd4000808b03a20024134824d026e28e4082401d81de077c0bf400f8e520006000802f038a0074007816e803b0004017806f003a071c1eb81cf015a098200ec01d001e07ea00ec06f015a07cc0378001003a008c01b401d80de00040d080ad017a35ca00cc141038e095c100839109aa050a007c0010342003c00c8109024600b401781410722016409880650176178c3d5801d01de05140bf401d817601640988141003a0eb4086402d805a0e64082402d828204540bc843700b200ec098806501761354059401980de000400c81d90586007609e870506fe004464c8b45005a12845eb85ef2131006603780ad03e601bc0008aad019a014c1d7878f027a18fc38285ef053a4214019400f8002003c00c810901f20f3c077801702090066000800f00de076400bc28703d204f413f8bd6801f000402c80550342050400b800f022a02ec0848065026200ec134839109aa087415c88730315005e0178000801f000403780ad03e609643828053075e0a7a000c1e700da00d402d803503b2027c0258043006a08ac00e84eb001e) (ReplayFast.packedGroup 6 0x21e4443886700960a4403340358f5a2f0c71281f109f90036175800c804f0c1c013402d8002000c08e80bb006203c4104801301f2007c13481090b2e05cc08a8887110a1e845e18add058e0bb402e8337051e162410981b3079e085c05880ee804f160c07d401f821202ec0b98115034e01a410e8885005a347c148829310f21e840f781b309ae01dc00f401b822a10f4104829703ea221410b88071e1203040ac401380060824000801501e20424013817f005e03bc009801b04f5004e00180ef04f6000c077802701760004104811d01e206b4446848d110e1eb400981450245004e0018001056a1a8c104811d0176165c126801308620ecc7068f78805f0004001811d017600c40bf81090b2e03c40b98115005e22341c8848d110a2b74403883b05da0cd401b810d006a07740988ce5035200e201bc88d110e2f0c2cb82c503ee13f404481491a7a048a01ac6a305ea20042b090a305de3a8406980468057000c013c00103a9005600a810480430f24084401d9002089c11640158732005200bc6a3044e295200ac00302f20004104811d01e205cc08a80bb1e6a165c0bf803103aa04240ed83d1173e0434443888511120f243d68bc315ba213c07c82c705ce0bb409f85630b120e4c1098ce5058204c438f86a30246002e0058013800641bc0fa400b886210dc0b2400380160134394800304c20054001c003001601bc58b869f116a05040008017003a218c009401d80022b74035843d0f29005e001800b00de2c5c34f804d0002020412e8669029a218a005c00b04c2002c00ac1c7000602040ad400b80761ca400581d90016000c04081f2801700041f780350016225c4b7897512ca24f42468b430a3a0c7c43087271b4a2b04194895c8017002c4f98021001627cc001808100f5002e01a8003000200f4013801d0102004c431886115ba2c5456082ed066a002c13580170056005200ec00104ba0072013c3ef000200a401a80030cc200fc009886310c22b74560803701622dec10b8ec719c2062c0138565060100de00083ef005200da01fc1e900de000c040888302660b946b9403d800600044f6803d01020f5c4e54035806a00ee4b280a912ca000c04080da806b01bc0018001006a28944f98959168614740db8863134e2c5400c898f007e008201ac03b006a0b0c000825d0cd2218c58a823500de00fe31f82f1060a053c1da4035807e00ec001800107de0204009886310d2218456e8b15109e2b0452e82ed001609ac0d2834d06b200d402182910cf6012c4a3851d00ae15f418685711d8e0d4c18b85e50b220b4c5f1822d1001010e000801310c22b041f78a5d069a21a4427886315ba00544e9804b05060a342f285650516096a01ac00107de00d4598403f80de00046d582eb007a18fc178812c807b00046f0403b87de00040148003003200de5988d73006b00041f7808105a100660f48018806738ac1b4402b8cd60d7c2ef81910af9007611a8017834a0fbc334805710c6218456e8b1515822974176800b06b20d3400b40198cc22af200bcd530272067a008c14907de218c430812b056629742cc83490385000e00080030406080410d8017041e078c521886114ba05c400c801100aa08a40a482b08023004400cc00302e2000410182010436005c10781e31486218452e806f07de0c7400c81c7069e051411440178002000c101820104360a841f7872902e23c444308a5d002e07e400e8055022e08a401b81c6803b005c008c1f90002000c101821b0e523c444308ac110d220bc0b882010a1e0a841a281d3063e0a8c08981c7091a0a44095811f002208a200bc0010006080c10d87291e2205c410082a102ce0c740d38d8f04523fc411c81c7064a04ac2cc80508023007412b40038022000c394896a80070044045801700de00ac0d08975000625b4019824d0d4625941ed83d7079a247c4b08963027a0bd40d680b11d8e0464628857f042a048419c403380de00ac0d08001002e25d4001896d1b7a225c287801112ba259410c819d007602442468391110e22141eb8bc315ba201c4b082c7043e0bd440080330862110458086430c62441402340338442099c064868480571ca4008c001002206841178975183e21845608091002225ac00b81a112ea0d44000822f1b7a0c7c0898c1f000625b444b803512ca125400e809d12b500763518861158208dc0fc81bb00661cec1aa85650085004601a81f9002e0fbc00888a913d200741c8804f142e01544c281a51e22253c431886910c214741de880705661cdc52e87f50272015c01587dd007a00fc2458058807f22a401587dd007a171c3e587730b120e4402d803f04922e3c04980cb01c2098a02dc94f0a3a01666ac814b032a055a01ec39107de00f42478095078e0f5c222404f803a00444f48017091a013c74a831e809f007400889e9091a1b341c888a9006a07e400b83ef0002167c2ce8f11129e218c430851d15ba201c56087f502720bb419a81010056356408787dd06320f5c05b835c803b00444f48035002e01bc0008141015e00744c280dd034a0164788894f10c214741de82d915820a441528d59079a013c4ec90070c7e0bc45ee405980c2015c4ec81ad1791013e0008571079a27641788305160231ac0fe89c6803b0044057803505d627a40fc8017000206ec126801d1e22))) (q (ReplayFast.packedGroup 5 0x3c408a8005081a0502006c003000a001c0848b1104fa18bc580810d07b2008c0774007800a0504001811502f210dc00080bb01e204241c8800703ba04c403284d50605001e0038003000a05e40a08115086e094c0788055024606941a08c88800f00140a08003022a05e421b80f11b7e09a2002c1e70002000c104811d01e205cc08a800d09d6001c0158109091a001407c820d02621a8c0078123034a00740308012801f000c1048001022a047410681310d4612341268d3100350016003800304120424246817f00560034000811d01e205cc08a8081021a147c00a866b110e22143d68add05da0cd400281dd026209c462c8277032a17b40f980190246069404a824303810016001811501e20424335888515ba0cd4000811d05da201c44387f901020434246839103f213ac29d800f024606941608005006a39aa002c39102e6045422085630eda1d7400282bd05560f1c13180950195003e3518661049a003c0b585bc802b0034040888300060824015801500021644189800f002e07cc5f190bd10023c7472b40138a7610f41c584eb00f20a5c2b88573110e22142d882c1100e004a00ec1a5087a0e2c2ce859f0b2a164404787ab110a04441418041009621e443982c10fa2004e13282ab0ead001e001801f01f205fc084800d00020824009802b03f204c408e80f1022a001c24b84950066048c0d282d900c20072019c2eb0cc2093400c866c800f000c084801f01f20e240008209002600ac0fc8131023a03c40b98115175e3194443888508a2113c3d68add05da31b42b18589042e1db41b08123034a0b341d18007012601c40e0810b019d007e001817f002a0034000820900260c4c01582eb026212cc08e8173022a0e7c040863f05e20c14086801f08fe0cac19680d51fae00cc7069073077100ce09e84ca803f147c5d78c6505522214444819715ba213c0198c6c803b06940b981150cf61dbc02580cf10f221fc166827304dd004e006802b005a3b1c00e8289025e3a840ae400d8002000c104811d01e2045405d8597002603e40848389003e09a4006888d041a123421e8885026201e440380358d4615948828264801b000c00980f902120034063402d8b06061a006c00301e2000408e8209002603e400f81090176165c08a800d03ba04c401a8123005a05fc0188291052e09b408f84970e762f0c0ca884d031900d605d84d502120e240b98115034a018467281ef060634344428879089e125c24a828105da158a006c2d7000603c4000811d0412004c07c801f04d2042405d8597002a12cc0b9811502fe00c4013800d024606940a482d900c20cbc1218035109a) (q (ReplayFast.packedGroup 4 0x87441581c502120e4443b8fa3057e0b0416581a3021a21cc3e1883d02c206041918045086210f42218c2101f203d404282b50766043c039874c801b000c002800b1e6a0004001820901760014045811d022a00340868511021205fc0ea80370162085c763802d03ba04c47ff8c60801b001c09e80030176000408e82090b2e3cd4002808b022a05fc01881d50162042401782171d8e03e420b800706f2000c05d8001023a08242cb8005022a0c1c01384cb03ba04c423f82a702a23aaa003c1bd000e02040824007800e001404581d11c91001e00180bb02f23cd4003802101f1001e0008003023a08242cb8179000a022c07881150212076c1e88b9f021a22140348269049a001c21b83911ac5001e001811501e208240848b9f110a01a413482eb000d002e004817e800f0014045800300160452002c00500060004003800d022a2c5c34f8269116a077408a890b01e100360828399000f071400180bb000a0504000811d01e204241c8800f00aa048c0d2800702620b6c0bf4007800e001400782530e0e000413e8627001a076409e8dcb17ae017c009829d01a2089c76388010531004e09e870702822f5c02f80b5099a39cc02483270049003e0028141000602ec084839101e20454134800f02621354201400f800609a400680f90006) (ReplayFast.packedGroup 3 0x9000607ec00180010102370a000c009000a06840018001136e001c0f589b3148625e40d28141113a26b41c880111285001e0038009800605ba003c0050002000c0d080e9199226dc4d98a4310c601a402a8990800b000c0b78003137a001400181fa800b000c07480051e6a000400180291992001c4d989b70012014c0d640098006370a003c00300de05ba002c95f0007000c002808b000e05fc6c78008800f0014001800b0006079c0008007000a022c00c81d4800f001c002808b0002000c08e80f1022a02ec0068141069e01540ee813100ca09a426a859300d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313253 : (runProg 6 (evenMask 217) (s2313253,get4 s2313253 0) p2313253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h58 h64 h81 h82 h107 h114
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u83 := (R u82 (R u81 (R u65 Z821 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z824 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z826 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z828 65) 81) 82)
  have u18 := (R u82 Z845 82)
  have u84 := (R u114 (R u82 (R u81 Z875 81) 82) 114)
  have u86 := (R u114 (R u82 (R u81 Z878 81) 82) 114)
  have u90 := (R u114 (R u82 (R u81 Z880 81) 82) 114)
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2313253 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3727,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1450,Z4139,Z1450,Z1450⟩,Z2283,Z2901⟩,⟨⟨Z460,Z3880,Z460,Z460⟩,Z1620,Z2383,(R u57 Z3110 57)⟩,⟨⟨Z682,Z3999,Z682,Z682⟩,Z1881,(R Z2641 u113 113),Z3297⟩,⟨⟨(R u7 Z1126 7),Z4068,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z2059,(R u114 Z2784 114),Z3510⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3765,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1491,Z4162,Z1491,Z1491⟩,Z2317,(R u57 Z2927 57)⟩,⟨⟨Z527,Z3917,Z527,Z527⟩,Z1639,Z2416,(R u121 Z3148 121)⟩,⟨⟨(R u71 Z727 71),Z4017,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u70 Z1940 70),Z2667,Z3314⟩,⟨⟨(R (R Z1212 u84 84) u86 86),Z4086,(R (R Z1212 u84 84) u86 86),(R (R Z1212 u84 84) u86 86)⟩,Z2124,Z2817,Z3566⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3816,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1552,Z2337,Z2999⟩,⟨⟨Z580,(R Z3953 u32 32),Z580,Z580⟩,Z1751,Z2463,Z3205⟩,⟨⟨Z789,(R Z4034 u84 84),Z789,Z789⟩,(R u7 Z1976 7),Z2704,Z3353⟩,⟨⟨Z1345,(R Z4103 u107 107),Z1345,Z1345⟩,Z2183,Z2841,Z3595⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3858,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1572,Z2361,(R u121 Z3040 121)⟩,⟨⟨(R u6 Z638 6),(R Z3983 u90 90),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1837,(R u114 (R u82 Z2582 82) 114),Z3251⟩,⟨⟨Z1013,(R Z4051 u90 90),Z1013,Z1013⟩,Z2017,(R (R Z2751 u85 85) u113 113),Z3413⟩,⟨⟨Z1390,Z4121,Z1390,Z1390⟩,(R u44 Z2236 44),Z2863,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3735,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1457,Z4144,Z1457,Z1457⟩,Z2297,Z2906⟩,⟨⟨Z474,Z3884,Z474,Z474⟩,Z1624,Z2392,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z697 7),Z4005,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1901 u69 69) u97 97),(R Z2645 u83 83),Z3301⟩,⟨⟨Z1132,Z4073,Z1132,Z1132⟩,(R u57 Z2067 57),(R u114 Z2791 114),Z3519⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3784,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1511,Z4166,Z1511,Z1511⟩,Z2325,(R u121 Z2931 121)⟩,⟨⟨Z556,Z3927,Z556,Z556⟩,(R u1 Z1656 1),(R Z2429 u107 107),Z3178⟩,⟨⟨Z735,Z4021,Z735,Z735⟩,(R u70 Z1947 70),(R u114 Z2676 114),Z3318⟩,⟨⟨(R u57 Z1226 57),(R Z4090 u32 32),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2150,Z2821,Z3572⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3826,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1558 u32 32),Z2342,(R u57 Z3003 57)⟩,⟨⟨Z599,Z3961,Z599,Z599⟩,Z1763,(R Z2482 u108 108),Z3209⟩,⟨⟨Z907,(R (R Z4038 u84 84) u107 107),Z907,Z907⟩,(R u71 Z1988 71),Z2712,Z3376⟩,⟨⟨(R (R Z1370 u83 83) u89 89),Z4108,(R (R Z1370 u83 83) u89 89),(R (R Z1370 u83 83) u89 89)⟩,(R u44 Z2224 44),Z2846,Z3609⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3862,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1578,Z2366,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u6 Z651 6),Z3987,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1849 u108 108),(R u114 (R Z2588 u113 113) 114),Z3258⟩,⟨⟨(R (R Z1029 u5 5) u17 17),(R Z4055 u90 90),(R (R Z1029 u5 5) u17 17),(R (R Z1029 u5 5) u17 17)⟩,Z2028,Z2756,Z3427⟩,⟨⟨Z1407,(R Z4126 u107 107),Z1407,Z1407⟩,(R u44 Z2240 44),(R Z2883 u64 64),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3746,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1478 u85 85),Z4154,(R Z1478 u85 85),(R Z1478 u85 85)⟩,Z2302,Z2910⟩,⟨⟨Z487,Z3900,Z487,Z487⟩,Z1628,Z2396,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z704 7),Z4009,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u6 Z1914 6),Z2653,Z3305⟩,⟨⟨(R (R Z1158 u83 83) u85 85),(R Z4077 u32 32),(R (R Z1158 u83 83) u85 85),(R (R Z1158 u83 83) u85 85)⟩,(R u57 Z2076 57),Z2806,Z3534⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3791,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1529 u86 86) u90 90),Z2329,(R u121 Z2940 121)⟩,⟨⟨Z567,Z3935,Z567,Z567⟩,Z1730,(R Z2434 u107 107),(R Z3183 u58 58)⟩,⟨⟨Z771,Z4026,Z771,Z771⟩,Z1952,(R u114 Z2684 114),Z3328⟩,⟨⟨(R (R Z1291 u18 18) u58 58),(R Z4094 u32 32),(R (R Z1291 u18 18) u58 58),(R (R Z1291 u18 18) u58 58)⟩,(R Z2164 u108 108),Z2833,Z3578⟩⟩,⟨⟨⟨Z315,Z3830,Z315,Z315⟩,Z1563,Z2348,(R u57 Z3013 57)⟩,⟨⟨Z609,Z3971,Z609,Z609⟩,(R (R (R Z1794 u67 67) u97 97) u107 107),(R Z2486 u108 108),(R Z3232 u64 64)⟩,⟨⟨Z956,(R Z4043 u84 84),Z956,Z956⟩,(R u71 Z1997 71),Z2722,Z3384⟩,⟨⟨Z1375,Z4112,Z1375,Z1375⟩,(R u44 Z2228 44),Z2853,Z3620⟩⟩,⟨⟨⟨Z391,Z3868,Z391,Z391⟩,Z1583,Z2371,(R Z3099 u108 108)⟩,⟨⟨(R u70 Z667 70),Z3991,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1858,Z2607,Z3262⟩,⟨⟨(R u6 Z1077 6),(R Z4060 u90 90),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z2039,Z2767,Z3445⟩,⟨⟨(R (R Z1422 u84 84) u90 90),(R Z4130 u107 107),(R (R Z1422 u84 84) u90 90),(R (R Z1422 u84 84) u90 90)⟩,(R u44 Z2245 44),Z2887,Z3708⟩⟩⟩,⟨⟨⟨⟨Z163,Z3756,Z163,Z163⟩,⟨Z1486,Z4158,Z1486,Z1486⟩,Z2309,(R u57 Z2922 57)⟩,⟨⟨Z496,Z3909,Z496,Z496⟩,Z1635,Z2404,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z720 71),Z4013,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u6 Z1921 6),Z2657,Z3309⟩,⟨⟨(R Z1184 u32 32),Z4081,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u57 Z2083 57),Z2812,Z3550⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3801,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1546,Z2333,(R u121 Z2975 121)⟩,⟨⟨(R Z576 u108 108),(R Z3945 u84 84),(R Z576 u108 108),(R Z576 u108 108)⟩,(R (R Z1741 u66 66) u97 97),(R u44 Z2440 44),Z3194⟩,⟨⟨Z778,Z4030,Z778,Z778⟩,(R u7 Z1967 7),(R Z2698 u84 84),Z3339⟩,⟨⟨(R (R Z1295 u18 18) u58 58),(R Z4099 u32 32),(R (R Z1295 u18 18) u58 58),(R (R Z1295 u18 18) u58 58)⟩,Z2168,Z2837,Z3583⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3839,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1567,Z2357,(R u121 Z3027 121)⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3979,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,(R u44 Z1804 44),(R u57 Z2505 57),Z3242⟩,⟨⟨(R Z974 u18 18),(R Z4047 u84 84),(R Z974 u18 18),(R Z974 u18 18)⟩,(R u71 Z2003 71),Z2729,Z3390⟩,⟨⟨Z1383,Z4117,Z1383,Z1383⟩,(R u44 Z2232 44),Z2857,Z3644⟩⟩,⟨⟨⟨Z433,Z3876,Z433,Z433⟩,Z1615,Z2379,(R Z3103 u108 108)⟩,⟨⟨(R u70 Z674 70),(R Z3995 u107 107),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1869,Z2616,Z3293⟩,⟨⟨(R u7 Z1116 7),(R Z4064 u32 32),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z2048,(R Z2779 u50 50),Z3501⟩,⟨⟨Z1428,Z4135,Z1428,Z1428⟩,Z2276,Z2891,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3729,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1451,Z4141,Z1451,Z1451⟩,Z2285,Z2902⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z3881,(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,Z1621,Z2385,(R u57 Z3111 57)⟩,⟨⟨Z686,Z4000,Z686,Z686⟩,Z1886,(R (R Z2642 u83 83) u113 113),Z3298⟩,⟨⟨(R u7 Z1127 7),Z4069,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z2060,(R u114 Z2785 114),Z3512⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3767,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1499,Z4163,Z1499,Z1499⟩,Z2320,(R u57 Z2928 57)⟩,⟨⟨(R u44 Z543 44),(R Z3919 u107 107),(R u44 Z543 44),(R u44 Z543 44)⟩,(R u1 Z1650 1),Z2418,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z729 71),Z4018,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u70 Z1941 70),(R Z2668 u50 50),Z3315⟩,⟨⟨(R (R Z1215 u84 84) u86 86),Z4087,(R (R Z1215 u84 84) u86 86),(R (R Z1215 u84 84) u86 86)⟩,(R u44 Z2130 44),Z2818,Z3568⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3817,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1553,Z2339,(R u57 Z3000 57)⟩,⟨⟨Z590,Z3955,Z590,Z590⟩,Z1752,Z2464,Z3206⟩,⟨⟨Z790,(R (R Z4035 u32 32) u84 84),Z790,Z790⟩,(R u7 Z1977 7),Z2706,Z3372⟩,⟨⟨Z1346,Z4104,Z1346,Z1346⟩,Z2185,Z2843,Z3596⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3859,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1573,Z2362,(R Z3050 u107 107)⟩,⟨⟨(R u6 Z641 6),(R Z3984 u90 90),(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1846 u108 108),(R u114 (R u82 Z2583 82) 114),Z3253⟩,⟨⟨Z1019,(R Z4052 u90 90),Z1019,Z1019⟩,Z2019,(R (R Z2752 u85 85) u113 113),Z3415⟩,⟨⟨Z1391,Z4122,Z1391,Z1391⟩,(R u44 Z2237 44),Z2865,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3737,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z1475 u85 85) u89 89),Z4145,(R (R Z1475 u85 85) u89 89),(R (R Z1475 u85 85) u89 89)⟩,Z2299,Z2907⟩,⟨⟨Z477,Z3885,Z477,Z477⟩,Z1625,Z2393,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z700 7),Z4006,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1904 u69 69) u97 97),(R (R Z2646 u83 83) u113 113),Z3302⟩,⟨⟨(R u71 Z1144 71),Z4074,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u57 Z2070 57),Z2793,Z3521⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3786,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1517,Z4167,Z1517,Z1517⟩,Z2326,(R u121 Z2933 121)⟩,⟨⟨Z559,Z3929,Z559,Z559⟩,(R u1 Z1659 1),(R Z2430 u107 107),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z739,(R Z4022 u107 107),Z739,Z739⟩,(R u70 Z1949 70),Z2678,Z3319⟩,⟨⟨(R u57 Z1229 57),(R Z4091 u32 32),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z2152,Z2823,Z3574⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3827,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1559 u32 32),Z2343,(R u57 Z3010 57)⟩,⟨⟨(R Z601 u5 5),Z3963,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1768,(R Z2483 u108 108),Z3210⟩,⟨⟨Z916,(R Z4039 u84 84),Z916,Z916⟩,(R u71 Z1991 71),Z2713,Z3378⟩,⟨⟨(R Z1371 u89 89),Z4109,(R Z1371 u89 89),(R Z1371 u89 89)⟩,(R u44 Z2225 44),Z2847,Z3610⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3863,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1579,Z2367,Z3083⟩,⟨⟨(R u6 Z653 6),Z3988,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1850 u108 108),Z2594,Z3259⟩,⟨⟨(R u6 Z1065 6),(R Z4057 u90 90),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z2033,Z2757,Z3437⟩,⟨⟨Z1408,(R Z4127 u107 107),Z1408,Z1408⟩,(R u44 Z2241 44),(R Z2884 u64 64),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3749,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1479 u85 85) u89 89),Z4155,(R (R Z1479 u85 85) u89 89),(R (R Z1479 u85 85) u89 89)⟩,Z2304,Z2911⟩,⟨⟨Z490,Z3903,Z490,Z490⟩,Z1629,Z2398,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z706 7),Z4010,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u6 Z1915 6),Z2654,Z3306⟩,⟨⟨Z1163,Z4078,Z1163,Z1163⟩,(R u57 Z2078 57),Z2807,Z3540⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),Z3792,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86)⟩,(R (R Z1532 u86 86) u90 90),Z2330,(R u121 (R (R Z2945 u89 89) u113 113) 121)⟩,⟨⟨Z570,Z3937,Z570,Z570⟩,(R u114 Z1731 114),Z2435,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z772,Z4027,Z772,Z772⟩,Z1958,(R u114 Z2685 114),Z3331⟩,⟨⟨(R Z1292 u58 58),(R Z4096 u32 32),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z2165 u108 108),Z2834,Z3579⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3833,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1564,Z2351,(R u57 Z3014 57)⟩,⟨⟨Z610,Z3973,Z610,Z610⟩,(R (R (R Z1796 u67 67) u97 97) u107 107),(R Z2487 u108 108),(R Z3233 u64 64)⟩,⟨⟨Z969,(R Z4044 u84 84),Z969,Z969⟩,(R u71 Z1999 71),Z2725,Z3385⟩,⟨⟨Z1377,(R Z4113 u107 107),Z1377,Z1377⟩,(R u44 Z2229 44),Z2854,Z3633⟩⟩,⟨⟨⟨Z421,Z3873,Z421,Z421⟩,Z1584,Z2372,Z3100⟩,⟨⟨(R u70 Z668 70),Z3992,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1860,Z2610,Z3263⟩,⟨⟨(R Z1079 u18 18),(R Z4061 u90 90),(R Z1079 u18 18),(R Z1079 u18 18)⟩,Z2040,Z2768,Z3446⟩,⟨⟨(R (R Z1423 u84 84) u90 90),(R Z4131 u107 107),(R (R Z1423 u84 84) u90 90),(R (R Z1423 u84 84) u90 90)⟩,(R u44 Z2247 44),Z2888,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z3757,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,⟨Z1487,Z4159,Z1487,Z1487⟩,Z2311,(R u57 Z2923 57)⟩,⟨⟨Z506,Z3911,Z506,Z506⟩,Z1636,Z2410,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z721 71),Z4014,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u6 Z1925 6),Z2664,Z3310⟩,⟨⟨(R Z1187 u32 32),Z4082,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u121 Z2096 121),Z2813,Z3551⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3803,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1547,Z2334,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R Z577 u108 108),(R Z3947 u90 90),(R Z577 u108 108),(R Z577 u108 108)⟩,Z1746,(R u44 Z2446 44),Z3198⟩,⟨⟨Z781,Z4031,Z781,Z781⟩,(R u7 Z1968 7),Z2700,Z3341⟩,⟨⟨Z1322,(R Z4100 u32 32),Z1322,Z1322⟩,(R Z2169 u108 108),Z2838,Z3589⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3840,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1569,Z2358,(R u121 Z3029 121)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3980,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R u44 Z1817 44),(R (R Z2511 u17 17) u50 50),Z3244⟩,⟨⟨(R Z975 u18 18),(R Z4048 u90 90),(R Z975 u18 18),(R Z975 u18 18)⟩,(R u71 Z2004 71),(R Z2747 u113 113),Z3403⟩,⟨⟨Z1384,Z4118,Z1384,Z1384⟩,(R u44 Z2233 44),Z2858,Z3645⟩⟩,⟨⟨⟨Z437,Z3877,Z437,Z437⟩,Z1616,Z2380,(R Z3104 u108 108)⟩,⟨⟨(R u70 Z676 70),(R Z3996 u107 107),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1874 u5 5),Z2618,Z3294⟩,⟨⟨(R u7 Z1118 7),Z4065,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z2049,(R u114 Z2780 114),Z3505⟩,⟨⟨Z1430,Z4136,Z1430,Z1430⟩,Z2278,Z2895,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3732,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1453,Z4142,Z1453,Z1453⟩,Z2287,Z2903⟩,⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),Z3882,(R (R (R Z471 u66 66) u73 73) u90 90),(R (R (R Z471 u66 66) u73 73) u90 90)⟩,Z1622,Z2388,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z691 7),Z4003,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1892,(R (R Z2643 u83 83) u113 113),Z3299⟩,⟨⟨(R u7 Z1129 7),Z4071,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z2061,Z2787,Z3515⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3771,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1500,Z4164,Z1500,Z1500⟩,Z2323,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z548,Z3921,Z548,Z548⟩,(R u1 Z1653 1),Z2422,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z730 71),(R Z4019 u32 32),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u70 Z1944 70),(R u114 Z2674 114),Z3316⟩,⟨⟨(R u57 Z1220 57),Z4088,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z2142 u58 58),Z2819,Z3569⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3823,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1555 u32 32),Z2340,(R u57 Z3001 57)⟩,⟨⟨Z593,Z3957,Z593,Z593⟩,Z1754,Z2469,Z3207⟩,⟨⟨Z903,(R Z4036 u84 84),Z903,Z903⟩,(R u7 Z1978 7),Z2707,Z3373⟩,⟨⟨Z1348,Z4105,Z1348,Z1348⟩,Z2188,Z2844,Z3606⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3860,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1575,Z2363,Z3052⟩,⟨⟨(R u6 Z642 6),Z3985,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1847 u108 108),(R u114 (R u82 Z2586 82) 114),Z3254⟩,⟨⟨(R (R Z1025 u5 5) u17 17),(R (R Z4053 u90 90) u107 107),(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,Z2023,Z2753,Z3417⟩,⟨⟨Z1395,(R Z4123 u107 107),Z1395,Z1395⟩,(R u44 Z2238 44),(R Z2880 u64 64),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3739,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z1476 u85 85) u89 89),Z4146,(R (R Z1476 u85 85) u89 89),(R (R Z1476 u85 85) u89 89)⟩,Z2300,Z2908⟩,⟨⟨Z480,Z3886,Z480,Z480⟩,Z1626,Z2394,(R u57 Z3122 57)⟩,⟨⟨(R u7 Z701 7),Z4007,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1905,Z2647,Z3303⟩,⟨⟨(R u71 Z1146 71),Z4075,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u57 Z2072 57),(R u114 Z2796 114),Z3522⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3787,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1523,Z2327,(R u121 Z2935 121)⟩,⟨⟨Z564,Z3931,Z564,Z564⟩,Z1693,(R Z2431 u107 107),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z760 u32 32),Z4023,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u70 Z1950 70),Z2679,Z3320⟩,⟨⟨(R u57 Z1232 57),(R (R Z4092 u32 32) u107 107),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z2161,Z2824,Z3575⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3828,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1561,Z2345,(R u57 Z3011 57)⟩,⟨⟨(R Z602 u5 5),Z3967,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1769,(R Z2484 u108 108),Z3211⟩,⟨⟨(R Z919 u17 17),(R Z4040 u84 84),(R Z919 u17 17),(R Z919 u17 17)⟩,(R u71 Z1993 71),Z2719,Z3380⟩,⟨⟨(R (R Z1372 u83 83) u89 89),Z4110,(R (R Z1372 u83 83) u89 89),(R (R Z1372 u83 83) u89 89)⟩,(R u44 Z2226 44),Z2849,Z3611⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3864,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1581,Z2368,Z3085⟩,⟨⟨(R u70 Z661 70),(R Z3989 u32 32),(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1851 u108 108),Z2595,Z3260⟩,⟨⟨(R u6 Z1067 6),(R Z4058 u90 90),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z2034,Z2761,Z3441⟩,⟨⟨Z1411,(R Z4128 u107 107),Z1411,Z1411⟩,(R u44 Z2242 44),(R Z2885 u64 64),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3752,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1480 u85 85) u89 89),Z4156,(R (R Z1480 u85 85) u89 89),(R (R Z1480 u85 85) u89 89)⟩,Z2306,(R u57 Z2919 57)⟩,⟨⟨Z493,(R Z3905 u84 84),Z493,Z493⟩,Z1630,Z2399,(R u121 Z3136 121)⟩,⟨⟨(R u71 Z714 71),Z4011,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u6 Z1918 6),Z2655,Z3307⟩,⟨⟨Z1170,Z4079,Z1170,Z1170⟩,(R u57 Z2080 57),Z2808,Z3545⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3795,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1533 u86 86) u90 90),Z2331,(R u121 Z2973 121)⟩,⟨⟨Z574,Z3940,Z574,Z574⟩,(R u114 Z1733 114),(R u44 Z2436 44),Z3192⟩,⟨⟨Z775,Z4028,Z775,Z775⟩,(R u7 Z1962 7),(R u114 Z2687 114),Z3333⟩,⟨⟨(R (R Z1293 u18 18) u58 58),(R Z4097 u32 32),(R (R Z1293 u18 18) u58 58),(R (R Z1293 u18 18) u58 58)⟩,(R Z2166 u108 108),Z2835,Z3581⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3835,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1565,Z2354,(R u57 Z3015 57)⟩,⟨⟨Z616,Z3975,Z616,Z616⟩,(R (R (R Z1798 u67 67) u97 97) u107 107),(R u57 Z2499 57),(R Z3234 u64 64)⟩,⟨⟨(R Z972 u18 18),(R Z4045 u84 84),(R Z972 u18 18),(R Z972 u18 18)⟩,(R u71 Z2000 71),Z2726,Z3386⟩,⟨⟨Z1378,Z4114,Z1378,Z1378⟩,(R u44 Z2230 44),Z2855,Z3641⟩⟩,⟨⟨⟨Z424,Z3874,Z424,Z424⟩,Z1585,Z2374,(R Z3101 u108 108)⟩,⟨⟨(R u70 Z670 70),Z3993,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1863,Z2613,Z3291⟩,⟨⟨Z1110,(R Z4062 u90 90),Z1110,Z1110⟩,Z2042,(R Z2776 u50 50),Z3469⟩,⟨⟨(R (R Z1425 u84 84) u90 90),Z4132,(R (R Z1425 u84 84) u90 90),(R (R Z1425 u84 84) u90 90)⟩,(R u44 Z2248 44),Z2889,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z3762,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,⟨Z1488,Z4160,Z1488,Z1488⟩,Z2313,(R u57 Z2925 57)⟩,⟨⟨(R (R (R Z522 u67 67) u73 73) u107 107),(R Z3913 u32 32),(R (R (R Z522 u67 67) u73 73) u107 107),(R (R (R Z522 u67 67) u73 73) u107 107)⟩,Z1637,Z2411,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z723 71),(R Z4015 u84 84),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u70 Z1935 70),Z2665,Z3311⟩,⟨⟨Z1198,Z4084,Z1198,Z1198⟩,(R (R (R Z2112 u73 73) u97 97) u107 107),Z2814,Z3563⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3805,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1549,Z2335,(R u121 Z2978 121)⟩,⟨⟨(R Z578 u108 108),Z3949,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1748,(R u44 Z2448 44),Z3200⟩,⟨⟨Z784,(R (R Z4032 u84 84) u90 90),Z784,Z784⟩,(R u7 Z1971 7),Z2701,Z3351⟩,⟨⟨Z1327,(R Z4101 u32 32),Z1327,Z1327⟩,(R u44 Z2179 44),Z2839,Z3591⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3841,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1570,Z2359,(R u121 Z3036 121)⟩,⟨⟨(R (R Z632 u69 69) u73 73),(R Z3981 u84 84),(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,Z1822,(R u114 Z2579 114),Z3245⟩,⟨⟨Z976,(R Z4049 u90 90),Z976,Z976⟩,Z2005,(R (R Z2748 u85 85) u113 113),Z3408⟩,⟨⟨Z1385,Z4119,Z1385,Z1385⟩,(R u44 Z2234 44),Z2859,Z3651⟩⟩,⟨⟨⟨Z440,Z3878,Z440,Z440⟩,Z1618,Z2381,Z3105⟩,⟨⟨(R u70 Z677 70),Z3997,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1875 u5 5),Z2619,Z3295⟩,⟨⟨(R u7 Z1122 7),Z4066,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z2051,Z2781,Z3508⟩,⟨⟨Z1431,Z4137,Z1431,Z1431⟩,Z2280,Z2896,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3733,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z1454,Z4143,Z1454,Z1454⟩,Z2291,Z2904⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z3883,(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,Z1623,Z2390,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z694 7),Z4004,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1900 u69 69) u97 97),(R (R Z2644 u83 83) u113 113),Z3300⟩,⟨⟨(R u7 Z1130 7),Z4072,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z2064,(R u114 Z2790 114),Z3517⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3773,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1510,Z4165,Z1510,Z1510⟩,Z2324,(R u121 Z2930 121)⟩,⟨⟨Z555,Z3923,Z555,Z555⟩,(R u1 Z1655 1),Z2424,Z3158⟩,⟨⟨(R u71 Z732 71),Z4020,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u70 Z1946 70),(R u114 Z2675 114),Z3317⟩,⟨⟨(R u57 Z1223 57),Z4089,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z2148,Z2820,Z3570⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3825,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1557 u32 32),Z2341,(R u57 Z3002 57)⟩,⟨⟨Z596,(R Z3959 u107 107),Z596,Z596⟩,Z1760,Z2476,Z3208⟩,⟨⟨Z905,(R Z4037 u84 84),Z905,Z905⟩,Z1979,Z2710,Z3375⟩,⟨⟨(R (R Z1369 u83 83) u89 89),Z4107,(R (R Z1369 u83 83) u89 89),(R (R Z1369 u83 83) u89 89)⟩,Z2196,Z2845,Z3608⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3861,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1576,Z2365,(R u44 Z3072 44)⟩,⟨⟨(R u6 Z644 6),Z3986,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1848,(R u114 (R u82 Z2587 82) 114),Z3257⟩,⟨⟨(R (R Z1027 u5 5) u17 17),(R Z4054 u90 90),(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,Z2025,Z2755,Z3424⟩,⟨⟨(R Z1400 u32 32),(R Z4124 u107 107),(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u44 Z2239 44),(R Z2881 u64 64),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3742,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1477 u89 89),Z4153,(R Z1477 u89 89),(R Z1477 u89 89)⟩,Z2301,Z2909⟩,⟨⟨Z484,Z3895,Z484,Z484⟩,Z1627,Z2395,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z703 7),Z4008,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u6 Z1909 6),Z2652,Z3304⟩,⟨⟨(R u71 Z1156 71),Z4076,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u57 Z2074 57),(R Z2803 u86 86),Z3524⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3789,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1528 u86 86) u90 90),Z2328,(R u121 Z2937 121)⟩,⟨⟨Z565,Z3933,Z565,Z565⟩,(R Z1716 u50 50),(R Z2433 u107 107),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z769,Z4024,Z769,Z769⟩,(R u70 Z1951 70),Z2681,Z3321⟩,⟨⟨Z1275,(R Z4093 u32 32),Z1275,Z1275⟩,Z2163,Z2829,Z3577⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3829,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1562,Z2346,(R u57 Z3012 57)⟩,⟨⟨(R Z604 u5 5),Z3969,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1778,Z2485,Z3231⟩,⟨⟨(R Z924 u17 17),(R Z4042 u84 84),(R Z924 u17 17),(R Z924 u17 17)⟩,(R u71 Z1994 71),Z2721,Z3382⟩,⟨⟨(R (R Z1374 u83 83) u89 89),Z4111,(R (R Z1374 u83 83) u89 89),(R (R Z1374 u83 83) u89 89)⟩,(R u44 Z2227 44),Z2850,Z3613⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3866,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1582,Z2369,Z3096⟩,⟨⟨(R u70 Z664 70),(R Z3990 u32 32),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1852,Z2606,Z3261⟩,⟨⟨(R u6 Z1073 6),(R Z4059 u90 90),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z2038,Z2762,Z3443⟩,⟨⟨Z1420,(R Z4129 u107 107),Z1420,Z1420⟩,(R u44 Z2243 44),Z2886,Z3696⟩⟩⟩,⟨⟨⟨⟨Z161,Z3754,Z161,Z161⟩,⟨Z1481,Z4157,Z1481,Z1481⟩,Z2307,(R u57 Z2920 57)⟩,⟨⟨Z495,(R Z3907 u90 90),Z495,Z495⟩,Z1634,Z2401,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z717 71),Z4012,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u6 Z1920 6),Z2656,Z3308⟩,⟨⟨Z1176,(R Z4080 u107 107),Z1176,Z1176⟩,(R u57 Z2081 57),Z2811,Z3546⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3799,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1534,Z2332,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R Z575 u108 108),Z3943,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u114 Z1736 114),Z2437,Z3193⟩,⟨⟨Z777,Z4029,Z777,Z777⟩,(R u7 Z1965 7),Z2690,Z3335⟩,⟨⟨(R (R Z1294 u18 18) u58 58),(R Z4098 u32 32),(R (R Z1294 u18 18) u58 58),(R (R Z1294 u18 18) u58 58)⟩,(R Z2167 u108 108),Z2836,Z3582⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3837,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1566,Z2356,(R u121 Z3026 121)⟩,⟨⟨Z622,Z3977,Z622,Z622⟩,Z1799,(R u57 Z2502 57),Z3237⟩,⟨⟨(R Z973 u18 18),(R Z4046 u84 84),(R Z973 u18 18),(R Z973 u18 18)⟩,(R u71 Z2002 71),Z2728,Z3388⟩,⟨⟨Z1379,Z4115,Z1379,Z1379⟩,(R u44 Z2231 44),Z2856,Z3642⟩⟩,⟨⟨⟨Z431,Z3875,Z431,Z431⟩,Z1586,Z2377,(R Z3102 u108 108)⟩,⟨⟨(R u70 Z673 70),Z3994,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1866,Z2615,Z3292⟩,⟨⟨(R u7 Z1113 7),Z4063,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z2045,(R Z2778 u50 50),Z3472⟩,⟨⟨(R (R Z1427 u84 84) u90 90),Z4134,(R (R Z1427 u84 84) u90 90),(R (R Z1427 u84 84) u90 90)⟩,(R u44 Z2249 44),Z2890,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u6 Z255 6),Z3763,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1490,Z4161,Z1490,Z1490⟩,Z2315,(R u57 Z2926 57)⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u107 107),Z3915,(R (R (R Z526 u67 67) u73 73) u107 107),(R (R (R Z526 u67 67) u73 73) u107 107)⟩,Z1638,Z2412,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z726 71),(R Z4016 u90 90),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u70 Z1938 70),Z2666,Z3312⟩,⟨⟨(R (R Z1210 u84 84) u86 86),Z4085,(R (R Z1210 u84 84) u86 86),(R (R Z1210 u84 84) u86 86)⟩,Z2117,Z2815,Z3564⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3806,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1550,Z2336,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R Z579 u108 108),Z3951,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1749,(R Z2459 u64 64),Z3204⟩,⟨⟨Z786,(R Z4033 u84 84),Z786,Z786⟩,(R u7 Z1974 7),Z2703,Z3352⟩,⟨⟨Z1344,Z4102,Z1344,Z1344⟩,Z2181,Z2840,Z3593⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3854,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1571,Z2360,(R u121 Z3038 121)⟩,⟨⟨Z633,(R Z3982 u84 84),Z633,Z633⟩,Z1826,(R u114 (R u82 Z2580 82) 114),Z3246⟩,⟨⟨(R Z977 u18 18),(R (R Z4050 u32 32) u90 90),(R Z977 u18 18),(R Z977 u18 18)⟩,Z2011,(R (R Z2749 u85 85) u113 113),Z3410⟩,⟨⟨Z1389,Z4120,Z1389,Z1389⟩,(R u44 Z2235 44),Z2860,Z3653⟩⟩,⟨⟨⟨Z443,Z3879,Z443,Z443⟩,Z1619,Z2382,(R u57 Z3106 57)⟩,⟨⟨(R u70 Z679 70),Z3998,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1880,Z2620,Z3296⟩,⟨⟨(R u7 Z1124 7),(R Z4067 u107 107),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z2054,Z2782,Z3509⟩,⟨⟨Z1442,Z4138,Z1442,Z1442⟩,Z2281,Z2900,Z3725⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313253 ok2313253)
