import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1866941 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 11274616849) (lf 56628540153895) (lf 56628540153895)) (lf 47834058006599) (lf 53332690001951)) (node (node (lf 1695889) (lf 3260715) (lf 1695889) (lf 1695889)) (node (lf 12684992677) (lf 116560312827956) (lf 12684992677) (lf 12684992677)) (lf 14832738507) (lf 827427)) (node (node (lf 118209782145171) (lf 3473751) (lf 118209782145171) (lf 118209782145171)) (node (lf 1396149973103861798) (lf 139652339056726) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 1531272257522401300) (lf 68727060930661)) (node (node (lf 2214846491) (lf 11275378728) (lf 2214846491) (lf 2214846491)) (lf 69823216672815) (lf 52233044189211) (lf 17181909208))) (node (node (node (lf 1597603) (lf 3244301) (lf 1597603) (lf 1597603)) (node (lf 57727649128487) (lf 15033573472) (lf 57727649128487) (lf 57727649128487)) (lf 8486430125394151096454) (lf 140202833862863)) (node (node (lf 1204243) (lf 3424567) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 12214632502) (lf 16040468655) (lf 16040468655)) (lf 6375989319) (lf 13208364209916567142438)) (node (node (lf 84628054144109948558278664) (lf 3473761) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1405154423445192728) (lf 15435874404) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 12617996333166656798742) (lf 62129856929839)) (node (node (lf 12819095703) (lf 819205) (lf 12819095703) (lf 12819095703)) (lf 140200551833775) (lf 9224371956933029675162) (lf 1711436585126035516))) (node (node (node (lf 1237127) (lf 3211543) (lf 1237127) (lf 1237127)) (node (lf 1044928033423917192) (lf 100065759117336) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 119310502109321) (lf 53332690051153)) (node (node (lf 29139004497941) (lf 3178821) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686381) (lf 16644522042) (lf 16174686381) (lf 16174686381)) (lf 53331750412361) (lf 62129454227529)) (node (node (lf 50031738724379) (lf 3408241) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224218816401005428890) (lf 138554572243056) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 53332287348809) (lf 140203773452463)) (node (node (lf 2885984291) (lf 10201653272) (lf 2885984291) (lf 2885984291)) (lf 140750240481440) (lf 68725987057741) (lf 141304358887615))) (node (node (node (lf 630829) (lf 3277089) (lf 630829) (lf 630829)) (node (lf 1417261) (lf 102265856147496) (lf 1417261) (lf 1417261)) (lf 120410416439491) (lf 123710025212121)) (node (node (lf 47830433718291) (lf 3342667) (lf 47830433718291) (lf 47830433718291)) (node (lf 31339638464533) (lf 123159530176596) (lf 31339638464533) (lf 31339638464533)) (lf 14430150867) (lf 1117024664621465768)) (node (node (lf 2214830101) (lf 3359103) (lf 2214830101) (lf 2214830101)) (lf 103916399665309) (lf 123709622509721) (lf 111225344864161882050265136)) (node (node (lf 55528894308389) (lf 15033491552) (lf 55528894308389) (lf 55528894308389)) (lf 46734412161093) (lf 139103322218653) (lf 17249067261)))) (node (node (node (node (lf 286727) (lf 3326211) (lf 286727) (lf 286727)) (node (lf 100616656707747) (lf 12214255633) (lf 100616656707747) (lf 100616656707747)) (lf 98531217785703672605851654) (lf 69825364451415)) (node (node (lf 1433759) (lf 3178801) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 12080414772) (lf 3288719399) (lf 3288719399)) (lf 15906513101) (lf 876611)) (node (node (lf 7896026205551422750854) (lf 3227993) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841255) (lf 14630600794) (lf 105015642841255) (lf 105015642841255)) (lf 119311307415701) (lf 68727060930605)) (node (node (lf 4228112411) (lf 12214902838) (lf 4228112411) (lf 4228112411)) (lf 12819325111) (lf 122610379350227) (lf 17114833147))) (node (node (node (lf 172037) (lf 3162383) (lf 172037) (lf 172037)) (node (lf 89462576903014139050622984) (lf 868369) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 99135754527527676485877828) (lf 122610245099679)) (node (node (lf 1234000593027235859) (lf 3178809) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 12819226791) (lf 16644489270) (lf 12819226791) (lf 12819226791)) (lf 14027448523) (lf 131407143297191)) (node (node (lf 84628054252200188107194376) (lf 3228003) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 34638576050203) (lf 16912449636) (lf 34638576050203) (lf 34638576050203)) (lf 122610110881991) (lf 69826438324327)) (node (node (lf 1318945) (lf 868357) (lf 1318945) (lf 1318945)) (lf 12819341473) (lf 1810525) (lf 1153060609606910140))) (node (node (node (lf 79791760533807327459983364) (lf 3408153) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 32438613270563) (lf 117657945423896) (lf 32438613270563) (lf 32438613270563)) (lf 8560226109437932765320) (lf 53332689952801)) (node (node (lf 83418980732527781374738436) (lf 3162439) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550840499) (lf 117661166649416) (lf 12550840499) (lf 12550840499)) (lf 62127843418185) (lf 13282160193960349040712)) (node (node (lf 10404368998033204142098) (lf 3506545) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33539064504349) (lf 139654889193596) (lf 33539064504349) (lf 33539064504349)) (lf 53332287332377) (lf 1144046262788145326)) (node (node (lf 352291) (lf 12080701492) (lf 352291) (lf 352291)) (lf 581699) (lf 105180088500219139439820828) (lf 140203773386943))) (node (node (node (lf 1679533) (lf 3211559) (lf 1679533) (lf 1679533)) (node (lf 4094042157) (lf 119858042454056) (lf 4094042157) (lf 4094042157)) (lf 5436448843) (lf 123709890961569)) (node (node (lf 47832446984211) (lf 3178833) (lf 47832446984211) (lf 47832446984211)) (node (lf 1387139475112755220) (lf 131955623329876) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14698602707) (lf 7315742795)) (node (node (lf 6241624093) (lf 3473791) (lf 6241624093) (lf 6241624093)) (lf 12685058221) (lf 123709622493385) (lf 141303419363561)) (node (node (lf 99517145063587) (lf 15436144742) (lf 99517145063587) (lf 99517145063587)) (lf 97926090784102505085681668) (lf 8265136760400524181660) (lf 141304224751857)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 13422960712) (lf 127005338427555) (lf 127005338427555)) (lf 118211393167559) (lf 69825364418591)) (node (node (lf 139273) (lf 3375413) (lf 139273) (lf 139273)) (node (lf 4228243499) (lf 16644472884) (lf 4228243499) (lf 4228243499)) (lf 8707854109071898132676) (lf 7315693605)) (node (node (lf 31337759301653) (lf 3195229) (lf 31337759301653) (lf 31337759301653)) (node (lf 100617260679318) (lf 139652607492186) (lf 100617260679318) (lf 100617260679318)) (lf 972894631594852500) (lf 139104396091597)) (node (node (lf 86441664369572614550798358) (lf 14227767301) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819292335) (lf 121510733439131) (lf 17114816699))) (node (node (node (lf 1220741) (lf 3293455) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678582280) (lf 2031633) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 99135754527527676485877768) (lf 140202699579551)) (node (node (lf 10403111059) (lf 3440955) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688745) (lf 116560715481146) (lf 62125695688745) (lf 62125695688745)) (lf 13893198023) (lf 127558852591782)) (node (node (lf 119307817394325) (lf 3457381) (lf 119307817394325) (lf 119307817394325)) (node (lf 105016045559963) (lf 16644882534) (lf 105016045559963) (lf 105016045559963)) (lf 999917878962176150) (lf 69826438291503)) (node (node (lf 10625756950164884652048) (lf 2031621) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 17248542881) (lf 53332555816989) (lf 2089087))) (node (node (node (lf 237585) (lf 3522841) (lf 237585) (lf 237585)) (node (lf 10994520702001000833058) (lf 126454038577176) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1663051) (lf 53332555735073)) (node (node (lf 117108525703317) (lf 3375433) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388643) (lf 126457259802696) (lf 12282388643) (lf 12282388643)) (lf 101553901283135817486237712) (lf 136904835915977)) (node (node (lf 120409073868947) (lf 3219847) (lf 120409073868947) (lf 120409073868947)) (lf 68723570810925) (lf 12691792317210438467608) (lf 62129856946257)) (node (node (lf 12013854883) (lf 13422362631) (lf 12013854883) (lf 12013854883)) (lf 13624729795) (lf 123709890977997) (lf 1153061708313116862))) (node (node (node (lf 647185) (lf 3375401) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 11275157544) (lf 97318390292645) (lf 97318390292645)) (lf 6241787981) (lf 8302034753247350751392)) (node (node (lf 84023517546408279781031942) (lf 3391829) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103366241173652) (lf 119861129461846) (lf 103366241173652) (lf 103366241173652)) (lf 14698569875) (lf 1941613)) (node (node (lf 14832345243) (lf 1105925) (lf 14832345243) (lf 14832345243)) (lf 16980091037) (lf 119311307448473) (lf 9445818463007429755056)) (node (node (lf 810740302977712260) (lf 16107233392) (lf 810740302977712260) (lf 810740302977712260)) (lf 117111747289283) (lf 9298167940976408625308) (lf 17249050849)))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 14362484822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127007486173379) (lf 140202833862875)) (node (node (lf 1187977) (lf 3506485) (lf 1187977) (lf 1187977)) (node (lf 7449600047) (lf 116560447045686) (lf 7449600047) (lf 7449600047)) (lf 6376005711) (lf 7047274535)) (node (node (lf 31337759301641) (lf 3342687) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813337) (lf 131956428636256) (lf 31339772813337) (lf 31339772813337)) (lf 52232641372183) (lf 131957301805228)) (node (node (lf 14966595743) (lf 14630469637) (lf 14966595743) (lf 14966595743)) (lf 17114325151) (lf 138003676356763) (lf 70926889492573))) (node (node (node (lf 188423) (lf 3195157) (lf 188423) (lf 188423)) (node (lf 128104984289447) (lf 17046683665) (lf 128104984289447) (lf 128104984289447)) (lf 114912455614601) (lf 9371954918371161129118)) (node (node (lf 1220629) (lf 3277119) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 12483067962) (lf 11879702701) (lf 11879702701)) (lf 16040714439) (lf 57731273498697)) (node (node (lf 972861642219094152) (lf 3309933) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7010609527555859234970) (lf 2031722) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1777753) (lf 132507192058031)) (node (node (lf 15100813469) (lf 17046683653) (lf 15100813469) (lf 15100813469)) (lf 104466222547104) (lf 68725718605853) (lf 1720445434923302974))) (node (node (node (lf 368645) (lf 3277083) (lf 368645) (lf 368645)) (node (lf 102816082649251) (lf 138548666662936) (lf 102816082649251) (lf 102816082649251)) (lf 58829979607107) (lf 106390194929471084095537184)) (node (node (lf 7822122132367603810436) (lf 3490121) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 6863008549520194945170) (lf 138551887888456) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 8855378520966094717072) (lf 136905372803241)) (node (node (lf 2214830107) (lf 3441021) (lf 2214830107) (lf 2214830107)) (lf 12685107373) (lf 136903762043093) (lf 62129856716849)) (node (node (lf 55528088969251) (lf 14362001415) (lf 55528088969251) (lf 55528088969251)) (lf 46734143692867) (lf 139103053766869) (lf 70927023743073))) (node (node (node (lf 647199) (lf 3506473) (lf 647199) (lf 647199)) (node (lf 15906218155) (lf 139649252048936) (lf 15906218155) (lf 15906218155)) (lf 7315628109) (lf 9445746396616225063072)) (node (node (lf 118208171548823) (lf 3539285) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 14362165334) (lf 1499191) (lf 1499191)) (lf 48933972254741) (lf 62129722712109)) (node (node (lf 12684861589) (lf 1089553) (lf 12684861589) (lf 12684861589)) (lf 1564735) (lf 136904298930329) (lf 16778936498)) (node (node (lf 30239321546787) (lf 16912539772) (lf 30239321546787) (lf 30239321546787)) (lf 954875284410613892) (lf 69825498701915) (lf 17248952545))))) (node (node (node (node (node (lf 286725) (lf 3227907) (lf 286725) (lf 286725)) (node (lf 88858040197222780681601030) (lf 11275477032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 56630687899719) (lf 69825498701903)) (node (node (lf 1302663) (lf 3309867) (lf 1302663) (lf 1302663)) (node (lf 15906218149) (lf 117659824472116) (lf 15906218149) (lf 15906218149)) (lf 15906480331) (lf 876647)) (node (node (lf 118209782210711) (lf 3490135) (lf 118209782210711) (lf 118209782210711)) (node (lf 1396149973103861782) (lf 123159932829786) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 1531274456545656852) (lf 62129722662989)) (node (node (lf 2214846487) (lf 12080021509) (lf 2214846487) (lf 2214846487)) (lf 69823216672799) (lf 1558297154291458122) (lf 16712007896))) (node (node (node (lf 873787397950718084) (lf 3260685) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31339370061861) (lf 819217) (lf 31339370061861) (lf 31339370061861)) (lf 1646665) (lf 140202833862815)) (node (node (lf 1543675923) (lf 3473719) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 126456051843126) (lf 11745452199) (lf 11745452199)) (lf 7449731143) (lf 131407277777095)) (node (node (lf 84628054252200188107210772) (lf 3490145) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1531963) (lf 868452) (lf 1531963) (lf 1531963)) (lf 1540282755446259734) (lf 69826572574823)) (node (node (lf 14966579351) (lf 1089636) (lf 14966579351) (lf 14966579351)) (lf 140200551833759) (lf 9224371956933029609626) (lf 139105067180253))) (node (node (node (lf 1368199) (lf 3227927) (lf 1368199) (lf 1368199)) (node (lf 1044931881915957384) (lf 102264782405656) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 128106595131529) (lf 70925010329693)) (node (node (lf 46731190542357) (lf 3195205) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174686377) (lf 138550948364346) (lf 16174686377) (lf 16174686377)) (lf 62127843434569) (lf 62129454227497)) (node (node (lf 50031738740763) (lf 3441009) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227823600260169882) (lf 139654083887216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 53332287348761) (lf 1144046262788341966)) (node (node (lf 303139) (lf 11274616839) (lf 303139) (lf 303139)) (lf 140750106263712) (lf 68725987057693) (lf 141304358756543))) (node (node (node (lf 9887797121271134814212) (lf 3293473) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3020251173) (lf 109962437656616) (lf 3020251173) (lf 3020251173)) (lf 113263389532354) (lf 123710025179345)) (node (node (lf 47830836387863) (lf 3375437) (lf 47830836387863) (lf 47830836387863)) (node (lf 11363464596172608667668) (lf 14227898452) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14698586323) (lf 1080992019110232232)) (node (node (lf 4093911069) (lf 3383707) (lf 4093911069) (lf 4093911069)) (lf 139100906021045) (lf 136903762043081) (lf 111225898279995991998988336)) (node (node (lf 55528894341157) (lf 819207) (lf 55528894341157) (lf 55528894341157)) (lf 55530505183301) (lf 139103053717709) (lf 141304358969585)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 127004935774371) (lf 12215001142) (lf 127004935774371) (lf 127004935774371)) (lf 98531217821735768159698950) (lf 69825364451407)) (node (node (lf 1695903) (lf 3211569) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 126455917625396) (lf 4228259887) (lf 4228259887)) (lf 14832738501) (lf 876579)) (node (node (lf 1253401) (lf 3359067) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 131956025983066) (lf 105015642742935) (lf 105015642742935)) (lf 121510330671253) (lf 68726792429645)) (node (node (lf 6375596059) (lf 12482723845) (lf 6375596059) (lf 6375596059)) (lf 12819325103) (lf 122610379350219) (lf 16980599003))) (node (node (node (lf 303109) (lf 3211535) (lf 303109) (lf 303109)) (node (lf 89464347826477860678582308) (lf 1187946) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 99135164195684672269221896) (lf 140202699612367)) (node (node (lf 10134659219) (lf 3211577) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 138550679928886) (lf 16040452263) (lf 16040452263)) (lf 14027448519) (lf 130857454854342)) (node (node (lf 84122774184073) (lf 3375461) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414164371881812010) (lf 17046683748) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 119311441649815) (lf 69826438324303)) (node (node (lf 53328528793625) (lf 1089642) (lf 53328528793625) (lf 53328528793625)) (lf 17248542909) (lf 53332555817045) (lf 1153060609606779068))) (node (node (node (lf 6198790635083801870468) (lf 3424537) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827831877675) (lf 119856968712216) (lf 58827831877675) (lf 58827831877675)) (lf 8560262138234951729288) (lf 70925010329633)) (node (node (lf 83418980840616371454885892) (lf 3211591) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12148170915) (lf 119860189937736) (lf 12148170915) (lf 12148170915)) (lf 62128917192781) (lf 136905372803303)) (node (node (lf 120409073885339) (lf 3252619) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860085) (lf 48933972287513) (lf 9372026984762097385646)) (node (node (lf 11208532131) (lf 12214255623) (lf 11208532131) (lf 11208532131)) (lf 614467) (lf 105181121531399715726917660) (lf 1153061709118554334))) (node (node (node (lf 918828892453732484) (lf 3227943) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315267629) (lf 123156577386536) (lf 7315267629) (lf 7315267629)) (lf 5167996997) (lf 141302345474209)) (node (node (lf 47832447049751) (lf 3211601) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387141674136010772) (lf 16644735060) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14430134467) (lf 7315742763)) (node (node (lf 10805813403) (lf 3506559) (lf 10805813403) (lf 10805813403)) (lf 12685058205) (lf 136904298930389) (lf 132507057856689)) (node (node (lf 99517413499043) (lf 868359) (lf 99517413499043) (lf 99517413499043)) (lf 97926681079912863791333380) (lf 9298167940976811344028) (lf 141304224751841)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 14227767313) (lf 127005875298467) (lf 127005875298467)) (lf 127007486189767) (lf 105784551419033653416149022)) (node (node (lf 270353) (lf 3391797) (lf 270353) (lf 270353)) (node (lf 7449468971) (lf 138550545711156) (lf 7449468971) (lf 7449468971)) (lf 1695823) (lf 13134568226422339960868)) (node (node (lf 18143619768329) (lf 3277149) (lf 18143619768329) (lf 18143619768329)) (node (lf 104465886920854) (lf 15033204832) (lf 104465886920854) (lf 104465886920854)) (lf 990909030104334484) (lf 139104396091565)) (node (node (lf 10805829787) (lf 14228168788) (lf 10805829787) (lf 10805829787)) (lf 12819292319) (lf 138003542139035) (lf 16846119099))) (node (node (node (lf 1351813) (lf 3326223) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678565896) (lf 2031761) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 99135754527527676485861384) (lf 9371954918371161194702)) (node (node (lf 12013756563) (lf 3506491) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672361) (lf 117660227125306) (lf 62125695672361) (lf 62125695672361)) (lf 14966972619) (lf 1071984270166769830)) (node (node (lf 720660063086346376) (lf 3506533) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103916399648923) (lf 138553901154406) (lf 103916399648923) (lf 103916399648923)) (lf 972895731106496662) (lf 110620845065368920025317422)) (node (node (lf 10805829785) (lf 2031749) (lf 10805829785) (lf 10805829785)) (lf 17248526513) (lf 51133398294605) (lf 69826438225983))) (node (node (node (lf 368657) (lf 3162395) (lf 368657) (lf 368657)) (node (lf 10994736874783114616866) (lf 10201415704) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 50032947060803) (lf 70925010214945)) (node (node (lf 117110136316053) (lf 3408201) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388627) (lf 13422641224) (lf 12282388627) (lf 12282388627)) (lf 123709085573325) (lf 136904835915945)) (node (node (lf 837756402579759250) (lf 3375485) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570810909) (lf 12691792317210304249880) (lf 62129856946225)) (node (node (lf 801734203301724323) (lf 13422878792) (lf 801734203301724323) (lf 801734203301724323)) (lf 945866985711370435) (lf 139103322218715) (lf 2105473))) (node (node (node (lf 253959) (lf 3408169) (lf 253959) (lf 253959)) (node (lf 11879686315) (lf 131952670539816) (lf 11879686315) (lf 11879686315)) (lf 7315529805) (lf 9445746397716005191840)) (node (node (lf 100615582834835) (lf 3424597) (lf 100615582834835) (lf 100615582834835)) (node (lf 99517749035156) (lf 123159664394326) (lf 99517749035156) (lf 99517749035156)) (lf 8043744303020015894674) (lf 62129722712165)) (node (node (lf 10805813397) (lf 1089543) (lf 10805813397) (lf 10805813397)) (lf 139100905971885) (lf 136903762026649) (lf 2056403)) (node (node (lf 810742502000967812) (lf 2031623) (lf 810742502000967812) (lf 810742502000967812)) (lf 117111747322053) (lf 1826911) (lf 141303956250849)))) (node (node (node (node (lf 1597575) (lf 3227913) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 14630469649) (lf 1384489) (lf 1384489)) (lf 127008023044291) (lf 123710025195679)) (node (node (lf 1319057) (lf 3522869) (lf 1319057) (lf 1319057)) (node (lf 11879702699) (lf 117659958689846) (lf 11879702699) (lf 11879702699)) (lf 7449747535) (lf 61029942616103)) (node (node (lf 48932092846103) (lf 3375457) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772715033) (lf 16644833376) (lf 31339772715033) (lf 31339772715033)) (lf 1540282755513507910) (lf 1957999)) (node (node (lf 10671579287) (lf 14630821978) (lf 10671579287) (lf 10671579287)) (lf 140200551866551) (lf 120410684874907) (lf 1711438235534458972))) (node (node (node (lf 319495) (lf 3227925) (lf 319495) (lf 319495)) (node (lf 128104984289445) (lf 17046839422) (lf 128104984289445) (lf 128104984289445)) (lf 119310502125705) (lf 9371954918370892693662)) (node (node (lf 29138736029715) (lf 3309887) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702697) (lf 126456320278586) (lf 11879702697) (lf 11879702697)) (lf 16040845519) (lf 57731273498665)) (node (node (lf 972865490711134344) (lf 3285391) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 9224227824150620029098) (lf 16912449642) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 53332287348821) (lf 140203907735759)) (node (node (lf 15100813465) (lf 139271) (lf 15100813465) (lf 15100813465)) (lf 140750240579760) (lf 53332555767885) (lf 14093889002892771967038))) (node (node (node (lf 630789) (lf 3522847) (lf 630789) (lf 630789)) (node (lf 95669055742114) (lf 139648178307096) (lf 95669055742114) (lf 95669055742114)) (lf 12175328513094859710530) (lf 106390194929471084095471648)) (node (node (lf 7822230220957683957892) (lf 3195211) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 139651399532616) (lf 1482805) (lf 1482805)) (lf 8855446076609906966672) (lf 132506789159081)) (node (node (lf 1946378261) (lf 3473789) (lf 1946378261) (lf 1946378261)) (lf 12685107357) (lf 119311441764505) (lf 62129722499121)) (node (node (lf 55528894275619) (lf 14362402902) (lf 55528894275619) (lf 55528894275619)) (lf 55530236715075) (lf 121510733455517) (lf 70926889525345))) (node (node (node (lf 647215) (lf 3162411) (lf 647215) (lf 647215)) (node (lf 11879686309) (lf 100067638165556) (lf 11879686309) (lf 11879686309)) (lf 100344827939109294114947140) (lf 843877)) (node (node (lf 118209782161559) (lf 3359063) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638441930775) (lf 131955757547606) (lf 34638441930775) (lf 34638441930775)) (lf 1531274456747122756) (lf 68726792478821)) (node (node (lf 14832345237) (lf 10200743941) (lf 14832345237) (lf 14832345237)) (lf 69823216705591) (lf 136903761928345) (lf 141303956185305)) (node (node (lf 56627600613411) (lf 17046683655) (lf 56627600613411) (lf 56627600613411)) (lf 954875284611965060) (lf 53332690034719) (lf 3162371))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 88859811084653856798556166) (lf 12080021521) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56630687948871) (lf 69825498701855)) (node (node (lf 1433735) (lf 3457325) (lf 1433735) (lf 1433735)) (node (lf 15906349229) (lf 119858847760436) (lf 15906349229) (lf 15906349229)) (lf 14027432133) (lf 843843)) (node (node (lf 6715326495144419672198) (lf 3539287) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1396146674501730326) (lf 14630551642) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 12544200349672429617172) (lf 62129722662957)) (node (node (lf 4228128799) (lf 12080685108) (lf 4228128799) (lf 4228128799)) (lf 11732412989545260630046) (lf 1558297154291458074) (lf 140754200363224))) (node (node (node (lf 1089541) (lf 3293453) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 1187940) (lf 57728185999397) (lf 57728185999397)) (lf 44535120453701) (lf 122610245099727)) (node (node (lf 1812111379) (lf 3506487) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 12214681654) (lf 12819226795) (lf 12819226795)) (lf 7449862223) (lf 131407277777063)) (node (node (lf 84628054252196339615170568) (lf 3514795) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638710399003) (lf 16107044964) (lf 34638710399003) (lf 34638710399003)) (lf 119311441748167) (lf 69826572574799)) (node (node (lf 14966841503) (lf 15435874309) (lf 14966841503) (lf 14966841503)) (lf 9371806279240076607646) (lf 9224362949183415074970) (lf 139104127525053))) (node (node (node (lf 1630343) (lf 3277079) (lf 1630343) (lf 1630343)) (node (lf 1044931881915941000) (lf 109961363914776) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 119311039013001) (lf 53332690051105)) (node (node (lf 46732801155093) (lf 3227973) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855234388183685070992) (lf 139650460008506) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 62128917192783) (lf 57731139051561)) (node (node (lf 50031738707987) (lf 3457393) (lf 50031738707987) (lf 50031738707987)) (node (lf 1548349) (lf 16913465468) (lf 1548349) (lf 1548349)) (lf 48934106505241) (lf 1144046262788341934)) (node (node (lf 2886000675) (lf 11275395112) (lf 2886000675) (lf 2886000675)) (lf 4765294659) (lf 68725718556749) (lf 140204578824383))) (node (node (node (lf 1417373) (lf 3309861) (lf 1417373) (lf 1417373)) (node (lf 7315234859) (lf 116559507521576) (lf 7315234859) (lf 7315234859)) (lf 119860593524939) (lf 141302345490649)) (node (node (lf 47832447000599) (lf 3457359) (lf 47832447000599) (lf 47832447000599)) (node (lf 1387141674337476644) (lf 126458065109076) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14295916739) (lf 1117024664621220008)) (node (node (lf 6241394717) (lf 3408255) (lf 6241394717) (lf 6241394717)) (lf 139100906021037) (lf 119311441666201) (lf 111225898279995991730552880)) (node (node (lf 88255274378863047984037892) (lf 1106020) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55531042054213) (lf 139103053717661) (lf 141304358969569)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 127005338443943) (lf 12482723857) (lf 127005338443943) (lf 127005338443943)) (lf 118210990497987) (lf 69825364451359)) (node (node (lf 1695919) (lf 3244337) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 12080463924) (lf 7449485359) (lf 7449485359)) (lf 15906480325) (lf 13060772241828668260386)) (node (node (lf 18143619768341) (lf 3391835) (lf 18143619768341) (lf 18143619768341)) (node (lf 104465887019174) (lf 16644784218) (lf 104465887019174) (lf 104465887019174)) (lf 990910679573217476) (lf 68726792429613)) (node (node (lf 4228112407) (lf 13422362629) (lf 4228112407) (lf 4228112407)) (lf 12819325087) (lf 138003676373211) (lf 16980598971))) (node (node (node (lf 565253) (lf 3244303) (lf 565253) (lf 565253)) (node (lf 89464347790445215167578120) (lf 16107044881) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 99135754491495030974873608) (lf 140202699612319)) (node (node (lf 10403094675) (lf 3359035) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 139650191573046) (lf 16040583343) (lf 16040583343)) (lf 14966989007) (lf 130857454854310)) (node (node (lf 119307817394327) (lf 3391845) (lf 119307817394327) (lf 119307817394327)) (node (lf 1414164371881811994) (lf 15435907174) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 122609976533143) (lf 69826438324271)) (node (node (lf 53328528777241) (lf 16107044869) (lf 53328528777241) (lf 53328528777241)) (lf 12819243169) (lf 53332555817037) (lf 1139548160517701820))) (node (node (node (lf 7379382255801213173892) (lf 3473689) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 32438747488291) (lf 123155503644696) (lf 32438747488291) (lf 32438747488291)) (lf 8560262142083443769480) (lf 53332555800657)) (node (node (lf 117108257235091) (lf 3227975) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170899) (lf 123158724870216) (lf 12148170899) (lf 12148170899)) (lf 62128917192777) (lf 132506789404873)) (node (node (lf 120407194820755) (lf 3449251) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860077) (lf 53332287234073) (lf 1974385)) (node (node (lf 11476967587) (lf 12214919222) (lf 11476967587) (lf 11476967587)) (lf 13356277955) (lf 105181121517887267174711324) (lf 1153061709118554302))) (node (node (node (lf 253969) (lf 3260711) (lf 253969) (lf 253969)) (node (lf 7315365933) (lf 11275108392) (lf 7315365933) (lf 7315365933)) (lf 7315497035) (lf 123709622460577)) (node (node (lf 84022336846697872777953286) (lf 3342673) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996881045) (lf 138552693194836) (lf 103915996881045) (lf 103915996881045)) (lf 14430134419) (lf 7449960523)) (node (node (lf 10537361557) (lf 3539327) (lf 10537361557) (lf 10537361557)) (lf 16980091061) (lf 123709622493337) (lf 9445818464107209818288)) (node (node (lf 99517413531813) (lf 1106026) (lf 99517413531813) (lf 99517413531813)) (lf 97926681115943859833552900) (lf 9298167940976811278492) (lf 17249050873)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 14228267092) (lf 127005875364007) (lf 127005875364007)) (lf 127008023060679) (lf 123710025195735)) (node (node (lf 401425) (lf 3424565) (lf 401425) (lf 401425)) (node (lf 4228243495) (lf 139650057355316) (lf 4228243495) (lf 4228243495)) (lf 5436465227) (lf 1892455)) (node (node (lf 31338296188951) (lf 3342685) (lf 31338296188951) (lf 31338296188951)) (node (lf 855784546461073558) (lf 126458870415456) (lf 855784546461073558) (lf 855784546461073558)) (lf 990910679573102740) (lf 138554573168844)) (node (node (lf 10805829783) (lf 14362001413) (lf 10805829783) (lf 10805829783)) (lf 17114325175) (lf 122610245066907) (lf 1144052860663316666))) (node (node (node (lf 1613957) (lf 3490067) (lf 1613957) (lf 1613957)) (node (lf 97318121824421) (lf 16912449553) (lf 97318121824421) (lf 97318121824421)) (lf 128106595147973) (lf 8265145767599913156766)) (node (node (lf 14161240211) (lf 3522875) (lf 14161240211) (lf 14161240211)) (node (lf 11215841098488869093392) (lf 119859250413626) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 16040714443) (lf 130857387475110)) (node (node (lf 7969714099905612644488) (lf 3424615) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911276699) (lf 139653412798566) (lf 105015911276699) (lf 105015911276699)) (lf 999917878962077846) (lf 140203907735783)) (node (node (lf 15100813471) (lf 16912449541) (lf 15100813471) (lf 15100813471)) (lf 17248526497) (lf 68725718605909) (lf 1720445434923434078))) (node (node (node (lf 630801) (lf 3195163) (lf 630801) (lf 630801)) (node (lf 102816082665643) (lf 131951596797976) (lf 102816082665643) (lf 102816082665643)) (lf 58829979623499) (lf 106390194929471084095537232)) (node (node (lf 117110136348821) (lf 3424585) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824099) (lf 131954818023496) (lf 12550824099) (lf 12550824099)) (lf 132506252353737) (lf 128108608430249)) (node (node (lf 981871590655615122) (lf 3391869) (lf 981871590655615122) (lf 981871590655615122)) (lf 11658617006051033448476) (lf 123709622509781) (lf 62129856913489)) (node (node (lf 1351717) (lf 14227767303) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 123709890977949) (lf 70927023841393))) (node (node (node (lf 385031) (lf 3424553) (lf 385031) (lf 385031)) (node (lf 11611234469) (lf 16644374568) (lf 11611234469) (lf 11611234469)) (lf 6241755205) (lf 9445746397716005126304)) (node (node (lf 118207768879251) (lf 3473749) (lf 118207768879251) (lf 118207768879251)) (node (lf 846776247694688404) (lf 14362116182) (lf 846776247694688404) (lf 846776247694688404)) (lf 1744981) (lf 68727060930667)) (node (node (lf 12684894365) (lf 139269) (lf 12684894365) (lf 12684894365)) (lf 139100905971869) (lf 136904298930377) (lf 2056371)) (node (node (lf 810742502202318980) (lf 2031751) (lf 810742502202318980) (lf 810742502202318980)) (lf 918844288368394372) (lf 53332690034775) (lf 17249018097)))) (node (node (node (node (lf 1335443) (lf 3178765) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 14630920282) (lf 26940786663461) (lf 26940786663461)) (lf 127008023109831) (lf 140202833862871)) (node (node (lf 1450129) (lf 3359031) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 119858981978166) (lf 11879702695) (lf 11879702695)) (lf 5302214727) (lf 7449927751)) (node (node (lf 18143619751945) (lf 3408225) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339638497305) (lf 138553498501216) (lf 31339638497305) (lf 31339638497305)) (lf 1540282755513507862) (lf 69826572574827)) (node (node (lf 12819095707) (lf 15033171973) (lf 12819095707) (lf 12819095707)) (lf 140200551866543) (lf 9224371956933029675210) (lf 1711438235534458940))) (node (node (node (lf 581639) (lf 3277077) (lf 581639) (lf 581639)) (node (lf 792726454291169416) (lf 92369177608216) (lf 792726454291169416) (lf 792726454291169416)) (lf 128107132035269) (lf 1843297)) (node (node (lf 46730922074131) (lf 3350935) (lf 46730922074131) (lf 46730922074131)) (node (lf 16174686383) (lf 12483117114) (lf 16174686383) (lf 16174686383)) (lf 8781650092566125297862) (lf 62129454243913)) (node (node (lf 972865490711117960) (lf 3309935) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 9224227824150620029082) (lf 17046683754) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 48934106603593) (lf 140203907735727)) (node (node (lf 8264866511433774596240) (lf 1187847) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140750240579744) (lf 68725987057749) (lf 14093889002892771967038))) (node (node (node (lf 368669) (lf 3178785) (lf 368669) (lf 368669)) (node (lf 102266259734699) (lf 98967321215016) (lf 102266259734699) (lf 102266259734699)) (lf 120410416455883) (lf 106390194929471083827036192)) (node (node (lf 7822230220957885309060) (lf 3244363) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 33538930286629) (lf 117661971955796) (lf 33538930286629) (lf 33538930286629)) (lf 8855446076609906933904) (lf 136904835670185)) (node (node (lf 4093878299) (lf 3506557) (lf 4093878299) (lf 4093878299)) (lf 16980091067) (lf 123709622509769) (lf 111225898279995991999184976)) (node (node (lf 29140078370853) (lf 14630469639) (lf 29140078370853) (lf 29140078370853)) (lf 46734412128323) (lf 139103053766861) (lf 141304359002361))) (node (node (node (lf 9961593105864873607174) (lf 3195179) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12685025453) (lf 102266661453876) (lf 12685025453) (lf 12685025453)) (lf 14027432139) (lf 876645)) (node (node (lf 100615985488019) (lf 3408215) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772698647) (lf 16644751446) (lf 31339772698647) (lf 31339772698647)) (lf 12544200349672429617172) (lf 68726792478797)) (node (node (lf 14832607389) (lf 10201636888) (lf 14832607389) (lf 14832607389)) (lf 69823216705583) (lf 8265118743802991411352) (lf 140754200363224)) (node (node (lf 30239724216359) (lf 10200743953) (lf 30239724216359) (lf 30239724216359)) (lf 1630279) (lf 53332690001999) (lf 3187075))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 88859811120685952352403462) (lf 12080783412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 98530627489893313900199942) (lf 52232909938767)) (node (node (lf 1695879) (lf 3522861) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488486564) (lf 123157382692916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14832771277) (lf 843811)) (node (node (lf 7895918115861830975622) (lf 3178841) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1396149973036613654) (lf 126458467762266) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 121510599237829) (lf 68727060930637)) (node (node (lf 2080595991) (lf 12214255621) (lf 2080595991) (lf 2080595991)) (lf 11732696719070564040734) (lf 1558297154224209946) (lf 140754200363224))) (node (node (node (lf 73733) (lf 3326221) (lf 73733) (lf 73733)) (node (lf 57728186064937) (lf 15435874321) (lf 57728186064937) (lf 57728186064937)) (lf 57729259987013) (lf 140202699612375)) (node (node (lf 1812127763) (lf 3522871) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 131953610063926) (lf 16040452267) (lf 16040452267)) (lf 100949364644900102929465414) (lf 128108608413863)) (node (node (lf 84628054252200188107210760) (lf 3195235) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33539064422427) (lf 2031716) (lf 33539064422427) (lf 33539064422427)) (lf 119311441748119) (lf 69826572574767)) (node (node (lf 8191210140627843104918) (lf 15436128358) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819341489) (lf 9224371956382669815962) (lf 1153060609606910172))) (node (node (node (lf 40134926082057) (lf 3375385) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 116558433779736) (lf 1400875) (lf 1400875)) (lf 8560262142083443769540) (lf 53332690018385)) (node (node (lf 46732801187861) (lf 3342661) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282405043) (lf 116561655005256) (lf 12282405043) (lf 12282405043)) (lf 53331750395977) (lf 62129453998121)) (node (node (lf 10404224882845128286226) (lf 3482023) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33539064504365) (lf 17047683198) (lf 33539064504365) (lf 33539064504365)) (lf 53332287332425) (lf 1080995317645164718)) (node (node (lf 319523) (lf 12080021511) (lf 319523) (lf 319523)) (lf 565315) (lf 68725718556701) (lf 140204578693311))) (node (node (node (lf 1679517) (lf 3162407) (lf 1679517) (lf 1679517)) (node (lf 3288703013) (lf 117659019165736) (lf 3288703013) (lf 3288703013)) (lf 1679437) (lf 123710025179297)) (node (node (lf 47830836371475) (lf 3539279) (lf 47830836371475) (lf 47830836371475)) (node (lf 1387141674337476628) (lf 14227947604) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 14295916691) (lf 61030211084331)) (node (node (lf 6241361941) (lf 3441023) (lf 6241361941) (lf 6241361941)) (lf 139100906021021) (lf 136903762043033) (lf 111225898279994892218925104)) (node (node (lf 95119098552483) (lf 15435874311) (lf 95119098552483) (lf 95119098552483)) (lf 55531042086981) (lf 9298167940976811344076) (lf 17249067257)))) (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875314855) (lf 13422362641) (lf 127005875314855) (lf 127005875314855)) (lf 127007083520195) (lf 69825364418639)) (node (node (lf 927837191354318982) (lf 3309873) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3154468903) (lf 131953475846196) (lf 3154468903) (lf 3154468903)) (lf 15906611405) (lf 7315693637)) (node (node (lf 13745439023113) (lf 3440987) (lf 13745439023113) (lf 13745439023113)) (node (lf 104465887019158) (lf 138553095848026) (lf 104465887019158) (lf 104465887019158)) (lf 990910679573217428) (lf 110016382146554406048989228)) (node (node (lf 6375858207) (lf 13422862408) (lf 6375858207) (lf 6375858207)) (lf 17114325179) (lf 122610379350171) (lf 17114816731))) (node (node (node (lf 1122437) (lf 3260687) (lf 1122437) (lf 1122437)) (node (lf 89464347826474012186542088) (lf 16107315312) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 99135754527523827993837576) (lf 140202699579599)) (node (node (lf 14161191059) (lf 3391803) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 109963645616186) (lf 1450033) (lf 1450033)) (lf 16040730831) (lf 1071984270166769830)) (node (node (lf 119307280507017) (lf 3424613) (lf 119307280507017) (lf 119307280507017)) (node (lf 1414163272302936090) (lf 131956831289446) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 999917878962176198) (lf 69826438291535)) (node (node (lf 10625473221738958618640) (lf 16107217008) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 17248542897) (lf 68725987057755) (lf 1153060608667254972))) (node (node (node (lf 7379454313395251101828) (lf 3490073) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831861283) (lf 10201366552) (lf 58827831861283) (lf 58827831861283)) (lf 8560262142083443753096) (lf 70925010313297)) (node (node (lf 117110136283283) (lf 3342663) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550856883) (lf 13422592072) (lf 12550856883) (lf 12550856883)) (lf 101553310987325458780586000) (lf 132506789404841)) (node (node (lf 120409073901723) (lf 3187075) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860061) (lf 12691760790363645214744) (lf 62129856946281)) (node (node (lf 11476983971) (lf 12482723847) (lf 11476983971) (lf 11476983971)) (lf 13624713411) (lf 123709890978005) (lf 1153061709118423230))) (node (node (node (lf 385041) (lf 3309863) (lf 385041) (lf 385041)) (node (lf 90673421238059478307651620) (lf 126455112319016) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5436448837) (lf 9445746397716005191888)) (node (node (lf 84023517438318590189256710) (lf 3375445) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103366241173668) (lf 139652204838996) (lf 103366241173668) (lf 103366241173668)) (lf 14698569923) (lf 7449960491)) (node (node (lf 12684861595) (lf 57349) (lf 12684861595) (lf 12684861595)) (lf 16980091053) (lf 136903762026697) (lf 9445818464106941382832)) (node (node (lf 774711505958748292) (lf 16107044871) (lf 774711505958748292) (lf 774711505958748292)) (lf 117111478853827) (lf 9298154428528259072156) (lf 17249050865)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 14362001425) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 118211393151171) (lf 123710025195727)) (node (node (lf 663569) (lf 3473717) (lf 663569) (lf 663569)) (node (lf 7449468967) (lf 109963377180726) (lf 7449468967) (lf 7449468967)) (lf 5436465223) (lf 7449944167)) (node (node (lf 48930482233367) (lf 3318163) (lf 48930482233367) (lf 48930482233367)) (node (lf 31339772813353) (lf 15033253984) (lf 31339772813353) (lf 31339772813353)) (lf 1761367) (lf 138554573168812)) (node (node (lf 12819112095) (lf 14362386518) (lf 12819112095) (lf 12819112095)) (lf 17114325167) (lf 122610245001371) (lf 2072701))) (node (node (node (lf 73735) (lf 3178773) (lf 73735) (lf 73735)) (node (lf 128104447402149) (lf 16912621692) (lf 128104447402149) (lf 128104447402149)) (lf 110514274869385) (lf 9371954918371161194654)) (node (node (lf 7748434236364146507923) (lf 3277117) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124826914795126800) (lf 123157785346106) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14966972615) (lf 1908841)) (node (node (lf 972865490711134356) (lf 3309929) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015911211163) (lf 16107044970) (lf 105015911211163) (lf 105015911211163)) (lf 999917328870719638) (lf 132507192058063)) (node (node (lf 10805813401) (lf 16912523388) (lf 10805813401) (lf 10805813401)) (lf 17248428193) (lf 68725718605901) (lf 1720445434923434046))) (node (node (node (lf 237573) (lf 3244315) (lf 237573) (lf 237573)) (node (lf 102815948431523) (lf 16644243480) (lf 102815948431523) (lf 102815948431523)) (lf 58829979639883) (lf 106389051217826615441096736)) (node (node (lf 6641530511650192507012) (lf 3457353) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550824083) (lf 16644636744) (lf 12550824083) (lf 12550824083)) (lf 8265082710607389065360) (lf 136905372803273)) (node (node (lf 1286173) (lf 3416479) (lf 1286173) (lf 1286173)) (lf 12685107381) (lf 119311441764553) (lf 62129856913457)) (node (node (lf 29139809902627) (lf 14228185172) (lf 29139809902627) (lf 29139809902627)) (lf 42336097181763) (lf 121510733455565) (lf 70927023841377))) (node (node (node (lf 385055) (lf 3457321) (lf 385055) (lf 385055)) (node (lf 12684992683) (lf 138549740404776) (lf 12684992683) (lf 12684992683)) (lf 7315497029) (lf 9445746397715736690848)) (node (node (lf 100615985504407) (lf 3490133) (lf 100615985504407) (lf 100615985504407)) (node (lf 103366241058964) (lf 126458199326806) (lf 103366241058964) (lf 103366241058964)) (lf 51133264076821) (lf 62129722712141)) (node (node (lf 14832378013) (lf 1187845) (lf 14832378013) (lf 14832378013)) (lf 9298010295745849426076) (lf 123709622395033) (lf 1728691)) (node (node (lf 1368103) (lf 16912449543) (lf 1368103) (lf 1368103)) (lf 954873085387358340) (lf 53332690034767) (lf 17249018081)))) (node (node (node (node (lf 1597587) (lf 3195149) (lf 1597587) (lf 1597587)) (node (lf 31338833174565) (lf 15033171985) (lf 31338833174565) (lf 31338833174565)) (lf 7896134315035445444742) (lf 123710025162911)) (node (node (lf 1712273) (lf 3408183) (lf 1712273) (lf 1712273)) (node (lf 12819243183) (lf 123157516910646) (lf 12819243183) (lf 12819243183)) (lf 7449731147) (lf 7449927719)) (node (node (lf 31338296188949) (lf 3440993) (lf 31338296188949) (lf 31338296188949)) (node (lf 1405154423445291032) (lf 139653010145376) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1540279456911376406) (lf 62129856929871)) (node (node (lf 14966579355) (lf 15033475168) (lf 14966579355) (lf 14966579355)) (lf 140200551866527) (lf 8191345281055680184474) (lf 1711438235534327868))) (node (node (node (lf 1122439) (lf 3162391) (lf 1122439) (lf 1122439)) (node (lf 1044931881915957412) (lf 98966247473176) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 128107668906181) (lf 53332690051161)) (node (node (lf 46732801122323) (lf 3547567) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686313) (lf 131953878499386) (lf 11879686313) (lf 11879686313)) (lf 1712209) (lf 57731273269289)) (node (node (lf 1269787) (lf 3375473) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 16644964464) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 48934106603545) (lf 140203773452495)) (node (node (lf 2617548835) (lf 10200743943) (lf 2617548835) (lf 2617548835)) (lf 1153025970829394080) (lf 53332555767837) (lf 1720444884026638398))) (node (node (node (lf 630813) (lf 3211553) (lf 630813) (lf 630813)) (node (lf 102266259726498) (lf 100066832859176) (lf 102266259726498) (lf 102266259726498)) (lf 120410282221763) (lf 106390194929469984315408416)) (node (node (lf 1237015) (lf 3260747) (lf 1237015) (lf 1237015)) (node (lf 33538930286613) (lf 119860995244116) (lf 33538930286613) (lf 33538930286613)) (lf 8855446076609772716176) (lf 1117024664621465800)) (node (node (lf 6241361947) (lf 3539325) (lf 6241361947) (lf 6241361947)) (lf 103916399665325) (lf 136904298930391) (lf 111225898279995991999184944)) (node (node (lf 55528357437477) (lf 15033171975) (lf 55528357437477) (lf 55528357437477)) (lf 55531042021443) (lf 139103053766813) (lf 141304359002353))) (node (node (node (lf 1302673) (lf 3244331) (lf 1302673) (lf 1302673)) (node (lf 15906250925) (lf 109963242962996) (lf 15906250925) (lf 15906250925)) (lf 13758980293) (lf 827459)) (node (node (lf 118208171532435) (lf 3424599) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638307581975) (lf 138552827412566) (lf 34638307581975) (lf 34638307581975)) (lf 1531274456747122708) (lf 68726792478765)) (node (node (lf 1302559) (lf 11274616837) (lf 1302559) (lf 1302559)) (lf 69823216705567) (lf 1794139) (lf 17181909224)) (node (node (lf 56628003282983) (lf 10201735192) (lf 56628003282983) (lf 56628003282983)) (lf 47833655337027) (lf 69825498701911) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p1866941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec4bf81f7022e26c45dd8bc98da62f1e4d0867b13492f1640988f697871fb43c04bc18a022efe17488f7177b249444c4bbb821625dc4b8802d0052009c01281fd134a2e5c026898d04860b0c4d687830efe157c2ac87ed133a26444da84cd0b7a10cc2828bb991a62ede4ab88f0976b08844684ba19262225a110c96312c107f633d89a080f7045406f822103fa1adc03d80e5130e26c40fb8ba113160b3c1884ba1976a224440b88ad174e260c1898379176d21b64b8802505a60b440114807929621aa03dc1fd0d6e08840fb8115030e037c02b8975000225bc4ca89b11742261c0788ba71082210c4228983100220144038855105a21b40a38b9b1122205c456807b00fa0a545dbc32b069626d45d4c7ed0efd01ee001896f00f6081c35d89a0974307dc4d88201174226920fec22103ee04540c380df0056009c0fe80e5130e26c45d4823310e620344498bb5974e2eb65cd8982975307dc4c38b9905122e9c4c1805712ea00044b78bad00fa20ac4008855028e2e545d48bb386562ec640b88ac975b124c5d1c97712e20c4c1c98391011d23363f087a683fb08840fb8115030e037c02b802b004e00044b781fd130e03c442088431002201442a882d028e26c45d389831736224c4068873119a08ca5cdc02b00520ba2466c1f7174e260c4ba896f051201f45ca8ba9102e23345ccc37906252e5615781a9068a0d2c4da87ed0785233615781a9115a25845d1832a910326444c684150aad1a66217825110f107f64ca822103ee045c08a818701be0bfc10081fd134a22044d88b97131a0abc4ca81a900b2015c4ba802d005600a40138005000225bc34c807d105220ac41687fd1002201442e888910aa23340a38149081610bc46888d311aa205c406880f115a258444988f1123e0cac1a281b1056e2e542668b9f17361f4c1e14699855e06a40158029173223444698817101a22b44b08893175a0cac171898b13061a641ab83c2975b0abc0d48ba3868a1a641e14b9f85d2260a34cc7d30fce1fd44dc89ad0e4a1eda193c42f04a3204c46c422183ee0a3c1108b9f04021a644c3818704a20c9c08a80df17452e7e1108187051e094419381f7022e045406f805712ea00ac0148003000225bc4d28bad130e081c434886b10da2004402880710aa20b4422814900fa03c43038ba30d6e2e9c4c182e31122205c47d8b9e975f23fc4a68966974700ac0148027046621cc406889317452eb64d281f7022e04540728995110226c45d0cb97131a1b144d04b938fea1dfa325c7b70f7e1f4c325877d0abe2672440c995134a25d4016802b004e00144b7823310f2204c46c8ba1131a2e64217807d081617de416832992962332110c187051e094419381f7022e045406f805900ae25d4001800112de088444081490652261c5c989950bee2ea440b88fb080a01f4415880110fa1a0c1294bab931a100c21744058c0e101428d4ba9805600a44488ba385c62e9c4c145f7930e0a3c0fb8975005600a4001896f134a081c4358805105a01f430389b1174e260c17188911126205c40688fb11a617dc3688b9f8a360ff43584b93851e0164001800112de145c0788841108a2004403887d10da2e4c12945f797322632194c057030e00041478251064e22040a4822103ee045c08a80df01ca080419489b08aaf13842ab8532865326544d282af04a20c9c19481a900b2015c4ba802d005600a4013800512de2e5c4c685f700fa20a441687fd100a217444488cd081610bc46888d311aa205c406880f12c2224c478891f05c6260c0d882b7099a2e7c5cac02d005217cc3228b8b09fa26422fbc2af0352016402b8975005600a40018b9911a2234c46a8817101a203c4b08893123e0b8c4c18b9504a621ec3fe885d111206c415b84c10bee2e7e5d18b9a973300b40138b98973719543dc85af137226d43f3836d07852e5633e89a091030884147805912ea000c4b7885310aa21643fe8801100e20ac434888100fa094c5cd8983173e2e525d3c2c706212e7e444885d044207dc08b80e5040226544d28ba1173e26325d2c6cb0fe61df25cfc2af0352016402b8975005a009c0d882b7098a10cc46888d5102e203c4b08943173e2e8e3e987db07860db44da4ba1972e26c25cfc05900ae25d40d882b7098a1c7c3ae8b650de21bd44dc89b50f121f845cec36d0f512e6e0fb8117022a00b40158029004e0b8c449880d11a62e540728201132a26944d88b97131a2e66217849708652e5e20a86d10d612d5e20a86d10ac62d5a5cac00312de2e4e341820684a3016402b80030002051c1288859172324ec4404b8f86960b925c6c5790f012e0e2408b82971713842ac8530970f12e45c34b8984161b4c3584b87855a023a5c2c96310e12e0e24187a697031ddc19985a096bb2d740074b7f817213fa5bec1510b4124c6408893096f703941814b7596ea23ea5bcc80d11260b9a5bbc801017e1ffc0074b75902e23ba5b9c5dd00d52dc64158b6f80c62db6400881e8ff71fec0074b6b801e018c3fd894f10392da64a787fa96cf0b241ab833c96cb0dec3db4b63882a14ba5b0c3e515992d7e23083d296bb01f43ff895110552d6e415807c96b3203c4ac4b57889a112c24284da96ab13ac276802296a703ec2994b51841e1ac25a7c1e905e52d36069851096972bac57e853b1635) (ReplayFast.packedGroup 6 0x213a193c7d3005a00a45e7831b12fe26c43fb87ed0fea26744da89ad064e26442de84fd11de23c44798817101a203c4b0891d12b21edc32f87510f350c9e01680270ab213845c587830a6617cc35b86dd07fa1ee44c6832712d52f3e014802702522f3c4234c0381be046c6018c0d93721f9c4d84c039812264427085390fa6300a604c5491811300e601853098171534604c99d180f1fdc4d84c058dae1df2440c54d0a922202601c5f30f72259c40788a1060130063be8b9783ee2e5c6004853929e214a5ffc6cb0db22ffc4d24c01934a1b745ffc20112fd2fde36e878297d31ee425287b6851f1dcc298411780fa0524415805992a22152001c18701be045408b800300b203944c381a9051e26745f48379072a26e42ff89b117ee26d43eb87b912c2205c438889111a223bc5fd8bfd805a00ac0138bd90efe1e044c886b70ade08bc4c6897f085e100c5f389a497f70e244c587f5135a00ac0138b8f17b2260c4c88ba70c9625fc11786c70d6e26345fcc56f0f052fde01580290fda1dfc5f6898305d21adc01580271122224c40b880d12c221cc3dc822f0fb225fc5fac6d913592fb63f6877f004a0db41638ba705de0f0c0e5823704f607ba5f4c987005600a401389b1080a0c3c1898983059e0b444c58be9136a0d2c1748893112a2034407887312b22fd41e0877f055e08e45f64bf58fa61fd43ce89ad17e71bd44d44be992ee25c43f683bd07821dfc1b7829d04720b143658218851f261c0d4805712ea000431e81b110ba1ff4429814713621fdc5f989b500562fa41478b8f13052fce3fb802b00522fcc4c18be905d12fce3f8802506da0b1c1e182ef062209ec0e5823503dd2fc628d84a30f692fbe1b683bc97db08a44bf4beb859e0c3a5f4c899102623dc5ec899117a715ac3c04b57845e25fa325c20f178d0a3e016802b0052009c5d387810efe15ac2ba86b71322263428088f1101a21cc469822f04e310bc4bf8403041e26920fec81110ed01663258379132a045c08a80df005a00ac0148027136201644c38405061e260c3bb886d05d2224c44c880d1026234c47b8bd9132215643c185330d6e0ff4206828e80b30de40018117022a06a40c3813f021625dc4b8805900ae25d40158029004e0094000896f03fa26945e989b906f60e044c5814704e2214c42a89830ffa2004174885d111220ac4488893036201f440b880d0c7a124c301896110e62f945f3897f009608a411782b70e9a1b1c5ab898c97cf1b4c3bf45058b7a14125f2c7d30fea1ed439289ac97a722744bf87e717a61e044398559101a26444788bd884e30b241ab83b906720bbc138829b039a096a5efc85512a221025eec4b108c52f564ab8954970b157c3abc7f70ef9192e4ca89b10006045c08a818701be015c000896f0c96261c078883f1082210c3fe8801100a21744448855105a1d5c0a44b5597aa2f7a3abc05900ae25d40158029004e2f744bf8b85134a06c403d89b90bf22d544c182e91122224c40b880d12c221cc3df8229045e1d5c14682b696ab01ec4dc897712e225d40158027004a25bc5d38405042a084c1c98b55011e124c20e807d0a6615644c88bd911de23c440b880d12c221cc3df828d045101ee3f38395061e0c4c3bb821500f52e164bf810b00b225d40158029004e1a545ef89b9170a26742fc8be313060ba44488893102e20344b088730f7e08a43918731056d2f8e4b88025058e2e9c20282a9043200740e582ef05e60dac1d580d917c315643c04b858abe2e125ebc6b70ef92e1601580270f061e0435b8bd7045e2e144b04bdf835225c43f38395061e0c4c1e082d1053a08625eec1fd134a2f6e10786d3062221b420d8b5097b300b4014850097af1f4c3f987b70e4626b25eac1a90fce0e5418983c104721dfa5e8c5590ef92276369886a913715643c1464b913625fc5e889b9060200ac013889d1142205c407887112ce08a411786b70c961d5c3bf87f513592f465e88bd38056009c11786b710d52f464388bcf902e22741804bbb89c214ca5ccc5630ef9226e0168029004e07f44d286d30f0621ac3bf855f0ab2158c4dc87d3133a26444c687f50fda26b44da84cd0b7a141447788f111e6205c406880f12c2234c4ac864b08661d3c3cd486b8fce1dfa434c791071e2d9a3e0c78b0b4117862f98530880b0b1c18742038c5214da03dc97712e201ec3178631011d01ee4bb89710a6e1074354808f07321f42001c0df17760394001898703ee2e62001c0df030e045408b807b1776039420286b7130e145c4bf81f70352042c015802913622e9c189831113061dd4167877f13161f4c10182e3000622444d288170d5a258438d87c10f6e26e2202c9870a2e25fc0fb81a9021600ac01489b1174e0c4418989830eea0b3c1bc898b04060b8c449880d11a6101400189a4880b21b401680270da62d441fe840f051f10bc4c6420392ee00941a2834b136a1fb43c0877f0f521eac1e186dd091e0afc03585e10bca15f2001c05712ea00ac0148003000225bc1718891102e22b447d832b051e080c434886b1002201442a882d0292101403e4815902a226a5ddcbbb132a01ec4bf89b10d6e07dc085897712e200945e789a5172e01344c689a10d8226b41618242979f1adc3bf87830fea158c4d686bd13192f361b7806a97971f643dc4bbb932a)) (q (ReplayFast.packedGroup 6 0x260c4c582e3112a0cb440788b091cb00b401480270252212440688f109fa16a42de85ab136a26643c587ab068a0db4472461d800a1e02210c3cd084100164ca811b01be00b401480270fa618742af85590ac626744c8898d0fda1f9c3fa89b5137200144d6461d8fa6265408d80df005a00a43fb87ed0fea26744da89ad17461fd44d687e713721fdc4ce87d3005a009c2708b8b0a6617cc1fe861d131a133421588d1102e25843e9880190021ed230ecb8b09c214cc25b85f3082a18744d24bf38e5e1ed2002c5bd099a13f4478880d11a62474215865507fa17cc2fc80050a6d2e8e4c885bd09fa23cc407895917e61e6a5cbc98d099a10ca400c71d1351046e400811a910305441a1411b823626c2208c36d0f55046e4ca853901be046c3c085390fa61fdc3f387f5181630244ce89b9135a26344c888810aae10445c589a50be6187639187b512c2205c4388ba3130e2e5c30e878297472e8c3c181f70c3921d64a6887497ff1ee4110892a97d700142984bdb8c061ef2002c4e91331000600089b080071c4460140018006001440080e5130e037c0008379080a260c4b7831313160c945ed8238908f2d6444a4001800a03944c380031002037c423800113720e54202831313062f6e18e864b12fd21b62de886d17b125d65ac88f28003037c001800501ca261c4008847021625d43ad881712c200045e3c983063a30444bf4001830e037c01282c7174e10143c081f707221dfc35b864b12fe2f1c4d286d10d96084c4c689ad00021f643ea899d136a2fb41b6866905de1a663d7828303dd00060c3802d0056009c3dc80010a321a641164bc792fe07dc4b8802b004e009434a8bab0432236400e81cb10260bbc179887906da0dac11689b501b200043eb856b13391d6e08588d10eb6260c18e897f17732ee43bf475b92562344438802d0056009c1638ba7080a1e040fb83910efe1adc5dc897f045a2eac4d286d10d9626344d089ad08661d6c3494bab92e200b401380250d2a086400e81cb05de0bcc1b580d90ade2eaa5dcc6b7005a009c5f386dd175626924bac02d00561f4c3fb87ed0fea26744da89ad0bfe1ee44b08817123624ac32e8659099a16f44c689910ade1e0c35b89a10e021a4a42ac4030a35211e013802902522134408887711ae211c40b896110aa09c44c18849101a224c01582e892df0e245f54271805a00ac0138ba703ee1dfc35b861d045e09c44c648e58472260a42ac7d30fee1f9c4ce89b9100b17fc3dc400180ae25d4000896f0f721edc3078609051a045a400c5390a8615144d8899d131a1fdc3be86d1178d195e31783278e7e1f2a17ec4150d55001602b8187000225bc17e82f901e2210440088550292051c4ca800301be00b401389b1000a0de4192840513060c9c11c831d12fe2f6c4d286570efe1e0435b86dd0db2157c2ac898d135a26744c884cd17b22ee421946578fa61fdc3f687e70fea26744da89b9135a17e42d787230cb2190e3da8221123508e60158029004e04a4171805b88a22122002c9b100ae061c000896f05fa0be40788841100221540a48843100a20b446d89950006037c016802b00520c9c32188e50f02157c2ac899d132216ac27e88ef11e223dc40b880d1026242c4b0891d113200144dc8395080a0c4c4c1831d05d61dfc4bf834504720eea002c05b12ea00144b785f90b06195c24a807d08b61cb43df4be58552023a5e7c8f30cbe2d5e407891e91cb25d44b787d30fee1fb43f387f5133a26d44dc89ad0bf216bc32c891b102e25843dd87250e4e01f2436c8f70f3e204c4ae4643805a00a401381291092212c406880f112623c448f8b9b1306101432187810abe15644ce89910b5613f2321c7d3072a1fdc3f689b9133a26d42fc85af0cb10c9e4d88057030e00044b782fd05f203c4420880110aa05242bf899501be14e43c087f70fce302c604898d1322155c2068b8b096e21b431c8393061d0bfe365877c85fb2654001818701be261c17e82fb05fe0c9c32189b08d67197434dc49b0f69190e016802b0052009c6068129109a204443b88d70efe1adc30e822f131a25fc21986d90f0226b42af84cd1339187601580270d6e1b745ab4327864e26c2228c95711250c9e3e9813f00ae25d40148027000225bc3fb87ed0fce1fd44ce89b5137226b41c0837b1316051c42a8801105601f43018725098a2f944b08969102e2044423891b11ca04a432d8c0b181216a42d7898d1322266427085570f260ff42d28451094d0bf6001818701be00a40138327179e0bf46038129108e21244268817101a20444b088f111ae190c4dc89b1005a009c600898d0efe1adc327842f133a0ff430e855f0a69193e01680270d6e2ffc21984cd1359190e4d881f7005a00a40138c01131a303c3c0855f0ab226744c887d909fa26b4327864317fe10cc21587bf0d360ff438d86b31349303e0168027181e1ee44ce85f30abe2e1429a86b707fa10ba600c5631801304e11087b6981b14e43c04bcf864e000c6068bcf063625fc4d88c1197ce2f1a496c957125930361938c078a721e044d84c038e2601aa193c003030e00a401387d3064e0bf46018129108e205c4b08c07133a3034607c05712ea00044b787b90f6e180c2fc8297022d300e605898d0a7226c45cbcb970f050c9e00180df18060c9c606484f924a) (ReplayFast.packedGroup 6 0x100c34dc69b0f6913ce00e802109e520b6416807c924724944914c578dea1e6a608c01f02a2304262ac89505cd314e3c8877898a3138c3bc4c4f86961e7a626c0df016d2da60078b6910b9312e39187b492c31d7449fc96112c624fa624c2c90679311e069813c988b202c3cf4c438f36310640587b4987f0b1c3bc4c3d97aa247261dc09b013230a261cc0b907aa144261bc5670f0117de2fb807c986b158c3c14c33818a0ba2618c547185f133432a4c2d92ce22864a688a0926b253449a4c2b92d62f1427d4c2981f604ea613c903124a2292612c40307ca146c5ba84fa984714f427f48fb81ca147240bc8ef01ca205c47d851c983f307c1734c2187ca13ea60fc6531121307638e87b4983713c40a94c1984261ad260bc2130d6130563c585d30f55304623185a6981f17fc3da4c0b8b7a13fc4ba87a098131e443e64c07899a1f6c3b34b5996b224ba601c2c705dd3006266875c87b70f6c1ff842e97fb0f542894bfb8df61e723ffc9510ffd2dc65b8807c97eb03041734bed818a140240ec81d00c52fae2f986748ffb031427f47fb8ffa1fea5f1c0c505cd28ae515867d1449116603e87331062245c49e424f8496093c2c285830282051422c845516d52f3e06281e1063a0ba25e6c3cf08fe0fe25e4c4e30b412f1e33e8b3897771e7c4a9881712c22d925dcc20f04852eb61b88bcc8e731ce410886ac90e310744384bab9626157c57a4ba397462b342af8ac89747158c2ba8af2973f122c1fc497792ee2e5c53186c3159d2e5e36386c114d9284639c876e92ef25dc59247138e261c4450886c514491c4e4c786c513451c465b987130e2225c40358b9586e21eaa5b9c7a70f520dbc4b84b57863a011c0944b5596021564577497795aa1b1453946b98d722b443628a6e8d731ae435d8a6292e3177c5b948f18f121f3a472c36d05e1236620986aa91271cd4355475b8eb6224a46bc55b177522e61048310915b1ddc1874877928e235a438c7370d5521b6109831090670dec402481383ee1ab2408c81711f6146a406c79b101708844a94801934219f44d4475b92ae21ca34dcbaf0a351a664a688fe8ca7258c47d4001800226c21c2c07d070a20bc49d88b88c9f134c248464b907e253c42e464989321a6a282c02d0052141208dc2c906ae0bba03dc919000b01f440588328003001407289870236037c000811500f62f1c06f800501ca261c000811b022a01ec3ad88170f0225840858025174e0b1c6088649133a192c4da836d17da0bbc33481cb0d31192e06f800501ca261c000811b022a01ec3ad88170f02042c4b08649133a15d44c6856b132210141ca89b918221dfc35b839106f20b1c5d3802d004e2f64478880d11a610bc5d58519134a1ee436587d513591926202839513720e4c1bc82c712ee18f440287d7136a0db45f682f102e606f203dc02b00521f4c03d864913061fdc3f687e70fea25bc4ce89b5137226b44c585ff069621b41758991112615bc406898d123a133432e464980f61f4c20283790fee1fb43f387f5133a26d44dc89ad0bfe20144b088171236197432c84cd0b7a26342b789908c3b138c138c7930ef101ee3c1807b13060c745e4897e80f71e0c35b87d312e200b40138405174e0b1c1bc82a90c961fdc3f387f5075626744dc89ad05de20140e589610432205c36888d1172d000601380290236037c00280e5130e000403d8271025218744c1896f13161dfc35b802b0052009c17488911126226440b880d102622b443988d311ee2ff45dc81f712fe0c4c1198379172a0cb230ec00501ca261c06f811b00f61e043bf86b7004e00a413881290352042c0158405174e0b1c1bc8395072207dc4dc8bed182226d44bf822f10f2204c46c8bab134a1b2c36889ad131a1f5430e4271805600a4424884d101a2044449887711ae09c45cf461d805a009c4388879102e204c4b088d90f721464217407b80f61fdc4ce407b8fa6261c3f687e70fea25bc4da89b9135a262c2ff807b130610145d3837903ee20144b0881710e222444778bfa80f700ac5c78891102e25844004005932a046c06f8005022a01ec5e3877f0d6e1e042b1898d0ab226442af899d021600b401480270c3a13f4478880d11a610cc26689ad0db21b2c4bf8be30636261a30ec5a90b7a16ac4da89990f16104203dc07b0abe15642b1899d132226343e9802d00521fb43fa89b5135a16f42668bcf09f90b8e4788957123901ee3e9802d00521fdc3f687e70fea26744da89b9135a01ec4c885bd09fa23c4406891d0cb217cc2fc8bea80f700b401384e1171614cc2f9878307fa1adc03d898d099a10bc32e8b5711a901ee08586d10dba25fc18d831d130e2f8c4c14005932a046c00080df000a18742af85590ac626744c8898d00f60de45ec88f111ee203440988990c9e261c2028bac80f7158c4c685591322157c4ce8649137200b401488e505c613f4478880d0c9e261c03d8b548c9f1dfc4698873005a00ac01386b70c9e08bc219897f099a2fd2324c55f133a15644c88563131a00b401480270c922394171865309fa23c440688d30866203e35b877e8c93157c4ce85591322158c4c6802d0052009c47282e309fa23bc4788817101a258446987b90be619242fc842b13320ff4274853685c700ac01485a90b7a16ac4da89990f161eac1a2836d06ba))) (q (q (ReplayFast.packedGroup 6 0x2c4c2d78b0493b72bc42d78af29297252c4ed879a93d314440bd850c93cb040418749e193ae276e3ce834b150e16bc5424963803a0b344b149d7989e1e6c4e9c701151127361a58701133e2726423879c938b0b640208043062527060338152936f011402186b4933f07845c74963819e255e17982f1050207ba4a5c94b0f3525462b7894f8da21e0a4a5cab70b5e2ad24a3c53b18151c4e3c58712927713ac60849298f262e7a493c53d18491c463c58710924b1f5c6074023935e008a48bc997124d24464c98924921b262448b490b936e2442484c99f1219240e4d9890a91cf26ac48448e3931e240a46fc98511cd236e4be88e2917b269c46f408f9346236a01fc981117900be017803e809f00bc027404b805e012a026c02f0099012604880370091006e00d808e803300640474017802e023a011c9f10045249e4ed8022924b275c0114917939a008a488c9f9004524364f08022921727d4011490993da008a481c9d30045239e4e4802291c7270401148df93d2008a46dc9e5004522f64e28022810b021401140838106008a022c0450045010e0218022807f00fc0114087810e008a020c0410045018e45e8062801f22f4007407d922e01f2431c91710c5208649d8820900724ec40148bf9276237a413c94b104d1fbe4a587ee916b252c48448439296210a41dc94b1075206e4a5881a8d1b254434648af92a22442443c95111b521f64a8887c9073254441c487b929e21ea433c94f10cd20fe4a7883e910b255c486485b92ae22ba428c963121509be45f826e832322fc0c84835917e22d2418c8bf10a102a649280a8905f24944814823928e208a346c9270d19209e494868c894f239c253447b91c611ea137c88704dd208e442826e8323216c0c840a9906a02a203ec83100f92086417807c80c7209c03148099042018a401c82300c5003e404800e8fdf200c00747138fde1c4a61dc0b3199d304600d8c68973f13c460847118fde1c425c3c78d0f552e061688cc481df00e407742b7812a0ada0d7c093035d06c604981b0819300a406440cb8052032a15ac0950569079601581e481e300e407840ed807203b2102c03b0409081e01d8206880f00f4203440b807a102a204c03d08110fae01683ea87db00b41f644cf812e133a024c0270091134604b84d089bf1dd45c044dd8fda33c226dc567187510860228420806b00d45cf409f813e137220fc045083d0fde01a83f6809f00fc02744d9813e137a26bc09f09ad0b1604f84da81af027c26c40318062035a06cc03101b1036e01880da813b0274162404b807e012a026c03f009906f604d81bc842f01145c3410580820412083c041020d07d602182168213010408440dd80620372019c03303e90866021821887f300d41fc43f5806a0fd21fdc03507f507ce01981f283df00cc0f741f1806607c266bc09b19ad33b60188cec992311fc6484bcd806a2f32685c4ab0d553426577872915cd33c63c68cf09a0f0de43db4cfd86322dea4a6c8fb148d2256172882b929a225240fc16b07791bf667f872b00fa20ac4a8881f19fa1bfc37e80629a0b02ec0914829905201f2681c27904b534062188433078a0fb267fc5c306a61e7a67ec79d0f360d4c1a885c100c50e0e1c186050f7133ee060835305cd33e60b382e6904b018c48b882499ef1bd43ce47718b5e2b7a336c66d0ee125863ea84cd12c2303a67ac3bb077a0abc0d487670cba25164a28947124133ce5ea88fc99bb202c62b4b6d99ba2ba23ffc7ff001d222e15a806316da222a462c94b1189230e4a888c299e30d743d44cef8af61e1a676c0ad02da036a675c1d1039e0cea674c3fd0d55339e49f875e99cb16bc3cd4ce395c6338633e8ae699bf202c3ce495592ae25543ce4cdd8e3a2b9a66dc6f515cd33661ab83bc99af064c0b581bc99ab06a432e48ff929a23fc28e4cd395ca19ec5714cd18ebe1e744a0cbd512811c5e0fb80df06251c5638a80690e2d333e05a87789193253c46443e98d2619fc1f44ccd841e0c32665c67b15c933263798ae6998f0dec1964cc584260c52661c06700ca1c62660c4e30bb21eac5e48cbf8b3a0a140b78b8300d532f60d081a5171532ee4ac891f0b861e7c0b18658997318443dc4cb792c22d9265ac0e50a8a147a2f2c5e50bc601aa659c5fd0cba125c28d4cb18a7613ea657c2f305de05e406c4cad872603dc1874cab8db21dfa5f2c04317c932a639e839d0f99329e01880350a2132965588aaf156e328e2a38c209943158c6024c9f80b60b9a64ec6cb193732546464c9989c215642874c97834214da64ac67b0cfa2cb2649c16f0b4920a64a7882897432e841724c91879e118a647cb0d0ade2b2a646cb2119171a0c5914c89806200d42894c8780fa03b4417893b108932161cd831499071f746304c818df61e6a63fc70107ca31f63cd897509f523ce4a688f28a3314642184c7b859e1de263cc80d183924be4a6892e98ef0f44231484b929a212a63ac7e70f0131ce3fa82fe98e31fd43c04c5592b2253462a4c6f92b223564a688d498db033c17848a7917e229a635c0b302a531a600f841b020a14da633c1e105d11f7e3ef873518c1319604e809b06f20f02617c541185d318e023822e98c31e243e54c5f92d21d9462ec9471289316e2668428977b138429748f791ee2ef41734c598e46) (ReplayFast.packedGroup 6 0x11ac27f80bf0796278c4d08d41118212744908c5d1aae0f2c38d89a116421f7c5928b230d161ba46ad84270eb9356647e891d0a3635062d58655092e278c4d083c9118223bc42885850b0605142348d411aaf1a1c3418d509a830f244d08b210fbe2c945918c310d16356a460c3c9092e13fc27d80bf084a11bc4604ab599c22ad469dc67d15f12ad66a98d61156a329633e8a8c956b35744c5c67d14e1232669c898b11922d2c5a387b912ce2594479869916362c345938afd0a361474575888517b216ac27f85831a7613ea4c5cd39156e2ac4562898b157229f455a8ab30b5614ec3dc8d6912ce2edc4428699194a32c427f858308460f7c05f8d709193338c69c88c915ea2c045788af30f7216ac4b28c0d1aad232646488f19aa62c12464c8f11342278c5898a89165616ac29d87b912ce25944b588f30d32221449184fb09fe146c1e485830caa11ac21280bf119123c660688f1152a2a1c4c187b90b56259c4b288f30d32221427d84ff0a3614742c18d3b87ca0f7c0518d6e91e323c43dc8b1f1aba29e2478c96712ca23cc34c888517b2146c6b085ab0b0612746ac414791e2051c3e78a0d8f12273e594867d1675051e69c8d3b156e2ac4562898b139e283455c8a7d156a2acc2d5853b1ad22edc4428ca509f613fc2c2858308460f7c06380bf1ae220bc329896b12361ee43da8659030a127c14c8d41028d35c66b7851a9ad32ac455b853b156a16ac50689cf11fa24744b2851b0a3a195432c87b90f6a125c0c18299000a208446788ed10b235c42c2890f11e6329427d8d6908460f9c39184d09ae3060c0538159028d35a65588ab5156e16ac65284fb08460f7c2044d3b9a7234ec54a8a81150e2a244c189c7140a2a1454185ab0a7635a45db888509f616142c183e507be050c0a28d6f0a3620bc4b587b90f6a0df469fc49f1a7d35be33d86811ab535a65408a87150614ec2d58a05138e23f448e89650a3a19643dc8d0d01be06a40c1837d1ad229ea69dcd3b19c535b624e8d5b08b61b141f1846d0d2534ee69c8d3b134229b44f18a2316262cac57a8b050b5614ec6b68bb7110a13ec27f85850b060f1c06280bf028611ac6b8851b1ade232624e88c187d6230446487fb1ae71a1c2044d71905e194c4b5891b0f720df46a14d6f8a36147424e84250caa246c11087b91a1a321e1be8c869adb14ec2d58a2313c621cc47e891d12ca147432c87b91a1a037c0d4818306fa2a846a183c1063a044c3bf8313055e1adc6b5c1f7046134ee69c8d531a7629ac53c8a670b5614ec6b58bb709f619ec1f28a6f1aaa298a6b5ca6b14ce14ec2d589c3140223f448e89650a3a19643dc8d0d01be06a40c1837d14be35a66a1810b07821dfc3c08313061e15f414e86d11acf0b4410c4d3b981a34ea6b2c67b162934ee69c8d3b1aba35826b1cb8307a6123424587a69ac319f458b4d5d8b56357447e891d0a36147432a8659092e20046b08317063a192c2c2890f11e63562325c183028205140d7864b01d9358604b8497007a078433f86811ab223bc47c8851102a16142c182e5028205142348d4a9ab31a0433f867b007a13ec27f83e5017e35626afc1af100621826aec5ab176e22145ec84fb09fe16142c1867b0cfe1a0433e83e507ce031c06280bf0286356c28d86531236195432c8495117f06bc22d88bf10c1356e01e849d1ab3102400788ce9a7707844cb8b0115fe286450b89d915e616ac6ab891d12ca1ee41bf837d1a860c7469d4d57976e13ec33d83e515ee2b246aac6d10efd354e33e8b089a8b2edc22882e905ca19fc34080c7017e0d1c3fd881d0b760f9c27d48f19a8a23c45a24d5188b623763f788dc9a9319f457c85f5162d35165a58d39168e2bac4d88b1b14ea27cc5938b0d15822d1457e8a910b5635144b3896512d623cc44289231a9213fa6a2cac1146227cc51989b3136235126a7c67f1a7d35364df89fd149a350c5254d4b868e2daa6a4c67f0d02161432c80a502b603143fd81431a8f21740d74d458b5607843dc87b506fe0df469d831d1a86247c48e88f30d32221427f851b0cfe1a042c280a509462d726a1c5ab0caa1964324882110c206bc0ac81610b0a13fc479890e9a771ee46a1891f123a20ac4428d3b05c9350e3dc837d06fe195432c864903522d6c1de8887068a2eb41728467112221442c1867f0cfa116a6a0c05916b534fe3408b5c9a7b221c22d4d3b864a161269ccd391a762c0c3048af29a7717e42ff8af09a732c7c58085f5162134de58d85af161934d63178631003534ce25684b7089934c626584c516e134be06a836b05e134b607285209a572c7c2d78b109a5306640de4d27854e0aac0e94d2584221ad2691caa9158234345a34d21992a2c9a68fcb2717f62ce268ec4b709660f4a68dc045008214ca68ccd0d1549345e2a288fa9a2b2c5c2d78b089a2734345538c1d154934460cf815281032cf433e8b2a80ff020403f863a9a1f239c33e808e93f327e459b86fb164934361bd87b899e32cac33d8b348e9712ec3a58637811218ea319c637011618ca667c087010618ea662c1a3020d31a63618b26984b0bc417b82cb03dd304604c804e981f1adc5fc897698171444287848b0bda05dc5cfc13d0886013a4fcc6f50e022c8a4fac9b3146601aa4f8ca7515822a444e68b2693c3275c4f0870113db)) (q (ReplayFast.packedGroup 6 0x25ac4798885124613ec33f86810cfa16142c1865507ce051424a8d50849f093c6b04d438e3a2d92424c83512d9093e6ca8147049e2c444248b4696d307846a2484995de16ac53c8b2b03c22efc61b8a5a849f36540a38849049d23e62df85bb16dd21265b488f90bf22b7c58688491609348e1e383ea909b21dc42648498bf207844248bbf1a4521262fc863f0c8a2124691cc37149521260f08a1b13ba266418e80c51a8a21245ab8acb0cf6158c6ad8b0691f323e45868d67161123e63dc837d06fe0de41918d4d15d626cc4f98a311a4616ac47c8a5701f60c3c189877705a20b4c02186390a7215946a18ad7123e23cc27d83e5164d18e629985310836105c31c8089043135363dc837d06fe36ac2d58d4d11f21e042b38a4e91f316ac18e80c51b5223bc47c8851102a161419282e69a9b07843c085390ace158c5df8d4d148a247c1f288f309f52efe18e80c5177e36a26d5c7b50efe2b9c3948dab1afd2da64b5892312ca22144b388f316d22bac4d889f3161a16ac2fc8da90b0a160c0a0814502862c9c1e5867d0d021ffc007885f11c206bc32d8469092a116a5b4cb690bf223c25b4cb6911e136be2dd8d8c96d3259c4798daf16d22b8c2d58da91b671e042b38a5296d31e042b38b69063a293a6d8cc3114a92da64b388f30f0214e44b2868912d6248c442882b17362b8c2d585851b5219643458141028a050c4df8b69035d36be4b388f30cfa36bc18e87810a72159c2b18a47148a16ac6104daf83c2259c41582e9173625ac49189650f0214e42b38d5915ce03144df8d449b5b13342a686549b571b2c572424f94ea29a42fc8a650b56093c5384da98a921ff26d3c0c51479093e4e1897f14021a0c5378da512ca216c44286890d16093c2c28583028205140a1845508ae1fbc404882d068e0df41954da5983a23745394d619ac22c4a6d1cca5151136560a38d9517c22ce26d0c54d008e20b421884330652367e1e2840a9b3b19f45364d959b2a051a6cdc67d16513666266871d0eb9365e51389e716e1365633e8be1164d364e33e8b3c9b2313842ad81ff81f614c20fdc1ff03f62d726c7c5ad1b1b131c32a4d8b83520efa6c4c0fb061d361e1198231037e081a6c2cb37099a2b4a6a0c53b12ce25ac47986991a81360e17184fa9b03248c32a4d7f95ce30745744d7d8e46190c6184d7b9af22b8429e8acc9af314ec2a08ac6975f2ebc3da4d7786f60c0a6bac9650f6935c625c841e978f23ec553463390f61fec2c3c68904a5051e69c86330646051c2c38a6d16262cac57a8b27178e259c4b4869918ba288c4f189a116461a0c344868b164233d452785430a36147407080e30fde25443bf8acf0d6e1b2c2008b25105a1c742668d6f85621d925e3c7b50efe2c8c60e8729164a1b2c59045878c660c8c0a38587178d35b61bf837d16e1161e69c85871a7535a63da8c1d0e52354e57d88dd15ed161e2c38d529acf1ed460e872916162c1c46ec6cb0efd161e46e85869a9719ec54548dd9ac2150c6b345879ac2161c652898b0cfa2cf40f086810cfe0de4402896712d623744158699124616c42d6851b0a3a356401e88011a96359e33e8cf514a5161e2c38ca49ac71ed460e8729151e1b2c5454bfd828a2daa2c3c98b0b0e2ff40f0867d11ba1ee459e48dd8cfa1a0433f867b12ce25944978699110a146c2c28583007a20040a288dd1ad92ff62d685b10b52078433f868117fa27dc51a89b5169220144b38cf510561a6452c851d1a970c740708d4b05c92ff633e8b3d03c220144b3892f0d32147406f867d17fa33d452988fb154933d62b9878097fb1e043bf830f0ae61adc3bb877505a61e9c3d586f106e21a4c0188bfc8b0f078433d867f0d02161c4fb8a35136a2ccc3c0877f12a215cc35b86cb15b229645a084cd063a011c6ab8451110a0b941748345068e0c9405d8cf50ff60d242c284791039355e439891d0466197468cc2af03520f022c3c67d0d0219fc0f084f51a3211444428b3d0b0e16140a08145064a0bac1728029063a1e040648573106e26fc3fd45878cfa19ec2c3851b120221dc3c0877f0ae615bc35b8b2d15a6294c3658047166e232626684308b0f19f46ab867f0cf607842c388c90a39355e1bd8aa48b0f00f41be837f0b5a16c4417865312d6246c3da8d59094617dc03e8005104224f447088610e66116c26685870cba0c940d7831d05c923261fe85a901be23243bf8313061e0aac3528d669193232464a4d198cfa19fc33d88fd123a259428d851d031a356468c8655092e2cf401e837d0f6a17dc03e8c2f127a1cca68cc8fd0a3a146c4b2867d1aae346459e4d5d8ade356e368877c8bef00f41be87b5094617dc2044d59812e024c32e4d578b520ff44b2867d167a1ed438d8c9501be23265c08c65061e1ddc3ba82d319121eac4db8d6317591f7e3c0877f0ade2b3420186cb1629051e0a3837911921f7c55acab90cfa2af23efc7df156a35265898af50bea2c1255acab51a922bc255acd610bea354a3efc7df156a2c9a6a0c9230a36230432a4ab596962bac57e8b1b15222c346ae8a748fbf303455a8ae3165226844f18b1315122bd45828c830b5635645db888509fe13ec2c183cb017e11ac6a0851b0ca6246c32a84950fbe355c59047df93c626843ef8b25164630c434583eb001e231a6a0c5ab09f6) (ReplayFast.packedGroup 6 0x39c1f581af084a1972009c7b512d6248c4b3869911e624bc18e80110b5228ac00986bb0f0214e46de8bd90bbd1aee37886bb0d260f9433e8c951aaa2b4a012c97d131e15ec3c040159b662be2009ca2b0b5207841708db50a7613fa008c78b0f521e9c1b785a9145625c40088025002600544b9897d0f0215ec61b898f122e17fc3da89671a8223cc1f28cb0800735340018c650ed617cc2ff87b314561e2c19189790f560d14172889117620cb409f85a10b4613a45c18997175925e62d48979132e30dc5df897c92f316a45ca8711177e177465f871d15f2177463b8a528ed728945158d4d13121bc43c5876b0f560d14172889712621dfc35b86930cfa32541f286d115a51dae6a6898917321ee41bc85a90f4a1dac29d83bd077606a413f865912e22474012897312f22da23b5c7b906f21dfc3b587808e070d241a38702934f1c4446e89a697331bc44b3896512d624bc415892317360ba406286bb0d2619f427c8d5913d635124c4c78b0f521e9c1a2836f0b5228ac1728971112e224444c81fd0ca6088449187b91a1a0de44c4877f0f021adc29c865903520f04157822b03ee0c4c06f89a30a3a2e626ddc3e50d2536562b18d5a997f295463b8afa98cb0784512c9a3144a1c44389cb250e3a2c8a2efc51b007a3502001cd4d000617cc30285ff1b2a177c3db837918ca1c4c5cc86f11b76225c62e867b197e00440098015134e1dfc36586b70da226bc60088e2997f2e646df8cbf09d234ea6dfc7a512e209fc1dd4dbb8f160b941748345018a1eac1dd827f0c6625c25ccc78b0f521e9c6df836f0b5222644b88bc50022004c00a89970f0214e42b3856312fa238c06283e509f9177e3c5896712d220ac62e8b9b1aa236ac17283450f561ea451585df1b76268c5cc4dbb8f16259c41582e5068a1ea43788a2b125e0ba40628dab1aa22e6c4b48c5d12ca1aec33e8dc112e625e46dd4dc18de21c4459b89eb1452362a6cac0030bfe17cc6a681e11b2a1edc1bc8c650e271dfc3c087130ed6268c65f84e915e91dae5ca87a5077a0eec13f876b013a25c404489970ace06f26cacd4d03ba078401580030bfe18144b38969105631746a88dbf13462e545158b98972b1e2c2ef8b9497331c446ca8af512ee1adc5cc4dbf8f161ea43d3834506de28ac1738971018a18ce4cb8c3712f901ce51d86890fdd000e6a6878b0f6a259c4b2892f10562e6c6d5800300da01cc31982e505d20d1406287ab0f5216a451586f11b7635046deca4f186e2bd26ddc0c50d761a4c27c8d448c670dfc3da807700e601b44b3882b1b5635445cd896b1246259442d878b03ae36ec3d5834505ce0cb419580bf030218cc60686588c6716ec319881c9b7707843da896710562e6c4b589230b5228ac6a08db593462bd43888b25164630c456785630d06356c5904dab868e077417247138f161ea43d3836f134625c2001cd4d0f6a259c4158713068a0b9417381e1018a0dbc1b88a2503c2259c4158d51173625a462e878b1b6a25c46d580030f4d36d60f089a29b571e2c6ca89710f4d1c4e6a687b512ce20ac6a88b9b0f161eac3d485a91456177c6da82e9018a36ac35d89a300071adc001897719de293a35dc6c30d7636ec389871112fa269c2bd82fe9b7725dc52a8b2f1b7315ec6ad4dab818a1bc44b5892312ce24bc6d5869309f20f9c6dbcd591abe19626dac967105635445cd81e1101e36ae4b48c5d13463656378800313c6288c5928d8b8ebe1d741588d3098ef13a43c585670a6214bc07c80f502a6169c2588c769acf1c745384d5783c629b26a8c349018e0b9a6a6c98b14d901fe03f85cc9983006c00b80428e072d6c03e8b6f127a1ccc38184cb0d261d9c23a82af1b16196a5cfc2e702b60cb251dc05910fa094c1978a37814a052248ac047086521e60d7865a8b9b2ce41edc67d164d07ee0f0869281830784593407f828e15fc03f8aed1692138c06085ff17c22bfa060cb2915da29dc060831d19ea2962060ca7715da2f8457f8c0d03c2245440288330efe0de455586b719ea1e0452c856f15b2011c06082e9112e22640fe884f045e1c5c09240c195da2f8457f8cf514b21e042b78ad9008e1dfc35b880506fe0de460681e1136a28d44fb80c1017617341a282e5112e11440fe88771aae08bc1ed8649099a07ec5a086cb166517361de83bb03520abc119887310f2114449182e5068e173248aca7715da30340f0896712d621d4415892305ca0ba41a28349068e173405c8a77146e06a451d8a590ae614445cf87868b9b26d451a86590cba11c403189150b9928ee0d4811d0efe1adc1e182af046501fe191807f1476093c577407f80fe338a08bc293022d32fe3c587ab0f4e32fc2d0407f8646093c5f0807e992712cc648407f8f1617643d58345143201fc5e48c65027e2014644c8490659093e3c585d90f561e9c14284e319123304127817900d62e0c2d280ad1a21093e14284e30bb232243c5850f0a2615bc24683f500d60f3c6494147828e36541278a95152230345408a87150a2a242d585f9140a271c6a684ff11de2edc4288221123a16142c1877f1ac61ee43da86550286127c1be8469000a238433f845a9a9b16ac2fc8a05138e260c6a687b90f6a0dfc1be87810ace158c51f8a7f017a0f9427d88ef10a2160c69fc67f1a7d35362d5896712ca)))) (q (q (q (ReplayFast.packedGroup 6 0xb7c2bf868f12f2285c1f5c82110b20faa4bcc4e90ace07fa347cc3713b1159647982df0f7218142f987b705262014415857f05ca35446d582e70e62075c062885710b215942ef8b9109d2159c12985e10a621a2407d89cb0fdd026630186050be629d42de8c4f12b220ac27a857f06961a3c29c8b4b0a9213a44f98a3114ae2d6c02c8731062e0262398cd5105ce02fc0a4468f8b7a313c4ac88f313e628c45ad805905be0fae0a480c709fd0b7e05f84fe83b713d4001837f06f60df41f581db14d60b7c18e8a4d186e2bcc34785391af61e1436887039aca2c4a347caf3143e26744ef834b16260784347895910561a6417586810cfe02fc3ff884116b603b4307851c8d1f2fec58b42df94d60b7c29c87851626273458c86cb1ac90b7e1a582df149a03141738899102a2f144af879d0a021a3c58942df94d6287c4ce89df06962c4c4cf8891102a194c110895f189e1e742e285c70e1a20744148c3715e6183c5f841db86fa0dec1bf834b0b7a313c4ac895312ba23cc41586990442248c38181db181a078e4e18a01002220a44548da90641076e4e1897f14020df41bf82e51aa20b9c05f80c5181a088439881db03c60b7a381cc0d0e060c742de8c4f12ba248c4a9822112b220ac479837d06fe0d2c282801112f227f44df8b5b149e25f60f082eb017e051a4bcc95304422574491801112b21a6441588f306f61cc40f08c2105d602fc4bc85ff0a3a356401c85ba92f330dc3c0857b15911cc66de85ff0a3a195428d803911811c0e2de8c4f12ba248c4a9822112b21a6441588f306fa0dfc1a58b9b05ca35446d582e703ae02fc0628c0d0e0617fc28e8d5900720b7a381c565186e177e4ec8a1705bd15964fe89bf05bd0fae53a8b1b06fa0dec1bf83790f2e0c8c2de8c4f12b2254c4ae89350442248c2ef831d13e628c45548a5707d615940abc6590f6a19540d4849b077a0f04414827d10ba0ddc0ab81ae8acb26cc1bc85f30bfe1ecc57e84e901f614c418783130a6e159416882d3138a07dc1fe8ad708362cc435f86a08bbf16f4627895d1246254c1108959105623cc1be837b06fe0de41a5832305ca35446d58b9b05ce075c05f80c513e628c45548a5707d60b7e07380118c060042073c82901ce2d6a001c0031b450b7638e8a8c852f2a3c3918a8a84532a3438e8a8e81cf207407387fe828f1a0433f87fe8007000c6b04123963201fe38e8b168007051c03f800314ee2d2416e8a5912fa031418e8b4504520b9c44c884f1122088444b81fd0a920a5c40287b915fe17cc27482df16ae048c56c80df0ac614c216fc645177d03c605380f0852f0de418e877f0f021adc14b8ad9008e2d5c68c8232852f158c36886d715fe2ccc5a085ff18950a3644c884f178a225c43b80c50a92011c1f28c2116ae1944219422992fa0d1c1a48345018a0c742a489b5146a27dc1748897112222640fe8221178a248c59482df100a1ee43db8aff0c0a180c38d82e10e621c9c146829716662d0411486cb008e0bf456c42df936a28d44fb837906fe0df417086030c9233541de41f983f220a45ad882d0fde207447c80e685bb29dc4bc8317168a0b740858a3513ee30dc2ef87810efe2bfc29c857b0bfe2b6459481e105d6031c05f82df11fa259428d851d080220142ddc37f190d0b7e1f286b7136a28d44fb892d176e308434986810cf619fc2dd8b330fde1b2c404870516810b764bc8b4505be0b741a289b5146a27dc61b87810efe2bfc29c857b0d6e17fc56c8b2907ca140447788f5176e194c110893118ba247428d851d100a1ed433e867b080206341bc837d0e0525e653b897912fb0784594497992fa25e4172497d968a177e44c8bc511220884329810b146a27dc61b8aff0bfe14ec402851b106614743da837f06fa0f2459484a30d3a177a4bcca7712f22d122f0c89f12ca0c0c3dc80df0bc125e61a289b5146a27dc61b8aff0bfe14ec4bc87b912ca2da45944979986e2bfc29d89b5146a27dc1bc837b07760ef455582af0f021dfc09686b706262ca40fb8b6910e608aa001c07f028e000c04048f791ee13fa388c0fb0e211dae27486bb042614dc3128cc08e23159420a85328d77084c20e8cc08c671c7459c43eb936613d429c8b4b0a8e13a407d83eb15ad177e002882d119e210c07680bf0812136e1f285008007000c2e644258122025411943eb861e14cc16882d3081a27121eec72b16710dbe1818aa885c320a45ad881d11f20f9c27e40e787ba13ea04cc1ff15510046324865480073534001831d01320042012c78b16e500465158d4d00220c746328025144a1aec49589330ca608845e289230f720dfc1be80e70a762f6428d8d59007a128c34e83c90d022d6c2fb87ff07ca02fc28040e78c661c4400a871d1ad230dc52a40258f161ea43d3836f0b5225c401286331346151c1f2892709f6269c5db89af013724746184011863a004404cc5ff1b7a19f400a4013941627fc26d8a1880230c5c18e80110f161ed44b3896912d624bc415869918ba248c00987ab068a039c17580b905c2026404d8a0b13fe04cc09e84db01be14e428e8a1885c31bc435d877f0f021adc4d18711149e2c942bd875d099a2b3a073c31d005607840eb81dd05c21a6447987810a7236f46ac84ff0a3616fc2dd88f90a3a140401e83c9103a018c42f87fb118e) (ReplayFast.packedGroup 6 0x1a64415837b1552295c089837d06fe0de41a58c4f19fe1e742d485c1111e246c11088430f69223e18e8a57146227cc4d88aeb111e15c62b88ad7118220e45b78bfb126f077417548c190be2d6c0d784c10cb9223e57584e3063a295c51889f3136626c44338afd164e1c345b7886f90be28945ad486781f60c3c46b831305a20b4c28683cd0085210e51889f31362210a42bc1e10e1a0bac5b7880316b620f425180c90146148238bc37b1552295c0898a3113e626c41be837f12b2259c42b41138be617fc6c88afc804f2fc4606837b06f2009c0498091012a284c504877f0f0233d435b855913fa285c2ff8d59123e212c43a81270e2e08c2013c3790afe009c425887502260e1c01c80370076049c0d483c10efe0abc35b8230870f0d2c41582e7017633ec17281d7133e36ac5cd887506fa0dfc1c3895312ba2ec4110892300e61ed44338863103a0cbc43d8c771051219e3da837d06f60dfc1a585c10022196432a807d16b6047469884c710de223c49b8c65147501ce1be837f0696180c416807316b50e1e1a5882b19f6267c6d582e517360df41bf8c4f0f3a1704431881d104a20a449c8603070e0cbc41a896d0f6a1bf4392870e870f20ac5cd8cfb0b82207443d81d701e1044e415834b05ce0dec2bf811312ba248c34f83870b86058432c85f30bfe3354375c7810d9315642b98a48870f044c4ae892312a608845d8882b1b562e6c1be837b06fe0e1c359c603002219242e08d5f0cb90e1e1a5882b05ca075c4cf82e71b562e6c43a882100fa20b45ad886110de223c49b881b16de28ec0d785c10cbe34c42638683056e01243644113869620ac17281d705ce36ac5cd837d06fe313c67f879d0b82218c40e8b6f100621ec42f883d035e032400388290c0603c419788b3106a248c4b686b281e31bac12940278afe22c448f895912ce313c2d48cbf112e224444c81fd0ca6213c1c38027007a00e401b89d5024a049c05c8645193214844ec40278002313c2e0834b0f3a33fc2bf80f102250006014802700020492089c7b50ca60d2c3ce8c4f0b8233fc1be837f0afe1bf434b864917e6128c392865d15ce0df41bd886703ba09ac5f08d530a42044c407823290cf20744128867111e24e415b870f03c2230428d8d5291832f4435b88c104551a5e1be837f10422d6c42c869681e30df41bd837f0c0617fc322882116b608e442c884516de0994197814901e234121c3c3870d3f275467a89be870f15fc65f889703fa256462785c106961e7467f896711620df41bf83871a320b7c3da8b730d2e33d44bd4697989e17041a5879d19fe0df41bf8b6f0dfa0774132870d04d60cbc0a4800b001a1a3434b869f04552dce2bf8991148e2dcc6a0cc3715b934661be837f0c0617fc5ad8d1916de1bfc00a4d1992f630dc4ca4cd59532291c4bc8adc997f256462785c10b520d2c3ce8cff12ce22c41be837f17360b946d582e7177e218c0eb881d01722754197887b1932094c4ec86e712492fc65f88c879896256263bc72b04a51bbe4108b5b107a28ec06480a50dde0cba632c729056e1b26364820704612fc65188bf1189720ac4cf8b2697f72bac0648a570146156c28e8afc97e326c44f9896706961e7462785c119fe0df41bf885706fa0dfc3018b5b16de1bfc59c4bbf92ce22c462785c119fe0df41bf834b05ca36ac43181d716de20941978b5b1106180c12986fd0f69210e1be837f10852ece1728dab1733075c5b54b738bfe22c41be837f070e0b7c5b78dab04ca2244197865302922da6053851c9183071c10348bb840e08aa431cdab05ce200c05288590291215e3da88438dfa2ce216fc967123e217c16f8b5a870f259c48f885910a6208442e860305bf19240d7865c813315fc001834b01322c7c4dc89fb147229e42de8c4f12b2254c4ae88f30d322ec44918a19062e0c745a38a5b186e2c0429d8cb109fe0b7c1e380c7070e0cb419581c90fde215c0a48601030219621c3c53b070e063c0c28658870f14ec27f80c719620f1c16f838705220cbc0a4885710a6210c3f7885d01da1a040d7851f1182197a1c3c3871176218c03e8a25835e32ca50cc5bd132f313c4c7c9591056076e4cf8b2a8133000c1a581db0132267450f8a6b1636263c03b8a19063a293461b8af30c22265c3dc4a1994321ee44d3896694330d2c0c5832d1162269e415899f1625263e1a5898f134e1edc4b28bd510b61e7419586eb162d269e3968b16931f29ac50f899d0afe0d2c4c7899792ca2f5442d8c4f0f3a0cac2e285c70dd6072413288251106094a4c7c9df133a287c1a587b717d2208403e882910b2220c3988c4f0f3a17142e3881d0e1a2c4a398c95912a620ac5d8832d06560724377825300ba07740a480bf05d51a3e1a583eb17d2259c4b2882b17aa216c6a88dab189e0cb42e2873110a620721f5c34b104220a442c83eb189e1e742e285c7103a15966d58265176622421f5c95912a620ac5d88731065902661a585bd189e254c5d88221065a0cac3db87b90526026460683ea8a0b21645c886ef04a50fae2de8c4f12a608843dc86030c0a1edc1a58bb106560a4c196895d124625644798bd50afe141416f85651402270c1f5456591e60b7c3dc86030c0a17cc3db8293100a15fc2b28317063a1a3c4fe89bf07d51a3e3478c371535262606382ea8d1f)) (q (ReplayFast.packedGroup 6 0x1bbc53541678696313c3ce84790aca06040af8167065a0b9c41588b08ddf2b84377831d16361d6e67a8a4c8ddf2b8450f899d16361dfc3c08cf50d6e14e42b78a4d159a011c2e486eb934e25622e4c34b189e1e7423c810f030205940b38cfb00b604a20c0c5c91006244a087c1dd1b5609ac3ad8232804f02642bf80030696009c0878a65140225fc37587b912ce25944b5869917aa216c4918c4f19fe1e74196832b0b820994401885914ea1dfc3c085390ab215bc5338a6316d205240c381810a42197420184cd0ddd00fe00c803e8dd717fc5338be114e90dbe03b8252821f0d2c087836f062e0c7408987b912ce25944b5882b0d32216c491832d06562f542bf834b189e33fc3ce85c104ca1bac3c088578a7215cc3648d5912f6200c42c883e8dd726c4518880910762c9c0f082eb014a0322282c0191205044e2ff86eb1552044c52b436f821e138c2bf834b0ae20dbc28280798ae20d2c627879d0b5217042b287330f72259c4b2896b109620ac42d892317360b94173832d0656075c05c80a50a1e14e46ac8b6f1012209443188eb1076220c03b8079030e060406482530dea2192399cc4f0b520d2c2ff87331002210c5048a170ab232642f080b916f1210e302834b0f3a159462785c10ae2044440180070072272c42c83030292227c42d832c8e67313c322863f0bfe17cc2d4834b10861ccc0488a171b2232645c589fd0172037c64f81268e67313c322863f0bfe18142f9834b0f3a15942e085710222200c0038039006e276442c8d91029226fc1968127109622c22b8c34b0e650dbe2bf834b10ae14142bf834b189e170451885710f72259c4b2882b1142216c5cd832d10c6061c1b74571936215c242bc57f0696215c282c95912a620ac5d8822105ca36ac173832d06561edc3dc81d7014a0a4c30285050291215e2bf8a3110ae1ee4625896690cb1974093804709a1215e627834b0be617fc31f86450ae2210e11c89951b2225ea2b8c9f30221043e2bf834b1322284c575810f063a291c61b8add0bfe20144b389650d322f5442d8c4f19fe1e7419685c10ae22074429883f0a7235e457187850e021b5c574483f96d205240c3851c8e6733fc4ac895310562ec45cf4263942626442bf834b04c61ee44b38965105622845ea885b0606313c19681870b82218a131c9d5142626442bf85ff0222045c56e8bd5148e13a42b385e0821f275450989910afe098c40287b9021e046408b426392ce0796415899f15c5046667f884719f5045e3018605069604444ac895310562ec411082e7065a0cac3db80bb022d044630186050696313c3ce85c10aca2dbc4128b5b127204443db896712ca20ac42d8863065904461a5872d05261c9c195870f116220ac4cf410f9a82291a013c0990afe000c1bf837d004e299453a877f0f0233d429c85590ade28f45338a630bfe043c08885c319fe06b44ae89230cb104464e18a01023201f449e882110b22d6c2ff897f0696210c4ac895312ba20ac34c8bb10442248c3da81c116de04446ab82ea8223044408f80bb0a4219740a48403099a0cbc1258732838317046c641198bfe1adc20084c1107e1ed44b388d50d3210c408c8520821f17fc4e18a010696043c410807d16b621644328883038233ec4158cba83830d2c421895912a620ac5d8822105ca0b9c05d8149065e070413181e504a6369464a484392fe28041a58c4f0f3a17044218b6e821f17fc35b8401098220fc3da89671056235434c82e70862043c29048438e1a29b241fc7250e5e1bbe53986cb14dd0f762ad886685bf17cc2ff8d9114cd009e04c8003004e0f743778c0d063a1a7c1be837f06f20d2c3cb83230f0215cc2b786c913fa25ec52285ff05be25644a9895d10561a64110892302ae17042e186b31182077441c864385d61c5c06442df8bfe25ec4fe837d06fe0d2c6278cff0f3a170441f8b6f05be20ac34c88430c862302421c82512722dbc5ad85ff0dfa1c9442b870e907f1c3452746ef804e0c745238c3715ba1bbc29c8d790f0a2b8c3688cca906f2d643ce46ef8bfe284c4c8837b0d3e0df41bf837906961e5c19186ef12b2254c4ae882b0d32088449187b502ae17042e186b303ba0bac38b80c9106e20fc41480ed0946148238bc0a30a391ace5b786b316b51bbe2ff8a1313221a7c1be837f0696313c67f879d0b8215c45b7885f05be2d6c0d786990dde25ac4918cb28ddf284c4c887b50dfa2b9a2b8c70d15c50f760018099004e0c741be837b06fe0de41a58aeb136227cc5188aa914ae044c2b8871712b2254c4ae892f10562ec411089230f6a235c2d488430dde2bf402f854107ba001446388ed164e078417581610cb61344634883d8e020fa2377c31d14ae0dec5548aeb06fa0dfc377883c91af14e4512483d822628c44f98a33136626c42eb85db00d609845b783dd16b51bbe0308aeb06f62aa418e8a5702261ed44158a3113e60df41bf857f07ba1bbc060c0c105d50f761ee87b48ddf2084377883d00160322421c9b301f6235c189830f05a20b4c0218b3908361ca459847178696347a2b8c003064602640138aeb06f62aa418e8a57022628c44f989b106fa0dfc1bc834b0f2e1c5c41586991086254c4ae82211246055c2d485c10b8615c45758a2589c62c9c0f082eb0172143a447c0df0a39210e18e8aeb0e2e) (ReplayFast.packedGroup 6 0xe441c9832109262a244eb8c2109a10c8650380170036006446f42e1950e2a440c1854902260a2a0c2ca870c06181450289c7130606145ad809916dd0a2e54385ff1506180c30285bd0f361e7c1a7834d140a271c4c1809916de2d6c0c287b712ce23cc0c3ca8913ae30845478ca114fd06163968a8c830716f40c185390a8e29fc3c289d70dae2a3a0c1ca3f0b7a1e7c1a7834d0f36044c5028983186e2a0c2ff880512ce25ac4798699124632c428e865908ee200c4308183035d044e2de8a05138e29743cb832306f20dfc1bd837d004e25644ad895312ba23cc43a8221124604442a48011105a20a440388e902ae19643da865503520ef41e08345055e044c544806103be1c34610882309a2092436187231175044e2de85490cb206b44e38a050022044a0abc5490be617fc54184e9022b16f45448c2114fe158c29784151a95044e4c18a8916b6152417080bd028d044650289c7147e30dc54185ff0a76055a013c37d06fe0de42de8a05138e260c3cf879b068a0d341a783bd0352009c2a4809916de2d6c3018659123608843da872b151902663858a88804f0dec2de8a05138e28fc61b8a830bfe14ec32c891f123623cc34c822109fe147428d89250e2e128c2dd400f8006009c0078a7901322bbc0c38a791a56265a04ccd2b189e2574491895310a225644798b1113f626e458f8a19063a2d1c52d81110b0616140a08145028630341e586590caa06bc24a885d070e1a2c3fd400f804e000c007809914d628044e18a690b5e17e40ed8c4f06fe0dec1be895912a62574479869910a20884491811314ca29d467a8a3d0f0214e42ac865914ce045428e41138bf21ed46d48583093e20a445483208133003c0138003063a02640c28b031636293467a811115c21ee42da8112830b076c5868a4b0856044408781848227202c6274099801e0c74013800306fe0df404c89df133a287c5818b1b149a33d40888ae10b6a313c4a988510442160c2c287b5093e05145ad814716250266007831d062e009c001809909ea044c145869f085616bc606846888f32a8c33d8aa088d3313c4ae892312a608841be837f06f21e5c1918d5902ad10ae67a8a4a8517003c18b831d0006009c04c811306fa0dfc1bc83230f2e2c3469b89b1136627cc5188aa914ae313c4ac895312ba1a64428822112461ed40ab853904ca2bf42a085830b0a127c1e5814516b620b42dd87ff065235cc291426589c203ec189830f05a20b4c31c89c481330df41bf837906461e5c04c810f189e25644a9895d10a20884491828b0bf21ed42158a1313aa0992215c5f911e60dfc2c18585093e1bb41e58141181a0e1e27d86590caa11bc45f428b93ba286c525811104cb30340ab4111986e34e2087c5bd0ee102661be837f161a34dc4f98a310bf2313c4a9895d10a2088449185830b0a1ed424f86ed07960504002882111c2218422d81af08d2196a007c02700060d2c0078a6b140225fc4e18a690b5e17e40ed8c4f06fe0df44ac895312ba20ac34c88510442248c17282e70f6a29d404c8a6519ea1e0451e85390ab21964533810d0a39026605f858303860262007c0270006003c5818b1b021e2b843c085390ab234e45798b13139a267c58c88910fbe2042087c5b50dd6313a007c0270006003c2b881db1332277450d810f11222054110895f02221ee2087c1db133e2c12007c00f06460dfc1be82650516224440a865312be252c6278cff08f216bc4cc89dd143633d43bf8a4b0f021adc29c8559191e2bc4023810f16de17f2145c00f04ca0df41bf834b173636ac173828b0b5e17e4627895912a6257434c88510442248c1c38119181a17e46ac86590462043401e852117c227621c3cc4f12ba248c4a9822109ea1a7c60682959ab2004432c882902c2351a145c4f513ba286c65f8cf514961e0429c838684cb2c342d78c87189d08c62fc80110caa2d6c5b784690b0507965278aa115ea2b3c3888b20801f0d2c00781db1332277450d8adf0b7a313c4a98bb104420cac3db87b917d20a4c30283ea83b716bc2fc8185989e202c3dc400f801e2b7c2d78c4f03ca2562007c37d06fe0d2c2de8c4f12b2254c4ae882b10a208844918b9b05ca35446d582e7133e075c05f80c5160a17e43da8583093e1bb41e5818508b6238403189bb001d061602a84690cb606bc42e89e31051026624f83cb16b9009e04c802714f22bbc0c28187863a2d1c67a8a5a830b02640138aef09c629e451c89b9163e15fc001834b030a15c45a381db112e224444c881510ee2ec4427895f065a0cac627879d04ca17044018859014e33d452d86510a7215bc56d8047024e04940d58a36814f061c0538148830b02640138a79163e000c4c78aef14f2138c5a3857f0696313c67f879d0b8210ac44b8891113207f443b8653109e061437f8b3c830b2bbc51c89fb13722dbc67a8a5b0ca214e45aa856f15b6011c0c285fd052a0a2c40782308bfb17f45ad818d8802146a0c2c18d030a049a2fec18f0bfa2d6a328c5a90a1e143437780b907aa2b6c2a6804716ae19445eb84328ddf356c678442b8b5228e44fd89b905ca36ac17381d7104a02e44418c990a1e144c58085390ae615bc1ea8a5b15b602ec0238bb307fe1bbc432832f1162235434c842b0c82146a432c18910c51bbe14880f0804f02642bf8003004e))) (q (q (ReplayFast.packedGroup 6 0x26541ee897a8c871fd40c8857f0f7230743da87250e46055c47c8699105624bc02b857314a5015e2bf815709ea0d2c3c186b7126e0e1c32188c300ae017c2e18cff12ba248c6178acf03c220f249bca0f0a82288c6ac870112aa2472321c57f02ae0df41bf84f506960e1c0028839119e190c2a08acf03c2028c175464389ea2c8c0f0864291f31ee41be837f0696247c4ac8c4f19fe1e742e087090e0226845678a230a821aca0abc37d06fe13d41a5842312a2269451383871052230c6078b2103c21c040ab895912a624bc4158bb107d20bac030805f0d0228ea0c8c7b50f720de46868323145e26bc5538a5503222bec013888f965e1ca459b419194aa15cc3dc837d06fe1ed41a5819118222b542a088f910561a6459281e105d602e4447813891f328b44d689590dfa2cda0c8c8bf11c1055e1a58c4f19fe1e742e0870d103903c6271857f0b9a13d446f834b063a04640ab896712ca25ac4158bd510b6248c5c78b9b05ce36ac62780790f3a075c05c85a90b820dfc1be850f0a723564431881d065e21ec0784157863a173400187f511be055c4f789cd13c5055e2e688df00061fd42bf81910f6a055c3928c1d063a27343dc84f511d624dc34bc54d159d055e3da87b9063a0d2c4d68a2d15f61564475878315aa1adc2a680470d2e20ac46a8b8f05ce055c0eb80bb070e1ffc43c83d7098e10ca0c8c5430f6a0c7447588f9007a00e44f789d10a421b1c4808877032123e618e87b90f6a150c27a88f9139a307439289379226212c4158001144622ce18e8b8f03ae36ac1a582e706fa0dfc08c83871a6221e451d85c11b0222ca489c37d06fe0c7408c834b123e25646ac8c4f0f3a20a465f85c10e12226440e884f000123e618e87b90f6a23ac2a18ad5008e23e451689ad181e1a5a47cc82b133e2c9234bc8b112b22efc44b81fd10ee055c34b48eb92a223844e6872316412386597867b1649237e2e680030fda273a46bc6d105f9232607d8567027522fe2bd894e91772d6c41088f910c217f2456c4cd0cba1bac0d748ab8ac62d8a454c851123521e618e81111b562dba411c65d1b1e20460d58b70901f12ac162480b966619ec59447df868e24da3b8c55917162ef4080872a8ed70f3421a83f48e5715642718c990a1a0af401883cd0b3e019c5ee46398c721672388c4f105a61de2328c5b10ca11bfe05c8c668ddf1504375c4cd185e059432e46e986f62dea34fc4c90dee1d72328c1410b0910262188d9f1229028e064800d014610242914639833e16922fecd3110f112564b989bf1396124e2ad826488e706bc410886088d30b443bc431f8792146a15ec16d015a00c2145c0470862367c2194191807a00dc46489d083070f3c23f808b08c504a65538d9115f5048607d88ad03fd047e1a48cf882230d245fa4091812e024c048865f0252212c48f40cb983a2ce2013c4e901f60c3c1898b8105a608544e2876b0836080a007c4e903fd000e0078003152a009c5408a8714ba04440c1896712ca25a44b5896d1096235434c8bd518ba248c15e85c10b86047c5408a05138e260c67a8a3f0efe1e0435b85390ab215bc5418a7f008e0b8418f8b6f101220ec1c3828b16b6038c0d5819102422da4065428b8d6e0a2c54784cd0e4e35ba1c3c37f06fa2d6a18fc34d0f3a1c3454442e18982100421842bd823e2f84541877f0f0215bc53f8c2f151e0a2e36581879516061633d8a888307003c0018a95004e2a040888a87023e1dfc6b18a8c82af19242518430823f17fc5f08a828223003c54840998f720df41bf879f0f361954008834d08e62dc2013ca0513062a1c19185bd004e2a142fc809912ca25ac5ea88851246252c3cf85850b0609b4236834f0286018c40188e110c20f2c374845b092a195432d8549035d02665428a870bf216f450289c713060c8c3dc87b506f20dfc1be8a890226252c3cf811104da02641a78325147e2dbc2c2854916b6214448d80108227254c42885850b06051469f4111940a271c4c1832312961e7c4f0826d01320d141a78a8f077a0eec5b782bd03662d6c2498320804f2a1c2de8a5d02262a440888549063629ec08f896712ca25ac4798bd512461e7c3cd802705160d141a6834f070d047e548811302222a1c0c1895912ba248c2de854911e6055c32c811f09fd055e47981568307044454385491522009c14587b882232a440898a870b7a28144c18a3f022229ec0c1896712ca25ac479869917aa248c3cf879b069a0d3c0c28a830bfe14ec658851d0cb211dc0758d5e830b16f42b3878513ae061c54785470dae29fa0c1c11314ba2a1c0888a7b06f628fc54885bd100a1edc3dc8a830be613a42b385310f0a037c544818312b223cc450830704022a2c3688ca314fd060e3cf879b069a0d3c0c24111947e2a442de8a0513060be4088818312ca2f543cf879b069a0d3c18f809916de22aa0c1c8050f722a0c2f98978822316f43cb832306f20dfc1be802712a62574110892302210456274871082272a1c5488113030625644a98bd511e6088440287b9150617cc1708a3f150e152454184e90be60452170c4e912f2159c2f08a7a83072a1c54881130b7a1e7c3cd8345069a0d3c0c1854905c21ee44b3896b11e622844918659070e29ec181842b821a13fa1c3c983140a16f432a847316de23ac32c81a9077a) (ReplayFast.packedGroup 6 0x8e62a384fe835f1ed41a5882b07ba0df41bf823103c20bac05f814710be0e1c0d7849b0cb508c60ad88bb164905663da83dd06fa0dec1bf8379064628544c98a9915d2291c56f8c1d0e4a1c8c1c3882115ca21f44618861004e2b742fe8c2f00be056432d87550ea22b8c0f083e882af170c0ab4191942616f4118415b8e4a2c920abc5c10b7a35b43928ae882530d2c078cc4f0f3a16f466d8ae881df0d2c18e80ef12b220ac4cf82e7018a2b8a077c31d02320df41a58c4f0f3a17042de85af1322284c4ea8ae90dea1c246b688250e4a220c3da896712ca20ac42d8013971e219449e400b89c2138c69c40018b9a237c1a5879700061fd400085f30bf2002c69c8a1d161613842ac801314961e0c6c88c0b153a02e41bd831705ce11442f040138bf2286c4ee89990c06181418e8119022e1ecc078838712b2256c4158c5d065221e46d587071b15002e2ff86050bf21fd41a584e300260644094800b062e1ccc2b8895912a620ac4508bb105ce0c0c19680a501de2f7c053400b8bfe180c30285f90be60d2c0ab823908f2313c4ac895310562ec4110832d06561edc393871d00fa208444188590016052402e815b04a6075c175400b801602943ef825288f317fc36483290be608e40ab86030c0a0d2c2d485c10b8618fc320850f017211e43db896712d220ac62e82e705d6131e111876488f30d2c3938b5b08f21e744ac895312ba20ac110892307ba1f7c35944798e121c044d08b6e825317fc36485f90be626b45168a5515f604a46c8831710862f542f041918bfe1b2427185f306f61ecc09482390322313c4ad8c5d08f21bd457c8aa5171603ec52944798bfe1b2419485f30eba133426385211b222a5c4a884788a432b244a88af70cf62bd2263ca4512a2125652884298cf6293a203c2b30e121d7a1eec02900560baa194c6b70f0508e64df89cb1b2227620c8c37b06f217fc65385a9107a19042e185c10be6055c3d98603070e35b40c888f882af27f45048d91142d04a60948a548027138c30285f90fea0d2c18e81190026055c399895912a620ac5d882e7171e36ac196832b0176075c0a48859172208843db87270e3a094a0abc31d139a04641a58157189e25644a9882b17622e6c1738b8f1b5602ec0eb89e30bf2288c03941578f660dec18e8119021617fc30185f3069616a42e0863f0c8a190411c8157063e272c3b889d8863f0e1c6b6887903230acc384889718ba1d8a0abca090ee2285a03cc0bb03ae01ca02bcb8b193202ac3954013863a046408584e30bfe180c2fc85f313de26b45168a2f135e2bec08b8559177a2e2c1bd838707fa2a9c08087830e561adc2d485d70bb6313c018806b12b2144413088d507aa10d45b78ad5098e1534214400191be004c02b80790006173446f801300020c8c3dc8d0d06f2055c01e803913ba12542d789d9189e256434c852282af015c3da87230e4a1ee41be837f183a34342e688df0026000c00087f5069603c44ac895312ba20ac5d88851124606440ab823104cb0e1c43e888704ca056423942658cb6132c2c183cb08b508c604b80930cb5087e3dc837f1a1a17dc2dd852282af03c44ae892306f20c8c4cd8a4b153a055c2b98265159630bc578419181e22574491837d06fe0de419185af1436266c5258a9d02ae20842b98265159621844ed8541115903c61918c4f19fe252c2e085af0e12266450d8d6c80af000c2e688df00261fd44f789ad145a2c2c2d781db189e0dfc1be895304421ed40898b2480031fd41a5831d0232015c000896712ca20ac34c8bd505ce2e6c62780b9017616a42e085af1932277450d89db1766150c18f4001863a273427a87b90f6a307439288eb0d2e278c1be837f063a0464078884b105600046d5854f032216bc62781e5987a19520c8ca1b116503c64ac89130b5e313a03cc96517aa278202bc31d023227bc4d68a2d161616bc0ed8c4f06fe0df44ac895312ba20ac4288221124636ac3da88eb15aa153411840138b9a000c3fa88df0696138c078801312ce25944b4896b125e20ac34c893517aa216c62e8923189e1e742d481910e02278c1a5879d0e021c2437a8c4f0b8216a467f84e30afe13d402b8079065a0cac18b88570a1e02e4175802b044a087c11181d703ca1c8c35087650d0a025c26284cd0c9a202419487ef16d2101a0f2c4e30b52143c05c82eb03ae00ac2bf83dd0eca025c326880310b220fc0f243dd8e4e094c4418a291049015e1a5879d0e121bd42718c4f0b52170467f837906f60f741be837f09c60d2c290850f01720b9c175802b0446153c11287650e4a1c8c02b454f812e34c2290c5390ae63564437897b16dd064652a85730a1e02e417581e11649004e3fa83230f7234343da8379002600f44b989bd007200dc4df89ef139615cc391878313ce1adc45f802713a227642668541086214840b0c65311a1004e68687b906f21ed427187f50646064460e87250e46190c3648013194e0f744ac895312ba20ac5d8892302c227f45048a27004e285a0b0c37d06fe0de427a834b070e20a443e8907126e170c2a7815980ba05840ac82eb127b0cbc0eb8252926f20a448384f508e623e42a7c65b0cb213342a748f9994e16a42e0850f107a02e43ef8b6e83cb13340f243dd8d92329c1a58c4f0f3a16a43808a4f15420f7457a483d930e)) (q (ReplayFast.packedGroup 6 0x2a244eb83e30463170c6b64207923e32ec0e0881c83c70d340c8c7090f3901fe53f807f0f7225945ea8191030d06be34c88f3085614720c8c951150216f44eb407f940a271c4c1837f00fe0b743da896512d22f5462e840713ae170c4e98d8a82b720a44168889100e361c15b826b02b30d343ce415798be1eda094ca8f05ba2a5208ac8d50811044e2b1852f082a061a051c0ed0a3901fe3618a8880bb01245484057879e11fc1fa4049800600044dc89fb147229e402b834b168e01fc18e8a5b0fea2d0c59581e10d861c043ce895912b62574497887510563174491867b03f60bac59a83d50cfe1a0405c805d15de0f941f3897d018e02fc56d88190fde1b440248809080e0acc38d88130459017658f857312a201742888adb09c2002c6178b0080ff29e45a38b2b139a1fd45a1405d8b5234ac271850e80af00040018b490fda00045a3400787fe146a000c0030b9a1fd400080030b9a1fb458e8b19000e015c03f87b680af0d2c02e40078006173400087ed16322c74535837b153e015c5708007014629340898959022a20ac4ef899d143e2b841c3834b12fa2c4a08cc0c707c235b208bc37f06fa20a447485c50b8e35b4203870905661b1c2678762822b17cc305860f160625e457941138be60dec54f834b143e26744ef8c4f0f3a16d42e285c70e122c0c6b689790c1e2bca003c0010b9a000c3f6800681e30d2c01e837b0b8a171c6b687df09ee02fc2dd851c80272094441834b002501ce1a58891102a08844af87b5189e1e7439285c50b8e1c246b640578006173400087ed16322c741a58a6b00e6002c02b8c4f12b224bc41580a3149a15cc1948b1303c21c040fd8c3905d503be1be837f070e35b434f8a3a80af002c3d9834b0b52028c52685730652143c05c80570f3a33444ac882b05ce088c17540a3863a01e64e68b1280e7173400180010fda2c64003cb1d0696001c02ec96517aa1e7402bc6f5162d001e60e8b168003173400188df0696000402b8a650b7a313c4ac895312ba23cc41582211246001c3db8d6700e5001e1bf837b06fa297c3fa8a73000e17cc2fc85ff14d2299c4bc8a3d018a15240f182e680af000446f85cd0006015c02e80738fea29ca02ec05d1ace1eda02ec34b00e5015e2e6800111be0d2c001837b14be1fd402b8a3d05be017202bc0010b9a000c3fa8a7306f6297c1be837f138626045018a0111be042c03c85f30bf2180c2ff800b0f6629a44148a67111215645de8b8b0f06015c08086b70b52175c2ed8c4f00d600c44ad82610a22317415a84350eca1334531407986960176539805d00e725945ea879d0dea29c202eca73000f3074538400191be17340018001000e1fd40ed834b00ba01cc2f986050c0617fc03c85bd189e25644a98bd5114208843db80ef0122286c4fe8a17014613a42b383170bc103be01c803b13ba26fc4ec830712f2272a048c95317620cac149807d1042220c42c873080f3017403985ff0be6076c56f8091062e15c4131407386961ee44b28bd501e101760ed834b00e61ee402e85bd007a211c627405d863a017408c81db1322275408b4073863a017408c834b12ce25944158bd510b60f7401e8b8f1b56313c3ce832d06562ba40eb85c10dea2094431888306dd00f618e8be2800f0dec3fa80070be617e42ff803d00f20244051807313ba26fc4e5897913b1028e50d89fd141225e450b407386f617cc2fc85ff02260d2c627895910560f744a98bb112b6317447987b30c060df41bf8387105a016405180ef017e031c0a4832f00e61c2415982490ec61fbc32383c709f501ce627895317620d2c1bf80c70c060e1c02c85f9017e0524197895910560f740e4807282272a9c52a8b0b12f22bea077c2eb044a088c0f084ff0c8e1d9459240a386960f742fc8b8f05ce36ac6a881d7017e01ca048ccd515bd01e62de8cd5021d00f61a5831d00ba00f44ea85bd018a3154627405d942616f40628549012100f618e81190bf20d2c01e8c4f12b2254c4158bb107ba2e3c1738dab00f100f618e81190f66180c2e085bd0c82264418f8ae8800f0d2c077812912a6257411089230322001c2d7803d13de30744f5403d92a608843da895910560f744ae892310a22ec41be837f007a194408985830462056c1e586ed00c234f41c3403d8f6a20ac1be837f15d230743928264800f04a44a982210696256441583dd12ba248c34c887511e624bc1be837b06fe0de4191805d007a25cc00389bd0072002401b803b13ba27544df89ef1396278c33d85bd0e02078436189e705d608b40fd8027018e148c15984f90bbd0176094895d124606444a982210f6a2ec44ac8699105621d41be837b06fe0d2c0ab805d00c207743ef8159052a028c05f853b0a8e04541c38005105a11cc02c88ed1036201c32d814900921344197872305661d54124820704590456392872f154e29545858ad515f6045459740a386fa0dec1bf8379064628544c98a9915d2291c56f87250e460e1c002847315ca20e4467865b004e13340518adc82b30df41bd837f06f20c8c2de810f142a264c54c8ae9148e1c943918387000a2b9441c88cf004e032456e80a30a821c5a0abc12912ba248c0c8895304421ed41a5895910560f745d888f3125e055c0ac81af00be031c17581e104720fa40ad838687d323cc4618d230a05) (q (ReplayFast.packedGroup 6 0x26c44f98a3101761ee44b389650d322f5442d8c4f0f3a078c195832d0e0e057c5b7881d1082214c02e831d062e295c2b08afd018220fa05dca3113e626c429c80bb063a295c2bb85610ada2b5c57e8aeb01e3032c4b389650d322f5428d8401078d032e039837b0f6a3074391872506de0f1c05f89590b7623fa05dc5390696032c5c782e703ae02ec2b485550ada2b5c57e8a570d8e011c0768725098610043da8bb5086103b61be837f146227cc1c380a3814620b205dc34b15d603c401e8afd0ac2295a051ca3113e626c429c834b0ad215b456b8a570d8e02ec43c87ef0e0e13241eb879d18de2452027c03b0696000c59f80a301da0de41bd805d063a26cc5198afd1552295c0ab80fb009e0c3c189877705a20b4c299840d0085050e40380371b0d028e001803b167e0d2c02e831d14ae06ec05180ed86921ee2060c6990286051407681c90a460f243fd40a381960df41bf805d063a295c51889f3146626c418b834b01822bac10f896712ca25a434c8bd510b63174627879d03c60f1c2e385c50dea1c94401882510b2211444180a30b6a0f2c17540a3817e13dc05143cb844a075c11182530eca0cbc24b80a70a45087e3da8c1d0e461c941b780b9017e04f42dd804f08460f1c4ac86990a460f2410f43c7989e078c09b436f870e0d2c3ef82eb03ae078409b8c4f12b223cc28183c70d1904de2e385c51ad9030602e831d14ae28c44f98a3313620d2c31e84f501822c3409b834992ca2f5416fc79d0e022c9a09bc37d06fe1ed460e87230e4a20b445a8349017204f409b804f01be108c2a9851d11fa2f5462781e305bd0d261c3834b0fbe0bac0eb81e105be313c4a988510d1a0f2c2c142df8b6e16e46b640c185be02e406040f193e603c4518834912ca2f5462785b515d50d263da8725171e075c6d5834b05ce2e6c1c38aeb1aa202fc2da8d6d0ffe313c229832992a60596428858281e30df46d58b9b069603c44b28bd510b6313c3ce8a3115d6171c2e286f5002503c64f98a310f6a1c9460e837d06fe2e3c0eb8dab06960b9c5cd838702ca23f45758d5101e228ec627831f906a257a0b2c34b05ce2f5442d8c4f023e28ea065c8910442032a02ec32313e100ee6a685cd0006017401d8b410fee05943c042df89c6173c2874165936a28d44fb863d0a7215e42b5855f0aea29645768aff15b209ac06286110c1e259c11c8b5b1042218416e8899178a213c3fe8b5702ca06c216ec6c7018a0c746a88879036213241f08b57109a245201dc63d049609bc2af857512ee00ec69d8baa807709bc2ba856b0af214e43fb86110c1e182401d831d0517293c118c67d14a500ee31e828b0e3a08c444b8891113231740fe8221178a213c33e8095007608e45278ae3159e2d6c06287fd0d3e22bc5ab81650b9508c65cd82dd12ce21d433e803b0462293c571826b159d0b765cd871d047219f44f18a23149e2b8c5678b5b10f209ac4a1869e85172c8c1458899178a294c5738ad3018a136a03dc07b0c250ade55082958cfa2a92145cb23051607841a282e485173054584426b808e031418e88f3109620ac280812505d204446d583e1078e03845cc405d8b9a000c125825112ee09ac4b3896912da20ac62e826f0a7215e42b5855f05161c7402e867d012a268456789e3149e1a7c18e811110122bd434486990a3a038434587ee85172c8c5298bcf15cd09be3fb878084d71fdc60e8b2315a61e040f085390af215ac5298d7f04cb0c74062826387ca2f02128c7f70aea1e02125cb37049319f4592403b806e00ec4f181e1045d025604b80950ec908e61be87270f6d08c6212822983c2288a0abc31d062e295c0ab8aa8836f094444c41578376158461440a9817e051405441138e3a1eda02ec34703ba0acc12586f904dd01261a48988804f04440238dab0c22183c01387b70e4e20845ad886110f206c42648519024d009e3d98d6d09921d7423b89148007000c02e87f500ba237c0248a95140a271c4c18a8714ba2a3c01385f30bf2181430185ff150a2a0c274811314fe1b1c26681b702ae20a403f895304420b743db42078a9a0a2a0abc7270562055a0dbc4cd0d8e180c3028a05138e260c1be87b3105201fc4ad8c5d036d01fe0f1807f103a1704383879a80ff170c1a7879e804f237c0248a8f00ba2a545438a5d00fe1b1c26680270f7225a462e8229036f274c3ae4115899a15346d681c10cba170c408402780922a5452e8a8711be0174547807f0846304426686c7140a271c4c1898506f20dec53d80270f6a259c4b2896912d623545ea8c5d1246078c3ae87070e0204545418207147e159c07d88c9061e04e40d481b70eee0b4c32d80db0b52219a103c4cd0d8e153402389151b5a10c41e285c30b7a0fb44628808822b0df41bf86c70a821bac6b68b6f05c2011c460402780922a541bd8a7b06fa0dfc1bc8a5d150e237c02e8a8f00fe108c60884cd0d8e28144e38a07130a0c8c39187251516001446782311506009c51f854d008e081c08a8958804f159c07d802711920c3c09c8493036e0b4c06d420783c60df44e38a0506fe1c9441489830a9a08e446a820684631c9426686c7140a271c4c185410462256c4ae8c5d12461bac0e08d6d0e120acc3b34231938e2814392898303c6275c2e082308473078c39284cd0d8e28144e38983122a) (ReplayFast.packedGroup 6 0x1f65108019002e242203bc34b0b6a23da039c7e7186d01860cd810480bf063c5ad405d841e090202dc0190036010202cc6cd1a4100ee1f28b2880730784131403783c20992013c60915e9004e0dd813c801f0b043b6400980123532006c72508021a6a004c03b000618f4007801300e600dc13785790ad6157c2ba8801069614e402d8009063a26fc5238a49148a017c3088609001900261a5853900b6009c02f800912b2254c4158bb1044200f419687b7137e29240c58609012100261a58c4f001216d42e285c7112200f44df8a490c220482004cc4f0b8e078c2e2882511060d2c3ce86f50b6a2ec4110805d065608e40048252806f01cc009834b0c7a1ecc13785390af215ac2af857500b600dc18e8a47137e25ec522805f078e1b1c4ac895b12a623cc62e8bb10442045c203805909fe1c1c0634037869614e402d8801004e017c0308899102a213c4af83c7007200dc4df80c5024901861be837f069600f46a88b8f05ce36ac4df81d7017e04dc1e3897501cd017e29c860f094212645d18a490d8e011c01e81b70861009e1a5805b148e275456e8ac70c121b1c02385c912b2256c4a9884b1056235462e8221004d01661a5882b07ba23cc18e87b306fa0dfc10f8649070e045c41488e9120e0164304805f099e1b1c6688407044601245b7405f88de13242a884fa80b30dfc1be8005123220b41a5882b07ba1ecc08b838711e6184c02f846f00b2140c344868b017e1fba02fc37d06fe20a4474834b07ba045c26786c7080e017a02cc06100b101ce00989ef135a28b4039826f0af215ac52a8ae9063a0d2c03b895912a620ac5d88221171e0b9c6d5832b065a1edc5f481d7017e062c149882d00fa1fbc441858680ef0d2c627879d0b8a171c2b2882516de24e403b870f133e22445d8822106560cb43db8be903160a4c5ad407780ee20ac34482e7017e2eca03bc8b112ce02ea03ac7f719e901ce51689ad13de004c1a5863d06fe0df413785390af215ac2af857514aa2ba457d8ad5007a0314307826b113220a44ac884f10ba313c5ab85c70361004e1a5826f0a7215e42b5855f0aea01cc02d80130f72259c4b2882b0d322f5442d83dd189e1e740f1832b065a1c1c37a815f1006216403a831d148e29242da883e80eb0d2c1ee815f104a220c4048b8f05ce075c052825300ee01d443187ef0b6a2b740038ac680270d2c02d8013063a26fc4bd8a47149203c452240138696016c31e89cd1002004c4ac895310560884571803d137e032c524405b812627f4509805b141d004e1a5879d0dea1c1c0f18c4f139a028c0538c4f0b6a0d2c3ce86f503c6028c383837f1006004c4308039006e26fc4ec81b10a3a049c060c8311209029e52389d513222b1c4048d6d0d8e011c462872509861ed45da8d0080e70d2c4f789ad145a29545748afb15aa0c7401e80c504d6011c44b8891113225644b381fd0ca62f143dc8d0d0f6a146c280837f06fa1a74251842702b5004e1a58c4f0f3a078c37a80a30e0e0df409b80730e4a004c42487b481470df41bd837f023e057c44b889103fa2ec4110832f0f6a1c8c39287530e9e028c129888310fe050c03e40a383ae0714115404f84fa0272007c03b0696000c0278b3f136227cc518800f0a72030407680a3063a295c2bb85610ada2b5c57e8aeb0c22183c006c00d12a60244609400d8696313c3ce81e30b8e171438086f5100620245b7885916b608e44b389650d32216c195832d049a0524053800d0a3e100c41340ed818228c44f989b1069618240a28afd12b215842aa882b14ae00f457540a3818228c44f989b1069603b44ac895310562ec4110805d171e0b9c196823917d22bac0eb818b01462d6a076c0c1146227cc4d8834b0c7a313c0b385c70b8a0174448803d0242295c308856115f9030629c8a3113e626c431e87b301da030418e8a570aee15842b68ad715fa2bac363860f078e25644ad88f318ba101c08b84fb023213fa063c0c71ad903b61be837f0a7228c44f989b10c7a182c304838710522bf442e855d0ac2155456b8a5715d60b7442383c681831ecc51889f313620d2c060895912b6254c4158c5d17622e3c1738dab03ae03b4575803d1aa2295c2bb856115ae2bf4363860f01dd03b62aa80ed0c1e2bf2060c37f0a7228c44f989b1069618f4627879d03c61c1c06083c70b8e183c4018afd10c215742b081b115ae295c02dc0c5007a016c5ab40c18a7228c44d8863d15d615a42b68ad714ae1b1c02385c8801f003c59f80c112a6088431987b6828b1834305834b189e078c2c085b70b720cb45b7883516b625b411c412186961a3c4318c89047101761a58bb104420cb411c8be903160faa007cb3f0be60de41bd8aa900ba0c7452b80c112b204844158afd0c122cfc18e8a570182254c5d8895b18ba25640dd837b15521ecc51889f3136217cc1a58b0d001e2bf43078157028a072410f87070e1235b40248225098d07264f98a31070e2c34479837d06fe26c431e84bf0ce217542e889f504c2017c23780590a061a243458b7680bf0df41bf882911d235b426780c71845016602c805f08de140c05f8a3b02920724197421f8eba089c3b1414595d6173c0a241578b52051633884bf164e31a4380875c81830d2c16f405d80ba2cfa05dc32b0dce1eda027c03b0696000c0278539167e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ea243ccaf90cfa2bd2437c6ad1ae21ac21b3c7410f990d6e1ad835900d50d961b3836500d5219e1c4830c90cb095c19d454f9456153a073ca2b01cd03b651580ec849f28ac127402594560092263ca2b098d00665158018802f28ac00b401b9456006a24bca2b1a6911e6515849688ef28ac23c426d945611da025ca2b00950136515804c842f28ac10b406b945601aa0ebc26d03ad10361a0833b033a1032357ca2b0966005c00d8019008a1aba431ca2b0bb6175c035455b89c2156c288486181a605d40bb80ef0eee143a42fc28103e5217651580ed0f520a0c17a45059456006c2824859896e12ec60c46778f9a1cc418a46738ce619dc24380d690af13b4082435f94560d7a429c28505060bda426c5bd1901111e51586d10892111c2bd804a8c7f1f5c31f403f9456006c01f473394560c4435887330d5921264a0875c908f2c6c3ed8b3e908b02ac08248438d621aac15581f4908309dc0c343eb8fea0faa41fc10106291dc60cd8770907b052c1a0483990f6207239dc73b0f950c1e1bd8306906b14f463f483181ae19ba413c00314f92096105824081ff03fc0a680b69043157c297481b9882320240cc4b70dd5116611088510f721ed42c18299093e116240bc2150619204e2408462902314ec2fa8654901f2ae433d8aba90072ae40f08a608ffb01942f8474781121d1a3efcabf0e022ae23b8c0b102a51d9e36083e50a8e316a3aacab1018a290a02dca2b002e016a21cc67b1625043e0878ae10b6a2c0a21bc437087212423a9c4a908fa0b123a7cbcd0b4e16740b8848b0be11d160d187308e8728ac00c801b002e242a399c1a1042d1cc615584b3945612ca0afc31d02bd00263d8800883b71f5c0ed400185b60002359c7d90d6517ae16989e48bcf28ac0b6806a88e71d0c046874483b3179c03385ea80ff1f6c03f415f8d8a057a015c02b03b106be29f81ae80130b6c00440018f6200020abc31902ad024e04984728e5f26946cb41c58fb20712170c5471b5d025e2a082e080bf025c02f472b8f2232a2030c0b100c11c5e46c870e87cf02c41f3470f9456005c00d801909351bae5158be48967006425946e786ba2e1a35dc5f90b5e1952359c5ff18391a86167839b06191a7e3c488cc8d3b1b1c6cc469b8fae1e6a34bc4f30ef108ae1a5822a8d1f031418c82e68d1b0d2c3ce468583a207d2326c7e719e9049618b81248c9327241724647839a07ba322c38f0f99190e3c487e10821190600f80308c7f16f43cd46338bfe16f428d8cf30f351866163830c8c2713a463d460f839607ba301c5c507c213ea2fec3950f9d17de277877881c7038c308851c894b13c40a887930b41126624c84a50eb9179617980ab0925177e0d586588b9705441a045c98dea31f22e1c5b50f3516ee0a885a48b0f23f447d458199d607d22bbc1f70d6115c609e813b015604222b4c3790f711596069850e8ac30c441b7830e86c3007c06c435f86be0d84035455d85aa0b5c48645538f361e7c383834f1039154627085590a19153e247817d00d513562ce859f0f26064c0b58152898322142c185850f72127c0c480a50532353a0e0c4d50ad219ba0b1c1c10caa1964260816316e1148e318852187321f3a28fc7e10f1214663a083970f9913e65058019002e006c48644f7805a00ac349411789c6045c5e444db93fe006400d801711b513460bc803081e30bcc057849281cf03c407340ed81e203b202dc0f100b500960788024898f03c435d44b381e23302042c0f10109128e0788cce810703c4041404181e20102043c0f1010d010e0788042894303c468d404581e2011224dc0f1136d125e07885e4892703c4657447981e22eb223bc0f112e101ae078806a88eb05f40b8833e88df19ec04744538c121ed2227c16f02a510ae1b6817702e61eac213c77505e110960bb81bc881b05c40aa405f8932017a204c4cd196d101e2ff865483b3077c0ec8b6a880715d46ad43ff818a00e21f6c57504990fae36c878487d31fdc5e943e78336041a1f1c6290a610f76081831487af0a741e043cb8c1214721e4c78d0ef10f1e274878b0ef10dfe30487b886fb17d428e405d8da601721b7c2a904310d56403888c86930f645b542df808e227c45188a5176e21dc427882f09f62454093851d0b5212fc0d48bea85bb14fc47d42c18b6a1e7a149c5b509fd0a36266876483bb07745cc418d8c1e063213ec195021109de369878280f71ee45f4807a84d70a9c1a142658a7e1ff4304881682bf03140af42638b7a13ea126c7f5180908ae62a879c844f07d435a42258e1607ec23a879a83230d440c8422389c6144a10fc579002507f63b987ca81d703ac28e41d7900622dc1aa41c9880632d203bc0c500ed07163928bda836f17d4617400d8c1e00320d8c6190f9d063e0d2819f067d062e2af826e82cf19fc34087fa82bf078414682e8824b07845d081fa81830304092415b8cea1dec33841578a7e031460f88fa8293112c407844e82431b4409041458da2107a0a1c38f026f1f9c3e741218cf622f208fc53b11f62dd46d441198cfa239a08bc4b30b4903c64d1867d135503be06982f081db0dcc1ba806a81cf093c2ec87ab0f4e0d941b3848d00d5032e29f8bec818f039452d40bf8cf62caa05dc53f0ff9029e19e82770685028e6248341054a340a048c1e11129) (ReplayFast.packedGroup 6 0x26bc21f84430d9a12f41b786d70da211ca1b7c7730b3214bc3c7819d074a26e43ba836f08e61a9418880b109aa276a366c01b002e27041fc436f8f1e0e943ba86cd0db60dbc46684bd0ed219bc4ab8986934727545e6805904ba26dc4be89d50f1e2f3412e81a500b226dc2f9877506f20f5435b83f707f6006c0348617193a272c04089cf19361ee4369896712ca07bc4978bd5134627241a282ef104d27960018ab493c319f455c49b78f1e06941bc884d0036005c48149878f1e1b6c4db484d8be6185c5a389870f7225945ea8aeb164e2ce45a2884d163519e63f887af075219e24eecb470faa2cfa4dcc0ad1371276e0588107137204f24ecc4ef09e202124eac2a9055a07044e9c6b51935272e4b98b4916821f6458e49c993f21e724e2c78f010126be1fb83fb003e27024b6c43d090a0fea0e0c435079a0fda02cc05912da26ba02cc0590b3e070400c49c38a52107a2cfc1a5033a324412e41c199360ab40e084351a49070602c8c910b3e0aa41568089135e008400e837907aa1adc1fa806700d207040a981d5104a09743c585f31a4a107c30a852d0a52173436586d300662e9c3c087d3010226fc42cc9f910b22ca24dfcbff0d262ae45928aa116462c4c56784098e3a10222cfc78f055a02244d78021003a20940a9806707ea10d42cf49bd84b2074a4ddc39d073e00624d7c021132b0fdc407c80f1935216659d86f31681203e36885cc8dc31fe43b6459f9a4a326a0e0c1c1066306940ce825d8b3e1dcc2d141c180321bac0e082a50eea074a0e0c01d00321bac0a982a50b4a1ddc0e940d187460e8400c4059866201644ca89af087e110c21a83f3011602341d284e3003a034408b89b90a1d0346271808d0116007428789b910b226ec0e086250c2e034412e89b68383138c28789bb177a03440e083e904bb1e043e981e68413000c56141e78006203a0e0c1c10dc10346168801d04120c4412e81e701a2041a0e0c6db136e1fe40e049b78f1626da4ddc2d112e203540f5806a90b3306442c84b50b3d26e60b68152936f26cc4d8425d83a6097411e49b3930e2d1a4d8c003158126be0458331011a26541d2805909c6008400e83f500ce11fc0a9859f10b2326a4d5ca870fae2a524cac05909c60cc4045801d0f1e18ac2ce811708ba054c0b68995134f10fc28749a393f21a3453081fb1571266e59b8abf164a2d045398aa70df626661a58124932b00841fa413b8d6a07443bc40db827204ec0b980da92e30dac177405980420fdc4be80588b9325c45714059866202340458bcd003a00841fc806702a6264c1d283d500b226542d186250c2e17244cbc7ad07561e9a4cac7731a4221642cf49938f1e18ac2d1405980b20fda198c331132332742e646cf8d9e34824c3c9871689263e5918729164126263668c9a930f1f5c58d43318f260b546288330930b2d2457f85ff1639257e4af8af493032d0c57d85ff16310cc6198802112ff0fdc4bec6d1193525ce4b98b430fae2c624b9c7d512e525e658f8aef0a762c024b9c7db163d0cc6198896d89c625563c9893785aa1de249acafd0bfe2c6a423c92f0d262c9a19bc71d12c10cc61c7879307aa2f3419884e9066e17cc30b8847124b0d743d64847968a211c5a58aeb06f2255219bc3d5071e2f3401083f707f210fc19884e9090a0b543c986b7126e168c49a83370e3611cc35281d303aa2494499c66f076219c2492c847168a2d2c1bc893d12da24ac499822115de2494570496d93f225b4040869312bf17fc589493392662f144af43318f2616742d286250c2e0cc43d685c9968a211c2e449718b7a2c4a2e4c5c915d525b65a58aeb12ab25544afc4fb0b7a2c6a4aac8ef04421ee404045c996962cfc58d85bd0b922ce24a5c94b12aa291c2a18ae092ab14ec29f8a4c92972bcc56e85491491250633e8b20927b2bcc56e8afb15f224e62de85c8926f1e4c49b845d06ca1eb249bc7930b460cc43d64847908e2d1249ac59d09c60fe41fb8485086a12f248cc2c9057920f61af883c922f2ccc2da8b0691271b2c449437780ce01a41bb491389e22df2412c4e3022e32442d241e983d22092486c2cd059623fa485c1ed05ed156e069855a828305045fe48f7855207d2224cbcd089103d631888f6816f03d405b48f78c5e12ca41fc2d305a2343a18ac6310c5e20fc10a831505a223fc35a4315842a0c5447b852d1a4920fe1698017042a20fa18fc34b0d1a0c7c19649098b5636a2018c51113d200c2483c6d5081e2d4247fc41b008923e6081889691ef0f7418a883f112e23ac02043dd87460f72476c7310d61232620e839307222322475c41b0d69237e1c4833c91b7120423248d9820213b429b425d857e0972468c3930dd60b1c1c888cd80b60c42464c0191185125e3188103074602245c086a9092e14dc2768082918b0b1c66648c38836107400b80449183006c00b8019122d22f61638888917707f429b841d0e1d22de0bd80d8916b124c06c88b380ca07ba458c27b013922be255841e915b08541d0830c912f1cfc3a0805a892f125c2758536912b0a7404e47a38fda0eec24787a304fe01ac0b88475067a0a6c16a825a911b0eec1de82bf02ee01aa444c20f06210dae1b5836900d50346068806a910713bc27888bc90ff15645de487d8dba2fe2408c5ab07ca360c408487b8da2)) (q (ReplayFast.packedGroup 6 0x2d9455046e195da2a4c5f68a588dbf2afc6278a8e8daf1c0434641838f1e060c412850f0c5a26e2309c59d0b4a067c4dc45d595860dec5554555856e09f61bd8ab4827304f44b1827d027110d62ec8034830716740c18554833b223c391871d1659003e0078793086a13bc0ce83cd079e00842e686130036326c3c98c7b0bee1de425d85d48dab25f41fd459989c621fc2cc85328bab0cd42d345578592155a2cfc2a5053e0a1a2ccc62500b515b63bc82d705aa12820cec1a50339155e16a81f085eb0b2417a443f80062b1218fc5d500d50c265588aef00122a0212fc08b063d089e55980e51485070615687ca82e30b1c4b840598bfe310a007c05909161dac0e084e30b9e089c0b8858d034a003c31d808d09760e943bc830913a5003e2e68171034a01642c681c110c6141c28584e309161dac31286eb0a66016c156800f072225f412f443d86d60bc212fc76b07ea1ad43bc801f00421b8c16c81ed06d60bda007c1710c4a069402c848b0ed6070427185070b9a14cc02d82ad0b9e10f4007886282e317344be85cd087e016424581c109c6141c431850b00ae0fd400f802102e2169c3ba8c9b04be1b4c3c08957075e0eac2cc443f80b2122c3b58612801f1fd4007443580b2122c40783f4863f02341d24227844e06943e486270c56167c2ab42278f1e07042718059044e007c1e7843e844f0704271878f00b2122c1fa8435063e15b43c7839519361cfc36a813b044d15b60ce8c91002e10fe0b885a6833b022c0ce8c910b4d0c7e02c81c10f1e176c271808d011232442d38c3b02a5070602c848b179a070401a83fb003e13bc21f8171063e1e2c2d38bc30ad916ee3f68c368adb15b40d285d30f1613bc30983a5187e1b5a18fc05909160fec01a81c1179a0de42dd831f034a184c00d897d10990c7e02c848b179a07044b6803507f627544be85bb0b522d1401083791312216418f879b1936254c36a822101021edc38d84bd0d6a006c1c981f48c270ab415489d28b77007c0b884ef0f1e169c2b6c1a50f9218ac2abc6eb13a505c60b8819d02a50bd61af82f48aab138c2ce85a100ae26e44d344d98f26244c059859c88431e4c27885ba882f1e4c30940618a6e14bc2b3806086df1d24387431f93ba2d1211ecac316920024549412b8ee20972090cab300122a0a02cc12100b21e4c41283350c3902ce64883cf010d016602c878b132d0166090836f00b202cc4c88417074a0c7c09583e90b9904ae1b78417074a0234271863b0b9a32644dc88250eea155c1d2808d0c76156464c89cb0be60a7c154885906f20f5435b84d90dc610842998781108a04ac1d580ef047a21040ea80810f72259c4b2892f17aa1a4c55c868d165113662ac89cb0be6216435b86d30a0a020426c89be8a0b15942878845019e23fc299441786de0e4420b855507d214122aac4170be60de41ea86b70aaa10fc28485cd0ada1b6e3698c9a8adb272c42c80810f72259c4b4892f18ba135c0ea84d9058e0bca2aac41706de17cc27183d50b9a143c3c089b9075620943ba8c9b139621641bc86b70da21b4c04087b912ce25a44978c5d09ae075417784d98006200c53e44d78d26110e5678b2314da2c4c34e8b24882f0e441b784e309ae0fa420b84d9087e15b437280570b3a09743ba844311121b7a26cc36f0d9e32442548932882f155420b44d799360e441b784e30b9a1b4402b859d04ba1b3c3ba89b909ae12cc35386a5097a121426c46cf89c609744dc850e8aaf10d41f785570156021220bc531177a016c08084170089167e21a86ce86df022c2cf431f816604842718379011a022415682a9053e32442ce825d1372143c21f836f063e15ac2aa86df0d9e1ad218fc4e3192209744dc859d0a1e10fc18f8c990ae61dec66b83c302de054c00f841f13a50c7e4e5813f0eea0f5435b8b4513f21b6c18f8ac08db70bc4179834503aa27e44e4884712b11b3e1e6841e89af32642b98311088702c4083431f964e19f418f8a8c86df048427180891372143c21f8775053e0aa4156808d01660dbc370848509ae0fd21b7c43d0eda1f4c3bd83ab05e21b3c4d840b38242138c02c878f104a06741b7862b0f921bac22180b309af0f344e940b3810a02cc3bc443d887a121426b436f82421e3c412819d1372138c2ce847f079e269c1fa412186de04843c989248a0b185c282459983e20a1a138c4a1094504864ea836f179a0cc40e080590b320484138897f0d9b006c25d8679993617de369822684e316643c982cf0bee09c2237c54715e509c61fb86d104e213c4237888284e30b3c13841218f262f34489859d09de0fdc090808e8b3316645e6833106f21b343c986788d9b2134282c0170a0919e6489859d09de240a2ccc793179a0cc42cc84438036005c687436f979a0cc44b6805913aa0dbc22186cd074a1b6c4d789b9087e19e43e186d7119b1fb43d346d78dae1b5464d47c3858e239236bc9b10fa60092366cbcd06621664366825d0f861e9a221cbcd066207041bc8443074a1b6c4d789b90d9a11cc2ce8617109a1b5c36886dd1396079c3b4c2c712ad1b6e5e685a50eee13bc278804100860c421b7c78b06dd110e5e685990d9a110a2ccc62b0b3a11ce27784f1010d110e4c9825d0036005c37587c9011e1ad464a436f93aa25b40e08bcd00b21e3c4d1819d0b32) (ReplayFast.packedGroup 6 0xfe41fd85f100421b7436880650e96096c23a81e686670f3c31b80d709161dac4c885cd0b1a162435b8863066600841f78c9b0da628542fb89f3187e0cda23fcab30fbe2582199c0d70b1e16340078332879f173406b848b0b9e1b52199c12b0306029c16b84a284930a9c15186b4840718ac31683670035060e16a82570685035e007847f003e008427783cf079a173412481830b3a097426c8c9d01ae0ccc4be878f135e022c04488e5139e1d2410186db09271adc3718121080a17da199c4d512da056a06bcc9d079e13bc2ce878f0eea008426c801f09aa0f341f783f101ae1b6c199444f9372113c17843338dc60ccc045808911ca1d2418785f6866709740a989b9089e01944ff40d78ad6035c338415f82be2a4a124c78b0f5a169431c87790666113a0c1c47f0b9a13bc00f800f0d9a0924315862d003625f44268d1100ce1e3c1fd81830ef624aa124c6cd132217cc23f83cf0b9a003c12484d7092625f41ea83fb00ce264c36d86b70dc6272c04089cf10b2205c4ee84a08927135c12483cf0042007c4be83d507f6019c4c986db00d21adc37181ef0a0a205c249899b0959141635b88170942124e249826e89af0924044808d079e13bc010801f07aa0fbc1f4863b14161dd436d85591396022435b86e3102e141425042498be6278450a89c513b21b6c0f3c6b71396008433c82490da2086430c81e684930f544e7885913960fec040846f024201a416381ef05de135c1a2879d12b223cc4c38c1d049127663128629003527164f083cd079e13bc010801f07de282c3ba86db0b3228544e586b70dc617dc4e2830f0ef627642b283378412048642c89cb087e000c090892512662abc19b8ab68b3318a42ac8598942b12ec3a44a0b8b4a18e43098d11089e019436d89ff93960204612840893c3185c30d801a8d9b264423f83cf09de003c3c9863913c21b343e989cb0c5627fa503cb130fb62c920afcad915da29dc5948b1d02be2962501c6d118211b3623f83cf09de1e4c31c85cd001e1b3431587e713ff006c495c36719351b364f0847f09de1e4c4c885f30b9a1b3436d885907aa1adc3bc82c90102092c49589ce93f72a7c2de8a98925727ec4f4892b126208844ad8c1d0f3610d621a8b1693f72c8c2e48c7893e731ec33cc3cd004219e2366c47f079e13bc3c985a5029618e44c885cd079a00844f98c7b0d9927d616483570535278623f84ef079e1e4c00785cd13c216924f4c9e9194927ce1e683ef07e201ac36d89f184aa1b8c3bc83330aae0a1c150829d0d6927a633e81fb14e10a6e19d829b077527863fb8779066609bc33383bc93ab2b4c5388af9151a2b9c52989bd07fd27163c08cf50ab2271466285a50eea0c3a4e2c81f1a2127064de8ac90a9629224dec53d0a7e29124b1cacf15c6152c527488395020784532435f86be0cea26fc35904aa220a23fc96302561e4c23f89bd09be1de2395c7e30e5526f6095879312c611fc64988658b4a0ccc3bc447f92c604ac3c9800f137a136423f82d510c926f63c98c930c7226f416a8ceb0676096400c84b70976274a4decc930842343a23fc7930b3a168423f814b00d526c60a78342932f307438e8ce6932b12dc25d86b486ef0b541bb8211003125fe16a808292c71734271897e927b1b441fb4083810a021c041836e919b24f457f45d5932e2ba2249c579092510d62de8ae6885b16541a14377937a0062095c5cd02561e2c21a88cc825726c42e6800f132a275464d86d10d961b4c02b83f500ce01a4245812b06ee10b43bd857307760ef404e8089037912864e084ac885b138c287861313962714204c00313c22492095c6d100ae0fd4033848b132601a436589cb0da6138c1ea86b7025614243bd82f312c60754307830d10b2020420485f3137e223c26b85d48813097426a81530782022404e412b9326272c271850f0aca033c42c8409025618a431284a10be60dbc108830d020a14cc1fe8081111e259c26b88d515b22d0453b8a59163a1334023842c8d9f1a74591440989c6143c42c80cf0aca272c04089d9080a1b3c5618ad916822aac59d840916391b3e36789dd911e135e4b3896512d224bc5ea8c5d1392135c1a281d505dd1b3e27185f31302097436784d5027e022404e83b9068a1e744a9822117620adc2aa87b7198e1c7455e49d991ca041a31bc08d0c6d264e3ba899293ab17341f489949337266c3ea89ce9337266c54749c1924a2ad433e899980122a22256cb2b158a2d245a18a79152a266455640d781ae022c25686ce825704ac29849b78af209ba4d8c5cd0f1e326c368805707ea0fdc033848b09c6269e4c9877893331c044cc49a38d062b4a237cd7b159211bc56e470f8e1e2bfa4cbcb410b7a2c624c9c7770b4a18e463541b18f1e1f940d8498981ee016a4c3cb3b162e098c57349358966016c189488f9a26223c55e4933957e00245474925957a002454640b181620102101c4e9040523960d188e4920724d45a348e583360972444c61b11120972447cc1d157d22260c9867482d705ac635488385720a1a426c78f0b4216943158c90908f2bdc47d8a50865f2be447d8a5285232b845438bed1499094e197832d0522094a40fc16f103d203e54b88551545200e3bb8d2713b11f266ac8a1e8e1f2bcc2de8adc89371c3c692849a8edb02ac02046e59572))) (q (q (ReplayFast.packedGroup 6 0x26443f947718ee22b4235fc7930d7d220622f84908d7f0b5c44046b98d721afc56747f393aa2c8a3c3c7f30efd00fe30b861b007d19b63f986d90cda1e1c02646bf8d7e2c82517ccdf0f711cb61f3834286432bb45948ad9152629dc01b8a58807f136c01f86790e5a122401b83208ae304dc13842098f26021410485a0810b129412c825504e202120ddc1bb0ae128ae0268244944b1f5418f4a218fd6174c3734a1d871e1f3a36fc9d70dbd286606282ea9417159c29749ff935227ac5148b7093eb26844f18a2316e127ce18c8c3293e31fd465547a38ac62fda259c7ed0965121607d87a31b110a961528340889b1e7c3ce86710df61722225c44b158e1524522444b8a8e153452342c5889a112c24282c49027169c40985a08b47168c54749a393462b4245ccc5d11450a061408032907b03ec45c47a38dd60c4235ecc550f3d13e61c787e709671e8c373428d907a2d020a9c6bd0519016e259801b00b613e40a98c84814f029c12d49e1859e0c322dfc5bf035b06b432c408f873a26ec1cf801b011d24d633e84348ad317fc2b448d18fee09bc16388d1061a199c1eb89348ae315e42b849dd85a6041a36ec6dd0f0919b633683ea9223276c568424d8af6093239ec3970e79122600b801b09111cf63f1873d0f991cb600b801b0032238a244c01912210b6600f802105b10096244802481331f5c04c46fd8e5a1bf22a9c1e30aa5204629d881092ff0b5c4bf431587420c523d1c7a309b909c63c9827082fb1e4c0be49db8dba33ba04ccd590131130601484c082c735640b142df8a7e0b7a221c977088504563ed81148ff302546c546fd8fae1bf2336c7f90cd90a464a582908c671f5c319429b87160a6a3d2c19b13b50c563a083148f471e943d1469d8fb21a7242ec06910b9028e16480a293870e2c4fa44ad8f2612b2101c78f040500de2a580368d770084421458d8fae1aea073c78b01cd11863c9858c88571e3c23043b1876210aa263c215098d03362ec80cc887f1e4c21f4193896e270a0b5c19302d5153e142854e93b3252c57d8a5513022f1a423c847154527162b3878291c31f6447049bf95c21f5c57749b9876609124d7cadd129b252c4a6499b96ca2a7a131c94b04c60a4242fc7f70f0f15e43c3466d8586090c12281cb10be07cc1e182830cd922265718a8115d2273453246f3850201aa0b6c0ad02da0362099cced02651afe35f8a6c8b472a243798a8c891330542e9878b172a11dc5c184891112168a198c3310b45264618b831d1481261e38a800e9257003c286408f802e023a489c3e515a9239633d8c8a91bf2c943918b2a8dcb1b94595484d89c6173c2b5850c8edb1db44ab484990921e6a41ecafb15d2251c58c480d95c21f6c5744679802e19e23fec7e70bf91f7e5928b231626172457a8cdd0d6504e6069857302711eb629e8545148d1e9e00f81048ee32b4c3948ada8ed7263c595474b896a118a3a3caf916f6294a36aca9f153229ec6d48a408d9f12e425a83d3010d05f6278817c8d9b12042d346798032006c04746478c8e2b3a338c4351675191e590885515e903b62ec84e30f161eac3d3836301da123424186130445176e0a88086816f138c0a882d7016d172e429886282eb05cc0ba82f0854b0a9419e45a38b3a306c2d1407d803601f2066c4e30a1902de06680b68b332a341a58abc82b31c340ac458d859220f4035417d85ae05f22c4c379077500fe00b803e8abb1744248427584ea191a2aacb37162e36143ae450b957e2d9455345078b8e171440e450581e6010226bc4e3169913561ad8493859e237a23fc86317911186315873a866b0cd423085a6887f0b5c2e5431f901a1eda138c4ef0b4216740a5845f00d505f60a88913014e0cf42d38863026e05f424085f084131ddc1a14153859e157209bc5d1063d04ae1a8879e8243118400d40d780d21ff2007c6b701ae122c0958c9b0b9a1b4436586d303ce1dac1fa850b0bb2173c43f8021001e1dd43c7879312ae04840408b3b16821c7421f400f8b9a04ac00781371936173436880d70916079c2ed84e300ae04ac2d382710ee20fd400f81530112022c010876b10fe173c2ec800f041110fe4e58003087e2b0c557847f156d082636589cb0da61b443a485f7092630fc10442719936173406b848b03ce138c36880570256169c1fa80210b9e1764431850b0ed61b4c36585a9001e0f5435b8c7b13e209c442c85f7095a1cfc4e5808108861e6c4e7444392b2256c4978c5d13d2110a256c4ef0036053c2d344a18bfe2b721afc7930eee164405342f595c21334563420194ca080454c42b981161d1a138c2f5059209d41af412b81ae122c2e6812b0da9079e36883fa8257035c28385cd02561f4c3c0412b8b9a25f409580d70307122c1fd412b83ce189c30a80d70b1e16342c4800f0a0e218c15c83ef0256029c0c182d704e10ae606b85d910c6176c28385cd03ce189c30a89910b1e16342c4848b001e0f5435b876b0b3214cc64d86d304920fe415c8249010212841b58408894729b456786cf1625128642c85f307720a1c69481d501f615544df43f986b60cfa1e7c67d15c5079e0f3800f0b9a035c2c6848b19361b441fa87e704050cde5ea858683cf173406b848b03ce176436a43338fda00920f3c9910b9a035c2c685f30916003c1e786370666) (ReplayFast.packedGroup 6 0xab43688169883e349208dc7670551042631d88ff0e61029e0538342812b0a8414e86ac810f0a8c15386ac806b171c5b840338066326c0848c9b006600d40458a210afe021c01083fb09d21fdc5f384730da224f438a8c11067a0de41c481bb06be111c04a811b039a07ac23040958e2a216419083c915761f5404a871d13aa04a20adc317154902561ad86b70c7a28943db896712ca25a449788a117aa31744e4875d0ebe02540b484bf08e20abc134815b037201ac12b828703aa0604250c4a11511060627b80430301128657a8aa119fa293a1e4c3c9151d0d7e16a87930ba204dc2c8835b0de50cf61af844706b60cf21afc35f026d11ce3fb877e888f1174327433d85aa1e4c19d833d04ae052c2cd864f00d50fee4aa808687932ba41d6cb2514aa29cc01b8ad4866b1074410408799361e4c01a8473006628840438715001e09ac2f840878066326c3c9803508e628d42ce85a70ba20544043841907a60fec12ac5750f0500d60198c9b006a04263658786806b00cc3c98c9b006a008408484e90fee2f9c19a86d1083e0e9c00c837713860a0412a43a785aa008400e8089071a1d2452b433595521df42ba841e84ab0b540e581cd0d6a1d9c19d410992aa00d2021c67d158100d664d8aeb0066288464d80350e2a1b4c3c98209021207c4041857100d2137c1ac836f029e135408480830da61e4c10481f114421c542d385a107a204dc54982550b3e0cfa01ac03314421e4c64d8043155208240848045006a0f442e88137095a022456b87150fee137c1ad888d03e10a4656a871d15a5098e3898b2a826719f456941098f26054436684a48067326c13186cb00661e4c19a801d00420b5439c829101161cdc43884b90e2e1aac10582130396073c4578c110212046c3fa876f075a0e9c3c28341026615f219acc9b04c61b2c3c9804305221cdc51a86ab0b4e10642ed429184c600cc64d86cb071a2b5a131cb3100660de43c98c9b066a008416a83c907122cfc27482630da61b4449e871512f20a4408d81eb039607341a084610b3616442554263993613a44e5808d011612e410581cb02360a4420987170e3612bc22383d5117e098a148c9cb010212844e788030ce1098e4a58ac5129623343db896711e61a6437089fb0522098c2ff89ae967f255419a44a190b2272c04089cf0fbe1e6c4a98443044216043db87b907ca12840914b338f3625644a988f3044213ec1f2858087930cd416a83c9090216444944939896a12c460c492985aa1e4c2ee826d06ca1bce12b8340866b2cc4046803319360e2419a84b5146a12c42fb433580662cc423983350f26169c0a88938866b11cc3c986f307920cd404346cd8d9a24a2598c03319360e341c5836e95d713bc2788082808713bc278804295af1cc437582170d591d9e156874885530aa435a46f389e20b5c1e4403388ea00ca243c3e5159111d664d823f8d962e4a021c043008a1ac201ac7930b3a16840a7873107a20112019c793006613a449b803482fb2c5c59b8767164500d664d84b300661e4c0be84e90e9e11d456b40338f26326c259817d006608fc49c82d5006a12e436986d112f21bcc19e4035804200d42598ceb04160d6c24389790826111a4bcc9cb0d52020249ccc9b08e6020c3a7826b88322d7a11fc033193612cc0be89cb0f2608fc01082d504d61b4c3688081083e1aa452b833b054e1d22135c2d519361e4c13546f38b221de211fcc9b09661e4c0be803310b216a44e5808309de082411f86d30da211bc04089cf0fbe1e6c4a9895d08860884491858107ca2b745708ae905ea101a11fc85913962aa41fe840f08de0204575855684130b243bc4121841a0aec11f40858fda2f9a019c7931936129424089cb0066022c046812101061c54042825d02961bcc368871704121c6c1ea8b3115de2c7c4bc89389663216457bc05915d7366c401c67d0fbd016658b8af9167619c402c46f389021c544bf89cb01020fdc10486d30d5233ac19d825700d612ae24884af09561ad2354c9cf0fbe21641a28357089a254c22182210b020f9456e8ae115d21acc573458195922b3456a86b315a5082625c8ceb06b612442578d0a810b02343c984b5146a11742588c190da60d6c2c086b4806712042528793193602143bb84ef01061c5437986d1155226c435487490542200c15382090676166c1ab835b06b210dc12180328de7120438a808509de129404f841f0de527ee4fd86d48aaf155c57340858f26326c2ce85a1029e0dbc04285f192fe1de22abcb1715f218cc59d4085810a12043c9827107a20d64551833b0aae1c5426f44818fda1b9a23ac0d7010623fc1e984810be211d4124825a95af16843bc8c7b05aa23fc0304ac595de2c7c49ccb43167a24e45a44ac19b762b4a090c08d011613bc090859c95772bbc56d8a9514f2296c01b8b2a84d71de44d8859104d61d22554c6b10d560aac3a44aa38da6083435846f38f26326c4bf808307ee1de452b874904120214401814b0b360cec24886f291db23b424d46bb881e1aea549c7490bed048e0918b1e94eb19f459b49b18f261ab410881cf13621aba52bc7930d6a126c0e789b094771e0c21d8242946f19f455047678ece2b4a398c6b10e621aaa519c6d3083e2e245194a35896a12c435544b98d5a12e43584a33883e010c35849d594e2)) (q (ReplayFast.packedGroup 6 0x28c056885c881b0d8c3c687a90f56123c164840d04f201ac0bdc17b05e10b8e1718c30898b34cc16244c18b5636b4171c2e3194512763ed870119c90dce1b987a88127332457140118022024c32c43cb879618245d7440b8c1231621ecc39506250cfe286858b07a50ce6288848b193108be19f8775067100ee01d84fa83f304cc56741ab8a5a068c398409b8f12190c1338cc3074d00ae2d58c371b2a112c5f3874d12ee1a5428b802b159e2cac5278a6d099a1f642fc80471b5a247c48e891b11aa221411089150862160c1f083d9093a102c4658887183a116a015c5ab186e3654225802b07ca136c27d8a5b176e1f642fc809a80571d346ca89770b5630dc2258a4515b6298c3ec85f90a42196432a81ad099613140158a97023a0de45e5896712ca23cc5ea84ff0172141a08ec2c70c321014109802e805706a42fc87d913a2283c4c6802b12ca34343dc8aaf06f23362015c31b035617e43ec85ab176e13ec27f83df017a047401584c112ce21d4119822f05660ac40fc45218bf21f644e88a0f0b56247c48e891b11e6088427f84c189821ed2283c2c70f860bc456c83450581136e2a485ab172e0f9426684fb11ea2edc43b891d122a29e43ec85f918610a263f6828889af2b7c587844318fd135636984a489a31fdc2ba86dc896317fc2fa8aad01ce2a72257c79114390a2627085730512034c2ad8565091617b20fdc79b16b207ea022c345008912b62248a4e8957072c0174099921e25644b385830b0a026423644a995e62bfc2d78af0894b0b1c0a2402f92ae02ac0174489804221ba0b0cad914b229dc5558aed15fe2ca401d8047196a1b140b0842e88fb0a4c280803b80762b6204ac095142111b63cd879f08da05760ae81d688e31e4c5e444658fda2f82230c4e10a6614bc0d18845020a143c00f85e307e91126072854306f90b5e07d80da84070b5c10140c789ea15cc0638b54835b16c40d6444795c62c142d58b128887043c5878b1d0b562bb221bc44b159a152c526442d8da60512215c2630dc9108651a846287f7068c1e443f792ce1ee2120c24304820afc0f943c98c6a039c31d43a7891e17a21cec96d07a611f42548464841b083415d824286ab0dac485806a856b1dd40a2428981aa15cc430813c84cf0db43f687a8837f06fc1448267040a0d5415a439b87fa32d21bbc0e70c4a14a4554436f80462ad21afc39b0f9d0d063a087ca867b222455842a984260c320a5c6d316a1039e2e6814b0b9a1f9c64d82a901ce1e3c19380168643078c283855285eb073c0fa40198df20acc3af4017802e006216ac20b0971006e5708b611625006600d801881d7180407541198ea61122073c2a901ce18b431580170033006408c42a98f1e173464d87e70a310a9617a8ae8853b13fc57042878b4e12c41e8881284d3103c1e9425989c6168415e822284af053440942498aaa19f45928acf18022c4a104c26b0035080e16a8d0e839b2ce459386fb168906e61e886aa83631f8c46e418196262b3c6d68a4e81cf18ac316801a81a715cc271856501a6172c2b984d7001e1e0a066c0e7019903b627185d901da1eac07384d10a25052e3f3878f0c5a14820a2c20f0e6633320a1c71d15f220d45694135946a0f44398407d993606e4007405b8836282c49d402f916a255a011c7930066008c3168142804700cc64d80230d961f8c395842b0e6a1aba011c0330f26326c3f3838f09f2050c60483670362080c2f986270c56225c460805b00fa122400c8017004600bc47387430a7616f43ed8c5712b225744798699124613fc16e8c2f0cb202e426d88e3035215ec09a4137873a0d9a08cc1190cf1023e1ce89bb0036005c473867d011d046e5c18420810f19f42e44033993608fc0194045988a1ed2019c033008a06940a7862901121e4c64d811b014e1ddc043411b8112022c3a4802105aa0e9c0a289b0810f326c0198045034a12cc0cc86290c3602243c980870da61b444bc818f077209cc12d4087806601143148793193602240d2814f014e25fc259808b0c36272c554840f07a211bc31c8ce30b52216404089cf16661f7a022c03319360114259848107120e2c2c7836f142a24a425b85f703cd011601987931936011436986d1010e1ddc27784f109d216540418181132a185c0e789790681021e3c9893719361e4c10480450e2a003c42c86d10da600cc2f98137139602044e7808712fe020c0a882490c4a0dbc08d82a507fa0d14226895912a6110c46a8221039a1ed460e826312262db208dc11b0295092604089cb0c7618dc3548995092607d2043c01f04d6006c04388ff0c7504de64d80450da61e4c10481f10e2a1b4401986150c2e0dbc1c584df026e020c20f814b84921afa09bc137193600cc30b836f0fee1e4c0228715001e021c1e885a5029601ac24886630f0108463ea8996810f0e2c3c9824907a6165c22f83f8808b00cc3c98c9b03ce0dbc56b8087008a1ddc2164045993600cc0f38ad706de021c35f80950e621e4c104804500420b541bb821106860cec2c7859706b61c541408243086e28cc1fb8615013e1242022cc9b0066079c56b836f010e1afc04a8731008a04241e887f704ae0efc333877c84af1e4c1ad85d110c9079e25b84bb0d5507360be8ae683772d0c59586c115b506e624681e68303006412c834315ae) (ReplayFast.packedGroup 6 0x10e401cc5190102138467184e911e213a42708519007200ec0c585ab0bf2057c0bd8bb7123a0eb43ec8c31026606020afc1cf11c217e42d582e302be075a0e7c3231712149413b415f8bf216ac33d82e280772a3c51f8a85150229fc54a85f90fb21304544403998e2149c4f88623031614642708abb02be00e44b786670076000c3eb89bf149a2b3404cca6b006e2c4a01dcab114862abc5308037157100e6270818b0c4627c40af8519157631c429c84e9088618b401c8a05138e260c51f8a87150229fc4d58a890bf2000c651803b11e616fc04c403989d227c4270862d0316188c0af85191576110c01c83ff1322298452f8a6b06f6076a01cc4e913e21384316818b0c46057c28c8abb18e2149422184ed09d60c8c3bb877300721914365887111da1ac41c681cf19d60d0c1a2813f04021f5c2fc844d09b61612100ca4d159a29ac24e8b12807313a44f884e10c5a062c311815f0886146434a87030d2a1ae455d87d70bf200e44b388f310ea1b540bd8a47158e080457183190a6905ee2258da909f605ec52740398c8a2aec01c87b487ff057c55d867906962ac4521843707fd19163228ae480732aec3b8876b0e52342431d8a710072294a33cc6670cf2000c3aa86bc8cf31f5c4df8a4d156e10dc03b46679356209a332c08b036a187c339465796162b5452a8a8f157e152c03b442d8eee10b2317c62f0e75193e37a848c81a3034420e8c188a331dcc3f38519193503d607a8749011624ea07ac0f514290716363896511a613340e28da08c8f2cdc3ec8b168c8b2c845688a8b14de00dc528458f8b1e2b7a230c52f0a6611840d188450a2118ee53d8a5f1532290401b8a968c5b18b454e4623993a188a31ac67d0c5518b65828acb14d22a14525803915bd14862908a8287ff29f45588ab914c20ffc557462b954a2af453884c514a503f63e681a518c1010607e80408c4f19f45d54027804e2c12311c7e90efd06ae2b186d1082a22ac25d81aa8c271e443f3864482ef19cc03381771061146628c86570c26054a30ac7cf0c270e6400b4603858e0c3c5f7819502e908be2f687cc81e70b3c1dc860300ca09cc117833b0f2632b44b780f302a9180e1678895061914d6532888318c505ee0bd8a46874f0db43f887ae86eb1eac1d387a883b30dd40ec415d8b960572262c0e5063623ec6138d7683a3074434b42c5898a0b1429785350116215a300c2cb059a343a2e5c6210b9517c6359893f0d3917b625d83c88bd3309c224417382e6176e1de83c3053e02722e8c6d31389172e31180168b93339461e81b686530ca43cd44d796061f5c588449d806e2b82191c4ed09d6343a170c1a5002d0a5e4a88c9a83af2c946be8ace82bb1e243fe40bf8f4602fc24080230646057456a8acb15b229fc56789a305920d5c24e827705e2256429c80b911e611f20aec4d70a8e172401d8c3105c21f244d68b41052e23cc4ac8cbb0d36075c160403b8a8e247c48e88f317aa221401d8ca317b2180c34d82c10b0a288c0ae44d78f6217e42c58b0b1596151c26b45c99616135c58245a18bf219ec58344298cf62c12171cb2f15a20b8c590429795aa328c59241d999861ea2047c65702a60e7c04741538cae1f3c1b38631002d047e4a28654817f008c0ec80a30b52338c1ae84dd0fda123c4468be70bd20de41c4838f02ee0f0c15782c30b4202fc5888a8516062a7414b8b0b0fb21c8c3dc896918ba054c56587a313b62bc408f8a4a817f008c2d481d90146338c3f68be709ba123c1ae888d06f20e3c2f4817707860b0c2d08439004616a40ec80a319c61fb45f384dd091e0d744468379071e17a40bb83c30586168405f82978cf6162a05fcce30852008c2d481d901461fb45f384dd091e0d744468379071e0e242f4817707860b0c2d0829712ce02fc33d85d0852f152408588f30d32242436a88fb152a2a3c14b884115061f643dd856312d629fc2d8c9231b5910a667180230b52076405187ed17ce1374247835d111a0de41c785e902ee0f0c16185a10852338c01185a903b2028c3f68be709ba123c1ae888d06f20e3c2f4817707860b0c2d089db186e11bc69c85b112ce17242e589271656174646f87be8b972b6c5e58ad48b932c045e58afa8b631a6433d86468b432c545838a8b166a2cbc2fc87d90f72259c4b588f312462424618891114a114fe3eb85f91885030629f80c10a39167e2e189750525158616385610112068410c861882eb05d40de43498a960a4c27d8603018602f41a4459b8b5e0ca4672459787320e5c00b41ab8a6606ac297459594b61c7452941ef850607ba2c8ca5b14960f2c52440f18eee03c22c7c5f915c1162e5958b130bf22c1227bc4f7134115fe35582370d6915ee47f86ab0d9e2aa22aac8ff0d6a155437545718d5a12e43a4455b89e213bc6874555834a325a041c2cb059a020a2a9c6d313721dfa01cc0c50a960c5c01c45219492299c5648add006e2bd228dc51b0f5a26f456345078c2624642d241638bf20e0c14c816283eb072c0fa43c58ffe0f1428044db90a2254a265c6310c5e005a084c59d0c72199408442998f6a0a643dc448d899a1f6c2d78848881b157c3c043a38746005a1b1c48d0a1905ee1f28a4481471fb41b1878d0f56028c20680e7015b176401940a386c61e343d487ab091e0b2400e817b00d6)))) (q (q (q (ReplayFast.packedGroup 6 0x260437e87b4818f15ac2b78b4314b62a545a48adb03762ab458f80c7180e0c6445c830481eb122412040ed8d822582030c6d300c102ce616830481172a7c2588a9a8063138c04585a7016600c206ec57304ed02ae274856701f20f8a019c0331936174405540d983560bf2055cc9b006622fc012803313e2326c369885f01ce272c04089cf0fbe216433e8b370ce22b9c0a18058806727c401940678da60ad43d18469009a018602e8bb904f607ca019c0ab09e2326c36980ed022603640308033048a048402680170c5222aa019c4f1003e00740338c9b0da6039c019802503e601a403280d708c603744c987a3009a083407f801680c303d405584f119361b4c312841d11b20182076c2bb02361fdc1db83af01ea02ac278806719361b4c0738033004a04fc076827706ee018455480170a5605340d3406181ce009404082b7139e216464d8033083a28d435580610e3609742d4827d063d04fe36982d3028903b6040814b139e03b42cc411b97ce326a045c4f1003e022c12b40f599361f4c5f340ab99361b4c05580e701ea11cc06c40f580421b4c47f811b15461ac410780f481b300940738c9b10b21b4c4a580d907fa02044e7855701db272c40140d993962164355871b15ee0202055cc9b0da6039c68782d504162e243568749054228ec0738c9b0da60b5410586ad0e920a84026824280cf326c36980e7047e09dc055813f00ce079c1bb8aa90afa10ec20781e91a1d019e0558067004a039c64d823f0da61dfc09f87d3006605a412e88b702f2008427785a70eea0ad4213843d068a122c2bd814a80cf326c11f86d301ce03b4066806701b205e20b4c0ab193608fc36980e702da05e406680e7193602ac0b6817909de008409f8277047e1b4c01281690b261d3c134857b0af905e611f8083169e343a0b4c16d015604fc64d86d30efe1f4c11f80e70066009401084ef0b3a1dd415a8427089e0d14045814b11fe2aa209fcc9b02271b4c23940cd81ce117c07640ab99361b4c3bf87f701ce020464d82cd019a0bc405588bd01ce00cc15b8ab519360b3406682f1015622f405c84f104ee14e4369877f0fa6009411f885901ce00cc09f87a302d223cc34c89d90226273c4b2816b97aa21643ef89350f35044e1bd8b6502262db433884fe82d325644b3888f16ca26145b6863f024504fe29c802510b215f44e7813f12b2259c3cd8b650baa1c7421a413f804a273c42c80e70066358409f896517aa1e6c31f81690ba904fe6b088f306f610ac4478b650be62db429b85bd09fa0ff41f2817d15a9033601280e7193608fc369877f059a033427887d310b200cc1a282ed07660eac462814b0f46020402689cf04861e740fb895912a622845d882b7156a331c183813f1899052e0408859029626044c2879d12a608840b585ff0246266c55b416b95362be4559870f0e3a2eea066c0cd193609dc29c86d30efe1f4c012823f0e2a2164073803305de17941798345117a02e40b6817900d61fdc2a9812107560ed4026843b088a1e8c220828d02d6052c2f98985034e1e7400b895908ba23cc24884bd0b521c6c14e8a250bfe2a6c1bd8ab282d72bbc58f8b01128e2d220a5c88f12ca2f544e489ce819b01a40f680cd059a25c2066c06500d203641aa4025819a00942ee85d304da0ccc3f6847701b709fc06d4125810207ec20440db87860eec0cb8424819b00942ee85d304da188c0668c9b01ce00cc3c581d706661fb42dd8bc308ee060c13c828304fe0f0c1dd81310366214c06d877702d604941d2825f05b218dc40941258eee0e4438882d10412343a06dc0e70ef213bc2788d0f0402074c109825e804b009406d81098fd62e3206dc0251936039c3c581d7024a093c23480db18221c445f386d3041e09dc687814b09720f44084424f819a00940eb81250b76188c64d80e700661e2c3bb84ef09e2343c1098311061a03dc1008939132a1fb45ca83308403107c3b3849a81b704943c58779058e2ea4092878b019a326c23487111a1e1de401285bb01ce00cc03e826b01b61dec3d5847706e22e0c4c940db81b60fec3e0816b0f4905a6563809315c61b040b4412599360214073802503ae0334019878b0c460ccc3f686f10f5610441a28ab5000604940fd8080824b25dc5478ae915aa2c945538a7307ca04920fdc7d91ac1076e073808083af22fc64d417d91aa044c0be416995d22bbc1528a9916da32da012c02509e2188c06680e700661e2c19987ed19861eac23b8b83134d04d657487d915c100fe31d8aa0804b188c0668c9b01ce00cc3c5813506661fb45f38cc30f5610444c98281078e1de42778d0f17521b440eb878b0ef213bc1e38025007e185c693816883af15f45e141b98cfa098a09ac3330c461e2c2418719050a1fb43d540ed81da06e4210411b88361aaa076c4b50e921d2c0448134819b03343f6824e819b176424040ad81ce02b401180cd0f5615cc1b2811b01d9060657c8a530bd21d1a0bdc7cf064e0d041cf801682bf151c63f409991ca026201cc03906461ddc0af883d1821026601c856701321e042e887f7162900ee36383e50075057e2b384e109da0b5a04cc03909c213a461b85bb0fa61fd43fb8443163a271458c8a8714d61adc00d8b1300771c040fd403989c2062c01c8a4d15c22b34543803b162a073c04c403b8316) (ReplayFast.packedGroup 6 0x36740e4c991147e0c6c53d40778c5a0f3c33e8a8900ee293a0dacacb14fe2b1c03b8a4483370a0c3ba87e50efe0c34456819a813b2c245738a53151a29c418e8076812b07241428095156a15ac2ba85790a72039c04e88fd176e2f540e586f504322b444f3868b036908662b58095050a027447e80e70a7215d40e5828317aa2edc33e8ae30dea2c142da82930f4202e41a28426839723f45db8b0915a62b9c2da84fb07ca2c8a0dac797134a289c5838ae514a20514144834d0f4102762bc828b0fca14e42b585790abe072c0e480950e9a06d45968aa517ce0cbc2f9809d0fa106d60e489410fca14e42b5857902f6072c0da87d10be623ec51b41b58fca2f9c04a874d013b1d0439f8017036a0ef41e083690139072e30c877f058e10142f282370955066e352819a83930a1404a8ab502f615ac2ba857901ce072c10c868315a6294c0e48aa4851316d41a442198d0623f45ea8bb713d628a44d48b0915a62b9c52985b50d0e0d241a687090f41072e34a856b0af21f9430c877f058e10142f282370396158410c808d055623443e8428599362834141c7e5050502561258c9b0fca1cd40cd87d10d96198c04a42818fca1e44395828085070d9c140c5cb0f9d05ee2af8af90c7a189a09bc7e50f2205ec09b85ca847b1ec411e8a910abe000a11eca9104de04863d88002806b24cc55a87b1047a266438080091306271c5028a83000600d40ac879d13ae09bc1f4834f0a7215e42ba8a81147e29fc2e283e5064200346b6816712ce08e4090416791e6140405e8166806b2ad4499899900122a0c52e895912a624bc34c8221047228144e3898304de0fa429c85790aea2a0451f8a7f106a17140ef818d01c600d213ec00f109909e6268866c84e31cf43178523002d09a63c9814f16cd07363cb8269039909b618586b484d718a4312801684d308fc4fc424f8f2e093a12fc41b107d095e1c88393002d093e0e6847510b1091646e8c9a8337172c3e840b18162066c00e40b18162066c00f41cf8fd6100a033c4d500cd03662b18d95082a1fdc162804b039e0362121c56b174909062b587568343101c3d981c481df254416380dd0ae633d40778c11076a311a083c2c704260c345d381a1020d08d62b9878283bf1b0438281df1b75089e30285de84471bd438e848c84371f743c487cc817f18f405f402b89ea00aa0a1c7d50285085e3ec8d7c8423281c3ef41698a2e05a2104c2d105510806300876c819b033469041ff8a9216fa0f9c55b09b107b629d863283d313bc13541e7920e20fa0aac4e502a9033e0678d0e82030404687415182a2343a05ac0b51a1d02be0578d0e82ab139c68740a18142343a00fc01f02a9007600e8154820b00740824107803a041a0ebc0f509aa073c03341bb95062bc452480c50b3d06ae5858b0f0faa2c420a5c14b14b5069e2a2840a82972914526814b1b6105f6225843715c105e64068aec82d3211c407851d10aa0394522414d8fce176a0a5ca4d0bf2292a0a2c91715c9044e1e18113077904fe2de8da8827308e41588ce6824332e44144113853e22c207fcc11027202de27080b7186d03ee2d7853e811f1e4404740f98da2036205bc5670aca0a243358c46815727e43cd405b8ace1e0c5e180f5015602dc3c989370ada23fc02d8987067d03d607d80f50eee21b419140f58ace07fc5a980f90bd603d207cc56716a610740ff81a5090a085c16882d30aa903d647f852d170103b63688415182e0c8c06c40cd813e1b8a059c4e310c61434287882507e6179a04fcc9b010700cc01280e70da6037413b85590ade15ac02680b3047e1dfc0f488590e2a272c10680c7010609140ea81ed10c6027c1a2835705da088c1ea8081019a2cec5948b41163a2b645558ac30e3a13343608cb6819b0334076879d12a608842c0888f0d822602076c95f15422ae41bd8a2e819b07e40668b251626098c07f40cd906e1a4a04fc09f059a31b204fc1ed10c6138c0738d0f019a027c1118427079a167450a857e813f218c27180d50a1201ac135809f1101020e27180e7057e0ecc4318571046a0bbc17b87750106033428340c797720ebc46240b38066037413b856f009a156436980f5041e1b4c01982770ab215bc06e804d01ea082c0fb8be70fa627c410d80e7018e09140f9826101021564073802510b215ac2b789cf01da03e412581130d8229145648a970b020c640594113949e098c57a895f15420c643da80b381ca02ca07cc56f03f2092c2ac856b01f21c7433e8b1301ff258457a40f98ab215ac2b78539145226a458b8a5315f22a9408985ff01ca258419b83050e4e1e6c67f80f90b82222a063c03304ee156407386d30ade037402680f5041607dc01289f110b22f9c3e9820d0ad60abc15f83b304b6031c07f8b3b16522d044c2813f15b103fe073802510b2031c2b5856f0ab203b407f8113149a0c6454f41138ade1564090831914a61b245278a4502262952076ca8f02522a2453f8a8301da2a1a07fc56b1ac2218c2ac802510b215ac2b7812101fe294c3648a4f148a29542ff813f8d82265a090caa515422a5c54d8aa702271c7407640ff81ce200407c8301060a0dec072822715ea2be45648afb087e1b041088d0f0be609c207cc89f114622845ea8c5d12ce16041c180f9099a301c3b186c104c503e64f78a2d166e)) (q (ReplayFast.packedGroup 6 0x1b1c1598709180d02ae31e871d015e2cec0ab86710155036e38e8d85052200540ce87830a721c6c6748430815f2ea400ac00501fa1ec400a87ed19ea02bc2ca824a815f03f40ce8015000a1fb467a8025015e1b4414886d301b61c740928af90c12151409583e9018602dc323892482572be43f68cf5004a18ac05184b3017a35841bc815a824b0014232801481b703f43d88a7504c5030e1c484b2817b1fac5e940af96161c74584401581fa2db43d8819d04c61b443698005004a0494094801501b62cdc4f589a914522c245388ad314a60f942a580af125a2edc0ef85010cfe1a0405e87ef09f6030c2d98808815f03f40ce86d314e21b44569801514a6011c2a587b104c60f940028b370d6e1c6c43988d3086610bc3ac83fd13a602bc0fb831b045a2a940ea810b86da300a06dc0fd0f6206e200ac0fd033a1b44125871d15a600140128b0902161ec413187ed136e005409187d901b5049607e8b6d0f62067413186d10da6001416d824b0e3a29c4569803714a604943f6812a824b03f40ce86d30f6200140848124825703f40ce86d30da22db4125871d14e21ec41318ad3006e294c00280250f1a13741ae8781198615e41ba40db9b0a204204dc7dd0f120074012809b0c86099c67a80da81fb326c002871b0256320c07e813b8a3e132a07ec00502561c6c3ee878901fa320c0a1801d07920234012814d096e17dc09d864d09e50536002812b0e36320c0a186d3003a21e40a68d610e36086c1bc802502b619f45828a4f154217a4250415b951a29c45848aa5062e060206dc4790a9e036a0a6c7dd0f1200740ec836d1a521eac3d480db0299050e09580050e360e5410d40b7858e180c088839302e9001600280e704c619f464d800501ce098c38a897d0da62cdc59d8b3d0e4e1c9405b8b1704fa2db40a189b714a5050e0118ab515a6055c0738b3d14e228a44d489eb027a062c57c413d8a960f9441a85c50b8e04f44ac892f02ce077c40e413d8642078c41481671ada18441fb40b7966e00140738b3d0e4a1c9c64d82631676055c3698a7112fa2b4c51489a913d61c5400788590d2a1adc31e8d85016e16a421a855109c62be428685ff0a821dec2b98595027a1e741a281431242246c62e8221180e201415785888287197408a81a904c2176a09ec95b12ba31744918c070566045205bcb3701ce2cf4393815714e228a44f5879b12ba2f5449180b70b2a15346d68227034102de59b815702be2b9c271879b12b220ac0738b3d14e2034c2b98a8d0a22078405c89250f2631ec0ad82e8800b326c42c86d312fa001459b8b3b16462b4c0ab814314a602dc00e864d1a2a2c5c0af8ae6816f2cdc0ab8b23161229c45698c11167a26dc0918d151b0a1a6c2fc895912ba23cc4158923194606dc2c6865b15ce2be429c81a901ea02dc09e8aa5151a02e418b8c6682872c8c59b815716122b4c0ae8b3d02c22c5c0c5826f0ad62db42da814282c316bc34d85f90b6225720aec1571612007463a8d15162e1e6c4ac895d11e6248c65181b715ce156457c41578fb61f5458b801d1679001600289ce826f15342fa86ef1045001664d86d31b3a06e43f3801d1936216434a897d0d6e19f43768b05159e2c9451189e3140e2c4c2cd871f0e42339426685fb0bea256400288d5119e081c6de412b9b26098a093c55f09d62084299861f0f4d044e1a5868e821f027c087411186da044c17740f181ca0ff42bb83068197187401140b5858e0bc2057c71b0eb235ac35a40a98b5e04aa04ac00306dd01de3ea8b24807f21143d383f50a21007e261871f0802115c30384a6803b09bc3f280e70c7a14e42af856b0af215d400e83791936007c5f380af0f1200fc05a8077159e2eac5508a4f14da011c072831b06062294427882f024e32d447d81a907fa17cc4218341064e02a404a40b5815e00741d0815c80ef1f942af856b003a0de464d8be719c608fc2ba80771a7625dc15b80e50cfa2b4c53883e506360b7c5bd40af8ad6338c3f28c9b003a0e5c2e58399002e0c9c3ba873f003e0e5411f885902f615d45f389770abe15ac2bc8539015e02e417882f3068a0ea41b581d503ea134c35a867507fa16a40b087a112b201dc497869900862b3c65a8aa0815f273c29c8c9b0aea1f9400f8be701ce23c423e88f312b223d449888ef0ca600741cb85cb0732005c19387750e7e0e5411f885902f625dc2da80770f420d1417781d503ea010c35a8acf07362a8204ac5f70f8a0252054c7770c020e7433a818311b60f4a04ac77912ae03c405788b306c100fe1658696803f00741ca801f19362ad400e83790abe15ac2ba85790fca039c5f3862d00ee00fc04a831b0632297204ac52101ca1fcc5bd889f114a368c33e8689176e11444008ae31446278c53680bb022227cc05485b303b901de2bc828a803f04dc64d401d8abe15ac2ba85790a721f94073817b00ee1e4409b8c0905021f3c15c85cb0c42198415582a7033602541648343067605bc00f801d016a1de204ac7910f9e17cc0b488fd176e334c04a8187101612545c380cb191a0d141f28157152d02560b488fd176e334c0738095030a125405d85b50851066e3c882cf0e5a19da04ac79701ce2a2c5728a51028a02ec47786530d4205a203bcc9b012a0a1455a856b0aea15e429c87e501ce066c5f3809d00ee) (ReplayFast.packedGroup 6 0x2c12000c04900020f6a024c0011671004e0738001161a2f541a580490b5e004a024cb1b00032f541a5801300920074000805d9a2a19f44f640018002076a024c001010100f657d87db15e5004e12787a08003004c1f4800080370b6c0e48a5f063228f2009c00108a20d2c009801b0fea2c4c01e82e5009232ac5354049863a1d6a01ec1d503c20534535401b97aa1f5c127868c80272f541a587970f62272c4e4400197aa004c0248001162616f43eb8c4e8003004c3d88bd500ee006c3fa8bd50f62004c03b800100371e5c2ea89cb189d00060008c9b00922f5403b805d002602743eb801b006629aa00dc451176e24b41a581e1007a29343c2824d0a722b3400d8c210d8a1e64349409d86961e5c226404980261ec45ea834b0f2e26fc226401380262b8c0098c9b08a22f5416d807715d21b2c42f8279148e012418e8a648027326c5ea801300ee1fdc3bf805d8d96092a009cc9b08a20b6c00986cb0da62c943ea899880271fdc1a5885f0f0a293c2ba8113143200f40268aa103aa017453640018f622f541a587970026110c09f87a1189e1f5c4df89df133a0004589404986960b9c5c782db133e369c441401397aa05043d88143136e1fdc1a582db002601dc02483ed0d9619b43c285390cfa027203bc7d50dad01265ea834b15d226b44f785b50091004e5ea8ae30582004c03b41438fee11445ea87970286217c3658b05161606ac36b414395be0d2c525803d17ce29a20a0c14102862c1209fc797088604fa0a1c14115c62f541a582c10faa1f5c125834b1626004e5ea82c10fa611445db82db07da2b3c3368a6d182200f45278579186e004c57a80b90a7a0a4a0a0cbd506961e5c33d89a515ca279c583814500931e84000c6fb0e161c34000885b08a20d2c340867f0d2205041298049107104fe26b8c4e800304fc5098a3108a2050c0008b8f03aa05341148a00829b0fac36c82c30ae615bc5154143946228b40a187db0faa05320a1ca2d17aa0d2c0a1414d9472007450f414399ee28a2000c7f5028628e41f48a1f0fae32ac00041438c9a27c44fe831d140104fe5188bd50286313c5db814d143e1f6c09f824b13fa09345078ca314450536038806f00da01540288053029a1cbc33d8a22829b2f540a18c4f003a28e43ea8a2d08a22edc1a586cb10be27f401e81130176280450481d7142d050e22885bd0b6a287c50d8a311936050c05c80c513fa15e40a6821f14061d5a0a6c6d310bd050e038806f00da0154028805306960bac4fa81e1013e2802095c3ef0c821442094c55b0f2607cc64985a4824b18e41e4859c8247205c4c4830e82331e4c2e7814f0c362f2202cc07f10b2084440d805881ff009c5278aa105ba2bd2052c0a50b090066128801881fb1f5433d8701122e1e6a052c7010f36254c110895911e61ed43dc82990e4a06245ad8887014a11ac1ef845a814b140c052814681c71c0c2d0858a81af07641ba408b86da04441778175011222c200cc97d186a0062017c25702390066040807f1752272c64d88bf01fa1dfc02580ff00462ad400c85f3130a05ac4b28b650116041c08e8769005e095c1d5816d174e104c177860f0232035c12e40199296020442c807f1396048c4b3896512d225ac34c8c5d124605ac4da89f714ee2ca45a08aed16762bfc58e8a590d86038c0ff80190ff1048e3da8080822b0de408e40ff8102216403f89cb1a72110c62189ce81fb0b1c35d860081b72ad41a586bc807f13842ac887f0a66068c01f40c783d6074a05fc7ed06da0eec1e18197076206f2057c8bf01fd02ae163810712ad005600a807f10d6020203fc24b002a01fc055823516d902ae03f871d015e2cec0ce80150e3602ac57c88590d560ff40f6885f162d02ae38e84f500fe02bc59d8157033a1ec400a871b11ae0a4442f81230ce2057c131407f802a1c7403f8473162d01fe3d8871d015e2cec0ab87250e4e18f403f81290156247448d8bd5044233fc0c880bf0f361a343ce8d150b822ad41a2879313fe0e0c552841712de0f9c24940bf8e3a02bc59d81cd033902ae38e80af16761ec403f81290b2a18f40ab87250e4e06740558b6d0ce2152406280db044e2be406381d7154a0c6435e80bf06a60d4438389fe818f067438e80af1676055c3d8859501562db42a4807f02520314538831d039a02fe2cf822b06de2c22055c7b100fe04a42ca871d015e2cec0ab819d0d2a02ac538831d10b2098c0f0864906a60d4405f895115a502fe361871d145226a44f587250e4e045430287b30bfe07144ff892d17aa0892055c63d0e3a02bc59d8157033a005444d878312a22be429c8d85080e027c68a407f8f62165438e80af167600543c1853901fa36140558a7100fe163405f407f8e3a1ec42ca819d002a03f4026877f015629c40638aa5123e1a6403f889b15f2112405fc09f161101fe38e8a290e4e27ac39280af1676055c3d88595033a005407e804d0efe02ac53880c7154a246c1108383105224745ea878305b618f44d48b6d0ce215f403f80bf156903f600a87830a7218f438e80af1676055c2b1856f15f22db433880db123a2f5442c863e81b717fc20386590ea206bc4ac863e815700543d885950e3a02bc59d8a29135227ac392872705221b1c02380db11a621dc46a8bd5128603f449081150bfe2be444d80aa81fb))) (q (q (ReplayFast.packedGroup 6 0x2043eb80c08073326c02c80f500721354127801500b2358404087d70b7a13d408a831e807301646b080810fae16f427a803900ce25644ae88f31246326c07a80ad012a01c2070ca7f018a2912038c0710101019e0858d60807301646b080810fae16f43d1803901c2019c02c8797010235842de80f50496027c07e8acf0b16038e10b8b2081c302044ae892301c203d4125809f1346038c61840e18072019a038c8f10496052c2fc8909186229fa02cc05900e223c407d8d6101021f5c2de80e11ac202043eb85bd021223cc4ac80e8821302046b087d70bf21ed42de87711946263a07dcd61010201c447885f900b21f5c2de869502ba1d34084895912a623cc11088510b06093c0b2838301f61bb40af4165952e328c550415d810217e43eb85bd0267005462080e880e301646b080810fae13d42de8c9b00462ad40ae8133047e00542858b6500e104ce0998d6082bb358404087d70b7a038404084f51ac21f5c0118c9b047e10aa099c5bd01021f5c070410b81021f5c2de80e882131f5c0744059993602b404081a1047e35843eb85bd09ea1e5c02c40e192ca2f5407440c180fe1ed2056c563129d01be30987e7034a01bc4b784bb0e89014611c805080ef075c2be827680c30d840328172806f10b40c68060803f273c0b887eb003e00dc3c680ad06ba01da01bc2b70146368c05e8ce3018204cc08487eb006d030600e878d0fd602b44788109010218f40608bab0f0100de33e8c9b14a62f9c01b8a708183293c37385a904c9007e4e787eb081a273c0b88ab503360fa44e787eb178614e40b8810b003a00944788623002a02040848a89149e05ec56789a115ea009c5918ae3018a1a0c5908be714da011c18e80c101c2007c1748d510d1205ac2d986f708aa05940c1401f9122226440a82210ca62f1400f87bf0a361a2c0b6815c8217009408487eb0c4609bc239818b1646070434186db0216070c59041c18a72042400e80811542293c57a8027098a1b6c536419b804a23c40cd826f08e6062c0e0818b08e609bc08487eb0c46042c36d86e303870444083866903de0e9a0e0c879003a14e404081090c121b6c31a419b8fd62f4c6708109046204cc3f5811b1b4600dc4c541838b660f84264845508f505c64e781cf1935040e0118033033504060c584e10ab230fc1638183020605d40e08bbd02020e4450a826c8203156408181c1177a0b1c69784e1102e082400b81011a3a0fc40b8836b00d609ec1dc41c19192131c30c41bd89c22ef429981a3035906e616480cb002a0f2c47841af85460bd20d6c1050f4e08020d5c7e30e6a0bfc3e885291125013e02783bc8027295458c8afb154e2a3c224801311f904860908ab4834b1e441af41a19ac221e42ff85f50102039c478419f8dea2be208bc117079105063d48cc306e9044e3f3801d10d212bc08981410c2504e6393813880ef25bc1c48077092506763e980810fea25bc0cdc019006901862348060833300544b041558da610b415a846902a9065e18d86e9185a350a0c8c651115206b20c7c7db023d02de311810b0fda02fc11d80b6831b1b4c15a41858fda33d2031c063118d060e3b9828f174e101429981a51031058e3f68cf5017e104413f847882b724343bc411f899a047c600408d811a1de434284b882ab018443e804c82a31f6465b414f960a12b455041298792005c0e087ce823302040738b0481d70554105848881930e841d140a98d3e1ea42f18476814f054409440318a5e1074339402189c609ac143887e802303240108119029e0224271879301ce0e3413480a701520b3c238847f050e16a42ec85d706b20fe413980eb035206cc0ca80310a6e14e41dd80110ef6027c4218c9a802326cc5a280e912ba248c58d80110cb103ae1c68793029e02a423885d707f211fc1398359077102a61c680c9029e138c3c9819902b618e422f80eb0151056e3c98199071a053c43185d701d70d641fc8273077103a6127879a8193080c30e40a980420224271879310c6096c31c818f08be0d6a008cb1b15fa240c2fa80e71619001e27a856f0ae62914526897b0fae16bc2a0800711fa1a645ea891f12ce1e7c0548162800f16bc2a087d7000e06341be80eb002225944b58bd5124633fc0548d8f1b6d004607487d7100a0a6400882fb029a20ac41d815b03860b941748353019100463eb891f0021060626883ed003105ee59286231651050e0a28142824f03942a283ca80f702740404051824e014403d413d80a2049c09e4137824e014409b416f824e01441c2416d824e0f120b1c12702c505ae028812703b905a6028846c82cf0144190415f824e014422c405f824e017a0a3c127028d05760938051070d056e09387ee82af049c3fd414d824e0144416414580a2049c414406380a2018a0a1c0511039011638d80448283067c2f640d781ce0db43c487e101ad04fe54c8ab10b1e3432088c36d0222176c09f877506e50046093829919760042052c051024e16d438083290f36254c1108851183a029209fc3c304fe176a093c9e30cfa27aa089c79106ae0b24257829b099502c65a08a8f0036195a04ec7d5049501c60af8a9680df0b3c433406d98ba00543b24055818a152c5ab40538836049a028c05300e20154037805100da27fc33e8a2280ef207c058406780ce326a024cae30b6a) (ReplayFast.packedGroup 6 0x28fc0938a82804f23c4017896712ca24bc415869917aa1e6c2d4802713d219f41ea8a710dfe1452013c02715ea345c52740618482008a02fc023048602f400e879309c6173c426893703e6029c38a8617079a003c554405580aa0fa401140558146273c1648113010208fc00a8973019623c41278d61007f17e40228d74800f008c3698007059209dc43e855901d600fc6298080807f008c003808311e2028c4e782770ad615640d0823f002a1b4c3bf87d3049e14e406e8031056e1ed44b2804515e6293407281b8800f008c5f387d30da6226c018889d010202144e78241034227c400a87b512ca2f5413b853901ba0adc04180e911e2001c25440378ab2138401b851107ea0f3401f402399c600144e7878d0c46007c01187ed06ba0502029c791071e1f9c0a9404d9b2a1b443fa89c501b1001e00383ca8093123c1b140078ad603940038a3e806f156419c403180620b3c3c98c51006d00c60378030808703740aa40318062010c64d404597aa3392021c04311e208fc020cd6112e602042d7804080870fa401b40098012273a01dc9cf000a03b46694037818600d64e78033800a338a018c0c3139d00be2298878805b1e243f0851f064e1852006c789072a1f841ec81a3001900a625d82ad05c1005e3f68d5c801b08bc2fe400999a6001600b801d010200143ea8c9b047e092a002c017000a11cc0c587f7136e11d427a801d010200244d08b2515ea293c0068c9b004601f45f38ab500fe2c8c5368197154200bc083811d03d202841bc87b712ca2f54345868902ae059a006c005002e062c57a89b7149e11d4592802d159e26843fb82db0f2e13d400e808111e2009c02481a716422f9c006890f12b2259c2c2858305820dfc1928168801b23c44e088f30d3211f407f80b90155002600b802d031626dc4e08475003a020400488f1002a16d400685c30e022b5457d83e51856114a006c95912a623cc11084fb08a6121a004c475002e0074040807f09ea008c55a8005002e1fdc64d8be708e601f435b89b708ea00b400e80810f2e093c38a8009125e010c0ea8029068a0dac3ce895304420034017845d09a61572014c2f705de0184300400d96ca0a52004c4f500462ad400280170fee326c5f389b7003a02044b38b65052a341c08e400580ce005c00e808109ea1e5c00680050046062c01a4005805a002400b88f1000a2b540708acf0e02167c3fb8c0c800b23c42da800d001200b427a800512c6152c51f8a3d0076092a002c8f10b6a0034004800505f200b400b801d010218f401483ad18fe1fdc0c58781149e26645d58027008900a62da8a8918fe2a3a006c02d0012013400284f5006600dc47884951346061c062854b049e167a004c9b7002d001600b87f7171a005c3fb811b00ce005c3fb802d0f2e13d400e80810c7a25dc006801b00122ad401188f1005216d42af8099170a19941d686e30d2a014c12782b701d204cc002884912b217cc306860b144a12fc497884b11420cd4298803102ee0e0433784f701be04140d4805f028a05342f78305014223a44038467028e133c52781c700aa0812006ca3f005a29fc2a58a8f15121c0452e898312ee13d400b801d010231fc2da88f100462ad411e81390a42003409e4067802e1fdc1224045817601144774059956a00240404029802e007447885b50102092c01489590f361c0457a8aa104ca293a014c5b511e620ac34c802901fe02943048a4914ce2a6c0f089f2805b094400b4029805a00a42814017802e326a01cc14f15e9005e00b807100b200e200bc039113a00e4033807101821f9c047804b016a13d4058877f01921cfc3a086a30996005c1cc81530ee61dd429b85e5032a22c41e040c998ea1f9c02580b5019203442658631072e0d9c3ba86b502ea0f5a068c7e703fa1f4429b83990359032620e841b0326165c3e840c18fce1cd40d5827107320e5c3e388931186041445d40b1849e2ad46b084f50896019c01c80e711e21e5c00a80b112ee0adc2468a4514fe0c640da40b58da236542b184150fc60b1204ac1d111ed01c601c87e711ba00e46dc80e711e23584125886b0d6e093c00a807080cf019c3f3803880cf00e464d806701ce23c46b08db917ce06c400a8977049e092c038c48d03f1019e64d803900ce02d404a80710fce1f4205ac3150995025639f874111f2032400b8b81092e0c8c1ee825f0a6d01c606480d1083a0c8c136853680cf00e464d805989ea31d42be86d110d500e623a8038808b088442887b90f6a0a642c185850312127c0b740418bf204ca01ccc9b008213d46b080810fae016401c806700e21e5c1c48034808313d46b080810fae016401c806700e21e5c02086d1006a11bc01188f112de037c00a83cb10f1010602c879709ea358404087d70072019c0388095042608543c185390efe011445f8103033a23c406f80b50082103c355871b07962bec0cf81ba816b1c5c38d824f079606ea022c05909ea358404087d70072019c2de81a100e2025410987830afa000c55a82cf12de048c282812d083203cc02286aa812b02044f0812080e309dc10786d300e20c3418981e7097201dc07b812f041a005a038c6d3041e12e412b406780b2326c26a803900b2358404087d709ea16f400c846f00ce259c4b288f317aa1e7c1a28b7f0169019e01c81a11ac2)) (q (ReplayFast.packedGroup 6 0x8fc669400d80062b84000801915d2003404080e711e221ac35b801515ce193c013400d8032108c00182a515d200040038135001a273c0128ba9017e1adc05b82af027e01b44b4400d800604d400c8ae9148e2b8400688f119b60582006cc9b000604d400c8423054a2ba4041801515ce299437a86c7010e2122001c033003d00060038001003e000c002801d0102006c57487d50fee326c5f3830880030034040801b005e000464d800d010a00c2000c00d0102006c0018007156a273c4e5800515022ba400089650022068460e8ae68023001c55a89cf000600145408001123a227c570801b0032108c152800d1396020464d80110ba201dc087817d148e0adc32f83191aee043406d40118036000c4e78005001a272c0038308801b006c0018c9b113a003415b8011139e00145408a65062e00ea008cc9b005a1e243f380550036227428f80030032108c63a857d00220e6409484b700520034073809513a500463f3821b009e06cc2f6400d8fce039c00d8c9b0efe1adc00a8011139e015400640118036000c00c84230f2e004200dc0030027188c01a4003993608fc0018025139e039c02187d317a625ca001cc9b047e010c001801d00f6007a001c0130496010c0018c9b1ac21f6c3ec89cf001a0202009c043002600bc040401391e2004c64d80430fa62f9c67a80030d2a00b402b85f30de2330c1258d291ac2368c00c8423002a25dc00d8019099a0adc47887d30072114443c828b08920394480890518ba229c3b08b7b060a0abc1bc83bf068a0b9410e81be807300642118023056e23f4197867d0071004e15b80430fa633d40018019000e2ad44e789cb007a068400987db150e293400085450b0d010e0018c9b008a0374369889d008602141208081056e014c4e7404588ea092c1f48045008e2a1c535831d006219345264047808a006421189770006326c2668047004a1fb40c28bc311e2008c6a681c9001a020469c80590cba06a40268379009e022410a881713ba0c4a026c0030032108c0c28023099a2f0c01288f10102016432e8015009a16a40e482f90fda001c55a87bd12ca25a442d8c5d18021bc42d187af063a0d14196864b0b21013e02783c080b3005400c8921123631741108c0108a6168c18e86c8809b108c01184cd0caa047c48d85a304420c742298a48808f000c00c8423000e2ad44e781210342020407388f10c9a16bc0118058808b000c00c8007156a011429c856b1a9a011c4e781210342020407388f1009a13342d7805983ca1b7a026c079150d011e00a80451a9a15cc2b585390032108c4bb8d61008e368a006cba9072a00b410d86a50019011e0038ab51002009447887ed000613d400c804d149e00c402380570de230044a1882b1b56352400c8c01128623542668007156a064408f85ad00c63402026c02511e21fb40018019000e2ad40f0867d15f2294c01880570de230044a1804d068e024202bc7890151013602384cd1286252443a88d5124608cc04b82b1026d01166a68bc300ae000c00c8007156a273c4e6870115060fa40908a870102039c47880450b5e013202bcb23151200642118977000e2ad400a805713321bd402c8119003a017a02bcbc3139d000e0018465139d015609d802c8007156463a8c9b0ab231cc0c58007156a25cc00186d31135014e0d08c9b0032001c55a8d0d12ce2594450869900022a0c5438a3f0a8203c4696404d923a06da025c0050032038c0bd40418262109c0a0401983f200644be886a8077001c4e7800502f20cf200cc0410096326c368803b047e129400c403b90f6273c00286d104aa2b844df803b15ba02040038ab51502000c000820f03ce25942b4830c8097010401d8081000e0adc64d887b139e001402584d107da060457487d50611012e020800515ba02040038ab5034226fc570883312ce1a6445f894c807700ec02685631786002201dc563178600ea020c29703f1009e04d89ce8047008c0138a48804715040114031800e2792013c54d1591008e2a18a448043001c55a8247035e09d419588eb068a1804177401781de0374057401190b2110c0028ae9101a0a9442440079936001c12789cf0de21372003c23f002213e400880250042019c00a8027000e008c0408d390f6a25a462e801712ee0922008c02100ce009c02a80070046273c0d080110ade1b4401880e70f26138c0598081117e24dc03480650266012c0a4812b0b52029a018c023002235740108027139e068403387e7010201740994011939e0054013800712ee004407388f100c207e2008c021004e273c0d0871500ce020409985a900220104478401180aa001c01180310f26138c008805300ae144c12c82bd022d015e3c98057001e0234092405389c615cc49582348043014c47880ad00aa001c01184e10f2624dc0f880250e2a00442ac803100b600dc15e8845004214cc26f841b10c6029c286405380a6009c0378041139d01be01184e101f2008c270878d126e156401884b30b7632f41c588c308c1019e013806701ce00944e54067800e008c3e98d5d12ee005401388f103f200bc04084f9139e0186125805f891a3582017c1fb0495009e02f80230486005400e8081003e15ac02a800700620adc0c580610d6e1b440fc809d00ce009c01781c914b9019e03a8022805f006c013c8f1004e) (q (ReplayFast.packedGroup 5 0x2400c84230016008c23a8015000e23c40028977001e273c42c85af031e092a007c0010006326c00b847507d202fc045877502c62e72006c00b08ea005400388f10fa61fb43f389cf10b200fc040400b80060fa46b040078006001423a83e901ce009404089cb000e2c6400a8b170f6a25a462e867d0019001e23a824b004a273c07380030032108c04084e30002326c00484750016001c1638015049e1de40c68af512ee2582003c00b0006001c23a802507d2039c4e58081000a2ad415b8d0d12d23174006c025139e11d400183e901ce272c00c84230102326c04f81cd0945002e33e8025139e1c0400c86c101ce02040048475002a258457c400988ea000c00c84231136002406688e508ea0024597800307d22c542ac8bc3139e31d4040889b0d6e006447882231659002600080030ab231d45e184e108ea001c00b8277020206f40ad87950006000427085590032108c003801718ea11d413b8101006e03540de841b019e226c0ad87750d4e1a8c0408ab5056e0dec0028be10fa634344b2885b0042074c0f5806b0092218c495400588ea000c0008007156a17cc00480050ab213845f0889b10fe2e2c63a8bc30fa602042fc88f101a6326c13b815b0d46106c35381010eea080415b80150e2a0dec5b2800f12ca154442d88630042031a004c00307d2002404087e717c20682004c003000a2f843e980030be61ec40028b8b01be001c55a800107d2239458a801708ea156413b8101056e29ac526831b1aee22844b388a318ba00642118037108a05fc1bd8b1916262f0c4e787010a2e002c360899d027217845ea81590f36126402885b70b72050a002c00307d20682001c013001a000c00c8423049600140128ba90b7623c40048081002234e400d86d3003a19ec58a85ab0fb20b8a00ec0051752006c3698003004a00342dd80091a720044040844700962c4a00dc001000a0db45e187ed004a00340018041022100460048081001a00142dd824b000600645708ae315ba19ec572808514ca024c2f88ae68013000404d80058496000c00c89cf000a20345708ae30e02002456e80110102039c47884430b9100464e7800500122b74001801904962b8c38086c103322b82004c00d0496273c0028ae30e020064360842300060a945708007156a01cc040800901ea0adc00a8150801b000c000800d000a273c31180d7000600642118001001a00144e78bc30afa009447887ed0c4602040088447164a2c4c2c5802b009500460008003001a00144e78081004a23c400c8423178615f43f686230cf619f400885f9003616ac3ec802b05c5006e3118b368023000c58b400d801a) (ReplayFast.packedGroup 0 0xb9a326c0068be7001a00040018c9b002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866941 : (runProg 6 (evenMask 217) (s1866941,get4 s1866941 0) p1866941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  intro h32 h49 h60 h92 h96 h114 h117 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := posOk (f:=f) (i:=49) ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mpr h49)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u113 := (R u49 Z2488 49)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u49 Z2916 49) 57)
  have u59 := (R u57 (R u49 Z2920 49) 57)
  have u61 := (R u57 (R u49 Z2923 49) 57)
  have u41 := (R u57 (R u49 Z2926 49) 57)
  have u25 := (R u57 (R u49 Z2927 49) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866941 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z907,Z3981,Z907,Z907⟩,Z1751,Z2389⟩,⟨⟨(R u71 Z303 71),Z3522,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1100 70),Z4052,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1940 70),(R u57 (R u49 Z2497 49) 57)⟩,⟨⟨Z516,Z3721,Z516,Z516⟩,⟨(R (R Z1344 u25 25) u59 59),Z4131,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R (R Z2141 u41 41) u58 58),Z2764⟩,⟨⟨(R u7 Z688 7),Z3906,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1552,Z2280,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3375,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,Z4000,Z958,Z958⟩,Z1795,Z2416⟩,⟨⟨Z368,Z3575,Z368,Z368⟩,⟨(R u71 Z1146 71),(R Z4070 u114 114),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1976 7),(R Z2619 u59 59)⟩,⟨⟨Z549,Z3761,Z549,Z549⟩,⟨(R (R Z1400 u32 32) u60 60),(R Z4147 u114 114),(R (R Z1400 u32 32) u60 60),(R (R Z1400 u32 32) u60 60)⟩,(R Z2195 u59 59),Z2810⟩,⟨⟨(R u71 Z729 71),(R Z3925 u114 114),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1578,Z2325,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3424,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1001 u92 92),Z4017,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1840,Z2437⟩,⟨⟨Z433,Z3632,Z433,Z433⟩,⟨(R u96 Z1204 96),(R Z4087 u60 60),(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z2016,Z2659⟩,⟨⟨Z590,Z3827,Z590,Z590⟩,⟨Z1479,Z4163,Z1479,Z1479⟩,Z2228,Z2850⟩,⟨⟨(R u1 Z798 1),Z3944,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 (R Z1638 u92 92) 96),Z2343,Z3246⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3472,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1057,Z4034,Z1057,Z1057⟩,Z1889,Z2462⟩,⟨⟨Z478,Z3670,Z478,Z478⟩,⟨Z1283,Z4115,Z1283,Z1283⟩,(R u121 Z2093 121),(R Z2695 u114 114)⟩,⟨⟨(R u6 Z644 6),Z3880,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1513,Z2256,Z2882⟩,⟨⟨Z860,Z3964,Z860,Z860⟩,Z1704,Z2371,(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3327,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z926,Z3985,Z926,Z926⟩,Z1769,Z2394⟩,⟨⟨(R u71 Z311 71),Z3545,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1116 7),(R Z4056 u114 114),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1947 70),(R u57 (R u49 Z2505 49) 57)⟩,⟨⟨Z526,Z3727,Z526,Z526⟩,⟨Z1359,(R Z4135 u117 117),Z1359,Z1359⟩,Z2158,Z2768⟩,⟨⟨(R u7 Z700 7),Z3910,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1561 96),Z2303,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3382,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z972,(R Z4005 u117 117),Z972,Z972⟩,Z1820,Z2421⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3581,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1153 71),(R Z4074 u60 60),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1988 71),Z2639⟩,⟨⟨Z553,Z3769,Z553,Z553⟩,⟨Z1442,(R Z4151 u114 114),Z1442,Z1442⟩,Z2201,Z2817⟩,⟨⟨Z739,(R Z3929 u117 117),Z739,Z739⟩,(R u96 Z1616 96),Z2329,(R Z3206 u122 122)⟩⟩,⟨⟨⟨Z163,Z3433,Z163,Z163⟩,⟨Z1009,Z4022,Z1009,Z1009⟩,Z1848,Z2444⟩,⟨⟨Z443,Z3642,Z443,Z443⟩,⟨(R u121 Z1249 121),Z4103,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z2023,(R Z2668 u60 60)⟩,⟨⟨(R Z602 u5 5),Z3831,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1487,Z4167,Z1487,Z1487⟩,Z2236,(R Z2856 u117 117)⟩,⟨⟨(R u49 (R u1 Z811 1) 49),Z3948,(R u49 (R u1 Z811 1) 49),(R u49 (R u1 Z811 1) 49)⟩,(R u49 (R u1 Z1656 1) 49),Z2351,Z3257⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3500,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1071 6),Z4039,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u6 Z1909 6),Z2474⟩,⟨⟨Z490,Z3689,Z490,Z490⟩,⟨(R (R Z1293 u25 25) u58 58),Z4119,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u121 Z2102 121),(R u49 Z2706 49)⟩,⟨⟨(R u6 Z653 6),Z3884,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1518 96),Z2260,Z2890⟩,⟨⟨Z873,Z3968,Z873,Z873⟩,Z1715,Z2377,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z937,Z3992,Z937,Z937⟩,Z1777,Z2401⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3563,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1124 7),(R Z4060 u60 60),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1952,(R u49 Z2548 49)⟩,⟨⟨Z530,Z3743,Z530,Z530⟩,⟨(R (R Z1372 u92 92) u123 123),Z4139,(R (R Z1372 u92 92) u123 123),(R (R Z1372 u92 92) u123 123)⟩,(R Z2167 u122 122),Z2793⟩,⟨⟨Z709,Z3917,Z709,Z709⟩,(R u96 Z1565 96),Z2309,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3388,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z976,(R Z4009 u60 60),Z976,Z976⟩,Z1824,Z2427⟩,⟨⟨(R u65 Z405 65),Z3593,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1170,Z4079,Z1170,Z1170⟩,(R u71 Z1997 71),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z566,Z3780,Z566,Z566⟩,⟨Z1457,(R Z4155 u60 60),Z1457,Z1457⟩,(R Z2219 u123 123),Z2824⟩,⟨⟨(R Z763 u32 32),(R Z3933 u60 60),(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1623 96),Z2333,Z3211⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3439,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1025 u5 5),Z4026,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1852,Z2450⟩,⟨⟨Z460,Z3652,Z460,Z460⟩,⟨(R u121 Z1257 121),Z4107,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z2034,Z2681⟩,⟨⟨Z625,Z3868,Z625,Z625⟩,Z1499,(R Z2248 u60 60),Z2862⟩,⟨⟨(R u65 Z832 65),Z3955,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u65 Z1679 65),Z2357,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3508,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1084,(R Z4043 u117 117),Z1084,Z1084⟩,(R u6 Z1920 6),Z2483⟩,⟨⟨Z500,Z3708,Z500,Z500⟩,⟨(R (R Z1318 u92 92) u122 122),Z4123,(R (R Z1318 u92 92) u122 122),(R (R Z1318 u92 92) u122 122)⟩,(R u121 Z2109 121),Z2753⟩,⟨⟨(R u70 Z668 70),Z3896,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1523 96),Z2264,Z2911⟩,⟨⟨(R Z895 u114 114),Z3972,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1724,Z2381,(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z947,Z3996,Z947,Z947⟩,Z1784,Z2411⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3569,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1130 7),Z4066,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1967 7),(R u49 Z2598 49)⟩,⟨⟨Z535,Z3757,Z535,Z535⟩,⟨Z1378,Z4143,Z1378,Z1378⟩,Z2188,(R (R Z2802 u114 114) u117 117)⟩,⟨⟨(R u71 Z721 71),Z3921,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1570 96),Z2318,Z3172⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3413,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z984,Z4013,Z984,Z984⟩,Z1832,Z2432⟩,⟨⟨Z421,Z3610,Z421,Z421⟩,⟨(R u96 Z1191 96),(R Z4083 u114 114),(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u71 Z2003 71),Z2650⟩,⟨⟨(R Z577 u92 92),Z3816,(R Z577 u92 92),(R Z577 u92 92)⟩,⟨Z1475,(R (R Z4159 u60 60) u117 117),Z1475,Z1475⟩,Z2223,Z2839⟩,⟨⟨(R u96 Z781 96),Z3937,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 (R Z1634 u92 92) 96),Z2339,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3446,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1041,Z4030,Z1041,Z1041⟩,Z1869,Z2458⟩,⟨⟨Z469,Z3658,Z469,Z469⟩,⟨Z1263,Z4111,Z1263,Z1263⟩,Z2060,Z2691⟩,⟨⟨(R u6 Z635 6),Z3876,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u96 Z1509 96),Z2252,Z2869⟩,⟨⟨Z849,Z3959,Z849,Z849⟩,Z1695,Z2361,Z3272⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3514,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1093 70),Z4047,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1925 6),Z2487⟩,⟨⟨Z507,Z3715,Z507,Z507⟩,⟨Z1322,(R Z4127 u117 117),Z1322,Z1322⟩,Z2132,Z2757⟩,⟨⟨(R u70 Z676 70),Z3901,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1534,Z2268,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩,⟨⟨Z900,Z3976,Z900,Z900⟩,(R Z1744 u114 114),Z2385,(R u96 Z3310 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z919,Z3982,Z919,Z919⟩,Z1754,Z2390⟩,⟨⟨(R u71 Z308 71),Z3524,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1102 70),Z4053,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1941 70),(R u57 (R u49 Z2499 49) 57)⟩,⟨⟨Z519,Z3722,Z519,Z519⟩,⟨(R (R Z1345 u25 25) u59 59),Z4132,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R (R Z2142 u41 41) u58 58),Z2765⟩,⟨⟨(R u7 Z691 7),Z3907,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1553,(R (R Z2297 u41 41) u61 61),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3376,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z962,(R Z4001 u114 114),Z962,Z962⟩,Z1799,Z2418⟩,⟨⟨(R u1 Z370 1),Z3577,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1148 71),Z4071,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1977 7),Z2626⟩,⟨⟨Z550,Z3762,Z550,Z550⟩,⟨Z1428,(R (R Z4148 u114 114) u117 117),Z1428,Z1428⟩,(R (R Z2196 u41 41) u59 59),Z2811⟩,⟨⟨(R u71 Z730 71),(R Z3926 u114 114),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1579,Z2326,Z3192⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3425,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1002 u92 92),Z4018,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1841,Z2438⟩,⟨⟨Z434,Z3633,Z434,Z434⟩,⟨(R u96 Z1207 96),Z4088,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z2017,Z2660⟩,⟨⟨Z596,Z3828,Z596,Z596⟩,⟨Z1480,Z4164,Z1480,Z1480⟩,Z2230,(R Z2853 u117 117)⟩,⟨⟨(R u49 (R u1 Z802 1) 49),Z3945,(R u49 (R u1 Z802 1) 49),(R u49 (R u1 Z802 1) 49)⟩,(R u96 (R Z1639 u92 92) 96),Z2345,Z3247⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3473,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1063 6),Z4036,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1901 u69 69) u117 117),Z2466⟩,⟨⟨Z481,Z3671,Z481,Z481⟩,⟨(R Z1290 u25 25),(R Z4116 u114 114),(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u121 Z2096 121),(R Z2696 u114 114)⟩,⟨⟨(R u6 Z647 6),Z3881,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1514,Z2257,Z2883⟩,⟨⟨Z863,(R Z3965 u114 114),Z863,Z863⟩,Z1705,Z2372,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3328,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z928,Z3986,Z928,Z928⟩,Z1772,Z2396⟩,⟨⟨(R u71 Z312 71),Z3546,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1118 7),Z4057,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1949 70),(R u57 (R u49 Z2506 49) 57)⟩,⟨⟨Z527,Z3733,Z527,Z527⟩,⟨Z1365,Z4136,Z1365,Z1365⟩,Z2161,Z2770⟩,⟨⟨(R u7 Z701 7),Z3911,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1562 96),Z2304,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3384,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z973,(R Z4006 u117 117),Z973,Z973⟩,Z1821,Z2422⟩,⟨⟨(R u65 Z396 65),Z3582,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1155 71),Z4075,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1991 71),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z555,Z3775,Z555,Z555⟩,⟨(R (R Z1450 u25 25) u61 61),(R Z4152 u114 114),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2205,Z2820⟩,⟨⟨Z746,(R Z3930 u117 117),Z746,Z746⟩,(R u96 Z1617 96),Z2330,(R Z3207 u122 122)⟩⟩,⟨⟨⟨Z188,Z3434,Z188,Z188⟩,⟨Z1013,Z4023,Z1013,Z1013⟩,Z1849,Z2445⟩,⟨⟨Z446,Z3644,Z446,Z446⟩,⟨(R u121 Z1251 121),Z4104,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z2025,Z2678⟩,⟨⟨Z616,Z3854,Z616,Z616⟩,Z1488,Z2238,Z2857⟩,⟨⟨(R u65 Z821 65),Z3949,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u49 (R u1 Z1659 1) 49),Z2353,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3501,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1073 6),Z4040,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1912 6),Z2477⟩,⟨⟨Z493,Z3690,Z493,Z493⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4120 u60 60),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u121 Z2104 121),(R u49 Z2707 49)⟩,⟨⟨(R u70 Z661 70),Z3885,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1519 96),Z2261,Z2898⟩,⟨⟨Z876,(R Z3969 u117 117),Z876,Z876⟩,Z1716,Z2378,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z939,Z3993,Z939,Z939⟩,Z1778,Z2404⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3564,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1126 7),Z4061,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1958,(R Z2567 u58 58)⟩,⟨⟨Z532,Z3746,Z532,Z532⟩,⟨(R (R Z1373 u92 92) u123 123),(R Z4140 u114 114),(R (R Z1373 u92 92) u123 123),(R (R Z1373 u92 92) u123 123)⟩,(R Z2168 u122 122),Z2794⟩,⟨⟨(R u71 Z714 71),Z3918,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1566 96),Z2312,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3390,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z977,(R Z4010 u60 60),Z977,Z977⟩,Z1825,Z2429⟩,⟨⟨(R u65 Z411 65),Z3595,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1176,Z4080,Z1176,Z1176⟩,(R u71 Z1999 71),(R Z2645 u123 123)⟩,⟨⟨(R Z574 u92 92),Z3782,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨Z1460,Z4156,Z1460,Z1460⟩,(R Z2220 u123 123),Z2829⟩,⟨⟨(R u96 Z771 96),(R Z3934 u60 60),(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1628 96),Z2334,Z3231⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3441,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1027 u5 5),(R Z4027 u117 117),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1857,Z2455⟩,⟨⟨Z463,Z3653,Z463,Z463⟩,⟨(R u121 Z1258 121),(R Z4108 u117 117),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z2039,Z2682⟩,⟨⟨(R Z627 u69 69),Z3873,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1500,(R Z2249 u60 60),Z2863⟩,⟨⟨(R Z840 u113 113),Z3956,(R Z840 u113 113),(R Z840 u113 113)⟩,(R Z1687 u113 113),Z2358,Z3264⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3509,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1086 70),Z4044,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1921 6),Z2484⟩,⟨⟨Z503,Z3710,Z503,Z503⟩,⟨(R (R Z1319 u92 92) u122 122),Z4124,(R (R Z1319 u92 92) u122 122),(R (R Z1319 u92 92) u122 122)⟩,Z2112,Z2754⟩,⟨⟨(R u70 Z670 70),Z3897,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1525,Z2265,(R u121 Z2940 121)⟩,⟨⟨(R Z896 u114 114),(R Z3973 u60 60),(R Z896 u114 114),(R Z896 u114 114)⟩,Z1730,Z2382,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3353,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z951,Z3997,Z951,Z951⟩,Z1786,Z2412⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3570,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1139 71),Z4067,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1968 7),Z2601⟩,⟨⟨Z537,Z3758,Z537,Z537⟩,⟨Z1383,(R Z4144 u60 60),Z1383,Z1383⟩,(R (R Z2191 u41 41) u59 59),Z2806⟩,⟨⟨(R u71 Z723 71),Z3922,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1573,Z2320,(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3415,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z990,Z4014,Z990,Z990⟩,Z1834,Z2433⟩,⟨⟨Z424,Z3611,Z424,Z424⟩,⟨(R u96 Z1194 96),Z4084,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u71 Z2004 71),Z2651⟩,⟨⟨(R Z578 u92 92),Z3823,(R Z578 u92 92),(R Z578 u92 92)⟩,⟨Z1476,(R Z4160 u117 117),Z1476,Z1476⟩,Z2224,Z2840⟩,⟨⟨(R u96 Z784 96),Z3939,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 (R Z1635 u92 92) 96),Z2340,(R Z3235 u61 61)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3467,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4031,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R Z1875 u5 5),Z2459⟩,⟨⟨Z472,Z3663,Z472,Z472⟩,⟨Z1269,Z4112,Z1269,Z1269⟩,Z2061,Z2692⟩,⟨⟨(R u6 Z638 6),Z3877,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1510 96),Z2253,Z2875⟩,⟨⟨Z854,Z3960,Z854,Z854⟩,Z1696,Z2362,Z3278⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3517,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1095 70),Z4048,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1926,(R u57 (R u49 Z2490 49) 57)⟩,⟨⟨Z510,Z3716,Z510,Z510⟩,⟨Z1328,Z4128,Z1328,Z1328⟩,(R (R Z2138 u41 41) u58 58),Z2758⟩,⟨⟨(R u70 Z677 70),Z3903,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1547,Z2269,Z3095⟩,⟨⟨Z902,Z3977,Z902,Z902⟩,(R Z1745 u114 114),Z2386,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3322,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z921,Z3983,Z921,Z921⟩,Z1763,Z2392⟩,⟨⟨(R u71 Z309 71),Z3531,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1103 70),Z4054,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1944 70),(R u57 (R u49 Z2502 49) 57)⟩,⟨⟨Z521,Z3724,Z521,Z521⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z4133 u114 114),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R Z2143 u58 58),Z2766⟩,⟨⟨(R u7 Z694 7),Z3908,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1555 u32 32),(R (R Z2299 u41 41) u61 61),(R (R Z3103 u92 92) u123 123)⟩⟩,⟨⟨⟨Z35,Z3378,Z35,Z35⟩,⟨Z966,(R Z4002 u114 114),Z966,Z966⟩,Z1800,Z2419⟩,⟨⟨(R u1 Z373 1),Z3578,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1150 71),(R Z4072 u117 117),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1978 7),Z2627⟩,⟨⟨Z551,Z3763,Z551,Z551⟩,⟨Z1431,(R Z4149 u114 114),Z1431,Z1431⟩,Z2198,Z2814⟩,⟨⟨(R u71 Z732 71),Z3927,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1586,Z2327,Z3204⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3427,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1003 u92 92),Z4020,(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1843,Z2439⟩,⟨⟨Z437,Z3635,Z437,Z437⟩,⟨Z1212,Z4089,Z1212,Z1212⟩,Z2019,Z2663⟩,⟨⟨Z599,Z3829,Z599,Z599⟩,⟨Z1481,(R Z4165 u60 60),Z1481,Z1481⟩,Z2232,(R Z2854 u117 117)⟩,⟨⟨(R u1 Z804 1),Z3946,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1644 1),Z2346,Z3252⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3495,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1067 6),Z4037,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1902 u69 69) u117 117),Z2467⟩,⟨⟨Z484,Z3684,Z484,Z484⟩,⟨(R (R Z1291 u25 25) u58 58),Z4117,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u121 Z2098 121),(R Z2699 u114 114)⟩,⟨⟨(R u6 Z648 6),Z3882,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1516,Z2258,Z2884⟩,⟨⟨Z868,(R Z3966 u114 114),Z868,Z868⟩,Z1707,Z2374,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3331,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z931,Z3987,Z931,Z931⟩,Z1774,Z2398⟩,⟨⟨(R u71 Z313 71),Z3547,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1120 7),(R Z4058 u117 117),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1950 70),(R u49 Z2511 49)⟩,⟨⟨Z528,Z3735,Z528,Z528⟩,⟨(R (R Z1370 u92 92) u123 123),(R Z4137 u60 60),(R (R Z1370 u92 92) u123 123),(R (R Z1370 u92 92) u123 123)⟩,(R Z2164 u122 122),Z2771⟩,⟨⟨(R u7 Z703 7),Z3915,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1563 96),Z2305,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3385,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z974,Z4007,Z974,Z974⟩,Z1822,Z2424⟩,⟨⟨(R u65 Z399 65),Z3589,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1156 71),Z4076,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1993 71),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z560,Z3776,Z560,Z560⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z4153 u117 117),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2214,Z2821⟩,⟨⟨Z752,Z3931,Z752,Z752⟩,(R u96 Z1621 96),Z2331,(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z189,Z3436,Z189,Z189⟩,⟨Z1015,Z4024,Z1015,Z1015⟩,Z1850,Z2446⟩,⟨⟨Z451,Z3645,Z451,Z451⟩,⟨(R u121 Z1252 121),Z4105,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z2028,Z2679⟩,⟨⟨Z619,Z3861,Z619,Z619⟩,Z1490,Z2241,Z2859⟩,⟨⟨(R u65 Z824 65),Z3950,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1670 65),Z2354,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3503,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1077 6),(R Z4041 u114 114),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1915 6),Z2479⟩,⟨⟨Z495,Z3696,Z495,Z495⟩,⟨Z1312,Z4121,Z1312,Z1312⟩,(R u121 Z2106 121),(R u49 Z2712 49)⟩,⟨⟨(R u70 Z664 70),Z3886,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1520 96),Z2262,Z2909⟩,⟨⟨Z882,(R Z3970 u117 117),Z882,Z882⟩,Z1718,Z2379,(R u96 Z3303 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,Z3994,Z942,Z942⟩,Z1780,Z2409⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3566,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1127 7),Z4062,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1962 7),Z2594⟩,⟨⟨Z533,Z3749,Z533,Z533⟩,⟨(R Z1374 u123 123),Z4141,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R Z2169 u122 122),(R (R Z2800 u114 114) u117 117)⟩,⟨⟨(R u71 Z717 71),Z3919,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1567 96),Z2315,(R Z3155 u117 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3408,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z978,Z4011,Z978,Z978⟩,Z1828,Z2430⟩,⟨⟨(R u65 Z412 65),Z3596,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1184 u32 32),Z4081,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u71 Z2000 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z575,Z3787,Z575,Z575⟩,⟨Z1466,Z4157,Z1466,Z1466⟩,(R Z2221 u123 123),Z2837⟩,⟨⟨(R u96 Z775 96),Z3935,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1629 96),Z2335,(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3443,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1032,Z4028,Z1032,Z1032⟩,Z1860,Z2456⟩,⟨⟨Z466,Z3654,Z466,Z466⟩,⟨(R u121 Z1260 121),Z4109,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z2054,Z2683⟩,⟨⟨(R Z628 u69 69),Z3874,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1502 u32 32),Z2250,Z2865⟩,⟨⟨Z845,Z3957,Z845,Z845⟩,Z1693,Z2359,Z3266⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3510,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1089 70),(R Z4045 u60 60),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1923 6),Z2485⟩,⟨⟨Z504,Z3712,Z504,Z504⟩,⟨(R Z1320 u122 122),(R Z4125 u114 114),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2117,Z2755⟩,⟨⟨(R u70 Z673 70),Z3899,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1526,Z2266,(R u121 Z2941 121)⟩,⟨⟨(R Z897 u114 114),(R Z3974 u60 60),(R Z897 u114 114),(R Z897 u114 114)⟩,(R Z1742 u114 114),Z2383,(R u96 Z3308 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3372,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z3998,Z952,Z952⟩,Z1789,Z2414⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3572,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1142 71),Z4068,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1971 7),(R u49 Z2606 49)⟩,⟨⟨Z538,Z3759,Z538,Z538⟩,⟨Z1389,Z4145,Z1389,Z1389⟩,(R (R Z2193 u41 41) u59 59),Z2808⟩,⟨⟨(R u71 Z726 71),Z3923,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1575,Z2323,(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3417,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z998 u92 92),Z4015,(R Z998 u92 92),(R Z998 u92 92)⟩,Z1837,Z2435⟩,⟨⟨Z425,Z3613,Z425,Z425⟩,⟨(R u96 Z1198 96),(R Z4085 u117 117),(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z2005,Z2653⟩,⟨⟨(R Z579 u92 92),Z3824,(R Z579 u92 92),(R Z579 u92 92)⟩,⟨Z1477,(R Z4161 u117 117),Z1477,Z1477⟩,Z2225,Z2841⟩,⟨⟨Z787,Z3940,Z787,Z787⟩,(R u96 (R Z1636 u92 92) 96),Z2341,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3469,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4032,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z1880,Z2460⟩,⟨⟨Z473,Z3665,Z473,Z473⟩,⟨Z1280,Z4113,Z1280,Z1280⟩,Z2062,Z2693⟩,⟨⟨(R u6 Z641 6),Z3878,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1511 96),Z2254,Z2880⟩,⟨⟨Z856,Z3961,Z856,Z856⟩,Z1698,Z2363,Z3291⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3519,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1097 70),Z4049,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1935 70),(R u57 (R u49 Z2493 49) 57)⟩,⟨⟨Z512,Z3718,Z512,Z512⟩,⟨Z1330,(R Z4129 u60 60),Z1330,Z1330⟩,(R Z2139 u41 41),Z2761⟩,⟨⟨(R u70 Z679 70),Z3904,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1549,Z2271,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z903,Z3979,Z903,Z903⟩,Z1746,Z2387,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3324,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,Z3984,Z924,Z924⟩,Z1768,Z2393⟩,⟨⟨(R u71 Z310 71),Z3534,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1105,Z4055,Z1105,Z1105⟩,(R u70 Z1946 70),(R u57 (R u49 Z2503 49) 57)⟩,⟨⟨Z522,Z3725,Z522,Z522⟩,⟨(R (R Z1348 u25 25) u59 59),Z4134,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z2154,Z2767⟩,⟨⟨(R u7 Z697 7),Z3909,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1559 u32 32),(R (R Z2302 u41 41) u61 61),(R (R Z3104 u92 92) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3380,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z969,Z4003,Z969,Z969⟩,Z1802,Z2420⟩,⟨⟨(R u1 Z379 1),Z3579,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1152 71),Z4073,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1979,Z2630⟩,⟨⟨Z552,Z3767,Z552,Z552⟩,⟨Z1436,(R (R Z4150 u60 60) u114 114),Z1436,Z1436⟩,Z2200,Z2815⟩,⟨⟨Z735,Z3928,Z735,Z735⟩,(R u96 Z1615 96),Z2328,(R Z3205 u122 122)⟩⟩,⟨⟨⟨Z161,Z3432,Z161,Z161⟩,⟨Z1004,Z4021,Z1004,Z1004⟩,Z1846,Z2440⟩,⟨⟨Z440,Z3641,Z440,Z440⟩,⟨(R u121 Z1246 121),Z4102,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z2022,Z2666⟩,⟨⟨(R Z601 u5 5),Z3830,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1486,(R Z4166 u60 60),Z1486,Z1486⟩,Z2234,(R Z2855 u117 117)⟩,⟨⟨(R u49 (R u1 Z808 1) 49),Z3947,(R u49 (R u1 Z808 1) 49),(R u49 (R u1 Z808 1) 49)⟩,(R u49 (R u1 Z1650 1) 49),Z2348,Z3253⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3498,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1069 6),Z4038,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1905,Z2468⟩,⟨⟨Z487,Z3688,Z487,Z487⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z4118 u117 117),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u121 Z2100 121),Z2704⟩,⟨⟨(R u6 Z651 6),Z3883,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1517,Z2259,Z2885⟩,⟨⟨Z872,Z3967,Z872,Z872⟩,Z1710,Z2376,(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3333,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z933,Z3991,Z933,Z933⟩,Z1775,Z2399⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3550,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1122 7),Z4059,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1951 70),(R u49 Z2547 49)⟩,⟨⟨Z529,Z3737,Z529,Z529⟩,⟨(R (R Z1371 u92 92) u123 123),Z4138,(R (R Z1371 u92 92) u123 123),(R (R Z1371 u92 92) u123 123)⟩,(R Z2166 u122 122),Z2776⟩,⟨⟨(R u7 Z706 7),Z3916,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1564 96),Z2306,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3386,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z975,Z4008,Z975,Z975⟩,Z1823,Z2425⟩,⟨⟨(R u65 Z403 65),Z3591,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1163,Z4078,Z1163,Z1163⟩,(R u71 Z1994 71),(R Z2643 u113 113)⟩,⟨⟨Z562,Z3778,Z562,Z562⟩,⟨(R (R Z1453 u25 25) u61 61),Z4154,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R Z2217 u123 123),Z2823⟩,⟨⟨(R Z760 u32 32),Z3932,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1622 96),Z2332,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z190,Z3437,Z190,Z190⟩,⟨Z1022,(R Z4025 u114 114),Z1022,Z1022⟩,Z1851,Z2449⟩,⟨⟨Z457,Z3651,Z457,Z457⟩,⟨(R u121 Z1255 121),(R Z4106 u114 114),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z2033,Z2680⟩,⟨⟨Z622,Z3866,Z622,Z622⟩,Z1491,(R Z2247 u60 60),Z2860⟩,⟨⟨(R u65 Z830 65),Z3951,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1673 65),Z2356,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3505,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1079,Z4042,Z1079,Z1079⟩,(R u6 Z1918 6),Z2482⟩,⟨⟨Z496,Z3707,Z496,Z496⟩,⟨(R (R Z1317 u92 92) u122 122),Z4122,(R (R Z1317 u92 92) u122 122),(R (R Z1317 u92 92) u122 122)⟩,(R u121 Z2107 121),(R u49 Z2713 49)⟩,⟨⟨(R u70 Z667 70),Z3895,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1522 96),Z2263,Z2910⟩,⟨⟨(R Z894 u114 114),Z3971,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1721,Z2380,(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z945,Z3995,Z945,Z945⟩,Z1783,Z2410⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3568,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1129 7),Z4065,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1965 7),(R u49 Z2595 49)⟩,⟨⟨Z534,Z3756,Z534,Z534⟩,⟨Z1377,(R Z4142 u117 117),Z1377,Z1377⟩,Z2170,(R (R Z2801 u114 114) u117 117)⟩,⟨⟨(R u71 Z720 71),Z3920,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1569 96),Z2317,Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3412,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z981,Z4012,Z981,Z981⟩,Z1829,Z2431⟩,⟨⟨Z417,Z3602,Z417,Z417⟩,⟨(R Z1187 u32 32),Z4082,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u71 Z2002 71),Z2647⟩,⟨⟨(R Z576 u92 92),Z3799,(R Z576 u92 92),(R Z576 u92 92)⟩,⟨Z1468,(R Z4158 u117 117),Z1468,Z1468⟩,(R Z2222 u123 123),Z2838⟩,⟨⟨(R u96 Z777 96),Z3936,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1633 96),Z2337,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3445,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1035,(R Z4029 u60 60),Z1035,Z1035⟩,Z1866,Z2457⟩,⟨⟨Z468,Z3656,Z468,Z468⟩,⟨(R u121 Z1261 121),(R Z4110 u60 60),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z2059,Z2690⟩,⟨⟨Z633,Z3875,Z633,Z633⟩,(R u96 Z1508 96),Z2251,Z2866⟩,⟨⟨Z847,Z3958,Z847,Z847⟩,Z1694,Z2360,Z3267⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3512,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1091 70),Z4046,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1924 6),Z2486⟩,⟨⟨Z506,Z3713,Z506,Z506⟩,⟨(R (R Z1321 u92 92) u122 122),Z4126,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,Z2130,Z2756⟩,⟨⟨(R u70 Z674 70),Z3900,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1532,Z2267,(R u121 Z2944 121)⟩,⟨⟨Z898,Z3975,Z898,Z898⟩,(R Z1743 u114 114),Z2384,(R u96 Z3309 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3373,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z953,Z3999,Z953,Z953⟩,Z1794,Z2415⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3574,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1144 71),Z4069,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1974 7),(R u49 Z2607 49)⟩,⟨⟨Z539,Z3760,Z539,Z539⟩,⟨(R (R Z1398 u32 32) u60 60),Z4146,(R (R Z1398 u32 32) u60 60),(R (R Z1398 u32 32) u60 60)⟩,(R (R Z2194 u41 41) u59 59),Z2809⟩,⟨⟨(R u71 Z727 71),Z3924,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1576,Z2324,(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3422,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z999 u92 92),Z4016,(R Z999 u92 92),(R Z999 u92 92)⟩,Z1839,Z2436⟩,⟨⟨Z431,Z3620,Z431,Z431⟩,⟨(R u96 Z1200 96),Z4086,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z2011,Z2657⟩,⟨⟨Z580,Z3826,Z580,Z580⟩,⟨Z1478,(R Z4162 u60 60),Z1478,Z1478⟩,Z2227,Z2849⟩,⟨⟨(R u1 Z795 1),Z3943,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1637 96),Z2342,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3470,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4033,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1883,Z2461⟩,⟨⟨Z474,Z3666,Z474,Z474⟩,⟨Z1281,Z4114,Z1281,Z1281⟩,Z2063,(R Z2694 u114 114)⟩,⟨⟨(R u6 Z642 6),Z3879,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1512,Z2255,Z2881⟩,⟨⟨Z858,Z3963,Z858,Z858⟩,Z1701,Z2365,Z3292⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3521,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1099 70),Z4051,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1938 70),(R u57 (R u49 Z2496 49) 57)⟩,⟨⟨Z513,Z3719,Z513,Z513⟩,⟨Z1339,Z4130,Z1339,Z1339⟩,(R (R Z2140 u41 41) u58 58),Z2762⟩,⟨⟨Z686,Z3905,Z686,Z686⟩,Z1550,Z2276,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z905,Z3980,Z905,Z905⟩,Z1748,Z2388,Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866941 ok1866941)
