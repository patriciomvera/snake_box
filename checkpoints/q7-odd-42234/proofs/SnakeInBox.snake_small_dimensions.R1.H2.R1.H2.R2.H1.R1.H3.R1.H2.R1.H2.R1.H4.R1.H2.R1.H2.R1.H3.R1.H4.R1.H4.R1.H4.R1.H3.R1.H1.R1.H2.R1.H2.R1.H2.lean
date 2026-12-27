import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s1095404 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17046757502) (lf 286725) (lf 286725)) (lf 35737416622121) (lf 51132995510293) (lf 2072811)) (node (node (lf 1187977) (lf 117659958689846) (lf 1187977) (lf 1187977)) (lf 136901614182553) (lf 53332555816989) (lf 3187075)) (node (node (lf 1286173) (lf 139652339056726) (lf 1286173) (lf 1286173)) (lf 141300197744801) (lf 9445746397715736690848) (lf 3260741)) (node (lf 30239724216359) (lf 119311039013061) (lf 7584178221) (lf 1105925))) (node (node (node (lf 565253) (lf 15033573472) (lf 565253) (lf 565253)) (lf 12416491669) (lf 118761685827734) (lf 1720445434923434078)) (node (node (lf 10537345173) (lf 125356808634426) (lf 10537345173) (lf 10537345173)) (lf 12685107357) (lf 1135030266232406172) (lf 3293453)) (node (node (lf 2214846487) (lf 126459138850916) (lf 2214846487) (lf 2214846487)) (lf 111063963566275) (lf 130857454854342) (lf 3408215)) (node (lf 8486322024707295297670) (lf 129206375243971) (lf 69826438324327) (lf 13422362629))) (node (node (node (lf 79790579942186610048679940) (lf 105563317338136) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 104465954168998) (lf 53332287332377) (lf 70927023743073)) (node (node (lf 6715326495144419672198) (lf 136352327729216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 69823216705591) (lf 123710025162959) (lf 3277089)) (node (node (lf 35736342749209) (lf 138554572243056) (lf 35736342749209) (lf 35736342749209)) (lf 47833655337027) (lf 62129454227497) (lf 3539297)) (node (lf 8560118009301034107016) (lf 990906280989769924) (lf 7584211025) (lf 16107217008))) (node (node (node (lf 9961593105864873607174) (lf 109962437656616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12416639145) (lf 136903761928345) (lf 141304358969569)) (node (node (lf 119307817394325) (lf 15033172052) (lf 119307817394325) (lf 119307817394325)) (lf 35738356162593) (lf 106390194929471084095471648) (lf 3473719)) (node (lf 2886000675) (lf 7896134315035445444742) (lf 136904835899593) (lf 3375481)) (node (lf 846773498580123812) (lf 1712209) (lf 1024101) (lf 688135)))) (node (node (node (node (lf 1597573) (lf 12214255633) (lf 1597573) (lf 1597573)) (lf 62125695672361) (lf 1761367) (lf 2089179)) (node (node (lf 1812127763) (lf 126456051843126) (lf 1812127763) (lf 1812127763)) (lf 11584834534455803985946) (lf 68725987057749) (lf 3416479)) (node (node (lf 6241394717) (lf 128657491050586) (lf 6241394717) (lf 6241394717)) (lf 7121298999747529801888) (lf 15571132612) (lf 3408201)) (node (lf 56628540137507) (lf 7969930299079227113608) (lf 7584129069) (lf 1089553))) (node (node (node (lf 1613957) (lf 15436226662) (lf 1613957) (lf 1613957)) (lf 12349374612) (lf 53332287348821) (lf 1720444884026638398)) (node (node (lf 30238650343447) (lf 136351925076026) (lf 30238650343447) (lf 30238650343447)) (lf 16980123837) (lf 53332690001999) (lf 3244303)) (node (node (lf 4228112407) (lf 138553766936676) (lf 4228112407) (lf 4228112407)) (lf 55530505183301) (lf 130857387475110) (lf 3539287)) (node (lf 89464347826477860678582308) (lf 129207314768067) (lf 132507192090855) (lf 14362001413))) (node (node (node (lf 7379382255801213173892) (lf 119856968712216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 104465886920854) (lf 66526963769417) (lf 70926889590849)) (node (node (lf 1253401) (lf 117661166649416) (lf 1253401) (lf 1253401)) (lf 96114251527134608856825886) (lf 140202699612375) (lf 3227941)) (node (node (lf 53328528777241) (lf 139654889193596) (lf 53328528777241) (lf 53328528777241)) (lf 56630687899719) (lf 66527500509225) (lf 3457383)) (node (lf 837765199746654370) (lf 7449731147) (lf 7583965233) (lf 16912523388))) (node (node (node (lf 1302663) (lf 123156577386536) (lf 1302663) (lf 1302663)) (lf 106115288719513) (lf 51133398212635) (lf 141304224751809)) (node (node (lf 7969822190145161560200) (lf 16107044948) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 96718788228421268288241696) (lf 141302345490653) (lf 3440955)) (node (lf 93469629776035) (lf 44535120453641) (lf 136905372803241) (lf 3506553)) (node (lf 91277957943850287122169894) (lf 62128917192781) (lf 2039929) (lf 14630838362)))) (node (node (node (node (lf 1335443) (lf 13422362641) (lf 1335443) (lf 1335443)) (lf 106114751783081) (lf 1540279456911376406) (lf 1794235)) (node (node (lf 10403111059) (lf 138550679928886) (lf 10403111059) (lf 10403111059)) (lf 855787295844155546) (lf 139103322218715) (lf 3547567)) (node (node (lf 10805813397) (lf 139652607492186) (lf 10805813397) (lf 10805813397)) (lf 9445602263833815416992) (lf 127558718357668) (lf 3195211)) (node (lf 127004935774371) (lf 1663051) (lf 1957999) (lf 11274616837))) (node (node (node (lf 319495) (lf 16643981329) (lf 319495) (lf 319495)) (lf 31339772698647) (lf 53332287348809) (lf 2105473)) (node (node (lf 47832447049751) (lf 12885590080) (lf 47832447049751) (lf 47832447049751)) (lf 1564735) (lf 69825364451407) (lf 3178773)) (node (node (lf 10671579287) (lf 136354877866086) (lf 10671579287) (lf 10671579287)) (lf 125907840311491) (lf 57731273498665) (lf 3277149)) (node (lf 89464347826477860678565896) (lf 6241755211) (lf 140203773485287) (lf 15033171973))) (node (node (node (lf 1417361) (lf 128653061865496) (lf 1417361) (lf 1417361)) (lf 66524816023607) (lf 123709622509769) (lf 70926621089889)) (node (node (lf 48932092846103) (lf 126457259802696) (lf 48932092846103) (lf 48932092846103)) (lf 140200686117047) (lf 9371950412022486253726) (lf 3424553)) (node (lf 87046200935750735069642768) (lf 98531217821735768159698950) (lf 128108608659625) (lf 3342701)) (node (lf 3288703013) (lf 16040730831) (lf 1153054011731804336) (lf 1105937))) (node (node (node (lf 1695903) (lf 131952670539816) (lf 1695903) (lf 1695903)) (lf 12953526441) (lf 1558297154224209946) (lf 141303956250849)) (node (node (lf 50031738707987) (lf 119861129461846) (lf 50031738707987) (lf 50031738707987)) (lf 106115691421881) (lf 141302345490641) (lf 3375425)) (node (lf 11611218085) (lf 99135754527523827993837576) (lf 1925227) (lf 3359103)) (node (lf 16040468655) (lf 132506252353743) (lf 141303956054201) (lf 15436144742)))) (node (node (node (node (lf 1089541) (lf 14362001425) (lf 1089541) (lf 1089541)) (lf 8855234388183685070992) (lf 119311441649815) (lf 17249050845)) (node (node (lf 46731190542357) (lf 12482936890) (lf 46731190542357) (lf 46731190542357)) (lf 68723839311931) (lf 1135030266232520908) (lf 3178765)) (node (node (lf 14832345237) (lf 131956428636256) (lf 14832345237) (lf 14832345237)) (lf 1450199766641705027) (lf 1612349146718330918) (lf 3391829)) (node (lf 127005875298467) (lf 12175328513094859710530) (lf 69826572574823) (lf 12482723845))) (node (node (node (lf 1368199) (lf 17046839422) (lf 1368199) (lf 1368199)) (lf 11437260579666835849238) (lf 48934106505241) (lf 70927023841345)) (node (node (lf 100615985488019) (lf 125357211287616) (lf 100615985488019) (lf 100615985488019)) (lf 69823350956091) (lf 123710025195735) (lf 3473689)) (node (node (lf 14966579351) (lf 136355146301546) (lf 14966579351) (lf 14966579351)) (lf 1026932878448541828) (lf 66527500755017) (lf 3440993)) (node (lf 6789194545579406164104) (lf 13758980293) (lf 9372026984762365821102) (lf 15435874309))) (node (node (node (lf 1417373) (lf 139648178307096) (lf 1417373) (lf 1417373)) (lf 66524816023593) (lf 119311441666201) (lf 141304359002361)) (node (node (lf 84628054252200188107210760) (lf 138551887888456) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 9371810785588751548574) (lf 53332287299617) (lf 3522863)) (node (lf 8265006124671624773776) (lf 127008023060679) (lf 136904835915945) (lf 3457393)) (node (lf 11611234469) (lf 14966972615) (lf 1153054011328954544) (lf 12214919222))) (node (node (node (lf 139273) (lf 102266795671606) (lf 139273) (lf 139273)) (lf 16711622825) (lf 999920078253801626) (lf 9482770506747171569856)) (node (node (lf 120407060603027) (lf 128657222615126) (lf 120407060603027) (lf 120407060603027)) (lf 106115691389105) (lf 123709890961569) (lf 3522881)) (node (lf 1368103) (lf 119310502125765) (lf 130857655943338) (lf 3473791)) (node (lf 12819226791) (lf 8855378520966094717072) (lf 140754200232120) (lf 16643981319))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201735192) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62125695688745) (lf 6241820693) (lf 2072795)) (node (node (lf 1319057) (lf 119858981978166) (lf 1319057) (lf 1319057)) (lf 1531963) (lf 68725718605909) (lf 3195139)) (node (node (lf 2214830107) (lf 123159932829786) (lf 2214830107) (lf 2214830107)) (lf 141300197728441) (lf 9445746396616225063072) (lf 3342661)) (node (lf 56628003282983) (lf 128107132035269) (lf 8389484645) (lf 1089543))) (node (node (node (lf 1122437) (lf 15301640209) (lf 1122437) (lf 1122437)) (lf 12684927125) (lf 999917878962077846) (lf 1720445434923434046)) (node (node (lf 702645114753925252) (lf 126456320278586) (lf 702645114753925252) (lf 702645114753925252)) (lf 16980091067) (lf 1826911) (lf 3326221)) (node (node (lf 4228128799) (lf 128658162139236) (lf 4228128799) (lf 4228128799)) (lf 1613893) (lf 130857454854310) (lf 3424599)) (node (lf 1384489) (lf 120410416439491) (lf 61030076833871) (lf 13422862408))) (node (node (node (lf 79791760533807327459983364) (lf 109961363914776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 104465954168982) (lf 66526426865737) (lf 70927023743041)) (node (node (lf 7895918115861830975622) (lf 138551351017536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 69823216705583) (lf 140202833862871) (lf 3391779)) (node (node (lf 53328528793625) (lf 139654083887216) (lf 53328528793625) (lf 53328528793625)) (lf 56629748359235) (lf 57731139051561) (lf 3359079)) (node (lf 58827831877675) (lf 1695823) (lf 70926084202577) (lf 16643981317))) (node (node (node (lf 1302673) (lf 11274977320) (lf 1302673) (lf 1302673)) (lf 12416639129) (lf 1008925627905540248) (lf 141304358969537)) (node (node (lf 119309428007061) (lf 15301640276) (lf 119309428007061) (lf 119309428007061)) (lf 70922862567473) (lf 106390194929471083827036192) (lf 3506487)) (node (lf 1306066984232058915) (lf 8486430125394151096454) (lf 136904835899561) (lf 3408249)) (node (lf 3288719399) (lf 53331750412361) (lf 1024085) (lf 1106004)))) (node (node (node (node (lf 1204359) (lf 12215001142) (lf 1204359) (lf 1204359)) (lf 62126769446957) (lf 52232775720983) (lf 2089147)) (node (node (lf 1234000593027235859) (lf 128655075131446) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1414164371881812010) (lf 53332555767837) (lf 3449251)) (node (node (lf 10805813403) (lf 131956025983066) (lf 10805813403) (lf 10805813403)) (lf 9445602264933595545776) (lf 15571132580) (lf 3424585)) (node (lf 56628540203047) (lf 8560262138234951729288) (lf 8389533773) (lf 1187973))) (node (node (node (lf 1105927) (lf 15704662122) (lf 1105927) (lf 1105927)) (lf 12617810068) (lf 48934106603593) (lf 17249067199)) (node (node (lf 47830836387863) (lf 138550948364346) (lf 47830836387863) (lf 47830836387863)) (lf 16980091053) (lf 69825498701911) (lf 3260687)) (node (node (lf 10805829787) (lf 139653278580836) (lf 10805829787) (lf 10805829787)) (lf 55531042054213) (lf 1908841) (lf 3391835)) (node (lf 89464347790445215167578120) (lf 981897982156300482) (lf 140203907735783) (lf 14362386518))) (node (node (node (lf 7379454313395251101828) (lf 123155503644696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1515577) (lf 53332287234073) (lf 70926889525345)) (node (node (lf 13745439023113) (lf 119860189937736) (lf 13745439023113) (lf 13745439023113)) (lf 106115691405495) (lf 122610245099679) (lf 3227943)) (node (lf 53330676293661) (lf 56630151012419) (lf 132506789404901) (lf 3506535)) (node (lf 1053937981860438178) (lf 7449731143) (lf 62129454063665) (lf 17046683653))) (node (node (node (lf 1433735) (lf 125355600674856) (lf 1433735) (lf 1433735)) (lf 136902151184567) (lf 1558297154291458122) (lf 141304224686305)) (node (node (lf 1269787) (lf 16643981396) (lf 1269787) (lf 1269787)) (lf 96718788228421268288176160) (lf 123710025179345) (lf 3309885)) (node (lf 1351717) (lf 48933703852041) (lf 136904835670185) (lf 3187075)) (node (lf 11879702699) (lf 62128917192777) (lf 13872528070709319761976) (lf 15033491552)))) (node (node (node (node (lf 1597587) (lf 13422960712) (lf 1597587) (lf 1597587)) (lf 132504104607919) (lf 12617996333166656798742) (lf 1144052859522465978)) (node (node (lf 84672462880915) (lf 139650191573046) (lf 84672462880915) (lf 84672462880915)) (lf 1548349) (lf 123709890977949) (lf 3383707)) (node (node (lf 12684894365) (lf 125359358771296) (lf 12684894365) (lf 12684894365)) (lf 1597507) (lf 1892455) (lf 3211601)) (node (lf 100617059377319) (lf 58829979623499) (lf 62129856929895) (lf 11275378728))) (node (node (node (lf 581639) (lf 16644186232) (lf 581639) (lf 581639)) (lf 1396149973103861798) (lf 66526963769431) (lf 70927023841401)) (node (node (lf 87421443301523) (lf 117660629778496) (lf 87421443301523) (lf 87421443301523)) (lf 35738356244535) (lf 69825364451359) (lf 3375385)) (node (node (lf 12819095707) (lf 138553901154406) (lf 12819095707) (lf 12819095707)) (lf 125907840344261) (lf 66528037642343) (lf 3318163)) (node (lf 128104447402149) (lf 5436448837) (lf 131407411994831) (lf 15033475168))) (node (node (node (lf 1679505) (lf 131951596797976) (lf 1679505) (lf 1679505)) (lf 31339772715033) (lf 136904298930391) (lf 70926621089857)) (node (node (lf 48930482233353) (lf 128656283091016) (lf 48930482233353) (lf 48930482233353)) (lf 105015911309471) (lf 1843297) (lf 3457321)) (node (lf 123708011454617) (lf 127007083520195) (lf 136905372803303) (lf 3285391)) (node (lf 401453) (lf 13893198023) (lf 1085498367650955440) (lf 10201653272))) (node (node (node (lf 1695919) (lf 136350717116456) (lf 1695919) (lf 1695919)) (lf 12953526425) (lf 14967087323) (lf 141303956250817)) (node (node (lf 87421711769747) (lf 123159664394326) (lf 87421711769747) (lf 87421711769747)) (lf 106115691421873) (lf 141302345490593) (lf 3440961)) (node (lf 15369314469) (lf 99135754527527676485877768) (lf 7449960523) (lf 3383707)) (node (lf 11745452199) (lf 132506252353741) (lf 136904835801273) (lf 15704580202)))) (node (node (node (node (lf 73733) (lf 14362484822) (lf 73733) (lf 73733)) (lf 8855301943827497320592) (lf 122609976533143) (lf 17249050813)) (node (node (lf 10182728842672787832836) (lf 117660227125306) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11658900736126696652828) (lf 1008927827197264028) (lf 3195149)) (node (node (lf 14832607389) (lf 136354475212896) (lf 14832607389) (lf 14832607389)) (lf 13356277955) (lf 1612345848116068390) (lf 3424597)) (node (lf 127005875364007) (lf 113813212455107) (lf 62129856897103) (lf 12483338298))) (node (node (node (lf 1630343) (lf 92369177608216) (lf 1630343) (lf 1630343)) (lf 105015777091735) (lf 66526426882073) (lf 70927023808625)) (node (node (lf 118208171532435) (lf 126456722931776) (lf 118208171532435) (lf 118208171532435)) (lf 35738356211743) (lf 123710025195727) (lf 3490073)) (node (node (lf 14966841503) (lf 138554169589866) (lf 14966841503) (lf 14966841503)) (lf 1026932878649892996) (lf 66527500754985) (lf 3473761)) (node (lf 8560118009301034123428) (lf 14832738507) (lf 9372026984762097385646) (lf 15436128358))) (node (node (node (lf 1679517) (lf 100066832859176) (lf 1679517) (lf 1679517)) (lf 66524816023577) (lf 136903762043033) (lf 141304359002353)) (node (node (lf 84628054252200188107194376) (lf 139651399532616) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 9371810785588751483038) (lf 70925010214945) (lf 3178801)) (node (lf 8265006124671490523280) (lf 118211393151171) (lf 136905372803301) (lf 3482023)) (node (lf 11879686309) (lf 16040714439) (lf 1024121) (lf 12483354682))) (node (node (node (lf 270353) (lf 105565330604086) (lf 270353) (lf 270353)) (lf 16711622809) (lf 1810525) (lf 9482770506746634698944)) (node (node (lf 102815008776339) (lf 131955757547606) (lf 102815008776339) (lf 102815008776339)) (lf 106115691389089) (lf 9445746397716005191888) (lf 3547567)) (node (lf 25841275035683) (lf 128106595147973) (lf 7584178277) (lf 3506559)) (node (lf 16040452263) (lf 8855446076609906966672) (lf 136904768684216) (lf 16644104312))))) (node (node (node (node (node (lf 1204357) (lf 11274616849) (lf 1204357) (lf 1204357)) (lf 62126769446959) (lf 5704818709) (lf 2072763)) (node (node (lf 1450129) (lf 123157516910646) (lf 1450129) (lf 1450129)) (lf 34638710399003) (lf 51133398294557) (lf 3219847)) (node (node (lf 4093878299) (lf 125358956118106) (lf 4093878299) (lf 4093878299)) (lf 141300197728433) (lf 1876069) (lf 3211591)) (node (lf 56628540153895) (lf 128107668906181) (lf 8389533797) (lf 139269))) (node (node (node (lf 1220741) (lf 15302008932) (lf 1220741) (lf 1220741)) (lf 12617973924) (lf 122060220711062) (lf 1720445434923302974)) (node (node (lf 1237015) (lf 128655343566906) (lf 1237015) (lf 1237015)) (lf 12953559213) (lf 53332690034775) (lf 3162383)) (node (node (lf 6375612447) (lf 131956697071716) (lf 6375612447) (lf 6375612447)) (lf 46734143692867) (lf 127558852591782) (lf 3473751)) (node (lf 26940786663433) (lf 129206509461699) (lf 61030076833839) (lf 688133))) (node (node (node (lf 110512261243017) (lf 10201235480) (lf 110512261243017) (lf 110512261243017)) (lf 101167352037526) (lf 48933972287513) (lf 70927023611969)) (node (node (lf 7896026205551489900678) (lf 139650862661696) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 69823216705567) (lf 123710025162911) (lf 3178789)) (node (node (lf 53330676293663) (lf 138555109113976) (lf 53330676293663) (lf 53330676293663)) (lf 47834058006599) (lf 66528037642281) (lf 3408231)) (node (lf 58827831894059) (lf 5436465223) (lf 62129856716849) (lf 16644087928))) (node (node (node (lf 1433745) (lf 117659019165736) (lf 1433745) (lf 1433745)) (lf 16711622839) (lf 1117015867454455960) (lf 141304224751857)) (node (node (lf 6789122479188201341064) (lf 15435874388) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 70922862469153) (lf 106390194929469984315408416) (lf 3522871)) (node (lf 11208532131) (lf 8486466157489704943750) (lf 128108474212521) (lf 3424633)) (node (lf 4228259887) (lf 62128917192783) (lf 827477) (lf 14362001415)))) (node (node (node (node (lf 1335431) (lf 12483436602) (lf 1335431) (lf 1335431)) (lf 62126769446953) (lf 1540282755513507910) (lf 1925339)) (node (node (lf 10134659219) (lf 131953610063926) (lf 10134659219) (lf 10134659219)) (lf 1414164371881811994) (lf 105181121517887267174711324) (lf 3482023)) (node (node (lf 10537361557) (lf 136354072559706) (lf 10537361557) (lf 10537361557)) (lf 9445602264933595545760) (lf 127558718357668) (lf 3457353)) (node (lf 88859811120685952352403462) (lf 8560262142083443769480) (lf 8389533741) (lf 10200743941))) (node (node (node (lf 73735) (lf 16107044881) (lf 73735) (lf 73735)) (lf 103366442385556) (lf 66526426882133) (lf 141304358887615)) (node (node (lf 47832447000599) (lf 139650460008506) (lf 47832447000599) (lf 47832447000599)) (lf 16980091037) (lf 53332690001951) (lf 3326223)) (node (node (lf 12819112095) (lf 128658296356966) (lf 12819112095) (lf 12819112095)) (lf 97926681115943859833552900) (lf 62129454243941) (lf 3440987)) (node (lf 89464347826474012186542088) (lf 1053955576194228418) (lf 132507192058063) (lf 14630469637))) (node (node (node (lf 9887797121271134814212) (lf 125354526933016) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 35737953558569) (lf 66526963769369) (lf 70926889525313)) (node (node (lf 31338296188951) (lf 123158724870216) (lf 31338296188951) (lf 31338296188951)) (lf 106115691372719) (lf 9371954918371161129118) (lf 3375401)) (node (lf 53330676293657) (lf 56630687883331) (lf 136904835916005) (lf 3539303)) (node (lf 1053944579064430763) (lf 14027448519) (lf 111225898279995991730552880) (lf 17046741118))) (node (node (node (lf 1695879) (lf 126455112319016) (lf 1695879) (lf 1695879)) (lf 136901614297257) (lf 1558297154291458074) (lf 141304224686273)) (node (node (lf 50031738724379) (lf 16912449620) (lf 50031738724379) (lf 50031738724379)) (lf 96718788228421268019740704) (lf 141302345490649) (lf 3277119)) (node (lf 10773348923200854310916) (lf 99135754527527676485877828) (lf 8855486620552901755048) (lf 3219847)) (node (lf 11879702695) (lf 101553310987325458780586000) (lf 141303956185305) (lf 15301640199)))) (node (node (node (node (lf 1597603) (lf 688145) (lf 1597603) (lf 1597603)) (lf 132504104607913) (lf 122610110881991) (lf 2072701)) (node (node (lf 1220629) (lf 105565599039546) (lf 1220629) (lf 1220629)) (lf 35738222026797) (lf 139103322218701) (lf 3211529)) (node (node (lf 14832378013) (lf 126458870415456) (lf 14832378013) (lf 14832378013)) (lf 4765294659) (lf 61029808136231) (lf 3342673)) (node (lf 127005875314855) (lf 58829979639883) (lf 69826572574827) (lf 12214255621))) (node (node (node (lf 1122439) (lf 16912449553) (lf 1122439) (lf 1122439)) (lf 1396149973103861782) (lf 53332287348761) (lf 70927023841393)) (node (node (lf 100615985504407) (lf 119859653066816) (lf 100615985504407) (lf 100615985504407)) (lf 35738356244527) (lf 69825364418639) (lf 3408153)) (node (node (lf 14966579355) (lf 139653412798566) (lf 14966579355) (lf 14966579355)) (lf 918844288368394372) (lf 62129454243913) (lf 3375457)) (node (lf 128104447402121) (lf 6241755205) (lf 9372026984762366017742) (lf 15301640197))) (node (node (node (lf 1286277) (lf 136349643374616) (lf 1286277) (lf 1286277)) (lf 66524279136297) (lf 123709622509721) (lf 70926620958785)) (node (node (lf 84628054252200188107210772) (lf 131954818023496) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 140200551866551) (lf 53332689952801) (lf 3506473)) (node (lf 7084274890716363292816) (lf 118211393167559) (lf 132506789404873) (lf 3375473)) (node (lf 4094009381) (lf 14966972619) (lf 1153054011731607728) (lf 11274616839))) (node (node (node (lf 927837191354318982) (lf 138549740404776) (lf 927837191354318982) (lf 927837191354318982)) (lf 16711688377) (lf 14967070923) (lf 141303956119745)) (node (node (lf 120407194837147) (lf 125358687682646) (lf 120407194837147) (lf 120407194837147)) (lf 106115691421857) (lf 123709890961617) (lf 3473729)) (node (lf 15369347237) (lf 99135754527527676485861384) (lf 7181262891) (lf 3408255)) (node (lf 12819226795) (lf 132506252353737) (lf 140754200363224) (lf 16107044871)))) (node (node (node (node (lf 172037) (lf 14630920282) (lf 172037) (lf 172037)) (lf 12685090981) (lf 122060287959238) (lf 140754468700348)) (node (node (lf 10268876947) (lf 119859250413626) (lf 10268876947) (lf 10268876947)) (lf 12953559227) (lf 1135030266232520860) (lf 3244301)) (node (node (lf 8117414157133615939732) (lf 138553498501216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 13624713411) (lf 13208364209916567142438) (lf 3473749)) (node (lf 6715398561535624495238) (lf 120410416455883) (lf 62129856897071) (lf 12885426181))) (node (node (node (lf 1122313) (lf 100065759117336) (lf 1122313) (lf 1122313)) (lf 101717107859607) (lf 53332287332425) (lf 70927023808609)) (node (node (lf 118209782145171) (lf 128655746220096) (lf 118209782145171) (lf 118209782145171)) (lf 69823350956087) (lf 140202833862875) (lf 3522841)) (node (node (lf 8191210140627843104918) (lf 139653681234026) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1630279) (lf 57731273269289) (lf 3490145)) (node (lf 8560118005452542083208) (lf 14027432133) (lf 9372022478413690945710) (lf 15704563818))) (node (node (node (lf 1679533) (lf 102265856147496) (lf 1679533) (lf 1679533)) (lf 66524279021593) (lf 136904298930377) (lf 141304359002305)) (node (node (lf 101715094462613) (lf 14362001492) (lf 101715094462613) (lf 101715094462613)) (lf 9371806279240076607646) (lf 106390194929471084095537232) (lf 3359031)) (node (lf 1335331) (lf 127008023044291) (lf 132506789388489) (lf 3277173)) (node (lf 12685025453) (lf 16040845519) (lf 991333) (lf 12886007872))) (node (node (node (lf 401425) (lf 109963377180726) (lf 401425) (lf 401425)) (lf 136902151184553) (lf 53332555817045) (lf 9482770504547611443392)) (node (node (lf 120407194820755) (lf 136353804124246) (lf 120407194820755) (lf 120407194820755)) (lf 141300197744825) (lf 8302034753247350751392) (lf 3391811)) (node (lf 30239321546787) (lf 119310502125705) (lf 8389533803) (lf 3539327)) (node (lf 16040583343) (lf 8855446076609906933904) (lf 1153058409375531192) (lf 16912449543))))) (node (node (node (node (node (lf 1335429) (lf 11275477032) (lf 1335429) (lf 1335429)) (lf 35737416605737) (lf 12544200349672429617172) (lf 2089195)) (node (node (lf 1712273) (lf 125356540198966) (lf 1712273) (lf 1712273)) (lf 33539064422427) (lf 53332555767885) (lf 3350935)) (node (node (lf 4093911069) (lf 126458467762266) (lf 4093911069) (lf 4093911069)) (lf 141300197728417) (lf 128108474179749) (lf 3375433)) (node (lf 56628003266595) (lf 119310502109321) (lf 7584129101) (lf 1187845))) (node (node (node (lf 1351813) (lf 15435874321) (lf 1351813) (lf 1351813)) (lf 12617973908) (lf 1777753) (lf 14093889002892771967038)) (node (node (lf 30238247673875) (lf 131953878499386) (lf 30238247673875) (lf 30238247673875)) (lf 12953559197) (lf 69825498701915) (lf 3211535)) (node (node (lf 2080595991) (lf 136354743648356) (lf 2080595991) (lf 2080595991)) (lf 46734412161093) (lf 1071984270166769830) (lf 3490135)) (node (lf 31339370061833) (lf 129207314800843) (lf 69826438291535) (lf 1089620))) (node (node (node (lf 6198790635083801870468) (lf 117657945423896) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 855785096552431766) (lf 66526426865689) (lf 70926889590881)) (node (node (lf 7896026205551422750854) (lf 13422461000) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 69823216672799) (lf 122610245099727) (lf 3195173)) (node (node (lf 35736342732825) (lf 139654620758136) (lf 35736342732825) (lf 35736342732825)) (lf 56630151028807) (lf 62129453998121) (lf 3424615)) (node (lf 58827831861283) (lf 5302214727) (lf 7584161841) (lf 16912449541))) (node (node (node (lf 1695889) (lf 119858042454056) (lf 1695889) (lf 1695889)) (lf 106115288719529) (lf 1794139) (lf 141304224751841)) (node (node (lf 7969822190145161576584) (lf 15704342612) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 96718788228421268288241712) (lf 123710025212121) (lf 3391803)) (node (lf 11476967587) (lf 1646665) (lf 136905372803273) (lf 3449251)) (node (lf 3154468903) (lf 53331750395977) (lf 1675407239156629588) (lf 14362402902)))) (node (node (node (node (lf 1597575) (lf 12886089792) (lf 1597575) (lf 1597575)) (lf 91882494649641645491191824) (lf 1540282755513507862) (lf 1925307)) (node (node (lf 10403094675) (lf 136351656640566) (lf 10403094675) (lf 10403094675)) (lf 1414164371814563866) (lf 123709890977997) (lf 3514795)) (node (node (lf 12684861595) (lf 138553095848026) (lf 12684861595) (lf 12684861595)) (lf 9445602264933327044768) (lf 15369535652) (lf 3490121)) (node (lf 100616656707747) (lf 8560262142083443753096) (lf 13429788193593710182444) (lf 10201636888))) (node (node (node (lf 188423) (lf 16107315312) (lf 188423) (lf 188423)) (lf 1499191) (lf 48934106603545) (lf 141304358756543)) (node (node (lf 47832446984211) (lf 109964048269376) (lf 47832446984211) (lf 47832446984211)) (lf 9298023808194401632412) (lf 69825364451415) (lf 3391763)) (node (node (lf 14966595743) (lf 131956831289446) (lf 14966595743) (lf 14966595743)) (lf 125907571876035) (lf 57731273498697) (lf 3490139)) (node (lf 89464347826477860678582280) (lf 1679437) (lf 132507192058031) (lf 14630821978))) (node (node (node (lf 1286289) (lf 126454038577176) (lf 1286289) (lf 1286289)) (lf 35737953558553) (lf 66526426767385) (lf 70926889394241)) (node (node (lf 48930482233367) (lf 125357748158536) (lf 48930482233367) (lf 48930482233367)) (lf 106115691372703) (lf 9371954918370892693662) (lf 3408169)) (node (lf 87045020344130017658339344) (lf 56630687948871) (lf 128108608659657) (lf 3391851)) (node (lf 1417261) (lf 14966989007) (lf 1153054011731804368) (lf 1187847))) (node (node (node (lf 1433759) (lf 128654135607336) (lf 1433759) (lf 1433759)) (lf 136901614297241) (lf 1558296054712582170) (lf 141304224555201)) (node (node (lf 50031738740763) (lf 17046683732) (lf 50031738740763) (lf 50031738740763)) (lf 96718788228420168508112928) (lf 123710025179297) (lf 3350935)) (node (lf 15369281699) (lf 99135164195684672269221896) (lf 9150666052579047833768) (lf 3416479)) (node (lf 12819243183) (lf 101553901350691461298487312) (lf 141303956185273) (lf 15301927012)))) (node (node (node (node (lf 873787397950718084) (lf 1187924) (lf 873787397950718084) (lf 873787397950718084)) (lf 7084346957107568115856) (lf 122610110881943) (lf 1024061)) (node (node (lf 46730922074131) (lf 109963645616186) (lf 46730922074131) (lf 46730922074131)) (lf 35738222026781) (lf 139103322218653) (lf 3227913)) (node (node (lf 12684861589) (lf 128657893703776) (lf 12684861589) (lf 12684861589)) (lf 5033730115) (lf 1612349146718330950) (lf 3375445)) (node (lf 100617059360931) (lf 58829979607107) (lf 62129856929839) (lf 12214902838))) (node (node (node (lf 1237127) (lf 16912621692) (lf 1237127) (lf 1237127)) (lf 1396146674501730326) (lf 66526426882121) (lf 70927023841377)) (node (node (lf 118209782161559) (lf 123158187999296) (lf 118209782161559) (lf 118209782161559)) (lf 35738356244511) (lf 69825364418591) (lf 3424537)) (node (node (lf 12819095703) (lf 131957099724906) (lf 12819095703) (lf 12819095703)) (lf 1026930679425286276) (lf 62129454243881) (lf 3408225)) (node (lf 128104984289445) (lf 630853) (lf 9372026984762366017710) (lf 15301910628))) (node (node (node (lf 1417349) (lf 138548666662936) (lf 1417349) (lf 1417349)) (lf 35737953443865) (lf 136903762043081) (lf 70926084087873)) (node (node (lf 84628054252196339615170568) (lf 136352864600136) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 9371810785588751548590) (lf 70925010329633) (lf 3522857)) (node (lf 8264866511433774596240) (lf 127007486189767) (lf 136904835915977) (lf 3441009)) (node (lf 499757) (lf 16040714443) (lf 9445818464106941382832) (lf 11275395112))) (node (node (node (lf 1187857) (lf 139649252048936) (lf 1187857) (lf 1187857)) (lf 12416524441) (lf 14967070875) (lf 9482770506747171700928)) (node (node (lf 102814874558611) (lf 126458199326806) (lf 102814874558611) (lf 102814874558611)) (lf 141300197744829) (lf 141302345474265) (lf 3506497)) (node (lf 8412490009117514285188) (lf 114912455614661) (lf 1630363545428901930) (lf 3441023)) (node (lf 16040452267) (lf 8265082710607389065360) (lf 140754200363192) (lf 16107233392)))) (node (node (node (node (lf 303109) (lf 15033171985) (lf 303109) (lf 303109)) (lf 12685090965) (lf 122060287959190) (lf 2089087)) (node (node (lf 10537312403) (lf 123157785346106) (lf 10537312403) (lf 10537312403)) (lf 12685107373) (lf 1135028616763637916) (lf 3260685)) (node (node (lf 2214846491) (lf 139653010145376) (lf 2214846491) (lf 2214846491)) (lf 13624729795) (lf 131407143297191) (lf 3359063)) (node (lf 8486285992611741450374) (lf 120410282221763) (lf 69826572574799) (lf 12885991488))) (node (node (node (lf 40134926082057) (lf 102264782405656) (lf 40134926082057) (lf 40134926082057)) (lf 105015642742935) (lf 66526963769429) (lf 70927023808577)) (node (node (lf 118209782210711) (lf 131954281152576) (lf 118209782210711) (lf 118209782210711)) (lf 69823350956063) (lf 123710025195679) (lf 3211553)) (node (node (lf 1318945) (lf 136355548954736) (lf 1318945) (lf 1318945)) (lf 43435608825923) (lf 62129454227529) (lf 3514795)) (node (lf 8560118009301034123400) (lf 14832738501) (lf 1974385) (lf 16107044869))) (node (node (node (lf 918828892453732484) (lf 105564391079976) (lf 918828892453732484) (lf 918828892453732484)) (lf 12953526455) (lf 136904298930329) (lf 141304358969585)) (node (node (lf 119307280507029) (lf 14630469716) (lf 119307280507029) (lf 119307280507029)) (lf 1581121) (lf 106390194929471084095537184) (lf 3424567)) (node (lf 2617548835) (lf 127008023109831) (lf 132506789388457) (lf 3252619)) (node (lf 12684992677) (lf 8781650092566125297862) (lf 991317) (lf 13422878792))) (node (node (node (lf 663569) (lf 12214501430) (lf 663569) (lf 663569)) (lf 136902151184537) (lf 68725987057755) (lf 3162371)) (node (node (lf 837756402579759250) (lf 138552827412566) (lf 837756402579759250) (lf 837756402579759250)) (lf 141300197744817) (lf 9445746397716005126304) (lf 3227973)) (node (lf 56627600613411) (lf 128106595147913) (lf 7584178253) (lf 57349)) (node (lf 1450033) (lf 6241820741) (lf 2089213) (lf 16912539772))))))
set_option maxRecDepth 524288 in
private def p1095404 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x53406d86f50d65033e067840b01a228320d5c6910dad034621380d10f3a281c50a40d183561e54068862e8da31d9c368462f884e2792068c1ab0f2a1ea406880a5144626fc31787ca938b04ec0fc82da937f25f413284270bf614ac0bc8631003e006c4e48791035a1b3437ac6930ee226e431241ab8f521bd40d582b3057a27c20d5c427014a26fc3e589fd14221ee43d28441088a1ec43d085f50986159c2b584230f7e1e4419e81aa937f109c2fa89bf0c861efc2b38a00937f03444fe8427141e280237ac7a901a2033c05286f5057a27d43e541ab803e006c4df820d035625b428d46f58c62109c4e287cb1422198432f87b90f621efc22587a113f2007c00d89bf030a1bd24e2c631084e007c00d89c90f2228143d886710f7e083417686f10de61a4c34587710da227140d885470f412726213878513ee158c3d087b508961ec433385e10f8d1c3e12580210036095c3c8897d032a17dc3dc852b0ad61e844e483490e1e1d2a517c7c713d20aa427cc4f90c3927262958179032a15ac3dc87a10692146a4c3c24b01921c1c3668021003e006c4be89db02f20b342fb852b130e1e440d589c90f72155c2a987a10f7e17241ba49c98f02006428989c8930f14ac010801b13ae15ac4c387b8933b26743114a2d895618943b886930e6a137c24487a48a5b1664296851894570d242064a298596090a4eec021003e006c4be826502f217dc29589e1035a27743d049e393c6276a513c4ab0c49102e0568795014a109c21d84350872102c06887c30f621e844f28a230c6219d433886610f3a1efc3e586250ee21a4c37882ed041a27e2512c3590a41288e15889da9443188450fc6a90e6928760fc807494371c6c272868b0e7128662a985f48c5f18bc4ed49e1803e006c295856b13c127ee010801b0a5627ec1ba83eb0f7d285e25c841e942b09d42fc4a11884e2842509c2a90c39281e50387a48ed31da435dc73f0d7526ce00e801b01b626cc3594a07888e11043d886750f8527c64f887ca93eb27d43e18661140d28463d28441088a1ec43d084c31411283e2fa85670aae280c3df87b90b32188a37ac1ad041a1b4c37a82ec941b27d43e14a0b8ace17d24e2c631138a18943dc84a314130d642114a078f62281622087a494071ddc34586df04651b7636e87730de127f621385f513fa28063d084450f4927f60bc897513f91d9634587648c5f109c317841e93ff1d943b386f293f7154c2b489fb0f7127f63dc856b13f706143c849f98f2227de2b5878493eb111c3d249f384661e523d6c6030f5927c6305879893df0af411949ed88a6107a4f5c5690f7d27a613586690bee1e1c00c82a912fa089418881650366076c10c855b02ed279e10e850a93cb09942fc49e38f0200644be826503f217dc3d285e50f6a15342b1819f002205941128229055a028a4cdc667133527860d6879093bf1b4c17386f58d1a1bd24eec3710f220d240ca87b893b7099412149d98d1a1b4a4ebc55913ab09f42fb49d38c6219cc310859f0f7d27462a68520939f114c4d4c6750be9268e334899b8f8e263e2f187a489af007c00d82330dba1a4c36684d70f22263c0d644d784661b8434687490dba1a4c3838021003626a428c899b0f3a09f426b856b0ad21e843df85c106e9266e0a6899b0f62158c4d187b4939b09b44e349cb84d61e0400c897d136e07e44e4c19f002205941128229054e028a4b5c96b0ee126f64de87b1029a1e7413582d10485271e0ca8244938b18c433886230b321efa4e1c54d0bf527063318994931f14ac29b853d0f7e1e8422b85f50ce219cc4c749bf8a5614dc29e87bf0f42197c22b85f4937b114c4da49bb894e18924dcc4a3083d26de12f8242936b130c20f49b38d261b7411949b1899610924d7c1730a1526b613882249357157c285421584fa08540df497988a625e24d4c52b13361e7413e85f70bf619cc22b87bf0a6a1e824d3c2610489269633485f89347114c2f087c704f2268633385f8933f1dbc38c44d78042006c2fd85f708a6115c33186730f621e843e587bf07d616641ba84d7133b1aa4383499b829a1ec4229878584f217ea3bfc33d084906ee0b981ba8d9718ec2cc85eb0c461d84354c7730ee106360b9822480031e14000877f00c20634354875f0d9526664be8794932f09ac2fb499584ea17da4c9c26b0bf126462a685f48e1f0dc4347c68f0e1d263e3ce814d0f612636314898b8e461d9c3bb498984ea19cc2fb44d78c4618a431884d70bea114c3d849878f420d241b849858b42188a4c1c33d0a4926063e185df0f4925fe154831092fb0994122497b8aa625e633885f492ef17fc3e3497586b2155c29249738ee61d0a4b8c66108be17e24b7c3db12dd06460c885590a4925be0fe8074835306a44b6c74312d71dcc3664969816202bc4ac49678dc225963ad874892c702b411a4961830a08ca22cc45908411a6e02681510d361db435f46a78d4e1a1602686850d3519fe2c98518800719fc001495f8006013433f876b0d3125763b986dc92b70b0431149598312062c341c00300c21a0c3b686a692af027411549558d4e01824a8c16b0a1d253e4a7895102e621ec4a9c25910b525464a7825504a205cc42f494f849608924a6c94d129e237421988e0929f10fc21688f2929b23ac47e84291235252e2ee85df11c5) (q (ReplayFast.packedGroup 6 0x188a16ac27b0bed00063e182d509aa092c000878d014a008400d85f70bf214ac213846108be116c3d287a10f621ea42f287b50ab615343df87b907d60d241ba87070d261d0c28d817904622662343c1790489135616a87c309aa18c405287a50bc617943e387b50cca196433386690ac215343df87cb0f621e743d087b90efe10f436744d58c62092c000878d014a008400d85fb084e118422f845b0f4a1e843d887a90bc617943e387b50cca196433487bf0f961e741f5877f144e1dc4349870706ea151c4d7879085ab0b543e1436f857a189216ac0010f1a1a1c16a836f09aa1b4a384c4ab144e1bd64c5840c8ddb1d9c39146d384f617e2344c96d03590dbe13d84270bf10b5634380010f1a0294010801b0c621a2416a846108be17b43d287a10f62178c3e386650cb219a43df87cb0f3a0fac255877f0c4a1b3c3b887770f721a4c34587070dbe0dd41b78547067a1e442928179032a27ca16ac2d50d0e1a2431880010f1a029436b87a50bc617943e387b50cca196433485610a9a1efc3e586d30f391b5e13d85fa8d131e9421486d689ab00043c6827b0bee0294230845f0f4a1e843d884d51369136e3b9871e89ab1c6438e86890d1a136c26a87948d0f00043c6827b014a1ea422d85f90bf618c4343898f0f8e199432c86670cd21efc3e587b10f3a1e942f287b50ac21534369c7a10f721dfc36746ad841a06c2343c7a900021e3413d845b0bf617e44c787c70cce1ec43d2843d0bca1e842b087b48c5f1aac3a986ec8b8b0d2428b418d82e626aa068c29d044900060008980819f018434386ac819b189c17685c509c5000605280d1015a1e54000824b019e03340c6870f0f3a261c34985f90ee203244ed82cd0c5e1ec44c78a2e8c5f276c16887cb059e0b34158878709a6289c31b87c7055227a4113811102ad063631889db12fa0ac40c6879d0cea19a433187b10f8e28b43e5418d82f2092c12b8791032a1ee416a82b10c62263c3e386650cb21efc3e585990956289c3b887770d261a2c37887350e8e1e9427185190bca172c3da82eb0526063226bc7430ee61c1a000c0d1015a1e5405280cf0156000406487a513c618ba26ac6d30e1a2772000c00105ab266c3d840018f2a00042f882d5029a1bd216ac631003a006c06d86b30d261dc416a879d0cc61f2c5118a2685ab006c00e80db0d6e1a2c37986b30d261dc4121863105620ba451387cb0cb20b543e382990f3100063ca8001029a1e74331826b0f9612ac2fd852b0cc61f2c1358631003e006c4db897d05620bdc0bc8625044a1dc40d986930f221b340d640018036007406d86b90d1a1b4c35b868b0e721acc34987710c621e5426a879d0cc619cc13587cb0f7e17ec51484ab0f321894271862113a60b0c1f58599000227843d044d58036007406d86b90d1a1b4c35b868b0de618c43ca801f0036276c4be8265056205e42fd82e90a560a4c0d6822503661e42068c7a9019e029406880cd09aa092c2fb852b13661e744bb84570f421e9422987b10192008400e801b0f5a101c38c86890e120dd41f587bf0ad2154c26b49b38f4a092c12b87910bee158c4d94977849617e226ac4d508a6115c3d887a50f4226f43ce824f12ee288c3ca49bd8c62008400e86690ce626f24bbc4d508a61ec43d284570f4226fc3e5824f04ae1e543c889cd12ee1ee24dfc6310042007432c865f137b1f1c3df848907d6267650d840692ef18c436787bf0cca18ba367c02100360fac29a8599133a0dd226ac6310042007426a879d0cea19a43d887c70f4a122420387190d121cdc4dc84de89af1e4412989cb0f2913563c38781049e095c3ca879113b625f40c98421083e0f6409d807481a31ea406780a50042007400d80d109ae114c22b87b10f4a1e8426a82b10d9e1e740a6877f01b625dc3e546cf936a1c6434486cf137d26d6010801d13e91dfe15889c889ab115c3d087a508a61ec426a87cb13fa1e74010801d136a1eb420387190d121b3c4de87948d9f265426dc7090d9e008400f801b0a5627ec0d683750f220fac4f544d588a61ec43d284570f4227f43ce8021003a006c26a89b50f5a136c20387190d121c241ba852b1329135622987b10f4a115c3d08021003a006c4da87ad080e1c5c38c86930d121dc43848625094613543bf836e936b008400e801b13f1135e06884d7142a1e7226bc7a9019e0294010801d00361e9426b87cb136a1ec40a680db12ef1ad43448719080e12244bb44d7819e1ea406884d7057a27943ca49b38bca1ed226bc7a50bf217d42f287b504ca09e42a687950f221ee40c284d7136527f6010801d003605344fcc0db0d6a1a2438c89f5880e1eb6244847d0f5a1f1a4f8c31b06c5034637a80cf0042007400d80d10f96198432c87b10f8e053406d86b50d121c643d28489080d034606882b1014a272615e89bf93b61e524d1c5a70c41034606886f593461e72068c6310f52033c0528021003a006c068845308ae1ec43d287a1029a036c35a86b70d721a24345868d0e321ce4386840709121f1c33287bf07d6138c1b784a30efd034631880cf0042007400d80d10f96198432f87b10f7e053406d86b70d721a2c34686f30e1a0bb410687910f0a27dc29587a107d60dd2068c7a9019e02943d2863101a21b5e3d886670c5f178c3e3440b84ca17ea068c01d0036) (ReplayFast.packedGroup 6 0xc620b1c76f02c5022e3b7808a8d871dbc39546bd8ede1b9a0f4c6fb03d11abe37d86bc8d571cfc39746a38e7e1c9a2f3c75d0bcd0c6637e831883d31b640f441638d86058a045c6af011501863558060809b1a8c026469d8d3a013234fc69f00990b262cc82c88f43003c3d04959805e25a21f7c03112b10fb601d8a7286a3158c4ea426985022a3a107c26914d905b603e820e829f01ec0a7415180f6054200fc01f02d90cb6019835080430084196404380fe0fb200dc01b0085010600d8040813701fc1f7401d803a026a50dc5611435034613a80d092ff19a44bf49f588b627d24f8c03b13e11eb601487ac87fb021c1fe436580760d921b0c03b06c10d8e01d8362866f00a419b404b806a012a1fbc08707ed0fee04383fa87f3021c1fc40a3804a028a10cc0850431085e042821682ab020c0aa4047806a011a0adc08302b5012601a804882af020c0ab496f807625ba060c0370181030e01b80c2818b00dc062419d80720672063c037018d0cd601483348437021410d4159810605620d0c0390341067e01c819e867300a419c433b80520cea0bbc02702ed0eb61dc83ac9557158c2fd4aa98ba20f442ec4aa78b221742552c9e110892a8e54388e8930705e44c14aa18d52274a3a7c76f0e9d1a9635280608e67176c476431586e60dd418a832c8d43013439986a0953f12bc2064a9d88fe237a54dc1ff03812a660528236952f239c54ac57d11d91bfe3af86fe952711842fe4a9186f21422547c04508c2039a546c0ad108906260c485188c5f0ccc28842c98b361674030862f05912a2e2d08620951315ec47347678ac617da391c7670e46103a543c57d11cd2a162b58a1a94ff23a453f88ec95070ccc2844a81853a0c2253fc58511c529f60ca82408e8f1d9c3a3851894f7256c31182d9857221ea16bc2d900de0b5a53cc0ad0872104253bc7490c4529d628e87470ece1ddc31140d581ae03540a68869007e2332539c361079a0f6c2e94497892a125c02f4a718952138c1e2840c86070c0c17b824094df04ec16d41178452089408b80a294db0b3c05a824294d7229414c88bc94d30934533c2b3046529962b489aa943b00e450e4a0b88ae282a3b5c55b0a211a963b586a4875b0c741d64a638cbe17d2517c825010e0214517471b8ece1c6a530c57d106d1ade3b386b68e931d243bc4a5f8cc617e252ec5e3102d296e4f988168e171d9c3854a598b422802372c6fb0dc906e60b981b88f1b00fc40344e992ca1c9224fc43109d1013e3c6804f00a6127a52bc60f039215e252ac54d0a451e3630c878d0986021c041804f00a6140424d4a53935e201a3adc7790b9a1d663ad8758948714d42e249e3810e02143328a2e8f1b130c52184d309ee278c3c68a5193fa20ca527c1730aa21432526c2b90c45278e40b89e313fa20cc029804f1486127c22e881308be200c27b8427103a25fc4078a3d095e291c40582650bee156c2a6882f1052190c525c5990692292637a8620948f02b412789e1057a27e411a497f810a020c13a897e948b08d44b482329487013c029849a94830d2451fc40d0e4a1d263ad87490a2d28f62ff8838947715242f5439993a60e6251cca1f09bd1cf639f873c946f05344f0877309bd28d62a6850a8ee7136c39a47718ee21dcc3aa4a338afa20aa4fac083010202dc346c26f01cd139e2c9851689931d2434686e10465130e029804f13ea139c26184c9093528c622d86d2945f156c2ec44e780a6013c273847309351a2e3a3868b0eee1882516c0870102288e1ac855708ae0e3250dc4570bf528460a684de9403061428c49eb887a13a61f584dc89cf20e440b84a309ce13a44fe88330bf217d450089eb1051283e32182bd14060dba506c7770dbf1d9c36f49eb849627943698a1504f2202c401880f100e0af42f288250ac2156c409882f007e16644f5896b0c51281e3bb8a058ece1d1a500c5f50a9a278a4fec5df102d27ee16086288f17013c3c580b7017a028a4fcc7270e7e1b8a4fac06700c6014c0278473093e17fc26849f38bc620da4f5c52b0a9a156c414882f030a27a610681ae93c7179441249e1815a103a4eec5df1065274e2ca8620935709e42fb498f857226ea4bbc9ab105625dc2bd898f105d1be63be82e90d231a4437c49cd8b42145a4e5c4ab0c4127262d08518937f09742f549bd815a26d615982349367180c268497792ee20aa4d5c5dd1065266e2a986650bed26663e7878700ee025c04c895e931f021c042806700ca19942ec85d50bfe154c2de46a78d4e01824c3c0ad046d260604b80d68577051415d82ec92ef160c41b469984f20702340c6990099000e34080028f9715f42ec882e8f73070c0e3846d08d603b407883970726257a22cc0b708b11ec61de85088e1f0d7c38747ad877e0cd23d0c35d0f42148421285af0b5a02fc03a47a1802a0d7429085250b5e06723cec91308a623d238fc71f119a114c464471f88ae117447945418e3e1e744308541119d1e762a3853f10d51e662d785d68f1b020c043881b1042114c280471f8e3e24923bfc82f0c8220e23a1c52b004e00a43d185430a1a1eda38fc8d50a8621c2297c52f11a2150c436452f8a5e14c4430471d8bfe180c4a384a712191c66154822686af0d5c290470d8eb61c32387c5ad0a411b3e25284de8d270b0451344d5857a))) (q (ReplayFast.packedGroup 6 0x10325cbc5950c452e562ff87cc9717067429442c7858e02a411a4b89800a001c0048b8917161d4a5c9c009000e00143b64b898012001c0028b8885e308a4178822a97132e242ed872e97231b9411b4b8f84fe25c25c6c95d046d2e26012802717112e2e0128027055208aa5c4c2750451127e252849e820f0bb408382e68b3f12d42cf4b61894a2d820c9c193059a091a5c3c5df0f4d2e162ef872e9707114c5c0c67514292dfe22989a096fb1a3c37b4b7b8a422de629285af03392dde4c88b6496eb00fc19586f30e160dd25b9c1bd038207b410d4b7189fe17b427e4793841a1e4a5b7c34909cd2db62178a468ee728ac3b989ea96d715ec00b4b698bc61d4a5b3c585002d2d962f287b696c7191425587e896c3195c24f4b5f882213a428d4b5d869214f401f851b09af135c1b942e1830a02b41a4853d007e29e4392872913b21abc37281af01b20b8411c4b5b85560ab402f4b5987ea0e321b2c31b06c92a9e0ff8aa696af0a645474b55841a15142e64b53825e05525a8c821001a002c39f4b4f84ca09025a6c66315e5030609880c0963b19cc58e4b4b801a003c01b4a498ab614222cfc59f068a29225a4c67513252d1e2be8938968718844e9859912592c0e33a845d1605130e5a18083010e130c2814b45804e00a42874b438106021c2804b418c0623c259fc043009a1c5259ec5530bf51bfe12b8b248043008437f869c9677095c0a682ec967305fc28c45898b121a1259bc2b905d12cd61a4836c8d2f1a5c34e4b338d221d02597cb2f06d90d061a0840c934711843c747498a16143c2b083348b4f169c1a3874913452cc62c68ab6900301fc4004b2f89b61c1a3cdc4610f351a3605b845b0d192cb615c86248287050c3534b2989022ca2536c4df09ba04840a783e914d92cae218810987d6127c08484e2965303b423643b188da0ec423846c1826a024a030c14f00c21b02512c54f14492bb65768954858b259428e42c3858a0b0c4aa4b2787c60d141b94b2585722c8e14c82e9829a0ba254ec48915392c8600686ee963f00343974b1d8ab6265a58dc6bf12aa053c1f184e29633116c57246f5896a1bd44d14b1795e6220204cc09901b52c562aa8a24962712ac2074b119232165448b4b0f9406188a4dcc0a513712c3646282b311252c2e405880313ea206a584c45715612c1e2cc88ba960b24942ca8922960715842fa4af384fe2bca580c46115612bfe22b838e95fb003c005803895f700fc1ba4af98a96142a57bc185141d2bd62d4852095e7116c2fc4af18a9a156c48a859912312bbe191895095db122c243868487cf121c1f34aeb9172153445d4ae987d6112c26e4ae782f61a92572c0b7083d2b8e0c1817f0d050f9e1f384dc95c30c8c2844adf8f620fda56ec20d05cd2b6e05b824295b308343c44ad7926e0fac4694ad58a9a156c56283eb125d1cb639e84dc8dd31ba439687b905152b4e2cc8a2113d52b460ce81650a152b3e56788e108562332567c4290862231a566c98b0c412b2e348877c9593156c2854ac785822582562c54d0ac22342561c27f0bf92b061608234957f27844464abd8ac2142255dc54f0a112ae610185cc956f0b1416186a6956b09bc2fc495f81e2257a559c13f061d2ac62ab85f4955f01fc03d84e2955b244c47a84a51209207640e800f001600340254a8f841a1e0a539c57b128129b634f86c093ab27545368903095e23ca536c4a7095623c24eac91f12021294488471d8e3a246a4bbc3cf07b20e324b4c2b305320b9a400c3e907ca1a9a3ffc0ad08251fee2aa852087ab0f641ea83208fef00ec01b84208fe715f442947e985b21fa23f8c2b9058221ea16cc6250fce0b623f7c7e7111a274c44547eb92ee20923f4c89506de21e23e9c7d3126e160c49247e7858218923f1c3eb007e0dca3efc06f099d1f76013802504511f6e4fc82368fb31f643ed8449089e212a3edc8cd089a210a3ecc91b10aa112c46b4049810201223ebc7d710b6093c41d47d784ae093441e47d38afa161449147d1909202b444147c9817a090a3dec73f08661dba3d7c03b007214a23d5c229044e077c0bb479b8aae17ea3c9c2b3049a0b9a1d4c3a906411e3e2b085fa8f13053412b82ee8f070acc126818504661b7417346cb8a661b2a3c0c6371395005e3e080168edf1eac3eb476d8f4e1f4a3afc79f0fa11d763cb87808ea71f243b7473f8f661db2397c7c50ebd1cae3e6875c8e4f1ef43a947118f461cfa380c78f0e5d1bf63dd872a8df71edc39346ef8f261c4203ac79b0e01012e3d786fc806b1e2437d4023804600d2015c7830055006600c86ee8093008c02540478046011a020c0230091006e03c801a805b01e4020401b805a006a020c02d0081003e0078074801b003403a400b801601d200bc7f7002d1f5e3f380168fa71f8c00b47d18fba005a3c0c7d9002d1dbe3ff80168edb1fac00b475f8ff6005a3aec801002d1d4e3f980168e7f1f7c00b472f8fa6005a395c7f1002d1c9e3f780168e231f5c00b47018fb6005a37ec7e9002d1bee3e8801680d701ac00b406980d2005a01dc03b002d00e601c8016806b00d400b402b8056005a377c781002d01b60368016806f00dc00b404d8dde0132030c75300c11a7e3a9869e8dcf1d4c38046c98ebe1b2234bc75f0d2d1b663b687108d8f1db436343198ede) (q (ReplayFast.packedGroup 6 0x205c21e87eb104a0fac3e780770f0e06144cc880304a600fc0eb880f12fe20dc325858b0b1a12244f584e50a1e04940a4816b0d0a06b436a868f06e60d1c4aa859d1571075e129804f10421f3c03b87870cae08340a685cd057613940eb859b0b3a2bb24ccc45b0da618c44cc880f041a17342c985991056181c41c499988b61b4c318827b169a20e42cc862312b60ac4540880c810727f441988170fd620942b1880701062c2c12689989617205c40384091616095c4ccc80f02ff25fc4f940838a5627f441987eb104a158c2a684090e161b7c36886b7009e208440b843d1052201c1f5808310162c2c13289f5007e2bec1938325153205ac0b781b1035a2e8c104817f014a266406b4a99822e2eb40088ba281071fac412854d1052158c403852b030a020c401803f12a206b2041c7eb104a158c403854d10520614041808104f6116c54c80e69467181c5198836977b17fc41c804f1042019403180671056274c25384c29777156c4c44bb985321e4a34cc7eb104a158c042808102e61a624d6c17313592ede0278821087e205a5dac2590bd51fae2f087eb106d1a56503862683af074c0eb82ee80371a5400d4bb3894e1882589c42916251fae28286010fd514c61268531030a14643a686e513dd1c8e39187768e8f06143a34bb18c8a129c1b7431f863e0d8a066c2bd0c8a1ca437686910e721ddc06647ff895610d44b189f90ffd013e0278816975f12bc51549b384de17ea105c205041512de05289da815702ac25b840e8d5b00fc12b86ac809f27cc027866714a1130e301881c809f021c041804f09fe130c031806713fa20cc22985ff1365124615e8962809f12440274bad8452023408b4bab88fa20723b1c7630ec21b0c354846b0ae618825d4c43714812e9e0a68a38972714d45c9438f8442142a1a2c4db0689031e07480e7011a031a1b2c38d06ca0e3a540c08501062a025d2c879115a29644524783841a1e0c44588930b260ae4311877d0d220b9a5d1c24500aa090a5d0c1190f5a004c051429f853e0a8402f4b9f92e6145a5cac27904f6011a355c6ab0ef52e4e21c8a40821711e4308812b021603fa5c4c88b0afa22325c2c80b001a002c007875c96ef1c04461863f12911c06319864911890d4e291852106a6066401d448790060034007800b0e010fa61f4848716892d6e0a5848b09bd2d2e4b088f695fb0e143d6420b84161a9a002c00516b51fde0028b4a8f7b001457e406b800a01aa034c00500d100de002803680db00140364039800a00e23d7c0050fed00ee002803a8e7f00143d74497800a125a08bc005022d017e002805e8e5f164c520465d895e1882118c3b90755076608780fe80eb001401c8037172609145c2865d0e5619a4397866f0c622e243ae860500ea0b0411841c983b20722299c00516ed08c6002872b0e7e005c0348039006e00ec035806d0c06180402584cd0e4e16e425384250a52274c3b787bd0dfa14cc36587770dda28143d9823113912e4e5c2866f0e7e197439586690e5e18c45c48017049609c4139825f0dde1c043ae8545089a17ac3b086a91726181403a4b93800a00e401d82c112b61b2c2c885290df92e160028b89055201ac5c98b8504e209cc10c805903b6028c1154b8597262e24154800500d608940ed8219036e1db42fb8b849727001401c8037173e09140028b9300d201ac5ca4b9f800a2e4c034806b04be2e525c9c2a917260c2a5cec5e50df52e562ff860505b92e265c48b9384ea10043974b89800a19b41548069007200dc035861d0c0a2e243b68227061a046405180e1142a2e125c4c5ff048a0b720dcc27103712e1e2d8852896ef16442cc87af0df92d1625584dc8fbb159c3dbc45d0be9121622e8ab0805312bc4e9402586920026252840c800f25542428684800b001400480070fba2d143db802504ca00a25b4c1ed061d2d9616780c28d0f029434347cd895e103a3e2c0a50562090a3e0c4af0c491ece252840e8f4f198c2fb47a38cd217da3cfc1ef04351e5e05b8455142d1d0e274841080ab07e40cf40298bba1cba013c9f9082100960048007000a1d0c0128027045201542f980290a1a1edc2f287a685d3193c02bc5ff0ea5015602a80050012001c3cb8b890f3e0acc03a82bd0f8101563d18b890f3e015c02a80250012001c002802705d208ac3d98753055e18e43e0c60b0f991ece3d182e9001200140038b890f3e1ecc00b864317291ece5c387c517261e8c17486310f662d923ddc42f13c11e8e12587dc85d32e243cf80250012001c002802705d21b7c3798b870f8a08a4115827905261bbc173820d0f461f023d9c55b0be91e8e01380290f4e17943b587b685d30024003800505d21d0e5c3872e8803177c3b642e985d21e5c1198179046a2e243cf80250012001c0028027045209e413d86ef0e02061405687bb0ede25d43d187430f4e10045b4866716ed100601f84450dee1cf4379870b0d6e002400380050f66053406d85e30ea625ec00b83eb15f61004272497b8cca2862174c79704662e243cf80250012001c0028027170e1f144bd822904561ecc13d829305d21c024bdcb890f3e1e5c0128009000e00140138229045609e414986ef05ce061410687bb12f61f025cdc349030a166453a4b99841a1a5e1f585cc896b0744173402d8d2e00b21a2c4b5068a) (ReplayFast.packedGroup 6 0x27d6226854513ea20e2517c1bf037a076c10d44fd89fa28b608c80a289fb028c02d811109f92886157805b0226046c27ec3f909f9287608b80a300b205da3b4c25d007e17ac3b480d693ff076c10c43cd879a0d821f6c21707d927f60b7822892ff25fc47c49f593fe17aa270ca2109c127ce0f682188a73168429c42a78142089a152c2a7054a017a4f1c67314152776137826d008d26662818b5309f525fe2be88fa92df066c12049038aae1e8a41cc65710711a2e2d0868b139120e61068b3a896b1a1c5658bb0831f06640c7856e83ab075425a4837849a05f44f74833923611f4486404f809e2e52002c04f00090036027800c8017013c005400f809e003a24bc04f092d1e8602787a0808f013c0234041809e010202fc04f00bd20be48787c1129120ae02780650016003c006803b0a4d096e12d843b0bd520a62ff88258c062442410c04f001e2c7a40dc943057a22fa40bc885030a2452409c20d035e1b4437985ba901f0af411a480d8b3214d453b480b8ce2282a14fc04f053d201e027800f1641200e0278a8300091d5602782450a4a1d5429147f78afa24b21f1c34707c60dca3f5c1fb03391f3e59784108d2b1794476452d8b321a5429647cb96ee25123e2c74b0d4610c42558a2a89d3061429e851a88270d2421c826709d2104a3c3c1310f0d1ef62a785228f1b114c20e478b8852129426e4787812203fa3bfc04f00161fda241ca9d11c2120c481475f809e0034007800b0ea50ce61c5838d077a0ce23aac13712dd16de0fd8065809e0192043c08712510b8621c82e08b6b0b7c5b14491849e12420ebc64103ad12762da80730b6d126624c805b09391cfe5578a6c85c30934170403180622b8a29cc53917511bfe2c98b928dfb10e45ae46998c8a1bfa343c645166d19f63278b2480f7193c591406180f601822ddc64d1771130e3298b5487cf10f41f3431f88622c9a133c53516dd064e133819283930f4c18f416782ce0722060c09101810d5e496857d125d0aee027800d0016003c37e40cd809e0034005800f0ebd021e539893a81070d5c027800b001e003439f408190e606544984067809e2872032c00d0f79018e4768949162623fa028c26f1345013e52880510d32201c02785bb05760934405404f94a2013c028c80f12fe296a027ca510b76018c3bb8765009e2814376805110260aec0328067101620a4040845708c2206c401808313c102062dd82bb10161a64403818500a2204c0438081071a0cf428d406780ca20a434c8067100d01962dd82bb0fd620940288813145a206c0668a5d134620dc032880280cf1fac41288170a6e20bc4f189f2809f014440987eb104a013c410852b0ac220cc32a85ea80c7205c4ee84c30fd620940288813102e018c40d80cd1346019c40140cd903609ec401881700cf27cc032c7eb104a205c40585bb009e20844f1882f147a02b40a684ab019a2c4a031c7eb104a014440985610986202c027882100ca018c03384570bea296c3018659103a2ec441c45bb80a2204c3f58825009e20845db8833102e10a4220881b100609ec50d44c380a2204c3f588250986109c5db883304ca1e3a2cdc61d0bfe19f2261ca5105771fac41280511026013c41085610d32099440b85f7100e286c4d186311036200c0a682bb0e721d0437686910bc620dc4f18659105e20e41068b130f8a2cea23fc01102de045a15dc04f1042019403180670106137c244847d098620da041c04f104212ac0418838810b129c26f40778d6e1b4406c86870359014652d804f1042021440787eb104a01444f188330caa019403180670bfe180c3028839103a20342538b2d0eee1d9403b852b0a92294a03bc04f104202144078655089201443f588250bd609640c6880680a7186c33d4051857620e40278821010a203c417865707d601dc1b38053102e0cd421e804f1042019403180670b3620dc2be882b00a218342c8847f1039166e027882100ca018c03386010c0620ac40e859508ff129c23e8a2109b9021603b805306ce021419a43b7943e2d12042c81714a2021433489f2810b02143f5882514a201dc0328067076e11fc02885bb0a9a2652028c31d002a01940288a5688ff013c4108a51076e20bc1f587eb104a01dc40b843d06360214191806500ce16e44e8882908fe14d41b683750692206c57983510f1a200a23fc0851056013c410877f105e1c1c3548bbd14c10ede3f58a2e810b29443318087010a0edc2ff8607106e1f2c41543b794a21fac412855b057717fc519882e8413129c23f84dc834b00fc12b81b082130594292407780ee1fac28488248107013c410806500c6019c0d2407793fa20cc041881b009e208421887eb104a153441483490a56156c4178563100e01dc41c806700ca018c084874b0d4610340d2c4a50c122072084c07710722dbc303882a80ef0d24027882107d610c43e780770f0e19042558599173e1cd43aa87070212138c2e6837306da080c1068209076e00fc0d286850a3a2c6c4b281230ef2189a0ebc4ab13a505fe4c58a268107020c41787eb104a156c5284125816e098c12240838a561fac41289fd1066158c2a680830de61ce43ab8777102e20a440387eb104a013c4108065024a202c585826513ea2a640b7819f174609043c582b1044e0a4c0bf880f0cae2b72092c04f1042)))) (q (q (ReplayFast.packedGroup 6 0x2fc417982dd00e607f40488b1b0a0e0ac4295855d0abe2f5c112827305f20f841fb84b90fa62f04319893b129223fc499853911b12f0646b893110e6223c47e86fd10a918ce3198bc0964b152c5924ba597e20b7403983ad0a0e175623c839d05e10f3e4518ba510b90bce04882cd1636141c11f82f30a9a158c0cf826b12fa089454c822905ee037c55a42f381222c6c2838bc714ba097c11283dd079e0bcc17b85d5164910de21b842d118d1cbe39788ee97cb0ee418e8334979b107c5f3841c978f2c6c2838bf1169602423c3c78708f12d2e5df825f077208a41ce8478964f22045a588648fb3246448a8917110a2f6c4344529854a08aa23bc5e30ed90246301809109462fc430482db03f20b5c58d850708ee156c2a685610a521f62551cb27178e193446247d992fa09941148b7d01be2794318873311da252447f894111b224cc2158a4a8e67178c551472f91b610ac4804679927a236c4a189010e5e24d2294c1f905ae12e45e6897c88ef18243808091047e2fc416d81ef03f207f403982d71636141c158852b0cf22f94294847704c608a404e806b065e1f4a33bc5df0e6511de5f882db03fa07e40398be50a52133c16b84770e02141c158852b16fa08ec33b87d397f61f643e94677870a0e0c2ae832f0cee01ac4cc89f5813e024a3ecc5db17f519e638082d7056212e409283f70cf217545be824b04c21f64461891d128a21d442b89f512812df65d682448fb30b5c15883230a5608ec13087d9070a0dec21047d988ca1f64210833d0bb62df2048cbf10c0602425fdc9471272235c47e8931130a0d2450389cc94c3298446c4b7d9182235c48d8873127e215401f883916fa0dc25fccbd10bc62fd25fbc895113621e444b88a310ba0b8441f4bf591ce237443f88c711ca211420988e897e722cc45788bb04ce22fa5f8c071075a1f2a048c60905ae2c6c16d807303f20eb423c839d17e2004c048897d0a0e08ac5ea83350aba2c925f8c2db00e60eb423c80ff873a141c07f810f04552fbe2ef894697db178c4774beb927a15f44a146fd830a1bf25f4ca0d0c512f9e05e835b00752f961bd8be297972f2c5964be386360d825f0c93b0b4224ca58fcb1f117e193c48c43f787060ef41fb4b8b8ab22e2a5efc43d11e52f7654e875297b7061433f42fd8bca177c49342fb85fa0bea1cec08f0739140e4a088c30cae247217dc2fb0a052cbe59789491282190448e4bcd80de01cc5e68417099d2f661c183bd06752f5e0f781fd054a0bdc1de85d497ab016c02e82ae97a725244a0864311852f4646c893b126623fc4a088571122104e0568412979f083445c4bcd859a08ec33d85f897972b2c34c4bc78c6a2c9a5dcc86b1242248c4438985074f281c52c423f847e2c6c28383a70c1a0eb25cfc6250c462e542cc8b9e95c72f0c5714b1b8c061a5658d869512512d4e3488838874f0e9c3e5c13b026611e21d3c00d00ce07d40b4439d821a03fa19bc94912761a2c499423f802a0cdc283823f073a0e9c3a483350aba2f1a2c1c8e7152a23a21efc81710d108fe19b85070c2201cc03880150c120b7416d8bb90f96156c3a4826b00ba0f7c25184c7097618340e6816902f208fc30185610ac601242ad852b044a2d9c5978583084e2d1c5a985e31793239c34588e496a72d4c48047cb8f9618345e3c60316492efe152825f04490f7e03880150022183423c849d01fe016c19a837b07060f7a5dcc50700e60054306854f03320cd40b4805d03991f2e3088609066e141c00a852b0aba152c19a80710022016c07f805d00e6180c3068479039a128c25d816902f22ee44a4893b12661f2c3454bb997721f2c4a38647123d2ee63068bbf17721a2c49c85df11cd2efe2ed89468b070bd4073847e866f005419b85830ace18345dec603010d160e30686030b06176c5df42f985fa0be42ea47cb8f962ef44a247cb8c6618f448e47018e021f2a2c1c939124e160c4a24bc5924616844904bc38bb6178c4754bc18bbe23ba5dfc5dd12512ef631b891a977324c42ef88e496cf23645b38940976f09e41124ba9929223fc255891c96472c8c47a4b9f922a12ac47b4b95928623ec255891897270d2447c4b77959620e25b3c94911fe24ec48e89330f8a099a5b1c8fb16bb250c4978937166e2d562d08a3e96a7247c46d88ef126a12243b94b47928624bc3458936968b23644a088ff127624cc37f8856966f24bc1a488d4965f2cbc4a1863712312cbe31a864b123d2c9e4a18639117d2c965718b250bb62d1a592c8e90bbe24fa591c4ab12252c86112822b04ee028a58fc64d0c9622da58dc5e10bc6238a585cb0b1636211421a88e0963710a4217884a961723cc46e8441108d2b8e4a287d38bbe23b2043c7d3010d2b761de8334953b2d9c37d4a818aa226ba53bc1830b4a14620eac00d03a91c0638088c10c72251a539c05f054a0a9a219c4a5086610320a5c0bb084900b60a5814d0059257e076895e94db194c12c8adc94c321d43f1c85712821f8c48e435d86ba00ea395c4470886210a103ca6112850756005800f0e55051e0ea8207036102660a3809894c324f42bd892a94bb0b3c033825f059a1dfc1224a5b87e6001430e4a57803e1b2434e4a5384c229f2528c1410d4d28f61ae835f001600ea519c11302a91dbe007800b001a1dba4e3c261138d) (q (ReplayFast.packedGroup 6 0x2fcc45e47f3863600545c5827112961ddc3bd873d010e14ac50287d906460cbc56787f3125e2b144728c0913d5311616e8949123e193c4624c438c0631063198c3f8ab61a5261ec42b085e210a5ffc2a503b208ac11280f504e6028a0ecc1d917fd30ee463844911c1261e43f89871089306660c8620987330e44a388c10c8a246a61ccc390c7e18f445b4c39923e1954462481b869210ac51f41e183da0782397c6250e5e274c40d4c378886233261ac73909bd1cbe45e836f111519e639786788eb71d6c3104c33925a24f446988f9122e19243e2c7c50b89252e324862085fb252c17e88ea986315ec393481b90362232608cc1111012cd63088b349773221c45c82bd1771045e2f9845f022d038e11580e3044930be1a487ce984321fc2f1889097db2fb44a44b358c062cd25fcc13101852d2e3bb8a05079d1f7e03987de968b16642984307860e252259ac12b0d292b5e44382c11771280e30680868257180c09549998c9229ec3bb877d0d221fcc497886d11761e4c44447f38e1628143ec8ad7139a27243f98b3711f51fce502870b166a30b40c2834910c91e1e12982c11406256a3a4cbd3101919f661189488bdf09d41528224873b22f4445892d151e21ba183c8ad126a250c43b88c516ae224a095c6330a0e182404887490c1a04aa107c6750bf213ec13f84a3168904ae1de805d00b615845f287ad0ac615342ad85070a0a14ac2f78275044a08a410783070bda0e74051808f08f2128c0958b83165e09c41fb87810cfa308a095c12b08c50e7604e80e1061e08640f581ed02d201aa095c72302560e7423c84a317f10c1e5c08b2f04e2308c183878709461e041fb867d8eee281433e83ce8f0f1e1c20f430797022cbc1388c2300920c1c051808f08f2128c1fb84130cfb0b045c4420f84ea307c1078a988bdf016c29587d317aa30ac1158225013a023c12585ef04ca17cc4cc847904e2128c61187e90eee1df450286910fb20f3c5c48c210fe619f45758a5910bd2d165a28bf50c6a235447d842b16c50c1e13a86d3060e031c09880e68e47117c5c0420f84ea08a44ed820f014a037c5a58b8109462cbc1388b67159e2d8c4bf87231685104e44b88a30826229a616c8d317b62182209c89b107e21e420988a497bf22ec1598888963f22842f288988a072c7c2814acf959e23245ef88dc981330244994c2b8456089413d80a29853183449d4c278b322932609ca6918261b82534c18514d12e365c68716984b25942e24b07965a2c1c3104c2385f6281c5f34c21914a24ec48b88bd10de1a644284c1f95b62a6260ec897057222ba60cc62518322efa60dc0650efe091a60cc5a118291fbe20f83d906c51e063f787811149305e04a822a961b2c344564c1591460ae445d4131827204c2600c2bd112904c60988478825712fc09584788f03274c45344ff980229344558781113d04ae09584fe960f2c1c45f4b9384c2089256bc92d11a62b5c5c9836c95b323e44f0885083a7074c2e645d5908a218c56c88b0887710ec47e88eb085e215221dc5d511ba10ec4224b3590fa221444083eb1669304e4b284e8982321f45158888966b21f459a8888955f245c33f8914903f2abc40f4c0f917e0acc4464c0b981621fa5e7cbcf10d53036046803698170acc4584a899512238a604c4891229301e450895b110d1f9e6038599111a1f9c4534c0791461f9c4444a9d801a2a72602c895057a21e2601c421011a1eba600c8c51166272c45b4bff873a08aa121c8f9122e2efc51341978486090401b81970efd2ff6160887e97f7246c42a844111d52fc645582c111212f9e4558933127622442d0895a97af228415c88b897a722ac15c88c2977f229415c88bc8123184404846498c9216642ca892c8c9324bc2d089368c8f191c48e89450caa230a323c6471182193c48d46478c8e192445b40918c1a02423c0c781113508ee3318a1481230244239823a95472a8c59289190c8622da592c6410c8a22fa551c91f1286195c4624493943e27aa178c49300bd08ee58d850701220efc5928013065e1824301823b0c6615342b182f08fa72a8c5e942f185622f1c25082f105ae099454c8b1908be2ad431887018f2e178c46c88ff1266250438089488f2f231c47488dd11de2394380c349101908ee59280910026180c3048b1b065e0c6c28383bf0a56157c2a5855b17ae124c11d82d705e30bc415280a304e6089211dcbd7002a015415887010f2e109411d8b7c8e032efc38087d297af12845e3c119023608aa5e0c57d11492e9649d88d911fe24cc1338940964b2c6c2838091077e1d24319c60315c51756223842d108d0be648d893f0cae2302179c26304510b7616e891d0c8a230a16ec6390c6e22da11fc67b13c902463068611012106e650389848123180c30480911636141c11f852b05e606e42ad854d0ac6158417c84a317e20b741588275044a0a94198806b05e202741fb84b917f10fde59782710c4a1ddc50282fb1712178c47388e514b2218a17dc93b112224cc52c887485f32fc416e8073075a1752138cbeb129106e611f8b1b012218241798ba517e20b740398507164a0be40dc838507060ccc1fb82a5099e0bec11241b983de07e4283856f04e206e41128041054a0cc4035809d05e10fde283838506f60cbc3d78421011a0bc217cc4a30c12) (ReplayFast.packedGroup 6 0x2f4c59687090eee236436f86ed081a0d341a780551316224202ac243123a182449988ff1292230c62288ab17522cb43bb86ed00c60294476842917a61c2446c8695073a099402889db12fa11fc4d78054931720d43fe87c716da291442b824b1345090e3fb8609186e2b3c3068c41113e226c45684ab0486262c4d84c41986e18242f18c3f988a2b3c47088dd116223bc46382b90e1130ee5f28508986f0e7434a86090bc630dc23086d6986f31144708899135e2f32612c27b1345301e2be891697ff302c43f88b1108a093c47088dd116221fc422807b0dba26f2561c67508be2b0a5f9c2650bed26f612789bc97d72fe441c4699873e2392114c8b118162fac43f41df8d322262047c08f044e08a45ea81de84873114121408f811e04340514b47850217ea34cc8ed11de302c431884511622d1c36e869897d7093c03d4bcd91da23bc43188dd108a2fcc4584b778a7a21aa1cec603073902f605e8ba296af118455a4b4591de238432288b0964f179449049998bca266258cc66717fd2a1e489891f10d222145a288b6944324cc3fbc5e311c90e76620839d126624bc30687f68e670ac425b472b88e6259c59344fd8e36101a26bc9410b3225221d3cc0712550e8e324859312790b3e03782cf033f067c5a7439d8c120e721cfcb5711310e7631986950ac63104295860d17d61ccc4a4839d18462cbc5c187d2873b1ccc4a48c411282166431986950ac621d42b088d911da2fac07a852b04ca2c645e4885708fe05d401f8445174602f43a984fd165e24741f584d7067a0e7c4618bd316ee1caa067c2710c920e8c5c187d3019e15f41ce88a487472cbc32483a3019f24dc438888d074e033a27ecb1904ca2e0c2298bcd144213f411347339882183439943a38bc62a1a1cfc265083a0c842f683a3073e297402f82a502260c3226bc4d70a2d2fae30686330d2a158c2b08c410a562fac4a088ed11fe23644a4893b174a2d9c21583490e961a8c20880a5184a22442568a790e46215a612c26518562e8c3188bd908fd2fae30686330d2a158c2b080f5188214ac5f58bed186e18d46134beb97d630dc612857d11a5309661b82650c9215f428788e711f205bc1a4842b174602942088c250e4930de2f188e8986711fc5d14b5d96ba15f46194c2b92fa276c0bc82b1037219fa5aecacf11f62e545ae4c278bc62f143cb4c1f940a171446e4bc984ca2f22604c32b11b5076e0ed81dd04552ffe22e89e497fb238432588e8967f002c59f4b5791d2218c43f8b5711612e463a68253015a2e425fcc6dd14d12fce2558bca847329e4056825304721ca25ecc45f156910e6215843910891c261a48708832f29740cb42438486168427f4bc996322a625e2cbfd11312d465e2892a95db239c2d088ee895b22ac46c887511862d4444844a99162231c43f8b5110c5081632986551231042e08588b6805b10f41f589310b2620c43fc87c311fa17141a4874b140a28fc347873d0eae12b425483730b9a15fc0e9802d040a2bb42724bc1925e29ae45f888d14d221c248bc92d117a222c534886e90a3245c0a6885083bf077c087805e873b29ac1ce4b8b87b60f5c190806c953b003c0058a9c902320444984b518692304a5a3c383046621fa413c12100c12046534888e80f3209c03c8810967f003400786fa966b233c539c921145623d24d8c8a3113628ac44b499991ca23742e288c6904321ac45c8a69110d201e3bb86df09211be637c8984889b0f1459f4447889a111c47047f387c21732184c2a506111cae4a088c3184e22aa089c1110226089a11cc6e5047101fe0078b5080f301fc03c881906920dca38ac00b100d1c064358a01110d1b6e05280d889931cac422844f118d033e453895b1119026e067871506e20dcc1d9809a894329640c2848f8582132219dc6490c450bc649d84e7128108b61398a72841f002c410416d891e0bc2095c6a50db605b208dcc3b087e30da048c091077e03d419d863281eb180c34a86030c1218cc04883bf041e1844095832f0636004c28380f502362f1c11682a5185508b63e9870117da2f4c2f188b10572226207fc0ff033d046e3c6841d094217cc08c811b045917be3f88b0c893b0014071447390ca23dc500888087f323841f588c68707218c0c2887e867715342ab833a841f156c2b3833a83c324d443b893d118a224c4568bdb12ce29a20ecc86311ca21fc0c28bc8826321c4497888d030a2d1a08bc89710c2234443e8a69115d042e32888be81ff07cc0f040f588e602460488b3500260c74319860d0c06045c23c86110c1230fc07f8087165e0c6c18e8013064614ac283832f0a9a158c1988271093a07645ff806f01ea04c461589b113b60a4c5b387f3159e26645e08b9481ff184423c810b16e20e0c1de83f917b201c407f41178c12184462184a3166a18343198091171601cc0378117099e021c29585070a9a158c19885ef041e0fde1328c1e841f09c459787810eee28141e787f107ed045e04384b9171601cc251831d002a004c2958507065e15342b183310cf20fe45f986310fa62fe408b820e97f309ac4c98ba308be2fe25f9c4b9094614ac2a6867912961ddc502873317492e2e2518b8b17e630243f9c7f3010d302626384cb001d1fce00a85630a9a067c5978b4f0fe52fce1ee85b8971712ec25f800e958b))) (q (ReplayFast.packedGroup 6 0x2c60b38578815f180c53f8a4515490116301860914ea2cbc01b84a30d2623fc476891d0f8e20d44a4894109ae22445f884290c4210c40cb877711b21bb4502806313c2103405880af10ae0d341f780450a3214dc43a46938d26178c46e46938c1229d430186950bc6180c59788e111de23a443f8aa50d2615843bb8bf7118d09a61348898951b156c33985ce94eb180c5dd869494df2fcc522c52b0ac218345ae8b6682ff05fc521c8e50c06178c499417f82fe226430182689457180c33d49cf8eee1bb458946f990be1cbc43d417f82fe1be24d1c5e51225204e13c856b0bed1fde2f288b88fbf2134443876b93c227e44de417f806e182430187df14de31143b589db014a178c47f891d12922f4c0bf80628ed73114251876b0fee01142f189491186224443a82d9141a29a23fbc205188a178c47f891d129210c446c476b9616178c47f8949118622445238856895b12b447f46f98c12180c45888ef006e128c5a28b2d0eee23b437c867b11d229fc5fb88c70ac22fcc3fb8bfe8df300dc40988e30c1a156c4768b4511c2273c13285fb187e268c5e686f902e60e1c3b549cf91da22c447784a3168a2cb43bb86df17fe21fc5348863008a30fa409c5e111d9133e2cc8a4284d3178c455404588c201142b58977099e04e409782688e23002c007800d0e21200e14087668f17164c47347698ace1184531464f9162193c47044ff8c3e2e7a16ec2dd09fd02f600880bc889f113c3b447738aba200a1f4c64107d11cbe29b8bda874716fc1d147098c3e1cba27fc61f09fd10c621887088c6f18dc5e546f5849a204a1a7c43d0ee5065e1a786f48257097c0cb407d80fa04aa3b4c5490ed10fa621483e8841318dc10445ef88fa1e2a2dac2830b6916962158a2a8747144c1d1402588620092102c2830bdd042e102810a863b097c38c4231863a08c22cec6850d022554001859d030e14620c5c5a50316146201bc603006d1fde13d8bf71346231a395c93503c214dc43b462f8c5e001234ccb0b11f6214c5ca8abe8cfb23744588845137a21fa1cec0df17450d5e10888ee860b116c2fd42118bca24aa03dc4ab16d9015654688dc806f0e7402a80370f1a114c30489cf067a17d42fd841f0c6219c412580a504ca09e430683070c9201ec53d87770dbe2b045c4889080f7228c44a88a710f2217415e81850a6e29d201bc03704ea01ea0efc8e10c6e23ba03dc07b03be182433d41df806e01ec31882650d2a0e7432f860d03be22ac461894917ce283462441df806e01ec32f827904f6099412587f7021b178c0ef88e080f700dc13c826500aa0e742fa845700f6140c304860d021a24cc5f0867c821b01ec281803704f209942f1869880f701541ce85f508ae00dc13c82650c1a1824622807b1266033e46c867d0a7a21d203dc39d0d2a00dc13280550bea115c3068609188a033c13c827b049601ec3fb40cf912a229444b407b80f6033c45b8b4b0dbe2912067c5e303bd01ee462891f10b22c34449887717f201ea01bc0550d2a0e742fd8a1b0bee116c0208631183e182439586730c1a09c406789331282236449d8535021a0c14615803717910436108867c819f0e742fb872b0ce618341ab860d0c12015434a839d0bee1cac60f85fb08b6286c02080cf060a2f245d18037817a05d401b850917ca0cc4152805f044e043408c8478860b05cc5c983050381033e2fb86730bf6116c50d80410422033c5f0cbe10a7a14d44384be191aa14dc4304211983e05cc0e081bd04220682395c60900aa1a541ce85f70c6217ec22d8a1b084e183462188ab12662474461894910ae23645f0814d149a1ddc36f8c49135e2f243958874989324cc4d78c47912229a443a4c43873a1a5402a8a1b0c1217dc30686310bf6116c0208c418bc61be25a5c915135e2a6e4428a6910d1229645288ad114626bc43c885d057a14f45a589848e5705ac29e8257007e01da37cc89911ca2384458884511de239c5768299057229340a686f90efa095c348886305d605cc54d4055873a01543958c3b8cea265211cc8e511ba23bc422887f178a231c4318383069208e2395c39d0d2a015413a8c1f0f4e1cac5978c41126623b448e88ff128225245d484d708521884525877711b21bb403180a5188622444cb8c3b13b5310e476891d085227844d1885698830e7434a80550e56178c552c2750f4e2cbc60f88e511c2237447788e90956166431087770dda2fdc4638aa51842265c0288b0b081e02944db8c3b97460bde17b8c3782e62e4a552c9a311ba2c2c5524c1f82de142a5fbc5990a6a307a395c39d1312015217fc2ff037d0eb647b88fb10ca14dc3954243875a142202ac695073a01545fb88ab126623fc46186091292090c26b87d3149a1ddc36f8a0505c2224413285fb08ba18345d242e1937a29a442b887508be1e12121c8c311fe24cc338824317e626cc46c889110ae26bc170887497ef015434a839d17ee09945f9898b0bf6023c22e84f7187611e2613ca05135e217429b8a0097ef1a5402a860917ee1f4c2f18bed184e23941cf845d13ed2fde1ce867104862fcc4d989af17ee12a65f989af0bc6239425488dc948b0ae431c82990de61ddc1738aa70c4526ce22f827b0bf9262e22f89b2848719c43db40558d2a090c455893311da247447f88c30852182462289491752) (q (ReplayFast.packedGroup 6 0x9b60ca826d0eaa29f2275c6670be9135650e87aa8997226c44c88790f7620fa11fc23f1161021e2848086898f08cc44644bf8b5620aa25dc27b0f3506fe13c81be82b3044c0ac447591c21754474441b915e21845a9884287bb29bc2fb43d987b20f7429041ed83e207b429141f789d613c42fa41f383e607dc29142ff85fe23a220bc98711b90f6e582892a807300e401d852487af19a44eb43d39506017a1bec5250a4207ec2dc42ff8b2a239a17dcb11123d06fe2fd837d037d06f629285b70a4106462ac8361032206f213fc3d707a6148213ec52307b614920dec36100721492063c609006d011613d8970806f011406384b90c2200da063c045018e18440de867504ea0e7c58d40cf8fa624cc4a48941118621d4448893b019e281c397426990f6190c446423f916621ec3dd884084270614098c599161d031e02280c70c2206f41098b1a81eb14bc4678b771241031e0228611006e06f425d84bf04d22c6c02281bd006e12fc2518603018e01045438489047218345e8897f01ea30f45b1863516861ddc2be86ed0261031e561827f02a6117c063856300910446113805f02220c420ecc8fb0c8622ca0c9c8d50c8622ba098c8e7125a169446940f5926a236c4a185350cf1033e32484d4808b182402280cf0c1a03d44f18bbd019e01140ec80f482572b5c45040f58c061a540678bbb0c1a2ef4308860d008a00dc25180cf0c0603d4098827d1556116c0208a8681eb033c0228611006e132c263826b032602f40958067082e106c2fd847501ea0c820c9c26b15560d442b1845b082e01040c98c1b00ca0bfa0ecc275143504c6597848904e2252c3bb877b140a1cf43ec82fb171204c40ec410d8f6a1fb441186a6819f184401b84a3047e011430189a713ee1a542ad860d060a033c48a88bb126a21b442788a30c6e24ca067cc45019e092c0868949144228343f440cf808e156c6228a1b1882033a515c89f153622da510c8ab188e230a4fbc9a7047e180c02285690f0a27dc13c8457008205fc34a49a7847e180c0228611006e132c26389a70d2a09942ad8c1f0bf6105c5d149a78ad21e1420b89a693ef15a4140485d8bb2173c0f882168d272e9c31245cb8c0a1a52298c531118e11044214531887a112c42243078d26238216cc179161d08fe308823f13ee2a4c1838a2105b222b45868935118a250c449887717d6216216cc9f7047e0c1c5498611006e128c55182d90eee1df436f8691154a2c1c2cc885d0a621794410430793ee08fc3088aa3060e27dc11f80450c2200dc2518aa305b21ddc36f8aa5157e115c2b08a2a87f711040a684e30b960bb21c5c38d07160ef41fd4a2b945617d2583c915117630544368839109d2afe308823f13ee2a8c01b84a305b21ddc36f8489140a180c3068c23180e0f3a552cbc1114d21765e288e3070614b2298c89510ba22842988878860f180c183430584f60c12549c04508b628ac36949f7808a2a4c22b89f68fcf08d45608c0085b31f9c16c8c050c4d0a0614083049527180c022823f152601045438694952719ec5184a8d91622114127887e950f158c13c817e9407179442649a3934623823fbc7f7116108fe50186030c2200dc022823f08b6105c306808704ca30ca11fc603047d280e301867b150e280a15fc2bf1001019e033897c934f269c033c06713b528be0328a2e94ff09bc182448997c224bc436854711a104c609882fb091229fa543c26d0ecd1b6e36d8424837306e44e64a1f89c6287c5454a7f93d630b44684a7586361422537c27f08c529160b98bb69487197c5324a21922a2a1c48c492992422494495886b0a6e2ee2169c2d30172276a059c09d0166024a452c2790ad628ba34bc1750a151a4e2f1891c8bfb158454945d784f62a4a2e4c5350d2d16f65678051161513be59984e4899f0fac10585cc897b236c0288892869b0d3428b40458bd2184402244ad83ca17244aa812309c5122e24581498292137a1f7c4610ad62d1a1cfc45d0ac217f2109c037097609d433a84bd0ab617f430684ef09d60e7c109830f03fa175a1cfc5bd15190b8621588d484d309d433a8b4914ba09042778b69183506f601b84bd094609a444d88a3113222544568b1f0c0622ac31c82e1114e166431087770dda169444b839f04ca06f21cfc4a31136225431c88a70b3218843bb86ed0b4a225c2b08c2710f10bde12689ee85c300dc25e88ad163e180c4558639097619c42ad82e117e6225c30688a485c3159c17b42699636180c5108269006e12f425183ef0fa62c1c3bb86ed140a0b8413281bd073e12b42d288ff11f615f430688f8895b235446c857d0c1a234a1cfc8dd11d2133c46342e187de00dc2518269097a1f4c58387770dbe0e7c17088b3110229a40d0886485c31f4c58387770dda1b7c2d285e31842230c46c856105c10e7e476867d073e117c254c5630f090fbe01b84bb0ce2156c5f982f7095226bc25642f78ce211741fa85fd009e0d92134c037097a2fb20dec45d0f1d06862b189ae82ff05cc60f817e815f180449c4045808a02bc301894482ff07040de81ed034102be5e18045808a05fa031c7330c490116521860304d2180c3048a75165e00dc2518045015e24744a4894109ae18843bb86ed140a018c05289db12fa0ac40bc852d0a3224a429b8a6f05ee21d2057c5e3015d) (ReplayFast.packedGroup 6 0xf840f9847d1222212445a889d10ce232c343854316e907e63858afa83e722c443f884511de226425a88de83db18240e5c5ff0905052e05a8085134503f607c810912f6109c04286030aa60c1405a89890fee268c07e814d03962d1443f88ef0296237a0e5c1cb0c8a08420e5c1cb03b7179448241cb829a1794443814b1255067642b88c3112223b44a4890f029a11040a5c4a714722ec207cc0850b9602d40428553131203e425d8b0b0212180c4ea80fd029623cc45b88850ed6227a0a5c0fd13aa2c2c0a5815b027a1fda0adc8f50bca23720a5c89b113221e44568895113a191423e8a36827b1dac43f814d0ed6224c44186450b6a11f451c40fd9406211207cc08501f209ec4cd869481f302d4042846312f61a5205ac553131219c44d989ab0bee02d400980fd01f20426042869481fb02d42a98671135600542fb85f5010a0874110817703b6176427a861d0d2902d62a986710bea11744bc80b501fa04242a9867117e626ac4bc85f508ba2dec05ac361079a02d207ec5530ce226ac5f980fd16f504ce14c88ec821f2c341028c0481fb02142a98671131226cc4d585f7002203e434a40fb8fa223c207cc0f704560aac00283f310b903de10f80f38146046430e4085810a05bc57c40b58b5a173a042c553010a02d453a89d0816b03cc33880b5010903ce042855317e626ac53a80ba818b211c4798a11116502ce1028232810b154c0d0808501662fcc2fa80bb018a117407940c5879a0d84062819d04f903ce2a981a101662fcc05d85f505aa02145488462818b07b43cc40bb96f225c2059c6710cbe199404285530072068434b8989017601c403780c501e604ec05980a5026e02e40ce85230a4a16442d483610396142407d83790f762ad459e824b18422fb416e87770dbe1bb45608b131135031605d806f00e2197c33280850aa600e40d0869700be142419983b906c22bd4292819d05a603f430940bb810a154c01c81a10d2e262407280f7018a017c284833301762f8a07bc52304fa16bc00540e592e216b441540c58aa600e404f805b0cbe199404281a10a3e0394132827b033a031403981f3012603dc07c83ab0af2184a072c51f013e06842a986971312089c087809301ca309404180c503f225ba072c361017701cc1f640858aa600e43878085017606f400585b706b207b407240fb85420a42072c5d30ba219c456f40bb8aa61c3c0d08697131201bc05d821701ca04cc51286a6810b154c01c89890a4614942c885ab0b5e28f405d897d0266142407d8323010904ee07989f4826713144f640fb8aa614241ac870f060a068434b898915be217433280fb15522cf207dc0bb0be2105419a805b02b604f407d808e810b02ec18282b105ae04ec09986050c22107c049842708a631142418307012a2fb431187770ef61c6c39e84071162237c422814d0109039605d851f033a03940a540b58aa614242d785ad135e1a5c18d832f0662003c292804900be06742058265022602d43e587a1017e039609d89da816b02d405080e48f970cbc23140fd817203f44ed80930f96027c1df805e956b17d4338840b110a17ec13d884b11e6298c48f8275116e0af412586310b22188c3bb86df12c52aa657c870f02de088401c86c1037a002c1ac85af03da1a9a360c0bb0d82107a54dc5230ba607b40ce4a938c0e24ea541c885094e220a53eca7b180a188a537c2790bf110d605684350f650c06346830115b516260ba805e890314242f6861c829f0d0c1a38682829312040a4412187d62cac2718121029e162435f4833906623aa515c8e3120a11f448944838906243c48e847d11d9287629888cd088a212a1bfc37f009127de2ac826c874f0f6c1d349e391da23fc487847d0d9d268646e843311bd0e0649f89310cfe24e215ac201056a2cea138c45f04f6250c4e1872b156a199c13841f19052142403981f10702173a414c509155217641c0c38115bd06a6126818503522802221c4d3120227541a743b388fa20a2074c1a300920ecc46d88ef0c06195c5f7854707d603a439c873b0e161d641b68b99067a16444e889350c020e8a074c3eb0cae134c4f584e513aa04fc0a6885904f61a3422d889301d2039c4e1824d012a029449a8407030a2e321d9c8db11de109c2218445087a251c42c891f04f62682091c123024208d2010c3b30041275e4778c091255269e458864d11d11c9e007800b001a1c9a4c3c42715622b3a02ac5591355009e46e889910fe0154013867c92ff1a8c20849718a9614824a9c8bb11a22e6443644478646101a21fc447108a10fc425494b9456245241fc885107e08d2317c1730c5e2e4a2cbc8010b9900ce2cb8ab8805f00cc01784110fc924b66188b3e91a70534421420b84160bb241fc89f110a0acc45b425184a2254a267c57f099d12fe4158b3f00ca2e1c39384bf16d520ae2a681bc8f7722645ff88ec8f3720ec3b5885a87cf218c32c89aa84ff2d6c1f583e70b920d1c13f84e28eab0fe447446db91ba23a44638b6f11c91b1e48a88e1119a169447943b5909e20f45ed883a87670ed41d984dc83d7174c0b3c1eb02cd1a9e56f85d286d31b1c4aa42f9867a0da436d427f828a082a085c10b05f1090e13f82428b7322ec42088b3115e217c278887a8a5f15ac2fa44f1869213c225fc553097d13c627481851721))))) (q (q (q (ReplayFast.packedGroup 6 0xba415d834914f21c944b282670e4e180425a4143803230ec03f403981ca1dbc006800f0016006403f845d0e22012c00b80e7057600d606382d7103900ae5c3882b1259006600c802b0e22134c025800d001e002c01d8023006a0e2c01c89c1019900e600c8609103a0034007800b00561c443b6847d08c2121c072876f094a039c3bf8065146e01ea01ac00f001a002c01587110ac200640258a9d00ad00660158711001a002c007804b002e075401a82bb0b32039426981d500160034007804b00561c4401a82bb0ede12ac073803b00460064310852b0eee0e2c37684610892121c4f08b84806b155c01c401981ca1dbc0ea84ab0c421ddc50280e50ede0d34255800d0016003c073803500321dfc0328621032e1ddc376840f0a32256403d402b81ca1dbc006800b001e012c00b802b057614d40a181d50b321f120a1c00d0016003c025801700560aec072876f0c122074012872512ca099c090c6070e4d00ae006800b001e0d9c072802b03221bba015c00d0016003c0258017007620ac37d80650056054c0ea402b824200fc006800b001e012c00b803b10561bec29f83eb01ca1dbc0738035003200ac2558533063e0d1457d832913961de43bd87590e7a074c2e68b2b09c6080c0a14345895614fc1f587070e1a1c2c354873b0eae189c59581d30b0e173434284ac863f0d14383831e82430ba40ea80e50ede12ac09042e9801e0034005803b097d054e5c3815282430034007800b05d200ec415804b002e14cc310800d0016003c02580170df614fc1f580e50ede039c01a80190eee1de43bd86ed0eb21cf45cc81d30b0e2cac26e8121153a1a7c3e6873109190ba6006800b001e00ec16ec82b17390396006800b001e00ec072845b076e0e6416e882b0ab2135216ec399001a002c007876d05ba1bbc2b18b9c85bb0394229807f001a003c005876d018e207423e8449170a0aec1b7845b090e115c388804b002e039c12982dd019a0ba403a875287330edc1b78449170a0394229807f08b6121c22b8711001a003c005876d0096005c07383990576031c40e847d085a1c5412982dd019a1e8c25a442d801a003c0058399076e11240258017004628bc3d1875f0b0a2a1c59f43b781ca0034005800f0be617c41cc83b713561bba1dbc275019a092c1b780e508a601fc22d848708ae1c44006800f00161db4025801701ce0aec0638bab05b90dbe006800f0016012c00b80e508a601fc32587530cae0ce603a80cc848f0b4412342e9801a002c007847681cb003c216407b92fa1d72025c4f508922e143b7800d001e002c01d802308a21c441b7804b019a01fc073876d01ca1184243807b03aa182440e847d094a0ba451b40e5801a003c005876d0076008c228871106de01fc2b3804b019a11245c280e706720e3407283e1018e298c40e81d508fa19141db8bb089eb11443888567001a003c005803b00460dbc3bf806512ea115c063842314c61332262c4a5146d1146007800d00161db45ce800d001e002c3b683670096156c4d78451096b178c3af44518ab619942848335077a017442e404b9312012c2ad82158bfe1a52025c065001e00340058023042a1c543398449170a09d410289890ace156c388804b0ede28c426a404b857614ac0c281d501ce003c006800b0692146c3a586a3175e00dc02542158ad20852224c77f00ca25f21b7c45d0969083e30081538af61c9a073c20f084e0034007800b0076008c3bf80650eda11243b78429085610bc03f8711090e12d400b845101ce04fc0a98067114a12ec0668b85018e011438a820d103a075412684af0c860af41b78acb05d91146006800b001e083c3b684490ede10bc22844b58ace2d62228c27b090d11260078427085b002c00687ae841f0034005800f084e1ebc107800d0016003c3b7842d0ed91006107800d001e002c2004399801e002c006803886e7230c44888ab0fd226e44da432d988a2474241819c864f183c49d41ed988a07b210fc451141106661c583d10719056623e8a31161214c402a85bf0a82144c20485e5119e24ac426886b07d61904253803f15d21ce439b87350e161b0c3548afb06e611ac1938325078e0cb438286d9073103f613a8b4f136e066410f40f9840a03e413280fc825b09ec3468adb025a056220ac9d10fd614921f9c3bf178e126a1f6c41507e60fb4217886311ca2bdc47443ed909e0fb441d441590ca23dc57b88fa87e7291c3cd884f07db2bdc4294365912624044778859118a22b40aac42f0ed504561b2807112ee13ec280811502a90f3650d804f15fd0ec646d844b128624d443b825705ba11f4477425184a211242f543ab8a2e14641a383430062255407883b10d090c1e4498307094e0de6396877a86c321f441e88850896216c3eb82dd08fa21fa183c889112619042cc8bb285bb083429a83eb007e053427287390e761b44385875913d20dcc28a85c885af12bc52542d39292129c48742a190a222f20f6c1ed10ad0a4645b8885109626f444f41ed918607b444840d5916e21a406a884a84fb212445a886701ab095c06a40f981f20994102421f8f56023426a40f981f209e4102c99b021107b64a48ba9100e0dba0a5c31b16f503e623d80b5010a154c4c4814b03da03e408483050c06266c4bd86650c0a28ac125842708ae187414982ab10ba) (q (ReplayFast.packedGroup 6 0x15a165c93513ae30ba104c4090cf2103c324898c832715642b485ed0812181421388cd11aa2344465887d11b6117c257859900d6064c60e852d028605e40dbc0a512f901ae13c82a9063a08940db81b3061601ac4be419f8cae0fac01541578c52180432440d191de238446f8755041101be1328ba300de04dc0cf40538a8e068c368854d00a617cc22d884b007e034445b82570d5a27a40b58a9907bd034622d884b0a9a068c50286df0da216fc088888507be094c55781ad02d6034444f82330582181c48f411188b617cc23f854d018e17b405e8a99059e2e8c00581750a0e1064190811302ae0b440884157969e27cc18741138226055a088c2cb14ba0b341d2839b13fe184c002811080a715341b381a30092151c50282d9123e2bc40298275142a0ba4442830105ea05e4122824106062974112822702de141c606835b07aa107217ac54d04ea02f448a891f15e22abc28e833d153205bc28382cf00160c841d4841d074a1332174c9150a8e1d1a029c2d9123e2bc42a689150a8e281436885bf116e08340298a011109014e45b83670346012409689e504ca212c0d2816b00a6089216cc54d06ce068c02485470da216fc11d88b705b2221409689e504ca212c01f825713d205e4315824085b3068c50286df045e252c30787d8837b0bd45194139858a10ec16c84270842107409c81bd05f90b7621f8bfa837b153c1ec81bc85b310ec1ac82c589922154475844511ad0aee4958913094e2412036c35d0a422e2c1be406b811a2d92034c6691329002e034806d00d6002a134c9690dba02ca123c5af0b5a002a109c075109a10bc47a420f914622ec44489bd109d080e331899683b7099413a8074805300a43bd873d095e1dd43618b290e9e1af42ca82c1051e076c234857683b7160439f41d58bfe180c30088f911e223f436986310cca199c47d89d511e62e5c46e877b08fa1cf44f5857b1192309447a41d3895e1f0431486430b22168449f87fb126106d632385ff1871065e58a83590aaa164416c8524802f29644b38016832309cc154830c81cf21f443f80c71106064444286751112224c2cc8535036a065c31a889101ce055444041b5888a10ac58b883c832f21fc063888303222214449888905ae22040738c208323224c1f5864108fa10f41834155895e206a0a9c66702a6156c34b850b0bee125c10e861c82a7180c44186671126222444681210b322c0c13a8b8310fa17e44408535084e12bc52041219126222444685990cce181443d810f02421ddc50281530c02222c43f89b302aa010443e8a8704ce039c3eb83ac82ab199c3db41538c0a224c444888d0b3204843bb8a050a56158443e85c5110221fc073c3670bfe114c073412184d229f2073c8930cce17e412585f50a5621f444485e5110e156c2b1888d10b61664302887904ea28c443d8269107a29ec3bb86d1140a1ab459c80e70c02222a073c795101215c43c18297052a15fc52b40e5895e2d52066c54713b21c344f4898306e1026e33085f480ff114c275407b8f1623a203ac8f511721f7c45040678e56250a032c57b1072213202bc1db11bd012e4bb838a807709d4132824b0c0a08fc39486e5108221ec45980ad112a2b042ff83648073225c4648843118e055443e4035834a2bbc57d402b829a112c2724023860a116c0968125016e06d41bf8422803300fc04d401784aa2b1a005c00b0801003e24b861c801b19bc30e400b801a002c007804b002e006401181d50c6a1d4c3218338804700d401182bb003218c4006800b001e012c00b89ab005614dc38a40358a5600ae00c800d0016003c025801700560334326805680571dfc0338b8501ca1dbc01182bb003218c4006800b001e012c00b80e7047601d43af864b00fe2e3c22e84870eda1c44056812106921c5420881850dfa1c942e182c48047008c17481d480470034007800b007620ac00c804b002e18d43a9800f001a002c37d804b041e005a00cc00d0016003c025801700461d4c00c820f0df5006600c807f001a003c00580230ea6199c01581d5007203343bf8067170a0af4072876f0c0620743e087770dbe1244243845f04f617f44c880350e21008e01581d5007203343bf8067170a0af4006800b001e012c00b803b0c2a008c38a824d00f6054c20a806482a701ec3bf8067170a00e4066861500461c5401581d5057a03943b7800d0016003c02580170a5615342b082bb17361c4203dc615001a002c007804b17b9008e01c804b001e0034005802304f228bc2b18bdc80cb084c15d402b803201fc03d845d0e22117c243800d001e002c3b680e50ede1984025801700761dfc0328067170a048438a84f100560aea090c0e50ede1dfc0338b85015a0034005800f0096005c073802313560154543852b05761bec1a4832b14f21f3c39289650b82171203dc01900fe1984007800d001601ec53786ee80f70034005800f0efe019403d80e50ede006403f8661024202b4369848682430ba415d818500720334126800d0016003c02580170a6e08dc37089650cfe048201cc03900322e0403f41438f9a12bc5664035857603943b7800d0016003c025801701ce00d201cc00d001e002c01d876d0286075416e80388287050c2f980e50ede0034007800b003201fc3b6845d0e22117c243804b002e1dfc0328247170a) (ReplayFast.packedGroup 6 0x166411888dd170622c4356896b149907de300850f0d29077e00a80d103e623a446386010d2a29144318547108a00fc476831b03be0894132827510fe22c437a838311ca153420a41df8c1a237c5f2832303e623a430088ed0c6a231c4318547108a00fc34a850703be10544e8840b17e6164421384530cea2374458865d04ae03343bc41df8c1a237c46386010d2a23b447281df0b3207dc10e878d11b907ce3008695031a02d42ad867117e6181c4bc860f04710346300869511da016c47081f302ea05cc02f886301a2021406382a711be211430786071776226447788b1060f129c31b4303870621fc129887f108a237420b89f90869034602d86010d2a07cc47686170606183c0ba805f02de14241538bfd11d205cc431889901a20cd4005809f044e099413a887f11622ffc54788e506b21052068c845064623a4470860d065e231c3aa85310a8e034457d43038c0223b402d869503e605d402f817310c6178429585610a9a031c3aa88c7102a23a42c587a502021634026870311c20a9c4228531007e0c54068c70d0e76181c06842a784f60a9a0f9c8e10c021a54476860f0c2e142c2878091044a092c132827504f6181c0f942198ac605fc555850d070e01020f7c31103de0862157c8e10aae2c244c38b0117e6265446e884510fe22c4252876a850323bc4588899057212ec422883910c609e409b8a850cf909be5cc8771149907e62ac828083c7231c29e86310cca19a4333806b11d21d54458820d0b321d6a02dc60100b501862b083d280b71a5402d83331579016e34a81a110c623b40fc80c711be23943f088c70a7a016c285855b11d209bc47084830eaa2ff430388ef0b32129c31085a709c21ddc3ba87790ef6281436187590e7a14642368b990b922ba40f18103023e0182137c69503f2068402d850b0ab623a446381c911ca218c29e88ed018e237c2cc8635046223745c188b103d6188c3bb8a050a3205e41c18265024a2a620f5c2b1057a0fdc610405b8d2a07e447281eb0ab623a402d85990393181c47740b18d460094470405b8d2a07ac2ad88e90a0e05bc0b581f911ca068443188c70a7a23b406388df0c0e183c47788990c6a08c446e81c900e62e0c45882b9101a0cf4190805a80e712641e083fd00e60f4405841c983f2239406388df118e1a540d088630a7a181c47781eb0ab623a4476863504622374307816f02d60e441d081c900b6238424184a708d61aac310405b91da18d444c805d00b62e0c22982af1162300c11382990572083413742318b8a281c32e41eb8d2a07e447685090f620ee40efc8e50342218c463853d018e237c303860f11de22640f5821d11ba0c144228231084e114c47081df094e18dc31088b10ef62eec39e80d0846317ec2fa840b049609d431887f110fe0e0c587421d869212bc10e8a3e83d7181c477860f0b2216642bc81eb11d1087621386d7087107e630086950a9a0684284850b10c60c8c199833102d605bc005821d010a23a446385470a9a23b4303860d0c1e23bc46f88990c6a07e44588299041a0ae413789c30bee08c433d426f849609ec17388450de6069636881a48463114c22f88dd108a1f044b581a483f3021447488c70a8e153413a89951386089c33a8427013a0fe4068884503f21ce210ec6010d2a0684431808511d215342848333118e151c191850b11da0ebc3d288150fc208744e185f7084e18c4303860d0c1e23bc46f889917aa19d447083f901a2129c39c87370e6a1c2c36186a906da2ca4310862507962cc20b3c5cf0ba20fc411881670af1008e1378adb024a271401142f58cce2f6216cc66905b2247c4ca82e984ea0aa45c082250a0e05d424b848085b3180c48884a509a61024334860105b2236c1a8887705d224d401283490a7a1c9433c8965163a13a444942e98a9a0f744c842d98cd215844ca42cf92ce2802165c17913d10a1643b8605115a21640b8860304232314106814d088216fc2698aa31222275426f87370e821b0c348846d0f120a1441c41998c0a134c16541718b7e134c10888db02e2155c25d845706b2011c0cc852084230844182854d06ad084621e83eb118a21640cf87390da21c2c10888c5006a2a0443b4035841a151c01a4207918a015443b820714622c24298885911b6067c1f585470e721b4438586ad15f605ac51a89d6840f1814269820711b6155c5808bf3059706cc1b2420780aa07f643b81bf904a151c462820d120216fc2698aa307d6129423e85ef0e6e1cec36187590b9a2fb423585730c0224f20dec44308fa24420b8c56b04f217dc477866704f22a140b881b38c0627520b8c279150a19a4302856b07de0d943178210826f081425d856b138e294c0ca8bad026e05c416d879f03fa06fc2934193964e24ac4928ad3119d01ae333865911c2129c47740578ab215a42b1806b0c02117c2138057124a233c490884d1246221c1a48267015a1d0a02bc0c708be17fc2f2840911de015c5fa406b8ab2031c22f84d30ac617b413c8427045e17fc0de8bad036601ac0c988ce837b156420485630bfe031c2b4852b084e276c1588601040e192402b86290eee1bb45028999166901ae204806b0ab2031c2b485630a56181413c8b7d169e25f40b882b1014a04dc24b82db01861804039808d09a2089c0de8b7107c208241658057895e))) (q (ReplayFast.packedGroup 6 0x1ac2a6805b11ce09d43d18a9480d707dc475402591d6031c47288df046201ac05888e1004a01ec477823b08ae118411c82030ac2085203dc0b111c22394118886300fa23a429b80c711be016c4738641094e1a2c1c1826b00f6286c10e407b80b6239403e807b11ce08c443188e9016223843208537018e237c253868b070605e446e821d0b7a25f40528142804b23ac035807d00b6009447481f311cd009647588e5046201f4474805b00d602c413a88630a6e239c2fb85f90ada009433f86db02220e0a012c8eb00fa08c447280c711be23a402d806b016223841fc82750bee15b428285f9084e231c431853711ce1e943a5868f0d4615fc012857d11ba2bcc422803f062a1b9c2f340b18cea09d4058845d0bf102c605888ef018e237c5c188dd095e01f447488e500b6239c46386ff0e462112058c67511ca08c4431807d11d214dc02d88e7171e21142ff869504ea2e045c1839f084e02cc46e88c70e9613c41a486a31842104416884b680d723ac03e88e90462218c472805b11ce22c4035887f0e5e1d3437280b114d20a62035c8eb00fa23a402d88e7152a23ac2ff806a81a319342ff88ec80d701f447488b111ca016c03d88e711de190c03587770afa29340b388ec80d701f447488b111de190c118886311ca14dc02d807b018e237c47387a50fc2281453b806b13ca109c05988e1094e274c3bc877b0efa16043ac873d0d2203445cc884516ae231a068c4a70c86053450f8149057e20e2059c45d08a61b6a035c23110c601f447488b1041a23bc32188e50a6e016c4738a0501a2139c19e80b300d5034603e80d080d701f410e88e50462218c474853700b601ec06388df11ce078c035878f0ac2274c4ee8779071a1d643f940b391ca08c4431807d11d214dc02d88e7140a29dc37688b111de190c106807b018e237c3d287e1084e077c470867b094e078c4e9846108ae1de43bd8581108a23743ac873d029202ac2cb407d8462031c46f88e500b6239c03e86310cca197c33986710d2a23bc57688b111c2120c2ad84a715161ddc3bd86df0e7a02c42058265084e307c26f8ba3029a02944228143060a2372058c86310fe0e0c17b407d80fa08c443188e500b6239c2fc85f5049614ac2ad86950bfe0994302827511de21fc1c1889914b2259c059407d8462031c46f88e500b6239c058845b08a6238403e82830bfe23bc25381ad12ca1de45458129168a2c7413580bd1532059426a41ad8162114c47080c711be01f414185ff11de129c118886304d2231c22d8845007e239429e842700b6239c4e4817902521ddc35b81ad1162095c0a681b701b106b6141826b017a0c7415480f28253016c57688ef0c520ac45a7407d8162114c470845b108a08c443188e504d2231c29e8427018e016c473887f04a601f452c84e911de17fc476869509062eec458864f029a04a437b82290c162262094c6bb0e7a137c27284a305f101f611888630162116c422887f04a623941c18269118e00fc22988e10a7a109c2df87e10e961d3434781ab0dca0f8c0d781ad12c208dc0f281d1025201f415989ef0533226430588ee816309a4463823110c6031c46f88e511ba0d2414c887f09e213a4422874b08be02c214cc05b11ce031c46f842711ba08c443188e504d2231c29e834901ca23bc2ff82838d2a156c5f942698462031c46f88e508ba118422b856711c22fcc11cc8450606218a118c1a10d2a08c42b48665135508c60d0821d91d207de02d8a8883e719a454a41df884e18c422e866108a6231c47782d711b9072602d8a9682cf181444c41318bfe23ba068c58300b7180434a81a10262231c02d860101a20a7c44c82a50d2a218c0b3854d010a07246108bf30a1605ac30388e9116223b4477867b0472262c42241c98c02016c06882a511da1a540b38085134e23a443188b1053e226412685bb0de61bc436f86a914ce05e452a85910b6229344774167818e237c47288630262231c300805b01a20a94458829f11320a4c34a88ed0f4a20543f081670c0e23bc0e488e90ab625e418288e1060e21120e4c2b90c7214f44068599068629343bb8775140a1af459c828d0b1a162c4af41678262231c43188e50a7a181c46e80c711be239409888c70c02016c06882a511620a7c44c869511da23bc31c82b9046210c43cb859111c229242ad867102ce2b22098c05b0c021a5406882a5053e22640d088630ac222c414988ed184a211409888e10392286c2fb88dd1616077c042865f018e23bc4ea863683bf211445888e1029a23b432784750cf61bdc304873d11be120c36741c98c0203444f386948263180402d80d1054a22c434a829f113206844318c25108a095c2b088ed08ba026c20585f511de043c43f86310ce223a410685bb026207ca068c6010d2a03440ef81c908ba12a443180d10c021a540ef81c90ac2117404d81f70c1e2262098c87f070604c20fbc0d103be072422e86010d2a15844d488b111da0a64205828310fe2a3447786390bea19c44748a8f041a16ec0f9c8e504d21bc40bc86a914aa164453e41df8c021a5402d827b054e162411241c98c1e22640e480d103e623a446386010d2a2914431884500b608740b581f703be0cd210ec8ed0c6a1a5410e854d047230ec45842398c6a151c12b820d05320ae44ef86ac843b151c06388e511be) (q (ReplayFast.packedGroup 6 0xcf43688759084e17340d883e1007a0e22094c66f04be003e1128175001d042601286770036239407c88ef004e14ac2f482fd10fe027c30088e70c0a226400b89ad10c503e63008aec813f21fc45882bd004a18fc2f482fd129e009c295801b11ca2c3c31183830eee05cc2b28765044a17ac13b84c880f7028404f4027804e01ec01286770036239445885e905fa26bc43186970bfe01f406ec8ef0c7e096429d85e90c0218144738aed11320ae4526801703721ddc43f833d0eca17ac16e894d08b2046a03ec66b092e296c42e407b804a006c47285e905fa26bc431853b0cee1a5c01388b10f4a2054474865301a623bc2cc86010c0a239c44c807d0572293446381b90eee1de43be83d30eca1d6434881010afe1604261807b0899034e01285ff0ced034610681a8813f098c113404d81da01343a8858e804f006c47280250bd20bf4013867680d716042ce4027804223842ff86010c06181434b89af0a12142c47788e711be2264431816f0c7a129c29d80170d1621fc0bc825f063a091404a80a5181a0cc4197822d118e113c4224021855219bc30e8697092d006e01080250cee009c474801b11c219443b086a90bfe180430188ef11ce237c25389d28043009c47480250036238432886770bfe1804301802111de239c46f8707094e2a82010c0250bd20bf4068850f02de009c474801b11c2194454088630a8a027c33b806b11622aec08d85eb04aa21fc18e809d00160c4c1fc88c70bba1e9440a85ff0c02180c30288ef11ce0bfc46f88990b02129c4e987750ef21dec36187590e7a2ca42e68021034e0dd2068c02711d200942f482fd1502218c2a2867700d622c4154801b11c219442ff86010c0623bc47388df094e274c3bb8765013e09cc38c8225014202740ba816f00be0cc4005409f8bd204e44df884480d7009433b8131004e23a4012801b11c2194433b86050c06226446f82b9131e1ddc3bc877d0eca1d64348809f00f601ac431407b8ca2151412c820d098617ac26c82ec8037009c47480250bd20bf433b801b0aa2218c03d829305460aa444c88b10ca617fc47782b914da1bc43548a4d013f180417f407b804a17a417e801b0aa2218c2a788c70a56009c47486770f4a20542ff86010c0a23bc47382ff113201f4458866f00f6187203ec63b0bba096410682b9149a1ddc3bc877d0da21d943ac86910bd615fc2c084c3020e1a741b586c9036206bc0af801e80f7009c47480250cee17fc477863b0c06237c30088e70bd20bf400d854f0a5611ec24a849702ea143c112822b0f5a092c5d0831b093a037421088dd086e12bc3b185ea803700942f482fd003604a2035c0250bd22a0417e405b813e002a00dc0250cee17a417e8697092e006c458800d8552003200dc02711d20834012865304b215142f482fd0cee1e9440a850b0bfe18140b588ef11320ae430088e705fe2e5c3bb87790efa1b443b287590d2206c42f5857f0b02173408382ed0d0a0dac069801a804f00942f482fd0cee152c0c68697004e19ac24b861d055200143d8885c804f009c458805b004a19dc2f482fd031a218c4708655118e096408d8a3b0ec21aa42ff860511de22644c7816480b7009402d88e1004e22c432a85e905fa152c33b850b02de142434b8603065e0f4c3b988df001617fc477807b00d61bb43bb898f02cd01ee04f82270ff61494123823d027501ae19e835900f5016e01288e1004e22c432a85e905fa152c33b850b02de063443185090d2e21fc05d814b067a016c42e8a9b0cb6164447782bd0c461ddc376876500d6231c3018359134101ee21988dc80d719542a4825080b70ddc56e402791c200942f482fd0a9619dc285816f031a218c28486970cda180c15486050bfe187447783bf093618f41168119108a0c7412e887f0176052c5e2833d066a065c3ff88dc804b23ac012802711d204244758025004e23a42ff80f8804f01ac458807b11de0344475802500fa01ec477805b0cc226ac4318045108a026c22e88c7007e151c2fb824b17e6114c213806b1162050c44c80270cfa0cf4370852513b20b2a02dc8eb00b6239c09988990c0a2a52099c07d00f623bc30488df00d60094475805b11ce06b409988c7028a0aba099c8b111c2211430481330dee1cf40e5819e8267211445881b713ee2fcc2ea8659026506de4588229181623b441c83e6835b01f403d88ef11d6016c47382d5028b196454a407d804a23ac02d807c816709945be407b804a23ac02d807b00fb1534544407b91d602cc012807d00fe238403d877b0e7a01ac458814503f221140d688c708ae1e120d6c14d0c86112c1f584e3094e059630188de828b23ac059802500fa01fc470807b0efa1a443bc875900d622c4321805b11ce1654431814510fe0af41268b0f02f225d446381498a8e2e620a2ca7f10c601fc47088b1108a20e415c816682871814059407d91ba02cc03d877d0d221dec39e87790eb21ddc36f806b1162190c475805b11ce165430f80250f4a20543f0860500fa199c47084ab0502231c56783f90b3e2cac2718145099e14fc2a388e302532a0443140b3839223aa058c27b08be270a03ec2d517e62114248887e80f701ac458864311d6016c4738595004a29344e9862311320af4308887f11be12bc25388dd11c2114c30286950a9a102a035c8eb004a) (ReplayFast.packedGroup 6 0x21d447f8185015a1f6c21a404d802e178c01380250bbe251404280c7184a0cb2013c0170bc6247401285df128a0214063890f0ab62c742058bf300a2230c21384570c62197c42b88ff17522fb40a689e30e721cd437686a900c61f32012c0170bc6177c4a280851266031c2ad88d9004a18c433886730cbe24742418bed087a0b4c01381a104ca307c20588c3126621d429e850b02d62e8c052804d11fe116c42b814d007e095c03b8c34809b0d242188b5f056205e4120402797da005c2f188c30bbe2514610819d057a0c1421888fe804b005c2f188d90bbe25140428933018e156c1418c2105aa215c0208a8710ea00fc29e84f104a623fc4bc8bbb065a0094370860b144100960c289d912ca06bc5538a008033005c2ef85ff0c02180c302818d009a21cc4a38939121a22a4013852b0a96157449888d70b42055447e807b00320aa430e80250e3a01f42328099145a00440444099863a1c64447824b0941022e4b38960811328b4009808d0fde300a03ec52b04e60894113817502de141c04e822d00160eec190833d0a2e25943bc862905620b0456d888e804b0aa424a849702ea14a4287822504e62e8200cc0170bbe180449c85ff128e24c42d08603121a235c0aa88fd0c0a22a446082b9004a134c03e89850c52128c00c845515ca1074447833d1825006625984b109460ae400b85df0b42235c0aa88fd0ff21f0c4188855058a095c01f801914ee273459c808b067a053c35a8089084900663a5874d0d1e026400c81c5030608040f440998e9a06ac3a586bb007e095c19e8343084a029406b80d9012e0b9401881ae811712cc25185a114ee273459c833d029e10940788097014a022a03ec2b9002e177c49885a111ae055447e87f90f8620c43bb87750d6e1b7c50286bd0d8620444e489cd02f20cf41a18347024a21541628257007e01f425184b3084a00c4044c0a5130101f612b803f013229dc03e8031075603c414a81c3051101f60a080ef01b6100c2364025802e177c4608601127217fc4a385a10c0624340aa88fd0c0a22a438e81b5123620cc012407b802e177c0268601127217fc4a385a10c0624340aa88fd0c0a22a40c688730c6219ac336871d123620cc4608025965a1a2c21e80250ef605e4092873d14222152013c0170bbe181402688a90c06243430089390bfe251c0c688730ff21f0c418850b02d6009c318866b0cda1c7448d883311822cb415c87750d7a1b0c235846d0f722ca41c98397072a03bc1458295007b257c3408ae702c5009e285816f0a121a5c00b85df0c0a01344548601127217fc4a3818d10e6009c15480210c3a1c7448d83bf045a017c42a8119063a089c447824b058200f449885a117d2258201ec88f0176052c19e87ad0ffe0d6447e4027802e177c30288a90c0224e42ff894710e6180c460807d004e217415c871d036a246c419893107c20ef401e8625000a017c447877b00f61cf409c84dc809b06345dd86650ab617d434b807d105207c410b4027802e177c46089471872009a01ec24d002e177c48d87f90f8620c44868833094e2ec43bb87750dbe1b0c41b89ef046a11ac2368181024e02241cb83950d05009e00b85df1272246c3fc87c3106217942f1890d1066129c54587750d7a1b0c235846d0726181445482b90f720a2c14a804c804b251c460888f030a09344f786df0eee2ec400dc6031219005e01285e905fa19dc013852b0c66237c01e88e101a623bc253863d002e0a8c154889911622cb43bb8765003623a42af855d10c6046c5da401b803600942f480270c66237c33b80170546226406988ef055222c415c8293007a2384253863d165a1dd435e828d01e203bc145877d0d221ddc502852b11ca0bf43d288150fc2166453685170a32218c0f381610aca053c463401780362394013852b01a623bc00b88e90b3200f447080250c7a17a431988df094e18843bb8a050a32145c3ba874f0d861af417e86770bb61e9440a87e10c02181447388990afe2ca42c080f902120b7c06e809f186e218a084c68505861a84375829b051a03bc07b40f9872a0d2c2bb847102c2257a07bc6810d422adc35286eb038a0a6c145406b8afe145c236846b01de03c41e3839700d5005e01e88e1004a034c477863d003617a4013863311be129c29588e505fa19dc2af855d10c6231c300860501ba239c44c88b1002e14e4345866d10fe23740bc861d04be0c7409280bd145900f601286770bfe006c01285e9004e18cc46f852b11ca0bf433b87a5102a1f8447780f9007a0a4c15182a9113222c415c863f0c461ddc3ba877d140a1af434885190a2e0a3414580f101de079c0b0814f118e15942ae886314da23a201ec109004a009c33b85e905fa04a4458803d044a098c422822b11de18fc00d88e501f214ac09886050c3a03dc44c8013011a29342878afd0f5a1ddc1bd87650842096c46e4131804a009c33b85e905fa042409488b1007a089413188451726218c125801b11ca03e4477866b11d20834012863f003614ac47286770f4a20543f086050c02226447382b9149a06e43bb87790efa28143ac869114ee15fc2618581020e0bb41e28a50807b23bc012863f0cee006c47280f90a5617a417e816b02e605d42838863092e0964302861d0c02226433588e705722934474856f03721ddc3bc86cb041a)))) (q (q (ReplayFast.packedGroup 6 0x1de01d800f0032005c03b86690cb2247c0cc8c2511b62a040fe40778076153400786050c060b544ca85ff13aa0d92031c84b0522221437180ad12fd00ee00780190b7e005c01d80630c0217fc302891f05b2019c401819880c7031c31886690cb2247c49a81bd0332309446d403b834200ec2ff82d8807708bc063800f0c0a006400b803b0c621964456891f10ee244449a81bd08fa12f410888588077003c06380190b7e18045f9852b0ac217fc4ea8678801f181400c85bf0cce17fc30081a1001e21dc480893d05b209c44628859041a095c01d89350e5614dc1328b191532236c0b58267007e25b40d8403b918a095c00b842f003215342428bf311b6224c087803f015a258c37086e3019a1aec00ec40501ad003e0d086670c02181400c801d10ca226c47c8595001e15342428991016226542fb88c9084e211c459824b007e008c3bc8ae10199003e00c86670c02007447c85950c0a226c0d088650b7e23dc29b803b110211cc1608965075a1de45cb824b03b20aa4007403b803a0684432801911ee14dc333860111f21654302889b09a6279417a8bf304ca2a6438f884705d205ac4598023007325ac356401d8342199c30085ff0c0a00642df801d0a5615342b08039095e0ba401d85f9084e117c23f8063174602941048c15183a2efc1a480e480c7199c01d85f908be00741748039095e15842a681a10c0217fc30280190b7e054c20985b9009b1f5c1f6403b803a0ba401c84af0ac215340d086010bfe181400c85bf0496099413d815308260fb42dc40398c0200642df801d0a9a19242b086030c0a005c44e88cb1212241c215834904ce1d2c4b286a30ef2104401188b505521c8c09480fa8047190c526401d8cce18042ff86030c0a00644d98bf309d626542fb845d021e092c213801d095e22d444e890901f6220c3218b97141a26d200ec1a10c0a006401d8643007218943bb86df0dda0064525820f081a0cf44e8852503f62b4200cc0170bca178c2ef8019127e24944a08605114e007448c86030cce17fc48586011286008c47d84af009a26cc5f98853111a10bc3b58069117d013647d852b0a9a15841708b62804717fc4a186670c02181403f8b8308a614ac2a6856313ca24bc552864910e20b3c446401d802e178c00c8941003a180c48584a700ed00762698019002e178c4a085df127e181445385e5124a00744298441009a14ac2a685610ac624bc0638871121611f403180230cd217fc300894316c624dc2fc8111111a0614160825314b2259c2634023803a005c2f28019124a177c49f85e31282214c220804d0a9a031c485847d0c0a229c01180778bfe250a031c56111aa158c438803f0a9a24bc2958605114e1fd441687bf049609d41328601117e22346078a6b126e05340c286e10dc61b7c4ec873d0dd206bc17184de809b005c00c85e31282177c49f8605003a214c22088a7009a1e8c2fb865900ee250a026c0170032177c49f801d009a235442985e31282092c13a827910e200fc2ff88bf029a110426985e31282181445389431546008c59684030eee1adc06d404d802e006400e88530882178c4a085df127e18144538063128601340388077804611f4301890a80e309d4481404d8032005c2ef893f0bc6250400e88530882018c4a18605114e179449280c7121611f402680230dda19a43bb8bf302ae0b0444640638c0a229c32c85f517e6265422b888d117e1dac47d404d90a6134c30288a71286008c13a866914362fcc34c4023964a22fc5d38b2c803b134c00c80170bc625042ef893f0c0a229c2f28925003a18c43348659117e250c59687770dbe1bb4011830511f610a4207840d014a309419e830511f6307c32c86690c0a2cdc4e8852503f618041be807105b6276c012ca810829008e2a685610ac624bc46a8aa50b4a008c47d401d802e00642ef893f04f6134c2f189410c0a229c41687bf0bca24943018601146217f44858937159e23ec46a847d0ece0b54438852b0a9a24bc59b85a514821c8439285a30d862594236846b0a3603bc07883970061006600b85e50bbe006449386950c0619940128913003a159c505815b155a01342eb884c809b10a42f285df124e19945f988870c0a22843018905019210d410981db0dda1e9c30082050eee24ac5a889fa803b005c2f286950bbe249c30180251456244c3028665119e10f40268a65003a17fc22d892b057621340318275055218741138225023228b424d801100ba05da031c8b917ae1914349401d802e17942ef89270d2a1994532886b009a009448988cf087a180c51586051142241441187ed0f6a056c2318aad019209ec16a82050a5624845398a4106921c84392899f0d862594236846b1652146c07780f10792060c35280310d620c5c00e8406809b005c2f2802512261a542ef89270cca27943328a191242221c30288a10c0624145328a151172208436f87771762009e2ff892a804b005c2f286950bbe249c30288a10c06241433284d3016a24842ff860114ca24ac5a887dd119e03d40aa88f50f3a2794380896517061b844104019802e178c2ef8019128a02142ad8025004e19c4405839f07ea11744d98275009e0452013c0170bc6177c4a2855b1312009c61080170bc6247401285df128a0214063890f1266230c026865f0ed2290c50588570fae) (q (ReplayFast.packedGroup 6 0x181400c85bf001e092c13a82650c02014c01585ff1545016e4a589670fb100ae00b8561143a153406385630a56006402d806f00c61f54402879110be216c434883b10de219c430859308fa0fac01587390dbe281411a84e70312062c05480a7029d01be2ff810e80c714ac00c8063009a21ea031c20d00c606144b086e10dbe2594379867f05420bb2031c3611105016e2b1854d122a228c4278ad51176241c4368bdf029a20e423e84ee80a715342b1800f04ca18042f98275049600042b0852b0c0a00642df85ff0242043c0f08649009a190c19d87770da21b7c5028117046a0f3c0528917083e10841da84c1067a27c428b886d12a21ab2026c019002e179445e8aeb10be022c37c400f80022dfc0074029803216fc30f8aa3021e0132007c00f0051013600c85bf002e192419d87770ef21dec36f8a050eb21cf44a5811712a627ac0268a01150500a62b185610a9a14ac0008605003217fc3008025055219a438c822502d61874014847b011a014c42c893511b621dc449803f04a60e8c50081850d11014e00c85bf00a619044258885113e21a440b87d904a6123a029c0190b7e1924029884b110a227c43488170f0d014e06380190b7e005c07380530f0201443bb88d1140a30b2029c4a3094e109444e890712120cf416081b880a316fc2498780809b006400b886d10ce21842538ad2804b18042ff854d018e158c2b0852b0c0a00642df80171546043c012833b0c921ddc3bc877b0dbe28143ac873d1296045c1e78953122e17241da86f9041a067c23e8866801f00042a680c70ac615842958605003216fc05e8ba31532002c05285070bfe180400789e502221064551832107220094324804d116e227c46688690046014c3bb404d803216fc3248017005e00ee44e88b5119609bc433402f88fa129c60c86ab08d5009655185630ac215340124029844603ca007c6010bfe153406385630ac214ac0008605003216fc31886690bda186c1138095001e009642c8911123e0ec4462400f802e287400c85bf0c92003c251841d067a009435c86b312ca1aa428b8c150675009606a84a704f9003e00c85bf0c92005c50e8c190eee1de43bd86b70eb21cf406a827d12a611f456984df11a622ba000c00f00020994012847f005e15342b0856300de2e8c23180c313ca0234014402f80020994012847f001e102c231850b02ea018415682270a120184197805a804b00040128c1f005e028404e800b0d2e1424198805e805f09945f980298c36089a012c00100a200ec30f800f003216fc0128aa30b7a099430280170a5615342b180c713aa00a44fe8ba3014a180460c86490eee1de43bd870b0dda28143ac873d00f21b1c017840f158a254c3d488c904fe145a014c605001e00ec00082650b7a0094028854d0ac6031c014861f13aa14ac00c85bf1546180430d8c190c9227943bb877901be1bb4502875912fa1b1c0bc851912a500a630f89d5003216fc5518225044e05bc5d180a501be00642df80170bbe180460c87770dda281420789b1158a0ae40ea402584ca0aa43348997063a264c1a882250a9a15840b7839d08c5000600c85bf000209ec01282a90cd201a42b189a5044e038c070817503de0642012c0290002309401d861f001e00642df8aa3116622dc4578017085212ac30f8605021e289c3bb86ed081a0cf400c85e5149622ec5758c1f004900a601d861f0c0a043c00780190b7e2a8c00b8029018e13fc4ea87770ef61b7c376873d009a15842b18acf18221b1c4d8811713d611f44338a69120d0136007803b0c3e00642df8aa30c0a043c27f87790eb21ddc50286ed0dbe031c4ea8001009a309430086c70c92068400c85bf0912045c4a98a4108e5013613d84270bf500a6000803b0c3e003c30280190a9a12ec60f8acf0c022a0420a833d0366187c2df8aa30fd21ddc3bc86ed0eb2103447988c911f221942ca8148800300ec30f800f0c0a00642df80170bbe2c2c03b80291546043c03184ab144e1ddc3bd877d0dda1cf4348802f162608fc20683e916b6207c000833d009a15344e885250d2e05e40fd821b010a283c41e80ab029a29c410540858a9a092c3eb89c302e6293c0e0838708c5013601d8077003218140078b0b0052018c255861f0b7e2a8c0878a270eee1bb4265823f018e04f441e804d04f205cc10c40638c3e043c2df8aa3116e0a4444f80630dbe0cf43bb84ff004601f62c889d0805301dc0078b0b0076187c30280190b7e180c30089d500520bec4258885113e0b044c689e08053187c4ea82df161600642df80170bc6177c32087810eee1dd43bd86ed0d7a1b0c39e802f1626132c1f4881f00021f4423e8b290bde0f94014888b0b020422014c64113c22b643dc802880ef00ec30f800f0c0a006400b85e30fca20643d488f311362204320807705be180c3008b4113aa23e423e89d300f71dd435e86c3165211ac2c0857f072a042203bc605113600ec1608019001e23cc32088471616187c2df8017116601dc06384ff13aa23c43bd847d0e7a031203bc60511360b042a680770c0223e203bc24f029a19042ca8b97161e1df40bc869110720bb443281ff04f206ea01dc03b0bfe240201dc00f0032005c01d854d00ee09941368bf30f46196448f807b07660a1203dc54d04da2fcc32c887704ca1e8c11781bf0979) (ReplayFast.packedGroup 6 0x114c33d400f802e00042f188d900120c1442b8445003216fc13a8b830f4e24745978bed001e24cc018848305a62ba439c87350e161aa4310859113a228d419e817314c2151c43a40318002005c2f188d91706002413a87a7001e24cc00c8a8110ea151c00482750f4e184400080170bc623645c1800f1266006448e83eb17da16fc597830510ae111460f81a3004a142c30681751276165401886230562276c3e48241017e01b400589f302260cc418440318b7e1ddc3858afb0646021a012c1a3060a16fc20a8bf1067a1f8c383860d0d522e5c49d400f8a26031c01240098002005c2f188d9003216fc295854d0ac624cc43a800910ae003c00a803104ea2e0c3318a5f123a04441f58c21030a00e43978a928073094c01f84450e961d3435d868f03561b9457d81af046610140ff82b11566036a018c0170bc600042b188750a9a24cc29588c300521b344b980010a56005c2f1854d1266158c43a88c300521b5435d86cd12ba215c12b8015007e111441a87c7003216fc01c8265017a11fc0058ba30626029430380d701b224ec1788097028219fc1a380308073005c2f1800110ea00646108a210e5e0c9a014c0170bc6215c12b803f00321ab44f4816b02f206140598c20802b005c2f1885710ea031c49980190b7e2fb426b80251706230c3e980150a3228040bc8c21169e099454c82b102d600e43114015802e178c49980c7004a2e0c00a402597da00642df80170bc624742418b2f007500564b287790e9a06ac00b85e3126600642df84d717da21d446187d30d5a188c0b581ea801f005c00085e311b2002442b84450ac621d42a689330a5600642df88ff09e20d24610826508fe2e8c05284110e4a25945d285c50c0e135a004c0170bc600042a680c7121e158c43a89330a56236400c85bf001e23fc215834900121c9437689650e72171428d84e909ae05e46108045169e247424182d116c2230a004c0170bc6031c4878a9f00122fb4022891c801f158c024854d018e000400b85e3126614ac46c8019146218c40078015004a30840148b83169a24742418bed00770b4c5694029852628c4318856310ea153449988c3151e183c455402588b628c413d868d016e0c0409684f3083d0056518827b002e178c4998019127600941808015025a19845f64025802e178c49980191276164c518863110ea16fc61080250e5e0a7450288c3019e1d5c02281491239003e5188631002e178c000856310ea153406389330a5600642df800f0c1e182c49d8bed002a3084067818517060cdc169891c802b28c431880b71855003e2b18049002e178c00088750a9a031c499852b001e0052012c0170bc624ec43a893300323084611872f17da1d345a686e51441005600c80170bc624ec2c9827b0c2608940228b4d02d604b446180d11841003e13d8a310c6215340638001002e178c49988d9003216fc007850f02ea05bc3038227054e2fb404e805f00160e8403983210cea0cf43a4400f8a0e0892000c60500020054014854d0ac6003c0638049146219a43338659025a18040124029802a000400c85bf060a0104034803b04ca00a40b98b930556016a014c04d018e00ec5f986590c6209940008069002a307c182801700fe287430286011746142405283230c36089c04a80290eee1c6c35b840701aa11f413e4029803216fc01482fb00c100a600c8017005211f4027887701d22312027c4a71685013601d8bf30cb218c42058265000201a400a8305002e01fc50e86050c02006413686030c36089c28480950646013402782b113b61064290859100c200a423e8bb302e1018645b891f0046227a027c0190b7e013c48f82fb0c45013e00c8017005211f44dd8170809b1ddc3bc871b080e013423e8028809b22dc42588cd10d2095c01f80cc807700040348015060a010430280190b7e01342fb86310cb2013c34b805b0c0600ea02dc17316e500ee300807f003216fc01d88b71096247c44f88cd10d2221417d820d0a8e256c285877702d60692027c001060a0054034804d0bee196402086050c0201fc0638a87004900560008605003216fc2b08c251436115c03f824b04ea013c1328279002a18c432c860300a6012c19e83550c02016c052841f099a04d409785610d2e018430d8619071e047202dc10f003216fc00b80670c920cec3bb877b0efa1b7c502873d0d22252c3f3883d1506222443d83fb0a2d012e025841c80a7115c2b08a2306b228941e8838a809b180c000800f183e005c03f8a1d0c0a180400a85f10cb218c413c824b0032009420a835d06be142c11085090d820c8c266841f014a00ec45b884b119a21a441f803f019a1b8201dc10f003216fc00b802908fa05c4253870900a2106c3be402b89be1ce439b8a050d862ca403540158002003c2fa8457183e1804301827900fe181400c85bf002a05ac11085ff1546009420a841906ba024c075802b116e212c48f889f119a21a444282fb0a8e1ab44b5895a805700642df8017005211f410384a70e121aac2364029913a244445a88cb1212219c2ca854704dd009600c85bf1546005c244805b03c21924014847d00750056285800f8002181400c85bf0a5615342b08563001e005423f824b04ea09942f986010bfe009408781e102420134321833b0eee1b7c11a80a5083e10842608362801f))) (q (q (ReplayFast.packedGroup 6 0x117422b891302b61904004812b014a30aa001c001002e179434a8605114200642df83670006056c215801d0c62009445c82750552005449586410c06244c48284af00d228543918057109a21ac00f856c804b007400086950032005c2f28643004d007600080170bca007400a892a803b000434a80170bca00a400b85e500021a54302801d17ae0064001815b0856167c23384af05ae1f0449087770eea1dec3be86ed0d861cf41a08025122628ac24f40258d22005c2f280010d2a18145eb88b911420064333805510d62f3c01282930f260b9c443825705ea2132012c0010d2a199c00b85e50c0a228441187ed0f6a00642df860112462c142bf85810c3a11ec23687b901de03b44af810d02f607a200ec0170002000c0ad842b0bca1a5430288a1003216fc13a82a90cd2180c48284af05ae24841eb8a1510d6007422f884d003f003c44380fd044a0b344ff84f90621007600b85e510d61a5416f801902b610ac2cf83670fda244c23180c900621804491400386ce000434a80190b7e005c2f280151256000c5c186691226190400e81590051000e00080170bca005449584090d2a181400c85bf11722f5c321802512261e74333807f13ca17e4518852b110e092c13c884d10d62f3c0018603120a12cc258801f0c020e9a00fc03f0c86208c3f687770efa1b4436f86910d5a06bc41b8147003e06041b44003802e17940008695004a244c3338a31109a10243ce85f904f221ac01f824b13ca221c03f852b0032005449588b90c8618145eb88a110461fb43da8b2d141e1ddc3ba877d030205f436886df0d221ab44da82c7028e007c05280a70d8a285c30086a5000624144918395064a0cfc18c40258032000400b85e5002a24ac45c86430d2a181445083eb087a0094014c603120900964c784a708fa0de200ec4d3018e0aec5158192802b000410a400f815a094c4f089f9158100264e781d68003002461280170bc600040d088750012158400c800f1436115c125827504ca17d44618c210c62005401d8bed057a0074052880f0dbe1ddc31185910b322894499401d857a006400b85e3003a1b7c3bb86250c46128c2cc821f1265007615e89ef12c205e44ba8932802b00242b0800f08ae17d431880011436099461080170bc609d4461824b0342011c42b8875003216fc48e8053009611040a68933018e0cf429b81850906146c3a2874b0e9a267c39e81ab0dca13944f4823707c2032c22383cc801f000400b85e310ae068443a80090ac200642df88ff085e003c4618015123a140c0a6801d17e619ec304890f13c6129439c87410dda1a4420787331071007600c85bf0a06005c2f1891d1186215c47f842f184207b4304890f0906131200ac0170bc60004461842f0012158400c85bf08ba102c04d8c2117da1f4c05682bd0922291c37186df095e1a8c3bb890f0822188c01b833d00f9003e00080170bc6215c004827508fe003c33a839e801f0004004856104ea1e9c00b85e311fe00642df891d165e2ea400080090ac209d43d38bed05be005c21785e3034221d43fe88350f8e00640078c21002a1ddc3ba877b0dda1af439e840d081e02ac24583e9067a02945d189db1452274452e88ab078616cc49d858101ed005600485610002006400b85e3144e188415885910b322d3c4ed893303360d4c05c8082801f005c21785e30ffa20d400c80ad13c2094c39486ed0dca1ddc56082c712c608dc31082c902f216443de8932801300545408015002e178c000800f11fe002460f88d9004a00a4308803310ae0074132840b0c1a118c27b84ed048619d404784788067000400b85e311b200640128631001e23fc21580290c122fb42cf801510ea1ff42df80c90162247433d8ba905be30a4018c3eb0a8e10ac0eb87770ef21dec37687590e7a103c01984e31656209a014c0250c62005400b80010bc6236400788ff0856002460f8019121e00a4058891d0906129424f87390e6a1bb4354840d0f660cf4052841513a2276c158862d105d00a600b85e30002243c012863111b2006443a8547002a003c47f842b0012307c42b801d0816142c231816b0cc219d45f688c30d5a1b3435484db105e1ccc3e6401d802e178c43a803f0032151c2158c21082a02b4129833d08221c94394870d0d5e00741b84025802e178c0008875002a236400788ff0856002460f801917e617dc16a899518421054125885711860cf40568a79007e1c9439480cd0d5e007200ac0170bc6000400788ff00122364499801517e6308416a8857008213c45438874802b005c2f180c7121e24cc21580190c620b5c5f68661123a120c252834e801f002400080170bc6236400c85bf060a010400788c3004a005443a827902e605fc0e0805b03ba2e4a00ac019002e178c4998535018e0c1442b81a30052005436a803b0e7a2474241819e804b003c00b80010bc62364004830510ae111460f80190b7e2a0443a8547006a18243088bed0fa600c4132802508a612e42858a170c1a05d4060824302da11e201ac0170bc6000400788c311b200241828857088a006401c803b123a120c1f5819f0e721b4438580348077114c04d4039802e178c000800f11860024182885704ae236400c85470b7e2fb43e9803104ca308419682bd08a6142c0b586ad0d9a1aa44ae8b97064e0dca018c5fb0bee) (ReplayFast.packedGroup 6 0x4c4398261001e144402d83330081003e00080170bbe0bf4571800d0032000c00385bf0c0620cc00882a305560014005891b021623041498855002621cc130860112722df40ca8081175a22a42958565001e235c23284a3083e00b2005c26305e60274287850b06660cc4005818f0c0205a412081f50399004e10687890dee1cf40cf88d70666143a008c0170bbe00040068003003216fc571860310662304085800712361fe43e18b930456089443980950496098c106885505ba053430288a9002620e417782b5056e0a5414b880100222672009c0170bbe00045718003001a001c115822504c60b7404a860310661bcc38d840700230c8c00082fd000e143a007c0190b26000400b85df1182000c48d8855029a0b742df8ae30c0620cc486810b0ff21f0c418802a801b00642df800105fa2b8c0018603000e003428783f30b3500360008ae3002e177c00282a305fa000c00c85bf0c0620cc0858007123617fc300871d0a1e251c028833311ad001e0008ae30bfe000400b85df15c600644a380070b2a02ba003c001002e177c57180af0032000400b85df0006246c4a38641000e22a417e817310e605ac3fc87c310622b8c301871d121a20cc31087750d862ca423587b908da16042bf8397072a007a004c0190002005c2ef80031236190445487f90f8620c42f1847d094e01ec3104007800218145714003802e177c0008ae30006181445440038012006400b85df00022b8c17e85ff128e000c49c84d30ff21f0c418850f002a05ac0b9817510e6125c00e87750efa1af43488581001a2304321857f001e0a5c3428603121a001c2ba8397072a0a3c077895f12aa05ec0b140078002005c2ef8ae305fa00242878175092e134c00a817310e600642ff8947000624e400e87750d7a1df434885950e9e160400688c10c8615fc0078603121a1b0c2bb8007050e0ffc237400f8032083400b85df00021f0c418828d05ce0bac12b8103023e1a6a004c0170bbe000417e8ae3002a002424b80190bfe251c0018939001e1ddc00e400f8022000400b85df001e24345718009092e0c8c003800d1181001e00c80170bbe000457185ff128e000c49c85950ff21f0c41880230eea16042bf86c30e9e15dc0e2801308e211bc25984b1000d004e00080170bbe000c49c801915c60bf42ff89470b2a1d3c2bb81c5038e1fe43e188310b7e03bc076895f0d020c64352833d07860d2c19f893111ae153c1be40118002005c2ef800f121a006457182fd0bfe251c00189390b2a1fe43e18831072e0e541c9801102d605cc28388730042230415c80230eea1af42c0801305160a3c082801f81de00f2009c0170bbe000400185751271004600080170bbe003c486800312720e4c1cb871b15c6002424b832300320bf42ff89470a1614ac008805f06660cc400a801d0eea1af42c08575002500762ca8023172e23043188a128027005c2ef80010ff21f0c418828b051e004c149895f058a05744ab800a802b17fc4a382b90582230444782a90251004e00b828b051e0a4c2348c17080d004600080170bbe000c49c8393072a0e5c502871b15c6002424b8323003217fc4a385950ff21f0c4188101055a1874337822b1182025405082b900461dd435e85810aea0a3c07780f108d2167420381391261003e00086328013005c2ef800105fa1a5c00480911219002600b85df00022b8c15582fd02ea016402e80190d2e002430e866f1182003c10688730aca2c840098334801f000400b85df000624e400c8ae305fa17fc4a385950556002430e866f1182008c3ba874f0afe1df434887790eb21b0c3bb8a050dbe05d4112824b057208ac31886970a56016402e81cf09a61fe43e188310b7e173417681070d0a1afc389800f0146004c19a83670a9e010c4988381096203e40dc400f8496005c2ef80010192098c0a88123111d002600b85df00022b8c17e86970a560aac0ba81cf064600642ff8947000624e42ca847b0c3208ac112809504960054439800f04e62304011820d0eee002427e400f802e177c00082fd02ea2b8c155822b044a0054439809508f601641918003127217fc4a388551742028c2a7832f06f60e14008808d01fe300c47e843b095e003c203888f0e2e097c12486a911820ac40e940158aca09dc5d04009884e000400b85df000624e400c8ae30bfe251c2ca80230eea15fc3be86910ef21d643618777140a0ae432184d30ff21f0c41885cd05da041c1f0813f0d0a140435f84a300d611b449880ef027203240a8400380021804571400180021a543008001002e179400488b90006233c34a8605114200642df8923002a24ac1ed8bd700461df434880250cce244c00e84bb109a0194220886b04f22a1409b801e804b006400080170bca002445c80151256190c00188cf0d2a16fc0128b1908ba12142978928804b000400b85e5002a24ac0048003119e1a54302801d0aae12ec5588b0917e6109c00fcb2300e9007600080170bca244c00c85bf002a0f6c34a86051142248c00488b91256008c3ba85810d861ddc502877d17ae190c41187ed0f6a24840638905057628ac2bf802f16521ee42368681072e0e5403580ef12be1a942e3818703d1002600b85e500021a5430082151256000400b85e50d2a000c4678071124219a430280191246204c0348a150a56)) (q (ReplayFast.packedGroup 1 0x5c2ef800115c600644a385950012006a001c0070002005c2ef800312362b8c17e80190b7e042c460860310660034008829305460aac002800b10aa) (ReplayFast.packedGroup 0 0x22b8c3008605002e177c000893900022b8c2ff800305be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095404 : (runProg 6 (evenMask 217) (s1095404,get4 s1095404 0) p1095404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  intro h54 h58 h59 h90 h106 h123 h125
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1095404 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3978,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1168,Z2135,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4067,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1421,Z2333,Z3318⟩,⟨⟨Z633,Z4131,Z633,Z633⟩,Z1623,Z2486,Z3637⟩,⟨Z903,Z1836,(R u54 Z2757 54),Z3896⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4000,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u90 Z1309 90),(R (R Z2220 u105 105) u123 123),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨(R u90 Z459 90),Z4083,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u90 Z1513 90),(R Z2381 u106 106),Z3378⟩,⟨⟨(R u7 Z691 7),Z4147,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2641 u113 113) u123 123),Z3718⟩,⟨Z950,Z1884,Z2817,Z3915⟩⟩,⟨⟨⟨Z162,Z4019,Z162,Z162⟩,(R (R Z1370 u89 89) u123 123),Z2236,Z3272⟩,⟨⟨Z521,Z4099,Z521,Z521⟩,Z1547,Z2413,Z3472⟩,⟨⟨Z745,Z4163,Z745,Z745⟩,Z1748,Z2660,Z3764⟩,⟨Z1003,(R Z1952 u118 118),(R u54 Z2862 54),Z3932⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4036,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u90 Z1403 90),Z2269,Z3296⟩,⟨⟨Z566,(R Z4115 u106 106),Z566,Z566⟩,Z1595,Z2459,Z3577⟩,⟨(R u1 Z804 1),Z1794,Z2687,Z3858⟩,⟨(R Z1105 u118 118),Z2011,(R u58 (R u57 Z2951 57) 58),(R Z3957 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3985,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1176,Z2170,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u1 Z379 1),Z4071,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1449 u25 25),Z2341,Z3331⟩,⟨⟨(R u6 Z648 6),Z4135,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1634,(R (R (R Z2588 u113 113) u118 118) u122 122),Z3653⟩,⟨Z913,Z1847,(R u54 Z2766 54),Z3901⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4004,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2224,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z480,Z4087,Z480,Z480⟩,(R u90 Z1520 90),Z2387,Z3385⟩,⟨⟨(R u7 Z703 7),Z4151,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1705,(R (R Z2646 u113 113) u123 123),Z3724⟩,⟨Z973,Z1895,Z2833,Z3919⟩⟩,⟨⟨⟨Z189,Z4023,Z189,Z189⟩,(R (R Z1374 u89 89) u123 123),Z2240,Z3277⟩,⟨⟨Z527,Z4103,Z527,Z527⟩,Z1558,Z2420,Z3491⟩,⟨⟨Z752,Z4167,Z752,Z752⟩,Z1754,Z2667,Z3789⟩,⟨(R Z1051 u69 69),(R u7 Z1974 7),(R u54 Z2875 54),Z3936⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4040,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1407,Z2285,Z3303⟩,⟨⟨Z579,(R Z4119 u106 106),Z579,Z579⟩,Z1610,Z2464,Z3593⟩,⟨(R (R Z840 u89 89) u113 113),Z1806,Z2691,Z3863⟩,⟨Z1132,Z2025,Z3052,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3991,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1194,(R (R Z2194 u41 41) u59 59),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u65 Z405 65),Z4075,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1475 u89 89),Z2358,Z3339⟩,⟨⟨(R u70 Z670 70),Z4139,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1639,(R (R Z2593 u118 118) u122 122),Z3663⟩,⟨Z928,Z1852,Z2806,Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4009,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1330,Z2228,Z3264⟩,⟨⟨Z493,(R Z4091 u106 106),Z493,Z493⟩,Z1534,Z2396,Z3412⟩,⟨⟨(R u71 Z723 71),Z4155,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1725,Z2651,Z3746⟩,⟨Z977,(R u6 Z1914 6),Z2843,Z3923⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4027,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1382,Z2254,Z3281⟩,⟨⟨Z537,Z4107,Z537,Z537⟩,Z1567,Z2434,Z3510⟩,⟨Z761,Z1772,Z2677,Z3817⟩,⟨(R u6 Z1069 6),(R u71 Z1994 71),(R Z2907 u118 118),Z3941⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4044,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u90 Z1412 90),(R (R Z2302 u41 41) u61 61),Z3307⟩,⟨⟨Z599,Z4123,Z599,Z599⟩,Z1614,Z2469,Z3614⟩,⟨(R u90 Z882 90),Z1823,Z2700,Z3880⟩,⟨(R u71 Z1146 71),Z2045,Z3097,Z3968⟩⟩⟩,⟨⟨⟨⟨Z35,Z3995,Z35,Z35⟩,Z1212,Z2205,(R u125 Z3187 125)⟩,⟨⟨Z434,(R Z4079 u106 106),Z434,Z434⟩,Z1485,(R Z2376 u106 106),Z3372⟩,⟨⟨(R u70 Z677 70),Z4143,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1661 u41 41) u49 49),(R (R Z2616 u49 49) u59 59),Z3708⟩,⟨Z939,(R Z1875 u5 5),Z2811,Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4014,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1347 u59 59),Z2232,Z3268⟩,⟨⟨Z512,Z4095,Z512,Z512⟩,Z1538,Z2409,Z3436⟩,⟨⟨(R u71 Z730 71),Z4159,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1744 u106 106),Z2655,Z3760⟩,⟨Z998,(R u70 Z1938 70),Z2856,Z3927⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4031,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1393,Z2258,Z3291⟩,⟨⟨Z552,Z4111,Z552,Z552⟩,Z1583,Z2453,Z3543⟩,⟨Z789,Z1780,Z2682,Z3829⟩,⟨(R u70 Z1089 70),(R u71 Z2002 71),(R Z2911 u118 118),Z3950⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4063,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u90 Z1416 90),(R Z2324 u105 105),Z3313⟩,⟨⟨Z613,Z4127,Z613,Z613⟩,Z1618,Z2474,Z3619⟩,⟨Z898,Z1827,(R (R Z2749 u113 113) u118 118),Z3884⟩,⟨(R u71 Z1153 71),Z2060,(R (R Z3101 u122 122) u123 123),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3980,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1170,(R u58 Z2136 58),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4068,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1428,Z2335,Z3319⟩,⟨⟨(R u6 Z635 6),Z4132,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1626,Z2487,Z3641⟩,⟨Z905,Z1837,(R u54 Z2758 54),Z3897⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4001,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u90 Z1312 90),(R Z2221 u123 123),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R Z469 u106 106),Z4084,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u90 Z1514 90),Z2382,Z3380⟩,⟨⟨(R u7 Z694 7),Z4148,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1693,(R (R Z2642 u113 113) u123 123),Z3719⟩,⟨Z951,Z1889,Z2818,Z3916⟩⟩,⟨⟨⟨Z163,Z4020,Z163,Z163⟩,(R (R Z1371 u89 89) u123 123),Z2237,Z3273⟩,⟨⟨Z522,Z4100,Z522,Z522⟩,Z1549,Z2414,Z3479⟩,⟨⟨Z746,Z4164,Z746,Z746⟩,Z1749,Z2663,Z3784⟩,⟨Z1013,Z1958,Z2867,Z3933⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4037 u106 106),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u90 Z1404 90),(R Z2271 u106 106),Z3297⟩,⟨⟨Z569,(R Z4116 u106 106),Z569,Z569⟩,Z1602,Z2460,Z3578⟩,⟨(R (R Z814 u25 25) u49 49),Z1795,Z2688,Z3859⟩,⟨(R u7 Z1116 7),Z2016,(R u58 (R u57 Z2952 57) 58),(R Z3958 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3986,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1178,Z2177,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4072,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1450 u25 25) u61 61),Z2342,Z3333⟩,⟨⟨(R u70 Z661 70),Z4136,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1635,(R (R (R Z2589 u113 113) u118 118) u122 122),Z3654⟩,⟨Z916,Z1849,(R u54 Z2767 54),Z3902⟩⟩,⟨⟨⟨Z88,Z4006,Z88,Z88⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2225,(R u125 Z3241 125)⟩,⟨⟨Z481,Z4088,Z481,Z481⟩,(R u90 Z1525 90),Z2388,Z3386⟩,⟨⟨(R u71 Z714 71),Z4152,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1707,Z2647,Z3735⟩,⟨Z974,(R Z1900 u69 69),Z2837,Z3920⟩⟩,⟨⟨⟨Z190,Z4024,Z190,Z190⟩,Z1375,Z2241,Z3278⟩,⟨⟨Z529,Z4104,Z529,Z529⟩,Z1561,Z2421,Z3501⟩,⟨Z755,Z1758,Z2674,Z3791⟩,⟨(R Z1053 u69 69),(R u7 Z1977 7),Z2878,Z3937⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4041,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1408,(R (R Z2297 u41 41) u61 61),Z3304⟩,⟨⟨Z580,(R Z4120 u106 106),Z580,Z580⟩,Z1611,Z2466,Z3603⟩,⟨Z845,Z1817,Z2693,Z3866⟩,⟨(R u71 Z1139 71),Z2028,(R Z3077 u59 59),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3992,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1198,(R Z2195 u59 59),(R u125 Z3155 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4076,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1481,Z2359,Z3341⟩,⟨⟨(R u70 Z673 70),Z4140,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1640,Z2594,Z3690⟩,⟨Z929,Z1860,Z2807,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4010,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1344 u25 25) u59 59),Z2229,Z3265⟩,⟨⟨Z501,Z4092,Z501,Z501⟩,Z1535,Z2398,Z3432⟩,⟨⟨(R u71 Z726 71),Z4156,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1731,Z2652,Z3756⟩,⟨Z981,(R u6 Z1918 6),Z2844,Z3924⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4028,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1383,Z2255,Z3282⟩,⟨⟨Z545,Z4108,Z545,Z545⟩,Z1572,Z2435,Z3512⟩,⟨Z784,Z1775,Z2678,Z3823⟩,⟨(R u54 (R u6 Z1073 6) 54),(R u71 Z1997 71),(R Z2908 u118 118),Z3944⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4045,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u90 Z1413 90),(R u125 Z2305 125),Z3308⟩,⟨⟨Z607,Z4124,Z607,Z607⟩,Z1615,Z2471,Z3616⟩,⟨(R u90 Z886 90),Z1824,(R u54 Z2703 54),Z3881⟩,⟨(R u71 Z1148 71),Z2051,Z3098,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3996,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1213,Z2214,(R u125 Z3188 125)⟩,⟨⟨(R Z442 u26 26),Z4080,(R Z442 u26 26),(R Z442 u26 26)⟩,(R Z1507 u26 26),(R Z2377 u106 106),Z3373⟩,⟨⟨(R u70 Z679 70),Z4144,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u65 Z1670 65),(R (R Z2618 u49 49) u59 59),Z3710⟩,⟨Z942,Z1879,Z2812,Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4015,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1354,Z2233,Z3269⟩,⟨⟨Z513,Z4096,Z513,Z513⟩,Z1540,Z2410,Z3437⟩,⟨⟨(R u71 Z732 71),Z4160,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1745 u106 106),Z2656,Z3761⟩,⟨Z999,(R u70 Z1940 70),Z2857,Z3928⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4033,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1394,Z2259,Z3292⟩,⟨⟨Z553,Z4112,Z553,Z553⟩,Z1584,Z2455,Z3545⟩,⟨Z791,Z1783,Z2684,Z3830⟩,⟨(R u70 Z1095 70),(R u71 Z2003 71),(R u58 (R u57 Z2947 57) 58),Z3952⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4064,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u90 Z1417 90),Z2329,Z3314⟩,⟨⟨Z618,Z4128,Z618,Z618⟩,Z1619,Z2482,Z3620⟩,⟨Z899,Z1828,(R u54 Z2754 54),Z3885⟩,⟨(R u71 Z1155 71),Z2061,(R (R Z3102 u122 122) u123 123),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3981,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1172,(R u58 Z2137 58),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4069,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1431,Z2336,Z3320⟩,⟨⟨(R u6 Z641 6),Z4133,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1628,Z2541,Z3644⟩,⟨Z907,Z1839,(R u54 Z2764 54),Z3899⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4002,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R Z2222 u105 105) u123 123),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z474,Z4085,Z474,Z474⟩,(R u90 Z1518 90),Z2383,Z3382⟩,⟨⟨(R u7 Z695 7),Z4149,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1695,(R (R Z2644 u113 113) u123 123),Z3721⟩,⟨Z957,Z1890,Z2819,(R Z3917 u106 106)⟩⟩,⟨⟨⟨Z187,(R Z4021 u106 106),Z187,Z187⟩,(R (R Z1372 u89 89) u123 123),Z2238,Z3274⟩,⟨⟨Z525,Z4101,Z525,Z525⟩,Z1550,Z2415,Z3488⟩,⟨⟨Z749,Z4165,Z749,Z749⟩,Z1751,Z2665,Z3786⟩,⟨Z1019,(R u7 Z1965 7),Z2869,Z3934⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4038,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u90 Z1405 90),(R Z2275 u106 106),Z3301⟩,⟨⟨Z574,(R Z4117 u106 106),Z574,Z574⟩,Z1607,Z2461,Z3579⟩,⟨(R u65 Z821 65),Z1798,Z2689,Z3860⟩,⟨(R u7 Z1118 7),Z2019,(R u58 (R u57 Z2954 57) 58),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3988,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1181,(R (R Z2191 u41 41) u59 59),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u65 Z396 65),Z4073,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1451 u25 25) u61 61),Z2354,Z3335⟩,⟨⟨(R u70 Z664 70),Z4137,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1636,(R (R Z2591 u113 113) u122 122),Z3656⟩,⟨Z924,Z1850,(R u54 Z2768 54),Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4007,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R u90 Z1321 90) u122 122),Z2226,Z3246⟩,⟨⟨Z484,Z4089,Z484,Z484⟩,(R u90 Z1526 90),Z2389,Z3390⟩,⟨⟨(R u71 Z720 71),Z4153,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1718,Z2648,Z3737⟩,⟨Z975,(R Z1901 u69 69),Z2838,Z3921⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4025,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1380,Z2242,Z3279⟩,⟨⟨Z533,Z4105,Z533,Z533⟩,Z1565,Z2432,Z3508⟩,⟨Z758,Z1760,Z2675,Z3792⟩,⟨(R Z1054 u69 69),(R u71 Z1991 71),Z2884,Z3938⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4042,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1410,(R (R Z2299 u41 41) u61 61),Z3305⟩,⟨⟨Z590,(R Z4121 u106 106),Z590,Z590⟩,Z1612,Z2467,Z3610⟩,⟨(R Z870 u26 26),Z1820,Z2696,Z3868⟩,⟨(R u71 Z1142 71),Z2033,Z3095,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3993 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1207,Z2201,Z3158⟩,⟨⟨Z421,Z4077,Z421,Z421⟩,Z1483,Z2369,Z3352⟩,⟨⟨(R u70 Z674 70),Z4141,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u1 Z1644 1),Z2613,Z3696⟩,⟨Z933,Z1866,Z2808,Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4011,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1345 u25 25) u59 59),Z2230,Z3266⟩,⟨⟨Z506,Z4093,Z506,Z506⟩,Z1536,Z2399,Z3433⟩,⟨⟨(R u71 Z727 71),Z4157,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1741 u106 106),Z2653,Z3758⟩,⟨Z987,(R u6 Z1923 6),Z2853,Z3925⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4029,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1384,Z2256,Z3283⟩,⟨⟨Z550,Z4109,Z550,Z550⟩,Z1573,Z2444,Z3514⟩,⟨Z786,Z1777,Z2679,Z3826⟩,⟨(R u6 Z1074 6),(R u71 Z1999 71),(R Z2909 u118 118),Z3945⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4046,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u90 Z1414 90),(R u125 Z2316 125),Z3309⟩,⟨⟨Z610,Z4125,Z610,Z610⟩,Z1616,Z2472,Z3617⟩,⟨(R u90 Z889 90),Z1825,(R u54 Z2710 54),Z3882⟩,⟨(R u71 Z1150 71),Z2054,(R (R Z3099 u122 122) u123 123),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3998,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u90 Z1306 90),(R (R Z2217 u105 105) u123 123),(R (R Z3210 u118 118) u122 122)⟩,⟨⟨(R u90 Z450 90),Z4081,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u90 Z1508 90),(R Z2378 u106 106),Z3375⟩,⟨⟨Z682,Z4145,Z682,Z682⟩,(R u65 Z1673 65),(R Z2619 u59 59),Z3712⟩,⟨Z945,Z1880,Z2813,Z3913⟩⟩,⟨⟨⟨Z141,Z4017,Z141,Z141⟩,Z1356,Z2234,Z3270⟩,⟨⟨Z516,Z4097,Z516,Z516⟩,Z1541,Z2411,Z3439⟩,⟨⟨Z735,Z4161,Z735,Z735⟩,Z1746,Z2657,Z3762⟩,⟨Z1001,(R u70 Z1944 70),Z2858,Z3930⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4034,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1395,Z2266,Z3294⟩,⟨⟨Z556,(R Z4113 u106 106),Z556,Z556⟩,Z1586,Z2456,Z3572⟩,⟨Z792,Z1786,Z2685,Z3847⟩,⟨(R u70 Z1097 70),(R u71 Z2004 71),(R u58 (R u57 Z2948 57) 58),Z3954⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4065,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1419,Z2330,Z3315⟩,⟨⟨Z619,Z4129,Z619,Z619⟩,Z1620,Z2483,Z3623⟩,⟨Z900,Z1834,(R u54 Z2755 54),Z3886⟩,⟨(R u71 Z1156 71),Z2062,(R Z3104 u122 122),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3982,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1174,(R Z2139 u41 41),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4070,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1436,Z2340,Z3328⟩,⟨⟨(R u6 Z647 6),Z4134,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1629,Z2583,Z3652⟩,⟨Z911,Z1840,(R u54 Z2765 54),Z3900⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4003,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2223,(R Z3236 u59 59)⟩,⟨⟨Z477,Z4086,Z477,Z477⟩,(R u90 Z1519 90),Z2385,Z3384⟩,⟨⟨(R u7 Z697 7),Z4150,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1704,(R Z2645 u123 123),Z3722⟩,⟨Z968,Z1892,Z2823,(R Z3918 u106 106)⟩⟩,⟨⟨⟨Z188,Z4022,Z188,Z188⟩,(R Z1373 u123 123),Z2239,Z3276⟩,⟨⟨Z526,(R Z4102 u106 106),Z526,Z526⟩,Z1553,Z2419,Z3489⟩,⟨⟨Z751,Z4166,Z751,Z751⟩,Z1752,Z2666,Z3787⟩,⟨Z1022,(R u7 Z1971 7),(R u54 Z2872 54),Z3935⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4039,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1406,Z2276,Z3302⟩,⟨⟨Z578,(R Z4118 u106 106),Z578,Z578⟩,Z1609,Z2462,Z3591⟩,⟨(R u65 Z824 65),Z1799,Z2690,Z3861⟩,⟨(R u7 Z1122 7),Z2022,(R u58 (R Z2972 u26 26) 58),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3990,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1187,(R (R Z2193 u41 41) u59 59),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u65 Z399 65),Z4074,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1454 u25 25) u61 61),Z2357,Z3337⟩,⟨⟨(R u70 Z667 70),Z4138,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1638,(R (R (R Z2592 u113 113) u118 118) u122 122),Z3658⟩,⟨Z926,Z1851,(R u54 Z2779 54),Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4008,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1322,Z2227,Z3247⟩,⟨⟨Z490,Z4090,Z490,Z490⟩,Z1531,Z2394,Z3403⟩,⟨⟨(R u71 Z721 71),Z4154,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1722,Z2650,Z3739⟩,⟨Z976,Z1905,Z2839,Z3922⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4026,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1381,Z2243,Z3280⟩,⟨⟨Z534,Z4106,Z534,Z534⟩,Z1566,Z2433,Z3509⟩,⟨Z760,Z1763,Z2676,Z3803⟩,⟨Z1057,(R u71 Z1993 71),(R Z2906 u118 118),Z3940⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4043,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1411,(R (R Z2301 u41 41) u61 61),Z3306⟩,⟨⟨Z596,(R Z4122 u106 106),Z596,Z596⟩,Z1613,Z2468,Z3613⟩,⟨(R u90 Z880 90),Z1821,Z2698,Z3875⟩,⟨(R u71 Z1144 71),Z2035,Z3096,Z3966⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3994 u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1210,Z2203,(R u58 (R u54 Z3176 54) 58)⟩,⟨⟨Z425,Z4078,Z425,Z425⟩,Z1484,Z2371,Z3353⟩,⟨⟨(R u70 Z676 70),Z4142,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u1 Z1647 1),(R (R Z2615 u49 49) u59 59),Z3707⟩,⟨Z935,Z1869,Z2810,Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4012,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1346 u25 25) u59 59),Z2231,Z3267⟩,⟨⟨Z510,Z4094,Z510,Z510⟩,Z1537,Z2401,Z3434⟩,⟨⟨(R u71 Z729 71),Z4158,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1743 u106 106),Z2654,Z3759⟩,⟨Z990,(R u54 (R u6 Z1924 6) 54),Z2854,Z3926⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4030,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1392,Z2257,Z3284⟩,⟨⟨Z551,Z4110,Z551,Z551⟩,Z1582,Z2445,Z3515⟩,⟨Z787,Z1778,Z2681,Z3828⟩,⟨(R u54 (R u6 Z1077 6) 54),(R u71 Z2000 71),Z2910,Z3946⟩⟩,⟨⟨⟨Z315,Z4047,Z315,Z315⟩,(R u90 Z1415 90),(R u125 Z2318 125),Z3312⟩,⟨⟨Z612,Z4126,Z612,Z612⟩,Z1617,Z2473,Z3618⟩,⟨Z894,Z1826,(R (R Z2726 u49 49) u61 61),Z3883⟩,⟨(R u71 Z1152 71),Z2059,(R (R Z3100 u122 122) u123 123),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3999,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u90 Z1307 90),(R (R Z2219 u105 105) u123 123),Z3211⟩,⟨⟨(R u90 Z453 90),Z4082,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u90 Z1512 90),(R Z2380 u106 106),Z3376⟩,⟨⟨(R u7 Z688 7),Z4146,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u65 Z1679 65),Z2639,Z3716⟩,⟨Z947,Z1883,Z2814,Z3914⟩⟩,⟨⟨⟨Z161,Z4018,Z161,Z161⟩,Z1365,Z2235,Z3271⟩,⟨⟨Z519,Z4098,Z519,Z519⟩,Z1544,Z2412,Z3470⟩,⟨⟨Z739,Z4162,Z739,Z739⟩,Z1747,Z2659,Z3763⟩,⟨Z1002,(R u70 Z1949 70),Z2859,Z3931⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4035,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u90 Z1402 90),Z2268,Z3295⟩,⟨⟨Z557,(R Z4114 u106 106),Z557,Z557⟩,Z1587,Z2458,Z3575⟩,⟨(R u1 Z795 1),Z1789,Z2686,Z3854⟩,⟨(R u70 Z1100 70),Z2005,(R u58 (R u57 Z2949 57) 58),Z3956⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4066 u106 106),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1420,Z2332,Z3317⟩,⟨⟨(R Z627 u69 69),Z4130,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1622,Z2485,Z3635⟩,⟨Z902,Z1835,(R u54 Z2756 54),Z3895⟩,⟨Z1163,(R u58 Z2134 58),(R u125 (R u121 Z3132 121) 125),Z3976⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095404 ok1095404)
