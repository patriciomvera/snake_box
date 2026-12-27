import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2437894 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (lf 129205167038635) (lf 1646665) (lf 128108608413863)) (node (node (lf 139273) (lf 16912449543) (lf 139273) (lf 139273)) (lf 270246767524986916) (lf 14966989007) (lf 132507057873125)) (node (node (lf 102814874558611) (lf 131952670539816) (lf 102814874558611) (lf 102814874558611)) (lf 855787295844155546) (lf 1794139) (lf 132507192107185)) (node (node (lf 1351717) (lf 14630469716) (lf 1351717) (lf 1351717)) (lf 9371806279240076607646) (lf 1144037465621381278) (lf 68726725247036))) (node (node (node (lf 1122437) (lf 11274616837) (lf 1122437) (lf 1122437)) (lf 15906250925) (lf 128107132035269) (lf 7584161893)) (node (node (lf 46732801122323) (lf 688145) (lf 46732801122323) (lf 46732801122323)) (lf 105015777091735) (lf 123709085573325) (lf 9298240007368016167116)) (node (node (lf 14832345243) (lf 139650057355316) (lf 14832345243) (lf 14832345243)) (lf 139101174472891) (lf 51133398294605) (lf 8892402629997261095088)) (node (node (lf 8412526037914533249156) (lf 123159932829786) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557171377) (lf 141302345490593) (lf 141304358887615))) (node (node (node (lf 6198790635083801870468) (lf 15301640197) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040452267) (lf 129206375243971) (lf 132506789388489)) (node (node (lf 100615582834835) (lf 16912449553) (lf 100615582834835) (lf 100615582834835)) (lf 35737953542185) (lf 5839151123) (lf 69826438291535)) (node (node (lf 10805829787) (lf 12482936890) (lf 10805829787) (lf 10805829787)) (lf 9298023808193998979228) (lf 139103053766861) (lf 1876149)) (node (node (lf 127005338427555) (lf 138553766936676) (lf 127005338427555) (lf 127005338427555)) (lf 6644359235) (lf 7181492323) (lf 141304224686273))) (node (node (node (lf 1679533) (lf 12886007872) (lf 1679533) (lf 1679533)) (lf 132503030833321) (lf 14027432133) (lf 1071986469458493610)) (node (node (lf 101715631349911) (lf 128653061865496) (lf 101715631349911) (lf 101715631349911)) (lf 106115288703145) (lf 6510288983) (lf 140203773452495)) (node (node (lf 106113677910169) (lf 126456722931776) (lf 106113677910169) (lf 106113677910169)) (lf 106115691372703) (lf 52232909938767) (lf 6980042808)) (node (lf 128104984289447) (lf 1026930679425286276) (lf 128108474179749) (lf 3195149)))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (lf 129205167022243) (lf 57729796874311) (lf 1071984270166769830)) (node (node (lf 1187977) (lf 10201735192) (lf 1187977) (lf 1187977)) (lf 103915996881045) (lf 16040714443) (lf 139104127639781)) (node (node (lf 120407194820755) (lf 102266661453876) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026805) (lf 122610379350171) (lf 141303419363537)) (node (node (lf 55528894308389) (lf 15704342612) (lf 55528894308389) (lf 55528894308389)) (lf 35738222010401) (lf 436900847076180048) (lf 141304224653533))) (node (node (node (lf 73735) (lf 12214255621) (lf 73735) (lf 73735)) (lf 8707709976289488486564) (lf 128107668971721) (lf 7047258153)) (node (node (lf 99516071190675) (lf 14630469649) (lf 99516071190675) (lf 99516071190675)) (lf 101167352037526) (lf 123709085556937) (lf 9298226494919463764140)) (node (node (lf 12684861589) (lf 12214501430) (lf 12684861589) (lf 12684861589)) (lf 139100906021037) (lf 68725718605853) (lf 1007735)) (node (node (lf 56628003282983) (lf 131956025983066) (lf 56628003282983) (lf 56628003282983)) (lf 141300197728433) (lf 123709890896033) (lf 140754603065534))) (node (node (node (lf 368657) (lf 15704342533) (lf 368657) (lf 368657)) (lf 8781505959783715651750) (lf 129207314800843) (lf 1080992019110461640)) (node (node (lf 711652314142883974) (lf 92369177608216) (lf 711652314142883974) (lf 711652314142883974)) (lf 3825639465) (lf 414379549934632980) (lf 132507192090831)) (node (node (lf 10671579287) (lf 125356808634426) (lf 10671579287) (lf 10671579287)) (lf 69823350956087) (lf 1135030266232520908) (lf 974935)) (node (node (lf 8486285992611741450374) (lf 138553901154406) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 111063963566275) (lf 1876069) (lf 1157564759124345024))) (node (node (node (lf 647185) (lf 704519) (lf 647185) (lf 647185)) (lf 8855234388183685070992) (lf 15906480325) (lf 62129722712165)) (node (node (lf 119307817394325) (lf 98967321215016) (lf 119307817394325) (lf 119307817394325)) (lf 864792845495992472) (lf 53332287332377) (lf 8855513644349823500462)) (node (node (lf 123705863938201) (lf 139650862661696) (lf 123705863938201) (lf 123705863938201)) (lf 105015911309487) (lf 69825364418639) (lf 8389615675)) (node (lf 128105521225897) (lf 56630687899719) (lf 1062977070777794724) (lf 3211535)))) (node (node (node (node (lf 1335443) (lf 3277149) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 119310502125765) (lf 62129454243941)) (node (node (lf 1204243) (lf 12080783412) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 8781650092566125297862) (lf 139104127639725)) (node (node (lf 981871590655615122) (lf 12080300084) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860061) (lf 999920078253801626) (lf 141303419347153)) (node (node (lf 125905424130211) (lf 14630469718) (lf 125905424130211) (lf 125905424130211)) (lf 106115691421873) (lf 123710025212121) (lf 1153060608667254972))) (node (node (node (lf 1122439) (lf 13422862408) (lf 1122439) (lf 1122439)) (lf 7449468967) (lf 8560262138234951729288) (lf 62129453998121)) (node (node (lf 810733704834072708) (lf 15301640209) (lf 810733704834072708) (lf 810733704834072708)) (lf 35737953558581) (lf 8265082710607389065360) (lf 69826572574827)) (node (node (lf 1302559) (lf 125356540198966) (lf 1302559) (lf 1302559)) (lf 139101174472885) (lf 68725987057741) (lf 1007715)) (node (node (lf 88858040197222780681601030) (lf 126458870415456) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7121298999747529801888) (lf 9445746397716005191888) (lf 140203706269886))) (node (node (node (lf 1286289) (lf 16912523388) (lf 1286289) (lf 1286289)) (lf 91882494649641645356941328) (lf 1679437) (lf 1080992018976014504)) (node (node (lf 31338296188951) (lf 105563317338136) (lf 31338296188951) (lf 31338296188951)) (lf 4362543129) (lf 4353854988144777773078) (lf 132507192058031)) (node (node (lf 14966579351) (lf 138550948364346) (lf 14966579351) (lf 14966579351)) (lf 69823216672815) (lf 1135030266232406172) (lf 8523800631)) (node (node (lf 57727112224777) (lf 139653681234026) (lf 57727112224777) (lf 57727112224777)) (lf 55531042086981) (lf 486445941139456036) (lf 3162371))) (node (node (node (lf 1695889) (lf 15301640199) (lf 1695889) (lf 1695889)) (lf 3959873587) (lf 5436465223) (lf 59930565189677)) (node (node (lf 7969822190145161576596) (lf 109962437656616) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4501284810151336230954) (lf 53332287234073) (lf 1974385)) (node (node (lf 8264866511433774596240) (lf 123158724870216) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551866527) (lf 123710025195679) (lf 8255266907)) (node (lf 8560118005452542083208) (lf 98531217785703672605851654) (lf 61029942616135) (lf 3227927)))) (node (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (lf 12684992683) (lf 114912455614601) (lf 7584161895)) (node (node (lf 10403094675) (lf 12885426193) (lf 10403094675) (lf 10403094675)) (lf 4353710855362368126998) (lf 101553310987325458780586000) (lf 139104396091597)) (node (node (lf 4093878293) (lf 126455917625396) (lf 4093878293) (lf 4093878293)) (lf 95507501207548606221221916) (lf 122060489179290) (lf 141303419314353)) (node (node (lf 125905692598437) (lf 15704342614) (lf 125905692598437) (lf 125905692598437)) (lf 141300197744825) (lf 141302345490649) (lf 572024230804963390))) (node (node (node (lf 1122313) (lf 1089622) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 113813212455107) (lf 128108608659625)) (node (node (lf 47832447000599) (lf 15704342545) (lf 47832447000599) (lf 47832447000599)) (lf 4362543159) (lf 6107603027) (lf 69826572574767)) (node (node (lf 2080595991) (lf 138550679928886) (lf 2080595991) (lf 2080595991)) (lf 9298023808194401697964) (lf 105180088500219139439820828) (lf 679987)) (node (node (lf 100617059377319) (lf 139653010145376) (lf 100617059377319) (lf 100617059377319)) (lf 9445602264933327044768) (lf 9445746397715736690848) (lf 141304358904033))) (node (node (node (lf 1417349) (lf 11275395112) (lf 1417349) (lf 1417349)) (lf 106114751783081) (lf 14027432139) (lf 130307900137643)) (node (node (lf 88520954929301) (lf 119856968712216) (lf 88520954929301) (lf 88520954929301)) (lf 101717107974297) (lf 53332287348821) (lf 131407411994831)) (node (node (lf 87045020344130017658339344) (lf 12885606464) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691405487) (lf 69825498701915) (lf 7919698008)) (node (lf 92919941079177) (lf 125907840311491) (lf 130307766132933) (lf 3350935))) (node (node (node (lf 1433759) (lf 15704342535) (lf 1433759) (lf 1433759)) (lf 31339638579237) (lf 7449731143) (lf 68727060930637)) (node (node (lf 1269787) (lf 123156577386536) (lf 1269787) (lf 1269787)) (lf 103916399583387) (lf 123709622395033) (lf 508967238281003056)) (node (node (lf 11208532131) (lf 131954818023496) (lf 11208532131) (lf 11208532131)) (lf 9371810785588751548590) (lf 140202699612319) (lf 68727664902236)) (node (lf 102816082665643) (lf 127007486173379) (lf 4353927054535982596134) (lf 3227943))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342661) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082649251) (lf 44535120453701) (lf 131407143297191)) (node (node (lf 270353) (lf 16912539772) (lf 270353) (lf 270353)) (lf 270246767524986900) (lf 16040730831) (lf 139104396091627)) (node (node (lf 120407060603027) (lf 138549740404776) (lf 120407060603027) (lf 120407060603027)) (lf 103366643761306) (lf 4501428942933745877066) (lf 141303419363561)) (node (node (lf 55528088969251) (lf 15033172052) (lf 55528088969251) (lf 55528088969251)) (lf 1581121) (lf 1144036915530023070) (lf 17249050861))) (node (node (node (lf 1220741) (lf 11275378728) (lf 1220741) (lf 1220741)) (lf 12684992677) (lf 114912455598217) (lf 62129454227529)) (node (node (lf 46732801155093) (lf 1187924) (lf 46732801155093) (lf 46732801155093)) (lf 105015642742935) (lf 123709085573321) (lf 9298240007368016167084)) (node (node (lf 10805813397) (lf 102266795671606) (lf 10805813397) (lf 10805813397)) (lf 103916399665325) (lf 68725718605909) (lf 9445818464107209818288)) (node (node (lf 8412526040113556504708) (lf 125358956118106) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557171361) (lf 123709890961617) (lf 141304358756543))) (node (node (node (lf 7379382255801213173892) (lf 15301910628) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819226791) (lf 129207314784459) (lf 132506789388457)) (node (node (lf 100615985504407) (lf 16912621692) (lf 100615985504407) (lf 100615985504407)) (lf 35737953542169) (lf 51133264076821) (lf 69826438291503)) (node (node (lf 10805829783) (lf 12482953274) (lf 10805829783) (lf 10805829783)) (lf 1564735) (lf 139103053766813) (lf 16913301684)) (node (node (lf 127005875298467) (lf 139653278580836) (lf 127005875298467) (lf 127005875298467)) (lf 13356277955) (lf 6913024035) (lf 141304224555201))) (node (node (node (lf 918828892453732484) (lf 13422878792) (lf 918828892453732484) (lf 918828892453732484)) (lf 132504104607917) (lf 14832771277) (lf 129758144315562)) (node (node (lf 119307817394327) (lf 131951596797976) (lf 119307817394327) (lf 119307817394327)) (lf 106115288703129) (lf 5973401673) (lf 140203773452463)) (node (node (lf 123705863954585) (lf 128655746220096) (lf 123705863954585) (lf 123705863954585)) (lf 140200686117047) (lf 69825364451415) (lf 8523849851)) (node (lf 101716168335497) (lf 1026932878448541828) (lf 15906676933) (lf 3244301)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (lf 837765199746654370) (lf 3837319124235667931144) (lf 127558852591782)) (node (node (lf 1319057) (lf 11274616849) (lf 1319057) (lf 1319057)) (lf 12685058213) (lf 14966972615) (lf 130307900350669)) (node (node (lf 120409073901723) (lf 105565196386356) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311931) (lf 121510733373595) (lf 132507191877809)) (node (node (lf 55528894341157) (lf 16107044948) (lf 55528894341157) (lf 55528894341157)) (lf 292768064666533936) (lf 436900847076180000) (lf 16980484317))) (node (node (node (lf 188423) (lf 12214902838) (lf 188423) (lf 188423)) (lf 1433647) (lf 8560262142083443769540) (lf 57731139051561)) (node (node (lf 99516339626131) (lf 14630920282) (lf 99516339626131) (lf 99516339626131)) (lf 855785096552431766) (lf 132505178579145) (lf 9298240007367613317292)) (node (node (lf 14832345237) (lf 12214517814) (lf 14832345237) (lf 14832345237)) (lf 139100906021021) (lf 53332555767885) (lf 974947)) (node (node (lf 56628540153895) (lf 138553095848026) (lf 56628540153895) (lf 56628540153895)) (lf 141300197728417) (lf 141302345474209) (lf 140754602934462))) (node (node (node (lf 630801) (lf 15704563818) (lf 630801) (lf 630801)) (lf 1450033) (lf 129207314768067) (lf 1080992019110461608)) (node (node (lf 819742003801809030) (lf 98966247473176) (lf 819742003801809030) (lf 819742003801809030)) (lf 3825639449) (lf 396363501956268052) (lf 132507192090799)) (node (node (lf 12819095707) (lf 126456320278586) (lf 12819095707) (lf 12819095707)) (lf 69823216705591) (lf 1008927827197264028) (lf 974903)) (node (node (lf 8486322024707295297670) (lf 139653412798566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1613893) (lf 59930430971973) (lf 1157564759124213952))) (node (node (node (lf 9961593105864873607174) (lf 1106006) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8855301943827497320592) (lf 15906611405) (lf 68727060930667)) (node (node (lf 119307280490633) (lf 100066832859176) (lf 119307280490633) (lf 119307280490633)) (lf 833265998702641304) (lf 5973385289) (lf 9372026984762365821102)) (node (node (lf 123708011454621) (lf 13422461000) (lf 123708011454621) (lf 123708011454621)) (lf 105015911309471) (lf 69825364418591) (lf 8523833451)) (node (lf 6789194545579406164104) (lf 56630687883331) (lf 1892455) (lf 3244303)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 128106595147973) (lf 7047274597)) (node (node (lf 1812127763) (lf 12214255633) (lf 1812127763) (lf 1812127763)) (lf 34638441930775) (lf 1712209) (lf 139104396091621)) (node (node (lf 981886983952629915) (lf 119858847760436) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723839311925) (lf 122060556427418) (lf 141303419347121)) (node (node (lf 99517413499043) (lf 15033172054) (lf 99517413499043) (lf 99517413499043)) (lf 106115691421857) (lf 123710025212113) (lf 2089087))) (node (node (node (lf 1237127) (lf 688133) (lf 1237127) (lf 1237127)) (lf 7449600047) (lf 8560262142083443769480) (lf 7047028777)) (node (node (lf 810733705035423876) (lf 15302008932) (lf 810733705035423876) (lf 810733705035423876)) (lf 31339772813337) (lf 8855378520966094717072) (lf 69826572574823)) (node (node (lf 2214846487) (lf 126456051843126) (lf 2214846487) (lf 2214846487)) (lf 139101174472877) (lf 68725987057693) (lf 1007699)) (node (node (lf 96218610196643) (lf 128657893703776) (lf 96218610196643) (lf 96218610196643)) (lf 9445602264933595545776) (lf 8302034753247350751392) (lf 141304359002353))) (node (node (node (lf 1417361) (lf 17046741118) (lf 1417361) (lf 1417361)) (lf 97318524526761) (lf 5436448837) (lf 1925227)) (node (node (lf 48930482233365) (lf 109961363914776) (lf 48930482233365) (lf 48930482233365)) (lf 3825541145) (lf 4353827965996922093590) (lf 140203907735759)) (node (node (lf 14966841503) (lf 139650460008506) (lf 14966841503) (lf 14966841503)) (lf 69823216672799) (lf 1826911) (lf 7986798679)) (node (node (lf 3837174995301750325256) (lf 138554572243056) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 97926681079912863791333380) (lf 468429893160960036) (lf 3195139))) (node (node (node (lf 1302663) (lf 15301927012) (lf 1302663) (lf 1302663)) (lf 3959840803) (lf 6376005711) (lf 68726792478797)) (node (node (lf 7969822186296669536392) (lf 11274977320) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4501284810151336230938) (lf 6510288921) (lf 62129856946281)) (node (node (lf 8265006124671624773776) (lf 125357748158536) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551833775) (lf 140202833862863) (lf 8255266875)) (node (lf 8560118009301034123400) (lf 113812943986883) (lf 57731273252903) (lf 3277079)))) (node (node (node (node (lf 172037) (lf 1106053) (lf 172037) (lf 172037)) (lf 15906218155) (lf 128107668906183) (lf 7047274569)) (node (node (lf 10403111059) (lf 12886089792) (lf 10403111059) (lf 10403111059)) (lf 4353683833214512447510) (lf 101553901283135817486237712) (lf 139104396091565)) (node (node (lf 10805813403) (lf 128654940913716) (lf 10805813403) (lf 10805813403)) (lf 106115557187765) (lf 1810525) (lf 132506789224625)) (node (node (lf 125906229469349) (lf 16107044950) (lf 125906229469349) (lf 125906229469349)) (lf 106115691323553) (lf 123710025179297) (lf 572022031244836926))) (node (node (node (lf 79790579942186610048679940) (lf 14630821978) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040468655) (lf 120410416455883) (lf 132506789404873)) (node (node (lf 84022336846697872777953286) (lf 15704662122) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 31339772715033) (lf 5704933395) (lf 69826438324327)) (node (node (lf 4228112407) (lf 139650191573046) (lf 4228112407) (lf 4228112407)) (lf 9298023808194401697948) (lf 123709890977997) (lf 549504032302579762)) (node (node (lf 127005338443943) (lf 126459138850916) (lf 127005338443943) (lf 127005338443943)) (lf 9445602263833815416992) (lf 9445746396616225063072) (lf 141304358904001))) (node (node (node (lf 1679493) (lf 12080701492) (lf 1679493) (lf 1679493)) (lf 132503030849705) (lf 13758980293) (lf 131407411765419)) (node (node (lf 84122774184073) (lf 123155503644696) (lf 84122774184073) (lf 84122774184073)) (lf 106115288719529) (lf 48934106603593) (lf 131407411994799)) (node (node (lf 88521357631641) (lf 119859653066816) (lf 88521357631641) (lf 88521357631641)) (lf 106115691405471) (lf 69825498701911) (lf 7919697976)) (node (lf 128104447402149) (lf 125907840344261) (lf 130307766132901) (lf 3211529))) (node (node (node (lf 1695903) (lf 15704580202) (lf 1695903) (lf 1695903)) (lf 31339638579221) (lf 7449862223) (lf 68727060930605)) (node (node (lf 50031738707987) (lf 125355600674856) (lf 50031738707987) (lf 50031738707987)) (lf 105015911211163) (lf 15034163400) (lf 508967238012370992)) (node (node (lf 11476967587) (lf 138551887888456) (lf 11476967587) (lf 11476967587)) (lf 9371810785588751548574) (lf 1144037465621479630) (lf 68727664902204)) (node (lf 129204361732267) (lf 927851487757353094) (lf 4353900032388126785574) (lf 3178801))))) (node (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (lf 129204361715875) (lf 57729259987013) (lf 130857454854342)) (node (node (lf 401425) (lf 17046757502) (lf 401425) (lf 401425)) (lf 252230719546621972) (lf 13893198023) (lf 132507057873101)) (node (node (lf 120409073885339) (lf 139649252048936) (lf 120409073885339) (lf 120409073885339)) (lf 104466155389082) (lf 4501428942933745877018) (lf 132507192074449)) (node (node (lf 55528894275619) (lf 15301640276) (lf 55528894275619) (lf 55528894275619)) (lf 35738356260921) (lf 1843297) (lf 17249050845))) (node (node (node (lf 1351813) (lf 12080021509) (lf 1351813) (lf 1351813)) (lf 15906218149) (lf 128107668906181) (lf 62129454227497)) (node (node (lf 46732801187861) (lf 704529) (lf 46732801187861) (lf 46732801187861)) (lf 104465954168998) (lf 132505178595529) (lf 8855504637150434525356)) (node (node (lf 12684894365) (lf 105565330604086) (lf 12684894365) (lf 12684894365)) (lf 103916399665309) (lf 51133398294557) (lf 9445818464106941382832)) (node (node (lf 8412526040113757855876) (lf 126458467762266) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 141300197728441) (lf 141302345474265) (lf 140203773386943))) (node (node (node (lf 7379454313395251101828) (lf 15435874309) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452263) (lf 120410416439491) (lf 128108474212521)) (node (node (lf 100615985488019) (lf 17046683665) (lf 100615985488019) (lf 100615985488019)) (lf 4362543157) (lf 48933972254741) (lf 132507192090855)) (node (node (lf 12819112095) (lf 119859250413626) (lf 12819112095) (lf 12819112095)) (lf 35738356244535) (lf 139103322218701) (lf 1040503)) (node (node (lf 127005875364007) (lf 128658296356966) (lf 127005875364007) (lf 127005875364007)) (lf 13624713411) (lf 7181459523) (lf 141303419248833))) (node (node (node (lf 253969) (lf 688135) (lf 253969) (lf 253969)) (lf 132504104607913) (lf 15906513101) (lf 130857655943338)) (node (node (lf 119307280507017) (lf 138548666662936) (lf 119307280507017) (lf 119307280507017)) (lf 101716973658265) (lf 5973401625) (lf 9372026984762366017742)) (node (node (lf 123708011454623) (lf 131954281152576) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117039) (lf 69825364451407) (lf 8389615723)) (node (lf 128105521160359) (lf 1026932878649892996) (lf 15906676901) (lf 3260685)))) (node (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (lf 1053937981860438178) (lf 3837319128084159971336) (lf 130857387475110)) (node (node (lf 1450129) (lf 11275477032) (lf 1450129) (lf 1450129)) (lf 12148056213) (lf 16040714439) (lf 130307900350637)) (node (node (lf 120409073868947) (lf 109963242962996) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860085) (lf 122610245001371) (lf 141303419347177)) (node (node (lf 95119098552483) (lf 16912449620) (lf 95119098552483) (lf 95119098552483)) (lf 292768064666533920) (lf 436900846807679008) (lf 16980484285))) (node (node (node (lf 319495) (lf 12483338298) (lf 319495) (lf 319495)) (lf 4228259887) (lf 7969930299079227113608) (lf 7584161865)) (node (node (lf 99516339658901) (lf 15033171985) (lf 99516339658901) (lf 99516339658901)) (lf 104465886920854) (lf 132506252353741) (lf 1957999)) (node (node (lf 14832607389) (lf 119858981978166) (lf 14832607389) (lf 14832607389)) (lf 106115557138605) (lf 68725987057749) (lf 974931)) (node (node (lf 56628540137507) (lf 139652607492186) (lf 56628540137507) (lf 56628540137507)) (lf 106115288670369) (lf 141302345441441) (lf 1153061708313116862))) (node (node (node (lf 630813) (lf 16107217008) (lf 630813) (lf 630813)) (lf 62126769446953) (lf 981897982156300482) (lf 1049465172316979368)) (node (node (lf 819742003734659206) (lf 100065759117336) (lf 819742003734659206) (lf 819742003734659206)) (lf 35737953443865) (lf 52232775721031) (lf 140203907735783)) (node (node (lf 14966579355) (lf 128655343566906) (lf 14966579355) (lf 14966579355)) (lf 69823216705583) (lf 1135030266232520860) (lf 8523800679)) (node (node (lf 1384489) (lf 131957099724906) (lf 1384489) (lf 1384489)) (lf 55531042021443) (lf 57731139018789) (lf 1157564758318907584))) (node (node (node (lf 1302673) (lf 14630838362) (lf 1302673) (lf 1302673)) (lf 3691421747) (lf 8707854109071898132676) (lf 68726792478821)) (node (node (lf 6789122479188201341064) (lf 102265856147496) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 864792845361676440) (lf 5973385241) (lf 9372026984762097385646)) (node (node (lf 123708011454617) (lf 13422477384) (lf 123708011454617) (lf 123708011454617)) (lf 140200551866551) (lf 123710025195727) (lf 8523833435)) (node (lf 8560118009301034123428) (lf 56630687948871) (lf 61029942616163) (lf 3260687)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (lf 11879686315) (lf 119311039013063) (lf 57731273498697)) (node (node (lf 5570224147) (lf 12215001142) (lf 5570224147) (lf 5570224147)) (lf 31339772698647) (lf 62128917192783) (lf 132507057823949)) (node (node (lf 1286173) (lf 123157382692916) (lf 1286173) (lf 1286173)) (lf 68723570810925) (lf 999920078253801626) (lf 132507057660081)) (node (node (lf 125905692565667) (lf 15301640278) (lf 125905692565667) (lf 125905692565667)) (lf 141300197744829) (lf 141302345490653) (lf 572024230805094494))) (node (node (node (lf 1368199) (lf 1089620) (lf 1368199) (lf 1368199)) (lf 11879702699) (lf 8560262142083443753096) (lf 132506789404901)) (node (node (lf 1237015) (lf 15435874321) (lf 1237015) (lf 1237015)) (lf 3825655861) (lf 8855446076609906966672) (lf 62129856897071)) (node (node (lf 4228128799) (lf 128655075131446) (lf 4228128799) (lf 4228128799)) (lf 139101174472861) (lf 68725718556749) (lf 1007667)) (node (node (lf 100616656707747) (lf 131956428636256) (lf 100616656707747) (lf 100616656707747)) (lf 9445602264933595545760) (lf 9445746397716005191840) (lf 141304359002337))) (node (node (node (lf 1679505) (lf 10201653272) (lf 1679505) (lf 1679505)) (lf 106114751783085) (lf 6241787981) (lf 131407546245323)) (node (node (lf 3246879176145877778452) (lf 10201235480) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 106115288719541) (lf 4353854988144777674774) (lf 140203907735727)) (node (node (lf 1318945) (lf 109964048269376) (lf 1318945) (lf 1318945)) (lf 96111964126363120197550110) (lf 53332690034775) (lf 7986798647)) (node (node (lf 97318121824421) (lf 139654083887216) (lf 97318121824421) (lf 97318121824421)) (lf 112713432342723) (lf 486445941139210276) (lf 3219847))) (node (node (node (lf 1433735) (lf 15435874311) (lf 1433735) (lf 1433735)) (lf 3959840787) (lf 5302214727) (lf 68726792478765)) (node (node (lf 7969822190145161576584) (lf 11274993704) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105016045559979) (lf 5973286937) (lf 62129856913457)) (node (node (lf 8265006124671490523280) (lf 126457259802696) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200551833759) (lf 140202833862815) (lf 8255135803)) (node (lf 8560118009301034107016) (lf 127007083520195) (lf 61029808365607) (lf 3277089)))) (node (node (node (node (lf 303109) (lf 1187973) (lf 303109) (lf 303109)) (lf 11879686309) (lf 119310502125705) (lf 7047274537)) (node (node (lf 84672462880915) (lf 13422362641) (lf 84672462880915) (lf 84672462880915)) (lf 4353710855362368028694) (lf 101553901350691461298487312) (lf 139104127590605)) (node (node (lf 10537361557) (lf 131953475846196) (lf 10537361557) (lf 10537361557)) (lf 106115557187757) (lf 53332555817045) (lf 9445818464107210014928)) (node (node (lf 6641602578041397330052) (lf 16912449622) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197744817) (lf 141302345490641) (lf 4686022498755334094910))) (node (node (node (lf 79791760605864921497911300) (lf 15033171973) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11745452199) (lf 129206509478091) (lf 132506789404841)) (node (node (lf 84023517438318590189256710) (lf 16107044881) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3825655849) (lf 6107619411) (lf 69826438324303)) (node (node (lf 6375596055) (lf 105565599039546) (lf 6375596055) (lf 6375596055)) (lf 9298023808194401632412) (lf 139103322218715) (lf 2072805)) (node (node (lf 127005875314855) (lf 128658162139236) (lf 127005875314855) (lf 127005875314855)) (lf 1597507) (lf 6913040483) (lf 141304358772929))) (node (node (node (lf 1417373) (lf 12214919222) (lf 1417373) (lf 1417373)) (lf 132504104607919) (lf 14832738507) (lf 130857723322570)) (node (node (lf 119307280507029) (lf 125354526933016) (lf 119307280507029) (lf 119307280507029)) (lf 106115288719513) (lf 5973401685) (lf 140203773485263)) (node (node (lf 106113677910173) (lf 123158187999296) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117051) (lf 69825498701903) (lf 7919566904)) (node (lf 101716705222823) (lf 918844288368394372) (lf 15638241477) (lf 3227913))) (node (node (node (lf 1695919) (lf 16107044871) (lf 1695919) (lf 1695919)) (lf 33538930286613) (lf 14027448523) (lf 68726792429645)) (node (node (lf 102815008792731) (lf 126455112319016) (lf 102815008792731) (lf 102815008792731)) (lf 104466222637226) (lf 15034163352) (lf 141303419363565)) (node (node (lf 11476983971) (lf 139651399532616) (lf 11476983971) (lf 11476983971)) (lf 9371810785588751483038) (lf 1008928926708908190) (lf 68727664771132)) (node (lf 102815948431523) (lf 1035941177416278150) (lf 4353927054535982366758) (lf 3277117))))) (node (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (lf 129205167055019) (lf 48933703852103) (lf 130857454854310)) (node (node (lf 663569) (lf 10200743953) (lf 663569) (lf 663569)) (lf 12685090997) (lf 14966972619) (lf 132507057873069)) (node (node (lf 102815008776339) (lf 100067638165556) (lf 102815008776339) (lf 102815008776339)) (lf 1548349) (lf 122610379350219) (lf 132507192074417)) (node (node (lf 55528357437477) (lf 15435874388) (lf 55528357437477) (lf 55528357437477)) (lf 35738356228129) (lf 53332690018385) (lf 17249050813))) (node (node (node (lf 1613957) (lf 12080685108) (lf 1613957) (lf 1613957)) (lf 15906349229) (lf 128106595131529) (lf 7047258185)) (node (node (lf 86321931657363) (lf 1187926) (lf 86321931657363) (lf 86321931657363)) (lf 104465954168982) (lf 132506252353743) (lf 9298240007368015970476)) (node (node (lf 14832378013) (lf 109963377180726) (lf 14832378013) (lf 14832378013)) (lf 139100906021045) (lf 68725718605901) (lf 9445818463007429755056)) (node (node (lf 1368103) (lf 128657491050586) (lf 1368103) (lf 1368103)) (lf 106115557105825) (lf 141302345474257) (lf 140754603065566))) (node (node (node (lf 237585) (lf 15436128358) (lf 237585) (lf 237585)) (lf 16040583343) (lf 129206509461699) (lf 132506789159081)) (node (node (lf 6715326495144419672198) (lf 17046839422) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339638497305) (lf 414379549934633028) (lf 140203907735787)) (node (node (lf 14966595743) (lf 123157785346106) (lf 14966595743) (lf 14966595743)) (lf 69823350956091) (lf 139103322218653) (lf 974951)) (node (node (lf 6715398561535624495238) (lf 131956831289446) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13624729795) (lf 7181459491) (lf 1157564759124345056))) (node (node (node (lf 385041) (lf 1106004) (lf 385041) (lf 385041)) (lf 7084346957107568115856) (lf 14832738501) (lf 1941613)) (node (node (lf 119309428007063) (lf 139648178307096) (lf 119309428007063) (lf 119309428007063)) (lf 106115288604825) (lf 6510288981) (lf 9372026984762366017710)) (node (node (lf 106113677893785) (lf 138551351017536) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117023) (lf 69825364451359) (lf 8389615707)) (node (lf 128105521160357) (lf 1630279) (lf 15369543845) (lf 3162383)))) (node (node (node (node (lf 1597575) (lf 3277145) (lf 1597575) (lf 1597575)) (lf 1053944579064430763) (lf 3837319128084159954952) (lf 1908841)) (node (node (lf 1712273) (lf 12080021521) (lf 1712273) (lf 1712273)) (lf 846777897163456660) (lf 16040845519) (lf 139104127639757)) (node (node (lf 837756402579759250) (lf 12080283700) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860077) (lf 122060556427466) (lf 132507057856721)) (node (node (lf 99517145063587) (lf 17046683732) (lf 99517145063587) (lf 99517145063587)) (lf 292768064398032928) (lf 436899747296051232) (lf 16980353213))) (node (node (node (lf 581639) (lf 12885991488) (lf 581639) (lf 581639)) (lf 4228243495) (lf 8560226109437932765320) (lf 7584161833)) (node (node (lf 702645114753925252) (lf 15033573472) (lf 702645114753925252) (lf 702645114753925252)) (lf 1515577) (lf 132506252353737) (lf 62129856929895)) (node (node (lf 8117414157133615939732) (lf 123157516910646) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557138589) (lf 53332555767837) (lf 974899)) (node (node (lf 56628540203047) (lf 125359358771296) (lf 56628540203047) (lf 56628540203047)) (lf 141300197630113) (lf 141302345375905) (lf 1153061708313116862))) (node (node (node (lf 9887797121271134814212) (lf 16912449541) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 91880723694654925561987088) (lf 1053955576194228418) (lf 1080992019110232232)) (node (node (lf 1253401) (lf 102264782405656) (lf 1253401) (lf 1253401)) (lf 4362543145) (lf 4353854988144777773126) (lf 132507192058063)) (node (node (lf 12819095703) (lf 131953878499386) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 1135028616763637916) (lf 8523800663)) (node (node (lf 31338833174565) (lf 138554169589866) (lf 31338833174565) (lf 31338833174565)) (lf 55531042054213) (lf 486445941139456068) (lf 1157563658807279808))) (node (node (node (lf 1433745) (lf 15033491552) (lf 1433745) (lf 1433745)) (lf 3959857203) (lf 1695823) (lf 59930565189709)) (node (node (lf 7969714099905612644488) (lf 105564391079976) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 6510288969) (lf 9372022478413690945710)) (node (node (lf 7084274890716363292816) (lf 119860189937736) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200551866543) (lf 140202833862875) (lf 8523833403)) (node (lf 8560081976655523119240) (lf 98530627489893313900199942) (lf 57731273482311) (lf 3326223)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611234469) (lf 128107132035271) (lf 57731273498665)) (node (node (lf 10134659219) (lf 12483436602) (lf 10134659219) (lf 10134659219)) (lf 4353710855362368127014) (lf 62128917192777) (lf 132507057823917)) (node (node (lf 6241394717) (lf 125356405981236) (lf 6241394717) (lf 6241394717)) (lf 68723570810909) (lf 120960977551514) (lf 141303419314385)) (node (node (lf 99517413531813) (lf 15435874390) (lf 99517413531813) (lf 99517413531813)) (lf 106115691389089) (lf 123710025212065) (lf 572024230805094462))) (node (node (node (lf 1630343) (lf 704517) (lf 1630343) (lf 1630343)) (lf 11879702695) (lf 1663051) (lf 128108608659657)) (node (node (lf 30238247673875) (lf 15436226662) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558553) (lf 5839167571) (lf 69826572574799)) (node (node (lf 6375612447) (lf 131953610063926) (lf 6375612447) (lf 6375612447)) (lf 7084401006900703232156) (lf 68725718556701) (lf 811059)) (node (node (lf 127004935774371) (lf 138553498501216) (lf 127004935774371) (lf 127004935774371)) (lf 9445602264933595480224) (lf 9445746397716005126304) (lf 141304359002305))) (node (node (node (lf 1286277) (lf 11274616839) (lf 1286277) (lf 1286277)) (lf 132503030849709) (lf 6241755205) (lf 131407546245291)) (node (node (lf 3246879172297385738248) (lf 10201251864) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 101717107974313) (lf 1777753) (lf 140203773485287)) (node (node (lf 53330676293657) (lf 12885590080) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405495) (lf 53332690034767) (lf 7986667575)) (node (node (lf 101716168335525) (lf 139654889193596) (lf 101716168335525) (lf 101716168335525)) (lf 125907571876035) (lf 15906709733) (lf 3326211))) (node (node (node (lf 1695879) (lf 15436144742) (lf 1695879) (lf 1695879)) (lf 1482805) (lf 6375989319) (lf 68727060930661)) (node (node (lf 7969822190145161560200) (lf 119858042454056) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105016045559963) (lf 103971162662587912732344344) (lf 508967238281003088)) (node (node (lf 6644097059) (lf 128656283091016) (lf 6644097059) (lf 6644097059)) (lf 7084410014100092207262) (lf 140202699612367) (lf 2072701)) (node (lf 1400875) (lf 127007486189767) (lf 4353927054535982596166) (lf 3326241)))) (node (node (node (node (lf 565253) (lf 10201636888) (lf 565253) (lf 565253)) (lf 12685025453) (lf 119311039013061) (lf 57731273269289)) (node (node (lf 1220629) (lf 13422960712) (lf 1220629) (lf 1220629)) (lf 105015777091751) (lf 114912858317001) (lf 139104127590573)) (node (node (lf 12684861595) (lf 138550545711156) (lf 12684861595) (lf 12684861595)) (lf 106115557187741) (lf 68725987057755) (lf 9445818464107210014896)) (node (node (lf 8412490009117514285188) (lf 17046683734) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197744801) (lf 123710025113761) (lf 141304358887647))) (node (node (node (lf 110512261243017) (lf 15033475168) (lf 110512261243017) (lf 110512261243017)) (lf 12819226795) (lf 120410282221763) (lf 128108608430249)) (node (node (lf 87421443301523) (lf 16107315312) (lf 87421443301523) (lf 87421443301523)) (lf 3825655833) (lf 5839151171) (lf 69826438324271)) (node (node (lf 6375858207) (lf 109963645616186) (lf 6375858207) (lf 6375858207)) (lf 9298010295745849426076) (lf 123709890977949) (lf 2072757)) (node (node (lf 100617059360931) (lf 131956697071716) (lf 100617059360931) (lf 100617059360931)) (lf 4765294659) (lf 7181475939) (lf 141304224686305))) (node (node (node (lf 1679517) (lf 12483354682) (lf 1679517) (lf 1679517)) (lf 106114751766697) (lf 15906480331) (lf 130857723322538)) (node (node (lf 88520954929289) (lf 126454038577176) (lf 88520954929289) (lf 88520954929289)) (lf 101717107875993) (lf 48934106603545) (lf 140203773485231)) (node (node (lf 123705863954589) (lf 125357211287616) (lf 123705863954589) (lf 123705863954589)) (lf 106115691372719) (lf 69825498701855) (lf 64878166081592)) (node (lf 97318121824393) (lf 8412634141899923931268) (lf 15638241445) (lf 3178765))) (node (node (node (lf 927837191354318982) (lf 16107233392) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339638464533) (lf 14027448519) (lf 68726792429613)) (node (node (lf 120407194837147) (lf 128654135607336) (lf 120407194837147) (lf 120407194837147)) (lf 104466222637210) (lf 14564262040) (lf 132507192107217)) (node (node (lf 93469629776035) (lf 704596) (lf 93469629776035) (lf 93469629776035)) (lf 9371810785588483047582) (lf 1144037465621479582) (lf 563017030879117372)) (node (lf 129204227498147) (lf 1035941177349128326) (lf 131407277777063) (lf 3277119))))))
set_option maxRecDepth 524288 in
private def p2437894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a6e2b187989533007c00d8a97896e132a54ac30b0ef91a7e34f806295271b343d44a91837a0aa2547c35d14392a362ac879895170b541534a89895e16e2543c26507752a162258518950709940f94a818d9a1e9a53fc33300c529f616b82a894f70b8453cc19b03d929de28f877c94eb16f42e947f9902a1fe22b0c753097a15841f684ce94e70b545374a718d9a1c92537c331077529b6137830d050129ae1e785d294d316f42e84a678ee212e439d49ff891a27fa532c6e3091a01fa531c2090cc9295e367807e94a71b143324a0d8e8a1e5a4ffc24700fd1e0e3c189b30eca1dac4db89b9141a294c4ff87a694a71e0c4d9877113421dac4dc886f115e294c1b78a0d0eca26dc4ff87a8947f117c28b4a27835617e2506c78313661d944db876b137228343d2886f115e1dc44d08a5304820bf4190895d0daa26d43718a3f13612836506878313661dac4dc8771134222bc4378a5714c6289a52bca0d0f0626cc3b889a114ae298e244850e947f1e0c4d98765136e0c9c51f891494af1e0c4d9876b13721d944db87ab0f6e257452b87b3136a28343b889a10a261e0c4d98765136e0c9c48a82c50ed626e43b889a1115e21bc085807f0dc629764fe89b094af1e0c4d98771134222bc43782fd05fe0904085807e944f0dc41b7807e941b1e0c4d98765136e1dc44d08541115e20fc2a18063065221bc51382fd05fe07e40858a0c944f1e0c4d98771134222bc3b589b910de0d741b8836d06de257403f892f14a61d944db873d144e26ba51ec6d3146f1ecc3d34a278eca26dc3b589b90e52289c3d98a291369289e3b589b90f4e1b4c4da8765136e1ca452b4a0b9416000a506ca0d00fd27de07e82fe8f071e0c4dc89f713251e0e52e89b70f0628dc1038209040222bc437883f0eda28f44d0844b0892110c00b807f00c604342a18a6093ef29744db8a2706ba27da513ca370f0629744db865b144e1ea252ec783146e081c1048201115e21bc41f87630ece26e44d0844b0892110c00b807f00c629740868371025a0bfa530c2ff14bf054c2894a5d8f0628dc1038209115e21bc41f87630ece26e44d0844b14a6005c52dc10d0a2529261ad82fe948b02e414c4a3b83560a5a519c0b909a11e0e51b8207040222bc437883f148a1e0c4dc87630eda26dc4d0810b020a01fc34880630cba1504247850e8f07291451b8207040222bc437883f0f0626dc3b389a1021604145298a3b00c6143c507c46b0cb91e0e51b8a4505f6283c3c187a8941f283c51b8a330cae27fc3c84a0f946e291417d88af10de292451d814d141d2926457883f02421a4432e4a45946622bc4378a450a3226843b68767137229244db4a59857227f252ac37105fd292617f837114761e9c3c1c7830cb929165198a37040e08043948a4513421db43b389b9136e292432e86890d0626bc4da8a5506da0d74497895d14af1cfc48a82b113f1295651982fe94931e9417f4a45915e21bc41f851714a626e43b189b7148a150c0314a33946e081c457886f05f229244dc8a33136e1d9c4d0851914a715e42bb807e946729244dc8a3705ea1ca4190832712ba245452789b50e7a28cc4d74a51858a1d6a527c7b3149b1b1c3d447d18006062c3e84a49946e0be410088af107e1d8c3b689b713420cac0318a458a82145a521c54100c528de51b830310de22bc52189b9149228ec332865f146e20fc52289b70ece2684224807f14970dbc1824a49948626e451b8371060929161958690948728dc457883f0ec626dc5218303147b1d8c4db832b1479290e331869106560c0a51bc8af10de20fc521811f146e042c5208a3b13721d8c51e89b70d22198a520c65f0cca089c22f8062946f290c08f88af107e26845208767146d290e457886f107e2924085810505fa290c32f86650d2211244db807f0ec62912524c72913421db43b389b9136e0bf4521836d06ba197c497895d0d061a2415c89b513f226ba523c24302fd29161b789b89487052c457886f107e091c03f86dd091226e433187630eda26dc4d081050d2129064d08767136e1db44dc8321064e257448a865f0d8e1b5c4da89b1147f1ca416286190eb528f6457883f0ec61db44db89a10652110c0314a3b8dbe1b7403f4a398fd21f5602787d50fc128de34889b6946b1abc2fc4a33858a27e2518c44b0cc528be00187d1809e1f4440b87de945b18842e84a2b84360bf2514c2b913f1289e3db89f793ee2572512c4cf07ce0f22511c4d70eb11a46348868f00c528862248a1f8aee143a50ec31b05fd286e30c875894331d441a58796942f0c4c3bd4a158ea617da509c3f3142311141e44a0d8ed61dc44dc89a10aee283424485190a1e0bec507c7850f5528363d387b10f0a0bec2894a0b80d61f4c40c87e894131fa40354a0785721d6a502c2710e75280e1e2865c94031d2c3ac875d0c320ae44b249ff8f6a1edc4ae89f7132527f630c87470eb527ee0de860a93f318843ad49f793ea0b1439f891493eb1d244f9c9db0eb927c648c8619123927be162892493db24944f5c2cf11d527a64c386191315279e4f3899309de25b24f3c4e109c625c24f2c92709c624aa4f1c9e1124a0b1448349e1856a0ae448549df93be26ec30c89be93bf184c31089c693bb265427089ae93b7276c4bf84e11305276e27384dd13252766087800500c5) (q (ReplayFast.packedGroup 6 0x22ea5f7c6770ef12fb6046808b0f6e2d725f5c5c10bed125e24b84ef0b112fa6136828097730f9c5dc4be789de1d725b1c4f316c52f96309875a97c706245344be189ce1d625efc6210eb12ede3b58bb697bb199c2e74bdb89ce286a5ecc1570b152f5e051828497ab09b439d4bd383120a025e8c4ed0ebd29be046808b055e0ae4537889a94e713b45b14785811a022c539459180e201b43c285910b011e1602a80510f0a15442b7854e8f0b164445188a7115e136439e87850f1622cc3a48bcf96ca1d625b5c75316d52f0625b8bc0978f1d4c25b8b6a8b2316445e34bc98e4a1c9c3668693116e184c4594bc79146229c5e3851b1792222445384dd0e92023404487590eba183c15782cb05a622444468b7b03ea22dc0cd8b9b11652da6046808b055e0afc5b44bc989ba022c0448bc894671d5c5194bcd849a074a5e3c0b51146229c25b8553178d2f2e26e84b70e9213425e4cbc501dd2dc626f8b70978f1d2426e84d0978b027c5d74bc3849a1be25e0c3cf098d2efe3568720977b19b42e84bbb896e131a5dcc6ad0bed2ede3588794976b16fc33485d097670f2c2654bb18a5a1de25d7c4b709912dee0468089055e0afc5bd4bad8c421d825d5c4b70e752ea60e1860c974f14742644ba5889e14625d1c08d0112183c31481f511192e8635d85f6973f156c3ca4b9d8a5a13225cdc7470c261d625ccc6bb0bf12e5e16a83ba972b0abc3ae4b938eca2e46336877a8cdf16fc33783d10b9d2e3e2df86690c42173a3e9c8190fa528e651c806a971b125c37b4b8b84da0a625c2c08d01160b1415a8b69113529c63a3875e8b4b135c2d2873f0e7a22444598b8511360b1453888b717131d1c309875e96fb069c2fc4a718e7e2244162873d11662e243078621117e2df4047808d0f6629c25c4c73f11220b143b047df8fbe013a5b2c08f011a183c3108b64970b2e142d24b878aa616da5c2c4d70e7a22cc39f8891011a02245bc860f0c52184c44688b7169e22545c0c2b515552df657888c68b4b16944514b6d811a022c15782b507620d5c44a45a58b4a22bc45d88c30eca135c047808d011201c4037852d16da1d044488b5b11362df4463874516f21d7430782af056a0b2444a888d03ea2d3c2f288b70dde186439088be96fb22ec46185a5115e14b45b6874111221d9426b88a717022df45c1c3070ef92e061ae889716ff0c343be4b7d811a022c1d882af15392dee0f981bd11292de63b08759058a0ad416487450e8e226c44a888d118e22dc5bbc36316eb06f45a44b738cda1de25b8c4b716df028c2644b6d918622ec459866d0b4a22bc29687650ef116962d288a696cf189c5aa45a596ce1d044488b6d0b4a1d2426b8b6f113e18b445f87c511360b143ae4b6f96ce1d04448874909ae2dca5b3cb6d0b4a1d2426b88b30c4e188444f88bf09f21f14444889b16c70b443ae45a5914e2dbc5b1874111221694047808b0b6e154c45d88c30eca135c3a48b67118e2dc444f8b7389f22bd44444b718c1e023c046862d117e2c543924b6796de228c2d2808f011616dc461856f1156148c5b34b6f914e2db626b8ad096d70fa426745a589ae0154028851b0aa21694453874916ce1d625b4cb5d11292d9e45d88c30eca023c046860f0ef2199c3358b658e4e22fa5b1c60f011a22cc59f8b618c4222fa5afc6670ef12d761b183b896b70c4c3be4b5981460a0a5abc66b0ef12d561e785ce96a719b42e7433b878a116c1f143398676017419c4b518ec61df2567c4ad159d2d3e16d8b4d837a07ca53fc33514fd2d2e36881c10c0d2d2616d82a4968f05ac2a385b4968b11ac03185470d512d0e23383dc967b119c1f14631967a18c4478862512e518c6318862311f52d063688724967f014c02a808f0d521c9a59ec9bf12f218ac4804b3b8286053c1db4a438a86290a59cc48908fa1c9259bc3650f5f1b543d74b358da612943924b3386c61eaa598c2e702da03d2597c4f90b712cb61fb860494af1b4452b4b2b8c76181a594c4e315a12c9e13283b2964b0b1454e4b2383e608ec3034b218eda1ffa54cc83309ba2a6258fc747163b186c3ac4b1b8ede1e6258cc60f0eb12c5e307875a962b1ab43ca4b1389ae1d82588c74b0eb52c3e3198760961b069c14b4b0b86962afa584c4d70eb92c1e314875a960b069c3034b038c5e1d6a580c349052d1ffe3a883490f310d5603583550fda204c3ff4aff8ac62bf61a3879895f71d242e0861907d217da57cc6830a7a1e4257bc7290eb92bd6165875c95e71d143ac4af18e8a1d72577c2e115412bb61708a8695d718b43b047ef857e2aaa3ecc06b0fb21fba574c343157d2b9e1a1879894eb211453a88408d831d343604ae5821a0c12571c69500c52b8630e875a95bf090417e4add8e8a1e62360c6c10f292b6e3a2875a95b31acc3ca4ad786260e3256ac55b0f3529d600f801d14e92b4e34c872695a31d243ac4acf8d2a1c9a559c69915652b361b18a8a959716f42fb4ac987d22b1e2de85fa958b0d5c1534ac3837a181a560c36d05fd2afe2ad874f0f312af637087a6957706f453e4ab9848601fa55bc51f0b152ad62a9879495671a6c0314ab18d661e5a557c271052d2ab62a9879895571d2c3ae4aa982a60dfa553c32105fd2a9615383a505fd2a8e35b8794954309941dc4a9f864e0bfa54ec7490eb9) (ReplayFast.packedGroup 6 0x261c68f8d1d0e42348466481bb19f20bf2690c1f3007e32da68ec2651a39347e3a88d1a9a3b343c0dd8609083207ca688c1f9049127de3568ca10c1e219c451883513ee34444c34d1b855e34661738d1791aa3456279875c9a27059c65b4d1185fa081c68749f7992e262c3dd898f04ca3284307861313ee261264bc6ad1942183c43388a3106a325c12c83a91a0e263c35986b1130e26243168cf312d5343e303860519923312679c2fd04121814662c3f707ea33ca64bcca10de6325c1838321075626344fa8ca599aa263a4facc3312521ef457189f512fd325e3568c331252341c4c7875112fe325c17382e11949325e65086ad1a0e263c6878621130a18b44b58c3312521d4443383b10e8233140b6890f194e325a687cd070de232843e386211a1b1cf44c24d0b80fe34260a082fe9a0f1bc4650860f10ce228c4f4862d12d61ec4303860503760fdc03f8d05829a0bfa681c4bd12fd340625685b699ff1a14343806299fb080417e4ce399c625aa3f3c7e700d533ee157875e99f3086c1064beb87d22faa2c7c1550b1d33de29983170ef914c63bd8779062e0c54298804e846308cc118829699eb0d4c2afc55f0f31328661989290e963284651896a99e701fc67582fe9947328c4bf4cf18ac633be25e84ce99db04ac2d94ceb820e005a674c31b0e85339e3b28ce58cd61dea671c4ef0eb1338628f898099bf1c7c232872499bb1d044874cdb828e0ee266cc1550b19335e0b583b699ab1d8c3bd47d38fa6000a650cc33125232843a58cd3855e1d6a668c51f16ad27de3568867114620d435d89890d02197c1008721040e12ac252806313ee01fa655c20705f9327601f8c9d195532a615a875e994330cc494897f0eae328446a84e5057e1d7a650cc33125225fc3ab8ca9194200fc619892912fe1d5c41a8c9f193b13e40b680f7193a0ed2667c099023a02c2666c17b0345332e01f80ec999305f417e4cc78ece147c3bc4cc184da32d40fa4ca1994230cc494897f0eae32a265ec03f0869328665083a910ce25fc6198c2d019a052450e890f12521d5c6584ca1997a30cc4bf89290eae3284660898a9943219c619897f198e24a43ab88350de21f1c650803f09f205b407b83b1193b025c64e4cc7864233161d88c2d02860332661c3070ef533063e28c9e997b30cc494897f0eae32f265fc6d70f6132f63de8c9e96230ad458845c38d5a18120d6c755035a170c2fc4cbb914620d41838321063e0c74140898d00c606043b183db0ef6199c2f44cb984120bf265bc2ff195a0ec265ac1810501031e0a183ab018d32ce39f890f19630ad43ad4caf895e05ac6484cad8282046c0b84cab807e05b427c80f499531d64653c97f09ae276c27288d5007e2cc2652c90f11aa139457a4b1d89c62c72651c4e30eb1328646a84e50eb1327e4ed875898670b6c15281b503722b1443388a3106a30cc26b897f13b6138c272896b11aa030401f8c6d02da005c07b807f07e6128c21981e10762327618d831f0161326e3d487ab091e054403f4c99897a260264bcaf511a932563e284af0e49324e451883507720ec43e08307063e0c744c6877b00c6199c255872098670b6c15281bd130e1d1c0da81b9158a219c45188351866183c4f486130c3626144b58741121e2bd446a80c1007e31b400b807f07e60f5c252842e99231a8c3934c8f87e60f5c2184c8d860a0bf408f8a4095c70abc15a890f06360ec2351c69715c51a8635080610d45322e16282b512ae0d5c4944c898b7a1d3435985f8990f06f41524c85868e2492641c7490e9624aa640c9cb0e9e265a63fc1c305590dee1fb860a86f30dec03c837898fb0d4c2b5879898f712343904c7986d627fa63bc241041931d62a2854700c531ce1d2839505490cde02f8061066d31c60a9837c98df13645dd4be58e8e2f92636c36118d7030c1534c698eaa170439d4c67929a0c2c4b14c6588ca12c2631c5bd16a931862e085f898bf09c462ec75514752ae601a8ab898b71b541b787a898b31d5439d4c5784b61b543924c5586ea1eaa629c26f04da248a40bc5bd0b7e27123f3c8170fcd31461e2844e989f228c626c4dd0eb1312e3d887a706ba1f3a624c74917c11fce03580bb0fda204c3f94bed84de0a02537c7b7055e29bc5f68894988f0db41564c458ea6133a621c26d14892dce3b28b72973f1d8c5cf4c418ec61de261fc51b0ef130f62ad86b10ed61d3c3ca4c3b82ae0e3250cc76f143130e63b18b5a974b004c04d8ba4986f1dac3cb4bdb8e8e2f6a61ac6d70f4d30ce3a3875898630b9c1d84c2f879e22ca063c0c7185b026c17f4c2b8e9213843ac4a818f662a02614c4f50ec1309e3598a0c984b12f42aa84e1099d308e3168c2189d61d6260fc7bf0b7130762ac879498370d1c3cb4c1984de0a0a60bc5bf0ba129be1578b8514de22423f5c7eb00d53056316875898272c7445b4c1186861e723c2c2d1057e0b2c44d88950f0a22425b4cb6911352f26047808d0c1e2f22607c4bd09a13036356872298171aec3ca4c0986961e625bdc2d316f62232603c7b71665301625e855509a12d5e3b28b569807139c3ae4c01856a27f25ffc51b15292ff60c085d097f71d9c3be4bf98ece1de25fbcbf711192dfe3b48b7e97ef2d3c45b4bf585722aaa54ac76915292fce2728a9c97e31b3436388b70b82))) (q (ReplayFast.packedGroup 6 0x1d441fb863f0b861e6c59dc55b12fd1bce063835712520d744c783430de626144fa8b3b17231d444f4875a8de7031c1ae898f06861bcc59dc7c10f8a26343b1881913052b8e01f843290332afc4bf46f3930e031c1ae898f06ae24a4379898d0fc3184c3a88cb28de7031c1ae898f13161bae359834308471d8c506437b8ec61e5a063cca1018e25ac1bd82650c5a262a1bdc0c712d6328461989290e96189c4c289f506f60b9c40c88d486f7108c063896b19e6261c650862d13161b344c78c331252228c4338a570e960dec37983b307720c840b287e113190dee063896b194230cc4948627130a1d2c31689f513161f145f38982818f0dec063825904ca0c6c4878c33125209b418e88a3106a0c7c03183071922108c650860f172226141ed8ae3056a2cec24686eb0d16325a59dc3db0c16077c0ea8b3a9723031c132898b0c423282063c37b0636243c61980c705ce235449482b50e96330259dc5e908ca10ba063c0c707722cec1bd831b121e30cc49482b5106a031c64e816519692cee571898f06f630cc494874b0642263437987e095c70dec18d890f186624a415a874b018e3244211886711461b8c64d8ca686f7228c4338ca10c1e108c64880c715c62cec132898b0c42261412f825906f52cee12c86e100fe34143d54ae39146219c2118c91018e0edc5718c3312522e441578b3b1a152b8e3718ae29677219c4518a57167633da5c8c8a310ce108c64880c7076a0ecc12c8ae31942183c132898b0c42261412f837b90ce228c41a837a95c71b8403f81470f55031e64884230de630cc49480c7064226343a58ae3196e1eec3f0898e95c7031c650842319220c1c1d48321131a30cc49483ab15c62e444c2831b121e09b430787bd1976263a65bc98b131a0c1c3e386d719ce26225c8c62113161eec362898f13121d8c5c840c7986624a43a580c70f8a260c68d88a310ce32442118a5704ca0ec40b08cb6996b24a44338d0e818f3244650898b0c422614211860f10ce228c41a8cb50f7a342c063825904be0dee66282ff05fa33ac375820d036e0dea675c6570db208242f4807f07ae33aa685c2e7186624a4650898b0c4226144fa842310ce2b7c17f8d0b0dd601ec687c0cb19ed342e6488423186624a443388a30db201fc0a48cf6818f30cc49489f510ce0ec40b680c719ef1d2c653cca70eb932d6650898b0c42261467b88a310ce32842118c91131618844c28d0b196a09644c187b70dc21b5c4c6807f13120bfc0858cd1130133160c881d5198a182a685c983186624a4650898b0c4226144fa874b1a3132d61d88cb519ef1cf43e34cb58dc21b8c6854caf807e03da648cca10c1e228c41a898719ee32bc18f831d00c627a43098265095632444c24caf99ee30cc49489870eaa328430788a3106a27a43098265130a0ecc1db89f505ce23546578cb499ef1bcc65089e90f8226343e287bb131e30cc49489870eaa1f824fbc19903e9108e3798ca10c1e30cc49488a3106a108c4fb896b0f52263c3a8862d0c4e262c4c282650e3e1a4c351898d063e0edc0b587e099e7186c6504c938ac61e524fbc4230de630cc494883519260c6c190890f131a27dc1d087a9131e1d4415a897f0fc2327465288d493ef324c190898d186624a418e88a3106a0c7c03184230de63284307886719be262c4fb87a9131e1d4431089850fc20f6c3038605037606dc1fb83f500fe005c0b2810707720c140eb820d0d1617a2649cca10c1e219c45188351926099467989f69927108c650860f186624a443388a3106a1d2c6798c92998325fc652c4e50eb9324e1d982af076e183c4c389e90c26325438f8985194a260a211cca1084609944c58c930c5a25aa649c83510ce32843078c9308460ea467b4c93884609944fbc9e919411f863f089828847328461989290e96108c4b5862d0c4e262c4c287c5130613bc69049f5856a3372211cc331252328430788a3106a27d44c7842306360c8418f83a507560c74487898d15c6018c3b18c931a1e263c4c68763060e183c4c58621130a27dc1ed83070d1617a430381d91981343e30788a3106a261c4f486130956261435187209a0f13cc57a44238846328441a88670c1e33de4518cf38c0e06ec6874cb59a2a260a211cc3312521d2c65089e90f8a260c68d8c33125232844c38613130a1d0448782b50762260c4f4874b0c1e228c41a8ca50e4212ac2114ca5914620d435181671a2d108e1d88721084606646898062884707d421185e893eb1eec4c58d07075627d264bccb50bd127de67289888fc32e7c4bf46f39942183c43388a3106a1ab43f086f304ca097c4c589e90c5a18843d4896b130a263c358898913ee0c7c03183db0d1617a40ea860693ef096467947e982360ed2379cca10fc21ab430787e9063e228c41a831d00c6337c4c586f30642263418387a91949206627a875c8fd31f841d982e711aa0abc5f9897e8fc332843078c331252325c4c582650f761f043e2898f131a260c3a8876313ee0e941d58ae30fc22f9c4b547e18d5a324a298c76319ee1af403587e910321f8468e853093ef328464b898b13ee189c4c287c5130613bc3dd898f186624a43a88d218e82243c68fc2b50eb9347633a8673009d27de4b58c9713161f144c187bb131e09943568ca10c1e30cc4948867114620d44fb89890d76) (q (ReplayFast.packedGroup 6 0x122c1ff4d198ece1d944d34b998b821d345cc4d17868e0d2c4924c858f3215fc6424d0b9a1634564e8866d1385344e2bf8937176e24d2687c14d021d342e4e88ccd13852d4e40b8b5299ef24f43ff892299eb21644008ccd8b7e173a604cccd139a19b44df457f8ea230222bdc57f00f615ea679c7030e1a1972675c7690ec6254a671c1510191333e0a880cc808702240214ccd8cd619dc4de4cc5935e13cc46e4cb5996a264c27288da99831d9c3b48944997709a41108cb7842a197a65ac4e109e6235a659c85f09c2219a656c7ed0a3e217a652c915191713844884bd380be043a58ec037006a1832536c65d04361aaa43bc17b10ed22160c48a6c910709bc43fc2c117a521ee22583c88437197410d866490ef085c0ce4873830e29a2436c747163921ae26d8bc6802f213400b4867907221aa431c83510cd2186417886090bb20ac42e485190a221b242fc83f10c5216e429885e90b3212c42d48559062216241dc82710a9205640f88149027211c4094801908620023fbc8230fed1fc641687f08fdb20ec3f6486f86ae2a9a03fc81d00fd00c60108030903700946524045846a322a021c021008901060108040807b00840214029810200a201dc081007900a6014803a807b00a401e407f903601fa007c00f00fd0036006807e8017002c03f401790fe005a435c86b002d219e433801690c3218400b485d90ba005a436c883002d218e437801690bf221400b485b90f6005a42cc863002d215642d8016902b215400b481390ee005a400c873002d1fde42c80168fe3217c00b47ed90da005a03ac075002d01ce0398016806f00dc00b4035806a005a018c031002d01de03b8016806700cc00b40039002000a3f2c8010fed01ae409806a8faf204c3eb47e3902a1fc23eec8150fb901ae3f6806a809f1f8c02747d78fca013a001c7d70005325e15f8c96994f1d3c3ac4a678b7e299a631c61518c52f461658bd099131d4467a4c7d8ea231f25cfc74f173d2cfe0468b3e96171dbc5854afb8d5e2bea552c36d154931e63088c8898db00dc63c4be385ba31b25e4c61717c52e163d98bc8966f1eec59b4b478f862d1a592c2af170929962708b2484a300dc53240bd805602f2127c08504a1056604181588363021412740bb805602ea016c02d03610fbe01783ee87e300bc1f843d3803e0f4a24cc087093100ee00c803a893b021c24e449b810e126a01ec0190079329610b8ccc991702346454c65811e31925a1c02716852cf60138b3c87ff00dc1ff43fb806e0fea1fec03707f90f8601383e0808b00c402244b1811e12c225ac08f096912ce04784b2815f008c05740b1804602c2134c08d04d1099e046826682df022c0b74041806201020bac08b02e9010e018804282e3022c0b849ff806e27fa064c0330191032e01980ca838f00d40e340cd806603321eec02707b902ce01180b284d7023413541a5804a06920b9c08b02e5072e01a81ca839300d40e443e3804e0f8a1efc02707bd0f9601383e4834700940d1419f804a067a0d0c02503410676012819c9947022c6564c9d8046333a628c45b18a10cee013833a992f1d2c6524c8b842a09aa52bc12d0aa2206603083408f3700fc07a46f38892198a375c763157d170e1a18796818f031c43388a306b20d6c03f86f30dd6170c1328a570c7a1c9423f86048b87262c37580c706ae24a41ae898f0ea2219c451835906b601fc1a188191306170c39f890f04da0ad43cd87510686322a2e1c0c706ba263c1a1898d0ec62834063835d131e1bac1ab89290ea20d0c2e1890f04da0ad4645cb171939170e37580c706ba263c4c6835712521d4443388a306b20d6c03f83430e8226142e18c9712d52e462db85b102da13fa40cc98b0dd6031c1ab892906ba263c3a8886711460d641ad807f1722263440c8343114620d43cb8c370eda26244c086d91915206645188350d5a1ac44c48c8b13021db440c4c8b88921974332869105f6150c28b4c4587d2158c25e8c448dd71bac4c386f3018e0d5c494835d131e1d441a18ca31306322c65382e705c22354487826d053202e44bf4ca79916219c45180c706b20d6c03f826506ae24a41ae898f0ea2329c3ad88a3106a183c30987e10d462612645c0c706ae24a464582bf121e235418d816d15d9329e18f816b0775328e4c380c706ae24a41ae898f0ea22e444c6873d0e7e2614487861319613286224865c9723031c1ae898f0ec62e4264dc16707752e46063835d1032263a4fac48f09021c923f0c71f09061c9a3cdca0d0f3630dc3b6855313122604224853d0a1d1bae4c3898b018e0d744c7835712521bac4c689f50fc226124fac0c706ba263c1ab892913ea2e42375c0c706ba1bac4c74be786860dea379c0c706ba263c37987c1131a1d8c3e2898310330d0c40c46f3818e1bcc1ae898f10ce228c1ac835b00fe0d5c494834317ce18e43a089f5121e09b464d89830f8626343b18a0d193b1d443568b0d0c0d326e4c5898f0ea2161464d83f712d6276c60a4c9b8ea22c343054be7931626145f38983018e0d0c1ab892910ce228c1ac835b00fe0d744c786f3130a1f0c4c685c312d61d4464bc62119453246271897e8b871d8c1fb863f0b8628325f3c98b0c42031c379835712520d744c7875110ce228c1ac835b00fe0d0c5f38ce29867112436c865c97cf) (ReplayFast.packedGroup 6 0x164415820d0912123c40e8e1918d21eaa70ec009000e001470e4c698012001c00287b710a21d946348e1d84e209b43f888271c370c6c17e4e198012001c00287330f561ef43db88510ef227660048007000a146c2878cac903b01fc36e805b00b21b840048007109600144098489091e20ac40e805706ba20b44ec82710ee631a470bc009000e001428c87ed0972218a70ac1eb1045157e3b7834f0abd384e3da87a69c2315a4551435183720d7c155423186a208c45064e0f840e197a60dc76f183538362758830982f18a460b4e0b86c62a4a60bc189182d38260b683b89c0700840128e029c0f054c0a683009c0b15cc51e4e0384ca07d2700c51b0ef90b3612682cc9bff0164010802503e207d411b826a9bfb06ac3aa85f89bf71acc37c4df986260a0a6fbc6830cb937d62448518942b0fa450a4df38cee005a6f8c52d1529061625d818b030a02946f7c3d1079a28ba6f6c8151bd7136425b8a329bd3052c1bb4a45856e1d5c522417582ea05bc2cd81450f55379e076814702e537961698a9c9bc7062c60b4de18d1a1a2c0314ddf80be01743544a0b87d60fb45054ddd87860ffa6edc2ff04320c12666c1410b650a060c482808e6f189466642818ba21cdc1404dd986da0bf23e8c8af001a002c42f44778a261464096845d00c5100e0c287d087df16f4308874d0d6617dc3b186b30e9a1e5423b8403005e1e5c6ec813f0c2216f433b80850dee1f9c3ec8809100e173c23b83bf08a60fbc2ad849888071acc30885bd0cee1bdc20185ce9bb308bc63c4dd7861a0a0a6eac6e10f61374e322803f086128d62e08a349ba3003400780329b9f05b407b4dcd8aca1b025f6c2c917d9371e36286069b8b0e845674d0d895a16ea5b7c2630e45215e0b683b490432dbc6bb89011b8a23cc58d88571042222c3b78b7f0cf614d429b87d51a1a23d26e2cdc71202215c410888b11ea15a46e288f29b97188447d4dc989da2bd26e3c90111e6215c44588211b8d34362b585691a1935de5b78d7713162dfc164826f061a0a0c2618d429b8f1dbc3ca86b71b8b1dbc5bf867b0a6e14d46ad4dc38c662b6a6e0c4b711e536fe20983c307bd34363b78d0c9b7b0f1c24283fa9b7306245da4b6f9b72240c48088f511e613745ef8b6e9b77027c2654d0d941234346d94085810e021437d469f8ede0d346d9469d8d3a1a7a2c8cdbb0116023c2c885ba9b7335dc6dc4dbb8116023c2dc4db993a60b243ad86290e7a26fa290c521098d36de26e898a9b6b2a54296890e9b671ae43cb467b861e19ec3bd438f9b56242a166c2cd02ae0e3a6d8c9151806243a6d7c3c508b60f7a6d6cd470eb51f763178758809f1f740274b598972131a163c26f058e2d6225fc4bf099d048e07980f5024605ca6d5c34716350f061e083f08f1319743c4850e85830c241604da9890a113a6d2cda50a1d369e05a82989b4b053428b47f582b201ac3fa4da3838a18326bbc2c9160534361a7834d1411135626a8d0d05de33ac4908d77121d35761388d5c9b3b187456d4d779b3a24544748d471a8a0b4c6bb8915157e24426d0c459096135de1a188cb09ce35da61dc30b18752246448800b001e003441d4d9d98062452670c4e1133d27ce2968ce09023147c5bf45398a721f5c40844d59b3a27cc47940bb801a1fda04ac4d5099e025405d4d9f84c61c9a6abc55b1aad13062708a9c8127130404984d09b3b34346a488f913e70b244f944bb89760284264447988f2133a6cdc5690d8135262968b7e9a1b34346a44d99923a1acc48c4d9792361ac448e4d7785ba0a9c05a8d4f122134366868d769b2b1aec4d94d938c821c7a6c8c17d041536263b78abe9ae702d42684d0d9a1a36243b78d729b1336246b94d8f896e267a6b9cd73120936364b48345127536266018d731a8a36243cc855b11e9362e31387589b13139c1578343054e02d447a8d4f8ab6360205ec2990462353c05e4d8782aa162a6c2c9bf0d6226f26c1c5bf1331360625b84d09a1b34344c64d7f828e0eda6bec00f001600d2686c8f3059234325f6c18917d935ee2438c509a93243c4748915123e35246bcc73d122d35de4db88f91ade1cf44d74d758d8a18126b9c2c9180534363ad86291a1935c628e84b909d12dbe39e88fa89d313a45b74d6f85922c1a6b6cd450eb521d645a8875147135ae31989729ad30b243ad4d678d261c726b2c1ab1731358e24985889ac312dc2674d5f95fa2572160c24d05820e2a6aec34b0531356e1a7834d1471356605a82a69aaf021c041858c9aab16fc39d4d53935e26542aa89a2915722ac007800b001a1fb26a8c76f0eea26b26a7c7e30fd5353648985551221352e4cc86d7132d35263148be09a8f351c16782c511d1351e47782c9121535166a282bd0592241a6a2c8e9056a23aa6a1c2c90eb9220e18488829a831dbc3b6894499ef33dc6a089a10ac6264a6a0c5590ab6264267bc9b9133e15544d64c85990a33da69fc481091610ca69ec34506160e2a69dc209191934e65cd8996883f107c21287209a6f34dc47582d3119934de15f82bd119134d649a866d126134ce3ac87450e9624ea698c9c30c522412697c241048a05fa696c1c10c1934ae1048cff0cbd34a667f865c9a4f01f424386650436082a692c63b0c09348e3b487651299348664187589a3b122c24383c89a37)))) (q (q (ReplayFast.packedGroup 6 0x212e41a8009000e001442588130e8e36e441c84dd0eb9389e3d887030f5536e60048007000a1d0441d82c5059221846dc88229097002400380050e7a21443a0883b004e009431a85e90cce1a0442587651c4e285c4174e2989ba2a72713c0231c4e1d144298e0b8f76382a713c007000a00243a0883b1b721fdc1648005000e002441a8dcf0eb9389615682dd0191387612181c89c2b0b740b683b09c07069c1564ded8ed21dea6ebc1c90559207e3dd881e9b73008c16d86431c05207e1b187a8903b0d8c429449d89ae00240038005107232cc272881d103d11c6238849c9b4f148c5fd4d1f8972148c2644cad84da0ac45864b278d8e1f3a584c63d0c0d292e1038304909b08f432f483184da0ac46d3482b848e0dfa011c0050012001c0118866904f081c52544c386260e2a1d5c57306a71ee43d3407f8d6230da011c83509ba20ac0118bf5105d016e3b38b5a80af09041824023875601fc42980230012001c002802500ae209c18d828f0e820abc17088430fee18a456d4057905601fc4298751004e00840048007000a009415a84c30fee0d4c4218831164e183c31786330c3a17a44268855108e015c37f8b090869015e01280270bd21a041d5807f00ae0024003805b000a181430383f7038e08dc227807906b208f464a8581060a15442878110964f20ac03f829910a520fe35e87e69063002400380050fee0d4c68f47fd890a18321a9c62905330ad456d413d8ea20d4c14c813d0f31130e418807f10a62c9c261882a8faf0bf411e820c89871d440048007000a1ff43eb881d0986205240ec2e710391ff60048007000a1ff441f4831964e01fc429882b004e00840048007000a00944188265195a20fc6eb88550c8e12bc0f78c95085e091430181ca995b20c40048007000a32b427784f310aa207c3238db8995b0ad465648318ec60ad43a88009000e001400b8ded106218b456d4ded8012001c002801713f2210c01380250c8a2d7c2f44dd78ec637b44218b5f1bad37b615a862715b5375e01380250c8617a2593c82b056a09b403f88530ea20024003800510a22c9c40a8835014613b40048007000a1cf44218e150b9b132c14285cd0ebd2c9e41582b500fe214c3a88009000e00141738b27002e27e468fc73d10852c9e1d583210042001c01282651c062bd40f5863d06b2072a57ac7c1164d0eae415807f10a61d4401180210012001c002882d04e20d2c1d588510e7e20ec57a82b5103e333c68f883f02da375c41182e71b4e03b26ebc005000e0024428873d1086214c39f883b056a333c3a886290ebe002400380051b9f13744334db985ce380a68fc7511805333e0028009000e218a57ac009000e00144288853000e0014004873f1076130e41a84ed0ea22bd21d5c82d075620ac03f84c3104e214c66782af057e207c3a0881d09f2210c26b88310c4e3482667c7510eba1d443ad84d7004600843a08835108613b4314881f104605b417380f68987214c138830d056a32b41418b7f0012001c00284c310c532b63a8875c903b008c0108dce875720b40048007000a20fc1d5883b000a0024003883f16fe1ff629688628faf135c68f43ab80fe214c416876f10561d440118025106a14b45c1828f055e300a03fc82b0fae1ff46eb83ab0f460d741b2836700fe15cc24080071a4e20e43ab883f000a001c004805900b632cc40e884d106a1fb441387410d522c6438e47ed856a300a1d5c005000e00246eb88510ffa154c3eb882b0f521ef43dd883f002e1fb42bc85771072333c03f881d0012001c0028863004600840048007000a32b41d583a501da37b2656c52d05fa081c5ab884a903b0014003800910a220b43b488350a5a38743a58009000e001440e8b7f10751fb63a5883f000a001c00488510fda32b43b38e1d103a36e441d481d804600941478741055e207270ec005000e00245c188509baf20ac3eb87fd10721d5c3db8009000e001439f873d0f5220ec421883506ba0d941b3826d1c3a20b403f85771a4e1fb442587751aa91ff63eb882b000e001400487fd10761e9c3de883f0e9636e615a8c0310c520764fc88428ffb008c01287b10f4e0e541cc828e8faf20ac40e83671b721f5c3de8dd68faf209c0048007000a1d2c1b3883f107232cc3eb87ab0af205343f68a1d105a1dd439f874110a220d44f988430eb22eec2e587788faf209c0048007000a1eec00b874117be210a18cc7d70ffa0c626dcc82b1b722072711c5790a1d375e2ba87aa9b7300240038005056a1d2c1b38dd70f5615d46dc4dd7856a1d2c0048007000a1ef46dcccb30eb918963128db893b3028c6eb481d9056207436a86e313b2002400280071026005c3a08c0110752766415881d0daa1b8c11d824510860024002800710261d544ec80169c3b002400380051c2b12dc4334c698eaa0af458149d9804200944fc82af057a385240ec82b00b2001c03f86d3091e122437086dd041a20744ec8009000e0014409884b18d23872710c73d0d4d387e19082fc9c3b002400380051c3a1cf44284e1d8b821d9462c4e198dee1d6420385f698d30024003800504e238741ae87f093b3212c0048007000a005c63487bd0f6e21444ec8b5698d3015c0028c689c2f0d743d54c698f56385c1ae810e903b01fc36e884b0012001c00286d3002e210c33486e11026) (q (ReplayFast.packedGroup 6 0x2d947388bf5112a1f744468c4f0c7e18e4617889e96d313e460a889e96cb2eec2fdc4dd114d16465928591114e13e444f87490bf6308c45f45fb97e2229c592859109f2227c26b8b650bf622dc31a8bc1116517ee5b28b250b2213e444f88a709ae023c0468b690e46199c63185fb1166170434088ba97e31694461808f0116146c73985b68bf7023404787230cce0fa43078749096e318c4598643111a2dac2fd8a710aa606ac16787ad112a0d8c44d4b69964a164427c889f114e0fa45b2860f0e921ab45f885f696cb229c59285910e9213e444f808f011a1c9435686cd17e222dc1f4861b0bed2c964538749164a231c5b28889114e137c5398b6915392c965b28591114e13fc59288bf0b4a230c3b1874f1112137c046808b14e62a743ac889b055e183c1dc8c9506862fde3568a0c964b229c3a7888909be1d643078b24979f05f41824b65914e1d2444484df16ca0b4415f889b112a1f1445f847b0eb12d96453888909be2a7223dc08d0112183c30c862f17ed11e623d8478964b2a743ac8b7b0c3222da511c76906161dea239c47308f61bda2d2c5a50f6a1efc51147858896143a2d2c59109ae2d9459288c7179e1e1444484f9113e39fc45f86830b4939fe3a28c14979f2c944638b650b221cf42d288b30d0622fc3108ada964b164426b806f00da01c445387490e7a1cfc459889108ee2c924fdc63913f52d965e7859109ae01bc0368071114e1cf439f8749116622445b28b25964a1d7a5e7c73d118e1d142c884d7179e22ca73ecac31119288e4638a230e7a22ca73dc62d1851288e3a288bf0c42288c568cad1114d39e6165875a9cef0ab40f282a69ceb04341814e599cb2229a739c06f00da01c42968523115e15bc4554e71943622da737c4e316d539b629187789cd7199c6314e698cee173a733c52d1881399608685169cc714b45ab4e5f8c361d7a72dccc9038d2b4672c8ad0989f023404481bd05be07ca568cc4f113e396c45b8749011a022c044806d15a2228c3ac8e290c660abc5bd888d111207cc07b80f5037a397a730c0f701ea397e04b80cc9cbb199c3904ad18c1e2b42627c7491cba183c6274e5d9cba023c0448055086610d41e183e29cbb396c45b808f011218dc219843511460f9c1e584b70e92023c04584cf0aa6156c45785b30a36131a72dce5915a217ac047808900e2183c30d8ddd113d396626e88a29bbb10cc6ee84349caf1a2c1ec865d091a0f2272ac3571caa047450e4e558e8201741ab82d5051e0a9417e82ff02fa046c0cf81d50761394e132871e9c6718e47194e519246254c6b2894c9c3b0aa470e82a69c9f1d3461b4e4d8412198a725c4cb0e5a1d62724c323064a018a6d9c6211a65291e32a8225148e3232116c22d1b6519e63bc877d0cf20c443ef4e4788d604b40314e4582360442721c63d1c8306ec3034e3f87ea182a71ec3670f5538ee3db8e398dc60d943d44e37912a0034005800f10b938d613287269c6718f43554c5f895e1f142dd4b85803e00742ea481591120034007800b10292d86357891a8583250c1608958897f265c62f894288ef2e145b043bf877e12fa002c00508ed37460028dd08d3b001434e4de1800a37826bec0051af934ae0028d2a9a77001469d4075800a01d2694c0051a5101ce0028072806700140194077800a01da01ac005006900de0028036963b001458e46a3800a1a8a63ac00518e932360028c8c99ff001467f4b45800a2d12559c005156529fe0028a7e948700145214063800a018a520c00514811a460028690830b06145d74c938eda324a718c63f0c1538be22d844c9c5b047c0874dcf8c5e18843fb819b1001333e10b820a945f0abc56d44038ab616221e6c3d1079a100a439c4af0c7610ba010ca6910e600820c1c1870043060c517400985b60d5c643400786c60b6c15540058042002400380051b9e333a707c6db1c1d38ae36b87a895ff1d243ba8afe9a9f1ecc3d44c6f8292032254dc6ff0b6d214e31e8ac2909b18a43b0484b860e0bfa423c3ef002d210e0e48245109920e61da83b10e321f1a41ac4bd1085008641a80211071210e2b184d0905f129c38e40d582ae0352411c60f0ec120762968c6e853f0db43d440598eda2a6a013c6270ec100963d987aa80471d3c6a74021855e009c421802300b200840128b9b108e0a7c40e8823037a07ac0f882390c1e18f4135882f0eb1207614f80271086008c0048007000a18a4167875910c21d1440e429f8046009c4218b9b108e0abc0048007000a321c3fb8629053e1d62417c0230e8e1d14423885306c6321a24ec4b709a5009e0118009000e00143a0883b1096005c41780271c560b141648861104606f424e8a1b102538ae0048007000a20d46e7882f0eb937fe2878db9891e197209bc6dd0aee1ec2013c027106a008c15282af107104d609a81370f3120e67148838905f00240038005053d009e0048007000a009c14fc74910cd009e0048007000a212c00b8741107636e4013882f058a0a7c58187f6853f01644168023004200946ff829f03dd20b611c826a804f00940138db90bd2199c0048007000a1cf442887411076008c1b18357105a33ac706c30d0ef536e60048007000a212c41a87411076008c3078db910c20d8c1ab8853105a20843228e0d0eb136e63078009000e00143a08a511075) (ReplayFast.packedGroup 6 0x3056218843308c20f8a605c14f13fd2f6601f81f4974300fc0f94b8d848a01b6028806c96f307346bb47378cd21cda5a9c27717412a8e3a68b789187194c5a946e785662a8a372c6711bc5188e3a688c28a9b1b9403e86e68a93152402f854c8307188c5c6401d803a060a1e6c01d0799282e0178a0a97431e4c26a4b798ed6302a5b4c4f317b12cb63b78d12963b10e472b49d989d6362a43ac26f13b11fd604187f4908b211443a4b018e8a1e5255cc75116012a8e3ab8c428fdb1d2c3f6467b8ed219ea537c4e51bc9231e2478d26918717045d048bf8d76393a45bc6d11c8522ce26e8bae80b31d3c02c48358e9e20d2457c76d1b9915fe3b7857e914f1b5c306435185b60d42451c23d1b21227e0bd8cce913735244d84897886211fc21a489580a20034005800f1025223633b8a2290ff0c4c397887e8b230144006800b001e218223dcb2d00e1023e02886e104a201bc305408d813631ba044c36d05fe0ab40a48c2d019101c6028800b001e003458e406f80a22ae2036c00d1af90146038806d00de39cc4488c15114601444598b69113e2de44468645113601c4037806d1ce622442c888af09ce02244618aa3117e023415a8a6f112a231c23d8af2811b226c5bc888d0b2222bc02888b316d2227c322808911862a8c45f84e7011a225423d8760811b164445784e71555022644b86670b2222bc273805111662da444f864500e201bc0368e731122023c04680891cb20abc15a81f3112a06f445b8bdb114e22fc39387210f761ab46274e598eba2aac3a388951cb222da5bcc07100de01b4739889111361644457808f011a3a3c74988c3112e199c45184e716f2350c3178745117e231c3dd87269d273a3c44d807100de01b47398891059216444578aa3117e18bc4518e9189ce1d82551c08f011a2a8c3e087269d1f01c4037806d1ce622441648b69113e014445986410c6e22fc45b874716053a3616a836305493a2e0d38aae97d30ac45f44e878626369a5d1c5590a3e16225b4c05111661644457808f011a3a1c39e88c3112e13bc3338ba30c5a186c45f88b70e4e1c8436688c716d21f2a5d1c0511166164445784ef00e201bc036874117453a261b682a49547014445986670d262a8a743c60f00a222cc2c888af00de01b403884ef0ec239cc44882c90eb222343a38639116d39ce028874111652a8e44b88c28abb1d142ae8aa296db004c087489780a222cc4518741112e164445784e7153a229a44bc07100de01b444882c51136164445788a30a5a2dfc3c08897060e2db272cc051116602340448639169d383605182b305051b062ae86c0989f2e7c46340519d0e01425e1c4e1180922ae0bd819e80a3014473948898ed2383223bc09f051d0156104865e80a311dc02a888900a2231c30786130c4218a445b88bf111a313c3dd889511361d2c5e1447780a2231c72c860f0c4211dc4554e599cb21d64743c749114d30562c888af14ca229a5f8c1b505492ed600880b097472de444848ab915622fa5bdc6c70f762cfe1ae87a89157014446385c9011e023439286c7167d015602a88b70b2222bc278c4f3173501562c888af09e2227c02a863f0c76223445f82d30b490156278889f00a2231c06785c90b2222bc5bd80550d9a22aa02ac591011e022402a860507ea13f45cac3e308692c9666183ba89e3189c5ca85c908022c945d1865100a2231c2788b77112913c62c888af09e21fba5d1c62716f630a2592c62700a2231c59287bb172b226c595c2d118512c9602888c70d9a164445784f1011e0234392863d111a0b4c046808f00a2231c36687230cce189c5928b6711452c96395875e91770d8c5a448ab917e16962798bac811718845da40538d9a2caa028c07100de01b402888910e8a16444578d0711122c9402885a511361724029860f0c5222341738c15174501464518591115e139c3a2873f118614b402a80510aa2169444d808d01162fc418d8b950b2222bc3a2876300de01b4038834308461e6435685530ab222ac28982fb18822dcc333865f11752fc62c8873f118622bc2738e87112a2fc43568b9f114d2fc63a2875917362fc445b4e878b2222bc3b1852d0b4a226c3c9808d011601bc036829107023a1c1578b8307613a1e2c888af09ce2bc25cacb9507613a162738af29d07032470e4e7d8e9e156c6b04bf18c1e18a473e45a597e216444578e830c1e229c314861309c2223445b8c4f0b49305660a81a29d071d147394e818b7a17e2739c591115e2c965928758804713640114e71859e2c1a513c7510b7a185c5134c2f8f961c8a60ac08d011207d40bc81f2982707d40f9817903452fc644a875117870ae42c888af0eba2c9627088a68b2316444514ad18cd62f0a3eec31304da0a0a2d2c88905a22a722c8cad10b4a226c2c888c7164a1f7427c889f16d31d145b44bc18f3204ec2684b69811a0224037806d00e21d643ae860f0c36189c31982af116e22cc4468b4f03ea22540cd82b511212b462c888c709ae2b425b2c5370ef9169659287dd09f2227c26b8591118e1d142d28c128fbb164456888c68bf71d8c3cc45a58b22231c3a28b25114e137454e875917ea0b3c3078895189e22322c8cb250b4a230c047808b0b221ee445f85fb114e1d243ee851b1ce62da42d947dd8b222c9445387490bf61ef444d87b9117e))) (q (q (ReplayFast.packedGroup 6 0x1d643ae874b06861bac48f868312361dac55f46eb8bc624841a186ea99f72e6c48b8681117e246a555c5e312421d143ac875d0e96183c555849319f624542ad8db512322e6c48b873d121e247c29685889b6b181c302824308fe22446da83611586351a6dac5e31242156c48389e106b63ae267dc60f095e243430d8633123223a4561890713c22e763e28e52955701442f189210e8a1d7415787590c1e1c74390839d121627846a382d1120e09844658ac312322e6c30d8917121a1cf401f87cb09f210d41ed85e700c607c40b482a301e91d2e157860f123a27c4310862f0c5a181c3028edb122e23a448681b700de1cf456183f51076053c0a58145121e247c483809d096e0afc04f88cb007e03d427c8b9d1229178e55587a50f461d2c2b98481122232943a485e30eb2183c757871d13e1178e6da890706c6242c555874b12221d242b98ca50902122c3d287590eba183c67d8ed31a8e0b4448b89191196178c30d890d007e10ba6dacaab0e9624443a48573194a1e8c3d282911b6a1d643ae860f1a8a3abc4f8826513e936d6555874b122215cc65289e115391d2e768890715561d2c38789e10f4a36d448f873d122e33ec3ad4db59da2241c3a5870f13c21d6c6da891d1556054c448836f121208e4387890b0f461e94307871f0cce288a6dacaab1da2241c3a5870f13c21e944fe875b1232183c7574aab95561cf448b8db512323b964878b9b09ba24426dacaab1b6a242c3db836706ca1e9c37088909b6b2aac39e8917150224743108db51da2241c771c74b140d3b461ba8373112136d6555873d122e2a0448e8621121e1b843d38ed10f6a2f8448a4aab9b6a0dd41b1837311222aac3708ed31da21d643ad8d47158618fc770c90d1dbf138c4884aab95563b7648c89f10e8e3b663ac8ed7922213744874db5920e3b5c3d3874b1556247476c89191b6a1e9c3de836706ca224465287591db7183c316860507ee243276cc74b0c3227f43ac89e10f7a329276bc74b1556247412387a11b6a0d9c44884830dc224644f88759194a1d2c4fe8759057e135c4658ed582da16e26dac9e11b63243c7148910955736c412386cd0da61e8448c889106ce05141ba890b120e278455589150e8e2fd43ad84d70c3616e4257890c955716146528aaa9b63247c7688db50f4e1eec48389e10f7236c26dac7a70f76242c3dc891506da36d44844ed38c1e181456183f711d218cc4864ed18e922442760c6d30f4d33ee30786131d5e24625b3c6470e4d281601f842c8e1f0d9c1b2889087431c3c48c8393055e1cf45c48916872701441c98a050e1e24643a283a10aa62d9c3c886831566246c0b586bb18220ed25b3c05118ea165c57cc263077528163b5876d12362be448943a1872628143c883a10a7a1db44894a0580a22acc3c5816b0b6e1c541dd43a180a20e4c3a287910a7a31d4489826307760ecc2d483431d9e1ab448885630f390e4e028873d122e1c3c48c86130e8a1e3453f84ad074205b41c983a70746232c39186ad140a3b044834a05921e13b439e89170c260afc53843a180a20c84484876f14fe12b43c6878f0e7a245c38789190c261d142db85bb09ae0e84391848f140a0abc5384a05877233ec12388908743014453f84ad0f1e16ec2db832112121e3439e8917123216f4487825d04ca0e8448884b7140a3af4448848f090e3b2c23684250c991c3e028873d122e1d1438786d10d9e22440b28b6704c60994380870b18ea23a43c885b70b7618a41d08ebd09ae36ee6a2875e96cf1c3c36886cf1122059467d8b67121a18ec25787270f1a1e2c1db81530b6d33ee028816507760ee43c78a7f02a634025b3c73d122e189c48784eb0e8a33ea387c73d122e243c3a28ecd0c76243438786670d06246c2df8b668e1f1d144878ecd0c762434275873d122e0f3c3878ecf0c7a010c3918791074e0e842db85bb1da2244427f84b71b7603b2768c553016a36044884ecf80a21e2c5b78c748e1f014438784ad14fe1e4428d853d16b2244a766c0510e7a245c4878ecb0cce2acc3c5816b0d06244448d84b709ba16fc76684af16ce2432766c60507ce16dc2a984ce9d97014438f871d04c612b463a8a7f0f213b26733891e9d8f053c04e4ec58cce31026b1cd630e49368623e8da09d8702fc0394e69879639a2760cd270549137e26f8d809d7f0fbc48e4ebd82a2054c1534ebb842a099a75cc57f12113ade028859f02d633fc3914eb583722d22759c1b703e118ae1e7862b0b9d3ac60e286069cfb136473e4eaf82a6181c3028ead891601ba755c52d16e53aa656189069d4f088c17e4ea587d21aec5654a4780a2112c2218105021a018c52380749d471d8c5734ea18d76289a74fc52318813a762a98bb69d371d8c3ca4a05940a241a74ccb5712353a5e4848271120d3a5622e844e9d2725240c488ec9d1f053c1bb4e738a32143c090810e9cb301742a84e57929e19dc4a44e4f8136043a721c0510f56302c3d34de580a2002c6e84b61923a2d8448c49f393e6260c29189a09bc70f842364dcd88fa116425a4d9186761464287812108ce15426c5c1b90549035605182c301a935f60288207191935de09483409a4f069c7404d1386e6313a667c36706e2259c184895098df1b743d34c4f8dbe1ea2621c2470dd12146028800d001e002c4284c2d87fe) (ReplayFast.packedGroup 6 0xe446b82d11e6e379425181d3996a1d8207cc74900722cac46b40db88fe0fea01cc74905b2176c07c83270072030c395872d1ba2074c03b81c30c0e183430783f7091625b406d897f1c1713ac3b041d38072030c07c82d90bb60c9c3968dd107f2074a396c1c506e60a920e9c3270bb600e4061872b0c1a06f40e9472b8dc21b8c6f241d3864e00e42ed860d05461ec42ed83270072030c302860d0546071407c8dd103a61d2439f899d0c1e1cac70587411a3a266c734899483a7183c3a488f512b21ec416781d280730c9c07c85db05b21d2456682a9054e2a440d381c306ea00d403783f90dc21814307895911ea0b3c396803903a715cc39740398072074c692873f05e71f3c3d341d3808613ec079403991ea256401c82f30f4d00e616786050c1e349427c899b01e6093401c81d2979b010c07a472f93b61d82396c7490bb60c9c16c82a901f2070c01a82a706ea01bc1fc897f013e1b84302860f0e5a15cc68e89db0796392a396c7490bb60c9c16c82a9038a03e40e18035054e0dd403783f9015a027c5668959152223d416786e10c0a1cbc26b80e90e5a3494792899b175a2652396c4d70e9225fc27d872d08fa111421c87410ca228f43dc854f0b6d1cb63968f588e5f176c19382d915220aa40d381c5054e0dd407c81c3006a01bc1fc8749159a2564397897f015a027c37086050e5a03d40b98ba712da13ac5e68f5997660f225e6c47d088a10e45e687410ca12f3651e87b90a9e16c25d3cf250946124419d842c8e5f1d2447a82cf0dc20fe4302860f0072010c6928bcd133516b62738ba6864f1d1c3a4899681f3176c193874901f10bce02180f301da16b427d40f98152030404e80f9159a0b64153895912860d0c39787290e7e267418582f28bb71d143a4899e864f1d1c3a28749133e0b641b68e89054e030c0608997038a321c0e1806d00660fe43708f550f5218142bb8573090e176c191831b064a0c9c08887cf060a33cc10645db85b23764560811100ba02b4106828f0cba176c0cf4f5792421d044e14f5586da1ec2769c5711da53d4e12d87209953184c6544f51896e1d3c39d4f4f846e09a27a6c6330ebd20fe35f883e9e970b745624f4986ce1ea27a3cc5b0f521b4c6f243858ec614b43be8e29070a2afa7a2cc4d13293d0e38c870d04513d06197832d00c53cfe289850f020a110c03145f58ec60d243a885f50f2d3cf610d88a299fb0ca467e4f3b9e76234415c88cc9e770b4415f89249e73238416889629e0b1dcc3b88944841f086410740db855e3cdc1548de50c1a0fe443380c90c0e11fc15283631d121e9c06d8959058a0b3c48888f50c7a1cfc3e740db92b20abc3dc87b5058a0b3c48888f5031e05fc02281eb01ca037c06d85b3051e08647824f3786e63b3279ac9fd132d3cce102800c95fb1d1457e4f318c1a181c797c63707f53cb637187a89e57279c3b04f29838606d43274f27863e0c740314f258c6e11ea195c32b0652018a671c36d1d121ec415682df19c53c8e47a8629132933961898ce49e430d5c1524f1f91ea0b3c4ac4f1d8ac639ba773c2fb1dcd3c6e36486cb00153c6632e866304821b2405d4e479c8e23ec30e89ba9c8f184c31488fc9bc32704314890280a30144723400580a200126e8c0511ba11a76028869c9a7701446f04d2b80a234aa694c0511a7533fe0288d28801b0144006400b80a2002a007c051001d1a8e02886a298db01446364c7580a231d2646c05119192d160288cfe956701445a24a7f80a22aca521c05114fd29060288a4284a30144128404180a2010201ec051007927fe02889fe80c70144031469180a2290218cc0510d21084e109831895c31d1c5704f1780a20bf417f8201020a018a78ac63b0d9e3c4e1fb86089e230144036800b001e003401b86089e1f16f430985ce9e1b0b144fe4bbd8b7e2ef2785c22303453c263d48b8d05593c1e4ea834912c912ce2da85b908c612ca724c0511c913c16096833c9e07089c112828e9e0314b43be4eff9b4e23da77ec0510d22197a54dc6fd153502ee028800f0175302e02882a90c16302c3034a9d89ae286c3788961132e2a743a482c50eb227c477dc74113bd3be63358a229def04847274a1b8e8e286a77ac933125e2f6c49b4d0582a63412779c245038d3bc6009801107c601840d14eef9dde275c3b389ac9ddf1d8c3b689aa9ddb274c3b189d49dd7198c32e824104153ba6028800d0016003c3f84ee7847e082a76dc485078e113276bc015088e0832769c0510886018c29f80ff0a253b3637187b09d0b184c7424e4f8292393a75cc66b12352c960a98b249d5318d43034db58c6e181a67dc61312310e8676b83a097430d0c5564b51860e146c5a84ad58d76246a555c64717410e861d089108dd70afc48343a18bc624843a287590eba0d0c37586ad1556246456a89150e96091c2f189210e7a245c3108627123a243436787bf095e22441d08153028a242c60f82d109f2232a56ac6ad0bc624843a2834315a92c960a5851295571bac35685e312420d0c5cd89170e7a1d2e211891e8dd7178c49087450eba1d641a1874b1556199c3758915164a33ec48c4b25855e183c2f189210e8a36d43e28ecd123e1d8c75489071a8a0afc13288cb02da2c92754c60f0c0e0d84769806e9b6b27847548d468dd72aac2f189210e8a)) (q (ReplayFast.packedGroup 6 0xcec2874fa18072241c48e891713c227e27cfc5dd07c53e7615782b5055238da423c84710013e6e031844319fd3e660a7814906093e5e0a4809b01993e563e28ed49f2700e43098e809f2313744cf4f8f855e3e3601c875a9cbf00e41658e5e980700e46014e4b801a392a686c7c51a193e2e23084670b753e2633b85d09f0f09647b1c35f0771320e132863d03e505c652083330a8614f4437835702160ecc1db82dd02e100e601c8c829e5f1b243658de49e571c8c38e8235042a190c1334d4b87aa10bc22c83c899a3063c7594b2f895e2cba568c03f09f203da53bc1b71edd285e302860d0c72071a442c52316ad21fe0cb828e8e93331c49c45db89ce24a2193c6390c0d0b0619d842e81ab14b449440398e921ca401c85db01aa0c9c48888f505821b34442881f12b2285c3d487b30f7226744c9887f132a18d43038605038a122c7ae857914ee264243fc749007224442ed82c1064e1b3440f895901aa23d44428a170f521ecc43f899c942f1b341b6837306ea250c7ae848b0c0a18d44418994910b1d242ed832705821b347aa89431502267406a88f5007224441648a17110a265250bc74901aa23d419385db05821b343d8837306ea3d8c01c89110f4e1ee41648f251e55189606082ec85833344312874901aa23d44cd85db064e00e448887290e8e0b042b98f5d038a0dcc3d487b50f7a26744ac8a170cce19ac33b8999132a229c32e8607078e3cba160c7a70f623d543de834305811d1e1ba85750f6118963a480d511ea266c31783270bb61d1c35686e10dc6352c7ae83750c4a1eac66887b50f7a2674568895899a31d244cd80d511ea18bc01c891105921cba312c5db0e920c9c37186e11eba1d1c6a580d511ea00e448885790aea26444c98cd1133a189439e89949f0b05341828d05043208327c1c8f90c5e26d27c0c52d130d3dfe3dd87aa9a9f1b546a74f7d8e7a391a53bc31314ed3dee0dc88ba9ef30dcc1ba800e9eef0b7c7b94f758ae6384a06ac0d50e9225fa06ac749007224442ed874901aa0b1419381bd1176256206ac7470e9203544cb4e4384b207aa672c87511bd2bae1b981b9055903562ed8749037a2bac31f8f131eea1b8c7ae8375055a176c3a48aeb037a18fc7898f750dc63d741ba86cd13361d1c6a580b502a2030c46b860b16922564672899d1c8613b43a487b501aa264a672c72919c93dd60de8aeb0c7e181a789c6e11e252bae3a4896d09d606f42ed8b0915d6266a7b9c3751ee3030c1554b098d9a2c227b2cdd51ec93dbe31c860a9853183c6144f6d85921d827b5c2db15213da61ab82fe9ecf06f416d863d18162dd23a2c2390e4500e63a287490072267a7b2c153091e091c725c00b001e216a6eac48f02a6091c0064c3b86c201bc16a835f1bca0aa255bc6db0db23792166c6cf0da237920e9c7250e3a0884133415789da1d8207cc6a30e4100e607c837500721d1c3a488d7132e093447a8157133a074c2ba8cb5059a266c207c6cd1a9d0b36169840e83a7235c1698a810f56266c3da862f03a5055e07c83750e921d1c4cb824d0072055c4ac8a8b05aa05440628143054a0b341968ab716d31b343dd87ac956f1d2446b88f505a6266c7a7862f07721ef40e942cd876a0ec43dd8f4f00ba0874057828e82af1d2407c83750e8e265c12688f50072235c5b482cd0aa615d42bc8cb5132626440ab8ab696d31d243a389970d5a1b346a5899b0c5e2b42166c0f906ea1ec2126c2d7190d03e601c87470e9203e45668dd506860db41b982cd11ae265c4ac89431eba2aec16886e10ae623d4709899d06160e2c37082d1049609344cd87b9094e1c94307863b1c950b363a38749132e37541b9836d068603e456680390e92235c4ac8993157623d4166899b18761b343d3855312fe3d742bb89910a3a2da27aec00f001600344334c3b85a21d244a183430f462a0461d899c9bab03e41568acd0e92375419381c500da1b842b98f550f5a3d6c4a187b50f7226644ac899d1df33be44cd4dd581f20a9c16b82af055a2b3401c87470e9237544cb8553038a01b4370857711ae23d465a89910f523d743d9840f13353d764c98959133a147c5b44dd581f20a9c16b82af055a2b3401c8f5d038a37540364f638c1e18cc23d896c9ebb1d1c46f89b11eba1eac3d887cf1ec31b4c5c64f5d89e623f4012840f138d11c61978170881f18bc3b0440b881611c4207426b83e607c410e826a9eb71b743d84f5985ae362a595c9f30ef903e63a38749132e1cac07c860f1eb225b42d2c607038a11ea07cc0f90e921d1c4cb872b0b4a0dcc1518de5091618322d2c0390e92235c595895901f21d1c4cb872b0e5216944ce8f5b13263d743d487410f7226545f7899a9ebf2a544a14f5d8ade2644291897e9eb7154c5b48f378a5a25fa2d2c8d705a21ea43a087b30f6a26544cd85a513252cae07c80390e921d1c4cb88d706c62dd416a88f50e5a0b4c6f2857303a503e601c87490e8e265c39588d7165603e44ac836316ea1eb447a87bd05a6074a595cf5912da3cdc59583f71bc93d663138e698e82265207cc0390192004c07c8f59090a39a41fd4f598e921d1c59589969c9730a44b64b2b8e56183415187b081f31d243a389970e5603e44b68b2b1cd212447254e698e921d1c4cb83f71c973cdc6f24b2b8e9203e44b68747132e) (ReplayFast.packedGroup 6 0x404a849c9ef06762cf400990919fae1462847cfe70ef1422e81c80131fae146c307851902a61e8c3d2857700de003c3068239102e1c8c7f387790b9e27027ebc1210296043a4f7c5dd13dd2ab63b18aac93df3f5c4f7833b0cc60bec28b4fd78bba3f5a843c00b0072421a7ebc9ef1fae422a846c931057e2372845c33b1fe6422484588c70a1d422e19d904aa113091c32e49ef8bba27ba843caad10b542164318c4d10cd417652d905d0a1d420e00584871cc9420601c90550eb541fe4e8897d13aa272c57d899e8ebb25f44828921133e0b24271875ca0fb00e46b64e5192963944476507b93b615b483cc00f00163d7426e8862a0ef3fb4648cc9112d541d627184dd12d5365e6cb8920a0e7116c1e283dca0e32544481891f00722de225fc92b097e23d2837c94320db2084488506b929a19ac4a7506993a219ac4ea5067931a4196714899ca0c70b1471442a181de0a8407b506193ae1d344e4505f80fa0dda659ccb30eb1417662883c500ed416e7498908a0b325344a48b8f129d2b5656a8918a0af24e448f899d0dce239282ac93b056a2482829c2cb20a300e43ae504f929e4056444891c9fef026c0644fe5939e1aec4e44faf8842118425849ef9fca0cec7fb901513de3f5c1e5860f20a2413c1ab87c31f5d413e28790150f463fcc3e6856d209d41467f2833b1fee40543df9010963300e458c5015a02a1e427fbc9ef1fae3fda81ec00b002d3fde7fb83432079413e007800b209b21644008b8f002d40f61e5860f1f46154c8094ff786763fcc1e5860f143e003c005885119eb2164400866d19e927be7f2833b202e3f5c1a1824704860d641b7823f04720da428b850f021a0bdc08280751fee1cfc1d0860d13c23ff458b49e193c227ba81ac98f17c226e27fbd017079640d41ea8063045206047fb8fff20793fde31d8ff6a06b3ffc2a9860d1ffa40d2800c957057224a27f6cc4d09d625b27f2c33b1fe640941e590011fda41341be8fe517a6143c2a9848f209e411e8248343208d413e3e0903307221e42826c33b1fe641327f6c33b1fe60d0c3079039209e3f945e98fed0a1d413e19d904d943e412e5e98516a083399c4a34bd3801e002c5e983e29fdb154c2b680391fd940ce3e08722a00301e419d85172002143c81990490aa608e4123807d204a0d0c1e59041208d4126824876f0ed62532824c9530ee62742823c039208b1e64821c9c313a22e3c4ea50418e4640fe3df8580a06701e41b287a316db1e4439f8337023e2db41f150018676145c2879001207640cc1af90390486091c80b8343079640f681e8fb09fdf02647f7503d8aa618347fe8799138627547c88db2a0670cec287903b00f208e4121824706f20cec28b9027084e405c1e5860d0c9640cc3a1503b8ade404281ccd2312a21dcc4e750118c1e3f4a800c079204e08e4123807d204a1c8c3d1864720023fec2c0500186861e8c01c9001202140d63cc9034a06f30243bd50359386263c4be89d713963454631503385ae07ac0c08ff6a06300e4817c98d17c226da816c98d189a2672815c97709d62622814c0391b59409e1f083e500262f4a812c42108c20f92811c4610e4540866268988a033017c030833ca02f104c1e183e09ffb3ff449d87551395064e0c98228a02700e480c4fe79812405c4e04fd79fae00547f390130bc2406c80f800d0216054c2888c51088608241ee865f0c6e1904376501f84864076101817ea0370dbc1b8800ca0273f9c7eb801507c60cec1f0805f00c2109421384130a1e054c6ea800d1a5a404a80ccfff0f32342a80bc9cf0cd2274a809c153001a0da41b78359040601bc008860f20261cfc058817f034a079c06680f319023cec3ad501585ee145a809ce4d0aa60d0c7ff80392026191c3cc8a298072270c4b489d5145224ea809c3431c9a00e47ff90118aa61e64807c0392012270a806c9bb117e26f27ffcfc51ffd402e47a8e7112b140264828e7112d13f9e2ee8fe6a00f33ac3b789509f971e643cb8fcb0d663f32802c247047e197a801c90515c2272a7f3c01507c60cec02f8fe6a00333ac7ffcfe313ad3ff63a6875112653fd640b8ff49ff71f143914ff99f22263a7fbc8170c1e3fd62e98c811e8b3d144c24fe79fce3fce0a9814b0a213f9e0088fe69fe30dd41b9800c9fdf04740874fed8f323f8237cc66b0df13fae49587ed12213fa64c584b713350bce1b182f29f6b3ed44c24fe7821e145a28ac5770a293f9619d85169f8327444eb88c31385342e68589d699033f04640899e9fc71d8c3b589ce9fc333847e84fdf937a1aec4dd4fdd8f7216c27ebc5dd0c1e0cec7eb4fdb933a26dc48f8fd994ca259a7ebc50f1fab15b47e9c9db1fa300e43ac4c2f84ce30ba7e7c9d7133a156c4db4fb79f6e26527e6c9b10ab6265a7e5c9d51336156c4da4c818e9a320240bc817137a17044dd4fc993ae273c7e3cb9913913f0e7e1899e9f8b1d8c3b289d09f8726e440e898e9f831d4c6404fbf9382247c4818fbd807235ba670cce113713eee1f789b09f73274c4e7808b13813ede2ad89ae9f6b14b44d74fb393a6273c5c789c09f6326144c48b8f13153ebe4ed8d209f5b26544cd8b8f13313eae4c9897f1336398c4cc4fa99f521d5c3aa89969f5324ac3a989329f4f245448f891d1236398c4874fa58aee143c24487a69f47))))) (q (q (q (ReplayFast.packedGroup 6 0x2cf41f1833b00c2198c6d28f331dd542561d18b3d2186425467a8553219140be863902ea19300e41e5903907c218fc84f50c783720a9415682df1fed430e1d18651084e109432581730c1e0f8c19d805f0a1e145c6dd8da51c9e00e47e9856d1fea411c3ad82af01e634da860c93107de24da85ec3ef12c93e864f08fa0a13f410c2ea87949f773ec47d980391a162f844d78fbb136942561e5860f167a0f8419d863f0a1e205c2b78039212942263ca8d0aa0330cec287856f1fa53cbe32383e09e3724f41a489229d2f059462f4e5180721354476890912a633ce1648ada98a73ccc32f43a3967a0e8a513c1ff0cc50e8e1d18a27217e191c02f806108b60f7c617c5171a1e00447754a27985e0e8c0b98cf30c76289c19d8da4944f314c35686cb1e361b245c68f2f1c96003405d889510020ab45138e368c4b0ab41528625006536ee28790190a2d33ce6d7864d0d8a1972629c33b0cb930be0b983a30d8e1ea419d8cf2974f314c74b4b6d854e0a9401981bf1bc929c617180f487472e9c0b9860f185e2cf47d1855307c21094210863b0c8e00e41f1833b00be145c727814d1b761efc2dd879116da05b41d3873f074640cc15386ad14e241246a28e510ebe1e748518dd7869624a26ddcc2f167a3e8c1f0863b174e00e432381730c1e375c4ed873f1b7529c64e5890512763fe415e8a709baf2cf419d851707c6017c6878011029a393c2c0807d1bad40660a68fee985f2e9c3078cf5185e0f84210864707962cf42b8856d1a1600e462883e30a2e018402f85532092343c7f78ff50022067c80c87c504ba40d280cd01920b71d6c157828f1a8d412e46b84e311a5411e0e282aca05f002c6e8806d055930be67a8ba702e6183c1f08425084e108431d8647185e40bc01c8b3d07c60cec02f85171a1e393c3ad8099055e03ca617cb3d07c60cec28b805f00c2343c727814d0022160403e848f039230bc15582d520b540d658a8722a05f00e48604fd792a20d2c49c4e27884a10842d84cf5967a3e8a1efcdaf07be119c2874cb392a20d1c4b34ba782e62e9c59e8e271a9e0cec2bc857720952e9e1f0842508423f5c659864702e60f2c3078ba70f76389c67a86d5202709743914cf58aee15e467a4ff58016043a7ebc56f0f72387659e85b0974f2ac43078e270af215dc6288ba71c39388e28d86b0974f0f2c59e83e30e862e9c28b805f00c240641578fef021e0a3c008819e9c3b240c49c82bd213d32ce0b98e270af215dc2b780390c1e38746a7800d001632ca70ecab10c1e0f84323803907962cf41f1833b1c46143c28b805f0ade043c72780111c3a0abc8178ba780722e9c4618f44974f262474889b2956318ec1f049ef868a257a358d09d0efa2dcc63345d58baa1acc35889c48bab271c35d89cc872f15b424841738bba05ca17bc66b12c905ce7eb90bd02e60f14331900514060bec28c8153211105ce4f7860f02e614f47e941739fae42f482389ef08ce0f942138425204a05cc1e183c50a360d0c1e58fe71fea364429f806320263ffc17b80390ef227244e98ab113ad0bde30790130a320bdc17d80130c7e2e9c01c80cd0baa0e5c3a19035051a03cc860cd370eb540d61478229015e0e6c07a45d580720d0c514837f047208a40c08fe7206a17546c24ba786860da41ab800f00722e9c35690359ffe1e5c80750138c1e0dbc007803909221b8440b8fe70b9e3d127fad01306de15dc0074e8392620ad448b4173a17a0f147eb89ef1fea29040b982a18402198a0b9cff51fae27bc52083290a8614f423383e50c8e18ec2138425204a42f41e183c5002a0f2c823817306b24264007873f091e068428c82fb218d05ce19490c10c1e40d41bf801500260dac0b9873f01620a841768e82a06b00e41a1823f047208a40c08817206a174c8064ff593de119c1f2863b1fae42f41e283c3204a43041e5860f2186364428c853f02160bec17b80631462431c0c08ff4a18f3d0c11487450e0e4316248800ea1873f5c85e83c50786409486083cb02a6404c8028a030d92003a860c36f06e2003c2bb86d3092142fe321864707bd411e0a990469b07360c4ca50bd93de42ee2ee8b3ca1734014100865f0cc6112437650b7989a218a85ac14f1bc942ce49a866b126d42c626e8bba9faf17747eb506fa1523134837899ea15f0af457050918026112c84850ad8a7e018a835ce9920d61de2855c98d096e2672854c941131e20844874e9996fe1d7674c891c89b700e43ae84db20de208448790a91219136e4a0893f0eb2136c4a150a989b61d6284bc07b212d429e5ab894ca14b250c05c88ce872f0e5c1cc85b8a14713b426e88d69dab1ef476a50939e1a247a844c48f001d3f5e7eb89ef2126141c8448153167a0054463800e8de707fc379800ca1430c34185890aa13f27245708902a13b252484dca9512bd1d161238744a0b700e426a894d1292254482d8bbca12f01f41c04cf590a2003c006800b19e942567f387590b9e2772845c9b709c22672823c07b0296314428c4fd793de0f2c19d9017204a2cf40098fd721161464307909502a6154c5209097001e0df424790472133098c81950978a7a054c03e8580a12b054c29e87a50aee003c7bc806f06ca18347d4873f0742276c4f0875ea11727bc59e9025202e0cec1e5908b2126404e2a983430c1e) (q (ReplayFast.packedGroup 6 0x3ffc7e085d50f2a41843a689c5118626ea0c6c18d07460a2c0b9860f1f3e0f84699845b10350f861f085dd1ad205cc1d1818d1f3e40641e58dff1af63994889865d0f3e1e444234d7b82e60e8c6bd8f9e9ad305cc1d1818d1f3e4064145860f1e5e35a40b983a3031a3e7c145860f1f654066726850d21093ece699845b1a66143401c83050402018c18f8dac9ad306341d1828b02e6183c65c8d691e5f42fc22d91329ad306341d1828b02e6183c01c8d6908b63c5a40dcd330a1a42141828201040e018c09491311036420a78cd1131af7143417f4d699cca369478c8d69107534ce28b82f90cc5206e0a8809c831b06342ee8f2f10360e8c0c680390516183c69987910f8236b2699c039064236b258ac8fd0d7623fa40dc5dd05161d0a3e6cb151ff5079e0fe82fd063a36b20c6c3e10bba192c80c83a320ba0a2c0b9860f031a35ec6d28fb303ce1e4417e8cc9103640742b689db0f9a2d2469941e7874605cc14583e10bba417480c818d1af6145c3078da51f660c8417c864b00723e840da82a503ce05fa7d9c3cb1ffe3ecc81b830705fa080c7ea800c831b44b40fe82fd063a192c01c860f031a06d47d050138daa1eec80950198bba183c80c5135a05e3e867d0875aa0bb0e8c14581730c1e41746bd91339cca44c641d80391b5e1d6a897c56d21d944b6287851308b604140314f298c1e07f488f82fd1e520c748674daf806600d415782b5055621721f0c3a302e60f846198e0f1b5e0824006912982160c127cfc50f08b63e7a6d7c3e10bba0e8c7078c330516183c894863f1b5e39946d2883b006a00cc01c912b9f3a1d6a894c5dd07460a2c307912906763992894c83b0fee2ac601c8d6887c3177455883e0a09b122c247860c87c317741d1828b0796183c1f183e10676018431f8e651b4a143c0d2904d1faa40740e0800ca23f07f40bf41db83b60922783cf07126d2e463e28b90a22325841a489329f573eac4ce510da20a262a851c4dd143542161048304a01b24c44af83492019389e4af866d12c50a2e85d828b084a17741f047378a5a26221d6c03909ce2f7a145d0110bba0f841d683e300c20e8c39f8173222239943079129210a4064145831b05fa1cdc03a820c8e6f0c6c17e9129199205ec851901c851718fc31d83cb0f92389c2b6828b0fee21644008737002d0a2e00681c10406407414582fca10b0e8c88891291cca183c6198e4d1c1e3d7401c90b6875b183c1d68fd2837f00340df901c9e1f00e45f0484780ea01dc0398f0e875b17741d191111cca0f2c307910d075a205c0c085d3223d0eb630783a302e6444473285dd07c6211c1f08647204a3f74886805f210a317c3e2831b02da389c17e80af0ada0a3c1d68ffb04821bba842cfdd225200e4732860f223e403c287856d210a003480e81bf00723a868958c4d132e23d44cc8ea1125544ae4c388f313123a84494510d8072393484248478746444489485dd0e7e405c8128e650c96449c8868e4d031e15341cb8846a253042c2b88510908f40740d98846a24f15bc28751258b9e447a891c987224313744cb511f80723d1288ec9c7130e27146668b56a03b4074006511b92ea138c4cb4fdd8ade3f7288cc6c71f35445e7268077222544562ea8fff0f29444e32e90d70dd944462ee833aa21f438c064510d80ea01dc0398846a2170fbc4a45109838a0a92883cccd130d30be617899ca20b274c29689b4999b33344e443a38bba0e8a881cb5710b14406675877ca1ff25046268942a1fb1d6c1679000a1f7255c6268958a1f31df485090f792122d6c49e5047a142411c48450f581863792879c77d0ef2319c335894f152a2592800c8f5189a23ca3b0d0010ec143c601c90cea1df24146b48920a097412c27a84e512d943b64f38758a1c301b46f282aa965b2cb4870894ca1d72534410891aa1d3026c0194eb99d722472873c03920dd36366c68952a1cb25444a3852d1281438e0a881490a21363e6c7898ea1c32edc4a74f2b9e56197a86fc83903d20eda6ffc4491bfd43760fd90db84aa08a26dcc4491b7143664a3855b1285434649082c512d1432622490a38ada143a84fc9971466237a84aca3311c1084637d82110ded4166851897f09ca2352823c313127941164938937126624d457d892a9f471b1c3d647e9823e1fa279bc2c520a112fe4a1892b12b20d1425f4f33924e2dac4994c5192522fd44ab4c2f9e6e264a1efc3b3076e0b9c65143a3967a0e8c03d8da518a2110c7cf43a387be0e8a04bc09700650f7e59e833b185e143a1d1c3df167a0e8c0b983cb1f46154c808856f0ada314428b8f33171f192c81780392092410c8228b8f06964162799c60f07c60f845e9805f0c7e393c39f904720f933d601c9049213d2e3e4988935171e24da666c52d13610f7e8688b3d19ea15c41ef8513084a10846664cf58746425486890c919ea15b479988470676435e32e82410cc53cce7999094a1ab08f430650d3856a0b2c46650c9967a15bc51083df0a1e144c2128421088616cc0a0811b1fea432403150d1a12a30bc6c850cf93c61d6a423c00b10a2225400688471c9530be59e83e30676017c0308c2e9e1f002c4288895001a200400b86771e1d06360c6817ea19b1e043be87691cad432e4a78b7f1239432636f81fb0cbd04260848072a18719dc4444f339866) (ReplayFast.packedGroup 6 0x1094812860f0e063e5438bd0591fa11c0e06f84670bba0f94323833b07c6094c6c8853f00c60a8428c810b0072005421290251b7e05cc307900f1b5a392417e821701ca1c5c38185b902de230c16c82a491873a8480640e581ca0722423cd171b1920e687d8a9521fd1f5e87e90fa8f3f003485b8f5c8ea716a41db42f78efa1de43ae875306260bda3a9c9d1123630e44b147178a32042c38b83971a22003a1cbc4a7072d1c5e38d82572189124636987ad0e2e12422cac2190cc51426793830089b71d4c5f540e5847a0392129c0df04a6095629e901084a740443eb83cb0c1e00e441c82531f6231347d642538c1e037c28d856f007220e481684670a7e018c2cb85950f3e1cdc0b983d70a12094c31c84db21fa43ec12a8f41076d094e307803921fe193c3ad8a9504a60abc1dc90fa9073037c233853f00c6164c2ca879f0e6e1f5c1e5860f04ae1c8c35685dd0ade3ffc01c85532111142606f84670a7e018c28481731bb51f5e3cf80df0a0e183c86b87371fa51e7e85d80de8e6f15b42b8800e81ab035449746518e6e26ca0edc2fd046a0eca0d0cf2703b6018a0c6c25d076d037e0c683c50a1e06341e183c5002605cc30780df0342145c6d283e11c5a1e442ee873f204e1f5c41c85770f6e1e7c5e986510c1e00e489a864a90730f2c6d28517204e1f5c3078839108e18fc72848478796154c67a48398aa6183c3e1856d00722e3c31f8dac8faf183c3e0864720511f365f088f88f0f0af449441a1a0760682210c9ef12910f664f38fd0834306341e2851701be004c687811b00be0f846dd8da50aa605cc1e5860f0bba06841ec87c907ca109421085bb1f621e1c31f8fba8f0f40e480780390eb2139c6af894687b3004c687811b00ba38b42a980150796183c1ec819f0072410c8738b2d05aa0a3a1ecc60f07b21f1c86f43d98ada003c01c825919a60ec20d0c173031a037c1e285dd0a2e004c687811b00ba36947168dbb002a183c0d083d90c8e00e40cf905a87b3063406f83c50a2e004c68785dd00be0f920d0c1a11072183c7c741a18f8a15b41db825d001d037e0c683c50a2e041406f873f0bba36941e181730c1e0f642bb800f1a9e06843718e3b0ca318340e287d68343353c324864b07aa018c19482530f221e7c0d043d9831a0f1406f85dd0e7e0f841e1801502e61f3403083d507b219243c383210ca2192430780390fae334c64347d780723e823c3c2fd041a08f4120860c87b306343e68061078a037c2ee902507c236941e1801502e60f6431e87d7108e1b4430682370f0e1c8a423c3210f0e211a3ebc7910e061f5c30647cd831a0f1428b810501be36940b9860f00c60ca417e81f91faa003a38cc0b517950f660c683c50a2e037c2ee873f1b4a05cc30783d907aa193438c83210f9a003c86390f08e3306341ec8061078a0f8406f8da5002a05cc3c882fd041a01f481f43d9807206341e28517020a037c2ee873f0c1e018c19487910f820f94124c6471b59037e81d80de81cb08dc11440df831a0f141f08517020a36942a981731ffe037c07285dd07b21c641ea86510e860934514803904911c6630785dd1faa003c0b9806303f21d0c72482fc87b31774674860f079604142ee8fd5001e3ec40b983d900c60f542a6c0391e850f660fc82fc85171f1c1ef42498f3234cc5db8f0683b707e486d40e581be06341e283e10aa60f2c307828b007206341e283e101be153428b81051b4a05cc30783d707b2193c8978063001e094c0d081f90492392479381b9219d037e0c683c507c2369428b81730c1e037c381871901ca18f40ed82f911860c6c3e5856d001e00e412481c51f5d230e31a874283b7039431d86350e060f0c00a817305fa0f9403090d50419039638c8703020a154c0b983cb0c1e00e407282f90bba1d0c72483d5225e003c0ed8249178e069c4618fc88bc306e412440e582e60f2c30780e51a160bf407280390aa6183c2f083d503b62f1c7528f439fda1d62752c97f12d63a944c34bc7937625cc4ca886b1309178601c80150c1e018c0fc907b0eb1076e4bb8989138a26648158bc6834307e40ed822881cb00e430785e107ae0f648978063001e07e47a140df831a0f141f08517020a36941e1817301be18f40d080e51c920c8c18d8461108e1b4439182370c193ebe3ad8f9f93da3cbe15c82bd11dd35ee2718958908f003c133870481cb0bf40728235108d039600a80e5041906862ee874281cb35ec00740df831a0f1428b8da507c21774082817301be03941ea80631c920bf40fc82150e0a003a072c0391ffe154c0b983cb0c1e19343e6800f04b6211c17e8e491f82118481a40df807206341e285171b4a177408281730c1e037c1ea864700c6039400a81a11af6003c0fc8257045135ee3828d69842a0bf206fc0df007206341e28da507c217747ff85530796183c3268d0b0f9a003c7d7825b20691f3601c912e8e0b1204247872281bf00e40c683c50a2e36942ee81050aa60054307856d001e037c1ea864700c606840fc8257045203967938dac81bf00e40c683c507c23ffc28b8105002a004c0b983cb0c1e193412d884705fa3c2c7e080df21e21f342308f2681bf096c30781b904921c143ad82af055607ac88780df01ca16ea699c9630ffe24d2423c1f90482408c03143e19b4a37fc86b800e8517))) (q (ReplayFast.packedGroup 6 0x5ac62f83b909f2097440a4bbd895e22ac30787591d4e135c5de4edf80722c5a12acb4504a93b06803876312ce21443e28f271d4b1b2c12e83591d6e0eda455c68501be22aa738c0391ce2183c8004e718072183c64f8ea50aa60014327864d0072183c2578e710eb21d6c26b82d31d4e1f145de853b0b613a9e4ab8c4d20152ef625787c503ce3e542dc86c90d96059440a41a983521b0c74041e7895e1f140f3868716dd079e031816b03cd2d96100806291571a14221853b08d90c5e18b8b648c9f00e4307864f1a2d1c0e10b88aa8c9f00e4327860f0e05193e3b5864f0072183c35d8ea5177a1e543ac8623099a23d25dec75b0e7e2e640e78bbd20593a9600280391d43183c7a24e598f8a35be0b68b2e8c9f001401c864f1add393e19087908c9f001401c864f1c9d394627c816f8282046c0b7464f8072183c35d876b1732069c3ad82af1a8a193c1524d6f937a246c6b788fe9c9f23f448c8d6f137538b661d82a69ba312b40314dbf859e0b444644dbb92961aec4a64d919282306c4ab4d11855e344469b4d5f8ae2144a29bc5370a6a1f7a002c741000934ce06080329a2f40844cc4d11815a0a3a687d0b3057a240433588fe99d325ec4e98c2313192e3e0908518800b00145c780390c1e33a432287d69a17243415a892699eb243c15a892899d3183c87342bb85760a6a178c30d04de0bc2669c2c905a6232a5c7c741171d2f4e47682bd124512462ec8490971f183c3218641007243bc01c8b8f121a3b7c3ac4b8f80722b6c3ac82c911e2138c47a40058bae0012515cf271ed120ee18e8a2a90371f1c1dd4813889e39923d7c96b0a5a25c2357d08314b5141e01c8e37140e1642222c7af143d0bde2bb8ec0851725ec1f4899c83cb1b4c39140058e7a00120cac36b06d20032002c0df0c1e1f240028195088a0a2c42d810d05ee36e4889844303ca40140a98e4a83cb141c72482fe832b393410481e50886112432f819500c61bb40829005210911163a080050f92183c2228db92226112c2838343200a054c00688510ec6421a283cdb92226112c283844310363c62222c7c90072183c3ad800501be0a2c17b85df222e11240f2883b00e601d401980351f390bde0868cab14b6146485c9005088611240318b8f00150a2e22583c90cba123488941e59c9a08240bf84490cbe091437640058f9200e400289d703ca1d0449041e593a2272c4ea86af0b8241a430785f70dee1d6c3ac8407059225f43228904800b1d043e485d51ffe00e45e985c300090686289850f020a10fc03140058bbe07940d086450f9200e43078005020a042c03182f7088a05fc0d9828a888b0414031810b0072183c101828b801a10ec14542f7820a018c0858cab1ffe00e417b82fd060e0d04063844513a6308c4bd44459026111403a4813888a215403b80171026216457d8f5c888b10fc67a42f7820a018c01c820d00ea10fc145c50f145243b20f2c1a10c8a1f2401c860f03323ca46ed810d02160a2c183831d05ee079401a8ce91ffe334c0dc90e1088a33d6700850e85ef183c6698e77054a0b7c064428b9bb6042c0868fff0c1e0bf40fc821519d20a2c73b8dd100661114287851b084e3fdc70a82f68517042c086803919a60a2c898875b001e0abc22283b1076616ac2874ce99392273c4e9897b15f62672669c9e315b532ae0868a5b1bb60bfc28c8a29025a11742a841a18f9206845e9c553007244520d0c7c917a606845f5c10b000b376c0024bd38baa3ffc327c0390b8506862ef81a083cf28a421441a18f92193c2ea8fff0072037c30785c303420014082806303ce2f4c0df8d6c97a700e424f843b08da28a464f41e78baa170c0028bd303cd001600282fe97a70434082807500c610fc2878a291fa5079e5e9820d15c9068630780390c9e037c030805d03ce06846d644298b6e10a42da41e780723ffc2ea85c31bb604340f38bd38392284c44a800f1bca02ec00b82ad18d238da509ca1300ed2e3e0a7812b01392cb62758f4c94e340146554a298a7642b24f7d00513dd0676753819c93df1b2c6be48c388921b2432e47c98e821f2241cc35903191f5e83b87588f93190432180390c1e1d64800875b1fda0b2448747af888a01da2eec445001d109e0308e58884b0bfc181823f041909565b7806284a70b3c570417384460d0206fc1730922094c12a87ab01be119c2ee860f00720f947e9863f0f7a1f5a1d1c00f0216146212ac0df04aa124412980df0bba1ebc1d18467078a14640908e4f0026043c0a080390c1e40941f28d91084a109c31d863f0b721d643e4906f14e241623d7c5dd01be119c24882530a360f2c307833b07ca18ec6c88039205a14fc03182a11a163f9c6204703930e31344cb449181be09542ee80df08ce0f8c00983e5084a409419d82530a36183c6c885190a7e1c0c01c8491021e05042dc87bd107240b2248c17301be119c2ee83e304a636446df87030a7e018c19d85190796183c08582a109223f9c40b9124892312443dc87af001d1c0e06f84670bba0f8c1298d910a7e0cec28c801307ca109c21290250e06393c08781410b7200e430788c30c961d643e48b3120b1230e30780390c8e1f143eb47038072037c23385dd04a6364429f80630676146c1e5860f05421c0c7f3902d1882342a381c0df08ce17741298d9107ca) (q (ReplayFast.packedGroup 6 0xb1450242f180f601e437441f78f7a2cca0f4c94b129e24fc4a18afb1299078680885ab000a183c0f081e90e8207dc36f803905e236b4248c7bd1c790ff669d86550a7e3fd2178c039001e002c3cf41e98dba11246f98a290a1d07860fb80050b56175c30790110c8a1d0465086df05e241dc24883fd10f61f2432d85df00721d1c3d587bd067208a40f481e1207d1f2628c8a2702111d1e01c836706ea433a178c039171a3794895889083ef00142d585d719421d0480880390c1e1e9c3d8865f0f7a40142f181f705e21f2486742f1800a1ec41a187a70f7a00e430782f10e8e433a178c2f11dd1328636e8ca0a0ef28a4769850e9feb03fc2884ba581362e9428c845d0a253a6674c90a7219537ce224821a85e70bcc3d845ab8c1e422400281750c9216ac808864b0072183c83b8ff50eb21d6c26b9059055e00fc6f987ab048e42e485d816d06ed37ce59987ab048e3de41ba8df29feb00e430786dd0906123435080df1fe941de00285ab0f4d40b63d5824720ed281e2248a6c8b5700e430785ab20591f263a3837310a116ae80881750b563f9c30780050f7a42745118a048b57001480887bd0f9205d432580390c1e16ac36f87a10eb21d6c1579059067a28145038929189a24aa502c03921f50cf687080c31ced08663488219067916be4af8ee3126116ae00290110f9205d432586490072183c3d887590eb6135c82c82af007e42ec2d585af0f0a143c1ff833b140942ee85c80f51cc20dcc6f250b9828a053c07a509d807243fa6f9cee90b2237cc5114e57a13a1de43be8e570cee0c2c4b24df3801600346f98800a16f0b840c7828e941f110c50750ad8dd21ec2849c14b0f6141be1b2836710a1388e12f83b08f9300140ba86492022128c3de87c90d42037c32580390c1e4224711906f0a1d422601c902ca0df12147fac759140b135c50290589c4740e471147c982ea001436e84490f9229b47afc46b0a1d1f2622480050dba19720bac7c902e93d161b88cab00e53cae32090829dcf1b1c3408ee71ebe197c6298f2b16de404c1054b8f930e33347384b738282046c7fa42f18ed20bc2510c36f1a9d1f5e2248249171e2882205c68320090d4e3d98ea084932d144614175800a05d4808856f0072183c20584af0eb2135c76a905882eb00e43078f4506a60014808906f04921cfc30787d70c9a05d428d8fd116e6345e4c684dd13390d4e1a980390c1e345a7a3c36d1e8e3c22843c00d001e2002124c0390c1e092420550838072183c8764fdd8ca2273a78cc07b00fa1b4c1bb87ac82eb12bc2b784291fba13e478c8174a0f70dcc3d4507786ea2142837c0050f724042358d0390d6243947da86510cda288c4ab8eab12b941a62b7853f203305ac2db500185ce0ee27d8c36f1a5201d26f6d0a11bd93d7e750857709613b9e02f806122313a8636387a687c3112c1f04e7986ce15e43d64be1933a30bc7af89588fe31fc454a886086a70d4c8084a318f463b9c28c4353800a1b1c2b7835283cf08045f08a3110b5001601c800503ce3a82534c5bd14d20f342e741e783ce400401c860f1cf2079c82c8b9a9cf3246473c88de89e7245427988ca9ceb242416588ce97c3080473a4a518ede1e520f3c00503ce192c3248fb114a200e483490191362183c5f05069800a079c32586491f62294480c905d93b62e6a82dc10d00ed4066173803f0a7a1f0c0b684f9166210a42b685711cc23e1c6f24a51a002079c01c860f2032294480080390c1e3b6676c8f0d21f529464b08a51123140663079018a08725841628918a07f0a94867503b8b7a2ff25f0cbe1130d40d627c82e5015a05a465750018e7e3ec601c90011f6140ae4d884e1132d409e4db84f311c940961f789b49c8706cc7215023856a2e2a810c20902fd40768498966a0332594528891ca01b0b14465500183ce001401c9001138e26ec4c3912117bd400600280390c1e3d140f380390c1e1d647f684dd1f913fde29d84a90b613fb64c583ef13193f264cd83ef13393f061ef82fe9f771f043c883bb02ce29fa7d9c2cb11cd079e0f380391f63183c4c78c4d133d35fe0a98d7e9f5f08fc17f4eb784ba1b2c75b47d1801e1f427d0c28f039600440574f4d85c2065c0f54f4386120b141c54f3f928609bc4884815928e09bc48a438f871e2422405c26505c21f147a083b28fb71a1c40a430f8cfe0c3c66a47d78c8e102e01c860f0fad00a63ed880b0052102a794c7791112439278cc11b0a2511de0c084769e0f1f145764ec785ce05b41dd4ec18896086a0f3c60f03ce191c753c0390fad39c64a58a9512c1327e3e2816515d930866108984977b110c7264b17888604ac031485f90c614b442f48ab99563b1c005481586460984100819704511f365148f3e82e3290413181708c9f393465c81ff88863c9a0c9c1ff032509567938f1683cf0014327864d007209540f340bb801602ea12acbbd0d06183c29e87bf095e1cfc3c888ab148636b20f3c00500723a8473880050c9e193401c860f102a23cc48187cd0ec6183c87e88ef162e0abc3e284af11561e543cc86ad068609540f3853f02d615c42b68c5f077213e412e90e11a6d205640a9010977b183c64f48159ce20014327864d0072183c25788ab1dbe0abc16782d3177a15c42b68ec11d4e1f1425787950f321ab41a182550a7e) (ReplayFast.packedGroup 6 0x2e34302517b8912121430251798c0e12343054e3d9c7a25d28bbc6ad06f50fbe1f788e4a2eb0c1c66a4a1394260f5c03b5173894e15b43928263073628a42db517199ae1a8a8b7c267042a087c17e516d844a068a4f7c68113dd068652d820303f2068403a516b840234ec3314fc99f92265a706c26d1c190fbe46f88e307de237215dc2bb12c144f649d90c112653afe75f810b195642140394ebf80f201ec89e4d6d97b2239a51cc9191242247c75f89169173017c02e86aa90f335b44c34849909221e445c8a38a2d3210443888b114711a9e23586a685670acc5eb516784b645960dc81f28c2b27244e085bd0c293ebe7d78302a2c71c9c38e823b04cd4586336891aa2bf1df466a8fdd0cda3ed28aec25b03e5456e4d889bb13923aac4e246158c2a29aa25ac4330862118425a4e958a323a54289515986d2362a5c5c2b11715455e0cc85e8834b088c0d2515585fa454e113834087cb11a41f24a71844629c28a4d1490541185e30b8dfca2a3112428b514f86da2fc288ed11d13913d167d8800d20363d1240ac815130d28fe35590a7147d453602f805d0d4d10967248063020a10928a5ce6510b5297e52f837ea293142c18051479f6204dc7a28894a28b0bdc4284c4780da37946238e36946328c43324bd59bb608322fac26d056217d45ea51438af20dc43d5514186e23d127d8cfb1021a209a7a2c10b210a01e42bc913d1e8944fe1b783710b2144f622583a29f631b7c1038fb10896199289dc427214d44e61b786df1af92f563b18bd49873256461c899ca26f2a8c4de4fc99f922652860d0c11271205640a898ea17b1da43b789d6857742f44af41ab83560aea89ac1f503e208dc0e551338e620c2c7805095a12a24d2011c0b500450e3e1c789209dcf0dcc7ac4a3391ba28cc4984d938dbe1eec12e86811b263b9a205c40b1a9d17d62fa8ab898cb1c94632871e989f0d94627513191ce28cc49d48638016003c0068862a25f1a04802512d88ca12d287ec7770d6143ce12f819917b13e7627c81630b693e161ed806295c713e42578ae295a712ac56946bf82c20ee2052c0a50991008630b80208a631afc298418589ba061233cc67b0cf132063c98c80867b3d6419e4ecf9bca3e721c9c7c3072539562c28f849757054c76741a98e9a06a2596c03916592a3601c8a8c970b0c9472a47578eae2eaa010cb850041061600f81848cf31da433c45cd80721732773d10f1dcd22ae08688aa95b31d3c56c433d85ca0cf2863c03921f9348e69190f29f3b01b47ce43938e7e0e4a708c74f1c212db616a8b6c984300e461041db86b2076a805c0392015426603c90c6a01300e48044f8580722d4a767c0791f0932a63aa8ca8948f19645234eb78f8a3b3a611c039184516862d08eb687fb15c41fe47d78aee1f5a0d4c617035134466888d449cbf13d472f4a8d8eda2a327c4c6211f113b2e3e28eca97bf00e45ef49d980722762581c03916052f4601c8bd096c700e45b150698f7a41a2811c03920453ec636f8fb0892315d42484f4d84be3d32848c69b21313e1e8488784984b00e46124dc9807237226aec2db1f0d313601c8c4c8ea31d446ae4b0780722c1a683c0391a0d350e01c8d4294e700e4539512b80721d7a4fcc03913f1211e1778846856f0e0c15b4e138ade384a4f0c27713c13b5e03e8ed6a00f1e4c8034f658f4a3d92722c1411c8938be1e28e2e80a3089c0284bd985ce2f62892c0a50a5e22ca890c9612233286c4b251179436247288acb9b12bd444e1e58bba9da328f47688024a21f1a04461510b8f620a9c36a86d321e943fe4c1897f21f7255c532890ea13f427c49950f188be1a920c1c669030543be35d8c36a1db156c55142b7a04a0adc46550e783022fa286fd0d7113e198a86dc6490f6129161a28a44a04b0ac415988d0948b09c45224fed86ea3d723e4c00b001e39cc3e4805f08ba043c2894b8f936e26bc4d89025137120567f68984823b205439d40af971e272204cc099023a02ba86ad0cf21aa1542867c46b219d435609681270775433e2318726a18b004c3e48518a17f399c4d84fcb91122482640cc811f9542ee12181caa14f11ac355509b931e267c5b888e6a10f003481e5077879e25f25aacb5512f941168228952a0d7288c4b4505f8016421a822d10b129d40fe1e78a6b08ef11dc265502f82f200d27fac9491f6a426a6e0cdc111e92db661d8b6c9baf375c4a04fdf933e1aec4cc4ef795aa248271ec9770d7625f26d6cfdf138535b64c486bb131d33a629d843b0a1d32c601c873a98870dd42c84b73895a3d02536c2f11cf1289e2878ef70a310aee05c82ba8853283c53641e182ea00140f084290eb640423e4c489089d1e7e05480728eb7384c29e87b50a1e122462187aa8e8f38a44ac464980f6417a2f1c3730f6110a60f0873d03c205d4002864920221ed429e84291c261b7436f8b730a2516ae3db87a686732504714894283c316ac80881e10072001430787410671177e16c80c8867336b4307803903ee35b20f0c5ab007205d43228ce90b561d0432281e1202200e40ba80050c1e0ce43de81f70f56411465885e28673183c0028175202207842d585d70bbe1d0481c874700720ce486782f10eb6122462186e9205e090411d8513045228a23adc50f0a3641aa3a3c0390f4e1ec43de85e30eb6)))) (q (q (ReplayFast.packedGroup 6 0x398c4e4486793b606cc91e472d8366276c2a986310e5a25e443589c68e5b286c61189748c63492c4c541b3823a34b471d8fab036604743718d2d13b638a4626860f1c82219c7588d44836704743718d2d13b6262c0d990511fa249143108cf5130a07146da41b3a3ee25aa08ec63113b606cc08e8a2117c1047639681b3023a18c40ba89db15ca30846c58e29189a0abc6f38b9b0c3a3d1c7edc95f11de096c0cd81f503da00fc0dc91cc9e8f38a453982b91e8e3f6c6f888ed119e489c4914fdb9206239491389389e8f23e446d9227125d379e4b08a7305720b3c46f8933244e23f26c5c95720a22fd416782d1125223cc91388d4984318c44ed86d51fb6471c71482af13c6362c83d4ae58c62276c510c6d50f661cfc83d91c2836718c4510872d13b606cc4cb899912b230bc4ce876516b624443a08425973626520d9c63106de0474396817513b61b542bc8f4715ca1d0487d8e29189a0abc723825b18424734066803f155647bc0fa823d0366109417e805f0512379a87dc9871fbb2e6c4c24f478c62276c2bc85771fb6471c71482af13c6362c7a34fdba1f6260a773c9b10c3625c208ec11d0e5a39a64ed874119c73f445a5d1e712ea204e31389ba823b1cb401c89db102643fc5a58fdb207247ac6718fdd199a14b425b85c102392d2e318872d02ea1b542bb87b318ca08e46a748138c62276c2bb8ce310262d2a671c9111e6e25625a5c6310e5a2d2c4ed86d5238e38a44f18c218372338a5a5c97f130e21b44b5472d8e5a1d04928472d8c62154c928873f184248ac5a591a115ca276c39686d51cd21ac46f090309cd33e9c1f38ee71cd249664ac925797ea24aa734c0391ac139964b382b912711cb64ab9051055e0ae4396892895cb1b541b7810d15ca0bfc11a8e4909561c84028845f1cc930863188e6924ae23ec4b986331841495e4ed91c11fa149561679050a4a73ef4476481380260dbc0868d4f10263eba928c9db0c62471c734c63d10cd18c67348631132e493e4bf8993249b2f6c4cd46319cd218c44ed924d249e271c30e89011dce271c5008936a49f1864317896111fa3b9c5fa8932a49b4934626898aa49b313473489db2497286c4c3524993b64792734c63113b63f4c720899b0c4239a2720d2450aa639049248741137d492601c86e30c4e18a44bc89011f4e491e1f38d609c83183c31786210e821b8c72088faa48b262c31092438e822612318c631136a266c8dcc96521c3299448e46318c623f4c4f88619132e26c453289608c631b8c31889db21c236d40dd91c6a1c33f4c90890e1136a266c5328964a1c318844d7899514ca257a7d3c63f237118c64ed923b0c621f3c8708fa713c249064ed9050a47f38a44c64631a0221cf443386311fa548f639e91e4a4773f4491cd1f512ea18b44e3523780f201f48c28cbea46b1eec3d35233894a1c82918cb9b122d48be0de8f12a45b08346ec502b9f1a41444ee8613205548ae31d8174a453391c7c6522785be00fc8b352259c8e40a22f0c25b0bc1488e01f8ddca44318a44804a45948a258290fc9c11596272290ec07b089239ca8e2d1c50f611bae86986eb1195486e50d8894a43306640f6521785ce1e6a087c05f087e01cc087521597be005a8ebc2291fa1115e8eb894a88a7115c2298588a427273c2df89c0a31b0fd41e44421926210848c65211923a188448b520f808210ba906c91b123a339c48f520b89ae4142904c3650dbe1eb2564c97b133a2b244e052078c4e3f42902c9c92407286c4e95201a3b624ca8ffc74123cd47f63a089baa3f722548ed8d13126547e616c82a6a3ef18b47e851f58c32186c4bc509385e2424a8f9ca1b139947c630d8f8c93ef097c4fb51ef84c2065c0fa51ed89262efa8f5d03921f23f6a8f4c36d2385479e309861b12e547964ef8fd0a3c70b147c651e1912a2e6c82f51df84c207d41128720a3bb27245cd89c0a3b72fd44b051d9970224628ebc919061a27228eaca1b1389474e6a29050a3a30abc82851cf86ce01c28e6cf3b20a1472e3168972a3931ec486d9184a38f351c82846098f62471c1b981bd1e22121430451c790ce0dda114c9d30c4227020ebc25f0762075c11445d98bb2037a8e2c7a706ca1f3a8c1c8fb057a24c2696c7bb1c71219e3718e4090ab15dc2bc80708ffb460c00745dd8bba215469681b70dc21ff242ac8551652219a618c1611861470e4f19050a383189c31488f0a37f06ec19351bd9f7a24028ddc3f5085546e60dd8608a1b71b8486d50e186e63cb26c5c5770af21e8c6c590e0a36f15dc2bc800ea36b002c0078030a367002c0078016948b237c4cb894b148a24ca8d8c577157946be36d8e40a35b1b6450351ab9816321a8d4c6db0cc92fae1b88beaa34f042c8d2c371233534b600a800d07f61b8c69651a386de3cb28d0c6e300ea0fd4302519f86de3b328cec6e107f21812409c81914ae204a8cdc07917a946665a5800ca32f0854106519592ce0d2449c51938916123c3024bd597aa0c128c8c23b046e181a8c7c23d0482181a8c6c99512621b9c46e518b84021a1c32f4d859b0a270a8c4c6030e41206602f8818a30f112436c8a62a30b45f403789ff0c0d22ae0958faf1155460e1fc8a10a30301f403d85dd0a1d45262a0832b1482150c18c8201229145fe4c2899513863edc6b0517d8c16) (q (ReplayFast.packedGroup 6 0x24c2768c95d12ce3b444b14fed8e8240f2768ceab12bd12764b18bf51269102e4ed84d9000e102c24e87b70e7a310c8f287a70f560d9c51e87c898871edc70b449d893a136400390ff18863b444cd8025147a3fb2621c965004a28f46214efb9df63f42768d0ff093a001c2058ed1147a26d439f90e09da3001c26c91a11da23ddc85651a1936a1f441ba8024a2670dd44314ed18e7e299476850ff93b6102c378923c9843085c106449d9842276c24e503d93c638a224ecc511c521cfc4f141af835e3a02205c4d9000e12743db8c070f562af41b3840a893b001c540849d136a266c39f91b88bbf002c03685de9eef0dd47f88f79207912764ed849d0e7a43fa24ec73d093909464fd81bd223a3ddc128511d837a0c9a24ec9db000e49041628a810e7e48447e8402f818647e2015c02f00561274434487d90fa44364c5899b12ca440e24d893690fb276c43e90ff97be257a43ec9db24820ae443e502b8c5a18bc478501b86e2406c8d94feb857227e2720ce41137d3f760db91789fb7372c91089be9b9718bc6e54d2d9a5a26fc31389789f57261c4ab8929130a36d63098ee2815f36d40574f47943630ba781c9571dc624a26c5cd8b137e398e4c58e4193b225e26c5cfd11a5b18848e54c2192b2276c92b472d856a27c226cc9db000e1cb426c86d5166e178c5d2d0510e82278a53cc9390936259a26cc00709b22e9469681e10e5a276c6108d8b00f201f48e28b8d0476480c6f389b5129e3f448288d490c3a0abc48e8a791201379e4ed8a1a9b1730bc36f91c48e5b2e940038d2d03c213644ed8d8b0daa2cdc2f1872c9b6b2e6c82889311b270ae44af4d8b974a4922696c00706de34b436a87b09a5b13647d88ba513b649247e9911d0c3218744808741123a414415a82af22b224da617c9b1138e272473189c4984318c436a8b370bc631425d2c9db00f2001c766919f0dc60d941b98fd10c1e47224f5c2b913d5136600384d915cb1b5451b4a7da08638a242ac5df174a0ab22efc2a50bbe0ab226cc73d09b24922160cdcd058113664ed807900fa001c766919f0dc62a0471d82430aee3cc426c880d92be2f7c4b244d98dc6001c766824300f2467c2bb84d91502276c406807d0dc6090c798837310a928fe3078c4c8aef004c2bb860c8ee71dcc6aa485590aa288649b887d97be24c242ac2b9180520360038ecd06e6276c5fa892e8aef0f1c73944d9800e276c71d89571d9a0dcc49482b900f201f4026c8232309001e2bc8577009a00348db800b0fa23d74431800710aa214426c8e37188e3ba46f8859116da0d8c4488daf1805136644a886309b20034005806d101a16445ed801702ea21f482f8fd120a2187415a80bb1122099453d49eda0a20ad43a0889090fb13645cd4855809a15dc2bc87d11bca01b47ae88550e7e2244532859106c60ab242fc89114fa02ea42ac5770af2218c7ae84d91c6e1cfc5c08890800f01342bb8579001a46dc005803700da229c003885110be21ac00b86cd10a921ae005800d2205203626c8bf4800f46dc2bc8577001601b46f28f5d10c62034435859116da001c44880bb059238a2435c5790aee3d74431873f20c62242406c5790aee102e7ae840b1c6d126e15c8e288817218c39f889103670ad4714411d80561fca026c1b3009a1b7c406881f09363ec408e89db10d6102c2968fd113be1d044f8850d96fe1d5a205c04d13b606cc205811d0936203443586df103e1432435c6df103e219e4d88a1b1369203624d804d1f6204740d9840b06ca276c36f8579101a1eec12e81751b26337c38f822b055e40aa406cfd120a23bd44ef82b50ec31d044f84757929e2f6c4a5450d93a62f6c4e4449b823a276c4c3849b1436262a24dc04d1f6206cc08e898713b615e46c98fdc823b06cc696804d0816276c36f8553023a126c4c9899b185e125c4b68bdf132a36d43a081c51fd5126e08e8039009a276c36f85530936491c6d1449b809a06cc696840b13b61b7c2bc85771fa2414430782af22fa46bc8c786071a8a34dc32f86650382112c28680370e8202a47818a3e823b01340d98d2d13b6262c08e8fd088171edc62741b393b601347d885790aee06cc205849b02ea1d84406895d127a259c4b087571a92242a406c40b009a3ec45f089db0366102c2bb8579009a3ec424d81750ec202bc7e890510c3618741628f4723fe24323b0c04d1f621cb41b989871fa2186c30e896b11e6489c7ac88d520a6243a396cc5117c21cb44ae892512c21fb448587579fa22e6c828861d23fe0abc7ed472d815e3f44828861d13c63d1c8ff449b93b61f3c68991fb09363f4430c89b5133625944a7893713a644cc13887690ead126e4f487608817013420581b31fa61cf44ef41b393b606cc02688b70dbe3f44828860f1e5e181c0e289ec836701344ed85790aee06cc3e78e2b163246121f6ca23128106ce02689db1fa2183c8d7873f238d0476307862f235e23ca026c1b313b604741b283ed009a25fc4c981b3249a265a026c1b313b604741b2804d07db353c36a87bb04ba05d466f871f23a208ae1d983b91e4e3d041138125067d01360d9803913b604741c1822b0aa61cb4200863110ce21ac45e887d136a44344e38bcb1ac2162c2c48e2907da04cc06887d90fea2034026849a90d721ac4d98bdb138921ae62686191362) (ReplayFast.packedGroup 6 0x102c0388007015e0e5436e87a70f7647921cac0070306102c1a98071015e112436e89db09b232fc61991b10d6237cc3328f5f072a227c4518a0700c60c9c6889050815f192409b407186a6102c0c184d9000e01c42ef8609015e0d8c14b89db0c62115c90188670e8214b44ed8a1b2195115e4e4910712961da43a084570ef902be00384d9030602bc2efc00709b2276c0c185df00e21d943c4867906ce1f4471b87ed0e821c3a33cc9db030601c42ef800709b21d943c4829710ce3bd414b87ed0ec23f4229bc67b0a6e19e23c4c86306ce0a5c3184765997e1b5c8e746b597ea24e22efc9db174a01c60c184d9000e01c430485df06c60a5c92445df800e13640c18071015f0d4c20580af1f0e3fc41ba885110c6002c3e8852d0fe102be3d88b270f5501c61a9840b13b6136403880af0bbe0d9c8f045df8306102c1a98071015e276c003829723c906be35a81ae852f1eec7d140af93b602ba038c3530072102c0c189db09b2001c65f86d700e21e9c1a183671f0e3a3c0a287cf17c2177c6ba860707f6069c8e18789124a24f41388c9711a20a5c15787651e5d1e268e19051239a0abc4f58765836e1e7c66545df8dae18ec31e870d07f6197c453817d038d0d4e0c183530dba001c22487890f4d0d4e39e83528b5732fc36b8f871e610d4e2d58183000e0d4c4cd89db17be26522d5c73d030616ac00384d90bbe182665f86d706ea01c22d5c73d030616ac36b80070bbf0d4c92445ab8e7a060c2ef800706a6276c51080070b560d4c24d880c8bbf001c2d589db18a1102e0c184d9000e102c2ef829106da04dc75f8c468bbf102c0c180070bbe1b743eb8c4a8bbf177c1b8835d09b2276c71b8bf5227d177e20580071956060c75f84d905e6451c09b87b110c6003c00687d10d8e2f6c00b440b8e7a001c0c189db06a613648f282f3997e1b5c1b887a700e211248c38df31461060e30489db09b2001c0c182f306c62ccc3d887bb0dd212242059051055e289c153440b8c120bcc0c1800716661eec1b187b105e2102c65585df09b21ba44ed863123ca30bc7e88a1b23ea187450981b5120117fe01c89cf13a6186463045df86c6389474442f3830618244ed84d9000e0bcc0f085df12fe264c4958997249e1fb448887410d7e265a2efc183000e0bcc0f0840b0c12276c26c85df0bfe1cb43b290511fa221ac30d8cdd125e248c3a08d49120d33763a082bf056a0abc6a28d0b119609945558bb197b205e40e5486b936224cc3f6874112311d968ad86bf8f7641447e882af1c8e099430991e712622cd415f905f11ba0d9c35f472d939224e471482b517363aaa2ffc987173626143a08cdc8bbf40e44ed8631096e48142ef91e5220a21ac8288779098e199c7f68d0e8bbf276c7a342f3800e276c205860903060bcc1ae85df0bfe1cb47bf852d139a1d944358a6f8e82423a435c93717022472396c35d000e3dfc4da45ff93b618240c182f30bfe1d0437890511fa21cb477a45ff8de247922efc35d000e272450d8f7f13a50bce49480c711e60af482841838c12102c26c80070d6242b40c185ff06c62ccc17986e110d62ec44cd9105129e2dfc48e824d0bbe00bc4808a6f11c52ec620584d90c1217fc0038b330d620bcc370886b030642b44ed8bb10a5a3a641b189db049a1d046e58fd09763469c5d851a197be26ba5d8c91517be41444d78dc90592236c12888f890d70a448d08c468bff060c85680070c121ac420589db10d640e42ff91b3136a1d045d851b393b6102c30490ad030621ac2ff91a70e8240e400386b117633f9c5d851a797be1d044d745ff800e1ac42ff852d1d31295649582b5122121ae0c190ad000e1824358840b13b613641ae8c4b19561b848d3831b14aa1f44007800d0a5a21ac00b51a7800e1ac42ff91a7126a2e0448d51a78a5a41445ab919d926e0ad448e486b801e21aa2ffc92f170224520c1c0070c121ac420589db09b226dc4e789d3233a0d8c17986ad0dc221448d3891f05aa093401782a509fa01042ff8603096a1d044bd81831381469e8eb905105960b244728251120546861b1810b14aa2f540e18c72a33b276c20580070c121ac48ce874123ad467649c8b81123d42b600386090d62276c4c590ad06c64674487824d11e618bc7e8519d8d62262c8288bdf05960b244c288d504a223ca856ccdd000e1ac44c58bdf2485337667a90508d631b3491a46098c1242b466e840b13b640e4358874120a243e4296895d058a2452899c375005d43fe4b0889514e60dd401788de94cb26c45cd89ae8c13182420589db133a26dc4b389c917362994755c9c1143f1d0448f460999ba102c8568eab13b613640038a1f163243fc36687b106ea3c44899851b0a5a18244ae925511f144ce81c86b10e8243e287fc7cf157a1eac7bc83751eee21ac29687d0943f102c75589db09b2001c4b390ff0d9a2c643d8837510a2467489990508c131ec41ba8609143d44ce16882c5059e239448f890315763f7469950ff8f9e0bcc55e902c99bb102c85689db12ae43fc82882c519b943fe358898ca1c32af489987aaa15b3aac148840b13b613640038f5506da1eac3e786d3188e469c085830502fa40f68e88e889fdb0f2c0cd85e89da329e44c64eab93b63aac92c4a5582162952755c9db081631447f68ed1093624e449789351d56))) (q (q (ReplayFast.packedGroup 6 0x1c2b787ab000e15bc1c184b30a2a37a424d8923000e15bc5ff85128a2b218c628905909c6058c597896a89671ba43d3410f8e5a05d403880070ade1e9c366810f1df2250a087c2430e5a01c40ba84b3000e15bc3d587a70d9a14542bc8f791fe2043a28ac4dd17ea2802259c0070ade1e9c36687ab0706218c870898b125231440a5814f028a3b8c26b90590c5e12cc7fb85b511e600fc862853f01ea03bc17280b083d30f2c85841758f3e090c0388515000e15bc0ba82f71c2e25920bac79f048601c428a81e9000e15bc42c9143112a3d744318c47001e002c006859109ba005c0ba89ed0d7d1e7e12180710a2a001c2b7885922861e7c17b898b2206266a3cfcf5d10c6126c623451583d2001c2b788590a2a385c378879f12b2218685189608a2b001c2b781e90a2a21661b687aa8a2b0e0c378879f088a0ae449584dd0a2911167148f3483d3450c003856f23621eac7ae8863188e003c005800d06ba13745fa886080e3001c3dc872d088a01c44c489cd133213740f491d48bbb003c005800d10b107a600387b90eee40e44c487bd12c6319c81b84dd17ea24d40f48f39059e094447f41e99c522622038c445000e1ef43dc872d00e2250c77c895880e311140f480070f7a255c26e872d000e1ee43de89650cd624f46738ded0e8201c224ec8ef05a623420f4c72d0eee111481c80070f7207a44a7830b093a0b1448e8741206d127600387b91c52262a0f4c445000e1ef43968039048619ac2ee849d05a20b3c5938b57140e001c3de87b90ade07846748a231a46233c47681e90a36128c27c803f23021d045ca4b5789ba177400387bd0f7215bc86d866b1446339c46788ed04a201c224ec72d088a1272593c66b07d91776335849d05720b441628a230bb91d6e15c89e30d5f1d0449845dd9dd22424467913312451276335905109ba0fb2222c0070f721274222898917c22732222c49d0eb6001c3de87b90e5a1abc222899712b2266c4fe82af057217744954445800e1ef43dc84dd130e262c3cf836d13fa0abc22246af893a001c3de87b90d5e448253cca1b12c11abe24e80070f721abc82882c51df62472357c72d0eb6127482882af057214542eec36d088b3a243bb80070ade32ac5ab8ce70a360c1c66484448a2b286c499449d8eb6090c003856f0dc23d5424e86e100f6001c3de87b90a2a25fc4958959133613ac15c896d1e4a27e44ca45158dc2001c03d87bd0f721374271898b12ae24a44b582b91e4a27e44c2449d8eb61b84003856f1eaa1ef424e872d0eb6001c2b786e11eaa1ef43dc85150a3641442ee8b5712c9177615c8b57126d1456003856f0eb61b847aa87bd20a2278c7cf824300f61abc22286e1000e15bc3d88fdd036e063c307863f02fe177417d85148eb7001c121856f17d61d6a406c98909ba26623e4cbf512c51d6e00387bd10c63d74623849b0b211cb6121880d0eb61f243968579228a29f2396cd17133a1cb44c647c9933a2634003856f23621e9c3d5902d20de29e23adcb270486001c2b787c90eb6381439e889510c63d7482f8a7b89ba2e6a3e4cb27000e384c121856f236229ec3e44b27800e15bc3d5853d164929ee003856f150246c43d582432286310c39e913f2036311c7f5905e901b001c3dc87b5101a29f242ac4ed1fa1203600387b50f7226343de8967133a29e440687a1131a267468b91d710aa240c167923e90ab094412688e51b92247a406c98d133a345c53c89d312ce475c88e89030fe30b3c5814243800e15bc12187f106e61eaa3f8c0070ade090c42a87f1146207845938c33185e20341b28b370f5a24dc4cd823b048a13748f28c4d1c52187415a890114f62472406c777101a1b543d682390e4a12bc62584eb09ba25b2625d259174a479c6264c3392fe262c36a8b370f5a314411c84e30e4a12bc4b54c2f930e265c4e3893309ba2cdc8ed4be19332428c4e24b278486001c2b78a3110aa1ddc3f886f1101a0d943d54b098c3219ac52c89fd15cb313452a4a59928222244874855800e15bc1218a3110aa296453e8b371da2267253ec9c91a2e480a52cc07d205a178a518c6e30f4d2156003856f1c262b94371875a8fe3090c003856f06de1eaa2bbc5771251090e00387bd0f72090c01c87f110aa281c4c5899b12ca418c48e4a07940e186476c4a07930e29f44cb4855800e15bc2f1824506e601e403e8854901b20343cf84dd240a480443589251403248c8598a2290d7137450047f18486001c3de87b90fe220364cd8959125629644cb47f1800e090c3de87b90f3e13745d287d789ba47923e8c9591dc624aa3cfc92912ae15de4f48ee28487001c3da87bd0f7201e403e856f233e1b8c76685e3048615dc79887610ed213744cd8959132a3fac49547699252255c4c58feb13091d8681c876123ad1d965fa893c8ec340dc038c0710616203234bc2bd0cf3187489545df82c240022bcc57918a9136636a907a88af18242248c331ebe46b2205c3c707f50e56007800d021f002c74a8e730016043c22743538d2e1c820c1c6350c0902be0db8b0880e3253c5ef8948800f102c0c1800706a601c436e81370f4e02bc1b187cf08921b7490e8519020633fa057c0070306102c03880af0dba13643d38137073a0e641ca81e10892276c22b8df30cca227c45181ed0e82474a22bc9db0306) (ReplayFast.packedGroup 6 0x66e3b4863f01ba13e426b82e7000e066c1478bd9060e0cc418d82650e82218643091d683371da431f82e7007e334427c8181033621ac1838331063621fc12c81d510c521fe003863f03e606ec4f6836702a22da465f887e93db1cac23d487f90c23ee2435c7690c7e0b9c01f8cd101c61f2443181d507760ec43d0836708f5218e7898de5017e38fc03947698ed20b9c3a080e309ae2c648f282650f762cd45558aef06ce01ba430c9f321991da617380dd0e821da4430828f06621d82430c76903361cfc3b0476981c60b9c01f82650c8e2aac5ec817910b63d040c7819b10c200cc39f83d50ec200fc32384ab0ed210ba430c19b05ce00fc060873f0ec2191c2558769031e066c21784690e7e1d84132872103e609140e5485f93e614744d5485b8f9207cc1d882a303951f2603e807904b207cc03783b08f3f0b9c01f8caf086610c40b384610f373d0443f80628ed30b9c01f876903e62f640bc85dd17c603040dc8de507e61cb22eec1cb00fa01e42ee476984ca1cfc3a0876193be1d6e3a38c4d10291d1e7e4899e8e5b00cc35fc0cd0c13063c0da81f08be731344cd45e388d21c9c92445dd87fe004c066457985ce00fc31f8cd10bba0fdc1fa885b0aee15e472545dd8e82270c173803f0c7e33443058605037a177442d8c150aee135c8be86cf17be27522eec2e7007e004c6a58f41051e065c0ea806302ce03b41d8814f019916ae0a783808af306ec5914577817e0584665456f990e06f460544b38906123c2dc4457897226b21cac9231112241a0bacf0f131d043e77189688177256426e895680e3263c83b89c2800f01c4003856f017631bc03880bb021e001c2b781751d42001c2b7920909220bca0bac0710176043c0ba80070ade344c2bc87a70d8e0bca0bac0070ade30d4750817486171a1c65b871e82eb262c4cd89c710d624da087c0710176001c2b786f1186a05d4185810f189e1afc24884b309ba486a185cd130ec105d61c180070ade30d4378810f1a2615e41ca8894826f0abc4fe40bb80e2001c3dc87bd0f6a02ec0ba8137129e274c2ee8964826f01c405d80070f6a1ef43dc830b12b2255c26e8a7900fa05d403d80070ade1b7409b837708ae4474792902b0a990c2e03880070f6a02ec3de87b9061616ac2bb45dd9446199c65045ab8c3205d4003856f03c204dc7c38ce90072286c54e8ed9218e41643a083e30b56153464845ab894632f22bbc0710176001c3dc87bd0f6a0c2c4cb898709ba001c3de87b91c523bec821430b80fa05d403d80070ade1b7409b837708ae4474792902b218d05d622486dd000e15bc53187cd0a323b0482d40bb800e1ef43dc80710ade02ec17b81751336262c4b28f7705e638a416282d1123a00bc47142f3801e421a0bac0710176001c2b782f30f7a05d4003807101761ef41ca830a8a0f3794036885e872b0e54003856f05ee27f416282d121463d74488913311ad0e56003856f05ee218c1ba89fd058a0b44487802f11a90c2e003856f05ee0bcc4c389971c5243fc82142f78dbe178a179ccbf06e6182205dc0070f7a1ee405d910d000e1ee43de810f821e090e4958933214624a2087c10f02eb25644308956821f15dc15c84448177001c3dc87bd221a001c3de80bb1256249449487bd1c523134310875a8177001c03887bd0f6a1ee405d856f021e25644ab8747055e3cec7978c4d197e183c3169237230a2554747814509f21e6a087c2b9000e15bc65f83430dae00e4087849b12863b8c3078b05155d043e15c80070ade32fc1a1803912821da474585aa8177001c2b78fb105e63d148a0800f0016225400b86190a0d01c60ba80070ade01c405d91b103c2090c4c48999138a043c1ca84dd23e5090e0ba80070ade01c405d91b103c20bdc1ca8243000e15bc17b81f700e202ec8d8899702ea1cb43bb903913361f2458442f780e202ec121817512861cb44ac830b05ee339c4cd424382ea001c2b78071017646c40f0810f04860e5636991730f590a6e05c829b0be6134a121c0070ade043c0fb8071017646c4396817504860e542ee84dd0f3e286c49b479f84861cb403881750176043c3bb903923620e542ee80070ade07dc71482b50f3e1f267d287770a3629ba3cfcb0912391776003856f03ee46c40f08ce91252262c3358afb14b231a44b58f4111e6128c170906900c6097c0cb8ec71f4207b21cac0070ade07dc4c38933138e13748ec8bdf23f9043e0ba80070ade01c405d872d0f4e0bdc087851b1a45043e2449127000d02ee0388243000e02ec4cc85dd0af2124449a898909ba1f2205dc0710486043c3b0839501763d744cb892b12b217045368e790d5a1e7c47a861d1bf91e7e7ae800702ca0d9c4bf826515de177c1db891111ae0c1c70640bb82ea001c2b7839503c2090c038810f0ec21e9c25986e90f561e7c248806d001a225471b91b51c5242bc1578a8301751e7e2c88961028a38a479d8b2f189a186c4aa4395848601c40878761000e0e5435f4761800e15bc0fb85790b211afe7ae849112b10e560038243096615bc038872d0f4e1b340ba86bf09220e5235fc4dd0eee2e943b044b390c612444ab410f8e5a05d40388243000e15bc08784b30af20e5228ac2af1c5112ce003856f096614544bf894312560c2c1a282b9071a29cc5fa815511ae13ac597896c8a2b)) (q (ReplayFast.packedGroup 6 0x263c29689d6830f061c2e8475b9de6182a2cac09f0992263a1e2c051025a119c1e2859500c51cb624091808e130f848a546bf800e24b44ad89a9134e1b1c40f46a19152001c462462b8ece18aa318c55b0aaa18ae49d80071259178e2b18ad88bbb35844ab45819e2a37922bec48703ad15e606a89388aef265447a896d1b0618aa2a4c5631ac112d66c7800707e30fc42ee897e893f36344238f1a88c334d449c429d955e429414e441f9a2a275a20dc9a3135619b44d3441592f60f3c4e04413895a458a1f8c5dd19310ebe4b3852312ad0e8e8c88b4086a3376c6bb82fe867b1dac3b689a6867727cc4d589b70a3a2632160c2b5042f189c70541d782a2038a000c7d9100e12dc6c084cf0fe600041f84113a1e63e12074cac313f60d844ff40dd87ea02fe1eb842e806f00fc1738863006a09946418bd900da058401b805d044a085c111819903ae0eec85c814f01da02c477880bf0c0610548ef40bf885e1c246924037807e00d413282e719062f640db803702c22d3c4318063034602fc81783f507ae10bc06e85df0776053c09480ec81bb1c2450b40bf85ce029c2bb403780be018425581a307b61a8c8c4842e806b0b9c01f80bf0746037431f886319a20cf4031803704ca320c5ec80e900da058407680a9006a0fd481740e98956104436784690e4100de1d1833d00c600fc06e863f05ce218c19d80a90aee002c208846701d2060405f803709f20fdc3a082c10e7e135c8c98605013a143c37086d90226107c2bc8fe7018e399c7dc433b87460cf403180dd05ce00fc31f8cd1006e135c1d7874106a20fd419d43af87b60f5419d435181ba0b9c01f863f19a200dc26b8741067600dc01f80dd0c7e13e43a082c123190cf606e863f0679037639f80dc8677485440042cd87aa003c1f9833a81d302fc1738ccb051e0e9c5ec40dd806e13e426b80bf01ba0f9c20d84150e82479413280e9159a1eec62b828c81d303a4212899681d300e407490fa83372e6c4c340e994ca45fc6b08b9b0ab6272a06ec741006e0ebc07480a907460d4406e807d09f2135c05f82e7007e066c16681f3051a2f640bc8acd051200d43e38b96875f0e8c1a880dd00fa00dc27c84d7017e0b9c01f87410f36332c0cd82cd093e0a342178a8b073e178a1d1c0bf05ce02b40b38cca86a31d0405f803f05ce05840768079006e135c0cd82cd17b20a34144836118610b3613291e4851b0b9c01f8bb103e5037601b84d705ce00fc06e80a900161d043cd8259033607cc5c691e509561c84234842e81bb00dc26b80dd0c8a066e32391e481bb00fc173819b006e135c77d803585ce00fc8f7806305ce00fc13284ab155610bc1ea8034806f02fc173803f166203741668037051a00dc16680bf242e058401f82e70c7e1d04431800f18290a361468ddd086212d423091ef00c50a363228647249100de05f803f1662404405f9217007e0b9c07980a9059a05840cd803707ea003c1a8828c859b0b3406e803f0c7e0fdc219849f00c60cf60cb825f17b10b3605f803f05ce03cc0548b3120220b343a09248859b0b9c01f8265094a07cc5ec843302f20fcc01a419b831e390c00640e38afa001c2c040dd85ce02b40b38cae81b33d3403140bf85ce0b3406183a3015a03641d780bf094612a46f2835f01c502fe06e819b059a1cfc1d786470c8a183c05f875b1daa0d8c2b9833c875f40440cd43a38336183c06e82e7074632ba166c19b0c1e0374173803f059a39841d1c16d1fa500160038004859b066c3228f970c8e183c05f80dd05ce00fc03d8079029e05840a88caf013e02b40718061075e104c20b83ff078e0b341d18c751daa1d6a1d1c6310d420e8c54f85488d43276c28d81e10bba1322318c9db0c610b360a780e302a201e403d860f0b66438c23689db0e7e0b3420f86a10d7e1e221d7c14f01c6183c1d7809707aa10b42548fd2875f053c07181510c8a183c00a83af1fa51afe2ee885f0991177625c84b71321107e8d089b4875f12a42168b3d0b650b3640a8f0f171d066e05f80dd007e066c03d8741059a005461642cd81ba0b9c0cd8161195e02fc061803f051b0a3489a419b817e0374173803f033632bc3cf8741059a379469f83f3091a1cb400880c10e7e072c0f98265075e0e6c3d68760859b03743cf80bf05ce00fc12c8bd903e6063c0dc85dc833702fc06e82e7007e02a405680d90d7e025c0cd843107e63794066825922c9066e04b83d51e82018c12f885a817f0374173803f0c7e218c05f8de507ee1e7c21980a909062b0c06640bf8c7e0b9c01f8cd101ba02fc0a7816100e632bc1fa80ad086610c423080e39e82388c03140dd85ce00fc3b4863f19a2037403d881b10c23d0206ec03f05ce1da431f88630336037407184f91bca0fdc1668f4110d6107c147486b9e8218fc4318de507ee1d045a780cd00261cfc1f183bb085e12943e342cd8ed218fc01f82cd0821218e0dd825903e5218605f807307ea352a40dc0dd0ed218fc173803f19a2038c14787c91bca02fc0a7807307620fd420fc1d50c1510461fb833b893e10ba166c0dd0ed21d040cd863f05ce00fc66880e309f20f54208846908ce00cc2bb80c101361cfc166828f0f9237948bc860503aa1b3c40d42cd867618fc26b8307063621840f981bb07020ee43e382cd083d2186132851710c1) (ReplayFast.packedGroup 6 0x1ef4482882111da2e84464816d1ad20c1c18e8f27063e2f8c7a582a50182310c0888df319ce23fa6f9cdf3054a005c5c68d7c9be728a48644c43860a05f411e81c917aa310c3338cd49ad30ec46b48bcd9e9e0a922a4c8c902da23a401c854917420ee41da821f1e9e00e41528ba186c60d5c482882111d91526464816d0a922be45d088f295f32be463a4ba1919205b42a4851b11d2240c5d083b506ae2dfc4764ba1920623240b68ded179a005c2538549007201445d0834306c60e4448291771ff52e861838903119205b45d083b8979b23242a4816d06c237cc1da83b912060c1c5d0c21f14523bfa2a4c16d1bda2e842a4801706c2030c1da83b9043e2f3427c804301da04a47a5833e979b05b462f8bcc8a93240c0b684a71b9e16ec2db88f109ae15b42b988f51b8223cc47b89050a4600e42638549080a3f425d0c16d1bda00e46f98017094e16ec2db84d70ada15cc24788f7120a1db45d08a790d322c647654af986662be2706c79107221c126f9c16d06c229e42a284ad1d7a16da6f6c25d1ec509fe1e78a6b04fe132a6a5cb330922352a6f5c363180e12443d485730476005a6f4c3631bcb207c36981d7054d373e0b68d8f89f216ea3fbc7f711a91d6e3ad86049b1b02d46024d77866235363e187909a9715cc00b4d35922235342ad80071241348e0a980e29a2b0d0c54640ab815601ca2bac5730ae9344605a88349a1f123c0714269876a0eec11c82688aeb15d400b4bc980b225fa591c48b02a2005a534ca3b055e0b7c5914a3b837a18f48d5488185be3dc2400c6c90d96005a37eced31b49185e0a281430559170e03d880086f31a045a286830cce1ab436586570d921b1437e87010caa1b1c00b814b028a344468785c3138227241bc8d15028a0eec1a189c1139224e448f8bc912060b9c4729023016e184c44088c1022a29a44c643798b7a24e4181837915da185c48145c38d8e1b1434186550d961b2400b8d111a1e3ff40a2814b0e021bf432b86670686170c4e5893b1a460abc69a837912a609c46a58aed147624126a5cfcb12a521d643a898e9a6b1a0c36586570d8e1b2400b814b0caa34441814d23877634522e1c6c70d8a1a0c36586c9002e343c2e14d1586060de22e1c6ad0ec63ff42e14d0f80720d0c356836b1a1e34541b58ceb0d5a0d0c3cb89529a2b0dac1a186670d5a0d84687906b06d633ac35685c29a1f275c83090071a1d3446356866706860c1c0288ff31dde00e43bd8d0f8f2e275a66ec33b0ef1331632f84890cc532f632f866508be113265bc7a70f52316c655c153002d328616d8ac494970da452541af8eaa06ba64cc30305fa052c1bf4c9786e20dbc00b4c9185fe20ec0908062856709b41594a5b8f0a296c0394c6f993a0d42634c20906050d36361834d1419319e3e2901898ab0d9c1b2801698a3050c2d94c4b8cee3a7a0e3c017038e4132621cab70cba383c21e8016972f2e5c4d14b4188be3b6c5a04c3382a23982617c35b05f930b636c86db8db6005a60ac35b002d2ffe4ea898f184625f22a5c0630a962fae12f8ec697c3239c15f893a976324dc5d2c2bf11c52e3e6628b8e972f18844d44b959b662e3e846905080ef18f413281ec80eb30ec126407380e601dc03a801696af412c7e84b418caa1812087cb410d02270c08789b9153a24ec5ca887f171e2d5c4be4b95821e2a745b6c93b16da25a25c7cce120a12d06362863d16822a7449d8e5312d2043c5b6cce117e92d0608789b9153a24ec5a087c112d20ae4601898e96af0afc82a803511cd2d0608787cb16ae1a044e189b9168221fc4be4b418c7a1b1454e893b14da2d025abc63d04ca2c840878a9d12761b14390860508fe12c45a0c03711ce325c4cf4b218d8a1a1439084590cb9043e0878a9d12761f145904b2781fe145a591c8e717e6267a087ca9d1276043c1328b2192d20ae4584c99f15b338a44c7415f8d0a12b438e410f8c7a1b1438f8cdf0e4a129c45b8017021e1a1c362866515b235d2087c63d0d8a1c94253871f168a12bc34089c3116e005c4be868719be2a7449d860702be189c0db810f00f2082c582cf2706b60eda56cced31db52a7e0b68a9e955f267c550c4dd22552a7e27c9216953b06f431e8dc68da31b443678016950716dc2da84af09fd29e63e18a43076929be36787bb186a2dec243904d1e7a294a536c3f71a49016e28f805a94b31ef471c4a07930a18844c54a01842a09a24ffc6331f191f7627c803f0fb927ce272912a93db01641498834915325a4003895a912b0dcc1ba922f002d21fe313876890d7199c74f48618f2a08cc3cc485f85ce2a8242ec4e10b15216e00b857318dd211e1ba8016903719243d4848f0f55200603e837e8fef0f3c46943158cea0c5466a403188a6131a005c031001600c482847f3857e44aa3eec4af0c8e10ca00bc031002d1f6613286471929178e3b685e28f3f0d8c15545078aaa37aa158c2b10fb90a16262828485e7158c5904031801a41e200bd0510016141c2c8400b9fa2183c157800f001a002c018806d002e225450d861d05e62a0c3fb40178c1e0abc007800d001600c46f2806d0f3e1fdc64181f1002e373c44882b5152221723cfc00f001a002c6a182bd11222db442e4507801e0034005905117ea0b3c162850710b91e2602e82011df91da62778fd08ec3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x259c7c682c5143d0cbe170832e85ef01f403c80e305ed216e344868114f9200e3de8d131a951f964c68767130105660ac87e510050496092811b18d1212e04f8d1e8fdb46544eb43ff802a0ffa268cfa9213e3ccc2688b6b0172234a3c2cd1306ea216a006c74100191d663b089b88dfb46bc722400d800e1a2400686670dfa248448f89151cce243a37ec007001a1a2434085d70f020814346868b0dfa275c4db898d20e2139c7198eff13f62b0c8d7848d002e1d646e488e48eb306f44ce8abf0686220237ec007001a1a243c082050cce3ca22ebc0070d121a0400687810d16199c2eb86fd196a286c46f905312311bf633386fd130e272485f89ca8dfb18647f086fd0c321f1c01c82050cce1e1461383430eb20b9c26a90411d151e16823877a8eb3199c115824b1bf51bf630c90308cf726c468388de8baf413c4e942c394521bf2006c6890d021e04333800d13a6253c3a09014801b003401c86890d021e0469d86670586252c4c389c9132e13743ac8741111227c2161c007040a140430c82c30a73001c1fec98f189a267a161c6190b0a422430c909d0cce1de435986190cf6222416184550ded0b0e3598619022a0b0c54c8085189a14e2161c7411221040e0818072840b42f4675895083830abc5f9400d85860814224865507fa00340e085d70c0d0ff6102868d1da5081616180110d1a1e0410283fd0cca228c3c2807b0ada39ca3c2c0151e610ff616186d907fa0032102c20523510b0e3468a29058601cc3c28737089646a42eb918e85871a24003868d14521e0469d81030a26432428b85530ae2195400b87410bae45f475883e70586247c4ce893903662632161c03905861fb426e8d608fdb263c6eb85fa8587267c49582c312851e0645587411a76041400387810ae215b400b8a4b0fda267c82a8ad88fdb22ac3c085710ada34ec082868d1452005c28b868b1f5e3c9c52580390e821a242a98ea3123e278483347818fda1d044558d3b0d161e0401c80070aa6490442585fb20a9212e01c8553020a001c51585fb21a11e0669d81050686212c34480070fda199c3bd8cd50f021d843c14f05a10a37545314ea38cb23a8c18247ed8e821a2469d868b136e26343f6891e9dff2e0449c47ed820a1fb449c8a2b1df7259c1629064915734ec08288ab18d204b428948ab9a760414542868d0d12296c77d807300a222aa77dca5b08921464090810d00c62c740394ef987ae46ea77ac16d09f216ca722c0170db211ea39cc73909ce132204dc3571c3e21bc19081db07660ed43f48a01042a018c5628bf1013601cc1068e450d1e45241f04ef3854a08dc6a54ef188d60ed41d981270442018a53bca77142d37ce1b18df29ddb2ba45ba4ed19da2275276cc9d30ece3bb4768c00713513b36291898a97d306245f4432f865e0ec2755c153230936564d88d9513710b0e1a585fa856f0adc466890705862492318c92f0c6224aa750c0c315213a664b1876b12d128c63d58abd14623a561b880169cf3346473c89ce867b0cf44e8877113593a3e4ab8b5b13190aee15d896687df0fbc4734e8b931e261c3a690a89cf31dc44d54e438dba1b7c00b42b7856e40944854e3f9c561b5c61a815301c6206c463848b17511dce13787729c7315145214e37934a12e44c34dd79bae263a712c985121e255c6f2cde511e5385e2ac857e9c2701ec03c86ee9a9f38146a784d9108d379644189409b5f23b413788e8813b02740394d4f9a9e15d40124d8d8f52054c3d34c9186ce0eda5c1c12105fd284e4a5893f18c62502062c95304de2482019c0c500652046782894d0eea269a22bc457131d1ff63d58367002d1cb60b687c50775152626c8d4a82e309741b283b881bf1cfc48140c18a9223a46a38d45055e00e450980c111ee037c47684d506c623e440889031bca301a06fc54911f235146a388e90596232447a84e1018223dc01c8d8d1e9503062a488e9059623246a38d45055e00e400384d511da0d5c06f80c1054d037e2a488f9000e24146a28d47007223a426a88ed06ae0abc47a855b09c2284c0b88b831ed20bf4082810b1c2e384c47f8e252212324413181fd002e1b446d787fd01be1cb43904e25800e241455188fc9c2f0d5c41d8b450d4623ec6488d87973623f2648d109054a070c1064b838a9223e400389051a8e00e426a88ed060e0c845c1890298871c841d4871c974323fc33688fa97071d8c78088f282e3152400389051a8a351c01c84d511da284c28d817112061d8c5c18d470a9200e400384d511da35141ab8a41142605c447a88f905fa21dc5d0846711e6312430785e90e852e866a38d450a9200e400384d511da0d5c7b481051426146c47c8905055e23d42ad84e100c6098c6c383b0948311ac0288c9082e31f040b84a138a9223e44748d471a8a0abc01c8ba11886001c26a88ed11ea284c481832110de04140868e2519fa290470b4e25800e24144808c3d11fd385e18c8e1399720f846d74a138a9223e41578d451a8e23a416588c91886001c48280391742135447688f50ab613844808a1b11fa44245f18f4b054a005c06081c3142614b44794a13892e2f7c4788a1311f5310e47c88f711ea00e44748ba1188537ce3db8c0717c6356668787a89887138401c8d591809152601c88e91a8e0abc6a282cb0a921f0c48187c51202) (q (ReplayFast.packedGroup 6 0x3f42608c1cf1783137421c4acd89f2317a564c56b178121464cc866d132911de0e78ba105923d3221cc9890cda26121cbc9770cda25ca0e7c903039e0b2448f41cf9206073c15e8460839f3d3c7f38de1039e1f1481841cf9fce0abc7a38f4f1bc20e5c20f81cf133a38b406188511bda05b421c441586be0d8400b41cf839e0e5c7a38f4f1bc226747f384a5083e3ffc15780390cce11dc5c2871d082a3f9400281a708360a942b18c1088ef26742478d6f0873422c65344159fce273c3338b851f8d0e5e7f382af1e8e3d3c01c8667000e0d8c566841b17c60a9405a899d072e01f43698f2f136e422c6024397971a21443d681712026167c0eb41cf9e9e073c1cb8d4b13ad0e5e7a38f4f1fce0abc0e7899d17c61b449098667082a442454582a5002e02d40e18d3307f225ec4e08ac912f6138c7a782af1fce3cf421c8397106a106a20ac97b133a138c5f186d11bc2270461d8ac9094e3fec1c8898d2156105453582af08ed2b2643f89b6839f378401c8903131a27244bd8ac9039e18527a7cf4f12060b3c4b34f4f97423d3c167895e9e9f2e8433682cf12c53d1e7a38f4505a62e827a6d161122d3d1e48182d311c93d16470866d11b93cf63e28f41076a0ecc0b58f3584c6018a797c5750f59352e7f386cd0f761ea47f389c10f761b34333836320de11845c2897b1cea18f4481898d09d6352a73ac7bb0d9a1c7424086b09a970af44264b858c76129438e4b3f8f761b3459f4ac5970a0b541ab8ac5143a3246648814900213246874814902212d763de8b5c95df05946484a7b9f2a404c2ba494f98160a921d6c94f075a29ea476c63900090eb61d6893f128213ac7e88aef20a2183c30d88ed055e3cba53dc909075a24fc4a084eb1702248a4a7c3ad127e25042758741240e252209ec2b504da04f23b2c7bb0d8e1ea43d3865d090e31522f2c6c51b8e0c2c45144d98c7a099472987210f8a3682118c03904610eb61d6860f2139002e3c6800a875b250c3b2894b075a24243a084d8875b250c3b2894b075a254439e84d9929229ec4a043ad84ee1ddc3a187651296250c1d684d90bca24f44a084dd04ee254c7148fd11cea13e479e45e5858a179226cc3ad12861d944a58d4b1e6a13644a090a3129d352e3b2894b0c2642725e9c7bd1ef6352a26cc7b909b10eb64a18947075a13845e990509e7b186430e894f11da1f1425782650e4e199c3518c4102d6146c62f4f3982da1f1442f4c7b9dc624f25e9c2b917a624f23b2cc7b0eca0ce45e9c291056a0afc5e98909006a233a79ac9490e8225040d989088ecb250c4a084dd0ec931ee4a0894318f6248c4a184dd1dd223b4577cd4315de2422774c1bd16ea0b6c6054ca9a1ee2542568c4871a45284e0a780c88c231cfc48489410c22250c0d98c7a8c231cf44a4873f0f6a2b444a78a131a9615d47748f350c221e9a509c941121238ec4a5894314263dec9294a1389ba242465489228fe705b416e83b88c23248c24189430fe63b5446784e50c211fce4a4894d0cd2135c30888cf09f2284a308c949129618443f94ad18f6a2b4279ac7b50aea3cc662a87aa9dd315d455e84911dd13c6e3238c569dff250449f894b149f186c70548119e36204213ec951040a001c66042139a9e1b1c3418a4f200a36341bb411982320e2413e821295df1d044a4869b8c523f42238c2650f760d8c566869b15de050c238469b86c60b6c1d9400b84ca12bc32387d90e4e1a0c349869b14fe2acc633816b091e35fc1db824700152b4639f8d4f174e248c4848007128a1cf44a089491dfe233c5688f1389ba250a568c16d09720ad442685cd058223b404f893f05ce2b4277fc9411a9e248c39f8909056a2e9c05184ed000e251425c85cd0e7a252263dc941127a248c63d8e29055e0b14167890911da1d044a4894109ba3c4c767c24d037a18f46054c7b927a253c4a085e5058a24243a089490c4231322f2ce29128113661d6892309b215d43d587a706ea1b4c77443ad92820eb44a3892309ce3bfc2f28c7b12963b3c3a08b9b12913b3e2738ece98f717942738c7b1d9f414c4844c7b837a0b5c1268c0b0c1e3c3a2f2cf31119e1ddc13b85e50e85179e31c8f328bcb139c8288fd1058a183c49e8be31e66252c3ab861b04ca24fc5ec9227007e17942f38ecf094a31ec2174f3381d22dd2798c8cf05be139c484874112923f445cd860f1e5f15bc4a54eff928e23b477f82c912121d044a486291e1d3bfe6018946875b251c49189510e7a1cfc4a089491212139c1d68eff1e5323b43148f6c9e37001c82448bb903e2f8c7b088ba9dff253c4a88941128e139c39f89090e7a252477f82c5127a3d9c789cb9b12953bfe4a38c0312810eb64a88941128e1cf41d689489da715d43d5481b950218f4549881b1d553a8e4988621126d1d563de8dce8beb1d542fa4e8b9fc6457a384c0070e11079e00381e69ce705348494e4589d63f421a6c76f0699359630e8d649c671b5c23d4dfb820e466a6ebc6c519fd33563a78c92835f18440d7410d800e3fe2080c6d70cb901ce0808072820f041c03940a7814e01ca054c0a900e502c60868072812302440394013802602c2088c0130221004600881108193004406440cd80220332613c8f70a4623ca5b5c3af12b52b661628a99930e27f44c54a7d93fa3e3430e89009157) (ReplayFast.packedGroup 6 0x1c82424ccb523990e5e3da839683f315d40fc4841848e42d23d1c7a90f4e0dbc2ba470b9eea363483d80168cdb059400b4477879e23c2230c523152910e6672898688373cb476943979462468c2ba41f99d2a1eaa0d0c1a10eee3d845c28c11109211dc71387771082107c003841b170a304428f8e7916b63d345d08f4505ca1c2c1cb8c090c8e199c0fc866d0872214407185531a1e129438e8bf50f46118438c82a68cdb11dc71387771082107c003841b170a304428f8e7916b63d3460482e508722fd46f884610cda0db488541f988ee389c3bb8841083e001c20d851f1cf22d6c7a68ba11e8a07e48998460974311dc5b18e26970b1c2c1cb84771c4e10e45d084f917092e863bb8841083e302438583970c8e1ee42578c570aea199c38e86d3002e10e423b8e270b72058c5c2ca731e89210621c884109ba2142420c4771c4e10e45398f450e160e5c0d08c090eee3f448288bf50c1e391c15782c508c23d343048c11070a2142304c03f0c1212bc27c8ae3086a0f0c0548d3301e51c2e3858401108111de5d08b85182211dc1cb91e70ed111de4288b85182213847e88b850eee2f0420f84771742184c89b4bc198121eec5c28c110342199c5e08c0918561eec2528f3098572e146088777000e106c28f8c2b092621442a984e10b1130ae5c28c1118121eec0d08667178338d4615885097471f141328b66970b06843bb8f6118121f145d0866704ca2d9c1cb91e717092d9e2578b66970b2e147a284f51fa12e860d08f62970b10e40b68c090f8a06843338b851742183c7238e3510be394c24182470f4a1bba5d0cc4d10a12e1660487c5034235bc1cb88131c8921060d088131fa114ce2728b8889831ee462d81c18aea1e9a0d0c1a10382389c3bb846109822fd20fccbf51c4d06862998c1110921ddc60481a100f62e840e0846120a207e40e782bf072e00dc7a241f98a6630443bb8c0903f21b3420f81a11742070443f8fd110822142299c777181206845d081c108c2199c3e281650a66099439384af095a0e5c3859051055e0ad41dd8f411e991c2e27188508a671ddc7bf44c1978221421cec1650f8a1c2c2568b0483f32e84604866703f230443e28f5f0e3907e65d08c090cce1ddc42481f9083e1eec72981cf20a107e63bb81f9083621242c29051034201ec5d08777038211846048667039e0afc1328f450e4200dc6d084b108c636920fcc84917421ddc604866720a2073c1328ba283432e840e08c090cce1ddc368882f1822068420d851f0a66107c0fc866d18fa005c42884c118763d341cb831b094a2e1478a87211eee0e7472d4c7d98121b443338ba1105e304442487770a66107c0d0841b04ba2e8e39084931745212627088508a671eec73a8f5c83f31ddc0e084610cce30245d0882f1822068470b841a8343199c6048ba1105e070400381a10cda21443bb841f18222c2c23041a1800e199c6048ba1105e1b443bb81c108c206841ac801708de21440fc8397094a327c5c241a18cce30245d0882f038206847a6885109831ddc23082b509810686003866718122e8441786d10eee0704230831b143a0bf40828851034201f423781f9072e3c542528f471cb507e63bb841f08ee3f146088039187614cc42441a1802e038c12e81f903421c8423180629093370c6448848974330243bb863d039e3b7a587c4e3225519b64a6866d129107066048777038231f4587841f10a62e826e1c67d0ce626f2678c74f19e12c3e42881c1161e0dd41b9801709c63e1c8284b0f8eee001c20d8e7910a231f40e08c0909c6207c5498e270f72304428f8b5b1e9a0934587484990c2212263ecc7d10a12e865d081cf1b8531f660486d10382138c63e4f8798121b3c3bb8853039d3e163678a6c838307041cb44c1898230420e0c77703823dfe0e788511c5210e264fc39d0e4107064288c090cce08e416f81c11e8908e60de8f150c76321c548814f002e1b4411c91671f4e10643904c7d8eee100482881cf037a31f4061888115760d847a682c51c4d31f63bb81cf055e30247a2803d05a2320c71348418c6623ec3bb84611812199c8288bf5055e3a0c713884104ca327c3e28c7c9027479c4094f779812099433387211ff6183c3238c110ed20e5a0f2c7bb03c93dc638f87e10ddd3d8e4dd866d13893d860e792289c6b183c71a8e469ebf21443bb8667181212bc1cb84e30f8a394c587c1cf161e2e82417c7c50da220bc7aec6d1002e097438f4077831e01da7a7c8b7002d31f65b9872690e31b4439048418802479c4dd863311f626f4339867511622104438803918221d8c3bb8477187614cc3cc87950fbe0d0c41f8c7d190e118261dc7771876073c27184770e9e30443b18c090cce1e643ca86ad0b1221742498387165221fc307895f1e8f09943904c3b89c62bc2608cf5d135d212660889bd0cfe2122608c6750cda45a223bc55b1ec1073e0e78ba1057a11847a38477187621447f38f4f18222f8c1579109002e1b4454582a5038634cc536839707f218143078b2898773f9c6088f47039e2e8415e84611e9e11dc5f186d10cce30ec7af8b85072e18cc72284389ec33d747db4f5f9e9e073c5d082bd08c211dc6088c3b1fce3d1c5f186d10cce1f141ce8f5f0c7648ca7afc9db17420e5c3198fd09ebb19b44d94c11839e21446088d4b9c8e))) (q (ReplayFast.packedGroup 6 0x9540ff83e100c6040c196848911ce043482890551a660272196c0a7032f3ddc4c7419382d6059c4dc8d0711cd063e17d825503fe0f840f38777031e064c0cb90df08863d0403180ab0206144c0978553021a05540b589b90eb2162a0c9c1ff04aa063c6ff82fb05c20f840c98e950212392c86b84431e820a3c86e80ab00c5064e0c982fa831f0bec12a81ff031e064e08787411396270c3098538831f063c74a819321921bca0c9c193065a0b0a0c9c2c304be064a379cc531a5e392a327c1811f1104260848d5e85f7241417d89d50c5e0ff217dc90504aa079c4a9803905f61b1432f864f1242135455887c50c1e1792327c5390e8234c217dc9051396187429c41ff83aa270c17d81fe873f05942d488011ff50de6171872c83ff07540ff425584aa00344e182fb974214e212ac00d03ff270c4ea862107f9079e0f386670de607fc103835919860bf20ffc1e703fe0bec520825514b6110c34285171d2a1cdc05842fb83fe079c33386f30eee0d6c725844906f2199417a82fb073e29821bcc44906b6079c1bc8f651d2a14643e68fa1016107fe0f3820903fe298c3278e4b1002461c74a8b5b2191193e1ad912883ff19542248c151a51079e0f3864f1c9a3b4c1ad84491c95079e4c781e7137227bc74a41e783ce3e6c51480b10e1207fc53046f38eee33ac7e28eef1dbe3e1c7d186f31c9a1c240f38a289f471ddc7778fc5001a270c6758edf1f0e2d144ea86210a713e862258ec110760d647b28e4b0a1e1b645ad4f879dde14fc7c341e7863a079a7cdc44b07c20a845144edf931e1ddc7778fc519d626e474a8f9b13df27bc4e18ba11e1d1bce2218f2700c63b4c76f86f303cd27be0ea910f13de1c24725844306b609527cdc4e7001a270c5d08fd09f0f041418f8a609eff097c0314f779b92239a384ce4d0e1103a64cf84e311da263c13b8fd120a2414c611861b21a2415447389d5139603a47ab4f6381da03c427c80429ec305b43968f5f894e1f8439289f500a22a6a7aec2770592030415a892f124a3ce48694f5784ca1f143f94f478066005a627c7bd189e3d1a7a6c7bd0dae3aaa7a3c7bd1d56124436e80169e8b262c33b89849e6704b424185b69e6346fc7974f2d82e215d259bcb370da619b454d4eab8f521e9c1b285749c6b1b1c32f4df58c86394a6b6d1931d5532762488801189e070261fc63d1ca5165612e87c502da1cb41dc80510e89115e030805d0a9d107e801890505922484167896908ae3d0422e8c3f0a360c6c1838eef13ae1d04775841f0efd115e28d898f08ae32747c88594993b241415782c9033e248261fc6671dde0e7a0cfc28f0e82067a5adc0071396267c00381d51386184c626898e944f0b7c0464a11a3e225f24fbc53f145245ac100850b089238d41824761960624120eac007131e0754714899e8bb300f44fb44899b92263a0f0cb2d12f90756003874120aa07843a081d502560abc0038bb5193a02cc7b290d11bea10520f0c1d50256001c3a082af176a02cc86884150e82001c4908f15223a434415781d502562ed4059848903c102ce05980131a660a9a244c0070e82248478a800503aa04ac2b6848109121a8c7a34489800e3a520f0c1d500f60d5c7f780070e82248478a911d025614640f0845d089211f4031825f03320d4c1658d6d20fd0756003874112423c54157873d11da434482a82cb11ce2f8c61f85d904ca3cb40ea872108c61544096812702420ec420a847d090214620eac73d0e82001c86889211e2a176413282af11da415416588e717c630fc79690d5137220047ff81d518e62d241548761082a3d942448a2683ab001c3a089211e2a23b461f82af0596239c39e90d120aa2f8c2ec8f2d16b617a40c88b8d091e122424685191422040c87481d5054d3cb61328a290f8a486472987e11719176661f80070e82248416588e720aa434478a88ed131e1cf41578e95145217648ab4c3f800e1cf4333800d1ffe0e7e61f89d683ab001c3a089211e2a0abc0cc81d503b228a403180ed1d2a0e7c8674f15859224126a1c93b057a24122ecc5d9000e2d6c514819921e6097c4cf81ed12fa31340de861b13952d6e1e580071f86275a3b0c00713ae263c3b08b5b12d209dc2738f0f1806350c683860f20aa241447383570012099417e89cb0c26186c4e1897d244e2f64879819104193b7e0858a488aaf18f40024495892a155c2c44e9593aa3a543108fe09da70d6486b8eaf8886095274ac9c3170a27544dc898f1e1e300c5ed860f0c5e272c48287411e6641525c2c96919c22e1482882c51ead2e166708b8512d139d63168768964f04b40948b27089602725bcd10921ea0a9a365c8f712262de44a241fb8d96197c0fd8f9a9cb70bcc4944e4589520f6c21a4e3594960dac00b4e2782ca2c1270bc14b002137c63488c689b87197c33184890899363669786ec99cb0bf41b58369002d327e03e807901c6467a644c895049931f6054809c987715542c64c2b9d5e1e9a608c95b0a3e259a604c9df1f192f36362865e978302ac04e4ba18b9234c4309810f13952e161c18fd117362fd48048621139624ec53489d494c329847d785130a2e121c00b4a61821629825a6c63f16992a561b182dd02da1fcc1da821f179922a62aa855b11511b6e8428d29230e042c36d4a3187d22552428d18f1d76) (q (ReplayFast.packedGroup 6 0x11ac27c816d1f1616e403080cd188610ac2598b230b0603c40bf86c51a360054775417f8512083c70983f50c0605fc05440cd8eb60b8c357873f108a12a46e7816d09f216e428d8061033e037c01a860f0c76212c04f80f1016a0544066841f0ea20eb23adc2e30b2a1cfc42284a902da13e42dc8dcf08d6146c06f803506360ed41ad8017091e1c7430786410eb6027c425c84b11662b6c4c7484b95b6267a422c4f91e821abc0b680df006a0b8c31584af18be09a42a78741015a1d6a3aacc4b13291abe3aa8e590d5d1d6e14780f10e063e5c181475585c615b42b880170b2a1abe06f80350c5718ac47a8b03133518ae7148f8d11e618bc4c5459589f205b4257859518bd067e06f819f1f19172e3b1862a833f00d447586290d5d037e06f82bd033e24bc49484e70d361aba0cfc0df057a067c3e289370c5e1d520cfc0df057a13e439f8939033e24ec3b182e302da00e42e585530eb624dc62f8b5115ce0ed23adc0df0c5e0af43aac5991fa1172e06f82bd1ade24dc3a089310b322f7a0cfc0df057a13e439f893902da00d417180070f7a115c2e58ed5033e16d22e5c007125a1d9c3de82e302da15d41b283b5060e3d042548e010ea9115e3de816d1e5a35ba134c4f902da1f1462f8f950b2a0ed42ba909702a6160a06fc03511e6037c26e88f4833f115c2548f4104d1037e01a80df033e00d43a088fb108a23ac3ad8fd10c4224042e5884b11ed172e01a88f311f6188448088690b95212e01a88f5109605e402989ed1209212e01a88f305c6212c14745cb806a001c4828c4111f623cc2e58dc1098d1d6e01a8d8711f5067e01a874111f6361c01a88450e820b8c42b828f033e08744438007120a23ec7e8803511e6183c310875b12020f9c1bc88f51cfa23e2443c03511f623dc5ef890106f223e47e8860f1c8e1d6c1f38c2511e9215e3a08035108a23cc04f80a90e7e240c42b8d1f11ed215e01a873f11f6001c42b88871b662402443c4f906f212bc7ca825d0e6d215e48188f311f214b44798dc1099121163a080350662240c7a08307108a23fc42b8fd090d3146c29688f910cb05b4566485791f6183c3108e4712021b142558685188521165c988fa8eeb2254152471997c61c2636885a4805721a4432803900551bce3de854915291a8630d876884331a4410482188057137401545e58c760e8a2ccc92909ba24aa244c4d71512412a081c103013911ee660877513550ea683a896d09d625fa196cd3512290c2e1048201020e03f42208062858701e403d8ce5193107e63238e5283cf05847619216809f319423f872480770ea40f981f5036e3c2a00cc0470032013c01d41b189da028c2e6418f80721ab455a8a9a82e3129c4fa85b0810f191c2578c570aea1f645d182650da6005c0b28aef00a216da042c7b90982316c36981f881030994040400b80162e8a041c699148502061738aaa80e701cc031406985ce215a023c047031e4142033c2a5144e0ab2024c16d05b613e43228a9f007e32bc87980c31c8a018c094812b0f92005c2518d3f1de9011e02388ad03ce0122025c76b0f3101264528049008e355c4564049808e22b404180870d4230ec4524047855e00e4161888b031e011c44982b5057e0ae44478887113205b402482650f8a3ce41bc83431e820cc425688c1009623140328aad0b6d01962358c0d06f5012e25687c502e20d9c2ba80170b6e11ac0f240498586222c01a88bd23ee2272023c18f0616221c16582d1111e22640408047117a11ec04288bc808f0b0c445806900ce0194025804700920cb47e88075108a184c0d840758d9e01d2206c643159d0cb6161832d11150206161888b0d5a020445e832d84ca1f6444e803d1fa2183c30d8b4f11690206161888b0d5a0cb4462847b01010cb63de83631ef63cba185c18f055e0c2c44782c511320cb445e847b1fa1020635682c31116020404386b3116a06f43068ac307ce18fc206889c88f70b0c44586210c3222c42f388b4865b0abc0c7830b111e0b1444c82c3111609943e28f39082a2c647b0430b91420b0c44588a500d2019c032804b008e01243a091690616313430786210c1222f2185c89d0c4e2ca2161c2c3111e22841648e2911490bee1d1847a8587063c02480690096019c02380650e821a6c8b442558d9a3aaa0fdc1a10ef1079e27388a083631d0445841a38c5233ca0ccc6811799065e36286830cbe197438f871d061608d423e845904ce005c52180630f22048452485e4831f229426e88a0821b183455b82a8821308b40d840e985f609540ff818f124203a408489c303263e3484082af1bfe10545f84109832223b42f4898f1bfe1bcc6e48da511ce41cc5ec90f304ca0b0c74a40e9831e24840cb899f0212063c49082fb04aa07fc1f0810d0332183c0c989c30bd20f2c0898fc301d225f20cccfd121022ca46708d33153e25f2086c3e102060cb428985530219064e5d0862113a904364c78719013904260ff82551bfe079c0c7892105f60f8486f8443021a275474a81091c96401412c81990346018c0818193065a144c4cf81fb11ce0b9c1dc80e90b3232bc4be41fb85962fca0ccc9210332088c4e189f920aa0b2c70a88e6821b09540f390df088607fc6ff818f12420bec132810d00ba066411181fb1386005c5d08b2518623ecc7c6410d9242) (ReplayFast.packedGroup 6 0x28f41b94b2586da1b4c68781d7029a2c923d1c7a3198131464d287410c26268a424c4eb09da25bc06688d88f431884626899086ab3f44193c98105d313744c842b79396001c4d2429d9346001c4e1426b9e4e43cc039830281df0b9c05380ec811f1d0431b8d6d064e023c1b88367028a1e8412386cd068603bc42482e9053a069c7b7826b083a10642dc429d80720adc14e8929120e372446640ef8c6e0c9c0478367028a053c3d08d6d000e00fc4f192410c6e3e7427c8e4501de04ac39e854e864f1d0419386370c0a46fc792814f06ce1cf44f1814b07ea314404f8371174e0e841aa828298a306dc04e4c4b8da23c92622c6d11d5130ee8c7820c98170a8c6054c39832218e47594c0d8d8a1c825d0c15118a12e4e103801689b7186c26d4b8f8d9a013a5adc3e718492d4e499874111512d4649c87ef11c92d3e6ac8b32964b2eac5e782ac962b1a0c36387f90f4d12766df849c8f471ddc7778d190f721b1c3d140d9894e12b43e2880b1e822bb40a2816b00de0362577c9f5002d21460cc86c510a12b460b682d906360d5c1da87c51ad10e463dc825d0e023cba0f2c36506ce005c1c8805103c92b361b28367002e1ee43698eaa95972cb44ba481385ce326a2eac2d5095a129c20a8f3c8097175435687930f822b34568804b02da204c3898af910f22a1c58a82af1595012e566804b0baa1f0435687931b2a2c945778e52964b3df43c98d951e1e21e2568c04b0baa1ab43c9833114860c8456a84630a8a36ec8198d9504ca3952566c5d50f821ab459286bb159a1e445218b4f04ca1c8c2568ad0959b2c9435d85d50f821e4c53f833515a21c4c39f8879162a2b541648acc964b1e4c2ea87c1164a2d3c52187910d2636b43338b15138a1cfc60b8ad4969f17543e087930d321e44198832115aa36ec72a8d9502da204c6864b258baa1f04356879304ca0b9c7dd8a430d32337c0fc87230c1e38f425687691b292b462ea87931b2a1f043568ad1162a09941738fbb14861a6466f8aef83f2190c71e887f1b592b462ea879300721f040e68ad10d321e44198832115aa2d4c6dd4ad18f82290c3c886931b5a3ef439f891a959b1754356879302da204c5438acb965a38f2543c4af1d6e317a409c5d50d5a204c63a85a32121204e26b85d50d5a204c34c84ad1d9635dc819860f15aa099454348138f2613e471e84d70baa1f0452186f90d26204c39f8ad50e262a1e7b68b148e270994763454387621c4c1da404b8baa1e4c3498a7f1b5a151c6ca8acb0d76150c02588de8a871e4c2ea8a7f0a8e36542a186931b5a2b2c35d89871c6e146c39f84e915a9012e3c985d514fe151c6ca85430d2636b456586bb134a1564093805100722a1c6dd8b830686012a543c79300721f042bf89330e7e0b7454384d495972714742898894271f14321826522e2394a330ca130cc12b1e4bf8c4512d52ade48d80a311c1102e8bd840a882701842094ab18cbe3aec3914aab82c6030c07a4a9ba08e369a544cc5d11dd1eae3d58ebd1ab121a66888868949331e44e44a27820e0bfa509c449002d282e1f3921e94130db469444d3823e3242027c2650c7a013c302429589a60a545634a0186ce177a4f7c965057224da4f5cd511a82254a47fc647095610d2476c2df1a660aa21fbc3f7094a10ca462c1f1043a07ca460c613132922f6164874112251826323860883a718ec36685e503a51e8e3d18eee908f3fec25384ad1c4e005a404cebd1a1d067643b819c8ff31ea4568865c8ed701f403c80e2805b1fac3fc802c8e9b058c76180ee8df3290c6a646f78d321e420a1c143054d187e0a98eac8b0f3f7c4cb447392da187c4cb437386e6211a116c61d11e1083e30c822d0b821acc3a68e19041d08b63b586b30e9a11cc3ca420f8ed61864359874d045a2edc7e887790dee161c107422d8c3208b43b586b30e9a20243ca874d0fce04fc877422d8ed61acc3a6822d0df122864508016916b3e7c82848b191be13944cb48ad9c923eba454cb9b171d22966da89c891430dac5ea489d92360ad449a4899821601e46ed82ff17aa2c9c1a048939386064c7c6488f93863e4c4e5488b82160bfc6ed8443210a2c9c03148698e9a349c15447df8162145a33ac6750ce61f7a1aac367208e333a0d6c1ad10d22b2a158c99d0562244208ccf270765011e0238118805700ac0238354800300ac0238000910f00ac0238dee8a6f011c29b411d808e047241fc02b008e20fa00ec02b008e00721e6c02b008e0f320c2c04700560612010c04700560082434c0471415215e023802b1ab51fd601587f4817b00ac02380bc800700ac00147d380561f4a425c02b008e28223f5c02b008e1faa3f3c04700561f9a035c02b008e01aa3eac0470fa91f7e02387de8a63011c0158530908b200467f478592ba22a44ac475b891e160a3a8cc3912211bf68e08d6b11f51abe4f58f8c8b2b1c8c3a28266893313e4907447b8552284c15244578d8e344c3c28f2e88ab191c215441f8cca121c65e427d8c7e1bf206fc47b04f9033606f80cd083e490211ac2351401107e01a82e308ae18aa144cdb7133509a68958dcb120221344df420f88aa1262066c0cd01be4902066c0df006a03343e2862a833f3b344d4417f91ea18bc4cd40cd81be00d431582e30d5e1cfc42284a90eb609a42ca8dcf08ba)))) (q (q (ReplayFast.packedGroup 6 0xb1e3d18b5f05010a66140808302d6059435186d11a990a063e2808300ea244c140896f174623dc16482c70c3a26943688165053235bc244905085330a644d58083050225bc5d188f7058e18744d286cd135a1e8c356803915690b1e03a8913050225bc5d188f7059212bc56d912b135a135c53d898109da236214cc07512260a044b78ba311ee12bc3e282990f22373c183832111b225141638980853301d4489828112de2e8c47b82c9095e1f1463a898104c61c9c30782e922550a061408299135610f43e2807512260ad416482cb125a23dc46c8f5702da0ccc20a8e0d081910f64d186270b3d10363e28d010df10a664d186270d7d0a063e280830d5a0a04319861b11ee2694366873d0da226b44d581650f42414421184f50686217c46c42818d7e333a118c2650819068e13682308107020c14c89a90502068c50988bd1321068e21e89ab134615140d186bf12dd068e14c89a90fb2068c47b46cb8f8a1eb47528f2e83470a0421e89ab0f420a644d487c5010601d4489884d034626b4797899104ba13942a583b68a8b0a644d486270c5225bc3ec88f6850310f44d5829913520a04257896f0a8a1afe3d0859f98ca44aa2a2c07512260a644d48281095e25bc041863311ee3ce446c84f520a50a06183843d13561e8414c89a90f8a151433380510502268c351816b241616ea140c299135210f44d587a10f8a020c14088f71e7209943ec88d90e4a30a44b74281887a26ac3d08075122618a4140454b82da23622a2c299135210f44d587a10f8a020c38e87230c1e09747978c14887b10f439e89a2887b020c14c89a90a2a1f142a2854b087a167c38a83b68a97151414c89a90f8a020c75b879114fe05ac1da83b70b760abc13284d7109a23da2a2c29913521f1403a891314861514256869918861c8c3078265074e23dc2dd82c9162514563e285151486151425686990b6e0e9c39145158f8a0cf421e8a7f0e2a335a21ec4ad0f8a3b2c37c871b0ea50cf63e28eb70f22319c53f429998ba26ac3e182990e7a3aac4d1833d13f231744d587c30a9601d448982b505920b2c49688f711b205b41998d5d0d7d0c2e4fe89a4853331744d587c30de2020c03a891300721cf45cb8eab135a0c2c3658a2f14f2017c0308efd11462d2414c892c861731744d587c31302020c190878905fe31d43c883190fd214544c84073840e08041858017087a3b5c039454b8a96296662e89aa8a971f0c75589ad0de2152c03a8913125a0ad439e8a588a971f0c03a89130a9623641658afb11ee18bc3858c1595b626b257dc54b11b2020c16d8afb14f31f0c5218a79076605ac7bf4afb80ea244c16584a91cf625ba2a5c7c30de2020c03a891300720b740b687f3076a29e46f58321094212a42328459135a25144b7882104b2005c32e8881134e06f44d28afb1321020e03a891318f20fc415a82c9059626ac49688f711b21f0c1b1835706be10540b689eb010626a419986bf0902128c2da896f09ae47da199c7c30a8e31d42a283330a951afe0b686bf0b6d020e3e18265094e3fec041871298170d6460a4ae18f7a3aaa52ccb9715b527ce58188f684ab27cc46c407599e61e8452c88f700ea2b844d2407599ee26a43e2807504aa26b252cc075135a296424889a494b333dc4d487c500ea26b4043896f19e61e848f8407599e61e8452c892d15b6302c67b89a904ca344403a8c509a9b268c30989a494b333dc4d487c519e61e8c6a686ad141a28641a18945063635446058a589aa3099417083b2981723dc3148c0a9a9b33cc3d08d4d15b519f633e87d49a9b0a4467b89a919e61e84688826511ee18cc4b78d19819a344e82c90509a23183c67b89a90f8a1c9466f8c951e8225bc1bc8633007a036447b4a5999e61e8456d44918f7a29642488eab0dc2005a67bcc0b19e61e844fc4cf38e7e26aa675c7a120a1317663c87a18f422602424c4a91b9d1e861f887a1125a0ae415f895b11b20334424896f0e82481c4d14abb984625ba3d0c3f105d21e8460545378d3e1f9c29b47a18f4228fc1f88abb05a623dc5ef89a90f8a09942ea8fd10c1e184c392807513492aee55d869b11ed2aee46c87a107e200d455d89908f4328fc1f882af12b60b3c16888f711b226443a089a30f4226a43048abb92de189c6264a3f93422aec47b8c5d134618a451f4c5d8e820fc255dc3f11576302e3a089a295770fc41578c5d0c1e189c309896f134a33ac496824d18162aea675c2b9057e256c01a88d898bb268451fcf0f13010fc61f889128ecb18b459446bf8072154c2ba89ad0f2a1e641a18f3913521acc5ba89a487e3260415a892d059223dc162895b0d7e26841f889a5001235244a246bf9322137416588d9056a24b416488f7058a256c15786bf13523f4450d8b970bce269235fcf5704ca1f1420a8a3f1ec117be132872c87e30fc44c889810eee0cec2f789a71cf2170467545ef9322137415a82c50eee194c2f78eef14361afa2f7c99109ba0b144ad803919d62e6c7e88a1b134617bc4d484cf18ba1d9467b4ceb80721cec13d88b298bb1ddc33386811cf21de245ec8f7117a3172667c73d1355330e2ba87ce9983134c17e4c5b8c5e316c47b4c9b858a31e6193905098cb138c4c84c5d9c52260262dc6f10c322e5c4d2825118a726046e488d8947b1cfc4894025804a) (q (ReplayFast.packedGroup 6 0x11ac028800d13a6018c78b89c1044a447c0d3806f230e2922011c369000e081401180b10a16298a011c007040a0da41e2805f025a14fc0958faf1e2e31a44db81030046005c2e189671a662d8c47243c5800e08141e282091be10f161b4851b0e6600e41e284490a3226742a983991ae602721e2c0cb12ce001c102801714961ad21b4c007040a112c1b4810502162114003820506d206cc8eb4369933a112c00382050e6600e4542855306d2054c17f83c514490da65428015000e08141b48ec114520f9407143699a1e28a439b8f9b0402089c12383008367042c082844b0f0245ac86b8063163a005a075c007040a02c408283e1168a003411490888197001c10280eb0046454428b8c0b1d5d008e4c68007040a146c1b481b318160d5c1ad8449004624e40658519133a274c2a9856d1c5226dc15a8497123e03344bd41b3800e081450e891f1b92239469981b313390da6003820508962a141f281511816155c00740eb86d203ac04f851b0e6613244c64557840e435c2358508836706cc49c40eb86d2267400382050e6600e404e8a8507ca302c17f83c501d50f965428007004615b46dc800d22750e664c6899d013e22ca1b4c007040a145c2218a611e4e39244b38f37123d03ae2a984cf07ce21ec04e40239dde275c7f186c9221e112401185191bc23f52011c9d71fc63bbc22485190ada26dc4ce9151141e263401180ea84932e6c4e440eb931a3bbc4eb8fe322a20924093812b025a230c07589390aae01f42248519040a26748878f17013a2aa468e826507ca27d47148399057e332c47240eb9dde0814075880106d2005c22485e10dda15b428c46ed840a3bbc075880106d2005c54e89c9221e41744e045e1820a0922075ca9d139200e41b5810b1d7e263417f90851bb6154c2b8815113b6222c593899d1b4a018c23384631ac2155c1f3828b10f61154217809d01d613f21b4c20706d21782371c8e512ce0b445f9899c8b231b5400b437d807e191c00384af09f215d42dc85b1086a049c233854e85471b34429425191a23cec29940bf8c1e18744779227068613e42c880bf127a0db44ae895912d2016455f8075221e3a6205fc7411216183c91384f912ba255c26b82ef06fa02fc601415b92b213e44ae807b02b60d0c1b9836b12d2362449e415b85be0a9a059c03f244e1d0412886e3036a0a8c09180f501e6056c05942a381860a8a371c03f03e20aac4408191054716446478d3284a3489c01f90b90b22048c2528897054610cc1e181f1032234ca05fc2c5055e27846a382512086184c4af800712ba1cf44b38c11017d09463078251037a257c313877512a902fe4f0800700ea183c1628d47055e286c309861b12ca257c4aa803f244e2fec183904706da2b048a7910b029a0a9c0718b23090202fc69946df86c61eaa35fc00700e91a760bd8c2088e711cc47a460d9dee307448a44d38342134a2cfc2071c1e2d048d4459d891e120c2d942b1856225622bdce431055152e5ea8c9100ba047c9164341825a0d022a2c17d04763322269ccc70ef62454189895c866701d43b38cdc80eb0ccc48980751936256a1aac7b3162901d603a8a58864f0d7465f407580ea264209fc2650c7a27d203ac32706aa2694199891300ea2684270857b027e134a193c355134a0ccc48984f5135a26441938c79059223dc1aa89a50012350403a8eed13410c9e193833309a6244a27ac7b71c762af43fe44d3970224b21aac4d31346184c1aa44d398ba333a1f8c65d1b421c82199c73f14b10c2e16a82a485d3047c008424d829a469209fc07513b60c2c03a89db20a20ba403a82af066623dc0de83f112b60b4412688d906e61e94245813f175223b21f8c3630f6e1e7c0a88b4e866701d416782d312b637cc46c42e980ea0ba40de88f718f228fc16789ab180e256a174c2e913522a0452c42e985d2256c6038e8d1356244c3d08c5b1f190ba603a8c9b122631e451f8cf2827f3de41fc860c827704ec09f8bca80eb26041748ceb00e9074e7018f92810712bc3dc81d280eb01d44ad89ab010631e2185cceb1355093615c82cf058a24b447b824d12250a0638f859d0e410956672823b89a60c120c7c627161d020e1628a3c80eb020c140843d00ea26b404182810aa61ab401c875b029a1e544f58aa71ddd01d6140818f1352020c2ba89910dc6269430c807504aa020c14085750dc6269436f89a70b82063c4d4861904761e943de86ad02da1fcc1dc892d05ce37f447b407581060a042ba823b0f4a1ef403a8913055e0b2c2a583b8850301d44898281135a0c2c1f882b51356301c496430b831e26a41858281092226b2163c2dd16f10a665b28dc28503296403a8913050205b46294281831e26a414089f300ea244c14c833318a50a6614087c3241616d2140c7c305021e4c0c7808300ea244c15a82c9059624b447b88d91aba0ccc37c85b70942005c20a86ed037a2202140c18f135201d44898c5d13561f0c14082c9059623dc46c816d066616d44c084f915750a0662e89ab031e2b6c8288b9709ae2d1c34e418f81061f1414086ff091226ac3d082c70a36063c59b85b7135a0a6456d418f8106063c4d686d50ae9063e0418281091226ac163851b0f461e840c782991f19122637f87010f8a1a6453f8a430a8e05ac1db85b7087b091c0a9848f002d) (ReplayFast.packedGroup 6 0xa9c15681c9194239dc0ee87210f9d075615c82b512ce2a3c48f41b3801a06cc3d88eee8367003406f8eef00ea1d9c7aa893906ba259c15c80cb13821e9c081c0750ece3bbc4fc90511db21ee484540cb801a01d43b3899d0196259c77780df02063d5449c82b91c521f92081c00d1dde037c011865f040e15d403a87670196287c03a8767133a037c7ec87828197040c00680750ece3bbc06f80230cba197c0078073019624e4547891f06ba0c9c14b89c9032b300476c4103801a01d43b380df1dde008c32f800f0cba01cc547891f040e032c49c82b50aea4902065cf55053e200c2be8aa48047003403a876701be3bbc0118d3b0d02216c76c80cb063e124419387830aa6040c17b8d051e4a0496092897a8207003477780750ece008c42d80df019612443c1800f2272040a092c33b092d040e50b8b5b1339032e0068eef00ea1d9c011885b0d023b6406f80cb013a183c316862f0b3e25ec481808f01d5032e00680750ece22ac011409d86da040a011c00d01be3bbc011809d06da032c081cd7d01d5032e0068eef01be01d43b3872910062b143c18fbf194202be05a80ca813b003403a8767004608a406f8eef127202bc092809d002e040c7c682b5123e2a3c0a687b0813b003403a8767004624e405782291dde1ea43d8876b0f7a0272092c07d0046003403a8767127202bc7778103024a1ef47974125801a01d43b382291fa5040e00680750ece008c49c8229013903ae3d48cc30f6103a67158cc3197d02be00680750ece08a406f8eef06ba0272011c685001a01d43b389c101be3bbc057836d09821ea43868023001a3bbc06f8f55052201d43b38eb110a6464c7df8c471c923412057c00d00ea1d9c06f8eef127202bc0428b3f12ce0ae48459050815f003403a8767015e2702065c99d13b63012057c00d00ea1d9c4e4861312722d1406f8eef215e240c04e87bb06ba0c7c13286cb1f8102767718966801f003403a876701be3bbc1048a0914c60154694893908be0d744b3800f18d21a44724809d138222e47df80af11490276006801501be082465e8a631dde34a41ae800f18d201d43b3805508be392448f8967090a0d0c50489390e52216c65688a6801f003403a876701be3bbc50489391a520d744b382b914c600541048cbd090a0dbc20f8055001e1a0442d8ed914ee2c0c481400f88fa003477780df06ba385c090812500ea1d9c4b389c11172003c04e870d1682229204ec00d00ea1d9c7778c350047276c124400f8f7216da006c007040a003c085809d016208240068665191a01545238449181606541bf400d800e0814007809d01620824011850b001a198a011c007040a003c08588011db203a4280809d01621d8c06580231d2a1cc486480170c9e34ba065c10b020a075406540e9801e001c102809d0162042c082810301d2032e3c080ca81d3003c0818007040a042c4008ed9013a02c408285010e62008c06586670caa143c6ea848f0db636340c08a2c81972ef46ff8063002e29c4697400d801a001c102800f02162004356809d0162040c02890a70ec632e411280e90af640840d381c3111d027600380cb0a02081400781b3013a008a065c763001e040c00a80ea804727043b1829c801f001c011800f0ec6112c0ff8516813b064c29c4023800e081414180cb05fe0c0c634820114c228a404e89db0432008a04ec153029e146458b809c8433001c10280cb060608045308a290f061d8c0ea898f1386139c0c98fd081970a0c003820501961d8c1808219000e081414180cb0ec6248417a8055073200342e589c303262c4217ac007040a0a0c06587630602206417a8a5b22a20c8c525801702a6054444c4323a2a2296c0038763124225a439485cb0646018c094809d016a054400b8207060a0d0c5c543238402089c32f42f581961d8c17a83e08603001c07442f5800e032c3b182f501d2434217ac0070506081418d82199c920c942218219141e1f7a065c283000e0814065896705ea0b4416282b911ca247c49c839907ca31f217ac00701960a0c10282f506463924192844304321f7c180905081970a0c0038205063a3c9c2218a630fbe0c0406542f58506001c102836914960e641f2809d02520d448a982f506d619821f2c007040a0a0c1cc8a4b1a6600cc4728017133a454427280228733298c842844903290da64b3891f060e0a0c00382050fda24e41b48399043204b48738007040a421480f8a5e87331ca4418809c86d304a41a8915305ea197a141c007040a1cd41b484430892196c32a8305060640146058841087a0c1c724801706d6278c289812d068205cc1cc809d013e0f843b18283123d0f8600381d511250e660038205223e0e643b181d50e850e660d389e30e6a275c4b38ab912710da628c8007040a0da42478f050fbe146c514843d05fe276c0eb809d07321d8c0748a5712d2414405483c585a2239a1b4c2010606089c331400f800e08142258a850a2e0da4180800f1d810c06514908a801f123c10082a1044e0c047038247001d040e0038205020a142c08180b103660f1467f8428878b001c10281030162142c08583c5001e091c86b846b00a23c5a1e2c007040a040c05881b30216200411489c10a160414398848d10f60f2c233806317ba0a82081c50b000e0814085810513ae082453186631002))) (q (q (ReplayFast.packedGroup 6 0xb64143808880af0054042800f06da001c00680e70196011408186d3002e030c65a80568207001c006800f01ce021403a881f09a5032e042800700ea032c3dd84d281cf003c00a80df1382247c4e4861301ce032c3dd91e312cd039e00789c1002a037c4e4861306da001c02285451f1e3a2206fc08506da001c3668f5502a21dac07180450a8a413200ac36d054e0abc00a80852481005600a836d055a06f415382af001e037a00ac36d054e0abc156800f002a06d4914401581ce003c1b682a7055e0ab40e480151811039e007836d054e0ab411e82fd050e1d0a072c2af05ae48a206fcfdb1f19032e03c807d06da001c14f8f0904820952064c2291f1901165ea8045198100561b6800f054e0b5c65082ad036a032c0ee8e77010a03245d58b25002a038a065cddf19f24552064cca1010a0db415382d7055a06f4007800700ea00347aa84d31382074c4e440af967e45bc390401589021c82007c00f1bb20db400a82ad047a332415382af0192021407382df015d03260078dd906da00541568cc9047a083402e80610d3a33e456082a7055e001c0648e7301ca044400b8e771942078c2f480eb07ba1234241920b086503261b68015055a06f4064400f86da005415382af01960db400a800f01930324153400f81be003a073c1c90d9a060c31a8f5509162eac78840df810a0c1c0068007165500561b68007002a08ec17e4015802a0db4003804504823d5406f84c10ed5037e003836d002a011411e8e89055e0324065c2df1a250326157862a8123067c61387f116d501165ea820d00ba324200ac36d000e01141018014808b3e6406f40158e8202442ba81f71eaa07f4003836d0a8a3a2400a80c301c2039c0658016802b0244042857503ee01147aa817b03fa0324003836d0a8a3a2417680150e561b847b7863901120fec0f78341083210745d040c985e20322057ccb520a102464ed8057800e0db42a2903c801f0db400380750072003c02b8f550122037c101817d0aea0ab405789b681230db404882ad02062f5411e830482070db404882ad034e015c7aa8039139e040c57581c51206272430e876b010a28d44e9410386da02441538057053e3d5400780170aea122c240810305fa047c1d280eb03061a8c0ff410380ae3d542ba89b7001e005c240848b06da02442a9829f000e33e40ff81831e4a04944e9409186da001c2a5836d000e01f412a823d1d120abc8334057801e0db40488103020e015c5ea4107800e324402e811f18ee3762081c6ad06da0ab40d38b8d0da61b842ff89c88123003c1b6800701be05f404882ac81bf0bf417483048123003c39589c90482005c3698090819716741a08b8300222b02048c9d3000e0db42a281371d11003e1b6800700f601e400781510292030c7aa902d11420bfc2a28c730dc5003e1b682ad001e3d545d5814d179d003e1b682ad034e00e44e786ad001e37ec0da8c7f1206272430e8c60801f0db4156800f0d9a180c4fd89d3120618bc84440238bd21d040ce400f80f60054126902d06da0a9c15680790dd207243dd82df0dc500360068e79000e3ffa006c00d00ea1d9c777800f0dae27243638ed90c321ab4398872916fa003403a87671dde037c0118e89055e345c57b4023801a01d43b3802313821d0400680750ece247c777800f0dae24e44e486c70329008e2e4800d00ea1d9c777800f0dae27243638ed90c32037c72183710046195c45c82fd1f320c1402882270282018c0e984651272032c895810309ae16ec4ed4023801a037c777800f1c860dc40118cb9144e008c0068eef001e024406f8e4306e20bf4100865b0365008e0488023020e0034777800f0d8e27e476c4107801a3bbc00786c70dae172432580df1c860dc403a8767019624e473b814903a902462e4800d00ea1d9c777800f0dae27243638ed90c321ab43948a0a8047003477780df001e390c1b88023012232e45134091804606bc00680df00ea1d9c777800f0dae272472183710122074c49c80cb85720ad44b3831b123d0246011800d01be01d43b38eef001e1b5c4e486dd1c860814048810701fa393414c8e2f08b2032c145842b09ae2e22048c00d01be3bbc0078e4306e24214048800d00ea1d9c777800f0dae27243638ed90c32390c09886ad109e1ca40d6899c835f003406f80750ece3bbc00786d71392390c7cc81490412075476188e50a6626720d6c1af0359008e00680df0046198c15081b305f2075400680750ece3bbc00786d713921b1c4fe8ed8840b003403a87671dde003c36b89c901be390c1b8893903a6003477780750ece24e40078e430dba0544081902c83ab003403a87671dde003c36b89c90d8e3b6430c80df0d5a1ca415781d51272349c74441b3801a3bbc00780df1c860dc417f80fd0366018a0e9c6ad03a506ce00680750ece3bbc00786d71392032c14583d50791032e00680750ece1724777800f0dae27243638ed90c321ab4394921e80470034777800f01be390c1b8865b05fa1104007800d00ea1d9c77786d713921b1c76c80df1e4e392480e400f804619740068eef01be06cc00788270aea121c0718371040a06cc0068eef00ea1d9c2ba89db01be1e0c06589c100463f445cd810310fe378411489c9055e25ec5bd82391cc908163d48eee801f0034011800f01be197c039865c83ff) (ReplayFast.packedGroup 6 0x2a7442986cd0da21e148688e9915ce2202036c007058a01b44aa861b0ed22572059c51100e901b64ed8b19000e0b140928007058a276c88c806d000e351c4f182c505962344157807b007e048c4ed8b9b1fa2257c05f82a680db067c6a389e3037201b400382c513b644646a389e3000e0b1416588d1055e276c5cd895f02b602ca0cfc007058a0abc4f182a9024b276c01c80b50f0a25646c08956800f351c4f182af12160b4446589db065a067c09281ad121a00fc0d78007208506be31f8a91033a459c2c041ad833e24544858d4713c60cb409286a1123221fc73a8917123a1b4488e419f93b6351c4f181bd2086067c58f890c833f351c4f181bd2086242c16888cb13b6001e0039116824b278c16282d11196030c1578f7305560b1401c89e306d60e3a080c51900e9035632380d513b602cc88a40d58c8e489c01f8aab095e2b8c3df8125002d001e4f18d470c8e489c01f9043055e001c08080d5155612bc57187bf11220496246848b0e3a359c8ef85b10d062aca06ac90b000e410c65280d48203242c26b80d58e7a0392003c90b01aa001400a90d1000e13e40924007800a0054868890b02022424003834700ea01644884101800a0054868890b01aa0404092c91512220e144874101800a005486889e31a8e191c913803f055e2aac2578ae30202244444891df07e6122c092834300b21f3403a4007800a001c4f18d470c8e489c01f8039055e0e3c2a9832d155612bc5718891086a0fcc674910f07c506760de8b4d118a20b464341478eca2432092c9e3055e34a46998c6f01e50406080811f800a242c16888cb13c60abc721837518d5040635689e312160014488800d007243443cb8795183633541a18553121201d475f88911002112451c85d713ee393452d4005823e001403a80d5001a00e44f181010c1a4342080c0750202003400790f8823f0014488904312160b444658d4713c6047c77b8b610236040e436890c800b246c06a9043000e001408190d0823f244448580d52086351c4f1807519aa2484007904705a2232c66a89211236136c486920d0237191c91387b906f9040e48e8eb9041d001648d890b05a2232c8218d47055e001c8688ef71222040c00284db121900164888005007e2b8c25784f91bba10d42b68485091a477c51485110b66046c031890f07b613749184103922243b448a40d5923e0b144b340c993ce362a02bc00d127203543bc4053915241445a982bf11bd005602b80150206032402989db000e0cec006807523ba276c532811f0b1641441c4877c820f276c6a54101923e147c48a40e5a0a22e6c1628916812712f40498504815f3e7c91440538d8e041c0808053032a183c0724053820e049470786c700aa04040648383020600540038a6d00a618ec6928e3307ea325c7178edb144e1ec4590881908b202bc591814703be077447f84fd0152332a0cac40b0c09049608381010d8e197c00a8007024a228c0308edb1aea34948414125802a014c8418dc6820f03241c18015000e1a1c08381251c7e1c345a08dc71146294a0bdca23198e251a0a0cbf5126204de5cd8932820f041c092c0150cce040c0038333020600544ed805723b9041e3638007002a327c083860507ce199c081800d00ea33744db8c251339041e363863d0e1a0a7c3d38cb70f52054c2438a63038d032606481038d061ecc00a86c70ff228da064c057002a03244ed810314ca0324081801513b6015c003807523ba041c08fcd530aaa34e2083c103002a276c36387bb00ae001c03a851f1fa2183c72382651ac5040e3dd80150d8e1ac45378f4901c503260728057002a03244b0800712ba1b1c03a860f0c0a0f9c612895881cb00547e940c992be184c4ae8fd109ce255a00ac6c70f72032400a87a8819302443dc80850425005604280c901221ee400a86c70c92032c4b080c90d8e1ee404880150c92032c49980e50aea005c0a28bf511622cbc88d40e581921b1c3dc8091002a19240658933057203244e4800d200a199c82887791162446c28d81028197001c61a81530aea01bc11f88a723520f1c65e40c98d8e015c00a87b90122032464b8213019612bc072860f0c261c944e089491262257c12582b91a79039600a80910192325c0728c7b1245039600a80910fa2015c00a80910686032407280ca820712bc3dc84f90b7616c40b48575168a1d12072c4af0bd603941388ee312be094427c80e71f3e2a22073c6472445039625789251f1a1abc79d80df8c8e00fc27c8ddc8197032c8f38f8c8197032c493892b23ce2ca2065c039000e01d48f382b912be25544ac83e9097a138c14a40c98d8e0eaa048c7b91939015e02b87b90d8e024489781c08123015c3dc8a4c80af1b1c340865d086e001c03a879300ae0d540068b7b0e8212d419d80c901221ec2064c9db23d102462a9850280af015c36380070e821cf41d687b10f4e003419d83a10f763a3c5bf8efa80af1b1c340865d00ae001c243876b1c5e227c79585e8811300343be40578d0238d200ac7b908ad003e00780150e8501162ba81f6802b001c1b68015011201142a28e89055e003c02b8fe7158a0b5c064800d01221de2044c01506da001c03e8255047a3a24044800f0e85015e00a800f06da001c06f8057019601f412a823d01ca3a22065c36d000e01142a28e890113)) (q (ReplayFast.packedGroup 6 0x2b3c58243db86863ce21e3c3c71b510eae00b9199231e0eaa077c16701dd0f263218f710e3e091c56f426184c20d4a1d5c0b1060904461ab82fd1e42076c1d98cc9232d00460888011015108e603c869d04710e9608582fe87371f04727437d87d635821a2ce29130d071e3dc8f2e835f3f6c7e8409d8f6a106a002c00506de245404e891d010a24243dc86cd008a242c0d780830c7612bc14182a30e4a247c4f18907049634f20d7c90d035e23a43198045205106be002836f122a027448e808512120054022890b05060a8c48f89e3120e2e9c1a281af0342288a0d7c039161a06ba04ec6f106fa245c1cd83a5013a24343168f8d038e3f4204ec91f000a18e402286bf011e02743ae80e9a35e03a21d2c37d1af10e6e47480451a8e2c0a1becbdf13f2071e0028045055e278c6a38c87038e3b82065c6d70f6a3dd40658e2a86df01142c28007248109ae003905081f700e45e14005923200147728916800b001439e80fb121d088e8f8890c81f7011448f90471b4e1afa002c0fb0009047e30d8b0e81f701140428007044502761cd891e800b2464022891d0e7a027400289fc813b011448e891901f609ac484873d008a247448c809d023e27f2135c73d123e011435f90a103cb369c48740fb93c627f2022c045122a322c07d41dd9fb641f207dc045122a079448e8e75121a077435f905114363f4415786eb1a8a2464908803f18722444487851d06de09ac48d877101f509ae13e81611d862f1466540fb808a07740f28915123a39d44868a1b12323f44307921120a21bac6a2803f06de1e4c25a890f065a24441578863011e30e40e089070d7e246c61d80fb04d624221b7c3d701ba37348c6426b807e09ac6fd83db06a3104400b40fb8a3a0d442e285c706de03ec282436f8a3a20943e98805184a12541e0435184e232c20f2c04503ca088e652905083cb0d440f287bb03ba0abc3758d4504ca00fc3238b3517b2304c387822307650d460f2864103ba01141a88ca520a21bac6a2836f04ca1b54146436f8c821eec0ee82af1a8a09946fa8b3519be1a4c387822a86a3079432087bb008a1b347c28911121e1c3c71483510f5907963dd81dd008a245448684ef0d42414448c8b8f1a890776022836f123a276c7e890510c1e0d44022836f03ba2472022c1e506c60df448e804516ea084c474862f19a63e32022c1e506fa244402289f11fa10e6e291890e86fb07140f2c7bd03ca0df41cc8f8d073623a4043890d0c4e186c48b89190d9a3cc21cdc1e506fa0e647c687bd0c6618744868919095e17942ba8b6887331bac79c8d4486fb0e6448e86bf13e248447a6873d1236247c442890e83cb0d941b3870f03ca1bac7c6837d123a27c4908862d0dc23c94486437d8c1e0d942ba870f06ce1ef400a86d3094e1c9438e839b04ca098c2db88e9156618cc30e890d189624620f2c3650aea1c3c3de816d06fa24341d284a70b6e07943898d4513fe23a21d2c70f06ca15d41be890d123a18b41ccc91107133134487437d894613e476a42599a8a1ef41b2825906bd01163de84e5119605b41098d5d00890dbe4ed86f11fa24144307862f13e20abc1b4c56f11d10d7e1578e090dd50d46003876b055e1eec6f486eb1a8a09945008aee849f01bc622415b8c76253a06ac1c3129d02fe4ac800713c6351c05f896112160b2c468815b049e00e4157835112aa191c01f87dd09f212bc6ee848d07e6346c06a91df023625a41af80bb0bb90d7e46884af09f200fc32384350ac602ec1aa80631fa20f6c309895e86ab05a416185b286a302fc4368960849f0f9c3ee8a3112b1056e05f895912c2259430c815a82130424127434185aa3bca145c63505150a0e0cf828284ab00e412a420f8cd6083a102d1bf0409017602e916a867714042c143338a02153a008c501002104462808110864b140422640758a2e01d2191c50f00e90c062898074816302c403a42f98a1601d207fc0ff00e9041608280748217042c03a42f7887e01d217ac54100e90ba62b88074858f15b403a42c38a7e01d2155c53d00e90aa629d8074854f112403a4299887601d214bc44b00e90a56221807481131ddc044406588c601920d1c2b503450a2e340885080770e9401d42878e9e2b22141c7b9103509564ee917e84a31ddc745424d801a32a2124c363169d09063e28f60847f18ec38c412d825a2e0a11ec039190908ee1628f5c847330bc1614219893210aa109c7bd1529011e16c86088037006c0234205a23a29da101c1c508e107fe3e18af88227191408940378c7e00da00fc01f110d07f61af8eb4811f071c04741f7882a0b1a0f7c63b07ed078e31f8c8883bf18fc77441dd8f762cca043c7bb010d075616a8e2c83a7014477841c98c6e3be2005c7c30015071e31f8894838b1eec2a441c18c8a43ca0dcc2e10f35037631b80dc8367191c9134073841201ca0d7c6cd1d5106b63da870a833f1ecc6a7410f802a043a0cec3d71ba5056e6268956817f242c16588d1000e351c4f182af00da02fc4aa406d807e13e4555806c817f0abc4f18d4712160b2c4688ea113c6351c4ac80bf024b1b4442940bf8eca2592036c1bd007e06ba003cd4713c60abc00382c505962574468806d12c202fc4b281231cea2552091c03f0c7e067205fc9e31a8e001c162806d12c206f416588d10072) (ReplayFast.packedGroup 6 0x351400980570dd60ad400280f51b2e248456a80370742278c1cc84fa81eb33d400982b51a8a001449086eb00ae278c15780f50d021a2c69d8689233a059c0068c231a1600fc322891109ba08ec1a18293069620d44848f270f920e9211dc005141a248207ac0f51a8a096468586450475096600982b5000a248415789e30dd60d0c1a5890904b20cd63518167063e150a12ccc23233908ee00982b51a8a0014490834b12121bac02b89e3055e096411d8a5484b300fc13286a3006e0a340b3831f0f9108ee4f18d450dd6070401f8013056a0014490889d233a30f448a84f91c8a388207ac013056a001444e8921007203d403f919c81eb001449086930e95015e009805701e9089e12f82271d8d03d600982b5047641543338cf501ea1a2476440f5847603d48ce8013056a415444e8243987a244211dc2af13c6351400982b5122a1bac0b680f5233a33d411d889d1a760814120c03f0c8a128c27c8caf1a7e33b211dccf500260ad44f189150e7a1bac82a80f5233a00e4329914d1d3a08ec03186a709423bd4102423b8dd635144f181c1040b308c68541e7866a204a07ac0131a8a190c34986a30d2a015c07a8d4513c6099400982af0dd60ad4120891481eb00346a289e304ca004c37582b513c6059c82a8013055e244455f8b0b0686242479383b080af0ad4002401393c6351415786eb01ea079c49b82650c86004c49d86bf0f76280402b86670d261a541158365002e1d24120892e80af1eec1328e530fc21642009cd4501ea079c49b864313c609940098829120e090c49c823b0b0a015c1a886ad0e42096449982051e9e12c40988b210a622272102c0571a8a03d40f389370c86278c13283510d5a1c8423f820486a308ec1218939173e295212cc0131a161a8411d4245854e197202bc23b0486199c2c280568477090c49c8d4501ea079c49b89e304ca241c37582af125e08ec3e2872d04620d0c79384230d5a37d4333839484871cf407a41f3885607c615382c70645079e0098d0b184624a20e5c295064506463e28a43066a0c8453f8e39095a425c3a28cab081905e61a18adc822739d48ce40fb90fe342a07ace830026279400992071a1501be07a8c330b69004e08986eb002618c452a89db01f64674497806f20aa241c165803913c60e0c67a873d001a24e42bc8e9b0b16449435c86b7026a1fd209bcf0f19e9044e375801313b603ec8ce806f1b663a0a07dc6eb0026351407d8907055e278c08986930cce015a089c1c10252191c040803f04ca07d40bc8df50e421f0425284ab127215e401b80632176059c1d8831f16fe248a07dc9e31a8a1bac09482af0026191c01f826501f63a0c0898c12825302043238265048a0a343678036822700fc32391df094a00dc09b40fb8bb624ba07bc64704ca01f42528871051901be3758d45007e278c15780f704ca191c04087bb14022cd40fa8b8d19be01bc0bc8e5304561a4c8b640f78dd6004c49785db0dd6278c07b816702c246746a2803f055e2f7c74181c10c8a044c0318fd10c3224cc431835081ef004c49786bf01ee027c67a84b90b5903de009892f1a8a0abc66580b501f62952009cd45007e278c157816d09f2004c07b842d095229e40c8893b0f7a0d7c1da825f02523c9c19f41918f26072c1e98d4513c60abc2168013095229e427c803f02da03dc59881e71c6244f4322819d03e2064404b41e79a8a00fc27c82af13c605b47308a5507a64674009841703e233d46268ea30c32064449983f503cd072e6a289e3055e004c25184f902da07cc121843f07fe072a121cd45007e278c27c801309460abc0b683d303e6005c121863f036e10c40f383d70b322882121c3d3048646720f9c03f0881004e37583d3085a351401f89e309f205b4157825920aa07cc009844180f23982009c03f09f22cc40b68c3309f200fc0b680f700263bd4095843f176a072a21fc4f902da00fc0db83f503ce39820f9c4f9007e05b407b8b3103e624cc31f88c5086a398421e8ba10256119c199842a84b31bac4f182590aea3b520f9c4f9007e05b407b81f304be10f486086451c8a10cc0f8843500c606441e180a6887b1f0c63a85ba83e707cc1dc86450f864302216c4f9055e351401f89e302da2cc40a78e60802713e401f8ef5086610b4095864500262cf21e9c6eb1a8a278c1cc8e590fba187c04043bf820a01d20acc03f07ae03bc0894133807e033c1c183cb0b9210041df8d811ac20f9c217849308a616242c683d30a5e04cc0ac427784ee0b2406042ed9fa227c482982ed11bd10ee16588d685db0b2c50d88e2854b0b2c4fe42378a4a131a070c7bf095e1d1411b8b670e46091407042378f7e12bc3a2825b046e038625787bf0e7e0ab415282ed01c2363a0a4c149055910de00b86d11b45099e03e84a70d9e1c8c38e821f0c7a099a10ec07d00f61b3c31a8f250306447439083f904ce08745a185e888570aa416180628853444c10c441f886612346ee441d82ca1b42205c7c50f2231d42cb85931d6e098c2478415076d0fee05a8c0e87ef129c247871c87e70a6419142318f8a08c21f5c2a905863cd43e287e10e4e302c3a943e982160ba418043e5894e0b1c2db43a5874a005a10ac21504ae32621cec7c306421e4463a82631d961c9c3f0839d0b520f8641c801687bb190c3e2826502ca))))) (q (q (q (ReplayFast.packedGroup 6 0x5bc01c8fab089a38a42c3444d889a3eaa23dc5b10b6e3944180416f88f61084242849f091e05bc02c8495a01626520b7c63b095e1efc1558f850746005c1748f9d0b6e05bc180448f88f6108439f801320a2120e31d84af0f7e135c82c8483007e1f74368843507ea1c7434c83e2890b11ec210863b0e7e004c25787bf1f0a0e8c00b90510f7e135c82c8163183e16ec3c78d04890718ec25784d720b200fc3ee8163086a0fd459e85ba88fb0aac1f4444d9f1a38a4460844c88f70ea41b2c73f06c911d615c893a88e30ae449386271261108639e842088cb2f44473446393fa2c0c47e4459872a3b7222bc1230c5511162228a98889b27148888c3688931db42b284750a05110631f856e885b126c4984421888210b439f8449058a10844ca42c58c4231344fc82c5122111264c28449121d10b64cd898b085a17cc22689de88a70b1c00b444d9fb638a44b282af13de0b4403688e2889716fc51644498c4210c2210c421122d110e2f9898a888325944af80bb17bd10b62168bfe887f0ea46c5443d85d2005a216c73d08590f4625c83d10a4110b6216843d1a5a153221ec96b075239fa218c3951f1910b64c5873d1c8110861ca8e28882f1bf489543ff88422e2452243d7935e189c4b841f383e6042c40043d392162444484856315f90e9625e8f1c831f25f40c789c2871f00e44888563071d0e6605f82d12019048e16f8122872b0b1405f4365802641421afcfdb03c6277a1a8ccd50f2a15644c9432d8c26270a18ec58905f315542ac899e856b189c4be42a1951a01644c9429393862e6c4e5428d91a60b444aa427992d20b3c4824259836a11ea122c785057218c2121c0390e76174413c8f8c8477070c23d4225833e2742100cab7099507b6153832283d707ac0f68647007907d614a866283e704140998d2b016106461a58b1a826f136432e4133852e1972095c1911e7104a63e181371c72373c2548a42822708041508c0b05f2142207bc16d00ae302c07b831d1c4503de0b6842b01ee0a54793812f00c503de86b801701eb0ba41914057854e01740f9403b9c1e015432e82a7052e0a5460580171e4e289a009c013056a03dc6858133122a044c00982b501ea24240948057060e351437589e304ca00ec6058c311e9d00ee6a281290c7a278c1328013056a04cc19680f71a1624542778057060e00ec15786cf0e42124c0958cd9076104ae00982b50266244448a8005124204ac0068ae882971b64122413380ae0c1c6a286eb13c60abc2f78cf5029603de00982b51a8a04a401d86eb13c60abc01b891101ee245404b9211189a33d207bccf500260ad43758d45025224442708d3513c600ec01b919d0c7e04ac48f80390a5a2f7c7418133177503d607b919d19ea351400982b5000a248409486eb13c60abc07a8d0b122213745ef8e83012e2c2c48a409782da13e404b40f581ee03d48ce40f78252278c00986eb056a3514002812b123e33d402b8307055e0994396803b0c7a2454273852d01ee3d3c1d08c3081ef1cb448a82ef0d9e425c39083b10926163a01bc03700f603da095c9e31a8a015c1838013056a0abc0fa812b123907d63788013056a278c6a286eb0076015c1838137122a33d41128f0e826f1f0c763879104be31d2094c013056a04a48ce891919ea2f6c0fa89148253004c15a891900ae0c1c01d86eb1a8a278c1578265026e183c30d86131a163a0c01f812903820a343e4872102ce12ac03141379a8a004c15a8057060e0abc37589e304ca1cb409b8914844f19748c5829500c5079e09481f880af004c15a8cf500ae079c48f8ae5044b004c15a873d242108163e182ab0f21079e00982b503ce245402b81f58dd6278c0b68d4500260ad48ce8cf5055e308c68584f9122231344f880972421079e00982b5000a24843b18f0119e9015e67a8d4500260ad437589e3055e099402b872d122a04ac0068f01123d04ae1d08af480af33d400982b5000a24844f18057122a139c095891f064224241a5876f1632278c3e08d4500260ad4002892100762fdc729412b99ea004c15a8057122a001449087631e0103ee3ca91ed0b11015e00982b513c60e841cc403b8dd6004c6a289e3055e199c01d8265033a0ad40028921123e015c48a91750e59015e6a289e30dd600ec02b8e83055e099409580fa833b099453f87c103cd04ae01f8647182608940fa406f82da1f0c3c5806e8077015c741801313c6351415782b5233a0014095819d147200ec4ed8db2807700fc0b684f9153e398485c81510076014471190a6807718fc2da85b3007612a471186aa833b04ac02b8013056a35148ce89e3033a2274102891502da13e43e182270d4a119421e420580260ad40028243124106766a28013056a015c90889e3055e1a3c67a819d1e1e2452097c10518d204bc053829700e906761d08a788257467468580f5984633d202bcd4500260ad4002892101ea04ac3408d99233a278c3758d3b00ae0abc67a819d040a18e401f84f910c630e4896801701ba3b0c077419d9a8a278c3758167055e052c04bc03f195e485c61c809707ea06720a5c205233904ae07a8013056a001449086eb0072015c33389e3055e365c56a86930d46247c67a823b02560e6419a890906960cb42fd412b82ce0014490824f029e052c0a980f102563a7c180423b93c6) (q (ReplayFast.packedGroup 6 0x1cf404d40e5931613ac4bc409b81ca01c404d806709ae41640b683a902521e2c0bc409b80e2019c3e1803920b20b7439f809b0219061666980c082f3019c16d87c30b6a16ec2548481082a29e2086d0a9075a137483640e581ca3f6c39f801315b50396037807080ff019c3e18c0b19fa387c63a807e80df019c26b83a920b200fc09482e700dd01c639e8070812f39fc50d905112ea0124176408b85ce025a03fc1ad172501c68f280670f861cfc1b2807f13aa267c490807104d60abc78a82cb037a11045ba88e706c210540b68c2d021a122c23f8dbd0b6e086c63a407193aa270c3108921131e27442df866922560abc78a82cb037a239c2e780710896022c28d818480ff0d9439f806700fe1db482880e503da2f7c4ca89170ac609dc0bc8b7483db0abc01c898b133624742b18277037a2dd41b092470219039603f80e5132a361466a40e58e7e0d948288bdf00ce1f0c4df891d058a09dc1658e3918ea2fac471407f86ca1cfc82880e505ea01fa072c2af0556019c3e180e5185a07b413b80c10742334c3f9910919750bd61b2905105561cfc5ef82c5855e262c7f4891d139a09dc16585bf037a238c0458d2d04fe25e2045c0670f8618fc424803f02522314352407f937e245c15580670f8600e46c289bd186e0d0c03f8b75011501fe033832100fd07b616d81bd1ed62dd40fe810d082a2c8c0f64285921e12dc48840e581ca019a141c4b91a0509ae5d689c280ff01fc3c841ad80ce0c841ad879105fe03f418c40e585d2045418086f901fe0c6203fcbb700fe154c1a18323107643c2045c039104243ac4a48e930115019e39e80668197116c192409d94ba26d2033c06713b60394033c0670e7e00141ca80cb033e02744ef912b01762b6426e89971e1a266a065c0cb035a0a0c39f84d700ce00141ca83a920b209ac257828501ce389426e84be850b381403342838e7e019c0028395010a09ae54c84dd132e27f44cd41ad81961cfc0338005072a1ed40d6808507fe44ac3078e47169600fc27c84af18ae107c07381c700f60dda0d6c39513be44aa065c26b0e7e019c1cb81ad09ba032c3088005072a02ec2cc8995061230645f484c511ea0a0c7d641ad80ce0e5c39f8005072a0ea40d68283010509ae033826b01960e5c39f8005072a0a141418083082d0a160028395050a257c5d68964850b00141ca84530d7e2e9c16284b9102200e46aa89cc84d7261403383970e7e00141ca81ad109a0a0c47942678ae615d41b98f58835b26144fc898a813b06b404e86e106e500c62958030839714742ac8a8d0b160e1c8284187893a41420b7c5bf0ce2061a0afc9af20ba26c208ac2f5039503d64ab84e712b9019e03389db01cb1cfc13540e1850a174a033c42102de019c07080e509d603d426e873d0e7e1a0c3df8911072a121207ac42100ce1cf439f816f0f7e057c54e81970c760eb4486897312aa220c47840e58e7a1cfc07a826701ea1cf439f80e481eb10840b780670e7e1efc54e81971a8e208a070c73d0e7e243c1ca898501c22f944c340e18e7a261439f890f12ae057c54e8de480cf1cf4033898f1f22019c4e180e113961cfc8688b8881c3019c4c7816f084229a46988279155d007e3338a7f0b9e045400f40678e7a019a05fc6130d762e24157886880cf019c39f80bf0e7e038403380f5072a410c48d89110ac62a8a07ac0670e7e03d456d80e5066f1374195c9950c26265a052c4b90a4a0292194c3a9158e261a0d2ce472255038639f806701c202fe4af8961017e02ec5c440e181c2108439f8067034a48940729059075213743ee89951332265c12dc3e70c26188a072d05101ca410a0d2c03910f23642070c2ab08421cfc033816f0f7e02f43c8832b01c2069412d426792be258405f8b8884b7193420940e185561efc05e8791065612b423e847b058e038400b41a5895a06941d48485072a06fe2418fd0834b191c5b3847b0e3a096c16386ee81eb26144c3890f0c2610c2033c42102de03d403380390e7e06944ab896312be242c49e84b90ee5069607a8067034a20440df839507a506fe25c8811007238a46c18f3f0e7506964a08aff12fd03d63df80670e7e0aac19b80f51a8e0694477895f017621320d2c73f0f7e019c155833701ea069439f8d47037e114c7de8328837f245c48888e90c52313207ac2ab0c7a06f4429860b0da20f1c07a41a58e7e00e44c28941121e0c245f68d9111e61ab442940678e7e06940df826706860bdc033843708a738a44ca4437960e0ca671488f480cf1efc31e8853037a22dc368860b055a220403386171646376c63a8a8284cf099c17bc2af0732351c54880c30249099e3b68e29092a2fdc42941bf834a1cfc4c2890f072a2f241a1897f037e2c1c47941bf90a606f436882ad110202d482c8834834b1cfc3df82ab08fa1b4442980bd0f220ca41958267034a12b420981bf086e165430090170c4a0bdc23640bd88fa0aac53f878d020a3ebc22983008143028405e4337866e1bda241ccfb122d05be39e842102de1cfc00986830f7e120c242d05124523e3426b90590752183c257803f083e1c72241c42102de1cfc00987bf20a23e341d484830c1e065a0afc6c50d061efc707918b18ea1e4419584ad02be18f4558444d875241420b7c73d02de25a44c7899f093624ea0b7c73f0026) (ReplayFast.packedGroup 6 0xa624883a9005100de009818e804b045c00c8027064a067c0c5881705661cfc05e899e8033009c03381170f82009439f8019133e264c4ca892b12221afc4bf8d710582235c025896c8033045c01280670f82004c4ed8037003200a427a840f027e348a014cb4b0ebd006608b80250052019c01b800513b6004c25e82650f820734200864715a62cd452180bf018a006471d84f51afe005a062c9af130a24c428388dc803344ac5c48019130d02fe03387c1009706740f3403793b600940098117004e00a425e80670f82270c4dc82f9226244ac0ce81e7056900a601280270d7e1cfc14e8ce1002624844c784b5127609b408b80670b9a028c5c4821711ce272c4be819d006d00960138067022e099416d8025133e009c08b806704ca0b6c01283250052012c40b873f017b045c1788811097a031439d402580ce1f04012836319b60922025c06704ca1f0439f801503f2263c49089c31002064c1b085df08c900a608b8325004e1afc39f829d056e338449085bd0c26263c25a8029063209fc4be402980ce0b6c13287c103f220041b08ebd076604545214027822e019c3c98029017e002c095904b0e7e004c01384ff009604a414180bd132a2e244cb412980ce09943e0863d116e0e74094878b02e102f62b1904b09a1012e0338321017a0812013c029022e02fc033800b0f2604ac39f80132096012c4ca802712d9012e0a18563097a012c408811700ce02fc0058793005204ac8258ba70e7642542df8a328287045c3c98029017e04ac033800b04ca1f0439f82ab002613fc0a1863d116e05c400b80ff85d203fa095c0670f8204aa0bac627124d050e1d482688253019c19082011816342400b40bf80521cfc0099240809700a439f80130096045c094806f868a265a025c02900ce045c39f80130252012c005806f04d1012e08b802900ce1cfc4ed801302521a0c3e0804b03ce22a2025c9db04d100a6033811704ca0b6c178814310220c9440b80bf0b0a002c5a583a905660a0c19481751376265c4ba856306620d44025802886630cc403341758286045c1928067017e002c159832905060ea45a5881705b61e4c1b28dad00961aec71e833102e90d960a18117064a019c05f800b05660ca414183a91696205c16d8365132a25b413f891106630cc481f427f84fe44aa1b2c143022e0c9403380bf00160acc178881105b6158c39f835186521614132802907b61e72159c0670f82099416d80b700160aac0fe8017094e0b1c5c840bf822e0c940a1806705b609943e082b3017e26ec4d8898713b225d43238ad31486345457a40bf822e050c1928793017e36546d68e8510f10c967b380668567276c3c980671ece0c6467140bf8286045c1598143022e0bc42f580be856717ac3c98319056625b44ca89d912fd0ace2f58b4b102e276c1598a1512e10ace2f5855b05662f1a18cc06703fa0b6c13287c10c8e2b4c7b88a43033a2bd41dd8415194627d417acb390201050e08b806705b609943e081f910020d840a183b883f3062c341806704ca1f0439181f91b4237da178c06705b60c841ab8af48567184c65340bf93b610943c980bf173636b205fc563056602fc528894885672e6c4de412b82da04ac3894269969644aa00cc613136224cc00c88de814b019c190811080532d2c40b904b225629d40ee80291376237448b8e5f12e500a637881cd0052243448c8a6b173206040d381ea8053412c1e886e5014a0b2c3ea88d30fee00a20eec1dd1235062e033868304ca1f0416d81fd016e200400b84a7206502de0b283610771006605184e90a5614bc26582b303160f3400c80b701ad084e10b897c8403019c19081ed98160eda07fc06702ca0aac180840d01fe29fa0bac977079e0802094c0670f821b143418c3e822f1cfc038c73d00e2019c002817504ee045c094821320b209a2094c12900ce01c43db81ed022e0d8c3d482f11a1e301a0f6c06700e200140ba8277092207b2094c071000a05d413b8fdb025107b64ed826882eb019c038811717a6019c3db82db0dbd04a603881750e5d045e08b812882eb313c033412993be004c7c64117802601c40338491248101c639f8071022e275449082770ec101c608b89d500ce01c44dc812903da179c4e58bdb131d04a608b8071137227544e1862102e9045e39e81288227045c3fa405d82260a9c02e426b8eda0d42094c07100ce09ac4df89b505ea04a44c584e713b225e401a81ae825309ac4df891d237a019c09482f500e2276c8f282dd0882362a17ac73f00e209ac47189b51a0e2472176c41516f109ae39f826a858b019c1ab8e1e84d7019c094826b05ba01c401c82c5135e0bb44a484d5130a139c17a91e485db01c4094806705da277c0048fda85eb110406442ed93b62bca162c07113b62f7a135c26b11ba245c6e4898484d701c410dccb517bd077616588e0835b2354165890e825301c40338129035a26fc4da81ed019a21fc4bc41ad835a24c40ee894900e23edc2bf41dd8252019c0ee89bf03da033473141ed802601c492041dd8e7e07740d6821b002607b210dc071025205e403341ed80e226bc0338c03018d06b6033812900e227e40098179819a0322086cfd1172a0434828412980e232d409489370fde238a094c071196a2e52086cba51d45026e14b810080e3026c7fc80708137))) (q (ReplayFast.packedGroup 6 0x1e52102c00d0a09080600589ce83ff00343cc41f980161f1a0f9c00b0f9507b6005893883cf002c4b341db8016247a0e6c00b0f9d06c600588e4834b002c4c6419f8016274a0cec00b1391065e00589b68327002c4eb418f801625ea0c5c00b13390626005855082fb002c19f417180161aa20b7c00b1381055e0068778829300343bd4143801a1dfa09fc00b120504ae0058950825319fc33e40d39bf2034c56b41258aa6040208bc36d2132209a08ac4af0fb22ee422a40bf8f8a200438e871f094e02fa088c00b0c7e09f41b880e8820b06541df40ff9af6255203fc66700fe068207ec63d0cce06843628b9c81c7289c00b40e18686335a062c91117e6232a05fc25d002d02f6257863b0e39029679986e8809f1b343dd804e812314b413d873880ff1b1401d40718d5a1972033c00d062d01360828b4503e5012e2918b58806f00347a840298f721b3400a863b09f212bc2f287250e3a15d41108ab30b61009e313896a804b002c3a1401f863e07b200ec7c504ca0b6c05b81248033042c1f48ddb08550036006800b80721cf439f811700ce00643e1800b003a02443418027005200dc02588fb11d223cc00f851b1c7231d40128bd104c623241cf83b7200a0e046bf88f51cb211dc858401f803e0062025c06700321f0c00e8037012200a458389851542265200fcb13003d00de005860f032e391a014c00b04ee00a4490402580ce31d41318e390f861a0c1cf83b7004a102c1b085a310020cf2013c0670d060e6c03f8c750d921e22012c0670f86102c2dc84a70829007e34180670f861e4437c84ad1a1a16c40b285a1074e1c1400b401d80ce00643e1800b003a009407f8037003e0304895401f8032007401286bf0016019c013829d003e274413b8c170096199c10240378c1e391c37e86d1095e0bea013c019003a00a407f80250556019c3e18027137a012c102803714fe24c40b58d6507ca26ec00b825d009a0eda025c01901fe002c033878d2256183c72386d11d9500de15580670f8608142448a7f02d60f9420a83b70a2a097421e40298016019c15782770725009e00c884d004b0aac033807120b1007600c800b00ce007400f82770052009448288f30922009c47a40298016007400f82770032019c4c289c309222654013c4dd00510096005801d003e09dc00c8067004a009c4e88491101a00a2013c26d001609dc00c80670ee216fc013898f092212d462c8986804b002c00f8277003200dc0128225126900de033898f038a24a2012c629003244ac27684dd004a012c042899e804b23340cf88e6803f0014490401d80ce00643e1800b0f2600741488013004a23ec47488f304da12e416088f1095e06c4464816d10ca13e400f8e390a8e31d475b8a7f04c612cc3778745076d009600e8291002600640058025122e26f44c28037129202944ca84dd0052007c20b40a58032019c190829100261f0c00582eb11ba076c276802900e6129c367833d0aa6265405c84de80e7302c00b8165076900de00c800b069635944dd8037003e1bf47058972803f13e400f403791ba1b9c4ca4025803a18a4148800b20f9007e033816d0f862194257863b150e31d42448d9e803b00640058067004a05b400e88fb11d6030447982dd03fe219410b88f0803b0064033802502da002c00e89171262261413b82dd03fe21945968972803b006403380250f86002c314801d0642007c13b80370b3244aa01bc2dd0221007e033890705ba0e4a00ec01900ce00940b6800b003a262448d893504ee0b740ff8865042e25da00ec6290032019c012816d0f86002c02582af002609dc6f681ff121e242401b8865097224341e7823714ce0f3c033801910ca05b43e1827304ea2f8c00b84a70b6e121c2df806702de19bc2e9801f003a1be41de8de280970064033816d109a00dc025892905ba07fc038c8650751012e01384dd1e7d00de033816d120e243c16e84eb03fe219448640258032002c0338185004a23ec47588e911e6232425c84ed014617346d7886f058a2e2447e80370c1e1bf41ce918f1f0a29fc07e8016806f002c0ab88c8804b002c0c28025137a262403888e0804b0064012800b030a00dc46a88cb11ba233c1378026806f00640058185008200dc48b8985097213b4051802917a21bf44ca8cf107ce2ecc439402580160614025802511b9012e0058185009624c449480718c52055a025c00b00ce1f0c1ab886f058a00dc48b8985009612bc5e8860f1c8e0e8c1ce8cf9011a31fa025c98500161bf45e8403780160614012d0591099006639f873d00e20094009800b00ce276c00c802909ea103c366836701c6122c41186048053391c3af401980320094009800b0052276c01b401993b60094009800b003100a66988028806f00940098af080533a444c74027831218a42df80e12255009639f873d00ce045c3e08025004e0c841ab886f058a029416e808d19460ab441c83b702fa098c106402793b6019c08b87c10016009c1b18005152609dc0d2402793b6002c26a89491e522422012c067022e002c00a8683004a0c841ab886f058a0e6c65c8073024237dc6eb880110860522012c00b09aa24244a1894104ee38a200cc9af109a23e2005c0390e7a045c03380270032002c012873f002600dc014899e806f009408b80670032002c0138013006e) (q (ReplayFast.packedGroup 6 0x3da46e28a2a818b4904012801f00d60312053c6350da21694758818309fe005c1fc848b01b616c42dc871d024e1a8a035c01d0f8a05b416e8ded00d601ec0fb406b8c6a1b4400b86070306129c0e183f90e3a34cc35180a71ec5007e226801f003249040128db100d6064c02ec05d12d101ae1cf808900d6022406f8e870609037e74382830bea24a468980d38c8212bc27c80570fba00fc16f848d1c8a477c03181690481022605d905080d73a1c4c3405d9d0e263a02cc1a514e606c200fc01f003249040128059139624844cf805d07ba241430e8aa1131d01764cf89cb00ba047c4be405d8326263c291909b0326263c2918641095e267c72c82610676122c0f4821880b31134920801f00b20094198819d077e1f141188ba304c2099479386a302d60eec1db82db06860ad202cd241004a007c037805901be1f141188ba304ca1f6479386a30d5a03841bd4059818e017200fc019011203e41cf80890032411c0f281550112007c098801924822bc456d806b223603fc30d834700b225b2035caf1208e161420080d302e601ac2b18dab017505ce8238da7130d01ae578834d115e01ac4078da709ed055604481550031022600f8019248202244e589211422064c4e5807b095e263c4cf852309ba2dc489588e70c3a13e40738904811336c400f92410032009419c8089033a0694116808902ca0cc40c581a5033a065428d8173175e2dc4340809f03622e8c27c8e59027e054434b80f105ba07b20cac86503290226578830d15b6022488d861b1b4e25aa044c4d7061a022474b401f83460e040d18223034606ec00f42159296186c49f41bb8a362dfc77f41a383460e7a0b9c12b04de05cc0c941a39b622c2492080250c8212bc00f851b003206ac32087c5032a396419d8ec507ed034e06784ed01a5007e00f838b0345007e6d881bb24822c2468984f9004a190425781ab003e04aa0ddd24110ca03160628195832a064c4a9887511cd065682c8af082e706740c581a50402170401b40d384de255c46a834701a5055609589410a46093207cc1931536263a00fc641095e06740f382b306123d0c1c6824b02aa16cc2a98aa304021a0440082808033009400f924101f2006468941058376457200cc0190c6a0414174810b032a0fa408082c31b7a41cc35185e902e635d411c419582c6042c174807b0c6a12bc27c81c906aa16cc35182a90856376c1b58215181a113c08041058c6a1b44127821d002e0414161842b0d46095c38f85a70e4104163688635002e065408286350d464644140421d803218d425382c7032a0b0c21586a306a6087410ac21f042906560ca8322849f12bc27c81c91f0a093a00cc3ab06b600621d5c7c50c6a1b441d5816b07910eae3e286350da20eac1e4c6a30e3a1c7c2568f3487571f14161831f07ca0f82130c7c504623c9c389424f8c6a093c1d542178a6a19cc0a141ab8672414405d83471e86306c12586ad1cba22220ccc26d0355007e5849241004a007c037821720a2037c26b905903320ea210bc95712fe414412984d720b223cc83a8199895e190402b87dd007e0b1c2468e4506aa098403140df95b638a430e88f480af12bc06f401f804a490407c8057003e085c0cc43bf8cf204fa10bc025042e490202ecd9d11e5015e34080571816038c40083e905520174215401f8462190c00f8f2705861a8c1f540f981f22c2205fc7c50c86099405b80be81f303e41c5c3a915e103e69208025095e19041df839f208e009419c905109ae416405d83471b56306c1c585530d5a092c1aa80f8878f170413443bf804a085e3e284af20a2416472c88650aa60b0c21582170d461ab45b74223844624621c0c19d034a08b6527818e83ff187430d88f0834728444e541999f1a4144239911b09c608b200fc26504621f1479383c90d4605ac1f2801e827b1f141f28415077102fe34080be8197068c09e883f0fce159410b403b8c6a1b140cc86810076197443b917b0bd2280c065412587020e0c14881250ab207fc09ac367005604d42c5430592ae094c47941338a5a03ea092c68106ae013407183050d5a196c092821681c70134842865f0cba089c0998207054e0c7c07143bd980606921d7c19d06322a8c10040898a3602221d6c07d0d92211a1d3c35705f90e8e2b38b1a87431afc28f8243802a07ea006c00d1cd9046e006824281f7003407d400b8016046a074c00b01d10cce0058332873f002c833439d801648121cdc00d15b9024e0068092872f002c813400f8016003a075c00b01d50936005824c8563002c15841a3801a068a1c9c00b16a107ee00681fa870f002c3a84109801a042209ec00d0279073e00581ce870300343604287801a0a1a1b9c00b0eb10dc600583ee8577002c15d4367801a21821b2c00b075d0d4600590aa8697002c3a3422b801608aa1a2c00b1f910cfe00586148453002c114433d80162052198c00b1a2d0ca60068e5682e7002c0b9432580164222190c00b084d0c660058fce862f002c81842fb80164392178c00b1fcd0bae0058fd6858b002c66642c1801a320215ac00b20ad0ace0058cb2855b002c6f042ab801a157214ec00d160104d6006813484ff0034708427b8016377a13ac00d1b3508f6006823c84e700345f74269801a1cea124c00d157d08de00687fe844b002c4274217801a) (ReplayFast.packedGroup 6 0x27a46a48756800b48e41ec40038006001c00982f70009001e00380050006004c00e80c119a6000c0098005000e01ac01240078006001c002800300263d9c13b891506de000c00280131ece09dc48a818500720abc26a890903ee3c847a586cf038634cc1fc823f0306243443f8916800b000c00c8005072a00ac00c8003038a004a015c003000e000c00980190f760abc36f40198032000c00982af00ce248448c802b030a0e6413287c5010202fc118864303ba016c45f834307720ecc115816b02fa2e8c2ec40818056019c48888cb09ca06fa015c0671222246400c8003002600ac6a3802501a6040a015c0671222246400c80030056030430e838880cf006400182cb04ee0e5401588df11ce000c1658277072a00ac46b87c504ca004c1578025017e08c40ee86bb09b622fc469834304562e8a02dc357023100ae3e282650006004c79c871302da10547af86430049006601c80191232248448889151a6a076c4ed82851fa22e7c2f884ce8033276c001800700720b2c012801911ae236c47388df000600ac87681dc8057156c00182cb036209dc32182650d0204cc0d640198006276c00380130056019c00c89cb163e25f200cc27705960e0c148805b018e00640408319031606740c783511cdd00664ed80188103276c040899712ea312440e84051cf902060508fd080cf0094340802b0006004c00382770c86099405c83f08057000c0098007004a00e401580670326272c4dc898f096a274404883c680cf000c0098007004a00ac1d7800304ee004c0d98007010206d401281c10056083401f864304ca276c01c82af00ce0d5c19a8095014e3654135409585fa2f54793810b059a02c2033c067130e226c4a54067812a20f44c989471366260c13a830d117e019c18a821710ad025604a80a321da19445bf40a39a9225fa04ac94321da2532015c277010206d4321803f13b600e401589b9131e0dcc4cf8095018a0be46c08d61063a02d41f3849302b210ba04ac1931a92254a015c68104ee190c1328bd9007e02040e089db007200ac18c8197033a069404a82ef018a14740924095834a06d413288a30146147407d402b8d0209dc321826513b600e401589b1130e3f34099402b84ee0e0c4ed8291012a0bbc06380c50a460494457826b0542264c361813b005503161ab868101c602e65f18800812b1a0413b8081036a190c1328bd9007e07044ed88a31fa2025413780a304d6029c2f68993006e260a053c2f90a3e03ea051c1f521be018c14b8d3301dd025634082770c86276c4a390d905f603ea02dc03900b6276c7e88ee7042a157c050899712ea3f344e28b9f06ce1af43f587e3012a102420181130b19028630d896d21da25da02dc18b033a21b40c7401f862214a488040199dce3f42001c039003e006400187b90d9a009431a8c2b083500ee36687b9010612bc04785e51e5d00661cf8d13089a000c00f8085003e13e4257805b00061ee400c86bf0076039c2b98f1880b7007c00c8003002a1afc012800f0076034c226403ba08e0224828912304a6369c479401f803e008e1de8196803f006400180050d7e007c1898da700b6260a00fc0f520a1006600f8003000a490400c818b03da00ec011819c8077047c0c78087014204fc0cc81b080334904001801900471b345704019a482007c00180050d7e008c01d90590032265c4c3893311be23f413680a301722f445eb81d101ad006682c80a70cf2006447980a30a4622ca053c67911e900ee01d8acd130e23f4565816d0f7612bc27c886514f601441c883b6807702841d4803a814305b43dd84af09f2219472c8a7b00a215cc2ba8c550319008e920801f0006001435f8087010a017401184391dfd01765668f38807707fc8954023974e008c25e896d1cbe235a011d04b2256186c4b689270536234a00fc003038a490200cc8df0cf22322001c0390032000c00f819300ba248200fc003004600641cf801f0a46414426e8386803f25fc72d89568007006400181931242263c291909b000600644c7899f0142009400f863524820984482803b0aa639640f0403b920a064c26e852319de2cb41f3897d095e10a2001cd130142008c00c801f24820094130803b050617ac053822503b6062c19881a503da04fc1008003165a063a001c26d0802219428d8037097617142e38003100e33c422483c0814f41440b687c509ae0ea42cc880d18be146c05384dd106e244403380cb0cea2fe2053c97f19aa1ab405e866717f1028601180191a26033c053849f16122e9c0628af10ac6159c2b28599128624444bf82b101422862053c0252482007c01180190c6a029c06d8193133e263c48284dd0a462cb44be84af1cb2154c67783e70851036e1c58e590aa603165788599018a13740c88942818b06444a040a7a482007c012808b81161132011cd13014e008c00f80250c6a490406280db0752471a06dc635018a12bc27c828b03921c24061836b18fe37ea062cac313f60b7c6368c86814f2c241c58023161249042578025003e18d400c838f03560e7a011c025003e18d400c92410f8a007403580a702ca0d8406d84ff018a03740968333148212b423385b90046054463f40dd82ca1f146868a83029a28aa06dc0252482007c3e2806b014e0d8400e80410c6a12bc06e80c5007637ec63f80d5011a)))) (q (q (ReplayFast.packedGroup 6 0x7ec733819b1f69034e0698297054e000c0fe82591e8e0752069c00304b2034c03a8323011a231c0ea40d383fa0c840c481210416040440486648197000c4ed803519c5031647c82bd125d014e0298002818324bc15f88da817f00b46a540bd91f20b4c46d40b991be239c46e8e8511a902d618c839a805300a41cf40a18142055a027c491009d02c64aa862712bd028e00187c505c60de40b6825d04c60f941da8017029e0ba40768b91015a374204dcfb50c4e1eba045c88d130900a6014844c81071b1409b403780060b5401b814b05d900a60018741005201e68288f8d0512281c4fc84dd132900ee00182d7088100de00182d5029610540ea830b221202340e180170066054404d4029800600dc31d9241095e022c03c80150d9a1ee4041803b0bca02f439281e3005215d40e3822106ee05145598a8280f3022c03c866720a202ec51180a480f300dc920808b014601e4257863b005a127c01c9051017616640528f8d1a7a34c41258bbf06f5029678989408147490401b863b0146029468980a7800612bc27c874105ca00fc8f7843508d205c2052c003014649045a290351a25028e9208037012e344a050c3650a460fb204bc003095e18ec27c82e5007e1f7466881ef07ea025c054874c813b0c1c0a440978da23d4c00b40799a26000c01b808b248212bc31d84f905b21c2406a807902c600bc0618c7101e216cc054851b07ea07246ba81fa812b000c0de82d702b5022e001808b1a31024631d86d1105e325413d825d04c6018c00b84690821023e00187d9083a3c1a045c037047e344a044c1a102f6331c4ae4081800601bc11f84fd0c7607ec0d0851b00323ba402081ef03aa02340eb830080df000c31d82d501aa35d47c2870907ea00cc0ea406b81ca3f42034c00302da0b8c3de836306822d72033c003019a00d4379405f8f7212bc32384f90fba00fc78d8435078615d470e405b80061f1416a805f02d60b0c79e83e5082901260ff89750c6623f201bc025005b1d040014025804a26547148984804b2f94037401d800617543e282d5016e199c0d088010e45004e4d88f811ce1001e19689ca800700b40018007004a247401b80131a8e0e64091801c806f36c4012c007072a0e7c0038395004a00b40018067062600dc024805b0c1e2c24828862b0752023c0748ce7101901260248ed0806f01a40338007072a00dc02d90510b320d2421186f5098501a60038395005a000c8288d1308ae0ea201bc007072a00da033c007072a022202dc00708610126743898a805b000c00384590006111401b400d97ce074a003c00d0026000c024891d1222001c060862f0711001e016800680930034009800704ee00b62f3802480570d3c1d1400d801a000c315400d801a344a00ec1471221003600380250116003200cccc702ae148c4c1400d8006003448e924100260abc4ed80071fa2183c3178368801b4904009800704ee276c7e8860f1dd1001e001800d033e06740ed8007054a06c2003c003001a067c0ed800704ee118a003c003001a067c0ce8007004a00640c580490eca063a00cc01313f90036003800300b60abc009801d123209dc16588df02da00344e587bd10060d8c5ae806b00d2357412f85751e5e02940be400d803a001c02d8013123209dc00680030032009200ec01d001a244430c8388803b003430c805b0026001c13b82cb003a00ac016806b133e12f404080671385020630c85bd0cee046a035c803001d00b602d801304ee003430c8007005a01ac0248ea680d7416450d402d801a0074359800319aa0d12015c05b059609dc00686190026001c015802d17a6019e473899f00922ca44be402d800e003402d8013005609dc5e989532186270a015c01d00b60b2413b800d0c32004c148800700720e0c35980251fa20a742f188af0ace10ec4a18049069a25b43f387fb0056101c033402b8422042437d401d80b60b2c13b8013000e000c35f801d005a239c012802b009241fa016c05b003a09dc0068007041e00940168a1b09ba031a016c43b0056266200ec6bf001a18641fe86bf00b60b24006861900260a44003803900061acc00e806b010215ac2b48fd1099a17f42fb8423045e00b2040c6b3053901ae13b8013087601244b68c2312fd00763598619007241141a58fd1053a0d3400e827f099a019e2fe85f7005b05dc01640198032025a02dc00d13fa01ba00cd11b009222c2006c003138e247400c800c808b0fa40f8801680330064001891d000e00dc00982cb11c60114024923a808b000c00c91e4806f0064828402b85ce05b407b868d1a7610ac18f812e803b15ac1a78b1a8033000c1444007800e000c00c891909e6445a00cc003000e006416588e311be32d450d40198032001c4fe867a8033001c00189b51a0e238a006c27714f9001e0038003248209dc00c4007800e004c001809d0026414400184e71531001e17380070d7e01141b18bf1003a003c8ac8f4b17c634cc7218017088e19743338025018e003442d401d93b6000c1ce89db0006219c28f80031fa214344f440078006001c00cc9191bce2472003c00313b6219c00c80072482000c74a829113b60bbc00180390706031c29680911fa200744e38fcd05820aac09a401d93b6000c50d899b173e17b401b40198006276c1ce40078006276c43389db1fa2) (q (ReplayFast.packedGroup 6 0x310400f85270fa900ce0018033001a1d0401e905903be362a01ec0030e82003400e403380061d0400689df00660dc442a833c8067000c00ec035087d0036001874100520074019800d007a3e7c79d80d300823f44048c47101610106001863d206a025c5a280a6807b00a4019801d017e028a00ec0030e82000c0198029003a34dc06680dc803b000c019800d00520abc31e826500821f140488077013a00f406c87250e4e1b4400e846b02ca13fc686409d805a03f404e808e8123000c3e282650c7a00d479c85ef1e8212b466f90cf0da2054c5c84041801a00b40148033008202440548be10182034429681fb1882199c04140ab857e249a054c00d008200a4157803309f602a4016809113b607ec04d8fd08153000c132863d01062d140568167065e03c48d785aa8123064c17580b48083000c006802d006600a415780cd09fa02443628040812300a401980c100ee034429681fa808318f4048804107ea35d2020c00304ca18f45908f41008234946e3841903b21c8414780ab1689024600182650c7a2c847a0802d190604148f781ef1146005c031815d15da02441fa865f07c61c4421a409188661c445e640819782000a03dc30704a101de0f682bf036101be0cb816f10fe063a020c003036e01da019c0030e8200a401982af001a28ec020849d0126012413c803901b6000c157863b09f23e1438480d516f2058c061834301e202a41fa91770c090106001874113b600a401982af001a28ec0248f1f04f2010c167869b12bd00ce0018741001a00a415780811ece037c11d90590082036c001806f012201ec1b081d51e7a00cc1ea83f510e5037e0068f67047e037637e8ea6810300b40068f6713b6020409f869b02dd02060068f6701ba020437e8b5681bb00347b389db047e036e37e8fd0802704fc16981b0801b000c00680130e8200a4069814112c2257c3098a0481a7166415c80ba817f091411e40b783ce0ae40f640a388ea25a2009c00d0052004c05f80939e3e137405d8071859e23ca009c003001a00a400980510e2e184c3a080648027000c0098047005a016a032c8dd05a2257a030c3c512d1014646f82d112c101260f382cf027d010e47788f9070a23ca009c00d0026064c0cb82b30492062a009c003001a276c7e887410025008630985f104a9004e00986131fe900360018029055e00340ce802103620b4c15f813f03da1d040b786130092010c0018741033a064c0c781a504ca1f1405b85d502de01441008b99034e07ac0c0833e80a31f144008e6b0e450126001800d033a00a401081b105a604fc3a0816f0c260994157803900862e8c3ec86670d5a3a040d3903b03d5010e001800d033a00843a0816f0c260e5c7e8402180060034095819d007200840f682710e8205bc2de835104d10086006819d00520abc010818f0326010c06983a50315010e006819d00520abc010818f0c360c5a010c003019e064c0ce8039019a00d40168291027e05bc0108e5910ca034c0c5833106a2154c28d8561012620d40d4811d02720812010c003006a391c18b400d800600a400680211a6e03340214021801a036c0068021008701247534021808601840b6800d0f8a00a41578039165e00b443285530a3601c44e58953120a267c4e1898f09ba0df4028806508a2050c188809300410196001816d066602b41fd8f6280a3000c01482af00a21374432816d0f8a2cbc2a984f9005a175401c8667039e01947c5845d1ac20f9c10c87070cb90146432816d0f8a2cbc6f680b70e5a005c028870480e3219428d802d02da1f145978553005200e462082af0cce073c032845d00e23a6a032c0031e823cf41998415015a3314381828e8087000c00680610f8a00a4157803901ba34dc6a180cd02da010c051872d07723d041a18065095a2e1c1cd40a38006097413180b90856028c5b98b9081bb00a400682af00c2034c06dc02d20b2352a06bc8fb05a62372069c0030baa1f140b68ded017216dc154842b1e82098c1bc40b9858e10f2006c00300521d0400680b920b2032c5cd908c8197237c15f8932803b000c7a0880b1e0e425c123866c801b000c3a0826500c200a41578039003a003405c80cb1396270c2de8613131e318c4be87d90d5a17e40d38bfd03d5032e001874104ca00e482c8fd10c1e2d2c64a86ad01962e6c64989948197324c4cb40b980061d0401a805b96963a9a006c0030e820184132801d001a272c4e185bd0c26263c5aa800300520abc03080d304ca016c3e28647174602e4154805103a606e478384150132165c17a40b980060184006826500520abc5d187411396270c06986130b7a00e409e80b908d2117c08a859b064500360018029055e034c3a08265003a00e406b87c50fb22e8c356800d0006034c3e291751aa2105416380ca8173000c02d880b01720b1c20a40d796962d5a069c00304ca05b42f7813d05523d02068c929057e2352065c05b07e602e600181b901320c02030c00300c2276c3a08053019a2d2c690406180c200b408340618006276c3a08293000601843a080cb13b600a40af82f90a3e036c05c883501a22172030c02d020e000c4ed874114ca000c3a089db0526000c3a080cb00520abc4ed80d301ae0a54030868504b23baa06dc997132a13c446b40d380061d040658029055e276c06980d78342) (ReplayFast.packedGroup 6 0x2bb4001403d9516000a01cc2d5000500ce147800280470c6c001401d85c2000a00cc2d9000500561728002800300b40008005010a00140008015001e003400c80b70045006600080150d7e068400c4001805a007400080dc8043391c0068fd1012648a200ec001001a008445a8021000a000400e8d4a804300040068021201e00347cf8adb00661374791403391e618a44c24021800a000400680932452007600e8002803f0034057401d8c761c241b5802e8023010c47a4001802205bc0d2805d00060004008800d008e02dc1cf401180220034753801d00ad004600080110042007c1fe40218c8e12bc27c803f086a0f2c020801300be012a00fcfd10006011c00680448003007c000800d004202441eb8c03004d008600083d8803f0004024801e80030044006800116da003401e802112ba264c179892e8043276c82881cb12b227b4492400180221004067829113b6012487d8fd10656001c1418039054209ac2b1828708f208cc010800080230014008816f009a00cc0d2820100ba064c02087dd04b60672026c197001a069402680b7180501360cb81a509ce01245cd819c802300340278011009a270c4c780a304250136006804d00af02442264027804e2612026c00d1fa201160698ada8067000c3ed804d085601d4022829511590046001804f00220b9401f8647008213e481a91ef00c6015c0198f9701e6027c323803f09f212bc21a83cb0082016c009805f152e0caa02fc041066e004a02dcfd1001a034c7c6404f800600440238035875200d2024c00305ca3b3a008c00d002201244f38fd101224142024c01113ce00d67e8801d80060b94307856f16950046006801d16da000c00e864705ca00fc8f7800d03e600147e9803d002200a40828cd1041a01ec64c4029805207ea008c003000a013401a8005009a00441818faf05fe2aa41bf8101029e196c14b86590102089a01ec00d12ae260c4948b3b046d00d61048c691c921a140fa402b801a3c0a00ec00d0c8e276c04a81b321f63f44014801d065a0ada00ec1f3003a07ea014cfb50c260b1200ec0050072013400882ff06860dac00b82a7155a0402008c003000a392425580050072013434282950e3a040435685531d3500360018741000a003400e802900060b8c18d86bf151e0d7470d8703046a0a3c1d880ad02c20042014c003001a00747ed800500522b44066806b0056362c275807d13f225ca015c985007a27e2014c003001a007400281f902f2000c171831b06ae0ecc11a83a6803b000c00e800d801a03740018005001a033411f8ad1020d0036001800505c60c6c01a85ef00de000c002831b05c617bc01a80c707b2026c5a5800d03f6043c4358082801b000c002831b006a0b8c2f783d91696026c03f81568017000c132831b151e0d743dd83de800b000c3a08029000a002c0329059001a481c146400d80060034002800b20b200a40328f3b093a078c5cd80508017000c3a08005001a1afc014800b009200ac0388523065100ae01480050016024c06d8029000a002c038800d1f3e0abc78f8c4d0c1e391c3848f8506ea2de2005c02900160014015809101a63f42015c029000a002c05b800d0d7e00ac05389ef0b5e19dc050402b8052001400580b7001a1afc00a805f0111002e00583a91b16002c00682a300b5002e001802b001a078c00589df064a000c006802b0016078c4ef8fd1001a00ac00580050d7e02ec14480a508c2022a015c02b019200ac00689db0546338a015c003001a276c015835f1fa100ae001800d03c600ac01bc16f033a184c192402b801a005400290fc8027261c3098984800b000c3a0800d000a00a401b8d37002607147ed8716802700a4002803701ae003400980bd0742086c0154037805a00140068029009e1bcc033803d00fa13ac030803717be460a030c029000a003402786f3007a019c37e8015039e31342bb404f80060014014804f019a031401e86fd1e1d013e00289db035e00341b18029055e1eec3d54005805a003435f8029000a013c03b80d10a46423403082731761018600680610052013c002908d00ee034400a8491010e06840658c630156234a030c029009e0014846800d0d7e01dc0688523196a2f7c1218bb0809f00b4027405d93b2063a027c003006a10fc0018035001a013c02e8e68803f279c671400580061d04001800520b200345bb820323c90016001800d16ee00d445d8069000900360168029001a007c0308fdb01263f42038c07112ad01860018741013a00a400f80971e76003403082af0881018603082bb05a20dc204bc0030e8200a400f8097001a034c7e880a793de3a8c3108d92812f000c00f800d012e1d04091843e813b000c0068741087d025e0018741001a0cf43eb834a803f000c3a0801e80fb23c415e8926807b1e1c4794037926e0af4480403385520b1c14c80b2803f00cc0068fdb003e1c5a015c8e305a6240200fc003001a007c066843e803f00cc0068fdb07fa00cc0068fdb064a00340198fdb1fa2027401482af05da00f41d484a3014a003414484d708de01f40b68039006e00ac419801e805713743aa401f803e1a7c0158537109626140948096806f02e42d9851b03f631043338036813b00cc006834b067a3f6c626403d801a00cc7ed8fd280670034019803d20b200b40864097861e))) (q (q (ReplayFast.packedGroup 4 0x140018cb500a60014011800106ae3da4046803c802b003c00080650c260142006c2d111c5000e3e28003004600740064011800200147b483a7007202643818032801f000438b400d807e0994039816b168a0eb2001c359040e0112000c001000600340168228801b0c94001c001000600340168fda801b00b40078003189a003424a400f8006003400080710c55000e0068001005a000c0248003001e313400687d0801f00ac001c003002a00b4008800d00da00d2001c02d00420064001802d001e012c016801e801f00040068005002e003c1b68117005e390c0754017805a005a00fc6bf002f006400080168033000401689de800700b43338001000a0bc4001804f003e0064744836d005e390c02a8842803f000c00f40178696313419e4003801a00047a28003002e19dc4af842d1329005e000844280070004008800505e2013c1b6811700063d6c0268016809f00047a28c4d0695012e0ab800d0a463eaa024c0a700f100460168011001a000443e4011801a00040e680050092012c5c280111fa63e0c317817f12ca0e144c5404d86d600ba024c049001a0004016812301910126016804880970db442c829f005e343a024c9db00024792001c2670005011e6a88002808b386c0014043951e000a017c02f0005010685b8002807f) (ReplayFast.packedGroup 3 0x401d90590219001e016800b001e004c058802714e6001a009c00b0002000c82c80952399002e000800320b20014004800b20a2001c0078001211a0afc0ba400b800a000c00480c70046000482c808f0016148c0fd85230972000c000800505de043c82880c10ab2162c0188d1f1b4e006c620400b800a008c001808f00fe055c0008003000a002406390590a5a03048284007801e000446e862711a5000e0168003002a0092001c00f1696391c4ef80050006021c0054003801e391c4ef8265000a008c01b8b4b0c1e000c00987c5192a011c35683430846001c0074013801e00dc01480128007003c72389df0002)) (q (ReplayFast.packedGroup 2 0x1c0009059030e001c0009059001634dc828400b800a008c0084007805a002c003800f000234b482c8013001a000c002800f0c1e0004011801d00860d742488099194601140208e231875004e0018005022209f40118d05064d002e016800a801b4144007800100ca188400689648017001c0078d2d0006) (ReplayFast.packedGroup 1 0x70006079c0008058800700b400380050006000400782ad001241641c94007805a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437894 : (runProg 6 (evenMask 217) (s2437894,get4 s2437894 0) p2437894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h60 h64 h106 h107 h122 h181
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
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
  have u58 := (R u122 Z2946 122)
  have u124 := (R u60 Z3052 60)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2437894 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1039,Z1799,Z2630⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3975,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1993 71),Z2780⟩,⟨⟨Z612,Z4044,Z612,Z612⟩,(R Z1478 u125 125),Z2276,Z2889⟩,⟨⟨Z845,(R Z4114 u106 106),Z845,Z845⟩,Z1586,(R Z2433 u107 107),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3905,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1099 70),Z1837,(R u60 Z2658 60)⟩,⟨⟨Z431,(R Z3993 u106 106),Z431,Z431⟩,Z1354,Z2039,Z2800⟩,⟨⟨(R u70 Z668 70),Z4062,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1511,Z2334,Z2908⟩,⟨⟨Z895,Z4132,Z895,Z895⟩,Z1624,Z2471,Z3246⟩⟩,⟨⟨⟨Z188,Z3925,Z188,Z188⟩,(R u71 Z1152 71),Z1884,Z2685⟩,⟨⟨Z503,Z4011,Z503,Z503⟩,Z1386,(R u57 Z2080 57),Z2823⟩,⟨⟨(R u71 Z714 71),(R Z4079 u106 106),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1533,Z2363,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z937,Z4151,Z937,Z937⟩,(R u1 Z1656 1),(R u57 Z2499 57),Z3305⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3954,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1202,(R u70 Z1944 70),(R Z2750 u125 125)⟩,⟨⟨Z559,Z4027,Z559,Z559⟩,Z1412,(R u60 Z2229 60),Z2849⟩,⟨⟨Z771,Z4096,Z771,Z771⟩,Z1566,Z2393,(R (R (R u60 (R Z3078 u58 58) 60) u64 64) u188 188)⟩,⟨Z984,(R Z1743 u106 106),Z2583,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1048,Z1805,(R Z2643 u113 113)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3980,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1312,(R u71 Z2000 71),Z2784⟩,⟨⟨Z619,Z4049,Z619,Z619⟩,Z1482,Z2306,Z2893⟩,⟨⟨Z860,(R Z4118 u106 106),Z860,Z860⟩,Z1599,(R (R Z2456 u64 64) u176 176),Z3198⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3909,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1105,Z1842,(R u60 Z2662 60)⟩,⟨⟨Z450,Z3997,Z450,Z450⟩,(R (R Z1372 u89 89) u123 123),Z2048,Z2804⟩,⟨⟨(R u70 Z676 70),(R Z4066 u106 106),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1516,Z2339,(R u57 Z2919 57)⟩,⟨⟨Z905,Z4136,Z905,Z905⟩,Z1628,Z2476,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3929,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1158,Z1892,(R Z2694 u124 124)⟩,⟨⟨(R Z522 u107 107),Z4015,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u60 Z1390 60),(R (R Z2140 u58 58) u170 170),Z2835⟩,⟨⟨(R u71 Z723 71),Z4083,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1541,(R Z2376 u106 106),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z947,Z4156,Z947,Z947⟩,(R (R Z1687 u105 105) u113 113),Z2541,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3959 u107 107),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1212,(R u70 Z1950 70),Z2754⟩,⟨⟨Z566,Z4032,Z566,Z566⟩,(R Z1424 u124 124),Z2236,Z2855⟩,⟨⟨Z778,Z4101,Z778,Z778⟩,Z1571,Z2399,(R u57 Z3112 57)⟩,⟨Z995,Z1754,(R Z2590 u113 113),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3746,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1073 6),Z1827,Z2648⟩,⟨⟨Z368,Z3984,Z368,Z368⟩,Z1322,Z2005,Z2788⟩,⟨⟨(R Z628 u69 69),(R Z4053 u107 107),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1491,(R Z2324 u105 105),Z2899⟩,⟨⟨Z875,(R Z4123 u107 107),Z875,Z875⟩,Z1615,Z2462,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3916,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1129 7),Z1849,Z2666⟩,⟨⟨(R Z472 u106 106),Z4001,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1376,Z2059,Z2808⟩,⟨⟨Z686,Z4070,Z686,Z686⟩,Z1520,Z2343,(R u57 Z2923 57)⟩,⟨⟨Z919,Z4141,Z919,Z919⟩,Z1634,Z2482,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3936,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1189,Z1905,(R Z2699 u124 124)⟩,⟨⟨Z533,Z4019,Z533,Z533⟩,(R u60 Z1394 60),(R Z2193 u171 171),Z2839⟩,⟨⟨(R u71 Z730 71),Z4088,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1552,(R Z2381 u106 106),(R u57 Z3012 57)⟩,⟨⟨Z967,Z4161,Z967,Z967⟩,Z1710,(R (R Z2563 u58 58) u178 178),Z3317⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3965,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1229 57),(R u7 Z1965 7),Z2760⟩,⟨⟨Z576,Z4036,Z576,Z576⟩,(R Z1450 u157 157),Z2241,Z2859⟩,⟨⟨Z787,Z4105,Z787,Z787⟩,Z1576,Z2412,(R u57 Z3122 57)⟩,⟨Z1001,Z1769,Z2600,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3868,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1091 70),Z1832,(R u60 Z2652 60)⟩,⟨⟨(R u65 Z399 65),Z3989,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1345 u155 155),Z2033,Z2793⟩,⟨⟨(R u6 Z650 6),Z4057,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1502,(R (R Z2328 u105 105) u125 125),Z2903⟩,⟨⟨Z884,(R Z4127 u107 107),Z884,Z884⟩,Z1620,Z2467,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨Z141,(R Z3920 u107 107),Z141,Z141⟩,(R u71 Z1144 71),Z1879,Z2677⟩,⟨⟨Z484,Z4005,Z484,Z484⟩,(R u60 Z1382 60),(R u57 Z2070 57),Z2815⟩,⟨⟨(R u7 Z697 7),Z4075,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1529,Z2351,(R u57 Z2928 57)⟩,⟨⟨Z929,Z4146,Z929,Z929⟩,Z1638,Z2486,Z3298⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3946,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1194,(R u70 Z1935 70),Z2736⟩,⟨⟨Z554,Z4023,Z554,Z554⟩,Z1404,Z2224,Z2844⟩,⟨⟨Z760,(R Z4092 u107 107),Z760,Z760⟩,Z1562,Z2385,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨Z980,Z1725,Z2579,Z3328⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3969,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1271,(R u7 Z1977 7),Z2767⟩,⟨⟨Z580,Z4040,Z580,Z580⟩,Z1462,Z2267,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u65 Z821 65),Z4109,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1582,Z2424,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z1032,Z1784,(R Z2616 u179 179),Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3641,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1041,Z1800,Z2639⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3976,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1994 71),Z2781⟩,⟨⟨Z613,Z4046,Z613,Z613⟩,(R (R Z1479 u89 89) u125 125),(R Z2297 u173 173),Z2890⟩,⟨⟨Z849,(R Z4115 u106 106),Z849,Z849⟩,Z1587,(R Z2434 u107 107),(R u122 Z3195 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3906,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1100 70),Z1838,Z2659⟩,⟨⟨Z437,(R Z3994 u106 106),Z437,Z437⟩,Z1365,Z2042,Z2801⟩,⟨⟨(R u70 Z670 70),Z4063,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1512,Z2335,Z2909⟩,⟨⟨Z896,Z4133,Z896,Z896⟩,Z1625,Z2472,Z3247⟩⟩,⟨⟨⟨Z189,Z3926,Z189,Z189⟩,(R u71 Z1153 71),Z1886,Z2686⟩,⟨⟨Z506,Z4012,Z506,Z506⟩,Z1387,Z2130,Z2824⟩,⟨⟨(R u71 Z717 71),(R Z4080 u107 107),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1534,Z2365,(R (R u122 (R Z2998 u106 106) 122) u124 124)⟩,⟨⟨Z939,Z4152,Z939,Z939⟩,(R u65 Z1670 65),(R u57 Z2503 57),Z3306⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3956,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1204,(R u70 Z1946 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z560,Z4028,Z560,Z560⟩,Z1413,(R u60 Z2231 60),Z2850⟩,⟨⟨Z772,Z4097,Z772,Z772⟩,Z1567,Z2394,(R u57 Z3106 57)⟩,⟨Z985,(R Z1744 u106 106),(R u122 Z2584 122),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1051 u69 69),(R Z1823 u164 164),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3981,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u122 Z1313 122),(R u71 Z2002 71),Z2785⟩,⟨⟨Z622,Z4050,Z622,Z622⟩,Z1485,Z2311,Z2895⟩,⟨⟨Z863,(R Z4119 u106 106),Z863,Z863⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2458 u64 64) u176 176),(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3910,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1110,Z1846,Z2663⟩,⟨⟨Z453,Z3998,Z453,Z453⟩,(R Z1373 u123 123),Z2049,Z2805⟩,⟨⟨(R u70 Z677 70),(R Z4067 u107 107),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1517,Z2340,(R u57 Z2920 57)⟩,⟨⟨Z907,Z4138,Z907,Z907⟩,Z1629,Z2477,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3930,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1163,Z1895,(R Z2695 u124 124)⟩,⟨⟨(R Z525 u107 107),Z4016,(R Z525 u107 107),(R Z525 u107 107)⟩,(R u60 Z1391 60),(R (R Z2141 u58 58) u170 170),Z2836⟩,⟨⟨(R u71 Z726 71),Z4084,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1547,(R Z2377 u106 106),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z950,Z4157,Z950,Z950⟩,Z1693,Z2553,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3960 u107 107),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1213,(R u70 Z1951 70),Z2755⟩,⟨⟨Z568,Z4033,Z568,Z568⟩,(R Z1425 u124 124),(R u60 Z2237 60),Z2856⟩,⟨⟨Z781,(R Z4102 u106 106),Z781,Z781⟩,Z1572,Z2401,(R u57 Z3116 57)⟩,⟨Z998,Z1760,Z2594,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1077 6),Z1828,(R u60 Z2649 60)⟩,⟨⟨(R u1 Z379 1),Z3985,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1328,Z2011,Z2790⟩,⟨⟨(R Z630 u69 69),Z4054,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1494,(R (R Z2325 u105 105) u125 125),Z2900⟩,⟨⟨Z876,(R Z4124 u107 107),Z876,Z876⟩,Z1616,Z2463,Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3917 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1130 7),Z1850,(R u60 Z2667 60)⟩,⟨⟨(R Z473 u106 106),Z4002,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1378,Z2060,Z2811⟩,⟨⟨(R u7 Z691 7),Z4071,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1522,Z2345,(R u57 Z2924 57)⟩,⟨⟨Z925,Z4142,Z925,Z925⟩,Z1635,Z2483,Z3292⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3938,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1190,(R u6 Z1918 6),Z2700⟩,⟨⟨Z540,Z4020,Z540,Z540⟩,(R u60 Z1395 60),(R Z2194 u171 171),Z2840⟩,⟨⟨(R u71 Z732 71),Z4089,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1553,Z2382,(R u57 Z3013 57)⟩,⟨⟨(R Z976 u148 148),Z4163,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1716,(R (R Z2565 u58 58) u178 178),Z3319⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3966,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1234 57),(R u7 Z1967 7),Z2761⟩,⟨⟨Z577,(R Z4037 u106 106),Z577,Z577⟩,(R Z1451 u157 157),(R u60 Z2242 60),Z2860⟩,⟨⟨Z789,Z4106,Z789,Z789⟩,Z1578,Z2416,(R u57 Z3123 57)⟩,⟨Z1002,Z1773,Z2604,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3898,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1093 70),Z1833,(R u60 Z2655 60)⟩,⟨⟨(R u65 Z405 65),Z3990,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1346 u155 155),Z2034,Z2794⟩,⟨⟨(R u70 Z661 70),Z4058,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1508,Z2329,Z2904⟩,⟨⟨Z886,(R Z4128 u107 107),Z886,Z886⟩,Z1621,Z2468,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨Z162,Z3922,Z162,Z162⟩,(R u71 Z1146 71),Z1880,Z2679⟩,⟨⟨Z495,Z4006,Z495,Z495⟩,Z1383,(R u57 Z2074 57),Z2817⟩,⟨⟨(R u7 Z703 7),Z4076,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1530,Z2357,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z931,Z4147,Z931,Z931⟩,Z1639,Z2487,Z3299⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3948,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1196,(R u70 Z1938 70),Z2742⟩,⟨⟨Z555,Z4024,Z555,Z555⟩,Z1406,Z2225,Z2845⟩,⟨⟨Z766,Z4093,Z766,Z766⟩,Z1563,Z2388,(R (R (R u60 (R Z3074 u58 58) 60) u64 64) u188 188)⟩,⟨Z981,Z1731,Z2580,Z3352⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3970,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1272,(R u7 Z1978 7),Z2768⟩,⟨⟨Z599,Z4041,Z599,Z599⟩,Z1468,(R (R (R Z2270 u106 106) u107 107) u124 124),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u65 Z824 65),Z4111,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1583,(R Z2429 u107 107),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z1034,(R Z1794 u107 107),(R Z2618 u179 179),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1043,Z1802,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3978,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1997 71),Z2782⟩,⟨⟨Z616,Z4047,Z616,Z616⟩,(R (R Z1480 u89 89) u125 125),(R Z2299 u173 173),Z2891⟩,⟨⟨Z854,(R Z4116 u106 106),Z854,Z854⟩,Z1588,Z2435,(R u122 Z3196 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3907,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1102 70),Z1839,Z2660⟩,⟨⟨Z440,(R Z3995 u107 107),Z440,Z440⟩,(R (R Z1370 u89 89) u123 123),Z2043,Z2802⟩,⟨⟨(R u70 Z673 70),Z4064,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1513,Z2336,Z2910⟩,⟨⟨Z897,Z4134,Z897,Z897⟩,Z1626,Z2473,Z3257⟩⟩,⟨⟨⟨Z190,Z3927,Z190,Z190⟩,(R u71 Z1155 71),Z1889,Z2689⟩,⟨⟨Z512,Z4013,Z512,Z512⟩,(R u60 Z1388 60),Z2132,Z2833⟩,⟨⟨(R u71 Z720 71),Z4081,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1535,Z2369,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z942,Z4153,Z942,Z942⟩,(R u65 Z1673 65),(R u57 Z2505 57),Z3310⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3957 u106 106),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1207,(R u70 Z1947 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z562,Z4030,Z562,Z562⟩,Z1415,(R u60 Z2233 60),Z2853⟩,⟨⟨Z775,Z4098,Z775,Z775⟩,Z1569,Z2396,(R u57 Z3110 57)⟩,⟨Z986,(R Z1745 u106 106),(R u122 Z2585 122),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1053 u69 69),(R Z1824 u164 164),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3982,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u122 Z1315 122),(R u71 Z2003 71),Z2786⟩,⟨⟨Z625,Z4051,Z625,Z625⟩,Z1488,Z2317,Z2896⟩,⟨⟨Z872,(R Z4121 u106 106),Z872,Z872⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2460 u64 64) u176 176),(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3912,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1118 7),Z1847,(R u60 Z2664 60)⟩,⟨⟨Z459,Z3999,Z459,Z459⟩,(R (R Z1374 u89 89) u123 123),Z2051,Z2806⟩,⟨⟨(R u70 Z679 70),Z4068,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1518,Z2341,(R u57 Z2921 57)⟩,⟨⟨Z913,Z4139,Z913,Z913⟩,Z1630,Z2480,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3932,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1181,(R Z1900 u69 69),(R Z2697 u124 124)⟩,⟨⟨(R Z526 u107 107),Z4017,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1392,Z2175,Z2837⟩,⟨⟨(R u71 Z727 71),Z4085,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1549,(R Z2378 u106 106),(R u57 Z3010 57)⟩,⟨⟨Z951,Z4158,Z951,Z951⟩,Z1701,Z2557,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3962,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1220 57),Z1952,Z2758⟩,⟨⟨Z574,Z4034,Z574,Z574⟩,(R Z1427 u124 124),(R u60 Z2239 60),Z2857⟩,⟨⟨Z784,(R Z4103 u107 107),Z784,Z784⟩,Z1573,Z2410,(R u57 Z3117 57)⟩,⟨Z999,Z1763,Z2595,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1086 70),Z1830,Z2650⟩,⟨⟨(R u1 Z383 1),Z3986,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1330,Z2019,Z2791⟩,⟨⟨Z633,Z4055,Z633,Z633⟩,Z1499,(R Z2326 u125 125),Z2901⟩,⟨⟨Z878,(R Z4125 u107 107),Z878,Z878⟩,Z1617,Z2464,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3918 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1139 71),Z1851,Z2674⟩,⟨⟨Z474,Z4003,Z474,Z474⟩,(R u60 Z1379 60),Z2061,Z2813⟩,⟨⟨(R u7 Z694 7),Z4072,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1523,Z2346,(R u57 Z2925 57)⟩,⟨⟨Z926,Z4143,Z926,Z926⟩,Z1636,Z2484,Z3293⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3944,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1191,(R u6 Z1920 6),Z2729⟩,⟨⟨(R Z550 u140 140),(R Z4021 u106 106),(R Z550 u140 140),(R Z550 u140 140)⟩,Z1402,(R Z2195 u171 171),Z2841⟩,⟨⟨Z739,Z4090,Z739,Z739⟩,Z1555,Z2383,(R u57 Z3014 57)⟩,⟨⟨Z978,Z4164,Z978,Z978⟩,Z1720,(R (R Z2567 u58 58) u178 178),Z3320⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3967,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1235 57),(R u7 Z1971 7),Z2762⟩,⟨⟨Z578,(R Z4038 u107 107),Z578,Z578⟩,Z1456,(R u60 Z2243 60),Z2866⟩,⟨⟨Z791,Z4107,Z791,Z791⟩,Z1579,Z2418,(R u57 Z3124 57)⟩,⟨Z1003,Z1775,Z2607,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3902,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1095 70),Z1834,(R u60 Z2656 60)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3991,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1347 u155 155),Z2035,Z2796⟩,⟨⟨(R u70 Z664 70),Z4059,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1509,Z2330,Z2906⟩,⟨⟨Z892,(R Z4130 u107 107),Z892,Z892⟩,Z1622,Z2469,(R Z3237 u191 191)⟩⟩,⟨⟨⟨Z164,Z3923,Z164,Z164⟩,(R u71 Z1148 71),Z1881,Z2680⟩,⟨⟨Z496,Z4007,Z496,Z496⟩,(R u60 Z1384 60),(R u57 Z2076 57),Z2820⟩,⟨⟨(R u7 Z704 7),Z4077,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1531,Z2358,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z933,Z4148,Z933,Z933⟩,Z1640,(R u57 Z2490 57),Z3300⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3950,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1198,(R u70 Z1940 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z557,Z4025,Z557,Z557⟩,Z1407,(R u60 Z2226 60),Z2846⟩,⟨⟨Z768,Z4094,Z768,Z768⟩,Z1564,Z2390,(R (R (R u60 (R Z3075 u58 58) 60) u64 64) u188 188)⟩,⟨Z982,(R Z1741 u106 106),(R u122 Z2581 122),Z3353⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3971,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1281,(R u71 Z1988 71),Z2770⟩,⟨⟨Z609,Z4042,Z609,Z609⟩,(R (R Z1476 u89 89) u125 125),(R (R (R Z2272 u106 106) u107 107) u124 124),Z2887⟩,⟨⟨(R u65 Z830 65),Z4112,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1584,(R Z2430 u107 107),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z1035,(R Z1797 u107 107),(R Z2619 u179 179),Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1045,Z1804,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3979,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u122 Z1308 122),(R u71 Z1999 71),Z2783⟩,⟨⟨Z618,Z4048,Z618,Z618⟩,Z1481,Z2304,Z2892⟩,⟨⟨Z858,(R Z4117 u106 106),Z858,Z858⟩,Z1593,Z2440,(R u122 Z3197 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3908,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1103 70),Z1841,(R u60 Z2661 60)⟩,⟨⟨Z448,(R Z3996 u107 107),Z448,Z448⟩,(R (R Z1371 u89 89) u123 123),Z2045,Z2803⟩,⟨⟨(R u70 Z674 70),Z4065,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1514,Z2337,Z2911⟩,⟨⟨Z898,Z4135,Z898,Z898⟩,Z1627,Z2475,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3928,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1156 71),Z1890,Z2692⟩,⟨⟨Z521,Z4014,Z521,Z521⟩,Z1389,(R (R Z2138 u58 58) u170 170),Z2834⟩,⟨⟨(R u71 Z721 71),Z4082,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1538,Z2371,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z945,Z4154,Z945,Z945⟩,(R u65 Z1679 65),(R u57 Z2506 57),(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3958 u106 106),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1210,(R u70 Z1949 70),Z2753⟩,⟨⟨Z563,Z4031,Z563,Z563⟩,Z1418,(R u60 Z2235 60),Z2854⟩,⟨⟨Z777,Z4100,Z777,Z777⟩,Z1570,Z2398,(R u57 Z3111 57)⟩,⟨Z992,Z1746,(R u122 Z2587 122),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3729,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1054 u69 69),(R Z1825 u164 164),Z2647⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3983,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1316 u89 89),(R u71 Z2004 71),Z2787⟩,⟨⟨(R Z627 u69 69),(R Z4052 u106 106),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1490,(R (R Z2323 u105 105) u125 125),Z2897⟩,⟨⟨Z873,(R Z4122 u106 106),Z873,Z873⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2461 u64 64) u176 176),(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3914,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1127 7),Z1848,(R u60 Z2665 60)⟩,⟨⟨(R Z469 u106 106),Z4000,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1375,Z2054,Z2807⟩,⟨⟨Z682,Z4069,Z682,Z682⟩,Z1519,Z2342,(R u57 Z2922 57)⟩,⟨⟨Z916,Z4140,Z916,Z916⟩,Z1633,Z2481,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3935,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1184,(R Z1901 u69 69),(R Z2698 u124 124)⟩,⟨⟨Z527,Z4018,Z527,Z527⟩,(R u60 Z1393 60),(R Z2191 u171 171),Z2838⟩,⟨⟨(R u71 Z729 71),Z4086,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1550,(R Z2380 u106 106),(R u57 Z3011 57)⟩,⟨⟨Z953,Z4160,Z953,Z953⟩,Z1707,(R (R Z2562 u58 58) u178 178),(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3964,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1223 57),Z1958,Z2759⟩,⟨⟨Z575,Z4035,Z575,Z575⟩,Z1428,(R u60 Z2240 60),Z2858⟩,⟨⟨Z786,Z4104,Z786,Z786⟩,Z1575,Z2411,(R u57 Z3118 57)⟩,⟨Z1000,Z1768,Z2597,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1089 70),Z1831,Z2651⟩,⟨⟨(R u65 Z396 65),Z3988,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1344 u155 155),Z2028,Z2792⟩,⟨⟨(R u6 Z648 6),Z4056,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1500,(R (R Z2327 u105 105) u125 125),Z2902⟩,⟨⟨Z882,(R Z4126 u107 107),Z882,Z882⟩,Z1619,Z2465,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3919 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1142 71),Z1852,Z2676⟩,⟨⟨Z477,Z4004,Z477,Z477⟩,Z1381,(R u57 Z2067 57),Z2814⟩,⟨⟨(R u7 Z695 7),Z4073,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1528,Z2348,(R u57 Z2927 57)⟩,⟨⟨Z928,Z4145,Z928,Z928⟩,Z1637,Z2485,Z3294⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3945,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1193,(R u6 Z1923 6),Z2730⟩,⟨⟨(R Z551 u140 140),(R Z4022 u107 107),(R Z551 u140 140),(R Z551 u140 140)⟩,Z1403,Z2223,Z2843⟩,⟨⟨Z758,(R Z4091 u106 106),Z758,Z758⟩,Z1561,Z2384,(R u57 Z3015 57)⟩,⟨⟨Z979,Z4167,Z979,Z979⟩,Z1722,(R u122 Z2578 122),Z3327⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3968,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1269,(R u7 Z1976 7),Z2764⟩,⟨⟨Z579,Z4039,Z579,Z579⟩,Z1457,Z2245,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u1 Z808 1),Z4108,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1581,Z2422,Z3158⟩,⟨Z1004,Z1778,(R Z2615 u179 179),Z3475⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3904,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1097 70),Z1836,Z2657⟩,⟨⟨Z421,Z3992,Z421,Z421⟩,Z1353,Z2038,Z2797⟩,⟨⟨(R u70 Z667 70),Z4061,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1510,Z2332,Z2907⟩,⟨⟨Z894,(R Z4131 u107 107),Z894,Z894⟩,Z1623,Z2470,Z3245⟩⟩,⟨⟨⟨Z187,Z3924,Z187,Z187⟩,(R u71 Z1150 71),Z1883,Z2683⟩,⟨⟨Z501,Z4008,Z501,Z501⟩,(R u60 Z1385 60),(R u57 Z2078 57),Z2821⟩,⟨⟨(R u7 Z706 7),Z4078,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1532,Z2359,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z935,Z4149,Z935,Z935⟩,(R u1 Z1644 1),(R u57 Z2493 57),Z3304⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3952,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1200,(R u70 Z1941 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z558,Z4026,Z558,Z558⟩,Z1409,Z2227,Z2847⟩,⟨⟨Z769,Z4095,Z769,Z769⟩,Z1565,Z2392,(R (R u60 (R Z3076 u58 58) 60) u188 188)⟩,⟨Z983,Z1742,(R u122 Z2582 122),Z3372⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3972,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1283,(R u71 Z1991 71),Z2771⟩,⟨⟨Z610,Z4043,Z610,Z610⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2273 u106 106) u107 107) u124 124),Z2888⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R (R Z4113 u106 106) u107 107),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1585,(R Z2431 u107 107),(R (R Z3183 u58 58) u190 190)⟩,⟨Z1037,(R Z1798 u107 107),Z2627,Z3610⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437894 ok2437894)
