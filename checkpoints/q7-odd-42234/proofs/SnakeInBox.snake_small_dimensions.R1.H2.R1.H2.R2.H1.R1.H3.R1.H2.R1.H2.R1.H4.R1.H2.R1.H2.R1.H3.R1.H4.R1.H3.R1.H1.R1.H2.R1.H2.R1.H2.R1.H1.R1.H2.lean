import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195139) (lf 286739) (lf 286739)) (node (lf 10994736881380318609451) (lf 126455917625396) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 6778593349) (lf 6913040483)) (node (node (lf 3556974613) (lf 3326245) (lf 3556974613) (lf 3556974613)) (node (lf 3557187619) (lf 128658162139236) (lf 3557187619) (lf 3557187619)) (lf 14698504387) (lf 136905372803273)) (node (node (lf 4093878299) (lf 3195211) (lf 4093878299) (lf 4093878299)) (lf 136902151184565) (lf 1761367) (lf 13503521126143666995246)) (node (node (lf 55528357437477) (lf 3457393) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705591) (lf 6510321693) (lf 16712016089))) (node (node (node (lf 1220741) (lf 3293449) (lf 1220741) (lf 1220741)) (node (lf 4094009381) (lf 109963645616186) (lf 4094009381) (lf 4094009381)) (lf 56630687883331) (lf 57731139018789)) (node (node (lf 47832446984211) (lf 3457325) (lf 47832446984211) (lf 47832446984211)) (node (lf 11363464596172608782356) (lf 139654083887216) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 100344827939109294114947140) (lf 13355938164705535475754)) (node (node (lf 14832345237) (lf 3539285) (lf 14832345237) (lf 14832345237)) (lf 94902964506261946789871642) (lf 6510288983) (lf 62129856946257)) (node (node (lf 56628540153895) (lf 3383707) (lf 56628540153895) (lf 56628540153895)) (lf 35738356260913) (lf 53332690001951) (lf 70927023792239))) (node (node (node (lf 368645) (lf 3277077) (lf 368645) (lf 368645)) (node (lf 3288719399) (lf 16644571200) (lf 3288719399) (lf 3288719399)) (lf 57729259987013) (lf 130857454854342)) (node (node (lf 84628054252196339615170568) (lf 3506487) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 105015777091735) (lf 1663175) (lf 62129722712109)) (node (node (lf 53330676293663) (lf 3408225) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026781) (lf 136904298930377) (lf 132507192074417)) (node (node (lf 1384489) (lf 139271) (lf 1384489) (lf 1384489)) (lf 141300197744825) (lf 17114587351) (lf 1153061708313116862))) (node (node (node (lf 1204243) (lf 3375389) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 131955757547606) (lf 62126769446957) (lf 62126769446957)) (lf 8560262138234951729288) (lf 13282160193960348811304)) (node (node (lf 50031738724379) (lf 3522881) (lf 50031738724379) (lf 50031738724379)) (lf 35737953542169) (lf 15101206729) (lf 9298240007368016167116)) (node (node (lf 2617548835) (lf 3539303) (lf 2617548835) (lf 2617548835)) (lf 139101174472861) (lf 122610379350171) (lf 203417570787378)) (node (node (lf 128104984289417) (lf 126454038577176) (lf 128104984289417) (lf 128104984289417)) (lf 5033746499) (lf 106390194929471083827036192) (lf 141304358904033)))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 1204357) (lf 1204357)) (node (lf 129205167022243) (lf 102266795671606) (lf 129205167022243) (lf 129205167022243)) (lf 125907571876035) (lf 7181492323)) (node (node (lf 99516339658901) (lf 3309863) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691405331) (lf 139653278580836) (lf 3691405331) (lf 3691405331)) (lf 1053962173263995074) (lf 9150666052579048063176)) (node (node (lf 4093878293) (lf 3342667) (lf 4093878293) (lf 4093878293)) (lf 136902151184553) (lf 12618104422856315822150) (lf 16175194347)) (node (node (lf 88255274378863047984037892) (lf 3359091) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216672799) (lf 123709890977949) (lf 141303956185273))) (node (node (node (lf 188423) (lf 3260685) (lf 188423) (lf 188423)) (node (lf 11879686315) (lf 125356808634426) (lf 11879686315) (lf 11879686315)) (lf 13490512067) (lf 13134550210374361710628)) (node (node (lf 84023517546408279781031942) (lf 3244337) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 846777897163456660) (lf 15906480331) (lf 13355938164155175485482)) (node (node (lf 2214846487) (lf 3473751) (lf 2214846487) (lf 2214846487)) (lf 11584834533905444192282) (lf 53332287348761) (lf 62129722499121)) (node (node (lf 56628540203047) (lf 3506559) (lf 56628540203047) (lf 56628540203047)) (lf 70922862583841) (lf 69825364451359) (lf 69826438225983))) (node (node (node (lf 630829) (lf 3277079) (lf 630829) (lf 630829)) (node (lf 4228243499) (lf 123158724870216) (lf 4228243499) (lf 4228243499)) (lf 99135754527527676485861384) (lf 130857387475110)) (node (node (lf 101715631349897) (lf 3359035) (lf 101715631349897) (lf 101715631349897)) (lf 104465954168982) (lf 1958087) (lf 62129722662957)) (node (node (lf 87045020344130017658339344) (lf 3514795) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738221977629) (lf 1117015867454570696) (lf 141303419314385)) (node (node (lf 31338833158153) (lf 15301640199) (lf 31338833158153) (lf 31338833158153)) (lf 106115557105825) (lf 53332690051153) (lf 70927023743041))) (node (node (node (lf 3422740499) (lf 3522845) (lf 3422740499) (lf 3422740499)) (node (lf 91882494649641645491191824) (lf 123159932829786) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 50032947060803) (lf 128108608659625)) (node (node (lf 10404368998033204142098) (lf 3178821) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288719541) (lf 132505178579145) (lf 9298240007367613317292)) (node (node (lf 6644097059) (lf 3441003) (lf 6644097059) (lf 6644097059)) (lf 9298010295745849426076) (lf 999920078253801626) (lf 2072805)) (node (node (lf 8560118005452542083208) (lf 98967321215016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 123710025179345) (lf 141304224751809)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 123157516910646) (lf 1417261) (lf 1417261)) (lf 8412634141899923931268) (lf 7181459491)) (node (node (lf 1237015) (lf 3457321) (lf 1237015) (lf 1237015)) (node (lf 31339638579237) (lf 16913317990) (lf 31339638579237) (lf 31339638579237)) (lf 6241755211) (lf 9150666052578913616040)) (node (node (lf 10805813403) (lf 3211601) (lf 10805813403) (lf 10805813403)) (lf 9150418326558640242840) (lf 103367511432038939215052822) (lf 140203773485287)) (node (node (lf 8412526037914533249156) (lf 3506547) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117051) (lf 139103322218653) (lf 17249050813))) (node (node (node (lf 40134926082057) (lf 3211535) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686309) (lf 16644522042) (lf 11879686309) (lf 11879686309)) (lf 15503794375) (lf 1062977070777794724)) (node (node (lf 118209782145171) (lf 3424565) (lf 118209782145171) (lf 118209782145171)) (lf 31339772698647) (lf 14832738501) (lf 130857723322570)) (node (node (lf 4228112411) (lf 3391835) (lf 4228112411) (lf 4228112411)) (lf 104466222637226) (lf 5973286937) (lf 111225898279995991999184944)) (node (node (lf 100616656707747) (lf 3277185) (lf 100616656707747) (lf 100616656707747)) (lf 96718788228421268288241696) (lf 15101321435) (lf 14093889002892771967038))) (node (node (node (lf 1679533) (lf 3473689) (lf 1679533) (lf 1679533)) (node (lf 7449600047) (lf 16644636744) (lf 7449600047) (lf 7449600047)) (lf 128107132035269) (lf 57731273498665)) (node (node (lf 7969822190145161576596) (lf 3178813) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515577) (lf 53331750395977) (lf 132507057873101)) (node (node (lf 123705863938201) (lf 3424613) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187757) (lf 1794139) (lf 9445818464107210014896)) (node (node (lf 89464347790445215167578120) (lf 12482723857) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9445602264933595545760) (lf 53332690018337) (lf 1729453182927241280))) (node (node (node (lf 10403094675) (lf 3277089) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607917) (lf 139652607492186) (lf 132504104607917) (lf 132504104607917)) (lf 1486246156249423938) (lf 136904835915977)) (node (node (lf 120407060603027) (lf 3227975) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719529) (lf 6241853461) (lf 62129856929839)) (node (node (lf 11476967587) (lf 3309933) (lf 11476967587) (lf 11476967587)) (lf 35738356244527) (lf 122060489179290) (lf 8523800663)) (node (node (lf 58827026571307) (lf 126455112319016) (lf 58827026571307) (lf 58827026571307)) (lf 1613893) (lf 123709622460577) (lf 141303956250849)))) (node (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (node (lf 7315234859) (lf 16644489270) (lf 7315234859) (lf 7315234859)) (lf 1630279) (lf 57731139264549)) (node (node (lf 47830836387863) (lf 3195179) (lf 47830836387863) (lf 47830836387863)) (node (lf 29140480991253) (lf 16913350762) (lf 29140480991253) (lf 29140480991253)) (lf 7315529805) (lf 59930565173323)) (node (node (lf 10805813397) (lf 3391829) (lf 10805813397) (lf 10805813397)) (lf 34638710399003) (lf 118761685827734) (lf 1144046262788374758)) (node (node (lf 30239321546787) (lf 3187075) (lf 30239321546787) (lf 30239321546787)) (lf 139650863194298) (lf 53332690034775) (lf 16980484285))) (node (node (node (lf 110512261243017) (lf 3326223) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906218149) (lf 123158187999296) (lf 15906218149) (lf 15906218149)) (lf 127008023044291) (lf 108203214782563847118798886)) (node (node (lf 1253401) (lf 3359031) (lf 1253401) (lf 1253401)) (lf 93696104703966975552176150) (lf 1712331) (lf 130857655943338)) (node (node (lf 6375858207) (lf 3342685) (lf 6375858207) (lf 6375858207)) (lf 104466155389082) (lf 123709622509721) (lf 111225898279994892218925104)) (node (node (lf 100066833784994) (lf 2031621) (lf 100066833784994) (lf 100066833784994)) (lf 106115691421873) (lf 17114603743) (lf 141304358756543))) (node (node (node (lf 139273) (lf 3195163) (lf 139273) (lf 139273)) (node (lf 62125695688745) (lf 123159664394326) (lf 62125695688745) (lf 62125695688745)) (lf 128107132035209) (lf 62129454227529)) (node (node (lf 1269787) (lf 3350935) (lf 1269787) (lf 1269787)) (lf 35737953558569) (lf 12396644407632368042000) (lf 139104127639725)) (node (node (lf 123156108116120) (lf 3359079) (lf 123156108116120) (lf 123156108116120)) (lf 139100906021037) (lf 1558297154291458074) (lf 9445818463007429755056)) (node (node (lf 97318121824421) (lf 2064401) (lf 97318121824421) (lf 97318121824421)) (lf 1597507) (lf 106390194929471084095537232) (lf 141304359002305))) (node (node (node (lf 29138736029715) (lf 3522851) (lf 29138736029715) (lf 29138736029715)) (node (lf 131954281685164) (lf 16644833376) (lf 131954281685164) (lf 131954281685164)) (lf 15772262603) (lf 132506789388489)) (node (node (lf 119857237680274) (lf 3424585) (lf 119857237680274) (lf 119857237680274)) (lf 136901614297257) (lf 186923151458324) (lf 69826438324327)) (node (node (lf 29139809902627) (lf 3342703) (lf 29139809902627) (lf 29139809902627)) (lf 35738356211743) (lf 53332555816989) (lf 7986667575)) (node (node (lf 58827831894059) (lf 100067638165556) (lf 58827831894059) (lf 58827831894059)) (lf 55530505150531) (lf 9445746397716005191840) (lf 9482770506746634698944))))) (node (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 102815948431523) (lf 16644472884) (lf 102815948431523) (lf 102815948431523)) (lf 6778626117) (lf 7181475939)) (node (node (lf 3557007381) (lf 3162407) (lf 3557007381) (lf 3557007381)) (node (lf 3557187603) (lf 131956697071716) (lf 3557187603) (lf 3557187603)) (lf 15772246211) (lf 136905372803241)) (node (node (lf 2214830101) (lf 3244363) (lf 2214830101) (lf 2214830101)) (lf 101716973658265) (lf 52232775721031) (lf 13503584176538450182190)) (node (node (lf 55528894308389) (lf 3482023) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705583) (lf 12839366271999406604316) (lf 16712016057))) (node (node (node (lf 1351813) (lf 3178765) (lf 1351813) (lf 1351813)) (node (lf 7315234853) (lf 117660227125306) (lf 7315234853) (lf 7315234853)) (lf 12027664485213765386246) (lf 59930162274341)) (node (node (lf 47832447049751) (lf 3457327) (lf 47832447049751) (lf 47832447049751)) (node (lf 11363446580124630417428) (lf 2064632) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432139) (lf 109411845445267746617638954)) (node (node (lf 14832607389) (lf 3359063) (lf 14832607389) (lf 14832607389)) (lf 11584834534455804051498) (lf 5973401673) (lf 62129856946225)) (node (node (lf 30239724199971) (lf 3408255) (lf 30239724199971) (lf 30239724199971)) (lf 35738356228129) (lf 69825498701855) (lf 70927023595583))) (node (node (node (lf 630789) (lf 3162391) (lf 630789) (lf 630789)) (node (lf 4228259887) (lf 16913006656) (lf 4228259887) (lf 4228259887)) (lf 99135754527527676485877828) (lf 130857454854310)) (node (node (lf 84628054252200188107194376) (lf 3522871) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101717107859607) (lf 1827019) (lf 59930565189709)) (node (node (lf 53328528777241) (lf 3440993) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504365) (lf 123709622395033) (lf 141303419347177)) (node (node (lf 26940786663461) (lf 12080021511) (lf 26940786663461) (lf 26940786663461)) (lf 106115691323553) (lf 1144037465621479638) (lf 140203706269886))) (node (node (node (lf 1543675923) (lf 3391773) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446953) (lf 16644751446) (lf 62126769446953) (lf 62126769446953)) (lf 8560262142083443769480) (lf 132506789404901)) (node (node (lf 50031738740763) (lf 3547567) (lf 50031738740763) (lf 50031738740763)) (lf 31339638497305) (lf 16174948553) (lf 9298240007368016167084)) (node (node (lf 2885984291) (lf 3342697) (lf 2885984291) (lf 2885984291)) (lf 7084401006900703232156) (lf 121510733373595) (lf 2072825)) (node (node (lf 6789194545579406164104) (lf 16644243480) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644359235) (lf 106390194929469984315408416) (lf 141304358904001)))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 1335429) (lf 1335429)) (node (lf 102266125508770) (lf 105565330604086) (lf 102266125508770) (lf 102266125508770)) (lf 125907840311491) (lf 6913024067)) (node (node (lf 702645114753925252) (lf 3375401) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3959840803) (lf 128658296356966) (lf 3959840803) (lf 3959840803)) (lf 1679437) (lf 9150666052579048063144)) (node (node (lf 6241361941) (lf 3440973) (lf 6241361941) (lf 6241361941)) (lf 136902151184537) (lf 12617996333166656798742) (lf 140203907735783)) (node (node (lf 95119098552483) (lf 3391859) (lf 95119098552483) (lf 95119098552483)) (lf 96111964126363120197550110) (lf 139103053766861) (lf 1153058409375531192))) (node (node (node (lf 319495) (lf 3293453) (lf 319495) (lf 319495)) (node (lf 11611234469) (lf 126456320278586) (lf 11611234469) (lf 11611234469)) (lf 118210990497987) (lf 13134568224772871192612)) (node (node (lf 100615582834835) (lf 3309873) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 14027432133) (lf 131407546245323)) (node (node (lf 4228128799) (lf 3490135) (lf 4228128799) (lf 4228128799)) (lf 105016045559963) (lf 48934106505241) (lf 70926084153425)) (node (node (lf 88858040197222780681601030) (lf 3539327) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35737953509409) (lf 69825364418591) (lf 14093889002893308969054))) (node (node (node (lf 9887797121271134814212) (lf 3375385) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7449468971) (lf 125357748158536) (lf 7449468971) (lf 7449468971)) (lf 128106595147973) (lf 1908841)) (node (node (lf 119309428072601) (lf 3391803) (lf 119309428072601) (lf 119309428072601)) (lf 101167352037526) (lf 1958111) (lf 13429734148749316948012)) (node (node (lf 87046200935750735069642768) (lf 3195235) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 11658630518499585654812) (lf 1008925627905540248) (lf 141303419314353)) (node (node (lf 57728185999397) (lf 2031623) (lf 57728185999397) (lf 57728185999397)) (lf 141300197630113) (lf 70925010329693) (lf 70927023611969))) (node (node (node (lf 3422773267) (lf 3178785) (lf 3422773267) (lf 3422773267)) (node (lf 91882494649641645356941328) (lf 125358956118106) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 58829979623499) (lf 136905372803303)) (node (node (lf 10404369013426501156891) (lf 3342661) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 101717107974313) (lf 132506252353741) (lf 1957999)) (node (node (lf 3422904355) (lf 3457387) (lf 3422904355) (lf 3422904355)) (lf 9298023808193998979228) (lf 122060556427418) (lf 2072757)) (node (node (lf 8560118009301034123400) (lf 109962437656616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 123709890961569) (lf 141304224686305)))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 3288703019) (lf 126456051843126) (lf 3288703019) (lf 3288703019)) (lf 1026930679425286276) (lf 106993846205060452603936802)) (node (node (lf 30238247673875) (lf 3506473) (lf 30238247673875) (lf 30238247673875)) (node (lf 31339638579221) (lf 139653412798566) (lf 31339638579221) (lf 31339638579221)) (lf 7315497035) (lf 1925227)) (node (node (lf 10537361557) (lf 3244369) (lf 10537361557) (lf 10537361557)) (lf 9150449853405299277976) (lf 122609976533143) (lf 16040943847)) (node (node (lf 8412526040113556504708) (lf 3539315) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117047) (lf 1008927827197264028) (lf 141304224653533))) (node (node (node (lf 79790579942186610048679940) (lf 3244303) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12685025453) (lf 16912957498) (lf 12685025453) (lf 12685025453)) (lf 127008023060679) (lf 1892455)) (node (node (lf 100065759912082) (lf 3473717) (lf 100065759912082) (lf 100065759912082)) (lf 34638307581975) (lf 15906480325) (lf 130857723322538)) (node (node (lf 6375596059) (lf 3440987) (lf 6375596059) (lf 6375596059)) (lf 104466222637210) (lf 53332287234073) (lf 111225344864161882050265136)) (node (node (lf 127004935774371) (lf 12080021509) (lf 127004935774371) (lf 127004935774371)) (lf 96718788228421268019740704) (lf 140202833862875) (lf 115457138711701987074490430))) (node (node (node (lf 112161730035844) (lf 3490073) (lf 112161730035844) (lf 112161730035844)) (node (lf 91277957943850287122169894) (lf 16913072200) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 128107668906181) (lf 62129454243913)) (node (node (lf 7969822186296669536392) (lf 3277117) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558581) (lf 62127843418185) (lf 132507057873069)) (node (node (lf 123708011454621) (lf 3457381) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187741) (lf 52233044189259) (lf 8892402629997261095088)) (node (node (lf 89464347826474012186542088) (lf 15033171985) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9445602264933595480224) (lf 70925010329681) (lf 141304359002361))) (node (node (node (lf 10403111059) (lf 3391779) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607913) (lf 125359358771296) (lf 132504104607913) (lf 132504104607913)) (lf 1486246157188956235) (lf 136904835915945)) (node (node (lf 120409073885339) (lf 3342663) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719513) (lf 5973254165) (lf 69826572574823)) (node (node (lf 11476983971) (lf 3342701) (lf 11476983971) (lf 11476983971)) (lf 35738356244511) (lf 1810525) (lf 8523800631)) (node (node (lf 32438613270563) (lf 16644374568) (lf 32438613270563) (lf 32438613270563)) (lf 4899512387) (lf 141302345441441) (lf 141303956250817)))) (node (node (node (node (lf 303109) (lf 3178761) (lf 303109) (lf 303109)) (node (lf 3288703013) (lf 16912924726) (lf 3288703013) (lf 3288703013)) (lf 47833655337027) (lf 59930162520133)) (node (node (lf 47832447000599) (lf 3244331) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538930286613) (lf 139653681234026) (lf 33538930286613) (lf 33538930286613)) (lf 6241755205) (lf 59930565173291)) (node (node (lf 12684894365) (lf 3424597) (lf 12684894365) (lf 12684894365)) (lf 34638576115755) (lf 999917878962077846) (lf 1974385)) (node (node (lf 56627600613411) (lf 3219847) (lf 56627600613411) (lf 56627600613411)) (lf 139650863194294) (lf 69825498701915) (lf 16980353213))) (node (node (node (lf 92369178402948) (lf 3391763) (lf 92369178402948) (lf 92369178402948)) (node (lf 15906349229) (lf 126456722931776) (lf 15906349229) (lf 15906349229)) (lf 15503909063) (lf 108203214755541699262988326)) (node (node (lf 18143619768341) (lf 3408183) (lf 18143619768341) (lf 18143619768341)) (lf 93696104730989123407757334) (lf 1712327) (lf 1941613)) (node (node (lf 1318945) (lf 3318163) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 136903762043081) (lf 132507192107217)) (node (node (lf 126455112851618) (lf 2031749) (lf 126455112851618) (lf 126455112851618)) (lf 106115691421857) (lf 14967070935) (lf 140754603065566))) (node (node (node (lf 270353) (lf 3244315) (lf 270353) (lf 270353)) (node (lf 62126769446959) (lf 125358687682646) (lf 62126769446959) (lf 62126769446959)) (lf 8560262142083443769540) (lf 62129454227497)) (node (node (lf 50029859676187) (lf 3375425) (lf 50029859676187) (lf 50029859676187)) (lf 35737953558553) (lf 12396716465226405969936) (lf 139104396091621)) (node (node (lf 123158188531868) (lf 3408231) (lf 123158188531868) (lf 123158188531868)) (lf 139100906021021) (lf 1558296054712582170) (lf 974947)) (node (node (lf 101716705222823) (lf 102264782405656) (lf 101716705222823) (lf 101716705222823)) (lf 4765294659) (lf 106389051217826615441096736) (lf 141304358969585))) (node (node (node (lf 1677893651) (lf 3178789) (lf 1677893651) (lf 1677893651)) (node (lf 131954281685160) (lf 16913268832) (lf 131954281685160) (lf 131954281685160)) (lf 120410282221763) (lf 132506789388457)) (node (node (lf 1286173) (lf 3457353) (lf 1286173) (lf 1286173)) (lf 136901614297241) (lf 186922882859028) (lf 61030076833839)) (node (node (lf 55528088969251) (lf 3375473) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956087) (lf 6241869901) (lf 17249018089)) (node (node (lf 58827831861283) (lf 102266661453876) (lf 58827831861283) (lf 58827831861283)) (lf 6778560579) (lf 9445746397716005126304) (lf 9482770504547611443392))))) (node (node (node (node (node (lf 548899) (lf 3227907) (lf 548899) (lf 548899)) (node (lf 129204227498147) (lf 16912908340) (lf 129204227498147) (lf 129204227498147)) (lf 97926681079912863791333380) (lf 6778806339)) (node (node (lf 83417800140907063963435012) (lf 3211559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 16644866148) (lf 3959873587) (lf 3959873587)) (lf 15772377291) (lf 132506789159081)) (node (node (lf 4093911069) (lf 3260747) (lf 4093911069) (lf 4093911069)) (lf 136901614280873) (lf 52232775720983) (lf 132507192090855)) (node (node (lf 55528894341157) (lf 3506545) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705567) (lf 123709890977997) (lf 16711884985))) (node (node (node (lf 1613957) (lf 3195149) (lf 1613957) (lf 1613957)) (node (lf 7315365933) (lf 119859250413626) (lf 7315365933) (lf 7315365933)) (lf 12027736542807803314182) (lf 13134568226422340206660)) (node (node (lf 84022336846697872777953286) (lf 3178801) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11363464594523139899412) (lf 17047683198) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13758980293) (lf 13355938164705535279146)) (node (node (lf 8117414157133615939732) (lf 3408215) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455804051482) (lf 5973401625) (lf 62129856913457)) (node (node (lf 56628003266595) (lf 3441023) (lf 56628003266595) (lf 56628003266595)) (lf 70922862583865) (lf 69825364451415) (lf 69826975227999))) (node (node (node (lf 368669) (lf 3211543) (lf 368669) (lf 368669)) (node (lf 7449485359) (lf 139650862661696) (lf 7449485359) (lf 7449485359)) (lf 99135754527523827993837576) (lf 1071984270166769830)) (node (node (lf 101715631349911) (lf 3277113) (lf 101715631349911) (lf 101715631349911)) (lf 105015642742935) (lf 1958091) (lf 59930565189677)) (node (node (lf 53330676293661) (lf 3473761) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504349) (lf 136904298930329) (lf 132507057856721)) (node (node (lf 26940786663433) (lf 12482723847) (lf 26940786663433) (lf 26940786663433)) (lf 141300197744801) (lf 1843297) (lf 2105473))) (node (node (node (lf 1812111379) (lf 3440925) (lf 1812111379) (lf 1812111379)) (node (lf 91880723694654925561987088) (lf 16913186902) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560262142083443753096) (lf 136904835916005)) (node (node (lf 50031738707987) (lf 3359043) (lf 50031738707987) (lf 50031738707987)) (lf 35737953443865) (lf 16175079633) (lf 8855504637150434525356)) (node (node (lf 2886000675) (lf 3359083) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401697964) (lf 122610245001371) (lf 2040037)) (node (node (lf 8560118009301034123428) (lf 16912678936) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644392003) (lf 123710025212113) (lf 141304358772929)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 128654404575394) (lf 117659958689846) (lf 128654404575394) (lf 128654404575394)) (lf 125907840344261) (lf 6913024035)) (node (node (lf 810733704834072708) (lf 3408169) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3959840787) (lf 131956831289446) (lf 3959840787) (lf 3959840787)) (lf 5436448843) (lf 8855486620552901755048)) (node (node (lf 6241624093) (lf 3490125) (lf 6241624093) (lf 6241624093)) (lf 136901614182553) (lf 12618104422856315822102) (lf 16175194343)) (node (node (lf 99517413531813) (lf 3424627) (lf 99517413531813) (lf 99517413531813)) (lf 96114251522628260181950494) (lf 139103053766813) (lf 17249050861))) (node (node (node (lf 581639) (lf 3326221) (lf 581639) (lf 581639)) (node (lf 12684992683) (lf 128655343566906) (lf 12684992683) (lf 12684992683)) (lf 127007083520195) (lf 13134568226422339960868)) (node (node (lf 118207768879251) (lf 3375413) (lf 118207768879251) (lf 118207768879251)) (lf 31339772796951) (lf 14832771277) (lf 131407546245291)) (node (node (lf 6375612447) (lf 3539287) (lf 6375612447) (lf 6375612447)) (lf 103916399583387) (lf 6510288969) (lf 62129454063665)) (node (node (lf 88859811084653856798556166) (lf 3178881) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 96716463925156082222497824) (lf 12913153249393756520478) (lf 14093889002893308969022))) (node (node (node (lf 1417373) (lf 3408153) (lf 1417373) (lf 1417373)) (node (lf 4228243495) (lf 126457259802696) (lf 4228243495) (lf 4228243495)) (lf 128107132035271) (lf 62129454243941)) (node (node (lf 6789122479188201341064) (lf 3440955) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552431766) (lf 1071978771065159878) (lf 13429720636300764741676)) (node (node (lf 87046201075363972919820304) (lf 3375461) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 11658617006051033448476) (lf 1117012018962432152) (lf 132506789224625)) (node (node (lf 89462576903014139050622984) (lf 2064391) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 7121298999747529801888) (lf 53332690051105) (lf 70926084087873))) (node (node (node (lf 10109040946669330530323) (lf 3211553) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 106114751766697) (lf 16644784218) (lf 106114751766697) (lf 106114751766697)) (lf 58829979607107) (lf 132506789404873)) (node (node (lf 10404369013426501148690) (lf 3162439) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 101717107974297) (lf 132506252353737) (lf 62129856929895)) (node (node (lf 87650737709102135901454371) (lf 3506539) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1564735) (lf 999920078253801626) (lf 1876149)) (node (node (lf 8560118009301034107016) (lf 123156577386536) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624729795) (lf 123709890896033) (lf 141304224686273)))) (node (node (node (node (lf 106663500726404) (lf 3514795) (lf 106663500726404) (lf 106663500726404)) (node (lf 3020251173) (lf 128655075131446) (lf 3020251173) (lf 3020251173)) (lf 1026932878448541828) (lf 1876069)) (node (node (lf 47830433718291) (lf 3522857) (lf 47830433718291) (lf 47830433718291)) (node (lf 33538661834789) (lf 131957099724906) (lf 33538661834789) (lf 33538661834789)) (lf 5436448837) (lf 61030211084363)) (node (node (lf 12684861595) (lf 3342673) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 122060287959238) (lf 17114718443)) (node (node (lf 8412526040113757855876) (lf 3252619) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551866551) (lf 1135030266232406172) (lf 141304224653501))) (node (node (node (lf 79791760533807327459983364) (lf 3260687) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15906250925) (lf 139650460008506) (lf 15906250925) (lf 15906250925)) (lf 14430036163) (lf 61029942616135)) (node (node (lf 117657945956498) (lf 3506485) (lf 117657945956498) (lf 117657945956498)) (lf 93696104730989123407855654) (lf 15906611405) (lf 1071986469458493610)) (node (node (lf 4228112407) (lf 3490139) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 123709622509769) (lf 111225898279995991998988336)) (node (node (lf 127005875314855) (lf 12482723845) (lf 127005875314855) (lf 127005875314855)) (lf 96718788228420168508112928) (lf 15101321431) (lf 14093884494345342271550))) (node (node (node (lf 385055) (lf 3522841) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 139651399532616) (lf 1450033) (lf 1450033)) (lf 128106595131529) (lf 62129454243881)) (node (node (lf 7969822190145161576584) (lf 3277119) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772813353) (lf 62128917192781) (lf 139104127639781)) (node (node (lf 123708011454617) (lf 3506533) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472891) (lf 1558297154291458122) (lf 9445818464107209818288)) (node (node (lf 89464347826477860678582280) (lf 15301640209) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9445602264933327044768) (lf 53332689952801) (lf 141304359002353))) (node (node (node (lf 84672462880915) (lf 3424547) (lf 84672462880915) (lf 84672462880915)) (node (lf 105564995944616) (lf 126458870415456) (lf 105564995944616) (lf 105564995944616)) (lf 1486246157188948034) (lf 128108608430249)) (node (node (lf 120409073868947) (lf 3375433) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184567) (lf 6241689621) (lf 62129856897071)) (node (node (lf 93469629776035) (lf 3285391) (lf 93469629776035) (lf 93469629776035)) (lf 69823350956091) (lf 6510321755) (lf 7986798679)) (node (node (lf 58827831877675) (lf 16912810024) (lf 58827831877675) (lf 58827831877675)) (lf 55530236715075) (lf 9445746397716005191888) (lf 141303956119745)))) (node (node (node (node (lf 565253) (lf 3211529) (lf 565253) (lf 565253)) (node (lf 4094042157) (lf 139650191573046) (lf 4094042157) (lf 4094042157)) (lf 56629748359235) (lf 59930162520101)) (node (node (lf 30238650327059) (lf 3260715) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339638464533) (lf 16644964464) (lf 31339638464533) (lf 31339638464533)) (lf 7315497029) (lf 59930564976683)) (node (node (lf 14832378013) (lf 3473749) (lf 14832378013) (lf 14832378013)) (lf 34638576050203) (lf 122060220711062) (lf 62129856946281)) (node (node (lf 30239724216359) (lf 3416479) (lf 30239724216359) (lf 30239724216359)) (lf 139650796044470) (lf 53332690034719) (lf 1153060608667254972))) (node (node (node (lf 109961364447364) (lf 3522835) (lf 109961364447364) (lf 109961364447364)) (node (lf 8707709976289488486564) (lf 128655746220096) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1646665) (lf 108203214782563847118569510)) (node (node (lf 31337759301653) (lf 3424567) (lf 31337759301653) (lf 31337759301653)) (lf 93696104730988573316399126) (lf 1827025) (lf 62129722712165)) (node (node (lf 35736342749209) (lf 3342687) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026805) (lf 119311441666201) (lf 141303419363561)) (node (node (lf 126456052383911) (lf 2064389) (lf 126456052383911) (lf 126456052383911)) (lf 106115691389105) (lf 140202699612375) (lf 140754603065534))) (node (node (node (lf 401425) (lf 3277083) (lf 401425) (lf 401425)) (node (lf 35737416605737) (lf 126458199326806) (lf 35737416605737) (lf 35737416605737)) (lf 7969930299079227113608) (lf 57731139051561)) (node (node (lf 32437539397651) (lf 3408193) (lf 32437539397651) (lf 32437539397651)) (lf 31339772715033) (lf 14027432137) (lf 139104396091597)) (node (node (lf 123158188531864) (lf 3424615) (lf 123158188531864) (lf 123158188531864)) (lf 139101174472885) (lf 1558297154224209946) (lf 974899)) (node (node (lf 128105521160359) (lf 117657945423896) (lf 128105521160359) (lf 128105521160359)) (lf 5033730115) (lf 106390194929471084095537184) (lf 141304358969569))) (node (node (node (lf 3556941843) (lf 3195173) (lf 3556941843) (lf 3556941843)) (node (lf 3691421747) (lf 139653010145376) (lf 3691421747) (lf 3691421747)) (lf 129206375243971) (lf 136904835899593)) (node (node (lf 2214830107) (lf 3490121) (lf 2214830107) (lf 2214830107)) (lf 106115288703145) (lf 186923151294484) (lf 69826438324271)) (node (node (lf 55528894275619) (lf 3408241) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956079) (lf 6241869853) (lf 17249018073)) (node (node (lf 10994520702001000833058) (lf 123157382692916) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5167980613) (lf 9445746397715736690848) (lf 3162371))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3260675) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 129205167038635) (lf 139650057355316) (lf 129205167038635) (lf 129205167038635)) (lf 112713432342723) (lf 6778806307)) (node (node (lf 86321931657363) (lf 3227943) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691405347) (lf 16913301604) (lf 3691405347) (lf 3691405347)) (lf 129207314768067) (lf 136904835670185)) (node (node (lf 6241394717) (lf 3293515) (lf 6241394717) (lf 6241394717)) (lf 106115288604825) (lf 52232641372183) (lf 140203907735787)) (node (node (lf 88253503491431971867082756) (lf 3539313) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216672815) (lf 139103322218715) (lf 141303956185305))) (node (node (node (lf 73735) (lf 3244301) (lf 73735) (lf 73735)) (node (lf 90673421238059478307651620) (lf 123157785346106) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12027736550504384708614) (lf 13134568226422340206628)) (node (node (lf 84023517438318590189256710) (lf 3211569) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363464596172608667668) (lf 17047715966) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738507) (lf 13355929156955920744490)) (node (node (lf 2214846491) (lf 3424599) (lf 2214846491) (lf 2214846491)) (lf 11584825526706189451290) (lf 53332287348809) (lf 62129856716849)) (node (node (lf 56628540137507) (lf 3473791) (lf 56628540137507) (lf 56628540137507)) (lf 35738356162593) (lf 52232909938719) (lf 69826975227967))) (node (node (node (lf 630813) (lf 3227927) (lf 630813) (lf 630813)) (node (lf 3154468903) (lf 117661166649416) (lf 3154468903) (lf 3154468903)) (lf 99135754527527676485877768) (lf 127558852591782)) (node (node (lf 119307817394327) (lf 3309881) (lf 119307817394327) (lf 119307817394327)) (lf 104465954168998) (lf 1827015) (lf 62129722662989)) (node (node (lf 53330676293657) (lf 3490145) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977645) (lf 136903761928345) (lf 132507057660081)) (node (node (lf 26940786647049) (lf 15033171975) (lf 26940786647049) (lf 26940786647049)) (lf 106115557171361) (lf 53332690051161) (lf 70927023743073))) (node (node (node (lf 1812127763) (lf 3490077) (lf 1812127763) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 139652339056726) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1663051) (lf 128108608659657)) (node (node (lf 10404224882845128286226) (lf 3391811) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11511056563710617518104) (lf 123709085556937) (lf 9298226494919463764140)) (node (node (lf 3422871587) (lf 3391851) (lf 3422871587) (lf 3422871587)) (lf 9298023808194401697948) (lf 122060556427466) (lf 2039989)) (node (node (lf 8560081976655523119240) (lf 139648178307096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11880144576919061954627) (lf 141302345490653) (lf 141304224751857)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 128655344099490) (lf 119858981978166) (lf 128655344099490) (lf 128655344099490)) (lf 918844288368394372) (lf 7181459523)) (node (node (lf 810733705035423876) (lf 3424553) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1482805) (lf 16644882534) (lf 1482805) (lf 1482805)) (lf 5167996997) (lf 9150634525732254580904)) (node (node (lf 85837127663781805736280084) (lf 3178833) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9150449853405433594008) (lf 12618104419557713690646) (lf 17114734831)) (node (node (lf 125905692598437) (lf 3473779) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405495) (lf 139103322218701) (lf 17249050845))) (node (node (node (lf 1122313) (lf 3162383) (lf 1122313) (lf 1122313)) (node (lf 15906218155) (lf 131953878499386) (lf 15906218155) (lf 15906218155)) (lf 14430052551) (lf 15638241477)) (node (node (lf 118209782161559) (lf 3391797) (lf 118209782161559) (lf 118209782161559)) (lf 34638441930775) (lf 15906513101) (lf 130307900137643)) (node (node (lf 2080595991) (lf 3359067) (lf 2080595991) (lf 2080595991)) (lf 105015911211163) (lf 6510288921) (lf 111225898279995991999184976)) (node (node (lf 88859811120685952352403462) (lf 3211649) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 96718788228421268288241712) (lf 123710025195735) (lf 14093889002893308837950))) (node (node (node (lf 1679517) (lf 3424537) (lf 1679517) (lf 1679517)) (node (lf 7449468967) (lf 131954818023496) (lf 7449468967) (lf 7449468967)) (lf 128107668906183) (lf 57731273498697)) (node (node (lf 7969714099905612644488) (lf 3522875) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104465886920854) (lf 1712209) (lf 139104396091627)) (node (node (lf 106113677893785) (lf 3391845) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187765) (lf 1117015867454455960) (lf 9445818464107210014928)) (node (node (lf 89464347826477860678582308) (lf 12080021521) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9445602264933595545776) (lf 70925010329689) (lf 1729453183866896448))) (node (node (node (lf 10134659219) (lf 3244321) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833321) (lf 16913219674) (lf 132503030833321) (lf 132503030833321)) (lf 1486237360156401730) (lf 132506789404841)) (node (node (lf 102814874558611) (lf 3211591) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297269) (lf 6241853509) (lf 69826572574827)) (node (node (lf 11208532131) (lf 3539307) (lf 11208532131) (lf 11208532131)) (lf 35738356244535) (lf 120960977551514) (lf 8523800679)) (node (node (lf 1400875) (lf 125355600674856) (lf 1400875) (lf 1400875)) (lf 111063963566275) (lf 141302345474209) (lf 141304224555201)))) (node (node (node (node (lf 73733) (lf 3547567) (lf 73733) (lf 73733)) (node (lf 4094009387) (lf 131953610063926) (lf 4094009387) (lf 4094009387)) (lf 1026932878649892996) (lf 57731139264581)) (node (node (lf 30238650343447) (lf 3162411) (lf 30238650343447) (lf 30238650343447)) (node (lf 33538661834773) (lf 16644915306) (lf 33538661834773) (lf 33538661834773)) (lf 6241787981) (lf 61030211084331)) (node (node (lf 14832345243) (lf 3375445) (lf 14832345243) (lf 14832345243)) (lf 34638710399019) (lf 122060287959190) (lf 17114718439)) (node (node (lf 1368103) (lf 3449251) (lf 1368103) (lf 1368103)) (lf 105565935583414) (lf 1826911) (lf 16980484317))) (node (node (node (lf 79791760605864921497911300) (lf 3293455) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12684992677) (lf 117660629778496) (lf 12684992677) (lf 12684992677)) (lf 15503777987) (lf 108203214782563847118798918)) (node (node (lf 117659959222418) (lf 3522869) (lf 117659959222418) (lf 117659959222418)) (lf 93696104730989123407855638) (lf 8707854109071898132676) (lf 129758144315562)) (node (node (lf 6375596055) (lf 3195229) (lf 6375596055) (lf 6375596055)) (lf 103366643761306) (lf 136904298930391) (lf 111225898279995991730552880)) (node (node (lf 127005875298467) (lf 15301640197) (lf 127005875298467) (lf 127005875298467)) (lf 106115691421881) (lf 140202833862871) (lf 141304358887615))) (node (node (node (lf 1215997190170869766) (lf 3162395) (lf 1215997190170869766) (lf 1215997190170869766)) (node (lf 35737416622121) (lf 119861129461846) (lf 35737416622121) (lf 35737416622121)) (lf 128107668971721) (lf 57731273269289)) (node (node (lf 7969822190145161560200) (lf 3309887) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772813337) (lf 62128917192777) (lf 139104127639757)) (node (node (lf 105563922071704) (lf 3539301) (lf 105563922071704) (lf 105563922071704)) (lf 139100906021045) (lf 12765570287955624935450) (lf 9445818464106941382832)) (node (node (lf 89464347826477860678565896) (lf 2031633) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9445602263833815416992) (lf 53332555735073) (lf 141304359002337))) (node (node (node (lf 1220629) (lf 3457315) (lf 1220629) (lf 1220629)) (node (lf 131953275011240) (lf 131956428636256) (lf 131953275011240) (lf 131953275011240)) (lf 14698520779) (lf 136905372803301)) (node (node (lf 102265051635858) (lf 3408201) (lf 102265051635858) (lf 102265051635858)) (lf 101717107875993) (lf 186923151458372) (lf 69826572574767)) (node (node (lf 1351717) (lf 3309935) (lf 1351717) (lf 1351717)) (lf 35738356211759) (lf 53332555817037) (lf 7986798647)) (node (node (lf 58827026554915) (lf 139649252048936) (lf 58827026554915) (lf 58827026554915)) (lf 5167947843) (lf 8302034753247350751392) (lf 141303419248833)))) (node (node (node (node (lf 1122437) (lf 3227913) (lf 1122437) (lf 1122437)) (node (lf 7315267629) (lf 105565599039546) (lf 7315267629) (lf 7315267629)) (lf 56630687899719) (lf 59930430971973)) (node (node (lf 47830836371475) (lf 3309867) (lf 47830836371475) (lf 47830836371475)) (node (lf 11363464596172608782372) (lf 16913399920) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315628109) (lf 13355938164705535475786)) (node (node (lf 12684861589) (lf 3490133) (lf 12684861589) (lf 12684861589)) (lf 32439015923739) (lf 1777753) (lf 70926084202605)) (node (node (lf 56628003282983) (lf 3359103) (lf 56628003282983) (lf 56628003282983)) (lf 1581121) (lf 69825498701911) (lf 2089087))) (node (node (node (lf 109962438189188) (lf 3178773) (lf 109962438189188) (lf 109962438189188)) (node (lf 3288719403) (lf 131954281152576) (lf 3288719403) (lf 3288719403)) (lf 44535120453701) (lf 108203214782563297027211302)) (node (node (lf 84628054252200188107210772) (lf 3473719) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105015777091751) (lf 1958097) (lf 62129722712141)) (node (node (lf 53328528793625) (lf 3375457) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026797) (lf 136903762043033) (lf 132507192074449)) (node (node (lf 126456052375714) (lf 2064517) (lf 126456052375714) (lf 126456052375714)) (lf 106115691389089) (lf 17114587355) (lf 140754602934462))) (node (node (node (lf 663569) (lf 3326235) (lf 663569) (lf 663569)) (node (lf 62125695672361) (lf 128657222615126) (lf 62125695672361) (lf 62125695672361)) (lf 8560226109437932765320) (lf 62129453998121)) (node (node (lf 50029725442067) (lf 3440961) (lf 50029725442067) (lf 50029725442067)) (lf 35737953542185) (lf 15101206733) (lf 139104396091565)) (node (node (lf 1335331) (lf 3457383) (lf 1335331) (lf 1335331)) (lf 139101174472877) (lf 122610379350219) (lf 811059)) (node (node (lf 128105521160357) (lf 123155503644696) (lf 128105521160357) (lf 128105521160357)) (lf 6644342851) (lf 106390194929471084095471648) (lf 141304358969537))) (node (node (node (lf 29139004497941) (lf 3227941) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959857203) (lf 126459138850916) (lf 3959857203) (lf 3959857203)) (lf 129207314784459) (lf 128108474212521)) (node (node (lf 1946378261) (lf 3162443) (lf 1946378261) (lf 1946378261)) (lf 106115288703129) (lf 1531274456746983444) (lf 69826438291503)) (node (node (lf 29140078370853) (lf 3441009) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956063) (lf 6510321741) (lf 17249018041)) (node (node (lf 10994736874783114616866) (lf 125356405981236) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530505183301) (lf 9445746396616225063072) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x320e1ba87ac99031af463e4c7f988e0ada63ec6030c4d31ee15b8af9056920ce419805696f72dec2ee4c798fb22f324a3c949128d31de5d3893e98eb1cbc4cfc99f18e726844bd4c718dda31be304863698db09f414f4c6b83062c3a634c1830c51319e37587aa98cb1aec3124b1b9636015a631c52f028e1772630c0810545317e0d0863898bb14b462dc4d70bb131660d087610c72203e407898a98af1f241bd8bad18ab0ad4629c9a5117b265c45e4c51934a25764cb895c989f060c14f8b31162131364d4881509ed312e05782f301a9312605780d4988f24ac622c9491181310e492899d131531063ba841f080230fe2848aeb09ed2ea65d484f8974b060c5d249238ef2248a61ecaeb0a19248e04d850c9033245c3bc809b1032248c2864c37986e0a8261dc2630e6130e620084f6986f2e9c4564c358dde1eaa5d7c7cb175d2e8630186bd0dde1f1c5d0862698671bac3dd4c31827e1782617c1b70c9130b60db864691c326ac1d88817902e2382615c6f90c6d30a626b872e984f1f3426b8738984b1be431c4c2385d20f5a1ffc3ff0c49308630186c30806189260fc2850ec12b8e00388851003266c400480390060fec5714c1d828a2b5e56b80569837088410d83b4983309f415b4c178d521a84249846e982b05041bc83b280ff01fc1504c13810213ea608c33d0761303e33a8640981b06d416748239046012a605c5970bf5302604084f8980f10043124c0585061ff23ffcb410c491ff63ff87fc9807107c2844c0181020a825ffc40117fb18945fdc95309ed2fe602b8701106e24ec4bb4bf783ea07ec2ac855501c20394236846b159d2fd63ad818317de2fce598862697e31f241ba87b097df1d74040818305c60a8a47fc99911fd0d9e1f584a508290d961b3804d06c92fb63008603151e1c1454b4beb85460a94168833b07ad2fa60da81ea968f0d845a34be785e20b1a5f2c43314a12f8e0a985910bf12f8626487ba97bf197c32a8a5108662a3a5eec43b17852f6e25a80530b221b9a5ecc4b1081d2f5e258841497ab0b8c01880c293d727ac526865d13e127ae327865113d52f4e2cd8a6c97a315c42b3851d00e6163407b4adf8b1a2b7a5e7c4c509721d5a5e6c3930f7d2f2e2a185fc976310c432048af976222ba5e4c66d0c852f1e0cb81d2978b09cc1e748fb930623ea5e1c70d0c812f060cb8648977f10643244bbd832e0ad25ddc381170d2ee61bd87ac976f065c1654bb58e0e2c0a5d9cb570f552ec64ce888c975f167c5d6c77306f61eba5d5cb1f0a11249e4cb892697532bac2844ba79342248a5d2c26303ad2e8e589894c91ab04ec06a438b80ae0e2c41a897511a92d3620f8636927b210c4cc886a85fb0bf45a64839927a203602b880d10712e865cd87aa973f25644d088f4973b16642ac4919923226744a0481191620c9440888cc912b205c44a488f932e223a5cdcb2f12992e664a68628972f10cc28c4b2b803a006c5954b958dba1d625b4c6dd16d12e4e3798b918c0218da5c7c6010c752e361c782c8971706d43214b89872a0cca5c3c59f0ee21eba5c2c94f11192e0e2e08b818e2e1eea5bfc4330c812df63d58b7b965e24fa5bcc01b0032005c06182a716ef2dbc4264b75832e0b3a570cae1133d2dce20c863696e32dbc46e48d191a20d2a5b7c99d115d2db629a851696d716bc28b494f933a253a5b4c6df00a5214e4a4885296cf16dc3df4b658866146a31fc6f90c7d22e645c89a111b5215e4cc885696c715cc2b5483180ae03a44188859933621625b0c27307a9224617c82c89027204c4484b5f8ec222b44d0898896bb16ec242857096b70d541994b598e161ef25abcb2f11592d560da82ca96a7007400c84fa96a32b2c456480f901e256a5a7c5970a2d2d3613983d696970be416548b7902e22da5a4c30904e607aa5a3c35f00a52d1627d8815902a247a5a1c80f129e18a25a0c4fb12a7254c4c1891c967f13ec59ec2a31677247c59cc94911692cde47b8b35933a2462599c62916632bc44594b2f9342267a596c5bd0a392cae3008628910f26544434b2993721d8c4de4b278646232640c88c8964b006c00c82a29647205447e4b218f6a2c7e493899713492c762198646963720cc478c99511e12c6620c8646962f217444ec97511392c5613e82d503420a8c31d88ad162726844ac4b11880218a2587c6010c4d2c3611f81fc9617082435c4b098c061af43504b07836619cc3234b058e0a1ae24b2c9a112c92c0e3ed87ba9603180c35444a9895208bc0294aff895215ba57ec70f15f71f543dd4af98146028457a4af7917e257e4c1895e95eb069c0d48ab39566001a579c0f50ad52bc6409895295df026c15b4aed83420ad2575cae112452ba63c787ba95cf147c28a8aa895cb200c03e8ae39002001a570c819122d2b36003818515992b7e2c5805295bb0d6c5644adb8d661ae411d84a900a52b663b18a7a95af20c456ac04b104b200c4124ad38dda18e2568c7ff00fa1ff63fe8006959f001c566c04b0ffa26644114acb934222e2564c6d90dae014a563c485158b16fc2b34ac38ee60e043d64ac18866145255fca7b157b1d8c53c4abb8eea18da55cc429156f12041f74ab58f1e1efa559c0571002266c4184ab19062015a557c3eb0d612ab6057851895572a14547864d15392aa6531852114f1) (ReplayFast.packedGroup 6 0xdd41c08a0a93331ebc4c78cd0932f263c50b8c3514292656376869e9327287c5d68a089323180c312498f8ee60e043d747438e7a1d0c358498d8cb62a124c5c0b10591262613b8235130708a43594975809e03da4a5c6b1045e1ba24a4c27f05be060c14f493b890e0fba117c6b1045e1ae249bc14705ca0ed245cc8b9075d24d60c08b0e92631944658492f8a463102495c64d172518fe3b7863e921b26fc00a48d99376005201fc38f16b5008e0118bd6803f007c01f403b803e00ea01ec01f007900d602c803480670164019403780b200da01ac027006900ce0138032806f009c01b404b91b2012a003c8d9000d220646c888090bf236442f40579276015a404c93b1011241e49d8906904324ec410482992ea20a2405c9751015201e4ba8806920b25d44824805932a201243fc99510fd211e4ca8846903f265440f46139336184a485c99b126d24064cd89009133266c44c487d933621f244bc999112d220e4cc8882908726644214877932e21da431c99710c5239e4ce898a87cf26741f34865933a219241ec99d107901b64ce806c91cb267449848cb933a232a43ac9a110e9219e4d0886691c72684497486191c6218241dc8e3107520b6471882c919f238c467485591c62152250c949094120de4a488369147252449a48a1929224aa129c98304a5089e4c1822682db260c0b6476193261d8243cc9910ec121de4c6876090eb26243b04873931e1d82309c94b0c25128648684a090d3242c25043e791ce0f9a433c8e507cd094e4518252844f2284113416d90ee05b2432c87302d9218e43a816c90c321e40b6410f90c2043a41ec863021d20ee434810e906f219c087483590ca043a036c83b00d920b641e806c80af20dc02b4829906a015a025c82d0095209e413804a901720a402540079016001a404c809000d201e4038006900b20140034c7b8eee31ea682c60319692c563bb8b14989f19746274c578ee6315a5d1c60117452ffe3278bfe95f300a457c4af580562bd2680c7731a1933263b98cc897271dbc5c9463f8c1218fa67ac30d1a09336e3268cda98d70c3467a4be38ca231aa5ecc7ef17c5029e01480a684d30174134426780ba099a135c05d04d5052602d8148829b016c0a6414b80b6052a55ec7d71579099602e8264830f006c0c3418980360622054c0290151029601480a4835b00ac0d641ab805606aa0d7c02b035d108e0168422884f00b42134425805a1092202c01d0809136602f84d8806b005c01a4033802e00ca26dc05f09b500de00b8036810b00640424bd784563402012c02517b1104e0128bd68117009420940218042022a046c021011934e63e38abe961b084c586440f804a103a047c021011d06560118194882b009420a4411804a104220bc025082d064e01181928323008c0c84d038042340a1b3c02506cd34de29b85149a6b08a413c4d33828e0b841d84d3182461654028836a9a5f00e406a4d2d890a159a695c43b0c9115362fd85f502aa1532694c99f0f59349e0a783d69a4b132c25e87569a471d4425f87589a43121438986b092d7260c4b54d1f8072035a58cc19716311abe357856e9163265c4584967933a259a68ec11107a1346e27585fa9a3301e405f4d178da21b4c0294d15840e0cc2689c43b099920be41780569a2308bc1064c6f883e31ba687c251049e0ad2686c3891a17168c3d7482b809624ec4154d098b4a14222f8c5f10eb126064c089831289144613e877901360b5c15c8c470a21341e0a983d290032004003482584ca012c41288a69a0b1a1c2a3878a9a0701c4089808c9a0305c40c94cff8072033267ec173066133ee3758cf98832190267bc99f0e6133d601c854701a933ce5a882b899e300e42324cef8eee069c306863899db1a1c29d878a99d71be43d54ce984120cc2673c5bd0f8531ce20c8c7299cb04440ac4c73899e11724acc72f18e62562671c6870f1533863fb84ed0ead337e267846299bb0ce4198811515b51b8e02b882f10351b8637080510dc523b64cc88ec99b718043b786f30c7133660da82c699af196c61d4cd5850a0e041924cd395861eb4668c3751415333e66787730ef2299a667ca0d0ee22872666ca930ee22972665c04f009a1b92664c389198f16ac3d74c7598ea2b0a662c9ed14ee29f4513826306ea0eba661c4bb09921d4a660c58f0b22014a1b1c04f00a20d8a65fc52109ed2ffe3008bfe997b0b641428cbb86de0ad25fec52d17f9262e4c58760944328845138cb98a5a30e265bc27f04fa282265ac40119671d843128af1131d32c60c18cad18d532be30086031515310e3bc8c1f983e310c4914b85970a074a407c41f0c9e1d844078636905f26644174cad96620a7a5d1c63717461892655c76118861422654c057014a20d44ba8848994f09fc14f4ca589ee254c3144ca38122143a649c7751925328657b82b4966f19342008443166e13da3e9c7d30f75327e13e8aee993b098c39c4c9b8c9a189248dc9971235311638887ba92a3265c4a8484f932e213a47ecc4511f931a6300865118d123e64cb88f89187238c4614c99802210e4059851c992f01cc1994c958faa1c2c3dd4c938a1218dc648c95f1251316e2938c5a991f31443d54c8d8366190a645c6ef18ea30d2644c9a70e6e321e4c18980990b107c59cc4d70885247e48f8b390541)) (q (ReplayFast.packedGroup 6 0x27ca6adc0af01a1355e2978c089a9f18a4558849d15a93536365804b12e5322e35e84d71915350605785169a7705242f14c53833e066c5594b7d8aee2c6e26885d895071b6c3a74a7393e6272454e4a6b84c60eba534c0af059107560eb81d502c206ba474c8ed11d1296e0d0899c82db05b4524c7690eca2a8a21fc521134a26a448d8927087e21da514c91909ed289654e86ef152d2886466893317ee0c8a503c6f316fa31724ffc5210a4629224fecb1f0f5527a62ba84f893ab205c4d549d1931e0e0416a81a118a631024e7c41f1925272613182df075d27161c082b6936f182437c89b591ce26ce4d187aa928b1994320493d8d822b522e1c2590e6d05b62e1831502d924161c2838315ad23ae04882c88d3303945674441805a0e0c58d842482db24f41b689b302da07de5198763146105b60b681f714da29e42cc8a6283ef350c56c85991a8105b60b681f7150910fe4a38509138a17620fbcaa914c629e45018a6d120a27ca0b6cd4f136a2a1c4db89ef139229cc4ff8a5b14d61f4c2ba827f02da2cd447288e709f213dc2aa83e500fa123c0fb8509174e24fc21f89d114fd10fe4e489b7192a1c445418a8118ba1844202800711d507de2ba84f7091e13e403e83e5139226dc4e789c5128a321c4e883e50dd626dc53f8c950e222a0c54086110d32351c220872e82db09fc2ba89d5139226dc49289410a1214342ec85dd0252273c43a887910e6245c45184f909ee1554040807d07b610fc24a840511d2210c47f882f0ffa0294238819d02f207dc0b649cf8aea17644e489b707c6271448b88e30ab21554072848d139e274630686091a75273e1f189b714fe32543888a83150231743088d46938b0f8c27c84f700fa10fc24a8d56936b350c6a08ad91aba24146a849b394ae26d44d98aa9154a1ebc4d289a31352246c493894714f229b45428a630a1214344728b530aea13e42aa84f70bb21774081806307c2123c200805f005a356c6ac89e9138709fc47349b594ae289c51a89b5138a28a44fd8a25144615d429087af1ac2269459a88e5124e288465f84f90ab210f41fd808300fa35924d9ca571a8635044d989b7139229cc4ff8a890aea148413f87af134a268c4d4891b124e21dc472894709ee13e428483e30aaa1764247843f00fa355a4d9cd4d13a2281c4f489fd1366270c4e787af0aea26944d189a91236249c472894709ee13e4284850d0aaa1774200840307f6040c0318d5a93a327443d78a7d120a27da4e8c27f134a246c493887716a6142456c85751a8924f653487bf14ae24f45138a35136a27144e88a2913f6289451185750ee214846b08b3511ca288427b84f90ab210f41fd808300fa35944508ba7135224fc3d787ab0bba04ac1288cb101cd3596284850d1ab204bc47380e70502358e402885a9ac3289c2908771144a15d44e889c5124a25044d185090a1a17642ee87af0f5604a4128880d105223cc48a885d1ac61564499891b144213dc6b0843d08061bcc26d4d638252019c07e80e69ac328945138575144213dc21e83fb084924f649e8d430ee2357e3b18aa6927b24f46aec7631409356e4a78d5911ce0a2c4028d471206209c32884710d8a24d26acc6010c0e351a49ec93d0ec62a1a6abc40511d223b43fe860d084935561c18ca89aa7211c419493d9a8224f46a8c76313e924f649e8d4f9a8635362908ad89a97263c686c8e7134524f652b8d4315b2241613f8575120a24944a085090a1a17642ee8b290252343416a82df05c624f42ac89331236351443b493d825203840728149127a0292686c05f005a060c6a586050c0e351448b892111c622dc2ac8555194e0384072848d1a19351630386050c0200b427b84f9080201f46a24d4b80be060c13f887710f21d844998815116e15642aa84f91292329c070848d01020d0c0a48d49901621c2482c57504fe2cd45b788e511ce2d4c27b84f9129215642aa86010c0a181c30184010806020c040807d01c6351c2848ba7127e17740a48471120a21c26a3c02d1a8b109400388f29a871d8c5324d418ec629ba69fc27f166a2dbc47382a3194e1814303808300fa0d0c3fe88231a7b15fc20184f694d31efc5344d3b88e23376402890294d32aa452b8aa5137229e44f989cb150a29b45188aa314c6280c2ba877104fe2d5c53489a5134626a448d887711ca251c66e84f894d328c43b88b57148209fc2ba818313ae272c4dd89b916b629a416882f313c602041518b3b09f134361a18ace99bb181430385590bba019407f80810ffa038c435814894d31dc45ab827f0aea060c3d78385070629a41718cd11286250448d887711ca13e430286070ab201945594cd18aea17744148871029203f4081855909f2246c4994a698f5e33444a18941116223945348ca699a31ebc1c1838504fe177409d8ab107a2240419d8b47194e122c45688e310ea1554302860308e12d5e1ba894916ae1eba658c859156129c6480847094d30c642ac4949867a252252bca7114ae29a42d28a5894af166c2cf8a5694e329f4533859914e1310614282b4932726644c94c25897a131c2314bd78412337209fc9b914f2272c4eb8a9d13c617742ec8143027e2e4e26a8ad696b72864518898f1549285e1048d170d65285668b86b09417130c35c822f041526863368640933b18243b78c249337) (q (ReplayFast.packedGroup 6 0x294c3388a90969f22ec4d182b70f5e02445a74db78a4236dc5c34d458a7e35126b4c9bd13b227341b683811ad2286c53282c90b3e14840488d3f124a14326b4c36d070229a450d401582da00546b44dc1867a36526deca4506de28726ddc91f09f123ae43a894d0c4d00563b1801513e513460578b96802b1344168876305aa0b7c1718a191482278c00a88eb0a3e2aa46a2c0af0b76145a475ca1913c636ac0c188eb0f5e26946a28a63015e36f437582cb1b7636fe21d85bb0a3935163d789a5124e246c6d589b9143209fc18a850d10ee142404886030c022a5c5478d450ae60b2c0db8713141634b26dec95d123625446d580af1ada36f400f8a510802197461c862d0ae61aec27d879d00ee0eec0664dbd8a7a2e5c28c8a8f083219445c84b978a7a2e5a475cdab0b2e167c53180af0a3a145c20c84c90a3e14f452888eb134a1eb4165843b1b772a3c0dd86f902e62a5c6d3c4850d7123ae32e8401123623e461c85c9088500566d589e31376286413f831506da30f46b788eb0f561bac16482c7012202bc0558a630a1a249447386030c022a5c54781b7002a121c50586b10f2e159a6b7ca69155123ae4d289271432278c61e8d6d14c623ac2864d4f901a20cc4798847014a01f4212840109f530f62cf8a6914c513463b18da713e613441b6838507020e0c50c8c3d155214bc6b74c3d9b5a36e46dd87ab0ed236ac4eb89cb137209fc417805710662ac44448977108e30f445988ad116a204c5d38815128e353c28488750c0e18146a288051afe01f43804d4f93ae272c02b8977111228644dc827f14c6353c6de870189f621d430186070c02185c0d7870104be073a6dec82f121e206c5588d7f1b5e370461c85d9008e00d426d898d0e4e075a61eca191b56275c4dc827f1b1e36641518dbd1b7e208c03e808114c6100c0528c3d197d36ee50c8dab13ae272c4dd89b904fe165c2cf805714c622246df88b3115a2bc440988c91ada278c6e0821106862b7c2b5856701b20c9c10981f503e6086454b8be308fe06bc5a381cf0f3a196c6dd4dc1956235fc6b54dbf84fe0a8c6a7c0811add13466d58dad04fe1544268851f15521484296852f14a2278c6df87af0f5a165c2d185170a2a02bc20c843314322a3c6d486510c020d141a18b1513ae272c4dc85151b8210cc45d8a8f129e19446a74dbf8a3e26944d188bd11ce180454784330a32024405782b7143113466d68db90f5e1eb45c385970b4636fc6d584d1116a205461c8a51115a2b2c13f84f91b83298c4eb89cb00fa02044f18d530a7a350450c44d194c636ac4eb89cb137209fc6c78d99054601f404089e31b82223445d88f71aa6286405785170a3a14f420c8a510802197422184d115aa2ac46e1c245049e073a6e0cdab13ae272c4dc8d3e9b7f275c4e589b904fe15cc2c0857f0ad603646de88ad11920c94194834304962b5a6dec57313ae272c4dc8d99194e35fc19d8ab10f3a1bf437b8a971b771b3c54e4db99b56275c4e589b91b6f34fc4d14db58f3a15ac19d80d9064936be4178ab1104635fc20184fe9b4f1d8c6d38a4087ef0fdc27b4da78ec627cc6d3859f0b46165c2a88da304fe0dd419e87ad1b2a36bc35d8dab1262278c5318da914322a3c6d9c0af1b6310ec28e4daf84fe0dd419e85510ec627cc6d187ad0dd6369c2cb8daf194e22b45b788c911ba0c941d780d904aa098c54e8755097215c26d7c76313e636b60c18dab8ed22a126d4c27f1396275c6d488ad1596232415b8d5300ce0c926d4c27f1b1e0a8403e89cb13ae354c6d488ba9aa70adc6878d53014d36a6465832510620c8a6d3c5511b461ebc6d2c3751481368e5208b25934a22c46cc8d8f04fe2c944d588171346232c1ba833d1b260ebc1928323194e0a8412b816300fa03a44e5885b10ba201444e860f03fd368603e84fa94c310043164a5f94c21bbc52f4b1781d22c5c0ff4d9f880213fa6cec1971339366e09782b69b330d0c0bf8ca69b2f1cc439782591725183e30788769b2b02046998b710541364e19e8d9182820ec26c7c27f068a363604182a0996326ac40b89a311962694458827f06ea0cf4192832305420ebc03280e9047e32c26c5c0310891362636384d50e5d353e0c1860117c61bfc6a74d87830618b2418c24b106105b60b68ad9940a1d8c501416d82da2b6453c4d858e0a190256cc16d15b1360e46789aa82db05b46c0caa71ad31d8c5524d3f830634fa246c57504fe14bc59e8d5702f205fc48b8b3511c621d44a085590aaa176407080e507ca1234567416d82da35a46b04d7f8b0215fc56a4d699ad229bc551859b1afe1ebc4c7836d06ea0c6450d8a4313ca0bd45344d7f8b3615d44de89cd04fe35f64d289a31352246c43b88e5128e355c2aa855901c203940718d671ae31d945434d699ad235c42cd8d749af71bcc5614d7990aa25826bbc8fb10a135c66b88d758ec629b26b9c2a3167613fa6b8c7af06ea0db418a876316b6290418c8d6f93c635b605782f305910c662ba827f05c602046ab89171242238c45b855906320a826b5c2e3167b020459e8d569ad309fc4d289a31352246c47289470ed21d8c54289b9139629b42ba859b10ee355c2ac855501c203940718d6787ca2d5c30186071002001c43689090292177c2468470963715fc58d4d658cba2c426b0c9f50ec6) (ReplayFast.packedGroup 6 0x171e4e589b90afe160417185c70b921ea46fd8da51afe1fb41a18d99153a22cc45688b504be321c464885316f21cd231ec89903fd071e2a881c513ae167c2d18aa31372272c50c838105aa2b0c6d4833d068629046bf87ed15621bdc54e41c58b9a167c2cb857304fe278c53180af0ad6145c06c8d030a7a007c6ff81c514820cf419288c911b60b7c1d841c5815e0bcc06683c514d1016600a831500b22d6c4f981c505c62a8c50c8381158635cc52087ed153a1bdc5e8863c838b275c2cf85a30b2e154413f8aa31372272c50c8a6307020b545618da9067a0d141a18a410fda2a7437986f7151e20bc5c9886b029204fc28f852d17ca145209fc5e31286246c45e8ddd1aa5016600a8d3b038a27cc17187af06ea0e0c13f852f0102016455189cb14821fb46fd81c713720b8c297808100b202e409f89431236372a0e2c1c513e501fe13f834500fd071617185a304fe14bc0408059038a1eb455189b9139635cc52087ed153a1bdc31e891b116237746cc8d8f1bf935ce13f8dc08c7b26ec46685a30c7a1bac13f86f30dde2a5c6b980fb068a2b246ef83229ae7272c171852f010201645588943119a26e42a8827f1726178c5ef8dce9ad71acc36a8a8497bf226442c827f030605e40ff8dcb0652245c07488750006184a02cc05f00b601642f180c3109e250a0e2c375154629043f68a9d038a2f4648d8d56838b168c1c189cb1066211c040852f05c6167c15581c5068a050c6c78835116a373442980be838b165c2d183831372272c6fd859f14c618f44bf87a9010214bc171827f062a3804426895b038918f613f81c782fe35aa0e2c9cb1372020429782e315aa2e4c7038091018200c452881c517a218f439b8d97038e12746b9463d8c96195454784c50c81071620c8bdf08661cdc54781c50c79381e28e8bdf1b1236aa700c27f166a2dbc6ee8d991bfb0a8c0bc8dd09a7727cc00a8d3b0f5e0dd41b68d6f13ae1eac37587af06ea0e0c1c2836d05562a8c4dd89cb13c6290417987ed153a30d454b882f10d637f448d89271bba3554534850d14c537f613f88cd128617740a480fb068a03f456483271bbf07bc3594d3b8b2e00540e58e010f5a07264eb81c88397147c6fe8aa88393167c2cb827f1bbe22c447c8aa313c6298c05785170a3a14f420c8a511a760d140418d8f054a0b7c0e581c91482111c3f684d7153934ee6ef8aa3116234ec702c9491b5534ee6ef859f14c6278c2cb80af0a2e14f4528851d0832272c4dc8aa31236377447c85a30aa209fc69d8a4112821fb44658a9d0dee2f7c26b8ab1088621641fe80e915aa0d0c1924ddf8b3e165c13f88cd1bbe0d1419289e314c6036405785711c07130428e4ddf93c6250c46f88cd0b46154413f8d3b067a0b7c1d7832504ae272c558885901d2377c59d8ddc9a77167c53185a30b2e02bc28b853d1546272c5208a510fda2a7437b84d7105e34ea6f7ca411bde278a6b7ca411ade278a700c59f13c6298c6ffc36d14d20bcc6d24dfd8a2e02bc4f14d3b90d634ea2e1c6f70b8537ee1c28383156137e614289c4938311c4484804b1382001a6fbc12f00ce03a26fac6010ca218a26f9c17f1b32087c45781d69be3018c2864d198df22a3a34dc69b03fd2de61c18381070a09fc2cf85cd10522ac45bc885d10922b5410c832701d2373468c4def85e630f26f6c179159d37ae033850c9bd305a40d74de7835e073a6f2c07d05492c9e59388ac9bc7020c1524de18a7e35026efc27f1b1e0a8403e80e89bbb01f427c4ddb92be21ca6ecc1ff064d30f61b68c3c9adf0bcc6b74dd1905e37445584015802a2b626ebc28d0ff9375620084449ba719b45bf4dd190460fdc400480392022ac214dc1cd10ea18a41458802839b181c302880082db167c2864015957e09fc0b6801513ea2a9c14d89e505c6073452183751b8107365518db70399372e6bf8d56839b020413f82e31546073415088b510a622b4597852f1b962e1c3d78a650b2e373c5ea80bf14a6024429d85169b9f17346b54dcd80ce02a26e5c2e3062a0db41c08a1b05ea0b2404880bf02760f441ea823306d2048c08a856f098615aa127c8b510a6205445988fb010214bc018840118722f542eb8448839b36dc1a1834501020b8c29789bd13b2273413f82a3116622b445a8813165e20543b28a871b962e1c3d787ad14ca168c3758daf0dfe1bdc122824f15222a7c0e6866b00622dfc5294dcb937a27644e68385070636ba6e3c82f156220cc40288231afe0fda6b4c17304150a6e4fa89bd139a09fc2a88d6905a20b5450d8aa305361d946a28a8714ca060c2cf85211b8e2e1c4d289a31162249c43b88cb054a14343038605064a020c03e8805025e216c0744dc7937a27644e6827f06da0e141c182c9012214344928b6f11ce0a94303860500fa2aca6aac3851aa90a6e4fa8d6915460b5450d82d1137a27644e6827f068a0d0c14d87651a8a2a1c532859f0a42371c5c389a51236249c43b84f909f6142430086051afe10046e4c8ef0849371e290859f06da0e141c182c9012214344928b351b5d35a64fa827f154635a452183751b8a25246b84dc5915a2dbc5978b870f5e29942cb853f0a2e2d3c0578a1a9b6f060c6b84d6993ea2a8c18589bd13b2273413f8765150e35a46db8a650a7e35143c58a1b169e34fc473852d0c02)))) (q (q (ReplayFast.packedGroup 6 0x2a7c1cf89d9139a09fc3d787ab186a0e141c183190dd61bcc4068a9112122de421381c6827f1fcc54f89bd13b2273409f89a51236213c4ae81430b2e167c53281c514a614b430989e50392286c16a89d08c2714b40408bd50b9a355a0e2c7f3153e14ec28a841908662a444958d70828726a44a389a7190e268c46589a5124e22f41cf89bd13b2273413f814313ca0c2c0e28613003e294c29684d70cbe317458d87370bc2160412c825f02762b54558838502521434532853f01aa02bc5928a1a8c27249c13f861315221d94543860111cd184e3b28613150e060c32d8ba10e262a620e2c9e5137a27644e6827f0dd61bdc37786f315322a440e28613003e294c29684d718ba2c6c2f0858102761c7409481270a1a0c941948a65068607bc29f882b0d72035444f8487015a07fc0af890c8c2719c4309864114ca10642908508838b1bcc54886f70dd627944ec89cd06da0e141c0882f143621ac5348b7914ca294c290897682872694458827f05c602046db82a2827f15443f98a9f073e26f44ec89cd04fe07142cb85a30b3e29940a189e5039214fc50d851507020b545618dc50dee1bcc6cc8d8f15622a445c98d7f0e3a10cc09f84278a5a294a0a1c59f14ca168c3f98a9f137a27644e6852f02861eb437586f70dde1bcc558880d152223cc3098a5309ae197c21388f716de232c4e444278062109a309c67116fd050e297808105c6167c53285a30b2e1fcc54f89bd13b2273413f83830f5237ec3098a5309ae197c0a146138eca14ec54385150306106421982a3152222cc4af892a838b1fcc54f839f137a27644e6827f0f5e263c3d58c3506da0e141c18a1b038a1bac3798ab110522a444388b7914a614b44e289e514d229944bb89431236249c43b850d0a1235541f1861296f319c45d84b2585aa0ada572c8ef084525de26b85e112ee0522213cd8b088e0fcc21349c981020b8c13f8d8f1b322f7c151414395ca197c26b852f01020b8c4a1897f0e6e097c6bf85e30286380456a88f71391271632f84d7006214bc1718dfb138a2b9645888f90caa27261fe8d8a938b197c26b894312fe31746bf825f1be61ce236ac53b15811956171807f1b322b5221fc375067a27220f9c3750f5d07262cb859f1bc229920e2c2f50fd2286a02cca7900b226944ae801513e62a8c21f82d105aa0b7c1718a191482278c3f681f30b2e167c5e98c3d038a298c0e581c919a219520f9ca9d03e609fc54789a31a76239a0f9c9cb137227cc4d489471346239413f81f314da15d447388310da907ce31989e30aa2334455489a5123607cc46ac581091b020c27c41f393c6275c4e589b913e626a44a389a31196269449388b104fe298c284850d11ce0f8c048848d1b9221646fb88d5068605fc19382a503e62b9246acd7f16f1123621e84d7003e152446a85e0887f01644eb89cb13722a8c4f989a9128e268c47289a5116209fc6c7843f17a629b42ba848d11ce1b562aa855901ca038c6b38daa887f01644d2801513e62a8c45e827f087e165c2cf8a63172e278c592852d0396294450c89c507021b5415a4b25802a016413f89f3154626942a88da30fda10fc5cb89e30b3e298c2cb8b2513ae272c4dc895d13a228640e28def039236cc32a49d18b4622c46c78d99117a246c13f8381056a06640ce8ab11afe37746e8443f93e615446d187ed153a26944ae827f087e2a3c4e886f314322e5c4f18655155236e232ac2f3153a27cc5478655015e2edc69dc6011b552ede5db8638887f27cc2a88da30fda2a744d288bd04fe2e5c4f1843f0a5a2aa44e28a50887f278c4f98551164a26944588d8f1b32275c4dc89a9128e249c45e827f087e294462e84d71afe17844368149070a04a415b8a190a1a298c668c0af1b7d10fe4f18633134a22c46cc89d7139626e445e89a304fe10f44e28a631a7e269449389a30a1210fc4738d7f17cb0f8c6e44b97934a22c40408dad054527165cb84d1138920c62bc8830977f2a5c3018a8496f317742ec8129029213546a449c58122271450c497789ae316c08385e0906303842ac44918ab212442ae4811832e2efa38ec149105221c2380c4670d611b560d08a8e80b3016453c46139a9e0004309422784fe0a84192832300fa04cc4184059802a01645e989f3044e1ebc18c8a6c844f089c220c57514d9089e3d7837507060e143d5898f04fe2a8c53689cb13ae28644f18a410fda2a7461a86f31bf62a3c48081c70a5a2aa42688a50838f33444a18941123621dc47284f70aaa0f7c247847080b3005402c81c713e6110417187af06ea0e0c1c287ab131e154413f852f0b02020455189b91396275c52087ed153a30d43798a97156220cc02b88591afe221c4bb834302fe097c6cc88b3115a22d440988c9102a1b54193822701d21c740008de68dab1bac0f786b30daa1c0454244418f561bac3d7837507060e141b6898f0aa209fc2c08aa31372272c4eb8a1913c629046b787ed153a30d454b8ab1105221646bf88711bfe0d0c0bf814914c61104152807d01d2355428689251196239c19381cd03de35aa220c7ab0de61ebc1c288ad116a2e9c43a89470a1217841f184d70881071e0e389f28b8f35fc55841c7838e275c17185a30b2e15cc2a8827f154626e44e5856b01b2171c3d68d7314821fb454e86f7156235fc1a188111b31) (q (ReplayFast.packedGroup 6 0x96444c8475068a2e8445988ad15e223245978875053627b461e860701ba376212ccab11bf6096223ac65b12022b543638b93080625344aa88750942180c302847492171fd43b28a870cb626f44ec89cd04fe171459f88b3115a22d45788b2f10ea20544298b93187a1804303860515622a44400890b00fa274c4f28155061617e43c585730ce213e42918a5293a701f42928c09012a274c05f4b3f8cb6060c4de89d9139a09fc1518d3b01022ac46fd89e502aa352412c414d937a27644e685c50a3e151429b854113ca29945298b3f010216ac4d28c3d156220a44388b97116a20544298c0917aa041c0a64b978cbe02041718d8f0caa053426983fd17aa35dc6c549d3820e160a41cc65b13d916b641c85ac931f07444c78763153e274c5214b3f80620204171827f1236213c458887709f60304151807f1b320ff41ef80951bd92b6e2fc89d5897a17fa4e9c2df13a9263e0e8827f002a1d8c3b28a870306263c28f85450a8227944e98a52931f1a6c3b28a870cb6060c4de89d9139a1fd413f898f134a268c4a888b1124e2e4c47386050c0e2b6c5cb801f14a60b4417182d513ca286c0aa80d51392024453285230a192b6e0c189bd13b2273430086050c0e2a445cb867105a21e2a4c7c9bf0fea0c543d7898f0f5630d41b68a1b0dd62a6417a898907aa0f3c0a98369045a2b6a4f6c1831901274e1718081138f100459f469b8ec62a7a0e8c1d113e511165cd8c3483a30744535827f13a505e60bc89d083a307444e38a9d1546007c13f8015088a294432f8cb114c627b43b48a850d22060c34d8a970dde180c5888c4f129a25945978b09062e1eb234dca51080209fc32f8cb114c6275c4e589b90b2e331453685a91a7e353c45988ad15e2232459788751726361c61e87ad0c0e1b24558890511320d14070869b064d353e0c189d7139626e413f82a31a7602045588dfb13c609640aa85391a93133c2fe4d3f8306275c4e589b90dd61bcc37b8a8f0c86065c5588d3b11662bc44098d870e471c8c0e74d3b830609fc6cc8d8f05462b5403e8b93039a33465788872998b161c6964cb18b2e14042d28a6d0b0e36ac2a684cf1a5a2a5c37786030d7a21cc643872e9913060c0e94c4b80be017439b4c3d87062f4e37b87ac96b7055417983d0888b005400f8c3d14c627b45288769150a060c32f89d7139626e42008445134a25444588b9317a62c424f6c2e305aa278c4e48a18888b294432f801f04fe005418a87ab16b61bac37989c9151e278c4f682e30062020429884190546111459188b4987b29443b48a850306197c4eb89cb137209fc2918401187a26944a8891b116221dc5c98d8709f62e8430286070d922b4261eca510802148c4eb89cb137209fc3d787ab070a0e0c37586f315622a3c4f684190a1232ac49281cd166a36825e9c6050c0e2e5a4e4c1550a72312a0e8c1d113922a8a0e8c9c704fe00540e88597153a2a8c5e98a630a6a1da45428515083210cc54786011bb624aa5efc97d0e5d2f4e2cb85a514da161c6d5818317a6150c4f182e301020a8c45688750c0634b454b4bd3830626ec5ec85f90bea055427389e3168e0b8c040879d05462b244568bb7952e180c43a47e7905e206c01a425f8c12239a0e8c9c7153a2a8c21e827f002a0c543f389e302aa150c12f89a5134e254444788b1190e074443b425f8f5e1eac61a8b5b06da1bac54b82f313120f520e8c1d10c2a36aa0e8c9e302aa275c4e589bb137209fc2e28a85131a060c30286010c0e2e4c5cb82d105aa2e8412f8ad51046207444289110ffa00d403e8beb054a095419d81d107a206bc1b684d904b1097e108825f0d92330439c84cf0bfd2e8613f83451bc52e5e13f8d991b1e0a8c568cad110452e4e20186c71b0d1f9e13f82e30fce2e5c3d747e785c609fc3f38b970f552d5e3018a738d7a18923f3c38107060e144eb89cb13720b8c13f86eb0dde1bcc5478dfb10661da444c888701022a144c68183054622cc4568af1102623243f38a7314c610cc3248197039e1c8c6c386270806181c0e6890503fe03741a2832694e72e9c292850d012a0a6a4e3c27f002a271c53589d394e6274c54e4b258af613da539ca6b153a275452049ed8c821da434849d586ea27444ea87ae939336944f68b6f11ba2722535c2df148127b67028a4093a736944e589d71482272419e817991be237446d88b111962cbc6cc8ca7064a05e419149d1867a29aa4e4ca41067a29ca4e3c7ef1545096637b8259138d2716493891b0a1a02ec27c4015802a28143b189c4938f32243d649c5802a280a4bbc6c90e611fa6306819b0c711f9e12f86c90302073c6f4862686330fac2528410802b00545538763063118f640f8826838b07142214319802a2a9209fc4d5093a1cba02cc063014d005600a8059027e0c6453d461391620a82213c1831bca073218cc9ed13a6271c13f83150fd21f9c51c8a7706ea0cf416f8cc511be237446d88b111962cbc6cc8ca7064a0c8c3d781798f5a05e4099824b15621bbc31e41c985c630020e3c05f172507165d388f482870b846b9413f80b2354402c827f002a1d8c4e689d9027e290c1ba833d05be35cc4f281430b36168c2cf8a651b8a072429f8d8f143632c45618b4f1196089a0a1cb571ae104fe4de89cd04fe04fc537859b0aea35f42ba859b0fe6) (ReplayFast.packedGroup 6 0x5142c085dc976f098456b400980122eda50bc009142d2f5e0048bd6942b002450a4cc18012330268bc0091a2d2f6e0048bda96d300245b44b4780122d1a56fc00915bd12a600484a880a700240294ac980122b2256ec00915b93a0e04081471cc2030c6e58e81903a00da73fc6eb0d3d39f62d287aa9cf7045407b422b8456082a73cc11d02b139de2d5837f0f6539d62cf85d8959b100c1fd8acc926b093470b417b8c0239d40bd8dc31ced05ee587893502f539de6298ab1039e087c56a4dc3833e370c31c4c0b8a1a302c05f4e75830205ee0bd8ace821b13ec0c18e7107f60a8c153875f050604343138805044a209a739c2f1071e3362738c17d05020a8a737c2f1059939b60408e629cd71a0c3c54e6987262d6a733c7110f7939963378b8a9cc719742008b41138d39861a38185054d169e04c85a70a19097612e8181039d2dd65ba86389cbf0cf472ec27f126137ce6f9890c938f060c4e3875f16210fd61fa86050c51396e0cb81e89cb316942864e57828e02fa72ac6eb0d65394e048836d059139461ca87bc9c9f0dfc56b4e4d8b4a1eba725c7d50f7d39262cc850c973f107c5cf416d8ee205b2723c567025b132c358412b825604b43d74e458f861cf43df4e4385e602bc5c64e4183760b3a71fc7e31c7b0e4c3de4e3b849a09041d74e398512239a454c887115138de39483b4981704ec6054e358ae617d2719c525124538c61318e2f89ae1cda716c34702fe0a7a715c347053e38a610d83ae9c4f21841a38200905b01f44164d7386de35ca712c63d0065388e44381ac9c43132428a4e1f841a0cda70ec77904fa0b4c1bc80a3056d36361a48d8c98230b4c1b78c109c371bbc3d64e1987f6201270bc801167d367e2988d9e9c2b149460485a51031093e040824e9c271fcc340878a938f060c4e34e1183721922707c06501cd38361068330812f1dcc1c48097056d382e2cd87af0ab20db4704c0d906650d2e1a588d39016234a5e2c7ed1789381e3008caa9c0b0adc700cb51054126ee2a289ba9bff0f742374dfd91860ae26f9c76311b1003647884248017028c2864009801a002c00488d9001a002c0048763121934fe32d8d3e9bdf0e446f6c3550661364e1b98d929bd30e146854c5b8b32316a082c3b3020a0eba6f3c7d70f75041e24a849709ed040e08683b1020e040c27c410d821a042427c4de584b6343c3984de382aa12e42fd4ddf8b661efa6ecc5991b2d37561bd82b49b9f1c146e94dcd87262d626e4c5b915f937160dc86469b83181430387fc849f060c12782a29b7f204c13181ce9b73107c55dc609157530de2928081186e248a6dbc1830cb6098c66288df075d36b63bc8aee9b5314846d2c147181224642ee4da38802060c6524da188060fec5674aeb8a42248c5758d569b2f1f3462d4c038eea300a55dc6ed157531f60c28c7c973f1dd42878c910c75111e5cf84469afb1a042324d7788422aca6b9c2b71adf230c3b04d6b8a4a304a6b3c5250102247e48f84fa9ab713b42314d5589da17fa116c333045a0ce26a9c24702ca07f26a8c65b0c061bbc3128d4f99ae35264a7897c9a7f180c66889ec9a770adc5698379105d33164a888b10c4e32c63af829e98030e541984bb78ad615c409184a700a52ece303828110ed2b360be8acc96ef181c14088e696cf2f8428a4b5b8fca2d9a59fc13915612b4e15b824d057101e603c8283054126fe3048ad29377055406b46558e0a190a213c3750702053413f8015084e1d8c50d8a430caa0cec4dd851f0a8a15044f28a530102072445a881509f610046b849bb8fe20bd43c587650cd61a045438a9114a6060c200860119a237d232ac7630fe20e0450d837514860bd44de89bf13b227341b6827f18020f441e7813b02a609c4029848b010226ec28f854114a62f544268b6f0caa37ea4ddc08105c60bd43c587650d022a1c52981830a622f545bb82a2884f053400a8b3f16b62a8c19d851f06ea0e0c1c0838506da09fc3f589b91376272c4eb8a1914822d1c2c784eb0dba1da45428bb313c6150c29c82f314c615341648597012214344928b6f084e239a5d9c51f0392020445688b5102a21d427d860117da1004547874f0cda29425adcaa306ea0e041b6827f0fd626ec50c8a4116b6278c17180810ed22a140c182a3115a2ecc3f5879d0d9e2eda5d9c5eb07a609c46604b3f86ea0e041b6814d04fe00544dd8aa314821fac59f833b168e163c27586dd0bea17fc2cb83c902aa1d544f186eb1766072259fc7eb143226ec5ad89e305c602043b48b3f150a1e5c660818304e20a8c1e988ad0bda21d45f68754990313ac2ff4b3f8fd61e745b48153167d300650d8a4313ca1fdc5ad4b9784e21d5259fc3d30e8e17fa4e9c163042a07fa213c427156120de0708836931f08cc13b41d185e6356a0a6c1d1029a3542485c4fb0943205443c425984b60eba0bcc2e1180105360e8827f002a263c0a68763139a276454f8a4306ea0cf416f8178829b165c13f839f0ec62a7c0a68765150e060c32d825914ca145420c84a113ca0b8c04082a3116623ec4af892b152210cc52980310a623752250c7f508eb055425d85fc8537112c1f4841084b31fd41cf814d0eca2a1c32d8183137a26fc4ec89cd0b2e09fc2d585a514de242c17189e502aa17e42fe85730b12161426780530422))) (q (ReplayFast.packedGroup 6 0x1b1463e4c078ede301a5e0c773178138b63e68e36884f07042134d498cb235226dbc2df1b6d05363cf814c938f19744e3424f8cba093a566c01b159935de0168d769aa31f246a849c58a4a27126eac28f0299072e29781ca98a700ac6294aef8ee22bba61bc2d7186d1c7602d871c9b9b1dc47844dbf8c063ab204cc771013136e63b98dd4993f1de464f4d5985be397a2d3c5250b4d351e16f8e2c9727196c5c94b1b8a5a2c6a64bc3e11a8d30ae1f28d589417132c5054c078c1230aa5e4c6531b712cfe3018c06957b1be475449ed8ee23932457c7711cb1017e02f8b3e84571c44324417182e208aa3c6c073016503f63ba87791e2e03f43b287630ece2a1c5488a05115e0e4c3c68a42915f1c5c3de87c30ef6131c320478d8eba1d6c1ca8a33067a0afc4fa82df189e294c338871717610afe0da8673157903f63bc8f170eea2a3c55187690ed62a1450182bf14a21e3452080fd06da0e5451888af17922a744f689f30cea2af65c584c90c8d27b619e8a850eba1d6c0c18949131a22cc4568af1119227b43138323152e1aec0f787110d6522be1ca8a3114821dd454781971e2a1c5c218818314d6252432089a11166192c6df8a9c81fb1de478b80fd0eea2a3c551878d14820afc3b58a030ed2140416482c7032e3c545358f1f1e4222bc05c878380e602d215fcaa30ed6280c3b48a850eea2a3c07e87791e2e1d6c15f81830cba2c444ab8895116e1e0c3c6c3930fb21c5c3de47838ed22a143b58a0303062904535894914620e547838f1f032e1f540e7826315390afe55185230ed22a14200876b140626e43ba8a8f13ae272c07e87791e2e1d744f98f1519b23c1c1b683931462290419e871717161924325866f0832131c2608a9d0f761f5c3c7878d14f2159c35884d714da2a5c22185990aea23e451040fd8ef23c5c3ba85010f062a3c55187690ed62a1450180fd14a2148c78c833b057e27cc78a8f1305e2290419e8a31072a0b3c64b80b4857f1da45428a5108021dac50182d10eb6060c6e6865d16220bcc4aa894f14822c8c4be833d14620e5478f87c50faa2af454e84d704c6110c39b84190dd6077207ec76b14061da454289b90eea2a3c4eb82d10eba1d6c21e8f1d0306373405c82f314823c841b68395057e28c45e4833d12922a7445988ad16de26341318af11026232446e83ad0c4e2e4c0eb832501fa1b247754f218ed22a143b58a0303061dd454785011e3e1f143eb87d50f1a29e45548a9d131a098c79088b3115a2bc44098ba713da073c54b81970e220b3c32487c3012210642cb850a9e4326e44eb875d1c5a36347908a970e221f0c791c4c30d613c8613181830d7a27b44ab894f112a25f40eb8c9d006a135431e4f1f950a060c3ae87bd1cce1bac3858a97153a26344f6894d12ae259445b8b09053e25240f7833b066228c26e6c1c10ed6280c3b48a850626278c1c987d917de399c6e688b3152e2a74578898d13d93c763ba8a8f13e63c5433a8f1b9e36191a78cc2d10eba1d6c2008c4f1ace3c4c4f1478385a21de478b87750eca1d8c177877f05f21e143c182fb150e2a4450289f513ca00ec2928bef010222d4731881514a613ec1f884611e320afc78dc4c90c853c6626487bc9e2f286c3b18a18915f1dac5018769150a060c3ea8791153a0ccc4c682631462073c45789489e2b27cc0da8a8e9e270bec17b89f29e232a9c0b68a649e1f21544904f0d86da1eb2785c381188131b61698c6c9d4b110c75288f4983b050460e4f098b3e30d2783c395058d3c1605782ed0595171e37a85c69e07004407b4f018a7a119277fc08105ae0a8277ec37b1d0d37f613e88d39bfa25821a6c8d306992dce5b9845c9df708243594ef9966a13da77bc1b1058d3bd6007808c9de70e443de4ef184fa0ae24bcc60702c2189a381c9790e052b8e57181aa97931c2c5e44eef98a21eca776c0b51d553bae56a881d00693ba6300863882db14840b64ee78d92208a772c77306f6180432881a11d7218e2771c9a5124e1432694c6ef1a52335a770c1ed03d605bc0c94edf8f96166c5d64baf924e26945d74edd9afe207276dc5a518053b663d78ed7826a143276ac5ab15613b4e12d8bb69da3223c0eb4099813216ac2864ecf85e23362766c9a50f553b2e0bb8b0e95df0dec5774ec9890e159a763c20b0d710776324864103ba1a421d5c3ab184d38de71b85e09d8b087c1d74ec3859e07741644d3386da34ca760c0f5066d3afe17882c89d7b244426d4c078cb2301a75dc0f50add352626b84010e5e35243124eb998a21eb275bc8e711762bba75accfd037101be06b80d500de02da759c88903553ac613987509d5f0d845644bf38cba060c5f989489d5b1af434f4eab83760b2a754c76f0f59008600880209d4f082435b4979901a25e2121c24317a53a965d385089d470d4c07981249d430a0c5674c098a4a302274fc8a31351301e35e8c069d3b12d409180529d37044407c4e99886614d474a4e978cda2f7274ac5b50a293a4e47285590f5e04c403280ff04a220a44198ab110ba20140e680e70516239a748c951116232c43144e8f8fda09cc3ac4cbb948628cc65d8a1a9d1b13b43fb85fe9d17007400d862c97830e0456182b50dd62f02744c52101063a1448c84f89c0f09f43bc8e069d0f09f416982b49ceb13542bf8e749d0b) (q (ReplayFast.packedGroup 6 0x3cee35d84cf0e9d3ce61c0828505793cde3c0877b0be93cd611482749e3f100478f4f3387023cc647389a30f692fe659787af0f5609445fc4f2f85ea0b1a796c68109da150470985f506160c2401d8f2b9afa118c1f484129e53100420f8f1f8c9e2e8a78ec52317fd27ee340854108b527e64fd828513f13b4629085990bb13ab62b885671cbf045c07b4e2d809a16525d2c07301ed2ce65268a4f8cb210042968b3890cf193c3268a4e8e47180464d44619c421d943b18767150e2a4450289bd139a276472f8a7b0e461f143ef87db0ef61df45218a9f0c9a2e942308a6f1c5a294c296840109ae219c532851508321304221856711ee15cc77c4e2d8ec6397c39187db1c422a445d28a7b0f8a1dec3be87df14862a7c2308a6f159e1d946358a870ece116c23284c108322a443268a4314f628142b885670ae6045c2ca84b509923c743588a6515321bb435e8c711746256c1fd8b350a4200bc326860113b227344de8d5709f232fc6ee89e501062b3401c89f504c60b7c0eb888b16262e9c31d85090b42314a567c4b90ae2159c08b84ad0b29219e290864d0c02107c20084d708862cdc47b88f50ae616042bf894f166a159c31484fb08ce05f40c2807d10ce2b3a635c3670ae2159c08b84b10b2911863b28763150e19343b38a050aea38b428a8a650a4216644978da914a627942308917123a2cd45d38af1128239242ee85d9012204ec2678c6b08b627d41f88c6888c336a44f28e890a4227644e68cbf1bba0fc4566846108b600bc01c84cf13ea176413182df1da2250a716c5750c9a18044ec89cd08323ab450d8e2d14ca14842cc8e89192614244928927129e2cd44a18cbf1bba17645668721161d38b62ba85171a8202447164ead883215d43268601139a26f413e82d309921f0c1b68ead0b321674532851701220adc45d88bf117a2dbc4af88df1b1a18dc7158f1d0dea071c529852d166d3ab613e836d05a615d44ec89cd137a3ab4532851701220adc460894718ba3c745294ead8aea14842848925125a2cd44618cbf18f70fec63d4ba58fb61f7c3be877f0ef61f143dc85c11749395e6ed8c709b4b14bc6d24e2d93ca14bc703cd571e1e389a5d2c5970eca1d8c5438a9f0c9a290c53d86010ece28145328521038a294c70380910a1a2494494892d124e253c59a881310aa205c4a18e2713ca3ab472b8ba50276056c08d85dd02220ccc27a8a330c4a0cf47164ead85be27d401c8c24974b395c03b8d1f01ae27d40178ba49caf299429084f90aea16fc5374e2781020b8472b4e078ec61d945438a7b153e165c52189d9139a26f43b38a050592274478b415d82b6057408c803901a52746169827d0a4219343008e070ec221cc4738b67084222dc4af892506de0ddc1bc850d1066015c0508af9100a227c774817d0dda389c14f47238ec6397c5488e210e463c243b38763140a1d94543860114f6274478b8ead1dd71c3c3dd4ead84fa0db430085970b8216fc5328a6f0a4215d43b08e07125e230c2108ead14a52d9e2908cab0ec210844618c7a93a30db43b189d9139a26f43b38a0507260e545218a330e1e0cf413f87bb0b2e16fc2618a6f0aea1d8443b88cf14420c8c54c81ef0d711c8e3b18a911cbe29ec54f8b671c421c8c50d89d11e3e1d8c7938a650ece28143b28a8706da0e4c1ca8a4314661c543e687bb0286165c4f281c51dd527463b18e211522397c53d8a9f16ce1c8c50d8767140a1d9454389f51e520db41c98395148628cc3e682df12922dc44e84f299e3e2d9a391c7630eca2a1c3b38a050e462994793c5c11e491c8e3918f258e2a1eea391c52104fa18042cb8f1308421c8c4394f2186160f42391c597038a294c290864d0c0227644de8af11026257c79089230a1a279457c8cf50c7227d416a81830e462f8a790c92d11863ab41b68f1f8e2a1ef2756c27d13b227344de8c7b193e0b547564f1384fa32aa756cead13e90716290864d083e100426b81c518052d9e5b38f098f7a132c3df4b678eca1d8c5438a9f15321af4548864d1cbe29ec3b38a051c423c4c78b827d1e122d9c5324f1d8b823c66217851496cf17045b3853b1a0a294a784c27d06da18043b0887311862bc464f8f0913c93c4e1b686bd0dda18041c98395148628cc3e68d591a92050c4fa8a531d5b33d44f24e5f8ec62a443b28a870c021d9c5028e210fba397c5328ead06da16e43dd86eb09921c5438784bf15322a7c35e864d1e26286c1c98395148628cc13f8d59196627d41f8840114a61504343845a9e27193430089d9139a26f413e8c0b13ca15142fe815514860b4c784894d16262b2c31b842118f53c2641c8b3f13ea3bae67a8a52981709f404d80810a4a0b5c6d688bb11822cd442988a109f215cc6054e019c0236b2756c7dd0b721efa754c46108c612ac20a4e218ec638841b680fd14ca2a443bb8a1b07260e545218a331d5229ec72fc7dd1cbd3aa62e087670ec6281475485151a8213244f287bb0f8a050a754c5c10ece1d8c502853f0efa27943dd81430e1e1f3454f4e5f8a6e39662db8b669c431d8c07e8a650b821efc3e1877d1c41393601c81ec9c6f1d8c5484bc1850a2f02213c28f084d05360e0814c849f0b8c1274d518d7a35426eac79f1ba926de3b789b695df0b6c5774c3784fa30da6e6c7c71b99327e16b8c9e98fb) (ReplayFast.packedGroup 6 0x2a3c54b8a5114c61be44e750158cde192400f82c5019e2a1452889f313c629ac7364fed9fda1e727e1cfc3202938463398e10a02b401c4ef83f10c9616ec2d88fda94b314b452c501386ce15bc807c0f51be53f0e8008aa3062a0d9c25583f10d021a0c335841700a2159c265877b0eaa3f0c13a500d84fa26da804ca1905a62902800c36709560fc48069007073240244ba84532002159c2cb85bb0996403c3b5876320230db43258ffb202219d46578d3914e540468088d39954a34e454e50119ff63fa21dbc3c1076e1e72807c7ed1ffe0ee43ce500d86ce0fc43259007201225d42b3900b8b7616c455186811fb540261b3856ea00f0d9c5624fdb950e2a643018fdaa00b09fc801c41f1f0940063f7879d077617fa7ffc7ed0ea929ce55287af134a25445428a9714e62a727fdcffb15493ff67f48fe1951e1dbc55243638f3a1dac1b181151e061052038c0711fc13fee3b88a629ff32a7c52187cd14f529360398a4d0f193fc603980b5149b3f8406b4a01954e2a7c3e38a7a93e326944a88ff1150d27863ae876f13e229fc5268a0114ea093c4f049758116105c00889748957114425584169fef112c1f4808a9feb2a9c54f87c91485284e5098a1d0eee2a4a7f7cfef150d3fce3b98a189fe318947f7ca990d7a2a7a7f6c32b0add3fae5528a9d150a27cc54b8d5114813fa600a8a309fcf05345014a138ede1dcc5094fe58fee1d527f1c01514653f8608980f6837b18bc0de411981a6035408c808c9fbf182431c4fd59faa298a7e9c6771fa53f76229844b0a293f563ba8a8e837b06f41b3800f002610547e3c04f01ee15ba2b6c5bf0ad93f0e1c787671fad33367ea8ccd14cd2a066578a811a33346454b41bd9f86004c0de8f578d0219dc04541bd8c5e3f0c009864b082a0d9c0458051095619b434281bc95031eb44d289510c522a120decea70ade159c19785970b7616fc26581bd1f8e05d20dec36d032e06f41c782750eaa1f145528ccd151e3d5c6478a809eaf3d5c37c8a969fa7294c7e98a9e9faf2a1c4e689d9152227d450d8a05057309f415c4fc9954e29942cf8a7a9f873f243b28fc29fa72a9c5328a9914f62a447a78bc89f873f247e180130c9610541b3808b00a212ac22586710d0e3f5c7e94ccd8ede33327edca9f154e299454c8a8714f61af43128fd997363732657ccaf1502182453f4fd78b623a9c2b7832f1fae1d9c0ca4fd78b2e05d40cb8763153e2a9c54c8a910ede34e46474fc98c5e3f227eac77519993f4e7538fd18e3213327e7ca630b3e29e27e6c26d04793f2e5cd86249f933f0c00983f1082a0d9c045804f08a61154007836d0ace15bc2dd85b106562aa4551876b0f3a023456c87fb078a0f041c780d71f7f278c7df8b3518253f1e0ca8fc58ed62a8a7e1c0130b7e3f024efc3670acd27764ee85210a4a277a4eeca590a5e277252ecfc30ef21ddc52e4fc3941a1dd45094fc18ace11dc7dd4fbf917628644f18c9f14c53ef650c877914c53eee31784149f732bd415a4fb7896a1ac250ac05308fe28527dac073016d3ce63b98f389f67107c2218b2310f10da6027805106d13d163fb8f449f63067c37d863899031fdc6404e578c12395a7d7c4011df13eb656f835f0b1a161c1c783cf07a60bcc0ac4bcb89da2f2a712c7110f85235e0a281471c490e3646b838c9f5719a4321469981c21a627d4c36708bd3e9e2db8c949f4b20e435e8d4e9f4702bc29c8be10a353e862ba8d56859b02bc17982cc9f3f19d47b14f9d8b72379a7b1c7171ec53e6e21c8df29f3310e43244f9785e22d527cac38f06653e4e35e8bf49f231d5c3a7823504e921fe43f88269f1f121c7a84f8d8236055a175c2eb16a93e2e417881b006d3e260f4823104f13e1e217851a8be7034c066811102b617cc3dd4215872a1f0a0c4c161048e08540c4434b95d6026c6308c370b0215fc713818506953e163b88caa9f071bf44174f8185e62e327a3c56b0ace03cc23f8052831306b47a3818896e30ebc5b8829e9eff0bec17c803a9a2b0d6468a4f7d82ae17fa514c575080228a47684f7b982a071a647c6f9191e26723a4c7490bf10d4e1a9835100a5199e3338bb09ef30d6c1ac80529eef11ac56b4ec5871e0b1a112c2251d8938a61108e289eeb0b6414381991b7111062208a789ee71d8c54f89e514a6290c4fa85471cd53dc65248f6f950e1d8c5424f6d9aba280c3b68a849ed70cc419982071ed303cc0294f678fb20e447844f658cda1c347b1c4310c893d863858bb098930bdc6244f5f846e064a7aec2f714d101e617080789eb7200456a82811a8d3d66338845f08b6151c01d4dc395921aca059c5150a3a14f40594b8580a62b7c23d856691a313142b88b2d0ace225608b8ba487432e146fa42b985aa06843bb86510c02060c314894d12ae2c4c5658895116e0ad415c8dc3039e0a7c1518135043a0e84084882f11a1149e2938c029eaf1dbc3d98f5598a23ba2777c76f0de63bbc66d4f538f920dec3d94f5184161ada4bbc26112ed3d3e4af89a70de61dc43e3859f0f5539ae18487f31cd53d36009848304192c7633a8b1c9e9704442fd4f4981e60cda692c2731a493d1e441887a9e8b05542fe4f439aa6225c4114e0f8ab615540998e0e9e831a143ac4f3f84e20f5a79ec7510e9e09c42758cc1168e1e726aec7671ab9))))) (q (q (q (ReplayFast.packedGroup 6 0x5d282fcaa51faa27cc5428a03151e2a5c228905d830629ac37c8e911d991d063a089f4a0b709f469f5059953e1bbc553454d8fee153282bc209067141561bd8a40a03f1d9c7e24b9f973e294a52cca1914820dec80f436386c61d8c52c4fdd954e377e5488a87153e27d45218a1b18171bcc7724a598c5e29641b1808b0d021a1c3389055181632167f68fe2981741541b1862f011619c42298415009e0d9c255841314b206446428fdd0fea33342ff81551bbe2a9c50d8e45181629926efc2f520ad321682a83630c5e022c33886870d02114c20a804f06ce12ac2098a5903223fd46ef8c8520af0b245d2856ea0ab1d9c1b14ddf94262a9c1db8a3315222a7c4fa8a05143639140d086f315860b5462a4c858f120bec7be4a5986c6321452c8cbd8cca19c40454c858ec60d8a52cc19106c629d41f8864b0c5e1054045804f00a21a043438a590fbe1d9c1b48277079e0f4c1858158966729ec5438a9113ea2994502860103062a2e2908ca494b328cc3b38a91150e27d45218a050c02060c599894893ff27fc52c8a4694eb1f746ef43638c5e0d8a51ec6f3190528e60d08cbc945f2a445328a9f14f632145294a2d8b5e159a513ca75144e2a2c51c4427884e280a515c7af147a1be45154997932e28bc5164fdd8b5e3f726dec0731be528ee5918984946b36f451a4a2b94560dd451d4a1f86f6287a517cc35145d391e2428e46825b12140965053890a16c42b35051807a0c3c0f1504f8e6e087c397504d94c614944f141ff864e0c9412481fe9a3b045468e4fe9879e0f4c1838ce490ff21fc0c349df850a28621b1d04d0826277c2d8836294e73fec5528a7314320e0451843638826277c2cb836303220fc43258fe9082a0d9c027856f174a16fc69c8b759fc232bc5528a73037a1eac51889a50702257450c8b75151d401e61b89e29fd3401c551841306c6105404583671fee013c22986750ade2e9428c8ffb0ed634e47f450078826401a826c413082a0d9c02780510ade03dc0078f50a097281460989e4a093062c0ba5047898a159a822d0091405410e342808a8643232c190436386c60d9c6c1c7090d6127e650f837b141111467e78aa48897360c19143c794ca2a446018a52876f32dc4fc4363876e0644551841313be022c22984510cda3f8420a8367009e15bc5d2844b0fd616bc2ff879d06c605543b583c705922a945188a1907024042225caa30826277c0458453082a0d9c2b7804f0cda0edc7f08caf0d0a112c2cb819120862a94822876b140626e44e589d7146227cc53c8a19151e298c65b82d507022d9a822cba50a31410e20983670ade105402780f7001e2e94720503f98a21ed2633cb2f18cd40e653c852f13c53916519838114352abe22984510be92a56519837514852a2e37c8c82947b28b41ba8a3c8e83060c50243b7832216fc72241918c5e06420dec1bd0de61bbc54541bd951a1be454a4191876e40e455783e907d6004c3a081bd0962105c25586810d0e19c40c88719207e01343b18595208316c4266503f80a603cc0918e1e8323004c1c885bf04f615c408b832f0656014c11e87670321104633b868108211d0631783b720721d04557c3eb0d6e2abc19784cb0ae11d060de84b1082e114c3a0903907d215cc1f88aa30b0e192c81f901395522d5e5fd8a85152e2d5c54e4eed840e1ada3a0caa3076e06f456f83590b1a161c25884170d0a19b422a8453095640e41f483eb00263bb4805876b099606442b8832f0e813bb6820903f0736004c008815b0ed6023480983131dd91d0611e8741099941062df870f099940fe2dd8514a07b29945028a1b193e279281dc5bd0a2940e60de862f082540de10384850d6d0ede31783b694ef157c0964a3fa06e28fc53b87c9147128fe3e387cb147d40de53e8aa10f9a291281ac58900a540ce3758648878328c454b8a8f140613dc304827f09410efe1df83c10bf940c653c8a9d0f9a2902605ca0518162792808ca631432280c60589e2876f0edc0de90310826004c5054e5f94f61f2c52143b7837a12c41f883670956104c20b80111cbe0edc2b887630b7e165c2c38adf0732132c2dd900b0ed64042805c2711ffd0ede0de84b1082e104c1b383f10c960edc8059031837a0d9c20980111cbe15c21dbc0111cbe16fc2b841bd8c5e06f41db83670d6e0cbc2b741bd8c5e0edc0de90308c27184c4d2503186ce282c2b343b78c5e0eda817cc5115793f0e5798fc30acd40b62618ebaa0573aec46c4fe394023f8a814c51d0a2a14fc3c650279fe62a927f3ca31154a3f9c4f9502594662a9c6ea8a048e97145c3a58514a04728c4501827f064940860a189e4a03f2a9454b8a5114c62a3c55e841f203b3144603501b84fe0cf4192501594622a5c5478a0304fe18246868abca027033c16080d6a0033f8c7f6caa70ede2a427e1c3eb1be53efe553877114c91ee620f8ba28e9702c439ec4351be5152654c86f915210ede1b390011f863fb43bd900106ce3f0c2b38fed0ed60db41f8873d0e960e3c1db87ef078a2b642b78d030b763ed45548fbf01a2114c2a4474b8ace3fb43dc85b10ff51cf680083671f86159c7f687b90b2e1dac0de87ed0e7a1d2c3f5839b202615bc2dd832f065603cc681815b15b24054203868500a640660c8823ca02b2aa47fb864b0a9240546579017954a) (ReplayFast.packedGroup 6 0x3fae1a483b09fb7150c088c11102ad3f4e27685350be93f46058842b1be528de3b48aa2945725ac4d34a279456320c513859f146d3f1e0558df29f87182c31b444f8a3a113c28b4e55919a269419187ad03de39527e0ca1b1c8a2bb2650c3b7151e2a5c4f98a03143228c416a8a5b03420e046504fbf86a63e527a9ca9f1522286c52186f31ea53eee0ef88d8882310445524f93a05a2bca7b4c5bf1dd53d5e38787549e5f121c1f784c90d613c0e2428ea69cf710644ae812c9c5b10ac1f7447b8ad6159c079847b00a52ae620c8c70956b03d4579822d066615c42048123094e1652004c22d001118be204845689572ae46f9435186a233f4830400980120cca22bc5fb08ae17e2204c5852069101e2428d8287d7014471643638ae203d4101873c825b2a3c6038a96819f033c25880f7081204b214dc7170f8504b60678aa305360d8c2c6812d07d63c0c2b8429b819e2a8c2c38adf01ee04b4258857307e2192c317829b06ce105c77684530cda1454809419192a2250a07bc4070ec6033c096840703222ad43178367019e12c420a812d080e15c42c6801101ee18bc1b380cf096204b42038adf09560a6c7768fd10c5e033c258812d080e161c20b8453053615cc1f886850ed614545548bfb17372a3c4f98a8518d2280a203c62f025a0644551840714ea31aa203c407019e12c4317841500220d9c0968c6b0ae2162407b4407819e12c43178aa3080e12ac1b3829b025a31ac2c480531dda3f42599c99b146929de5478777143119f62f683d2881f18045a644098cca19c420b412d8b7604b43b18409032204b453a80cf096215cc1f8864b081e105c34386710ece2cca207c765025910260968763173604b406784b1081e16c420a8a770811157e55389f5146628147df814c881f2e6c09680cf0abe12c433e85b109961ac4204840e973704b406784b1080f19dc3408416825b16ec09643198b2e3f845cd412d819e2a8c2c38aa9063204b42b983f10c9618bc5ab43198b7616fc0678aa30b0e2b7c0968561096215cc0c88aa907e23fec31784170cda08b43b583c0819f033c1f584070ec60c642b34e0d92ea28126ceca0116e9102632583f11fb619942048fd292eb294c4fa8a8714f6093c4f243198b7e16c418c8e4712e92dd65538a739fde2a7c54c8a53150e383453d49758b760fc4325862f1fb50c6606783eb0632101c340867700223f1c20b4319880e1d8c18c47919cbe2a9a18cc4070cee1a0420b80510f221a0c3bd83188f23101c3358677019e1a0c009819107e21d9c18a81bb1e5e3f5a3a4c95f1b3911563a485f6880f033c1f58567019e0fac0088191080e2a8c2b78e4701ee39ec088879d0c5e1dac2df83f10ade25d47ab87c50b2e192c3c887fb08aa19d45528a97150a27cc54e844514063fec8138f9309a2278a22ac3f10b2e25d422a84530c9632bc34585bb16ea29cc1788ff08f231f143c84f578f8a1f543f5866d0d0a3ff2213cfe11462405421389f2945728ac3d544079546101c3e2879d06aa16fc65e4e4f954a2a743e48a40997b16c44f8caa514821f2c53c4565883e148c64944078b7e033c3178e4713e2101c2b28cbd152e2a945428a51153a29e435e8e0d8c061bbc6a44cbd9c8e18bc2b283f10f23165c32585af1ff62e6a2b2c0cf13e201445518e47002606442b2866f1c1a0d543c8831893e318bc723859707e2192c20b85bb1ff627c45cdcaa5088b2a5c5428a9d0d7a11124f8c66d0acb033c3178e470c9615942038caf0b2e16ec2d88aa9202d15967f08aa30c5e1dac723859707e2105c3428aa5152e2a3c54289f314061be40c187ab173637d2222ca97150a2a7422289908823415450c431984ea056e25e84cb0ea9033e0c880cf02b61f143b185650ace129420887bf14022abc31783188acb16fc067815b0ec6393c2d88a0082b7056c7ab856682b7033c3b185bf019e056c65e859707e2192c727862f195e2a9c0de89f11fda1eaa0adcfc1019e1d8c0c883630aca056c7abc62f06cd393e7ab80ce82b73aec48640cf819e0d8c0c8815b1c9e3da22b2cea70aca415a7b4c0cf06c60644674815b06c606447b44e4f9c9e159482b90629ed340ac2b283329c9f15bc19686b6819f0d8c31780cf1c9e1f140ad8aa30f3a0d641aa808b09561a1426582750ea9393e067862f20862a8c1b1815b0b2e033c7f590071fc218bc80f83f10c963da47dd879d09162a943f687eb0b7626e44e589d714062a5c4f98a41150a2a3c82f8c8f0306067c1a483471c9e2a027b4c5971fc20fc419d8355154a280c54b89f3150a4174547415b86c63f0c0c89064819f401c1b180cf0f8a2a8c3ce835906aa3da42d88a3e819f3fac317868b200e0d8c7e1901f032241942cb8aa3019e1e7467e85b1154a1fec5f38a19151e280c8068a96819f0d8c0c8901f1fd618bc7e19065098615bc079800f0d122a8c0468355065a0cec2cb845508a61a2c2d8815b03be16ec06741df83620b1c0ef8174a0cf06f43d5500786c63f0c0c885bf20c9033e7da8a03019e28648038a62a0cb41947b4c5670ad612947b4506584060cc41ac8aa29f870d8c7e19063898640aa7f5cd210c5e3fac336808a99ef30d43778cf69fef131c26586489fd718bc1b1819107e2022c1b38ff70cea3aec2b385bf11b2132c551864919fa0d547f550618406)) (q (ReplayFast.packedGroup 6 0x23fe30086f3161e25344a78b1312fa18dc639872e8f372b7c36c903686070dd419e827f1ca902262a183030112054468f474593163bdc48645d3899e1cba2c1c04b1272160a23dc02303c50b062fa844d0a29067e54f8a43147a28ca08dc58509ce17d2016caa5033e2a8c160802d197a2d1c3cd8799019e130c25e84b6822b270c4d1402d85822a8c0168b470f36174a016c2c115462a3c0cf87c51fc227c452085871e9628c41ba811b005a2a5c37c811482371d1408d8b68822b1dac5018a3104fe161c547864b0ad6159c6da811511fe2e9426088cd14a214744ae8c6f14c500b623d802c9e97161c7bc85d388ee159a160caa3146e2a145478601033e1f147f0864b20d61dac56c82c10b2e174c3ce90570d761b745b48a970df23d2c518906d13e61a148218a510f6a10047e5506d84fe2a3c300906999a22f8a7a5c0f3098615ba2e9cadf0f2e09c40ad42c195463f840cf8a8f146e2a1430087c50ed62b642e98a3104fe0b043ce90570ace1aec54b84670df21a7c650c87712d10b062e9819f0f8a2a8c7f08a8f146e2a148358f4b14f21dac56c864b0ae62b7c138906905821a3c528852d20da3ebc4ad812d0832145428e854f018e0c1c1eb42c1951e2a5c37c8573146209fc53c860113ae26e4325868513e632840e582c11f9e0f041fd88e710ea256c4d18917133a1ed46ee838518a50b0622780af1cf20f5c16083d2a0d32a8c7d6c797080d174e551819f0f8a174c3ce884b16d1174e5478a37033e1f145518fe1150a41ac82b8a970df23d2c53c876b15b2275c4e5864b0ae62b7c1388fad143241bc4f9868514a21004296906d1f5e41a447b895b134604b44ce87b5083206a42d185d30a2a20cc224854f103e02e4019506f84fa18046ed8a5a9e97161c3ce87451e962da2835c7c513e2161c3ce874516d216c47a5506584fe3cc27a5c5871e9615aa82ec27f10e940b623385689e87254c5f14dd791760ad2540c9651299296636f835f0f3900b601686cf00a61e7408a856a91ff13b422b902d0be911ee36f8406833f417454b8a8f0df2067c3428a51146e2a144e589b9195e07047f0864b0aa2100423d859719d6323c4d289a312a2246c4ae896718422c444c8812d169a0584362841d14c616bc53c852d11fe2a0451848ff93ae26e418a84f70b02208c44b88ff20c911ee3258a37033e1a14551905d20de29445428401152e2a3c4e589b9195e07047f0847b146229644d289a312a225745888991025a26740b086c5083a2a064e1818710f6375c4734a5994621be46418abd158629041b690431432013c178856b174a0b2223dc64b146e067c3428aa320ba41bc5288a8508022a5c54786f913ae26e46578fe1062a11ec53c852d14b233ac64789a51346254448d896718422644362856709ee119c2c08f430d5129665288a790a5a41bc5428401152e2a3c37c89d7139626e46578fe108a2168c2b5856708ce13043b58a0314b22af454089a5134606144ae896720d626743548d7f048e2ac252cc36d14b210443f6835504e63fa252ccf5d0a9e145223dcaa315e641740cf86850c961fac4258b690ad61e74196832b06aa0d647bc847b09d623642fd85f503be055c29c8a58a0df2a5c5288a85151e15cc2c5858714f214b4835906d208628c42dd9068a0db3f3c4978a62a0d710046268abca0d3162c7bc8adf04de161c1b6906908221fb47f48008a0d33d7411683310a9e158c1b18514a0cb354c60b5063903a3012830c76b140609fc43b505f9ef21e7282ed0571545410e1b68375070229048218a18a0af1b3c203505581b2406a821cb4705e22f1281ac58720a53e3e1a98f6a9dcb0a6427d402d89d600b270bc2071d82081446c4dfd80263e3a17ec7f705f908160c5820504793016019844897370c1c0aa83d68237046c2fd491188fe3a9a213c0f30ae1067e51b8fe1151e2a144f9819f0d762a8c3678a970df2109c3d589a512a22f8c81544279546067c36f8adf16d21b3c2cb8427109703cc2b5419f9546101c0cf84278ed6109a0cfca8f080e2a5c37c8aa313e628dc3478fe10c96212c64787ab033e06840cd89a5135228644a888b112ba251c09689110fda0d543ce8adf04e23eb2488c419150a30844f989d7139626e421e871b148237f453c876b14062e6c0c18a6b18fa0fec488851f155214bc55689e292233a14488882309ea3012488ce8515aa136e48884da9bfb16c481a484b880e2a5c55189f3151e28dc3478fe10c96165c42587ed06aa1dac3ce8a0315be161c13884511f5a113c50c809114b60b540d08dfc9097165c51b8a8f080e2a5c37c8aa3150a18044f989d7139626e43478fe10c9629047728a190ed6280c0c18a6b206a29e422881cb089e024405789e30102389c42688511096253c5b7895f165e2e6c6308e711f622af41fd82831c2d40d62c387eb09da17ec3ce85f5023640b62a18156a0571dac50150178ed6005280ac0f516b9136e55884db0282177a716c4871c59017602d805d076504ae2ee85d9025620bc48784db080612643125013921e136a016c6d1019e00b231dc19f0dfe3ba2317c05302a618ba016c6d108fe161425b402b805a00ac31d500d95be3d1a632c47f096d03de32583f118ca03da6c8cad5069a364455850079afe05142f14ffd8fee05545e54ff186aa1e72602cc050545) (q (ReplayFast.packedGroup 6 0x17dc53c8079073e01fc0efca790d7a275c4dc805f191e33ac67b89a50482254448d8c7d04ca372c453405f94f21af437989d7139626e42cb856708ce36fc4b4896b12ce254448d895d134e25f463e8cdb0f5a1cbc1268dcb00bd01fe54b8a8f0ae60204297807f19d62f444d2407f952e1af454786f30c02275c4e589b90ffe13e41fd8917165e2c4c43a87ad19b60a04141893480f3192c7f08a37005a1a2434581c1154603dc54e8fc51406081406785f714f22a5c35e8a8f0de618044f189d7139610f43fd8a4105c21b8c3ce833b0632159c2338dbf12d2077c4a888b1198a28c4312807900fd077e2b58a7913ae272c4dc835906b62bcc5c28939065a0cac46c8fcf14c6077c4e88a1886330b847f08597063233ac4d289a31162331442580790b022b3249cc35b06b215ac579844f170a0cb41958fbb0f191b8e0a382e10de6275c4e58573010214bc425884d1282256c4be8e270186177466d8731026e00dc12086e290972cd46ab45f7952e2a3c37986010b0e17dc3f786af8f3a2d1c1aa84e7096e28c4233827f0c2732846df45f793c6020454786f314820b842fb8a3104fe0cf43098c828bef29042c38a97151e1bcc2fb85af1096174a2fbc9e30102161c2e28a970d7a2a3c30089d7139626e42a8811394c641345db87ff06920fec0898c8f19ee26dc61b824105020a0c571411386920b8454b8a8f0de6275c4dc85970b56159c2338dbf12d225bc48d88b112ba2ecc40b810300f204b40898cda8ba71af451685af0a6a119c6df896702ae25f42e985f6840b2a3c0168a9d01ee278c7e28a0315463f84325893914f2081456486d90b1a1abc75786bb0de618045ae8db514610c0e30083029b6b09fc4d989c310ea25f448b872f0b92355a5aec52f010203ec35d860113ae272c4dc855101e63d1c7ca859714322d7453187ff12463a9c49246af953a29044888ac90b1a2b743574303961e2b3431242059c8e03dc49c8303019e2a3c0168a9d0de618047e28a03154628dc344868b1fc2162c56f858d1c2e2d1c136808f14620814716827f1b6a2864226cd0d158501fe03f8acc860724e40168a9d151e3f145518a370d123f843fd8a41060611344884e2d9f9e26ca6dace2d11b202c4227856100e924e6547802d153a3f1450180f7154628dc3448fe112722b2436c8e5514c62b2407d86d90dae1aec2c385c50de618044f189d7139626e43258551209a2edc52087ef06c218bc35785971b692ede04086010ffe100c3798e7b124a256c4be809919b61cc41208bb69cf70b840408b3516de302473085829cab16bc29a900d17b2244452049399546161c72348ff9202017a160c5af05811e5619d879c822709346bb40f7954628dc01686890d163f8432580390f2a0c1c51e8a8f153a1bcc0898a970d7a39542cb84510a7a23fc6a0893914322af4561836d14620d5473d856708ce12e46df896912a2257407b4e7b95be1e4c13683ce9cab1af48338c8f19ee26940cb82551ca923fe47f80cf005a2a740898a970d7a2a3c3798a370d161a2401c8fe10c9614f449c8ceb0b2e159c23384b91b7e117473d896891ff00b454e8113152e1af45478a370d161a245518795147a0c1c01c8fe10c96162c56f8b4704da23fc7e79067191e26940cb8e5592a23b2c0f148ff819e1af437980390c9614f449c88ff19d605dc2cb823d03c6350465ec173037d044e547802d153a1bcc3008fc51406275c4e589b9146e1a245518795147a29e47f0864b0aa2044c7e78a63197a1aec36b8ac901f616340a78e550a3e324c4d98421146203cc7518fbf00ee28643ff8ea7124a256c2868af919b53a9e201827d0c0226cc4a78b0f030a2b3440580a100da21740b680eb124e04c44d287b29cab1e545518fc514062a3c3008113197a1aec51b802d0d161a2451e8fcf153a1bcc01c8fe112721eaa65eca37005a1a2c3448aa3147a3f3c5478a9d0de63f8406789b31462385c2428cbc9c2f0d5456f826d1e5e385a6daca311367270c4d94cbd9d763a9c79788d8822728dc016868b0d122a8c3ca8307007214f4089802d146e1a2c3448aa31f8a1e540678e471c5a14f418380390b162b7c5a3826d040a236405680d31a062d72637cc511255319604880d482272b240a780d702262d7251ec5870fde05542d884568f2b3f1451b802d0d123f843258a3d1396275c5478a9d1406290454b86bd0f2a29e4632851f0a7a3f3c2229067134a26a44db8951128e0a0c5878e85159931963ca802d153a28f454b86bd151e06f451b86890d1600e47f0893919d62af42cb84511a8210423cac02d153a28f454b86bd14822a3c0de8a370d121a2c01c8fc515463f8432585870a8624e46418ceb157a28c42cb836d08220bdc63283311ef2139c08d8795019e11dc25b4c6583de34d40118b0903c625a40cb895d133924e63258938947b3f145518a37005a1a247f08a8f153a290451e891115ba1132488c6f30c0231bc501444d819e3de42c5847f1222319475d844d07de236251ec02d153a2a3c379860114823f145018aa31fc228f43fd8303159216343578c6f94622dce13f879b9a1a320a181ca8f0c0229047e28a0315463f843ce879b060524e64d289a712a225746438938947b40d45514303946209fc43b83028d5f03cc3578f4892731cbc26780f78c96180437980f716e5) (ReplayFast.packedGroup 6 0x3372317c12d040a1a344bd85411e3204b4102868d16d6332c4bd8d5d0fea150408d862f0422192c6668db5946626f44e689d9153e2a1c4fa8aa714ca1d04662827f0c02270c3b0887512b6268c45b894d0c762e845c9890510461ed42d5882e9a2f15ac2b384c1205133765db85c518f5332e7f68ff52049331654f86f3154d32164de89d9153e2a1c52987b914c931ee4de89d9153e2a1c5298aa714ca1bcc3dc4c37895227925e8c4b50dd12ede2e38a86976b060c0408b14966f1804250497b96d60814642496f837a1bb454d47878f0e04b2223c4470c6d1e1e51e878712f51ee63ba84010a46103c3dc895b0d921b1c4b74a2f88fe16142b345c794f6299429087750c022a7c4ec89cd137a294c200841f09ae07145178b370b4223dc47a894f16262c44312840f0446171a33bc7df1e4911563ef8bcc840b2a44102812d176a2a9c0968677150e18043b7812d0cee2a1c3408a5314661a0c3258b6b140a1d0413f845496d71d9c096408d811a2daa5c2c8a110f12dae3408683003e2d7618581550a8a01ba22ac875129a2c42046c2f50d021a0c00f81550a8a035406b8455015616240464a3d947a145a102ca9116ba08140968677195e1a0c340864b14662a9c54c8a5314f615242968b6b1f92273c5324b6b950e27d47f68aa716d6286c8378d5c96d735144bac767140a09fc4ba4b5d952204b433b82050d02192c2a88b170b8a32bc6668a65154e2a644de89d914a62a1c291841f0a9210045d186370d861b144ad896f966a13dc4b784fa962f14dc5b58a3d8a2a13040e5493593863572102c12d0fb63da2096c02d025a0814551893508af04a454e8a790f9a290438a88e0840b2a8c10284570ed21a2a102caa3025a1f14016864b0aa228f4342867f127225ec65782051faa26e44e589d714622a3c54b8a63150a2a7453c86bd0f9a290463c8a19050a21cc4738e571966257c4b589250842100c4df88d103522be46ff850d121216844064a3d9546115c3b4868892f71abc3dd496f8216160a44ac2d51405072e2b388950ae104b651b8aa3150a115c54e8a3d152e1af451881cb073e25bc3758a8f0c021a2c0e0802d0c96154463c8a7714320a1443a887710e632cc4a6897b12d202fc2018b0f0e62234410d812c889f1af4300827f13a2417472b837106e6253448b8d77156231f41e0cd7f1bb9072e4b7904715461dac5188a41147a2a8c2b9802d127225bc3758a851406072c50c86af20120dbc1e041cb84fe15443258457153a15cc53c8a85152e1af454786010d12272c4dc81cb089e3f544ca8b5712d20fec201887911a22c2440a8dff03f6377466e444f889e02440578e0713c528f64b78715005925be016896f11c22a8a4e8c27f0ec221cc467896b2036234406c902c80f3020c03c496f805a115c5188a9d147a29045518ae3150a2a5c35e8a8f13a215ac2b380d908ce23444b788cf203640aa571c36d0f850f0655483c0958f028403e8e04947b00b44e88ac6945b233419249d195462ba401649959faa21da49ccde70b0e411a49ac7151bcd23fe1d783b1047e049c58b48e18fb21eea46cc4c9098a0fbc6f948d18c122652401c485045d1b8e242894a8d5f132446845f788fe3eda1e6c26d0799174e5198a1b050a21d2283c4b50acd12a65328c0914090b065478a770581115e551802d088b1f547b443c19faa2a3c3008a6314620a1447388bb13ae272c4dc8c7b078104a63ea812886b3345c20342c194722862102c51f155240ec2de8be083bf054c2fd41298e0e1eea089c5bd0f7503de0568df2805b00b455240bf92be321c37a8ee904821cc203fc62309f501e603e8acc80bf04a40a5402d946e2a1402f87c5154628dc01686890d163f845478a9d0f921f1c5208a79206a01e46658a3d0226298c30086f30ed6280c81a8a970d7a278c4eb89cb0c961544040904d0ffe100c03f8a3104fe270c43b892512b625a404c8cdb1b7e2c246ff8247100501fe51e811314c641342c3876b13c60d5403f8331066607bc2548b090ace1e0c4b485971d86249c4918a1880ff0db41c784e1202101e67f0802d146e1a24551805f0f8a2a3c3008a9d0de61f2452087c714f2161c3b58a03206a2a5c06786ae80bf28dc5428a37005a1a2c0e08fe10c963f1407b8a8f153a280c4f18205152e01e403f805f073e077a02fc64b1fc228dc016868b0d1210f454e8fc5140603dc4f1820500f201fc54b8a8f0382290453c814705c21af44eb89b9010214bc02f8ceb19ee26944d18261109e212c0618d7f1d0101fe03f8a7880f300b454e8205152e1af454786f31f8a280c51b868b03823f84325855100f20e7c05f8445191e33ac67b8403134a268c120895112ce31f46df812d84ca37fc48388aa817f2a8c03c87ef01ee278c7e28a030102161c0168a9d040a2a5c35e8a8f0de618044e58a370d123f8432585510b2e115c09d811314c641343ff8403017e25a44bf89a51b7e2c24398872f0f5a37fc11f88fe817f2a3c3008951109e257443b8b0f025a0a4428380be8227161c29a82c080f303dc4f18fc51406020455185870b8a00b451b820500f2332c54e8a970d7a2a3c379860113ae272c4dc868b03821a247f0864b0aa229042e981128633238455e4079805a2a741028a9701ee278c7e28a03151e2a8c51b86890d1607047f0864b019e)))) (q (q (ReplayFast.packedGroup 6 0x27ee27689fa9b6b1dcc6fc4b33862a2cca52cc7ed14b1367e2d98de69b33123c6ff4d6384763a726accad510462ac40d287fc99bb268c49285a11bd2143455280a318f22862095ca7914c62a8c13f89d7139626e454e89c31ee225044d1887910e620545788d3d15d2332c5528451170e1eac37f812b0b022412665c7ed1ed12ba663e9057152d113e1838e4c825304a458b819f0aa22e94574844e986718047b84c13810616046dd4ae99a5a1c545744beb828217720d2c6f5034a18e25e5c6f51c7618e2227c19f1406298c5208a79151e2aa47ea8a970c12417448b876911aa2a3c304905d122e253454e89d7139626e45558a85176a00046ee8573089d2ed654e8a8f13ae272c5558a850d7a0c0a094c19f025228c2513c37d0dfe1eca094c19f162e289c0948551174b27c45548fd51372272c5478a7914c6280c5208aa508a209fc19e837503e626944d189a9124e21dc465894702da182c30690231d0a37dc6f58d62944f067c5138a3096d71bec0d48fde966f167c6754a27962e067c7ea8a8f14062a5c13f860911ce268c2228aa513e21be45134b179546067e3b1819e962b14ec28b8fd10a2929d635e8d48926b0a8482e88ac833f1d940cf480f8936160a2e9c08105ae380222ac545077f0c343c5417182e21ada127c3970f85067e1278b17033d0c063288b14833f2a1c5488a33049e1714096855114ca067c3fa83bf0602294c3278c7b089a09fc6ae43018fea29943ba8a870c0228cc7968541153e1e2c32682d105ea0c0418485d3140a36d44fa88ad1b310efe3fa8775150e18043dd83bf0ece11543758a53076e203a0cfca6515221dd454386011466093c0968461154e29d47fa819f126a268a53aca65150e2a443f8878514a6113413f89758ece2812226c5230eea180422647858fe215043c589750f0928f63fa854506161e2a1dfc7f50a821e2c53a84e1077d28e620c84cf08b525d63f884ed179617d40648f2a8f0b1fc4276811d8bfa17d408e81568e8b0b8c73645f184e607ac0f6816f1ebe064c1eb82390be111366ed8784860b05dc72d42ef850a35bc51c424f88c2093c226874514f628045198aa714862a541778ccb12ea2812177c2ef060a377a226c44d14f51d16180830905ea284c7f1444d95223fb41278a010ece3f8c5198a87154e3314502860104fe1d142268a1a8e8b093c5008a3314fa28f44f2852f153e2a9c543893714e6294c6a486bb1a5a28042b983eb1f5e37f44d18f0d0e8929f65538fc9136528f629f8a3c93c3151c01c8c6b159e11924bac143061a2792127c24f14f51b9e14288e711762bba127cfed12ea1d9c3738791049e28cc5538a43152a281413f814313ca378429f8a1b05a62d3c2b588cb20a925d65488ccd0ece1b9c3c88a33150e2a9c7e48a43140a180408ac11503e51b9e12787670dce0c2417a830b14262a4453d83b716d625d428b878d0ad525d629d8e0c8dcf1b9c53d47858c0221cc57884010c9e103c7d986250dd63cea373c24f0dce1e1454846e7825a1fcc2b58567098214745d2804f009a121426284b90dce1d3a3c2cccd025a1fcc3c5851f049e1d9c6ae856b0f0a28cc532827f12ea151c67289cd13b23dc44f286010b0202044e18875124a245c4568f11182602545668c6117d60b8c13989f492eb2994529841f1ee22a9c7e486011f091e163f98d5d0f161e145198f71186e09fc59b47858a8e1e147b8424f9fda2a4453d824f12ea1df451e4975849e1fcc2b9877d0ece31ac51989750f8a00544f0803909c635f24cdc013032525d64f38a04849f3fb4127876712ea04b43c58a7b14661e4400a830d05f2266c5534975952235744ba853f14f628cc3c88aa714862a5481049759aba15cc4ba8a7b13c233d44f3c79114ca3f245218da913c92786543878594ca3f244978a52849f35743b3812d0f0a1d746668a131bc20bd43c58c850a7609cc4f08a7d049e2a223c2cd5d0ece04b466e82d106120bd41858785152230cc28a8419076e279c7b889f51f8218046b749e7951227dc4f38a1d0c0219445da4cdd8f1632141398a9112eb337429d853f12ea28ca66ec5731466357413f87671ee229947e48601125e21e452988150a8e30da4cdc791133627945218143140932ee3008401117132166428cbb0b29321625a8c849977048c08e83d6990b12b43ac4c3394f62dae5538a651c8a0edc4de89cd13b22a1c50d89f51f92281430082d516cd033668180cc93df195c4f742059f920f1a096c12d0ec6081252ac0b11d55093e52a89f7049e279a5a6cae11b3d29767ec88389173128427b47e7880232923dccf7b19390816548812d0eca08123c3c8b91d0d18be6ed8b4c8b8f05f447f42058c5e1e1c5b587e7076e18bc102812d14ba171c3438a33153e2a1c4fa8a1b140a0b540d087b90cee290c65d8bb796a225223dccd3f1531171e317812d040a192c2a889bd13b22a7c5438a5314ca171c2e287dd18661ee23f3c62f025a2dac102864b0aa211543c387e70b8a1f743dd8bb70d0e28cc54389f5140a290c6ac87151fdd2ede3758c8492f71dd479449378a763c623f3cff90c9625ec21e8687146627344ec8a9f150e27d453d8a050e82290c13f894905be098c19e88b316de2dc440988dd06e60dc40eb89370fcd25ee3258bb68c5f0814096864b0aa218bc3438781147a) (q (ReplayFast.packedGroup 6 0x1fa44138ab1013e20123d9c94312fe1cdc12d87b30b462ac48038ed28f6726944bf89430bc21ecc1d387369793253c59a8cdc90970b84326872f0e62172412d884a9517353c5f14a2784fa0dec1698e5486b31d8c1ac49598dda135c5e4865312b1212e0a38081109617744268dff018604dc7c549e79236213c4588e4c92ef096c398435986b22812351c6ed0c9a18043ba85211562071c44c8901010623543ff8d99122e1a8c5898d53137d0d661ac8ff914ca29ec5488a43137a27344ec84611ee2331454f85210eea18045538fc90c9a3814649842113cd1836326894312fe26943068a271bce20bc4bb882293cf193430087ab134a254448d8bb310ee31e469e8ea0880f0fac5e843c780f20a7a1acc76314ca1d8c6ae8461078e12f42638aa70986165c365855119960d6420380f30d7615bc2b98a7b15223dc44f38f1d0c02294c3408547145e116c4fa874107e22a2a665c791199a32bc53d8a91148626f44e689d91ee2152454c85211c0a1eac4db89a513460a04141891b124e259c69e850908422014481882708de1b1434f4a8b8ca22a2a1e3c76314ca1d8c6ae84610d9631ac2138aa719961e446668a7b1522290c4de89cd13b23dc47e48a990a4233ac4db8e05134a26ac14082831236249c40b8d3d078e3c44284868109c6024420c842108be116c4028f7f0a8e209c16489e5068e34ca213c485084e0d62665c76308c23574365839b001203cc1ac8caf154e299453d8a911486286c4de89cd13b23f241bd82d304fa2d9a61ec7370d8e1362619c2851a95302622f813b174b133c2ed46cb8d9604a47e28a028d9704a46ae4635934a249c0b6418f8d761d42094c1290b620454547818f022a2aa453c8a3104fe298c5478fd50252165c5d285bf154a270c43c88751f0a24944d18815129a05b45518635153a1f1c69446358122235438d8f711a7a1b2c31a86510f6a27cc1b683811d7e28625d2c115146204a42a8828f0b7e2e925cac30919c52c5e58f8c02922315046aa4115825216c408a45f1861217c47354115822a1d8c48848fd91fa1122488c911152128de3f98d2492231d8c3008d70822b38dc09481151222118451b8ccd0ec628046628a7c946f1fcc51b8f69199928de3b18a330ec6165c51b85bf15d227fc532827f154e400c5294ae98616151c7094a378ec616fc5328a7b0eca277413f828f0fe6165c4ec89cd154e27945438f8513861d8443a841f124a22dc48b8a531e22412c46a8681012a2b3463082e31a4a27d208ac1151c423332517c54700721a1c61249d18dda29d208ac11512231d8c5194115822a11843b18790822b04a42cb84610ec6290c08a8aa68c2737741814457884232aa094c19f151e04a40c7c601146e2a12094c19f02522a143b48b16825b09b40c7844e8253115c09485c5033e28c413f8a63151e3f544eb89b9025a154430a8aa30fde161c82e894d122e244454e8aab18f2159c2338613145e2d1c6f1879d13c62b246b58c0901f6100c2c14613953a2a3c49c8a9712de184a488c5870fde332c82b8877089a2a9454b856712d2294437c846709da1a7c2fd86bb0f3a0f243ac4457833e2a3c6198129162e067c5208fd514c604b44888dab14622a3c22b8a9d13a21f245748a9692233dc40948b17033e28c45208a63151e3f54096845713a22a5c4888ae9954a1c546cf4911953a0a3c48849d1953a161c5188a8f0d7a24e44e883751549115e2c3833d04fe1fac226887514a222b427681790bea150c4f1440d881a014a095c373203504a60cf8a8f1866067c5548a7914c628c45478fd513ae26e4096812902561f14574871b0f8e2a8c5528bcd20ba270c3b484571432253448b892512b62aac54b88d5157626fc5da842115f237742e5850c95d31f1453c827f14c62a74551905d13861da4665894d122e24944d18a85154a114469e844d1f0a05b452888d50d9618d432887b513e6410c139897389d22e52365ca9d1396275c4dc8ae9120a2b5402587b512e61be437f86cb1562027c181412b94f2298c5478fd513ae26e4551905d129a245c095871b1386256c3b48aab150a337461e4d29954a114437989b299bb34f463c8ad51afe123261ec9cb13ae268c66e8c3d156131e63648185161d30f661e86f5154a18e463c81a9143104ae5318aa304fe2a7466587ed1ee22a94228844d13663e1431a812a8253067c518828f02510d2e290834a945314845144a558d7a34a22e9c27d0ba5235e0078a5480b7016c46b460d8f8e183221fc7c9087d103e327840e8c771dbc31d482d850620b24b7c71b12dd396e2dc87ba9cab1dd415b80a301423ee20bdc65102f539361708e829b2301746c84e2d80323a4a086cb5302190d2e16b834a96cf1de45b34e279f7a40422f9c0710be52d3e3b98b4e8be31fdc2f846e78ef21b9a317c7750c5d2b1e3bc8ac69c2f1ddc8374d9585c236523c3c2d30f0d0e8632883a09c1b1dac56c4c138a42304a05fc64d017d235e00b88d6991f1dbc6474e078fe63cb2702c5811d1118362908e74829b0a3c0a641a58c1a0692513c76f144d2cde3b88b36881f1dd42074c5f8eee317a31dc6510c751d1629887449c0318247d84dff8a5e389a6fec5751da137e63fb8f3c9bd319b47b04de78ee239da675c76f19d5300e2918c0292df18cc4b74ddf8dbe402a6e5c5b71f45) (ReplayFast.packedGroup 6 0x2a8452289cf1511352e7f78ff51a962a9a6b8c2f91dee35c264dc39b1537326c0048ab501e63dac54d83591e06243264dc0510b0a3d1a545c09f0ec6367c2a08ff50eca1d9c5488cc509c2414c24285730b0a10244a5903709921aec545868708b6118c1f880391935367e3b18765013e17142a8893a9b2b3fbc7f68d9494273fbc5098d95954e15245298a911e3e2a1a6b1cd630d7640dc7f74d639ac628126b8c4291219358e5488a8713ea3d0c61b4d558c121a82407cff5154e2a1c54f8a4313ea295454c468d94ca26f455389d91486286c50289e50d1a327c2928349068e22ec59a8c37101e412a6a7cfef1a9706f4545ca91150e2a7c5218a05151627d24c5ca43140a262c696c27d1a191a36521837b0d1910a627084290902410264dca91150e2a7c61b8a4b8c02254c64d49ef945e2a1a4f5c9eb13de292a2f8c7f10d0617c422a803c93df27bc53f4d1784ea08a41198330847308e40c9468d94ca28142e989e483c31a340f083d498f722b46364bb98fea05542a285f8962b09f477f4a9b890e3b242048d631dd9262e0de8bb892772a44543886718f62a4204fc461013d08961c887be813f027c1128b148e9302041524225927608943b187491aba2a445538f7113ea2a6450d89378ca2385a3a4c09f0e92027c2dd87631315089604f85bb0eca027c1128763061224ec49b8d17153634b249bc937013d2a6e04f82250ec60c2449d8d171536262e3b2898b09423c0a6a2ca05143609f45028a1b13ca350e16b8c609a5b367454dc7f304e61a0c642498b813e31ac49d8d17080e3cbc80a890c92771d9c04f85bb044a0e3c49d87630eca0bd404f8a69126e33b249dc09f044a0bd41c7898b0b763bdc6f98481086a15c42b380f30ec6165425684b1096a133449d87190fe609cc3418758844b027c1128b148e7b2a4454386010e7908961128a9b013d089611283150ec61d9c3b28c910ec61d943b38225013e35146764d2998a22672676c9e5140a2a1c4fa874514a532465438a5308023f5a112c09f044a2a6e29d8a9a844b1d8c553876704492d3681485708e7b193c58842258e7a284c3b282250ec61e4404f8c91169a14fc6ae8caf1486286c1bd827d05a6239c5a74b4d8f22027c5a685730b76345a5a6ca1313ca28145438a431436294c2a4808106f62d343d64c91813e1d262dd84268e7b1d8c548809f0e7a024411282f90ec61d9c2dd84271a8a1d9453d8749134a213c648473d8b762d2c28e8e03036215c407a873c9923290c4f28dff14091d2652187910ede15244f28a05150e294c54c87ad1bfe193c1b688510e920b1a11bc5150a2e130411b4c55828e2792595c64d18962cac6c4860109ae34cc62e852d08022c4482784490bc209042c081c300b6209260cc52f028e178439683b2943f0adc6da8a1e973f0cf429688df1286364c1d78b1b1d0a3b4a5b1c6011a19089604f8225162b16ec0cf4225813e08943b18b150a761d946ce49e78a5e279a58ac2250ec6027c3b28d9d153716ec78c4a2f953228145218a9f1f4a27d250ac52f1c9927de8178c0693c31af466b49cf93ee2a6c4b78fa490970b4c60c47b38a2a12a62608570846f1e342b842258ece08920cac237032912862038d2c86d71454260856686b308ec1b542258eca28fc04f82250ec629ec5438fed14862a4450289bd154e27644e68a9f1fba27d4300864d198a2a2c35d8d4513ca020429784a114a6027c78185bb162908963b28a3f013e07041ac876314f61fe45438fed14862a4450289bd154e27644e68a9f13ca18043268cc501020b8429781470942294c4f38ced11be250c4bf89a505f236247a98f170b4609f41bd8d251562212c6ca82251a51128620084d71a921b1c36487b3123613ea1acc1c1147e02e418687630ff22a1c7f68a43152226f455389d9139a2a7c67686010c9a33145298a7b080214b426b8d490d8e1b243d9891b11f211240198edd09ed0cd619a8eec813f027c6a1420598aa1eb20c7c4a11aad027e3b38359013e1fcc7b4876315220d6404f87630eca1b2c18a8205031e29ea102c76314f61b2c1ac838f05ea0b2404882c7032e027c3b182050eca32bc4e78359013e1b2c1c782f5059202441638197040a33343b1871b0eca0e7c5438aa715323c442a4892512522cd44af8fdf081e19445298f7313ea2ba42548a370f062d8a4e7c5210c961a045cf42058ec62a443b18a7b013e28543b283590ec61b2c18a818f8a421fcc5028a87137a3f2430089e115d2294c10284010c9e24947eb89cf129e09cc34186eb031e189250ac3590d960e3c7c7804f00a21c2450a409f8ece118404f49e193b2286c1a589e4813f1d8c500876514f633341ac86cb062a2a445028a87137a2a9c7e489d9139a2a7c66281c514a6324450d834b13ca027c4fa868710ab28bc4f0409f813e3b321a5c27d1c6624944968b6f10aa0d2a648caa7071e0bd45c682c70122065c7888c9119b52f467718cea8513246c43b84f705120a1c70c4aff8dda2a62374c6e917a22bfa1acc76706b10cd62b183349a67194c7174d2986922b52692c37704b60eca671c4d719c503ae42e80ea99c73b4c39b43598eca0d6266ec77508423f0a0bfc81b104600d40bf81d699973b4c40b83b2813f1934290859f0c02324c21089511236249c4ae8c791726337446a816d0c76))) (q (ReplayFast.packedGroup 6 0xcbc3e98c6a81eb0024066800f01ea2bcc2b88717090a11dc3e9835886c71d943b383530012033438b8641087602dc78d81b317621f4c5c0801f0efa1dfc08c8cec86a703340048df30e2e10dc3204335819a065600487dd0b662e02067c8bd1095033600480cd032a033a196c4b1082d08de114820c819f08dc004833500120334067823702221d8c33286731fee130c2658d21100606e435c89890dd20e3c17a832d089908de3b18009046e19943388d9d0b62033211bc00902220332067c0cd0012033c0cac66b0221046e216811a82eb290c1bd8a1a82af14245064111898e132c32040cf8ec6002406684cb098e190433989450b763fdc067833502ad033e0048767019a131c26589450c82130c2d880cf1a42252c20384b31f260cbc6f940cf8b621b84067832f1be63e4c1f58d31041a3b02066c0cd0012044433587f10e1a139404687570e9e08d423a4111819a08dc0ca8009046e19cc338801f02ea03341e1876302221d943b3858508120d4c1018331071e2d746764237819a05d4004876302221d943b380131e36023451e81b30ace104c1b18cec82eb03342058175032b159c25c8f3682eb00242058673019a1d8c1e181110eca1d9c24084090406055c0ba8195046e0cc2205c009019a0f0c088876509021d8c78d81b302af06dc0ab43c3887634da1b1c4e106c5044600480cd09021d8c08883c30cca1b84067832f1be603d455a8571071e131420543c3801202342b385710b0a03d46f9843707de190425f83bd0eca105a1deca3d0fea15042318b95007504460048767019a12043b181110cca1b84067832f1be603d400486650ce61d8c3c087b3156a08de1b68237154e203c3b88a5e822303343b18ff500121d9c24085511e3602342b385710b0a03d46f983c3086e0fbc32086eb097e04442e28765082e15041de846289432544315829910ed0ef60da8039077912062428713100611d62048566884f081c36986b287873e6c69b43bd954e286c521837b0d1908de7fa8111945e3dc2066c009046e19ac0888427001e1c345ee8f1b176219040d981b702e612ec00f839b016e1d9c3f9875707860ef41dc878b066e03342a5442d94f614845324427801208dc335870d011a19042b88437201d0d661f58595041a048c7604335890a10b211bc76314020cd400483590eca08dc6358acf00123c6c0d98426885b1c4c585433582220024216838f066a1314046840b8982384219ac0090ec6159c2b883eb01e603d40298df3066a102c21b83ee86b300243b28358885b00243b187670eca0d6419a80f515e60fac6988e1e86b3128469043398dde1af4301819f8d3e28ac3d6411182221d8c55a80090cd61c3478d808d0c8210dc25d8df3036605cc67e833901e6067c3f983530a0e1d3a0cfc66b1a2e330c3b383588237333c7e48a7b14ca290c50d8baf0a11044600481110ec62ad40cf876502360cd42168f1b0ce23672226c77b079d10b600984130ec633f40d98353095a109e6ce836388623d6219ac0091be631ac197c437156d08de3388b7483c310b45ba419f8222002457981151be6067c2b341b1950e2a7c50d89f520b628120cfc4c5011a11dc2608c2f0ce60d4c75a864882231d9400481110ce210c45d884bf033e1d8c55a81b100262c1c2098f58836331ac255419f80120444338808d0acd055e5538a1b1486333c1bd880e82231d9451f80090ec6044408d8b7482231d8c088411b9a42027c20341118eca00240888aa7147e29ca08ac4810acd044657987131d922f5c6f9409f8b163de456f858d1592081c19a408d898a1304320400988c2027c6ae8009022a16bc0cf4009813e00242d785371a6e02343fa85af06d613042c2840906a60d8c198838f08ea08da046c009013e14dc2d78f190012027c2d78d37083214dc18a87650ece1d8c04682370e32326c509408d813e00242d7853706d616246f08157011a1fc427285fc811b027c00485af1a6e130429b836b08120d8c28b87650ece1d8c04684c9058a1d2c11790491a9502363b185af1a6e10643b2876715363652004c09f0b62044404f87f50eca1d9c3b180090a822e5470384e10bea17f42b9840902aa358a004c11100120c543b287670ec6324408887650ece1d8c04f85c50aa217c449d4009813e16c417a838f013e1fd4486800902aa150c08d835307a1002617a838f013e1fd43b28767001224346818a3d02aa151404681e101ad044604f85b1065e0c543b287670ec6027c0d881111922044404f8765065e06c43b187f11aba1a0c7b88f1714a62994548827d0899044604f8765065e06c42138caf0fe204444f584e50eca1d9c3b18ced0f06151471a47839ee2294c53287410802148c65241b18d021e12088c09f065e1fc43b2868308521e14272898b01ea04443c185fb1696161420481b1082e09bc46c8756931715ac2b8840904de2f3a486c0090f060b22213c427065d1c6664884298fe21a0c22a432f813e16c43b187650ece2a2c1978aa7143632bc7fa8ccd13150cbe54587191b3e1d8c7fa87650ece357404f8a8908520cbc6a789ce865f027c3b1876509c215043438aa101ea0cbc522890d098206c42b3904908112a862b585710826130422d4a89813e1d8c3b28a8b0e32367c3b38ab51ae2352a522c4e10a821d9482083670ac63cdc22d49cf9526) (q (ReplayFast.packedGroup 6 0x14c075876706ca083a075c0f5001219cc075420f84f6083a112c00101ea02cc2df81130fbe0e5c3db84a90982072c3b382250166000407a80090b7e2d5400f85f319d9089617d82f919d9044e000829b001102ce3b18000815b22842874001954602b45188a79000216fc3578ce70f760db43ec8a41022602cc59680af0d4902ce357890d0f7502b62df80ad15460e543df8215098a2422056caa314f200042df8afd0ed2089454b8a850c062a742228b2d0a2a02b454789d114a214f405940ad881602b43c6878f0ad5111654e8225152e180c21d8a8f13a210bc52843c1919612aa08ac6630c81044e357839719cd02ce059878d15e615c43c784c5022502b621d8515165a1c5c57e80ad0a7a0454348864086432a3459c8a7e800316fc00083c114f21b2c71287110f7612146908803088a1ae454e8d690c9210642188a511546121435c81ef06da28c44708f710ed61e4c5208a4f140615b447b827f067a036419043c7966a2dbc1e384f6888b121458288030e8635a432143ed80ee33fa127c6f5049d0fae0b981b8878300042df82250e2a1214562857107d603cc2fb8052844b1c543dd8485158a40343c982070d6906fe227816f037d06464138823100a20bc0508ad28003000455140eb8e322b12000c5bf03220004365806d8fb20892000c191151e111454e80eb00da064436585bf042a11143b58a030dd6290455485510ed22a741ca8a8f152e298c53c89d713723f543a58a85000210f435e8fa504b602fc4f98731123a2144459897f142a25744f189bf05ee065c783406d8b7e01b457e8a9c80db01b4804902a80db06445318a19152e3f54554806d117624944ad897d20562a5c5478a79001629044eb89cb137209f41e08921116e363407586ed0d1a2dac0e38ab10e5e1afc56a43c18e360f043b48aaa8783235413e800b0dda0fb41e0406d80da40aa1e0c6ed1caa0ad4001800519ba06a46e3895d12fe1a32036ca8f00da03ae3268f7080db2cd454786ed1482298c53c89d7139626e47ea8aa900da24a44968c8712be230c3468abb16d633bc70e8d7707822ac2036ca63166a2aa453c88d50d960c547ea855100161da413e894f0e362a3c4eb89b9150a2ed463c8c21014201f440580eb00d91a3613086c10e610fb66258b5300160ddc55881070d7e24f2083cc4b16a61cc439781071da5093e0d48ee8832316fc0c882278fb22e020c8c5bf192a2a74127819114c62a5c3b48a85044e40aa12bcd3d12a63082113ca31148229e431985bf0aa2118c4f98f15044e0b4417089e30e2e095c1f68a51167e2d544aa80ab1be62c8c3518c2e844f290419e8a7904fe304c520833d14f2275c4e589b90e2e095c5718a51080e2cfc4a6895712a2232445b8227173d12060da8faa84af06d47cf424f832216fc12741918b7e064438b821483231da438b85bf192a2a74240829b03222514408868d150a0a3c1b68315155226e44e589d714f22a5c5208a1913e6180c35e82d919ae25fc4c389511236205c6108627020638a412b468d950a12040c889450d1a2a5a240c5bf192a120454e42579b220d3412b83ae89030a6c0c8894506da204453c8a9714822a1437886030d7a1dac4f9826314320b644e589b9140612046db88df12fe0d1c1a487b8928b19d45d845a180b611220c8c76b0b7e325454e85bf192a0a6c1b68aa90dc626e44e589d714f2298c54b8a4114a22a14501880f03222cfc8048b570b42255c2c0857f0b9a332a49dc1b31e3504563dd81151be606cc324890d898224263c78566822b0454196832e91b32a74408c98d13e50a6e2df829a8dc71b8c528480f94a2100454246a593c6050c815442b802210aa351c419149d10ae21580b2801716840054001951e2a7437689d7139626e418a8aab150a1af400085a115622f244be8d890e5e1cc41308ed30d46235440a896c80032aac5478a9d062a14047ea86a5166a2aac46a8000867f12e47d4405d80ba3b4c56a833f075d1ece19f8ad487db00441f686488f13180c65543ed87da3ab2014c02919511dee3bc88bd124e0ad4408850883232a5c54e8a850d7a290453c89d7139626e4554843d167e06444aa894f0afe16044a3897d09ae309c3bd85e08d4b1bb43048c930842275c4dc892512b614344df8091032e2be41678a1880032a7454286bd151e1bb44eb89b9129e259c5da8c7d18420004025882b1212227c0fe86a48323294454b8a9d14f2298c5208a851b2e064459f46a58d4a36644c84785836a3d8a0f3c03903cd1e0e385866d0c890c3e18781e48f030c1c697477f9532180c543477d85aa286222bc60b08ad12ae2558a048ef70504769474b952e2a7454286bd14a2298c54b8a79153a256454747198f860e5c0da84c10c891ba65288a9d0dc71964542468d93e629047d28a028b13259c54f8a991b7e2a1a256c8cb095728cc80d8a428903254431381831405118e4a48b31107111360a283b0849f1c5c12744178e162c0a107c20f2031102e2df8b808813253c26b8bde86c70444046857086b31c4c3714353836a3c6a19aca23141238cc4ed40f5819a002419a836306b20d4c2df80f486b30e540db87171e0e190c3c487bc86a703341a985bf06b10d8e06685bf066a033400480f506c61dec5c043598012199419a80f506b1101e3018a7486b3033400487171be6) (ReplayFast.packedGroup 6 0x1b5649d80090b761b541e189dc88eb11d43fa8335927600243398001019a1d8c15f8b4d06692776000876316e90cd64ee833488eb0c2449d80090ce6000406687630f160afc28f8475066a2d362dd843b011a2d3223ac67308e924ee0f0800f0ece00243398001019a1d8c3e28a011fea0c243a582bf007a07640f68475822219cc046847483b33d7c0ec447584da11d20f0c009127630bc0f080090ce6023400080cd0b623ab264cc2bf001130be00986731f36326432381b5185d07863b18001140224ec0048673019a07844ee8a010c8e06d419a4ca98efe28cc53e8a0492770024339893b1be5307e3b189978002367219acaa7199e3f244cb89a5124e0cd43bf89e51436307c5324c9b9cf20f5a64cc4390c81033e3b980ce81570e545d580aa96e309f41bd87c916e132462e08eea98ef27946ab8a7a98d709f44c149cf9232273a629c59b19d52c760d98b1c985f132c64c43978e2231141cb8a0b098e30ba626c27f10f1312e1c08b229893163c5a34c4786de2c8a52cc051009a164c52c4c4187921c247ff49398a5a24e2609c2711a4524e62ba893898170e046d6407580ea37ca5efc5b91c952f5e26586d497971f7c7794bb59f4a2b62483c1fd113e241c02b85a91b312ebe0aa87f707ad2eae26587bc96f733041af8f3e96d70a7427d444f82aa150c2ff42a79ce2398422782a692db228c4b64b65807e28625b0c35d16bb1fbc3ce492381360b744918c471b6918d631a8dcc96a73a7c2ac4b4b8f92320a5a4c65f1c6109de13b83d6815b02b443c4b39836a19bc78d4b339cc20a8c73882a705060d246d0447785be060c3288601129e2dbc5f186291cc20a8c24e83fb0eba11da596c6010c0e06b21fcc80107f22b520f3c68503cd2c8e1428d6f18812c2e35984c50d6d2c1e3898d2a960b34b45d64b0385e22e3257cc2630cb6073a579c60107f6100c00e895d0ede336c379887700561eac0b389a3134e23944b38c870ab21554625806b100a226c48184710d7a33dc5848bf7161921fe0b3864d0c0215ec2be821b104e3684443862910fe0a54579421b8c9a31e4364821a95e7059c43f827d05222f2c0d5424f8eee093a571c6f31cf9184e4a78b350c2526064c085d8939f1f3426b89ce95a709f46a145f38be62a42568c209066d077e3fb81de87770eec7c64acf88723a52295ca6313c614ac5284a1d8e2228741154ac593c614c45284abb8e263b1a55bc0530b2609b45cd41d9873a0f3c0ec8f1a956b0e741e84aa18a3a145c219854e953719bc13981e4951b26945dd4a8b89461ac2368c6d109d61d3a544c1b50cde19524e3c0810a62060c16a827d18c22cc44e34a7f861614fc3c54a758b6a1472539c5a514dd297e3f78b4707a1291621889a0861f2a1c32d89f483cf079c1874a3f845209da259c01300a212cc7a84a3585da29a2517c9ed163e22ba511c80107b613ea50ecd690d71057601c80af02ba3122509c7ab04a21eba507c66b0ce63752504c30716c107fe44c880101ca07fa4fec5b91e4927e62d2856493d71fd43c54397872e3c22433c8670c71276e48c8cb8939f051c29985e29317166c0f949898ebe0a04141880518a620cc37f8638930f0e3c1674279846a09e24c1c57516792566139868519c1252e450850c928b1dc445785a513f924f648d8fa09273313476f49298d062d22486c66b1b0922a62a088a892131f2460548e18b4a315a454c6811ab5220602682071b851b2e3c886cb14f5214620f8f4f1255204629a8b649007008c69a81e28f7f1abc27b47b98a7610cc33887b7822214523d9c2df04c6060c3b9837b175a09f462b89a516e206644a888b110ee0d1c1a48b930546181456847939c5a1eaa334c1b50cd23c6a3a5c7f50a822e523a1c59f0b3228740008a0e86830d043d9471994f61b4e553859b14dd1b2e26689e51486286c5538a6f028e14bc2cd8b7b1dbd1b062cf8bab170d1afe1cd83308d6b28d459989f88d5f294c2008a868d4b10043ff46119f92264a2fbcf0f018517ce5538cc50f55033e5d6837b019e26922dfc27d143516f666989f90f5916ce04d87790a5239222cac6c71dcd15b60da8b1c8ac71074559450787b6108a10dcb0f0e6225e410d81c310fd1336537857514f512ae2da8d40895316d47c3447796de239c5bb82a70506113e3fe83491045111630888e6881b2034479850d0a1232a40018424825b04b4206419383d607a41368192882f110427c41bf860e00e40df81ea88172a7454789bf152d00b6000802c86cb10c426e845e865f12fc26585fc853731dc286427b82c2090410d81ad11520992112c1970c89065626c818711022452075c6030d7a3f2c61a400180020654075420f85b6278a089c6d313061d42078c4e119e103ae55180010b6624e2059c1ef1aa902ae1ca87be80db1364397400180021f1403685bd0f761efc3578f6901ea0e44818406d80021f140758aa3015601b436540ab80021f14205406d815616fc03640ab81ea00043e28f69206100060008765000216fc00480ab0166105c2428d210a0e0d62055c0010eca02ac00080eb88160022055c113000200243db8b790002002405985bf18d60cbc3ed8acf01ea044c3ef83970f6e089461780eb099a37cc23b85630b2a04843b38075058a02ac322867319d903ae37080f50ad6159c6f9847701e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ec37f837d1d7128e626689a5123613e24fdccbf0a420fc42ec8a390a112446335865488b30b7c1b4c75b189d048e3388c26823f28f4185815507aa0f441b4823300a6048c08f85ff1376116400f48a98f8a1fd400a441594e629921f4c7672049032620a85410d021fc43c584ed07d224442fa80c918490fa64fd85410d021fc43c5841509da1d9420983e9115203241978f9093f710542a086810fe21e2c27689fb1afa032426385fc882b13b43f886810a8200ec454846507d234bc3b284149453325c2aa469b8a6225ba332caff0cca1f746af466594521a6c3328d958dd62ec2514cd9d1b56365400087631ff21d945328a7b14a629bc5768a29150d36ae34d8aff0cca1bac3b18daa8fa7131c3e94dab954e367e3ef8be18c82131c5f04d9d8cca1a6c3758d97887619026cac76315fe2a9a4b7c0810d491a6e34d8aff08c225ba6c8c7df1c792bfe57f869a9ae3245c5d388ae95ff1bbc3b18a9895271dc45e88b1f013119963b1866500022a4a332ca9915fe19947f786731ae229bc543877f13ea294c82c87dd03b229ea549d059153125be4b78a929ae319c457fca9115fe2a7a6b7ccc51521146e0578eab0412146c2658d6389861ae26adc3fb0c5135663778dbe98a319d45f4498b9316314466d4d4f8cea2e2a62fc5c10f751bd637a8ab091a706844698c5e9a971de475b4b458c0210045a28c4c9a870cf42e947dd88c21f7469bc5b91701157e3cf855e9a6319cc5c5499f9876267c1274d0b86fe342a697c04f09d612c47be4d2189ca111268ec77704fa2d7c58a4d178c4613f23f0c7e11cb534263b88d08858b0b1432446458cde06d43224cf185f60d8a222c7e31ead00c601885f6850f0a1c2224ce78e1a1d4a671c5431d1933862d58ed899a713344974ccd8cda138c3a74ccb801e00446de4cc788761452661c5b91e8932a61378f40983b17642ee84991839127e4118595030a18b224bc049093e125c1fc8d8720c5322629c84aa86d7161c2d7836a990b14e45564c7b8fc631e63838f230f7531563828655022635a2619c66f04e612e43a94c2f8b520dfc3d74a0982aa1fdc5044ac196fe132c5604c278e1a2ec260fce6707260e5a4f5c2f513d5306604a807b177313ec78780c093ab15143fa8bb902aa275208cc53f0231302e2cd85750c9a1f1c4c589a512362bcc27b4bfd922e13e25fdc52317f52fae122882e97b714b432c84010d92098477c897d184d060632c86c9030229824acc27309da1a144ac875917af1b3c36d86df16d22f6c26581de97a30dfc6634bcf8dee0df43d64bc98a7e02bc28c84c71a812e7e2cb851320661eaa5c6c1730d65057617b853d02b92dd6141807d054527f63eb89fc96e322240d643f9839a189c312817d07f12d364588178969314e46a045f78bee13e2576ca7b09ae2a7a0c8c77903212b8e3e68b9e805700ac6ac460d8f96183256dc7cd19c5086e024821a93131d744c44ac78c9a2f2208cc335023129563e68c1882371e7c08d4a378ee62c12503c7c7140d1b0629086c0943f0b4c5b844179552105a102c773040928763b78bd090cf1dcc50f47758c02219a22bc77508ad274630189d094231dcc6194a0d84fa2b1a4eec7632085265e3e48a5493171dbc57145898e2216224a5c285181524ee3bb8aec91d71f2c4c5400b8ef2002a46bc7cd169123063268c78849f1dc473e40f98c9a093a077c0ef1be502c60588df2810f021c6f9406180c237ca008c01101f1003e00780f8816b003c05a40b7801e02da28dc42f0a7a146a42ac57517d517ce7f686d30be51d0e5378a1b207a279453288c1013614942d2894a8dab054c56d417582ea2a9a308c0770122034a2f8ca7b18aa290a2f7ca6514f6166453745e7890a2aea254c7131761027e29a84a880e70e3c6f6803f06aa0f3c1e88d1d147e08a40298b8d1dee01cc1068e9b0dae027c7234589845e287208cc0af05f6007c46b87670231152e2d28b1713d912b60488ef088eb068416a86511911115613e818310ea31ea1e0c27d030623aa1b1c5470ce21e2a19ac53f08762ab213cc43b0c8e04441628db083c31a6c54e41d98aea100432e8bfc839707b469a82790d6e130419f40d18472348a066ca110e862832038c00900e2033437580d0819b002433981d900e20f0c0008d5f057e1d9c67a8335019a1d8c256842903c103463398bb080e3002433984751716000406680090ce6076419a8071183e1d9c3b1800117ba0d8c06c83c080e319cc186854508aa16c404683630ace072c03885ef01a10f063c88aa7199e1ad41e089a30c2111d600486eb0e1a11d2256c791199e32a223ac009057e0cd40ec80090ce600040668c1f08aa357c0f0c0010d6a1d8c7fa8d5d03c2333c2de89a30b1212b423380d90ae2179c2b743c397ae2dfa19ac0090ce6076451e876310aa1d8c0ec8335001219cc51e8996866b00243398a3d061a1fcc139854a83b3002433987630ece076419a83090fe609cc1e184750e96152e51b8c85179e159a23ace6b0be2152a1e1c0090ce62f7219ac009066a07643398bdd00110cd63b183c30012000406682bf06690f0e0008aa683b3002400080cd0ec6076436a82bf1abe0cd64f2877f1466299452186e7143507862d783c283b307840078767001200040668475066a0c2433987f50e9600f415f81d903d9) (ReplayFast.packedGroup 6 0x3d6a086c13513ae0432419c13513ae2b320bdc9d7026a05ea417c9d7026a34ea415c9d71aed20a64eb8d7e839b04d40e6482793ae04d46d7482393ae04d4482471d826a1c7240cc13513ae37420e3c135038d202609a8808800f04d40034807826a201a400c135100120364eb81351441201609a88048ffb04d43fe480b826a275c55847d3826a275c41947b793ae04d44174787826a275c406477d826a275c4144057826a275c02b475793ae202a35ac9d71055012e4eb804a8bf3275c41345b993ae2b52294c9d71045144609a89d717ed13a64eb8af48953148460544a788522ba4064449d8e0a1aca241ca870efe1abc31442ef950a2a3c3008a8f146229044f982ef143111d653b887508b7277c51843e38d0a116a1dfcaa514622a3c5428a190c0228421b5c675095108e63f18c90846b0c8c19481011bed08be1eb823504ed087e3f285b70bf1086645782af13d907fe0aa8ce283a319d4219853d0f6d058633983be826b272c3b189cc8253275c2848ba9124a15ec4a78b3516de0432084c6f913ee0f840cf402d8d9e1d8c3f6876b14063dc4094802d02121e7409a84a71b0504d63678d8302521d8c54786cf0fda1dac5018f71005a042463d8fe1154a1e742b9860108ce04d46ba81611982014c53c81170b36155449988a310ee313413e8b65146105863678f71025200b41388a5909da24a209ac7ed0d9e1d8c3b58a031ee204a401681091f5a1e72094c6cf0e0a1ac43f68763045e30cc4f986b314a23dc43b58a03098219243a2817313c606e424184b91f8e2e5c7c08d68805b1d8c52887ed0d9e04a43ce8135005a304c56f41358ec61b3c3f68a51025231ec7f0879d0ed6280c09a827d04fe28645188f95071e045c67485b91996390209ac57314a22a3c32784010c0221d445c894d0a3e2b14291852d0c52298c53c818306d6163c2c88ab713e504a63b18401151e18043b58a0306aa28c413f8161025204d47f0827310ea27cc4a68c6882c31d8c1aa8a31168e415c367876b140609fc2008a8f0c0213ac53c84410a5a31ec7f088b8826b275c3b1835514622d1c82b8d750d9e1dac501827f09160cec547864f0802180434989b9139604a47ff8aa51fc21bac4e188750ec2256c4a688cf0c6e18e4314841d02c2061434c81ff1bf60c92084cb470d9e1d8c2748769150a08bc547810913e61a1474741098c661d8c0948fe1154a0d54518827f0472060c328810910ea2e62094c6cf18f504260c18239087a1d8c5a38355146209fc245833b0d261dbc0848a6310ea22b414f877d168e13a43b18355146209fc19d86cf03920a944f180770a7a31040e8410993ae1d8c518876f0ca2060c319827f13721c6c2808995025221d44e188cd1aea2534456892512b61694084862717420724152863b1a9a13cc03e82190a1a0c8c09a80288213275c0d085a50ede194413e82d503060f0443c88e710ea205445088a3111a22ec4568e3308ea073c785829f054600d410f810909ea1272184c6851d6108be3f6822e84731fb43b186010c062a3c54b822f8cda27620abcddd014235c2066c6730952046c33980cd0e0a1fcc6c2827309761d5a066c15702360c2411c86730eca033451e87f50f16147c15f87631aba286c53286af13ca20646b541578472072c3b18d5f02ae03d420a41578ce63c6c0d98713011a08ba066c2390ec6072c7e48763039628046af82bf0472333c33980cd0dd6190420c81570f5e1d942888e4482af08e44ff81cb057e333c3b187651abe2694493815707c607dc288c0f51b2d0f8e1c08a650d8229ea066c9d70ec628044ff8ccf1aba1d9428880f503ee03344d289a31236249c72289bd139a286c7b88a6514f629f47e48a5316ee1b0428688d507c62bb405087fd153e19642ca8c74819b2b0c06687aa8a2328044ff8a57099a1eac4d2891b0f7d08e621d86730471046e339811b04731c4c320411b8ec6072c15f87671aba357c08d843b199e08e407a81750e8508e60fb86b51486286c4f28d4314c9046e20c82bf039619cc3898643032e08e4214843b0ec6046c6af42398ec6357c7fa8a9f0876333c3b18d5d047203d40fb86b5196e275c4de89cd1486286c7b88a65067a0b4c6238787141a315c0e6825b1da908e65378a431436299413e82d311c1072e33987111b3e34c43208643083206cc56b85290a220c343e987650ece36ac0e5802304721aca6d5c0010fba365e4ff84cd14ca17bc50d87790d5e30fa3e9c7db17c1144633987110a5234c43218ad7032e190420c87dd00021f4c5328a7b14de286c28889748fa719cc388852913c914462cc85108a531f4c32045118a52144256bc7111b2d072e01c81ca8c7b275c00b863d006d009e4eb8017004e2b5a3f0c70f0fc1367607780528b730bc40398355178912d60c38628888b13ac3fb85b90bf612d42224bd5810214c45ea49d98e0a1b3c35884b90e9d275e4eb876313b12aee3898648845f08bc55d4d7d84860992697ca6f1a122992494c7091fc905be136805281a30c243f982730d0624a43b381ed02de034254dd0271fc20bc40da8a9a984f02c403a4c258e121aca559c7e51e4d23a64e589b9156510163378eb087bf0f7c2aa8509091e30ac20288e90849127640d881d10ae2b54249849d1c1e13f21eec3dd08e121562ce885495ff181c145887494e7)) (q (ReplayFast.packedGroup 6 0x283c500839d023d19ce3b28a8703060b5413e8a530cba03f455387730d5e0cf44a48c4f1d2222b43bf88df159610fc7858a9f032e2442299c5330295072e53d84cd13b6072a15cca1b0eca1abc07e8a87154e2a4433989f51aba0684300877305aa312c15c467394a619cc2918a650a5a29ec07e8765150e2a4430082db154e286c3b98429153e357413e88e712b624ac20c8e948ce70b6c50d867313ea357407e8009183a1d945438a910c022a9c3b986af14a626f413e878511ce32ec43a895b099a15ec4a684290e7a2a7c0c2817d12561074671467381fa1d945438a910c022a9c50d87730d5e07040d08767140a3f5c16a8c4a85b71d943578a1b13ca294c29882db0ccb25d407e8aa70ee6020413e878485b70b6c6ae46598dee067410242db943627945298765150e271c4fa82db0787033403842db8eca2a1c5298a1b13ca271c4fa867304fa0204147865914860b6c07e81750a622a9c3b986af0e8613ec48b8b35159621d45a78db90efe0f0c7fa465994a614c407e8aa70ee61d943578a870cee2a7c32c86651aba020413e8785019a1dfc7f78cb48f0b1d945438a910c02242a332ca530eca199454346778eca2a1c73586658ece27d44e38a048cbf272c29445ef8f6e404a2d9caa70ee62a446b7860111a514ce3be887088c30414025c4d900962452221cd41155a165c20c8c6f0f550f0e0cb8654839729ec26686d318b903f607e846083731ddc326895b172233bc4008ae481fb110c32f81b900021f741e187670a8e28143b284cd0a661e140e58a1b0efe09f45608a7b000217bc53280fd10ee239c43c8943124a20544fd45338eca06e43b385330fbe1f6c32f85b30e222ec21e1c76713ca281429987df1486110c32f81b90fba29ec00083c3099a17bc6d48a648a67110c0dc87dd14f600043dc84cd0bde299433289e50a66286c3b38a051b521efc52146658cbe06e467a876506c61d9c5f0830b0e221c2c2d945338fba19dc53d44438cbe06e43ee8a7b000230743e2844313ea33d43b389e5140a13346ab8917174e118415f83c30a65110e23087c50886286c3b381c103721f7400087b9099a33c461b8b35128219943dfc7171b2119963ee80010f8a06e43dc85ef085a13343328a7a88871f1432f81b908862a443df836317c20c2c3858b648f7f06e43dc8a650fba00042f784cd14f6279433bcaeb12e919965b285f1174a32da32fc1b90ce211822d9cb650cca27ba0dcc1b908c21f6c335870b17c106e622181b9152114ce50d85b314c906e654f8a5303721d9454386590fba29ec4f2853315da000426687bf0d5e247457888fb167e362c54c81cb13e906e654f8a530fba29ec00081b914861334296844315221d9454387bf123a2bc447d8b3f149e2a6420c86770e222f2c63d44438c6611820dcc4610fba29ec54f87cd14a606e44fa876503962a1c54c8665080d06e652987dd14f614b400084cd153e1f345768c1d0382197c69d8dd914ca0cd43b28a870f7e1abc48e8af1190e23ec59f8c9d11ae110c54c86bb0dd610641158b8d037134ee4a1891b0eca1efa5a0c40116822982698c8991015338e03e808315992dc64048b70999f000460e4a3b947611224b8c9710845332e0f4823103d532de336870b1f2131ee261858898eb13947f24c698cd61c143a84c458fea05547904bc18a5a368a351c6a317812b6e48d892715b531067aa87ac97a70e1c5e94c338222311260ecd7514dd102632f86bd081220e25fcc9b91406313443988a312d6155441885110ab21a8407186f1156d2fde54786010726170423a8aa9129a245c6ee830297d7311473383910986131c2c4425382ce05ac1294ba98fa6221c0d54b5d968e2d725cccb471f992bd60fc81f5156d25c647887d288e32bd423846cd8d6a25c43664b9786e62ada5b3c95d08152d967fa87dd1ff1260626b898118512cce3e38c7495eb24044054ae38282277a512c66514492b563b782cb0592065c56a40df91e623bc460817d0096037c40047c18fc60e4c3e0445194f2298c2288599000229b256fc831156d22564f9889514312b6e4a389fa95af201c42e444d8692113256ac36d02692b363fe852893af1edc2944135a07e3ba2094c135025123a64eb88e8892f04d44eb8496893f275c24f4ac7826a275c60e46f5826a275c37a4ab793ae04d47bb43f993ae04d41fc4ab193ae04d45f5438b826a275c1c54907826a275c483421b93ae086a511c13514450d064eb834090ff04d44eb887e8b2b275c2ca4613826a275c30942a793ae04d41534477826a275c23b4563826a275c2b14aa593ae04d45994793826a275c3c9498993ae04d44c4470393ae04d4381440d826a275c2064a7d826a275c6d047b393ae04d43d94a5993ae2b1a0c8c13513ae064202ec13500b90f1e4eb8135078d041e09a810694af04d44eb8ae28697275c1a54a2793ae3952014c9d70051288609a89d715b500ae4eb802a904b275c4124a1593ae3532306c13513ae18320bfc9d702fd27de4eb8a2693cf275c4f34289826a0a224efc13513ae3b4a03cc9d7026a01e22c1c9d70b050c0e4eb8135060527664eb8a1489b704d44eb84da8b5b275c09a85ac8d3304d44eb8698939b04d46e049cb826a275c7c1492993ae04d45b342b993ae04d415c4905826a275c5fc434d93ae0d32470c9d7026a) (q (ReplayFast.packedGroup 6 0x30744d2891b02262a9c20a80bd124e34bc20c89a9128e269c643895116ca290c54f8071087a26f405d85b90d92098408c8a910ce2000c21288ed121e047c66b873513ea13642e285750bba1fe467a85f0823f1bac320400381fa2a9c4938d2f123629943b88765150e26f4001800507f6181408f8a2281771d945438a6501fa30744d2891b02262a9c20a80bd124e34bc4d38c8712a22d943b88a9f00e210f447780bb0d92046421283fb0c0a13ec08fc4a112e9046654f8aa7137a331410d898a8227100c59240bd934623944d2891b0afa13e407f8558817723bc53280fd183a2a9c4d28927115e024469789ab102e269c5b28a43082a1dc454f8765150e26f429480bb13ca044c50d81750142028c4e689df142221dc582834d055a0eba05dc52912361dc4549809513be202c4e686f706fa21dc1298a7d09f602f405d83b28227254407e8a9f00e210f43b28a8705f6044c5488425057e1d9c1fd86050e820c3c3144113953e2a9c662864d15a901c63b3807081ab30bc509880a81a31dc427b8917165e2e9c4718c2f142622bc2ac8067005101c6502807101a21d945438119003e1d0408f8bc9022603543b286af14a62a1c07e8aa714ca10543b88523027a13344978c3f15221064486413d94a6148c03880d105f603f406a8c1d0eca1abc55385450fe204f43c5866b0e79047e3b28a8714a627d432e801f00e2034417d80fd01aa30743578aa7137a2a7c0e58545023e0cd45328523027a2e4c31483f50302181c6718e6309f60b7c48b8a43174e055463288ae827b25340b08954823f034407e8765150e294c06a8c1d039615144fa865d00e22a9c5488d6f0c0227e408f411980e2034407e80d5183a294c3b28a87154e0afc54886010c9e04646b781cb13f2151408fc4ab14c9046606880d500e2294c3b28a8701fa10a453d84cd0da624bc5e48a6481a303f403887650d5e294c5438aa7137a279401e85310ece28146768745010213ec48b891d12422c4c5788817057e3fb454887850e7a18043278b4505020a0c0bb8185052a0a445198119032e336c5c78639153e107437f80d11002158c52188a7027a0dfc13383ac82330be416381e903c63b141b6868304aa290c5b283ae82271d9408f81130eca1dfc07e80d5183a2a1c529811f13ea197415c8a91154e15244fc8a65023201c215cc11f00e21d943b38ced05720cd453242b994a6148c03882fb0eca2a1c08f89f50cba007c3bf80fd01aa30743578aa7140a1d046d18483099a25344aa854502c32e9c40a88af0c2213ea08fc071057e01c417c87650efe03f406a8c1d14a62a1c5538a910a92193c4fc8a65023e14fc0578d410b2e2b5208fca530eca2a1c548864f01fa2a9c2a48fed0ece281403882f90efe1abc4f2803d0a62020434d84fb1fde245c48e868316262bc477483050e79044e3b38cec81ab01c452980fd0eca2a1c553800901ea07dc3b38a0504fe32644fa87410cba03542418957116e044c19a89e505c63182089ca650ee219ca06ac765150e294c07e8071193227d432e87670e8203d40fb8a0504fe00243578aa701aa290c54a82df067a252474888b3119a237c5788323087e361c0f78a9f0d76127206ac00901aa044c33580710eca32643b38ced13aa16141ac41138eca01c464c8767147a33b206ac00901fa1d940388c990ece03d40fb8aa719da0cd45328771002a1f14500866b0e0a195408981b70bcd01c63b38a1b02c203d40fb82850012035408f85450eca2a1c529807113ea197407e8aa70ee61d0400a86730f8a2804382866b18aa369a0b0c0d5023e151407e853f1f9229943b28a8714a601c44fa865d154e286c3b984cd1b2e24bc20c8a9103961d9c3358a050e82361413e8672823f1d945438a53143601c44fa89e5138e3572038ca530eca2a1c07e8071007a058408f86cb01a2072e0e58a9e823f047c0d8c7650785058608f807101aa147c3b286af0a6e05841e18a6e82c3279450d8a65013603f455388af124a2cd43b3904a823f01c44f280d50a3e286c3b286af0cc901c606a8a530eca2a1c07e85450a7e29947e4807115220024669407181aa151428f87650d5e03f45538a1b0ee61d9c502827d019a1d94038877f099a22e206ac0fd154e286c3b987650d5e294c54382db057203544fa81610ece2814066827d153201c43bf8c1d10ea253459f8a9f1cd61fc4521893914f5035615c80fd154e286c3b987650d5e294c54389bd0cba357413e82d50306047c07a8c1d01aa290c0ba893914f619cc0d88a9f16ca098c3d98659143e10542d4834706922d3c405894f172616e20d8c7f10cd619540cb81b08ce71dfc668848283631d94543818305aa09f407e8aa70ee636e445d88bf129e239c4098d870efe073c35d825518d1035615c82db061603543f9866b0f15035607e811f01ea1d9450d82db150e294c0e0801f1aba060c16a827d051e0ae45538773153e06c454c8673032e03540e5ca0103950356185827d1376055403b80d5054602446794673953e03f45298765150e19cc0e5830b0eca2a1c0c181c1003e294c07e8aa71376055403b80d51cc60a8c29188ad14ca2cbc5cf8cc68ce70c2c0e0801f14a61d9454380fd140226ec03b8e630a462c1c532411f9aba070415c82db01fa2a9c50d877303ee19cc521830b03ee0a3c454878b0cd6) (ReplayFast.packedGroup 6 0x40c45518a4114f22a3c7ea892f0c020f0c499855508ce0d6454b86cf0e0e1ac21acc93312860ef4185837306b10f0e8308aa2877b18044dc893312d2203418585590aaa1444146828b01c611b434c88e90d8a1bec35043639546290419e902a86b31f341d483710bde176a1a6c3250646203407080e301ca07d40fc81fb0b9e206219ac1a906ee0ad200dc5350669005e00b801b03ad087e29c8155043d0cd6219866d185a2b3c0588518863738dc547430f939a18a2186c05711550c2e235857b0aa90c161838d26860313b474682fb9bbe330217cc27317350bd658f8d0885b71dbc61787b685ab201448142bf8d663cd43aa42b9854622b445a8875102a186c27e42b3880219744c842ad84fa0dec1698b4e852b238c2ac417b8a420b5413e84570c02060c47388730ec221d445c888d124a256c57888b7122e100c0058b7511aa05ea148c43b058a14720e5c65d178106c63b78a0682eb019407f80e681d303a40b0c859101504d659788e31c1504a63bb8cba824715d44e78cb8823f1d8c001411b84fe34345a540fd851a0c6c40087b50b52202a064c96510ea1a7c350828b00e311b423581f51599004e402889a80131494491834a800701c400481230005002603880030d021d945438a910c02004c25384ed0a8227943b38d5d0102002473589eb077a27d43a08a1b08320c02004c013000601c43f88d5d0ece1504340878b094e03f40048765150e2a443008fed154e290c06482f9143605d413e874311ce22ec42581198122027a009c975023210b4532800901fa29ec36984cd183a1d945438a910c023fb403880030d022a9c147811b13ea1d043288ca507f6047c5748a431cbe2c1405d801314363c445c382fb1ca5047e53d89bd13ca31dc0c7891716262e9c04c8988823704645328009099a29ec07e8c1d0eca2a1c54886011fda01c4553811b0f8a1e4467a89e518ee38540c78917143609fc5d38a331e220244581411b838204642168a65001203f453d86d3099a30743b28a87152218047f6807100061a0438d843d154e02ec0098f11170e024408d8a1b160a38cc7b9411b86da224208cc00901fa29ec36984cd0eca2a1c54886011fda000c0388aa70a76357408f811b1cd6290c6d28b050232279208fcd5d00e214ec00484cd14f603f43b28a87152218047f680030d021f143c88a7f0f16279417a85bf031d046e4fa8d5d051e002407e8a7b0da613343b28a87152218047f6800300e22a9c800811b10ee063c4db89a513ca2a643d78ae902ea0bec28d411b8eca2a1c6ae81831522194400480fd14f61b4c2668c1d1fda2a9c4de811b122e24745978b1311c62bc43d785591bea04c41fd8988823731dc13e81199792286a001c0710eca2a1c07e8aa7153e000c08c8a7b14021ee454880090be61c6408d864d183a13344d289f50ece1d044a88af31be9046e3b38a050236286c13e80fd154e1dcc08c8a0114f61d945438a9100122d8c2f9411b80061d9c50280fd0232280453d8c99057e13342f98bc915c231da08cc071000614ec086c5b51e3103d630088e710ea256c4d188ad19b62f3c6178e71175103364ad897d134618ec3d587ad0b520e2c3db8cd704c6243c61e400380e21d9454380fd154e2994001800901ea19c40fb80cd0a8204343e28ff50ece2e543c58a3d13d61d0416889e5143635145a8894a821b000c07a80fd154e29943b883e903620022066c00301ea07dc00480fd154e29943b8876514023f240868a1b14221dfc5008767019a0052086c0f519321d9c2af40139352251c4d280fd154e1dc4038811b0bba151c4e289e4800703f45538a650ee22a7c0388765150e307420a800300261a1c3a58a7b099a10b45008c0b15220afc50d80bb1a5e38cc20c89e5023e151c08d87aa81771dc44928927166a269427b84f907f61e4a009c00301fa2a9c20a8c1d14ca2a7c3b28a8713ea1d9c1878a0501762794292808105c6004c5488d6f0232286c17a8ad5012222bc492894f166a2dbc5c9810c82330b8c04d827d0b65004e03880fd0ece281405d89e5010227d43b28a87183a299454f830f0a4a2a9c20a877105c604a420c803b000619c408f8119140215044f58ea90026371208cca650a4a03f45538415183a1dc403887ab128a28e404d854113d6286a05dc07101fa000c5538415183a29943b8830b0a8e02ec08c867106c628f43e28a7b099a046c6ca824e8237269456d89a882330c2c54f8765061e03f45538771150e2a446b7898b026a1f14500836d02aa31144c783d48177000c185807101fa1d9c60e8aa714ca1dc454f8765150e065c05d87c50fea409453d842d1d8a302c50d8a910ce2191c32184190dd61b0415989448177065c0388003061603f43b38a0513ea2a9c20a8a650ee21d945438363152235bc30081a114360b1c762836d20ca07da001c0fd154e30745328a9f00e21d9454389bd14862d9405d89a51346000c4a8895d0a3e14944f281191522262c49581970832046c4fa87670e82281409ecdf509e611da08dc6870ece00e418681e91996266c754411981fa2a9c20a8a4316ca299405d89a5111e1dc43b28767140a046415f811b14361dfc582411980e21d9c502867114862a7c3b28a8713ea1d0416f8af9032e3c6a05dcb6501fa30745538071049e1bac5bc8d6e80071d945438a6501fa)))) (q (q (ReplayFast.packedGroup 6 0x3dbc6758a2b1611033e0f08abf063634cc37d4067876e20640fb81e1157e2b6439a8f1713320cf40678c57134626ac46588170efe0c8c22683af00ce084c0b288fe90570cf4225411f823e3462000c11f00010d3608f834c8583047c1604819823e4112407c11f1129203608f88d888a3047c2284475823e11d23fdc11f1535116e08f845a8ff3047c55047f5823e23a21dfc11f077d1fce08f8e4e8fe3047c5df46e9823e1ba23efc11f15cd14ae08f852a8fbb047c56247db823e40e20f3c11f03cd102e08f840a8f9f047c40746e3823e1b8a3e6c11f13291f0e08f8a768823047c20847bf823e27c22a6c11f0a991ee608f8ff28f27047c8134791823e40223c5c11f16ad1e1608f8fe08f07047c7fd477f823e408a3bcc11f1a711d9e08f904c8ecb047c7134763823e41423a6c11f1fcd1d2e08f8fbc8e8f047c7ea4743823e3c520eec11f03b91d0608f8a6a8e7b047c4c6473b823e2fb2189c11f06251cd608f8a408e33047c3fd4707823e2a5a188c11f06211bee08f8a508da7047c53146cb823e2aa22a7c11f0a9d1abe08f89e28d13047c3444691823e1a42345c11f0d151a3e08f868e8d0f047c55546839a16284c3db4681942600a233ec50d00d237ac43c88a30ab10bbe08f8a7705dd19de08f8aa30d9e1c1c7918afa832318143038190841f047c50c820f148119ce08f8a1914c628c462189e28ce3047c5318a511e3a2a12335c95117c5199608f8b668cb31acc1f486b08cab047c4dc8a31152e0394070846a84f70a146b941c3838609ea30dc5c1044d11c63e38c5c88af115c3bc85750c0216fc4738879125222e405182b112b6228c20180f9137e11c42aa461187263c222f9c41f195517c60a28ae28bcf1a8457a869e8523170438b82910f8514ce46f89a5020a0ecc6178532888f106422345419a6207f21f2c3eb0d710b4e13e82d3175a033c5828c57134a268c5948169116223942ac855500ce04bc1f2880510b605d42a080e68b7f2e1428642f585ea27b22d9c76f01a9161613f80e310ee28b22afc14106fe0ec22a4c46707e212da2a3c9df05a60ed4692834713ad11ae236846b159908f6137823c8a8b1bc44bb454186920a8229fc33b1ef20ed424581450a5114ee2dc8ebc8a6f20ac14188e68a6306ac0b28005182d0b5616a846e8a370a0c40244cd836a2c1a255c7ed07222eac72544a78fb23c9a07bc42b01ed12862748ef0893b272c561408587261f64042448389da14d408e44418066200440e443f83062be2216c73b17ad10a63fb8d1b16b9105e6da8097012613a220ac7f7082a2d1c2c784eb0dba17ec1e48754882b1fdc1fa841516d21d1c683441589d61fdc6fc8b5d0e9a19f21fac7f705f61e740ef8b6887d3081c23c8f4d1b390f6e2578a8a82df1fbc5a38a5f079e054c0b743c38fde1e742fd815315910b161628a74877b1f9469b43a989ce113a1cbc273175d0e361bc880a86e7388c3e941338fae02aa074c33d04fe237c46e88b111960a84191901b049604cc03280ff01d10d6645282668687096c1a1400380062a8a1a1c0570719088630086f30cb626944d38951111e2574643862903ae24ac39b83f1005e31ca0d1c40307f6253c23b88c119c502165d58bcc80f321dc406400180020d341c88a3107261f1453c8079152e3c9c5f587151f7a2a3c0428aa30ed21dac7b88ad908822aa455587bb0c02313479188150d7623545fb4085869a01e454b802d154501e63e280790e3632441a1800114da298c1a683931f7a11441c88a3108b628641b68a791372110455488e70ec221e443b8cab11722494451880d07b61434005830b106214440508085107e21043db87fd0eae068c1108860810b0d341c98a1900023ef41c8845b14620db43cf839f010a26c43e743438d2618245df8a8f1702198c0884085955211045368a6308a229e44dc88e710f221dc6218925102a228c406850d082e0c2c41880a10eae0d0c04240798d260004536834d072228c41c9845b06da1f1453c89b9153a2a8c3b4876b1ee22b642208bbf0d7a01e45c08b830b2e3ef45fc88770686203203cca9d0d7a1a4c5df8a3108b62a3c53b84751556253448b8cb31182189c03c8bf90b9e13e2160cbb705810d364f8800120622a8c3e28a7908820d34648845115520d641b68395077a1dac0008a6d152e3ef450c8a410f8a280c822827d072e325425e84c706e62efc47388b91176203c15a81970f050e5e7ea8a8f14c61f344dc860904be24a44ca8cab12820ea41bb83791266107c2ed87b70616404a1acd0310f8a27c438787bc869b27c48188aa314821f1451883591f8a280c19e839707d22a5c1e1834d0c122a3a1f4c70718bd0d36551903113e20d647e28a411462280c19e8a1906de116c0008a6d088229e44dc8a97078629dc23a876110ee245c467834c87872a5c5188a4114320dbc22d800114da110453c89b9192a165c7b8880d1bd2246c65c8a50872f0f0c0008a6d14623ef422d887708a2298c5208a1906de110453c89b9208a280c19e8929151e20341cb8a9687870ef45248bbe877b1b3c63c435993e240c43e28c9106b23dc21b9c70b0cc62a0a1acc9f1000211048188aa30f8a29e430a8359183e32541b18bbf13e612f465b8a51039640aa1b1cc950e16131c322435994620d8c4f8800114da2aa42208a6308a2) (q (ReplayFast.packedGroup 6 0x41741918bef06761abc3ce857312c1049e37e86eb0c062ca445688b5119241744a3832306521e8419d833d068a1cd42dc87ed1316202c3ce8d61024e15cc2ef81cb0a750e0e6e9899a84d301d44158d810d8a1b0c35d826910260e0c6c086031e6226342b98795129a245c45687fb933226543fd887109a235844cdcd650df5265630a86af0fb6264e04084fb17de1f3c2b68d608f2b2cbc46487b106461f143ca498d8c063cc43198abf12c21abc6ab891712422cbc4b288c9116e1ec4580899917de1f142338d610e8609cc4c643838c062afc5948575070625843578fa1122e248459788b70f6226645f787c51ac22316337886384e6348a409c3750e6a0db41ea8d611ada1abc3a287499d2e1bea134cd810c062afc59486cb0f0631344098f3080eb20ac6c086c50d86180c55f8b2903f207ec03a83170e9209a43658c4d10272054431426986ea1cd41b683d51ac2060c13447499b0201d41ba8735062e0db40fd81f910561e0c3fd82699ada0dd439a82ab0c661b1435e8abf16521abc3ed80810e9222cc45a89931026205441484fb07aa2214453861f1ac206bc13482e3039d01d60fd86971056360436286c30c062afc35d8f310f0601d419d833d0e6a1fb43fd879d0ae6264c4b086af17de31846b082d104e6326a165c4d10df501d63c1828f05560c543018b2900ea03643bf88cd12a222c44cc839f0ff62e846538749054a1d5c357807d118a134446c82e70df6197431440758f0626544cc87fb194e1d2415282d10d5e01dc00c80af07b20b2c0db807493332afc1a687350286252435788711ac1265655f89930ae615d42b784c30ad5264e45a88150c06355c4c7c6af12c321c42688d6103961bea3fdc17703061fec6b0482b9b021b1436186030d761e4c78b83810ed620ac34b8f309057258456c8f170702180c59487cb10561ed437586fd131635844078183131e0d145938ba0931f16e440588770ec223344618d9b065120ae4d289a30c1e232c71c87fd06460d1429447cb9e2e0e0418a834d0e6a20ac3e5496195b23c5c30181fb02fa25824c5c7ed080925861c0876114223cc443087c5069a1bac0cc84051ac10b362ba855483371c1c0018001131236043c2811f03363c5c3018f32833718540018b290e0e2afc30186c500023604361891513121e1408f838306361dac56c898b189a1d8482e88731e62205445b894d12be0db44b0819b07aa358432881831bea3ba45d0819711b20b345ba82e30d5d258655f8b290d96218e46a88228337180c0fd817d10c63584328819b0fd221844b0486383f61fb413983d50f6a26944d188631196259c0cb86a908ce26321eac2f104e61fb41b689dd07aa013c7ae8158931b0bc4194832301b20cec2b7883f1935262e56c8d810f0a047c1a689b2870715d443b8f3112660e0c1c28adf0aa9262613f8e0c864f0c9c19180e1104525de193869d0ab925d656c8f17103209f415047bd828a05044eb47bb95b21e443a08e651ac112f6071880a8003185400189150faa000464886ca800318543838003122a1c3c3ea80010b2e1eea000c6030d76000449a874712ea1752000c7d50002317c3694001957e333c2ba87d50d8a1b0c3018b290d761ef43dd84bd0e9e192c3b58ad912ea0c6c49786fb0d0a35840bd80011e2e25141ca81f68003333c2808451157e15d44ad86c5165205ec7008f17099625042808451157e2ca43de8e3f00022b1c39a4975957e333c2ba87d5192a1c2c46984bd0df61d3c494866f1ac12516472894508da15524acc42107f630fa4a2c8e511ce1564145869880f701ec46c49158e0e078435e8f6e8baf1f545ac45d5a03e2b622bbc3eb1ac512562bb8914863f259c472875f0d4e0c7c2ad43dd892a05042eb85d51016155448083dc8f0f1edc2ca41a5884623bc4798801034a1e1a49ac5c115f924562bc89de8f931c3c3e042d99e2e0b646b0449984fe24d224bc1b71e350cae39884990e6d09ae2c384e50bf605445b4879d0ad60b2419583988347150c01c84e108b9010e021849682ff167c0bf40bb8b4a02ea00ec01d034501166be826a8083011402046598f922452326c5251831164e77d86588aa315442c9400f8aa2003a008c551002112262a884888adf15bc60e45678ace30722b5c56b183918368078c1c8b1b163460e45618ac23072079c0f31839162e2c58c1c8b6316c460e45af8b5e30722c3c587183912162428c1c8b7716ec60e4487890e307223fc47f1839126e38d868683231d7c0c840d18b4a034224bc49b092d086e3268af282ff1bcc30640098b3e0022020c0410435005e00b817e8eef1ddc62c43c7878e36ea49cc7c9133d1dc63b88ce0925319746d143f99d160fe2491c01d154924563778bb492231dbc53946c18ee21b022dec7b90b791f2e3dc89928abf1f2c2af43358eee0cd2486c0511731006600c8ce292171f2c68548ff8ee22f42476c7c9179d23a63f78b7a825b19fc09648d9803a29f2078c54301e10d4e33a83528ee71dcc77e48d78ee63c2a469c70d199922fe3f7895891571c3452244b3894a12ca454c575197121c617b8870821b14d408643e984120fa23f2c7e51cb5225633b8d80912320247594871815e2d52420c0390cea21022b4c569183915c62b88c1c908306d47c48c50907f02bc17b82ca876f06f40f0831b0e0e) (ReplayFast.packedGroup 6 0x2afc39a834d18c510d622886fb0da627fc2f9442b85961aba1eac38300050e863ca800286a311444db42498492150214bc58d06a10a563b68ad881ef350407b851683971b4c4a1893f124e2cbc3b881ca846f1f543878e5083971d7436984510d02143208bc98903ed0006001800100eb1da47b740278eba166c5a987aa800b0a5448b4001957e1aec30a8003122a00046c0807503ee001401387ed0ed60d543ca8ad90ae609f478b803f071e036408b833101da0bcc3578ce51aae0f4c48b822911c6014c2c5859b0ab103b61c783311d8a0f3c67e8236804f00143ae80750e0e00046c08615122a000c36286c30c062afc594834d0e6a009c2ea827d05020a0c78b80ed134a268c4d5891b1162249c4ae8967102e072c14b82930106020400c855f075e0ec43ab86b50a521abc4e58849113e0294586816d0d521b4c23683e109fe1ef418d8e3b0c7d072e39a8abf1652072c2c088d909f61b2c3ed852d0df609a40ae831b08ee35820e5c7350c2a2afc6ab84f909fa1abc36587cf0c46248c0ae87411ac103b6147873516522af43d6890b0f5e1e6c0e5831b0dfa1ef42cd852910b220a43d18083069203b441e88dc83971eb437e81ca86a3162c02941cb9216202a0b0c51f1a821b2a013cd810e0e10440138e0d0e6a0dfc1be836d069a180c55f8b2905020a0c0b086cb0a5a02bc7ae8a69059e35841688197039509362c08083124613f20e5c18301722ca43db87f51016206c1fd8829006a25841d0831a82c30dfc1be87bd0f6e1df4405852910ba20a446a808306922cd448d8835128203b42cd8e84804f1cd41bf837d069a2afc59486af0fb61dac56c8283004e20a4405402786fe0df46d280270b360584076402781020b840a3837f06fa355c2fb8921004e0d2441d40c58fda1dac1aa87951bda0ccc2c6858b00461584029835104e218341e783d3086a0564062851c81cf1fb4431400580023604073811f0f0a0c6c30a800300ea07dc38389150d8a180c55f8b290d7621dc4738875134a256c48b81cb0b2e11442d18005157a0d342e7876b0b96093445c84f915b20e3c30f83fb00fa3c5c2748ee8800b360455f870703ee0c6c3c2811f0396168c2cf84510b2e180c30a88e712b621dc4b4813106da093439a837b06fa202c3e9889911e20f540fe8165000a18fc4ce864f08450f5640589010c062c0460b800507c2301c31f8651175109363838d8106361e1408f8131157e1fb43b583550f2a37b456c83330ae616342c5818f00a61abc13882031c86348c7f4860d08561a3a0e5c60302622afc79889b706da1f141a6876b06aa1e5456c83330ae616342c5818f00a61abc13883cf1fd20bcc6b089371e2d04c655f859b0aea3cc44db887706da0d3449983551c121562073c615000601d43838001122a18cc0e5824d04d218cc1268abf0aea36042cd81f70d8a180c59480e7122e2cd459788e310ea25042aa85590f261a5406c803f069a1cd43d8837d158d039e2ba8d810b361b143618603165222a427c86fb01ce1e4c43b89330ab203fc3ab885d00c9039e26886af01023832032c877126626942aa85590d2a019407381310f69093655f85751b02166c362860316521b4c3658783195616fc43b88e710ea1d8445c8933134a249448b8623080215542ac867d09f21a5434e8c97025e03fc3da8861049a2ada0e5c07503ee185438380011b02245400186c50d86180c55f8b290d76072c36984510d961e0c43b88751286269448b83d5069a1cd447f8e850cbe1eaa1eac6150fda1e542b98cbf11a61f3a0e5c615000601d40fb8001122a1aec3b581cb06da0f5427f84111bda0e0c1f5870d1a550f5635d876b15b209a435783d510261cd21eac76b15b21fb446986fb07061d146b041cb8c2a2454134800300ea07dc0008d810e0e1b143618603157e1aec56c81cb11be26941ea834d0e6a1e8c3ef86af102716ec093884d166a2dbc03f47fb86260b1a3efc4ff0f251e8e39a8ad916521eb43cd86eb0dfa1ef429487bb1fd51e864b087928f37242c4e587ac87ab2b6413487ed0f2a15cc46986fb070624a46b041cb84d21aec48d88b107aa1abc040807f0e6a072c3ca407f81020b8403f8c6087ab25443018e970df60f544388d61030635923cac7ed1fe113fe2dd8db287ab1e4c43b43838e1a262a134cabf0a5a1d220e5c5731236185427f8e970f9d049e55f86af0ff202446ff40758c2a1c1c0008d81122a000c36286c30c062afc4c480750b2e11442cd85a30ed62b6409381cb04d2254448d88b110ee1fec3c9426995b21c1c59488cd12d20e0c1918269068a197a1c1cad9062a2afc3838b2903f2202c41485b901f6020c1a2877f01b215ac2b8858b00a6131425c843b1bbe1f7c3dd8dba83970e044098f16824f2b642288abf1b021c1c3018b2906361e1408f8127039623344b489a507060e043d18f1707aa00521c1c5a30b36165c55e85cf04d207e440585b910ea245c46a426986521aa406c84670ae1072e38386030f0a21da0cdc54f0a29049e1a6879b0e6901d63838615000624540008989033638344158d810d8a1b0c3018abf165201d413486fd024e1b4c365878310ee313446688151142235428685b91046202c0978328824f1bac36286c30d7a180c55f86bb1026049c4cc87ed131635840c181cb129a0e0a0e5c6031192))) (q (ReplayFast.packedGroup 6 0x234c3aa8f6f0fe21bec13782330462358401086d30a4624a470640218b6a344c21d84891f32322428e86af00420b0c3a282a915b1027e35d800100ca000c18d87070c12056c0dd8d810b0e00c439a85731982163c3c2811f022a169436987eb013e02c40fb8f710df61dac6448ad90d5e1f740408b4481631bec2c78cc10fd613942b987691ef21dac7b8832d19122b6432786af0fba1d143f38d6102ee09bc11e875504061314264851d07de02c208ac60904221fac2728b290d76062411681f70ed23de43b58f7115b21b0c1418281022a1ed41b6837d06fe0ccc3fa824901b211b4580896d0ab104563048211165226944d1891b11ca04542aa822908da11ac3aa8019017a132427e84770a3e0fc43e783e31ac108b61ba87b513462394185894482b71c1c18d86090376360408f87850002000c2c38cc104221fac2b980310e6a1aec2cb815b045208cc3b48f6f0d8604544d187b506da0dd419881f6822b2ca447289450ab207dc06c8336804b1c343318667022a12043a9843704ea08c4012863083931694601409f813e02bc24141bb8fc200020c4c877126615642aa80d90d2a3cc41b68375045a07da080c43907dd00c600087f70d7604040c48101063a00043fb80650e0e1aec2b980031b92161c660859104e2072414a813b02aa17ac2f686af07ea1c343c28327079e0b4417882e91ac22b6404080310cf23dbc0c182b904fe07dc01f800f002206ec6de8986864f1c3418d86091b921e143758d8106da0e3c26481f71c1a09fc79885a50a2a1b4a14ac0010006330413880651b9215cc080831d0fee1c1c1e98c2307ae0e3c56c82f303ee139419386af0bfa0c6c3c280810a3e182482e8bfc83931fdc691410180020dbc1d081c917ba072400087f70d760a544318100852b0ee4691410186ba0e8418e80651ada040414a41c986ba18541d0833b063a00043fb80650cc619ec33c8d61003e1bec4e486af020207dc7b6827f039222d44298bd5027617ec1d6873f0f821e121d6cd610e0e0c6c30483ac852b07dc3578707063618246b0833b0f921e1414a83ad81020b8c24c435d87420c7400087f70d76000c7b78dc906aa0d745a3842903ee2b642758155077617d435784150a3e14d4040870d0df60c6c3c28b4487430c7400087f70d7613941d0854d0bf6000c7fe83bb07922d1c4b98415155e131425b43a180020dbe6248002864f0004272870d05f6000a18ec0010e0e2ca435d8a4900063dbc3f88dc90d861b146c0876b15b216d43c183a106760d540fb827f189a1d8443b88a3119e165c2d8832706de0c744bb43a18fee1e742f284cb05f50ca627284cb0e9d09060da8e6e83131e7400141018d760e82032ca490312019408080010d76000c48a85870f2906263838065199e1e4c78b80010d761cd4208901f15b2206413e8a4900063dbc3f889150b0e1af436186c50fd61e7419d818903cf2d7c6c6418984fa171459485b910da229c43b88e710ea237c45d88ad056a079c15b40658446062439a810100061c1c78b80010b8a2ca438d87690fc21dac7b787f11b021e4c2088ad910321b0c362827d11ce21d445d88dd115a1dcc4258d8d0b7221b445380650676079e58a805f048101963f084111e2e1dac56c87350f2609f447388bb109636043b487eb062a1aec3ce85731982099c03280230d7d01965948f170e6a3dbc56c881904fa239c45d8875115a21e445183291ac21b0c3628d8d0a52210c42b8773032e245c0f386fb0f9e1d8c27b84fd0172148c03e80650b52029a194c6c30d8a09f46c6852910ae060c7ba82b916ea0ca2133c2290d7d090622a83ad0482099a0c4c10100063c5c00086bb06aa1fbc3b4876b0f3a3dbc3f8891515b215cc66084ab093a09f41388d8110ea245c456818902aa1abc0408d1715a5062613e88e711760f4c63a836d0992056c3758f310312169436944ff8fde0d543ce8c13198100c635786fb0fba00c2194c46b1c1d04060808002831314740c4851485af0b5c35741898a72024435782d7056d04060c4800104461fdc22d81f71e2e1c1c35d8a491ede1fc4194849d0202333c2c38d810f3a0cec3b088cf0646335434b80d91e62165c2b541018652040224ec79304721d2a194c36d07022f7c6c0410190ee26943b088cf0d8a1b0c38d839f0b8a2ca435d84ff06520c8c08080e3067614a42dc89af0fa2150424e8d808a831fdc3ce8cc104e2348227fc761118621cc4af871b073e171434b84ff1b021dac11c83bd15b21b4c18d840f193e1bec35784ed0a86330a27fc69710ee3cc44d285a90d2e07e456187b7135a1f421b7c8cd09fd06260c48223949224520c4c00303ee1cd480f8ad9067a206478b836f08b61c1c0c48ccf0f261da47b887f10d861b142a0822302fa07ec5938c6c8a832b6424c81f6844707dc56c833d06de2ca404180190a52183c42b88cd04f637dc3bf418983ee1cd480f8ad9067a206478b836f0e0e2ca40c4831b0f86182423a858509322c8c4568083035231b41118f710d86275a0c4c541038207dc39a901f15b20cf440c8f1706de116c0008707165218cc6e487930abe417443b8b23115a233463683230446062436184fe8abf1da43f845418002407c56c876905df35840fb8735067a3c5c7b787f105de11543c98fa70e9513fe192832301c603840fc89d689d3) (q (ReplayFast.packedGroup 6 0x15d437d852d1e2e2b6413e81291ee1087e02288190df63c5c56c827d01ae203c3b4829b077a3dbc3718c490636180410f87e50da61bac31742d799de0af43058804857b33bc31c86370352158a15cc65301c6038407285b90bf21bd467788050c16107431b42b197a6340440542a58e260ae214ec66f1a45099613286b085371fbc5cd879d04da3302132c47f00a506fe0df8308847f0f6c11140459032203c06b8045043a000a11dc29d0c5508761398b690fda0b9206bcf1705ae2b62037c5b5198d011606b8045149201bc37d880f103214b411d8abe82df055429c816f0249035e001806f0df6078440c880f1e2e29247b780d71b021e4c022823b157e135c3bc86e90172070411f821d11ee268c68087b710361f3c602421d949201bc37486fb15b23dbc35d87cf043908ee0aa8539024a000c0b7c6d90619011606b87931b02292403786e90df63c5c56c827d03c23dbc35d880f10320b443698003008a1f143bc823b02aa0c34660851f0f9e32cc3f886050c0e1b5c757816f07ae0db412a821d124a25f44d181c30dee1ed43998597099e0f0a10ec94f166a2dac53041c381be143445785971bc6159a06fc0a301421fd2022c81901ae36041cf880f03823c5c5248f6f15b201bc3c986d300061ba437d827d03c22ca435d82d1047e01141c485ab1992028c4d289a712a222c445e892712ba321c15e897905361bcc51281ad15923abc4428883029e037c452873904ca09540e1821d07ae189c15287ef039a27fc6f8429b9032203c78b8a491ede078403786fb0dd2035c6c087930382000c11f86bb081e1cbc0d680df110908fe35d86f717a6268c4d38967190e30a43988abf04aa08fc3f78b0917363abc38340459032035c6c0839f101e070478b8a491ede2b64037879300061ba413e81e10d760b443db880b114a037c14d887310ee2bc464389a50c4e1ce40c28044853702e40e087b7103600cc3e9888710161b4c37486fb16520e7c3f881cd165a2b2436b86d9014203ec0a7871d053605bc18687cf06da147c47e82bc85371b4c55f845113fe0a6c2f040df9032035c3c98a4900de1ba437d8f1715b209f40f08b291ede1aec40784d709a62afc0aa87ef04760c3428f87cf19661fc40e68ac900fa03ec5a081850b71035e00188190fb2035c3a58ccf149201bc37486fb1e2e2b6413e8f6f0d7634143838beb06361c5433887e50aea2afa06bca4900de1ba437d8f1715b209f47b786bb1032000c30d87c31a0a129c383406f95b229247b786bb1e2e206421e80d7199e0e7438386e10fe201bc280861b0f861a1c0f0831b0dda09f4594825f10ea1d846598e5712b6253420183fb0846102c677862711de0ac406f882d100101be06b8ccf073a29243f882d11032203c0378abf1e2e2b6413e81e11ede1aec369874b08a221dc439887511ce250c5788917124a0eb409d86cb0aea13e42ee85db053a1cac31343ad999e0e862ba85210a1a13e404883ec873b0b4440c880f1492035c0378abf199e3c5c56c827d03c22ca47b780030fb22b247578beb029e0f44343831b06da129c36984510d96115a1b7c601063501be01c81550a860494559806e81af203c01c8a4910320b4406b8543024a000c18ec15515922f642da806e824b055418e86e081af1e4c6c081e115b229247b786bb1e2e1de409280d70e0e0c9e51287f1048709f4473887510e632cc4be89a3129a25ac3988c351586189c63e86a11ab2090c0be890681af049440c880f1e2e29247b78d810f26000c3bc81e115b21aec1688ac91d5e1b64193858d01ad0c9e55f843d04fa2ca42cd8575060a0c6c0e886d30d960c9c0ab8ef9017623941ef88e6860b180437989b481af053c3bc803903c2021c1b7853d060a035c52685130ad50dbe0fb8abf16521b4c22886cb17760efc50889a5134e19d44938c871dc205b4005825501421cc40e6835d8dee202a092c0030ef204940f0432d829e0ca62c68086824b203c524849b03a21b4c55f87931b023c5c56c827d1ede20641688327166a239c3f8861715923abc0a786cb09ee13ec2b9807719fe3ed40924327924a268c5c382af02d90c763f7823b0dca12bc111408781e62b440928087090e15ba186ccc10fde088c36a84af00a50c1629e878085d300e433f8f00847709b411d8b9a85cb0d8418242c38fc6218a15cc4850d610aa6079856a852b12142d8856684eb168c3d48737209e090c186804484d711fc2b3423d86aa0e72119c7fd0b2908c62b9856681af14f406b8d030ade0d9c25c845c837f1a14139870d037d08a6342827309c6339c0df42238fde33042ff420381e615ba010c021044506ee2be80e1000a13da0c4c5870acd045617282e30e6a2d8456c40cb8ae613e2010ca490041031e29a86fa80cb18342b540218e0e045418d8609004200c403280010d76000c7b78dc90fd61e746c0811f018e16c426585b5065205dc369864b13f21bea063c4e51b9236043f585fb0bea3e3406380cb1912150c13586d30df6193c4fc417789da1d543a782330d0a09d208ac1150005056e13f87350e82252462788ad0df6417474b8782822b1aec01080010fd600c4012c0250f3902c63b486af0e8a3dba04fc10b0b050096272870d0eaa1d3c119866f04e90086018806500021aec2b984e500061fac2c38cc10b1e164404f870d004a) (ReplayFast.packedGroup 6 0x2b6413e87691ee21f3c3278cb2809f203c40c8023008a08a406b404d8fda000a011c00301ae203c011803903c23c5c56c827d008a20640458abf009e2d1c5248f6f009a1e743e287d91b02014405b80f70da604841b5813f077e021c096c0530253081c585412189520dac18d40f7816e1e4c3e281e103a20c1418d40b783ca2afa028c819008a013c5a3804d0f3a1f643c98d810f8a292440780d70046022c0f08171025a11440e88686809b29240278819101e035c022802301163c5c56c827d05a201346c0877900a101365a3808b199e1f642a8804d029e04841e88d1f19fe0e4428f853d012202dc10586d30e96114458587f10b7d01465248f6f1032013c40780d7008a008c045803903c23c5c56c827d05a21ee4028858d00a609b409481d10a7a04c4486818b03c6165c07b41e3901e013c2c6805310320b4406b8023007209b4524812903a204c40f080450f722c2c0b841299032203c027858d00a609b43dc8a4901ae0114011808b00720784168845102e20a940988b0a80a315cc55f859b0aa20c140a781210636347c67f81d10a3e024436980bb1c91013e3b480d70046203c09481d10da62064022808b08a219d402787d90f2636043e28051157e00e40f08f1705a23dbc77083cb02e20a94365857501760e84570821882e33c5c56c827d0e0e1fc46868c34825b3dbc0f08ad91e2e1c1c0108326825304a440c804f0fb21e4c6c0880f01ae0114011808b157e00e40f08f1715b209f418d812d0b2e166c228853d0ace12e4252847f08ca1174383864b0832395a09fc8190fb21f1440782d1078a0f2c0988ded077d04c665e847a825b0c6c40c804f0fb21e4c6c087c503c23c5c56c827d0ed20c147b741298f1e013e40780d7004600e402784b1025219d41b24129809e162c40c880f01ae0114011808b157e078478b8ad904fa2ca43e1831b025204b43b484a71ede126c36984510d9618042df82af08ad04b618d87c31032203c06b80450046022c55f81e11e2e2b6413e8d810ef2166c1828f7082530c6c3e1858b0ae6122c55f8f1715b209f440c870700421bb4304887710ea24cc4b488d1021e3d9c0988d80821f11b401086a1122e2ca40fb81fb03ea144432a80190b3a13e42f385d1068a043a027c819008a1e741aa8051009e203c06b802300720784168813f07e204b42528f6f02521f0c18d849b043e05c435b8f51197a3bd40f481e308a60f2468f421f8c023c5c56c827d004232ca094cf6f03ee206440780d7008a022c01c8f1715b209f4168867503a21d2c365812900421fc46268875102a253411d84fa827f04fc40c8045101e035c011808b157e00e425b8467043e19d40e8845f0da61d2c22886cb0832142449288e504aa0b3423f42559e2e2b6413e87070f123dc210fc045027e12dc23388190f3a0d540fb880f01ae008c045803903c23c5c56c827d0f860c6c10f870700421824468896912ba1f3429e82e908ba126c55c421f88ce2afc23f8f710aea180462688a30aaa166c22884a71b0104fe26e8022825305c435b8d6903d1022e3f7829b1892113c2738b468047078402280d7101e206400181290f26008c09f8abf05362d1c1aa8255043e1da4259808a84ab1e4c6c08819101e035c022829b06aa07dc12a82750a721b4c2d281550fde31245a38f1707020cec56c827d043e0ae42fd84a307b61adc37581ef08961ed215cc29b18922d1c2f484c3096d09d606b804510320554407829b168e0d7c26f8222843f00843838769043d09560228f1715b209f43b48f710dc61f3c15280210fe232ca104c7c7191504fe0948d8103c21e4c37d8f17027e052629687c70b3615d42388943128224fc48d88e5165e13dc2aa8c3505620ff41f98a70827f008c02282a5025236040f087c70df61c1c51284071ee1008e09487931b02000c37d81e115b22ca406b80b91e2e203c0e088190636008c3e287ef157e05247b889d110a21c1c369813f0aea16ec0d8413f873e04fc4a18c5d03cb165c2cd81b1890a159a0a4c4d70de6194c56c8b2901ae02e478b880f038220641cf85730362052409f8943134a31740c9c2750f5904fe379865309ae05248278d33041214b448d88f912ba07946ee8cef0106064c09f83f7088211220a4c52d09ae1bcc329897f130a246c4ae81e5128e37740418c5d0bc6168c0a442098a5a135c3798653185226044bf89850b46246c4ae81e5128e377404185e302930b5c437814883631bcc3298b290d26182401081b11852168c4bf897d12ba38e415e41e5923614b427c4193904a03e43664023863604a43c98d8100061bec78b80d71032008c19d8b4706be0d540fb8381032631240f0831b0de61bec26f81550bf6088c2cb85390f6a2c5c369419389160784379865316522afc3bc84d71af62ccc4d289a3134e00844ae88cb190e335482780d90572162c23f856e804704a46c081e106361bec001804501ae3c5c407881905361e7455f87790ae6008c0fb8d7b13461da43e7852d1df1008e0f086fb1032203c06b804500060a6c55f84d702521de46c0831b0de6194c16887691ee21a243e789d10a5a1c1c5858cbd0412008c0f2819304aa00bc51d80ce8253000c0f082e502520c6a172c8190fb2186c5f5874b0e0e0084524821f8df63c5c56c827d1ede1b8c6824129999e000c0f0821f157e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b24025c04b0e6d0196389888100c909962ca84d913be1ce2104c5ab03e607da09ccac904c903761a0805d01ba0c92032c587031211fc2438f7900a601940798ad082171c1c3b481390fe61ba40f0873500421bec6c081f702161f3c7b78375144a35444c88d61129a25545978965102a386c2de8bf11b7e1e1423388710fba30e42a982ae82731da46c08a2503c21bec38380210e6a082418a87f30dd21f3c7b787f11aa226446b0894f12fa1a343b58ad90d361abc09c87b910e21e1209cc991129a25945978cb3050204e2157c5af031108263b4810a813302643574139986a386c37781390411042e37487830fe61cd47b780210e0e1bec6c087f10da607843e78b3f144a148c075878b12aa253c35285ab021620544be8106853b0a0428d412b81c604aa13ac31b0c020cf413f8abf165211443a388e710f221cc46e88a315e2364c12c88311182071c3c3860110f2228c473897d19661ce424a89df091e1552136c4d71ede00843f8826d128225f41d585e084db1c1c0108b29129e232c47289670c4e31f4418827502fa09b212cc37104b109d602a86f10bcd09b63838831165209b4072901b172e1572136c70700422ca423583f9097a1572133c60516e10956369874b1e263c5a0d9c22b0e2206cc348864083bf1ef42f185e10af2077a11ec0f915ee0cd20efc5b903bd08ee56c82d100460b7c3a18f0684731b1c1ff422d81e60cca114c47d0d61087e23f856f008b1c24022421985ee2102104c249161107f62ec85990b36299a0facd810f0608220f4c375145d0796404888883c704e476b41df8b3a202a0dbc377071901c6349802116521a7c03886a083171a4c0108b2910e621dc798896b12660e1435085e70afa1442069cf170f3e1e4c0fb845b1e6501de2cb8fd280270dd43da822d134607d44b38d54801f1a4c010857300260c6c00781f703161da47b787f1036e19bc3368d61003e1bec3e7812105661b4c4aa881509fa13dc03b851f0fba2724057873501a62fcc1768ad8836f1394009831b19821b7c3f5870d0e9d062e3b4800f0f3e1e4c009831b1982383434987f11ede3c5c01080110e1a1b7c3f587511bf209bc177400f80260c6c2c38cc10dbe16442c785730fd61e7c34980211ef21da43b58f6f0fe22b640c5879300463c5c13e887711ce24cc4b488bb001e1bac008875109fe099a008c64b0cde0f046b0400f8d26008434f86a108da07bc19b833101b20044007836d0ab2018415a85a902ca091c3fa418b8ed62b6466086df0fd61da418d857311a6062c6b0826f0539062e37d87f11ede048449486d3029f32243ee401399821b7c10887eb029e13b46548d610316045c3b48f6f0ca21be4304869300422ca418a876b15b20a041418be3129a2c4c4b2863b180e1a7c6aa81fd07c2004a0c5c14f19821b7c3f584ed195235843b786090d26008443a894d0ed21dac7b78be315b1053e3b7869300421bec0a7807502e3193c682414f8df61be43b785730d2600843b4876b1ede19c456c8f1f17fe09f420c87dd190a3c5a059c31b01661bec0a786af0d26008430487691ede193c34d8e0c826309fc0fb41158df63dbc327876f0d26008430480fd8f9e32ca059c31b029e1abc1cf85c50e361dbc34980210c1222fc2768d6101fa045436d8b69085a3dbc0a981df0602165c28f85350da602cc4db88e70fa224944ad89ad013218ec3db40b38d2600840a786af022a2da40a9842d060214d428f84ed03be0d8436d8f6f117e358437c81170ed62b642d88be30262253419889650165045645f8d610fd62d843ce87950ed2045456c833b03ee39747b740fd8636053c45f803b1ac213b43f586f90ede18242b985871982312417d8591042209c436f87590ed2192c0b885eb1ede1be43b786930042182459484c908ba0fc4209899119660f64008894d165e2c4c4b2863b14b61fa46aa8f1701fa00fc0fb41718d26008459483d306da0cbc28f85350da604c42d281f70f6a3cc4146828b134602f4235831e829f1fac37c860902e22d1c17c8d61029e1bec0ff84ed1982062c13886df0c961d620a7c7eb0c1205c45a382f91ac2055437c8657031613940a7418b82aa23a417982ff1e2e2b6413e8776829f17ec0a785fe82e305543f586dd09d6163c640842916c2113c3ca851f0a72165c56c86fb03ee4014369414f8b2e14e42b286d2827f1a4c0f087791b0228946e689b3134a07dc4a88877107209f46b08e731e2d04c636986af09da1fdc1b6838f07221d9478b87931b020d3c17e809b1ac222bc16e892d11860aec0cb81a11eca0c6a05ac38f036e0b1c16782f30169048601087070df63dbc3e78bfb0565035e3578f1701ae31ac56c40f780421c1c6c087850636047c67586091fbe301c34f8d550b46091c1f0897080a31cec359404d88de1a9a022c0f300a2285c3064023901e20640118273008a035c16880030fda06fc0268155072e28245a38445047901360268819004603dc3a58f1715b209f409084350635048640c880f008a0f5401140f7800600b452487f0816f09cc33b82c30cf61a1433787f10636348421a404d9032008c11c881900460134016800280a3121c358404f870e1bfc0d48c40809b2064011804d1032203c0228023118a013c0284087847a2822028c0231032000c383831b0c1200c43c986fb1e2e) (ReplayFast.packedGroup 6 0x2e4c0828af9002e220c0d741bd95b2269c64389a311ca2694458891b0da616940f086f306361bdc39a8b29087a0d740de80bf069202f404181830ece25d40eac2191ac106f637b835d0f6e216404784030af612440ba84fc81ab169418d8f6f03c21cd421e87f3185e27b45d680d500ae1edc1b684111112206c3b58d4f15b220346b0826303060b7c05f888d03aa2be401a819701721fea05fcb29129e2dbc5bb8b75039a356c3fa40ad8e6e0cac230400d87f60032036c04300da02b439a87071b0207845128f6f0fe207dc05f8ad908c6358408d81098f7215b43c240bf808601b40568d810e6a07dc3f88f6f144a07843838021087a1fcc2e2828f021202fc0cace990d0d042674c8784817f0dd46418997134a268c4d3895112ce321c610862716121cbc3468163032902b603680ad1b021e0c3f98735144a1fc456c8b7303ed02b66c0878300da1fcc0568caf0d0e06f4594873500421c1c0f08f6f063607dc1ba8c83132e04244d289a712ba1f3405f840b050a0796145828d112102b63c1806d008610f43f9863316521cd438381e1144a3dbc3f886d303ee0dd46418339132e26946b0892710ee116c145828d04320bac64b8767194501b66c08021008601b43b58e990d0e32bc11481e10e6a3dbc56c80ad05c21e4407acc890d5d02b6383831b165207043c287f3015a26944d189a712a2199412f8b77017e189413e828303560fec0f240ad8fe61c1c18d8735165207040de87850a0217143d68c3511da10441bf837b0b2e16b43e98b490d5e02b4040895b01ea102c1408ba8845307840f4c7350e0e3dbc32c8d60813f0064151406d8ed6171402180210f0610f43f9809f195e1a1c59487350e0e36040f08a251ede1b4c56c865903d226944d189a712a202b46438c21122601b20f4c70703c228941218b29049e379c476880b00ae1f4c4808889015a256c2058ba90a622ecc4b440ad929e239c4c883fb0539027e3c183150fe61cd43838d8103c228947b787f10da62b6432c8d61015a042c4d28e1b013e104410c876682171cd448d88b110ee09f478b82190d5e02041708d6b0c42248a04fcd611b02078439a8b29087a1fcc70d88ed1bce0db420887b719b2303410c809f10360b4404886af07f600dc0408bb8815b1b4c0f087351652090c78b82190ece1abc54980810ffe0fec04f89a51346269c43b8bb312ce321c14e8b090e62226c586409f8c6610f470d88ed06da1f4c60688f1053a024421280ac811f243c13240438ed207846c086fb0e6a2ca408587f30dd21f3c7b78043013e0db4208837f06ea0df40fb8d15057a1dac56c808f0f0a0c6c379822903d2147c22187dc83d31bcc0f48cbb0afa1e1a0f4c60105020a0c2b18b9112b6253c59a81e8845318045d18cb5083a0a0414187f4813f010c7b787cf0dd207846c086fb0e6a2ca408587f3013e1e1418d876b15b203bc30086f30f5a26944d389ab12a2246c4ae8877190e205c588877505060a640c1887f09f903be2c382c2813f010c7b787cf0dd207846c086fb0e6a1fcc319822903ee1dac56c827f067a027c07742ad83ee2b6419e827f0e9a11646b040ef867a09fc2c385af0ad6036480d88cd119622c40bc86af0a7232241568f16813f03bc04f42c38b5e06c204fcad90b8a027c64486af01020b8448f4229821618cc0218f6f0f9e1ba40f086fb0e6a1fcc2e282c30ed6023c04f80ef8a3e01ba047c2c501de1c4c77d85930b6a0ccc6d98f7906b6023c1148c26858b1c4c21d82c4813f2b646c08b290f263c5c011827d013e32cc51b876110f221dc45c86c70b5222dc40a89a50afa01fc4ef88ed0a65027e13e86070c0a0b1c5978acb013e23b4617884b1cc6018c3fa42c78c0a181c48b88db115a13ec0898e2b0031027e5978acb11da30bc1b9877280873dbc3e786e903c2360437d87351652042c3f987830da6148c021836d08220dfc1ba837d03ee1dac56c809f06361bcc300840f12b6253c59a88e703d33b94588409f8a461ba403285a50f6e03bc0f4824f0dd61ac4260809f011907a64d280bd12a2246c089849e81df2b2456e8ce906660cc407786ad086e190404fc1dd19b21a42021c6fb0da6148c7b787cf03c2360459487f30b8a010c18d86f30a96103c4bd895b0d921b1c59a84f7013e13ea021c6fb0da6148c3c18f6f0f9e1ba40f08d810e6a2ca408587f305ba07dc02189ed03d2169417a89a50376106c4a8891b09f6044c031876b15b22ecc16b40438fe6042c37d8d8103c21ba43e78f6f0f061b4c16e81f70ed62b643a6814d058e0ba436386c90df636043c186d305ba07dc39a8ad9067a09fc2918b290b8a247c02180830b0622e2174c6fb1b021e0c36982dd03ee2b6413f8cb3058e010e37d8d810f061b4c16e8042858f0b443c8839919b1010e0fb873515b20cf413f86fb0da6148c3c18d811ace247c3578083008606d417b8399058d010e302860703ee2b6419e852316523c5c01185d305ca28344a6891711ea1ff427b8043093d0b96302860703ee2cbc565820911da1f4c06f8887165a3ce216ec52316521dac56c806513da169417a89a5017a106c4a8891b124e2ecc27d81131be20b5e3fe849e80cb16c403242cd90861edc1bb80a4858716bc03242bd998216bc157856b08fe03cc02942bb93be165439841078b2a041a15cc10713be)) (q (ReplayFast.packedGroup 6 0x15aa00ec769008e00740278e0d0e6a0b8407a401d9ede07846c087351652010c0368047032a14d4280843d0fe6171402782ab1d321e1418d86f30c0200740fb8c83134a268c4d3895112ba321c4958cdb0832065c0208103138621dc56c8f0500960704131868b0076337c39b404b851a1bcc64189a512ba336c49589ab102e269c64389a311ca254443f804a803b3dbc74c831b0c0207845948195087a171418a80ef0ed62b6400e8877060a21d44bf89a50b52253445688ed1b1a017a00ec6010de60aac2e2828100ae033400e81831685015e141828105562ca42e28c890d5e020402b8cdb12b6257c4ae894f166a269c4bf8c2f11da017c3fa857d011d015e14182810de603844d289a71356254448d895d190e205c460887f09fa015c5d485a90435038661788ed1751036e6868d7a809f3c5c20887931ede07846c087351652010c0368047032a140421e87f301de03843d689a51346269c4d5895112ba23946438817020a0c6c3008909009e24ac66d8cef10ee38e443f804104fa041c2d485550ab2086c1f080db04661892083c6010f6e069443d83fb096904160238e99008503866c086f31d320c6a025c04b0b52038c2ac404b851a0a2c5d481a504b60f8402580e10ab5040e2d7851481bb16d440840d588661922047c3fb09f902260c1813c808f011c6c0405f8f6e0a14024808e80af096c71d83490095011e3c1806d00861fcc2e280570e6a078436981f7008e2d2c4d2805f0112041c15581e11696269c64389a512ba25444d18f6f165210f40e083530d0e0c6c3008cdb19ba010447389c305160a343fe880910f6243c444818703562c3c12d8c3c81130b447b7873508b6008c10782d910ee022401c860115920c6c33a8b0b1a6a07ac0f6818d1ad1017e3c181e10e6a015c0fb8047169626ac40b86d31ede010c21e87f30b8a017c08380d504b20cf470640d58556078439a8b4b1356205c4d2895d13461b4c7b78b2903820354343831b0c02336c66e81e511cd03560e089271236254439a83750da607845948675036a086432387670d5e026420c850f0122025440587b705d60734081810b15b1017e39a81f7169626ac40b89a7190e269445e888f06ea2ca422d8f17040a21dc4338aef02d2180430280a1039a2074436803500be2dc432d8263187618740eb405f84b63494082805e808f1b4c0f080570f06010c37586f30dee0c6c02389a501ba1b4c7b787830fe6068c45e845b1e2e21dc433860701a9011e0f086f306361bac021804701bb09947064089841e022416c404783c21bdc3f9873504121edc43587d3103e07dc1ae83750de61bac7b78b29008610f42e281ad1e2e037402388db0e7a1c941d9810500ba00dc0a584030c9a073437341ad8636010c3f981a39a9e041a023c1e10dee1fcc39a82090f6e07dc1ae81f3008e0704083c76b0e99037678b845b03ee2b2c57f887510ce035630280de808f3c5c22d886b10fa07dc1ba8b290b8a03544a6891711b6040c29285051b6a09ec45d8607039a232c06e8049008e100c363814b0c5a30440c3410390fa040c2ca805d0092100c31284fb0c5a181c0e6807d030d035678b845b05ca21d2056c1690359015e3c1806d008610f43f985c516521cd40f08f6f0da603543b58ad9020e26944d189a71356254445e895d190e205c02b8687063618045c88cdb19ba10640cb89f703460a640568b770f9a099c1418543100222140d58263030608820d1cad91ede1cd416882e10e821abc6b080390346200c1f883670c4a1aec35b40ad8e6a2b640f08693087a171405640998da61d9c04c40ad96522574369831b0c020a6466e88bd13ee336c4a888c116ee06f43e6837f0506200444281ab04c602b202bc7830da603543b58107134a22c459789a315b23dbc0f08735062a01b402187f30b8a01942d28b770312099c02b880d021608643af86190c2e104478b82a3058e13c416940578f0606243f9805684cf1b4c2d289a5124e22c448d87670d5e22bc05e80811ad6025473088d883ab1cd459484111e2e212c74387b3146e028413341898e6a0b843c8874103aa1aba02bc9ab102e269c64389a5124e22f436981e10e6a2ca421e805706fe38742d38f170d5e08646b08263127204141474057887a2ca439a81e1134e321c4d5881705321b4c2d289a5117a268c0c480570ecd0a661be825b020a1cc4147c6c90095015e5bb86330e6a202c02b80bf1112060c6b081ad04321dcc78b4189934e321c4d2891b022602f415c410795b23dbc0f08735165201b43f9824f00ca1a1c18d810705c21d043578d610fe6010c036824f00ca1a1c147895b172210640d183670b620622147cde7049e1a4c47681bc820f093c032831b16521a4c083404b8656012a142c80b0f6e16e42ca84030e45041e3008de7049e1eac47687b70fa606f44ad897d17223374281829d10ea245c4568d8d020d06f640589010fa618044a78b7711ce14dc14e83fb07ce1894249847281ab1b4c7b781e10e6a2ca418a878300da010c3f985c50dd61bcc37b831b00ca169406a89a511621dac56c8bb304ca06f4406873d0216353c3af86050c323c5c62b8b7516e109963c887411a9e35820dec6d3134a2b645d989ab102e249c45e888f12a20784379831b0dee1bac39a843d037a0dfc70e85a71e2e353c6b082630306) (q (ReplayFast.packedGroup 6 0x1bec77c88f70891010e44081390b1a03cc2dd856a806f192c5c5880c804b1da43838025063618243c280131b02289401081e1157e1cd459487bf1ede1a1c20380430a0200dc4d289a3134e26a44a8895d12ce321c4c88c210c4e31c44df8d5511a22784398868d02c6141c2f888ef10fa226448085b91052061c6a98d9901060d2441b403780261efc6c08735004a010c28081e10e0e2afc5128f6f080e1bec343878516520074476890b0f6e1dac40d8ad90cb207a401b815d0d5e1f6c0a389e705c202044b480c31af203da021c6871ede1c1c18d86090f0a00840f08abf0da6114459b8c8f076e33dc07589a3135205941308947008500963b48633002636043838a250042078455f87350f7e1fc47b784070df600944d289a3134e26a44d58951124e259c6438947102e1a7c35089e108ce3584025804f03a21f6c2b687350d5e051c10784110766295439685970b3608c42f1404f957e2ca43c186cb0da6114431a850911ce01a40b58c96809727846b089670d3e119c3508abf080e1bec4c886270d1a15141f883fb02c6010c08081d1163a01843ed87f511b2168c7424043957e1e0c36586d308a218d474288e700d22362012c013157e07846c087071b9a1b4c3df8a25003a3dbc20386fb0ada1dac114401d8f2610443d64013803a010c39a8d8100261da43b58f6f15b200943c2831b0c02012c0fb827f067a013c3b088b7191205e4357404f8ed62b640fb833d04fe0dd418d86010d9e01da025c01d1b02004c01287850d9e010c3f5804f0f3a015c369804b0a46033437d40578fd61e747bc84eb0b6a03d2027c01d00261b3c070404b8da61b3c025802506361dac56c87690d261fac38d879d1ef2122c06685a51ede180459486fb0f9e3b6c497864f124a15f44a780550c52011e0c28a14804b1dac56c87690e6a1c1402387bb03ee0dd413f805680273604012811f06361e14009802100863dc4027810d0df61f740368f1e809f00746c080130a3e1c1c00787eb0da61d9c29186fb09da17d42ff815116d2132c0bb879c804b004c00e8025008500ee28f87eb0da61d9c29186fb09da19b42ff81510e1a2da43a740258ed63dc456c80ef0da6148c07240139b021c1c00e800f00421cd459480430fd600940fb803b0f0a0c6c08f804f0026165c2d286d31fa61bec03a86090c9e05c42008bff0c4a0a342be80c91299004e383860906ea008459480131e621ed42be828b051a268c4b38070809f1c1c18d8609023e003c010876b15b209fc19e804f055e16bc2338b490d3e1abc5a68968809f09fc18d860906ea1f3446689691e62406c34f859701b2119c2b4403b804a07dc00e87691ede1fc439a876b15b20cf40218b3902b63582012cd81003a1c1c00780210e6a010c3b4876b1ee21fc456c80250f0a0c6c08f803b009e043437d864f0d363c7c357806d88323212027c76b15b21da43f88f710e0e003c0108b290fd61b4c2d2897b0df613b4027879d06763de4036892512b6268c68488af049e1ed4210809106da0dfc1be83a505920b3c3e98197053a2674498864b1ac2076c4b9406d92ce01542a4869e809f1b4c2d2876b15b21da43f88f7116d21e6407d804f124a268c45787b501220db4167833102e63442027c0210da625ec37d85a50e0e2ca44a7896704be2ddc02a8be31aaa0a0c1f883fb11b235840f781f110021a14198880b01e20db4590809880770c6c7b887eb0076013c03686fb0f3a13ac4bd86d30b5e03d66448f8d0bf5009600e876b15b23dc46c0804301de1e0c01240ef80361bec64486af0e8a017c6b04055929e2cd44738ee50c5500963b480250ed62b643f88f710e0e008439a82ab0da62ce42d28d610e8203bc44689251a1222bc20c80550c962f0a02ac419030618cc5948627129a2594471887506160a0c14080550df6325c73f89a080ab106c3a28e63100e202400c8849111209740528055035d03be4a782b301cb22ac37d40e182523302066c70902ed029e63e8528811f15f4246407f8ae6330406584f704220fec00c406d8b0e1fac027905e8077161c3f5804f0f3a3de4275803a80bf19bc5ee40258fd6161c012804f8b0e2da407985b10ad5010e00e87931b02104402187691e2e1dac56c827d00461b3c34987350fd63dbc02b831b0c0201b40fb833d058235840278c4d10ee1d84623827b1a3a161445088cd134a22dc0d4877f0646017c65380e5014e274c44e8848809f07dc78b876b15b209f4367804f00ef1f34466832303de3092036cf6f0c021dac56c827d0d9e1fac02588770ec2239c43a89a5116e230c492891712760adc6b0809100be1b4c2da8b6d0a2e1bec28f85390c9e32d403f86ae80bf16940e487b50df61bac27686850e9d015e7b7876b15b21b3c39a87eb0e0a011c35981f703de315419e83230c9619b433788cd0f9e35840c18e9080871da43838d810fe2015c08f831b1b0200740078f1708221e4c3f5876b15b209f402186d3022a01dc79840439e2e36043b58ad904fa10443c981151e62169402140579ede1fc46c080211e2e1cd43c9801d0ed62b64011827d0022239c45d8db9032e1c34321404f8b0e16bc157856b0982145428e85390f19012e36787eb0b0e087c82f40478e0a1b3c3f5842719821e747bc84eb0da219bc15f4043803a13b43f58587007716c42fa85fb1fb6) (ReplayFast.packedGroup 6 0x14ec0b581f10fe9007600987bf157e3dbc00e82ab0aea36042cd8735165218cc3b58ad91b4a1abc4b086d30176142433e8043134a268c48d8bb311ca22a45144043957e166c4858a1300d900762ba8d810b361cd4594879308223c5c3d78a11134a268c4d4891b051223944a384f910b6156442a8174800f36043838f6f0fe2004c3df80070f0a0c6c08f8043003a2afc29686fb0d961f6c28f8161155a05742cb84191ac233ac328901c803b004c3df876b003a2b62021cd81000e047c18d87851ede1fc4383801300022afc39a87bf008214043b58ad9003a0aac02186af0b7602bc6a0851d0a7a106478f86fa80872ca4040804d008633ac4d289a31236213c458805508ee012a026c08111ce21d4426894d122e22b45f184fb009710044ec40438b46165c17081470502012c1be8abd033e0c644d284670692246c021856680970a0414187d30fea211c1fd80a900aa21346ff401d9b023c5c696801c808715cc2c6858b09ee13e4029821100f5010655f8b290da611441a88a1d166e01a44d289a31236249c4b38d3d0a12355434f842102d60b52003c0250026001c13486ca800f1c1c01280130002360400387b90f061dac56c8041109a1f7c56c87350b76049a020cf6f129e2cd45b7805713261aba003c0411ede1fc438380250026000455f87bf000e1dac0218066800f18cc6c08f6f00262afc39a80250e361efc369876b15b2019c51b8007124a268c3b8816d0a121eac3d78a1308321bac1b6877d0f76191402588491ac202e4052840d00c6398a003c6d30e6a2afc7028a371652253c59a8b6f12ce239c5bb80551a7a0a0c1fd84011066236414e80071002189c48189630cc201343a081f1054e13d404081cb09b5010601280131b02165c228807100821ee2038c01308a2165c7b787f10e0e2afc01287bf0ed60104033cad91b021cd42088f17004609f4473887511ba268c48b88ad1c5634f43d140579d2e21c437d82b31ac1013e47284f902ea1562025c16d0a12024420c82c90c8a0c4a021c5bb008336cc3868dd30876066a01bcc21014d00963b4803706361e1402581e100262afc59480250d2636043df8f6f0d0e015c02185750f560c144d289a3134e009c03589511236257410d88e5190e336c49584fd0aaa3624020816701fe0f844e0404380ae013c7b7803706361e1402581e100262afc39a80250d2636043df876b15b2010c0fb874d06ea2d2c0a18eef00ce26944d389a90d5e254447c8c87128e057459586fa808700940098719008601d47bc80710b1a080c355879c80eb16ec02e4057806e3dbc18d8785009607840098abf0e6a00946c085970b361dac56c805703ee0174038858d055101c60128061959204b202ec58b04d5015e300811a809f00dc18d8f6f0c021a1c3c2804b03c2004c55f8735165236043df86cb0da61144649876b08422b64702817f12a2246c4608d3d0bf20a7418240378ed2017402b89a512361dac56c8f6f0c66012c0f08013157e1cd459480250d2636043df80370aea22a47d0804f0df61abc0e88d610f66134478b403780ba015c4d288b10ed63dbc00980250d2600dc03b8ad90e6a36043df81f706ea266403a4037804a1c4c01287351b0200dc1b6837500c207da01bc013004a1dac319803700ba015c4d58817134a2b647b781e1157e1cd46c087bf00e2096c1d783b306760cf409d814703ee1abc440832902710176012871300262afc6c0859b08a2032402b89ab102e268c46589a511621dac56c8f6f0c661cd401286930f7e00dc021844d03ee017413f833d203625d4715829f064601f42e3404b8ed2012a02bc76b15b200940258f6f03c21cd40098d810f7e030c3d88bf1082207dc3d58abf0eb61e0c02b807681871dac012804b1ede004c39a8d810f7e030c064c013157e36042cd84510e6a00941ba807703ed030e55f859b08a21eb43dc805d00ef1c4c021405d95b207dc0a186af10e2134415686fa809f2afc2cd89a311ca15542ac89a5123622a44d48947124e269c59487830d961b4c05e811310aa07f468485dd09ee37ac4ef8c2b07ba325c43b837d04a5012e7b781e100262afc39a80251b021efc37586f30dee0c6c3b58ad9006e012c02e89a51346246c472804f06da10441ba837f06f61e9c0fb806100da22a47d0842a809f246c0098d81004a0c6c56c81e1157e1efc038804f0aea22a47d085550df61abc233843301aa303c26883e4809f2b640128693002636043df804f008601d63c9806680e322f4447831b0e6a1e0c36986c1176610640ea8649032e10fc3a1403795b20c6c0f08abf0e6a008c0c4874105c200dc37d87cf1ac21d0c35784d70a5a192443884190f061b4c2288ea480bb004c6c0802515b21cd43df804b004a07840098d810de60c6c37b86eb157e1cd43df8bad1e2e01741b6837506fe1e9c0fb80610aea01b46d286af09a21bec454891908e101b655f85750d961b4c6d280bb081a10040684061910204e41ad822c80bb1cd400987bf1b022eb478b8abf0f5e1d6c3c1804f00af15d46d2898e809f07840098abf0e6a2ca401287bf008607dc0a189990d5e22c42688a570df5012e56c81e10de60c6c37b86eb157e2ca4228859b0f4a168c3d4804306ba1edc0fb874d10360cf40a1814d01d200cc1d783b10d5e113402e87250e4e17442e681d10806)))) (q (q (ReplayFast.packedGroup 6 0x35840c181d7002e073c01a87b71c7620741a385b8801b07846678abf0aea0d347b787351e2e09f400a800d0c961b8c406803703a21abc093859709d100de55f85751e2e09f400a885516521b4c3a584511c6637f428486af099e135420c803908be0fc465f8921116e012c0c888b8802b020c1a48dba801b3c5c55f81e1199e15d442a86331ede1e7c00680150eb600dc3498711009a13543638d890e720914381404d9652151c0a386af008a1bec06a81d1032e10fc6b04045880224a426b8bdb0b4100de59480210e0e095c012854513be151c37d87b7028e005c35781d11ac1005613e86331ede2ca43cf80150d261c440228d8914420aec37d87b701aa0ddc5de401584fa3dbc59480210e0e1fc46f287b710ea253401b400d9e2e09f455f81e1199e21543198f6f16521e7c369874b08a238cc6fe8e490a1213540508419001a1a4c1158045032e0aec1668e86801b15d40f086d318b63dbc01087070f16003400a404783c218cc6678abf0aea0d347b7873516522cd45b7808f02263e844548ddd09ee1abc37d883307f6011c15582191ac2203413188e1103a21144778291006a1b4c22881d71116224c5d3894710aa0294212850a808f3dbc4198b6f129e3c5c13e804b11b2181c0238627101a07443a58b76808f1aec01087110d6607bc43281970332190c33a8d60808b343c3814013800e1dac56c8ccf16521cd47b78047026637247ce89fd002607dc0f086870dd6008438387f1063609fc02686d30e8e1f340248e57196624cc4b48044809b001c4fe80211f3a1f5c3b58ad90b6e372c35784bf0d36031c08e404984fe2ca43a387cd10ea23344b489170256023c2f34047800e27f4003876b15b23c5c13e80231ede1cd43eb87070fe2013428f804906361f0c12f88751176253445683351b1a012c72c831b0e6a2ca43b58ad90da63874142804703c101360038ccf0e0e1fc43b58ad91e2e09f40118f6f0e6a2ca4024831b0f86097c43a88791176245c45688a3066a023c089804b0a5216e441787b7036e04bc04e8137056a15740d3846a809706141a38c6c8093004c00340479b92001a022cb0909de140c28840438cee078466785751ede1bec3e786e91152135c5ed891d166a246c47d8941149e11242f1841900b61624363846710d100964548953167d00562a288550fa5004e38b8f9c800f004c3df8025000e0114023876b0e6a2afc6c08ad90b3615d46d286af002a1b2c29680af0df6373c0ae8785063635843a08f711652060c02189a51346254409e40438ca2060c4888c2f0f5e16cc16d836d017e206c167888d006a2f1a00acf7115b2360455f859b0aea369435780150eb61e143d08782802b360456c8abf16521a4c38d804d008607dc00a88eb04fe2a244d1836f11cd010e2ba859b062a01244d189a90086012a024c3150aea166c6178a130f5e012c46e89410bba176434183a70bde01240898917026a0e8c29f404b966a3774025404d8aea166c4548917123a2cd45978af1128230bc50985dd16fa24143de86010c9e0614588404b966a13dc1fd8b7715ae0072023c769008a009400386cf00261dac3df8735157e36047b78f1715b23b7c2cd8575134628dc472873b0e021552022c769000e1a4c012871b00261efc5948735157e36047b7804500aa07dc1ba876b15b209fc0a186af009a012c3a08d6115121e1418d87af0c0226944d487cd12a2251c0ae86fb0f9e14b458d864f1d0a18a40238624809701540fb833d04fe36041ba804b0f0a0c6c5b187ae809701540fb806300961e0c6e786fa809b004c55f8d810e6a0094003804500aa07dc1ba87bf0ed62b640a186af04fe3dbc2cb8451015e05846a0851d0a7a1bec02787411ac22a24026404f8df601540fb833d04fe012c026c785063613042b385731975012e02a81f704fe2a2403183691ac101167b78d810e6a009400386cf0d26004c3df879308223c5c3b58ad9004609f4022804b03ee0cf43d787cb134a268c4d581ef1162232c40b805118da36347158cd51c72171a025c025000e1b3c02b8007004a1b3c02540459e2e1dac56c827d004610443c98f6f1b02004c55f8735000e009438d87bf0b2e168c033804d0636180402281f705820cf443b88cd11be269419183af1906092c1098ab106b1011636780451ef2013c1038336809b1e4c01280070d9e004c3df8705009a1acc35881f7097200543378c8d0ea609bc10540678b2e0172031ca89202d0156367804500aa015e2c5821e80ab3de419b820700a612142c68202809f01742b5858d00a5013600380250d9e1c14358847f009701147bc839b0665010e4a38854800f1da4003401d966a013a003c013157e360400087070fe23dbc003801d0fb61b2c29686fb00861ee4268878480871bec0098abf1b02166c3df804302ba3584268831b0ca2012c6298ad90cd62692025ca351e0a0db40cb8d290f5d010e0098abf0aea36042cd87351652009438d87bf08223c5c3d78a11146e268c4d481f715b223944b38e39050e251c1ab830b0ab2155406c846d066e20040f784db0dfa1a8200ec013157e001c2ba8d810b363dbc3f8802500021cd438d87bf008600743c1876b15b236943d086ae808715d42cd870716520c6c08f8c53136e2ffc01389a5134626a405e806b1236259c4a38d3d09ee355442a85d907f6) (q (ReplayFast.packedGroup 6 0x3dbc3438601004e018403d80b900c602bc22182e70df6147c46384d70b76208428e8033088d01866c0805715b22afc3bc84cd0f0a0c6c7b7802700a607dc30081e10de62ca403d80630df635242dd86c70d92018445989a71b1e208c3d6407b95b2015c55f8d810ef20004266878506363dbc013805303ee09fc34381e103820e7c35780798c021bcc1828877031e17244bf89a50325009e30081e10de600042cd857500f226cc01381f701b200fa02bcad90f263c5c02b876903c2360418d827d0ef22afc7b7860100f2013c06d81f680f3166c182405780462b643b48f1704fa1e4c3bc8d81157e07845948f6f00ae074437d87cf0dd20524296804f03ee01d445d88f713461a8a03ac94f166a239c69e88d5006d015e78b827d0f261de46c08abf03c21abc3ed808100ae0dac02787cf0a9e07dc1c08b4f166a13ea02bc59b02923e8437d891718ce015a038c001044e1c442bb8ff680db0214000406b8002089c3ec8c331ece19d426381b3141501a6000838f1bd9018e217806280c302bc4af88fb1a82147429e841900c1019e0da87af0f560db437582410c92024420c850d149e291a031c53d1559014e000838f007e34546f683e901e62b2402986b109960172030c92b0641016e56482a480b300041aa832c803b15d468082b110b20072028c5750269013e02781b109960144440813880af19d45bf4051890a080a027c58d0b160182026c001060e00e4045831d0249012e3b3810d0fb90126000871309c222041114047917a249c46b8b191a1100de01b84fa801b00043f78355071e01cc6f6879d05e228fc0064045829a02b446b4037893e01f44e64035832a1ba200bc587052900562fd8573187d004e155839f0b4a1dc44f68a1306da0e2c7678dd4801b341c56440018ed20002003cca10d410006003876b002600043658935157e14b437d85210a5e1b2c3ed851f069a3dbc39a8ad903c200343438015002e02bc2178518802f0c6c3008ad91e2e008c3e1827d03ce00dc13e823d1176333c594801704fa256c4a088dd117615d42ce814106f230542ef82b70e4e1ca4097809d172206e418183e1129a238c2ab40178aea0a140e3880b0f6e1f4c4aa89510b7216544238815080621a427e846900fa0164250401586362afc29686fb0d961f6c39a8b2915b2253c00a815d0112358200ac31b15b2180478b87c304fa239a006c1e10a5a1bec2978f6f0e6a2ca4148818903a23c5c6b0880d04fa060c131800d111a23740e781d7182a067401a87b7103500360c1894f166a2dbc5c9824d1a8e0a8c5ba852909e60c3a000c013157e0d347b78735000e1dac56c8ccf001a005c38d86770002011445d8941008e008c00a404780262afc1a68735000e333c022894110aa249400b86770e0e00047b7800d063618042ba8b290ed62b6415589350da61d1c22882371b5219f472481f7005209fc19e804904a201e200ac31b0aea2ffc3008b291e2e1f0c13e83350ec2005445c88b70806012c29d81de808b001c00b86770e0e003418d876b15b2010c49a8747046e04c412f404386363c5c3e1827d04bd005e7b7800d063618040038ccf00262afc2ba834d0e6a1dac56c81e10d0e005c02a804305a21d041708d610d5e011c47b89251282256c026815d0df6135c02285e2809b2afc2ba8855063601543008b290da61d1c228852712b238142ee86fb02760e8448e8af1118219f40154047800e1dac56c873500860b8435787411ac2333c7b78013069a2afc00681e10d0e005c18d86010aea2cd445484f90df60a4c0ae874711cd010e0038ccf0ed62b6439a8f6f00260d3455f800d03c21a1c00b82ab0aea1e7c021888d11ba24944a0897d10aa011c0268145089a0d2400a83b504fe0d0a026cabf03c2333c1a6873510aa0c6c02a8b29009a277c028804f0bf216e4357881f0dea2884067803502ba35840c181d680ab1b1c2018a4b022501464608185068e32b2027c575028e02044c181230bee306c0c1863c809b09fc0fb804d0b820852026cb290dd636244ef87310e2a0082023cabf199e15d442a8b290da61d1c22882751b5238147248dfd03ee1abc04884d5072a0b2416789df05ee065c6b08183039d010e0038ccf0ed62b6439a8f6f00260d3455f800d03c21a1c00b831b0aea2ca44a78b3516de230404781131bba13dc2fc861310660fec14e86bb00420a7c19d833d03ee2e2460083e90e2a1ac200bc31b0aea2ca478b80230f8609f411e8015002e250442a87b7006e14a41428953022500de4608b310095005e13e8015047a1804594894f166a097c1e386131182377427b833d0b2a23644198897034e0804432400d800e333c0098abf069a1cd43b58ad90c66003411d80230e820b846b081f705221abc1b184510432078437d86e9008609b2006c007199e004c55f8575069a3dbc3b58ad9001a1f5433b8c950b2e005c45d89410bb2133c01b829106c61b4c6b08cb7024100de00386770bae0db43f8870b0026000464a8f6f0ed62b642e08f1704fa1d2c26382b50022089200bcccf157e2cd44548de90df500366678abf0aea0d347b7873503c2011c426888d1176237447b8925128225f400682910da611447028c5b1b52005c37d86af0432203200bcabf03c215d41a6873510aa2ca4369845118b636a46fe85dd0df61abc26a85f10432) (ReplayFast.packedGroup 6 0xbc3658451157e1b4c0f08925124e26945dd81f7003a013a012c02f002a114455f8f6f03c21ba437d80350e0e07d40128cce806b3c5c00a806b1b021de403180b9157e078437d84d7005e27fc37484511ede1b4c59481c10f9e00d40a480a1009e07dc5dd8a11134a273447c881b1809018e00a806b1e2e1bec6c08779005e1b4c357809b006b2afc01786d303c205240b6804f124e2a340fb4015806a0d4c3b58ad900021fbc01a82f100e607dc13f86e900c6019400081550df606d41de8d810fde00bc36987cf0a462aec00b8ff7083212ec2d2801480c71ba43b58ad900021fbc01a82f100e607dc13f8065005e14ac3578001077a36043b58ad90da61f3c6b58f97122e02445d388af002d00d601a8063009b150c02640638ed62b6478b827d0dd2018c032c0210fe203f47b740638dd200d47b787cf002e1bec01786d30002148c3b58ad91e2e09f41de8d8103c21694031887310ea32cc7c28af1122e1b1c364841b162213ec0be801880c700bc3698001077a36042d286fb0a460c1c0aa876b15b23c5c13e80230fde0784303860500c60d541e8829b0e260db43cb877b134a1ed437b81c301be31fa031c02f0da636042d286fb0a46000418381551e2e1fbc59481e103ee0e040dd8ab50c0a181c13e800106762d1c506891f0916273400c849f030a255c45b8cb0806b3c5c3b5802300020ef46c08ad91ede00bc01a836b00421c1c3f88a2500af1b4c357827d0ece020447387611a96001c49288b703c60e0473882a1042e092201ac6d30d5e3dbc374852b0df600d401087f112dd01462d285be806b026c00083bd1b021f3c6b5891715962e9c4a588af00ca07da017c035005e00f63c2806d0f8500be01e802f006a000430d86690f2500f601a800104e6127449a87850cde15b401e402f80a2015c3b5802e80af00d4000806d0c361f0a028c0351ede1d6c00080510c361e4c266856d10e21dac01086e90df61abc34d8ad880a300043c28e690f8500d63b58769006a24d46c0805700f6014400080350fda08740318caf15b200c438380770635018e03181be80ef3dbc37d87cf0c9e26444a68b13133a065c41f8f1704fa21d2028c03500ae0224049809700f21b7c00082730d0a1fb44b98b47087a014414b809d195e1f6c7b780770d5d027617883d70b7633942b5407795b22afc0e0802300ee3c5a03cc00104e61a143f68d2280a3015c01a8093012e32bc0448ad9157e1abc03c803300a204c204bc0010fda1b3c3848308812701ec02b8035000232bc7b78ad90df600c4357831b0c9e1a6a044c08900c301846c0408b80020d54076408980ae00d403d8083800202cc383407b806a00b4000407995b21fc478b8abf0d5e09f40194077810209f443c8761031e205442988b70afe160427d8ad3030a20cc31e80930181017e10e8382807b0bc4438803d17d1015e02f80358ed61da402b8077006a01e4000815502de14e414d8b4706be1c4c11f407980ae01dc01a8e9915b2133478b87cf00461abc3ee808109f6245c5658b070876065c2568a74806b000402b8f6f0fde2b6418d803505e2322403986af009607dc040810d168a1bea01acf6f063618040f0805700c236043798001006a2b640118f1704fa239c43c88730ec2256c40a8af1116e24ac67788c1021a1bec3e78cb50472107435d801909f60a843ee833b053501de03b87f100423dbc56c80790ada21c437d86e90d361aba03cc07700ae1fc40108f6f15b23c5c13e8e990df61ba465a407780ae1c1c0108f6f00021fbc56c831b00ee0bc403981f704fe05c408686fa80ef1a1c18d805700c2360438387f1144a00847b78ad903c22ca40118f1704fa097c45d895b01f2336c67781710df614d402686af012e001c43b8cb31a3a25a41fd821711a2105c48382491e6101860008ad90c361da44fe8e6916b60c6c7b780210e0e008c78b836d008609f40b888bb0df6046415b40578ed20784000802f0c360c6c3ec8f270e0e1bb4667860915b201b478b827d00422afc7b786870aea001c43b8875196607bc4998969080623446f7810e805f1da46c08027144a1c1c3bc8abf03c23dbc20386fb021207847b78d81004e28943bc8707157e101c37d81c115b200041cf802f0ada018c18d86870d5e01440fb827f00f1014600082f106aa0e3c01f8ef71bda33941e6820c805f07847b78d81004e28943bc8707157e101c37d87f100422b640118f17005e1a1c121402f9e2e09f47b78d81157e07840e886750d5e020401981110fb610cc3fc80910f1a15c4233833f1ab200bc4b4884f018100ce2ba818e804f1da40138779157e2b6401980510f0a35847b7880d0002015c268869104f235b202bc75d03061de46c08abf03c22ca435787db17ea0204171898318c22cf436386c900a622cc45688b50b0220a40fb8c87165e20544a380570b4617242e1882680af015c41187b080af1c84618835c80a3360456c80010e9a0d54721805300a21abc48b8fa080672b640138d611ede36040f087931e2e09f4019831b034218046ed8cda8067360401387790f261d3478b802315b235847b78183157e078403b859b029215d406b86fb0a7a1c4c219880d01aa065c1f586b908ce12e41b3855508ba24cc017888f03a5009e3b481e11b02000402b84cd06361bcc3c282ab03821de455f8ad9073e))) (q (ReplayFast.packedGroup 6 0x163b480090d962b640028f1704fa001c6b080011ede002c3ec89351e4e078469f8706801700243658001001600b4013400b9b023dbc00486cb15b2001c6b080051e2e1c1c009893704d20c6a004c76915b22afc0038d61000a3c5c59480011ede002466787d90aea002c0388f2706361b4c228817a80173dbc56c80051e2e09f40038d6100421c1c3f88d3f078207843258651126a0c6c36984510e1633e43c440099ede2b6455f80071ac2001478b8b2900023604005802d004e07843bc86d308a21d3400486af002a016402d831b03423bbc66d83870712256c52c880a802b09f42ba81490176055c01a8508801736047b78ad9000a3c5c13e80071ac2008438387f1126e0c6c009800b03ee0e0400a86d308a232ac798801119f500561e0865d0e91004e3838d611ede09f469f81e08017001478b8ad91ede001c6b08707126e0c6c3f88021030609f455f8b290046002c00986d308a232ac00888770ec20f0420c8969116e19746e2864116ea057c3758c970d3d004e56c80051e2e09f4011801306da1c3421d8649032e239c6eb400b862a3c5c56c80071ac224dc18d827d0aea166c0ec88b910f21bec1fd88151142228c27c85591d2e1b4c12a800b084a05d442f88f2802700041aa80c5066603cc5b440058ed61da400080130fda00b456c8f6f0fe200143088d80800b004c0008abf004a166c00a802903ee00fc72180d90d5e3e842ba8004805300040168031000e358413f802f0aea00cc4c74015804a004c000802d157e1fb4369801503ee00fc06c808b0aea0bcc5ce86af127a24ca00ac0250da62afc2cd8013000200b438382ab04fe270c82e8c4d124a245c451818b002a15d4019816d0dfa01f45ce80e3005100960098001005a00ac01281f6807316ec6d8402f84fe41a418d402b80021fb41aa838f007e022c07982f316d205643ca83d304e20a5a012c0010026001c6b0802d0e0e00c482e894d17c60acc072831a80271da40094015957e1b2c4f44013800202143b58d810ef23dbc0038d6103c22b643a6806903de004c3698027144a1c1c41c8a811611004e56c8d811ede2afc0038d6103c2004c52e870680273dbc3bc80070e9a014c6c08501000200fc06c8ad9157e078400a831b0d9615d405d8b9d11ca268c00940158952014a003c02f000e1d2c0368782800f1da40038025002a37246c040258ed6001c00a8025112a00bc0008d8108a21fc456c8f17095609f43658673043a02da012c015000e360400087ed0c2100563cf8001000e1fb401786d3005a3dbc3f880151e2e009445f876b0f9e2b6413e8879102a35ac357808705f10096012831b1e2e00bc369800700022ca43f68abf08a21b2c01586eb080a08743b586af15b2310c1a5402b805e009418d8007000200b438380310ed6017c0154025805e1b4c0038001005a1c1c01886f912f61bec34280e70ed608740154015800e000401687f11ede005459c831a802b0004178802f0da6001c0168707006209cc3f686330df225ec04186fb08a21a144b98b47178a0db41c781171e61001e3b48025000e01b46c0400783c2005418d86f30f3e3dbc300802f0da600e40108707008200bc3698f6f03c2005418d86f3007200844bd86fb0e0e000401282f10556180434381c10fde138403981f70086161c3b5844f15b209fc4e18007124a256c0fd81f901322ea42054043805e1b4c2d28989031500e601786d303c2005418d86f30f3e3dbc3008039157e11443bc84a9009e07dc4d985d4807300bc36981e1002a0c6c3798001004a0bc47b786010d0e1fbc3b5807315b207dc4e1895b13463ba40cb8be706da1ed42d28016804b3dbc00a8687005e1b4c01280210e0e00e46c080199e2e1dac56c827d0046078418d86ed0c022ca400080431cae21cc3b08007196622ec4ad842115e222dc0f7840319de289c63e801905420c5c6f781f680731e7c0f080150636009438386ed00423dbc300802f0da600e4020cabf0d961de42548040807300bc369802500423dbc0f0801506361c1c376897b0df618040268707004200bc3b5802b9e2e2b640118056804b3c5c7b7801506361804343802f0da62ca40f08001004a360466789fd1ece2afc22886cb08b601542ba895908ea239c2df901f129a245c4ad80a301422b64460808f005500963cf801506363dbc01786d303c2009455f84510ef212a402783be804b00bc7b780150d0e007478b831b0c0201343b58ad904fa1b4c35787670136014400b401d86361b4c0f086fb003a36044fe8abf08a2071200ec523083e180400086f310a225ec64989f9157e1aec2cb858700ba2d7200ac015005e0074000835313fe1ba40368d811ce607dc3bc8451157e3dbc59481e10f9e00943b58ad904fe01d2012c8f7124a268c033401d802a3dbc012801d0e0e1fc433a8f17005e114455f86d300021b2c0228d81199e1dac56c857504fa09540c788e710f222e420c86af124a250440a83f1060e00e460483a0808b2afc3cf813f0ba9007600a806b0ef23604012843d1e2e00bc2288abf0c663dbc3698b290d9600740b685090142407c56c802304fa00d402781f717760e0450889a51346181c30281cd117a232c402888511ae216c0228247046900d659481e1000215d401a8877142224cc4d281f706aa382a01acc2b039a155474f82b0803b) (q (ReplayFast.packedGroup 5 0xb8c0048abf0eba260c3a28ccf0df622ac3c24009800a2b64000849d000e35846e487850f06006c00f86fb139202c2002c7690ed6000400287ef000e002c6b08ad9001e0024168802305c61abc0aa800d1d5e08ba006c0011912004c3f780731ede001c406879d16ba0d7c1d48691003a125c0468f508013003c004801700090026002800f001600440fb800919821e5c094400980020d544fe8d811ede2b640038d61101a07843f7800d0f3a3c5c56486d904fa00240a9827706360c4400a85430091005638980010fde0d543ce8ac902a6001c36c82770d22077408884bb078500460058005001e27f46c08f6f15b2001c6b0880d03c2375413f80111982084400a851f00523c5c004831b003201bc36940199e2e09fc18a81830b4a00643038605004a25344568b93013d00a6002801300950056002827f000e27f46c08dd51ac2060c0f080150d5e004c78b8009063600a4369853900dd00a678b8315000e358400285a50032181c3028025129a245c5c9807e804b0e045978acb0f6a36d437b80de80333c5c1e0871f01a500560408c611676032a009c0010f2e31243f7800702aa0bcc1eb8a3f16150046002800f00021fbc0088ac90026147c36a40138002001400780111592054c75787ef000e002c36c82770d762b6413f89fd1b023dbc6b08183101a07840098f1706220f0400486070c0a0c6c00a85390da900566c083811ede001c40681e1000200143f786d30b4a005434886fb008e29844d2894d0f6a2e9c37b81c2802b00043f784e1089d004e13f818316520bcc3578c610e8a22cc45686fb15e22e9c43a8be306363a643698d09115e02540e68be48023002c56c827f000a003c4fe8d8100023dbc0038d6103062ca440681e10fde1e745ae833b09160a7c45988ad116a2bc456588c915fe21d440a86010c0a0c6c0088013002a3c5c6da8cd501221a6406e81810df5005674c814e80271b4c3b3852307521bea008cf6f09162b64594808f006e0fc43e784e708f212da007c00b1ede2b640038d61101a078400080050fde008438387f1107225340078d8100c20ef4369801920ba02ac0fb400f83c2001c6b08707107225344b28021144a2c240f780071ac220e44a683c120ba3c5c03481f6801700040168f6f0fe21c1c0108ad9000e3584002800100223604041800f0016008c17186af03fe007c37d89c90cba00ec68282930d4900466e4800480171c1c01080071ac200040028083001e002c0fb8795085a004c78b83c10022197432084310df5004e000806901de02d4688400b830609fc82e894d115a359463086fb03fe1aba002c76b0009002637986010eed) (ReplayFast.packedGroup 3 0x61dac3b48001007a0012000c0050002001c3ec861b0c221d2a003c00500161abc7b78ad9001207840038d610f261e0c6c0800d157e1de40138707144a1024165400d800a1e4c00586af19121e0a005c00515b2001c6b08f6f03060024406874517ea1bec010800d13fa002c3c2400d800a2b640038d6105c600243ae8abf1306333c0138782801700144fe8e990f0500263b5800b0ed200247b7400b800a1e1449a874680130004002849d0016002455f8ad90eb600343c18961015e15d401c400d800a000424e83930bad002e3578f71000a2b640038d610306)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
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
  intro h41 h42 h60 h61 h62 h103 h122
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u72 := (R u103 (R u71 Z303 71) 103)
  have u67 := (R u103 (R u71 Z310 71) 103)
  have u79 := (R u103 (R u71 Z312 71) 103)
  have u87 := (R u103 (R u71 Z313 71) 103)
  have u39 := (R u103 Z1958 103)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3319,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1028 u5 5),Z4057,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u42 Z1707 42),(R u57 Z2490 57)⟩,⟨⟨(R u42 Z437 42),Z3496,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u57 Z1225 57),Z4148,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u103 Z1889 103),Z2690⟩,⟨⟨(R u6 Z641 6),Z3663,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1414,Z2170,(R Z2829 u39 39)⟩,⟨⟨Z858,Z3829,Z858,Z858⟩,Z1547,(R u42 Z2342 42),(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3357,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1074 6),Z4078,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1760,Z2557⟩,⟨⟨Z490,Z3531,Z490,Z490⟩,⟨(R Z1292 u58 58),Z4164,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1926,(R Z2722 u61 61)⟩,⟨⟨(R u70 Z677 70),Z3715,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1449,(R u42 Z2224 42),Z2862⟩,⟨⟨Z907,Z3881,Z907,Z907⟩,Z1589,Z2389,Z3216⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3417,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u7 Z1116 7),(R Z4099 u60 60),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1802,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z551,Z3578,Z551,Z551⟩,Z1354,(R u103 (R u71 Z1997 71) 103),Z2757⟩,⟨⟨Z749,Z3759,Z749,Z749⟩,Z1484,Z2266,Z2892⟩,⟨⟨Z951,Z3939,Z951,Z951⟩,Z1620,(R u103 Z2425 103),(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z368,Z3451,Z368,Z368⟩,⟨Z1178,Z4128,Z1178,Z1178⟩,Z1849,(R Z2672 u60 60)⟩,⟨⟨Z590,Z3619,Z590,Z590⟩,Z1387,(R u103 Z2042 103),Z2800⟩,⟨⟨(R u1 Z795 1),Z3792,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1523,Z2306,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u61 61)⟩,⟨⟨Z996,Z4026,Z996,Z996⟩,(R u1 Z1653 1),Z2460,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1048,Z4063,Z1048,Z1048⟩,Z1722,(R u57 Z2499 57)⟩,⟨⟨Z459,Z3505,Z459,Z459⟩,⟨(R u57 Z1232 57),Z4152,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1903 u69 69),Z2694⟩,⟨⟨(R u6 Z650 6),Z3670,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1419,(R Z2191 u41 41),(R u103 Z2835 103)⟩,⟨⟨Z868,Z3833,Z868,Z868⟩,Z1553,Z2359,Z3096⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3376,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1086 70),Z4083,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u103 Z1773 103),(R Z2565 u58 58)⟩,⟨⟨Z500,Z3547,Z500,Z500⟩,(R Z1316 u89 89),(R u70 Z1941 70),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z691 7),Z3721,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1454 u61 61),Z2230,Z2875⟩,⟨⟨Z916,Z3885,Z916,Z916⟩,Z1597,Z2398,Z3231⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3427,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u7 Z1124 7),Z4105,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1825,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z570,Z3589,Z570,Z570⟩,(R (R Z1371 u89 89) u123 123),(R u103 (R u71 Z2003 71) 103),Z2766⟩,⟨⟨Z760,Z3763,Z760,Z760⟩,Z1493,(R Z2270 u106 106),Z2902⟩,⟨⟨Z965,Z3965,Z965,Z965⟩,Z1627,Z2437,Z3273⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3458,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1187,Z4132,Z1187,Z1187⟩,Z1857,Z2677⟩,⟨⟨(R Z602 u5 5),Z3632,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1402,Z2049,Z2805⟩,⟨⟨(R u1 Z808 1),Z3805,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1532,(R Z2324 u105 105),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z1001,Z4032,Z1001,Z1001⟩,(R u65 Z1670 65),Z2466,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3333,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1057,Z4069,Z1057,Z1057⟩,Z1742,(R u57 Z2506 57)⟩,⟨⟨Z474,Z3512,Z474,Z474⟩,⟨Z1271,(R Z4156 u62 62),Z1271,Z1271⟩,(R u6 Z1914 6),Z2699⟩,⟨⟨(R u70 Z661 70),Z3690,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1425,Z2195,Z2843⟩,⟨⟨Z895,Z3840,Z895,Z895⟩,Z1564,Z2371,(R u122 Z3197 122)⟩⟩,⟨⟨⟨Z161,Z3384,Z161,Z161⟩,⟨(R u70 Z1095 70),(R Z4087 u60 60),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u103 Z1778 103),(R Z2590 u113 113)⟩,⟨⟨Z516,Z3566,Z516,Z516⟩,Z1330,(R u70 Z1949 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z700 7),Z3735,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1476 u89 89) u125 125),(R u42 Z2238 42),Z2881⟩,⟨⟨Z926,Z3890,Z926,Z926⟩,Z1610,(R u103 Z2410 103),(R Z3235 u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3436,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1130 7),(R Z4110 u60 60),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1837,Z2651⟩,⟨⟨Z576,Z3598,Z576,Z576⟩,Z1375,Z2022,Z2782⟩,⟨⟨Z778,Z3778,Z778,Z778⟩,Z1509,Z2276,Z2907⟩,⟨⟨Z974,Z3987,Z974,Z974⟩,Z1636,Z2442,(R (R Z3290 u60 60) u62 62)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3472,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1204,Z4139,Z1204,Z1204⟩,(R (R Z1875 u5 5) u39 39),Z2681⟩,⟨⟨Z613,Z3645,Z613,Z613⟩,Z1406,(R u42 Z2130 42),Z2810⟩,⟨⟨(R u65 Z824 65),Z3816,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1536,(R (R Z2328 u105 105) u125 125),(R u57 Z3011 57)⟩,⟨⟨Z1008,Z4042,Z1008,Z1008⟩,Z1693,Z2479,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3341,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1067 6),(R Z4074 u60 60),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1746,Z2545⟩,⟨⟨Z481,Z3519,Z481,Z481⟩,⟨Z1277,(R Z4160 u62 62),Z1277,Z1277⟩,(R u6 Z1921 6),Z2706⟩,⟨⟨(R u70 Z670 70),Z3708,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1431,(R (R Z2220 u105 105) u123 123),(R Z2854 u87 87)⟩,⟨⟨Z900,Z3866,Z900,Z900⟩,(R (R Z1584 u79 79) u87 87),Z2383,(R u122 Z3202 122)⟩⟩,⟨⟨⟨Z187,Z3390,Z187,Z187⟩,⟨(R u70 Z1102 70),Z4094,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1786,Z2616⟩,⟨⟨Z527,Z3572,Z527,Z527⟩,Z1346,(R u103 (R u71 Z1988 71) 103),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z706 7),Z3749,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1480 u89 89) u125 125),Z2256,Z2885⟩,⟨⟨(R (R Z945 u67 67) u87 87),(R Z3933 u60 60),(R (R Z945 u67 67) u87 87),(R (R Z945 u67 67) u87 87)⟩,Z1615,(R u103 Z2416 103),Z3247⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3443,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1170,Z4124,Z1170,Z1170⟩,Z1844,Z2659⟩,⟨⟨Z580,Z3613,Z580,Z580⟩,Z1380,(R Z2033 u39 39),Z2788⟩,⟨⟨(R (R Z787 u72 72) u79 79),Z3784,(R (R Z787 u72 72) u79 79),(R (R Z787 u72 72) u79 79)⟩,Z1516,(R (R Z2299 u41 41) u61 61),Z2911⟩,⟨⟨Z978,(R Z4011 u62 62),Z978,Z978⟩,Z1640,Z2456,Z3294⟩⟩,⟨⟨⟨Z424,Z3486,Z424,Z424⟩,⟨(R (R Z1213 u72 72) u87 87),(R Z4144 u60 60),(R (R Z1213 u72 72) u87 87),(R (R Z1213 u72 72) u87 87)⟩,(R u103 Z1881 103),Z2685⟩,⟨⟨(R (R Z628 u69 69) u79 79),Z3654,(R (R Z628 u69 69) u79 79),(R (R Z628 u69 69) u79 79)⟩,Z1410,(R (R u42 (R Z2140 u41 41) 42) u58 58),Z2817⟩,⟨⟨Z847,Z3825,Z847,Z847⟩,Z1540,Z2333,(R u57 Z3015 57)⟩,⟨⟨Z1019,Z4048,Z1019,Z1019⟩,Z1699,Z2484,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3320,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1035,(R Z4060 u60 60),Z1035,Z1035⟩,(R u42 Z1710 42),(R u57 Z2493 57)⟩,⟨⟨(R u42 Z440 42),Z3498,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u57 Z1226 57),Z4149,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u103 Z1890 103),Z2691⟩,⟨⟨(R u6 Z644 6),Z3665,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1415,Z2175,(R Z2832 u39 39)⟩,⟨⟨Z860,Z3830,Z860,Z860⟩,Z1549,(R Z2353 u62 62),(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3372,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1076 6),Z4080,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1768 u39 39),Z2560⟩,⟨⟨Z493,Z3540,Z493,Z493⟩,⟨(R Z1293 u58 58),(R (R Z4165 u60 60) u62 62),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1935 70),Z2723⟩,⟨⟨(R u70 Z679 70),Z3716,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1450 u61 61),(R u42 Z2225 42),Z2863⟩,⟨⟨Z909,Z3882,Z909,Z909⟩,Z1593,Z2392,Z3221⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3422,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u7 Z1118 7),(R Z4100 u62 62),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1820,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z553,Z3579,Z553,Z553⟩,Z1356,(R u103 (R u71 Z1999 71) 103),Z2759⟩,⟨⟨Z752,Z3760,Z752,Z752⟩,Z1486,Z2267,Z2896⟩,⟨⟨Z952,Z3947,Z952,Z952⟩,Z1621,(R Z2431 u79 79),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3452,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1181,(R Z4129 u60 60),Z1181,Z1181⟩,Z1850,Z2674⟩,⟨⟨Z596,Z3620,Z596,Z596⟩,Z1389,(R u103 Z2043 103),Z2801⟩,⟨⟨(R u1 Z798 1),Z3800,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1528,Z2311,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z998,(R Z4029 u60 60),Z998,Z998⟩,(R u1 Z1656 1),Z2461,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1051 u69 69) u87 87),Z4064,(R (R Z1051 u69 69) u87 87),(R (R Z1051 u69 69) u87 87)⟩,Z1725,(R u57 Z2502 57)⟩,⟨⟨(R Z469 u106 106),Z3508,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u57 Z1234 57),Z4153,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1905,Z2695⟩,⟨⟨(R u6 Z651 6),Z3674,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1420,(R Z2192 u41 41),Z2837⟩,⟨⟨Z872,Z3835,Z872,Z872⟩,Z1555,Z2363,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3378,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1089 70),Z4084,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1774,(R Z2566 u58 58)⟩,⟨⟨Z503,Z3550,Z503,Z503⟩,Z1322,(R u70 Z1944 70),Z2729⟩,⟨⟨(R u7 Z694 7),Z3722,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1457,Z2232,Z2876⟩,⟨⟨Z919,Z3886,Z919,Z919⟩,Z1604,Z2401,(R Z3232 u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3432,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1126 7),Z4106,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1828,Z2647⟩,⟨⟨Z572,Z3591,Z572,Z572⟩,(R (R Z1372 u89 89) u123 123),(R u103 (R u71 Z2004 71) 103),(R Z2777 u62 62)⟩,⟨⟨Z761,Z3767,Z761,Z761⟩,(R Z1505 u62 62),(R Z2271 u106 106),Z2903⟩,⟨⟨Z966,(R Z3973 u60 60),Z966,Z966⟩,Z1633,Z2438,Z3274⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3469,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1189,Z4133,Z1189,Z1189⟩,Z1860,Z2678⟩,⟨⟨(R Z604 u5 5),Z3641,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1403,Z2051,Z2806⟩,⟨⟨(R u1 Z809 1),Z3806,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1533,(R (R Z2325 u105 105) u125 125),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z1002,Z4036,Z1002,Z1002⟩,(R u65 Z1673 65),Z2474,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3335,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1060 6),Z4071,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1743 u106 106),Z2511⟩,⟨⟨Z477,Z3514,Z477,Z477⟩,⟨Z1272,Z4157,Z1272,Z1272⟩,(R u6 Z1915 6),Z2700⟩,⟨⟨(R u70 Z664 70),Z3691,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1427,Z2214,(R u103 Z2844 103)⟩,⟨⟨Z896,Z3841,Z896,Z896⟩,Z1567,(R Z2377 u106 106),Z3198⟩⟩,⟨⟨⟨Z162,Z3385,Z162,Z162⟩,⟨(R u70 Z1097 70),(R Z4088 u62 62),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1780,Z2594⟩,⟨⟨(R (R Z521 u67 67) u79 79),Z3568,(R (R Z521 u67 67) u79 79),(R (R Z521 u67 67) u79 79)⟩,Z1339,(R u70 Z1950 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z701 7),Z3737,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1477 u89 89) u125 125),Z2241,Z2882⟩,⟨⟨Z928,Z3907,Z928,Z928⟩,Z1612,Z2411,Z3236⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u72 72),Z3437,(R (R u70 (R Z280 u69 69) 70) u72 72),(R (R u70 (R Z280 u69 69) 70) u72 72)⟩,⟨Z1132,(R Z4111 u62 62),Z1132,Z1132⟩,Z1839,Z2653⟩,⟨⟨Z577,Z3602,Z577,Z577⟩,Z1376,Z2023,Z2783⟩,⟨⟨Z781,Z3780,Z781,Z781⟩,Z1510,Z2278,Z2908⟩,⟨⟨Z975,Z3999,Z975,Z975⟩,Z1637,Z2443,Z3291⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3479,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1207,Z4140,Z1207,Z1207⟩,(R (R Z1876 u5 5) u39 39),Z2682⟩,⟨⟨Z616,Z3651,Z616,Z616⟩,Z1407,(R u42 Z2132 42),Z2811⟩,⟨⟨(R u65 Z830 65),Z3817,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1537,Z2329,(R u57 Z3012 57)⟩,⟨⟨Z1009,(R Z4045 u60 60),Z1009,Z1009⟩,(R u42 Z1695 42),Z2480,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3351,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1069 6),(R Z4075 u62 62),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1748,Z2547⟩,⟨⟨Z484,Z3521,Z484,Z484⟩,⟨Z1281,Z4161,Z1281,Z1281⟩,(R u6 Z1923 6),Z2707⟩,⟨⟨(R u70 Z673 70),Z3710,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1439,(R Z2221 u123 123),Z2859⟩,⟨⟨Z902,Z3868,Z902,Z902⟩,(R (R Z1585 u79 79) u87 87),Z2385,(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z3403,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨(R u70 Z1103 70),Z4096,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u103 Z1789 103),Z2618⟩,⟨⟨Z528,Z3574,Z528,Z528⟩,Z1347,(R u103 (R u71 Z1991 71) 103),Z2753⟩,⟨⟨Z739,Z3756,Z739,Z739⟩,Z1481,Z2257,Z2888⟩,⟨⟨(R (R Z947 u67 67) u87 87),(R Z3934 u60 60),(R (R Z947 u67 67) u87 87),(R (R Z947 u67 67) u87 87)⟩,Z1616,(R u103 Z2419 103),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3445,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1172,Z4125,Z1172,Z1172⟩,Z1846,Z2660⟩,⟨⟨Z584,Z3614,Z584,Z584⟩,Z1381,(R Z2034 u39 39),Z2790⟩,⟨⟨(R (R Z789 u72 72) u79 79),Z3786,(R (R Z789 u72 72) u79 79),(R (R Z789 u72 72) u79 79)⟩,Z1517,(R (R Z2301 u41 41) u61 61),(R u57 Z2920 57)⟩,⟨⟨Z982,Z4018,Z982,Z982⟩,(R u1 Z1644 1),Z2457,Z3295⟩⟩,⟨⟨⟨(R u42 Z425 42),Z3488,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R (R Z1214 u72 72) u87 87),(R Z4145 u62 62),(R (R Z1214 u72 72) u87 87),(R (R Z1214 u72 72) u87 87)⟩,Z1883,Z2686⟩,⟨⟨Z633,Z3656,Z633,Z633⟩,Z1411,(R (R u42 (R Z2141 u41 41) 42) u58 58),Z2819⟩,⟨⟨Z849,Z3826,Z849,Z849⟩,Z1541,(R u42 Z2334 42),(R u122 Z3089 122)⟩,⟨⟨Z1022,Z4049,Z1022,Z1022⟩,(R u42 Z1701 42),Z2485,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3321,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1037,(R Z4061 u62 62),Z1037,Z1037⟩,Z1716,(R u57 Z2496 57)⟩,⟨⟨Z442,Z3500,Z442,Z442⟩,⟨(R u57 Z1229 57),(R Z4150 u60 60),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u103 Z1892 103),Z2692⟩,⟨⟨(R u6 Z647 6),Z3666,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1416,Z2177,Z2833⟩,⟨⟨Z863,Z3831,Z863,Z863⟩,Z1550,Z2357,(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3373,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1077 6),Z4081,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1769 u39 39),(R Z2562 u58 58)⟩,⟨⟨Z495,Z3545,Z495,Z495⟩,⟨(R Z1294 u58 58),(R Z4166 u60 60),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1938 70),(R Z2724 u61 61)⟩,⟨⟨Z682,Z3718,Z682,Z682⟩,(R Z1451 u61 61),(R u42 Z2227 42),Z2866⟩,⟨⟨Z911,Z3883,Z911,Z911⟩,Z1594,Z2394,Z3228⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3424,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u7 Z1120 7),Z4101,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1823,(R Z2643 u113 113)⟩,⟨⟨Z559,Z3585,Z559,Z559⟩,Z1365,(R u103 (R u71 Z2000 71) 103),Z2760⟩,⟨⟨Z755,Z3761,Z755,Z755⟩,Z1487,Z2268,Z2897⟩,⟨⟨Z957,Z3951,Z957,Z957⟩,Z1623,Z2435,Z3264⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3454,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1184,(R Z4130 u62 62),Z1184,Z1184⟩,Z1851,Z2675⟩,⟨⟨Z599,Z3621,Z599,Z599⟩,Z1392,(R u103 Z2045 103),Z2802⟩,⟨⟨(R u1 Z804 1),Z3801,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1529,Z2317,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z999,(R Z4030 u62 62),Z999,Z999⟩,(R u1 Z1659 1),Z2463,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1053 u69 69) u87 87),Z4067,(R (R Z1053 u69 69) u87 87),(R (R Z1053 u69 69) u87 87)⟩,Z1731,(R u57 Z2503 57)⟩,⟨⟨(R Z472 u106 106),Z3509,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u57 Z1235 57),Z4154,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1909 6),Z2696⟩,⟨⟨(R u6 Z653 6),Z3677,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1421,(R Z2193 u41 41),(R u103 Z2838 103)⟩,⟨⟨Z882,Z3837,Z882,Z882⟩,Z1560,Z2365,(R u122 Z3195 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3380,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1091 70),Z4085,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1775,(R Z2567 u58 58)⟩,⟨⟨Z504,Z3563,Z504,Z504⟩,Z1325,(R u70 Z1946 70),Z2730⟩,⟨⟨(R u7 Z695 7),Z3724,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1462,(R u42 Z2234 42),Z2878⟩,⟨⟨Z921,Z3887,Z921,Z921⟩,Z1608,(R Z2404 u39 39),(R Z3233 u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3433,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1127 7),Z4107,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1831,Z2648⟩,⟨⟨Z574,Z3593,Z574,Z574⟩,(R Z1373 u123 123),(R u103 Z2005 103),(R Z2778 u62 62)⟩,⟨⟨Z763,Z3775,Z763,Z763⟩,(R Z1506 u62 62),(R Z2273 u106 106),Z2904⟩,⟨⟨Z972,(R Z3975 u62 62),Z972,Z972⟩,Z1634,Z2439,Z3284⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3470,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1200,(R Z4137 u60 60),Z1200,Z1200⟩,Z1869,Z2679⟩,⟨⟨(R Z606 u5 5),Z3642,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1404,Z2054,Z2807⟩,⟨⟨Z814,Z3808,Z814,Z814⟩,Z1534,(R Z2326 u125 125),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z1003,Z4040,Z1003,Z1003⟩,(R u65 Z1679 65),Z2476,Z3305⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3337,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u6 Z1063 6),Z4072,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1744 u106 106),Z2541⟩,⟨⟨Z478,Z3515,Z478,Z478⟩,⟨Z1274,Z4158,Z1274,Z1274⟩,(R u6 Z1918 6),Z2703⟩,⟨⟨(R u70 Z667 70),Z3696,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,(R (R Z2217 u105 105) u123 123),(R u103 Z2846 103)⟩,⟨⟨Z897,Z3854,Z897,Z897⟩,Z1573,(R Z2381 u106 106),Z3199⟩⟩,⟨⟨⟨Z163,Z3386,Z163,Z163⟩,⟨(R u70 Z1099 70),Z4089,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u103 Z1783 103),Z2600⟩,⟨⟨(R (R Z522 u67 67) u79 79),Z3569,(R (R Z522 u67 67) u79 79),(R (R Z522 u67 67) u79 79)⟩,Z1344,(R u70 Z1951 70),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z703 7),Z3739,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1478 u125 125),Z2254,Z2883⟩,⟨⟨Z933,Z3911,Z933,Z933⟩,Z1613,(R u103 Z2413 103),(R Z3237 u61 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3439,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1163,Z4112,Z1163,Z1163⟩,Z1841,Z2654⟩,⟨⟨Z578,Z3610,Z578,Z578⟩,Z1377,Z2025,Z2784⟩,⟨⟨Z784,Z3782,Z784,Z784⟩,Z1511,(R (R Z2297 u41 41) u61 61),Z2909⟩,⟨⟨Z976,Z4001,Z976,Z976⟩,Z1638,Z2444,Z3292⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3481,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R (R Z1210 u72 72) u87 87),Z4141,(R (R Z1210 u72 72) u87 87),(R (R Z1210 u72 72) u87 87)⟩,(R (R Z1878 u5 5) u39 39),Z2683⟩,⟨⟨Z625,Z3652,Z625,Z625⟩,Z1408,(R u42 Z2135 42),Z2813⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3823,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1538,(R u42 Z2330 42),(R u57 Z3013 57)⟩,⟨⟨Z1013,(R Z4046 u62 62),Z1013,Z1013⟩,Z1696,Z2482,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3352,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1071 6),Z4076,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1749,Z2548⟩,⟨⟨Z486,Z3522,Z486,Z486⟩,⟨Z1283,(R Z4162 u60 60),Z1283,Z1283⟩,(R u6 Z1924 6),Z2710⟩,⟨⟨(R u70 Z674 70),Z3712,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1442,(R (R Z2222 u105 105) u123 123),Z2860⟩,⟨⟨Z903,Z3875,Z903,Z903⟩,(R (R Z1586 u79 79) u87 87),Z2386,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z3410,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1105,Z4097,Z1105,Z1105⟩,Z1799,Z2619⟩,⟨⟨Z530,Z3575,Z530,Z530⟩,Z1348,(R u103 (R u71 Z1993 71) 103),Z2754⟩,⟨⟨Z745,Z3757,Z745,Z745⟩,Z1482,Z2258,Z2890⟩,⟨⟨(R (R Z949 u67 67) u87 87),(R Z3935 u62 62),(R (R Z949 u67 67) u87 87),(R (R Z949 u67 67) u87 87)⟩,Z1618,Z2420,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3446,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1174,Z4126,Z1174,Z1174⟩,Z1847,Z2663⟩,⟨⟨Z586,Z3615,Z586,Z586⟩,Z1383,(R u103 Z2038 103),Z2793⟩,⟨⟨(R (R Z790 u72 72) u79 79),Z3787,(R (R Z790 u72 72) u79 79),(R (R Z790 u72 72) u79 79)⟩,Z1520,(R (R Z2302 u41 41) u61 61),(R u57 Z2922 57)⟩,⟨⟨Z986,Z4022,Z986,Z986⟩,(R u1 Z1647 1),Z2458,Z3296⟩⟩,⟨⟨⟨(R u42 Z431 42),Z3489,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u57 Z1220 57),Z4146,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1884,Z2687⟩,⟨⟨(R u6 Z635 6),Z3658,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1412,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z2821⟩,⟨⟨Z854,Z3827,Z854,Z854⟩,Z1543,(R u42 Z2336 42),(R u122 Z3090 122)⟩,⟨⟨(R Z1025 u5 5),Z4055,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u42 Z1704 42),Z2486,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3323,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1039,Z4062,Z1039,Z1039⟩,Z1720,(R u57 Z2497 57)⟩,⟨⟨Z448,Z3501,Z448,Z448⟩,⟨(R u57 Z1231 57),(R Z4151 u62 62),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1895,Z2693⟩,⟨⟨(R u6 Z648 6),Z3668,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1418,Z2188,Z2834⟩,⟨⟨Z866,Z3832,Z866,Z866⟩,Z1552,Z2358,Z3095⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3375,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,Z4082,Z1079,Z1079⟩,(R Z1772 u39 39),(R Z2563 u58 58)⟩,⟨⟨Z496,Z3546,Z496,Z496⟩,⟨(R Z1295 u58 58),(R Z4167 u62 62),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1940 70),(R Z2725 u61 61)⟩,⟨⟨(R u7 Z688 7),Z3719,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1453 u61 61),Z2228,Z2869⟩,⟨⟨Z913,Z3884,Z913,Z913⟩,Z1595,Z2395,Z3229⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3425,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u7 Z1122 7),Z4103,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1824,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z560,Z3586,Z560,Z560⟩,(R (R Z1370 u89 89) u123 123),(R u103 (R u71 Z2002 71) 103),Z2765⟩,⟨⟨Z758,Z3762,Z758,Z758⟩,Z1492,Z2269,Z2901⟩,⟨⟨Z963,Z3963,Z963,Z963⟩,Z1625,Z2436,Z3272⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3456,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1186,Z4131,Z1186,Z1186⟩,Z1852,Z2676⟩,⟨⟨(R Z601 u5 5),Z3623,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1400 u60 60),Z2048,Z2804⟩,⟨⟨(R u1 Z806 1),Z3803,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1530,(R (R Z2323 u105 105) u125 125),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z1000,Z4031,Z1000,Z1000⟩,(R Z1661 u41 41),Z2464,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3331,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1056 u69 69) u87 87),Z4068,(R (R Z1056 u69 69) u87 87),(R (R Z1056 u69 69) u87 87)⟩,(R Z1741 u106 106),(R u57 Z2505 57)⟩,⟨⟨(R Z473 u106 106),Z3510,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1269,(R Z4155 u60 60),Z1269,Z1269⟩,(R u6 Z1912 6),Z2697⟩,⟨⟨Z656,Z3689,Z656,Z656⟩,Z1424,(R Z2194 u41 41),(R u103 Z2840 103)⟩,⟨⟨Z884,Z3839,Z884,Z884⟩,Z1561,Z2369,(R u122 Z3196 122)⟩⟩,⟨⟨⟨Z141,Z3382,Z141,Z141⟩,⟨(R u70 Z1093 70),Z4086,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u103 Z1777 103),(R u122 Z2581 122)⟩,⟨⟨Z510,Z3564,Z510,Z510⟩,Z1328,(R u70 Z1947 70),Z2736⟩,⟨⟨(R u7 Z697 7),Z3733,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1468,(R u42 Z2236 42),Z2880⟩,⟨⟨Z924,Z3888,Z924,Z924⟩,Z1609,Z2409,(R Z3234 u61 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3434,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1129 7),Z4109,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1833,Z2650⟩,⟨⟨Z575,Z3596,Z575,Z575⟩,(R (R Z1374 u89 89) u123 123),Z2011,Z2781⟩,⟨⟨Z777,Z3776,Z777,Z777⟩,Z1508,(R Z2275 u106 106),Z2906⟩,⟨⟨Z973,Z3983,Z973,Z973⟩,Z1635,Z2441,(R (R Z3286 u60 60) u62 62)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3471,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1202,(R Z4138 u62 62),Z1202,Z1202⟩,(R (R Z1874 u5 5) u39 39),Z2680⟩,⟨⟨Z612,Z3644,Z612,Z612⟩,Z1405,(R u42 Z2128 42),Z2808⟩,⟨⟨(R u65 Z821 65),Z3809,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1535,(R (R Z2327 u105 105) u125 125),(R u57 Z3010 57)⟩,⟨⟨Z1004,Z4041,Z1004,Z1004⟩,(R (R Z1687 u105 105) u113 113),Z2477,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3339,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1065 6),Z4073,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1745 u106 106),Z2544⟩,⟨⟨Z480,Z3517,Z480,Z480⟩,⟨Z1275,(R Z4159 u60 60),Z1275,Z1275⟩,(R u6 Z1920 6),Z2704⟩,⟨⟨(R u70 Z668 70),Z3707,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1430,(R (R Z2219 u105 105) u123 123),(R u103 Z2849 103)⟩,⟨⟨Z898,Z3861,Z898,Z898⟩,(R (R Z1581 u79 79) u87 87),Z2382,(R u122 Z3201 122)⟩⟩,⟨⟨⟨Z164,Z3388,Z164,Z164⟩,⟨(R u70 Z1100 70),Z4092,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u103 Z1784 103),Z2615⟩,⟨⟨(R (R Z526 u67 67) u79 79),Z3570,(R (R Z526 u67 67) u79 79),(R (R Z526 u67 67) u79 79)⟩,Z1345,Z1952,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z704 7),Z3743,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1479 u89 89) u125 125),Z2255,Z2884⟩,⟨⟨Z939,Z3925,Z939,Z939⟩,Z1614,Z2414,Z3246⟩⟩,⟨⟨⟨(R (R u7 (R Z298 u5 5) 7) u39 39),Z3441,(R (R u7 (R Z298 u5 5) 7) u39 39),(R (R u7 (R Z298 u5 5) 7) u39 39)⟩,⟨Z1168,Z4123,Z1168,Z1168⟩,Z1842,Z2657⟩,⟨⟨Z579,Z3611,Z579,Z579⟩,Z1378,Z2028,Z2787⟩,⟨⟨(R (R Z786 u72 72) u79 79),Z3783,(R (R Z786 u72 72) u79 79),(R (R Z786 u72 72) u79 79)⟩,Z1514,(R Z2298 u41 41),Z2910⟩,⟨⟨Z977,(R Z4009 u60 60),Z977,Z977⟩,Z1639,Z2450,Z3293⟩⟩,⟨⟨⟨Z421,Z3483,Z421,Z421⟩,⟨(R (R Z1212 u72 72) u87 87),Z4143,(R (R Z1212 u72 72) u87 87),(R (R Z1212 u72 72) u87 87)⟩,(R u103 Z1880 103),Z2684⟩,⟨⟨(R (R Z627 u69 69) u79 79),Z3653,(R (R Z627 u69 69) u79 79),(R (R Z627 u69 69) u79 79)⟩,Z1409,(R (R u42 (R Z2138 u41 41) 42) u58 58),Z2815⟩,⟨⟨Z845,Z3824,Z845,Z845⟩,Z1539,Z2331,(R u57 Z3014 57)⟩,⟨⟨Z1017,Z4047,Z1017,Z1017⟩,(R u42 Z1698 42),Z2483,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3353,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1073 6),Z4077,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1754,Z2553⟩,⟨⟨Z487,Z3524,Z487,Z487⟩,⟨(R Z1291 u58 58),(R Z4163 u62 62),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1925 6),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3713,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1445,Z2223,Z2861⟩,⟨⟨Z905,Z3880,Z905,Z905⟩,Z1587,Z2388,Z3211⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),Z3412,(R (R Z190 u67 67) u72 72),(R (R Z190 u67 67) u72 72)⟩,⟨(R u7 Z1113 7),Z4098,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1800,Z2620⟩,⟨⟨Z550,Z3577,Z550,Z550⟩,Z1353,(R u103 (R u71 Z1994 71) 103),Z2756⟩,⟨⟨Z746,Z3758,Z746,Z746⟩,Z1483,Z2259,Z2891⟩,⟨⟨(R (R Z950 u67 67) u87 87),(R Z3936 u62 62),(R (R Z950 u67 67) u87 87),(R (R Z950 u67 67) u87 87)⟩,Z1619,(R u103 Z2422 103),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3449,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1176,Z4127,Z1176,Z1176⟩,Z1848,Z2666⟩,⟨⟨Z587,Z3616,Z587,Z587⟩,Z1386,(R u103 Z2039 103),Z2794⟩,⟨⟨Z792,Z3789,Z792,Z792⟩,Z1522,Z2304,(R u57 Z2927 57)⟩,⟨⟨Z992,Z4024,Z992,Z992⟩,(R u1 Z1650 1),Z2459,Z3297⟩⟩,⟨⟨⟨Z433,Z3491,Z433,Z433⟩,⟨(R u57 Z1223 57),Z4147,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1886,Z2689⟩,⟨⟨(R u6 Z638 6),Z3661,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1413,(R (R u42 Z2143 42) u58 58),Z2824⟩,⟨⟨Z856,Z3828,Z856,Z856⟩,Z1544,(R u42 Z2340 42),(R u122 Z3091 122)⟩,⟨⟨(R Z1027 u5 5),Z4056,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1705,Z2487,Z3318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
